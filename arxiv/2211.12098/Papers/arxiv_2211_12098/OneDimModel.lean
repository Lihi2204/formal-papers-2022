module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Berrone, Tommaso Vanzan, "Weak
   scalability of domain decomposition methods for discrete fracture networks",
   arXiv:2211.12098, https://arxiv.org/abs/2211.12098. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_12098.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-Dimensional Discrete Fracture Network Model and Harmonic Profiles

Analytical lemmas, OSM fixed-point consistency, piecewise harmonic hat profiles, uniqueness and
soundness theorems, derivative jumps, and non-vacuity witnesses for the 1D staircase DFN model in
Section 2 of Stefano Berrone and Tommaso Vanzan, *Weak scalability of domain decomposition methods
for discrete fracture networks* (`arXiv:2211.12098`,
`Vanzan_mini06.tex`, lines 71–165).

## Main declarations

- **Staircase geometry**: positivity lemmas (`IsStaircaseGeom.γ₁_pos`, `γ₂_pos`, `L_pos`,
  `γ₂_sub_γ₁_pos`, `L_sub_γ₁_pos`, `L_sub_γ₂_pos`).
- **One-sided derivatives, jumps, and OSM consistency**: `hasOneSidedDerivAt_unique`,
  `hasOneSidedDerivAt_sub`, `hasOneSidedDerivAt_congr_of_Icc`, `derivJump_self`, `derivJump_neg`,
  `derivJump_sub`, `derivJump_const_mul`, `is1DOSMStep_sub_of_is1DDFNSolution`, and
  `is1DDFNSolution_iff_is1DOSMStep_self`.
- **Harmonic hat expressions, uniqueness, soundness, and derivative jumps**: `hatFirstDirichlet`,
  `hatMidDirichlet`, `hatLastDirichlet`, `hatFirstNeumann`, `hatMidNeumann`, `hatLastNeumann`,
  uniqueness characterizations `eqOn_hat*_of_solvesFracture1D`, soundness theorems
  `solvesFracture1D_hat*`, one-sided derivatives `hasOneSidedDerivAt_hat*`, jump formulas
  `derivJump_hat*`, and non-vacuity witnesses `exists_nontrivial_is1DDFNSolution`,
  `exists_nontrivial_is1DOSMStep`.

## Source correspondence

- `Vanzan_mini06.tex`, lines 71–132 (`\eqref{eq:main_equation}`–`\eqref{eq:flux_condition}`):
  geometry and derivative-jump lemmas.
- `Vanzan_mini06.tex`, lines 133–152 (`\eqref{eq:OSM}`–`\eqref{eq:OSM_2}`):
  `is1DOSMStep_sub_of_is1DDFNSolution`, `is1DDFNSolution_iff_is1DOSMStep_self`.
- `Vanzan_mini06.tex`, lines 152–165 (`\eqref{eq:expressions}`):
  `hatFirstDirichlet`, `hatMidDirichlet`, `hatLastDirichlet`, `hatFirstNeumann`, `hatMidNeumann`,
  `hatLastNeumann`, characterization, soundness, and jump theorems.

## Source notes

- Minor typographical slip in `Vanzan_mini06.tex`, line 164: writes `j = 2, \dots, N` under
  `\eqref{eq:expressions}` where the interior formula on line 161 applies to `j = 2, \dots, N - 1`.
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Set Topology

/-! ### 1. Staircase Geometry -/

namespace IsStaircaseGeom

/-- Ordering `γ₁ < γ₂` between the first and second trace positions. -/
theorem γ₁_lt_γ₂ {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : γ₁ < γ₂ :=
  ((isStaircaseGeom_iff L γ₁ γ₂).mp h).2.1

/-- Ordering `γ₂ < L` between the second trace position and the fracture length. -/
theorem γ₂_lt_L {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : γ₂ < L :=
  ((isStaircaseGeom_iff L γ₁ γ₂).mp h).2.2

/-- Positivity of the first trace position `γ₁`. -/
theorem γ₁_pos {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : 0 < γ₁ :=
  ((isStaircaseGeom_iff L γ₁ γ₂).mp h).1

/-- Positivity of the second trace position `γ₂`. -/
theorem γ₂_pos {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : 0 < γ₂ := h.γ₁_pos.trans h.γ₁_lt_γ₂

/-- Positivity of the fracture length `L`. -/
theorem L_pos {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : 0 < L := h.γ₂_pos.trans h.γ₂_lt_L

/-- Positivity of the inter-trace distance `γ₂ - γ₁`. -/
theorem γ₂_sub_γ₁_pos {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : 0 < γ₂ - γ₁ :=
  sub_pos.mpr h.γ₁_lt_γ₂

/-- Positivity of `L - γ₁`. -/
theorem L_sub_γ₁_pos {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : 0 < L - γ₁ :=
  sub_pos.mpr (h.γ₁_lt_γ₂.trans h.γ₂_lt_L)

/-- Positivity of `L - γ₂`. -/
theorem L_sub_γ₂_pos {L γ₁ γ₂ : ℝ} (h : IsStaircaseGeom L γ₁ γ₂) : 0 < L - γ₂ :=
  sub_pos.mpr h.γ₂_lt_L

end IsStaircaseGeom

/-! ### 2. One-Sided Derivatives, Jumps, Piecewise ODE, and OSM Iteration -/

/-- Uniqueness of left and right one-sided derivatives at a point `γ`. -/
theorem hasOneSidedDerivAt_unique {v : ℝ → ℝ} {γ dL₁ dR₁ dL₂ dR₂ : ℝ}
    (h₁ : HasOneSidedDerivAt v γ dL₁ dR₁) (h₂ : HasOneSidedDerivAt v γ dL₂ dR₂) :
    dL₁ = dL₂ ∧ dR₁ = dR₂ := by
  rw [hasOneSidedDerivAt_iff] at h₁ h₂
  exact ⟨(uniqueDiffWithinAt_Iic γ).eq_deriv _ h₁.1 h₂.1,
    (uniqueDiffWithinAt_Ici γ).eq_deriv _ h₁.2 h₂.2⟩

/-- Linearity of one-sided derivatives under subtraction. -/
theorem hasOneSidedDerivAt_sub {u w : ℝ → ℝ} {γ dLu dRu dLw dRw : ℝ}
    (hu : HasOneSidedDerivAt u γ dLu dRu) (hw : HasOneSidedDerivAt w γ dLw dRw) :
    HasOneSidedDerivAt (fun τ ↦ u τ - w τ) γ (dLu - dLw) (dRu - dRw) := by
  rw [hasOneSidedDerivAt_iff] at hu hw ⊢; exact ⟨hu.1.fun_sub hw.1, hu.2.fun_sub hw.2⟩

/-- Congruence of one-sided derivatives on an open neighborhood `(a, b)` of `γ`. -/
theorem hasOneSidedDerivAt_congr_of_Icc {u v : ℝ → ℝ} {a b γ dL dR : ℝ}
    (ha : a < γ) (hb : γ < b) (heq : Set.EqOn u v (Set.Icc a b))
    (hv : HasOneSidedDerivAt v γ dL dR) : HasOneSidedDerivAt u γ dL dR := by
  rw [hasOneSidedDerivAt_iff] at hv ⊢
  have hev : u =ᶠ[𝓝 γ] v :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds ha hb) fun _ hx ↦ heq hx
  exact ⟨hv.1.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (heq ⟨ha.le, hb.le⟩),
    hv.2.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) (heq ⟨ha.le, hb.le⟩)⟩

@[simp, grind =]
theorem derivJump_self (d : ℝ) : derivJump d d = 0 := by rw [derivJump_def]; exact sub_self d

@[simp] theorem derivJump_neg (dL dR : ℝ) :
    derivJump (-dL) (-dR) = -derivJump dL dR := by rw [derivJump_def, derivJump_def]; ring

@[simp] theorem derivJump_sub (dL₁ dR₁ dL₂ dR₂ : ℝ) : derivJump (dL₁ - dL₂) (dR₁ - dR₂) =
    derivJump dL₁ dR₁ - derivJump dL₂ dR₂ := by simp only [derivJump_def]; ring

@[simp] theorem derivJump_const_mul (c dL dR : ℝ) :
    derivJump (c * dL) (c * dR) = c * derivJump dL dR := by rw [derivJump_def, derivJump_def]; ring

private lemma solvesOnIoo_sub_zero {ν : ℝ} {f u w : ℝ → ℝ} {a b : ℝ}
    (hu : SolvesOnIoo ν f u a b) (hw : SolvesOnIoo ν f w a b) :
    SolvesOnIoo ν (fun _ ↦ 0) (fun τ ↦ u τ - w τ) a b := by
  rw [solvesOnIoo_iff] at hu hw ⊢
  rcases hu with ⟨hcu, u', u'', hu'⟩; rcases hw with ⟨hcw, w', w'', hw'⟩
  refine ⟨hcu.sub hcw, fun τ ↦ u' τ - w' τ, fun τ ↦ u'' τ - w'' τ, fun τ hτ ↦ ?_⟩
  rcases hu' τ hτ with ⟨hu1, hu2, hu3⟩; rcases hw' τ hτ with ⟨hw1, hw2, hw3⟩
  exact ⟨hu1.fun_sub hw1, hu2.fun_sub hw2, by linear_combination hu3 - hw3⟩

private lemma solvesFracture1D_sub_zero {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ ν : ℝ}
    {f u w : ℝ → ℝ} {j : Fin N} (hu : SolvesFracture1D bc N L γ₁ γ₂ ν f u j)
    (hw : SolvesFracture1D bc N L γ₁ γ₂ ν f w j) :
    SolvesFracture1D bc N L γ₁ γ₂ ν (fun _ ↦ 0) (fun τ ↦ u τ - w τ) j := by
  rw [solvesFracture1D_def] at hu hw ⊢; refine ⟨hu.1, ?_⟩
  rcases hu with ⟨_, hu⟩; rcases hw with ⟨_, hw⟩; split_ifs at hu hw ⊢
  · rcases hu with ⟨h1, h2, ⟨d1, r1, hd1⟩, h0, hL⟩; rcases hw with ⟨w1, w2, ⟨d2, r2, wd1⟩, w0, wL⟩
    refine ⟨solvesOnIoo_sub_zero h1 w1, solvesOnIoo_sub_zero h2 w2,
      ⟨d1 - d2, r1 - r2, hasOneSidedDerivAt_sub hd1 wd1⟩, by simp [h0, w0], ?_⟩
    cases bc <;> [simp [hL, wL]; simpa using hL.fun_sub wL]
  · rcases hu with ⟨h1, h2, ⟨d1, r1, hd1⟩, h0, hL⟩; rcases hw with ⟨w1, w2, ⟨d2, r2, wd1⟩, w0, wL⟩
    refine ⟨solvesOnIoo_sub_zero h1 w1, solvesOnIoo_sub_zero h2 w2,
      ⟨d1 - d2, r1 - r2, hasOneSidedDerivAt_sub hd1 wd1⟩, ?_, by simp [hL, wL]⟩
    cases bc <;> [simp [h0, w0]; simpa using h0.fun_sub w0]
  · rcases hu with ⟨h1, h2, h3, ⟨dL1, dR1, hd1⟩, ⟨dL2, dR2, hd2⟩, hbc⟩
    rcases hw with ⟨w1, w2, w3, ⟨eL1, eR1, wd1⟩, ⟨eL2, eR2, wd2⟩, wbc⟩
    refine ⟨solvesOnIoo_sub_zero h1 w1, solvesOnIoo_sub_zero h2 w2,
      solvesOnIoo_sub_zero h3 w3, ⟨dL1 - eL1, dR1 - eR1, hasOneSidedDerivAt_sub hd1 wd1⟩,
      ⟨dL2 - eL2, dR2 - eR2, hasOneSidedDerivAt_sub hd2 wd2⟩, ?_⟩
    cases bc <;> [exact ⟨by simp [hbc.1, wbc.1], by simp [hbc.2, wbc.2]⟩;
      exact ⟨by simpa using hbc.1.fun_sub wbc.1, by simpa using hbc.2.fun_sub wbc.2⟩]

/-- Linearity of the 1D OSM error equation: if `u` solves the coupled DFN system and `uNext`
satisfies an OSM step from `uPrev`, then `u - uNext` satisfies the homogeneous (`f = 0`) OSM step
from `u - uPrev`. -/
theorem is1DOSMStep_sub_of_is1DDFNSolution {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ : ℝ}
    {ν : Fin N → ℝ} {f u uPrev uNext : Fin N → ℝ → ℝ} {sMinus sPlus : Fin (N - 1) → ℝ}
    (hu : Is1DDFNSolution bc N L γ₁ γ₂ ν f u)
    (hstep : Is1DOSMStep bc N L γ₁ γ₂ ν f uPrev uNext sMinus sPlus) :
    Is1DOSMStep bc N L γ₁ γ₂ ν (fun _ _ ↦ 0) (fun j τ ↦ u j τ - uPrev j τ)
      (fun j τ ↦ u j τ - uNext j τ) sMinus sPlus := by
  rw [is1DDFNSolution_def] at hu; rw [is1DOSMStep_def] at hstep ⊢
  rcases hu with ⟨hgeom, hN, huSol, huCoup⟩; rcases hstep with ⟨_, _, hnextSol, hRobinL, hRobinR⟩
  refine ⟨hgeom, hN, fun j ↦ solvesFracture1D_sub_zero (huSol j) (hnextSol j), fun m ↦ ?_,
    fun m ↦ ?_⟩
  · rcases huCoup m with ⟨hc, dm, rm, ds, rs, hdm, hds, hf⟩
    rcases hRobinL m with ⟨dl, rl, dp, rp, hd, hp, hr⟩
    refine ⟨dm - dl, rm - rl, ds - dp, rs - rp, hasOneSidedDerivAt_sub hdm hd,
      hasOneSidedDerivAt_sub hds hp, ?_⟩
    simp only [derivJump_sub]
    linear_combination hf - hr + sMinus m * hc
  · rcases huCoup m with ⟨hc, dm, rm, ds, rs, hdm, hds, hf⟩
    rcases hRobinR m with ⟨dl, rl, dp, rp, hd, hp, hr⟩
    refine ⟨ds - dl, rs - rl, dm - dp, rm - rp, hasOneSidedDerivAt_sub hds hd,
      hasOneSidedDerivAt_sub hdm hp, ?_⟩
    simp only [derivJump_sub]
    linear_combination hf - hr - sPlus m * hc

/-- Fixed-point consistency of the 1D OSM iteration: when `sMinus m + sPlus m ≠ 0` at every
trace `m`, `u` is a coupled 1D DFN solution if and only if `u` is a fixed point of the OSM
step. -/
theorem is1DDFNSolution_iff_is1DOSMStep_self {bc : BoundaryKind} {N : ℕ} {L γ₁ γ₂ : ℝ}
    {ν : Fin N → ℝ} {f u : Fin N → ℝ → ℝ} {sMinus sPlus : Fin (N - 1) → ℝ}
    (hs : ∀ m : Fin (N - 1), sMinus m + sPlus m ≠ 0) :
    Is1DDFNSolution bc N L γ₁ γ₂ ν f u ↔
      Is1DOSMStep bc N L γ₁ γ₂ ν f u u sMinus sPlus := by
  rw [is1DDFNSolution_def, is1DOSMStep_def]; constructor
  · rintro ⟨hgeom, hN, hSol, hCoup⟩
    refine ⟨hgeom, hN, hSol, fun m ↦ ?_, fun m ↦ ?_⟩
    · rcases hCoup m with ⟨hc, dLm, dRm, dLs, dRs, hdm, hds, hf⟩
      exact ⟨dLm, dRm, dLs, dRs, hdm, hds, by linear_combination hf + sMinus m * hc⟩
    · rcases hCoup m with ⟨hc, dLm, dRm, dLs, dRs, hdm, hds, hf⟩
      exact ⟨dLs, dRs, dLm, dRm, hds, hdm, by linear_combination hf - sPlus m * hc⟩
  · rintro ⟨hgeom, hN, hSol, hRobinL, hRobinR⟩; refine ⟨hgeom, hN, hSol, fun m ↦ ?_⟩
    rcases hRobinL m with ⟨dLm₁, dRm₁, dLs₁, dRs₁, hdm₁, hds₁, eq1⟩
    rcases hRobinR m with ⟨dLs₂, dRs₂, dLm₂, dRm₂, hds₂, hdm₂, eq2⟩
    obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hdm₁ hdm₂
    obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hds₁ hds₂
    have hcont : u ⟨m.val, by omega⟩ γ₂ = u ⟨m.val + 1, by omega⟩ γ₁ := sub_eq_zero.mp
      ((mul_eq_zero.mp (by linear_combination eq1 - eq2 :
        (sMinus m + sPlus m) * (u ⟨m.val, by omega⟩ γ₂ - u ⟨m.val + 1, by omega⟩ γ₁) = 0)
        ).resolve_left (hs m))
    exact ⟨hcont, dLm₁, dRm₁, dLs₁, dRs₁, hdm₁, hds₁, by linear_combination eq1 - sMinus m * hcont⟩

/-! ### 3. Analytical Harmonic Hat Expressions and Derivative Jumps -/

/-- Harmonic hat expression on the first fracture `F_0` with Dirichlet boundary conditions. -/
def hatFirstDirichlet (L γ₂ e : ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ γ₂ then e * τ / γ₂ else e * (L - τ) / (L - γ₂)

theorem hatFirstDirichlet_def (L γ₂ e τ : ℝ) : hatFirstDirichlet L γ₂ e τ =
    if τ ≤ γ₂ then e * τ / γ₂ else e * (L - τ) / (L - γ₂) := by unfold hatFirstDirichlet; rfl

/-- Harmonic hat expression on an internal fracture `F_j` with Dirichlet boundary conditions. -/
def hatMidDirichlet (L γ₁ γ₂ e₁ e₂ : ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e₁ * τ / γ₁
  else if τ ≤ γ₂ then (e₁ * (γ₂ - τ) + e₂ * (τ - γ₁)) / (γ₂ - γ₁)
  else e₂ * (L - τ) / (L - γ₂)

theorem hatMidDirichlet_def (L γ₁ γ₂ e₁ e₂ τ : ℝ) : hatMidDirichlet L γ₁ γ₂ e₁ e₂ τ =
    if τ ≤ γ₁ then e₁ * τ / γ₁
    else if τ ≤ γ₂ then (e₁ * (γ₂ - τ) + e₂ * (τ - γ₁)) / (γ₂ - γ₁)
    else e₂ * (L - τ) / (L - γ₂) := by unfold hatMidDirichlet; rfl

/-- Harmonic hat expression on the last fracture `F_{N-1}` with Dirichlet boundary conditions. -/
def hatLastDirichlet (L γ₁ e : ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e * τ / γ₁ else e * (L - τ) / (L - γ₁)

theorem hatLastDirichlet_def (L γ₁ e τ : ℝ) : hatLastDirichlet L γ₁ e τ =
    if τ ≤ γ₁ then e * τ / γ₁ else e * (L - τ) / (L - γ₁) := by unfold hatLastDirichlet; rfl

/-- Harmonic hat expression on the first fracture `F_0` with Neumann boundary condition at `L`. -/
def hatFirstNeumann (γ₂ e : ℝ) (τ : ℝ) : ℝ := if τ ≤ γ₂ then e * τ / γ₂ else e

theorem hatFirstNeumann_def (γ₂ e τ : ℝ) : hatFirstNeumann γ₂ e τ =
    if τ ≤ γ₂ then e * τ / γ₂ else e := by unfold hatFirstNeumann; rfl

/-- Harmonic hat expression on an internal fracture `F_j` with Neumann boundary conditions at `0`
and `L`. -/
def hatMidNeumann (γ₁ γ₂ e₁ e₂ : ℝ) (τ : ℝ) : ℝ :=
  if τ ≤ γ₁ then e₁
  else if τ ≤ γ₂ then (e₁ * (γ₂ - τ) + e₂ * (τ - γ₁)) / (γ₂ - γ₁) else e₂

theorem hatMidNeumann_def (γ₁ γ₂ e₁ e₂ τ : ℝ) : hatMidNeumann γ₁ γ₂ e₁ e₂ τ =
    if τ ≤ γ₁ then e₁
    else if τ ≤ γ₂ then (e₁ * (γ₂ - τ) + e₂ * (τ - γ₁)) / (γ₂ - γ₁)
    else e₂ := by unfold hatMidNeumann; rfl

/-- Harmonic hat expression on the last fracture `F_{N-1}` with Neumann boundary condition at
`0`. -/
def hatLastNeumann (L γ₁ e : ℝ) (τ : ℝ) : ℝ := if τ ≤ γ₁ then e else e * (L - τ) / (L - γ₁)

theorem hatLastNeumann_def (L γ₁ e τ : ℝ) : hatLastNeumann L γ₁ e τ =
    if τ ≤ γ₁ then e else e * (L - τ) / (L - γ₁) := by unfold hatLastNeumann; rfl

private lemma eq_linear_interp_of_solvesOnIoo_zero {ν : ℝ} {v : ℝ → ℝ} {a b : ℝ}
    (hν : ν ≠ 0) (hab : a < b) (h : SolvesOnIoo ν (fun _ ↦ 0) v a b) :
    ∀ τ ∈ Set.Icc a b, v τ = (v a * (b - τ) + v b * (τ - a)) / (b - a) := by
  rw [solvesOnIoo_iff] at h; rcases h with ⟨hcont, v', v'', hv'⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ τ ∈ Set.Ioo a b, v' τ = c :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun τ hτ ↦ (hv' τ hτ).2.1.differentiableAt.differentiableWithinAt) fun τ hτ ↦ by
        rw [(hv' τ hτ).2.1.deriv]
        exact (mul_eq_zero.mp (hv' τ hτ).2.2).resolve_left (neg_ne_zero.mpr hν)
  let g : ℝ → ℝ := fun τ ↦ v τ - c * τ
  have hgconst : ∀ τ ∈ Set.Icc a b, g τ = g a := fun τ hτ ↦
    (eq_or_lt_of_le hτ.1).elim (fun h ↦ h ▸ rfl) fun haτ ↦ by
      obtain ⟨_, _, hm⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ 0) haτ
        ((hcont.sub (continuousOn_const.mul continuousOn_id)).mono (Set.Icc_subset_Icc le_rfl hτ.2))
        fun t ht ↦ by simpa [g] using ((hv' t (Set.Ioo_subset_Ioo le_rfl hτ.2 ht)).1.congr_deriv
          (hc t (Set.Ioo_subset_Ioo le_rfl hτ.2 ht))).fun_sub ((hasDerivAt_id t).const_mul c)
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hm.symm).resolve_right (sub_ne_zero.mpr haτ.ne'))
  have hb_eq : g b = g a := hgconst b ⟨hab.le, le_rfl⟩
  intro τ hτ; have hτ_eq := hgconst τ hτ; simp only [g] at hτ_eq hb_eq
  rw [show v τ = v a + c * (τ - a) by linarith,
    show c = (v b - v a) / (b - a) from (eq_div_iff (sub_ne_zero.mpr hab.ne')).mpr (by linarith)]
  field_simp; ring

private lemma eqOn_Icc_of_solvesOnIoo_zero_neumann_left {ν : ℝ} {v : ℝ → ℝ} {b : ℝ}
    (hν : ν ≠ 0) (hb : 0 < b) (h : SolvesOnIoo ν (fun _ ↦ 0) v 0 b)
    (hd : HasDerivWithinAt v 0 (Set.Ici 0) 0) : ∀ τ ∈ Set.Icc 0 b, v τ = v b := by
  have hi := eq_linear_interp_of_solvesOnIoo_zero hν hb h
  have hlin : HasDerivWithinAt (fun τ ↦ v 0 + (v b - v 0) / b * τ) ((v b - v 0) / b)
      (Set.Ici 0) 0 := by
    simpa using ((hasDerivWithinAt_id 0 (Set.Ici 0)).const_mul ((v b - v 0) / b)).const_add (v 0)
  have hs0 : (v b - v 0) / b = 0 := (uniqueDiffWithinAt_Ici 0).eq_deriv _
    (hlin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _
      (Iio_mem_nhds hb)) fun _ hτ ↦ by rw [hi _ ⟨hτ.1, hτ.2.le⟩]; field_simp [hb.ne']; ring)
      (by ring)) hd
  have hv0 : v 0 = v b := by linarith [(div_eq_zero_iff.mp hs0).resolve_right hb.ne']
  intro τ hτ; rw [hi τ hτ, hv0]; field_simp [hb.ne']; ring

private lemma eqOn_Icc_of_solvesOnIoo_zero_neumann_right {ν : ℝ} {v : ℝ → ℝ} {a L : ℝ}
    (hν : ν ≠ 0) (ha : a < L) (h : SolvesOnIoo ν (fun _ ↦ 0) v a L)
    (hd : HasDerivWithinAt v 0 (Set.Iic L) L) : ∀ τ ∈ Set.Icc a L, v τ = v a := by
  have hi := eq_linear_interp_of_solvesOnIoo_zero hν ha h
  have hlin : HasDerivWithinAt (fun τ ↦ v a + (v L - v a) / (L - a) * (τ - a))
      ((v L - v a) / (L - a)) (Set.Iic L) L := by
    simpa using (((hasDerivWithinAt_id L (Set.Iic L)).sub_const a).const_mul
      ((v L - v a) / (L - a))).const_add (v a)
  have hs0 : (v L - v a) / (L - a) = 0 := (uniqueDiffWithinAt_Iic L).eq_deriv _
    (hlin.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _
      (Ioi_mem_nhds ha)) fun _ hτ ↦ by rw [hi _ ⟨hτ.2.le, hτ.1⟩]; field_simp; ring)
      (by field_simp; ring)) hd
  have hvL : v L = v a := by
    linarith [(div_eq_zero_iff.mp hs0).resolve_right (sub_ne_zero.mpr ha.ne')]
  intro τ hτ; rw [hi τ hτ, hvL]; field_simp; ring

/-- Any homogeneous Dirichlet solution on the first fracture `F_0` agrees with
`hatFirstDirichlet` on `[0, L]`. -/
theorem eqOn_hatFirstDirichlet_of_solvesFracture1D {N : ℕ} {L γ₁ γ₂ ν : ℝ} {e : ℝ → ℝ}
    {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D .dirichlet N L γ₁ γ₂ ν (fun _ ↦ 0) e j) (hj : j.val = 0) :
    Set.EqOn e (hatFirstDirichlet L γ₂ (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesFracture1D_def] at hsol; obtain ⟨_, hbody⟩ := hsol
  simp only [hj, ↓reduceIte] at hbody; rcases hbody with ⟨hL, hR, _, h0, hEnd⟩
  intro τ hτ; rw [hatFirstDirichlet_def]; split_ifs with h
  · simpa [h0] using eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₂_pos hL τ ⟨hτ.1, h⟩
  · simpa [hEnd] using
      eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₂_lt_L hR τ ⟨(lt_of_not_ge h).le, hτ.2⟩

/-- Any homogeneous Dirichlet solution on an internal fracture `F_j` agrees with `hatMidDirichlet`
on `[0, L]`. -/
theorem eqOn_hatMidDirichlet_of_solvesFracture1D {N : ℕ} {L γ₁ γ₂ ν : ℝ} {e : ℝ → ℝ}
    {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D .dirichlet N L γ₁ γ₂ ν (fun _ ↦ 0) e j)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    Set.EqOn e (hatMidDirichlet L γ₁ γ₂ (e γ₁) (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesFracture1D_def] at hsol; obtain ⟨_, hbody⟩ := hsol
  simp only [hj0.ne', ↓reduceIte, hjN.ne] at hbody; rcases hbody with ⟨hL, hM, hR, _, _, h0, hEnd⟩
  intro τ hτ; rw [hatMidDirichlet_def]; split_ifs with h1 h2
  · simpa [h0] using eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₁_pos hL τ ⟨hτ.1, h1⟩
  · exact eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₁_lt_γ₂ hM τ ⟨(lt_of_not_ge h1).le, h2⟩
  · simpa [hEnd] using
      eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₂_lt_L hR τ ⟨(lt_of_not_ge h2).le, hτ.2⟩

/-- Any homogeneous Dirichlet solution on the last fracture `F_{N-1}` agrees with
`hatLastDirichlet` on `[0, L]`. -/
theorem eqOn_hatLastDirichlet_of_solvesFracture1D {N : ℕ} {L γ₁ γ₂ ν : ℝ} {e : ℝ → ℝ}
    {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D .dirichlet N L γ₁ γ₂ ν (fun _ ↦ 0) e j) (hj : j.val + 1 = N) :
    Set.EqOn e (hatLastDirichlet L γ₁ (e γ₁)) (Set.Icc 0 L) := by
  rw [solvesFracture1D_def] at hsol; obtain ⟨_, hbody⟩ := hsol
  simp only [show j.val ≠ 0 by omega, ↓reduceIte, hj] at hbody
  rcases hbody with ⟨hL, hR, _, h0, hE⟩; intro τ hτ; rw [hatLastDirichlet_def]; split_ifs with h
  · simpa [h0] using eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₁_pos hL τ ⟨hτ.1, h⟩
  · simpa [hE] using eq_linear_interp_of_solvesOnIoo_zero hν
      (hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L) hR τ ⟨(lt_of_not_ge h).le, hτ.2⟩

/-- Any homogeneous Neumann solution on the first fracture `F_0` agrees with `hatFirstNeumann`
on `[0, L]`. -/
theorem eqOn_hatFirstNeumann_of_solvesFracture1D {N : ℕ} {L γ₁ γ₂ ν : ℝ} {e : ℝ → ℝ}
    {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D .neumann N L γ₁ γ₂ ν (fun _ ↦ 0) e j) (hj : j.val = 0) :
    Set.EqOn e (hatFirstNeumann γ₂ (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesFracture1D_def] at hsol; obtain ⟨_, hbody⟩ := hsol
  simp only [hj, ↓reduceIte] at hbody; rcases hbody with ⟨hL, hR, _, h0, hEnd⟩
  intro τ hτ; rw [hatFirstNeumann_def]; split_ifs with h
  · simpa [h0] using eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₂_pos hL τ ⟨hτ.1, h⟩
  · exact eqOn_Icc_of_solvesOnIoo_zero_neumann_right hν
      hgeom.γ₂_lt_L hR hEnd τ ⟨(lt_of_not_ge h).le, hτ.2⟩

/-- Any homogeneous Neumann solution on an internal fracture `F_j` agrees with `hatMidNeumann`
on `[0, L]`. -/
theorem eqOn_hatMidNeumann_of_solvesFracture1D {N : ℕ} {L γ₁ γ₂ ν : ℝ} {e : ℝ → ℝ}
    {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D .neumann N L γ₁ γ₂ ν (fun _ ↦ 0) e j)
    (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    Set.EqOn e (hatMidNeumann γ₁ γ₂ (e γ₁) (e γ₂)) (Set.Icc 0 L) := by
  rw [solvesFracture1D_def] at hsol; obtain ⟨_, hbody⟩ := hsol
  simp only [hj0.ne', ↓reduceIte, hjN.ne] at hbody; rcases hbody with ⟨hL, hM, hR, _, _, h0, hEnd⟩
  intro τ hτ; rw [hatMidNeumann_def]; split_ifs with h1 h2
  · exact eqOn_Icc_of_solvesOnIoo_zero_neumann_left hν hgeom.γ₁_pos hL h0 τ ⟨hτ.1, h1⟩
  · exact eq_linear_interp_of_solvesOnIoo_zero hν hgeom.γ₁_lt_γ₂ hM τ ⟨(lt_of_not_ge h1).le, h2⟩
  · exact eqOn_Icc_of_solvesOnIoo_zero_neumann_right hν
      hgeom.γ₂_lt_L hR hEnd τ ⟨(lt_of_not_ge h2).le, hτ.2⟩

/-- Any homogeneous Neumann solution on the last fracture `F_{N-1}` agrees with `hatLastNeumann`
on `[0, L]`. -/
theorem eqOn_hatLastNeumann_of_solvesFracture1D {N : ℕ} {L γ₁ γ₂ ν : ℝ} {e : ℝ → ℝ}
    {j : Fin N} (hgeom : IsStaircaseGeom L γ₁ γ₂) (hν : ν ≠ 0)
    (hsol : SolvesFracture1D .neumann N L γ₁ γ₂ ν (fun _ ↦ 0) e j) (hj : j.val + 1 = N) :
    Set.EqOn e (hatLastNeumann L γ₁ (e γ₁)) (Set.Icc 0 L) := by
  rw [solvesFracture1D_def] at hsol; obtain ⟨_, hbody⟩ := hsol
  simp only [show j.val ≠ 0 by omega, ↓reduceIte, hj] at hbody
  rcases hbody with ⟨hL, hR, _, h0, hE⟩; intro τ hτ; rw [hatLastNeumann_def]; split_ifs with h
  · exact eqOn_Icc_of_solvesOnIoo_zero_neumann_left hν hgeom.γ₁_pos hL h0 τ ⟨hτ.1, h⟩
  · simpa [hE] using eq_linear_interp_of_solvesOnIoo_zero hν
      (hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L) hR τ ⟨(lt_of_not_ge h).le, hτ.2⟩

private lemma eqOn_Icc_of_Ioc (u v : ℝ → ℝ) (γ L : ℝ) (hγ : u γ = v γ)
    (hR : ∀ τ ∈ Set.Ioc γ L, u τ = v τ) : Set.EqOn u v (Set.Icc γ L) :=
  fun τ hτ ↦ (eq_or_lt_of_le hτ.1).elim (fun h ↦ h ▸ hγ) (fun h ↦ hR τ ⟨h, hτ.2⟩)

private lemma hasOneSidedDerivAt_of_eqOn_Icc {f : ℝ → ℝ} {c γ d dL dR : ℝ}
    (hc : c < γ) (hd : γ < d) (hL : ∀ τ ∈ Set.Icc c γ, f τ = f γ + dL * (τ - γ))
    (hR : ∀ τ ∈ Set.Icc γ d, f τ = f γ + dR * (τ - γ)) : HasOneSidedDerivAt f γ dL dR := by
  rw [hasOneSidedDerivAt_iff]
  refine ⟨((by simpa using (((hasDerivWithinAt_id γ (Set.Iic γ)).sub_const γ).const_mul
        dL).const_add (f γ) : HasDerivWithinAt (fun τ ↦ f γ + dL * (τ - γ)) dL (Set.Iic γ) γ)
      ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds hc))
        fun τ hτ ↦ hL τ ⟨hτ.2.le, hτ.1⟩) (by simp),
    ((by simpa using (((hasDerivWithinAt_id γ (Set.Ici γ)).sub_const γ).const_mul
        dR).const_add (f γ) : HasDerivWithinAt (fun τ ↦ f γ + dR * (τ - γ)) dR (Set.Ici γ) γ)
      ).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hd))
        fun τ hτ ↦ hR τ ⟨hτ.1, hτ.2.le⟩) (by simp)⟩

private lemma hasOneSidedDerivAt_twoPiece {f : ℝ → ℝ} {γ L dL dR : ℝ} (hγ : 0 < γ) (hL : γ < L)
    (h0 : ∀ τ ∈ Set.Icc 0 γ, f τ = f γ + dL * (τ - γ))
    (h1 : ∀ τ ∈ Set.Ioc γ L, f τ = f γ + dR * (τ - γ)) : HasOneSidedDerivAt f γ dL dR :=
  hasOneSidedDerivAt_of_eqOn_Icc hγ hL h0 (eqOn_Icc_of_Ioc f _ γ L (by simp) h1)

private lemma hasOneSidedDerivAt_mid_right {f : ℝ → ℝ} {L γ₁ γ₂ e₁ e₂ dR : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) (h1 : f γ₁ = e₁) (h2 : f γ₂ = e₂)
    (hM : ∀ τ ∈ Set.Ioo γ₁ γ₂, f τ = (e₁ * (γ₂ - τ) + e₂ * (τ - γ₁)) / (γ₂ - γ₁))
    (hR : ∀ τ ∈ Set.Ioc γ₂ L, f τ = e₂ + dR * (τ - γ₂)) :
    HasOneSidedDerivAt f γ₂ ((e₂ - e₁) / (γ₂ - γ₁)) dR := by
  have hne12 := hgeom.γ₂_sub_γ₁_pos.ne'
  refine hasOneSidedDerivAt_of_eqOn_Icc hgeom.γ₁_lt_γ₂ hgeom.γ₂_lt_L (fun τ hτ ↦ ?_)
    (eqOn_Icc_of_Ioc f _ γ₂ L (by simp [h2]) fun τ hτ ↦ by rw [h2, hR τ hτ])
  rw [h2]; rcases eq_or_lt_of_le hτ.1 with rfl | hlt
  · rw [h1]; field_simp [hne12]; ring
  · rcases eq_or_lt_of_le hτ.2 with rfl | hlt2
    · rw [h2]; ring
    · rw [hM τ ⟨hlt, hlt2⟩]; field_simp [hne12]; ring

/-- One-sided derivatives of `hatFirstDirichlet` at `γ₂`. -/
theorem hasOneSidedDerivAt_hatFirstDirichlet {L γ₂ e : ℝ} (hγ₂ : 0 < γ₂) (hL : γ₂ < L) :
    HasOneSidedDerivAt (hatFirstDirichlet L γ₂ e) γ₂ (e / γ₂) (-e / (L - γ₂)) :=
  hasOneSidedDerivAt_twoPiece hγ₂ hL
    (fun _ hτ ↦ by simp [hatFirstDirichlet_def, hτ.2, hγ₂.ne']; field_simp [hγ₂.ne']; ring)
    (fun _ hτ ↦ by
      simp [hatFirstDirichlet_def, hτ.1.not_ge, hγ₂.ne']
      field_simp [hγ₂.ne', (sub_pos.mpr hL).ne']; ring)

/-- One-sided derivatives of `hatMidDirichlet` at `γ₁`. -/
theorem hasOneSidedDerivAt_hatMidDirichlet_left {L γ₁ γ₂ e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    HasOneSidedDerivAt (hatMidDirichlet L γ₁ γ₂ e₁ e₂) γ₁ (e₁ / γ₁) ((e₂ - e₁) / (γ₂ - γ₁)) :=
  hasOneSidedDerivAt_of_eqOn_Icc hgeom.γ₁_pos hgeom.γ₁_lt_γ₂
    (fun _ hτ ↦ by
      simp [hatMidDirichlet_def, hτ.2, hgeom.γ₁_pos.ne']; field_simp [hgeom.γ₁_pos.ne']; ring)
    (eqOn_Icc_of_Ioc _ _ γ₁ γ₂ (by simp) fun _ hτ ↦ by
      simp [hatMidDirichlet_def, hτ.1.not_ge, hτ.2, hgeom.γ₁_pos.ne']
      field_simp [hgeom.γ₂_sub_γ₁_pos.ne']; ring)

/-- One-sided derivatives of `hatMidDirichlet` at `γ₂`. -/
theorem hasOneSidedDerivAt_hatMidDirichlet_right {L γ₁ γ₂ e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    HasOneSidedDerivAt (hatMidDirichlet L γ₁ γ₂ e₁ e₂) γ₂
      ((e₂ - e₁) / (γ₂ - γ₁)) (-e₂ / (L - γ₂)) :=
  hasOneSidedDerivAt_mid_right hgeom (by simp [hatMidDirichlet_def, hgeom.γ₁_pos.ne'])
    (by simp [hatMidDirichlet_def, hgeom.γ₁_lt_γ₂.not_ge, hgeom.γ₂_sub_γ₁_pos.ne'])
    (fun _ hτ ↦ by simp [hatMidDirichlet_def, hτ.1.not_ge, hτ.2.le])
    (fun _ hτ ↦ by
      simp [hatMidDirichlet_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge]
      field_simp [hgeom.L_sub_γ₂_pos.ne']; ring)

private lemma hatLastDirichlet_eq : hatLastDirichlet = hatFirstDirichlet := by
  ext L γ e τ; rw [hatLastDirichlet_def, hatFirstDirichlet_def]

/-- One-sided derivatives of `hatLastDirichlet` at `γ₁`. -/
theorem hasOneSidedDerivAt_hatLastDirichlet {L γ₁ e : ℝ} (hγ₁ : 0 < γ₁) (hL : γ₁ < L) :
    HasOneSidedDerivAt (hatLastDirichlet L γ₁ e) γ₁ (e / γ₁) (-e / (L - γ₁)) := by
  rw [hatLastDirichlet_eq]; exact hasOneSidedDerivAt_hatFirstDirichlet hγ₁ hL

/-- One-sided derivatives of `hatFirstNeumann` at `γ₂`. -/
theorem hasOneSidedDerivAt_hatFirstNeumann {γ₂ e : ℝ} (hγ₂ : 0 < γ₂) :
    HasOneSidedDerivAt (hatFirstNeumann γ₂ e) γ₂ (e / γ₂) 0 :=
  hasOneSidedDerivAt_twoPiece hγ₂ (lt_add_one γ₂)
    (fun _ hτ ↦ by simp [hatFirstNeumann_def, hτ.2, hγ₂.ne']; field_simp [hγ₂.ne']; ring)
    (fun _ hτ ↦ by simp [hatFirstNeumann_def, hτ.1.not_ge, hγ₂.ne'])

/-- One-sided derivatives of `hatMidNeumann` at `γ₁`. -/
theorem hasOneSidedDerivAt_hatMidNeumann_left {L γ₁ γ₂ e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    HasOneSidedDerivAt (hatMidNeumann γ₁ γ₂ e₁ e₂) γ₁ 0 ((e₂ - e₁) / (γ₂ - γ₁)) :=
  hasOneSidedDerivAt_of_eqOn_Icc hgeom.γ₁_pos hgeom.γ₁_lt_γ₂
    (fun _ hτ ↦ by simp [hatMidNeumann_def, hτ.2])
    (eqOn_Icc_of_Ioc _ _ γ₁ γ₂ (by simp) fun _ hτ ↦ by
      simp [hatMidNeumann_def, hτ.1.not_ge, hτ.2]; field_simp [hgeom.γ₂_sub_γ₁_pos.ne']; ring)

/-- One-sided derivatives of `hatMidNeumann` at `γ₂`. -/
theorem hasOneSidedDerivAt_hatMidNeumann_right {L γ₁ γ₂ e₁ e₂ : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    HasOneSidedDerivAt (hatMidNeumann γ₁ γ₂ e₁ e₂) γ₂ ((e₂ - e₁) / (γ₂ - γ₁)) 0 :=
  hasOneSidedDerivAt_mid_right hgeom (by simp [hatMidNeumann_def])
    (by simp [hatMidNeumann_def, hgeom.γ₁_lt_γ₂.not_ge, hgeom.γ₂_sub_γ₁_pos.ne'])
    (fun _ hτ ↦ by simp [hatMidNeumann_def, hτ.1.not_ge, hτ.2.le])
    (fun _ hτ ↦ by simp [hatMidNeumann_def, (hgeom.γ₁_lt_γ₂.trans hτ.1).not_ge, hτ.1.not_ge])

/-- One-sided derivatives of `hatLastNeumann` at `γ₁`. -/
theorem hasOneSidedDerivAt_hatLastNeumann {L γ₁ e : ℝ} (hγ₁ : 0 < γ₁) (hL : γ₁ < L) :
    HasOneSidedDerivAt (hatLastNeumann L γ₁ e) γ₁ 0 (-e / (L - γ₁)) :=
  hasOneSidedDerivAt_twoPiece hγ₁ hL (fun _ hτ ↦ by simp [hatLastNeumann_def, hτ.2])
    (fun _ hτ ↦ by simp [hatLastNeumann_def, hτ.1.not_ge]; field_simp [(sub_pos.mpr hL).ne']; ring)

private lemma solvesOnIoo_congr {ν : ℝ} {f g u v : ℝ → ℝ} {a b : ℝ}
    (hfg : Set.EqOn f g (Set.Ioo a b)) (huv : Set.EqOn u v (Set.Icc a b))
    (hv : SolvesOnIoo ν g v a b) : SolvesOnIoo ν f u a b := by
  rw [solvesOnIoo_iff] at hv ⊢; rcases hv with ⟨hcv, v', v'', hv'⟩
  refine ⟨hcv.congr huv, v', v'', fun τ hτ ↦ ⟨(hv' τ hτ).1.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun _ hx ↦ huv hx),
    (hv' τ hτ).2.1, (hv' τ hτ).2.2.trans (hfg hτ).symm⟩⟩

private lemma solvesOnIoo_Icc {ν : ℝ} {u : ℝ → ℝ} (a b m q : ℝ)
    (hu : ∀ τ ∈ Set.Icc a b, u τ = m * τ + q) : SolvesOnIoo ν (fun _ ↦ 0) u a b := by
  refine solvesOnIoo_congr (fun _ _ ↦ rfl) hu ?_; rw [solvesOnIoo_iff]
  exact ⟨by fun_prop, fun _ ↦ m, fun _ ↦ 0, fun τ _ ↦
    ⟨by simpa using ((hasDerivAt_id τ).const_mul m).add_const q, hasDerivAt_const τ m, mul_zero _⟩⟩

private lemma solvesOnIoo_Ioc {ν : ℝ} {u : ℝ → ℝ} (γ L m q : ℝ) (hγ : u γ = m * γ + q)
    (hR : ∀ τ ∈ Set.Ioc γ L, u τ = m * τ + q) : SolvesOnIoo ν (fun _ ↦ 0) u γ L :=
  solvesOnIoo_Icc γ L m q (eqOn_Icc_of_Ioc u _ γ L hγ hR)

private lemma solvesOnIoo_right_dir {ν : ℝ} {u : ℝ → ℝ} (e γ L : ℝ) (hγL : L - γ ≠ 0)
    (hγ : u γ = e) (hR : ∀ τ ∈ Set.Ioc γ L, u τ = e * (L - τ) / (L - γ)) :
    SolvesOnIoo ν (fun _ ↦ 0) u γ L :=
  solvesOnIoo_Ioc γ L (-e / (L - γ)) (e * L / (L - γ))
    (by rw [hγ]; field_simp [hγL]; ring) (fun τ hτ ↦ by rw [hR τ hτ]; field_simp [hγL]; ring)

private lemma solvesOnIoo_mid_lin {ν : ℝ} {u : ℝ → ℝ} (e₁ e₂ γ₁ γ₂ : ℝ) (h12 : γ₂ - γ₁ ≠ 0)
    (h1 : u γ₁ = e₁) (hM : ∀ τ ∈ Set.Ioc γ₁ γ₂, u τ = (e₁ * (γ₂ - τ) + e₂ * (τ - γ₁)) / (γ₂ - γ₁)) :
    SolvesOnIoo ν (fun _ ↦ 0) u γ₁ γ₂ :=
  solvesOnIoo_Ioc γ₁ γ₂ ((e₂ - e₁) / (γ₂ - γ₁)) ((e₁ * γ₂ - e₂ * γ₁) / (γ₂ - γ₁))
    (by rw [h1]; field_simp [h12]; ring) (fun τ hτ ↦ by rw [hM τ hτ]; field_simp [h12]; ring)

private lemma hasDerivWithinAt_Ici_zero_of_const {v : ℝ → ℝ} {b : ℝ} (c : ℝ) (hb : 0 < b)
    (hconst : ∀ τ ∈ Set.Ico 0 b, v τ = c) : HasDerivWithinAt v 0 (Set.Ici 0) 0 :=
  (hasDerivWithinAt_const 0 (Set.Ici 0) c).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (inter_mem_nhdsWithin _ (Iio_mem_nhds hb)) fun _ h ↦ hconst _ ⟨h.1, h.2⟩)
    (hconst 0 ⟨le_rfl, hb⟩)

private lemma hasDerivWithinAt_Iic_zero_of_const {v : ℝ → ℝ} {a L : ℝ} (c : ℝ) (ha : a < L)
    (hconst : ∀ τ ∈ Set.Ioc a L, v τ = c) : HasDerivWithinAt v 0 (Set.Iic L) L :=
  (hasDerivWithinAt_const L (Set.Iic L) c).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (inter_mem_nhdsWithin _ (Ioi_mem_nhds ha)) fun _ h ↦ hconst _ ⟨h.2, h.1⟩)
    (hconst L ⟨ha, le_rfl⟩)

/-- `hatFirstDirichlet L γ₂ e` solves the homogeneous 1D Dirichlet fracture equation on `F_0`. -/
theorem solvesFracture1D_hatFirstDirichlet {N : ℕ} {L γ₁ γ₂ ν e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hj : j.val = 0) :
    SolvesFracture1D .dirichlet N L γ₁ γ₂ ν (fun _ ↦ 0) (hatFirstDirichlet L γ₂ e) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj, ↓reduceIte]
  exact ⟨solvesOnIoo_Icc 0 γ₂ (e / γ₂) 0 fun _ h ↦ by simp [hatFirstDirichlet_def, h.2]; ring,
    solvesOnIoo_right_dir e γ₂ L hgeom.L_sub_γ₂_pos.ne'
      (by simp [hatFirstDirichlet_def, hgeom.γ₂_pos.ne'])
      (fun _ h ↦ by simp [hatFirstDirichlet_def, h.1.not_ge]),
    ⟨_, _, hasOneSidedDerivAt_hatFirstDirichlet hgeom.γ₂_pos hgeom.γ₂_lt_L⟩,
    by simp [hatFirstDirichlet_def, hgeom.γ₂_pos.le],
    by simp [hatFirstDirichlet_def, hgeom.γ₂_lt_L.not_ge]⟩

/-- `hatMidDirichlet L γ₁ γ₂ e₁ e₂` solves the homogeneous 1D Dirichlet fracture equation on an
interior fracture `F_j`. -/
theorem solvesFracture1D_hatMidDirichlet {N : ℕ} {L γ₁ γ₂ ν e₁ e₂ : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    SolvesFracture1D .dirichlet N L γ₁ γ₂ ν (fun _ ↦ 0) (hatMidDirichlet L γ₁ γ₂ e₁ e₂) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj0.ne', ↓reduceIte, hjN.ne]
  have h12 := hgeom.γ₂_sub_γ₁_pos.ne'; have hL2 := hgeom.L_sub_γ₂_pos.ne'
  exact ⟨solvesOnIoo_Icc 0 γ₁ (e₁ / γ₁) 0 fun _ h ↦ by simp [hatMidDirichlet_def, h.2]; ring,
    solvesOnIoo_mid_lin e₁ e₂ γ₁ γ₂ h12 (by simp [hatMidDirichlet_def, hgeom.γ₁_pos.ne'])
      (fun _ h ↦ by simp [hatMidDirichlet_def, h.1.not_ge, h.2]),
    solvesOnIoo_right_dir e₂ γ₂ L hL2 (by simp [hatMidDirichlet_def, hgeom.γ₁_lt_γ₂.not_ge, h12])
      (fun _ h ↦ by simp [hatMidDirichlet_def, (hgeom.γ₁_lt_γ₂.trans h.1).not_ge, h.1.not_ge]),
    ⟨_, _, hasOneSidedDerivAt_hatMidDirichlet_left hgeom⟩,
    ⟨_, _, hasOneSidedDerivAt_hatMidDirichlet_right hgeom⟩,
    by simp [hatMidDirichlet_def, hgeom.γ₁_pos.le],
    by simp [hatMidDirichlet_def, (hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L).not_ge,
      hgeom.γ₂_lt_L.not_ge]⟩

/-- `hatLastDirichlet L γ₁ e` solves the homogeneous 1D Dirichlet fracture equation on
`F_{N-1}`. -/
theorem solvesFracture1D_hatLastDirichlet {N : ℕ} {L γ₁ γ₂ ν e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hj : j.val + 1 = N) :
    SolvesFracture1D .dirichlet N L γ₁ γ₂ ν (fun _ ↦ 0) (hatLastDirichlet L γ₁ e) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; simp only [show j.val ≠ 0 by omega, ↓reduceIte, hj]
  have hγ₁L : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  exact ⟨solvesOnIoo_Icc 0 γ₁ (e / γ₁) 0 fun _ h ↦ by simp [hatLastDirichlet_def, h.2]; ring,
    solvesOnIoo_right_dir e γ₁ L hgeom.L_sub_γ₁_pos.ne'
      (by simp [hatLastDirichlet_def, hgeom.γ₁_pos.ne'])
      (fun _ h ↦ by simp [hatLastDirichlet_def, h.1.not_ge]),
    ⟨_, _, hasOneSidedDerivAt_hatLastDirichlet hgeom.γ₁_pos hγ₁L⟩,
    by simp [hatLastDirichlet_def, hgeom.γ₁_pos.le], by simp [hatLastDirichlet_def, hγ₁L.not_ge]⟩

/-- `hatFirstNeumann γ₂ e` solves the homogeneous 1D Neumann fracture equation on `F_0`. -/
theorem solvesFracture1D_hatFirstNeumann {N : ℕ} {L γ₁ γ₂ ν e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hj : j.val = 0) :
    SolvesFracture1D .neumann N L γ₁ γ₂ ν (fun _ ↦ 0) (hatFirstNeumann γ₂ e) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj, ↓reduceIte]
  exact ⟨solvesOnIoo_Icc 0 γ₂ (e / γ₂) 0 fun _ h ↦ by simp [hatFirstNeumann_def, h.2]; ring,
    solvesOnIoo_Ioc γ₂ L 0 e (by simp [hatFirstNeumann_def, hgeom.γ₂_pos.ne'])
      (fun _ h ↦ by simp [hatFirstNeumann_def, h.1.not_ge]),
    ⟨_, _, hasOneSidedDerivAt_hatFirstNeumann hgeom.γ₂_pos⟩,
    by simp [hatFirstNeumann_def, hgeom.γ₂_pos.le],
    hasDerivWithinAt_Iic_zero_of_const e hgeom.γ₂_lt_L fun _ h ↦ by simp [hatFirstNeumann_def,
      h.1.not_ge]⟩

/-- `hatMidNeumann γ₁ γ₂ e₁ e₂` solves the homogeneous 1D Neumann fracture equation on an
interior fracture `F_j`. -/
theorem solvesFracture1D_hatMidNeumann {N : ℕ} {L γ₁ γ₂ ν e₁ e₂ : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hj0 : 0 < j.val) (hjN : j.val + 1 < N) :
    SolvesFracture1D .neumann N L γ₁ γ₂ ν (fun _ ↦ 0) (hatMidNeumann γ₁ γ₂ e₁ e₂) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; simp only [hj0.ne', ↓reduceIte, hjN.ne]
  have h12 := hgeom.γ₂_sub_γ₁_pos.ne'
  exact ⟨solvesOnIoo_Icc 0 γ₁ 0 e₁ fun _ h ↦ by simp [hatMidNeumann_def, h.2],
    solvesOnIoo_mid_lin e₁ e₂ γ₁ γ₂ h12 (by simp [hatMidNeumann_def])
      (fun _ h ↦ by simp [hatMidNeumann_def, h.1.not_ge, h.2]),
    solvesOnIoo_Ioc γ₂ L 0 e₂ (by simp [hatMidNeumann_def, hgeom.γ₁_lt_γ₂.not_ge, h12])
      (fun _ h ↦ by simp [hatMidNeumann_def, (hgeom.γ₁_lt_γ₂.trans h.1).not_ge, h.1.not_ge]),
    ⟨_, _, hasOneSidedDerivAt_hatMidNeumann_left hgeom⟩,
    ⟨_, _, hasOneSidedDerivAt_hatMidNeumann_right hgeom⟩,
    hasDerivWithinAt_Ici_zero_of_const e₁ hgeom.γ₁_pos fun _ h ↦ by simp [hatMidNeumann_def,
      h.2.le],
    hasDerivWithinAt_Iic_zero_of_const e₂ hgeom.γ₂_lt_L
      fun _ h ↦ by simp [hatMidNeumann_def, (hgeom.γ₁_lt_γ₂.trans h.1).not_ge, h.1.not_ge]⟩

/-- `hatLastNeumann L γ₁ e` solves the homogeneous 1D Neumann fracture equation on `F_{N-1}`. -/
theorem solvesFracture1D_hatLastNeumann {N : ℕ} {L γ₁ γ₂ ν e : ℝ} {j : Fin N}
    (hN : 2 ≤ N) (hgeom : IsStaircaseGeom L γ₁ γ₂) (hj : j.val + 1 = N) :
    SolvesFracture1D .neumann N L γ₁ γ₂ ν (fun _ ↦ 0) (hatLastNeumann L γ₁ e) j := by
  rw [solvesFracture1D_def]; refine ⟨hN, ?_⟩; simp only [show j.val ≠ 0 by omega, ↓reduceIte, hj]
  have hγ₁L : γ₁ < L := hgeom.γ₁_lt_γ₂.trans hgeom.γ₂_lt_L
  exact ⟨solvesOnIoo_Icc 0 γ₁ 0 e fun _ h ↦ by simp [hatLastNeumann_def, h.2],
    solvesOnIoo_right_dir e γ₁ L hgeom.L_sub_γ₁_pos.ne' (by simp [hatLastNeumann_def])
      (fun _ h ↦ by simp [hatLastNeumann_def, h.1.not_ge]),
    ⟨_, _, hasOneSidedDerivAt_hatLastNeumann hgeom.γ₁_pos hγ₁L⟩,
    hasDerivWithinAt_Ici_zero_of_const e hgeom.γ₁_pos fun _ h ↦ by simp [hatLastNeumann_def,
      h.2.le],
    by simp [hatLastNeumann_def, hγ₁L.not_ge]⟩

/-- Derivative jump of `hatFirstDirichlet` at `γ₂`. -/
theorem derivJump_hatFirstDirichlet {L γ₂ e dL dR : ℝ} (hγ₂ : 0 < γ₂) (hL : γ₂ < L)
    (hd : HasOneSidedDerivAt (hatFirstDirichlet L γ₂ e) γ₂ dL dR) :
    derivJump dL dR = L / (γ₂ * (L - γ₂)) * e := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatFirstDirichlet hγ₂ hL)
  rw [derivJump_def]; field_simp [hγ₂.ne', (sub_pos.mpr hL).ne']; ring

/-- Derivative jump of `hatMidDirichlet` at `γ₁`. -/
theorem derivJump_hatMidDirichlet_left {L γ₁ γ₂ e₁ e₂ dL dR : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hd : HasOneSidedDerivAt (hatMidDirichlet L γ₁ γ₂ e₁ e₂) γ₁ dL dR) :
    derivJump dL dR = γ₂ / (γ₁ * (γ₂ - γ₁)) * e₁ - 1 / (γ₂ - γ₁) * e₂ := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatMidDirichlet_left hgeom)
  rw [derivJump_def]; field_simp [hgeom.γ₁_pos.ne', hgeom.γ₂_sub_γ₁_pos.ne']; ring

/-- Derivative jump of `hatMidDirichlet` at `γ₂`. -/
theorem derivJump_hatMidDirichlet_right {L γ₁ γ₂ e₁ e₂ dL dR : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hd : HasOneSidedDerivAt (hatMidDirichlet L γ₁ γ₂ e₁ e₂) γ₂ dL dR) :
    derivJump dL dR = -(1 / (γ₂ - γ₁)) * e₁ + (L - γ₁) / ((L - γ₂) * (γ₂ - γ₁)) * e₂ := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatMidDirichlet_right hgeom)
  rw [derivJump_def]; field_simp [hgeom.γ₂_sub_γ₁_pos.ne', hgeom.L_sub_γ₂_pos.ne']; ring

/-- Derivative jump of `hatLastDirichlet` at `γ₁`. -/
theorem derivJump_hatLastDirichlet {L γ₁ e dL dR : ℝ} (hγ₁ : 0 < γ₁) (hL : γ₁ < L)
    (hd : HasOneSidedDerivAt (hatLastDirichlet L γ₁ e) γ₁ dL dR) :
    derivJump dL dR = L / (γ₁ * (L - γ₁)) * e := by
  rw [hatLastDirichlet_eq] at hd; exact derivJump_hatFirstDirichlet hγ₁ hL hd

/-- Derivative jump of `hatFirstNeumann` at `γ₂`. -/
theorem derivJump_hatFirstNeumann {γ₂ e dL dR : ℝ} (hγ₂ : 0 < γ₂)
    (hd : HasOneSidedDerivAt (hatFirstNeumann γ₂ e) γ₂ dL dR) : derivJump dL dR = 1 / γ₂ * e := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatFirstNeumann hγ₂)
  rw [derivJump_def]; field_simp [hγ₂.ne']; ring

/-- Derivative jump of `hatMidNeumann` at `γ₁`. -/
theorem derivJump_hatMidNeumann_left {L γ₁ γ₂ e₁ e₂ dL dR : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hd : HasOneSidedDerivAt (hatMidNeumann γ₁ γ₂ e₁ e₂) γ₁ dL dR) :
    derivJump dL dR = 1 / (γ₂ - γ₁) * e₁ - 1 / (γ₂ - γ₁) * e₂ := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatMidNeumann_left hgeom)
  rw [derivJump_def]; field_simp [hgeom.γ₂_sub_γ₁_pos.ne']; ring

/-- Derivative jump of `hatMidNeumann` at `γ₂`. -/
theorem derivJump_hatMidNeumann_right {L γ₁ γ₂ e₁ e₂ dL dR : ℝ} (hgeom : IsStaircaseGeom L γ₁ γ₂)
    (hd : HasOneSidedDerivAt (hatMidNeumann γ₁ γ₂ e₁ e₂) γ₂ dL dR) :
    derivJump dL dR = -(1 / (γ₂ - γ₁)) * e₁ + 1 / (γ₂ - γ₁) * e₂ := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatMidNeumann_right hgeom)
  rw [derivJump_def]; field_simp [hgeom.γ₂_sub_γ₁_pos.ne']; ring

/-- Derivative jump of `hatLastNeumann` at `γ₁`. -/
theorem derivJump_hatLastNeumann {L γ₁ e dL dR : ℝ} (hγ₁ : 0 < γ₁) (hL : γ₁ < L)
    (hd : HasOneSidedDerivAt (hatLastNeumann L γ₁ e) γ₁ dL dR) :
    derivJump dL dR = 1 / (L - γ₁) * e := by
  obtain ⟨rfl, rfl⟩ := hasOneSidedDerivAt_unique hd (hasOneSidedDerivAt_hatLastNeumann hγ₁ hL)
  rw [derivJump_def]; field_simp [(sub_pos.mpr hL).ne']; ring

/-- Unconditional non-vacuity witness for `Is1DDFNSolution`: a nontrivial two-fracture Dirichlet
solution with heterogeneous diffusion coefficients `ν = ![5, 8]`, nonzero source `f₁`, and
conormal flux balance `5 * 4 + 8 * (-5 / 2) = 0`. -/
theorem exists_nontrivial_is1DDFNSolution :
    ∃ (L γ₁ γ₂ : ℝ) (ν : Fin 2 → ℝ) (f u : Fin 2 → ℝ → ℝ),
      Is1DDFNSolution .dirichlet 2 L γ₁ γ₂ ν f u ∧ (∀ j, 0 < ν j) ∧ u 0 γ₂ ≠ 0 := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (1 / 2) := by rw [isStaircaseGeom_iff]; norm_num
  let ν : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 5 else 8
  let f : Fin 2 → ℝ → ℝ := fun j τ ↦ if j.val = 0 then 0 else if τ ≤ 1 / 3 then 336 else 0
  let p : ℝ → ℝ := fun τ ↦ 10 * τ - 21 * (τ * τ)
  let q : ℝ → ℝ := fun τ ↦ (-3 / 2 : ℝ) * τ + 3 / 2
  let u₁ : ℝ → ℝ := fun τ ↦ if τ ≤ 1 / 3 then p τ else q τ
  let u : Fin 2 → ℝ → ℝ := fun j ↦ if j.val = 0 then hatFirstDirichlet 1 (1 / 2) 1 else u₁
  have hu1L : Set.EqOn u₁ p (Set.Icc 0 (1 / 3)) :=
    fun _ h ↦ ite_eq_left_iff.mpr fun hc ↦ absurd h.2 hc
  have hu1R : Set.EqOn u₁ q (Set.Icc (1 / 3) 1) := eqOn_Icc_of_Ioc u₁ q (1 / 3) 1
    (by simp [u₁, p, q]; norm_num) fun _ h ↦ ite_eq_right_iff.mpr fun hc ↦ absurd hc h.1.not_ge
  have hpD (τ : ℝ) : HasDerivAt p (10 - 42 * τ) τ := (((hasDerivAt_id τ).const_mul 10).sub
    (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).const_mul 21)).congr_deriv (by dsimp only [id]; ring)
  have hval : u₁ (1 / 3) = 1 := by simp [u₁, p]; norm_num
  have hd1 : HasOneSidedDerivAt u₁ (1 / 3) (-4) (-3 / 2) := (hasOneSidedDerivAt_iff _ _ _ _).mpr
    ⟨((hpD (1 / 3)).congr_deriv (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num)))
        fun _ h ↦ hu1L ⟨h.2.le, h.1⟩) (by rw [hval]; norm_num),
    ((by simpa [q] using ((hasDerivAt_id (1 / 3 : ℝ)).const_mul (-3 / 2)).add_const (3 / 2) :
        HasDerivAt q (-3 / 2) (1 / 3)).hasDerivWithinAt).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num)))
        fun _ h ↦ hu1R ⟨h.1, h.2.le⟩) (by rw [hval]; norm_num)⟩
  refine ⟨1, 1 / 3, 1 / 2, ν, f, u, ?_, fun j ↦ by rcases j with ⟨_ | _ | k, hk⟩ <;> simp [ν],
    by simp [u, hatFirstDirichlet_def]⟩
  rw [is1DDFNSolution_def]; refine ⟨hgeom, by norm_num, fun j ↦ ?_, fun m ↦ ?_⟩
  · rcases j with ⟨_ | _ | k, hj⟩
    · simpa [ν, f, u] using solvesFracture1D_hatFirstDirichlet (by norm_num) hgeom rfl
    · rw [solvesFracture1D_def]; refine ⟨by norm_num, ?_⟩; simp only [ν, f, u, ↓reduceIte]
      refine ⟨(solvesOnIoo_iff _ _ _ _ _).mpr ⟨ContinuousOn.congr (by fun_prop) hu1L,
        fun τ ↦ 10 - 42 * τ, fun _ ↦ -42, fun τ hτ ↦ ⟨(hpD τ).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun _ hx ↦ hu1L hx),
          by simpa using (hasDerivAt_const τ (10 : ℝ)).fun_sub ((hasDerivAt_id τ).const_mul 42),
          by simp only [hτ.2.le, ↓reduceIte]; norm_num⟩⟩,
        solvesOnIoo_congr (fun _ hτ ↦ by simp only [hτ.1.not_ge, ↓reduceIte, ite_self]) hu1R
          (solvesOnIoo_Icc (1 / 3) 1 (-3 / 2) (3 / 2) fun _ _ ↦ rfl),
        ⟨_, _, hd1⟩, by simp [u₁, p], by simp [u₁, p, q]; norm_num⟩
    · exfalso; omega
  · rcases m with ⟨_ | m, hm⟩ <;>
      [exact ⟨by simpa [u, hatFirstDirichlet_def] using hval.symm, _, _, _, _,
        hasOneSidedDerivAt_hatFirstDirichlet (L := 1) (e := 1) (by norm_num) (by norm_num),
        hd1, by simp only [ν, derivJump_def]; norm_num⟩; (exfalso; omega)]

private lemma exists_nontrivial_is1DOSMStep_aux {bc : BoundaryKind} {eP0 eP1 eN0 eN1 : ℝ → ℝ}
    {a0 b0 a1 b1 c0 d0 c1 d1 : ℝ}
    (h0 : SolvesFracture1D bc 2 1 (1 / 3) (2 / 3) 1 (fun _ ↦ 0) eN0 ⟨0, by norm_num⟩)
    (h1 : SolvesFracture1D bc 2 1 (1 / 3) (2 / 3) 1 (fun _ ↦ 0) eN1 ⟨1, by norm_num⟩)
    (hd0P : HasOneSidedDerivAt eP0 (2 / 3) a0 b0) (hd1P : HasOneSidedDerivAt eP1 (1 / 3) a1 b1)
    (hd0N : HasOneSidedDerivAt eN0 (2 / 3) c0 d0) (hd1N : HasOneSidedDerivAt eN1 (1 / 3) c1 d1)
    (eq1 : derivJump c0 d0 + eN0 (2 / 3) = -derivJump a1 b1 + eP1 (1 / 3))
    (eq2 : derivJump c1 d1 + eN1 (1 / 3) = -derivJump a0 b0 + eP0 (2 / 3))
    (hneP : eP0 (2 / 3) ≠ 0) (hneN : eN0 (2 / 3) ≠ 0) :
    ∃ (L γ₁ γ₂ p : ℝ) (ePrev eNext : Fin 2 → ℝ → ℝ), Is1DOSMStep bc 2 L γ₁ γ₂ (fun _ ↦ 1)
      (fun _ _ ↦ 0) ePrev eNext (fun _ ↦ p) (fun _ ↦ p) ∧ 0 < p ∧ ePrev 0 γ₂ ≠ 0 ∧
        eNext 0 γ₂ ≠ 0 := by
  refine ⟨1, 1 / 3, 2 / 3, 1, (fun j ↦ if j.val = 0 then eP0 else eP1),
    (fun j ↦ if j.val = 0 then eN0 else eN1), ?_, by norm_num, hneP, hneN⟩
  rw [is1DOSMStep_def]
  refine ⟨by rw [isStaircaseGeom_iff]; norm_num, by norm_num,
    fun j ↦ by rcases j with ⟨_ | _ | k, hj⟩ <;> [exact h0; exact h1; (exfalso; omega)],
    fun m ↦ by rcases m with ⟨_ | m, hm⟩ <;>
      [exact ⟨c0, d0, a1, b1, hd0N, hd1P, by simpa using eq1⟩; (exfalso; omega)],
    fun m ↦ by rcases m with ⟨_ | m, hm⟩ <;>
      [exact ⟨c1, d1, a0, b0, hd1N, hd0P, by simpa using eq2⟩; (exfalso; omega)]⟩

/-- Unconditional non-vacuity witness for `Is1DOSMStep` under both Dirichlet and Neumann
boundary conditions. -/
theorem exists_nontrivial_is1DOSMStep :
    ∀ bc : BoundaryKind, ∃ (L γ₁ γ₂ p : ℝ) (ePrev eNext : Fin 2 → ℝ → ℝ),
      Is1DOSMStep bc 2 L γ₁ γ₂ (fun _ ↦ 1) (fun _ _ ↦ 0) ePrev eNext
        (fun _ ↦ p) (fun _ ↦ p) ∧ 0 < p ∧ ePrev 0 γ₂ ≠ 0 ∧ eNext 0 γ₂ ≠ 0 := by
  intro bc; have hgeom : IsStaircaseGeom 1 (1 / 3) (2 / 3) := by rw [isStaircaseGeom_iff]; norm_num
  obtain ⟨h13, h23, h13_1, h23_1⟩ :
      (0 : ℝ) < 1 / 3 ∧ (0 : ℝ) < 2 / 3 ∧ (1 / 3 : ℝ) < 1 ∧ (2 / 3 : ℝ) < 1 := by norm_num
  cases bc
  · let fD (e : ℝ) := hasOneSidedDerivAt_hatFirstDirichlet (L := 1) (e := e) h23 h23_1
    let lD (e : ℝ) := hasOneSidedDerivAt_hatLastDirichlet (L := 1) (e := e) h13 h13_1
    refine exists_nontrivial_is1DOSMStep_aux (solvesFracture1D_hatFirstDirichlet (by norm_num)
      hgeom rfl) (solvesFracture1D_hatLastDirichlet (by norm_num) hgeom rfl) (fD 1) (lD 1)
      (fD (-7 / 11)) (lD (-7 / 11)) ?_ ?_ (by simp [hatFirstDirichlet_def])
      (by simp [hatFirstDirichlet_def]) <;>
    · simp only [derivJump_def, hatFirstDirichlet_def, hatLastDirichlet_def]; norm_num
  · let fN (e : ℝ) := hasOneSidedDerivAt_hatFirstNeumann (e := e) h23
    let lN (e : ℝ) := hasOneSidedDerivAt_hatLastNeumann (L := 1) (e := e) h13 h13_1
    refine exists_nontrivial_is1DOSMStep_aux (solvesFracture1D_hatFirstNeumann (by norm_num)
      hgeom rfl) (solvesFracture1D_hatLastNeumann (by norm_num) hgeom rfl) (fN 1) (lN 1)
      (fN (-1 / 5)) (lN (-1 / 5)) ?_ ?_ (by simp [hatFirstNeumann_def])
      (by simp [hatFirstNeumann_def]) <;>
    · simp only [derivJump_def, hatFirstNeumann_def, hatLastNeumann_def]; norm_num

end

end Papers.arxiv_2211_12098
