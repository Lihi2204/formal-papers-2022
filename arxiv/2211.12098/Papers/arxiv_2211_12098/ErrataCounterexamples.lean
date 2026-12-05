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

public import «Papers».arxiv_2211_12098.OneDimRecurrence
public import «Papers».arxiv_2211_12098.TwoDimProfiles

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Source Discrepancy Counterexamples and Sharp Repairs

Compiling counterexamples on genuine fracture-network carriers demonstrating three mathematical
discrepancies in `Vanzan_mini06.tex` (`arXiv:2211.12098`),
together with verification that the corrected definitions in `OneDimModel`, `OneDimRecurrence`,
`TwoDimProfiles`, and `TwoDimRecurrence` satisfy the true physical and mathematical identities.

## Main declarations

- **Conormal flux jump and OSM fixed-point transmission (`\eqref{eq:flux_condition}`, line 129;
  `\eqref{eq:OSM}`–`\eqref{eq:OSM_2}`, lines 137–138, 144–145)**:
  `erratum_unweighted_flux_jump_counterexample` (a full coupled `Is1DDFNSolution .dirichlet`
  two-fracture solution with `ν = ![5, 8]`, nonzero source `f₁`, and continuous traces satisfying
  conormal balance `ν 0 * [[∂u₀/∂τ₀]] + ν 1 * [[∂u₁/∂τ₁]] = 0` violates the unweighted jump
  condition `[[∂u₀/∂τ₀]] + [[∂u₁/∂τ₁]] = 0`) and
  `erratum_unweighted_osm_fixed_point_counterexample` (the same solution is an `Is1DOSMStep`
  fixed point for positive `sMinus = sPlus = fun _ ↦ 1`, while violating both unweighted OSM
  fixed-point transmission equations).
- **Neumann boundary coupling entry `\widetilde{d}_2` (line 231)**:
  `erratum_neumann_d2_counterexample` (for the paper's benchmark parameters
  `L = 1, γ₁ = 1/5, γ₂ = 3/5`, `hatFirstNeumann (3/5) 1` satisfies `SolvesFracture1D .neumann`,
  its true derivative jump at `γ₂` is `1 / γ₂`, and `neumannN 2 L γ₁ γ₂ p ⟨1, _⟩ ⟨0, _⟩`
  equals `p - 1 / γ₂`, which differs from the printed `p - 1 / (L - γ₂)` for every `p`).
- **2D Dirichlet block `F_2` and wavenumber scaling `\omega_k = k \pi / L` (lines 330–344)**:
  `erratum_2d_block_coth_vs_sinh_counterexample` (for an interior mode-`k` Dirichlet profile
  `sinhMidDirichlet L γ₁ γ₂ ω_k 0 1` solving `SolvesModeFracture1D .dirichlet 3`, the true
  `(1, 2)` coupling coefficient of `e₂` in `[[∂_{τ₁} e_j]]` at `γ₁` is `-ω_k / sinh(...)`,
  differing from both `-1 / coth(...)` and `-(ω_k / coth(...))` at `(L, γ₁, γ₂, k) =
  (1, 1/4, 3/4, 4/π)`) and `erratum_2d_unscaled_block_blowup` (without the `\omega_k`
  prefactor, `p + coth(ω_k γ₂) + coth(ω_k (L - γ₂))` diverges as `k → 0⁺` instead of recovering
  the 1D block `dirichletM`, in contrast to `tendsto_dirichletM2D_zero`).

## Source correspondence

- `Vanzan_mini06.tex`, line 129 (`\eqref{eq:flux_condition}`), line 231 (`\widetilde{d}_j`),
  lines 330–344 (`F_1, F_2, F_4, a, b, c, d_j`).
-/

public section

namespace Papers.arxiv_2211_12098

noncomputable section

open Filter Set Topology

/-! ### 1. Conormal Flux Balance at Trace Interfaces (`Vanzan_mini06.tex`, line 129) -/

/-- Counterexample to the unweighted derivative-jump condition
`[[∂u₁/∂τ₁]] + [[∂u₂/∂τ₂]] = 0` (`Vanzan_mini06.tex`, line 129) when diffusion coefficients
differ (`ν 0 = 5`, `ν 1 = 8`): on the staircase geometry `(L, γ₁, γ₂) = (1, 1/3, 1/2)`, there
exists a full coupled two-fracture `Is1DDFNSolution .dirichlet 2 L γ₁ γ₂ ν f u` (including PDEs,
Dirichlet boundary conditions, and trace continuity `u 0 γ₂ = u 1 γ₁ = 1`) satisfying conormal
flux balance `5 * 4 + 8 * (-5/2) = 0`, yet `[[∂u₀/∂τ₀]] + [[∂u₁/∂τ₁]] = 3/2 ≠ 0`. -/
theorem erratum_unweighted_flux_jump_counterexample :
    ∃ (L γ₁ γ₂ : ℝ) (ν : Fin 2 → ℝ) (f u : Fin 2 → ℝ → ℝ) (dL₁ dR₁ dL₂ dR₂ : ℝ),
      Is1DDFNSolution .dirichlet 2 L γ₁ γ₂ ν f u ∧
      0 < ν 0 ∧ 0 < ν 1 ∧
      u 0 γ₂ = u 1 γ₁ ∧ u 0 γ₂ ≠ 0 ∧
      HasOneSidedDerivAt (u 0) γ₂ dL₁ dR₁ ∧
      HasOneSidedDerivAt (u 1) γ₁ dL₂ dR₂ ∧
      ν 0 * derivJump dL₁ dR₁ + ν 1 * derivJump dL₂ dR₂ = 0 ∧
      derivJump dL₁ dR₁ + derivJump dL₂ dR₂ ≠ 0 := by
  have hgeom : IsStaircaseGeom 1 (1 / 3) (1 / 2) :=
    (isStaircaseGeom_iff 1 (1 / 3) (1 / 2)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  let ν : Fin 2 → ℝ := fun j ↦ if j.val = 0 then 5 else 8
  let f : Fin 2 → ℝ → ℝ := fun j τ ↦ if j.val = 0 then 0 else if τ ≤ 1 / 3 then 336 else 0
  let u₁ : ℝ → ℝ := fun τ ↦
    hatLastDirichlet 1 (1 / 3) 1 τ + 21 * (if τ ≤ 1 / 3 then τ * (1 / 3 - τ) else 0)
  let u : Fin 2 → ℝ → ℝ := fun j ↦ if j.val = 0 then hatFirstDirichlet 1 (1 / 2) 1 else u₁
  have hu1L : Set.EqOn u₁ (fun τ ↦ 10 * τ - 21 * (τ * τ)) (Set.Icc 0 (1 / 3)) :=
    fun τ hτ ↦ by simp only [u₁, hatLastDirichlet_def, hτ.2, ↓reduceIte]; ring
  have hu1R : Set.EqOn u₁ (fun τ ↦ (-3 / 2 : ℝ) * τ + 3 / 2) (Set.Icc (1 / 3) 1) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hlt
    · simp [u₁, hatLastDirichlet_def]; norm_num
    · dsimp only [u₁]; rw [hatLastDirichlet_def]; split_ifs <;> [linarith; ring]
  have hquad : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ 10 * t - 21 * (t * t)) (10 - 42 * τ) τ := fun τ ↦
    (((hasDerivAt_id τ).const_mul 10).sub (((hasDerivAt_id τ).mul (hasDerivAt_id τ)).const_mul
      21)).congr_deriv (by dsimp only [id]; ring)
  have hdR : HasDerivAt (fun τ : ℝ ↦ (-3 / 2 : ℝ) * τ + 3 / 2) (-3 / 2) (1 / 3) := by
    simpa using ((hasDerivAt_id (1 / 3 : ℝ)).const_mul (-3 / 2)).add_const (3 / 2)
  have hd0 : HasOneSidedDerivAt (u 0) (1 / 2) 2 (-2) := by
    have h := hasOneSidedDerivAt_hatFirstDirichlet (L := 1) (γ₂ := 1 / 2) (e := 1)
      (by norm_num) (by norm_num)
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num,
      show -(1 : ℝ) / (1 - 1 / 2) = -2 by norm_num] at h
    simpa [u] using h
  have hd1 : HasOneSidedDerivAt u₁ (1 / 3) (-4) (-3 / 2) := by
    rw [hasOneSidedDerivAt_iff]
    have hval : u₁ (1 / 3) = 1 := by simp [u₁, hatLastDirichlet_def]
    exact ⟨((hquad (1 / 3)).congr_deriv (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (inter_mem_nhdsWithin _ (Ioi_mem_nhds (by norm_num)))
          fun τ hτ ↦ hu1L ⟨hτ.2.le, hτ.1⟩) (by rw [hval]; norm_num),
      hdR.hasDerivWithinAt.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
        (inter_mem_nhdsWithin _ (Iio_mem_nhds (by norm_num))) fun τ hτ ↦ hu1R ⟨hτ.1, hτ.2.le⟩)
        (by rw [hval]; norm_num)⟩
  have hd1' : HasOneSidedDerivAt (u 1) (1 / 3) (-4) (-3 / 2) := by simpa [u] using hd1
  have hsol : Is1DDFNSolution .dirichlet 2 1 (1 / 3) (1 / 2) ν f u := by
    rw [is1DDFNSolution_def]; refine ⟨hgeom, by norm_num, fun j ↦ ?_, fun m ↦ ?_⟩
    · rcases j with ⟨_ | _ | k, hj⟩
      · simpa [ν, f, u] using solvesFracture1D_hatFirstDirichlet (by norm_num) hgeom rfl
      · rw [solvesFracture1D_def]; refine ⟨by norm_num, ?_⟩; simp only [ν, f, u, ↓reduceIte]
        refine ⟨(solvesOnIoo_iff _ _ _ _ _).mpr ⟨(by fun_prop :
            ContinuousOn (fun τ : ℝ ↦ 10 * τ - 21 * (τ * τ)) (Set.Icc 0 (1 / 3))).congr hu1L,
          fun τ ↦ 10 - 42 * τ, fun _ ↦ -42, fun τ hτ ↦ ?_⟩,
          (solvesOnIoo_iff _ _ _ _ _).mpr ⟨(by fun_prop :
            ContinuousOn (fun τ : ℝ ↦ (-3 / 2 : ℝ) * τ + 3 / 2) (Set.Icc (1 / 3) 1)).congr hu1R,
          fun _ ↦ -3 / 2, fun _ ↦ 0, fun τ hτ ↦ ?_⟩,
          ⟨_, _, hd1⟩, by simp [u₁, hatLastDirichlet_def],
          by simp [u₁, hatLastDirichlet_def]; norm_num⟩
        · exact ⟨(hquad τ).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun _ hx ↦ hu1L hx),
            ((hasDerivAt_const τ (10 : ℝ)).sub ((hasDerivAt_id τ).const_mul 42)).congr_deriv
              (by ring), by simp only [hτ.2.le, ↓reduceIte]; norm_num⟩
        · exact ⟨(((hasDerivAt_id τ).const_mul (-3 / 2)).add_const (3 / 2)).congr_of_eventuallyEq
              (Filter.eventuallyEq_of_mem (Icc_mem_nhds hτ.1 hτ.2) fun _ hx ↦ hu1R hx)
              |>.congr_deriv (by ring),
            hasDerivAt_const τ (-3 / 2), by simp only [hτ.1.not_ge, ↓reduceIte]; norm_num⟩
      · exfalso; omega
    · rcases m with ⟨_ | m, hm⟩
      · exact ⟨by simp [u, u₁, hatFirstDirichlet_def, hatLastDirichlet_def],
          2, -2, -4, -3 / 2, hd0, hd1', by simp only [ν, derivJump_def]; norm_num⟩
      · exfalso; omega
  refine ⟨1, 1 / 3, 1 / 2, ν, f, u, 2, -2, -4, -3 / 2, hsol,
    by norm_num [ν], by norm_num [ν],
    by simp [u, u₁, hatFirstDirichlet_def, hatLastDirichlet_def],
    by simp [u, hatFirstDirichlet_def],
    hd0, hd1',
    by simp only [ν, derivJump_def]; norm_num,
    by simp only [derivJump_def]; norm_num⟩

/-- Counterexample to the unweighted 1D OSM fixed-point transmission conditions when diffusion
coefficients differ: the coupled two-fracture `Is1DDFNSolution .dirichlet` solution from
`erratum_unweighted_flux_jump_counterexample` is a fixed point of `Is1DOSMStep .dirichlet` for
positive Robin parameters `sMinus = sPlus = fun _ ↦ 1`, yet violates both unweighted OSM
fixed-point transmission equations. -/
theorem erratum_unweighted_osm_fixed_point_counterexample :
    ∃ (L γ₁ γ₂ : ℝ) (ν : Fin 2 → ℝ) (f u : Fin 2 → ℝ → ℝ)
      (sMinus sPlus : Fin 1 → ℝ) (dL₁ dR₁ dL₂ dR₂ : ℝ),
      Is1DDFNSolution .dirichlet 2 L γ₁ γ₂ ν f u ∧
      0 < ν 0 ∧ 0 < ν 1 ∧ 0 < sMinus 0 ∧ 0 < sPlus 0 ∧
      Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν f u u sMinus sPlus ∧
      HasOneSidedDerivAt (u 0) γ₂ dL₁ dR₁ ∧
      HasOneSidedDerivAt (u 1) γ₁ dL₂ dR₂ ∧
      derivJump dL₁ dR₁ + sMinus 0 * u 0 γ₂ ≠ -derivJump dL₂ dR₂ + sMinus 0 * u 1 γ₁ ∧
      derivJump dL₂ dR₂ + sPlus 0 * u 1 γ₁ ≠ -derivJump dL₁ dR₁ + sPlus 0 * u 0 γ₂ := by
  obtain ⟨L, γ₁, γ₂, ν, f, u, dL₁, dR₁, dL₂, dR₂, hsol, hν₀, hν₁, hcont, _, hd₀, hd₁, _, hne⟩ :=
    erratum_unweighted_flux_jump_counterexample
  let sMinus : Fin 1 → ℝ := fun _ ↦ 1
  let sPlus : Fin 1 → ℝ := fun _ ↦ 1
  have hstep : Is1DOSMStep .dirichlet 2 L γ₁ γ₂ ν f u u sMinus sPlus :=
    (is1DDFNSolution_iff_is1DOSMStep_self (bc := .dirichlet) (N := 2) (L := L) (γ₁ := γ₁)
      (γ₂ := γ₂) (ν := ν) (f := f) (u := u) (sMinus := sMinus) (sPlus := sPlus)
      (fun _ ↦ by change (1 : ℝ) + 1 ≠ 0; norm_num)).mp hsol
  refine ⟨L, γ₁, γ₂, ν, f, u, sMinus, sPlus, dL₁, dR₁, dL₂, dR₂, hsol, hν₀, hν₁,
    zero_lt_one, zero_lt_one, hstep, hd₀, hd₁, ?_, ?_⟩
  · intro h
    apply hne
    rw [hcont] at h
    linarith
  · intro h
    apply hne
    rw [hcont] at h
    linarith

/-! ### 2. First-Trace Neumann Coupling Coefficient `\widetilde{d}_2`
(`Vanzan_mini06.tex`, line 231) -/

/-- Counterexample to the printed Neumann coupling formula
`\widetilde{d}_j := p - 1 / (L - \gamma_j)` for `j = 2` (`Vanzan_mini06.tex`, line 231): under the
paper's benchmark parameters `L = 1, γ₁ = 1/5, γ₂ = 3/5`, `IsStaircaseGeom 1 (1/5) (3/5)` holds,
`hatFirstNeumann (3/5) 1` solves `SolvesFracture1D .neumann` on `F_0`, its true derivative jump at
`γ₂ = 3/5` equals `1 / γ₂ = 5/3`, and for every `p : ℝ` the `(1, 0)` coupling entry
`neumannN 2 L γ₁ γ₂ p ⟨1, _⟩ ⟨0, _⟩` equals `p - 1 / γ₂ ≠ p - 1 / (L - γ₂)`. -/
theorem erratum_neumann_d2_counterexample :
    ∃ (L γ₁ γ₂ : ℝ) (dL dR : ℝ),
      IsStaircaseGeom L γ₁ γ₂ ∧
      SolvesFracture1D .neumann 2 L γ₁ γ₂ 1 (fun _ ↦ 0)
        (hatFirstNeumann γ₂ 1) ⟨0, by norm_num⟩ ∧
      HasOneSidedDerivAt (hatFirstNeumann γ₂ 1) γ₂ dL dR ∧
      derivJump dL dR = 1 / γ₂ ∧
      ∀ p : ℝ,
        neumannN 2 L γ₁ γ₂ p ⟨1, by norm_num⟩ ⟨0, by norm_num⟩ = p - 1 / γ₂ ∧
        p - 1 / γ₂ ≠ p - 1 / (L - γ₂) := by
  have hgeom : IsStaircaseGeom 1 (1 / 5) (3 / 5) :=
    (isStaircaseGeom_iff 1 (1 / 5) (3 / 5)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  refine ⟨1, 1 / 5, 3 / 5, 1 / (3 / 5), 0, hgeom,
    solvesFracture1D_hatFirstNeumann (by norm_num) hgeom rfl,
    hasOneSidedDerivAt_hatFirstNeumann (by norm_num),
    by rw [derivJump_def]; norm_num, fun p ↦ ⟨?_, by norm_num⟩⟩
  simp [neumannN_def, staircaseBlockOff_def]

/-! ### 3. 2D Dirichlet Block `F_2` Symmetry and Wavenumber Scaling
(`Vanzan_mini06.tex`, lines 330–344) -/

/-- Counterexample to the printed `(1, 2)` entry `-1 / \coth((k \pi / L)(\gamma_2 - \gamma_1))`
of `F_2` (`Vanzan_mini06.tex`, line 331): on the valid staircase geometry
`(L, γ₁, γ₂, k) = (1, 1/4, 3/4, 4 / π)`, the interior fracture solution
`sinhMidDirichlet L γ₁ γ₂ (modeWaveNumber L k) 0 1` satisfies
`SolvesModeFracture1D .dirichlet 3 L γ₁ γ₂ 1 (modeWaveNumber L k)` on `F_1` with true derivative
jump at `γ₁` equal to `-(ω_k / Real.sinh (ω_k * (γ₂ - γ₁)))`, which differs from both
`-1 / Real.coth (...)` and `-(ω_k / Real.coth (...))`, and `-1 / Real.coth (...)` also differs
from `-1 / Real.sinh (...)`. -/
theorem erratum_2d_block_coth_vs_sinh_counterexample :
    ∃ L γ₁ γ₂ k dL dR : ℝ,
      IsStaircaseGeom L γ₁ γ₂ ∧ 0 < k ∧
      SolvesModeFracture1D .dirichlet 3 L γ₁ γ₂ 1 (modeWaveNumber L k)
        (sinhMidDirichlet L γ₁ γ₂ (modeWaveNumber L k) 0 1) ⟨1, by norm_num⟩ ∧
      HasOneSidedDerivAt
        (sinhMidDirichlet L γ₁ γ₂ (modeWaveNumber L k) 0 1) γ₁ dL dR ∧
      derivJump dL dR =
        -(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))) ∧
      -(1 / Real.coth (modeWaveNumber L k * (γ₂ - γ₁))) ≠
        -(1 / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))) ∧
      -(modeWaveNumber L k / Real.coth (modeWaveNumber L k * (γ₂ - γ₁))) ≠
        -(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))) ∧
      -(1 / Real.coth (modeWaveNumber L k * (γ₂ - γ₁))) ≠
        -(modeWaveNumber L k / Real.sinh (modeWaveNumber L k * (γ₂ - γ₁))) := by
  have hgeom : IsStaircaseGeom 1 (1 / 4) (3 / 4) :=
    (isStaircaseGeom_iff 1 (1 / 4) (3 / 4)).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hk : (0 : ℝ) < 4 / Real.pi := by positivity
  have hω_eq : modeWaveNumber 1 (4 / Real.pi) = 4 := by
    rw [modeWaveNumber_def]; field_simp
  have hω : modeWaveNumber 1 (4 / Real.pi) ≠ 0 := by rw [hω_eq]; norm_num
  have hd : HasOneSidedDerivAt
      (sinhMidDirichlet 1 (1 / 4) (3 / 4) (modeWaveNumber 1 (4 / Real.pi)) 0 1) (1 / 4)
      0 (modeWaveNumber 1 (4 / Real.pi) /
        Real.sinh (modeWaveNumber 1 (4 / Real.pi) * (3 / 4 - 1 / 4))) := by
    simpa using hasOneSidedDerivAt_sinhMidDirichlet_left (e₁ := 0) (e₂ := 1) hgeom hω
  have hjump : derivJump 0 (modeWaveNumber 1 (4 / Real.pi) /
      Real.sinh (modeWaveNumber 1 (4 / Real.pi) * (3 / 4 - 1 / 4))) =
      -(modeWaveNumber 1 (4 / Real.pi) /
        Real.sinh (modeWaveNumber 1 (4 / Real.pi) * (3 / 4 - 1 / 4))) := by
    rw [derivJump_sinhMidDirichlet_left hgeom hω hd]; ring
  refine ⟨1, 1 / 4, 3 / 4, 4 / Real.pi, _, _, hgeom, hk,
    solvesModeFracture1D_sinhMidDirichlet (by norm_num) hgeom hω (by norm_num) (by norm_num),
    hd, hjump, ?_, ?_, ?_⟩
  all_goals
    have hu_eq : modeWaveNumber 1 (4 / Real.pi) * (3 / 4 - 1 / 4 : ℝ) = 2 := by
      rw [hω_eq]; norm_num
    have hexp2_lo : (4 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hexp2_hi : Real.exp 2 < 8 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 : ℝ)]
    have hexp_neg2 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hexp_neg2_pos : 0 < Real.exp (-2) := Real.exp_pos (-2)
    have hsinh_ge : (3 : ℝ) / 2 ≤ Real.sinh 2 := by rw [Real.sinh_eq]; linarith
    have hsinh_lt : Real.sinh 2 < 4 := by rw [Real.sinh_eq]; linarith
    have hsinh_pos : 0 < Real.sinh 2 := by linarith
    have hcoth_ne_sinh : -(1 / Real.coth 2) ≠ -(1 / Real.sinh 2) := by
      rw [Real.coth_def]
      intro heq
      have hinv : Real.cosh 2 / Real.sinh 2 = Real.sinh 2 := by
        have h1 : (Real.cosh 2 / Real.sinh 2)⁻¹ = (Real.sinh 2)⁻¹ := by
          simpa [one_div] using neg_inj.mp heq
        exact inv_inj.mp h1
      have hsq : Real.cosh 2 = Real.sinh 2 ^ 2 := by
        rw [div_eq_iff hsinh_pos.ne'] at hinv
        linarith [sq (Real.sinh 2)]
      have hid := Real.cosh_sq_sub_sinh_sq 2
      have h2 : (9 : ℝ) / 4 ≤ Real.sinh 2 ^ 2 := by nlinarith
      have h4 : (81 : ℝ) / 16 ≤ Real.sinh 2 ^ 4 := by nlinarith
      nlinarith
    rw [hu_eq]
  · exact hcoth_ne_sinh
  · rw [hω_eq]
    intro heq
    apply hcoth_ne_sinh
    calc -(1 / Real.coth 2) = -(4 / Real.coth 2) / 4 := by ring
      _ = -(4 / Real.sinh 2) / 4 := by rw [heq]
      _ = -(1 / Real.sinh 2) := by ring
  · rw [hω_eq, Real.coth_def, one_div_div]
    have hcosh_pos : 0 < Real.cosh 2 := Real.cosh_pos 2
    have hlt_cosh : Real.sinh 2 < Real.cosh 2 := by
      have hid := Real.cosh_sq_sub_sinh_sq 2
      nlinarith
    have h1 : Real.sinh 2 / Real.cosh 2 < 1 := (div_lt_one hcosh_pos).mpr hlt_cosh
    have h2 : (1 : ℝ) < 4 / Real.sinh 2 := (one_lt_div hsinh_pos).mpr hsinh_lt
    linarith

/-- Counterexample showing that without the `\omega_k = k \pi / L` prefactor in lines 331–334
of `Vanzan_mini06.tex`, the unscaled expression
`p + \coth(\omega_k \gamma_2) + \coth(\omega_k (L - \gamma_2))` grows without bound as `k → 0⁺`
(`> M` for any prescribed threshold `M`), whereas the corrected 2D block `dirichletM2D` converges
to `dirichletM` as `k → 0` (`k ≠ 0`). -/
theorem erratum_2d_unscaled_block_blowup {L γ₁ γ₂ p M : ℝ}
    (hgeom : IsStaircaseGeom L γ₁ γ₂) :
    ∃ k : ℝ, 0 < k ∧
      M < p + Real.coth (modeWaveNumber L k * γ₂) +
        Real.coth (modeWaveNumber L k * (L - γ₂)) := by
  have hL := hgeom.L_pos; have hγ₂ := hgeom.γ₂_pos; have hL2 := hgeom.L_sub_γ₂_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  let B : ℝ := max 1 (2 * (M - p + 1))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let k : ℝ := L / (Real.pi * γ₂ * B)
  have hk : 0 < k := by positivity
  refine ⟨k, hk, ?_⟩
  have hu₁ : modeWaveNumber L k * γ₂ = 1 / B := by
    rw [modeWaveNumber_def]; dsimp [k]; field_simp
  have hu₂ : 0 < modeWaveNumber L k * (L - γ₂) :=
    mul_pos (modeWaveNumber_pos hL hk) hL2
  have hcoth₂ : 1 < Real.coth (modeWaveNumber L k * (L - γ₂)) := Real.one_lt_coth_of_pos hu₂
  have hle1 : 1 / B ≤ 1 := by
    rw [div_le_one hB]
    exact le_max_left _ _
  have hsinh_le : Real.sinh (1 / B) ≤ 2 * (1 / B) := by
    have hb1 := Real.abs_exp_sub_one_le (x := 1 / B)
      (by rw [abs_of_pos (by positivity)]; exact hle1)
    have hb2 := Real.abs_exp_sub_one_le (x := -(1 / B))
      (by rw [abs_neg, abs_of_pos (by positivity)]; exact hle1)
    rw [abs_le] at hb1 hb2
    rw [abs_of_pos (by positivity)] at hb1
    rw [abs_neg, abs_of_pos (by positivity)] at hb2
    rw [Real.sinh_eq]
    linarith
  have hcoth₁ : B / 2 ≤ Real.coth (1 / B) := by
    rw [Real.coth_def]
    have hcosh : 1 ≤ Real.cosh (1 / B) := Real.one_le_cosh _
    have hsinh_pos : 0 < Real.sinh (1 / B) := Real.sinh_pos_iff.mpr (by positivity)
    rw [le_div_iff₀ hsinh_pos]
    calc B / 2 * Real.sinh (1 / B)
      _ ≤ B / 2 * (2 * (1 / B)) := by gcongr
      _ = 1 := by field_simp
      _ ≤ Real.cosh (1 / B) := hcosh
  rw [hu₁]
  have hMB : 2 * (M - p + 1) ≤ B := le_max_right _ _
  linarith

end

end Papers.arxiv_2211_12098
