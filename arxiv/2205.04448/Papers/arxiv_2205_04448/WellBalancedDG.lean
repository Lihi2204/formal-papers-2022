/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijie Zhang, Yulong Xing, Eirik Endeve,
   "Energy conserving and well-balanced discontinuous Galerkin methods for the Euler-Poisson
   equations in spherical symmetry", arXiv:2205.04448 (staged 2022-05-09 snapshot;
   arxiv_metadata.json absent), https://arxiv.org/abs/2205.04448, DOI:
   https://doi.org/10.1093/mnras/stac1257. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04448.DiscretePoissonAndFlux
public import Papers.arxiv_2205_04448.EquilibriumRecovery
public import Papers.arxiv_2205_04448.LaneEmdenAndEnergy

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Well-Balanced Discontinuous Galerkin Method for Spherical Euler–Poisson

This module formalizes §3.4.3–§3.4.4 and the well-balanced §4.1 benchmark witnesses from Weijie
Zhang, Yulong Xing, and Eirik Endeve, *Energy conserving and well-balanced discontinuous Galerkin
methods for the Euler–Poisson equations in spherical symmetry*, `arXiv:2205.04448`
(staged 2022-05-09 snapshot; `mnras_body.tex`), building on
`Papers.arxiv_2205_04448.EquilibriumRecovery`, `DiscretePoissonAndFlux`, and
`LaneEmdenAndEnergy`:
1. **§3.4.3 Hydrostatic reconstruction, WB flux, WB source & `O(h^{k+1})` consistency**:
   `OuterBC`, `wbLeftState`, `wbRightState` (`eq:u*`), `wbInterfaceFlux` (`eq:flux1`,
   `eq:prop-wb-0`), boundary mass/energy flux vanishing, `wbSourceCorrectionCell`
   (`eq:source-term-cor`), `wbMomentumSourceCell`, `wbSourceCell` (`eq:source-term`),
   broken-polynomial `eq:source-term-ud`, and `O(h^{k+1})` source correction consistency.
2. **§3.4.4 Well-balanced semi-discrete DG scheme & Proposition 3.2 (`prop1`) + §4.1 witnesses**:
   `wbSpatialOpCell`, `SatisfiesWBSemiDiscreteDG` (`eq:scheme`), `prop1` exact preservation of
   polytropic Lane–Emden equilibria, and concrete `γ = 2` (`n = 1`) and `γ = 6/5` (`n = 5`)
   benchmark witnesses (`exam_well-balanced`).

## Main declarations

All declarations reside in `Papers.arxiv_2205_04448`:
* **§3.4.3**: `OuterBC`, `wbLeftState`, `wbRightState`, `wbInterfaceFlux`,
  `wbInterfaceFlux_eq_of_fluctuationPart_zero`, `wbInterfaceFlux_zero_mass_energy_left`,
  `wbInterfaceFlux_reflecting_zero_mass_energy_right`, `wbSourceCorrectionCell`,
  `wbMomentumSourceCell`, `wbSourceCell`, `wbSourceCell_eq_momentum_add_energy`,
  `discrete_equilibrium_weak_identity`, `abs_wbSourceCorrectionFunctional_le`.
* **§3.4.4 & §4.1**: `wbSpatialOpCell`, `SatisfiesWBSemiDiscreteDG`,
  `prop1_well_balanced_spatialOp_eq_zero`, `prop1_well_balanced_semiDiscrete`,
  `benchmark_n1_alpha`, `benchmark_n1_density`, `benchmark_n1_pressure`,
  `benchmark_n1_well_balanced`, `benchmark_n5_alpha`, `benchmark_n5_density`,
  `benchmark_n5_pressure`, `benchmark_n5_well_balanced`.

## Source correspondence

* §3.4.3 (`eq:u*`, `eq:flux1`, `eq:source-term-ud`, `eq:source-term`, `eq:source-term-cor`,
  ll. 452–518): `OuterBC`, `wbLeftState`, `wbRightState`, `wbInterfaceFlux`,
  `wbSourceCorrectionCell`, `wbMomentumSourceCell`, `wbSourceCell`,
  `discrete_equilibrium_weak_identity`, `abs_wbSourceCorrectionFunctional_le`.
* §3.4.4 (`eq:scheme`, Proposition 3.2 `prop1`, `eq:prop-wb-0`, ll. 526–583) & §4.1
  (`exam_well-balanced`, ll. 988–996): `wbSpatialOpCell`, `SatisfiesWBSemiDiscreteDG`,
  `prop1_well_balanced_spatialOp_eq_zero`, `prop1_well_balanced_semiDiscrete`,
  `benchmark_n1_well_balanced`, `benchmark_n5_well_balanced`.

## Formalization Notes

* In §3.4.3 (`mnras_body.tex` l. 490) and `eq:source-term-cor` (l. 514), the source integrand writes
  `2 p^e_h / r`; in Lean `2 * phe r / r * ψ.eval r * r ^ 2 = 2 * phe r * ψ.eval r * r` holds at
  every `r : ℝ`, including `r = 0` via Mathlib's `/ 0 = 0` multiplied by `0 ^ 2 = 0`.
-/

@[expose] public section

namespace Papers.arxiv_2205_04448

open Filter MeasureTheory Set NumericalAnalysis.DiscontinuousGalerkin
open scoped Polynomial Matrix Topology Interval

private lemma poly_eval_continuous (p : ℝ[X]) : Continuous fun r : ℝ ↦ p.eval r :=
  continuous_iff_continuousAt.mpr fun r ↦ (p.hasDerivAt r).continuousAt

/-! ### §3.4.3 Hydrostatic reconstruction, WB flux, WB source, and `O(h^{k+1})` consistency -/

section WellBalancedFluxAndSource

/-- Outer radial boundary condition choice at `r = x_N`: transmissive (`u^+ = u^-`) or reflecting
(`u^+ = reflectEulerState u^-`). The inner boundary `r = x_0` is always reflecting. -/
inductive OuterBC | transmissive | reflecting deriving DecidableEq, Repr

/-- Hydrostatically reconstructed left interface state `u_{h,m}^{*,-}` at face `m : Fin (N + 1)`.
At `m = 0`, applies reflecting symmetry to the inner reconstructed state. -/
noncomputable def wbLeftState {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (m : Fin (N + 1)) : Fin 3 → ℝ :=
  let ud := recoveredEquilibrium γ G θ x uh
  let uhf := fluctuationPart k γ G θ x uh
  if hm0 : m.val = 0 then
    if hN : 0 < N then reflectEulerState (ud (x 0) + vectorLeftTrace x uhf ⟨0, hN⟩) else 0
  else if hmN : m.val = N then
    if hN : 0 < N then
      ud (x (Fin.last N)) + vectorRightTrace x uhf ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    else 0
  else ud (x m) + vectorRightTrace x uhf ⟨m.val - 1, by omega⟩
lemma wbLeftState_def {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (m : Fin (N + 1)) :
    wbLeftState k γ G θ x uh m =
      let ud := recoveredEquilibrium γ G θ x uh; let uhf := fluctuationPart k γ G θ x uh
      if _hm0 : m.val = 0 then
        if hN : 0 < N then reflectEulerState (ud (x 0) + vectorLeftTrace x uhf ⟨0, hN⟩) else 0
      else if _hmN : m.val = N then
        if hN : 0 < N then
          ud (x (Fin.last N)) + vectorRightTrace x uhf ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
        else 0
      else ud (x m) + vectorRightTrace x uhf ⟨m.val - 1, by omega⟩ := rfl

/-- Hydrostatically reconstructed right interface state `u_{h,m}^{*,+}` at face `m : Fin (N + 1)`.
At `m = N`, applies `bc` (`.transmissive` or `.reflecting`) to the outer state. -/
noncomputable def wbRightState {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (m : Fin (N + 1)) : Fin 3 → ℝ :=
  let ud := recoveredEquilibrium γ G θ x uh
  let uhf := fluctuationPart k γ G θ x uh
  if hm0 : m.val = 0 then
    if hN : 0 < N then ud (x 0) + vectorLeftTrace x uhf ⟨0, hN⟩ else 0
  else if hmN : m.val = N then
    if hN : 0 < N then
      let uOut := ud (x (Fin.last N)) + vectorRightTrace x uhf ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
      match bc with | .transmissive => uOut | .reflecting => reflectEulerState uOut
    else 0
  else ud (x m) + vectorLeftTrace x uhf ⟨m.val, by omega⟩
lemma wbRightState_def {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (m : Fin (N + 1)) :
    wbRightState bc k γ G θ x uh m =
      let ud := recoveredEquilibrium γ G θ x uh; let uhf := fluctuationPart k γ G θ x uh
      if _hm0 : m.val = 0 then
        if hN : 0 < N then ud (x 0) + vectorLeftTrace x uhf ⟨0, hN⟩ else 0
      else if _hmN : m.val = N then
        if hN : 0 < N then
          let uOut :=
            ud (x (Fin.last N)) + vectorRightTrace x uhf ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
          match bc with | .transmissive => uOut | .reflecting => reflectEulerState uOut
        else 0
      else ud (x m) + vectorLeftTrace x uhf ⟨m.val, by omega⟩ := rfl

/-- Well-balanced HLLC interface numerical flux `f_hat_m^* = f_hat(u_{h,m}^{*,-}, u_{h,m}^{*,+})`.
-/
noncomputable def wbInterfaceFlux {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (m : Fin (N + 1)) : Fin 3 → ℝ :=
  hllcFlux γ (wbLeftState k γ G θ x uh m) (wbRightState bc k γ G θ x uh m)
lemma wbInterfaceFlux_def {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (m : Fin (N + 1)) :
    wbInterfaceFlux bc k γ G θ x uh m =
      hllcFlux γ (wbLeftState k γ G θ x uh m) (wbRightState bc k γ G θ x uh m) := rfl

private lemma reflectEulerState_hydrostaticState (γ : ℝ) (ρd pd : ℝ → ℝ) (r : ℝ) :
    reflectEulerState (hydrostaticState γ ρd pd r) = hydrostaticState γ ρd pd r := by
  ext i; fin_cases i <;> simp [hydrostaticState_def]

/-- Equilibrium evaluation: when `0 < N`, `fluctuationPart = 0`, `1 < γ`, and `ρ^d(x_m) > 0`,
`p^d(x_m) > 0`, both reconstructed interface states equal `u^d(x_m)` and `wbInterfaceFlux` reduces
to `![0, p^d(x_m), 0]` for both transmissive and reflecting outer BCs. -/
theorem wbInterfaceFlux_eq_of_fluctuationPart_zero {N : ℕ} (hN : 0 < N) (bc : OuterBC)
    (k : ℕ) {γ G : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} {uh : Fin 3 → Fin N → ℝ[X]}
    (hf : fluctuationPart k γ G θ x uh = 0) (hγ : 1 < γ) (m : Fin (N + 1))
    (hρ : 0 < recoveredDensity γ G θ x uh (x m))
    (hp : 0 < recoveredPressure γ G θ x uh (x m)) :
    wbLeftState k γ G θ x uh m = recoveredEquilibrium γ G θ x uh (x m) ∧
      wbRightState bc k γ G θ x uh m = recoveredEquilibrium γ G θ x uh (x m) ∧
      wbInterfaceFlux bc k γ G θ x uh m = ![0, recoveredPressure γ G θ x uh (x m), 0] := by
  have htrace0 : ∀ j : Fin N, vectorLeftTrace x (fluctuationPart k γ G θ x uh) j = 0 := fun j ↦ by
    ext i; simp [hf]
  have htrace1 : ∀ j : Fin N, vectorRightTrace x (fluctuationPart k γ G θ x uh) j = 0 := fun j ↦ by
    ext i; simp [hf]
  have hL : wbLeftState k γ G θ x uh m = recoveredEquilibrium γ G θ x uh (x m) := by
    rw [wbLeftState_def]; dsimp only; split_ifs with hm0 hmN
    · have hmeq : m = 0 := Fin.ext hm0
      rw [hmeq, htrace0, add_zero, recoveredEquilibrium_def, reflectEulerState_hydrostaticState]
    · have hmeq : m = Fin.last N := Fin.ext hmN; rw [hmeq, htrace1, add_zero]
    · rw [htrace1, add_zero]
  have hR : wbRightState bc k γ G θ x uh m = recoveredEquilibrium γ G θ x uh (x m) := by
    rw [wbRightState_def]; dsimp only; split_ifs with hm0 hmN
    · have hmeq : m = 0 := Fin.ext hm0; rw [hmeq, htrace0, add_zero]
    · have hmeq : m = Fin.last N := Fin.ext hmN; rw [hmeq, htrace1, add_zero]
      cases bc <;> simp [recoveredEquilibrium_def, reflectEulerState_hydrostaticState]
    · rw [htrace0, add_zero]
  refine ⟨hL, hR, ?_⟩
  rw [wbInterfaceFlux_def, hL, hR, recoveredEquilibrium_def, hllcFlux_hydrostaticState hγ hρ hp]

/-- At the inner reflecting boundary `m = 0` (`0 < N`), any physically admissible interior state
produces zero mass and zero energy numerical flux. -/
theorem wbInterfaceFlux_zero_mass_energy_left {N : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ)
    {γ G : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} {uh : Fin 3 → Fin N → ℝ[X]}
    (hphys : IsPhysicalEulerState γ (wbRightState bc k γ G θ x uh 0)) :
    wbInterfaceFlux bc k γ G θ x uh 0 0 = 0 ∧ wbInterfaceFlux bc k γ G θ x uh 0 2 = 0 := by
  have hL_eq : wbLeftState k γ G θ x uh 0 = reflectEulerState (wbRightState bc k γ G θ x uh 0) := by
    simp [wbLeftState_def, wbRightState_def, hN]
  rw [wbInterfaceFlux_def, hL_eq]
  exact hllcFlux_zero_of_starSpeed_zero (isPhysicalEulerState_reflectEulerState hphys) hphys
    (hllcStarSpeed_reflectEulerState hphys).2

/-- At the outer boundary `m = Fin.last N` (`0 < N`) with `.reflecting` BC, any physically
admissible left state produces zero mass and zero energy numerical flux. -/
theorem wbInterfaceFlux_reflecting_zero_mass_energy_right {N : ℕ} (hN : 0 < N) (k : ℕ)
    {γ G : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} {uh : Fin 3 → Fin N → ℝ[X]}
    (hphys : IsPhysicalEulerState γ (wbLeftState k γ G θ x uh (Fin.last N))) :
    wbInterfaceFlux .reflecting k γ G θ x uh (Fin.last N) 0 = 0 ∧
      wbInterfaceFlux .reflecting k γ G θ x uh (Fin.last N) 2 = 0 := by
  have hN0 : N ≠ 0 := hN.ne'
  have hR_eq : wbRightState .reflecting k γ G θ x uh (Fin.last N) =
      reflectEulerState (wbLeftState k γ G θ x uh (Fin.last N)) := by
    simp [wbLeftState_def, wbRightState_def, hN, hN0]
  have hL_refl : wbLeftState k γ G θ x uh (Fin.last N) =
      reflectEulerState (wbRightState .reflecting k γ G θ x uh (Fin.last N)) := by
    rw [hR_eq]; ext i; fin_cases i <;> simp [reflectEulerState_def]
  have hRphys : IsPhysicalEulerState γ (wbRightState .reflecting k γ G θ x uh (Fin.last N)) :=
    hR_eq ▸ isPhysicalEulerState_reflectEulerState hphys
  rw [wbInterfaceFlux_def, hL_refl]
  exact hllcFlux_zero_of_starSpeed_zero (isPhysicalEulerState_reflectEulerState hRphys) hRphys
    (hllcStarSpeed_reflectEulerState hRphys).2

/-- Cellwise well-balanced source correction functional `s_j^{[2],cor}` on cell `j`. -/
noncomputable def wbSourceCorrectionCell {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (ψ : ℝ[X]) : ℝ :=
  let pd := recoveredPressure γ G θ x uh; let uhe := equilibriumProj k γ G θ x uh
  let phe := fun r ↦ statePressure γ (evalVectorCell uhe j r)
  let ρhe := uhe 0; let Φhe' := discretePotentialDeriv G x g0 ρhe
  (x j.succ) ^ 2 * pd (x j.succ) * ψ.eval (x j.succ) -
    (x j.castSucc) ^ 2 * pd (x j.castSucc) * ψ.eval (x j.castSucc) -
    (∫ r in x j.castSucc..x j.succ, phe r * (Polynomial.derivative ψ).eval r * r ^ 2) -
    (∫ r in x j.castSucc..x j.succ,
      (2 * phe r / r - (ρhe j).eval r * Φhe' r) * ψ.eval r * r ^ 2)
lemma wbSourceCorrectionCell_def {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (ψ : ℝ[X]) :
    wbSourceCorrectionCell k γ G θ x g0 uh j ψ =
      (x j.succ) ^ 2 * recoveredPressure γ G θ x uh (x j.succ) * ψ.eval (x j.succ) -
        (x j.castSucc) ^ 2 * recoveredPressure γ G θ x uh (x j.castSucc) * ψ.eval (x j.castSucc) -
        (∫ r in x j.castSucc..x j.succ, statePressure γ (evalVectorCell
          (equilibriumProj k γ G θ x uh) j r) * (Polynomial.derivative ψ).eval r * r ^ 2) -
        (∫ r in x j.castSucc..x j.succ, (2 * statePressure γ (evalVectorCell
          (equilibriumProj k γ G θ x uh) j r) / r - ((equilibriumProj k γ G θ x uh) 0 j).eval r *
          discretePotentialDeriv G x g0 ((equilibriumProj k γ G θ x uh) 0) r) *
          ψ.eval r * r ^ 2) := rfl

/-- Well-balanced cellwise momentum source term `s_j^{[2],wb}(u_h, ψ) = s_j^{[2]} + s_j^{[2],cor}`.
-/
noncomputable def wbMomentumSourceCell {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (ψ : ℝ[X]) : ℝ :=
  (∫ r in x j.castSucc..x j.succ,
      (2 * statePressure γ (evalVectorCell uh j r) / r -
        (uh 0 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * ψ.eval r * r ^ 2) +
    wbSourceCorrectionCell k γ G θ x g0 uh j ψ
lemma wbMomentumSourceCell_def {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (ψ : ℝ[X]) :
    wbMomentumSourceCell k γ G θ x g0 uh j ψ =
      (∫ r in x j.castSucc..x j.succ,
          (2 * statePressure γ (evalVectorCell uh j r) / r -
            (uh 0 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * ψ.eval r * r ^ 2) +
        wbSourceCorrectionCell k γ G θ x g0 uh j ψ := rfl

/-- Full cellwise well-balanced source term `s_j^{wb}(u_h, v) = s_j(u_h, v) + s_j^{[2],cor}(v_1)`.
-/
noncomputable def wbSourceCell {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ)
    (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  standardSourceCell γ G x g0 uh j v + wbSourceCorrectionCell k γ G θ x g0 uh j (v 1 j)
lemma wbSourceCell_def {N : ℕ} (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ) (x : Fin (N + 1) → ℝ) (g0 : ℝ)
    (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) :
    wbSourceCell k γ G θ x g0 uh j v =
      standardSourceCell γ G x g0 uh j v + wbSourceCorrectionCell k γ G θ x g0 uh j (v 1 j) := rfl

private lemma standardSourceCell_split {N k : ℕ} (γ G : ℝ) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    {uh : Fin 3 → Fin N → ℝ[X]} (huh0 : IsBrokenPoly k (uh 0))
    (j : Fin N) (v : Fin 3 → Fin N → ℝ[X])
    (hint_p : IntervalIntegrable
      (fun r ↦ (2 * statePressure γ (evalVectorCell uh j r) / r) * (v 1 j).eval r * r ^ 2)
      volume (x j.castSucc) (x j.succ)) :
    standardSourceCell γ G x g0 uh j v =
      (∫ r in x j.castSucc..x j.succ,
        (2 * statePressure γ (evalVectorCell uh j r) / r -
          (uh 0 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * (v 1 j).eval r * r ^ 2) +
      ∫ r in x j.castSucc..x j.succ,
        (-(uh 1 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * (v 2 j).eval r * r ^ 2 := by
  have hΦ_cont : ContinuousOn (discretePotentialDeriv G x g0 (uh 0)) (meshCell x j) :=
    (continuousOn_discretePotentialDeriv G hx hbc huh0).mono
      (Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)))
  have h1_g : IntervalIntegrable (fun r ↦ ((uh 0 j).eval r * discretePotentialDeriv G x g0 (uh 0) r)
      * (v 1 j).eval r * r ^ 2) volume (x j.castSucc) (x j.succ) :=
    ((((poly_eval_continuous (uh 0 j)).continuousOn.mul hΦ_cont).mul
      (poly_eval_continuous (v 1 j)).continuousOn).mul
      (continuousOn_id.pow 2)).intervalIntegrable_of_Icc (hx.le_succ j)
  have h1 : IntervalIntegrable (fun r ↦ (2 * statePressure γ (evalVectorCell uh j r) / r -
        (uh 0 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * (v 1 j).eval r * r ^ 2)
      volume (x j.castSucc) (x j.succ) := (hint_p.sub h1_g).congr_ae (ae_of_all _ fun r ↦ by ring)
  have h2 : IntervalIntegrable (fun r ↦ (-(uh 1 j).eval r * discretePotentialDeriv G x g0 (uh 0) r)
      * (v 2 j).eval r * r ^ 2) volume (x j.castSucc) (x j.succ) :=
    ((((poly_eval_continuous (uh 1 j)).neg.continuousOn.mul hΦ_cont).mul
      (poly_eval_continuous (v 2 j)).continuousOn).mul
      (continuousOn_id.pow 2)).intervalIntegrable_of_Icc (hx.le_succ j)
  rw [standardSourceCell_def]
  have hcongr : (∫ r in x j.castSucc..x j.succ,
      (eulerSource γ (evalVectorCell uh j r) r (discretePotentialDeriv G x g0 (uh 0) r) ⬝ᵥ
        evalVectorCell v j r) * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ,
        ((2 * statePressure γ (evalVectorCell uh j r) / r -
          (uh 0 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * (v 1 j).eval r * r ^ 2 +
        (-(uh 1 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * (v 2 j).eval r * r ^ 2) :=
    intervalIntegral.integral_congr fun r _ ↦ by
      simp [eulerSource_def, dotProduct, Fin.sum_univ_three, evalVectorCell_apply]; ring
  rw [hcongr, intervalIntegral.integral_add h1 h2]

/-- Decomposition of `wbSourceCell` into the modified momentum source `wbMomentumSourceCell` and
the standard energy gravitational source `s_j^{[3]}`. -/
theorem wbSourceCell_eq_momentum_add_energy {N k : ℕ} (γ G : ℝ) (θ : ℝ → ℝ)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) {g0 : ℝ} (hbc : ValidRadialPoissonBC x g0)
    {uh : Fin 3 → Fin N → ℝ[X]} (huh0 : IsBrokenPoly k (uh 0))
    (j : Fin N) (v : Fin 3 → Fin N → ℝ[X])
    (hint_p : IntervalIntegrable
      (fun r ↦ (2 * statePressure γ (evalVectorCell uh j r) / r) * (v 1 j).eval r * r ^ 2)
      volume (x j.castSucc) (x j.succ)) :
    wbSourceCell k γ G θ x g0 uh j v =
      wbMomentumSourceCell k γ G θ x g0 uh j (v 1 j) +
        ∫ r in x j.castSucc..x j.succ,
          (-(uh 1 j).eval r * discretePotentialDeriv G x g0 (uh 0) r) * (v 2 j).eval r * r ^ 2 := by
  rw [wbSourceCell_def, standardSourceCell_split γ G hx hbc huh0 j v hint_p,
    wbMomentumSourceCell_def]; ring

/-- Discrete-test-function equilibrium weak identity for any `C^1` hydrostatic profile
`(ρd, pd, Φd)` and broken-polynomial test function `v`. -/
theorem discrete_equilibrium_weak_identity {N : ℕ} {γ : ℝ} {ρd pd Φd : ℝ → ℝ}
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : 0 ≤ x 0)
    (hγ : γ ≠ 1) (hρ_cont : ContinuousOn ρd (Set.Icc (x 0) (x (Fin.last N))))
    (hΦ_cont : ContinuousOn (deriv Φd) (Set.Icc (x 0) (x (Fin.last N))))
    (hpd_diff : ∀ r ∈ Set.Icc (x 0) (x (Fin.last N)), DifferentiableAt ℝ pd r)
    (heq : ∀ r ∈ Set.Icc (x 0) (x (Fin.last N)), deriv pd r = -ρd r * deriv Φd r)
    (v : Fin 3 → Fin N → ℝ[X]) (j : Fin N) :
    let ud := hydrostaticState γ ρd pd
    (x j.succ) ^ 2 * (eulerFlux γ (ud (x j.succ)) ⬝ᵥ vectorRightTrace x v j) -
      (x j.castSucc) ^ 2 * (eulerFlux γ (ud (x j.castSucc)) ⬝ᵥ vectorLeftTrace x v j) -
      (∫ r in x j.castSucc..x j.succ,
        (eulerFlux γ (ud r) ⬝ᵥ (fun i ↦ (Polynomial.derivative (v i j)).eval r)) * r ^ 2) -
      (∫ r in x j.castSucc..x j.succ,
        (2 * pd r / r - ρd r * deriv Φd r) * (v 1 j).eval r * r ^ 2) = 0 := by
  intro ud
  have hsub : meshCell x j ⊆ Set.Icc (x 0) (x (Fin.last N)) :=
    Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  let vf : ℝ → Fin 3 → ℝ := fun r i ↦ (v i j).eval r
  have hvf_diff : ∀ r ∈ meshCell x j, DifferentiableAt ℝ vf r := fun r _ ↦
    differentiableAt_pi.mpr fun i ↦ (v i j).differentiableAt
  have hdvf_eq : ∀ r, deriv vf r = fun i ↦ (Polynomial.derivative (v i j)).eval r := fun r ↦ by
    have hhas : HasDerivAt vf (fun i ↦ (Polynomial.derivative (v i j)).eval r) r := by
      rw [hasDerivAt_pi]; exact fun i ↦ (v i j).hasDerivAt r
    exact hhas.deriv
  have hdvf_cont : ContinuousOn (deriv vf) (meshCell x j) :=
    (continuous_pi fun i ↦ by
      simp only [hdvf_eq]; exact poly_eval_continuous (Polynomial.derivative (v i j))).continuousOn
  have hbase := equilibrium_weak_identity hγ (hx.le_succ j) (hρ_cont.mono hsub)
    (hΦ_cont.mono hsub) (fun r hr ↦ hpd_diff r (hsub hr)) (fun r hr ↦ heq r (hsub hr))
    hvf_diff hdvf_cont
  have hcongr_src : (∫ r in x j.castSucc..x j.succ,
        (2 * pd r / r - ρd r * deriv Φd r) * (v 1 j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ,
        (2 * pd r * r - ρd r * deriv Φd r * r ^ 2) * vf r 1 := by
    refine intervalIntegral.integral_congr_Ioo_of_le (hx.le_succ j) fun r hr ↦ ?_
    have hr0 : r ≠ 0 := (lt_of_le_of_lt (hx0.trans (hx.monotone (Fin.zero_le _))) hr.1).ne'
    dsimp only [vf]; field_simp [hr0]
  have hcongr_flux : (∫ r in x j.castSucc..x j.succ,
        (eulerFlux γ (ud r) ⬝ᵥ (fun i ↦ (Polynomial.derivative (v i j)).eval r)) * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (eulerFlux γ (ud r) ⬝ᵥ deriv vf r) * r ^ 2 :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [hdvf_eq r]
  rw [hcongr_src, hcongr_flux]; exact hbase

private lemma abs_integral_eval_sub_le {N k : ℕ} (hk : 1 ≤ k) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {j : Fin N} {u : ℝ → ℝ} {M : ℝ}
    (hu : ContDiffOn ℝ (k + 1) u (meshCell x j))
    (hM : ∀ τ ∈ meshCell x j, |iteratedDerivWithin (k + 1) u (meshCell x j) τ| ≤ M)
    {g : ℝ → ℝ} {Mg : ℝ} (hg_cont : ContinuousOn g (meshCell x j))
    (hg_bound : ∀ r ∈ meshCell x j, |g r| ≤ Mg) :
    |∫ r in x j.castSucc..x j.succ,
        ((brokenGaussRadauLeftProj k x u j).eval r - u r) * g r| ≤
      (((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * Mg) *
        meshStep x j ^ (k + 2) := by
  have hMg0 : 0 ≤ Mg :=
    (abs_nonneg _).trans (hg_bound (x j.castSucc) (Set.left_mem_Icc.mpr (hx.le_succ j)))
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (x j.castSucc) (Set.left_mem_Icc.mpr (hx.le_succ j)))
  have hcont_int : ContinuousOn
      (fun r ↦ |((brokenGaussRadauLeftProj k x u j).eval r - u r) * g r|) (meshCell x j) :=
    (((poly_eval_continuous _).continuousOn.sub hu.continuousOn).mul hg_cont).abs
  calc |∫ r in x j.castSucc..x j.succ,
          ((brokenGaussRadauLeftProj k x u j).eval r - u r) * g r|
      ≤ ∫ r in x j.castSucc..x j.succ,
          |((brokenGaussRadauLeftProj k x u j).eval r - u r) * g r| :=
        intervalIntegral.abs_integral_le_integral_abs (hx.le_succ j)
    _ ≤ ∫ _r in x j.castSucc..x j.succ,
          ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M *
            meshStep x j ^ (k + 1) * Mg := by
        refine intervalIntegral.integral_mono_on (hx.le_succ j)
          (hcont_int.intervalIntegrable_of_Icc (hx.le_succ j)) intervalIntegrable_const
          fun r hr ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (abs_eval_brokenGaussRadauLeftProj_sub_le hk hx hu hM hr)
          (hg_bound r hr) (abs_nonneg _)
          (mul_nonneg (mul_nonneg (div_nonneg (by linarith [gaussRadauConst_pos k])
            (Nat.cast_nonneg _)) hM0) (pow_nonneg (hx.meshStep_pos j).le _))
    _ = (((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * M * Mg) *
          meshStep x j ^ (k + 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, ← meshStep_apply, pow_succ]; ring

private lemma mem_meshHalfOpenCell_of_mem_Icc {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : IsIntervalMesh x) {τ : ℝ} (hτ : τ ∈ Set.Icc (x 0) (x (Fin.last N))) :
    ∃ m : Fin N, τ ∈ meshHalfOpenCell x m := by
  by_cases hlast_eq : τ = x (Fin.last N)
  · let mLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩; refine ⟨mLast, ?_⟩
    have hmLast : (mLast : ℕ) + 1 = N := by simp [mLast]; omega
    have hsucc : mLast.succ = Fin.last N := Fin.ext hmLast
    rw [meshHalfOpenCell_apply, ite_eq_left_of_eq_true _ _ (eq_true hmLast), hlast_eq, ← hsucc]
    exact Set.right_mem_Icc.mpr (hx.le_succ mLast)
  · have hτ_lt : τ < x (Fin.last N) := lt_of_le_of_ne hτ.2 hlast_eq
    let S : Finset ℕ := (Finset.range N).filter fun m ↦
      if hm : m < N then x ⟨m, Nat.lt_succ_of_le hm.le⟩ ≤ τ else False
    have h0_mem : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hN, by
      simp only [hN, ↓reduceDIte]; exact hτ.1⟩
    let m := S.max' ⟨0, h0_mem⟩
    have hm_mem : m ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
    have hm_lt : m < N := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1
    have hm_le : x ⟨m, Nat.lt_succ_of_le hm_lt.le⟩ ≤ τ := by
      have hmem := (Finset.mem_filter.mp hm_mem).2; simpa only [hm_lt, ↓reduceDIte] using hmem
    refine ⟨⟨m, hm_lt⟩, ?_⟩; rw [meshHalfOpenCell_apply]
    by_cases hm1 : m + 1 < N
    · have hne : (⟨m, hm_lt⟩ : Fin N).val + 1 ≠ N := by simp; omega
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]; refine ⟨hm_le, ?_⟩
      by_contra hnot; push Not at hnot
      have hm1_mem : m + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm1, by
        simp only [hm1, ↓reduceDIte]; exact hnot⟩
      have := Finset.le_max' S (m + 1) hm1_mem; omega
    · have hm_eq : m + 1 = N := by omega
      rw [ite_eq_left_of_eq_true _ _ (eq_true hm_eq)]
      have hsucc : (⟨m, hm_lt⟩ : Fin N).succ = Fin.last N := Fin.ext hm_eq
      rw [hsucc]; exact ⟨hm_le, hτ.2⟩

private lemma abs_discretePotentialDeriv_sub_le {N k : ℕ} (hk : 1 ≤ k) {G : ℝ} (hG : 0 ≤ G)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    {ρd : ℝ → ℝ} {Mρ h : ℝ} (hh_step : ∀ m : Fin N, meshStep x m ≤ h)
    (hρ : ∀ m : Fin N, ContDiffOn ℝ (k + 1) ρd (meshCell x m))
    (hMρ : ∀ (m : Fin N) (τ : ℝ), τ ∈ meshCell x m →
      |iteratedDerivWithin (k + 1) ρd (meshCell x m) τ| ≤ Mρ)
    (hρ_int : IntervalIntegrable (fun τ ↦ ρd τ * τ ^ 2) volume 0 (x (Fin.last N)))
    {r : ℝ} (hr : r ∈ Set.Icc (x 0) (x (Fin.last N))) (hr0 : 0 < r) :
    let ρe := brokenGaussRadauLeftProj k x ρd
    let Φd' := (4 * Real.pi * G / r ^ 2) * ∫ τ in (0 : ℝ)..r, ρd τ * τ ^ 2
    |discretePotentialDeriv G x 0 ρe r - Φd'| ≤
      4 * Real.pi * G * ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * Mρ *
        h ^ (k + 1) * (r / 3) := by
  intro ρe Φd'; have hr_nn : 0 ≤ r := by linarith [hx0, hr.1]
  have hr_last : r ≤ x (Fin.last N) := hr.2
  have hρ_int_0r : IntervalIntegrable (fun τ ↦ ρd τ * τ ^ 2) volume 0 r :=
    hρ_int.mono_set (by
      rw [uIcc_of_le hr_nn, uIcc_of_le (hx0 ▸ hr_nn.trans hr_last)]
      exact Icc_subset_Icc le_rfl hr_last)
  have hρe_int_0r : IntervalIntegrable (fun τ ↦ evalBrokenPoly x ρe τ * τ ^ 2) volume 0 r := by
    rw [← hx0]
    have hall : ∀ q : Fin (N + 1),
        IntervalIntegrable (fun τ ↦ evalBrokenPoly x ρe τ * τ ^ 2) volume (x 0) (x q) := by
      intro q; induction q using Fin.induction with
      | zero => exact IntervalIntegrable.refl
      | succ m ih => exact ih.trans (intervalIntegrable_evalBrokenPoly_mul hx ρe
          (continuousOn_id.pow 2))
    exact (hall (Fin.last N)).mono_set (by
      rw [uIcc_of_le (hx0 ▸ hr_nn), uIcc_of_le (hx.monotone (Fin.zero_le _))]
      exact Icc_subset_Icc le_rfl hr_last)
  have hdiff_eq : discretePotentialDeriv G x 0 ρe r - Φd' =
      (4 * Real.pi * G / r ^ 2) *
        ∫ τ in (0 : ℝ)..r, (evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2 := by
    rw [discretePotentialDeriv_def, ite_eq_right hr0.ne', discreteGravFlux_def, hx0,
      zero_pow two_ne_zero, zero_mul, zero_add]
    have hsub : (∫ τ in (0 : ℝ)..r, evalBrokenPoly x ρe τ * τ ^ 2) -
        (∫ τ in (0 : ℝ)..r, ρd τ * τ ^ 2) =
        ∫ τ in (0 : ℝ)..r, (evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2 := by
      rw [← intervalIntegral.integral_sub hρe_int_0r hρ_int_0r]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    dsimp only [Φd']; rw [← hsub]; ring
  have hN : 0 < N := by
    by_contra hN0; have h0 : N = 0 := by omega
    subst h0; rw [hx0, show (Fin.last 0 : Fin 1) = 0 from rfl, hx0] at hr; linarith [hr.2]
  have hMρ0 : 0 ≤ Mρ := (abs_nonneg _).trans
    (hMρ ⟨0, hN⟩ (x 0) (Set.left_mem_Icc.mpr (hx.le_succ ⟨0, hN⟩)))
  let C : ℝ := ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * Mρ * h ^ (k + 1)
  have hae_bound : ∀ τ ∈ Set.Ioc 0 r,
      |(evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2| ≤ C * τ ^ 2 := fun τ hτ ↦ by
    have hτ_dom : τ ∈ Set.Icc (x 0) (x (Fin.last N)) := ⟨hx0 ▸ hτ.1.le, hτ.2.trans hr_last⟩
    obtain ⟨m, hm⟩ := mem_meshHalfOpenCell_of_mem_Icc hN hx hτ_dom
    rw [evalBrokenPoly_eq_eval_of_mem_meshHalfOpenCell hx ρe hm, abs_mul,
      abs_of_nonneg (sq_nonneg τ)]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg τ)
    have hpow : meshStep x m ^ (k + 1) ≤ h ^ (k + 1) :=
      pow_le_pow_left₀ (hx.meshStep_pos m).le (hh_step m) (k + 1)
    refine (abs_eval_brokenGaussRadauLeftProj_sub_le hk hx (hρ m) (hMρ m)
      (meshHalfOpenCell_subset_meshCell x m hm)).trans ?_
    dsimp only [C]; exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (div_nonneg
      (by linarith [gaussRadauConst_pos k]) (Nat.cast_nonneg _)) hMρ0)
  have hint_sub : IntervalIntegrable (fun τ ↦ (evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2) volume 0 r :=
    (hρe_int_0r.sub hρ_int_0r).congr_ae (ae_of_all _ fun τ ↦ by ring)
  have hint_sq : (∫ τ in (0 : ℝ)..r, C * τ ^ 2) = C * (r ^ 3 / 3) := by
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (τ ^ 2) τ := fun τ ↦ by
      convert (hasDerivAt_pow 3 τ).div_const 3 using 1; ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) ((continuous_pow 2).intervalIntegrable 0 r)]; ring
  have hint_abs : |∫ τ in (0 : ℝ)..r, (evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2| ≤ C * (r ^ 3 / 3) :=
    calc |∫ τ in (0 : ℝ)..r, (evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2|
        ≤ ∫ τ in (0 : ℝ)..r, |(evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs hr_nn
      _ ≤ ∫ τ in (0 : ℝ)..r, C * τ ^ 2 := by
          refine intervalIntegral.integral_mono_ae_restrict hr_nn hint_sub.abs
            ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 r) ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [volume.ae_ne 0] with τ hτ0 hτ_icc
          exact hae_bound τ ⟨lt_of_le_of_ne hτ_icc.1 hτ0.symm, hτ_icc.2⟩
      _ = C * (r ^ 3 / 3) := hint_sq
  rw [hdiff_eq, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg (by positivity) hG) (sq_nonneg r))]
  calc (4 * Real.pi * G / r ^ 2) * |∫ τ in (0 : ℝ)..r, (evalBrokenPoly x ρe τ - ρd τ) * τ ^ 2|
      ≤ (4 * Real.pi * G / r ^ 2) * (C * (r ^ 3 / 3)) :=
        mul_le_mul_of_nonneg_left hint_abs
          (div_nonneg (mul_nonneg (by positivity) hG) (sq_nonneg r))
    _ = 4 * Real.pi * G * ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * Mρ *
          h ^ (k + 1) * (r / 3) := by have hr_ne : r ≠ 0 := hr0.ne'; dsimp only [C]; field_simp

/-- High-order `O(h^{k+1})` consistency of the well-balanced source correction functional: for any
`C^{k+1}` hydrostatic equilibrium `(ρd, pd, Φd)` on `[0, x_N]` (`x 0 = 0`, `1 ≤ k`,
`(pd)' = -ρd (Φd)'`, `r^2 (Φd)'(r) = 4 π G ∫_0^r ρd(τ) τ^2 dτ`), the defect between the continuous
boundary/exact-pressure terms and the projected source terms on cell `j` is bounded by
`C * meshStep x j * h ^ (k + 1)` whenever `∀ m, meshStep x m ≤ h`. -/
theorem abs_wbSourceCorrectionFunctional_le {N k : ℕ} (hk : 1 ≤ k) {γ G : ℝ} (hγ : γ ≠ 1)
    (hG : 0 ≤ G) {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    {ρd pd Φd : ℝ → ℝ} {Mρ Mp Mψ Mdψ MΦd R h Mρe : ℝ}
    (hh_step : ∀ m : Fin N, meshStep x m ≤ h) (hR_bound : x (Fin.last N) ≤ R)
    (hρ : ∀ m : Fin N, ContDiffOn ℝ (k + 1) ρd (meshCell x m))
    (hp : ∀ m : Fin N, ContDiffOn ℝ (k + 1) pd (meshCell x m))
    (hMρ : ∀ (m : Fin N) (τ : ℝ), τ ∈ meshCell x m →
      |iteratedDerivWithin (k + 1) ρd (meshCell x m) τ| ≤ Mρ)
    (hMp : ∀ (m : Fin N) (τ : ℝ), τ ∈ meshCell x m →
      |iteratedDerivWithin (k + 1) pd (meshCell x m) τ| ≤ Mp)
    (hρ_cont_glob : ContinuousOn ρd (Set.Icc 0 (x (Fin.last N))))
    (hΦ_cont_glob : ContinuousOn (deriv Φd) (Set.Icc 0 (x (Fin.last N))))
    (hpd_diff : ∀ r ∈ Set.Icc 0 (x (Fin.last N)), DifferentiableAt ℝ pd r)
    (heq : ∀ r ∈ Set.Icc 0 (x (Fin.last N)), deriv pd r = -ρd r * deriv Φd r)
    (hpois : ∀ r ∈ Set.Ioo 0 (x (Fin.last N)),
      deriv Φd r = (4 * Real.pi * G / r ^ 2) * ∫ τ in (0 : ℝ)..r, ρd τ * τ ^ 2)
    (hΦ_bound : ∀ r ∈ Set.Icc 0 (x (Fin.last N)), |deriv Φd r| ≤ MΦd) (j : Fin N) (ψ : ℝ[X])
    (hMψ : ∀ r ∈ meshCell x j, |ψ.eval r| ≤ Mψ)
    (hMdψ : ∀ r ∈ meshCell x j, |(Polynomial.derivative ψ).eval r| ≤ Mdψ)
    (hMρe : ∀ r ∈ meshCell x j, |(brokenGaussRadauLeftProj k x ρd j).eval r| ≤ Mρe) :
    let uhe := vectorGaussRadauProj k x (hydrostaticState γ ρd pd)
    let phe := fun r ↦ statePressure γ (evalVectorCell uhe j r)
    let ρhe := uhe 0
    let Φhe' := discretePotentialDeriv G x 0 ρhe
    |(x j.succ) ^ 2 * pd (x j.succ) * ψ.eval (x j.succ) -
        (x j.castSucc) ^ 2 * pd (x j.castSucc) * ψ.eval (x j.castSucc) -
        (∫ r in x j.castSucc..x j.succ, phe r * (Polynomial.derivative ψ).eval r * r ^ 2) -
        (∫ r in x j.castSucc..x j.succ,
          (2 * phe r / r - (ρhe j).eval r * Φhe' r) * ψ.eval r * r ^ 2)| ≤
      (((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) *
        (Mp * (Mdψ * R ^ 2 + 2 * Mψ * R) +
          (Mρ * MΦd + 4 * Real.pi * G * Mρ * (R / 3) * Mρe) * Mψ * R ^ 2)) *
        meshStep x j * h ^ (k + 1) := by
  intro uhe phe ρhe Φhe'
  set a := x j.castSucc; set b := x j.succ
  set pe := brokenGaussRadauLeftProj k x pd j; set ρe := brokenGaussRadauLeftProj k x ρd j
  have hj_sub : meshCell x j ⊆ Set.Icc 0 (x (Fin.last N)) :=
    Set.Icc_subset_Icc (hx0 ▸ hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hr_nn : ∀ r ∈ meshCell x j, 0 ≤ r := fun r hr ↦ (hj_sub hr).1
  have hr_le_R : ∀ r ∈ meshCell x j, r ≤ R := fun r hr ↦ (hj_sub hr).2.trans hR_bound
  have ha_mem : a ∈ meshCell x j := Set.left_mem_Icc.mpr (hx.le_succ j)
  have hR0 : 0 ≤ R := (hr_nn a ha_mem).trans (hr_le_R a ha_mem)
  have hp_eq : ∀ r, phe r = pe.eval r := fun r ↦ by
    dsimp only [phe, uhe, pe]
    have hu1 : evalVectorCell (vectorGaussRadauProj k x (hydrostaticState γ ρd pd)) j r 1 = 0 := by
      simp only [evalVectorCell_apply, vectorGaussRadauProj_apply]
      rw [show (fun s ↦ hydrostaticState γ ρd pd s 1) = 0 from funext fun _ ↦ rfl,
        brokenGaussRadauLeftProj_apply, gaussRadauLeftProj_zero, Polynomial.eval_zero]
    rw [statePressure_def, stateInternalEnergy_def, hu1, zero_pow two_ne_zero, zero_div, sub_zero]
    simp only [evalVectorCell_apply, vectorGaussRadauProj_apply,
      show (fun s ↦ hydrostaticState γ ρd pd s 2) = fun s ↦ pd s / (γ - 1) from funext fun _ ↦ rfl,
      brokenGaussRadauLeftProj_apply,
      show (fun s ↦ pd s / (γ - 1)) = (γ - 1)⁻¹ • pd by ext s; simp [div_eq_inv_mul],
      gaussRadauLeftProj_smul, Polynomial.eval_smul, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hγ), one_mul]
  have hρ_eq : ρhe j = ρe := rfl
  let v : Fin 3 → Fin N → ℝ[X] := fun i _ ↦ if i = 1 then ψ else 0
  have hweak := discrete_equilibrium_weak_identity hx (hx0 ▸ le_rfl) hγ
    (hx0 ▸ hρ_cont_glob) (hx0 ▸ hΦ_cont_glob) (fun r hr ↦ hpd_diff r (hx0 ▸ hr))
    (fun r hr ↦ heq r (hx0 ▸ hr)) v j
  have hweak' : b ^ 2 * pd b * ψ.eval b - a ^ 2 * pd a * ψ.eval a -
      (∫ r in a..b, pd r * (Polynomial.derivative ψ).eval r * r ^ 2) -
      (∫ r in a..b, (2 * pd r / r - ρd r * deriv Φd r) * ψ.eval r * r ^ 2) = 0 := by
    have ht1 : x j.succ ^ 2 * (eulerFlux γ (hydrostaticState γ ρd pd (x j.succ)) ⬝ᵥ
          vectorRightTrace x v j) = b ^ 2 * pd b * ψ.eval b := by
      simp [v, b, eulerFlux_hydrostaticState hγ, dotProduct, Fin.sum_univ_three, mul_assoc]
    have ht2 : x j.castSucc ^ 2 * (eulerFlux γ (hydrostaticState γ ρd pd (x j.castSucc)) ⬝ᵥ
          vectorLeftTrace x v j) = a ^ 2 * pd a * ψ.eval a := by
      simp [v, a, eulerFlux_hydrostaticState hγ, dotProduct, Fin.sum_univ_three, mul_assoc]
    have ht3 : (∫ r in x j.castSucc..x j.succ, (eulerFlux γ (hydrostaticState γ ρd pd r) ⬝ᵥ
          (fun i ↦ (Polynomial.derivative (v i j)).eval r)) * r ^ 2) =
        ∫ r in a..b, pd r * (Polynomial.derivative ψ).eval r * r ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by
        simp [v, eulerFlux_hydrostaticState hγ, dotProduct, Fin.sum_univ_three]
    have ht4 : (∫ r in x j.castSucc..x j.succ,
        (2 * pd r / r - ρd r * deriv Φd r) * (v 1 j).eval r * r ^ 2) =
        ∫ r in a..b, (2 * pd r / r - ρd r * deriv Φd r) * ψ.eval r * r ^ 2 :=
      intervalIntegral.integral_congr fun r _ ↦ by simp [v]
    dsimp only at hweak; rw [ht1, ht2, ht3, ht4] at hweak; exact hweak
  have hρe_cont : ContinuousOn Φhe' (meshCell x j) :=
    (continuousOn_discretePotentialDeriv G hx (Or.inl ⟨hx0, rfl⟩)
      (isBrokenPoly_brokenGaussRadauLeftProj k x ρd)).mono
      (Set.Icc_subset_Icc (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _)))
  have hΦc := hΦ_cont_glob.mono hj_sub
  have hint_c : ∀ {f : ℝ → ℝ}, ContinuousOn f (meshCell x j) →
      IntervalIntegrable f volume a b := fun hf ↦ hf.intervalIntegrable_of_Icc (hx.le_succ j)
  have hpe_c : ContinuousOn phe (meshCell x j) :=
    (poly_eval_continuous pe).continuousOn.congr fun r _ ↦ hp_eq r
  have hpe_int1 : IntervalIntegrable (fun r ↦ phe r * (Polynomial.derivative ψ).eval r * r ^ 2)
      volume a b := hint_c (((hpe_c.mul (poly_eval_continuous _).continuousOn).mul
        (continuousOn_id.pow 2)))
  have hpd_int1 : IntervalIntegrable (fun r ↦ pd r * (Polynomial.derivative ψ).eval r * r ^ 2)
      volume a b := hint_c ((((hp j).continuousOn.mul
        (poly_eval_continuous _).continuousOn).mul (continuousOn_id.pow 2)))
  have hsrc_int : ∀ {p' ρ' Φ' : ℝ → ℝ}, ContinuousOn p' (meshCell x j) →
      ContinuousOn ρ' (meshCell x j) → ContinuousOn Φ' (meshCell x j) →
      IntervalIntegrable (fun r ↦ (2 * p' r / r - ρ' r * Φ' r) * ψ.eval r * r ^ 2) volume a b := by
    intro p' ρ' Φ' hp' hρ' hΦ'
    have hcongr : (fun r ↦ (2 * p' r / r - ρ' r * Φ' r) * ψ.eval r * r ^ 2) =
        fun r ↦ 2 * p' r * ψ.eval r * r - ρ' r * Φ' r * ψ.eval r * r ^ 2 := by
      ext r; by_cases hr0 : r = 0; · subst hr0; simp
      · field_simp [hr0]
    rw [hcongr]
    exact (hint_c (((continuousOn_const.mul hp').mul (poly_eval_continuous ψ).continuousOn).mul
      continuousOn_id)).sub (hint_c (((hρ'.mul hΦ').mul
        (poly_eval_continuous ψ).continuousOn).mul (continuousOn_id.pow 2)))
  have hpe_int2 := hsrc_int hpe_c (poly_eval_continuous (ρhe j)).continuousOn hρe_cont
  have hpd_int2 := hsrc_int (hp j).continuousOn (hρ j).continuousOn hΦc
  have hsplit_eq : b ^ 2 * pd b * ψ.eval b - a ^ 2 * pd a * ψ.eval a -
        (∫ r in a..b, phe r * (Polynomial.derivative ψ).eval r * r ^ 2) -
        (∫ r in a..b, (2 * phe r / r - (ρhe j).eval r * Φhe' r) * ψ.eval r * r ^ 2) =
      -(∫ r in a..b, (pe.eval r - pd r) * ((Polynomial.derivative ψ).eval r * r ^ 2)) -
        (∫ r in a..b, (pe.eval r - pd r) * (2 * ψ.eval r * r)) +
        (∫ r in a..b, (ρe.eval r - ρd r) * (deriv Φd r * ψ.eval r * r ^ 2)) +
        (∫ r in a..b, (Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2)) := by
    have hsub1 : (∫ r in a..b, phe r * (Polynomial.derivative ψ).eval r * r ^ 2) -
        (∫ r in a..b, pd r * (Polynomial.derivative ψ).eval r * r ^ 2) =
        ∫ r in a..b, (pe.eval r - pd r) * ((Polynomial.derivative ψ).eval r * r ^ 2) := by
      rw [← intervalIntegral.integral_sub hpe_int1 hpd_int1]
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [hp_eq]; ring
    have hsub2 : (∫ r in a..b, (2 * phe r / r - (ρhe j).eval r * Φhe' r) * ψ.eval r * r ^ 2) -
        (∫ r in a..b, (2 * pd r / r - ρd r * deriv Φd r) * ψ.eval r * r ^ 2) =
        (∫ r in a..b, (pe.eval r - pd r) * (2 * ψ.eval r * r)) -
        (∫ r in a..b, (ρe.eval r - ρd r) * (deriv Φd r * ψ.eval r * r ^ 2)) -
        (∫ r in a..b, (Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2)) := by
      have ha : IntervalIntegrable (fun r ↦ (pe.eval r - pd r) * (2 * ψ.eval r * r))
          volume a b := hint_c (((poly_eval_continuous pe).continuousOn.sub
            (hp j).continuousOn).mul ((continuousOn_const.mul
              (poly_eval_continuous ψ).continuousOn).mul continuousOn_id))
      have hb : IntervalIntegrable (fun r ↦ (ρe.eval r - ρd r) * (deriv Φd r * ψ.eval r * r ^ 2))
          volume a b := hint_c (((poly_eval_continuous ρe).continuousOn.sub
            (hρ j).continuousOn).mul ((hΦc.mul
              (poly_eval_continuous ψ).continuousOn).mul (continuousOn_id.pow 2)))
      have hc : IntervalIntegrable (fun r ↦ (Φhe' r - deriv Φd r) *
          ((ρhe j).eval r * ψ.eval r * r ^ 2)) volume a b :=
        hint_c ((hρe_cont.sub hΦc).mul (((poly_eval_continuous (ρhe j)).continuousOn.mul
          (poly_eval_continuous ψ).continuousOn).mul (continuousOn_id.pow 2)))
      rw [← intervalIntegral.integral_sub hpe_int2 hpd_int2,
        ← intervalIntegral.integral_sub ha hb, ← intervalIntegral.integral_sub (ha.sub hb) hc]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_; rw [hp_eq, hρ_eq]
      by_cases hr0 : r = 0; · subst hr0; simp
      · field_simp [hr0]; ring
    linarith
  have h1 := abs_integral_eval_sub_le hk hx (hp j) (hMp j)
    (g := fun r ↦ (Polynomial.derivative ψ).eval r * r ^ 2) (Mg := Mdψ * R ^ 2)
    ((poly_eval_continuous (Polynomial.derivative ψ)).continuousOn.mul (continuousOn_id.pow 2))
    fun r hr ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
      exact mul_le_mul (hMdψ r hr) (pow_le_pow_left₀ (hr_nn r hr) (hr_le_R r hr) 2)
        (sq_nonneg r) ((abs_nonneg _).trans (hMdψ r hr))
  have h2 := abs_integral_eval_sub_le hk hx (hp j) (hMp j) (g := fun r ↦ 2 * ψ.eval r * r)
    (Mg := 2 * Mψ * R)
    ((continuousOn_const.mul (poly_eval_continuous ψ).continuousOn).mul continuousOn_id)
    fun r hr ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2), abs_of_nonneg (hr_nn r hr)]
      have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ r hr)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hMψ r hr) (by positivity))
        (hr_le_R r hr) (hr_nn r hr) (by positivity)
  have h3 := abs_integral_eval_sub_le hk hx (hρ j) (hMρ j)
    (g := fun r ↦ deriv Φd r * ψ.eval r * r ^ 2) (Mg := MΦd * Mψ * R ^ 2)
    ((hΦc.mul (poly_eval_continuous ψ).continuousOn).mul (continuousOn_id.pow 2)) fun r hr ↦ by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hMΦ0 : 0 ≤ MΦd := (abs_nonneg _).trans (hΦ_bound r (hj_sub hr))
      have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ r hr)
      exact mul_le_mul (mul_le_mul (hΦ_bound r (hj_sub hr)) (hMψ r hr) (abs_nonneg _) hMΦ0)
        (pow_le_pow_left₀ (hr_nn r hr) (hr_le_R r hr) 2) (sq_nonneg r) (by positivity)
  have hMρ0 : 0 ≤ Mρ := (abs_nonneg _).trans (hMρ j a ha_mem)
  have hMψ0 : 0 ≤ Mψ := (abs_nonneg _).trans (hMψ a ha_mem)
  have hMρe0 : 0 ≤ Mρe := (abs_nonneg _).trans (hMρe a ha_mem)
  have hh0 : 0 ≤ h := (hx.meshStep_pos j).le.trans (hh_step j)
  have h4 : |∫ r in a..b, (Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2)| ≤
      (((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) *
        (4 * Real.pi * G * Mρ * (R / 3) * Mρe) * Mψ * R ^ 2) * meshStep x j * h ^ (k + 1) := by
    let B : ℝ := 4 * Real.pi * G * ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * Mρ *
      h ^ (k + 1) * (R / 3) * (Mρe * Mψ * R ^ 2)
    have hρ_int_full : IntervalIntegrable (fun τ ↦ ρd τ * τ ^ 2) volume 0 (x (Fin.last N)) :=
      (hρ_cont_glob.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc
        (hx0 ▸ hx.monotone (Fin.zero_le _))
    have hcont4 : ContinuousOn
        (fun r ↦ |(Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2)|) (meshCell x j) :=
      ((hρe_cont.sub hΦc).mul (((poly_eval_continuous (ρhe j)).continuousOn.mul
        (poly_eval_continuous ψ).continuousOn).mul (continuousOn_id.pow 2))).abs
    have hbound4 : ∀ r ∈ Set.Ioo a b,
        |(Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2)| ≤ B := fun r hr ↦ by
      have hr_pos : 0 < r := lt_of_le_of_lt (hx0 ▸ hx.monotone (Fin.zero_le _)) hr.1
      have hr_glob : r ∈ Set.Ioo 0 (x (Fin.last N)) :=
        ⟨hr_pos, lt_of_lt_of_le hr.2 (hx.monotone (Fin.le_last _))⟩
      have hΦd_diff := abs_discretePotentialDeriv_sub_le hk hG hx hx0 hh_step hρ hMρ hρ_int_full
        (hx0 ▸ Ioo_subset_Icc_self hr_glob) hr_pos
      rw [← hpois r hr_glob] at hΦd_diff
      have hgpos := gaussRadauConst_pos k
      have hΦd_R : |Φhe' r - deriv Φd r| ≤ 4 * Real.pi * G *
          ((1 + gaussRadauConst k) / ((k + 1).factorial : ℝ)) * Mρ * h ^ (k + 1) * (R / 3) :=
        hΦd_diff.trans (mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hr_glob.2.le.trans hR_bound) (by positivity))
          (by positivity))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg r)]
      have hsub1 : |(ρhe j).eval r| * |ψ.eval r| * r ^ 2 ≤ Mρe * Mψ * R ^ 2 :=
        mul_le_mul (mul_le_mul (hMρe r (Ioo_subset_Icc_self hr))
          (hMψ r (Ioo_subset_Icc_self hr)) (abs_nonneg _) hMρe0)
          (pow_le_pow_left₀ hr_pos.le (hr_glob.2.le.trans hR_bound) 2)
          (sq_nonneg r) (mul_nonneg hMρe0 hMψ0)
      exact (mul_le_mul hΦd_R hsub1 (by positivity) (by positivity)).trans_eq rfl
    have hint_le : |∫ r in a..b, (Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2)| ≤
        ∫ _r in a..b, B :=
      (intervalIntegral.abs_integral_le_integral_abs (hx.le_succ j)).trans <| by
        refine intervalIntegral.integral_mono_ae_restrict (hx.le_succ j) (hint_c hcont4)
          intervalIntegrable_const ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [volume.ae_ne a, volume.ae_ne b] with r hr1 hr2 hr_icc
        exact hbound4 r ⟨lt_of_le_of_ne hr_icc.1 hr1.symm, lt_of_le_of_ne hr_icc.2 hr2⟩
    refine hint_le.trans_eq ?_; rw [intervalIntegral.integral_const, smul_eq_mul, ← meshStep_apply]
    dsimp only [B]; ring
  have hstep_le : meshStep x j ^ (k + 2) ≤ meshStep x j * h ^ (k + 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hx.meshStep_pos j).le (hh_step j) (k + 1)) (hx.meshStep_pos j).le
  rw [hsplit_eq]
  have htri := (abs_add_le
    (-(∫ r in a..b, (pe.eval r - pd r) * ((Polynomial.derivative ψ).eval r * r ^ 2)) -
      (∫ r in a..b, (pe.eval r - pd r) * (2 * ψ.eval r * r)) +
      (∫ r in a..b, (ρe.eval r - ρd r) * (deriv Φd r * ψ.eval r * r ^ 2)))
    (∫ r in a..b, (Φhe' r - deriv Φd r) * ((ρhe j).eval r * ψ.eval r * r ^ 2))).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (by rw [abs_neg]))
        le_rfl)) le_rfl)
  have hMp0 : 0 ≤ Mp := (abs_nonneg _).trans (hMp j a ha_mem)
  have hMdψ0 : 0 ≤ Mdψ := (abs_nonneg _).trans (hMdψ a ha_mem)
  have hMΦ0 : 0 ≤ MΦd := (abs_nonneg _).trans (hΦ_bound a (hj_sub ha_mem))
  have hgpos := gaussRadauConst_pos k
  have h1' := h1.trans (mul_le_mul_of_nonneg_left hstep_le (by positivity :
    0 ≤ (1 + gaussRadauConst k) / ((k + 1).factorial : ℝ) * Mp * (Mdψ * R ^ 2)))
  have h2' := h2.trans (mul_le_mul_of_nonneg_left hstep_le (by positivity :
    0 ≤ (1 + gaussRadauConst k) / ((k + 1).factorial : ℝ) * Mp * (2 * Mψ * R)))
  have h3' := h3.trans (mul_le_mul_of_nonneg_left hstep_le (by positivity :
    0 ≤ (1 + gaussRadauConst k) / ((k + 1).factorial : ℝ) * Mρ * (MΦd * Mψ * R ^ 2)))
  linarith

end WellBalancedFluxAndSource

/-! ### §3.4.4 Well-balanced semi-discrete DG scheme, Proposition 3.2 (`prop1`), and §4.1 -/

section WellBalancedSchemeAndProp1

/-- Cellwise well-balanced spatial operator `L_j(u_h, v) = F_j(u_h, v) + s_j^{wb}(u_h, v)`. -/
noncomputable def wbSpatialOpCell {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N)
    (v : Fin 3 → Fin N → ℝ[X]) : ℝ :=
  dgFluxCell γ x uh (wbInterfaceFlux bc k γ G θ x uh) j v + wbSourceCell k γ G θ x g0 uh j v
lemma wbSpatialOpCell_def {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : Fin 3 → Fin N → ℝ[X]) (j : Fin N)
    (v : Fin 3 → Fin N → ℝ[X]) :
    wbSpatialOpCell bc k γ G θ x g0 uh j v =
      dgFluxCell γ x uh (wbInterfaceFlux bc k γ G θ x uh) j v +
        wbSourceCell k γ G θ x g0 uh j v := rfl

/-- Well-balanced semi-discrete discontinuous Galerkin scheme for spherical Euler–Poisson. -/
def SatisfiesWBSemiDiscreteDG {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : ℝ → Fin 3 → Fin N → ℝ[X]) (t : ℝ) : Prop :=
  IsVectorBrokenPoly k (uh t) ∧
    ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
      deriv (fun τ ↦ ∫ r in x j.castSucc..x j.succ,
          (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) t =
        wbSpatialOpCell bc k γ G θ x g0 (uh t) j v
@[simp, grind =]
lemma satisfiesWBSemiDiscreteDG_iff {N : ℕ} (bc : OuterBC) (k : ℕ) (γ G : ℝ) (θ : ℝ → ℝ)
    (x : Fin (N + 1) → ℝ) (g0 : ℝ) (uh : ℝ → Fin 3 → Fin N → ℝ[X]) (t : ℝ) :
    SatisfiesWBSemiDiscreteDG bc k γ G θ x g0 uh t ↔
      IsVectorBrokenPoly k (uh t) ∧
        ∀ (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]), IsVectorBrokenPoly k v →
          deriv (fun τ ↦ ∫ r in x j.castSucc..x j.succ,
              (evalVectorCell (uh τ) j r ⬝ᵥ evalVectorCell v j r) * r ^ 2) t =
            wbSpatialOpCell bc k γ G θ x g0 (uh t) j v := Iff.rfl

/-- Exact well-balanced spatial operator vanishing: at the left Gauss–Radau projection
`uh0 = vectorGaussRadauProj k x (polytropicLaneEmdenState γ κ G lam θ)` of a positive polytropic
Lane–Emden equilibrium, `wbSpatialOpCell` vanishes identically for all `bc : OuterBC`, any
`g0 : ℝ`, every cell `j`, and every broken-polynomial test function `v`. -/
theorem prop1_well_balanced_spatialOp_eq_zero {N : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ)
    {γ κ G lam : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Set.Icc 0 (x (Fin.last N)),
      0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 : ℝ) (j : Fin N) (v : Fin 3 → Fin N → ℝ[X]) :
    let uex := polytropicLaneEmdenState γ κ G lam θ
    let uh0 := vectorGaussRadauProj k x uex
    wbSpatialOpCell bc k γ G θ x g0 uh0 j v = 0 := by
  intro uex uh0
  have hθ_nonneg : ∀ r ∈ Set.Icc (x 0) (x (Fin.last N)),
      0 ≤ θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam) := fun r hr ↦ (hθ_pos r (hx0 ▸ hr)).le
  obtain ⟨hρ0, _, hκ', hα', _, _⟩ := exact_center_recovery hN k hx0 hγ hκ hG hlam hθ0
  have heq_proj : equilibriumProj k γ G θ x uh0 = uh0 :=
    equilibriumProj_of_proj_eq hN k hx hx0 hγ hκ hG hlam hθ0 hθ_nonneg
  have hfluc : fluctuationPart k γ G θ x uh0 = 0 :=
    fluctuationPart_of_proj_eq_zero hN k hx hx0 hγ hκ hG hlam hθ0 hθ_nonneg
  have hρ_pos_face : ∀ m : Fin (N + 1), 0 < recoveredDensity γ G θ x uh0 (x m) := fun m ↦ by
    have hm_dom : x m ∈ Set.Icc 0 (x (Fin.last N)) :=
      ⟨hx0 ▸ hx.monotone (Fin.zero_le m), hx.monotone (Fin.le_last m)⟩
    rw [recoveredDensity_def, hρ0, hα']
    exact mul_pos hlam (Real.rpow_pos_of_pos (hθ_pos (x m) hm_dom) _)
  have hp_pos_face : ∀ m : Fin (N + 1), 0 < recoveredPressure γ G θ x uh0 (x m) := fun m ↦ by
    have hm_dom : x m ∈ Set.Icc 0 (x (Fin.last N)) :=
      ⟨hx0 ▸ hx.monotone (Fin.zero_le m), hx.monotone (Fin.le_last m)⟩
    rw [recoveredPressure_eq_polytropicPressure (hρ0.symm ▸ hlam)
      (hα' ▸ (hθ_pos (x m) hm_dom).le), hκ']
    exact polytropicPressure_pos hκ (hρ_pos_face m)
  have hflux_succ := (wbInterfaceFlux_eq_of_fluctuationPart_zero hN bc k hfluc hγ j.succ
    (hρ_pos_face j.succ) (hp_pos_face j.succ)).2.2
  have hflux_cast := (wbInterfaceFlux_eq_of_fluctuationPart_zero hN bc k hfluc hγ j.castSucc
    (hρ_pos_face j.castSucc) (hp_pos_face j.castSucc)).2.2
  have hmom0 : uh0 1 j = 0 := by rw [← heq_proj, equilibriumProj_one_eq_zero]; rfl
  have hphe : ∀ r, statePressure γ (evalVectorCell (equilibriumProj k γ G θ x uh0) j r) =
      statePressure γ (evalVectorCell uh0 j r) := fun r ↦ by rw [heq_proj]
  have hρhe : (equilibriumProj k γ G θ x uh0) 0 = uh0 0 := by rw [heq_proj]
  have hflux_vol : ∀ r, eulerFlux γ (evalVectorCell uh0 j r) =
      ![0, statePressure γ (evalVectorCell uh0 j r), 0] := fun r ↦ by
    have h1 : evalVectorCell uh0 j r 1 = 0 := by simp [evalVectorCell_apply, hmom0]
    ext i; fin_cases i
    · change evalVectorCell uh0 j r 1 = 0; exact h1
    · simp [eulerFlux_apply_one, evalVectorCell_apply, hmom0]
    · simp [eulerFlux_apply_two, evalVectorCell_apply, hmom0]
  have hsrc_std : ∀ r, eulerSource γ (evalVectorCell uh0 j r) r
        (discretePotentialDeriv G x g0 (uh0 0) r) =
      ![0, 2 * statePressure γ (evalVectorCell uh0 j r) / r -
        (uh0 0 j).eval r * discretePotentialDeriv G x g0 (uh0 0) r, 0] := fun r ↦ by
    ext i; fin_cases i
    · rfl
    · simp [eulerSource_apply_one, evalVectorCell_apply]
    · simp [eulerSource_apply_two, evalVectorCell_apply, hmom0]
  rw [wbSpatialOpCell_def, dgFluxCell_def, wbSourceCell_def, standardSourceCell_def,
    wbSourceCorrectionCell_def, hflux_succ, hflux_cast]
  have hd1 : ![0, recoveredPressure γ G θ x uh0 (x j.succ), 0] ⬝ᵥ vectorRightTrace x v j =
      recoveredPressure γ G θ x uh0 (x j.succ) * (v 1 j).eval (x j.succ) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hd2 : ![0, recoveredPressure γ G θ x uh0 (x j.castSucc), 0] ⬝ᵥ vectorLeftTrace x v j =
      recoveredPressure γ G θ x uh0 (x j.castSucc) * (v 1 j).eval (x j.castSucc) := by
    simp [dotProduct, Fin.sum_univ_three]
  have hi1 : (∫ r in x j.castSucc..x j.succ, (eulerFlux γ (evalVectorCell uh0 j r) ⬝ᵥ
        (fun i ↦ (Polynomial.derivative (v i j)).eval r)) * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, statePressure γ (evalVectorCell uh0 j r) *
          (Polynomial.derivative (v 1 j)).eval r * r ^ 2 :=
    intervalIntegral.integral_congr fun r _ ↦ by
      rw [hflux_vol r]; simp [dotProduct, Fin.sum_univ_three]
  have hi2 : (∫ r in x j.castSucc..x j.succ, (eulerSource γ (evalVectorCell uh0 j r) r
        (discretePotentialDeriv G x g0 (uh0 0) r) ⬝ᵥ evalVectorCell v j r) * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (2 * statePressure γ (evalVectorCell uh0 j r) / r -
          (uh0 0 j).eval r * discretePotentialDeriv G x g0 (uh0 0) r) * (v 1 j).eval r * r ^ 2 :=
    intervalIntegral.integral_congr fun r _ ↦ by
      rw [hsrc_std r]; simp [dotProduct, Fin.sum_univ_three]
  have hi3 : (∫ r in x j.castSucc..x j.succ,
      statePressure γ (evalVectorCell (equilibriumProj k γ G θ x uh0) j r) *
        (Polynomial.derivative (v 1 j)).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, statePressure γ (evalVectorCell uh0 j r) *
          (Polynomial.derivative (v 1 j)).eval r * r ^ 2 :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [hphe r]
  have hi4 : (∫ r in x j.castSucc..x j.succ,
      (2 * statePressure γ (evalVectorCell (equilibriumProj k γ G θ x uh0) j r) / r -
        ((equilibriumProj k γ G θ x uh0) 0 j).eval r *
          discretePotentialDeriv G x g0 ((equilibriumProj k γ G θ x uh0) 0) r) *
        (v 1 j).eval r * r ^ 2) =
      ∫ r in x j.castSucc..x j.succ, (2 * statePressure γ (evalVectorCell uh0 j r) / r -
          (uh0 0 j).eval r * discretePotentialDeriv G x g0 (uh0 0) r) * (v 1 j).eval r * r ^ 2 :=
    intervalIntegral.integral_congr fun r _ ↦ by rw [hphe r, hρhe]
  rw [hd1, hd2, hi1, hi2, hi3, hi4]; ring

/-- Semi-discrete well-balanced preservation: the stationary trajectory `fun _ ↦ uh0` of a
projected positive polytropic Lane–Emden equilibrium solves `SatisfiesWBSemiDiscreteDG` for all
`t : ℝ`. -/
theorem prop1_well_balanced_semiDiscrete {N : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ)
    {γ κ G lam : ℝ} {θ : ℝ → ℝ} {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hγ : 1 < γ) (hκ : 0 < κ) (hG : 0 < G) (hlam : 0 < lam) (hθ0 : θ 0 = 1)
    (hθ_pos : ∀ r ∈ Set.Icc 0 (x (Fin.last N)),
      0 < θ (r / laneEmdenAlpha (1 / (γ - 1)) κ G lam))
    (g0 : ℝ) (t : ℝ) :
    let uex := polytropicLaneEmdenState γ κ G lam θ
    let uh0 := vectorGaussRadauProj k x uex
    SatisfiesWBSemiDiscreteDG bc k γ G θ x g0 (fun _ ↦ uh0) t := by
  intro uex uh0; refine ⟨isVectorBrokenPoly_vectorGaussRadauProj k x uex, fun j v _ ↦ ?_⟩
  rw [deriv_const,
    prop1_well_balanced_spatialOp_eq_zero hN bc k hx hx0 hγ hκ hG hlam hθ0 hθ_pos g0 j v]

/-! ### §4.1 Concrete Polytrope Benchmark Witnesses (`n = 1` and `n = 5`) -/

/-- Exact radial scale `α = √2` for the `n = 1` (`γ = 2`, `κ = 1`, `G = 1/(4π)`, `λ = 1`)
polytrope. -/
theorem benchmark_n1_alpha : laneEmdenAlpha 1 1 (1 / (4 * Real.pi)) 1 = Real.sqrt 2 := by
  rw [laneEmdenAlpha_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; congr 1; field_simp; norm_num

/-- Exact density formula `ρ(r) = √2 sin(r / √2) / r` for the `n = 1` (`γ = 2`) polytrope on
`r > 0`. -/
theorem benchmark_n1_density {r : ℝ} (hr : 0 < r) :
    (polytropicLaneEmdenState 2 1 (1 / (4 * Real.pi)) 1 laneEmdenTheta1 r) 0 =
      Real.sqrt 2 * Real.sin (r / Real.sqrt 2) / r := by
  have h1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [polytropicLaneEmdenState_def, hydrostaticState_def, eulerState_apply_zero, h1,
    Real.rpow_one, one_mul, benchmark_n1_alpha,
    laneEmdenTheta1_of_ne_zero (div_ne_zero hr.ne' hsqrt_ne)]
  field_simp

/-- Exact pressure formula `p(r) = 2 sin^2(r / √2) / r^2` for the `n = 1` (`γ = 2`) polytrope on
`r > 0`. -/
theorem benchmark_n1_pressure {r : ℝ} (hr : 0 < r) :
    statePressure 2 (polytropicLaneEmdenState 2 1 (1 / (4 * Real.pi)) 1 laneEmdenTheta1 r) =
      2 * Real.sin (r / Real.sqrt 2) ^ 2 / r ^ 2 := by
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have h11 : (1 : ℝ) / 1 = 1 := by norm_num
  rw [polytropicLaneEmdenState_def, hydrostaticState_def, eulerState_def,
    statePressure_zero_momentum, show (2 : ℝ) - 1 = 1 by norm_num, mul_div_cancel₀ _ one_ne_zero,
    polytropicPressure_def, one_mul, h11, Real.rpow_one, one_mul, Real.rpow_two,
    benchmark_n1_alpha, laneEmdenTheta1_of_ne_zero (div_ne_zero hr.ne' hsqrt_ne), div_pow, div_pow]
  field_simp [hr.ne', hsqrt_ne]; rw [hsq, mul_comm]

/-- Well-balanced witness for the `γ = 2` (`n = 1`) polytrope: the projected equilibrium is
preserved by `SatisfiesWBSemiDiscreteDG` on any interval mesh `x` with `x 0 = 0` and
`x (Fin.last N) < √2 π`. -/
theorem benchmark_n1_well_balanced {N : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0)
    (hx_last : x (Fin.last N) < Real.sqrt 2 * Real.pi) (g0 t : ℝ) :
    let uex := polytropicLaneEmdenState 2 1 (1 / (4 * Real.pi)) 1 laneEmdenTheta1
    let uh0 := vectorGaussRadauProj k x uex
    SatisfiesWBSemiDiscreteDG bc k 2 (1 / (4 * Real.pi)) laneEmdenTheta1 x g0 (fun _ ↦ uh0) t := by
  have h1 : (1 : ℝ) / ((2 : ℝ) - 1) = 1 := by norm_num
  have hpos : ∀ r ∈ Set.Icc 0 (x (Fin.last N)),
      0 < laneEmdenTheta1 (r / laneEmdenAlpha (1 / ((2 : ℝ) - 1)) 1 (1 / (4 * Real.pi)) 1) := by
    intro r hr; rw [h1, benchmark_n1_alpha]
    have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by positivity)
    exact laneEmdenTheta1_pos ⟨div_nonneg hr.1 hsqrt_pos.le,
      (div_lt_iff₀ hsqrt_pos).mpr (lt_of_le_of_lt hr.2 (by linarith))⟩
  exact prop1_well_balanced_semiDiscrete hN bc k hx hx0 (by norm_num) (by norm_num)
    (div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)) one_pos laneEmdenTheta1_zero hpos g0 t

/-- Exact radial scale `α = √6` for the `n = 5` (`γ = 6/5`, `κ = 1`, `G = 1/(4π)`, `λ = 1`)
polytrope. -/
theorem benchmark_n5_alpha : laneEmdenAlpha 5 1 (1 / (4 * Real.pi)) 1 = Real.sqrt 6 := by
  rw [laneEmdenAlpha_def]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; congr 1; field_simp; norm_num

/-- Exact density formula `ρ(r) = (1 + r^2 / 18)^{-5/2}` for the `n = 5` (`γ = 6/5`) polytrope. -/
theorem benchmark_n5_density (r : ℝ) :
    (polytropicLaneEmdenState (6 / 5) 1 (1 / (4 * Real.pi)) 1 laneEmdenTheta5 r) 0 =
      (1 + r ^ 2 / 18) ^ (-5 / 2 : ℝ) := by
  have h5 : (1 : ℝ) / (6 / 5 - 1) = 5 := by norm_num
  have hu_pos : 0 < 1 + r ^ 2 / 18 := by positivity
  have hdiv : (r / Real.sqrt 6) ^ 2 / 3 = r ^ 2 / 18 := by
    rw [div_pow, Real.sq_sqrt (by positivity)]; ring
  rw [polytropicLaneEmdenState_def, hydrostaticState_def, eulerState_apply_zero, one_mul, h5,
    benchmark_n5_alpha, laneEmdenTheta5_def, hdiv, one_div, Real.inv_rpow (Real.sqrt_nonneg _),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le, ← Real.rpow_neg hu_pos.le]; congr 1; norm_num

/-- Exact pressure formula `p(r) = (1 + r^2 / 18)^{-3}` for the `n = 5` (`γ = 6/5`) polytrope. -/
theorem benchmark_n5_pressure (r : ℝ) :
    statePressure (6 / 5)
        (polytropicLaneEmdenState (6 / 5) 1 (1 / (4 * Real.pi)) 1 laneEmdenTheta5 r) =
      (1 + r ^ 2 / 18) ^ (-3 : ℝ) := by
  have hu_pos : 0 < 1 + r ^ 2 / 18 := by positivity
  have hp : statePressure (6 / 5) (polytropicLaneEmdenState (6 / 5) 1 (1 / (4 * Real.pi)) 1
      laneEmdenTheta5 r) = ((polytropicLaneEmdenState (6 / 5) 1 (1 / (4 * Real.pi)) 1
      laneEmdenTheta5 r) 0) ^ (6 / 5 : ℝ) := by
    rw [polytropicLaneEmdenState_def, hydrostaticState_def, eulerState_def,
      statePressure_zero_momentum, mul_div_cancel₀ _ (by norm_num : (6 / 5 : ℝ) - 1 ≠ 0),
      polytropicPressure_def, one_mul]; rfl
  rw [hp, benchmark_n5_density, ← Real.rpow_mul hu_pos.le]; congr 1; norm_num

/-- Well-balanced witness for the `γ = 6/5` (`n = 5`) polytrope: the projected equilibrium is
preserved by `SatisfiesWBSemiDiscreteDG` on any interval mesh `x` with `x 0 = 0`. -/
theorem benchmark_n5_well_balanced {N : ℕ} (hN : 0 < N) (bc : OuterBC) (k : ℕ)
    {x : Fin (N + 1) → ℝ} (hx : IsIntervalMesh x) (hx0 : x 0 = 0) (g0 t : ℝ) :
    let uex := polytropicLaneEmdenState (6 / 5) 1 (1 / (4 * Real.pi)) 1 laneEmdenTheta5
    let uh0 := vectorGaussRadauProj k x uex
    SatisfiesWBSemiDiscreteDG bc k (6 / 5) (1 / (4 * Real.pi)) laneEmdenTheta5 x g0
      (fun _ ↦ uh0) t :=
  prop1_well_balanced_semiDiscrete hN bc k hx hx0 (by norm_num) (by norm_num)
    (div_pos one_pos (mul_pos (by norm_num) Real.pi_pos)) one_pos laneEmdenTheta5_zero
    (fun _ _ ↦ laneEmdenTheta5_pos _) g0 t

end WellBalancedSchemeAndProp1

end Papers.arxiv_2205_04448
