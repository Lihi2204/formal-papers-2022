/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MassAction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Reaction Networks and Orthant Dynamics for Vertical Andronov--Hopf Systems

Mass-action chemical reaction network models, stoichiometric rank identities, orthant and boundary
invariance theorems, and benchmark oscillatory systems for Murad Banaji, Balázs Boros, and Josef
Hofbauer, *The smallest bimolecular mass-action system with a vertical Andronov--Hopf bifurcation*
(`arXiv:2210.06119`), formalized under standard Lean axioms.

Every reaction network is modeled directly on `ODE.MassActionNetwork` from
`PaperLib.Analysis.ODE.MassAction`:

- **Bimolecularity and state-space orthants**: `Papers.«arxiv-2210.06119».IsBimolecular` bounding
  the
  molecularity of every complex by `2`, together with the closed nonnegative orthant
  `Papers.«arxiv-2210.06119».nonnegOrthant3` (`ℝ³_{≥ 0}`) and open positive orthant
  `Papers.«arxiv-2210.06119».posOrthant3` (`ℝ³_+`), their interior/closure relations, and the facet
  characterization of `frontier nonnegOrthant3`.
- **The exceptional three-species four-reaction network**:
  `Papers.«arxiv-2210.06119».verticalHopfNetwork`
  (`Z + X → 2X`, `X + Y → 2Y`, `Y + Z → 0`, `0 → 2Z`) and its companion member
  `Papers.«arxiv-2210.06119».verticalHopfAltNetwork` (`0 → Z` in place of `0 → 2Z`), proved
  loopless,
  bimolecular, with distinct complexes, stoichiometric rank `3`, and mass-action drift equal to
  `Papers.«arxiv-2210.06119».verticalHopfField`.
- **Smoothness, orthant invariance, and boundary dynamics**: real-analyticity and `C^∞` smoothness
  of `verticalHopfField`, forward invariance of `nonnegOrthant3`, integrating-factor invariance and
  positivity preservation for the `x`- and `y`-facets, strict positivity of `z(t)` for `t > a`
  under `κ_4 > 0` (yielding forward invariance of `posOrthant3` and immediate entry into
  `posOrthant3` from `x(0) > 0, y(0) > 0, z(0) ≥ 0`), and the coordinate-sum derivative identity
  `d/dt (x + y + z) = 2 κ_4 - 2 κ_3 y z`.
- **Benchmark oscillatory mass-action networks**:
  - `Papers.«arxiv-2210.06119».lotkaNetwork`: rank-`2` bimolecular Lotka network, drift identity,
    unique
    positive equilibrium `(κ_3 / κ_2, κ_1 / κ_2)`, and conserved quantity
    `x^{κ_3} y^{κ_1} e^{-κ_2 (x + y)}`.
  - `Papers.«arxiv-2210.06119».ivanovaNetwork`: rank-`2` bimolecular Ivanova network, drift
    identity,
    invariance of each simplex `Δ_c = {x ∈ ℝ³_+ | x + y + z = c}`, unique equilibrium on `Δ_c`,
    and conserved quantity `x^{κ_3} y^{κ_1} z^{κ_2}`.
  - `Papers.«arxiv-2210.06119».mayLeonardNetwork`: rank-`3` nine-reaction cyclically symmetric
    May--Leonard
    network, drift identity, unique positive equilibrium `(γ / (α + β)) • (1, 1, 1)`, and at the
    critical parameter `α = 2 β`, invariance of the simplex `x + y + z = γ / β`, constancy of the
    first integral `x y z / (x + y + z)³` on `ℝ³_+`, and invariance of the positive diagonal
    `x = y = z`.

## Main declarations

- `Papers.«arxiv-2210.06119».IsBimolecular`, `Papers.«arxiv-2210.06119».nonnegOrthant3`,
  `Papers.«arxiv-2210.06119».posOrthant3`, `Papers.«arxiv-2210.06119».frontier_nonnegOrthant3`,
  `Papers.«arxiv-2210.06119».closure_posOrthant3_eq_nonnegOrthant3`,
  `Papers.«arxiv-2210.06119».interior_nonnegOrthant3_eq_posOrthant3`.
- `Papers.«arxiv-2210.06119».verticalHopfNetwork`,
  `Papers.«arxiv-2210.06119».verticalHopfAltNetwork`,
  `Papers.«arxiv-2210.06119».verticalHopfField`,
  `Papers.«arxiv-2210.06119».stoichiometricRank_verticalHopfNetwork`,
  `Papers.«arxiv-2210.06119».massActionDrift_verticalHopfNetwork`,
  `Papers.«arxiv-2210.06119».massActionDrift_verticalHopfAltNetwork`,
  `Papers.«arxiv-2210.06119».analyticOnNhd_verticalHopfField`.
- `Papers.«arxiv-2210.06119».nonnegOrthant3_along_verticalHopfField_Icc`,
  `Papers.«arxiv-2210.06119».nonnegOrthant3_along_verticalHopfField_Ici`,
  `Papers.«arxiv-2210.06119».coord_zero_eq_zero_iff_forall_Icc`,
  `Papers.«arxiv-2210.06119».coord_zero_pos_of_pos_Icc`,
  `Papers.«arxiv-2210.06119».coord_one_eq_zero_iff_forall_Icc`,
  `Papers.«arxiv-2210.06119».coord_one_pos_of_pos_Icc`,
  `Papers.«arxiv-2210.06119».coord_two_pos_Ioc`, `Papers.«arxiv-2210.06119».coord_two_pos_Icc`,
  `Papers.«arxiv-2210.06119».posOrthant3_along_verticalHopfField_Icc`,
  `Papers.«arxiv-2210.06119».posOrthant3_on_Ioc_of_nonnegOrthant3_pos_zero_one`,
  `Papers.«arxiv-2210.06119».hasDerivWithinAt_sum_coords_verticalHopfField`.
- `Papers.«arxiv-2210.06119».lotkaNetwork`, `Papers.«arxiv-2210.06119».lotkaField`,
  `Papers.«arxiv-2210.06119».lotkaIntegral`,
  `Papers.«arxiv-2210.06119».hasDerivAt_lotkaIntegral_eq_zero`.
- `Papers.«arxiv-2210.06119».ivanovaNetwork`, `Papers.«arxiv-2210.06119».ivanovaField`,
  `Papers.«arxiv-2210.06119».ivanovaSimplex`, `Papers.«arxiv-2210.06119».ivanovaIntegral`,
  `Papers.«arxiv-2210.06119».hasDerivAt_ivanovaIntegral_eq_zero`.
- `Papers.«arxiv-2210.06119».mayLeonardNetwork`, `Papers.«arxiv-2210.06119».mayLeonardField`,
  `Papers.«arxiv-2210.06119».mayLeonardSimplex`, `Papers.«arxiv-2210.06119».mayLeonardIntegral`,
  `Papers.«arxiv-2210.06119».mayLeonardDiagonal`,
  `Papers.«arxiv-2210.06119».mayLeonardIntegral_eq_const_Icc`,
  `Papers.«arxiv-2210.06119».mayLeonardDiagonal_invariant_Icc`.

## Source correspondence

- `sections/1_summary.tex` and `tikz/ivanova_rank3.tex`:
  - `\label{eq:ntw}`: `Papers.«arxiv-2210.06119».verticalHopfNetwork`,
    `Papers.«arxiv-2210.06119».verticalHopfAltNetwork`,
    `Papers.«arxiv-2210.06119».isBimolecular_verticalHopfNetwork`,
    `Papers.«arxiv-2210.06119».stoichiometricRank_verticalHopfNetwork`.
  - `\label{eq:ode}`: `Papers.«arxiv-2210.06119».verticalHopfField`,
    `Papers.«arxiv-2210.06119».massActionDrift_verticalHopfNetwork`,
    `Papers.«arxiv-2210.06119».massActionDrift_verticalHopfAltNetwork`, and the orthant/facet
    invariance
    lemmas used in `sections/3_analysis.tex`.
- `sections/2_context.tex`, `tikz/lotka_ivanova.tex`, and `tikz/may_leonard.tex`:
  - Bimolecularity definition: `Papers.«arxiv-2210.06119».IsBimolecular`.
  - Lotka and Ivanova benchmark systems: `Papers.«arxiv-2210.06119».lotkaNetwork`,
    `Papers.«arxiv-2210.06119».lotkaField`, `Papers.«arxiv-2210.06119».lotkaIntegral`,
    `Papers.«arxiv-2210.06119».ivanovaNetwork`, `Papers.«arxiv-2210.06119».ivanovaField`,
    `Papers.«arxiv-2210.06119».ivanovaSimplex`, `Papers.«arxiv-2210.06119».ivanovaIntegral`.
  - `\label{eq:9reactions}`: `Papers.«arxiv-2210.06119».mayLeonardNetwork`,
    `Papers.«arxiv-2210.06119».mayLeonardField`, `Papers.«arxiv-2210.06119».mayLeonardSimplex`,
    `Papers.«arxiv-2210.06119».mayLeonardIntegral`, `Papers.«arxiv-2210.06119».mayLeonardDiagonal`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory Matrix ODE ODE.MassActionNetwork Set
open scoped intervalIntegral Topology

open ODE

namespace Papers.arxiv_2210_06119

/-! ## 1. Bimolecularity and Three-Species State-Space Orthants -/

/-- A mass-action chemical reaction network is **bimolecular** when every complex has total
stoichiometric molecularity at most `2`. -/
def IsBimolecular {σ κ ρ R : Type*} [Fintype σ] (M : ODE.MassActionNetwork σ κ ρ R) : Prop :=
  ∀ u : κ, ∑ i : σ, M.complexMatrix i u ≤ 2

theorem isBimolecular_def {σ κ ρ R : Type*} [Fintype σ] (M : ODE.MassActionNetwork σ κ ρ R) :
    IsBimolecular M ↔ ∀ u : κ, ∑ i : σ, M.complexMatrix i u ≤ 2 := Iff.rfl

@[simp, grind =] theorem isBimolecular_iff {σ κ ρ R : Type*} [Fintype σ]
    (M : ODE.MassActionNetwork σ κ ρ R) :
    IsBimolecular M ↔ ∀ u : κ, ∑ i : σ, M.complexMatrix i u ≤ 2 := Iff.rfl

/-- The closed nonnegative orthant `ℝ³_{≥ 0} = {x : Fin 3 → ℝ | ∀ i, 0 ≤ x i}`. -/
def nonnegOrthant3 : Set (Fin 3 → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem nonnegOrthant3_def : nonnegOrthant3 = {x | ∀ i, 0 ≤ x i} := rfl

@[simp, grind =] theorem mem_nonnegOrthant3_iff {x : Fin 3 → ℝ} :
    x ∈ nonnegOrthant3 ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- Coordinatewise characterization of membership in `nonnegOrthant3`. -/
theorem mem_nonnegOrthant3_iff_coords {x : Fin 3 → ℝ} :
    x ∈ nonnegOrthant3 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 := by
  simp [Fin.forall_fin_succ]

private lemma nonnegOrthant3_eq_pi :
    nonnegOrthant3 = Set.univ.pi (fun _ : Fin 3 ↦ Ici (0 : ℝ)) := by
  ext x; simp [Pi.le_def]

/-- The nonnegative orthant `ℝ³_{≥ 0}` is closed in `Fin 3 → ℝ`. -/
theorem isClosed_nonnegOrthant3 : IsClosed nonnegOrthant3 := by
  rw [nonnegOrthant3_eq_pi]
  exact isClosed_set_pi fun _ _ ↦ isClosed_Ici

/-- The interior of `ℝ³_{≥ 0}` consists of vectors with all three coordinates strictly positive. -/
theorem interior_nonnegOrthant3 : interior nonnegOrthant3 = {x | ∀ i, 0 < x i} := by
  rw [nonnegOrthant3_eq_pi, interior_pi_set Set.finite_univ]
  ext x; simp

/-- The topological boundary of `ℝ³_{≥ 0}` is the union of its three coordinate facets. -/
theorem frontier_nonnegOrthant3 :
    frontier nonnegOrthant3 = {x ∈ nonnegOrthant3 | x 0 = 0 ∨ x 1 = 0 ∨ x 2 = 0} := by
  rw [frontier, isClosed_nonnegOrthant3.closure_eq, interior_nonnegOrthant3]
  ext x
  simp only [Set.mem_sdiff, mem_nonnegOrthant3_iff, Set.mem_ofPred_eq, not_forall, not_lt]
  constructor
  · rintro ⟨hnn, ⟨i, hi⟩⟩
    have h0 : x i = 0 := le_antisymm hi (hnn i)
    fin_cases i
    · exact ⟨hnn, Or.inl h0⟩
    · exact ⟨hnn, Or.inr (Or.inl h0)⟩
    · exact ⟨hnn, Or.inr (Or.inr h0)⟩
  · rintro ⟨hnn, h | h | h⟩
    · exact ⟨hnn, 0, h.le⟩
    · exact ⟨hnn, 1, h.le⟩
    · exact ⟨hnn, 2, h.le⟩

/-- The open positive orthant `ℝ³_+ = {x : Fin 3 → ℝ | ∀ i, 0 < x i}`. -/
def posOrthant3 : Set (Fin 3 → ℝ) := {x | ∀ i, 0 < x i}

theorem posOrthant3_def : posOrthant3 = {x | ∀ i, 0 < x i} := rfl

@[simp, grind =] theorem mem_posOrthant3_iff {x : Fin 3 → ℝ} :
    x ∈ posOrthant3 ↔ ∀ i, 0 < x i := Iff.rfl

/-- Coordinatewise characterization of membership in `posOrthant3`. -/
theorem mem_posOrthant3_iff_coords {x : Fin 3 → ℝ} :
    x ∈ posOrthant3 ↔ 0 < x 0 ∧ 0 < x 1 ∧ 0 < x 2 := by
  simp [Fin.forall_fin_succ]

private lemma posOrthant3_eq_pi :
    posOrthant3 = Set.univ.pi (fun _ : Fin 3 ↦ Ioi (0 : ℝ)) := by
  ext x; simp

/-- The positive orthant `ℝ³_+` is open in `Fin 3 → ℝ`. -/
theorem isOpen_posOrthant3 : IsOpen posOrthant3 := by
  rw [posOrthant3_eq_pi]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi

/-- Every point of the positive orthant belongs to the nonnegative orthant. -/
theorem posOrthant3_subset_nonnegOrthant3 : posOrthant3 ⊆ nonnegOrthant3 :=
  fun _ hx i ↦ (hx i).le

/-- The interior of `nonnegOrthant3` equals `posOrthant3`. -/
theorem interior_nonnegOrthant3_eq_posOrthant3 : interior nonnegOrthant3 = posOrthant3 :=
  interior_nonnegOrthant3

/-- The closure of `posOrthant3` equals `nonnegOrthant3`. -/
theorem closure_posOrthant3_eq_nonnegOrthant3 : closure posOrthant3 = nonnegOrthant3 := by
  rw [posOrthant3_eq_pi, nonnegOrthant3_eq_pi, closure_pi_set]
  ext x; simp [closure_Ioi, Pi.le_def]

/-- Set-difference characterization `frontier nonnegOrthant3 = nonnegOrthant3 \ posOrthant3`. -/
theorem frontier_nonnegOrthant3_eq_diff :
    frontier nonnegOrthant3 = nonnegOrthant3 \ posOrthant3 := by
  rw [frontier, isClosed_nonnegOrthant3.closure_eq, interior_nonnegOrthant3_eq_posOrthant3]

/-! ## 2. The Exceptional Three-Species Four-Reaction Network and Mass-Action ODE -/

/-- The exceptional three-species, seven-complex, four-reaction bimolecular mass-action network
`Z + X →[κ 0] 2X`, `X + Y →[κ 1] 2Y`, `Y + Z →[κ 2] 0`, `0 →[κ 3] 2Z`, with species
`(0: X, 1: Y, 2: Z)` and complexes `(0: Z+X, 1: 2X, 2: X+Y, 3: 2Y, 4: Y+Z, 5: 0, 6: 2Z)`. -/
def verticalHopfNetwork (κ : Fin 4 → ℝ) : ODE.MassActionNetwork (Fin 3) (Fin 7) (Fin 4) ℝ where
  complexMatrix :=
    Matrix.of ![![1, 2, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 2]]
  sourceComplex := ![0, 2, 4, 5]
  targetComplex := ![1, 3, 5, 6]
  rate := κ

theorem verticalHopfNetwork_def (κ : Fin 4 → ℝ) :
    verticalHopfNetwork κ =
      ⟨Matrix.of ![![1, 2, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 2]],
       ![0, 2, 4, 5], ![1, 3, 5, 6], κ⟩ := rfl
@[simp, grind =] theorem verticalHopfNetwork_complexMatrix (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).complexMatrix =
      Matrix.of ![![1, 2, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 2]] := rfl
@[simp, grind =] theorem verticalHopfNetwork_sourceComplex (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).sourceComplex = ![0, 2, 4, 5] := rfl
@[simp, grind =] theorem verticalHopfNetwork_targetComplex (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).targetComplex = ![1, 3, 5, 6] := rfl
@[simp, grind =] theorem verticalHopfNetwork_rate (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).rate = κ := rfl

/-- Mass-action polynomial drift vector field `(x(κ_1 z - κ_2 y), y(κ_2 x - κ_3 z),
z(-κ_3 y - κ_1 x) + 2 κ_4)` of `verticalHopfNetwork κ`. -/
def verticalHopfField (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (κ 0 * x 2 - κ 1 * x 1),
    x 1 * (κ 1 * x 0 - κ 2 * x 2),
    x 2 * (-κ 2 * x 1 - κ 0 * x 0) + 2 * κ 3]

theorem verticalHopfField_def (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    verticalHopfField κ x =
      ![x 0 * (κ 0 * x 2 - κ 1 * x 1),
        x 1 * (κ 1 * x 0 - κ 2 * x 2),
        x 2 * (-κ 2 * x 1 - κ 0 * x 0) + 2 * κ 3] := rfl
@[simp, grind =] theorem verticalHopfField_apply_zero (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    verticalHopfField κ x 0 = x 0 * (κ 0 * x 2 - κ 1 * x 1) := rfl
@[simp, grind =] theorem verticalHopfField_apply_one (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    verticalHopfField κ x 1 = x 1 * (κ 1 * x 0 - κ 2 * x 2) := rfl
@[simp, grind =] theorem verticalHopfField_apply_two (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    verticalHopfField κ x 2 = x 2 * (-κ 2 * x 1 - κ 0 * x 0) + 2 * κ 3 := rfl

/-- All seven complexes of `verticalHopfNetwork κ` have distinct stoichiometric columns. -/
theorem hasDistinctComplexes_verticalHopfNetwork (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; simp only [verticalHopfNetwork_complexMatrix]; decide

/-- None of the four reactions of `verticalHopfNetwork κ` is a self-loop. -/
theorem isLoopless_verticalHopfNetwork (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).IsLoopless := by
  rw [isLoopless_def]
  simp only [verticalHopfNetwork_sourceComplex, verticalHopfNetwork_targetComplex]; decide

/-- `verticalHopfNetwork κ` is bimolecular: every complex has molecularity at most `2`. -/
theorem isBimolecular_verticalHopfNetwork (κ : Fin 4 → ℝ) :
    IsBimolecular (verticalHopfNetwork κ) := by
  rw [isBimolecular_iff]; simp only [verticalHopfNetwork_complexMatrix]; decide

@[simp, grind =] theorem hasPosRates_verticalHopfNetwork_iff (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).HasPosRates ↔ ∀ i, 0 < κ i := Iff.rfl

@[simp, grind =] theorem hasNonnegRates_verticalHopfNetwork_iff (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).HasNonnegRates ↔ ∀ i, 0 ≤ κ i := Iff.rfl

/-- The stoichiometric subspace of `verticalHopfNetwork κ` spans `ℝ³` (`rank = 3`). -/
theorem stoichiometricRank_verticalHopfNetwork (κ : Fin 4 → ℝ) :
    (verticalHopfNetwork κ).stoichiometricRank ℝ = 3 := by
  let M := verticalHopfNetwork κ
  have htop : M.stoichiometricSubspace ℝ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have h0 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 0
    have h1 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 1
    have h3 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 3
    have hv : v =
        (v 0 + v 1) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 0) +
        v 1 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 1) +
        ((v 0 + v 1 + v 2) / 2) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 3) := by
      ext i; fin_cases i <;> simp [M] <;> ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h3)
  rw [stoichiometricRank_def, htop, finrank_top, Module.finrank_fin_fun]

/-- The mass-action ODE drift of `verticalHopfNetwork κ` coincides with `verticalHopfField κ`. -/
theorem massActionDrift_verticalHopfNetwork (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    (verticalHopfNetwork κ).massActionDrift x = verticalHopfField κ x := by
  ext i; fin_cases i <;>
    simp [massActionDrift_apply, massActionFlux_def, complexMonomial_def,
      Fin.sum_univ_four, Fin.prod_univ_three] <;> ring

/-- The companion three-species four-reaction network in the same dynamically equivalent
exceptional class, replacing `0 → 2Z` by `0 → Z`. -/
def verticalHopfAltNetwork (κ : Fin 4 → ℝ) : ODE.MassActionNetwork (Fin 3) (Fin 7) (Fin 4) ℝ where
  complexMatrix :=
    Matrix.of ![![1, 2, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 1]]
  sourceComplex := ![0, 2, 4, 5]
  targetComplex := ![1, 3, 5, 6]
  rate := κ

theorem verticalHopfAltNetwork_def (κ : Fin 4 → ℝ) :
    verticalHopfAltNetwork κ =
      ⟨Matrix.of ![![1, 2, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 1]],
       ![0, 2, 4, 5], ![1, 3, 5, 6], κ⟩ := rfl
@[simp, grind =] theorem verticalHopfAltNetwork_complexMatrix (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).complexMatrix =
      Matrix.of ![![1, 2, 1, 0, 0, 0, 0], ![0, 0, 1, 2, 1, 0, 0], ![1, 0, 0, 0, 1, 0, 1]] := rfl
@[simp, grind =] theorem verticalHopfAltNetwork_sourceComplex (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).sourceComplex = ![0, 2, 4, 5] := rfl
@[simp, grind =] theorem verticalHopfAltNetwork_targetComplex (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).targetComplex = ![1, 3, 5, 6] := rfl
@[simp, grind =] theorem verticalHopfAltNetwork_rate (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).rate = κ := rfl

/-- All seven complexes of `verticalHopfAltNetwork κ` are distinct. -/
theorem hasDistinctComplexes_verticalHopfAltNetwork (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; simp only [verticalHopfAltNetwork_complexMatrix]; decide

/-- `verticalHopfAltNetwork κ` is loopless. -/
theorem isLoopless_verticalHopfAltNetwork (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).IsLoopless := by
  rw [isLoopless_def]
  simp only [verticalHopfAltNetwork_sourceComplex, verticalHopfAltNetwork_targetComplex]; decide

/-- `verticalHopfAltNetwork κ` is bimolecular. -/
theorem isBimolecular_verticalHopfAltNetwork (κ : Fin 4 → ℝ) :
    IsBimolecular (verticalHopfAltNetwork κ) := by
  rw [isBimolecular_iff]; simp only [verticalHopfAltNetwork_complexMatrix]; decide

/-- `verticalHopfAltNetwork κ` has stoichiometric rank `3` over `ℝ`. -/
theorem stoichiometricRank_verticalHopfAltNetwork (κ : Fin 4 → ℝ) :
    (verticalHopfAltNetwork κ).stoichiometricRank ℝ = 3 := by
  let M := verticalHopfAltNetwork κ
  have htop : M.stoichiometricSubspace ℝ = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    have h0 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 0
    have h1 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 1
    have h3 := M.stoichiometricCol_mem_stoichiometricSubspace (S := ℝ) 3
    have hv : v =
        (v 0 + v 1) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 0) +
        v 1 • (fun i ↦ M.stoichiometricMatrixRing ℝ i 1) +
        (v 0 + v 1 + v 2) • (fun i ↦ M.stoichiometricMatrixRing ℝ i 3) := by
      ext i; fin_cases i <;> simp [M] <;> ring
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1))
      (Submodule.smul_mem _ _ h3)
  rw [stoichiometricRank_def, htop, finrank_top, Module.finrank_fin_fun]

/-- Replacing `0 → 2Z` by `0 → Z` yields `verticalHopfField` with `κ 3` rescaled to `κ 3 / 2`. -/
theorem massActionDrift_verticalHopfAltNetwork (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    (verticalHopfAltNetwork κ).massActionDrift x =
      verticalHopfField ![κ 0, κ 1, κ 2, κ 3 / 2] x := by
  ext i; fin_cases i <;>
    simp [massActionDrift_apply, massActionFlux_def, complexMonomial_def,
      Fin.sum_univ_four, Fin.prod_univ_three] <;> ring

/-! ## 3. Smoothness, Orthant Invariance, and Boundary Dynamics of `verticalHopfField` -/

/-- `verticalHopfField κ` is real-analytic at every point `x : Fin 3 → ℝ`. -/
theorem analyticAt_verticalHopfField (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    AnalyticAt ℝ (verticalHopfField κ) x := by
  have hp (i : Fin 3) : AnalyticAt ℝ (fun y : Fin 3 → ℝ ↦ y i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).analyticAt x
  refine analyticAt_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact (hp 0).mul ((analyticAt_const.mul (hp 2)).sub (analyticAt_const.mul (hp 1)))
  · exact (hp 1).mul ((analyticAt_const.mul (hp 0)).sub (analyticAt_const.mul (hp 2)))
  · exact ((hp 2).mul ((analyticAt_const.mul (hp 1)).sub (analyticAt_const.mul (hp 0)))).add
      analyticAt_const

/-- `verticalHopfField κ` is real-analytic on all of `Fin 3 → ℝ`. -/
theorem analyticOnNhd_verticalHopfField (κ : Fin 4 → ℝ) :
    AnalyticOnNhd ℝ (verticalHopfField κ) Set.univ :=
  fun x _ ↦ analyticAt_verticalHopfField κ x

/-- `verticalHopfField κ` is smooth (`C^∞`) on `Fin 3 → ℝ`. -/
theorem contDiff_verticalHopfField (κ : Fin 4 → ℝ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (verticalHopfField κ) := by
  rw [← funext (massActionDrift_verticalHopfNetwork κ)]
  exact (verticalHopfNetwork κ).contDiff_massActionDrift

/-- Forward invariance of `nonnegOrthant3` on `[a, b]` for `verticalHopfField κ` under nonnegative
rate constants. -/
theorem nonnegOrthant3_along_verticalHopfField_Icc {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {a b : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxa : x a ∈ nonnegOrthant3) : ∀ t ∈ Icc a b, x t ∈ nonnegOrthant3 := by
  refine (verticalHopfNetwork κ).nonneg_along_trajectory_of_hasDerivAt hκ hx_cont
    (fun t ht ↦ ?_) hxa
  rw [massActionDrift_verticalHopfNetwork]; exact hx_deriv t ht

/-- Forward invariance of `nonnegOrthant3` on `[a, ∞)` for `verticalHopfField κ` under nonnegative
rate constants. -/
theorem nonnegOrthant3_along_verticalHopfField_Ici {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {a : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxa : x a ∈ nonnegOrthant3) : ∀ t ∈ Ici a, x t ∈ nonnegOrthant3 := by
  refine (verticalHopfNetwork κ).nonneg_along_trajectory_on_Ici hκ hx_cont
    (fun t ht ↦ ?_) hxa
  rw [massActionDrift_verticalHopfNetwork]; exact hx_deriv t ht

/-- Forward invariance of `nonnegOrthant3` on `[0, ∞)` for `verticalHopfField κ` under nonnegative
rate constants. -/
theorem nonnegOrthant3_along_verticalHopfField_Ici_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 ≤ κ i)
    {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ∈ Ioi 0, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hx0 : x 0 ∈ nonnegOrthant3) : ∀ t ∈ Ici 0, x t ∈ nonnegOrthant3 :=
  nonnegOrthant3_along_verticalHopfField_Ici hκ hx_cont hx_deriv hx0

private theorem eq_const_Icc_of_hasDerivAt_zero {a b : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b))
    (hg_deriv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    ∀ t ∈ Icc a b, g t = g a := by
  have hdw : ∀ s ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) s := fun s hs ↦ by
    rw [interior_Icc] at hs; exact (hg_deriv s hs).hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hdw
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hdw
    (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

private theorem eq_mul_exp_integral_of_hasDerivAt_mul {a b : ℝ} {u g : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hu_deriv : ∀ t ∈ Ioo a b, HasDerivAt u (u t * g t) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    u t = u t₀ * Real.exp (∫ s in t₀..t, g s) := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hg_int : IntervalIntegrable g volume a b := hg_cont.intervalIntegrable_of_Icc hab
  let G : ℝ → ℝ := fun s ↦ ∫ τ in a..s, g τ
  have hG_cont : ContinuousOn G (Icc a b) := by
    simpa only [G, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  have hG_deriv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt G (g s) s := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hg_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)
    · exact (hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    · exact hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  let F : ℝ → ℝ := fun s ↦ u s * Real.exp (-G s)
  have hF_const := eq_const_Icc_of_hasDerivAt_zero
    (hu_cont.mul (Real.continuous_exp.comp_continuousOn hG_cont.neg))
    (fun s hs ↦ ((hu_deriv s hs).mul (hG_deriv s hs).neg.exp).congr_deriv (by ring))
  have hF_eq : F t = F t₀ := (hF_const t ht).trans (hF_const t₀ ht₀).symm
  have hint_at : IntervalIntegrable g volume a t :=
    hg_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2)
  have hint_at₀ : IntervalIntegrable g volume a t₀ :=
    hg_int.mono_set (by rw [uIcc_of_le hab, uIcc_of_le ht₀.1]; exact Icc_subset_Icc_right ht₀.2)
  have hG_sub : G t - G t₀ = ∫ s in t₀..t, g s :=
    intervalIntegral.integral_interval_sub_left hint_at hint_at₀
  have hmul := congrArg (· * Real.exp (G t)) hF_eq
  dsimp only [F] at hmul
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
    mul_assoc, ← Real.exp_add, neg_add_eq_sub, hG_sub] at hmul
  exact hmul

/-- Integrating-factor representation for the first coordinate `x(t)_0` along any `[a, b]`-solution
of `verticalHopfField κ`. -/
theorem coord_zero_eq_mul_exp_integral {κ : Fin 4 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    x t 0 = x t₀ 0 * Real.exp (∫ s in t₀..t, (κ 0 * x s 2 - κ 1 * x s 1)) := by
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  exact eq_mul_exp_integral_of_hasDerivAt_mul (hc 0)
    ((continuousOn_const.mul (hc 2)).sub (continuousOn_const.mul (hc 1)))
    (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 0) ht₀ ht

/-- Invariance of `{x | x 0 = 0}` along `[a, b]`-solutions of `verticalHopfField κ`. -/
theorem coord_zero_eq_zero_iff_forall_Icc {κ : Fin 4 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    x t₀ 0 = 0 ↔ ∀ t ∈ Icc a b, x t 0 = 0 := by
  refine ⟨fun h0 t ht ↦ ?_, fun h ↦ h t₀ ht₀⟩
  rw [coord_zero_eq_mul_exp_integral hx_cont hx_deriv ht₀ ht, h0, zero_mul]

/-- Strict positivity preservation of `x(t)_0` along `[a, b]`-solutions of `verticalHopfField κ`. -/
theorem coord_zero_pos_of_pos_Icc {κ : Fin 4 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hx0 : 0 < x t₀ 0) :
    ∀ t ∈ Icc a b, 0 < x t 0 := fun t ht ↦ by
  rw [coord_zero_eq_mul_exp_integral hx_cont hx_deriv ht₀ ht]
  exact mul_pos hx0 (Real.exp_pos _)

/-- Integrating-factor representation for the second coordinate `x(t)_1` along any `[a, b]`-solution
of `verticalHopfField κ`. -/
theorem coord_one_eq_mul_exp_integral {κ : Fin 4 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    x t 1 = x t₀ 1 * Real.exp (∫ s in t₀..t, (κ 1 * x s 0 - κ 2 * x s 2)) := by
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  exact eq_mul_exp_integral_of_hasDerivAt_mul (hc 1)
    ((continuousOn_const.mul (hc 0)).sub (continuousOn_const.mul (hc 2)))
    (fun s hs ↦ hasDerivAt_pi.mp (hx_deriv s hs) 1) ht₀ ht

/-- Invariance of `{x | x 1 = 0}` along `[a, b]`-solutions of `verticalHopfField κ`. -/
theorem coord_one_eq_zero_iff_forall_Icc {κ : Fin 4 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) :
    x t₀ 1 = 0 ↔ ∀ t ∈ Icc a b, x t 1 = 0 := by
  refine ⟨fun h1 t ht ↦ ?_, fun h ↦ h t₀ ht₀⟩
  rw [coord_one_eq_mul_exp_integral hx_cont hx_deriv ht₀ ht, h1, zero_mul]

/-- Strict positivity preservation of `x(t)_1` along `[a, b]`-solutions of `verticalHopfField κ`. -/
theorem coord_one_pos_of_pos_Icc {κ : Fin 4 → ℝ} {a b : ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (hx1 : 0 < x t₀ 1) :
    ∀ t ∈ Icc a b, 0 < x t 1 := fun t ht ↦ by
  rw [coord_one_eq_mul_exp_integral hx_cont hx_deriv ht₀ ht]
  exact mul_pos hx1 (Real.exp_pos _)

private theorem strictMonoOn_coord_two_mul_exp {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {a b : ℝ} (hab : a ≤ b) {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t) :
    StrictMonoOn (fun t ↦ x t 2 * Real.exp (∫ s in a..t, (κ 2 * x s 1 + κ 0 * x s 0)))
      (Icc a b) := by
  have hc (i : Fin 3) : ContinuousOn (fun s ↦ x s i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  let q : ℝ → ℝ := fun s ↦ κ 2 * x s 1 + κ 0 * x s 0
  have hq_cont : ContinuousOn q (Icc a b) :=
    (continuousOn_const.mul (hc 1)).add (continuousOn_const.mul (hc 0))
  have hq_int : IntervalIntegrable q volume a b := hq_cont.intervalIntegrable_of_Icc hab
  let Q : ℝ → ℝ := fun s ↦ ∫ τ in a..s, q τ
  have hQ_cont : ContinuousOn Q (Icc a b) := by
    simpa only [Q, uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hq_int left_mem_uIcc
  have hQ_deriv (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt Q (q s) s := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact hq_int.mono_set (by
        rw [uIcc_of_le hab, uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)
    · exact (hq_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    · exact hq_cont.continuousAt (Icc_mem_nhds hs.1 hs.2)
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
    ((hc 2).mul (Real.continuous_exp.comp_continuousOn hQ_cont))
    (f' := fun s ↦ 2 * κ 3 * Real.exp (Q s)) ?_ ?_
  · intro s hs; rw [interior_Icc] at hs
    exact ((hasDerivAt_pi.mp (hx_deriv s hs) 2).mul
      (hQ_deriv s hs).exp).congr_deriv (by simp [q]; ring) |>.hasDerivWithinAt
  · exact fun _ _ ↦ mul_pos (by linarith) (Real.exp_pos _)

/-- When `0 < κ 3` and `0 ≤ x(a)_2`, every `[a, b]`-solution of `verticalHopfField κ` satisfies
`0 < x(t)_2` for all `t ∈ (a, b]`. -/
theorem coord_two_pos_Ioc {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {a b : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxa2 : 0 ≤ x a 2) : ∀ t ∈ Ioc a b, 0 < x t 2 := by
  intro t ht
  have hab : a ≤ b := ht.1.le.trans ht.2
  have hlt := strictMonoOn_coord_two_mul_exp hκ3 hab hx_cont hx_deriv
    (left_mem_Icc.mpr hab) (Ioc_subset_Icc_self ht) ht.1
  simp only [intervalIntegral.integral_same, Real.exp_zero, mul_one] at hlt
  exact pos_of_mul_pos_left (hxa2.trans_lt hlt) (Real.exp_pos _).le

/-- When `0 < κ 3` and `0 < x(a)_2`, every `[a, b]`-solution of `verticalHopfField κ` satisfies
`0 < x(t)_2` for all `t ∈ [a, b]`. -/
theorem coord_two_pos_Icc {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {a b : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxa2 : 0 < x a 2) : ∀ t ∈ Icc a b, 0 < x t 2 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · exact hxa2
  · exact coord_two_pos_Ioc hκ3 hx_cont hx_deriv hxa2.le t ⟨hlt, ht.2⟩

/-- Forward invariance of the open positive orthant `posOrthant3` on `[a, b]` for
`verticalHopfField κ` when `0 < κ 3`. -/
theorem posOrthant3_along_verticalHopfField_Icc {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {a b : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxa : x a ∈ posOrthant3) : ∀ t ∈ Icc a b, x t ∈ posOrthant3 := by
  intro t ht i
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  fin_cases i
  · exact coord_zero_pos_of_pos_Icc hx_cont hx_deriv ha_mem (hxa 0) t ht
  · exact coord_one_pos_of_pos_Icc hx_cont hx_deriv ha_mem (hxa 1) t ht
  · exact coord_two_pos_Icc hκ3 hx_cont hx_deriv (hxa 2) t ht

/-- Forward invariance of the open positive orthant `posOrthant3` on `[a, ∞)` for
`verticalHopfField κ` when `0 < κ 3`. -/
theorem posOrthant3_along_verticalHopfField_Ici {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {a : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hxa : x a ∈ posOrthant3) : ∀ t ∈ Ici a, x t ∈ posOrthant3 := fun t ht ↦
  posOrthant3_along_verticalHopfField_Icc hκ3
    (hx_cont.mono fun _ hs ↦ hs.1) (fun _ hs ↦ hx_deriv _ hs.1) hxa t ⟨ht, le_rfl⟩

/-- Any `[0, T]`-solution of `verticalHopfField κ` with `0 < κ 3`, `x 0 ∈ nonnegOrthant3`,
`0 < x 0 0`, and `0 < x 0 1` enters `posOrthant3` for all `t ∈ (0, T]`. -/
theorem posOrthant3_on_Ioc_of_nonnegOrthant3_pos_zero_one {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {T : ℝ} {x : ℝ → Fin 3 → ℝ} (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hx0 : x 0 ∈ nonnegOrthant3) (hx00 : 0 < x 0 0) (hx01 : 0 < x 0 1) :
    ∀ t ∈ Ioc 0 T, x t ∈ posOrthant3 := by
  intro t ht i
  have h0_mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.le.trans ht.2⟩
  fin_cases i
  · exact coord_zero_pos_of_pos_Icc hx_cont hx_deriv h0_mem hx00 t (Ioc_subset_Icc_self ht)
  · exact coord_one_pos_of_pos_Icc hx_cont hx_deriv h0_mem hx01 t (Ioc_subset_Icc_self ht)
  · exact coord_two_pos_Ioc hκ3 hx_cont hx_deriv (hx0 2) t ht

/-- Every complete solution of `verticalHopfField κ` on `ℝ` remaining in `nonnegOrthant3` has
strictly positive third coordinate `0 < x(t)_2` at every time `t : ℝ` when `0 < κ 3`. -/
theorem coord_two_pos_of_complete_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ3 : 0 < κ 3)
    {x : ℝ → Fin 3 → ℝ} (hx_deriv : ∀ t : ℝ, HasDerivAt x (verticalHopfField κ (x t)) t)
    (hx_nn : ∀ t : ℝ, x t ∈ nonnegOrthant3) (t : ℝ) : 0 < x t 2 := by
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  exact coord_two_pos_Ioc hκ3 (a := t - 1) (b := t) hcont.continuousOn
    (fun s _ ↦ hx_deriv s) (hx_nn (t - 1) 2) t ⟨by linarith, le_rfl⟩

/-- Algebraic sum of the coordinates of `verticalHopfField κ x`. -/
theorem sum_verticalHopfField (κ : Fin 4 → ℝ) (x : Fin 3 → ℝ) :
    verticalHopfField κ x 0 + verticalHopfField κ x 1 + verticalHopfField κ x 2 =
      2 * κ 3 - 2 * κ 2 * x 1 * x 2 := by
  simp only [verticalHopfField_apply_zero, verticalHopfField_apply_one,
    verticalHopfField_apply_two]; ring

/-- Derivative of `x(t)_0 + x(t)_1 + x(t)_2` within `s` along solutions of `verticalHopfField κ`. -/
theorem hasDerivWithinAt_sum_coords_verticalHopfField {κ : Fin 4 → ℝ} {x : ℝ → Fin 3 → ℝ}
    {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x (verticalHopfField κ (x t)) s t) :
    HasDerivWithinAt (fun τ ↦ x τ 0 + x τ 1 + x τ 2) (2 * κ 3 - 2 * κ 2 * x t 1 * x t 2) s t := by
  have hc := hasDerivWithinAt_pi.mp hx
  exact (((hc 0).add (hc 1)).add (hc 2)).congr_deriv (sum_verticalHopfField κ (x t))

/-- Derivative of `x(t)_0 + x(t)_1 + x(t)_2` along solutions of `verticalHopfField κ`. -/
theorem hasDerivAt_sum_coords_verticalHopfField {κ : Fin 4 → ℝ} {x : ℝ → Fin 3 → ℝ}
    {t : ℝ} (hx : HasDerivAt x (verticalHopfField κ (x t)) t) :
    HasDerivAt (fun τ ↦ x τ 0 + x τ 1 + x τ 2) (2 * κ 3 - 2 * κ 2 * x t 1 * x t 2) t :=
  hasDerivWithinAt_univ.mp (hasDerivWithinAt_sum_coords_verticalHopfField
    (hasDerivWithinAt_univ.mpr hx))

end Papers.arxiv_2210_06119
