module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.C. Alvarez, J. Bruining, D. Marchesin,
   "Nonlinear wave interactions in geochemical modeling", arXiv:2207.05625 (arXiv:2207.05625v1),
   https://arxiv.org/abs/2207.05625, DOI: https://doi.org/10.1016/j.jde.2022.12.034. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2207_05625.ConservationSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Traveling Shocks, Rankine–Hugoniot Jump System, and Minor Reduction

Formalization of the traveling shock integral conservation balance from Section 1 and the
Rankine–Hugoniot jump system, three-component row vectors, `3 × 3` determinant minor
characterization, and 3D cross-product reduction of the projected `(s, y)` Hugoniot locus from
Section 5 of A. C. Alvarez, J. Bruining, and D. Marchesin, *Nonlinear wave
interactions in geochemical modeling* (`arXiv:2207.05625v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2207_05625.RankineHugoniotEq`, `Papers.arxiv_2207_05625.accJump`,
  `Papers.arxiv_2207_05625.rhVector`: Rankine–Hugoniot jump condition across left and right
  states `(sL, yL, uL)` and `(sR, yR, uR)` at shock speed `σ`, Darcy-velocity-independent species
  accumulation jump `[G_i]`, and repaired three-component Rankine–Hugoniot row vector `Φ_i`
  satisfying `Φ_i ⬝ᵥ ![σ, uR, uL] = 0 ↔ RankineHugoniotEq`
  (`Papers.arxiv_2207_05625.rhVector_dotProduct_eq_zero_iff`).
- `Papers.arxiv_2207_05625.rhVector_zero_eq_expanded`,
  `Papers.arxiv_2207_05625.rhVector_zero_of_porosity_one`: exact porosity-weighted fluid and
  rock surface-complexation expansion of `Φ_{i1}` and specialization at unit porosity `φ = 1`.
- `Papers.arxiv_2207_05625.travelingShock`,
  `Papers.arxiv_2207_05625.integral_accumulation_travelingShock_eq`,
  `Papers.arxiv_2207_05625.hasDerivAt_integral_accumulation_travelingShock`,
  `Papers.arxiv_2207_05625.integral_conservation_travelingShock_iff`,
  `Papers.arxiv_2207_05625.integral_conservation_travelingShock_boundary_iff`: piecewise
  constant traveling shock profile `U(x, t)` moving at speed `σ`, exact splitting of the spatial
  interval integral of species accumulation across `x = σ t`, time differentiation on any
  straddling interval `a < σ t < b`, and equivalence of the integral conservation law with
  `RankineHugoniotEq`.
- `Papers.arxiv_2207_05625.rowTripleMat`,
  `Papers.arxiv_2207_05625.det_transpose_rowTripleMat`,
  `Papers.arxiv_2207_05625.exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero`,
  `Papers.arxiv_2207_05625.exists_ne_zero_dotProduct_eq_zero_iff_det_pairwise_eq_zero`,
  `Papers.arxiv_2207_05625.dotProduct_eq_zero_iff_mem_span_crossProduct`,
  `Papers.arxiv_2207_05625.exists_ne_zero_dotProduct_eq_zero_iff_of_linearIndependent`:
  general `3 × 3` minor characterization of families of vectors in `ℝ³` admitting a common
  nonzero orthogonal vector and reduction to `k ∉ {i₁, i₂}` via 3D cross-product duality when
  `![Φ i₁, Φ i₂]` is linearly independent.
- `Papers.arxiv_2207_05625.hugoniotLocus`,
  `Papers.arxiv_2207_05625.mem_hugoniotLocus_iff_exists_rankineHugoniotEq`,
  `Papers.arxiv_2207_05625.mem_hugoniotLocus_iff_det_eq_zero`,
  `Papers.arxiv_2207_05625.mem_hugoniotLocus_iff_det_pairwise_eq_zero`,
  `Papers.arxiv_2207_05625.mem_hugoniotLocus_iff_of_linearIndependent`,
  `Papers.arxiv_2207_05625.card_hugoniot_reduced_indices`: projected `(s, y)` Hugoniot locus,
  its full and pairwise-distinct `3 × 3` determinant characterizations, and reduction to `m`
  equations on `Fin (m + 2)`.

## Source correspondence

- Equations `\eqref{eqrt2}` and `\eqref{eqrt2a}` and Rankine–Hugoniot weak conservation balance
  (`Surfacecomplexx1.tex`, lines 176–205): `travelingShock`, `travelingShock_zero_of_lt`,
  `travelingShock_zero_of_gt`, `integral_accumulation_travelingShock_eq`,
  `hasDerivAt_integral_accumulation_travelingShock`, `integral_conservation_travelingShock_iff`,
  `integral_conservation_travelingShock_boundary_iff`, `rankineHugoniotEq_iff_left_sub_right`.
- Equations `\eqref{rh1aa}` and `\eqref{rank1}` (`Surfacecomplexx1.tex`, lines 682–696):
  `RankineHugoniotEq`, `rankineHugoniotEq_iff_fluxBaseMap`, `rankineHugoniotEq_iff_accJump`,
  `accJump`, `rhVector`, `rhVector_zero_eq_expanded`, `rhVector_zero_of_porosity_one`,
  `rhVector_dotProduct_speedVec`, `rhVector_dotProduct_eq_zero_iff`.
- Equation `\eqref{hl1a}` (`Surfacecomplexx1.tex`, lines 698–704): `hugoniotLocus`,
  `rowTripleMat`, `det_transpose_rowTripleMat`,
  `exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero`,
  `exists_ne_zero_dotProduct_eq_zero_iff_det_pairwise_eq_zero`,
  `mem_hugoniotLocus_iff_det_eq_zero`, `mem_hugoniotLocus_iff_det_pairwise_eq_zero`.
- Equation `\eqref{hl2a1}` (`Surfacecomplexx1.tex`, lines 706–713):
  `dotProduct_eq_zero_iff_mem_span_crossProduct`,
  `exists_ne_zero_dotProduct_eq_zero_iff_of_linearIndependent`,
  `mem_hugoniotLocus_iff_of_linearIndependent`, `card_hugoniot_reduced_indices`.

## Formalization Notes

- In line 693 of `Surfacecomplexx1.tex`, the displayed component formula
  `Φ_{i1} = s^+(ρ_{wi}^+ - ρ_{oi}^+) + ρ_{oi}^+ - (s^-(ρ_{wi}^- - ρ_{oi}^-) + ρ_{oi}^-) +
  (ρ_{ri}^+ - ρ_{ri}^+)` omits the porosity factor `φ` on the fluid jump and `1 - φ` on the rock
  adsorption jump, and writes `ρ_{ri}^+ - ρ_{ri}^+` (`= 0`) in place of `ρ_{ri}^+ - ρ_{ri}^-`.
  Defining component `0` of `rhVector` as `G_i(s^+, y^+) - G_i(s^-, y^-)` preserves exact
  equivalence between `\eqref{rh1aa}` and `\eqref{rank1}` (`rhVector_dotProduct_eq_zero_iff`) and
  expands to `φ * (sR * [ρ_i^+] + ρ_{oi}^+ - (sL * [ρ_i^-] + ρ_{oi}^-)) +
  (1 - φ) * (ρ_{ri}^+ - ρ_{ri}^-)` (`rhVector_zero_eq_expanded`), while
  `rhVector_zero_of_porosity_one` recovers the unscaled fluid jump at `φ = 1`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2207_05625

open Matrix

/-! ### Rankine–Hugoniot Jump Equations and Three-Component Row Vectors -/

section RankineHugoniotDefs

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
  (sL : ℝ) (yL : EuclideanSpace ℝ (Fin m)) (uL : ℝ)
  (sR : ℝ) (yR : EuclideanSpace ℝ (Fin m)) (uR : ℝ) (σ : ℝ)

/-- Rankine–Hugoniot jump condition across left state `(sL, yL, uL)` and right state
`(sR, yR, uR)` with shock propagation speed `σ`:
`uR F_i(sR, yR) - uL F_i(sL, yL) = σ (G_i(sR, yR, uR) - G_i(sL, yL, uL))` for all species `i`. -/
def RankineHugoniotEq : Prop :=
  ∀ i : Fin (m + 2), fluxMap rw ro f (sR, yR, uR) i - fluxMap rw ro f (sL, yL, uL) i =
    σ * (accumulationMap φ rw ro rr (sR, yR, uR) i - accumulationMap φ rw ro rr (sL, yL, uL) i)

/-- Definitional unfolding of `RankineHugoniotEq`. -/
lemma rankineHugoniotEq_def :
    RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ =
      ∀ i : Fin (m + 2), fluxMap rw ro f (sR, yR, uR) i - fluxMap rw ro f (sL, yL, uL) i =
        σ * (accumulationMap φ rw ro rr (sR, yR, uR) i -
          accumulationMap φ rw ro rr (sL, yL, uL) i) := rfl

@[simp, grind =] lemma rankineHugoniotEq_iff :
    RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ ↔
      ∀ i : Fin (m + 2), fluxMap rw ro f (sR, yR, uR) i - fluxMap rw ro f (sL, yL, uL) i =
        σ * (accumulationMap φ rw ro rr (sR, yR, uR) i -
          accumulationMap φ rw ro rr (sL, yL, uL) i) := Iff.rfl

/-- Equivalent left-minus-right formulation `F(U^-) - F(U^+) = σ (G(U^-) - G(U^+))` of
`RankineHugoniotEq`. -/
theorem rankineHugoniotEq_iff_left_sub_right :
    RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ ↔
      ∀ i : Fin (m + 2), fluxMap rw ro f (sL, yL, uL) i - fluxMap rw ro f (sR, yR, uR) i =
        σ * (accumulationMap φ rw ro rr (sL, yL, uL) i -
          accumulationMap φ rw ro rr (sR, yR, uR) i) := by
  rw [rankineHugoniotEq_iff]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Species accumulation jump `[G_i] = G_i(sR, yR, 0) - G_i(sL, yL, 0)` between `(sL, yL)` and
`(sR, yR)`, independent of Darcy velocities. -/
def accJump (i : Fin (m + 2)) : ℝ :=
  accumulationMap φ rw ro rr (sR, yR, 0) i - accumulationMap φ rw ro rr (sL, yL, 0) i

/-- Definitional unfolding of `accJump`. -/
lemma accJump_def (i : Fin (m + 2)) :
    accJump φ rw ro rr sL yL sR yR i =
      accumulationMap φ rw ro rr (sR, yR, 0) i - accumulationMap φ rw ro rr (sL, yL, 0) i := rfl

@[simp, grind =] lemma accJump_self (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 2)) :
    accJump φ rw ro rr s y s y i = 0 := by rw [accJump_def, sub_self]

/-- Because `accumulationMap` does not depend on Darcy velocity, the accumulation jump across
`(sL, yL, uL)` and `(sR, yR, uR)` equals `accJump` for all `uL` and `uR`. -/
theorem accumulationMap_sub_eq_accJump (i : Fin (m + 2)) :
    accumulationMap φ rw ro rr (sR, yR, uR) i - accumulationMap φ rw ro rr (sL, yL, uL) i =
      accJump φ rw ro rr sL yL sR yR i := by
  rw [accJump_def, accumulationMap_mk, accumulationMap_mk, accumulationMap_mk, accumulationMap_mk]

/-- Expanded porosity-weighted fluid and rock adsorption form of `accJump`. -/
theorem accJump_eq_expanded (i : Fin (m + 2)) :
    accJump φ rw ro rr sL yL sR yR i =
      φ * (sR * rhoJump rw ro yR i + ro yR i - (sL * rhoJump rw ro yL i + ro yL i)) +
        (1 - φ) * (rr yR i - rr yL i) := by
  rw [accJump_def, accumulationMap_mk, accumulationMap_mk, rhoJump_def, rhoJump_def]; ring

/-- Equivalence of `RankineHugoniotEq` with the explicit base-flux form
`uR * F_i(sR, yR) - uL * F_i(sL, yL) = σ * (G_i(sR, yR, uR) - G_i(sL, yL, uL))`. -/
theorem rankineHugoniotEq_iff_fluxBaseMap :
    RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ ↔
      ∀ i : Fin (m + 2), uR * fluxBaseMap rw ro f sR yR i - uL * fluxBaseMap rw ro f sL yL i =
        σ * (accumulationMap φ rw ro rr (sR, yR, uR) i -
          accumulationMap φ rw ro rr (sL, yL, uL) i) := by
  simp only [rankineHugoniotEq_iff, fluxMap_mk]

/-- Equivalence of `RankineHugoniotEq` with `uR * F_i(sR, yR) - uL * F_i(sL, yL) = σ * [G_i]`. -/
theorem rankineHugoniotEq_iff_accJump :
    RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ ↔
      ∀ i : Fin (m + 2), uR * fluxBaseMap rw ro f sR yR i - uL * fluxBaseMap rw ro f sL yL i =
        σ * accJump φ rw ro rr sL yL sR yR i := by
  rw [rankineHugoniotEq_iff_fluxBaseMap]
  exact forall_congr' fun i ↦ by rw [accumulationMap_sub_eq_accJump]

/-- Three-component Rankine–Hugoniot vector
`Φ_i(sL, yL, sR, yR) = ![G_i(sR, yR) - G_i(sL, yL), -F_i(sR, yR), F_i(sL, yL)]` in
`Fin 3 → ℝ`. -/
def rhVector (i : Fin (m + 2)) : Fin 3 → ℝ :=
  ![accumulationMap φ rw ro rr (sR, yR, 0) i - accumulationMap φ rw ro rr (sL, yL, 0) i,
    -fluxBaseMap rw ro f sR yR i, fluxBaseMap rw ro f sL yL i]

/-- Definitional unfolding of `rhVector`. -/
lemma rhVector_def (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i =
      ![accumulationMap φ rw ro rr (sR, yR, 0) i - accumulationMap φ rw ro rr (sL, yL, 0) i,
        -fluxBaseMap rw ro f sR yR i, fluxBaseMap rw ro f sL yL i] := rfl

@[simp, grind =] lemma rhVector_zero (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i 0 =
      accumulationMap φ rw ro rr (sR, yR, 0) i - accumulationMap φ rw ro rr (sL, yL, 0) i := rfl

@[simp, grind =] lemma rhVector_one (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i 1 = -fluxBaseMap rw ro f sR yR i := rfl

@[simp, grind =] lemma rhVector_two (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i 2 = fluxBaseMap rw ro f sL yL i := rfl

/-- Equality between component `0` of `rhVector` and `accJump`. -/
lemma rhVector_zero_eq_accJump (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i 0 = accJump φ rw ro rr sL yL sR yR i := rfl

/-- Porosity-weighted fluid and rock adsorption expansion of `rhVector ... 0` in terms of phase
concentration jumps `rhoJump`, oleic densities `ro`, rock surface complexation `rr`, and porosity
`φ`. -/
theorem rhVector_zero_eq_expanded (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i 0 =
      φ * (sR * rhoJump rw ro yR i + ro yR i - (sL * rhoJump rw ro yL i + ro yL i)) +
        (1 - φ) * (rr yR i - rr yL i) :=
  accJump_eq_expanded φ rw ro rr sL yL sR yR i

/-- At unit porosity `φ = 1` (pure fluid pore space with zero rock volume fraction `1 - φ = 0`),
`rhVector ... 0` reduces to the unscaled fluid jump
`sR * [ρ_i(yR)] + ρ_{oi}(yR) - (sL * [ρ_i(yL)] + ρ_{oi}(yL))`. -/
theorem rhVector_zero_of_porosity_one (i : Fin (m + 2)) :
    rhVector 1 rw ro rr f sL yL sR yR i 0 =
      sR * rhoJump rw ro yR i + ro yR i - (sL * rhoJump rw ro yL i + ro yL i) := by
  rw [rhVector_zero_eq_expanded]; ring

/-- Rewrite of `fluxBaseMap` in terms of `f * [ρ_i] + ρ_{oi}`, matching the second and third
components of `rhVector`. -/
theorem fluxBaseMap_eq_mul_rhoJump_add (s : ℝ) (y : EuclideanSpace ℝ (Fin m)) (i : Fin (m + 2)) :
    fluxBaseMap rw ro f s y i = f s y * rhoJump rw ro y i + ro y i := by
  rw [fluxBaseMap_def, rhoJump_def]; ring

/-- Evaluation of the dot product `Φ_i ⬝ᵥ ![σ, uR, uL]` as the Rankine–Hugoniot residual
`σ * (G_i^+ - G_i^-) - (uR * F_i^+ - uL * F_i^-)`. -/
theorem rhVector_dotProduct_speedVec (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i ⬝ᵥ ![σ, uR, uL] =
      σ * (accumulationMap φ rw ro rr (sR, yR, uR) i -
        accumulationMap φ rw ro rr (sL, yL, uL) i) -
        (fluxMap rw ro f (sR, yR, uR) i - fluxMap rw ro f (sL, yL, uL) i) := by
  rw [vec3_dotProduct, rhVector_zero, rhVector_one, rhVector_two, fluxMap_mk, fluxMap_mk,
    ← accJump_def, ← accumulationMap_sub_eq_accJump φ rw ro rr sL yL uL sR yR uR i]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Single-species equivalence between `Φ_i ⬝ᵥ ![σ, uR, uL] = 0` and the `i`-th Rankine–Hugoniot
jump equation. -/
theorem rhVector_dotProduct_speedVec_eq_zero_iff (i : Fin (m + 2)) :
    rhVector φ rw ro rr f sL yL sR yR i ⬝ᵥ ![σ, uR, uL] = 0 ↔
      fluxMap rw ro f (sR, yR, uR) i - fluxMap rw ro f (sL, yL, uL) i =
        σ * (accumulationMap φ rw ro rr (sR, yR, uR) i -
          accumulationMap φ rw ro rr (sL, yL, uL) i) := by
  rw [rhVector_dotProduct_speedVec, sub_eq_zero, eq_comm]

/-- Equivalence between the homogeneous linear system `∀ i, Φ_i ⬝ᵥ ![σ, uR, uL] = 0` and
`RankineHugoniotEq`. -/
theorem rhVector_dotProduct_eq_zero_iff :
    (∀ i : Fin (m + 2), rhVector φ rw ro rr f sL yL sR yR i ⬝ᵥ ![σ, uR, uL] = 0) ↔
      RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ := by
  rw [rankineHugoniotEq_iff]
  exact forall_congr' (rhVector_dotProduct_speedVec_eq_zero_iff φ rw ro rr f sL yL uL sR yR uR σ)

end RankineHugoniotDefs

/-! ### Traveling Shock Profile and Integral Conservation Balance -/

section TravelingShockConservation

open MeasureTheory
open scoped Topology

variable {m : ℕ}

/-- Piecewise constant traveling shock profile taking left state `UMinus` for `x < σ * t` and
right state `UPlus` otherwise. -/
def travelingShock (UMinus UPlus : StateSpace m) (σ x t : ℝ) : StateSpace m :=
  if x < σ * t then UMinus else UPlus

/-- Definitional unfolding of `travelingShock`. -/
lemma travelingShock_def (UMinus UPlus : StateSpace m) (σ x t : ℝ) :
    travelingShock UMinus UPlus σ x t = if x < σ * t then UMinus else UPlus := rfl

@[simp, grind =] lemma travelingShock_of_lt (UMinus UPlus : StateSpace m) {σ x t : ℝ}
    (h : x < σ * t) :
    travelingShock UMinus UPlus σ x t = UMinus :=
  ite_eq_left_iff.mpr fun h' ↦ absurd h h'

@[simp, grind =] lemma travelingShock_of_ge (UMinus UPlus : StateSpace m) {σ x t : ℝ}
    (h : σ * t ≤ x) :
    travelingShock UMinus UPlus σ x t = UPlus :=
  ite_eq_right_iff.mpr fun h' ↦ absurd h (not_le_of_gt h')

/-- Evaluation of `travelingShock` strictly ahead of the shock front (`σ * t < x`). -/
lemma travelingShock_of_gt (UMinus UPlus : StateSpace m) {σ x t : ℝ} (h : σ * t < x) :
    travelingShock UMinus UPlus σ x t = UPlus :=
  travelingShock_of_ge UMinus UPlus h.le

/-- At initial time `t = 0`, `travelingShock` equals `UMinus` for `x < 0` regardless of `σ`. -/
lemma travelingShock_zero_of_lt (UMinus UPlus : StateSpace m) (σ : ℝ) {x : ℝ} (hx : x < 0) :
    travelingShock UMinus UPlus σ x 0 = UMinus :=
  travelingShock_of_lt UMinus UPlus (by simpa using hx)

/-- At initial time `t = 0`, `travelingShock` equals `UPlus` for `0 < x` regardless of `σ`. -/
lemma travelingShock_zero_of_gt (UMinus UPlus : StateSpace m) (σ : ℝ) {x : ℝ} (hx : 0 < x) :
    travelingShock UMinus UPlus σ x 0 = UPlus :=
  travelingShock_of_gt UMinus UPlus (by simpa using hx)

/-- On any spatial interval `[a, b]` containing `σ * τ` (`a ≤ σ * τ` and `σ * τ ≤ b`), the
spatial interval integral of species accumulation along `travelingShock` splits across `σ * τ`
into `(σ * τ - a) * G_i(UMinus) + (b - σ * τ) * G_i(UPlus)`. -/
theorem integral_accumulation_travelingShock_eq
    (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (UMinus UPlus : StateSpace m) {a b σ τ : ℝ} (ha : a ≤ σ * τ) (hb : σ * τ ≤ b)
    (i : Fin (m + 2)) :
    (∫ x in a..b, accumulationMap φ rw ro rr (travelingShock UMinus UPlus σ x τ) i) =
      (σ * τ - a) * accumulationMap φ rw ro rr UMinus i +
        (b - σ * τ) * accumulationMap φ rw ro rr UPlus i := by
  let g : ℝ → ℝ := fun x ↦ accumulationMap φ rw ro rr (travelingShock UMinus UPlus σ x τ) i
  have hEqL : Set.EqOn g (fun _ ↦ accumulationMap φ rw ro rr UMinus i) (Set.Ioo a (σ * τ)) :=
    fun x hx ↦ by dsimp only [g]; rw [travelingShock_of_lt UMinus UPlus hx.2]
  have hEqR : Set.EqOn g (fun _ ↦ accumulationMap φ rw ro rr UPlus i) (Set.Ioo (σ * τ) b) :=
    fun x hx ↦ by dsimp only [g]; rw [travelingShock_of_gt UMinus UPlus hx.1]
  have hintL : IntervalIntegrable g volume a (σ * τ) :=
    intervalIntegrable_const.congr_uIoo (by rw [Set.uIoo_of_le ha]; exact hEqL.symm)
  have hintR : IntervalIntegrable g volume (σ * τ) b :=
    intervalIntegrable_const.congr_uIoo (by rw [Set.uIoo_of_le hb]; exact hEqR.symm)
  have hvalL : (∫ x in a..(σ * τ), g x) = (σ * τ - a) * accumulationMap φ rw ro rr UMinus i := by
    rw [intervalIntegral.integral_congr_Ioo_of_le ha hEqL, intervalIntegral.integral_const,
      smul_eq_mul]
  have hvalR : (∫ x in (σ * τ)..b, g x) = (b - σ * τ) * accumulationMap φ rw ro rr UPlus i := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hb hEqR, intervalIntegral.integral_const,
      smul_eq_mul]
  change (∫ x in a..b, g x) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals hintL hintR, hvalL, hvalR]

/-- Time derivative of the spatial interval integral of species accumulation along
`travelingShock` on any spatial interval `[a, b]` strictly straddling the shock front
(`a < σ * t` and `σ * t < b`). -/
theorem hasDerivAt_integral_accumulation_travelingShock
    (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (UMinus UPlus : StateSpace m) {a b σ t : ℝ} (ha : a < σ * t) (hb : σ * t < b)
    (i : Fin (m + 2)) :
    HasDerivAt
      (fun τ ↦ ∫ x in a..b, accumulationMap φ rw ro rr (travelingShock UMinus UPlus σ x τ) i)
      (σ * (accumulationMap φ rw ro rr UMinus i - accumulationMap φ rw ro rr UPlus i)) t := by
  have heq : (fun τ ↦ ∫ x in a..b,
        accumulationMap φ rw ro rr (travelingShock UMinus UPlus σ x τ) i) =ᶠ[𝓝 t]
      fun τ ↦ (σ * τ - a) * accumulationMap φ rw ro rr UMinus i +
        (b - σ * τ) * accumulationMap φ rw ro rr UPlus i :=
    Filter.Eventually.mono
      ((continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (Ioo_mem_nhds ha hb))
      fun τ hτ ↦
        integral_accumulation_travelingShock_eq φ rw ro rr UMinus UPlus hτ.1.le hτ.2.le i
  have hlin : HasDerivAt (fun τ ↦ σ * τ) σ t :=
    ((hasDerivAt_id' t).const_mul σ).congr_deriv (mul_one σ)
  have hdL : HasDerivAt
      (fun τ ↦ (σ * τ - a) * accumulationMap φ rw ro rr UMinus i)
      (σ * accumulationMap φ rw ro rr UMinus i) t :=
    (hlin.sub_const a).mul_const (accumulationMap φ rw ro rr UMinus i)
  have hdR : HasDerivAt
      (fun τ ↦ (b - σ * τ) * accumulationMap φ rw ro rr UPlus i)
      ((0 - σ) * accumulationMap φ rw ro rr UPlus i) t :=
    ((hasDerivAt_const t b).sub hlin).mul_const (accumulationMap φ rw ro rr UPlus i)
  exact ((hdL.add hdR).congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- Equivalence between the integral species conservation balance on any spatial interval `[a, b]`
strictly straddling `x = σ * t` (`a < σ * t` and `σ * t < b`) and `RankineHugoniotEq` across
`UMinus` and `UPlus` at shock speed `σ`. -/
theorem integral_conservation_travelingShock_iff
    (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (UMinus UPlus : StateSpace m) {a b σ t : ℝ} (ha : a < σ * t) (hb : σ * t < b) :
    (∀ i, deriv (fun τ ↦ ∫ x in a..b,
        accumulationMap φ rw ro rr (travelingShock UMinus UPlus σ x τ) i) t +
      (fluxMap rw ro f UPlus i - fluxMap rw ro f UMinus i) = 0) ↔
      RankineHugoniotEq φ rw ro rr f UMinus.1 UMinus.2.1 UMinus.2.2
        UPlus.1 UPlus.2.1 UPlus.2.2 σ := by
  rw [rankineHugoniotEq_iff]
  refine forall_congr' fun i ↦ ?_
  rw [(hasDerivAt_integral_accumulation_travelingShock φ rw ro rr UMinus UPlus ha hb i).deriv]
  simp only [Prod.mk.eta]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Boundary-evaluated form of `integral_conservation_travelingShock_iff`, expressing the net
outward species flux across `[a, b]` directly via `travelingShock` at `x = b` and `x = a`. -/
theorem integral_conservation_travelingShock_boundary_iff
    (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
    (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
    (UMinus UPlus : StateSpace m) {a b σ t : ℝ} (ha : a < σ * t) (hb : σ * t < b) :
    (∀ i, deriv (fun τ ↦ ∫ x in a..b,
        accumulationMap φ rw ro rr (travelingShock UMinus UPlus σ x τ) i) t +
      (fluxMap rw ro f (travelingShock UMinus UPlus σ b t) i -
        fluxMap rw ro f (travelingShock UMinus UPlus σ a t) i) = 0) ↔
      RankineHugoniotEq φ rw ro rr f UMinus.1 UMinus.2.1 UMinus.2.2
        UPlus.1 UPlus.2.1 UPlus.2.2 σ := by
  rw [travelingShock_of_gt UMinus UPlus hb, travelingShock_of_lt UMinus UPlus ha]
  exact integral_conservation_travelingShock_iff φ rw ro rr f UMinus UPlus ha hb

end TravelingShockConservation

/-! ### Three-Vector Minor Characterization and Cross-Product Reduction in `ℝ³` -/

section ThreeVectorLinearAlgebra

/-- `3 × 3` matrix with rows `u`, `v`, `w : Fin 3 → R`. -/
def rowTripleMat {R : Type*} (u v w : Fin 3 → R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of ![u, v, w]

/-- Definitional unfolding of `rowTripleMat`. -/
lemma rowTripleMat_def {R : Type*} (u v w : Fin 3 → R) :
    rowTripleMat u v w = Matrix.of ![u, v, w] := rfl

@[simp, grind =] lemma rowTripleMat_zero {R : Type*} (u v w : Fin 3 → R) :
    rowTripleMat u v w 0 = u := rfl

@[simp, grind =] lemma rowTripleMat_one {R : Type*} (u v w : Fin 3 → R) :
    rowTripleMat u v w 1 = v := rfl

@[simp, grind =] lemma rowTripleMat_two {R : Type*} (u v w : Fin 3 → R) :
    rowTripleMat u v w 2 = w := rfl

/-- Determinant of the transposed column matrix `(rowTripleMat u v w)ᵀ` equals
`(rowTripleMat u v w).det`. -/
theorem det_transpose_rowTripleMat {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    (rowTripleMat u v w)ᵀ.det = (rowTripleMat u v w).det :=
  Matrix.det_transpose (rowTripleMat u v w)

private lemma triple_product_eq_det_matrixOf {R : Type*} [CommRing R] (u v w : Fin 3 → R) :
    u ⬝ᵥ v ⨯₃ w = (Matrix.of ![u, v, w]).det := by
  rw [vec3_dotProduct, cross_apply, det_fin_three]
  dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det_smul_eq_sum_dotProduct_cross {R : Type*} [CommRing R]
    (u v z w : Fin 3 → R) :
    (Matrix.of ![u, v, z]).det • w =
      (u ⬝ᵥ w) • (v ⨯₃ z) + (v ⬝ᵥ w) • (z ⨯₃ u) + (z ⬝ᵥ w) • (u ⨯₃ v) := by
  rw [← triple_product_eq_det_matrixOf]
  ext r
  fin_cases r <;>
    · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply,
        Pi.add_apply, smul_eq_mul, vec3_dotProduct, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring

private lemma exists_ne_zero_dotProduct_eq_zero_single (v : Fin 3 → ℝ) :
    ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ v ⬝ᵥ w = 0 := by
  by_cases hv0 : v 0 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · intro h
      have h0 : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) 0 = 0 := congrFun h 0
      norm_num at h0
    · rw [vec3_dotProduct]
      simp [hv0]
  · refine ⟨![-v 1, v 0, 0], ?_, ?_⟩
    · intro h
      exact hv0 (congrFun h 1)
    · rw [vec3_dotProduct]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring

/-- A family of vectors `Φ : ι → Fin 3 → ℝ` admits a common nonzero orthogonal vector `w ≠ 0` if
and only if every `3 × 3` determinant `(Matrix.of ![Φ i, Φ k, Φ j]).det` vanishes. -/
theorem exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero {ι : Type*} (Φ : ι → Fin 3 → ℝ) :
    (∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ i : ι, Φ i ⬝ᵥ w = 0) ↔
      ∀ i k j : ι, (Matrix.of ![Φ i, Φ k, Φ j]).det = 0 := by
  constructor
  · rintro ⟨w, hw, hΦ⟩ i k j
    have hsmul := det_smul_eq_sum_dotProduct_cross (Φ i) (Φ k) (Φ j) w
    rw [hΦ i, hΦ k, hΦ j, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_right hw
  · intro hdet
    by_cases hcross : ∃ i₁ i₂ : ι, Φ i₁ ⨯₃ Φ i₂ ≠ 0
    · obtain ⟨i₁, i₂, hne⟩ := hcross
      refine ⟨Φ i₁ ⨯₃ Φ i₂, hne, fun i ↦ ?_⟩
      rw [triple_product_eq_det_matrixOf]
      exact hdet i i₁ i₂
    · push Not at hcross
      by_cases hnz : ∃ i₀ : ι, Φ i₀ ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hnz
        obtain ⟨w, hw, hi₀w⟩ := exists_ne_zero_dotProduct_eq_zero_single (Φ i₀)
        refine ⟨w, hw, fun i ↦ ?_⟩
        have hnot_li : ¬ LinearIndependent ℝ ![Φ i₀, Φ i] :=
          fun hli ↦ crossProduct_ne_zero_iff_linearIndependent.mpr hli (hcross i₀ i)
        rw [LinearIndependent.pair_iff' hi₀] at hnot_li
        push Not at hnot_li
        obtain ⟨a, ha⟩ := hnot_li
        rw [← ha, smul_dotProduct, smul_eq_mul, hi₀w, mul_zero]
      · push Not at hnz
        obtain ⟨w, hw, -⟩ := exists_ne_zero_dotProduct_eq_zero_single (0 : Fin 3 → ℝ)
        exact ⟨w, hw, fun i ↦ by rw [hnz i, zero_dotProduct]⟩

/-- Pairwise-distinct index version of `exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero`:
existence of `w ≠ 0` orthogonal to all `Φ i` is equivalent to vanishing of
`(Matrix.of ![Φ i, Φ k, Φ j]).det` for all pairwise-distinct triples `(i, k, j)`. -/
theorem exists_ne_zero_dotProduct_eq_zero_iff_det_pairwise_eq_zero
    {ι : Type*} (Φ : ι → Fin 3 → ℝ) :
    (∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ i : ι, Φ i ⬝ᵥ w = 0) ↔
      ∀ i k j : ι, i ≠ k → i ≠ j → k ≠ j → (Matrix.of ![Φ i, Φ k, Φ j]).det = 0 := by
  rw [exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero]
  constructor
  · intro h i k j _ _ _; exact h i k j
  · intro h i k j
    by_cases hik : i = k
    · subst hik; rw [← triple_product_eq_det_matrixOf, dot_self_cross]
    · by_cases hij : i = j
      · subst hij; rw [← triple_product_eq_det_matrixOf, dot_cross_self]
      · by_cases hkj : k = j
        · subst hkj; rw [← triple_product_eq_det_matrixOf, cross_self, dotProduct_zero]
        · exact h i k j hik hij hkj

/-- Given linearly independent `u, v : Fin 3 → ℝ`, a vector `w : Fin 3 → ℝ` is orthogonal to both
`u` and `v` if and only if `w` is a scalar multiple of `u ⨯₃ v`. -/
theorem dotProduct_eq_zero_iff_mem_span_crossProduct {u v w : Fin 3 → ℝ}
    (hli : LinearIndependent ℝ ![u, v]) :
    (u ⬝ᵥ w = 0 ∧ v ⬝ᵥ w = 0) ↔ ∃ c : ℝ, w = c • (u ⨯₃ v) := by
  constructor
  · rintro ⟨huw, hvw⟩
    let n := u ⨯₃ v
    have hn : n ≠ 0 := crossProduct_ne_zero_iff_linearIndependent.mpr hli
    have hnn : n ⬝ᵥ n ≠ 0 := by
      intro hzero
      rw [vec3_dotProduct] at hzero
      apply hn
      ext r
      fin_cases r <;>
        · dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.zero_apply]
          nlinarith
    have hwn : w ⨯₃ n = 0 := by
      dsimp only [n]
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm w v, hvw, huw, zero_smul, zero_smul,
        sub_self]
    have hlagrange := cross_cross_eq_smul_sub_smul' n w n
    rw [hwn, map_zero, eq_comm, sub_eq_zero] at hlagrange
    refine ⟨(n ⬝ᵥ n)⁻¹ * (w ⬝ᵥ n), ?_⟩
    rw [mul_smul, ← hlagrange, inv_smul_smul₀ hnn]
  · rintro ⟨c, rfl⟩
    rw [dotProduct_smul, dotProduct_smul, dot_self_cross, dot_cross_self, smul_zero]
    exact ⟨rfl, rfl⟩

/-- Given indices `i₁, i₂ : ι` with `![Φ i₁, Φ i₂]` linearly independent over `ℝ`, the family `Φ`
admits a common nonzero orthogonal vector `w ≠ 0` if and only if
`(Matrix.of ![Φ k, Φ i₁, Φ i₂]).det = 0` for all `k` distinct from `i₁` and `i₂`. -/
theorem exists_ne_zero_dotProduct_eq_zero_iff_of_linearIndependent
    {ι : Type*} {Φ : ι → Fin 3 → ℝ} {i₁ i₂ : ι}
    (hli : LinearIndependent ℝ ![Φ i₁, Φ i₂]) :
    (∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ k : ι, Φ k ⬝ᵥ w = 0) ↔
      ∀ k : ι, k ≠ i₁ → k ≠ i₂ → (Matrix.of ![Φ k, Φ i₁, Φ i₂]).det = 0 := by
  constructor
  · intro hex k _ _
    exact (exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero Φ).mp hex k i₁ i₂
  · intro hdet
    refine ⟨Φ i₁ ⨯₃ Φ i₂, crossProduct_ne_zero_iff_linearIndependent.mpr hli, fun k ↦ ?_⟩
    by_cases hk₁ : k = i₁
    · subst hk₁; exact dot_self_cross (Φ k) (Φ i₂)
    · by_cases hk₂ : k = i₂
      · subst hk₂; exact dot_cross_self (Φ i₁) (Φ k)
      · rw [triple_product_eq_det_matrixOf]
        exact hdet k hk₁ hk₂

end ThreeVectorLinearAlgebra

/-! ### Projected Hugoniot Locus and Reduction to `m` Determinant Equations -/

section HugoniotLocusSection

variable {m : ℕ} (φ : ℝ) (rw ro rr : EuclideanSpace ℝ (Fin m) → Fin (m + 2) → ℝ)
  (f : ℝ → EuclideanSpace ℝ (Fin m) → ℝ)
  (sL : ℝ) (yL : EuclideanSpace ℝ (Fin m))

/-- Projected Hugoniot locus `𝓗𝓛(sL, yL) ⊆ ℝ × EuclideanSpace ℝ (Fin m)` consisting of all
states `(sR, yR)` for which the homogeneous Rankine–Hugoniot system `∀ i, Φ_i ⬝ᵥ w = 0` admits a
nonzero solution `w : Fin 3 → ℝ`. -/
def hugoniotLocus : Set (ℝ × EuclideanSpace ℝ (Fin m)) :=
  {p | ∃ w : Fin 3 → ℝ, w ≠ 0 ∧ ∀ i : Fin (m + 2), rhVector φ rw ro rr f sL yL p.1 p.2 i ⬝ᵥ w = 0}

/-- Definitional unfolding of `hugoniotLocus`. -/
lemma hugoniotLocus_def :
    hugoniotLocus φ rw ro rr f sL yL =
      {p | ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
        ∀ i : Fin (m + 2), rhVector φ rw ro rr f sL yL p.1 p.2 i ⬝ᵥ w = 0} := rfl

@[simp, grind =] lemma mem_hugoniotLocus_iff {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ hugoniotLocus φ rw ro rr f sL yL ↔
      ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
        ∀ i : Fin (m + 2), rhVector φ rw ro rr f sL yL p.1 p.2 i ⬝ᵥ w = 0 := Iff.rfl

/-- Characterization of `(sR, yR) ∈ hugoniotLocus` by existence of a nontrivial speed-velocity
triple `(σ, uR, uL) ≠ (0, 0, 0)` satisfying `RankineHugoniotEq`. -/
theorem mem_hugoniotLocus_iff_exists_rankineHugoniotEq
    {sR : ℝ} {yR : EuclideanSpace ℝ (Fin m)} :
    (sR, yR) ∈ hugoniotLocus φ rw ro rr f sL yL ↔
      ∃ σ uR uL : ℝ, (σ ≠ 0 ∨ uR ≠ 0 ∨ uL ≠ 0) ∧
        RankineHugoniotEq φ rw ro rr f sL yL uL sR yR uR σ := by
  rw [mem_hugoniotLocus_iff]
  constructor
  · rintro ⟨w, hw, hdot⟩
    have hw_eq : w = ![w 0, w 1, w 2] := by ext r; fin_cases r <;> rfl
    have hw_ne : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra h; push Not at h; apply hw
      rw [hw_eq, h.1, h.2.1, h.2.2]; ext r; fin_cases r <;> rfl
    refine ⟨w 0, w 1, w 2, hw_ne, (rhVector_dotProduct_eq_zero_iff φ rw ro rr f sL yL (w 2) sR yR
      (w 1) (w 0)).mp fun i ↦ ?_⟩
    rw [← hw_eq]; exact hdot i
  · rintro ⟨σ, uR, uL, hne, hrh⟩
    refine ⟨![σ, uR, uL], ?_,
      (rhVector_dotProduct_eq_zero_iff φ rw ro rr f sL yL uL sR yR uR σ).mpr hrh⟩
    intro hzero
    rcases hne with hσ | huR | huL
    · exact hσ (congrFun hzero 0)
    · exact huR (congrFun hzero 1)
    · exact huL (congrFun hzero 2)

/-- Full `3 × 3` minor characterization of `hugoniotLocus`. -/
theorem mem_hugoniotLocus_iff_det_eq_zero {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ hugoniotLocus φ rw ro rr f sL yL ↔
      ∀ i k j : Fin (m + 2),
        (Matrix.of ![rhVector φ rw ro rr f sL yL p.1 p.2 i,
          rhVector φ rw ro rr f sL yL p.1 p.2 k,
          rhVector φ rw ro rr f sL yL p.1 p.2 j]).det = 0 := by
  rw [mem_hugoniotLocus_iff, exists_ne_zero_dotProduct_eq_zero_iff_det_eq_zero]

/-- Pairwise-distinct `3 × 3` minor characterization of `hugoniotLocus`: `p ∈ hugoniotLocus` if
and only if `(Matrix.of ![Φ_i, Φ_k, Φ_j]).det = 0` for all pairwise-distinct species indices
`i, k, j : Fin (m + 2)`. -/
theorem mem_hugoniotLocus_iff_det_pairwise_eq_zero {p : ℝ × EuclideanSpace ℝ (Fin m)} :
    p ∈ hugoniotLocus φ rw ro rr f sL yL ↔
      ∀ i k j : Fin (m + 2), i ≠ k → i ≠ j → k ≠ j →
        (Matrix.of ![rhVector φ rw ro rr f sL yL p.1 p.2 i,
          rhVector φ rw ro rr f sL yL p.1 p.2 k,
          rhVector φ rw ro rr f sL yL p.1 p.2 j]).det = 0 := by
  rw [mem_hugoniotLocus_iff, exists_ne_zero_dotProduct_eq_zero_iff_det_pairwise_eq_zero]

/-- Reduction of `hugoniotLocus` to the `m` equations `k ∉ {i₁, i₂}` whenever `Φ_{i₁}` and
`Φ_{i₂}` are linearly independent over `ℝ`. -/
theorem mem_hugoniotLocus_iff_of_linearIndependent
    {p : ℝ × EuclideanSpace ℝ (Fin m)} {i₁ i₂ : Fin (m + 2)}
    (hli : LinearIndependent ℝ
      ![rhVector φ rw ro rr f sL yL p.1 p.2 i₁,
        rhVector φ rw ro rr f sL yL p.1 p.2 i₂]) :
    p ∈ hugoniotLocus φ rw ro rr f sL yL ↔
      ∀ k : Fin (m + 2), k ≠ i₁ → k ≠ i₂ →
        (Matrix.of ![rhVector φ rw ro rr f sL yL p.1 p.2 k,
          rhVector φ rw ro rr f sL yL p.1 p.2 i₁,
          rhVector φ rw ro rr f sL yL p.1 p.2 i₂]).det = 0 := by
  rw [mem_hugoniotLocus_iff]
  exact exists_ne_zero_dotProduct_eq_zero_iff_of_linearIndependent hli

/-- When `![Φ i₁, Φ i₂]` is linearly independent on `Fin (m + 2)`, `i₁ ≠ i₂` and there are
exactly `m` remaining indices `k ∉ {i₁, i₂}`. -/
theorem card_hugoniot_reduced_indices {Φ : Fin (m + 2) → Fin 3 → ℝ} {i₁ i₂ : Fin (m + 2)}
    (hli : LinearIndependent ℝ ![Φ i₁, Φ i₂]) :
    (Finset.univ.filter fun k : Fin (m + 2) ↦ k ≠ i₁ ∧ k ≠ i₂).card = m := by
  have hne : i₁ ≠ i₂ := fun heq ↦ by
    subst heq
    have h0 : ¬ LinearIndependent ℝ ![Φ i₁, Φ i₁] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, cross_self]; exact not_not.mpr rfl
    exact h0 hli
  have hset : (Finset.univ.filter fun k : Fin (m + 2) ↦ k ≠ i₁ ∧ k ≠ i₂) =
      (Finset.univ.erase i₁).erase i₂ := by ext k; simp [and_comm]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_fin]
  omega

end HugoniotLocusSection

end Papers.arxiv_2207_05625
