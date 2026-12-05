module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bound-Preserving Discontinuous Galerkin Convection Discretization

Formalization of Sections 3.1 and 3.2 of Zhu, Huang, and Yang (`arXiv:2211.05600`):
the two-dimensional multi-species compressible reactive Euler state and ideal-gas equation of
state, the convex admissible invariant domain `G`, numerical flux consistency (Definition 3.1),
the two-dimensional Lax–Friedrichs numerical flux and Zhang–Shu half-step positivity lemmas,
the rectangular cell quadrature node set `S_{K_{ij}}`, tensor-product quadrature exactness for
`Q^k` tensor-product polynomials, and the CFL positivity-preserving theorem for the forward-Euler
discontinuous Galerkin convection cell-average update.

## Main declarations

* `Papers.arxiv_2211_05600.ReactiveEulerState`: conservative state `(ρ, m, n, E, c₁, …, c_M)`
  with total density constraint `∑ i, c_i = ρ`, vector-space operations (`zeroState`, `addState`,
  `subState`, `smulState`), derived physical variables (`velX`, `velY`, `massFraction`,
  `kineticEnergy`, `internalEnergy`, `pressure`, `soundSpeed`), and physical fluxes `fluxX`,
  `fluxY`.
* `Papers.arxiv_2211_05600.InAdmissibleSet`: invariant domain
  `G = {U | 0 < ρ ∧ 0 < p ∧ ∀ i, 0 < c_i}` with mass-fraction bounds (`massFraction_pos`,
  `sum_massFraction_eq_one`, `massFraction_le_one`, `massFraction_lt_one`), positive-cone closure
  (`smul_pos`, `add`), and convexity (`convex_comb`, `sum_smul`, `convex_inAdmissibleSet`).
* `Papers.arxiv_2211_05600.IsConsistentFlux`, `Papers.arxiv_2211_05600.lfFlux2D`: numerical
  flux consistency (`lfFlux2D_isConsistent`) and Zhang–Shu Lax–Friedrichs half-step positivity
  (`lfHalfStepX_inAdmissibleSet`, `lfHalfStepY_inAdmissibleSet`).
* `Papers.arxiv_2211_05600.cellGaussNodes`, `Papers.arxiv_2211_05600.cellLobattoNodes`,
  `Papers.arxiv_2211_05600.cellQuadratureNodes`: rectangular cell quadrature test set
  `S_{K_{ij}}`.
* `Papers.arxiv_2211_05600.convectionCellAverageUpdate`,
  `Papers.arxiv_2211_05600.convectionCellAverageUpdate_inAdmissibleSet`: forward-Euler DG
  convection cell-average update and its positivity-preserving CFL theorem.

## Source correspondence

* `paper.tex`:
  - `\eqref{eq11}`–`\eqref{equation2}` (lines 63–87): `ReactiveEulerState`, `velX`, `velY`,
    `massFraction`, `kineticEnergy`, `internalEnergy`, `pressure`, `soundSpeed`, `fluxX`, `fluxY`.
  - `\eqref{DG form}`, `\eqref{flux}`, Definition 3.1 (lines 372–389): `IsConsistentFlux`,
    `lfFlux2D`, `lfFlux2D_isConsistent`.
  - `\eqref{DG_convection}`, admissible set `G`, `\eqref{S_k}`, `\label{CFL}` (lines 398–440):
    `InAdmissibleSet`, `cellQuadratureNodes`, `convectionCellAverageUpdate`,
    `convectionCellAverageUpdate_inAdmissibleSet`.

## Formalization Notes

* In `paper.tex` (`\eqref{flux}`, line 383), the Lax–Friedrichs
  numerical flux is printed with `- \alpha (U_1 - U_2)` instead of `- \alpha (U_2 - U_1)` (i.e.
  `+ \alpha (U_1 - U_2)` for outward normal `\nu_e` pointing from `U_1 = U_h^{int}` to
  `U_2 = U_h^{ext}`). With `- \alpha (U_1 - U_2)`, the numerical viscosity has the wrong sign and
  `U_1 - (1/\alpha)(H(U_1, U_2, (1, 0)) - F(U_1))` yields `(3/2) U_1 - (1/2) U_2 - ...`, violating
  positivity whenever `\rho_2 > 3 \rho_1`. Here `lfFlux2D` uses the standard dissipative term
  `- \alpha • (U₂ - U₁)`, matching `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`.
* In `paper.tex` (line 78), temperature is printed as `T = \rho / p`
  instead of `T = p / (R \sum_i \rho_i / M_i)`; the ideal-gas pressure relation
  `p = (\gamma - 1) \rho e_{in}` used in Section 3 is unaffected.
* In `paper.tex` (`\eqref{DG form}`, line 379), the exterior trace
  is written `U_n^{ext}` as a typographical misprint for `U_h^{ext}`.
-/

@[expose] public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Polynomial

/-! ### 2D Multi-Species Reactive Euler State and Vector-Space Structure -/

/-- Conservative state `(ρ, m, n, E, c₁, …, c_M)` of the two-dimensional `M`-species compressible
reactive Euler equations with total density constraint `∑ i, c_i = ρ`. -/
@[ext]
structure ReactiveEulerState (M : ℕ) where
  /-- Total mass density `ρ`. -/
  rho : ℝ
  /-- Momentum component `m = ρ u` in the `x`-direction. -/
  momX : ℝ
  /-- Momentum component `n = ρ v` in the `y`-direction. -/
  momY : ℝ
  /-- Total energy per unit volume `E`. -/
  energy : ℝ
  /-- Partial mass densities (concentrations) `c_i = ρ z_i` for `i : Fin M`. -/
  species : Fin M → ℝ
  /-- Conservation identity `∑ i, c_i = ρ`. -/
  sum_species : ∑ i, species i = rho

/-- Zero conservative state for `M` species. -/
def zeroState (M : ℕ) : ReactiveEulerState M where
  rho := 0
  momX := 0
  momY := 0
  energy := 0
  species _ := 0
  sum_species := by simp

/-- Componentwise sum of two `M`-species conservative states. -/
def addState {M : ℕ} (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M where
  rho := U₁.rho + U₂.rho
  momX := U₁.momX + U₂.momX
  momY := U₁.momY + U₂.momY
  energy := U₁.energy + U₂.energy
  species i := U₁.species i + U₂.species i
  sum_species := by rw [Finset.sum_add_distrib, U₁.sum_species, U₂.sum_species]

/-- Componentwise difference of two `M`-species conservative states. -/
def subState {M : ℕ} (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M where
  rho := U₁.rho - U₂.rho
  momX := U₁.momX - U₂.momX
  momY := U₁.momY - U₂.momY
  energy := U₁.energy - U₂.energy
  species i := U₁.species i - U₂.species i
  sum_species := by rw [Finset.sum_sub_distrib, U₁.sum_species, U₂.sum_species]

/-- Real scalar multiplication of an `M`-species conservative state. -/
def smulState {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) : ReactiveEulerState M where
  rho := t * U.rho
  momX := t * U.momX
  momY := t * U.momY
  energy := t * U.energy
  species i := t * U.species i
  sum_species := by rw [← Finset.mul_sum, U.sum_species]

instance {M : ℕ} : Zero (ReactiveEulerState M) := ⟨zeroState M⟩
instance {M : ℕ} : Add (ReactiveEulerState M) := ⟨addState⟩
instance {M : ℕ} : Sub (ReactiveEulerState M) := ⟨subState⟩
instance {M : ℕ} : Neg (ReactiveEulerState M) := ⟨fun U ↦ smulState (-1) U⟩
instance {M : ℕ} : SMul ℝ (ReactiveEulerState M) := ⟨smulState⟩

@[simp] theorem zeroState_eq_zero (M : ℕ) : zeroState M = 0 := rfl
@[simp] theorem addState_eq_add {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    addState U₁ U₂ = U₁ + U₂ := rfl
@[simp] theorem subState_eq_sub {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    subState U₁ U₂ = U₁ - U₂ := rfl
@[simp] theorem smulState_eq_smul {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    smulState t U = t • U := rfl

@[simp] theorem zero_rho {M : ℕ} : (0 : ReactiveEulerState M).rho = 0 := rfl
@[simp] theorem zero_momX {M : ℕ} : (0 : ReactiveEulerState M).momX = 0 := rfl
@[simp] theorem zero_momY {M : ℕ} : (0 : ReactiveEulerState M).momY = 0 := rfl
@[simp] theorem zero_energy {M : ℕ} : (0 : ReactiveEulerState M).energy = 0 := rfl
@[simp] theorem zero_species {M : ℕ} (i : Fin M) : (0 : ReactiveEulerState M).species i = 0 := rfl

@[simp] theorem add_rho {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).rho = U₁.rho + U₂.rho := rfl
@[simp] theorem add_momX {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).momX = U₁.momX + U₂.momX := rfl
@[simp] theorem add_momY {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).momY = U₁.momY + U₂.momY := rfl
@[simp] theorem add_energy {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ + U₂).energy = U₁.energy + U₂.energy := rfl
@[simp] theorem add_species {M : ℕ} (U₁ U₂ : ReactiveEulerState M) (i : Fin M) :
    (U₁ + U₂).species i = U₁.species i + U₂.species i := rfl

@[simp] theorem sub_rho {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).rho = U₁.rho - U₂.rho := rfl
@[simp] theorem sub_momX {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).momX = U₁.momX - U₂.momX := rfl
@[simp] theorem sub_momY {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).momY = U₁.momY - U₂.momY := rfl
@[simp] theorem sub_energy {M : ℕ} (U₁ U₂ : ReactiveEulerState M) :
    (U₁ - U₂).energy = U₁.energy - U₂.energy := rfl
@[simp] theorem sub_species {M : ℕ} (U₁ U₂ : ReactiveEulerState M) (i : Fin M) :
    (U₁ - U₂).species i = U₁.species i - U₂.species i := rfl

@[simp] theorem neg_rho {M : ℕ} (U : ReactiveEulerState M) : (-U).rho = -U.rho := by
  change -1 * U.rho = -U.rho; ring
@[simp] theorem neg_momX {M : ℕ} (U : ReactiveEulerState M) : (-U).momX = -U.momX := by
  change -1 * U.momX = -U.momX; ring
@[simp] theorem neg_momY {M : ℕ} (U : ReactiveEulerState M) : (-U).momY = -U.momY := by
  change -1 * U.momY = -U.momY; ring
@[simp] theorem neg_energy {M : ℕ} (U : ReactiveEulerState M) : (-U).energy = -U.energy := by
  change -1 * U.energy = -U.energy; ring
@[simp] theorem neg_species {M : ℕ} (U : ReactiveEulerState M) (i : Fin M) :
    (-U).species i = -U.species i := by
  change -1 * U.species i = -U.species i; ring

@[simp] theorem smul_rho {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).rho = t * U.rho := rfl
@[simp] theorem smul_momX {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).momX = t * U.momX := rfl
@[simp] theorem smul_momY {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).momY = t * U.momY := rfl
@[simp] theorem smul_energy {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) :
    (t • U).energy = t * U.energy := rfl
@[simp] theorem smul_species {M : ℕ} (t : ℝ) (U : ReactiveEulerState M) (i : Fin M) :
    (t • U).species i = t * U.species i := rfl

instance {M : ℕ} : AddCommGroup (ReactiveEulerState M) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance {M : ℕ} : Module ℝ (ReactiveEulerState M) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [mul_add]
  add_smul r s a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

@[simp] theorem sum_rho {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).rho = ∑ k ∈ s, (f k).rho := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_momX {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).momX = ∑ k ∈ s, (f k).momX := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_momY {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).momY = ∑ k ∈ s, (f k).momY := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_energy {ι : Type*} (s : Finset ι) {M : ℕ} (f : ι → ReactiveEulerState M) :
    (∑ k ∈ s, f k).energy = ∑ k ∈ s, (f k).energy := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

@[simp] theorem sum_species_eval {ι : Type*} (s : Finset ι) {M : ℕ}
    (f : ι → ReactiveEulerState M) (i : Fin M) :
    (∑ k ∈ s, f k).species i = ∑ k ∈ s, (f k).species i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-! ### Derived Thermodynamic Quantities, Physical Fluxes, and Admissible Set `G` -/

/-- Horizontal velocity `u = m / ρ`. -/
noncomputable def ReactiveEulerState.velX {M : ℕ} (U : ReactiveEulerState M) : ℝ :=
  U.momX / U.rho

/-- Vertical velocity `v = n / ρ`. -/
noncomputable def ReactiveEulerState.velY {M : ℕ} (U : ReactiveEulerState M) : ℝ :=
  U.momY / U.rho

/-- Mass fraction `z_i = c_i / ρ` of species `i`. -/
noncomputable def ReactiveEulerState.massFraction {M : ℕ} (U : ReactiveEulerState M)
    (i : Fin M) : ℝ :=
  U.species i / U.rho

/-- Kinetic energy per unit volume `(m^2 + n^2) / (2 ρ)`. -/
noncomputable def ReactiveEulerState.kineticEnergy {M : ℕ} (U : ReactiveEulerState M) : ℝ :=
  (U.momX ^ 2 + U.momY ^ 2) / (2 * U.rho)

/-- Thermal internal energy per unit volume `ρ e_{in} = E - (m^2 + n^2)/(2 ρ) - ∑ i, c_i q_i`. -/
noncomputable def ReactiveEulerState.internalEnergy {M : ℕ} (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ℝ :=
  U.energy - U.kineticEnergy - ∑ i, U.species i * q i

/-- Ideal-gas mixture pressure `p = (γ - 1) ρ e_{in}`. -/
noncomputable def ReactiveEulerState.pressure {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ℝ :=
  (γ - 1) * U.internalEnergy q

theorem ReactiveEulerState.kineticEnergy_def {M : ℕ} (U : ReactiveEulerState M) :
    U.kineticEnergy = (U.momX ^ 2 + U.momY ^ 2) / (2 * U.rho) :=
  rfl

theorem ReactiveEulerState.internalEnergy_def {M : ℕ} (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.internalEnergy q = U.energy - U.kineticEnergy - ∑ i, U.species i * q i :=
  rfl

theorem ReactiveEulerState.pressure_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.pressure γ q = (γ - 1) * U.internalEnergy q :=
  rfl

/-- Frozen acoustic sound speed `c = √(γ p / ρ)`. -/
noncomputable def ReactiveEulerState.soundSpeed {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ℝ :=
  Real.sqrt (γ * U.pressure γ q / U.rho)

theorem ReactiveEulerState.velX_def {M : ℕ} (U : ReactiveEulerState M) :
    U.velX = U.momX / U.rho :=
  rfl

theorem ReactiveEulerState.velY_def {M : ℕ} (U : ReactiveEulerState M) :
    U.velY = U.momY / U.rho :=
  rfl

theorem ReactiveEulerState.massFraction_def {M : ℕ} (U : ReactiveEulerState M) (i : Fin M) :
    U.massFraction i = U.species i / U.rho :=
  rfl

theorem ReactiveEulerState.soundSpeed_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.soundSpeed γ q = Real.sqrt (γ * U.pressure γ q / U.rho) :=
  rfl

theorem ReactiveEulerState.momX_mul_massFraction {M : ℕ} (U : ReactiveEulerState M)
    (i : Fin M) :
    U.momX * U.massFraction i = U.species i * U.velX := by
  rw [ReactiveEulerState.massFraction_def, ReactiveEulerState.velX_def]
  ring

theorem ReactiveEulerState.momY_mul_massFraction {M : ℕ} (U : ReactiveEulerState M)
    (i : Fin M) :
    U.momY * U.massFraction i = U.species i * U.velY := by
  rw [ReactiveEulerState.massFraction_def, ReactiveEulerState.velY_def]
  ring

/-- Physical convection flux `F(U) = (m, m u + p, m v, (E + p) u, c_1 u, …, c_M u)` in the
`x`-direction (guarded by `zeroState M` at the degenerate vacuum `ρ = 0`). -/
noncomputable def fluxX {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M :=
  if hρ : U.rho = 0 then 0 else
  { rho := U.momX
    momX := U.momX * U.velX + U.pressure γ q
    momY := U.momX * U.velY
    energy := (U.energy + U.pressure γ q) * U.velX
    species := fun i ↦ U.species i * U.velX
    sum_species := by
      rw [← Finset.sum_mul, U.sum_species, ReactiveEulerState.velX]
      exact mul_div_cancel₀ _ hρ }

/-- Physical convection flux `G(U) = (n, n u, n v + p, (E + p) v, c_1 v, …, c_M v)` in the
`y`-direction (guarded by `zeroState M` at the degenerate vacuum `ρ = 0`). -/
noncomputable def fluxY {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M :=
  if hρ : U.rho = 0 then 0 else
  { rho := U.momY
    momX := U.momY * U.velX
    momY := U.momY * U.velY + U.pressure γ q
    energy := (U.energy + U.pressure γ q) * U.velY
    species := fun i ↦ U.species i * U.velY
    sum_species := by
      rw [← Finset.sum_mul, U.sum_species, ReactiveEulerState.velY]
      exact mul_div_cancel₀ _ hρ }

@[simp] theorem fluxX_rho_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).rho = U.momX := by simp [fluxX, hρ]

@[simp] theorem fluxX_momX_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).momX = U.momX * U.velX + U.pressure γ q := by
  simp [fluxX, hρ]

@[simp] theorem fluxX_momY_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).momY = U.momX * U.velY := by simp [fluxX, hρ]

@[simp] theorem fluxX_energy_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).energy = (U.energy + U.pressure γ q) * U.velX := by
  simp [fluxX, hρ]

@[simp] theorem fluxX_species_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) (i : Fin M) : (fluxX γ q U).species i = U.species i * U.velX := by
  simp [fluxX, hρ]

@[simp] theorem fluxY_rho_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).rho = U.momY := by simp [fluxY, hρ]

@[simp] theorem fluxY_momX_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).momX = U.momY * U.velX := by simp [fluxY, hρ]

@[simp] theorem fluxY_momY_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).momY = U.momY * U.velY + U.pressure γ q := by
  simp [fluxY, hρ]

@[simp] theorem fluxY_energy_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).energy = (U.energy + U.pressure γ q) * U.velY := by
  simp [fluxY, hρ]

@[simp] theorem fluxY_species_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) (i : Fin M) : (fluxY γ q U).species i = U.species i * U.velY := by
  simp [fluxY, hρ]

/-- Admissible invariant domain `G = {U | ρ > 0, p > 0, c_i > 0 ∀ i}` (`∑ i, z_i = 1` holds
identically from `U.sum_species`). -/
def InAdmissibleSet {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (U : ReactiveEulerState M) : Prop :=
  0 < U.rho ∧ 0 < U.pressure γ q ∧ ∀ i, 0 < U.species i

theorem InAdmissibleSet.rho_pos {M : ℕ} {γ : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (h : InAdmissibleSet γ q U) : 0 < U.rho := h.1

theorem InAdmissibleSet.rho_ne_zero {M : ℕ} {γ : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (h : InAdmissibleSet γ q U) : U.rho ≠ 0 := h.1.ne'

theorem InAdmissibleSet.pressure_pos {M : ℕ} {γ : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (h : InAdmissibleSet γ q U) : 0 < U.pressure γ q := h.2.1

theorem InAdmissibleSet.species_pos {M : ℕ} {γ : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (h : InAdmissibleSet γ q U) (i : Fin M) : 0 < U.species i := h.2.2 i

/-- Every admissible state has strictly positive mass fractions `0 < z_i`. -/
theorem InAdmissibleSet.massFraction_pos {M : ℕ} {γ : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (h : InAdmissibleSet γ q U) (i : Fin M) : 0 < U.massFraction i :=
  div_pos (h.species_pos i) h.rho_pos

/-- The mass fractions of every admissible state sum to `1`. -/
theorem InAdmissibleSet.sum_massFraction_eq_one {M : ℕ} {γ : ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSet γ q U) :
    ∑ i, U.massFraction i = 1 := by
  simp only [ReactiveEulerState.massFraction, ← Finset.sum_div, U.sum_species]
  exact div_self h.rho_ne_zero

/-- Every mass fraction of an admissible state satisfies `z_i ≤ 1`. -/
theorem InAdmissibleSet.massFraction_le_one {M : ℕ} {γ : ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSet γ q U) (i : Fin M) :
    U.massFraction i ≤ 1 := by
  rw [← h.sum_massFraction_eq_one]
  exact Finset.single_le_sum (fun j _ ↦ (h.massFraction_pos j).le) (Finset.mem_univ i)

/-- For `2 ≤ M` species, every mass fraction of an admissible state satisfies `z_i < 1`. -/
theorem InAdmissibleSet.massFraction_lt_one {M : ℕ} (hM : 2 ≤ M) {γ : ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSet γ q U) (i : Fin M) :
    U.massFraction i < 1 := by
  have hex : ∃ j : Fin M, j ≠ i := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun hEq ↦ by have := congrArg Fin.val hEq; simp [hi] at this⟩
    · exact ⟨⟨0, by omega⟩, fun hEq ↦ hi (congrArg Fin.val hEq).symm⟩
  obtain ⟨j, hji⟩ := hex
  have hsum := h.sum_massFraction_eq_one
  have hle : U.massFraction i + U.massFraction j ≤ ∑ k : Fin M, U.massFraction k := by
    have hsub : ({i, j} : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
    calc U.massFraction i + U.massFraction j
        = ∑ k ∈ ({i, j} : Finset (Fin M)), U.massFraction k := by
          rw [Finset.sum_pair hji.symm]
      _ ≤ ∑ k ∈ Finset.univ, U.massFraction k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ (h.massFraction_pos k).le
  linarith [h.massFraction_pos j]

/-- Positive scalar multiples preserve the admissible set `G`. -/
theorem InAdmissibleSet.smul_pos {M : ℕ} {γ t : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (ht : 0 < t) (hU : InAdmissibleSet γ q U) : InAdmissibleSet γ q (t • U) := by
  have hp_scale : (t • U).pressure γ q = t * U.pressure γ q := by
    simp only [ReactiveEulerState.pressure, ReactiveEulerState.internalEnergy,
      ReactiveEulerState.kineticEnergy, smul_energy, smul_momX, smul_momY, smul_rho, smul_species]
    have hρ : U.rho ≠ 0 := hU.rho_ne_zero
    have ht' : t ≠ 0 := ht.ne'
    have hsum : ∑ i : Fin M, t * U.species i * q i = t * ∑ i : Fin M, U.species i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    field_simp [hρ, ht']
  refine ⟨mul_pos ht hU.rho_pos, ?_, fun i ↦ mul_pos ht (hU.species_pos i)⟩
  rw [hp_scale]
  exact mul_pos ht hU.pressure_pos

/-- The admissible set `G` is closed under addition for `1 < γ`. -/
theorem InAdmissibleSet.add {M : ℕ} {γ : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M} (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂) :
    InAdmissibleSet γ q (U₁ + U₂) := by
  have hρ₁ : 0 < U₁.rho := h₁.rho_pos
  have hρ₂ : 0 < U₂.rho := h₂.rho_pos
  have hρ12 : 0 < U₁.rho + U₂.rho := add_pos hρ₁ hρ₂
  have hkin : (U₁ + U₂).kineticEnergy ≤ U₁.kineticEnergy + U₂.kineticEnergy := by
    simp only [ReactiveEulerState.kineticEnergy, add_momX, add_momY, add_rho]
    rw [← sub_nonneg]
    have hId : (U₁.momX ^ 2 + U₁.momY ^ 2) / (2 * U₁.rho) +
        (U₂.momX ^ 2 + U₂.momY ^ 2) / (2 * U₂.rho) -
        ((U₁.momX + U₂.momX) ^ 2 + (U₁.momY + U₂.momY) ^ 2) / (2 * (U₁.rho + U₂.rho)) =
        ((U₁.momX * U₂.rho - U₂.momX * U₁.rho) ^ 2 +
         (U₁.momY * U₂.rho - U₂.momY * U₁.rho) ^ 2) /
          (2 * U₁.rho * U₂.rho * (U₁.rho + U₂.rho)) := by
      field_simp [hρ₁.ne', hρ₂.ne', hρ12.ne']
      ring
    rw [hId]
    positivity
  have hp_le : U₁.pressure γ q + U₂.pressure γ q ≤ (U₁ + U₂).pressure γ q := by
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    simp only [ReactiveEulerState.pressure, ReactiveEulerState.internalEnergy, add_energy,
      add_species, add_mul, Finset.sum_add_distrib]
    nlinarith
  exact ⟨hρ12, lt_of_lt_of_le (add_pos h₁.pressure_pos h₂.pressure_pos) hp_le,
    fun i ↦ add_pos (h₁.species_pos i) (h₂.species_pos i)⟩

/-- Nonnegative linear combinations with strictly positive total weight preserve `G` (`1 < γ`). -/
theorem InAdmissibleSet.convex_comb {M : ℕ} {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) {q : Fin M → ℝ} {U₁ U₂ : ReactiveEulerState M}
    (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂) :
    InAdmissibleSet γ q (a • U₁ + b • U₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : 0 < b := by linarith
    simpa using h₂.smul_pos hb'
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using h₁.smul_pos ha'
    · exact (h₁.smul_pos ha').add hγ (h₂.smul_pos hb')

/-- The admissible set `G` is convex in `ReactiveEulerState M` for `1 < γ`. -/
theorem convex_inAdmissibleSet {M : ℕ} {γ : ℝ} (hγ : 1 < γ) (q : Fin M → ℝ) :
    Convex ℝ {U : ReactiveEulerState M | InAdmissibleSet γ q U} := by
  intro U₁ h₁ U₂ h₂ a b ha hb hab
  exact h₁.convex_comb hγ ha hb (by linarith) h₂

/-- Finite conical combinations with nonnegative weights and at least one strictly positive
weight preserve the admissible set `G` when `1 < γ`. -/
theorem InAdmissibleSet.sum_smul {ι : Type*} (s : Finset ι) {M : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {q : Fin M → ℝ} {w : ι → ℝ} {U : ι → ReactiveEulerState M}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hpos : ∃ k ∈ s, 0 < w k)
    (hU : ∀ k ∈ s, 0 < w k → InAdmissibleSet γ q (U k)) :
    InAdmissibleSet γ q (∑ k ∈ s, w k • U k) := by
  induction s using Finset.cons_induction with
  | empty => obtain ⟨_, hk, _⟩ := hpos; simp at hk
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hwa : 0 ≤ w a := hw a (Finset.mem_cons_self a s)
    have hws : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw k (Finset.mem_cons_of_mem hk)
    have hUs : ∀ k ∈ s, 0 < w k → InAdmissibleSet γ q (U k) :=
      fun k hk ↦ hU k (Finset.mem_cons_of_mem hk)
    rcases eq_or_lt_of_le hwa with hwa0 | hwa_pos
    · rw [← hwa0, zero_smul, zero_add]
      obtain ⟨k, hk, hwk⟩ := hpos
      rcases Finset.mem_cons.mp hk with rfl | hks
      · linarith
      · exact ih hws ⟨k, hks, hwk⟩ hUs
    · have ha_adm : InAdmissibleSet γ q (w a • U a) :=
        (hU a (Finset.mem_cons_self a s) hwa_pos).smul_pos hwa_pos
      by_cases hex : ∃ k ∈ s, 0 < w k
      · exact ha_adm.add hγ (ih hws hex hUs)
      · push Not at hex
        have hsum0 : ∑ k ∈ s, w k • U k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hwk0 : w k = 0 := le_antisymm (hex k hk) (hws k hk)
          rw [hwk0, zero_smul]
        rwa [hsum0, add_zero]

/-! ### Numerical Flux Consistency and 2D Lax–Friedrichs Positivity -/

/-- Numerical flux consistency: whenever `z_i = 1` (`c_i = ρ`) in both adjacent states `U₁, U₂`
with `ρ ≠ 0`, the `i`-th species numerical flux equals the mass numerical flux `h_i = h_ρ`. -/
def IsConsistentFlux {M : ℕ}
    (H : ReactiveEulerState M → ReactiveEulerState M → ℝ → ℝ → ReactiveEulerState M) : Prop :=
  ∀ U₁ U₂ νx νy, U₁.rho ≠ 0 → U₂.rho ≠ 0 → ∀ i : Fin M,
    U₁.species i = U₁.rho → U₂.species i = U₂.rho →
    (H U₁ U₂ νx νy).species i = (H U₁ U₂ νx νy).rho

/-- Two-dimensional global Lax–Friedrichs numerical flux
`H(U₁, U₂, ν) = (1/2) • (ν_x • (F(U₁) + F(U₂)) + ν_y • (G(U₁) + G(U₂)) - α • (U₂ - U₁))`. -/
noncomputable def lfFlux2D {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) : ReactiveEulerState M :=
  (1 / 2 : ℝ) •
    (νx • (fluxX γ q U₁ + fluxX γ q U₂) + νy • (fluxY γ q U₁ + fluxY γ q U₂) - α • (U₂ - U₁))

/-- `lfFlux2D` coincides with `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` applied to the
normal physical flux `U ↦ νx • F(U) + νy • G(U)`. -/
theorem lfFlux2D_eq_laxFriedrichsFlux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) :
    lfFlux2D γ q α U₁ U₂ νx νy =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun U ↦ νx • fluxX γ q U + νy • fluxY γ q U) α U₁ U₂ := by
  rw [lfFlux2D, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  congr 1
  module

/-- The two-dimensional Lax–Friedrichs numerical flux is consistent. -/
theorem lfFlux2D_isConsistent {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ) :
    IsConsistentFlux (lfFlux2D γ q α) := by
  intro U₁ U₂ νx νy hρ₁ hρ₂ i hi₁ hi₂
  have hFx₁ : (fluxX γ q U₁).species i = (fluxX γ q U₁).rho := by
    simp only [fluxX_species_of_ne_zero γ q hρ₁, fluxX_rho_of_ne_zero γ q hρ₁,
      ReactiveEulerState.velX, hi₁]
    exact mul_div_cancel₀ _ hρ₁
  have hFx₂ : (fluxX γ q U₂).species i = (fluxX γ q U₂).rho := by
    simp only [fluxX_species_of_ne_zero γ q hρ₂, fluxX_rho_of_ne_zero γ q hρ₂,
      ReactiveEulerState.velX, hi₂]
    exact mul_div_cancel₀ _ hρ₂
  have hFy₁ : (fluxY γ q U₁).species i = (fluxY γ q U₁).rho := by
    simp only [fluxY_species_of_ne_zero γ q hρ₁, fluxY_rho_of_ne_zero γ q hρ₁,
      ReactiveEulerState.velY, hi₁]
    exact mul_div_cancel₀ _ hρ₁
  have hFy₂ : (fluxY γ q U₂).species i = (fluxY γ q U₂).rho := by
    simp only [fluxY_species_of_ne_zero γ q hρ₂, fluxY_rho_of_ne_zero γ q hρ₂,
      ReactiveEulerState.velY, hi₂]
    exact mul_div_cancel₀ _ hρ₂
  simp only [lfFlux2D, smul_species, sub_species, add_species, smul_rho, sub_rho, add_rho,
    hFx₁, hFx₂, hFy₁, hFy₂, hi₁, hi₂]

/-- Zhang–Shu Lax–Friedrichs half-step state `(1/2) • (U₁ + U₂) - (1/(2α)) • (F(U₂) - F(U₁))`
in the `x`-direction. -/
noncomputable def lfHalfStepX {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M :=
  (1 / 2 : ℝ) • (U₁ + U₂) - (1 / (2 * α)) • (fluxX γ q U₂ - fluxX γ q U₁)

/-- Zhang–Shu Lax–Friedrichs half-step state `(1/2) • (U₁ + U₂) - (1/(2α)) • (G(U₂) - G(U₁))`
in the `y`-direction. -/
noncomputable def lfHalfStepY {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M :=
  (1 / 2 : ℝ) • (U₁ + U₂) - (1 / (2 * α)) • (fluxY γ q U₂ - fluxY γ q U₁)

/-- Relation between `lfHalfStepX` and the `x`-normal Lax–Friedrichs flux (`α ≠ 0`). -/
theorem lfHalfStepX_eq_sub_flux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U₁ U₂ : ReactiveEulerState M) :
    U₁ - (1 / α) • (lfFlux2D γ q α U₁ U₂ 1 0 - fluxX γ q U₁) = lfHalfStepX γ q α U₁ U₂ := by
  ext <;> simp [lfHalfStepX, lfFlux2D] <;> field_simp [hα] <;> ring

/-- Relation between `lfHalfStepY` and the `y`-normal Lax–Friedrichs flux (`α ≠ 0`). -/
theorem lfHalfStepY_eq_sub_flux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U₁ U₂ : ReactiveEulerState M) :
    U₁ - (1 / α) • (lfFlux2D γ q α U₁ U₂ 0 1 - fluxY γ q U₁) = lfHalfStepY γ q α U₁ U₂ := by
  ext <;> simp [lfHalfStepY, lfFlux2D] <;> field_simp [hα] <;> ring

/-- Two-edge Lax–Friedrichs telescoping identity in the `x`-direction (`α ≠ 0`). -/
theorem lfFlux2D_pairX_identity {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U_L U_R U_extL U_extR : ReactiveEulerState M) :
    (1 / 2 : ℝ) • (U_R + U_L) -
      (1 / (2 * α)) • (lfFlux2D γ q α U_R U_extR 1 0 + lfFlux2D γ q α U_L U_extL (-1) 0) =
      (1 / 2 : ℝ) • lfHalfStepX γ q α U_L U_extR +
      (1 / 2 : ℝ) • lfHalfStepX γ q α U_extL U_R := by
  ext <;> simp [lfHalfStepX, lfFlux2D] <;> field_simp [hα] <;> ring

/-- Two-edge Lax–Friedrichs telescoping identity in the `y`-direction (`α ≠ 0`). -/
theorem lfFlux2D_pairY_identity {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U_B U_T U_extB U_extT : ReactiveEulerState M) :
    (1 / 2 : ℝ) • (U_T + U_B) -
      (1 / (2 * α)) • (lfFlux2D γ q α U_T U_extT 0 1 + lfFlux2D γ q α U_B U_extB 0 (-1)) =
      (1 / 2 : ℝ) • lfHalfStepY γ q α U_B U_extT +
      (1 / 2 : ℝ) • lfHalfStepY γ q α U_extB U_T := by
  ext <;> simp [lfHalfStepY, lfFlux2D] <;> field_simp [hα] <;> ring

private def shiftMomXState {M : ℕ} (U : ReactiveEulerState M) (δm δE : ℝ) :
    ReactiveEulerState M where
  rho := U.rho
  momX := U.momX + δm
  momY := U.momY
  energy := U.energy + δE
  species := U.species
  sum_species := U.sum_species

private theorem shiftMomXState_inAdmissibleSet {M : ℕ} {γ s : ℝ} (hγ : 1 < γ) (hs : s ≠ 0)
    {q : Fin M → ℝ} {U : ReactiveEulerState M} (hU : InAdmissibleSet γ q U)
    (hwave : γ * U.pressure γ q ≤ U.rho * s ^ 2) :
    InAdmissibleSet γ q (shiftMomXState U (U.pressure γ q / s) (U.pressure γ q * U.velX / s)) := by
  have hρ : U.rho ≠ 0 := hU.rho_ne_zero
  have hp : 0 < U.pressure γ q := hU.pressure_pos
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ_pos : 0 < γ := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hp_new : (shiftMomXState U (U.pressure γ q / s) (U.pressure γ q * U.velX / s)).pressure γ q =
      U.pressure γ q - (γ - 1) * (U.pressure γ q) ^ 2 / (2 * U.rho * s ^ 2) := by
    simp only [ReactiveEulerState.pressure, ReactiveEulerState.internalEnergy,
      ReactiveEulerState.kineticEnergy, ReactiveEulerState.velX, shiftMomXState]
    field_simp [hρ, hs]
    ring
  refine ⟨hU.rho_pos, ?_, hU.species_pos⟩
  rw [hp_new]
  have hbound : (γ - 1) * (U.pressure γ q) ^ 2 / (2 * U.rho * s ^ 2) ≤
      (γ - 1) * (U.pressure γ q) ^ 2 / (2 * γ * U.pressure γ q) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hsimp : (γ - 1) * (U.pressure γ q) ^ 2 / (2 * γ * U.pressure γ q) =
      U.pressure γ q * (γ - 1) / (2 * γ) := by
    field_simp [hp.ne', hγ_pos.ne']
  have hrem : 0 < U.pressure γ q - U.pressure γ q * (γ - 1) / (2 * γ) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Zhang–Shu Lax–Friedrichs half-step positivity in `x`**: if `1 < γ`, `U₁, U₂ ∈ G`, and
`|u_k| + c_k ≤ α` for `k = 1, 2`, then `lfHalfStepX γ q α U₁ U₂ ∈ G`. -/
theorem lfHalfStepX_inAdmissibleSet {M : ℕ} {γ α : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M} (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂)
    (hwave₁ : |U₁.velX| + U₁.soundSpeed γ q ≤ α)
    (hwave₂ : |U₂.velX| + U₂.soundSpeed γ q ≤ α) :
    InAdmissibleSet γ q (lfHalfStepX γ q α U₁ U₂) := by
  have hc₁ : 0 < U₁.soundSpeed γ q :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) h₁.pressure_pos) h₁.rho_pos)
  have hc₂ : 0 < U₂.soundSpeed γ q :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) h₂.pressure_pos) h₂.rho_pos)
  have hα : 0 < α := by linarith [abs_nonneg U₁.velX]
  have hs₁ : 0 < α + U₁.velX := by linarith [neg_abs_le U₁.velX]
  have hs₂ : 0 < α - U₂.velX := by linarith [le_abs_self U₂.velX]
  have hw₁ : γ * U₁.pressure γ q ≤ U₁.rho * (α + U₁.velX) ^ 2 := by
    have hc1_le : U₁.soundSpeed γ q ≤ α + U₁.velX := by linarith [neg_abs_le U₁.velX]
    have hsq := Real.sq_sqrt
      (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ γ) h₁.pressure_pos.le) h₁.rho_pos.le)
    rw [ReactiveEulerState.soundSpeed] at hc1_le hc₁
    have hdiv : γ * U₁.pressure γ q / U₁.rho ≤ (α + U₁.velX) ^ 2 := by
      nlinarith [hsq, hc1_le, hc₁.le, hs₁.le]
    linarith [(div_le_iff₀ h₁.rho_pos).mp hdiv]
  have hw₂ : γ * U₂.pressure γ q ≤ U₂.rho * (U₂.velX - α) ^ 2 := by
    have hc2_le : U₂.soundSpeed γ q ≤ α - U₂.velX := by linarith [le_abs_self U₂.velX]
    have hsq := Real.sq_sqrt
      (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ γ) h₂.pressure_pos.le) h₂.rho_pos.le)
    rw [ReactiveEulerState.soundSpeed] at hc2_le hc₂
    have hdiv : γ * U₂.pressure γ q / U₂.rho ≤ (α - U₂.velX) ^ 2 := by
      nlinarith [hsq, hc2_le, hc₂.le, hs₂.le]
    nlinarith [(div_le_iff₀ h₂.rho_pos).mp hdiv]
  let U₁_plus := shiftMomXState U₁ (U₁.pressure γ q / (α + U₁.velX))
    (U₁.pressure γ q * U₁.velX / (α + U₁.velX))
  let U₂_minus := shiftMomXState U₂ (U₂.pressure γ q / (U₂.velX - α))
    (U₂.pressure γ q * U₂.velX / (U₂.velX - α))
  have h1_adm : InAdmissibleSet γ q U₁_plus :=
    shiftMomXState_inAdmissibleSet hγ hs₁.ne' h₁ hw₁
  have h2_adm : InAdmissibleSet γ q U₂_minus :=
    shiftMomXState_inAdmissibleSet hγ (sub_ne_zero.mpr (by linarith)) h₂ hw₂
  have hdecomp : lfHalfStepX γ q α U₁ U₂ =
      ((1 + U₁.velX / α) / 2) • U₁_plus + ((1 - U₂.velX / α) / 2) • U₂_minus := by
    have hρ₁ : U₁.rho ≠ 0 := h₁.rho_ne_zero
    have hρ₂ : U₂.rho ≠ 0 := h₂.rho_ne_zero
    have hden₁ : U₁.momX + α * U₁.rho ≠ 0 := by
      have hpos : 0 < (α + U₁.velX) * U₁.rho := mul_pos hs₁ h₁.rho_pos
      have heq : (α + U₁.velX) * U₁.rho = U₁.momX + α * U₁.rho := by
        simp only [ReactiveEulerState.velX]; field_simp [hρ₁]; ring
      linarith
    have hden₁' : α * U₁.rho + U₁.momX ≠ 0 := by rwa [add_comm]
    have hden₂ : U₂.momX - α * U₂.rho ≠ 0 := by
      have hpos : 0 < (α - U₂.velX) * U₂.rho := mul_pos hs₂ h₂.rho_pos
      have heq : (α - U₂.velX) * U₂.rho = α * U₂.rho - U₂.momX := by
        simp only [ReactiveEulerState.velX]; field_simp [hρ₂]
      linarith
    ext <;> simp [lfHalfStepX, U₁_plus, U₂_minus, shiftMomXState, hρ₁, hρ₂,
      ReactiveEulerState.velX, ReactiveEulerState.velY] <;>
      field_simp [hα.ne', hs₁.ne', hρ₁, hρ₂, hden₁, hden₁', hden₂] <;> ring
  rw [hdecomp]
  have hw1_pos : 0 < (1 + U₁.velX / α) / 2 := by
    rw [div_pos_iff]
    left
    refine ⟨?_, two_pos⟩
    have : (α + U₁.velX) / α = 1 + U₁.velX / α := by field_simp [hα.ne']
    linarith [div_pos hs₁ hα]
  have hw2_pos : 0 < (1 - U₂.velX / α) / 2 := by
    rw [div_pos_iff]
    left
    refine ⟨?_, two_pos⟩
    have : (α - U₂.velX) / α = 1 - U₂.velX / α := by field_simp [hα.ne']
    linarith [div_pos hs₂ hα]
  exact (h1_adm.smul_pos hw1_pos).add hγ (h2_adm.smul_pos hw2_pos)

private def swapXYState {M : ℕ} (U : ReactiveEulerState M) : ReactiveEulerState M where
  rho := U.rho
  momX := U.momY
  momY := U.momX
  energy := U.energy
  species := U.species
  sum_species := U.sum_species

private theorem swapXYState_inAdmissibleSet {M : ℕ} {γ : ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} :
    InAdmissibleSet γ q (swapXYState U) ↔ InAdmissibleSet γ q U := by
  simp [InAdmissibleSet, ReactiveEulerState.pressure, ReactiveEulerState.internalEnergy,
    ReactiveEulerState.kineticEnergy, swapXYState, add_comm]

private theorem swapXYState_soundSpeed {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    (swapXYState U).soundSpeed γ q = U.soundSpeed γ q := by
  simp [ReactiveEulerState.soundSpeed, ReactiveEulerState.pressure,
    ReactiveEulerState.internalEnergy, ReactiveEulerState.kineticEnergy, swapXYState, add_comm]

private theorem swapXYState_lfHalfStepY {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) :
    swapXYState (lfHalfStepY γ q α U₁ U₂) =
      lfHalfStepX γ q α (swapXYState U₁) (swapXYState U₂) := by
  ext <;>
    simp [lfHalfStepX, lfHalfStepY, fluxX, fluxY, swapXYState, ReactiveEulerState.velX,
      ReactiveEulerState.velY, ReactiveEulerState.pressure, ReactiveEulerState.internalEnergy,
      ReactiveEulerState.kineticEnergy, add_comm] <;>
    split_ifs <;> simp

/-- **Zhang–Shu Lax–Friedrichs half-step positivity in `y`**: if `1 < γ`, `U₁, U₂ ∈ G`, and
`|v_k| + c_k ≤ α` for `k = 1, 2`, then `lfHalfStepY γ q α U₁ U₂ ∈ G`. -/
theorem lfHalfStepY_inAdmissibleSet {M : ℕ} {γ α : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M} (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂)
    (hwave₁ : |U₁.velY| + U₁.soundSpeed γ q ≤ α)
    (hwave₂ : |U₂.velY| + U₂.soundSpeed γ q ≤ α) :
    InAdmissibleSet γ q (lfHalfStepY γ q α U₁ U₂) := by
  rw [← swapXYState_inAdmissibleSet, swapXYState_lfHalfStepY]
  have hw1 : |(swapXYState U₁).velX| + (swapXYState U₁).soundSpeed γ q ≤ α := by
    rw [swapXYState_soundSpeed]; exact hwave₁
  have hw2 : |(swapXYState U₂).velX| + (swapXYState U₂).soundSpeed γ q ≤ α := by
    rw [swapXYState_soundSpeed]; exact hwave₂
  exact lfHalfStepX_inAdmissibleSet hγ
    (swapXYState_inAdmissibleSet.mpr h₁) (swapXYState_inAdmissibleSet.mpr h₂) hw1 hw2

/-! ### Quadrature Node Set `S_{K_{ij}}` and Convection CFL Positivity Theorem -/

/-- Affine map `t ↦ a + (b - a) * t` from `[0, 1]` onto `[a, b]`. -/
def affineNode (a b t : ℝ) : ℝ :=
  a + (b - a) * t

/-- `(M + 1)`-point Gauss–Legendre quadrature nodes on `[a, b]`. -/
noncomputable def cellGaussNodes (a b : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  fun β ↦ affineNode a b (Quadrature.gaussLegendreUnitNodes M β)

/-- `(M + 1)`-point Gauss–Lobatto–Legendre quadrature nodes on `[a, b]`. -/
noncomputable def cellLobattoNodes (a b : ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  fun r ↦ affineNode a b (Quadrature.gaussLobattoUnitNodes M r)

theorem affineNode_def (a b t : ℝ) : affineNode a b t = a + (b - a) * t :=
  rfl

theorem cellGaussNodes_def (a b : ℝ) (M : ℕ) :
    cellGaussNodes a b M = fun β ↦ affineNode a b (Quadrature.gaussLegendreUnitNodes M β) :=
  rfl

theorem cellGaussNodes_apply (a b : ℝ) (M : ℕ) (β : Fin (M + 1)) :
    cellGaussNodes a b M β = affineNode a b (Quadrature.gaussLegendreUnitNodes M β) :=
  rfl

theorem cellLobattoNodes_def (a b : ℝ) (M : ℕ) :
    cellLobattoNodes a b M = fun r ↦ affineNode a b (Quadrature.gaussLobattoUnitNodes M r) :=
  rfl

theorem cellLobattoNodes_apply (a b : ℝ) (M : ℕ) (r : Fin (M + 1)) :
    cellLobattoNodes a b M r = affineNode a b (Quadrature.gaussLobattoUnitNodes M r) :=
  rfl

@[simp] theorem cellLobattoNodes_zero (a b : ℝ) (M : ℕ) :
    cellLobattoNodes a b M 0 = a := by
  simp [cellLobattoNodes, affineNode, Quadrature.gaussLobattoUnitNodes_zero]

@[simp] theorem cellLobattoNodes_last (a b : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    cellLobattoNodes a b M (Fin.last M) = b := by
  simp [cellLobattoNodes, affineNode, Quadrature.gaussLobattoUnitNodes_last hM]

private theorem iterate_deriv_comp_one_sub (k : ℕ) (p : ℝ[X]) :
    Polynomial.derivative^[k] (p.comp (1 - Polynomial.X)) =
      (-1 : ℝ[X]) ^ k * (Polynomial.derivative^[k] p).comp (1 - Polynomial.X) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_mul, Polynomial.derivative_pow,
      Polynomial.derivative_neg, Polynomial.derivative_one, neg_zero, mul_zero, zero_mul,
      zero_add, Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_X, zero_sub, Function.iterate_succ_apply']
    ring

private theorem shiftedLegendreReal_eval_one_sub (n : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal n).eval (1 - x) =
      (-1 : ℝ) ^ n * (Quadrature.shiftedLegendreReal n).eval x := by
  let f : ℝ[X] := Polynomial.X ^ n * (1 - Polynomial.X) ^ n
  have hf_symm : f.comp (1 - Polynomial.X) = f := by
    simp only [f, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp]
    ring
  have hrod := congrArg (Polynomial.eval x) (Quadrature.factorial_mul_shiftedLegendreReal_eq n)
  have hrod_rev := congrArg (Polynomial.eval x)
    (congrArg (Polynomial.derivative^[n]) hf_symm)
  rw [iterate_deriv_comp_one_sub] at hrod_rev
  dsimp only [f] at hrod_rev
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrod1 := congrArg (Polynomial.eval (1 - x))
    (Quadrature.factorial_mul_shiftedLegendreReal_eq n)
  have h1 : (n.factorial : ℝ) * (Quadrature.shiftedLegendreReal n).eval (1 - x) =
      (-1 : ℝ) ^ n * ((n.factorial : ℝ) * (Quadrature.shiftedLegendreReal n).eval x) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_neg,
      Polynomial.eval_one, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_X] at hrod hrod1 hrod_rev
    calc (n.factorial : ℝ) * (Quadrature.shiftedLegendreReal n).eval (1 - x)
        = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n *
            (Polynomial.derivative^[n] (Polynomial.X ^ n * (1 - Polynomial.X) ^ n)).eval
              (1 - x)) := by
          rw [← hrod1, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
      _ = (-1 : ℝ) ^ n * ((n.factorial : ℝ) * (Quadrature.shiftedLegendreReal n).eval x) := by
          rw [hrod_rev, ← hrod]
  exact mul_left_cancel₀ hfac (by linarith)

private theorem derivative_shiftedLegendreReal_eval_one_sub (n : ℕ) (x : ℝ) :
    (Quadrature.shiftedLegendreReal n).derivative.eval (1 - x) =
      (-1 : ℝ) ^ (n + 1) * (Quadrature.shiftedLegendreReal n).derivative.eval x := by
  have hpoly : (Quadrature.shiftedLegendreReal n).comp (1 - Polynomial.X) =
      Polynomial.C ((-1 : ℝ) ^ n) * Quadrature.shiftedLegendreReal n :=
    Polynomial.funext fun t ↦ by simp [Polynomial.eval_comp, shiftedLegendreReal_eval_one_sub]
  have hderiv := congrArg (Polynomial.eval x) (congrArg Polynomial.derivative hpoly)
  simp only [Polynomial.derivative_comp, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_X, zero_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
    zero_mul, zero_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_neg, Polynomial.eval_C] at hderiv
  rw [pow_succ']
  linarith

private theorem gaussLobattoUnitNodes_rev {M : ℕ} (hM : 1 ≤ M) (r : Fin (M + 1)) :
    1 - Quadrature.gaussLobattoUnitNodes M (Fin.rev r) = Quadrature.gaussLobattoUnitNodes M r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hspec :=
    (Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal
      (Nat.succ_pos m)).choose_spec
  let ζ : Fin m → ℝ :=
    (Quadrature.existsUnique_strictMono_roots_derivative_shiftedLegendreReal
      (Nat.succ_pos m)).choose
  let ζ_rev : Fin m → ℝ := fun j ↦ 1 - ζ (Fin.rev j)
  have hζ_rev_eq : ζ_rev = ζ := hspec.2 ζ_rev ⟨
    fun i j hij ↦ sub_lt_sub_left (hspec.1.1 (Fin.rev_lt_rev.mpr hij)) 1,
    fun j ↦ ⟨sub_pos.mpr (hspec.1.2.1 _).2, sub_lt_self 1 (hspec.1.2.1 _).1⟩,
    fun j ↦ by
      dsimp only [ζ_rev]
      rw [derivative_shiftedLegendreReal_eval_one_sub]
      exact mul_eq_zero_of_right _ (hspec.1.2.2 _)⟩
  by_cases hr0 : r.val = 0
  · have hr : r = 0 := Fin.ext hr0
    subst hr
    have hrev0 : (Fin.rev (0 : Fin (m + 2))) = Fin.last (m + 1) := by ext; simp
    rw [hrev0, Quadrature.gaussLobattoUnitNodes_zero,
      Quadrature.gaussLobattoUnitNodes_last (Nat.succ_pos m), sub_self]
  · by_cases hrm : r.val = m + 1
    · have hr : r = Fin.last (m + 1) := Fin.ext hrm
      subst hr
      have hrevl : Fin.rev (Fin.last (m + 1)) = 0 := by ext; simp
      rw [hrevl, Quadrature.gaussLobattoUnitNodes_zero,
        Quadrature.gaussLobattoUnitNodes_last (Nat.succ_pos m), sub_zero]
    · let xInterior : Fin m → ℝ := fun j ↦
        Quadrature.gaussLobattoUnitNodes (m + 1) ⟨j.val + 1, by omega⟩
      have hx_eq : xInterior = ζ := hspec.2 xInterior ⟨
        fun i j hij ↦ Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)
          (Nat.succ_lt_succ hij),
        fun j ↦ by
          have hmono := Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)
          have h0 : (0 : Fin (m + 2)) < ⟨j.val + 1, by omega⟩ := Nat.zero_lt_succ _
          have hl : (⟨j.val + 1, by omega⟩ : Fin (m + 2)) < Fin.last (m + 1) := by
            change j.val + 1 < m + 1; omega
          exact ⟨by simpa [Quadrature.gaussLobattoUnitNodes_zero] using hmono h0,
            by simpa [Quadrature.gaussLobattoUnitNodes_last (Nat.succ_pos m)] using hmono hl⟩,
        fun j ↦ by
          have heval := Quadrature.eval_lobattoPoly_gaussLobattoUnitNodes (Nat.succ_pos m)
            ⟨j.val + 1, by omega⟩
          simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_X, mul_eq_zero] at heval
          have hmono := Quadrature.strictMono_gaussLobattoUnitNodes (Nat.succ_pos m)
          have h0 : 0 < xInterior j := by
            simpa [xInterior, Quadrature.gaussLobattoUnitNodes_zero] using
              hmono (show (0 : Fin (m + 2)) < ⟨j.val + 1, by omega⟩ from Nat.zero_lt_succ _)
          have hl : xInterior j < 1 := by
            simpa [xInterior, Quadrature.gaussLobattoUnitNodes_last (Nat.succ_pos m)] using
              hmono (show (⟨j.val + 1, by omega⟩ : Fin (m + 2)) < Fin.last (m + 1) by
                change j.val + 1 < m + 1; omega)
          rcases heval with (hx0 | hx1) | hderiv
          · linarith
          · linarith
          · exact hderiv⟩
      have idx_eq : (⟨(Fin.rev r).val - 1, by simp only [Fin.val_rev]; omega⟩ : Fin m) =
          Fin.rev ⟨r.val - 1, by omega⟩ := by
        ext; simp [Fin.val_rev]; omega
      have h1 : Quadrature.gaussLobattoUnitNodes (m + 1) (Fin.rev r) =
          ζ ⟨(Fin.rev r).val - 1, by simp only [Fin.val_rev]; omega⟩ := by
        have hidx : (⟨(⟨(Fin.rev r).val - 1, by simp only [Fin.val_rev]; omega⟩ :
            Fin m).val + 1, by simp only [Fin.val_rev]; omega⟩ : Fin (m + 2)) = Fin.rev r := by
          ext; simp only [Fin.val_rev]; omega
        rw [← hx_eq]; dsimp only [xInterior]; rw [hidx]
      have h2 : Quadrature.gaussLobattoUnitNodes (m + 1) r =
          ζ ⟨r.val - 1, by omega⟩ := by
        have hidx : (⟨(⟨r.val - 1, by omega⟩ : Fin m).val + 1, by omega⟩ :
            Fin (m + 2)) = r := by ext; simp; omega
        rw [← hx_eq]; dsimp only [xInterior]; rw [hidx]
      rw [h1, h2, idx_eq]
      exact congrFun hζ_rev_eq ⟨r.val - 1, by omega⟩

/-- Endpoint weight symmetry `ω̂_M = ω̂_0` of the `(M + 1)`-point Gauss–Lobatto–Legendre rule
(`1 ≤ M`). -/
theorem gaussLobattoUnitRule_weights_last_eq_zero {M : ℕ} (hM : 1 ≤ M) :
    (Quadrature.gaussLobattoUnitRule M).weights (Fin.last M) =
      (Quadrature.gaussLobattoUnitRule M).weights 0 := by
  let Q_rev : Quadrature.UnitRule (M + 1) :=
    { nodes := Quadrature.gaussLobattoUnitNodes M
      weights := fun r ↦ (Quadrature.gaussLobattoUnitRule M).weights (Fin.rev r) }
  have hexact_orig := Quadrature.isExactOfDegree_gaussLobattoUnitRule hM
  have hQ_rev : Q_rev.IsExactOfDegree (2 * M - 1) := by
    intro p hp
    let p_rev : ℝ[X] := p.comp (1 - Polynomial.X)
    have hp_rev_deg : p_rev.natDegree ≤ 2 * M - 1 := by
      have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ h1X)).trans
        (by simpa using hp)
    have hsum_rev : Q_rev.eval (fun t ↦ p.eval t) =
        (Quadrature.gaussLobattoUnitRule M).eval (fun t ↦ p_rev.eval t) := by
      simp only [Q_rev, Quadrature.UnitRule.eval_apply, smul_eq_mul,
        Quadrature.gaussLobattoUnitRule_nodes]
      refine (Equiv.sum_comp (Fin.revPerm (n := M + 1))
        (fun r ↦ (Quadrature.gaussLobattoUnitRule M).weights (Fin.rev r) *
          p.eval (Quadrature.gaussLobattoUnitNodes M r))).symm.trans ?_
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hnode := gaussLobattoUnitNodes_rev hM (Fin.rev r)
      rw [Fin.rev_rev] at hnode
      simp only [Fin.revPerm_apply, Fin.rev_rev, p_rev, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X, hnode]
    have hint_rev : ∫ t in (0 : ℝ)..1, p_rev.eval t = ∫ t in (0 : ℝ)..1, p.eval t := by
      have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
        (f := fun t ↦ p.eval t) 1
      simpa [p_rev, Polynomial.eval_comp] using hsub
    rw [hsum_rev, hexact_orig p_rev hp_rev_deg, hint_rev]
  have hEq := Quadrature.eq_interpolatoryUnitRule_of_isExactOfDegree
    (Quadrature.injective_gaussLobattoUnitNodes M) (hQ_rev.mono (by omega))
  have hw0 := congrFun (congrArg Quadrature.UnitRule.weights hEq) 0
  have hrev0 : Fin.rev (0 : Fin (M + 1)) = Fin.last M := by ext; simp
  simpa [Q_rev, Quadrature.gaussLobattoUnitRule_def, hrev0] using hw0

/-- Tensor-product quadrature test point set
`S_{K_{ij}} = (p^x × p̂^y) ∪ (p̂^x × p^y) ∪ (p^x × p^y)` on `[xL, xR] × [yB, yT]`. -/
noncomputable def cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) :
    Set (ℝ × ℝ) :=
  {p | (∃ β r, p = (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob r)) ∨
       (∃ r β, p = (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β)) ∨
       (∃ β₁ β₂, p = (cellGaussNodes xL xR M_gauss β₁, cellGaussNodes yB yT M_gauss β₂))}

theorem mem_cellQuadratureNodes_iff (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ) (p : ℝ × ℝ) :
    p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob ↔
      (∃ β r, p = (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob r)) ∨
      (∃ r β, p = (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β)) ∨
      (∃ β₁ β₂, p = (cellGaussNodes xL xR M_gauss β₁, cellGaussNodes yB yT M_gauss β₂)) :=
  Iff.rfl

theorem gauss_lobatto_mem_cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ)
    (β : Fin (M_gauss + 1)) (r : Fin (M_lob + 1)) :
    (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob r) ∈
      cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
  Or.inl ⟨β, r, rfl⟩

theorem lobatto_gauss_mem_cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ)
    (r : Fin (M_lob + 1)) (β : Fin (M_gauss + 1)) :
    (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β) ∈
      cellQuadratureNodes xL xR yB yT M_gauss M_lob :=
  Or.inr (Or.inl ⟨r, β, rfl⟩)

theorem leftEdge_gauss_mem_cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ)
    (β : Fin (M_gauss + 1)) :
    (xL, cellGaussNodes yB yT M_gauss β) ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob := by
  simpa using lobatto_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob 0 β

theorem rightEdge_gauss_mem_cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss : ℕ) {M_lob : ℕ}
    (hM : 1 ≤ M_lob) (β : Fin (M_gauss + 1)) :
    (xR, cellGaussNodes yB yT M_gauss β) ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob := by
  simpa [cellLobattoNodes_last xL xR hM] using
    lobatto_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob (Fin.last M_lob) β

theorem bottomEdge_gauss_mem_cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss M_lob : ℕ)
    (β : Fin (M_gauss + 1)) :
    (cellGaussNodes xL xR M_gauss β, yB) ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob := by
  simpa using gauss_lobatto_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β 0

theorem topEdge_gauss_mem_cellQuadratureNodes (xL xR yB yT : ℝ) (M_gauss : ℕ) {M_lob : ℕ}
    (hM : 1 ≤ M_lob) (β : Fin (M_gauss + 1)) :
    (cellGaussNodes xL xR M_gauss β, yT) ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob := by
  simpa [cellLobattoNodes_last yB yT hM] using
    gauss_lobatto_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β (Fin.last M_lob)

/-- Tensor-product quadrature exactness on `[xL, xR] × [yB, yT]`: any separable tensor-product
polynomial `U(x, y) = ∑ m, (P_x m).eval x * (P_y m).eval y • V m` of coordinate degrees at most
`dx` and `dy` is integrated identically by any two unit quadrature rules `Qx` and `Qy` exact of
degrees `dx` and `dy`. -/
theorem tensor_quadrature_exact_of_poly {M nx ny dx dy N : ℕ}
    {Qx : Quadrature.UnitRule nx} {Qy : Quadrature.UnitRule ny}
    (hQx : Qx.IsExactOfDegree dx) (hQy : Qy.IsExactOfDegree dy)
    (xL xR yB yT : ℝ) (Px Py : Fin N → ℝ[X]) (V : Fin N → ReactiveEulerState M)
    (hdeg_x : ∀ m, (Px m).natDegree ≤ dx) (hdeg_y : ∀ m, (Py m).natDegree ≤ dy) :
    ∑ i : Fin nx, ∑ j : Fin ny, (Qx.weights i * Qy.weights j) •
      (∑ m : Fin N, ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
        (Py m).eval (affineNode yB yT (Qy.nodes j))) • V m) =
    ∑ m : Fin N, ((∫ t in (0 : ℝ)..1, (Px m).eval (affineNode xL xR t)) *
      (∫ s in (0 : ℝ)..1, (Py m).eval (affineNode yB yT s))) • V m := by
  have h1d : ∀ (n d : ℕ) (Q : Quadrature.UnitRule n) (hQ : Q.IsExactOfDegree d)
      (a b : ℝ) (P : ℝ[X]) (hP : P.natDegree ≤ d),
      ∑ i : Fin n, Q.weights i * P.eval (affineNode a b (Q.nodes i)) =
        ∫ t in (0 : ℝ)..1, P.eval (affineNode a b t) := by
    intro n d Q hQ a b P hP
    let q : ℝ[X] := P.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
    have haff : (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by
        simp only [Polynomial.natDegree_C, zero_le, max_eq_right]
        exact (Polynomial.natDegree_C_mul_le (b - a) Polynomial.X).trans Polynomial.natDegree_X_le)
    have hq_deg : q.natDegree ≤ d :=
      (Polynomial.natDegree_comp_le.trans (Nat.mul_le_mul_left _ haff)).trans (by simpa using hP)
    have hQq : Q.eval (fun t ↦ q.eval t) = ∫ t in (0 : ℝ)..1, q.eval t := hQ q hq_deg
    simpa [q, affineNode, Polynomial.eval_comp, Quadrature.UnitRule.eval_apply, smul_eq_mul] using
      hQq
  have hswap : ∑ i : Fin nx, ∑ j : Fin ny, (Qx.weights i * Qy.weights j) •
      (∑ m : Fin N, ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
        (Py m).eval (affineNode yB yT (Qy.nodes j))) • V m) =
      ∑ m : Fin N, ∑ j : Fin ny, ∑ i : Fin nx,
        ((Qx.weights i * Qy.weights j) *
          ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
           (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m := by
    calc ∑ i : Fin nx, ∑ j : Fin ny, (Qx.weights i * Qy.weights j) •
          (∑ m : Fin N, ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
            (Py m).eval (affineNode yB yT (Qy.nodes j))) • V m)
        = ∑ i : Fin nx, ∑ j : Fin ny, ∑ m : Fin N,
            ((Qx.weights i * Qy.weights j) *
              ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
               (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [smul_smul]
      _ = ∑ m : Fin N, ∑ j : Fin ny, ∑ i : Fin nx,
            ((Qx.weights i * Qy.weights j) *
              ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
               (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m :=
          (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm)).trans
            Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod : ∑ j : Fin ny, ∑ i : Fin nx,
      (Qx.weights i * Qy.weights j *
        ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
         (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m =
      ((∑ i : Fin nx, Qx.weights i * (Px m).eval (affineNode xL xR (Qx.nodes i))) *
       (∑ j : Fin ny, Qy.weights j * (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m := by
    symm
    rw [Finset.sum_mul, Finset.sum_smul]
    calc ∑ i : Fin nx,
          (Qx.weights i * (Px m).eval (affineNode xL xR (Qx.nodes i)) *
            ∑ j : Fin ny, Qy.weights j * (Py m).eval (affineNode yB yT (Qy.nodes j))) • V m
        = ∑ i : Fin nx, ∑ j : Fin ny,
            (Qx.weights i * Qy.weights j *
              ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
               (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          ring
      _ = ∑ j : Fin ny, ∑ i : Fin nx,
            (Qx.weights i * Qy.weights j *
              ((Px m).eval (affineNode xL xR (Qx.nodes i)) *
               (Py m).eval (affineNode yB yT (Qy.nodes j)))) • V m :=
          Finset.sum_comm
  rw [hprod]
  congr 1
  congr 1
  · exact h1d nx dx Qx hQx xL xR (Px m) (hdeg_x m)
  · exact h1d ny dy Qy hQy yB yT (Py m) (hdeg_y m)

/-- Forward-Euler discontinuous Galerkin convection cell-average update on `[xL, xR] × [yB, yT]`
using `(M_gauss + 1)`-point Gauss–Legendre edge quadrature and the 2D Lax–Friedrichs flux. -/
noncomputable def convectionCellAverageUpdate {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (Δt xL xR yB yT : ℝ) (M_gauss : ℕ)
    (U_K : ℝ × ℝ → ReactiveEulerState M)
    (U_bar : ReactiveEulerState M)
    (U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M) :
    ReactiveEulerState M :=
  let w := (Quadrature.gaussLegendreUnitRule M_gauss).weights
  let px := cellGaussNodes xL xR M_gauss
  let py := cellGaussNodes yB yT M_gauss
  let lam1 := Δt / (xR - xL)
  let lam2 := Δt / (yT - yB)
  U_bar
    - lam1 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2D γ q α (U_K (xR, py β)) (U_extR β) 1 0 +
         lfFlux2D γ q α (U_K (xL, py β)) (U_extL β) (-1) 0)
    - lam2 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2D γ q α (U_K (px β, yT)) (U_extT β) 0 1 +
         lfFlux2D γ q α (U_K (px β, yB)) (U_extB β) 0 (-1))

/-- **Positivity-preserving CFL theorem for the DG convection discretization**: on a rectangular
cell `[xL, xR] × [yB, yT]` with `1 < γ` and `1 ≤ M_lob`, if the cell average `U_bar` agrees with
both the Gauss–Lobatto × Gauss and Gauss × Gauss–Lobatto quadrature rules (exact for `Q^k` when
`2 * M_lob - 1 ≥ k` and `2 * M_gauss + 1 ≥ k`), all cell states in `S_{K_{ij}}` and exterior trace
states at edge Gauss points belong to `G`, `α` bounds `|u| + c` and `|v| + c` at those points,
and `α * (Δt / Δx + Δt / Δy) ≤ ω̂₀`, then `convectionCellAverageUpdate ... ∈ G`. -/
theorem convectionCellAverageUpdate_inAdmissibleSet {M : ℕ} {γ α Δt xL xR yB yT : ℝ}
    (hγ : 1 < γ) {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
    (hΔt : 0 < Δt) (hΔx : 0 < xR - xL) (hΔy : 0 < yT - yB)
    {q : Fin M → ℝ}
    {U_K : ℝ × ℝ → ReactiveEulerState M} {U_bar : ReactiveEulerState M}
    {U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M}
    (hbar_x : U_bar = ∑ r : Fin (M_lob + 1), ∑ β : Fin (M_gauss + 1),
      ((Quadrature.gaussLobattoUnitRule M_lob).weights r *
        (Quadrature.gaussLegendreUnitRule M_gauss).weights β) •
      U_K (cellLobattoNodes xL xR M_lob r, cellGaussNodes yB yT M_gauss β))
    (hbar_y : U_bar = ∑ β : Fin (M_gauss + 1), ∑ s : Fin (M_lob + 1),
      ((Quadrature.gaussLegendreUnitRule M_gauss).weights β *
        (Quadrature.gaussLobattoUnitRule M_lob).weights s) •
      U_K (cellGaussNodes xL xR M_gauss β, cellLobattoNodes yB yT M_lob s))
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob, InAdmissibleSet γ q (U_K p))
    (hU_extL : ∀ β, InAdmissibleSet γ q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSet γ q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSet γ q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSet γ q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K p)| + ReactiveEulerState.soundSpeed γ q (U_K p) ≤ α ∧
      |ReactiveEulerState.velY (U_K p)| + ReactiveEulerState.soundSpeed γ q (U_K p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeed γ q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeed γ q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeed γ q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeed γ q (U_extT β) ≤ α)
    (hcfl : α * (Δt / (xR - xL) + Δt / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSet γ q
      (convectionCellAverageUpdate γ q α Δt xL xR yB yT M_gauss U_K U_bar
        U_extL U_extR U_extB U_extT) := by
  let w := (Quadrature.gaussLegendreUnitRule M_gauss).weights
  let w_lob := (Quadrature.gaussLobattoUnitRule M_lob).weights
  let px := cellGaussNodes xL xR M_gauss
  let py := cellGaussNodes yB yT M_gauss
  let px_lob := cellLobattoNodes xL xR M_lob
  let py_lob := cellLobattoNodes yB yT M_lob
  let lam1 := Δt / (xR - xL)
  let lam2 := Δt / (yT - yB)
  have hw_pos : ∀ β, 0 < w β := Quadrature.isPositive_gaussLegendreUnitRule M_gauss
  have hwlob_pos : ∀ r, 0 < w_lob r := Quadrature.isPositive_gaussLobattoUnitRule hM_lob
  have hwlob_last : w_lob (Fin.last M_lob) = w_lob 0 :=
    gaussLobattoUnitRule_weights_last_eq_zero hM_lob
  have hlam1 : 0 < lam1 := div_pos hΔt hΔx
  have hlam2 : 0 < lam2 := div_pos hΔt hΔy
  have hlam12 : 0 < lam1 + lam2 := add_pos hlam1 hlam2
  have hc0 : 0 < (U_K (xL, py 0)).soundSpeed γ q := by
    have h0 := hU_S (xL, py 0) (leftEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob 0)
    exact Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) h0.pressure_pos) h0.rho_pos)
  have hα : 0 < α := by
    have hw0 := (hwave_K (xL, py 0)
      (leftEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob 0)).1
    linarith [abs_nonneg (U_K (xL, py 0)).velX]
  have hmu : 0 ≤ w_lob 0 / (lam1 + lam2) - α :=
    sub_nonneg.mpr ((le_div_iff₀ hlam12).mpr hcfl)
  have h0_ne_last : (0 : Fin (M_lob + 1)) ≠ Fin.last M_lob := fun h ↦ by
    have hv := congrArg Fin.val h; simp at hv; omega
  let interior : Finset (Fin (M_lob + 1)) := (Finset.univ.erase 0).erase (Fin.last M_lob)
  have hsplit_lob : ∀ f : Fin (M_lob + 1) → ReactiveEulerState M,
      ∑ r : Fin (M_lob + 1), f r = f 0 + f (Fin.last M_lob) + ∑ r ∈ interior, f r := by
    intro f
    have hmem_last : Fin.last M_lob ∈ Finset.univ.erase (0 : Fin (M_lob + 1)) :=
      Finset.mem_erase.mpr ⟨h0_ne_last.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ 0),
      ← Finset.add_sum_erase (Finset.univ.erase 0) f hmem_last, add_assoc]
  -- X-direction boundary + flux decomposition at each Gauss node `β`
  let xEdgeTerm : Fin (M_gauss + 1) → ReactiveEulerState M := fun β ↦
    (lam1 * α) • lfHalfStepX γ q α (U_K (xL, py β)) (U_extR β) +
    (lam1 * α) • lfHalfStepX γ q α (U_extL β) (U_K (xR, py β)) +
    (lam1 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (xR, py β) +
    (lam1 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (xL, py β)
  have hxEdge_eq : ∀ β : Fin (M_gauss + 1),
      (lam1 / (lam1 + lam2)) •
        (w_lob 0 • U_K (xL, py β) + w_lob (Fin.last M_lob) • U_K (xR, py β)) -
      lam1 • (lfFlux2D γ q α (U_K (xR, py β)) (U_extR β) 1 0 +
              lfFlux2D γ q α (U_K (xL, py β)) (U_extL β) (-1) 0) = xEdgeTerm β := by
    intro β
    ext <;> simp [xEdgeTerm, lfHalfStepX, lfFlux2D, hwlob_last] <;>
      field_simp [hα.ne', hlam12.ne'] <;> ring
  -- Y-direction boundary + flux decomposition at each Gauss node `β`
  let yEdgeTerm : Fin (M_gauss + 1) → ReactiveEulerState M := fun β ↦
    (lam2 * α) • lfHalfStepY γ q α (U_K (px β, yB)) (U_extT β) +
    (lam2 * α) • lfHalfStepY γ q α (U_extB β) (U_K (px β, yT)) +
    (lam2 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (px β, yT) +
    (lam2 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (px β, yB)
  have hyEdge_eq : ∀ β : Fin (M_gauss + 1),
      (lam2 / (lam1 + lam2)) •
        (w_lob 0 • U_K (px β, yB) + w_lob (Fin.last M_lob) • U_K (px β, yT)) -
      lam2 • (lfFlux2D γ q α (U_K (px β, yT)) (U_extT β) 0 1 +
              lfFlux2D γ q α (U_K (px β, yB)) (U_extB β) 0 (-1)) = yEdgeTerm β := by
    intro β
    ext <;> simp [yEdgeTerm, lfHalfStepY, lfFlux2D, hwlob_last] <;>
      field_simp [hα.ne', hlam12.ne'] <;> ring
  -- Combine `U_bar = (lam1 / (lam1 + lam2)) • U_bar + (lam2 / (lam1 + lam2)) • U_bar`
  have hUbar_split : U_bar = (lam1 / (lam1 + lam2)) • U_bar + (lam2 / (lam1 + lam2)) • U_bar := by
    rw [← add_smul, ← add_div, div_self hlam12.ne', one_smul]
  have hx_part : (lam1 / (lam1 + lam2)) • U_bar -
      lam1 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2D γ q α (U_K (xR, py β)) (U_extR β) 1 0 +
         lfFlux2D γ q α (U_K (xL, py β)) (U_extL β) (-1) 0) =
      (∑ β : Fin (M_gauss + 1), w β • xEdgeTerm β) +
      ∑ r ∈ interior, ∑ β : Fin (M_gauss + 1),
        ((lam1 / (lam1 + lam2)) * (w_lob r * w β)) • U_K (px_lob r, py β) := by
    conv_lhs => rw [hbar_x]
    rw [hsplit_lob]
    simp only [cellLobattoNodes_zero, cellLobattoNodes_last xL xR hM_lob]
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      add_sub_right_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← hxEdge_eq β]
      simp only [w, w_lob, py]
      module
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [w, w_lob, px_lob, py, smul_smul]
  have hy_part : (lam2 / (lam1 + lam2)) • U_bar -
      lam2 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2D γ q α (U_K (px β, yT)) (U_extT β) 0 1 +
         lfFlux2D γ q α (U_K (px β, yB)) (U_extB β) 0 (-1)) =
      (∑ β : Fin (M_gauss + 1), w β • yEdgeTerm β) +
      ∑ s ∈ interior, ∑ β : Fin (M_gauss + 1),
        ((lam2 / (lam1 + lam2)) * (w_lob s * w β)) • U_K (px β, py_lob s) := by
    conv_lhs => rw [hbar_y]
    rw [Finset.sum_comm, hsplit_lob]
    simp only [cellLobattoNodes_zero, cellLobattoNodes_last yB yT hM_lob]
    rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum,
      add_sub_right_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [← hyEdge_eq β]
      simp only [w, w_lob, px]
      module
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [w, w_lob, px, py_lob, smul_smul]
      rw [mul_comm (w β)]
  -- Admissibility of each component in the convex decomposition
  have hxEdge_adm : ∀ β, InAdmissibleSet γ q (xEdgeTerm β) := by
    intro β
    have hL_mem := leftEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β
    have hR_mem := rightEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss hM_lob β
    have hL_adm := hU_S _ hL_mem
    have hR_adm := hU_S _ hR_mem
    have hhalf1 := lfHalfStepX_inAdmissibleSet hγ hL_adm (hU_extR β)
      (hwave_K _ hL_mem).1 (hwave_extR β)
    have hhalf2 := lfHalfStepX_inAdmissibleSet hγ (hU_extL β) hR_adm
      (hwave_extL β) (hwave_K _ hR_mem).1
    have h12 := (hhalf1.smul_pos (mul_pos hlam1 hα)).add hγ (hhalf2.smul_pos (mul_pos hlam1 hα))
    have hc_nonneg : 0 ≤ lam1 * (w_lob 0 / (lam1 + lam2) - α) := mul_nonneg hlam1.le hmu
    rcases eq_or_lt_of_le hc_nonneg with hc0_eq | hc_pos
    · simpa [xEdgeTerm, ← hc0_eq] using h12
    · exact (h12.add hγ (hR_adm.smul_pos hc_pos)).add hγ (hL_adm.smul_pos hc_pos)
  have hyEdge_adm : ∀ β, InAdmissibleSet γ q (yEdgeTerm β) := by
    intro β
    have hB_mem := bottomEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β
    have hT_mem := topEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss hM_lob β
    have hB_adm := hU_S _ hB_mem
    have hT_adm := hU_S _ hT_mem
    have hhalf1 := lfHalfStepY_inAdmissibleSet hγ hB_adm (hU_extT β)
      (hwave_K _ hB_mem).2 (hwave_extT β)
    have hhalf2 := lfHalfStepY_inAdmissibleSet hγ (hU_extB β) hT_adm
      (hwave_extB β) (hwave_K _ hT_mem).2
    have h12 := (hhalf1.smul_pos (mul_pos hlam2 hα)).add hγ (hhalf2.smul_pos (mul_pos hlam2 hα))
    have hc_nonneg : 0 ≤ lam2 * (w_lob 0 / (lam1 + lam2) - α) := mul_nonneg hlam2.le hmu
    rcases eq_or_lt_of_le hc_nonneg with hc0_eq | hc_pos
    · simpa [yEdgeTerm, ← hc0_eq] using h12
    · exact (h12.add hγ (hT_adm.smul_pos hc_pos)).add hγ (hB_adm.smul_pos hc_pos)
  have hxSum_adm : InAdmissibleSet γ q (∑ β : Fin (M_gauss + 1), w β • xEdgeTerm β) :=
    InAdmissibleSet.sum_smul Finset.univ hγ (fun β _ ↦ (hw_pos β).le)
      ⟨0, Finset.mem_univ 0, hw_pos 0⟩ (fun β _ _ ↦ hxEdge_adm β)
  have hySum_adm : InAdmissibleSet γ q (∑ β : Fin (M_gauss + 1), w β • yEdgeTerm β) :=
    InAdmissibleSet.sum_smul Finset.univ hγ (fun β _ ↦ (hw_pos β).le)
      ⟨0, Finset.mem_univ 0, hw_pos 0⟩ (fun β _ _ ↦ hyEdge_adm β)
  have hfull_eq : convectionCellAverageUpdate γ q α Δt xL xR yB yT M_gauss U_K U_bar
      U_extL U_extR U_extB U_extT =
      ((∑ β : Fin (M_gauss + 1), w β • xEdgeTerm β) +
       ∑ r ∈ interior, ∑ β : Fin (M_gauss + 1),
         ((lam1 / (lam1 + lam2)) * (w_lob r * w β)) • U_K (px_lob r, py β)) +
      ((∑ β : Fin (M_gauss + 1), w β • yEdgeTerm β) +
       ∑ s ∈ interior, ∑ β : Fin (M_gauss + 1),
         ((lam2 / (lam1 + lam2)) * (w_lob s * w β)) • U_K (px β, py_lob s)) := by
    simp only [convectionCellAverageUpdate]
    rw [hUbar_split, ← hx_part, ← hy_part]
    module
  rw [hfull_eq]
  have hx_full_adm : InAdmissibleSet γ q
      ((∑ β : Fin (M_gauss + 1), w β • xEdgeTerm β) +
       ∑ r ∈ interior, ∑ β : Fin (M_gauss + 1),
         ((lam1 / (lam1 + lam2)) * (w_lob r * w β)) • U_K (px_lob r, py β)) := by
    by_cases hinter : interior = ∅
    · simp [hinter, hxSum_adm]
    · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
      have hrewrite : ∑ r ∈ interior, ∑ β : Fin (M_gauss + 1),
          ((lam1 / (lam1 + lam2)) * (w_lob r * w β)) • U_K (px_lob r, py β) =
          ∑ r ∈ interior, (1 : ℝ) • ∑ β : Fin (M_gauss + 1),
            ((lam1 / (lam1 + lam2)) * (w_lob r * w β)) • U_K (px_lob r, py β) := by simp
      rw [hrewrite]
      refine hxSum_adm.add hγ (InAdmissibleSet.sum_smul interior hγ
        (fun _ _ ↦ zero_le_one) ⟨r₀, hr₀, zero_lt_one⟩ ?_)
      intro r _ _
      refine InAdmissibleSet.sum_smul Finset.univ hγ
        (fun β _ ↦ (mul_pos (div_pos hlam1 hlam12) (mul_pos (hwlob_pos r) (hw_pos β))).le)
        ⟨0, Finset.mem_univ 0, mul_pos (div_pos hlam1 hlam12) (mul_pos (hwlob_pos r) (hw_pos 0))⟩
        (fun β _ _ ↦ hU_S _ (lobatto_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob r β))
  have hy_full_adm : InAdmissibleSet γ q
      ((∑ β : Fin (M_gauss + 1), w β • yEdgeTerm β) +
       ∑ s ∈ interior, ∑ β : Fin (M_gauss + 1),
         ((lam2 / (lam1 + lam2)) * (w_lob s * w β)) • U_K (px β, py_lob s)) := by
    by_cases hinter : interior = ∅
    · simp [hinter, hySum_adm]
    · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hinter
      have hrewrite : ∑ s ∈ interior, ∑ β : Fin (M_gauss + 1),
          ((lam2 / (lam1 + lam2)) * (w_lob s * w β)) • U_K (px β, py_lob s) =
          ∑ s ∈ interior, (1 : ℝ) • ∑ β : Fin (M_gauss + 1),
            ((lam2 / (lam1 + lam2)) * (w_lob s * w β)) • U_K (px β, py_lob s) := by simp
      rw [hrewrite]
      refine hySum_adm.add hγ (InAdmissibleSet.sum_smul interior hγ
        (fun _ _ ↦ zero_le_one) ⟨s₀, hs₀, zero_lt_one⟩ ?_)
      intro s _ _
      refine InAdmissibleSet.sum_smul Finset.univ hγ
        (fun β _ ↦ (mul_pos (div_pos hlam2 hlam12) (mul_pos (hwlob_pos s) (hw_pos β))).le)
        ⟨0, Finset.mem_univ 0, mul_pos (div_pos hlam2 hlam12) (mul_pos (hwlob_pos s) (hw_pos 0))⟩
        (fun β _ _ ↦ hU_S _ (gauss_lobatto_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β s))
  exact hx_full_adm.add hγ hy_full_adm

end Papers.arxiv_2211_05600
