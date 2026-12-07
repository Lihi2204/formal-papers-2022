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

public import Papers.arxiv_2211_05600.EulerState
public import PaperLib.NumericalAnalysis.FiniteVolume.LaxFriedrichs
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bound-Preserving Discontinuous Galerkin Convection Discretization

Formalization of Sections 3.1 and 3.2 of Zhu, Huang, and Yang (`arXiv:2211.05600v1`):
the derived ideal-gas thermodynamic quantities and physical fluxes (both for general
composition-dependent adiabatic index `γFn : (Fin M → ℝ) → ℝ` and constant `γ`), the convex
admissible invariant domain `G` (`InAdmissibleSetOf`, `InAdmissibleSet`), species-to-density flux
consistency (`Definition 3.1`), the two-dimensional Lax–Friedrichs numerical flux and Zhang–Shu
half-step positivity lemmas, the rectangular cell quadrature node set `S_{K_{ij}}`, tensor-product
quadrature exactness for `Q^k` tensor-product polynomials, and the CFL positivity-preserving theorem
(`Theorem 3.2`) for the forward-Euler discontinuous Galerkin convection cell-average update.

## Main declarations

* `Papers.arxiv_2211_05600.ReactiveEulerState.pressureOf`,
  `Papers.arxiv_2211_05600.ReactiveEulerState.pressure`,
  `Papers.arxiv_2211_05600.ReactiveEulerState.soundSpeedOf`,
  `Papers.arxiv_2211_05600.ReactiveEulerState.soundSpeed`,
  `Papers.arxiv_2211_05600.fluxXOf`, `Papers.arxiv_2211_05600.fluxYOf`,
  `Papers.arxiv_2211_05600.fluxX`, `Papers.arxiv_2211_05600.fluxY`: derived physical variables and
  convection fluxes for general composition-dependent `γ(c)` and constant `γ`.
* `Papers.arxiv_2211_05600.InAdmissibleSetOf`, `Papers.arxiv_2211_05600.InAdmissibleSet`:
  invariant domain `G = {U | 0 < ρ ∧ 0 < p ∧ ∀ i, 0 < c_i}` with mass-fraction bounds,
  positive-cone closure, and convexity (`convex_inAdmissibleSetOf`, `convex_inAdmissibleSet`).
* `Papers.arxiv_2211_05600.IsConsistentFlux`, `Papers.arxiv_2211_05600.lfFlux2DOf`,
  `Papers.arxiv_2211_05600.lfFlux2D`: species-to-density flux consistency
  (`lfFlux2DOf_isConsistent`, `lfFlux2D_isConsistent`) and Zhang–Shu Lax–Friedrichs half-step
  positivity (`lfHalfStepXOf_inAdmissibleSet`, `lfHalfStepYOf_inAdmissibleSet`).
* `Papers.arxiv_2211_05600.cellGaussNodes`, `Papers.arxiv_2211_05600.cellLobattoNodes`,
  `Papers.arxiv_2211_05600.cellQuadratureNodes`: rectangular cell quadrature test set
  `S_{K_{ij}}`.
* `Papers.arxiv_2211_05600.convectionCellAverageUpdateOf`,
  `Papers.arxiv_2211_05600.convectionCellAverageUpdateOf_inAdmissibleSet`,
  `Papers.arxiv_2211_05600.convectionCellAverageUpdate`,
  `Papers.arxiv_2211_05600.convectionCellAverageUpdate_inAdmissibleSet`: forward-Euler DG
  convection cell-average update and its positivity-preserving CFL theorem for both general
  `γ(c) > 1` and constant `γ > 1`.

## Source correspondence

* `paper.tex`:
  - `Eqs. (1.1a)`–`(1.1f)`, `Eq. (1.2)` (lines 63–87): `ReactiveEulerState`, `velX`, `velY`,
    `massFraction`, `kineticEnergy`, `internalEnergy`, `pressureOf`, `pressure`, `soundSpeedOf`,
    `soundSpeed`, `fluxXOf`, `fluxYOf`, `fluxX`, `fluxY`.
  - `Eq. (3.1)`, `Eq. (3.2)`, Definition 3.1 (lines 372–389): `IsConsistentFlux`,
    `lfFlux2DOf`, `lfFlux2D`, `lfFlux2DOf_isConsistent`, `lfFlux2D_isConsistent`.
  - `Eq. (3.4)`, admissible set `G`, `Eq. (3.5)`, `Theorem 3.2` (`Eq. (3.6)`, lines 398–440):
    `InAdmissibleSetOf`, `InAdmissibleSet`, `convex_inAdmissibleSetOf`, `cellQuadratureNodes`,
    `convectionCellAverageUpdateOf`, `convectionCellAverageUpdateOf_inAdmissibleSet`,
    `convectionCellAverageUpdate`, `convectionCellAverageUpdate_inAdmissibleSet`.

## Formalization Notes

* In `paper.tex` (`Eq. (3.2)`, line 383), the Lax–Friedrichs numerical flux is printed with
  `- \alpha (U_1 - U_2)` instead of `- \alpha (U_2 - U_1)` (i.e. `+ \alpha (U_1 - U_2)` for
  outward normal `\nu_e` pointing from `U_1 = U_h^{int}` to `U_2 = U_h^{ext}`). With
  `- \alpha (U_1 - U_2)`, the numerical viscosity has the wrong sign and
  `U_1 - (1/\alpha)(H(U_1, U_2, (1, 0)) - F(U_1))` yields `(3/2) U_1 - (1/2) U_2 - ...`, violating
  positivity whenever `\rho_2 > 3 \rho_1`. Here `lfFlux2DOf` and `lfFlux2D` use the standard
  dissipative term `- \alpha • (U₂ - U₁)`, matching
  `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux`.
* In `paper.tex` (line 78), temperature is printed as `T = \rho / p`
  instead of `T = p / (R \sum_i \rho_i / M_i)`; the ideal-gas pressure relation is unaffected.
* In `paper.tex` (lines 80–82), Section 1 allows `γ = γ(c)` for a mixture of calorically perfect
  gases (`C_{p,i}, C_{v,i}`). Both convexity of `G` (`convex_inAdmissibleSetOf`) and `Theorem 3.2`
  (`convectionCellAverageUpdateOf_inAdmissibleSet`) hold for arbitrary `γ(c) > 1` (instantiated for
  `mixtureGamma` in `MixtureEOS.lean`). Constant `γ > 1` is forced only by Section 3.4 Step 4's
  pressure-based limiter formula (since `(γ(c) - 1) ρ e_{in}` fails concavity in general; see
  `mixturePressure_nonconcave_counterexample` and `variable_gamma_breaks_step4_pressure_limiter`),
  and is used in the Section 4.4–4.5 detonation models (`Eq. (4.1)`, lines 731–763).
* In `paper.tex` (`Eq. (3.1)`, line 379), the exterior trace is written `U_n^{ext}` as a
  typographical misprint for `U_h^{ext}`.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Polynomial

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

/-- Composition-dependent ideal-gas mixture pressure `p = (γ(c) - 1) ρ e_{in}`. -/
noncomputable def ReactiveEulerState.pressureOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ)
    (q : Fin M → ℝ) (U : ReactiveEulerState M) : ℝ :=
  (γFn U.species - 1) * U.internalEnergy q

/-- Ideal-gas mixture pressure `p = (γ - 1) ρ e_{in}` (constant-`γ` specialization of
`pressureOf`). -/
noncomputable def ReactiveEulerState.pressure {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ℝ :=
  U.pressureOf (fun _ ↦ γ) q

theorem ReactiveEulerState.kineticEnergy_def {M : ℕ} (U : ReactiveEulerState M) :
    U.kineticEnergy = (U.momX ^ 2 + U.momY ^ 2) / (2 * U.rho) := by rfl

theorem ReactiveEulerState.internalEnergy_def {M : ℕ} (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.internalEnergy q = U.energy - U.kineticEnergy - ∑ i, U.species i * q i := by rfl

theorem ReactiveEulerState.pressureOf_def {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.pressureOf γFn q = (γFn U.species - 1) * U.internalEnergy q := by rfl

theorem ReactiveEulerState.pressure_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.pressure γ q = (γ - 1) * U.internalEnergy q := by rfl

/-- Frozen acoustic sound speed `c = √(γ(c) p / ρ)`. -/
noncomputable def ReactiveEulerState.soundSpeedOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ)
    (q : Fin M → ℝ) (U : ReactiveEulerState M) : ℝ :=
  Real.sqrt (γFn U.species * U.pressureOf γFn q / U.rho)

/-- Frozen acoustic sound speed `c = √(γ p / ρ)` (constant-`γ` specialization of
`soundSpeedOf`). -/
noncomputable def ReactiveEulerState.soundSpeed {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ℝ :=
  U.soundSpeedOf (fun _ ↦ γ) q

theorem ReactiveEulerState.velX_def {M : ℕ} (U : ReactiveEulerState M) :
    U.velX = U.momX / U.rho := by rfl

theorem ReactiveEulerState.velY_def {M : ℕ} (U : ReactiveEulerState M) :
    U.velY = U.momY / U.rho := by rfl

theorem ReactiveEulerState.massFraction_def {M : ℕ} (U : ReactiveEulerState M) (i : Fin M) :
    U.massFraction i = U.species i / U.rho := by rfl

theorem ReactiveEulerState.soundSpeedOf_def {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.soundSpeedOf γFn q = Real.sqrt (γFn U.species * U.pressureOf γFn q / U.rho) := by rfl

theorem ReactiveEulerState.soundSpeed_def {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    U.soundSpeed γ q = Real.sqrt (γ * U.pressure γ q / U.rho) := by rfl

theorem ReactiveEulerState.momX_mul_massFraction {M : ℕ} (U : ReactiveEulerState M)
    (i : Fin M) :
    U.momX * U.massFraction i = U.species i * U.velX := by
  rw [U.massFraction_def, U.velX_def]
  ring

theorem ReactiveEulerState.momY_mul_massFraction {M : ℕ} (U : ReactiveEulerState M)
    (i : Fin M) :
    U.momY * U.massFraction i = U.species i * U.velY := by
  rw [U.massFraction_def, U.velY_def]
  ring

/-- Physical convection flux `F(U)` in the `x`-direction with composition-dependent `γ(c)`
(guarded by `zeroState M` at the degenerate vacuum `ρ = 0`). -/
noncomputable def fluxXOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M :=
  if hρ : U.rho = 0 then 0 else
  { rho := U.momX
    momX := U.momX * U.velX + U.pressureOf γFn q
    momY := U.momX * U.velY
    energy := (U.energy + U.pressureOf γFn q) * U.velX
    species := fun i ↦ U.species i * U.velX
    sum_species := by
      rw [← Finset.sum_mul, U.sum_species, ReactiveEulerState.velX]
      exact mul_div_cancel₀ _ hρ }

/-- Physical convection flux `G(U)` in the `y`-direction with composition-dependent `γ(c)`
(guarded by `zeroState M` at the degenerate vacuum `ρ = 0`). -/
noncomputable def fluxYOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M :=
  if hρ : U.rho = 0 then 0 else
  { rho := U.momY
    momX := U.momY * U.velX
    momY := U.momY * U.velY + U.pressureOf γFn q
    energy := (U.energy + U.pressureOf γFn q) * U.velY
    species := fun i ↦ U.species i * U.velY
    sum_species := by
      rw [← Finset.sum_mul, U.sum_species, ReactiveEulerState.velY]
      exact mul_div_cancel₀ _ hρ }

/-- Physical convection flux `F(U) = (m, m u + p, m v, (E + p) u, c_1 u, …, c_M u)` in the
`x`-direction (guarded by `zeroState M` at the degenerate vacuum `ρ = 0`). -/
noncomputable def fluxX {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M :=
  fluxXOf (fun _ ↦ γ) q U

/-- Physical convection flux `G(U) = (n, n u, n v + p, (E + p) v, c_1 v, …, c_M v)` in the
`y`-direction (guarded by `zeroState M` at the degenerate vacuum `ρ = 0`). -/
noncomputable def fluxY {M : ℕ} (γ : ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : ReactiveEulerState M :=
  fluxYOf (fun _ ↦ γ) q U

@[simp] theorem fluxX_rho_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).rho = U.momX := by simp [fluxX, fluxXOf, hρ]

@[simp] theorem fluxX_momX_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).momX = U.momX * U.velX + U.pressure γ q := by
  simp [fluxX, fluxXOf, ReactiveEulerState.pressure, hρ]

@[simp] theorem fluxX_momY_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).momY = U.momX * U.velY := by simp [fluxX, fluxXOf, hρ]

@[simp] theorem fluxX_energy_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxX γ q U).energy = (U.energy + U.pressure γ q) * U.velX := by
  simp [fluxX, fluxXOf, ReactiveEulerState.pressure, hρ]

@[simp] theorem fluxX_species_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) (i : Fin M) : (fluxX γ q U).species i = U.species i * U.velX := by
  simp [fluxX, fluxXOf, hρ]

@[simp] theorem fluxY_rho_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).rho = U.momY := by simp [fluxY, fluxYOf, hρ]

@[simp] theorem fluxY_momX_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).momX = U.momY * U.velX := by simp [fluxY, fluxYOf, hρ]

@[simp] theorem fluxY_momY_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).momY = U.momY * U.velY + U.pressure γ q := by
  simp [fluxY, fluxYOf, ReactiveEulerState.pressure, hρ]

@[simp] theorem fluxY_energy_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) : (fluxY γ q U).energy = (U.energy + U.pressure γ q) * U.velY := by
  simp [fluxY, fluxYOf, ReactiveEulerState.pressure, hρ]

@[simp] theorem fluxY_species_of_ne_zero {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {U : ReactiveEulerState M}
    (hρ : U.rho ≠ 0) (i : Fin M) : (fluxY γ q U).species i = U.species i * U.velY := by
  simp [fluxY, fluxYOf, hρ]

/-- Admissible invariant domain `G = {U | ρ > 0, p(γ(c)) > 0, c_i > 0 ∀ i}` (`∑ i, z_i = 1`
holds identically from `U.sum_species`). -/
def InAdmissibleSetOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) : Prop :=
  0 < U.rho ∧ 0 < U.pressureOf γFn q ∧ ∀ i, 0 < U.species i

/-- Admissible invariant domain `G = {U | ρ > 0, p > 0, c_i > 0 ∀ i}` (constant-`γ`
specialization of `InAdmissibleSetOf`). -/
def InAdmissibleSet {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (U : ReactiveEulerState M) : Prop :=
  InAdmissibleSetOf (fun _ ↦ γ) q U

theorem InAdmissibleSetOf.rho_pos {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSetOf γFn q U) : 0 < U.rho := h.1

theorem InAdmissibleSetOf.rho_ne_zero {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSetOf γFn q U) : U.rho ≠ 0 := h.1.ne'

theorem InAdmissibleSetOf.pressure_pos {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSetOf γFn q U) : 0 < U.pressureOf γFn q := h.2.1

theorem InAdmissibleSetOf.species_pos {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSetOf γFn q U) (i : Fin M) :
    0 < U.species i := h.2.2 i

theorem InAdmissibleSetOf.internalEnergy_pos {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} (h : InAdmissibleSetOf γFn q U) (hγ : 1 < γFn U.species) :
    0 < U.internalEnergy q := by
  have hp : 0 < (γFn U.species - 1) * U.internalEnergy q := h.pressure_pos
  exact (mul_pos_iff.mp hp).resolve_right (fun hc ↦ by linarith) |>.2

/-- Unfolding equivalence for `InAdmissibleSetOf`. -/
theorem inAdmissibleSetOf_iff {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} :
    InAdmissibleSetOf γFn q U ↔ 0 < U.rho ∧ 0 < U.pressureOf γFn q ∧ ∀ i, 0 < U.species i :=
  Iff.rfl

/-- Unfolding equivalence for `InAdmissibleSet`. -/
theorem inAdmissibleSet_iff {M : ℕ} {γ : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M} :
    InAdmissibleSet γ q U ↔ 0 < U.rho ∧ 0 < U.pressure γ q ∧ ∀ i, 0 < U.species i :=
  Iff.rfl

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

/-- Positive scalar multiples preserve `InAdmissibleSetOf` when `γFn` is scale-invariant on
`U.species`. -/
theorem InAdmissibleSetOf.smul_pos_of_eq {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {t : ℝ}
    {q : Fin M → ℝ} {U : ReactiveEulerState M} (ht : 0 < t) (hU : InAdmissibleSetOf γFn q U)
    (hscale : γFn (fun i ↦ t * U.species i) = γFn U.species) :
    InAdmissibleSetOf γFn q (t • U) := by
  have hp_scale : (t • U).pressureOf γFn q = t * U.pressureOf γFn q := by
    have hsp : (t • U).species = fun i ↦ t * U.species i := rfl
    simp only [ReactiveEulerState.pressureOf, ReactiveEulerState.internalEnergy,
      ReactiveEulerState.kineticEnergy, smul_energy, smul_momX, smul_momY, smul_rho, smul_species]
    have hρ : U.rho ≠ 0 := hU.rho_ne_zero
    have ht' : t ≠ 0 := ht.ne'
    have hsum : ∑ i : Fin M, t * U.species i * q i = t * ∑ i : Fin M, U.species i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsp, hscale, hsum]
    field_simp [hρ, ht']
  refine ⟨mul_pos ht hU.rho_pos, ?_, fun i ↦ mul_pos ht (hU.species_pos i)⟩
  rw [hp_scale]
  exact mul_pos ht hU.pressure_pos

/-- Positive scalar multiples preserve `InAdmissibleSetOf` whenever `1 < γFn` at both `U` and
`t • U`. -/
theorem InAdmissibleSetOf.smul_pos {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {t : ℝ}
    {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (hγU : 1 < γFn U.species) (hγt : 1 < γFn (fun i ↦ t * U.species i))
    (ht : 0 < t) (hU : InAdmissibleSetOf γFn q U) :
    InAdmissibleSetOf γFn q (t • U) := by
  have hsp : (t • U).species = fun i ↦ t * U.species i := rfl
  have he_scale : (t • U).internalEnergy q = t * U.internalEnergy q := by
    simp only [ReactiveEulerState.internalEnergy, ReactiveEulerState.kineticEnergy,
      smul_energy, smul_momX, smul_momY, smul_rho, smul_species]
    have hρ : U.rho ≠ 0 := hU.rho_ne_zero
    have ht' : t ≠ 0 := ht.ne'
    have hsum : ∑ i : Fin M, t * U.species i * q i = t * ∑ i : Fin M, U.species i * q i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; field_simp [hρ, ht']
  refine ⟨mul_pos ht hU.rho_pos, ?_, fun i ↦ mul_pos ht (hU.species_pos i)⟩
  rw [ReactiveEulerState.pressureOf_def, hsp, he_scale]
  exact mul_pos (sub_pos.mpr hγt) (mul_pos ht (hU.internalEnergy_pos hγU))

/-- Positive scalar multiples preserve the admissible set `G`. -/
theorem InAdmissibleSet.smul_pos {M : ℕ} {γ t : ℝ} {q : Fin M → ℝ} {U : ReactiveEulerState M}
    (ht : 0 < t) (hU : InAdmissibleSet γ q U) : InAdmissibleSet γ q (t • U) :=
  hU.smul_pos_of_eq ht rfl

/-- The admissible set `G` is closed under addition for any `γ(c) > 1`. -/
theorem InAdmissibleSetOf.add {M : ℕ} {γFn : (Fin M → ℝ) → ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M}
    (h₁ : InAdmissibleSetOf γFn q U₁) (h₂ : InAdmissibleSetOf γFn q U₂) :
    InAdmissibleSetOf γFn q (U₁ + U₂) := by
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
      field_simp [hρ₁.ne', hρ₂.ne', hρ12.ne']; ring
    rw [hId]; positivity
  have he_le : U₁.internalEnergy q + U₂.internalEnergy q ≤ (U₁ + U₂).internalEnergy q := by
    simp only [ReactiveEulerState.internalEnergy, add_energy, add_species, add_mul,
      Finset.sum_add_distrib]
    linarith
  have he₁ := h₁.internalEnergy_pos (hγ _ h₁.species_pos)
  have he₂ := h₂.internalEnergy_pos (hγ _ h₂.species_pos)
  have hsp : ∀ i, 0 < (U₁ + U₂).species i := fun i ↦ add_pos (h₁.species_pos i) (h₂.species_pos i)
  refine ⟨hρ12, ?_, hsp⟩
  rw [ReactiveEulerState.pressureOf_def]
  exact mul_pos (sub_pos.mpr (hγ _ hsp)) (by linarith)

/-- The admissible set `G` is closed under addition for `1 < γ`. -/
theorem InAdmissibleSet.add {M : ℕ} {γ : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M} (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂) :
    InAdmissibleSet γ q (U₁ + U₂) :=
  InAdmissibleSetOf.add (fun _ _ ↦ hγ) h₁ h₂

/-- Nonnegative linear combinations with strictly positive total weight preserve
`InAdmissibleSetOf` whenever `1 < γFn c` on positive species. -/
theorem InAdmissibleSetOf.convex_comb {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {a b : ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) {q : Fin M → ℝ} {U₁ U₂ : ReactiveEulerState M}
    (h₁ : InAdmissibleSetOf γFn q U₁) (h₂ : InAdmissibleSetOf γFn q U₂) :
    InAdmissibleSetOf γFn q (a • U₁ + b • U₂) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb' : 0 < b := by linarith
    simpa using h₂.smul_pos (hγ _ h₂.species_pos)
      (hγ _ fun i ↦ mul_pos hb' (h₂.species_pos i)) hb'
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using h₁.smul_pos (hγ _ h₁.species_pos)
        (hγ _ fun i ↦ mul_pos ha' (h₁.species_pos i)) ha'
    · exact (h₁.smul_pos (hγ _ h₁.species_pos) (hγ _ fun i ↦ mul_pos ha' (h₁.species_pos i))
        ha').add hγ (h₂.smul_pos (hγ _ h₂.species_pos)
          (hγ _ fun i ↦ mul_pos hb' (h₂.species_pos i)) hb')

/-- Nonnegative linear combinations with strictly positive total weight preserve `G` (`1 < γ`). -/
theorem InAdmissibleSet.convex_comb {M : ℕ} {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) {q : Fin M → ℝ} {U₁ U₂ : ReactiveEulerState M}
    (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂) :
    InAdmissibleSet γ q (a • U₁ + b • U₂) :=
  InAdmissibleSetOf.convex_comb (fun _ _ ↦ hγ) ha hb hab h₁ h₂

/-- The admissible set `G` is convex in `ReactiveEulerState M` for any `γ(c) > 1`. -/
theorem convex_inAdmissibleSetOf {M : ℕ} {γFn : (Fin M → ℝ) → ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c) (q : Fin M → ℝ) :
    Convex ℝ {U : ReactiveEulerState M | InAdmissibleSetOf γFn q U} := by
  intro U₁ h₁ U₂ h₂ a b ha hb hab
  exact h₁.convex_comb hγ ha hb (by linarith) h₂

/-- The admissible set `G` is convex in `ReactiveEulerState M` for `1 < γ`. -/
theorem convex_inAdmissibleSet {M : ℕ} {γ : ℝ} (hγ : 1 < γ) (q : Fin M → ℝ) :
    Convex ℝ {U : ReactiveEulerState M | InAdmissibleSet γ q U} :=
  convex_inAdmissibleSetOf (fun _ _ ↦ hγ) q

/-- Finite conical combinations with nonnegative weights and at least one strictly positive
weight preserve `InAdmissibleSetOf` whenever `1 < γFn c` on positive species. -/
theorem InAdmissibleSetOf.sum_smul {ι : Type*} (s : Finset ι) {M : ℕ} {γFn : (Fin M → ℝ) → ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c)
    {q : Fin M → ℝ} {w : ι → ℝ} {U : ι → ReactiveEulerState M}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hpos : ∃ k ∈ s, 0 < w k)
    (hU : ∀ k ∈ s, 0 < w k → InAdmissibleSetOf γFn q (U k)) :
    InAdmissibleSetOf γFn q (∑ k ∈ s, w k • U k) := by
  induction s using Finset.cons_induction with
  | empty => obtain ⟨_, hk, _⟩ := hpos; simp at hk
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have hwa : 0 ≤ w a := hw a (Finset.mem_cons_self a s)
    have hws : ∀ k ∈ s, 0 ≤ w k := fun k hk ↦ hw k (Finset.mem_cons_of_mem hk)
    have hUs : ∀ k ∈ s, 0 < w k → InAdmissibleSetOf γFn q (U k) :=
      fun k hk ↦ hU k (Finset.mem_cons_of_mem hk)
    rcases eq_or_lt_of_le hwa with hwa0 | hwa_pos
    · rw [← hwa0, zero_smul, zero_add]
      obtain ⟨k, hk, hwk⟩ := hpos
      rcases Finset.mem_cons.mp hk with rfl | hks
      · linarith
      · exact ih hws ⟨k, hks, hwk⟩ hUs
    · have hUa := hU a (Finset.mem_cons_self a s) hwa_pos
      have ha_adm : InAdmissibleSetOf γFn q (w a • U a) :=
        hUa.smul_pos (hγ _ hUa.species_pos) (hγ _ fun i ↦ mul_pos hwa_pos (hUa.species_pos i))
          hwa_pos
      by_cases hex : ∃ k ∈ s, 0 < w k
      · exact ha_adm.add hγ (ih hws hex hUs)
      · push Not at hex
        have hsum0 : ∑ k ∈ s, w k • U k = 0 := Finset.sum_eq_zero fun k hk ↦ by
          have hwk0 : w k = 0 := le_antisymm (hex k hk) (hws k hk)
          rw [hwk0, zero_smul]
        rwa [hsum0, add_zero]

/-- Finite conical combinations with nonnegative weights and at least one strictly positive
weight preserve the admissible set `G` when `1 < γ`. -/
theorem InAdmissibleSet.sum_smul {ι : Type*} (s : Finset ι) {M : ℕ} {γ : ℝ} (hγ : 1 < γ)
    {q : Fin M → ℝ} {w : ι → ℝ} {U : ι → ReactiveEulerState M}
    (hw : ∀ k ∈ s, 0 ≤ w k) (hpos : ∃ k ∈ s, 0 < w k)
    (hU : ∀ k ∈ s, 0 < w k → InAdmissibleSet γ q (U k)) :
    InAdmissibleSet γ q (∑ k ∈ s, w k • U k) :=
  InAdmissibleSetOf.sum_smul s (fun _ _ ↦ hγ) hw hpos hU

/-! ### Numerical Flux Consistency and 2D Lax–Friedrichs Positivity -/

/-- Numerical flux consistency: whenever `z_i = 1` (`c_i = ρ`) in both adjacent states `U₁, U₂`
with `ρ ≠ 0`, the `i`-th species numerical flux equals the mass numerical flux `h_i = h_ρ`. -/
def IsConsistentFlux {M : ℕ}
    (H : ReactiveEulerState M → ReactiveEulerState M → ℝ → ℝ → ReactiveEulerState M) : Prop :=
  ∀ U₁ U₂ νx νy, U₁.rho ≠ 0 → U₂.rho ≠ 0 → ∀ i : Fin M,
    U₁.species i = U₁.rho → U₂.species i = U₂.rho →
    (H U₁ U₂ νx νy).species i = (H U₁ U₂ νx νy).rho

/-- Two-dimensional global Lax–Friedrichs numerical flux for composition-dependent `γ(c)`. -/
noncomputable def lfFlux2DOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) : ReactiveEulerState M :=
  (1 / 2 : ℝ) •
    (νx • (fluxXOf γFn q U₁ + fluxXOf γFn q U₂) +
      νy • (fluxYOf γFn q U₁ + fluxYOf γFn q U₂) - α • (U₂ - U₁))

/-- Two-dimensional global Lax–Friedrichs numerical flux
`H(U₁, U₂, ν) = (1/2) • (ν_x • (F(U₁) + F(U₂)) + ν_y • (G(U₁) + G(U₂)) - α • (U₂ - U₁))`. -/
noncomputable def lfFlux2D {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) : ReactiveEulerState M :=
  lfFlux2DOf (fun _ ↦ γ) q α U₁ U₂ νx νy

/-- `lfFlux2DOf` coincides with `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` applied to
the normal physical flux `U ↦ νx • F(U) + νy • G(U)`. -/
theorem lfFlux2DOf_eq_laxFriedrichsFlux {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (α : ℝ) (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) :
    lfFlux2DOf γFn q α U₁ U₂ νx νy =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun U ↦ νx • fluxXOf γFn q U + νy • fluxYOf γFn q U) α U₁ U₂ := by
  rw [lfFlux2DOf, NumericalAnalysis.FiniteVolume.laxFriedrichsFlux_def]
  congr 1; module

/-- `lfFlux2D` coincides with `NumericalAnalysis.FiniteVolume.laxFriedrichsFlux` applied to the
normal physical flux `U ↦ νx • F(U) + νy • G(U)`. -/
theorem lfFlux2D_eq_laxFriedrichsFlux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) (νx νy : ℝ) :
    lfFlux2D γ q α U₁ U₂ νx νy =
      NumericalAnalysis.FiniteVolume.laxFriedrichsFlux
        (fun U ↦ νx • fluxX γ q U + νy • fluxY γ q U) α U₁ U₂ :=
  lfFlux2DOf_eq_laxFriedrichsFlux (fun _ ↦ γ) q α U₁ U₂ νx νy

/-- The two-dimensional Lax–Friedrichs numerical flux is consistent for any `γFn`. -/
theorem lfFlux2DOf_isConsistent {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ) (α : ℝ) :
    IsConsistentFlux (lfFlux2DOf γFn q α) := by
  intro U₁ U₂ νx νy hρ₁ hρ₂ i hi₁ hi₂
  have hFx₁ : (fluxXOf γFn q U₁).species i = (fluxXOf γFn q U₁).rho := by
    simp only [fluxXOf, hρ₁, ↓reduceDIte, ReactiveEulerState.velX, hi₁]
    exact mul_div_cancel₀ _ hρ₁
  have hFx₂ : (fluxXOf γFn q U₂).species i = (fluxXOf γFn q U₂).rho := by
    simp only [fluxXOf, hρ₂, ↓reduceDIte, ReactiveEulerState.velX, hi₂]
    exact mul_div_cancel₀ _ hρ₂
  have hFy₁ : (fluxYOf γFn q U₁).species i = (fluxYOf γFn q U₁).rho := by
    simp only [fluxYOf, hρ₁, ↓reduceDIte, ReactiveEulerState.velY, hi₁]
    exact mul_div_cancel₀ _ hρ₁
  have hFy₂ : (fluxYOf γFn q U₂).species i = (fluxYOf γFn q U₂).rho := by
    simp only [fluxYOf, hρ₂, ↓reduceDIte, ReactiveEulerState.velY, hi₂]
    exact mul_div_cancel₀ _ hρ₂
  simp only [lfFlux2DOf, smul_species, sub_species, add_species, smul_rho, sub_rho, add_rho,
    hFx₁, hFx₂, hFy₁, hFy₂, hi₁, hi₂]

/-- The two-dimensional Lax–Friedrichs numerical flux is consistent. -/
theorem lfFlux2D_isConsistent {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ) :
    IsConsistentFlux (lfFlux2D γ q α) :=
  lfFlux2DOf_isConsistent (fun _ ↦ γ) q α

/-- Zhang–Shu Lax–Friedrichs half-step state in `x` for composition-dependent `γ(c)`. -/
noncomputable def lfHalfStepXOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M :=
  (1 / 2 : ℝ) • (U₁ + U₂) - (1 / (2 * α)) • (fluxXOf γFn q U₂ - fluxXOf γFn q U₁)

/-- Zhang–Shu Lax–Friedrichs half-step state in `y` for composition-dependent `γ(c)`. -/
noncomputable def lfHalfStepYOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M :=
  (1 / 2 : ℝ) • (U₁ + U₂) - (1 / (2 * α)) • (fluxYOf γFn q U₂ - fluxYOf γFn q U₁)

/-- Zhang–Shu Lax–Friedrichs half-step state `(1/2) • (U₁ + U₂) - (1/(2α)) • (F(U₂) - F(U₁))`
in the `x`-direction. -/
noncomputable def lfHalfStepX {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M :=
  lfHalfStepXOf (fun _ ↦ γ) q α U₁ U₂

/-- Zhang–Shu Lax–Friedrichs half-step state `(1/2) • (U₁ + U₂) - (1/(2α)) • (G(U₂) - G(U₁))`
in the `y`-direction. -/
noncomputable def lfHalfStepY {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (U₁ U₂ : ReactiveEulerState M) : ReactiveEulerState M :=
  lfHalfStepYOf (fun _ ↦ γ) q α U₁ U₂

/-- Relation between `lfHalfStepX` and the `x`-normal Lax–Friedrichs flux (`α ≠ 0`). -/
theorem lfHalfStepX_eq_sub_flux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U₁ U₂ : ReactiveEulerState M) :
    U₁ - (1 / α) • (lfFlux2D γ q α U₁ U₂ 1 0 - fluxX γ q U₁) = lfHalfStepX γ q α U₁ U₂ := by
  ext <;> simp [lfHalfStepX, lfHalfStepXOf, lfFlux2D, lfFlux2DOf, fluxX] <;>
    field_simp [hα] <;> ring

/-- Relation between `lfHalfStepY` and the `y`-normal Lax–Friedrichs flux (`α ≠ 0`). -/
theorem lfHalfStepY_eq_sub_flux {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U₁ U₂ : ReactiveEulerState M) :
    U₁ - (1 / α) • (lfFlux2D γ q α U₁ U₂ 0 1 - fluxY γ q U₁) = lfHalfStepY γ q α U₁ U₂ := by
  ext <;> simp [lfHalfStepY, lfHalfStepYOf, lfFlux2D, lfFlux2DOf, fluxY] <;>
    field_simp [hα] <;> ring

/-- Two-edge Lax–Friedrichs telescoping identity in the `x`-direction (`α ≠ 0`). -/
theorem lfFlux2D_pairX_identity {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U_L U_R U_extL U_extR : ReactiveEulerState M) :
    (1 / 2 : ℝ) • (U_R + U_L) -
      (1 / (2 * α)) • (lfFlux2D γ q α U_R U_extR 1 0 + lfFlux2D γ q α U_L U_extL (-1) 0) =
      (1 / 2 : ℝ) • lfHalfStepX γ q α U_L U_extR +
      (1 / 2 : ℝ) • lfHalfStepX γ q α U_extL U_R := by
  ext <;> simp [lfHalfStepX, lfHalfStepXOf, lfFlux2D, lfFlux2DOf] <;> field_simp [hα] <;> ring

/-- Two-edge Lax–Friedrichs telescoping identity in the `y`-direction (`α ≠ 0`). -/
theorem lfFlux2D_pairY_identity {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) {α : ℝ} (hα : α ≠ 0)
    (U_B U_T U_extB U_extT : ReactiveEulerState M) :
    (1 / 2 : ℝ) • (U_T + U_B) -
      (1 / (2 * α)) • (lfFlux2D γ q α U_T U_extT 0 1 + lfFlux2D γ q α U_B U_extB 0 (-1)) =
      (1 / 2 : ℝ) • lfHalfStepY γ q α U_B U_extT +
      (1 / 2 : ℝ) • lfHalfStepY γ q α U_extB U_T := by
  ext <;> simp [lfHalfStepY, lfHalfStepYOf, lfFlux2D, lfFlux2DOf] <;> field_simp [hα] <;> ring

private def shiftMomXState {M : ℕ} (U : ReactiveEulerState M) (δm δE : ℝ) :
    ReactiveEulerState M where
  rho := U.rho
  momX := U.momX + δm
  momY := U.momY
  energy := U.energy + δE
  species := U.species
  sum_species := U.sum_species

private theorem shiftMomXState_inAdmissibleSetOf {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {s : ℝ}
    (hs : s ≠ 0) {q : Fin M → ℝ} {U : ReactiveEulerState M} (hU : InAdmissibleSetOf γFn q U)
    (hγ : 1 < γFn U.species)
    (hwave : γFn U.species * U.pressureOf γFn q ≤ U.rho * s ^ 2) :
    InAdmissibleSetOf γFn q
      (shiftMomXState U (U.pressureOf γFn q / s) (U.pressureOf γFn q * U.velX / s)) := by
  have hρ : U.rho ≠ 0 := hU.rho_ne_zero
  have hp : 0 < U.pressureOf γFn q := hU.pressure_pos
  have hγ_pos : 0 < γFn U.species := by linarith
  have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
  have hp_new : (shiftMomXState U (U.pressureOf γFn q / s)
      (U.pressureOf γFn q * U.velX / s)).pressureOf γFn q =
      U.pressureOf γFn q - (γFn U.species - 1) * (U.pressureOf γFn q) ^ 2 /
        (2 * U.rho * s ^ 2) := by
    simp only [ReactiveEulerState.pressureOf, ReactiveEulerState.internalEnergy,
      ReactiveEulerState.kineticEnergy, ReactiveEulerState.velX, shiftMomXState]
    field_simp [hρ, hs]; ring
  refine ⟨hU.rho_pos, ?_, hU.species_pos⟩
  rw [hp_new]
  have hbound : (γFn U.species - 1) * (U.pressureOf γFn q) ^ 2 / (2 * U.rho * s ^ 2) ≤
      (γFn U.species - 1) * (U.pressureOf γFn q) ^ 2 /
        (2 * γFn U.species * U.pressureOf γFn q) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have hsimp : (γFn U.species - 1) * (U.pressureOf γFn q) ^ 2 /
      (2 * γFn U.species * U.pressureOf γFn q) =
      U.pressureOf γFn q * (γFn U.species - 1) / (2 * γFn U.species) := by
    field_simp [hp.ne', hγ_pos.ne']
  have hrem : 0 < U.pressureOf γFn q -
      U.pressureOf γFn q * (γFn U.species - 1) / (2 * γFn U.species) := by
    rw [sub_pos, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **Zhang–Shu Lax–Friedrichs half-step positivity in `x`** for composition-dependent
`γ(c) > 1`. -/
theorem lfHalfStepXOf_inAdmissibleSet {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {α : ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M}
    (h₁ : InAdmissibleSetOf γFn q U₁) (h₂ : InAdmissibleSetOf γFn q U₂)
    (hwave₁ : |U₁.velX| + U₁.soundSpeedOf γFn q ≤ α)
    (hwave₂ : |U₂.velX| + U₂.soundSpeedOf γFn q ≤ α) :
    InAdmissibleSetOf γFn q (lfHalfStepXOf γFn q α U₁ U₂) := by
  have hγ₁ : 1 < γFn U₁.species := hγ _ h₁.species_pos
  have hγ₂ : 1 < γFn U₂.species := hγ _ h₂.species_pos
  have hc₁ : 0 < U₁.soundSpeedOf γFn q :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) h₁.pressure_pos) h₁.rho_pos)
  have hc₂ : 0 < U₂.soundSpeedOf γFn q :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) h₂.pressure_pos) h₂.rho_pos)
  have hα : 0 < α := by linarith [abs_nonneg U₁.velX]
  have hs₁ : 0 < α + U₁.velX := by linarith [neg_abs_le U₁.velX]
  have hs₂ : 0 < α - U₂.velX := by linarith [le_abs_self U₂.velX]
  have hw₁ : γFn U₁.species * U₁.pressureOf γFn q ≤ U₁.rho * (α + U₁.velX) ^ 2 := by
    have hc1_le : U₁.soundSpeedOf γFn q ≤ α + U₁.velX := by linarith [neg_abs_le U₁.velX]
    have hsq := Real.sq_sqrt
      (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ γFn U₁.species) h₁.pressure_pos.le)
        h₁.rho_pos.le)
    rw [ReactiveEulerState.soundSpeedOf] at hc1_le hc₁
    have hdiv : γFn U₁.species * U₁.pressureOf γFn q / U₁.rho ≤ (α + U₁.velX) ^ 2 := by
      nlinarith [hsq, hc1_le, hc₁.le, hs₁.le]
    linarith [(div_le_iff₀ h₁.rho_pos).mp hdiv]
  have hw₂ : γFn U₂.species * U₂.pressureOf γFn q ≤ U₂.rho * (U₂.velX - α) ^ 2 := by
    have hc2_le : U₂.soundSpeedOf γFn q ≤ α - U₂.velX := by linarith [le_abs_self U₂.velX]
    have hsq := Real.sq_sqrt
      (div_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ γFn U₂.species) h₂.pressure_pos.le)
        h₂.rho_pos.le)
    rw [ReactiveEulerState.soundSpeedOf] at hc2_le hc₂
    have hdiv : γFn U₂.species * U₂.pressureOf γFn q / U₂.rho ≤ (α - U₂.velX) ^ 2 := by
      nlinarith [hsq, hc2_le, hc₂.le, hs₂.le]
    nlinarith [(div_le_iff₀ h₂.rho_pos).mp hdiv]
  let U₁_plus := shiftMomXState U₁ (U₁.pressureOf γFn q / (α + U₁.velX))
    (U₁.pressureOf γFn q * U₁.velX / (α + U₁.velX))
  let U₂_minus := shiftMomXState U₂ (U₂.pressureOf γFn q / (U₂.velX - α))
    (U₂.pressureOf γFn q * U₂.velX / (U₂.velX - α))
  have h1_adm : InAdmissibleSetOf γFn q U₁_plus :=
    shiftMomXState_inAdmissibleSetOf hs₁.ne' h₁ hγ₁ hw₁
  have h2_adm : InAdmissibleSetOf γFn q U₂_minus :=
    shiftMomXState_inAdmissibleSetOf (sub_ne_zero.mpr (by linarith)) h₂ hγ₂ hw₂
  have hdecomp : lfHalfStepXOf γFn q α U₁ U₂ =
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
    ext <;> simp [lfHalfStepXOf, fluxXOf, U₁_plus, U₂_minus, shiftMomXState, hρ₁, hρ₂,
      ReactiveEulerState.velX, ReactiveEulerState.velY] <;>
      field_simp [hα.ne', hs₁.ne', hρ₁, hρ₂, hden₁, hden₁', hden₂] <;> ring
  rw [hdecomp]
  have hw1_pos : 0 < (1 + U₁.velX / α) / 2 := by
    rw [div_pos_iff]; left; refine ⟨?_, two_pos⟩
    have : (α + U₁.velX) / α = 1 + U₁.velX / α := by field_simp [hα.ne']
    linarith [div_pos hs₁ hα]
  have hw2_pos : 0 < (1 - U₂.velX / α) / 2 := by
    rw [div_pos_iff]; left; refine ⟨?_, two_pos⟩
    have : (α - U₂.velX) / α = 1 - U₂.velX / α := by field_simp [hα.ne']
    linarith [div_pos hs₂ hα]
  exact (h1_adm.smul_pos (hγ _ h1_adm.species_pos)
    (hγ _ fun i ↦ mul_pos hw1_pos (h1_adm.species_pos i)) hw1_pos).add hγ
    (h2_adm.smul_pos (hγ _ h2_adm.species_pos)
      (hγ _ fun i ↦ mul_pos hw2_pos (h2_adm.species_pos i)) hw2_pos)

/-- **Zhang–Shu Lax–Friedrichs half-step positivity in `x`**: if `1 < γ`, `U₁, U₂ ∈ G`, and
`|u_k| + c_k ≤ α` for `k = 1, 2`, then `lfHalfStepX γ q α U₁ U₂ ∈ G`. -/
theorem lfHalfStepX_inAdmissibleSet {M : ℕ} {γ α : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M} (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂)
    (hwave₁ : |U₁.velX| + U₁.soundSpeed γ q ≤ α)
    (hwave₂ : |U₂.velX| + U₂.soundSpeed γ q ≤ α) :
    InAdmissibleSet γ q (lfHalfStepX γ q α U₁ U₂) :=
  lfHalfStepXOf_inAdmissibleSet (fun _ _ ↦ hγ) h₁ h₂ hwave₁ hwave₂

private def swapXYState {M : ℕ} (U : ReactiveEulerState M) : ReactiveEulerState M where
  rho := U.rho
  momX := U.momY
  momY := U.momX
  energy := U.energy
  species := U.species
  sum_species := U.sum_species

private theorem swapXYState_inAdmissibleSetOf {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {q : Fin M → ℝ}
    {U : ReactiveEulerState M} :
    InAdmissibleSetOf γFn q (swapXYState U) ↔ InAdmissibleSetOf γFn q U := by
  simp [InAdmissibleSetOf, ReactiveEulerState.pressureOf, ReactiveEulerState.internalEnergy,
    ReactiveEulerState.kineticEnergy, swapXYState, add_comm]

private theorem swapXYState_soundSpeedOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (U : ReactiveEulerState M) :
    (swapXYState U).soundSpeedOf γFn q = U.soundSpeedOf γFn q := by
  simp [ReactiveEulerState.soundSpeedOf, ReactiveEulerState.pressureOf,
    ReactiveEulerState.internalEnergy, ReactiveEulerState.kineticEnergy, swapXYState, add_comm]

private theorem swapXYState_lfHalfStepYOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (α : ℝ) (U₁ U₂ : ReactiveEulerState M) :
    swapXYState (lfHalfStepYOf γFn q α U₁ U₂) =
      lfHalfStepXOf γFn q α (swapXYState U₁) (swapXYState U₂) := by
  ext <;>
    simp [lfHalfStepXOf, lfHalfStepYOf, fluxXOf, fluxYOf, swapXYState, ReactiveEulerState.velX,
      ReactiveEulerState.velY, ReactiveEulerState.pressureOf, ReactiveEulerState.internalEnergy,
      ReactiveEulerState.kineticEnergy, add_comm] <;>
    split_ifs <;> simp

/-- **Zhang–Shu Lax–Friedrichs half-step positivity in `y`** for composition-dependent
`γ(c) > 1`. -/
theorem lfHalfStepYOf_inAdmissibleSet {M : ℕ} {γFn : (Fin M → ℝ) → ℝ} {α : ℝ}
    (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M}
    (h₁ : InAdmissibleSetOf γFn q U₁) (h₂ : InAdmissibleSetOf γFn q U₂)
    (hwave₁ : |U₁.velY| + U₁.soundSpeedOf γFn q ≤ α)
    (hwave₂ : |U₂.velY| + U₂.soundSpeedOf γFn q ≤ α) :
    InAdmissibleSetOf γFn q (lfHalfStepYOf γFn q α U₁ U₂) := by
  rw [← swapXYState_inAdmissibleSetOf, swapXYState_lfHalfStepYOf]
  have hw1 : |(swapXYState U₁).velX| + (swapXYState U₁).soundSpeedOf γFn q ≤ α := by
    rw [swapXYState_soundSpeedOf]; exact hwave₁
  have hw2 : |(swapXYState U₂).velX| + (swapXYState U₂).soundSpeedOf γFn q ≤ α := by
    rw [swapXYState_soundSpeedOf]; exact hwave₂
  exact lfHalfStepXOf_inAdmissibleSet hγ
    (swapXYState_inAdmissibleSetOf.mpr h₁) (swapXYState_inAdmissibleSetOf.mpr h₂) hw1 hw2

/-- **Zhang–Shu Lax–Friedrichs half-step positivity in `y`**: if `1 < γ`, `U₁, U₂ ∈ G`, and
`|v_k| + c_k ≤ α` for `k = 1, 2`, then `lfHalfStepY γ q α U₁ U₂ ∈ G`. -/
theorem lfHalfStepY_inAdmissibleSet {M : ℕ} {γ α : ℝ} (hγ : 1 < γ) {q : Fin M → ℝ}
    {U₁ U₂ : ReactiveEulerState M} (h₁ : InAdmissibleSet γ q U₁) (h₂ : InAdmissibleSet γ q U₂)
    (hwave₁ : |U₁.velY| + U₁.soundSpeed γ q ≤ α)
    (hwave₂ : |U₂.velY| + U₂.soundSpeed γ q ≤ α) :
    InAdmissibleSet γ q (lfHalfStepY γ q α U₁ U₂) :=
  lfHalfStepYOf_inAdmissibleSet (fun _ _ ↦ hγ) h₁ h₂ hwave₁ hwave₂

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

theorem affineNode_def (a b t : ℝ) : affineNode a b t = a + (b - a) * t := by unfold affineNode; rfl

theorem cellGaussNodes_def (a b : ℝ) (M : ℕ) :
    cellGaussNodes a b M = fun β ↦ affineNode a b (Quadrature.gaussLegendreUnitNodes M β) := by
  unfold cellGaussNodes; rfl

theorem cellGaussNodes_apply (a b : ℝ) (M : ℕ) (β : Fin (M + 1)) :
    cellGaussNodes a b M β = affineNode a b (Quadrature.gaussLegendreUnitNodes M β) := by
  unfold cellGaussNodes; rfl

theorem cellLobattoNodes_def (a b : ℝ) (M : ℕ) :
    cellLobattoNodes a b M = fun r ↦ affineNode a b (Quadrature.gaussLobattoUnitNodes M r) := by
  unfold cellLobattoNodes; rfl

theorem cellLobattoNodes_apply (a b : ℝ) (M : ℕ) (r : Fin (M + 1)) :
    cellLobattoNodes a b M r = affineNode a b (Quadrature.gaussLobattoUnitNodes M r) := by
  unfold cellLobattoNodes; rfl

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
for composition-dependent `γ(c)`, using `(M_gauss + 1)`-point Gauss–Legendre edge quadrature
and the 2D Lax–Friedrichs flux. -/
noncomputable def convectionCellAverageUpdateOf {M : ℕ} (γFn : (Fin M → ℝ) → ℝ) (q : Fin M → ℝ)
    (α Δt xL xR yB yT : ℝ) (M_gauss : ℕ) (U_K : ℝ × ℝ → ReactiveEulerState M)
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
        (lfFlux2DOf γFn q α (U_K (xR, py β)) (U_extR β) 1 0 +
         lfFlux2DOf γFn q α (U_K (xL, py β)) (U_extL β) (-1) 0)
    - lam2 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2DOf γFn q α (U_K (px β, yT)) (U_extT β) 0 1 +
         lfFlux2DOf γFn q α (U_K (px β, yB)) (U_extB β) 0 (-1))

/-- Forward-Euler discontinuous Galerkin convection cell-average update on `[xL, xR] × [yB, yT]`
using `(M_gauss + 1)`-point Gauss–Legendre edge quadrature and the 2D Lax–Friedrichs flux. -/
noncomputable def convectionCellAverageUpdate {M : ℕ} (γ : ℝ) (q : Fin M → ℝ) (α : ℝ)
    (Δt xL xR yB yT : ℝ) (M_gauss : ℕ)
    (U_K : ℝ × ℝ → ReactiveEulerState M)
    (U_bar : ReactiveEulerState M)
    (U_extL U_extR U_extB U_extT : Fin (M_gauss + 1) → ReactiveEulerState M) :
    ReactiveEulerState M :=
  convectionCellAverageUpdateOf (fun _ ↦ γ) q α Δt xL xR yB yT M_gauss U_K U_bar
    U_extL U_extR U_extB U_extT

/-- **Positivity-preserving CFL theorem for the DG convection discretization (general `γ(c)`)**:
on a rectangular cell `[xL, xR] × [yB, yT]` with `1 < γ(c)` on positive compositions and
`1 ≤ M_lob`, if the cell average `U_bar` agrees with both Gauss–Lobatto × Gauss and
Gauss × Gauss–Lobatto quadrature rules, all cell states in `S_{K_{ij}}` and exterior edge trace
states belong to `G`, `α` bounds `|u| + c` and `|v| + c` at those points, and
`α * (Δt / Δx + Δt / Δy) ≤ ω̂₀`, then `convectionCellAverageUpdateOf ... ∈ G`. -/
theorem convectionCellAverageUpdateOf_inAdmissibleSet {M : ℕ} {γFn : (Fin M → ℝ) → ℝ}
    {α Δt xL xR yB yT : ℝ} (hγ : ∀ c : Fin M → ℝ, (∀ i, 0 < c i) → 1 < γFn c)
    {M_gauss M_lob : ℕ} (hM_lob : 1 ≤ M_lob)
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
    (hU_S : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob, InAdmissibleSetOf γFn q (U_K p))
    (hU_extL : ∀ β, InAdmissibleSetOf γFn q (U_extL β))
    (hU_extR : ∀ β, InAdmissibleSetOf γFn q (U_extR β))
    (hU_extB : ∀ β, InAdmissibleSetOf γFn q (U_extB β))
    (hU_extT : ∀ β, InAdmissibleSetOf γFn q (U_extT β))
    (hwave_K : ∀ p ∈ cellQuadratureNodes xL xR yB yT M_gauss M_lob,
      |ReactiveEulerState.velX (U_K p)| + ReactiveEulerState.soundSpeedOf γFn q (U_K p) ≤ α ∧
      |ReactiveEulerState.velY (U_K p)| + ReactiveEulerState.soundSpeedOf γFn q (U_K p) ≤ α)
    (hwave_extL : ∀ β, |ReactiveEulerState.velX (U_extL β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extL β) ≤ α)
    (hwave_extR : ∀ β, |ReactiveEulerState.velX (U_extR β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extR β) ≤ α)
    (hwave_extB : ∀ β, |ReactiveEulerState.velY (U_extB β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extB β) ≤ α)
    (hwave_extT : ∀ β, |ReactiveEulerState.velY (U_extT β)| +
      ReactiveEulerState.soundSpeedOf γFn q (U_extT β) ≤ α)
    (hcfl : α * (Δt / (xR - xL) + Δt / (yT - yB)) ≤
      (Quadrature.gaussLobattoUnitRule M_lob).weights 0) :
    InAdmissibleSetOf γFn q
      (convectionCellAverageUpdateOf γFn q α Δt xL xR yB yT M_gauss U_K U_bar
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
  have hc0 : 0 < (U_K (xL, py 0)).soundSpeedOf γFn q := by
    have h0 := hU_S (xL, py 0) (leftEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob 0)
    have hγ0 := hγ _ h0.species_pos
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
  let xEdgeTerm : Fin (M_gauss + 1) → ReactiveEulerState M := fun β ↦
    (lam1 * α) • lfHalfStepXOf γFn q α (U_K (xL, py β)) (U_extR β) +
    (lam1 * α) • lfHalfStepXOf γFn q α (U_extL β) (U_K (xR, py β)) +
    (lam1 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (xR, py β) +
    (lam1 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (xL, py β)
  have hxEdge_eq : ∀ β : Fin (M_gauss + 1),
      (lam1 / (lam1 + lam2)) •
        (w_lob 0 • U_K (xL, py β) + w_lob (Fin.last M_lob) • U_K (xR, py β)) -
      lam1 • (lfFlux2DOf γFn q α (U_K (xR, py β)) (U_extR β) 1 0 +
              lfFlux2DOf γFn q α (U_K (xL, py β)) (U_extL β) (-1) 0) = xEdgeTerm β := by
    intro β
    ext <;> simp [xEdgeTerm, lfHalfStepXOf, lfFlux2DOf, hwlob_last] <;>
      field_simp [hα.ne', hlam12.ne'] <;> ring
  let yEdgeTerm : Fin (M_gauss + 1) → ReactiveEulerState M := fun β ↦
    (lam2 * α) • lfHalfStepYOf γFn q α (U_K (px β, yB)) (U_extT β) +
    (lam2 * α) • lfHalfStepYOf γFn q α (U_extB β) (U_K (px β, yT)) +
    (lam2 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (px β, yT) +
    (lam2 * (w_lob 0 / (lam1 + lam2) - α)) • U_K (px β, yB)
  have hyEdge_eq : ∀ β : Fin (M_gauss + 1),
      (lam2 / (lam1 + lam2)) •
        (w_lob 0 • U_K (px β, yB) + w_lob (Fin.last M_lob) • U_K (px β, yT)) -
      lam2 • (lfFlux2DOf γFn q α (U_K (px β, yT)) (U_extT β) 0 1 +
              lfFlux2DOf γFn q α (U_K (px β, yB)) (U_extB β) 0 (-1)) = yEdgeTerm β := by
    intro β
    ext <;> simp [yEdgeTerm, lfHalfStepYOf, lfFlux2DOf, hwlob_last] <;>
      field_simp [hα.ne', hlam12.ne'] <;> ring
  have hUbar_split : U_bar = (lam1 / (lam1 + lam2)) • U_bar + (lam2 / (lam1 + lam2)) • U_bar := by
    rw [← add_smul, ← add_div, div_self hlam12.ne', one_smul]
  have hx_part : (lam1 / (lam1 + lam2)) • U_bar -
      lam1 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2DOf γFn q α (U_K (xR, py β)) (U_extR β) 1 0 +
         lfFlux2DOf γFn q α (U_K (xL, py β)) (U_extL β) (-1) 0) =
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
      rw [← hxEdge_eq β]; simp only [w, w_lob, py]; module
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [w, w_lob, px_lob, py, smul_smul]
  have hy_part : (lam2 / (lam1 + lam2)) • U_bar -
      lam2 • ∑ β : Fin (M_gauss + 1), w β •
        (lfFlux2DOf γFn q α (U_K (px β, yT)) (U_extT β) 0 1 +
         lfFlux2DOf γFn q α (U_K (px β, yB)) (U_extB β) 0 (-1)) =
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
      rw [← hyEdge_eq β]; simp only [w, w_lob, px]; module
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      simp only [w, w_lob, px, py_lob, smul_smul]; rw [mul_comm (w β)]
  have hxEdge_adm : ∀ β, InAdmissibleSetOf γFn q (xEdgeTerm β) := by
    intro β
    have hL_mem := leftEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β
    have hR_mem := rightEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss hM_lob β
    have hL_adm := hU_S _ hL_mem
    have hR_adm := hU_S _ hR_mem
    have hhalf1 := lfHalfStepXOf_inAdmissibleSet hγ hL_adm (hU_extR β)
      (hwave_K _ hL_mem).1 (hwave_extR β)
    have hhalf2 := lfHalfStepXOf_inAdmissibleSet hγ (hU_extL β) hR_adm
      (hwave_extL β) (hwave_K _ hR_mem).1
    have ht1 : 0 < lam1 * α := mul_pos hlam1 hα
    have h12 := (hhalf1.smul_pos (hγ _ hhalf1.species_pos)
      (hγ _ fun i ↦ mul_pos ht1 (hhalf1.species_pos i)) ht1).add hγ
      (hhalf2.smul_pos (hγ _ hhalf2.species_pos)
        (hγ _ fun i ↦ mul_pos ht1 (hhalf2.species_pos i)) ht1)
    have hc_nonneg : 0 ≤ lam1 * (w_lob 0 / (lam1 + lam2) - α) := mul_nonneg hlam1.le hmu
    rcases eq_or_lt_of_le hc_nonneg with hc0_eq | hc_pos
    · simpa [xEdgeTerm, ← hc0_eq] using h12
    · exact (h12.add hγ (hR_adm.smul_pos (hγ _ hR_adm.species_pos)
        (hγ _ fun i ↦ mul_pos hc_pos (hR_adm.species_pos i)) hc_pos)).add hγ
        (hL_adm.smul_pos (hγ _ hL_adm.species_pos)
          (hγ _ fun i ↦ mul_pos hc_pos (hL_adm.species_pos i)) hc_pos)
  have hyEdge_adm : ∀ β, InAdmissibleSetOf γFn q (yEdgeTerm β) := by
    intro β
    have hB_mem := bottomEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β
    have hT_mem := topEdge_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss hM_lob β
    have hB_adm := hU_S _ hB_mem
    have hT_adm := hU_S _ hT_mem
    have hhalf1 := lfHalfStepYOf_inAdmissibleSet hγ hB_adm (hU_extT β)
      (hwave_K _ hB_mem).2 (hwave_extT β)
    have hhalf2 := lfHalfStepYOf_inAdmissibleSet hγ (hU_extB β) hT_adm
      (hwave_extB β) (hwave_K _ hT_mem).2
    have ht2 : 0 < lam2 * α := mul_pos hlam2 hα
    have h12 := (hhalf1.smul_pos (hγ _ hhalf1.species_pos)
      (hγ _ fun i ↦ mul_pos ht2 (hhalf1.species_pos i)) ht2).add hγ
      (hhalf2.smul_pos (hγ _ hhalf2.species_pos)
        (hγ _ fun i ↦ mul_pos ht2 (hhalf2.species_pos i)) ht2)
    have hc_nonneg : 0 ≤ lam2 * (w_lob 0 / (lam1 + lam2) - α) := mul_nonneg hlam2.le hmu
    rcases eq_or_lt_of_le hc_nonneg with hc0_eq | hc_pos
    · simpa [yEdgeTerm, ← hc0_eq] using h12
    · exact (h12.add hγ (hT_adm.smul_pos (hγ _ hT_adm.species_pos)
        (hγ _ fun i ↦ mul_pos hc_pos (hT_adm.species_pos i)) hc_pos)).add hγ
        (hB_adm.smul_pos (hγ _ hB_adm.species_pos)
          (hγ _ fun i ↦ mul_pos hc_pos (hB_adm.species_pos i)) hc_pos)
  have hxSum_adm : InAdmissibleSetOf γFn q (∑ β : Fin (M_gauss + 1), w β • xEdgeTerm β) :=
    InAdmissibleSetOf.sum_smul Finset.univ hγ (fun β _ ↦ (hw_pos β).le)
      ⟨0, Finset.mem_univ 0, hw_pos 0⟩ (fun β _ _ ↦ hxEdge_adm β)
  have hySum_adm : InAdmissibleSetOf γFn q (∑ β : Fin (M_gauss + 1), w β • yEdgeTerm β) :=
    InAdmissibleSetOf.sum_smul Finset.univ hγ (fun β _ ↦ (hw_pos β).le)
      ⟨0, Finset.mem_univ 0, hw_pos 0⟩ (fun β _ _ ↦ hyEdge_adm β)
  have hfull_eq : convectionCellAverageUpdateOf γFn q α Δt xL xR yB yT M_gauss U_K U_bar
      U_extL U_extR U_extB U_extT =
      ((∑ β : Fin (M_gauss + 1), w β • xEdgeTerm β) +
       ∑ r ∈ interior, ∑ β : Fin (M_gauss + 1),
         ((lam1 / (lam1 + lam2)) * (w_lob r * w β)) • U_K (px_lob r, py β)) +
      ((∑ β : Fin (M_gauss + 1), w β • yEdgeTerm β) +
       ∑ s ∈ interior, ∑ β : Fin (M_gauss + 1),
         ((lam2 / (lam1 + lam2)) * (w_lob s * w β)) • U_K (px β, py_lob s)) := by
    simp only [convectionCellAverageUpdateOf]
    rw [hUbar_split, ← hx_part, ← hy_part]
    module
  rw [hfull_eq]
  have hx_full_adm : InAdmissibleSetOf γFn q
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
      refine hxSum_adm.add hγ (InAdmissibleSetOf.sum_smul interior hγ
        (fun _ _ ↦ zero_le_one) ⟨r₀, hr₀, zero_lt_one⟩ ?_)
      intro r _ _
      refine InAdmissibleSetOf.sum_smul Finset.univ hγ
        (fun β _ ↦ (mul_pos (div_pos hlam1 hlam12) (mul_pos (hwlob_pos r) (hw_pos β))).le)
        ⟨0, Finset.mem_univ 0, mul_pos (div_pos hlam1 hlam12) (mul_pos (hwlob_pos r) (hw_pos 0))⟩
        (fun β _ _ ↦ hU_S _ (lobatto_gauss_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob r β))
  have hy_full_adm : InAdmissibleSetOf γFn q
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
      refine hySum_adm.add hγ (InAdmissibleSetOf.sum_smul interior hγ
        (fun _ _ ↦ zero_le_one) ⟨s₀, hs₀, zero_lt_one⟩ ?_)
      intro s _ _
      refine InAdmissibleSetOf.sum_smul Finset.univ hγ
        (fun β _ ↦ (mul_pos (div_pos hlam2 hlam12) (mul_pos (hwlob_pos s) (hw_pos β))).le)
        ⟨0, Finset.mem_univ 0, mul_pos (div_pos hlam2 hlam12) (mul_pos (hwlob_pos s) (hw_pos 0))⟩
        (fun β _ _ ↦ hU_S _ (gauss_lobatto_mem_cellQuadratureNodes xL xR yB yT M_gauss M_lob β s))
  exact hx_full_adm.add hγ hy_full_adm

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
        U_extL U_extR U_extB U_extT) :=
  convectionCellAverageUpdateOf_inAdmissibleSet (fun _ _ ↦ hγ) hM_lob hΔt hΔx hΔy hbar_x hbar_y
    hU_S hU_extL hU_extR hU_extB hU_extT hwave_K hwave_extL hwave_extR hwave_extB hwave_extT hcfl

end Papers.arxiv_2211_05600
