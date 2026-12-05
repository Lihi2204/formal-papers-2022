module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuan Anh Dao, Murtazo Nazarov, "Monolithic
   parabolic regularization of the MHD equations and entropy principles", arXiv:2206.09568,
   https://arxiv.org/abs/2206.09568, DOI: https://doi.org/10.1016/j.cma.2022.115269. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Ideal, Monolithic, and Resistive MHD Equations (`arXiv:2206.09568`)

Foundational state spaces, multivariable differential operators, fluxes, and PDE predicates for the
paper *Monolithic parabolic regularization of the MHD equations and entropy principles* by Tuan Anh
Dao and Murtazo Nazarov (`arXiv:2206.09568`, `manuscript.tex`).

## Main declarations

- **State variables and admissibility**: `Vec`, `MhdState`, `mhdDensity`, `mhdMomentum`,
  `mhdTotalEnergy`, `mhdMagnetic`, `mhdState_eq_iff`, `mhdVelocity`, `mhdSpecificTotalEnergy`,
  `mhdSpecificKineticEnergy`, `mhdSpecificMagneticEnergy`, `mhdSpecificInternalEnergy`,
  `mhdDensity_mul_specificInternalEnergy`, `mhdIdealGasPressure`, `mhdAdmissibleSet`,
  `isOpen_mhdAdmissibleSet`, `convex_mhdAdmissibleSet`, `mem_mhdAdmissibleSet_unit`,
  `zero_not_mem_mhdAdmissibleSet`, `mhdToBlockCLE`, `mhdBlockFinEquiv`, `mhdToEuclideanCLE`.
- **Differential operators on `Vec d`**: `basisVec`, `spaceGrad`, `spaceGrad_apply`,
  `spaceGrad_inner_eq_fderiv`, `spaceDiv`, `spaceDiv_smul_vec`, `tensorDiv`, `outerProd`,
  `tensorDiv_outerProd`, `tensorDiv_smul_one`, `vecJacobianMat`,
  `tensorDiv_vecJacobianMat_eq_laplacian`, `frobeniusInner`, `dirDerivScalar`, `dirDerivVec`.
- **MHD fluxes and PDE predicates**: `maxwellStress`, `maxwellStress_isSymm`, `mhdEulerMassFlux`,
  `mhdEulerMomFlux`, `mhdEulerEnergyFlux`, `mhdMagMomFlux`, `mhdMagEnergyFlux`, `mhdMagBFlux`,
  `IsMonolithicMhdOn`, `IsIdealMhdOn`, `viscousShearStress`, `resistiveBFlux`,
  `resistiveEnergyFlux`, `IsResistiveMhdOn`, `isResistiveMhdOn_zero_iff`,
  `constMhdState_isMonolithicMhdOn`, `linearShearMagnetic`, `linearShearMagnetic_isMonolithicMhdOn`.

## Source correspondence

- Section 2: state components, specific
  energies, `mhdIdealGasPressure`, `maxwellStress`, Euler/magnetic fluxes, and `IsIdealMhdOn`.
- Section 3 (`\label{Sec:monolithic}`,
  `\label{eq:con_rho}`–`\label{eq:con_B}`): `IsMonolithicMhdOn` and non-vacuity witnesses.
- Sections 4.5–4.5.1: `viscousShearStress`, `resistiveBFlux`,
  `resistiveEnergyFlux`, and `IsResistiveMhdOn`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2206_09568

open InnerProductSpace Laplacian Matrix
open scoped Topology

/-! ### State variables, block coordinates, and admissibility -/

/-- Spatial `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Conservative MHD state vector `(ρ, m, E, B)` in `d` spatial dimensions. -/
abbrev MhdState (d : ℕ) := ℝ × Vec d × ℝ × Vec d

/-- Fluid density component `ρ` of an MHD state. -/
def mhdDensity {d : ℕ} (U : MhdState d) : ℝ := U.1
/-- Momentum density component `m` of an MHD state. -/
def mhdMomentum {d : ℕ} (U : MhdState d) : Vec d := U.2.1
/-- Total energy density component `E` of an MHD state. -/
def mhdTotalEnergy {d : ℕ} (U : MhdState d) : ℝ := U.2.2.1
/-- Magnetic field component `B` of an MHD state. -/
def mhdMagnetic {d : ℕ} (U : MhdState d) : Vec d := U.2.2.2

theorem mhdDensity_def {d : ℕ} (U : MhdState d) : mhdDensity U = U.1 := rfl
theorem mhdMomentum_def {d : ℕ} (U : MhdState d) : mhdMomentum U = U.2.1 := rfl
theorem mhdTotalEnergy_def {d : ℕ} (U : MhdState d) : mhdTotalEnergy U = U.2.2.1 := rfl
theorem mhdMagnetic_def {d : ℕ} (U : MhdState d) : mhdMagnetic U = U.2.2.2 := rfl

@[simp, grind =] theorem mhdDensity_mk {d : ℕ} (ρ : ℝ) (m : Vec d) (E : ℝ) (B : Vec d) :
    mhdDensity (ρ, m, E, B) = ρ := rfl
@[simp, grind =] theorem mhdMomentum_mk {d : ℕ} (ρ : ℝ) (m : Vec d) (E : ℝ) (B : Vec d) :
    mhdMomentum (ρ, m, E, B) = m := rfl
@[simp, grind =] theorem mhdTotalEnergy_mk {d : ℕ} (ρ : ℝ) (m : Vec d) (E : ℝ) (B : Vec d) :
    mhdTotalEnergy (ρ, m, E, B) = E := rfl
@[simp, grind =] theorem mhdMagnetic_mk {d : ℕ} (ρ : ℝ) (m : Vec d) (E : ℝ) (B : Vec d) :
    mhdMagnetic (ρ, m, E, B) = B := rfl

@[simp, grind =] theorem mhdDensity_zero {d : ℕ} : mhdDensity (0 : MhdState d) = 0 := rfl
@[simp, grind =] theorem mhdMomentum_zero {d : ℕ} : mhdMomentum (0 : MhdState d) = 0 := rfl
@[simp, grind =] theorem mhdTotalEnergy_zero {d : ℕ} : mhdTotalEnergy (0 : MhdState d) = 0 := rfl
@[simp, grind =] theorem mhdMagnetic_zero {d : ℕ} : mhdMagnetic (0 : MhdState d) = 0 := rfl

@[simp, grind =] theorem mhdDensity_add {d : ℕ} (U V : MhdState d) :
    mhdDensity (U + V) = mhdDensity U + mhdDensity V := rfl
@[simp, grind =] theorem mhdMomentum_add {d : ℕ} (U V : MhdState d) :
    mhdMomentum (U + V) = mhdMomentum U + mhdMomentum V := rfl
@[simp, grind =] theorem mhdTotalEnergy_add {d : ℕ} (U V : MhdState d) :
    mhdTotalEnergy (U + V) = mhdTotalEnergy U + mhdTotalEnergy V := rfl
@[simp, grind =] theorem mhdMagnetic_add {d : ℕ} (U V : MhdState d) :
    mhdMagnetic (U + V) = mhdMagnetic U + mhdMagnetic V := rfl

@[simp, grind =] theorem mhdDensity_neg {d : ℕ} (U : MhdState d) :
    mhdDensity (-U) = -mhdDensity U := rfl
@[simp, grind =] theorem mhdMomentum_neg {d : ℕ} (U : MhdState d) :
    mhdMomentum (-U) = -mhdMomentum U := rfl
@[simp, grind =] theorem mhdTotalEnergy_neg {d : ℕ} (U : MhdState d) :
    mhdTotalEnergy (-U) = -mhdTotalEnergy U := rfl
@[simp, grind =] theorem mhdMagnetic_neg {d : ℕ} (U : MhdState d) :
    mhdMagnetic (-U) = -mhdMagnetic U := rfl

@[simp, grind =] theorem mhdDensity_sub {d : ℕ} (U V : MhdState d) :
    mhdDensity (U - V) = mhdDensity U - mhdDensity V := rfl
@[simp, grind =] theorem mhdMomentum_sub {d : ℕ} (U V : MhdState d) :
    mhdMomentum (U - V) = mhdMomentum U - mhdMomentum V := rfl
@[simp, grind =] theorem mhdTotalEnergy_sub {d : ℕ} (U V : MhdState d) :
    mhdTotalEnergy (U - V) = mhdTotalEnergy U - mhdTotalEnergy V := rfl
@[simp, grind =] theorem mhdMagnetic_sub {d : ℕ} (U V : MhdState d) :
    mhdMagnetic (U - V) = mhdMagnetic U - mhdMagnetic V := rfl

@[simp, grind =] theorem mhdDensity_smul {d : ℕ} (c : ℝ) (U : MhdState d) :
    mhdDensity (c • U) = c * mhdDensity U := rfl
@[simp, grind =] theorem mhdMomentum_smul {d : ℕ} (c : ℝ) (U : MhdState d) :
    mhdMomentum (c • U) = c • mhdMomentum U := rfl
@[simp, grind =] theorem mhdTotalEnergy_smul {d : ℕ} (c : ℝ) (U : MhdState d) :
    mhdTotalEnergy (c • U) = c * mhdTotalEnergy U := rfl
@[simp, grind =] theorem mhdMagnetic_smul {d : ℕ} (c : ℝ) (U : MhdState d) :
    mhdMagnetic (c • U) = c • mhdMagnetic U := rfl

/-- Two MHD states are equal iff all four conservative components agree. -/
theorem mhdState_eq_iff {d : ℕ} {U V : MhdState d} :
    U = V ↔ mhdDensity U = mhdDensity V ∧ mhdMomentum U = mhdMomentum V ∧
      mhdTotalEnergy U = mhdTotalEnergy V ∧ mhdMagnetic U = mhdMagnetic V := by
  rcases U with ⟨ρ₁, m₁, E₁, B₁⟩; rcases V with ⟨ρ₂, m₂, E₂, B₂⟩; simp [Prod.ext_iff]

/-- Fluid velocity `u = m / ρ` (totalized to `0` when `ρ = 0`). -/
def mhdVelocity {d : ℕ} (U : MhdState d) : Vec d := (U.1)⁻¹ • U.2.1
/-- Specific total energy `E / ρ` (totalized to `0` when `ρ = 0`). -/
def mhdSpecificTotalEnergy {d : ℕ} (U : MhdState d) : ℝ := U.2.2.1 / U.1
/-- Specific kinetic energy `(1 / 2) * ‖u‖²`. -/
def mhdSpecificKineticEnergy {d : ℕ} (U : MhdState d) : ℝ := (1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2
/-- Specific magnetic energy `(1 / 2) * ‖B‖² / ρ` (totalized to `0` when `ρ = 0`). -/
def mhdSpecificMagneticEnergy {d : ℕ} (U : MhdState d) : ℝ := (1 / 2 : ℝ) * ‖U.2.2.2‖ ^ 2 / U.1
/-- Specific internal energy `e = E / ρ - (1 / 2) * ‖u‖² - (1 / 2) * ‖B‖² / ρ`. -/
def mhdSpecificInternalEnergy {d : ℕ} (U : MhdState d) : ℝ :=
  mhdSpecificTotalEnergy U - mhdSpecificKineticEnergy U - mhdSpecificMagneticEnergy U

theorem mhdVelocity_def {d : ℕ} (U : MhdState d) :
    mhdVelocity U = (mhdDensity U)⁻¹ • mhdMomentum U := rfl
theorem mhdSpecificTotalEnergy_def {d : ℕ} (U : MhdState d) :
    mhdSpecificTotalEnergy U = mhdTotalEnergy U / mhdDensity U := rfl
theorem mhdSpecificKineticEnergy_def {d : ℕ} (U : MhdState d) :
    mhdSpecificKineticEnergy U = (1 / 2 : ℝ) * ‖mhdVelocity U‖ ^ 2 := rfl
theorem mhdSpecificMagneticEnergy_def {d : ℕ} (U : MhdState d) :
    mhdSpecificMagneticEnergy U = (1 / 2 : ℝ) * ‖mhdMagnetic U‖ ^ 2 / mhdDensity U := rfl
theorem mhdSpecificInternalEnergy_def {d : ℕ} (U : MhdState d) :
    mhdSpecificInternalEnergy U =
      mhdSpecificTotalEnergy U - mhdSpecificKineticEnergy U - mhdSpecificMagneticEnergy U := rfl

@[simp, grind =] theorem mhdVelocity_mk {d : ℕ} (ρ : ℝ) (m : Vec d) (E : ℝ) (B : Vec d) :
    mhdVelocity (ρ, m, E, B) = ρ⁻¹ • m := rfl
@[simp, grind =] theorem mhdVelocity_zero {d : ℕ} : mhdVelocity (0 : MhdState d) = 0 := by
  simp [mhdVelocity]

/-- Total internal energy identity `ρ * e = E - (1 / 2) * ρ * ‖u‖² - (1 / 2) * ‖B‖²` for
nonzero density `ρ`. -/
theorem mhdDensity_mul_specificInternalEnergy {d : ℕ} {U : MhdState d} (hρ : mhdDensity U ≠ 0) :
    mhdDensity U * mhdSpecificInternalEnergy U =
      mhdTotalEnergy U - (1 / 2 : ℝ) * mhdDensity U * ‖mhdVelocity U‖ ^ 2 -
        (1 / 2 : ℝ) * ‖mhdMagnetic U‖ ^ 2 := by
  rw [mhdSpecificInternalEnergy_def, mhdSpecificTotalEnergy_def, mhdSpecificKineticEnergy_def,
    mhdSpecificMagneticEnergy_def, mhdDensity_def, mhdTotalEnergy_def, mhdMagnetic_def]
  have hρ' : U.1 ≠ 0 := hρ
  field_simp [hρ']

/-- Total internal energy identity expressed directly in conserved variables `(ρ, m, E, B)`. -/
theorem mhdDensity_mul_specificInternalEnergy_eq {d : ℕ} {U : MhdState d} (hρ : mhdDensity U ≠ 0) :
    mhdDensity U * mhdSpecificInternalEnergy U =
      mhdTotalEnergy U - (1 / 2 : ℝ) * ‖mhdMomentum U‖ ^ 2 / mhdDensity U -
        (1 / 2 : ℝ) * ‖mhdMagnetic U‖ ^ 2 := by
  rw [mhdDensity_mul_specificInternalEnergy hρ, mhdVelocity_def, mhdDensity_def, mhdMomentum_def,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  have hρ' : U.1 ≠ 0 := hρ
  field_simp [hρ']

/-- Ideal-gas thermodynamic pressure `p = (γ - 1) * ρ * e`. -/
def mhdIdealGasPressure {d : ℕ} (γ : ℝ) (U : MhdState d) : ℝ :=
  (γ - 1) * (mhdDensity U * mhdSpecificInternalEnergy U)
theorem mhdIdealGasPressure_def {d : ℕ} (γ : ℝ) (U : MhdState d) :
    mhdIdealGasPressure γ U = (γ - 1) * (mhdDensity U * mhdSpecificInternalEnergy U) := rfl

/-- Admissible MHD state domain `{U | 0 < ρ ∧ 0 < e}` with positive density and positive specific
internal energy. -/
def mhdAdmissibleSet (d : ℕ) : Set (MhdState d) :=
  {U | 0 < mhdDensity U ∧ 0 < mhdSpecificInternalEnergy U}

@[simp, grind =] theorem mem_mhdAdmissibleSet_iff {d : ℕ} {U : MhdState d} :
    U ∈ mhdAdmissibleSet d ↔ 0 < mhdDensity U ∧ 0 < mhdSpecificInternalEnergy U := Iff.rfl

/-- Division-free characterization of `mhdAdmissibleSet`: `ρ > 0` and
`‖m‖² + ρ * ‖B‖² < 2 * ρ * E`. -/
theorem mem_mhdAdmissibleSet_iff_sq_lt {d : ℕ} {U : MhdState d} :
    U ∈ mhdAdmissibleSet d ↔ 0 < mhdDensity U ∧
      ‖mhdMomentum U‖ ^ 2 + mhdDensity U * ‖mhdMagnetic U‖ ^ 2 <
        2 * mhdDensity U * mhdTotalEnergy U := by
  rw [mem_mhdAdmissibleSet_iff]; refine and_congr_right fun hρ ↦ ?_
  have hEq : 2 * mhdDensity U * mhdTotalEnergy U -
      (‖mhdMomentum U‖ ^ 2 + mhdDensity U * ‖mhdMagnetic U‖ ^ 2) =
      2 * mhdDensity U * (mhdDensity U * mhdSpecificInternalEnergy U) := by
    rw [mhdDensity_mul_specificInternalEnergy_eq hρ.ne']; field_simp [hρ.ne']; ring
  constructor <;> intro h
  · have : 0 < 2 * mhdDensity U * (mhdDensity U * mhdSpecificInternalEnergy U) := by positivity
    linarith
  · have hpos : 0 < 2 * mhdDensity U * (mhdDensity U * mhdSpecificInternalEnergy U) := by linarith
    exact (mul_pos_iff_of_pos_left hρ).mp ((mul_pos_iff_of_pos_left (by positivity)).mp hpos)

/-- The admissible MHD state domain `mhdAdmissibleSet d` is open. -/
theorem isOpen_mhdAdmissibleSet (d : ℕ) : IsOpen (mhdAdmissibleSet d) := by
  have hEq : mhdAdmissibleSet d = {U : MhdState d | 0 < U.1} ∩
      {U : MhdState d | ‖U.2.1‖ ^ 2 + U.1 * ‖U.2.2.2‖ ^ 2 < 2 * U.1 * U.2.2.1} := by
    ext U; exact mem_mhdAdmissibleSet_iff_sq_lt
  rw [hEq]
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt (by fun_prop) (by fun_prop))

private lemma convex_combo_norm_sq {d : ℕ} (a b : ℝ) (v₁ v₂ : Vec d) :
    ‖a • v₁ + b • v₂‖ ^ 2 =
      a ^ 2 * ‖v₁‖ ^ 2 + 2 * (a * b) * ⟪v₁, v₂⟫_ℝ + b ^ 2 * ‖v₂‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    inner_smul_left, inner_smul_right, mul_pow, mul_pow, sq_abs, sq_abs]
  simp only [conj_trivial]; ring

/-- The admissible MHD state domain `mhdAdmissibleSet d` is convex. -/
theorem convex_mhdAdmissibleSet (d : ℕ) : Convex ℝ (mhdAdmissibleSet d) := by
  refine convex_iff_forall_pos.mpr fun U hU V hV a b ha hb hab ↦ ?_
  rw [mem_mhdAdmissibleSet_iff_sq_lt] at hU hV ⊢
  rcases U with ⟨ρ₁, m₁, E₁, B₁⟩; rcases V with ⟨ρ₂, m₂, E₂, B₂⟩
  simp only [mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk, mhdMagnetic_mk] at hU hV
  rcases hU with ⟨hρ₁, hE₁⟩; rcases hV with ⟨hρ₂, hE₂⟩
  have hρ' : 0 < a * ρ₁ + b * ρ₂ := by positivity
  refine ⟨hρ', ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk,
    mhdMagnetic_mk, smul_eq_mul]
  have hm_sq : 0 ≤ ‖ρ₂ • m₁ + (-ρ₁) • m₂‖ ^ 2 := sq_nonneg _
  have hB_sq : 0 ≤ ‖(1 : ℝ) • B₁ + (-1 : ℝ) • B₂‖ ^ 2 := sq_nonneg _
  rw [convex_combo_norm_sq] at hm_sq hB_sq
  have hm_bound : ρ₁ * ρ₂ * ‖a • m₁ + b • m₂‖ ^ 2 ≤
      a * ρ₂ * (a * ρ₁ + b * ρ₂) * ‖m₁‖ ^ 2 + b * ρ₁ * (a * ρ₁ + b * ρ₂) * ‖m₂‖ ^ 2 := by
    have hmul := mul_nonneg (mul_pos ha hb).le hm_sq; rw [convex_combo_norm_sq]; nlinarith
  have hB_bound : ‖a • B₁ + b • B₂‖ ^ 2 ≤ a * ‖B₁‖ ^ 2 + b * ‖B₂‖ ^ 2 := by
    have hmul := mul_nonneg (mul_pos ha hb).le hB_sq
    have hid : a * ‖B₁‖ ^ 2 + b * ‖B₂‖ ^ 2 -
        (a ^ 2 * ‖B₁‖ ^ 2 + 2 * (a * b) * ⟪B₁, B₂⟫_ℝ + b ^ 2 * ‖B₂‖ ^ 2) =
        a * b * (1 ^ 2 * ‖B₁‖ ^ 2 + 2 * (1 * -1) * ⟪B₁, B₂⟫_ℝ + (-1) ^ 2 * ‖B₂‖ ^ 2) := by
      rw [show a * ‖B₁‖ ^ 2 + b * ‖B₂‖ ^ 2 = (a * ‖B₁‖ ^ 2 + b * ‖B₂‖ ^ 2) * (a + b) by
        rw [hab, mul_one]]; ring
    rw [convex_combo_norm_sq]; linarith
  have hB_scaled : ρ₁ * ρ₂ * ((a * ρ₁ + b * ρ₂) * ‖a • B₁ + b • B₂‖ ^ 2) ≤
      a * ρ₂ * (a * ρ₁ + b * ρ₂) * (ρ₁ * ‖B₁‖ ^ 2) +
        b * ρ₁ * (a * ρ₁ + b * ρ₂) * (ρ₂ * ‖B₂‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hB_bound (mul_pos (mul_pos hρ₁ hρ₂) hρ').le
    nlinarith [hab]
  have h1 := mul_lt_mul_of_pos_left hE₁ (by positivity : 0 < a * ρ₂ * (a * ρ₁ + b * ρ₂))
  have h2 := mul_lt_mul_of_pos_left hE₂ (by positivity : 0 < b * ρ₁ * (a * ρ₁ + b * ρ₂))
  exact lt_of_mul_lt_mul_left (a := ρ₁ * ρ₂) (by linarith) (mul_pos hρ₁ hρ₂).le

/-- Unit-density, unit-energy rest state `(1, 0, 1, 0)` belongs to `mhdAdmissibleSet d`. -/
theorem mem_mhdAdmissibleSet_unit (d : ℕ) :
    ((1 : ℝ), (0 : Vec d), (1 : ℝ), (0 : Vec d)) ∈ mhdAdmissibleSet d := by
  rw [mem_mhdAdmissibleSet_iff_sq_lt]; simp

/-- The zero state `(0 : MhdState d)` does not belong to `mhdAdmissibleSet d`. -/
theorem zero_not_mem_mhdAdmissibleSet (d : ℕ) : (0 : MhdState d) ∉ mhdAdmissibleSet d := by
  rw [mem_mhdAdmissibleSet_iff]; simp

/-- Continuous linear equivalence identifying `MhdState d` with the four-block function space
`Unit ⊕ Fin d ⊕ Unit ⊕ Fin d → ℝ` for `(ρ, m, E, B)`. -/
def mhdToBlockCLE (d : ℕ) : MhdState d ≃L[ℝ] (Unit ⊕ Fin d ⊕ Unit ⊕ Fin d → ℝ) where
  toFun U := Sum.elim (fun _ ↦ mhdDensity U) (Sum.elim (fun i ↦ mhdMomentum U i)
    (Sum.elim (fun _ ↦ mhdTotalEnergy U) (fun i ↦ mhdMagnetic U i)))
  invFun f := (f (Sum.inl ()), WithLp.toLp 2 (fun i ↦ f (Sum.inr (Sum.inl i))),
    f (Sum.inr (Sum.inr (Sum.inl ()))),
    WithLp.toLp 2 (fun i ↦ f (Sum.inr (Sum.inr (Sum.inr i)))))
  map_add' U V := by funext k; rcases k with ⟨⟩ | i | ⟨⟩ | i <;> simp
  map_smul' c U := by funext k; rcases k with ⟨⟩ | i | ⟨⟩ | i <;> simp
  left_inv U := by rcases U with ⟨ρ, m, E, B⟩; rfl
  right_inv f := by funext k; rcases k with ⟨⟩ | i | ⟨⟩ | i <;> rfl
  continuous_toFun := continuous_pi fun k ↦ by
    rcases k with ⟨⟩ | i | ⟨⟩ | i
    · exact continuous_fst
    · exact (PiLp.continuous_apply 2 _ i).comp (continuous_fst.comp continuous_snd)
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact (PiLp.continuous_apply 2 _ i).comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))
  continuous_invFun := Continuous.prodMk (continuous_apply _) (Continuous.prodMk
    ((PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _))
    (Continuous.prodMk (continuous_apply _) ((PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous.comp
      (continuous_pi fun _ ↦ continuous_apply _))))

@[simp] theorem mhdToBlockCLE_apply (d : ℕ) (U : MhdState d) (k : Unit ⊕ Fin d ⊕ Unit ⊕ Fin d) :
    mhdToBlockCLE d U k = Sum.elim (fun _ ↦ mhdDensity U) (Sum.elim (fun i ↦ mhdMomentum U i)
      (Sum.elim (fun _ ↦ mhdTotalEnergy U) (fun i ↦ mhdMagnetic U i))) k := rfl

@[simp] theorem mhdToBlockCLE_symm_apply (d : ℕ) (f : Unit ⊕ Fin d ⊕ Unit ⊕ Fin d → ℝ) :
    (mhdToBlockCLE d).symm f = (f (Sum.inl ()), WithLp.toLp 2 (fun i ↦ f (Sum.inr (Sum.inl i))),
      f (Sum.inr (Sum.inr (Sum.inl ()))),
      WithLp.toLp 2 (fun i ↦ f (Sum.inr (Sum.inr (Sum.inr i))))) := rfl

/-- Canonical equivalence between the four-block MHD index set and `Fin (1 + d + 1 + d)`. -/
def mhdBlockFinEquiv (d : ℕ) : Unit ⊕ Fin d ⊕ Unit ⊕ Fin d ≃ Fin (1 + d + 1 + d) :=
  let eUnit : Unit ≃ Fin 1 :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ (), left_inv := fun _ ↦ rfl,
      right_inv := fun i ↦ Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm }
  let e1 := (Equiv.sumAssoc Unit (Fin d) (Unit ⊕ Fin d)).symm.trans
    (Equiv.sumAssoc (Unit ⊕ Fin d) Unit (Fin d)).symm
  let e2 := ((eUnit.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv |>.sumCongr
    eUnit).sumCongr (Equiv.refl (Fin d))
  e1.trans (e2.trans ((finSumFinEquiv.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv))

/-- Continuous linear equivalence `MhdState d ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + d + 1 + d))`. -/
def mhdToEuclideanCLE (d : ℕ) : MhdState d ≃L[ℝ] EuclideanSpace ℝ (Fin (1 + d + 1 + d)) :=
  (mhdToBlockCLE d).trans
    ((ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) (mhdBlockFinEquiv d)).trans
      (PiLp.continuousLinearEquiv 2 ℝ _).symm)

/-! ### Multivariable differential operators on `Vec d` -/

/-- `i`-th standard orthonormal basis vector of `Vec d`. -/
def basisVec {d : ℕ} (i : Fin d) : Vec d := EuclideanSpace.single i 1
@[simp, grind =] theorem basisVec_apply {d : ℕ} (i j : Fin d) :
    basisVec i j = if j = i then (1 : ℝ) else 0 := by simp [basisVec]
/-- Expansion of a vector in `Vec d` along the standard basis `basisVec`. -/
theorem sum_smul_basisVec {d : ℕ} (v : Vec d) : ∑ i : Fin d, v i • basisVec i = v := by
  ext j; simp [basisVec_apply]

private lemma differentiableAt_vec_coord {d : ℕ} {v : Vec d → Vec d} {x : Vec d}
    (hv : DifferentiableAt ℝ v x) (i : Fin d) : DifferentiableAt ℝ (fun y ↦ v y i) x :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).differentiableAt.fun_comp' x hv

private lemma fderiv_coord_apply {d : ℕ} {b : Vec d → Vec d} {x w : Vec d}
    (hb : DifferentiableAt ℝ b x) (i : Fin d) :
    fderiv ℝ (fun y ↦ b y i) x w = (fderiv ℝ b x w) i := by
  let P : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i
  rw [show (fun y ↦ b y i) = fun y ↦ P (b y) from rfl,
    fderiv_fun_comp x P.differentiableAt hb, ContinuousLinearMap.comp_apply, P.fderiv]; rfl

/-- Spatial gradient `∇ϕ` of a scalar field `ϕ : Vec d → ℝ`. -/
def spaceGrad {d : ℕ} (ϕ : Vec d → ℝ) (x : Vec d) : Vec d := gradient ϕ x
theorem spaceGrad_def {d : ℕ} (ϕ : Vec d → ℝ) (x : Vec d) : spaceGrad ϕ x = gradient ϕ x := rfl
/-- Pairing the spatial gradient `spaceGrad ϕ x` with `v` equals `fderiv ℝ ϕ x v`. -/
theorem spaceGrad_inner_eq_fderiv {d : ℕ} (ϕ : Vec d → ℝ) (x v : Vec d) :
    ⟪spaceGrad ϕ x, v⟫_ℝ = fderiv ℝ ϕ x v := inner_gradient_left
/-- The `i`-th coordinate of `spaceGrad ϕ x` is the directional derivative along `basisVec i`. -/
theorem spaceGrad_apply {d : ℕ} (ϕ : Vec d → ℝ) (x : Vec d) (i : Fin d) :
    spaceGrad ϕ x i = fderiv ℝ ϕ x (basisVec i) := by
  rw [← spaceGrad_inner_eq_fderiv ϕ x (basisVec i), PiLp.inner_apply]; simp [basisVec_apply]
theorem spaceGrad_const {d : ℕ} (c : ℝ) (x : Vec d) : spaceGrad (fun _ ↦ c) x = 0 := by
  ext i; simp [spaceGrad_apply]

/-- Spatial divergence `∇ ⋅ v` of a vector field `v : Vec d → Vec d`. -/
def spaceDiv {d : ℕ} (v : Vec d → Vec d) (x : Vec d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (basisVec i)
theorem spaceDiv_def {d : ℕ} (v : Vec d → Vec d) (x : Vec d) :
    spaceDiv v x = ∑ i : Fin d, fderiv ℝ (fun y ↦ v y i) x (basisVec i) := rfl
theorem spaceDiv_const {d : ℕ} (c : Vec d) (x : Vec d) : spaceDiv (fun _ ↦ c) x = 0 := by
  simp [spaceDiv_def]
theorem spaceDiv_add {d : ℕ} {v w : Vec d → Vec d} {x : Vec d}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    spaceDiv (fun y ↦ v y + w y) x = spaceDiv v x + spaceDiv w x := by
  simp only [spaceDiv_def, PiLp.add_apply]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_add (differentiableAt_vec_coord hv i) (differentiableAt_vec_coord hw i),
    add_apply]
theorem spaceDiv_neg {d : ℕ} (v : Vec d → Vec d) (x : Vec d) :
    spaceDiv (fun y ↦ -v y) x = -spaceDiv v x := by simp [spaceDiv_def]
theorem spaceDiv_sub {d : ℕ} {v w : Vec d → Vec d} {x : Vec d}
    (hv : DifferentiableAt ℝ v x) (hw : DifferentiableAt ℝ w x) :
    spaceDiv (fun y ↦ v y - w y) x = spaceDiv v x - spaceDiv w x := by
  rw [show (fun y ↦ v y - w y) = fun y ↦ v y + (-w) y from funext fun _ ↦ sub_eq_add_neg _ _,
    spaceDiv_add hv hw.neg]
  exact (congrArg (spaceDiv v x + ·) (spaceDiv_neg w x)).trans (sub_eq_add_neg _ _).symm
theorem spaceDiv_const_smul {d : ℕ} (c : ℝ) {v : Vec d → Vec d} {x : Vec d}
    (hv : DifferentiableAt ℝ v x) : spaceDiv (fun y ↦ c • v y) x = c * spaceDiv v x := by
  simp only [spaceDiv_def, PiLp.smul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fderiv_fun_const_smul (differentiableAt_vec_coord hv i), smul_apply, smul_eq_mul]

/-- Product rule for spatial divergence: `∇ ⋅ (ϕ v) = Dϕ(v) + ϕ (∇ ⋅ v)`. -/
theorem spaceDiv_smul_vec {d : ℕ} {ϕ : Vec d → ℝ} {v : Vec d → Vec d} {x : Vec d}
    (hϕ : DifferentiableAt ℝ ϕ x) (hv : DifferentiableAt ℝ v x) :
    spaceDiv (fun y ↦ ϕ y • v y) x = fderiv ℝ ϕ x (v x) + ϕ x * spaceDiv v x := by
  simp only [spaceDiv_def, PiLp.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin d, fderiv ℝ (fun y ↦ ϕ y * v y i) x (basisVec i) =
      ∑ i : Fin d, (ϕ x * fderiv ℝ (fun y ↦ v y i) x (basisVec i) +
        fderiv ℝ ϕ x (v x i • basisVec i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_fun_mul hϕ (differentiableAt_vec_coord hv i), add_apply, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul, map_smul, smul_eq_mul, mul_comm (v x i)]
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, sum_smul_basisVec, add_comm]

/-- Column-wise divergence `(∇ ⋅ T)_i = ∑_j ∂_{x_j} T_{j i}` of a matrix field `T`. -/
def tensorDiv {d : ℕ} (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (x : Vec d) : Vec d :=
  WithLp.toLp 2 (fun i : Fin d ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ T y j i) x (basisVec j))
theorem tensorDiv_def {d : ℕ} (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (x : Vec d) :
    tensorDiv T x = WithLp.toLp 2
      (fun i : Fin d ↦ ∑ j : Fin d, fderiv ℝ (fun y ↦ T y j i) x (basisVec j)) := rfl
@[simp, grind =] theorem tensorDiv_apply {d : ℕ} (T : Vec d → Matrix (Fin d) (Fin d) ℝ)
    (x : Vec d) (i : Fin d) :
    tensorDiv T x i = ∑ j : Fin d, fderiv ℝ (fun y ↦ T y j i) x (basisVec j) := rfl
theorem tensorDiv_const {d : ℕ} (C : Matrix (Fin d) (Fin d) ℝ) (x : Vec d) :
    tensorDiv (fun _ ↦ C) x = 0 := by ext i; simp
theorem tensorDiv_add {d : ℕ} {S T : Vec d → Matrix (Fin d) (Fin d) ℝ} {x : Vec d}
    (hS : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ S y j i) x)
    (hT : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ T y j i) x) :
    tensorDiv (fun y ↦ S y + T y) x = tensorDiv S x + tensorDiv T x := by
  ext i; simp only [tensorDiv_apply, PiLp.add_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [fderiv_fun_add (hS j i) (hT j i), add_apply]
theorem tensorDiv_neg {d : ℕ} (T : Vec d → Matrix (Fin d) (Fin d) ℝ) (x : Vec d) :
    tensorDiv (fun y ↦ -T y) x = -tensorDiv T x := by ext i; simp
theorem tensorDiv_sub {d : ℕ} {S T : Vec d → Matrix (Fin d) (Fin d) ℝ} {x : Vec d}
    (hS : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ S y j i) x)
    (hT : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ T y j i) x) :
    tensorDiv (fun y ↦ S y - T y) x = tensorDiv S x - tensorDiv T x := by
  have hTn : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ (-T) y j i) x := fun j i ↦ (hT j i).neg
  rw [show (fun y ↦ S y - T y) = fun y ↦ S y + (-T) y from funext fun _ ↦ sub_eq_add_neg _ _,
    tensorDiv_add hS hTn]
  exact (congrArg (tensorDiv S x + ·) (tensorDiv_neg T x)).trans (sub_eq_add_neg _ _).symm
theorem tensorDiv_const_smul {d : ℕ} (c : ℝ) {T : Vec d → Matrix (Fin d) (Fin d) ℝ} {x : Vec d}
    (hT : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ T y j i) x) :
    tensorDiv (fun y ↦ c • T y) x = c • tensorDiv T x := by
  ext i
  simp only [tensorDiv_apply, PiLp.smul_apply, Matrix.smul_apply]
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_const_smul (hT j i), smul_apply, smul_eq_mul]

/-- Outer product `(a ⊗ b)_{j i} = a_j * b_i`. -/
def outerProd {d : ℕ} (a b : Vec d) : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j i ↦ a j * b i
theorem outerProd_def {d : ℕ} (a b : Vec d) :
    outerProd a b = Matrix.of fun j i ↦ a j * b i := rfl
@[simp, grind =] theorem outerProd_apply {d : ℕ} (a b : Vec d) (j i : Fin d) :
    outerProd a b j i = a j * b i := rfl

/-- Product rule for tensor divergence of an outer product:
`∇ ⋅ (a ⊗ b) = (∇ ⋅ a) b + Db(a)`. -/
theorem tensorDiv_outerProd {d : ℕ} {a b : Vec d → Vec d} {x : Vec d}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    tensorDiv (fun y ↦ outerProd (a y) (b y)) x = spaceDiv a x • b x + fderiv ℝ b x (a x) := by
  ext i
  simp only [tensorDiv_apply, outerProd_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    spaceDiv_def]
  have hsum : ∑ j : Fin d, fderiv ℝ (fun y ↦ a y j * b y i) x (basisVec j) =
      ∑ j : Fin d, (fderiv ℝ (fun y ↦ a y j) x (basisVec j) * b x i +
        fderiv ℝ (fun y ↦ b y i) x (a x j • basisVec j)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul (differentiableAt_vec_coord ha j) (differentiableAt_vec_coord hb i),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, map_smul, smul_eq_mul]; ring
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum, sum_smul_basisVec,
    fderiv_coord_apply hb i]

/-- Tensor divergence of a scalar multiple of the identity equals the spatial gradient:
`∇ ⋅ (p I) = ∇p`. -/
theorem tensorDiv_smul_one {d : ℕ} (p : Vec d → ℝ) (x : Vec d) :
    tensorDiv (fun y ↦ p y • (1 : Matrix (Fin d) (Fin d) ℝ)) x = spaceGrad p x := by
  ext i; rw [tensorDiv_apply, spaceGrad_apply, Finset.sum_eq_single i]
  · rw [show (fun y ↦ (p y • (1 : Matrix (Fin d) (Fin d) ℝ)) i i) = p from
      funext fun _ ↦ by simp]
  · intro j _ hji
    rw [show (fun y ↦ (p y • (1 : Matrix (Fin d) (Fin d) ℝ)) j i) = fun _ ↦ (0 : ℝ) from
      funext fun _ ↦ by simp [hji]]; simp
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

/-- Spatial Jacobian matrix `(∇v)_{j i} = ∂_{x_j} v_i` of a vector field `v`. -/
def vecJacobianMat {d : ℕ} (v : Vec d → Vec d) (x : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun j i ↦ fderiv ℝ (fun y ↦ v y i) x (basisVec j)
theorem vecJacobianMat_def {d : ℕ} (v : Vec d → Vec d) (x : Vec d) :
    vecJacobianMat v x = Matrix.of fun j i ↦ fderiv ℝ (fun y ↦ v y i) x (basisVec j) := rfl
@[simp, grind =] theorem vecJacobianMat_apply {d : ℕ} (v : Vec d → Vec d) (x : Vec d)
    (j i : Fin d) : vecJacobianMat v x j i = fderiv ℝ (fun y ↦ v y i) x (basisVec j) := rfl

/-- Tensor divergence of the spatial Jacobian equals the vector Laplacian: `∇ ⋅ (∇v) = Δv`. -/
theorem tensorDiv_vecJacobianMat_eq_laplacian {d : ℕ} {v : Vec d → Vec d} {x : Vec d}
    (hv : ContDiffAt ℝ 2 v x) : tensorDiv (vecJacobianMat v) x = Δ v x := by
  have hv1 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
    (hv.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hv1]
  ext i; rw [tensorDiv_apply, PiLp.toLp_apply]
  have hfun : ∀ j : Fin d, EuclideanSpace.basisFun (Fin d) ℝ j = basisVec j := fun j ↦ by
    ext k; simp [basisVec]
  simp_rw [hfun]
  rw [show ((∑ j : Fin d, fderiv ℝ (fun y ↦ fderiv ℝ v y (basisVec j)) x (basisVec j) :
      Vec d) i) =
      ∑ j : Fin d, (fderiv ℝ (fun y ↦ fderiv ℝ v y (basisVec j)) x (basisVec j)) i by
    simp only [← PiLp.proj_apply (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i, map_sum]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← fderiv_coord_apply (hv1.clm_apply (differentiableAt_const (basisVec j))) i]
  exact congrArg (fun (f : Vec d →L[ℝ] ℝ) ↦ f (basisVec j))
    (Filter.EventuallyEq.fderiv_eq (hev.mono fun y hy ↦ fderiv_coord_apply hy i))

/-- Frobenius inner product `A : B = ∑_{i, j} A_{i j} B_{i j}` on `d × d` real matrices. -/
def frobeniusInner {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j
theorem frobeniusInner_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := rfl
@[simp, grind =] theorem frobeniusInner_zero_left {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner 0 B = 0 := by simp [frobeniusInner_def]
@[simp, grind =] theorem frobeniusInner_zero_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A 0 = 0 := by simp [frobeniusInner_def]
theorem frobeniusInner_comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    frobeniusInner A B = frobeniusInner B A := by simp only [frobeniusInner_def, mul_comm]
theorem frobeniusInner_self_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    0 ≤ frobeniusInner A A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Directional derivative `(v ⋅ ∇) ϕ` of a scalar field `ϕ : Vec d → ℝ`. -/
def dirDerivScalar {d : ℕ} (v : Vec d) (ϕ : Vec d → ℝ) (x : Vec d) : ℝ := fderiv ℝ ϕ x v
theorem dirDerivScalar_def {d : ℕ} (v : Vec d) (ϕ : Vec d → ℝ) (x : Vec d) :
    dirDerivScalar v ϕ x = fderiv ℝ ϕ x v := rfl
/-- Directional derivative `(v ⋅ ∇) ϕ` equals `⟪∇ϕ, v⟫`. -/
theorem dirDerivScalar_eq_inner_spaceGrad {d : ℕ} (v : Vec d) (ϕ : Vec d → ℝ) (x : Vec d) :
    dirDerivScalar v ϕ x = ⟪spaceGrad ϕ x, v⟫_ℝ := (spaceGrad_inner_eq_fderiv ϕ x v).symm
/-- Directional derivative `(v ⋅ ∇) w` of a vector field `w : Vec d → Vec d`. -/
def dirDerivVec {d : ℕ} (v : Vec d) (w : Vec d → Vec d) (x : Vec d) : Vec d := fderiv ℝ w x v
theorem dirDerivVec_def {d : ℕ} (v : Vec d) (w : Vec d → Vec d) (x : Vec d) :
    dirDerivVec v w x = fderiv ℝ w x v := rfl

/-! ### Ideal, monolithic, and resistive MHD fluxes and systems -/

/-- Maxwell stress tensor `β = -(1 / 2) * ‖B‖² I + B ⊗ B`. -/
def maxwellStress {d : ℕ} (B : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  (-(1 / 2 : ℝ) * ‖B‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) + outerProd B B
theorem maxwellStress_def {d : ℕ} (B : Vec d) : maxwellStress B =
    (-(1 / 2 : ℝ) * ‖B‖ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) + outerProd B B := rfl
theorem maxwellStress_apply {d : ℕ} (B : Vec d) (j i : Fin d) : maxwellStress B j i =
    (-(1 / 2 : ℝ) * ‖B‖ ^ 2) * (if j = i then (1 : ℝ) else 0) + B j * B i := by
  by_cases h : j = i <;> simp [maxwellStress_def, h]
/-- The Maxwell stress tensor `maxwellStress B` is symmetric. -/
theorem maxwellStress_isSymm {d : ℕ} (B : Vec d) : (maxwellStress B).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_; simp [maxwellStress_apply, eq_comm, mul_comm]

/-- Euler mass flux `m`. -/
def mhdEulerMassFlux {d : ℕ} (U : MhdState d) : Vec d := mhdMomentum U
theorem mhdEulerMassFlux_def {d : ℕ} (U : MhdState d) : mhdEulerMassFlux U = mhdMomentum U := rfl
/-- Euler momentum flux `m ⊗ u + p(U) I`. -/
def mhdEulerMomFlux {d : ℕ} (p : MhdState d → ℝ) (U : MhdState d) : Matrix (Fin d) (Fin d) ℝ :=
  outerProd (mhdMomentum U) (mhdVelocity U) + p U • (1 : Matrix (Fin d) (Fin d) ℝ)
theorem mhdEulerMomFlux_def {d : ℕ} (p : MhdState d → ℝ) (U : MhdState d) :
    mhdEulerMomFlux p U =
      outerProd (mhdMomentum U) (mhdVelocity U) + p U • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
/-- Euler total energy flux `(E + p(U)) u`. -/
def mhdEulerEnergyFlux {d : ℕ} (p : MhdState d → ℝ) (U : MhdState d) : Vec d :=
  (mhdTotalEnergy U + p U) • mhdVelocity U
theorem mhdEulerEnergyFlux_def {d : ℕ} (p : MhdState d → ℝ) (U : MhdState d) :
    mhdEulerEnergyFlux p U = (mhdTotalEnergy U + p U) • mhdVelocity U := rfl

/-- Magnetic momentum flux `-β`. -/
def mhdMagMomFlux {d : ℕ} (U : MhdState d) : Matrix (Fin d) (Fin d) ℝ :=
  -maxwellStress (mhdMagnetic U)
theorem mhdMagMomFlux_def {d : ℕ} (U : MhdState d) :
    mhdMagMomFlux U = -maxwellStress (mhdMagnetic U) := rfl
/-- Tensor divergence of the magnetic momentum flux equals `- ∇ ⋅ β`. -/
theorem tensorDiv_mhdMagMomFlux {d : ℕ} (U : Vec d → MhdState d) (x : Vec d) :
    tensorDiv (fun y ↦ mhdMagMomFlux (U y)) x =
      -tensorDiv (fun y ↦ maxwellStress (mhdMagnetic (U y))) x := tensorDiv_neg _ _

/-- Magnetic Poynting energy flux `-β ⋅ u`. -/
def mhdMagEnergyFlux {d : ℕ} (U : MhdState d) : Vec d :=
  WithLp.toLp 2 (-(maxwellStress (mhdMagnetic U) *ᵥ (mhdVelocity U).ofLp))
theorem mhdMagEnergyFlux_def {d : ℕ} (U : MhdState d) : mhdMagEnergyFlux U =
    WithLp.toLp 2 (-(maxwellStress (mhdMagnetic U) *ᵥ (mhdVelocity U).ofLp)) := rfl
theorem mhdMagEnergyFlux_apply {d : ℕ} (U : MhdState d) (i : Fin d) : mhdMagEnergyFlux U i =
    -∑ j : Fin d, maxwellStress (mhdMagnetic U) i j * mhdVelocity U j := rfl

/-- Closed-form Poynting flux `-β ⋅ u = (1 / 2) * ‖B‖² u - ⟪B, u⟫ B`. -/
theorem mhdMagEnergyFlux_eq {d : ℕ} (U : MhdState d) :
    mhdMagEnergyFlux U = ((1 / 2 : ℝ) * ‖mhdMagnetic U‖ ^ 2) • mhdVelocity U -
      ⟪mhdMagnetic U, mhdVelocity U⟫_ℝ • mhdMagnetic U := by
  ext i; rw [mhdMagEnergyFlux_apply]
  simp only [maxwellStress_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, add_mul, Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
    show (if i = i then (1 : ℝ) else 0) = 1 by simp, mul_one,
    Finset.sum_congr rfl (fun j _ ↦ show mhdMagnetic U i * mhdMagnetic U j * mhdVelocity U j =
      mhdMagnetic U i * (mhdVelocity U j * mhdMagnetic U j) by ring), ← Finset.mul_sum]
  ring

/-- Magnetic induction flux `u ⊗ B - B ⊗ u`. -/
def mhdMagBFlux {d : ℕ} (U : MhdState d) : Matrix (Fin d) (Fin d) ℝ :=
  outerProd (mhdVelocity U) (mhdMagnetic U) - outerProd (mhdMagnetic U) (mhdVelocity U)
theorem mhdMagBFlux_def {d : ℕ} (U : MhdState d) : mhdMagBFlux U =
    outerProd (mhdVelocity U) (mhdMagnetic U) - outerProd (mhdMagnetic U) (mhdVelocity U) := rfl

/-- Pointwise conservative monolithic regularized MHD equations together with the divergence-free
magnetic constraint `∇ ⋅ B = 0` on `D`. -/
def IsMonolithicMhdOn {d : ℕ} (p : MhdState d → ℝ) (ε : ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) : Prop :=
  ∀ (t : ℝ) (x : Vec d), (t, x) ∈ D →
    deriv (fun s ↦ mhdDensity (U s x)) t + spaceDiv (fun y ↦ mhdEulerMassFlux (U t y)) x =
      ε * Δ (fun y ↦ mhdDensity (U t y)) x ∧
    deriv (fun s ↦ mhdMomentum (U s x)) t + tensorDiv (fun y ↦ mhdEulerMomFlux p (U t y)) x +
        tensorDiv (fun y ↦ mhdMagMomFlux (U t y)) x = ε • Δ (fun y ↦ mhdMomentum (U t y)) x ∧
    deriv (fun s ↦ mhdTotalEnergy (U s x)) t +
        spaceDiv (fun y ↦ mhdEulerEnergyFlux p (U t y)) x +
        spaceDiv (fun y ↦ mhdMagEnergyFlux (U t y)) x = ε * Δ (fun y ↦ mhdTotalEnergy (U t y)) x ∧
    deriv (fun s ↦ mhdMagnetic (U s x)) t + tensorDiv (fun y ↦ mhdMagBFlux (U t y)) x =
      ε • Δ (fun y ↦ mhdMagnetic (U t y)) x ∧ spaceDiv (fun y ↦ mhdMagnetic (U t y)) x = 0

theorem isMonolithicMhdOn_iff {d : ℕ} (p : MhdState d → ℝ) (ε : ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) :
    IsMonolithicMhdOn p ε U D ↔ ∀ (t : ℝ) (x : Vec d), (t, x) ∈ D →
      deriv (fun s ↦ mhdDensity (U s x)) t + spaceDiv (fun y ↦ mhdEulerMassFlux (U t y)) x =
        ε * Δ (fun y ↦ mhdDensity (U t y)) x ∧
      deriv (fun s ↦ mhdMomentum (U s x)) t + tensorDiv (fun y ↦ mhdEulerMomFlux p (U t y)) x +
          tensorDiv (fun y ↦ mhdMagMomFlux (U t y)) x = ε • Δ (fun y ↦ mhdMomentum (U t y)) x ∧
      deriv (fun s ↦ mhdTotalEnergy (U s x)) t +
          spaceDiv (fun y ↦ mhdEulerEnergyFlux p (U t y)) x +
          spaceDiv (fun y ↦ mhdMagEnergyFlux (U t y)) x =
        ε * Δ (fun y ↦ mhdTotalEnergy (U t y)) x ∧
      deriv (fun s ↦ mhdMagnetic (U s x)) t + tensorDiv (fun y ↦ mhdMagBFlux (U t y)) x =
        ε • Δ (fun y ↦ mhdMagnetic (U t y)) x ∧
      spaceDiv (fun y ↦ mhdMagnetic (U t y)) x = 0 := Iff.rfl

/-- Pointwise conservative ideal MHD system (`ε = 0`) with `∇ ⋅ B = 0` on `D`. -/
def IsIdealMhdOn {d : ℕ} (p : MhdState d → ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) : Prop := IsMonolithicMhdOn p 0 U D
@[simp] theorem isIdealMhdOn_iff {d : ℕ} (p : MhdState d → ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) :
    IsIdealMhdOn p U D ↔ IsMonolithicMhdOn p 0 U D := Iff.rfl

/-- Viscous shear stress tensor `τ = μ (∇u + ∇uᵀ) - λ (∇ ⋅ u) I`. -/
def viscousShearStress {d : ℕ} (μ lam : ℝ) (u : Vec d → Vec d) (x : Vec d) :
    Matrix (Fin d) (Fin d) ℝ :=
  μ • (vecJacobianMat u x + (vecJacobianMat u x)ᵀ) -
    (lam * spaceDiv u x) • (1 : Matrix (Fin d) (Fin d) ℝ)
theorem viscousShearStress_def {d : ℕ} (μ lam : ℝ) (u : Vec d → Vec d) (x : Vec d) :
    viscousShearStress μ lam u x = μ • (vecJacobianMat u x + (vecJacobianMat u x)ᵀ) -
      (lam * spaceDiv u x) • (1 : Matrix (Fin d) (Fin d) ℝ) := rfl
/-- The viscous shear stress tensor `viscousShearStress μ lam u x` is symmetric. -/
theorem viscousShearStress_isSymm {d : ℕ} (μ lam : ℝ) (u : Vec d → Vec d) (x : Vec d) :
    (viscousShearStress μ lam u x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  by_cases hij : j = i
  · subst hij; simp [viscousShearStress_def]
  · simp only [viscousShearStress_def, Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    rw [show (if i = j then (1 : ℝ) else 0) = 0 by simp [Ne.symm hij],
      show (if j = i then (1 : ℝ) else 0) = 0 by simp [hij]]
    ring

/-- Resistive magnetic diffusion flux `η (∇B - ∇Bᵀ)`. -/
def resistiveBFlux {d : ℕ} (η : ℝ) (B : Vec d → Vec d) (x : Vec d) :
    Matrix (Fin d) (Fin d) ℝ := η • (vecJacobianMat B x - (vecJacobianMat B x)ᵀ)
theorem resistiveBFlux_def {d : ℕ} (η : ℝ) (B : Vec d → Vec d) (x : Vec d) :
    resistiveBFlux η B x = η • (vecJacobianMat B x - (vecJacobianMat B x)ᵀ) := rfl

/-- Resistive MHD energy diffusion flux `u ⋅ τ + κ ∇T + η B ⋅ (∇B - ∇Bᵀ)`. -/
def resistiveEnergyFlux {d : ℕ} (κ μ lam η : ℝ) (T : MhdState d → ℝ)
    (U : Vec d → MhdState d) (x : Vec d) : Vec d :=
  WithLp.toLp 2 (viscousShearStress μ lam (fun y ↦ mhdVelocity (U y)) x *ᵥ
      (mhdVelocity (U x)).ofLp) + κ • spaceGrad (fun y ↦ T (U y)) x +
    WithLp.toLp 2 (resistiveBFlux η (fun y ↦ mhdMagnetic (U y)) x *ᵥ (mhdMagnetic (U x)).ofLp)
theorem resistiveEnergyFlux_def {d : ℕ} (κ μ lam η : ℝ) (T : MhdState d → ℝ)
    (U : Vec d → MhdState d) (x : Vec d) :
    resistiveEnergyFlux κ μ lam η T U x =
      WithLp.toLp 2 (viscousShearStress μ lam (fun y ↦ mhdVelocity (U y)) x *ᵥ
          (mhdVelocity (U x)).ofLp) + κ • spaceGrad (fun y ↦ T (U y)) x +
        WithLp.toLp 2 (resistiveBFlux η (fun y ↦ mhdMagnetic (U y)) x *ᵥ
          (mhdMagnetic (U x)).ofLp) := rfl

/-- Pointwise conservative resistive MHD PDEs with zero mass diffusion on `D`. -/
def IsResistiveMhdOn {d : ℕ} (κ μ lam η : ℝ) (p T : MhdState d → ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) : Prop :=
  ∀ (t : ℝ) (x : Vec d), (t, x) ∈ D →
    deriv (fun s ↦ mhdDensity (U s x)) t + spaceDiv (fun y ↦ mhdEulerMassFlux (U t y)) x = 0 ∧
    deriv (fun s ↦ mhdMomentum (U s x)) t + tensorDiv (fun y ↦ mhdEulerMomFlux p (U t y)) x +
        tensorDiv (fun y ↦ mhdMagMomFlux (U t y)) x =
      tensorDiv (fun y ↦ viscousShearStress μ lam (fun z ↦ mhdVelocity (U t z)) y) x ∧
    deriv (fun s ↦ mhdTotalEnergy (U s x)) t +
        spaceDiv (fun y ↦ mhdEulerEnergyFlux p (U t y)) x +
        spaceDiv (fun y ↦ mhdMagEnergyFlux (U t y)) x =
      spaceDiv (fun y ↦ resistiveEnergyFlux κ μ lam η T (U t) y) x ∧
    deriv (fun s ↦ mhdMagnetic (U s x)) t + tensorDiv (fun y ↦ mhdMagBFlux (U t y)) x =
      tensorDiv (fun y ↦ resistiveBFlux η (fun z ↦ mhdMagnetic (U t z)) y) x ∧
    spaceDiv (fun y ↦ mhdMagnetic (U t y)) x = 0

theorem isResistiveMhdOn_iff {d : ℕ} (κ μ lam η : ℝ) (p T : MhdState d → ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) :
    IsResistiveMhdOn κ μ lam η p T U D ↔ ∀ (t : ℝ) (x : Vec d), (t, x) ∈ D →
      deriv (fun s ↦ mhdDensity (U s x)) t + spaceDiv (fun y ↦ mhdEulerMassFlux (U t y)) x = 0 ∧
      deriv (fun s ↦ mhdMomentum (U s x)) t + tensorDiv (fun y ↦ mhdEulerMomFlux p (U t y)) x +
          tensorDiv (fun y ↦ mhdMagMomFlux (U t y)) x =
        tensorDiv (fun y ↦ viscousShearStress μ lam (fun z ↦ mhdVelocity (U t z)) y) x ∧
      deriv (fun s ↦ mhdTotalEnergy (U s x)) t +
          spaceDiv (fun y ↦ mhdEulerEnergyFlux p (U t y)) x +
          spaceDiv (fun y ↦ mhdMagEnergyFlux (U t y)) x =
        spaceDiv (fun y ↦ resistiveEnergyFlux κ μ lam η T (U t) y) x ∧
      deriv (fun s ↦ mhdMagnetic (U s x)) t + tensorDiv (fun y ↦ mhdMagBFlux (U t y)) x =
        tensorDiv (fun y ↦ resistiveBFlux η (fun z ↦ mhdMagnetic (U t z)) y) x ∧
      spaceDiv (fun y ↦ mhdMagnetic (U t y)) x = 0 := Iff.rfl

/-- Resistive MHD with all transport coefficients `κ = μ = λ = η = 0` coincides with ideal MHD. -/
theorem isResistiveMhdOn_zero_iff {d : ℕ} (p T : MhdState d → ℝ)
    (U : ℝ → Vec d → MhdState d) (D : Set (ℝ × Vec d)) :
    IsResistiveMhdOn 0 0 0 0 p T U D ↔ IsIdealMhdOn p U D := by
  have hτ : ∀ t, (fun y ↦ viscousShearStress (0 : ℝ) 0 (fun z ↦ mhdVelocity (U t z)) y) =
      fun _ ↦ 0 := fun t ↦ by ext y j i; simp [viscousShearStress_def]
  have hB : ∀ t, (fun y ↦ resistiveBFlux (0 : ℝ) (fun z ↦ mhdMagnetic (U t z)) y) =
      fun _ ↦ 0 := fun t ↦ by ext y j i; simp [resistiveBFlux_def]
  have hE : ∀ t, (fun y ↦ resistiveEnergyFlux (0 : ℝ) 0 0 0 T (U t) y) =
      fun _ ↦ 0 := fun t ↦ by ext y i; simp [resistiveEnergyFlux_def, hτ t, hB t]
  simp only [isResistiveMhdOn_iff, isIdealMhdOn_iff, isMonolithicMhdOn_iff, hτ, hB, hE,
    tensorDiv_const, spaceDiv_const, zero_mul, zero_smul]

/-! ### Concrete non-vacuity witnesses -/

/-- Any spatially and temporally uniform MHD state solves `IsMonolithicMhdOn` for every pressure
law `p`, viscosity `ε`, and domain `D`. -/
theorem constMhdState_isMonolithicMhdOn {d : ℕ} (p : MhdState d → ℝ) (ε : ℝ)
    (U₀ : MhdState d) (D : Set (ℝ × Vec d)) : IsMonolithicMhdOn p ε (fun _ _ ↦ U₀) D := by
  intro t x _; simp [deriv_const, spaceDiv_const, tensorDiv_const]

/-- Stationary divergence-free linear magnetic shear state `(1, 0, 2, x₁ e₀)` for `d ≥ 2`. -/
def linearShearMagnetic (d : ℕ) (hd : 2 ≤ d) (x : Vec d) : MhdState d :=
  (1, 0, 2, x ⟨1, by omega⟩ • basisVec ⟨0, by omega⟩)

/-- The linear magnetic shear state is spatially non-constant for `d ≥ 2`. -/
theorem linearShearMagnetic_ne (d : ℕ) (hd : 2 ≤ d) :
    linearShearMagnetic d hd (basisVec ⟨1, by omega⟩) ≠ linearShearMagnetic d hd 0 := by
  intro hEq
  have hcmp := congrArg (fun S : MhdState d ↦ mhdMagnetic S ⟨0, by omega⟩) hEq
  simp [linearShearMagnetic] at hcmp

/-- On the strip `|x₁| < 1`, the linear magnetic shear state lies in `mhdAdmissibleSet d`. -/
theorem linearShearMagnetic_mem_admissibleSet (d : ℕ) (hd : 2 ≤ d) (x : Vec d)
    (hx : |x ⟨1, by omega⟩| < 1) : linearShearMagnetic d hd x ∈ mhdAdmissibleSet d := by
  rw [mem_mhdAdmissibleSet_iff_sq_lt]; refine ⟨by simp [linearShearMagnetic], ?_⟩
  have hbasis : ‖basisVec (⟨0, by omega⟩ : Fin d)‖ = 1 := by simp [basisVec]
  have hB : ‖mhdMagnetic (linearShearMagnetic d hd x)‖ ^ 2 = (x ⟨1, by omega⟩) ^ 2 := by
    simp [linearShearMagnetic, norm_smul, Real.norm_eq_abs, hbasis]
  have hsq : (x ⟨1, by omega⟩) ^ 2 < 1 := by
    nlinarith [sq_abs (x ⟨1, by omega⟩), abs_nonneg (x ⟨1, by omega⟩)]
  rw [hB]
  simp only [linearShearMagnetic, mhdDensity_mk, mhdMomentum_mk, mhdTotalEnergy_mk, norm_zero,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, one_mul]
  linarith

private lemma linearShearMagnetic_B_eq {d : ℕ} (hd : 2 ≤ d) :
    (fun y ↦ mhdMagnetic (linearShearMagnetic d hd y)) =
      ((PiLp.proj 2 (fun _ : Fin d ↦ ℝ) ⟨1, by omega⟩).smulRight (basisVec ⟨0, by omega⟩) :
        Vec d →L[ℝ] Vec d) := by ext y i; simp [linearShearMagnetic]

/-- The linear magnetic shear field has zero spatial divergence everywhere. -/
theorem linearShearMagnetic_div_zero (d : ℕ) (hd : 2 ≤ d) (x : Vec d) :
    spaceDiv (fun y ↦ mhdMagnetic (linearShearMagnetic d hd y)) x = 0 := by
  let L : Vec d →L[ℝ] Vec d :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) ⟨1, by omega⟩).smulRight (basisVec ⟨0, by omega⟩)
  rw [linearShearMagnetic_B_eq hd, spaceDiv_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [fderiv_coord_apply L.differentiableAt i, L.fderiv]
  by_cases h1 : (⟨1, by omega⟩ : Fin d) = i
  · have h01 : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := fun h ↦ by cases h
    simp [L, ← h1, h01.symm]
  · simp [L, h1]

/-- Under the `γ = 2` ideal gas pressure `mhdIdealGasPressure 2`, the stationary divergence-free
linear magnetic shear state solves `IsMonolithicMhdOn` globally for every viscosity `ε`. -/
theorem linearShearMagnetic_isMonolithicMhdOn (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) :
    IsMonolithicMhdOn (mhdIdealGasPressure 2) ε
      (fun _ x ↦ linearShearMagnetic d hd x) Set.univ := by
  intro t x _
  let B : Vec d → Vec d := fun y ↦ mhdMagnetic (linearShearMagnetic d hd y)
  let L : Vec d →L[ℝ] Vec d :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) ⟨1, by omega⟩).smulRight (basisVec ⟨0, by omega⟩)
  have hBL : B = L := linearShearMagnetic_B_eq hd
  have hBdiff : DifferentiableAt ℝ B x := hBL ▸ L.differentiableAt
  have hnorm_diff : DifferentiableAt ℝ (fun y ↦ ‖B y‖ ^ 2) x := by
    rw [show (fun y ↦ ‖B y‖ ^ 2) = fun y ↦ ⟪B y, B y⟫_ℝ from
      funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
    exact hBdiff.inner ℝ hBdiff
  have hp : ∀ y, mhdIdealGasPressure 2 (linearShearMagnetic d hd y) =
      2 - (1 / 2 : ℝ) * ‖B y‖ ^ 2 := fun y ↦ by
    rw [mhdIdealGasPressure_def, mhdDensity_mul_specificInternalEnergy_eq (by
      simp [linearShearMagnetic])]
    simp only [linearShearMagnetic, mhdTotalEnergy_mk, mhdMomentum_mk, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, sub_zero,
      mhdDensity_mk, mhdMagnetic_mk, B]
    ring
  have hmom_flux : (fun y ↦ mhdEulerMomFlux (mhdIdealGasPressure 2) (linearShearMagnetic d hd y) +
      mhdMagMomFlux (linearShearMagnetic d hd y)) =
      fun y ↦ (2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - outerProd (B y) (B y) := by
    ext y j i
    rw [Matrix.add_apply, mhdEulerMomFlux_def, mhdMagMomFlux_def, maxwellStress_def, hp y]
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, linearShearMagnetic, mhdMomentum_mk, mhdVelocity_mk,
      smul_zero, PiLp.zero_apply, outerProd_apply, mhdMagnetic_mk, B]
    ring
  have hmom_diff1 : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦
      mhdEulerMomFlux (mhdIdealGasPressure 2) (linearShearMagnetic d hd y) j i) x := fun j i ↦ by
    simp_rw [mhdEulerMomFlux_def, hp]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      linearShearMagnetic, mhdMomentum_mk, mhdVelocity_mk, smul_zero, PiLp.zero_apply,
      outerProd_apply, zero_mul, zero_add]
    exact ((differentiableAt_const _).sub ((differentiableAt_const _).mul hnorm_diff)).mul
      (differentiableAt_const _)
  have hmom_diff2 : ∀ j i : Fin d, DifferentiableAt ℝ
      (fun y ↦ mhdMagMomFlux (linearShearMagnetic d hd y) j i) x := fun j i ↦ by
    simp only [mhdMagMomFlux_def, maxwellStress_def, Matrix.neg_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, outerProd_apply, smul_eq_mul]
    exact (((differentiableAt_const _).mul hnorm_diff).mul (differentiableAt_const _) |>.add
      ((differentiableAt_vec_coord hBdiff j).mul (differentiableAt_vec_coord hBdiff i))).neg
  have hdiv_outer : tensorDiv (fun y ↦ outerProd (B y) (B y)) x = 0 := by
    rw [tensorDiv_outerProd hBdiff hBdiff, linearShearMagnetic_div_zero d hd x, zero_smul, zero_add,
      show fderiv ℝ B x = L from hBL ▸ L.fderiv]
    ext i; have h01 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ := fun h ↦ by cases h
    simp [L, B, linearShearMagnetic, h01]
  have hLapB : Δ (fun y ↦ mhdMagnetic (linearShearMagnetic d hd y)) x = 0 := by
    rw [linearShearMagnetic_B_eq hd, TauCeti.laplacian_eq_traceL,
      show fderiv ℝ (⇑L) = fun _ ↦ L from funext fun _ ↦ L.fderiv, fderiv_const_apply, map_zero]
  refine ⟨?_, ?_, ?_, ?_, linearShearMagnetic_div_zero d hd x⟩
  · simp [mhdEulerMassFlux_def, linearShearMagnetic, deriv_const, spaceDiv_const]
  · have h2d : ∀ j i : Fin d, DifferentiableAt ℝ
        (fun _ : Vec d ↦ ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) j i) x :=
      fun _ _ ↦ differentiableAt_const _
    have hBBd : ∀ j i : Fin d, DifferentiableAt ℝ (fun y ↦ outerProd (B y) (B y) j i) x :=
      fun j i ↦ (differentiableAt_vec_coord hBdiff j).mul (differentiableAt_vec_coord hBdiff i)
    rw [show (fun _ : ℝ ↦ mhdMomentum (linearShearMagnetic d hd x)) = fun _ ↦ (0 : Vec d) from rfl,
      deriv_const, zero_add,
      show (fun y ↦ mhdMomentum (linearShearMagnetic d hd y)) = fun _ ↦ (0 : Vec d) from rfl,
      laplacian_const, Pi.zero_apply, smul_zero, ← tensorDiv_add hmom_diff1 hmom_diff2, hmom_flux,
      tensorDiv_sub h2d hBBd, tensorDiv_const, hdiv_outer, sub_zero]
  · simp [mhdEulerEnergyFlux_def, mhdMagEnergyFlux_def, linearShearMagnetic, deriv_const,
      spaceDiv_const]
  · simp only [deriv_const, zero_add, hLapB, smul_zero]
    rw [show (fun y ↦ mhdMagBFlux (linearShearMagnetic d hd y)) = fun _ ↦ 0 from by
      ext y j i; simp [mhdMagBFlux_def, linearShearMagnetic], tensorDiv_const]

end Papers.arxiv_2206_09568
