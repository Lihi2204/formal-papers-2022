module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Samuel, "Born-Oppenheimer and the
   Geometry of Ray Space", arXiv:2208.03001 (v2), https://arxiv.org/abs/2208.03001v2, DOI:
   https://doi.org/10.1088/1751-8121/aca63b. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRangeTwo
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Basic.Real.Basic

/-!
# Core Definitions for "Born-Oppenheimer and the Geometry of Ray Space"

This module defines the shared mathematical objects used throughout the formalization of
Joseph Samuel, *Born-Oppenheimer and the Geometry of Ray Space: an application to cold atoms*
(`arXiv:2208.03001v2`), built on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:
spin-1/2 basis vectors and projectors, Pauli Hamiltonians, Bloch vectors and density matrices,
spatial partial derivatives, Born-Oppenheimer gauge potentials and scalar potentials, Fubini-Study
metrics, the multi-level quantum geometric tensor, and the static wire-array magnetic fields.

## Main declarations

* `Papers.arxiv_2208_03001.ketPlus`, `ketMinus`, `projPlus`, `projMinus`: global spin-1/2 frame.
* `Papers.arxiv_2208_03001.ketBra`: rank-one matrix `|u⟩⟨v|`.
* `Papers.arxiv_2208_03001.blochVec`, `blochDensityMatrix`: Bloch vector and `(I + n̂ · σ) / 2`.
* `Papers.arxiv_2208_03001.pauliHam`, `dynPotential`: fast Hamiltonian `-μ B · σ` and `-μ ‖B‖`.
* `Papers.arxiv_2208_03001.partialDeriv`, `matrixPartialDeriv`, `unitaryGaugeField`,
  `covariantDeriv`, `berryConnection`, `berryCurvatureFromConn`, `geomScalarPotential`,
  `geomScalarPotentialBloch`.
* `Papers.arxiv_2208_03001.fubiniStudyHerm`, `fubiniStudyMetric`, `densityMetric`,
  `quantumGeometricTensor`, `pmapApply`, `hilbertFubiniStudyHerm`, `hilbertFubiniStudyMetric`,
  `hilbertBerryConnection`, `hilbertGeomScalarPotential`, `quantumGeometricTensorHilbert`.
* `Papers.arxiv_2208_03001.waveguideField`, `cubeTrapField`: circular wire-array waveguide and
  12-wire cube trap magnetic fields.

## Source correspondence

Corresponds to notation and definitions in Sections 1–7 of `mainclean.tex` (`arXiv:2208.03001v2`).

## Formalization Notes

None in `Defs.lean`; compiled-source discrepancies are documented in `README.md#formalization-notes`
and proved in
downstream modules.
-/

public section

namespace Papers.arxiv_2208_03001

open Matrix Complex
open scoped ComplexConjugate InnerProductSpace

section SpinBasis

/-- The global spin-up basis vector `|+⟩ = (1, 0)^T` in `ℂ²`. -/
noncomputable def ketPlus : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℂ 0

/-- The global spin-down basis vector `|-⟩ = (0, 1)^T` in `ℂ²`. -/
noncomputable def ketMinus : EuclideanSpace ℂ (Fin 2) :=
  EuclideanSpace.basisFun (Fin 2) ℂ 1

theorem ketPlus_def : ketPlus = EuclideanSpace.basisFun (Fin 2) ℂ 0 := by rfl

theorem ketMinus_def : ketMinus = EuclideanSpace.basisFun (Fin 2) ℂ 1 := by rfl

@[simp]
theorem ketPlus_apply (i : Fin 2) : ketPlus i = if i = 0 then 1 else 0 := by
  fin_cases i <;> simp [ketPlus_def, EuclideanSpace.basisFun_apply]

@[simp]
theorem ketMinus_apply (i : Fin 2) : ketMinus i = if i = 1 then 1 else 0 := by
  fin_cases i <;> simp [ketMinus_def, EuclideanSpace.basisFun_apply]

@[simp]
theorem norm_ketPlus : ‖ketPlus‖ = 1 := by
  simp [ketPlus_def]

@[simp]
theorem norm_ketMinus : ‖ketMinus‖ = 1 := by
  simp [ketMinus_def]

@[simp]
theorem inner_ketPlus_ketMinus : ⟪ketPlus, ketMinus⟫_ℂ = 0 := by
  simpa [ketPlus_def, ketMinus_def] using
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)

@[simp]
theorem inner_ketMinus_ketPlus : ⟪ketMinus, ketPlus⟫_ℂ = 0 := by
  simpa [ketPlus_def, ketMinus_def] using
    (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal.2 (by decide : (1 : Fin 2) ≠ 0)

/-- The rank-one operator `|u⟩⟨v|` on `ℂ^n` represented as an `n × n` complex matrix. -/
def ketBra {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦ u i * star (v j)

theorem ketBra_def {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) :
    ketBra u v = Matrix.of fun i j ↦ u i * star (v j) := by rfl

@[simp]
theorem ketBra_apply {n : ℕ} (u v : EuclideanSpace ℂ (Fin n)) (i j : Fin n) :
    ketBra u v i j = u i * star (v j) := by rfl

/-- The one-dimensional orthogonal projector `P⁺ = |+⟩⟨+|` onto the spin-up subspace. -/
noncomputable def projPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  ketBra ketPlus ketPlus

/-- The complementary orthogonal projector `P⁻ = I - P⁺ = |-⟩⟨-|`. -/
noncomputable def projMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  ketBra ketMinus ketMinus

theorem projPlus_def : projPlus = ketBra ketPlus ketPlus := by rfl

theorem projMinus_def : projMinus = ketBra ketMinus ketMinus := by rfl

@[simp]
theorem projPlus_apply (i j : Fin 2) :
    projPlus i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projPlus_def]

@[simp]
theorem projMinus_apply (i j : Fin 2) :
    projMinus i j = if i = 1 ∧ j = 1 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [projMinus_def]

/-- The first Pauli matrix `σ₁ = [[0, 1], [1, 0]]`. -/
noncomputable def sigma1 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![1, 0, 0]

/-- The second Pauli matrix `σ₂ = [[0, -i], [i, 0]]`. -/
noncomputable def sigma2 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 1, 0]

/-- The third Pauli matrix `σ₃ = [[1, 0], [0, -1]]`. -/
noncomputable def sigma3 : Matrix (Fin 2) (Fin 2) ℂ := TauCeti.pauli ![0, 0, 1]

theorem sigma1_def : sigma1 = TauCeti.pauli ![1, 0, 0] := by rfl
theorem sigma2_def : sigma2 = TauCeti.pauli ![0, 1, 0] := by rfl
theorem sigma3_def : sigma3 = TauCeti.pauli ![0, 0, 1] := by rfl

@[simp]
theorem sigma1_apply (i j : Fin 2) :
    sigma1 i j = !![(0 : ℂ), 1; 1, 0] i j := by
  fin_cases i <;> fin_cases j <;> simp [sigma1_def, TauCeti.pauli_apply]

@[simp]
theorem sigma2_apply (i j : Fin 2) :
    sigma2 i j = !![(0 : ℂ), -I; I, 0] i j := by
  fin_cases i <;> fin_cases j <;> simp [sigma2_def, TauCeti.pauli_apply]

@[simp]
theorem sigma3_apply (i j : Fin 2) :
    sigma3 i j = !![(1 : ℂ), 0; 0, -1] i j := by
  fin_cases i <;> fin_cases j <;> simp [sigma3_def, TauCeti.pauli_apply]

end SpinBasis

section BlochAndHamiltonian

/-- The Bloch vector `(2 Re(u₀* u₁), 2 Im(u₀* u₁), |u₀|² - |u₁|²)` in `(x, y, z)` Pauli
coordinates, obtained by cyclic index reindexing of `Matrix.blochMap`. -/
noncomputable def blochVec (u : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * (star (u 0) * u 1).re, 2 * (star (u 0) * u 1).im, ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2]

theorem blochVec_def (u : EuclideanSpace ℂ (Fin 2)) :
    blochVec u =
      !₂[2 * (star (u 0) * u 1).re, 2 * (star (u 0) * u 1).im, ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2] := by
  rfl

@[simp]
theorem blochVec_apply_zero (u : EuclideanSpace ℂ (Fin 2)) :
    blochVec u 0 = 2 * (star (u 0) * u 1).re := by rfl

@[simp]
theorem blochVec_apply_one (u : EuclideanSpace ℂ (Fin 2)) :
    blochVec u 1 = 2 * (star (u 0) * u 1).im := by rfl

@[simp]
theorem blochVec_apply_two (u : EuclideanSpace ℂ (Fin 2)) :
    blochVec u 2 = ‖u 0‖ ^ 2 - ‖u 1‖ ^ 2 := by rfl

/-- Exact bridge between `blochVec` (Pauli `(σ₁, σ₂, σ₃)` order) and `Matrix.blochMap`. -/
theorem blochVec_eq_blochMap_perm (u : EuclideanSpace ℂ (Fin 2)) :
    blochVec u 0 = Matrix.blochMap u 1 ∧
    blochVec u 1 = Matrix.blochMap u 2 ∧
    blochVec u 2 = Matrix.blochMap u 0 := by
  simp [blochVec_def, Matrix.blochMap_def]

/-- The spin-1/2 density matrix `ρ(n̂) = (I + n̂ · σ) / 2` corresponding to Bloch vector `n̂`. -/
noncomputable def blochDensityMatrix (nvec : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℂ)) • (1 + TauCeti.pauli nvec)

theorem blochDensityMatrix_def (nvec : EuclideanSpace ℝ (Fin 3)) :
    blochDensityMatrix nvec = ((1 / 2 : ℂ)) • (1 + TauCeti.pauli nvec) := by rfl

@[simp]
theorem blochDensityMatrix_apply (nvec : EuclideanSpace ℝ (Fin 3)) (i j : Fin 2) :
    blochDensityMatrix nvec i j =
      (1 / 2 : ℂ) * ((1 : Matrix (Fin 2) (Fin 2) ℂ) i j + TauCeti.pauli nvec i j) := by
  simp [blochDensityMatrix_def]

/-- The unit direction vector `B̂ = B / ‖B‖` of a magnetic field vector `B ∈ ℝ³`. -/
noncomputable def unitVec (B : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  ‖B‖⁻¹ • B

theorem unitVec_def (B : EuclideanSpace ℝ (Fin 3)) : unitVec B = ‖B‖⁻¹ • B := by rfl

@[simp]
theorem unitVec_apply (B : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    unitVec B i = ‖B‖⁻¹ * B i := by rfl

/-- The fast spin-1/2 Hamiltonian `H_f(R) = -μ B(R) · σ` in `M₂(ℂ)`. -/
noncomputable def pauliHam {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((-μ : ℝ) : ℂ) • TauCeti.pauli (B R)

theorem pauliHam_def {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) :
    pauliHam μ B R = ((-μ : ℝ) : ℂ) • TauCeti.pauli (B R) := by rfl

@[simp]
theorem pauliHam_apply {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) (i j : Fin 2) :
    pauliHam μ B R i j = ((-μ : ℝ) : ℂ) * TauCeti.pauli (B R) i j := by rfl

/-- The dynamical scalar potential `V_dyn(R) = -μ ‖B(R)‖`. -/
noncomputable def dynPotential {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -μ * ‖B R‖

theorem dynPotential_def {d : ℕ} (μ : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) :
    dynPotential μ B R = -μ * ‖B R‖ := by rfl

end BlochAndHamiltonian

section CalculusAndGauge

/-- The `i`-th partial derivative `∇ᵢ f(R)` of a map on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def partialDeriv {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (R : EuclideanSpace ℝ (Fin d)) : F :=
  fderiv ℝ f R (EuclideanSpace.basisFun (Fin d) ℝ i)

theorem partialDeriv_def {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin d) (f : EuclideanSpace ℝ (Fin d) → F) (R : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i f R = fderiv ℝ f R (EuclideanSpace.basisFun (Fin d) ℝ i) := by rfl

/-- The entrywise `i`-th partial derivative `∂ᵢ A(R)` of a matrix-valued map
`A : ℝ^d → M_{m×n}(ℂ)`. -/
noncomputable def matrixPartialDeriv {d m n : ℕ}
    (i : Fin d) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ)
    (R : EuclideanSpace ℝ (Fin d)) : Matrix (Fin m) (Fin n) ℂ :=
  Matrix.of fun a b ↦ partialDeriv i (fun x ↦ A x a b) R

theorem matrixPartialDeriv_def {d m n : ℕ}
    (i : Fin d) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ)
    (R : EuclideanSpace ℝ (Fin d)) :
    matrixPartialDeriv i A R = Matrix.of fun a b ↦ partialDeriv i (fun x ↦ A x a b) R := by rfl

@[simp]
theorem matrixPartialDeriv_apply {d m n : ℕ}
    (i : Fin d) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin m) (Fin n) ℂ)
    (R : EuclideanSpace ℝ (Fin d)) (a : Fin m) (b : Fin n) :
    matrixPartialDeriv i A R a b = partialDeriv i (fun x ↦ A x a b) R := by rfl

/-- The induced `U(n)` gauge connection `ωᵢ(R) = U(R)ᴴ ∂ᵢ U(R)`. -/
noncomputable def unitaryGaugeField {d n : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin d) (R : EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin n) ℂ :=
  (U R)ᴴ * matrixPartialDeriv i U R

theorem unitaryGaugeField_def {d n : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    unitaryGaugeField U i R = (U R)ᴴ * matrixPartialDeriv i U R := by rfl

/-- The covariant derivative `𝒟ᵢ Φ(R) = ∂ᵢ Φ(R) + ωᵢ(R) Φ(R)`. -/
noncomputable def covariantDeriv {d n : ℕ}
    (ω : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n))
    (R : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℂ (Fin n) :=
  partialDeriv i Φ R + (ω i R).toEuclideanLin (Φ R)

theorem covariantDeriv_def {d n : ℕ}
    (ω : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin d) (Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n))
    (R : EuclideanSpace ℝ (Fin d)) :
    covariantDeriv ω i Φ R = partialDeriv i Φ R + (ω i R).toEuclideanLin (Φ R) := by rfl

/-- The Berry connection `Aᵢ(R) = ⟨e(R) | ∂ᵢ e(R)⟩`. -/
noncomputable def berryConnection {d n : ℕ}
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n))
    (i : Fin d) (R : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ⟪e R, partialDeriv i e R⟫_ℂ

theorem berryConnection_def {d n : ℕ}
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n))
    (i : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    berryConnection e i R = ⟪e R, partialDeriv i e R⟫_ℂ := by rfl

/-- The Berry curvature 2-form components `Fᵢⱼ = ∂ᵢ Aⱼ - ∂ⱼ Aᵢ`. -/
noncomputable def berryCurvatureFromConn {d : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) : ℂ :=
  partialDeriv i (A j) R - partialDeriv j (A i) R

theorem berryCurvatureFromConn_def {d : ℕ}
    (A : Fin d → EuclideanSpace ℝ (Fin d) → ℂ)
    (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    berryCurvatureFromConn A i j R = partialDeriv i (A j) R - partialDeriv j (A i) R := by rfl

/-- The geometric scalar potential `V_geom(R) = c ∑ᵢ (‖∂ᵢ e(R)‖² - ‖⟨e(R) | ∂ᵢ e(R)⟩‖²)`,
where `c = ħ² / (2m)`. -/
noncomputable def geomScalarPotential {d n : ℕ} (coeff : ℝ)
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n))
    (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coeff * ∑ i : Fin d, (‖partialDeriv i e R‖ ^ 2 - ‖⟪e R, partialDeriv i e R⟫_ℂ‖ ^ 2)

theorem geomScalarPotential_def {d n : ℕ} (coeff : ℝ)
    (e : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin n))
    (R : EuclideanSpace ℝ (Fin d)) :
    geomScalarPotential coeff e R =
      coeff * ∑ i : Fin d, (‖partialDeriv i e R‖ ^ 2 - ‖⟪e R, partialDeriv i e R⟫_ℂ‖ ^ 2) := by
  rfl

/-- The Bloch-sphere expression for the geometric scalar potential:
`V_geom(R) = (c / 4) ∑ᵢ ‖∂ᵢ B̂(R)‖²`. -/
noncomputable def geomScalarPotentialBloch {d : ℕ} (coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (coeff / 4) * ∑ i : Fin d, ‖partialDeriv i (fun x ↦ unitVec (B x)) R‖ ^ 2

theorem geomScalarPotentialBloch_def {d : ℕ} (coeff : ℝ)
    (B : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin 3))
    (R : EuclideanSpace ℝ (Fin d)) :
    geomScalarPotentialBloch coeff B R =
      (coeff / 4) * ∑ i : Fin d, ‖partialDeriv i (fun x ↦ unitVec (B x)) R‖ ^ 2 := by
  rfl

end CalculusAndGauge

section RaySpaceAndGeometricTensor

/-- The complex Hermitian Fubini-Study form at a unit state `ψ`:
`⟨δ₁ | δ₂⟩ - ⟨δ₁ | ψ⟩ ⟨ψ | δ₂⟩`. -/
noncomputable def fubiniStudyHerm {n : ℕ} (ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)) : ℂ :=
  ⟪δ₁, δ₂⟫_ℂ - ⟪δ₁, ψ⟫_ℂ * ⟪ψ, δ₂⟫_ℂ

theorem fubiniStudyHerm_def {n : ℕ} (ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyHerm ψ δ₁ δ₂ = ⟪δ₁, δ₂⟫_ℂ - ⟪δ₁, ψ⟫_ℂ * ⟪ψ, δ₂⟫_ℂ := by rfl

/-- The Riemannian Fubini-Study metric `Re(⟨δ₁ | δ₂⟩ - ⟨δ₁ | ψ⟩ ⟨ψ | δ₂⟩)`. -/
noncomputable def fubiniStudyMetric {n : ℕ} (ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)) : ℝ :=
  (fubiniStudyHerm ψ δ₁ δ₂).re

theorem fubiniStudyMetric_def {n : ℕ} (ψ δ₁ δ₂ : EuclideanSpace ℂ (Fin n)) :
    fubiniStudyMetric ψ δ₁ δ₂ = (fubiniStudyHerm ψ δ₁ δ₂).re := by rfl

/-- The density-matrix trace metric `(1 / 2) Re Tr(ρ̇₁ ρ̇₂)`. -/
noncomputable def densityMetric {n : ℕ} (ρ₁ ρ₂ : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ((1 / 2 : ℂ) * (ρ₁ * ρ₂).trace).re

theorem densityMetric_def {n : ℕ} (ρ₁ ρ₂ : Matrix (Fin n) (Fin n) ℂ) :
    densityMetric ρ₁ ρ₂ = ((1 / 2 : ℂ) * (ρ₁ * ρ₂).trace).re := by rfl

/-- The multi-level quantum geometric tensor (Section 6, Eq. (36)):
`𝒱ᵢⱼ(R) = ∑_{m ≠ n} ⟨eₙ | ∂ᵢ H_f | eₘ⟩ ⟨eₘ | ∂ⱼ H_f | eₙ⟩ / (λₙ - λₘ)²`. -/
noncomputable def quantumGeometricTensor {d N : ℕ}
    (e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N))
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : Fin N) (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ m ∈ Finset.univ.erase n,
    (⟪e n R, (matrixPartialDeriv i H R).toEuclideanLin (e m R)⟫_ℂ *
      ⟪e m R, (matrixPartialDeriv j H R).toEuclideanLin (e n R)⟫_ℂ) /
    (((lam n R - lam m R : ℝ) : ℂ) ^ 2)

theorem quantumGeometricTensor_def {d N : ℕ}
    (e : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℂ (Fin N))
    (H : EuclideanSpace ℝ (Fin d) → Matrix (Fin N) (Fin N) ℂ)
    (lam : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : Fin N) (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    quantumGeometricTensor e H lam n i j R =
      ∑ m ∈ Finset.univ.erase n,
        (⟪e n R, (matrixPartialDeriv i H R).toEuclideanLin (e m R)⟫_ℂ *
          ⟪e m R, (matrixPartialDeriv j H R).toEuclideanLin (e n R)⟫_ℂ) /
        (((lam n R - lam m R : ℝ) : ℂ) ^ 2) := by rfl

/-- Totalized evaluation of an unbounded partially defined operator `T : ℋ →ₗ.[ℂ] ℋ` on `u : ℋ`,
returning `T ⟨u, h⟩` when `u ∈ T.domain` and `0` otherwise. -/
noncomputable def pmapApply {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (T : ℋ →ₗ.[ℂ] ℋ) (u : ℋ) : ℋ := by
  classical exact if h : u ∈ T.domain then T ⟨u, h⟩ else 0

theorem pmapApply_def {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    (T : ℋ →ₗ.[ℂ] ℋ) (u : ℋ) :
    pmapApply T u = by classical exact if h : u ∈ T.domain then T ⟨u, h⟩ else 0 := by rfl

@[simp]
theorem pmapApply_of_mem {ℋ : Type*} [AddCommGroup ℋ] [Module ℂ ℋ]
    {T : ℋ →ₗ.[ℂ] ℋ} {u : ℋ} (hu : u ∈ T.domain) : pmapApply T u = T ⟨u, hu⟩ := by
  classical simp [pmapApply, hu]

/-- The complex Hermitian Fubini-Study form on an arbitrary complex Hilbert space `ℋ`. -/
noncomputable def hilbertFubiniStudyHerm {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (ψ δ₁ δ₂ : ℋ) : ℂ :=
  ⟪δ₁, δ₂⟫_ℂ - ⟪δ₁, ψ⟫_ℂ * ⟪ψ, δ₂⟫_ℂ

theorem hilbertFubiniStudyHerm_def {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (ψ δ₁ δ₂ : ℋ) :
    hilbertFubiniStudyHerm ψ δ₁ δ₂ = ⟪δ₁, δ₂⟫_ℂ - ⟪δ₁, ψ⟫_ℂ * ⟪ψ, δ₂⟫_ℂ := by rfl

/-- The Riemannian Fubini-Study metric on an arbitrary complex Hilbert space `ℋ`. -/
noncomputable def hilbertFubiniStudyMetric {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (ψ δ₁ δ₂ : ℋ) : ℝ :=
  (hilbertFubiniStudyHerm ψ δ₁ δ₂).re

theorem hilbertFubiniStudyMetric_def {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (ψ δ₁ δ₂ : ℋ) :
    hilbertFubiniStudyMetric ψ δ₁ δ₂ = (hilbertFubiniStudyHerm ψ δ₁ δ₂).re := by rfl

/-- The Berry connection `Aᵢ(R) = ⟨e(R) | ∂ᵢ e(R)⟩` on an arbitrary complex Hilbert space `ℋ`. -/
noncomputable def hilbertBerryConnection {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (e : EuclideanSpace ℝ (Fin d) → ℋ) (i : Fin d) (R : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ⟪e R, partialDeriv i e R⟫_ℂ

theorem hilbertBerryConnection_def {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (e : EuclideanSpace ℝ (Fin d) → ℋ) (i : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    hilbertBerryConnection e i R = ⟪e R, partialDeriv i e R⟫_ℂ := by rfl

/-- The geometric scalar potential `V_geom(R) = c ∑ᵢ (‖∂ᵢ e(R)‖² - ‖⟨e(R) | ∂ᵢ e(R)⟩‖²)` on an
arbitrary complex Hilbert space `ℋ`. -/
noncomputable def hilbertGeomScalarPotential {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (coeff : ℝ)
    (e : EuclideanSpace ℝ (Fin d) → ℋ) (R : EuclideanSpace ℝ (Fin d)) : ℝ :=
  coeff * ∑ i : Fin d, (‖partialDeriv i e R‖ ^ 2 - ‖⟪e R, partialDeriv i e R⟫_ℂ‖ ^ 2)

theorem hilbertGeomScalarPotential_def {d : ℕ} {ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] (coeff : ℝ)
    (e : EuclideanSpace ℝ (Fin d) → ℋ) (R : EuclideanSpace ℝ (Fin d)) :
    hilbertGeomScalarPotential coeff e R =
      coeff * ∑ i : Fin d, (‖partialDeriv i e R‖ ^ 2 - ‖⟪e R, partialDeriv i e R⟫_ℂ‖ ^ 2) := by
  rfl

/-- The multi-level quantum geometric tensor (Section 6, Eq. (36), `mainclean.tex:478`) on an
arbitrary (possibly infinite-dimensional) complex Hilbert space `ℋ` with unbounded Hamiltonian
family `H : ℝ^d → (ℋ →ₗ.[ℂ] ℋ)` and eigenstate family `e : ι → ℝ^d → ℋ`:
`𝒱ᵢⱼ(R) = ∑'_{m ≠ n} ⟨eₙ | ∂ᵢ H_f | eₘ⟩ ⟨eₘ | ∂ⱼ H_f | eₙ⟩ / (λₙ - λₘ)²`. -/
noncomputable def quantumGeometricTensorHilbert {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (e : ι → EuclideanSpace ℝ (Fin d) → ℋ)
    (H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ))
    (lam : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ι) (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑' m : {m : ι // m ≠ n},
    (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H x) (e m.1 R)) R⟫_ℂ *
      ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ) /
    (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2)

theorem quantumGeometricTensorHilbert_def {d : ℕ} {ι ℋ : Type*}
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
    (e : ι → EuclideanSpace ℝ (Fin d) → ℋ)
    (H : EuclideanSpace ℝ (Fin d) → (ℋ →ₗ.[ℂ] ℋ))
    (lam : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (n : ι) (i j : Fin d) (R : EuclideanSpace ℝ (Fin d)) :
    quantumGeometricTensorHilbert e H lam n i j R =
      ∑' m : {m : ι // m ≠ n},
        (⟪e n R, partialDeriv i (fun x ↦ pmapApply (H x) (e m.1 R)) R⟫_ℂ *
          ⟪e m.1 R, partialDeriv j (fun x ↦ pmapApply (H x) (e n R)) R⟫_ℂ) /
        (((lam n R - lam m.1 R : ℝ) : ℂ) ^ 2) := by rfl

end RaySpaceAndGeometricTensor

section WireMagneticFields

/-- Biot-Savart magnetic field in the transverse plane produced by an infinite straight wire
at `(x₀, y₀)` parallel to the `z`-axis carrying current `I`:
`B(x, y) = (I / ((x - x₀)² + (y - y₀)²)) (-(y - y₀), x - x₀)`. -/
noncomputable def singleWireField (x₀ y₀ I : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let dx := p 0 - x₀
  let dy := p 1 - y₀
  (I / (dx ^ 2 + dy ^ 2)) • !₂[-dy, dx]

theorem singleWireField_def (x₀ y₀ I : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    singleWireField x₀ y₀ I p =
      (I / ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) • !₂[-(p 1 - y₀), p 0 - x₀] := by rfl

@[simp]
theorem singleWireField_apply_zero (x₀ y₀ I : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    singleWireField x₀ y₀ I p 0 =
      (I / ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) * -(p 1 - y₀) := by
  simp [singleWireField_def]

@[simp]
theorem singleWireField_apply_one (x₀ y₀ I : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    singleWireField x₀ y₀ I p 1 =
      (I / ((p 0 - x₀) ^ 2 + (p 1 - y₀) ^ 2)) * (p 0 - x₀) := by
  simp [singleWireField_def]

/-- Magnetic field of the `N`-wire geometric waveguide (Section 7): `N` parallel wires along
the `z`-direction equally spaced on the circle of radius `a` carrying current `I`, plus a
uniform axial field `B₀` along `z`. -/
noncomputable def waveguideField (N : ℕ) (a I B₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let p : EuclideanSpace ℝ (Fin 2) := !₂[x 0, x 1]
  let b1 : EuclideanSpace ℝ (Fin 2) :=
    ∑ k : Fin N,
      singleWireField (a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))
        (a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) I p
  !₂[b1 0, b1 1, B₀]

theorem waveguideField_def (N : ℕ) (a I B₀ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    waveguideField N a I B₀ x =
      let p : EuclideanSpace ℝ (Fin 2) := !₂[x 0, x 1]
      let b1 : EuclideanSpace ℝ (Fin 2) :=
        ∑ k : Fin N,
          singleWireField (a * Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ)))
            (a * Real.sin (2 * Real.pi * (k : ℝ) / (N : ℝ))) I p
      !₂[b1 0, b1 1, B₀] := by rfl

/-- The four parallel wires at `(±b, ±b)` in the transverse plane contributing to
`cubeTrapField`. -/
noncomputable def fourWireTransverse (b I : ℝ) (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  singleWireField b b I !₂[u, v] + singleWireField b (-b) I !₂[u, v] +
  singleWireField (-b) b I !₂[u, v] + singleWireField (-b) (-b) I !₂[u, v]

theorem fourWireTransverse_def (b I u v : ℝ) :
    fourWireTransverse b I u v =
      singleWireField b b I !₂[u, v] + singleWireField b (-b) I !₂[u, v] +
      singleWireField (-b) b I !₂[u, v] + singleWireField (-b) (-b) I !₂[u, v] := by rfl

/-- Magnetic field of the 12-wire geometric atom trap (Section 7): a constant field `B₀` plus
the inhomogeneous field generated by twelve infinite wires along the extended edges of the cube
`[-b, b]³` (with `b = a / 2`), each carrying current `I` in the positive `x`, `y`, `z`
directions. -/
noncomputable def cubeTrapField (b I : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let bx := fourWireTransverse b I (x 1) (x 2)
  let by_ := fourWireTransverse b I (x 2) (x 0)
  let bz := fourWireTransverse b I (x 0) (x 1)
  B₀ + !₂[by_ 1 + bz 0, bz 1 + bx 0, bx 1 + by_ 0]

theorem cubeTrapField_def (b I : ℝ) (B₀ : EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    cubeTrapField b I B₀ x =
      let bx := fourWireTransverse b I (x 1) (x 2)
      let by_ := fourWireTransverse b I (x 2) (x 0)
      let bz := fourWireTransverse b I (x 0) (x 1)
      B₀ + !₂[by_ 1 + bz 0, bz 1 + bx 0, bx 1 + by_ 0] := by rfl

end WireMagneticFields

end Papers.arxiv_2208_03001
