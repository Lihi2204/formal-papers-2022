module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v3), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Homotopy.Basic
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Core Definitions for Two-Band Bloch Hamiltonians and Symmetries

This module defines the basic mathematical objects of Avron and Turner's *Homotopy of periodic
two by two matrices* (`arXiv:2212.07529v3`) on canonical `Mathlib` and `TauCeti` carriers:
the Pauli matrices via `TauCeti.pauli`, the Bloch vector and trace decomposition of `2 × 2`
Hermitian matrices, the gapped (non-degenerate) condition and ground-state projection `P`,
the real-space translation-invariant lattice Hamiltonian and its Fourier Bloch matrix `H(z)`
parametrized by the Brillouin zone `Circle`, the gauge transformation `G_k` and winding
representatives `R_n`, and all fourteen symmetry constraints together with their homotopy
equivalence classes.

## Main declarations

- `sigmaX`, `sigmaY`, `sigmaZ`: the three Pauli matrices as values of `TauCeti.pauli`.
- `traceHalf`, `tracelessPart`, `blochVec`, `blochVecL2`: trace and Pauli decomposition.
- `IsGappedHermitian`, `unitBlochVec`, `groundStateProj`: non-degenerate Hermitian `2 × 2`
  matrices and their rank-1 valence-band projection.
- `gaugeMatrix`, `windingMatrix`: the unit-cell gauge unitary `G_k` and canonical winding loops
  `R_n`.
- `LatticeHamiltonian`, `blochMatrix`, `gaugeShiftLattice`, `bondReflLattice`, `siteReflLattice`:
  real-space summable translation-invariant Hamiltonians, their Bloch Fourier transforms, and
  momentum-space formulas for gauge shift, bond reflection, and site reflection.
- `SymmetryClass`, `SatisfiesSymmetry`, `GappedSymmLoop`, `GappedSymmHomotopic`,
  `HomotopyPhaseClass`: the fourteen symmetry classes and their homotopy equivalence quotients.

## Source correspondence

- `main.tex`:
  - Section 2 (`main.tex:141–189`, `\ref{e:summab}`, `\ref{e:FT}`, `\ref{e:hermit}`):
    `LatticeHamiltonian`, `blochMatrix`, `isHermitian_blochMatrix`.
  - Section 2.1 (`\label{s:unit-cell}`, `\ref{e:G}`):
    `gaugeShiftLattice`, `gaugeMatrix`, `blochMatrix_gaugeShiftLattice`.
  - Section 2.2 (`\label{s:loops}`, `\ref{e:xyz}`, `\ref{e:projection}`):
    `traceHalf`, `blochVec`, `pauliDecomp_eq`, `IsGappedHermitian`, `groundStateProj`.
  - Sections 1 & 3:
    `SymmetryClass`, `SatisfiesSymmetry`, `windingMatrix`, `bondReflLattice`, `siteReflLattice`,
    `GappedSymmLoop`, `GappedSymmHomotopic`, `HomotopyPhaseClass`.

## Formalization Notes

None in this module (the Table 1 / Table 2 representative typo for `C_- \land \Theta_+` is
isolated and treated in `HomotopySimple`).
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex
open scoped ComplexConjugate EuclideanSpace

/-! ### Pauli matrices and algebraic relations -/

/-- The Pauli matrix `σ_x = !![0, 1; 1, 0]`, obtained via `TauCeti.pauli`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The Pauli matrix `σ_y = !![0, -i; i, 0]`, obtained via `TauCeti.pauli`. -/
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The Pauli matrix `σ_z = !![1, 0; 0, -1]`, obtained via `TauCeti.pauli`. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

theorem sigmaX_def : sigmaX = TauCeti.pauli ![1, 0, 0] := by unfold sigmaX; rfl
theorem sigmaY_def : sigmaY = TauCeti.pauli ![0, 1, 0] := by unfold sigmaY; rfl
theorem sigmaZ_def : sigmaZ = TauCeti.pauli ![0, 0, 1] := by unfold sigmaZ; rfl

theorem sigmaX_apply : sigmaX = !![(0 : ℂ), 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_def, TauCeti.pauli_apply]

theorem sigmaY_apply : sigmaY = !![(0 : ℂ), -I; I, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_def, TauCeti.pauli_apply]

theorem sigmaZ_apply : sigmaZ = !![(1 : ℂ), 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_def, TauCeti.pauli_apply]

@[simp]
theorem isHermitian_sigmaX : sigmaX.IsHermitian :=
  TauCeti.isHermitian_pauli _

@[simp]
theorem isHermitian_sigmaY : sigmaY.IsHermitian :=
  TauCeti.isHermitian_pauli _

@[simp]
theorem isHermitian_sigmaZ : sigmaZ.IsHermitian :=
  TauCeti.isHermitian_pauli _

@[simp]
theorem star_sigmaX : star sigmaX = sigmaX :=
  isHermitian_sigmaX.eq

@[simp]
theorem star_sigmaY : star sigmaY = sigmaY :=
  isHermitian_sigmaY.eq

@[simp]
theorem star_sigmaZ : star sigmaZ = sigmaZ :=
  isHermitian_sigmaZ.eq

@[simp]
theorem sigmaX_mul_sigmaX : sigmaX * sigmaX = 1 := by
  rw [sigmaX_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
theorem sigmaY_mul_sigmaY : sigmaY * sigmaY = 1 := by
  rw [sigmaY_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
theorem sigmaZ_mul_sigmaZ : sigmaZ * sigmaZ = 1 := by
  rw [sigmaZ_def, TauCeti.pauli_mul_self]
  simp [dotProduct, Fin.sum_univ_three]

@[simp]
theorem sigmaX_mem_unitaryGroup : sigmaX ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_sigmaX, sigmaX_mul_sigmaX]

@[simp]
theorem sigmaY_mem_unitaryGroup : sigmaY ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_sigmaY, sigmaY_mul_sigmaY]

@[simp]
theorem sigmaZ_mem_unitaryGroup : sigmaZ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_sigmaZ, sigmaZ_mul_sigmaZ]

theorem conj_sigmaX : sigmaX.map star = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_apply]

theorem conj_sigmaY : sigmaY.map star = -sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_apply]

theorem conj_sigmaZ : sigmaZ.map star = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_apply]

@[simp]
theorem transpose_sigmaX : sigmaXᵀ = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaX_apply]

@[simp]
theorem transpose_sigmaY : sigmaYᵀ = -sigmaY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaY_apply]

@[simp]
theorem transpose_sigmaZ : sigmaZᵀ = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ_apply]

theorem pauli_eq_sum (x : Fin 3 → ℝ) :
    TauCeti.pauli x = (x 0 : ℂ) • sigmaX + (x 1 : ℂ) • sigmaY + (x 2 : ℂ) • sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [TauCeti.pauli_apply, sigmaX_apply, sigmaY_apply, sigmaZ_apply]
  · ring

@[simp]
theorem sigmaX_mul_pauli_mul_sigmaX (x : Fin 3 → ℝ) :
    sigmaX * TauCeti.pauli x * sigmaX = TauCeti.pauli ![x 0, -x 1, -x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sigmaX_apply, TauCeti.pauli_apply]; ring

@[simp]
theorem sigmaY_mul_pauli_mul_sigmaY (x : Fin 3 → ℝ) :
    sigmaY * TauCeti.pauli x * sigmaY = TauCeti.pauli ![-x 0, x 1, -x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sigmaY_apply, TauCeti.pauli_apply]
  · ring_nf; simp [Complex.I_sq]
  · ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; ring
  · ring_nf; simp [Complex.I_sq, Complex.I_pow_three]; ring
  · ring_nf; simp [Complex.I_sq]

@[simp]
theorem sigmaZ_mul_pauli_mul_sigmaZ (x : Fin 3 → ℝ) :
    sigmaZ * TauCeti.pauli x * sigmaZ = TauCeti.pauli ![-x 0, -x 1, x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, sigmaZ_apply, TauCeti.pauli_apply] <;> ring

theorem conj_pauli (x : Fin 3 → ℝ) :
    (TauCeti.pauli x).map star = TauCeti.pauli ![x 0, -x 1, x 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]

/-! ### Bloch vector, trace decomposition, and gapped Hermitian matrices -/

/-- Half the real part of the trace of a `2 × 2` complex matrix: the scalar coordinate `t` in
`H = x · σ + t • 1`. -/
noncomputable def traceHalf (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  A.trace.re / 2

theorem traceHalf_def (A : Matrix (Fin 2) (Fin 2) ℂ) : traceHalf A = A.trace.re / 2 := by
  unfold traceHalf; rfl

/-- The traceless part `A - (traceHalf A : ℂ) • 1` of a `2 × 2` complex matrix. -/
noncomputable def tracelessPart (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  A - (traceHalf A : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

theorem tracelessPart_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    tracelessPart A = A - (traceHalf A : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold tracelessPart; rfl

/-- The Pauli coordinate vector `x ∈ ℝ³` of the traceless part of a `2 × 2` complex matrix. -/
noncomputable def blochVec (A : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  TauCeti.pauliCoord (tracelessPart A)

theorem blochVec_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec A = TauCeti.pauliCoord (tracelessPart A) := by
  unfold blochVec; rfl

theorem blochVec_apply (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec A = ![(A 1 0).re, (A 1 0).im, (A 0 0).re - A.trace.re / 2] := by
  ext i
  fin_cases i <;> simp [blochVec_def, tracelessPart_def, traceHalf_def, TauCeti.pauliCoord_apply]

/-- The Bloch vector regarded in Euclidean `3`-space `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def blochVecL2 (A : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (blochVec A)

theorem blochVecL2_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVecL2 A = WithLp.toLp 2 (blochVec A) := by
  unfold blochVecL2; rfl

@[simp]
theorem blochVecL2_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 3) :
    blochVecL2 A i = blochVec A i := by
  unfold blochVecL2; rfl

@[simp]
theorem blochVecL2_eq_zero_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVecL2 A = 0 ↔ blochVec A = 0 := by
  simp [blochVecL2_def]

theorem continuous_traceHalf : Continuous traceHalf := by
  unfold traceHalf
  fun_prop

theorem continuous_tracelessPart : Continuous tracelessPart := by
  unfold tracelessPart
  exact continuous_id.sub
    ((Complex.continuous_ofReal.comp continuous_traceHalf).smul continuous_const)

theorem continuous_blochVec : Continuous blochVec := by
  unfold blochVec
  exact (LinearMap.continuous_of_finiteDimensional TauCeti.pauliCoord).comp
    continuous_tracelessPart

theorem continuous_blochVecL2 : Continuous blochVecL2 :=
  (PiLp.continuous_toLp 2 _).comp continuous_blochVec

private theorem im_trace_eq_zero_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : A.trace.im = 0 := by
  have h00 : (A 0 0).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 0 0)
    simp only [conjTranspose_apply, star_def, conj_im] at this
    linarith
  have h11 : (A 1 1).im = 0 := by
    have := congrArg Complex.im (congrFun₂ hA 1 1)
    simp only [conjTranspose_apply, star_def, conj_im] at this
    linarith
  simp [trace_fin_two, h00, h11]

theorem traceHalf_cast_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (traceHalf A : ℂ) = A.trace / 2 := by
  apply Complex.ext
  · simp [traceHalf_def]
  · simp [traceHalf_def, im_trace_eq_zero_of_isHermitian hA]

private lemma isHermitian_smul_real (r : ℝ) {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    ((r : ℂ) • A).IsHermitian := by
  ext i j
  have hji : star (A j i) = A i j := by
    simpa [conjTranspose_apply] using congrFun₂ hA i j
  simp [hji]

theorem isHermitian_tracelessPart {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (tracelessPart A).IsHermitian := by
  rw [tracelessPart_def]
  exact hA.sub (isHermitian_smul_real (traceHalf A) isHermitian_one)

@[simp]
theorem trace_tracelessPart_of_isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (tracelessPart A).trace = 0 := by
  rw [tracelessPart_def, trace_sub, trace_smul, trace_one, smul_eq_mul,
    traceHalf_cast_of_isHermitian hA]
  simp

/-- Pauli decomposition `H = x · σ + t • 1` of any `2 × 2` Hermitian matrix. -/
theorem pauliDecomp_eq {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    TauCeti.pauli (blochVec A) + (traceHalf A : ℂ) • 1 = A := by
  rw [blochVec_def, TauCeti.pauli_pauliCoord (isHermitian_tracelessPart hA)
    (trace_tracelessPart_of_isHermitian hA), tracelessPart_def, sub_add_cancel]

/-- Uniqueness of the Pauli decomposition `H = x · σ + t • 1`. -/
theorem pauliDecomp_unique {A : Matrix (Fin 2) (Fin 2) ℂ} {x : Fin 3 → ℝ} {t : ℝ}
    (h : TauCeti.pauli x + (t : ℂ) • 1 = A) : x = blochVec A ∧ t = traceHalf A := by
  have htr : A.trace = 2 * (t : ℂ) := by
    rw [← h, trace_add, trace_smul, TauCeti.trace_pauli, zero_add, trace_one, smul_eq_mul,
      Fintype.card_fin, Nat.cast_ofNat, mul_comm]
  have ht : t = traceHalf A := by
    rw [traceHalf_def, htr]
    simp
  refine ⟨?_, ht⟩
  have hpauli : TauCeti.pauli x = tracelessPart A := by
    rw [tracelessPart_def, ← ht, ← h, add_sub_cancel_right]
  rw [blochVec_def, ← hpauli, TauCeti.pauliCoord_pauli]

@[simp]
theorem blochVec_pauli_add_smul (x : Fin 3 → ℝ) (t : ℝ) :
    blochVec (TauCeti.pauli x + t • 1) = x := by
  simpa [Complex.coe_smul] using
    (pauliDecomp_unique (A := TauCeti.pauli x + (t : ℂ) • 1) rfl).1.symm

@[simp]
theorem traceHalf_pauli_add_smul (x : Fin 3 → ℝ) (t : ℝ) :
    traceHalf (TauCeti.pauli x + t • 1) = t := by
  simpa [Complex.coe_smul] using
    (pauliDecomp_unique (A := TauCeti.pauli x + (t : ℂ) • 1) rfl).2.symm

@[simp]
theorem blochVec_pauli (x : Fin 3 → ℝ) : blochVec (TauCeti.pauli x) = x := by
  simpa using blochVec_pauli_add_smul x 0

@[simp]
theorem traceHalf_pauli (x : Fin 3 → ℝ) : traceHalf (TauCeti.pauli x) = 0 := by
  simpa using traceHalf_pauli_add_smul x 0

@[simp]
theorem blochVec_neg (A : Matrix (Fin 2) (Fin 2) ℂ) : blochVec (-A) = -blochVec A := by
  ext i
  fin_cases i <;> simp [blochVec_apply]; ring

@[simp]
theorem blochVec_smul_real (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec (c • A) = c • blochVec A := by
  ext i
  fin_cases i <;> simp [blochVec_apply]; ring

theorem blochVec_conj (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blochVec (A.map star) = ![blochVec A 0, -blochVec A 1, blochVec A 2] := by
  ext i
  fin_cases i <;> simp [blochVec_apply, trace_fin_two]

@[simp]
theorem det_tracelessPart {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (tracelessPart A).det = -((blochVec A ⬝ᵥ blochVec A : ℝ) : ℂ) := by
  rw [← TauCeti.pauli_pauliCoord (isHermitian_tracelessPart hA)
    (trace_tracelessPart_of_isHermitian hA), ← blochVec_def, TauCeti.det_pauli]

/-- A `2 × 2` complex matrix is **gapped** (non-degenerate / simple) if it is Hermitian and its
Bloch vector is nonzero (`‖x‖ > 0`). -/
def IsGappedHermitian (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A.IsHermitian ∧ blochVec A ≠ 0

theorem isGappedHermitian_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsGappedHermitian A ↔ A.IsHermitian ∧ blochVec A ≠ 0 := by
  unfold IsGappedHermitian; rfl

theorem IsGappedHermitian.isHermitian {A : Matrix (Fin 2) (Fin 2) ℂ} (h : IsGappedHermitian A) :
    A.IsHermitian := h.1

theorem IsGappedHermitian.blochVec_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsGappedHermitian A) : blochVec A ≠ 0 := h.2

theorem IsGappedHermitian.blochVecL2_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsGappedHermitian A) : blochVecL2 A ≠ 0 := by
  simpa using h.2

theorem IsGappedHermitian.norm_blochVecL2_pos {A : Matrix (Fin 2) (Fin 2) ℂ}
    (h : IsGappedHermitian A) : 0 < ‖blochVecL2 A‖ :=
  norm_pos_iff.mpr h.blochVecL2_ne_zero

theorem isGappedHermitian_pauli_add_smul {x : Fin 3 → ℝ} {t : ℝ} :
    IsGappedHermitian (TauCeti.pauli x + (t : ℂ) • 1) ↔ x ≠ 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ ⟨?_, ?_⟩⟩
  · have h2 := h.2
    simpa [Complex.coe_smul] using h2
  · exact (TauCeti.isHermitian_pauli x).add (isHermitian_smul_real t isHermitian_one)
  · simpa [Complex.coe_smul] using hx

@[simp]
theorem isGappedHermitian_pauli {x : Fin 3 → ℝ} :
    IsGappedHermitian (TauCeti.pauli x) ↔ x ≠ 0 := by
  simpa using isGappedHermitian_pauli_add_smul (x := x) (t := 0)

@[simp]
theorem isGappedHermitian_sigmaX : IsGappedHermitian sigmaX := by
  rw [sigmaX_def, isGappedHermitian_pauli]
  intro h
  have := congrFun h 0
  simp at this

@[simp]
theorem isGappedHermitian_sigmaY : IsGappedHermitian sigmaY := by
  rw [sigmaY_def, isGappedHermitian_pauli]
  intro h
  have := congrFun h 1
  simp at this

@[simp]
theorem isGappedHermitian_sigmaZ : IsGappedHermitian sigmaZ := by
  rw [sigmaZ_def, isGappedHermitian_pauli]
  intro h
  have := congrFun h 2
  simp at this

@[simp]
theorem isGappedHermitian_neg {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedHermitian (-A) ↔ IsGappedHermitian A := by
  rw [isGappedHermitian_iff, isGappedHermitian_iff, blochVec_neg, neg_ne_zero]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- Gappedness is equivalent to being Hermitian and non-scalar (`A ≠ c • 1`). -/
theorem isGappedHermitian_iff_not_scalar {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedHermitian A ↔ A.IsHermitian ∧ ∀ c : ℂ, A ≠ c • 1 := by
  refine ⟨fun h ↦ ⟨h.isHermitian, fun c hc ↦ h.blochVec_ne_zero ?_⟩,
    fun ⟨hA, hns⟩ ↦ (isGappedHermitian_iff A).mpr ⟨hA, fun hx ↦ ?_⟩⟩
  · have hA := h.isHermitian
    subst hc
    have him : c.im = 0 := by
      have := congrArg Complex.im (congrFun₂ hA 0 0)
      simp at this
      linarith
    have hc' : c = (c.re : ℂ) := Complex.ext rfl him
    rw [hc']
    simp [blochVec_apply]
  · apply hns (traceHalf A : ℂ)
    have hpauli := pauliDecomp_eq hA
    rw [hx, map_zero, zero_add] at hpauli
    exact hpauli.symm

/-- Gappedness is equivalent to `A` being Hermitian with nonzero traceless determinant. -/
theorem isGappedHermitian_iff_traceless_det_ne_zero {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedHermitian A ↔ A.IsHermitian ∧ (tracelessPart A).det ≠ 0 := by
  refine ⟨fun h ↦ ⟨h.isHermitian, ?_⟩, fun ⟨hA, hdet⟩ ↦
      (isGappedHermitian_iff A).mpr ⟨hA, fun hx ↦ ?_⟩⟩
  · rw [det_tracelessPart h.isHermitian, neg_ne_zero]
    have hpos : 0 < blochVec A ⬝ᵥ blochVec A := by
      have hn : 0 < ‖blochVecL2 A‖ ^ 2 := sq_pos_of_pos h.norm_blochVecL2_pos
      have hsq : ‖blochVecL2 A‖ ^ 2 = blochVec A ⬝ᵥ blochVec A := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [dotProduct, Fin.sum_univ_three, ← sq, sq_abs]
      linarith
    exact_mod_cast hpos.ne'
  · rw [det_tracelessPart hA, hx] at hdet
    simp at hdet

/-- Gappedness is equivalent to `A` being Hermitian with two distinct real eigenvalues. -/
theorem isGappedHermitian_iff_eigenvalues_ne {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedHermitian A ↔ ∃ hA : A.IsHermitian, hA.eigenvalues 0 ≠ hA.eigenvalues 1 := by
  constructor
  · intro h
    have hA := h.isHermitian
    refine ⟨hA, fun heq ↦ ?_⟩
    have htr : A.trace = 2 * (hA.eigenvalues 0 : ℂ) := by
      have hts := hA.trace_eq_sum_eigenvalues
      rw [Fin.sum_univ_two, heq] at hts
      simp [hts, heq, two_mul]
    have hdet : A.det = (hA.eigenvalues 0 : ℂ) ^ 2 := by
      have hdp := hA.det_eq_prod_eigenvalues
      rw [Fin.prod_univ_two, heq] at hdp
      simp [hdp, heq, sq]
    have ht : (traceHalf A : ℂ) = hA.eigenvalues 0 := by
      rw [traceHalf_cast_of_isHermitian hA, htr]
      ring
    have h0 : (tracelessPart A).det = 0 := by
      rw [tracelessPart_def, ht]
      have h00_11 : A 0 0 + A 1 1 = 2 * (hA.eigenvalues 0 : ℂ) := by
        simpa [trace_fin_two] using htr
      have h01 : A 0 0 * A 1 1 - A 0 1 * A 1 0 = (hA.eigenvalues 0 : ℂ) ^ 2 := by
        simpa [Matrix.det_fin_two] using hdet
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply_eq,
        one_apply_ne one_ne_zero, one_apply_ne zero_ne_one, mul_one, mul_zero, sub_zero]
      linear_combination h01 - (hA.eigenvalues 0 : ℂ) * h00_11
    exact (isGappedHermitian_iff_traceless_det_ne_zero.mp h).2 h0
  · rintro ⟨hA, hne⟩
    refine isGappedHermitian_iff_not_scalar.mpr ⟨hA, fun c hc ↦ hne ?_⟩
    have heig (i : Fin 2) : (hA.eigenvalues i : ℂ) = c := by
      have hev : A *ᵥ ⇑(hA.eigenvectorBasis i) =
          (hA.eigenvalues i : ℂ) • ⇑(hA.eigenvectorBasis i) :=
        by simpa using hA.mulVec_eigenvectorBasis i
      have hmul : A *ᵥ ⇑(hA.eigenvectorBasis i) = c • ⇑(hA.eigenvectorBasis i) := by
        calc
          A *ᵥ ⇑(hA.eigenvectorBasis i) = (c • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ
              ⇑(hA.eigenvectorBasis i) := by rw [← hc]
          _ = c • ⇑(hA.eigenvectorBasis i) := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      rw [hmul] at hev
      have hne0 : (⇑(hA.eigenvectorBasis i) : Fin 2 → ℂ) ≠ 0 := by
        intro hz
        have hnorm : ‖hA.eigenvectorBasis i‖ = 1 :=
          (hA.eigenvectorBasis).orthonormal.norm_eq_one i
        have : hA.eigenvectorBasis i = 0 := by
          ext j
          exact congrFun hz j
        rw [this, norm_zero] at hnorm
        linarith
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0
      have := congrFun hev j
      simp only [Pi.smul_apply, smul_eq_mul] at this
      exact mul_right_cancel₀ hj this.symm
    exact_mod_cast (heig 0).trans (heig 1).symm

/-- The unit Bloch vector `x̂ = x / ‖x‖ ∈ S²` attached to a gapped `2 × 2` Hermitian matrix. -/
noncomputable def unitBlochVec (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨‖blochVecL2 A‖⁻¹ • blochVecL2 A, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hA.norm_blochVecL2_pos.ne']⟩

@[simp]
theorem coe_unitBlochVec (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) = ‖blochVecL2 A‖⁻¹ • blochVecL2 A := by
  unfold unitBlochVec; rfl

/-- The ground-state (valence-band) rank-1 projection `P = (1 - x̂ · σ) / 2` of a gapped `2 × 2`
Hermitian matrix (`\ref{e:projection}`). -/
noncomputable def groundStateProj (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 - TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))))

theorem groundStateProj_def (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    groundStateProj A hA =
      (1 / 2 : ℂ) •
        (1 - TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)))) := by
  unfold groundStateProj; rfl

private theorem dotProduct_unitBlochVec (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) ⬝ᵥ
      WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) = 1 := by
  have hnorm : ‖(unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using (unitBlochVec A hA).2
  have hsq : ‖(unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) ⬝ᵥ
        WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Fin.sum_univ_three, ← sq, mul_pow, sq_abs]
  rw [hnorm, one_pow] at hsq
  exact hsq.symm

@[simp]
theorem isHermitian_groundStateProj (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    (groundStateProj A hA).IsHermitian := by
  rw [groundStateProj_def]
  have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [← hhalf]
  exact isHermitian_smul_real (1 / 2) (isHermitian_one.sub (TauCeti.isHermitian_pauli _))

@[simp]
theorem groundStateProj_mul_self (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    groundStateProj A hA * groundStateProj A hA = groundStateProj A hA := by
  set xhat := WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))
  have hxx : TauCeti.pauli xhat * TauCeti.pauli xhat = 1 := by
    rw [TauCeti.pauli_mul_self, dotProduct_unitBlochVec A hA, Complex.ofReal_one, one_smul]
  rw [groundStateProj_def, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, one_mul, mul_one, hxx]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

@[simp]
theorem trace_groundStateProj (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    (groundStateProj A hA).trace = 1 := by
  rw [groundStateProj_def, trace_smul, trace_sub, trace_one, TauCeti.trace_pauli, sub_zero,
    smul_eq_mul]
  norm_num

theorem mul_groundStateProj (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsGappedHermitian A) :
    A * groundStateProj A hA =
      ((traceHalf A - ‖blochVecL2 A‖ : ℝ) : ℂ) • groundStateProj A hA := by
  set xhat := WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))
  have hx : blochVec A = ‖blochVecL2 A‖ • xhat := by
    ext i
    simp [xhat, ← mul_assoc, mul_inv_cancel₀ hA.norm_blochVecL2_pos.ne']
  have hsmul : TauCeti.pauli (‖blochVecL2 A‖ • xhat) =
      (‖blochVecL2 A‖ : ℂ) • TauCeti.pauli xhat := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]; ring
  have hAeq : A = (traceHalf A : ℂ) • 1 + (‖blochVecL2 A‖ : ℂ) • TauCeti.pauli xhat := by
    conv_lhs => rw [← pauliDecomp_eq hA.isHermitian, hx, hsmul, add_comm]
  have hxx : TauCeti.pauli xhat * TauCeti.pauli xhat = 1 := by
    rw [TauCeti.pauli_mul_self, dotProduct_unitBlochVec A hA, Complex.ofReal_one, one_smul]
  have hmul : A * groundStateProj A hA =
      ((traceHalf A : ℂ) • 1 + (‖blochVecL2 A‖ : ℂ) • TauCeti.pauli xhat) *
        groundStateProj A hA := by
    rw [← hAeq]
  rw [hmul, groundStateProj_def, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
    smul_mul_assoc, one_mul, mul_sub, mul_one, hxx]
  have hp : TauCeti.pauli xhat - 1 = -(1 - TauCeti.pauli xhat) := by abel
  rw [hp, smul_neg, smul_neg, ← sub_eq_add_neg, smul_smul, smul_smul, smul_smul, ← sub_smul]
  congr 1
  push_cast
  ring

theorem groundStateProj_eq_iff (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : IsGappedHermitian A) (hB : IsGappedHermitian B) :
    groundStateProj A hA = groundStateProj B hB ↔ unitBlochVec A hA = unitBlochVec B hB := by
  constructor
  · intro h
    rw [groundStateProj_def, groundStateProj_def] at h
    have h1 := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by norm_num : (1 / 2 : ℂ) ≠ 0) h
    have h2 : TauCeti.pauli (WithLp.ofLp (unitBlochVec A hA : EuclideanSpace ℝ (Fin 3))) =
        TauCeti.pauli (WithLp.ofLp (unitBlochVec B hB : EuclideanSpace ℝ (Fin 3))) :=
      sub_right_inj.mp h1
    exact Subtype.ext (WithLp.ofLp_injective 2 (TauCeti.pauli_injective h2))
  · intro h
    simp [groundStateProj_def, h]

/-! ### Gauge matrix `G_k` and winding representatives `R_n` -/

/-- The unit-cell gauge unitary `G_k = diag(1, e^{ik})` (`\ref{e:G}`). -/
def gaugeMatrix (z : Circle) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, (z : ℂ)]

theorem gaugeMatrix_def (z : Circle) : gaugeMatrix z = Matrix.diagonal ![1, (z : ℂ)] := by
  unfold gaugeMatrix; rfl

theorem gaugeMatrix_apply (z : Circle) : gaugeMatrix z = !![(1 : ℂ), 0; 0, (z : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaugeMatrix_def]

@[simp]
theorem gaugeMatrix_one : gaugeMatrix 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaugeMatrix_apply]

@[simp]
theorem gaugeMatrix_neg_one : gaugeMatrix (-1) = sigmaZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gaugeMatrix_apply, sigmaZ_apply]

@[simp]
theorem gaugeMatrix_mul (z w : Circle) :
    gaugeMatrix (z * w) = gaugeMatrix z * gaugeMatrix w := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply]

private lemma gaugeMatrix_pow (z : Circle) (n : ℕ) :
    gaugeMatrix z ^ n = gaugeMatrix (z ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, gaugeMatrix_one]
  | succ k ih => rw [pow_succ, ih, ← gaugeMatrix_mul, pow_succ]

private lemma gaugeMatrix_inv (z : Circle) :
    (gaugeMatrix z)⁻¹ = gaugeMatrix z⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← gaugeMatrix_mul, mul_inv_cancel, gaugeMatrix_one]

@[simp]
theorem gaugeMatrix_zpow (z : Circle) (n : ℤ) :
    gaugeMatrix z ^ n = gaugeMatrix (z ^ n) := by
  cases n with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    exact gaugeMatrix_pow z k
  | negSucc k =>
    rw [zpow_negSucc, gaugeMatrix_pow, gaugeMatrix_inv, zpow_negSucc]

@[simp]
theorem star_gaugeMatrix (z : Circle) : star (gaugeMatrix z) = gaugeMatrix z⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [gaugeMatrix_apply]
  · simp [gaugeMatrix_apply]
  · simp [gaugeMatrix_apply]
  · simp only [Matrix.star_apply, gaugeMatrix_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one, star_def]
    exact (Circle.coe_inv_eq_conj z).symm

@[simp]
theorem gaugeMatrix_mem_unitaryGroup (z : Circle) :
    gaugeMatrix z ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_gaugeMatrix, ← gaugeMatrix_mul, mul_inv_cancel,
    gaugeMatrix_one]

@[continuity, fun_prop]
theorem continuous_gaugeMatrix : Continuous gaugeMatrix := by
  simp only [funext gaugeMatrix_apply]
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · exact continuous_subtype_val

/-- The canonical chiral / particle-hole winding matrix `R_n(k) = !![0, e^{-ink}; e^{ink}, 0]`
(`\ref{e:R}`). -/
noncomputable def windingMatrix (n : ℤ) : C(Circle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun z := !![0, ((z ^ (-n) : Circle) : ℂ); ((z ^ n : Circle) : ℂ), 0]
  continuous_toFun := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_subtype_val.comp
        (continuous_zpow (-n) : Continuous fun z : Circle ↦ z ^ (-n))
    · exact continuous_subtype_val.comp
        (continuous_zpow n : Continuous fun z : Circle ↦ z ^ n)
    · exact continuous_const

theorem windingMatrix_def (n : ℤ) (z : Circle) :
    windingMatrix n z = !![0, ((z ^ (-n) : Circle) : ℂ); ((z ^ n : Circle) : ℂ), 0] := by
  unfold windingMatrix; rfl

theorem windingMatrix_apply (n : ℤ) (z : Circle) :
    windingMatrix n z = !![0, (z : ℂ) ^ (-n); (z : ℂ) ^ n, 0] := by
  simp [windingMatrix_def]

@[simp]
theorem windingMatrix_zero : windingMatrix 0 = ContinuousMap.const Circle sigmaX := by
  ext z i j
  fin_cases i <;> fin_cases j <;> simp [windingMatrix_apply, sigmaX_apply]

@[simp]
theorem windingMatrix_at_one (n : ℤ) : windingMatrix n 1 = sigmaX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [windingMatrix_apply, sigmaX_apply]

@[simp]
theorem windingMatrix_at_neg_one (n : ℤ) :
    windingMatrix n (-1) = ((-1 : ℝ) ^ n : ℂ) • sigmaX := by
  have hinv : ((-1 : ℂ) ^ n)⁻¹ = (-1 : ℂ) ^ n := by
    rw [← _root_.inv_zpow, inv_neg, inv_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [windingMatrix_apply, sigmaX_apply, _root_.zpow_neg, hinv]

@[simp]
theorem isHermitian_windingMatrix (n : ℤ) (z : Circle) : (windingMatrix n z).IsHermitian := by
  have hconj (m : ℤ) : star ((z : ℂ) ^ m) = (z : ℂ) ^ (-m) := by
    rw [← Circle.coe_zpow, ← Circle.coe_zpow, ← starRingEnd_apply, ← Circle.coe_inv_eq_conj]
    exact congrArg Subtype.val (_root_.zpow_neg z m).symm
  ext i j
  fin_cases i <;> fin_cases j <;> simp [windingMatrix_apply, hconj]

@[simp]
theorem trace_windingMatrix (n : ℤ) (z : Circle) : (windingMatrix n z).trace = 0 := by
  simp [windingMatrix_apply, trace_fin_two]

@[simp]
theorem blochVec_windingMatrix_exp (n : ℤ) (k : ℝ) :
    blochVec (windingMatrix n (Circle.exp k)) = ![Real.cos (n * k), Real.sin (n * k), 0] := by
  have h1 : (Circle.exp k : ℂ) ^ n = Complex.exp (((n * k : ℝ) : ℂ) * I) := by
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    congr 1
    push_cast
    ring
  have hre : (Complex.exp ((k : ℂ) * I) ^ n).re = Real.cos (n * k) := by
    rw [← Circle.coe_exp, h1, Complex.exp_ofReal_mul_I_re]
  have him : (Complex.exp ((k : ℂ) * I) ^ n).im = Real.sin (n * k) := by
    rw [← Circle.coe_exp, h1, Complex.exp_ofReal_mul_I_im]
  ext i
  fin_cases i
  · simp [blochVec_apply, windingMatrix_apply, hre]
  · simp [blochVec_apply, windingMatrix_apply, him]
  · simp [blochVec_apply, windingMatrix_apply, trace_fin_two]

@[simp]
theorem isGappedHermitian_windingMatrix (n : ℤ) (z : Circle) :
    IsGappedHermitian (windingMatrix n z) := by
  refine (isGappedHermitian_iff _).mpr ⟨isHermitian_windingMatrix n z, fun h ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Circle.exp_surjective z
  rw [blochVec_windingMatrix_exp] at h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
  have := Real.cos_sq_add_sin_sq (n * k)
  rw [h0, h1] at this
  norm_num at this

/-- A constant Bloch Hamiltonian loop `z ↦ A`. -/
noncomputable def constBlochLoop (A : Matrix (Fin 2) (Fin 2) ℂ) :
    C(Circle, Matrix (Fin 2) (Fin 2) ℂ) :=
  ContinuousMap.const Circle A

@[simp]
theorem constBlochLoop_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (z : Circle) :
    constBlochLoop A z = A := by
  unfold constBlochLoop; rfl

/-! ### Real-space translation-invariant lattice Hamiltonians and Bloch Fourier transform -/

/-- A one-dimensional, two-band, self-adjoint, translation-invariant, summable lattice Hamiltonian
on `ℓ²(ℤ) ⊗ ℂ²`, encoded by its kernel `coeff b a j = ⟨0, b | H | j, a⟩` (`\ref{e:summab}`). -/
structure LatticeHamiltonian where
  /-- Matrix element `⟨0, b | H | -j, a⟩ = ⟨j, b | H | 0, a⟩`. -/
  coeff : Fin 2 → Fin 2 → ℤ → ℂ
  /-- Self-adjointness combined with translation invariance:
  `⟨j, b | H | 0, a⟩ = ⟨0, a | H | j, b⟩^* = ⟨-j, a | H | 0, b⟩^*`. -/
  selfAdj : ∀ b a j, coeff b a j = star (coeff a b (-j))
  /-- Locality / `ℓ¹`-summability (`\ref{e:summab}`). -/
  summable : ∀ b a, Summable fun j ↦ ‖coeff b a j‖

/-- The Bloch Hamiltonian `H_{ba}(k) = ∑' j, ⟨j, b | H | 0, a⟩ e^{-ikj}` (`\ref{e:FT}`). -/
noncomputable def blochMatrix (H : LatticeHamiltonian) :
    C(Circle, Matrix (Fin 2) (Fin 2) ℂ) where
  toFun z b a := ∑' j : ℤ, H.coeff b a j * ((z ^ (-j) : Circle) : ℂ)
  continuous_toFun := by
    refine continuous_matrix fun b a ↦ ?_
    refine continuous_tsum (fun j ↦ continuous_const.mul
      (continuous_subtype_val.comp (continuous_zpow (-j) : Continuous fun z : Circle ↦ z ^ (-j))))
      (H.summable b a) fun j z ↦ ?_
    simp [Circle.norm_coe]

@[simp]
theorem blochMatrix_apply (H : LatticeHamiltonian) (z : Circle) (b a : Fin 2) :
    blochMatrix H z b a = ∑' j : ℤ, H.coeff b a j * ((z ^ (-j) : Circle) : ℂ) := by
  unfold blochMatrix; rfl

/-- The Bloch matrix of a self-adjoint summable lattice Hamiltonian is Hermitian (`\ref{e:hermit}`).
-/
theorem isHermitian_blochMatrix (H : LatticeHamiltonian) (z : Circle) :
    (blochMatrix H z).IsHermitian := by
  ext b a
  simp only [conjTranspose_apply, blochMatrix_apply, star_def, Complex.conj_tsum]
  refine (Equiv.neg ℤ).tsum_eq (fun j ↦
    starRingEnd ℂ (H.coeff a b j * ((z ^ (-j) : Circle) : ℂ))) |>.symm.trans ?_
  congr 1
  ext j
  have hstarz : star ((z : ℂ) ^ j) = ((z ^ j : Circle) : ℂ)⁻¹ := by
    rw [← Circle.coe_zpow, ← starRingEnd_apply, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
  simp only [Equiv.neg_apply, map_mul, starRingEnd_apply, Circle.coe_zpow, _root_.zpow_neg,
    inv_inv]
  rw [H.selfAdj b a j, hstarz, Circle.coe_inv]

/-- Unit-cell shift `G^ℓ H G^{-ℓ}` in real space (`G^ℓ |j, b⟩ = |j - bℓ, b⟩`). -/
def gaugeShiftLattice (ℓ : ℤ) (H : LatticeHamiltonian) : LatticeHamiltonian where
  coeff b a j := H.coeff b a (j + ((b : ℤ) - (a : ℤ)) * ℓ)
  selfAdj b a j := by
    have := H.selfAdj b a (j + ((b : ℤ) - (a : ℤ)) * ℓ)
    rw [this]
    congr 2
    ring
  summable b a := by
    let e : ℤ ≃ ℤ := Equiv.addRight (((b : ℤ) - (a : ℤ)) * ℓ)
    exact (Equiv.summable_iff e).mpr (H.summable b a)

/-- The unit-cell shift conjugates the Bloch Hamiltonian by `G_k^ℓ` (`\ref{s:unit-cell}`). -/
theorem blochMatrix_gaugeShiftLattice (ℓ : ℤ) (H : LatticeHamiltonian) (z : Circle) :
    blochMatrix (gaugeShiftLattice ℓ H) z =
      gaugeMatrix z ^ ℓ * blochMatrix H z * star (gaugeMatrix z ^ ℓ) := by
  rw [gaugeMatrix_zpow, star_gaugeMatrix]
  have he (b a : Fin 2) :
      blochMatrix (gaugeShiftLattice ℓ H) z b a =
        blochMatrix H z b a * ((z : ℂ) ^ (((b : ℤ) - (a : ℤ)) * ℓ)) := by
    rw [blochMatrix_apply, blochMatrix_apply]
    let e : ℤ ≃ ℤ := Equiv.addRight (((b : ℤ) - (a : ℤ)) * ℓ)
    rw [← Circle.coe_zpow, ← tsum_mul_right]
    refine Eq.trans ?_ (e.tsum_eq fun m ↦ H.coeff b a m * ((z ^ (-m) : Circle) : ℂ) *
      ((z ^ (((b : ℤ) - (a : ℤ)) * ℓ) : Circle) : ℂ))
    congr 1
    ext j
    simp only [gaugeShiftLattice, e, Equiv.coe_addRight, mul_assoc, ← Circle.coe_mul,
      ← _root_.zpow_add]
    congr 4
    ring
  ext b a
  rw [he b a]
  have hz : (z : ℂ) ^ ℓ * ((z : ℂ) ^ ℓ)⁻¹ = 1 :=
    mul_inv_cancel₀ (zpow_ne_zero ℓ (Circle.coe_ne_zero z))
  simp only [Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Circle.coe_zpow,
    Circle.coe_inv]
  fin_cases b <;> fin_cases a
  · simp
  · simp [mul_comm]
  · simp [mul_comm]
  · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one, sub_self, zero_mul, _root_.zpow_zero,
      mul_one, cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, zero_add, mul_zero]
    rw [mul_right_comm, hz, one_mul]

/-- Real-space bond reflection `B H B†` (`B |j, a⟩ = |-j, a ⊕ 1⟩`). -/
def bondReflLattice (H : LatticeHamiltonian) : LatticeHamiltonian where
  coeff b a j := H.coeff (b + 1) (a + 1) (-j)
  selfAdj b a j := by
    simpa using H.selfAdj (b + 1) (a + 1) (-j)
  summable b a := by
    exact (Equiv.summable_iff (Equiv.neg ℤ)).mpr (H.summable (b + 1) (a + 1))

/-- Bond reflection acts in momentum space as `H(k) ↦ σ_x H(-k) σ_x` (`\ref{e:X}`). -/
theorem blochMatrix_bondReflLattice (H : LatticeHamiltonian) (z : Circle) :
    blochMatrix (bondReflLattice H) z = sigmaX * blochMatrix H z⁻¹ * sigmaX := by
  have hswap (b a : Fin 2) :
      blochMatrix (bondReflLattice H) z b a = blochMatrix H z⁻¹ (b + 1) (a + 1) := by
    rw [blochMatrix_apply, blochMatrix_apply]
    refine (Equiv.neg ℤ).tsum_eq _ |>.symm.trans ?_
    congr 1
    ext m
    simp only [bondReflLattice, Equiv.neg_apply, neg_neg]
    congr 2
    rw [_root_.inv_zpow, _root_.zpow_neg, inv_inv]
  ext b a
  rw [hswap b a]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, sigmaX_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  fin_cases b <;> fin_cases a <;> simp

/-- Real-space site reflection `S H S†` (`S |j, a⟩ = |-j - a, a⟩`). -/
def siteReflLattice (H : LatticeHamiltonian) : LatticeHamiltonian where
  coeff b a j := H.coeff b a (-j + ((a : ℤ) - (b : ℤ)))
  selfAdj b a j := by
    have := H.selfAdj b a (-j + ((a : ℤ) - (b : ℤ)))
    rw [this]
    congr 2
    ring
  summable b a := by
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight ((a : ℤ) - (b : ℤ)))
    exact (Equiv.summable_iff e).mpr (H.summable b a)

/-- Site reflection acts in momentum space as `H(k) ↦ G_k H(-k) G_k†` (`\ref{e:g}`). -/
theorem blochMatrix_siteReflLattice (H : LatticeHamiltonian) (z : Circle) :
    blochMatrix (siteReflLattice H) z =
      gaugeMatrix z * blochMatrix H z⁻¹ * star (gaugeMatrix z) := by
  rw [star_gaugeMatrix]
  have hshift (b a : Fin 2) :
      blochMatrix (siteReflLattice H) z b a =
        blochMatrix H z⁻¹ b a * ((z : ℂ) ^ ((b : ℤ) - (a : ℤ))) := by
    rw [blochMatrix_apply, blochMatrix_apply]
    let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.addRight ((a : ℤ) - (b : ℤ)))
    rw [← Circle.coe_zpow, ← tsum_mul_right]
    refine Eq.trans ?_ (e.tsum_eq fun m ↦ H.coeff b a m * (((z⁻¹) ^ (-m) : Circle) : ℂ) *
      ((z ^ ((b : ℤ) - (a : ℤ)) : Circle) : ℂ))
    congr 1
    ext j
    simp only [siteReflLattice, e, Equiv.trans_apply, Equiv.neg_apply, Equiv.coe_addRight,
      mul_assoc, ← Circle.coe_mul, _root_.inv_zpow, _root_.zpow_neg, inv_inv, ← _root_.zpow_add]
    congr 3
    rw [← _root_.zpow_neg]
    congr 1
    ring
  ext b a
  rw [hshift b a]
  have hz : (z : ℂ) * (z : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero z)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, gaugeMatrix_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Circle.coe_inv]
  fin_cases b <;> fin_cases a
  · simp
  · simp
  · simp; ring
  · simp only [Fin.mk_one, Fin.isValue, Nat.cast_one, sub_self, _root_.zpow_zero, mul_one,
      cons_val', cons_val_zero, cons_val_fin_one, cons_val_one, zero_add, mul_zero, zero_mul]
    rw [mul_right_comm, hz, one_mul]

/-! ### The fourteen symmetry classes and homotopy equivalence classes -/

/-- A continuous loop of gapped `2 × 2` Hermitian Bloch Hamiltonians on the 1D Brillouin zone. -/
def IsGappedBlochLoop (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∀ z : Circle, IsGappedHermitian (H z)

theorem isGappedBlochLoop_def (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    IsGappedBlochLoop H ↔ ∀ z : Circle, IsGappedHermitian (H z) := by
  unfold IsGappedBlochLoop; rfl

@[simp]
theorem isGappedBlochLoop_windingMatrix (n : ℤ) :
    IsGappedBlochLoop (windingMatrix n) :=
  (isGappedBlochLoop_def _).mpr fun z ↦ isGappedHermitian_windingMatrix n z

@[simp]
theorem isGappedBlochLoop_constBlochLoop {A : Matrix (Fin 2) (Fin 2) ℂ} :
    IsGappedBlochLoop (constBlochLoop A) ↔ IsGappedHermitian A := by
  rw [isGappedBlochLoop_def]
  exact ⟨fun h ↦ h 1, fun h _ ↦ h⟩

/-- The fourteen symmetry classes of Table 1. -/
inductive SymmetryClass : Type
  | none
  | thetaPlus
  | thetaMinus
  | cPlus
  | cMinus
  | bondRefl
  | siteRefl
  | chiral
  | bondThetaPlus
  | siteThetaPlus
  | siteAndThetaPlus
  | bondAndThetaPlus
  | cPlusAndThetaPlus
  | cMinusAndThetaPlus
  deriving DecidableEq, Repr

/-- The momentum-space constraint corresponding to each symmetry class in Table 1. -/
def SatisfiesSymmetry (S : SymmetryClass) (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  match S with
  | .none => True
  | .thetaPlus => ∀ z, H z = (H z⁻¹).map star
  | .thetaMinus => ∀ z, H z = sigmaY * (H z⁻¹).map star * sigmaY
  | .cPlus => ∀ z, H z = -(sigmaZ * (H z⁻¹).map star * sigmaZ)
  | .cMinus => ∀ z, H z = -(sigmaY * (H z⁻¹).map star * sigmaY)
  | .bondRefl => ∀ z, H z = sigmaX * H z⁻¹ * sigmaX
  | .siteRefl => ∀ z, H z = gaugeMatrix z * H z⁻¹ * star (gaugeMatrix z)
  | .chiral => ∀ z, H z = -(sigmaZ * H z * sigmaZ)
  | .bondThetaPlus => ∀ z, H z = sigmaX * (H z).map star * sigmaX
  | .siteThetaPlus => ∀ z, H z = gaugeMatrix z * (H z).map star * star (gaugeMatrix z)
  | .siteAndThetaPlus =>
      (∀ z, H z = gaugeMatrix z * H z⁻¹ * star (gaugeMatrix z)) ∧ (∀ z, H z = (H z⁻¹).map star)
  | .bondAndThetaPlus =>
      (∀ z, H z = sigmaX * H z⁻¹ * sigmaX) ∧ (∀ z, H z = (H z⁻¹).map star)
  | .cPlusAndThetaPlus =>
      (∀ z, H z = -(sigmaZ * (H z⁻¹).map star * sigmaZ)) ∧ (∀ z, H z = (H z⁻¹).map star)
  | .cMinusAndThetaPlus =>
      (∀ z, H z = -(sigmaY * (H z⁻¹).map star * sigmaY)) ∧ (∀ z, H z = (H z⁻¹).map star)

@[simp] theorem satisfiesSymmetry_none (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .none H ↔ True := by unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_thetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .thetaPlus H ↔ ∀ z, H z = (H z⁻¹).map star := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_thetaMinus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .thetaMinus H ↔ ∀ z, H z = sigmaY * (H z⁻¹).map star * sigmaY := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_cPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .cPlus H ↔ ∀ z, H z = -(sigmaZ * (H z⁻¹).map star * sigmaZ) := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_cMinus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .cMinus H ↔ ∀ z, H z = -(sigmaY * (H z⁻¹).map star * sigmaY) := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_bondRefl (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .bondRefl H ↔ ∀ z, H z = sigmaX * H z⁻¹ * sigmaX := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_siteRefl (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .siteRefl H ↔ ∀ z, H z = gaugeMatrix z * H z⁻¹ * star (gaugeMatrix z) := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_chiral (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .chiral H ↔ ∀ z, H z = -(sigmaZ * H z * sigmaZ) := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_bondThetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .bondThetaPlus H ↔ ∀ z, H z = sigmaX * (H z).map star * sigmaX := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_siteThetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .siteThetaPlus H ↔
      ∀ z, H z = gaugeMatrix z * (H z).map star * star (gaugeMatrix z) := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_siteAndThetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .siteAndThetaPlus H ↔
      SatisfiesSymmetry .siteRefl H ∧ SatisfiesSymmetry .thetaPlus H := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_bondAndThetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .bondAndThetaPlus H ↔
      SatisfiesSymmetry .bondRefl H ∧ SatisfiesSymmetry .thetaPlus H := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_cPlusAndThetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .cPlusAndThetaPlus H ↔
      SatisfiesSymmetry .cPlus H ∧ SatisfiesSymmetry .thetaPlus H := by
  unfold SatisfiesSymmetry; rfl
@[simp] theorem satisfiesSymmetry_cMinusAndThetaPlus (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)) :
    SatisfiesSymmetry .cMinusAndThetaPlus H ↔
      SatisfiesSymmetry .cMinus H ∧ SatisfiesSymmetry .thetaPlus H := by
  unfold SatisfiesSymmetry; rfl

/-- The type of gapped `2 × 2` Hermitian Bloch Hamiltonians respecting symmetry class `S`. -/
@[ext]
structure GappedSymmLoop (S : SymmetryClass) : Type where
  /-- The underlying continuous loop of `2 × 2` Bloch matrices. -/
  toContinuousMap : C(Circle, Matrix (Fin 2) (Fin 2) ℂ)
  /-- Every matrix along the loop is Hermitian and gapped. -/
  isGapped : IsGappedBlochLoop toContinuousMap
  /-- The loop satisfies the symmetry constraint `S`. -/
  satisfies : SatisfiesSymmetry S toContinuousMap

/-- Two gapped `S`-symmetric Bloch Hamiltonians are homotopic if there is a continuous homotopy
through gapped `S`-symmetric Bloch Hamiltonians interpolating between them. -/
def GappedSymmHomotopic (S : SymmetryClass) (H₀ H₁ : GappedSymmLoop S) : Prop :=
  ContinuousMap.HomotopicWith H₀.toContinuousMap H₁.toContinuousMap
    (fun H ↦ IsGappedBlochLoop H ∧ SatisfiesSymmetry S H)

theorem gappedSymmHomotopic_iff {S : SymmetryClass} (H₀ H₁ : GappedSymmLoop S) :
    GappedSymmHomotopic S H₀ H₁ ↔
      ContinuousMap.HomotopicWith H₀.toContinuousMap H₁.toContinuousMap
        (fun H ↦ IsGappedBlochLoop H ∧ SatisfiesSymmetry S H) := by
  unfold GappedSymmHomotopic; rfl

theorem gappedSymmHomotopic_refl {S : SymmetryClass} (H : GappedSymmLoop S) :
    GappedSymmHomotopic S H H :=
  (gappedSymmHomotopic_iff H H).mpr
    (ContinuousMap.HomotopicWith.refl H.toContinuousMap ⟨H.isGapped, H.satisfies⟩)

theorem gappedSymmHomotopic_symm {S : SymmetryClass} {H₀ H₁ : GappedSymmLoop S}
    (h : GappedSymmHomotopic S H₀ H₁) : GappedSymmHomotopic S H₁ H₀ :=
  (gappedSymmHomotopic_iff H₁ H₀).mpr ((gappedSymmHomotopic_iff H₀ H₁).mp h).symm

theorem gappedSymmHomotopic_trans {S : SymmetryClass} {H₀ H₁ H₂ : GappedSymmLoop S}
    (h₀ : GappedSymmHomotopic S H₀ H₁) (h₁ : GappedSymmHomotopic S H₁ H₂) :
    GappedSymmHomotopic S H₀ H₂ :=
  (gappedSymmHomotopic_iff H₀ H₂).mpr
    (((gappedSymmHomotopic_iff H₀ H₁).mp h₀).trans ((gappedSymmHomotopic_iff H₁ H₂).mp h₁))

/-- The homotopy equivalence relation on gapped `S`-symmetric Bloch Hamiltonians. -/
@[instance_reducible]
def gappedSymmSetoid (S : SymmetryClass) : Setoid (GappedSymmLoop S) where
  r := GappedSymmHomotopic S
  iseqv := ⟨gappedSymmHomotopic_refl, @gappedSymmHomotopic_symm S, @gappedSymmHomotopic_trans S⟩

/-- The set of homotopy equivalence classes of gapped `S`-symmetric `2 × 2` Bloch Hamiltonians. -/
def HomotopyPhaseClass (S : SymmetryClass) : Type :=
  Quotient (gappedSymmSetoid S)

/-- The homotopy equivalence class `[H]` of a gapped `S`-symmetric Bloch Hamiltonian loop. -/
def HomotopyPhaseClass.mk {S : SymmetryClass} (H : GappedSymmLoop S) : HomotopyPhaseClass S :=
  Quotient.mk (gappedSymmSetoid S) H

theorem HomotopyPhaseClass.mk_surjective {S : SymmetryClass} :
    Function.Surjective (HomotopyPhaseClass.mk (S := S)) := by
  unfold HomotopyPhaseClass HomotopyPhaseClass.mk
  exact Quotient.mk_surjective

/-- Induction principle on homotopy phase classes. -/
theorem HomotopyPhaseClass.ind {S : SymmetryClass} {motive : HomotopyPhaseClass S → Prop}
    (h : ∀ H, motive (HomotopyPhaseClass.mk H)) (q : HomotopyPhaseClass S) : motive q := by
  unfold HomotopyPhaseClass HomotopyPhaseClass.mk at *
  exact Quotient.ind h q

/-- Descend a homotopy-invariant function from `GappedSymmLoop S` to `HomotopyPhaseClass S`. -/
def HomotopyPhaseClass.lift {S : SymmetryClass} {α : Sort*}
    (f : GappedSymmLoop S → α) (hf : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → f H₀ = f H₁) :
    HomotopyPhaseClass S → α :=
  Quotient.lift f hf

@[simp]
theorem HomotopyPhaseClass.lift_mk {S : SymmetryClass} {α : Sort*}
    (f : GappedSymmLoop S → α) (hf : ∀ H₀ H₁, GappedSymmHomotopic S H₀ H₁ → f H₀ = f H₁)
    (H : GappedSymmLoop S) :
    HomotopyPhaseClass.lift f hf (HomotopyPhaseClass.mk H) = f H := by
  unfold HomotopyPhaseClass.lift HomotopyPhaseClass.mk
  rfl

@[simp]
theorem HomotopyPhaseClass.mk_eq_mk_iff {S : SymmetryClass} {H₀ H₁ : GappedSymmLoop S} :
    HomotopyPhaseClass.mk H₀ = HomotopyPhaseClass.mk H₁ ↔ GappedSymmHomotopic S H₀ H₁ := by
  unfold HomotopyPhaseClass HomotopyPhaseClass.mk
  exact Quotient.eq (r := gappedSymmSetoid S)

end Papers.arxiv_2212_07529
