module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael D. Benguria, Edgardo Stockmeyer,
   Cristóbal Vallejos, Hanne Van Den Bosch, "A Block-diagonal form for four-component operators
   describing Graphene Quantum Dots", arXiv:2211.07568 (v1), https://arxiv.org/abs/2211.07568.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Pauli Matrices, 2×2 Kronecker Products, and Spinor-Space Rotations

Algebraic identities for the Pauli matrices, `2 × 2` Kronecker products `A ⊗ₖ B`, and the
`SU(2)` spinor-rotation unitaries `exp(i (θ/2) σ₂)` and `exp(i (φ/2) σ₃)` used to diagonalize
four-component graphene Dirac boundary conditions in `arXiv:2211.07568v1`.

## Main declarations

* `Papers.arxiv_2211_07568.sigma0`, `sigma1`, `sigma2`, `sigma3`: the `2 × 2` identity and
  Pauli matrices built on `TauCeti.pauli`.
* `Papers.arxiv_2211_07568.pauli2D`, `pauli3D`: contractions `σ · v` for `v ∈ ℝ²` and
  `vec(σ) · vec(v)` for `vec(v) ∈ ℝ³`.
* `Papers.arxiv_2211_07568.pauli3D_mul_pauli3D`,
  `Papers.arxiv_2211_07568.anticomm_sigmaIndex_pauli3D`: Pauli product and anticommutation
  relations (`(A.3a)`–`(A.3b)`).
* `Papers.arxiv_2211_07568.kron2`: Kronecker product `A ⊗ₖ B` on `Fin 2 × Fin 2`, with
  mixed-product, conjugate-transpose, Hermiticity, trace, and block-diagonal identities.
* `Papers.arxiv_2211_07568.spinorRotZ`, `spinorRotY`, `unitaryNuPolar`, `unitaryNuLat`:
  spinor-space rotation matrices and their conjugation action on `TauCeti.pauli`.

## Source correspondence

* `paper.tex`:
  * Pauli definitions (`paper.tex:86-90`, `147`): `sigma0`, `sigma1`, `sigma2`, `sigma3`,
    `pauli2D`, `pauli3D`.
  * Kronecker product (`paper.tex:144-146`, `198`): `kron2`, `kron2_mul_kron2`.
  * Spinor rotations (`paper.tex:187`, `202`, `208-218`): `spinorRotZ`, `spinorRotY`,
    `unitaryNuPolar`, `unitaryNuLat`, `spinorRotZ_conj_pauli3D`, `spinorRotY_conj_pauli3D`.
  * Pauli identities (`\label{ap:relation1}`, `paper.tex:468-469`):
    `pauli3D_mul_pauli3D`, `anticomm_sigmaIndex_pauli3D`.
-/

@[expose] public section

open Matrix Complex
open scoped Kronecker Real

namespace Papers.arxiv_2211_07568

/-- Abbreviation for `2 × 2` complex matrices. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-- Abbreviation for `4 × 4` Kronecker-indexed complex matrices on `Fin 2 × Fin 2`. -/
abbrev Mat4 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-! ### Pauli matrices and contractions -/

/-- The `2 × 2` identity matrix `σ₀`. -/
noncomputable def sigma0 : Mat2 := 1

/-- The first Pauli matrix `σ₁ = !![0, 1; 1, 0]`. -/
noncomputable def sigma1 : Mat2 := TauCeti.pauli ![1, 0, 0]

/-- The second Pauli matrix `σ₂ = !![0, -i; i, 0]`. -/
noncomputable def sigma2 : Mat2 := TauCeti.pauli ![0, 1, 0]

/-- The third Pauli matrix `σ₃ = !![1, 0; 0, -1]`. -/
noncomputable def sigma3 : Mat2 := TauCeti.pauli ![0, 0, 1]

/-- Indexing `{σ₀, σ₁, σ₂, σ₃}` by `Fin 4`. -/
noncomputable def sigmaIndex : Fin 4 → Mat2
  | 0 => sigma0
  | 1 => sigma1
  | 2 => sigma2
  | 3 => sigma3

/-- Contraction `vec(σ) · vec(v) = v₀ σ₁ + v₁ σ₂ + v₂ σ₃` for `v : Fin 3 → ℝ`. -/
noncomputable def pauli3D (v : Fin 3 → ℝ) : Mat2 := TauCeti.pauli v

/-- Contraction `σ · v = v₀ σ₁ + v₁ σ₂` for `v : Fin 2 → ℝ`. -/
noncomputable def pauli2D (v : Fin 2 → ℝ) : Mat2 := TauCeti.pauli ![v 0, v 1, 0]

theorem sigma0_def : sigma0 = 1 := rfl

theorem sigma1_def : sigma1 = TauCeti.pauli ![1, 0, 0] := rfl

theorem sigma2_def : sigma2 = TauCeti.pauli ![0, 1, 0] := rfl

theorem sigma3_def : sigma3 = TauCeti.pauli ![0, 0, 1] := rfl

theorem pauli3D_def (v : Fin 3 → ℝ) : pauli3D v = TauCeti.pauli v := rfl

theorem pauli2D_def (v : Fin 2 → ℝ) : pauli2D v = TauCeti.pauli ![v 0, v 1, 0] := rfl

@[simp]
theorem sigma0_apply : sigma0 = !![(1 : ℂ), 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma0]

@[simp]
theorem sigma1_apply : sigma1 = !![(0 : ℂ), 1; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma1, TauCeti.pauli_apply]

@[simp]
theorem sigma2_apply : sigma2 = !![(0 : ℂ), -I; I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma2, TauCeti.pauli_apply]

@[simp]
theorem sigma3_apply : sigma3 = !![(1 : ℂ), 0; 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma3, TauCeti.pauli_apply]

@[simp]
theorem sigmaIndex_zero : sigmaIndex 0 = sigma0 := rfl

@[simp]
theorem sigmaIndex_one : sigmaIndex 1 = sigma1 := rfl

@[simp]
theorem sigmaIndex_two : sigmaIndex 2 = sigma2 := rfl

@[simp]
theorem sigmaIndex_three : sigmaIndex 3 = sigma3 := rfl

theorem pauli3D_apply (v : Fin 3 → ℝ) :
    pauli3D v = !![(v 2 : ℂ), v 0 - v 1 * I; v 0 + v 1 * I, -(v 2 : ℂ)] :=
  TauCeti.pauli_apply v

theorem pauli2D_apply (v : Fin 2 → ℝ) :
    pauli2D v = !![(0 : ℂ), v 0 - v 1 * I; v 0 + v 1 * I, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2D, TauCeti.pauli_apply]

theorem pauli3D_eq_linear_comb (v : Fin 3 → ℝ) :
    pauli3D v = (v 0 : ℂ) • sigma1 + (v 1 : ℂ) • sigma2 + (v 2 : ℂ) • sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D_apply]; ring

theorem pauli2D_eq_linear_comb (v : Fin 2 → ℝ) :
    pauli2D v = (v 0 : ℂ) • sigma1 + (v 1 : ℂ) • sigma2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauli2D_apply]; ring

theorem isHermitian_sigma0 : sigma0.IsHermitian := isHermitian_one

theorem isHermitian_sigma1 : sigma1.IsHermitian := TauCeti.isHermitian_pauli _

theorem isHermitian_sigma2 : sigma2.IsHermitian := TauCeti.isHermitian_pauli _

theorem isHermitian_sigma3 : sigma3.IsHermitian := TauCeti.isHermitian_pauli _

@[simp]
theorem isHermitian_sigmaIndex (j : Fin 4) : (sigmaIndex j).IsHermitian := by
  fin_cases j
  · exact isHermitian_sigma0
  · exact isHermitian_sigma1
  · exact isHermitian_sigma2
  · exact isHermitian_sigma3

@[simp]
theorem isHermitian_pauli3D (v : Fin 3 → ℝ) : (pauli3D v).IsHermitian :=
  TauCeti.isHermitian_pauli v

@[simp]
theorem isHermitian_pauli2D (v : Fin 2 → ℝ) : (pauli2D v).IsHermitian :=
  TauCeti.isHermitian_pauli _

@[simp]
theorem trace_pauli3D (v : Fin 3 → ℝ) : (pauli3D v).trace = 0 :=
  TauCeti.trace_pauli v

@[simp]
theorem trace_pauli2D (v : Fin 2 → ℝ) : (pauli2D v).trace = 0 :=
  TauCeti.trace_pauli _

/-- Product formula `(vec(σ) · vec(a))(vec(σ) · vec(b)) = (a · b) σ₀ + i vec(σ) · (a × b)`. -/
theorem pauli3D_mul_pauli3D (a b : Fin 3 → ℝ) :
    pauli3D a * pauli3D b = ((a ⬝ᵥ b : ℝ) : ℂ) • sigma0 + I • pauli3D (a ⨯₃ b) :=
  TauCeti.pauli_mul_pauli a b

/-- Square formula `(vec(σ) · vec(a))² = (a · a) σ₀`. -/
theorem pauli3D_mul_self (a : Fin 3 → ℝ) :
    pauli3D a * pauli3D a = ((a ⬝ᵥ a : ℝ) : ℂ) • sigma0 :=
  TauCeti.pauli_mul_self a

/-- Anticommutator `{σⱼ, vec(σ) · vec(a)}`: equals `2 (vec(σ) · vec(a))` for `j = 0`, and
`2 a_{j-1} σ₀` for `j ∈ {1, 2, 3}`. -/
theorem anticomm_sigmaIndex_pauli3D (j : Fin 4) (a : Fin 3 → ℝ) :
    sigmaIndex j * pauli3D a + pauli3D a * sigmaIndex j =
      if j = 0 then (2 : ℂ) • pauli3D a
      else (2 * (a ⟨j.1 - 1, by omega⟩ : ℂ)) • sigma0 := by
  fin_cases j
  · ext i k; fin_cases i <;> fin_cases k <;> simp [sigmaIndex, sigma0, pauli3D_apply] <;> ring
  · simp only [Fin.isValue]
    ext i k; fin_cases i <;> fin_cases k <;> simp [pauli3D_apply, sigma0] <;> ring
  · simp only [Fin.isValue]
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [pauli3D_apply, sigma0] <;> ring_nf <;> simp [I_sq]
  · simp only [Fin.isValue]
    ext i k; fin_cases i <;> fin_cases k <;> simp [pauli3D_apply, sigma0] <;> ring

/-- Anticommutator of two 3D Pauli contractions:
`{vec(σ) · vec(a), vec(σ) · vec(b)} = 2 (a · b) σ₀`. -/
theorem anticomm_pauli3D (a b : Fin 3 → ℝ) :
    pauli3D a * pauli3D b + pauli3D b * pauli3D a = (2 * ((a ⬝ᵥ b : ℝ) : ℂ)) • sigma0 := by
  simp only [pauli3D_def]
  rw [TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli, dotProduct_comm b a, ← cross_anticomm,
    map_neg]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma0] <;> ring

/-- If `a` and `b` are orthogonal in `ℝ³`, then `vec(σ) · vec(a)` and `vec(σ) · vec(b)`
anticommute. -/
theorem anticomm_pauli3D_of_dotProduct_eq_zero {a b : Fin 3 → ℝ} (hab : a ⬝ᵥ b = 0) :
    pauli3D a * pauli3D b + pauli3D b * pauli3D a = 0 := by
  rw [anticomm_pauli3D, hab]
  simp

/-! ### 2×2 Kronecker product `A ⊗ₖ B` -/

/-- The Kronecker product `A ⊗ₖ B` of two `2 × 2` complex matrices. -/
noncomputable def kron2 (A B : Mat2) : Mat4 := A ⊗ₖ B

theorem kron2_def (A B : Mat2) : kron2 A B = A ⊗ₖ B := rfl

@[simp]
theorem kron2_apply (A B : Mat2) (i k : Fin 2) (j l : Fin 2) :
    kron2 A B (i, j) (k, l) = A i k * B j l :=
  kroneckerMap_apply _ A B (i, j) (k, l)

theorem kron2_one_one : kron2 sigma0 sigma0 = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [kron2, sigma0]

/-- Mixed-product property `(A ⊗ₖ B)(C ⊗ₖ D) = (AC) ⊗ₖ (BD)`. -/
theorem kron2_mul_kron2 (A B C D : Mat2) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  simp only [kron2_def]
  exact (mul_kronecker_mul A C B D).symm

theorem kron2_add_left (A B C : Mat2) : kron2 (A + B) C = kron2 A C + kron2 B C :=
  add_kronecker A B C

theorem kron2_add_right (A B C : Mat2) : kron2 A (B + C) = kron2 A B + kron2 A C :=
  kronecker_add A B C

theorem kron2_smul_left (c : ℂ) (A B : Mat2) : kron2 (c • A) B = c • kron2 A B :=
  smul_kronecker c A B

theorem kron2_smul_right (c : ℂ) (A B : Mat2) : kron2 A (c • B) = c • kron2 A B :=
  kronecker_smul c A B

theorem kron2_conjTranspose (A B : Mat2) : (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [kron2_apply, conjTranspose_apply]

theorem kron2_isHermitian {A B : Mat2} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (kron2 A B).IsHermitian := by
  rw [IsHermitian, kron2_conjTranspose, hA.eq, hB.eq]

@[simp]
theorem kron2_trace (A B : Mat2) : (kron2 A B).trace = A.trace * B.trace := by
  simp only [trace, diag, kron2_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]

/-- Block-diagonal direct sum `B₁ ⊕ B₂` of two `2 × 2` matrices as a `4 × 4` matrix on
`Fin 2 × Fin 2`. -/
noncomputable def blockDiag2 (B₁ B₂ : Mat2) : Mat4 :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.1 = 0 then B₁ p.2 q.2 else B₂ p.2 q.2) else 0

@[simp]
theorem blockDiag2_apply_zero_zero (B₁ B₂ : Mat2) (j l : Fin 2) :
    blockDiag2 B₁ B₂ (0, j) (0, l) = B₁ j l := rfl

@[simp]
theorem blockDiag2_apply_one_one (B₁ B₂ : Mat2) (j l : Fin 2) :
    blockDiag2 B₁ B₂ (1, j) (1, l) = B₂ j l := rfl

@[simp]
theorem blockDiag2_apply_zero_one (B₁ B₂ : Mat2) (j l : Fin 2) :
    blockDiag2 B₁ B₂ (0, j) (1, l) = 0 := rfl

@[simp]
theorem blockDiag2_apply_one_zero (B₁ B₂ : Mat2) (j l : Fin 2) :
    blockDiag2 B₁ B₂ (1, j) (0, l) = 0 := rfl

/-- `σ₀ ⊗ₖ A + σ₃ ⊗ₖ B = blockDiag2 (A + B) (A - B)`. -/
theorem kron2_sigma0_add_kron2_sigma3 (A B : Mat2) :
    kron2 sigma0 A + kron2 sigma3 B = blockDiag2 (A + B) (A - B) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases k <;> simp [blockDiag2, sub_eq_add_neg]

/-! ### Spinor-space SU(2) rotations -/

/-- Spinor rotation `exp(i (φ / 2) σ₃) = cos(φ / 2) σ₀ + i sin(φ / 2) σ₃`. -/
noncomputable def spinorRotZ (φ : ℝ) : Mat2 :=
  (Real.cos (φ / 2) : ℂ) • sigma0 + (I * (Real.sin (φ / 2) : ℂ)) • sigma3

/-- Spinor rotation `exp(i (θ / 2) σ₂) = cos(θ / 2) σ₀ + i sin(θ / 2) σ₂`. -/
noncomputable def spinorRotY (θ : ℝ) : Mat2 :=
  (Real.cos (θ / 2) : ℂ) • sigma0 + (I * (Real.sin (θ / 2) : ℂ)) • sigma2

theorem spinorRotZ_apply (φ : ℝ) :
    spinorRotZ φ = !![(Real.cos (φ / 2) : ℂ) + I * Real.sin (φ / 2), 0;
      0, (Real.cos (φ / 2) : ℂ) - I * Real.sin (φ / 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinorRotZ]; ring

theorem spinorRotY_apply (θ : ℝ) :
    spinorRotY θ = !![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ);
      -(Real.sin (θ / 2) : ℂ), (Real.cos (θ / 2) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinorRotY] <;> ring_nf <;> simp [I_sq]

@[simp]
theorem spinorRotZ_conjTranspose (φ : ℝ) : (spinorRotZ φ)ᴴ = spinorRotZ (-φ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinorRotZ_apply, conjTranspose_apply, neg_div,
      Real.cos_neg, Real.sin_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

@[simp]
theorem spinorRotY_conjTranspose (θ : ℝ) : (spinorRotY θ)ᴴ = spinorRotY (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinorRotY_apply, conjTranspose_apply, neg_div,
      Real.cos_neg, Real.sin_neg, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem spinorRotZ_mul_conjTranspose (φ : ℝ) : spinorRotZ φ * (spinorRotZ φ)ᴴ = 1 := by
  have hsc : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinorRotZ_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hsc - I_sq * (Real.sin (φ / 2) : ℂ) ^ 2
  · linear_combination hsc - I_sq * (Real.sin (φ / 2) : ℂ) ^ 2

theorem conjTranspose_mul_spinorRotZ (φ : ℝ) : (spinorRotZ φ)ᴴ * spinorRotZ φ = 1 := by
  have hsc : (Real.cos (φ / 2) : ℂ) ^ 2 + (Real.sin (φ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (φ / 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinorRotZ_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hsc - I_sq * (Real.sin (φ / 2) : ℂ) ^ 2
  · linear_combination hsc - I_sq * (Real.sin (φ / 2) : ℂ) ^ 2

theorem spinorRotY_mul_conjTranspose (θ : ℝ) : spinorRotY θ * (spinorRotY θ)ᴴ = 1 := by
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinorRotY_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

theorem conjTranspose_mul_spinorRotY (θ : ℝ) : (spinorRotY θ)ᴴ * spinorRotY θ = 1 := by
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinorRotY_apply,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination hsc
  · ring
  · ring
  · linear_combination hsc

/-- Conjugation by `exp(i (φ / 2) σ₃)` rotates the `(x, y)` components of `vec(σ) · vec(v)`
clockwise by `φ`. -/
theorem spinorRotZ_conj_pauli3D (φ r z : ℝ) :
    spinorRotZ φ * pauli3D ![r * Real.cos φ, r * Real.sin φ, z] * (spinorRotZ φ)ᴴ =
      pauli3D ![r, 0, z] := by
  have hcos : Real.cos φ = Real.cos (φ / 2) ^ 2 - Real.sin (φ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (φ / 2)
    have h2 := Real.cos_sq_add_sin_sq (φ / 2)
    have h3 : 2 * (φ / 2) = φ := by ring
    rw [h3] at h1
    linarith
  have hsin : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    have := Real.sin_two_mul (φ / 2)
    have h2 : 2 * (φ / 2) = φ := by ring
    rw [h2] at this
    exact this
  have hsc : Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (φ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp only [spinorRotZ_apply, hcos, hsin, pauli3D_apply, Fin.isValue, cons_val,
      cons_val_zero, ofReal_mul, ofReal_sub, cons_val_one, ofReal_ofNat, cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, smul_cons, smul_eq_mul,
      smul_empty, tail_cons, zero_smul, empty_vecMul, add_zero, mul_neg, zero_add, empty_mul,
      Equiv.symm_apply_apply, Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, of_apply,
      cons_val', cons_val_fin_one, conjTranspose_apply, RCLike.star_def, Fin.sum_univ_two,
      map_add, map_sub, map_zero, conj_ofReal, map_mul, conj_I, neg_mul, mul_zero, mul_one,
      mul_re, add_re, sub_re, neg_re, ofReal_re, re_ofNat, I_re, zero_mul, I_im, ofReal_im,
      im_ofNat, sub_self, add_im, sub_im, mul_im, one_mul, sub_zero, zero_sub, neg_zero,
      neg_im, sub_neg_eq_add, ofReal_zero]
  all_goals first
    | ring1
    | linear_combination z * hsc
    | linear_combination -z * hsc
    | linear_combination r * (Real.cos (φ / 2) ^ 2 + Real.sin (φ / 2) ^ 2 + 1) * hsc

/-- Conjugation by `exp(i (θ / 2) σ₂)` rotates `sin θ σ₁ + cos θ σ₃` into `σ₃`. -/
theorem spinorRotY_conj_pauli3D (θ : ℝ) :
    spinorRotY θ * pauli3D ![Real.sin θ, 0, Real.cos θ] * (spinorRotY θ)ᴴ = sigma3 := by
  have hcos : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (θ / 2)
    have h2 := Real.cos_sq_add_sin_sq (θ / 2)
    have h3 : 2 * (θ / 2) = θ := by ring
    rw [h3] at h1
    linarith
  have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this
    exact this
  have hsc : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  have hcosC : (Real.cos θ : ℂ) = (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 := by
    exact_mod_cast hcos
  have hsinC : (Real.sin θ : ℂ) = 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) := by
    exact_mod_cast hsin
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, spinorRotY_apply, pauli3D_apply, hcosC, hsinC,
      -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination ((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 + 1) * hsc
  · ring
  · ring
  · linear_combination -((Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 + 1) * hsc

/-- The `4 × 4` spinor-space unitary
`U_{vec(ν)} = (exp(i (θ_ν / 2) σ₂) exp(i (φ_ν / 2) σ₃)) ⊗ₖ σ₀` for the polar parameterization
`vec(ν) = (cos φ_ν sin θ_ν, sin φ_ν sin θ_ν, cos θ_ν)ᵀ` (`paper.tex:187`, `209`). -/
noncomputable def unitaryNuPolar (θν φν : ℝ) : Mat4 :=
  kron2 (spinorRotY θν * spinorRotZ φν) sigma0

/-- The `4 × 4` spinor-space unitary
`U'_{vec(ν)} = (exp(i (π / 4 - θ_ν / 2) σ₂) exp(i (φ_ν / 2) σ₃)) ⊗ₖ σ₀` for the latitude
parameterization `vec(ν) = (cos φ_ν cos θ_ν, sin φ_ν cos θ_ν, sin θ_ν)ᵀ`
(`paper.tex:154`, `186`). -/
noncomputable def unitaryNuLat (θν φν : ℝ) : Mat4 :=
  unitaryNuPolar (π / 2 - θν) φν

theorem unitaryNuPolar_mul_conjTranspose (θν φν : ℝ) :
    unitaryNuPolar θν φν * (unitaryNuPolar θν φν)ᴴ = 1 := by
  have h1 : spinorRotY θν * spinorRotZ φν * (spinorRotY θν * spinorRotZ φν)ᴴ = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (spinorRotZ φν),
      spinorRotZ_mul_conjTranspose, one_mul, spinorRotY_mul_conjTranspose]
  rw [unitaryNuPolar, kron2_conjTranspose, kron2_mul_kron2, isHermitian_sigma0.eq, sigma0_def,
    one_mul, h1, ← sigma0_def, kron2_one_one]

theorem conjTranspose_mul_unitaryNuPolar (θν φν : ℝ) :
    (unitaryNuPolar θν φν)ᴴ * unitaryNuPolar θν φν = 1 := by
  have h1 : (spinorRotY θν * spinorRotZ φν)ᴴ * (spinorRotY θν * spinorRotZ φν) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (spinorRotY θν)ᴴ,
      conjTranspose_mul_spinorRotY, one_mul, conjTranspose_mul_spinorRotZ]
  rw [unitaryNuPolar, kron2_conjTranspose, kron2_mul_kron2, isHermitian_sigma0.eq, sigma0_def,
    one_mul, h1, ← sigma0_def, kron2_one_one]

theorem unitaryNuPolar_mem_unitaryGroup (θν φν : ℝ) :
    unitaryNuPolar θν φν ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]
  exact unitaryNuPolar_mul_conjTranspose θν φν

theorem unitaryNuLat_mul_conjTranspose (θν φν : ℝ) :
    unitaryNuLat θν φν * (unitaryNuLat θν φν)ᴴ = 1 :=
  unitaryNuPolar_mul_conjTranspose (π / 2 - θν) φν

theorem conjTranspose_mul_unitaryNuLat (θν φν : ℝ) :
    (unitaryNuLat θν φν)ᴴ * unitaryNuLat θν φν = 1 :=
  conjTranspose_mul_unitaryNuPolar (π / 2 - θν) φν

theorem unitaryNuLat_mem_unitaryGroup (θν φν : ℝ) :
    unitaryNuLat θν φν ∈ unitaryGroup (Fin 2 × Fin 2) ℂ :=
  unitaryNuPolar_mem_unitaryGroup (π / 2 - θν) φν

end Papers.arxiv_2211_07568
