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

public import Papers.arxiv_2211_07568.PauliKronecker

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Graphene Dirac Boundary Matrices, Unitary Block-Diagonalization, and Classification

Boundary condition matrices `m_η` and `M_Γ` for two- and four-component graphene Dirac
operators on planar domains, their unitary block-diagonalization (`Proposition 2.1`), and the
general classification of admissible symmetric boundary matrices (`Appendix A`) in
`arXiv:2211.07568v1`.

## Main declarations

* `Papers.arxiv_2211_07568.IsUnitNormal2D`, `Papers.arxiv_2211_07568.tangentOfNormal`:
  unit outward normal `n ∈ ℝ²` and positively oriented unit tangent `t = (-n₁, n₀)ᵀ`.
* `Papers.arxiv_2211_07568.normalVec1`, `Papers.arxiv_2211_07568.normalVec2`:
  orthonormal 3D frame vectors `vec(n)₁`, `vec(n)₂` orthogonal to `(n₀, n₁, 0)ᵀ`.
* `Papers.arxiv_2211_07568.boundaryMat2`: two-component boundary matrix
  `m_η = cos η (σ · t) + sin η σ₃`.
* `Papers.arxiv_2211_07568.boundaryMat4Polar`, `Papers.arxiv_2211_07568.boundaryMat4Lat`:
  four-parameter boundary matrices `M_Γ` in polar and latitude conventions.
* `Papers.arxiv_2211_07568.etaPlus`, `Papers.arxiv_2211_07568.etaMinus`,
  `Papers.arxiv_2211_07568.unitaryNuPolar_conj_boundaryMat4Polar`,
  `Papers.arxiv_2211_07568.unitaryNuLat_conj_boundaryMat4Lat`: matrix identity of
  `Proposition 2.1`.
* `Papers.arxiv_2211_07568.IsAdmissibleBoundaryMat`,
  `Papers.arxiv_2211_07568.boundaryCurrent_eq_zero`,
  `Papers.arxiv_2211_07568.eq_sum_pauliCoeff`,
  `Papers.arxiv_2211_07568.anticomm_pauli2D_iff_pauliCoeff`,
  `Papers.arxiv_2211_07568.exists_params_boundaryMat4Polar_of_isAdmissible`,
  `Papers.arxiv_2211_07568.exists_params_boundaryMat4Lat_of_isAdmissible`:
  Appendix A derivation and classification.
-/

@[expose] public section

open Matrix Complex
open scoped Kronecker Real

namespace Papers.arxiv_2211_07568

/-! ### 2D unit normals, tangents, and 3D tangent-normal frames -/

/-- Predicate asserting that `n : Fin 2 → ℝ` is a unit vector in `ℝ²`. -/
def IsUnitNormal2D (n : Fin 2 → ℝ) : Prop :=
  n 0 ^ 2 + n 1 ^ 2 = 1

theorem isUnitNormal2D_def (n : Fin 2 → ℝ) :
    IsUnitNormal2D n ↔ n 0 ^ 2 + n 1 ^ 2 = 1 := Iff.rfl

/-- Positively oriented unit tangent `t(n) = (-n₁, n₀)ᵀ` associated to an outward normal `n`. -/
def tangentOfNormal (n : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-n 1, n 0]

@[simp]
theorem tangentOfNormal_zero (n : Fin 2 → ℝ) : tangentOfNormal n 0 = -n 1 := rfl

@[simp]
theorem tangentOfNormal_one (n : Fin 2 → ℝ) : tangentOfNormal n 1 = n 0 := rfl

theorem tangentOfNormal_norm_sq {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    (tangentOfNormal n) 0 ^ 2 + (tangentOfNormal n) 1 ^ 2 = 1 := by
  simp only [tangentOfNormal_zero, tangentOfNormal_one]
  linarith

theorem det_normal_tangent {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1) :
    n 0 * tangentOfNormal n 1 - n 1 * tangentOfNormal n 0 = 1 := by
  simp only [tangentOfNormal_zero, tangentOfNormal_one]
  linarith

theorem dotProduct_normal_tangent (n : Fin 2 → ℝ) :
    n ⬝ᵥ tangentOfNormal n = 0 := by
  simp only [dotProduct, Fin.sum_univ_two, tangentOfNormal_zero, tangentOfNormal_one]
  ring

/-- First rotated tangent-normal vector `vec(n)₁ = (t₀ cos Θ, t₁ cos Θ, -sin Θ)ᵀ`. -/
noncomputable def normalVec1 (t : Fin 2 → ℝ) (Θ : ℝ) : Fin 3 → ℝ :=
  ![t 0 * Real.cos Θ, t 1 * Real.cos Θ, -Real.sin Θ]

/-- Second rotated tangent-normal vector `vec(n)₂ = (t₀ sin Θ, t₁ sin Θ, cos Θ)ᵀ`. -/
noncomputable def normalVec2 (t : Fin 2 → ℝ) (Θ : ℝ) : Fin 3 → ℝ :=
  ![t 0 * Real.sin Θ, t 1 * Real.sin Θ, Real.cos Θ]

theorem normalVec1_dot_self {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (Θ : ℝ) :
    normalVec1 t Θ ⬝ᵥ normalVec1 t Θ = 1 := by
  simp only [normalVec1, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  have hsc := Real.cos_sq_add_sin_sq Θ
  calc
    t 0 * Real.cos Θ * (t 0 * Real.cos Θ) + t 1 * Real.cos Θ * (t 1 * Real.cos Θ) +
        -Real.sin Θ * -Real.sin Θ
      = (t 0 ^ 2 + t 1 ^ 2) * Real.cos Θ ^ 2 + Real.sin Θ ^ 2 := by ring
    _ = 1 * Real.cos Θ ^ 2 + Real.sin Θ ^ 2 := by rw [ht]
    _ = 1 := by linarith

theorem normalVec2_dot_self {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (Θ : ℝ) :
    normalVec2 t Θ ⬝ᵥ normalVec2 t Θ = 1 := by
  simp only [normalVec2, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  have hsc := Real.cos_sq_add_sin_sq Θ
  calc
    t 0 * Real.sin Θ * (t 0 * Real.sin Θ) + t 1 * Real.sin Θ * (t 1 * Real.sin Θ) +
        Real.cos Θ * Real.cos Θ
      = (t 0 ^ 2 + t 1 ^ 2) * Real.sin Θ ^ 2 + Real.cos Θ ^ 2 := by ring
    _ = 1 * Real.sin Θ ^ 2 + Real.cos Θ ^ 2 := by rw [ht]
    _ = 1 := by linarith

theorem normalVec1_dot_normalVec2 {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (Θ : ℝ) :
    normalVec1 t Θ ⬝ᵥ normalVec2 t Θ = 0 := by
  simp only [normalVec1, normalVec2, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  calc
    t 0 * Real.cos Θ * (t 0 * Real.sin Θ) + t 1 * Real.cos Θ * (t 1 * Real.sin Θ) +
        -Real.sin Θ * Real.cos Θ
      = ((t 0 ^ 2 + t 1 ^ 2) - 1) * Real.cos Θ * Real.sin Θ := by ring
    _ = 0 := by rw [ht]; ring

theorem normalVec1_dot_normal {n t : Fin 2 → ℝ} (hnt : n ⬝ᵥ t = 0) (Θ : ℝ) :
    normalVec1 t Θ ⬝ᵥ ![n 0, n 1, 0] = 0 := by
  have hnt' : n 0 * t 0 + n 1 * t 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hnt
  simp only [normalVec1, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  linear_combination Real.cos Θ * hnt'

theorem normalVec2_dot_normal {n t : Fin 2 → ℝ} (hnt : n ⬝ᵥ t = 0) (Θ : ℝ) :
    normalVec2 t Θ ⬝ᵥ ![n 0, n 1, 0] = 0 := by
  have hnt' : n 0 * t 0 + n 1 * t 1 = 0 := by
    simpa [dotProduct, Fin.sum_univ_two] using hnt
  simp only [normalVec2, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  linear_combination Real.sin Θ * hnt'

/-! ### Two-component boundary matrix `m_η` -/

/-- Two-component Dirac boundary matrix `m_η = cos η (σ · t) + sin η σ₃`. -/
noncomputable def boundaryMat2 (η : ℝ) (t : Fin 2 → ℝ) : Mat2 :=
  (Real.cos η : ℂ) • pauli2D t + (Real.sin η : ℂ) • sigma3

theorem boundaryMat2_def (η : ℝ) (t : Fin 2 → ℝ) :
    boundaryMat2 η t = (Real.cos η : ℂ) • pauli2D t + (Real.sin η : ℂ) • sigma3 := rfl

theorem boundaryMat2_eq_pauli3D (η : ℝ) (t : Fin 2 → ℝ) :
    boundaryMat2 η t = pauli3D ![t 0 * Real.cos η, t 1 * Real.cos η, Real.sin η] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boundaryMat2, pauli2D_apply, pauli3D_apply] <;> ring

@[simp]
theorem isHermitian_boundaryMat2 (η : ℝ) (t : Fin 2 → ℝ) :
    (boundaryMat2 η t).IsHermitian := by
  rw [boundaryMat2_eq_pauli3D]
  exact isHermitian_pauli3D _

theorem boundaryMat2_mul_self {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (η : ℝ) :
    boundaryMat2 η t * boundaryMat2 η t = 1 := by
  rw [boundaryMat2_eq_pauli3D, pauli3D_mul_self]
  have hdot : ![t 0 * Real.cos η, t 1 * Real.cos η, Real.sin η] ⬝ᵥ
      ![t 0 * Real.cos η, t 1 * Real.cos η, Real.sin η] = 1 := by
    simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
      tail_cons, head_cons]
    have hsc := Real.cos_sq_add_sin_sq η
    calc
      t 0 * Real.cos η * (t 0 * Real.cos η) + t 1 * Real.cos η * (t 1 * Real.cos η) +
          Real.sin η * Real.sin η
        = (t 0 ^ 2 + t 1 ^ 2) * Real.cos η ^ 2 + Real.sin η ^ 2 := by ring
      _ = 1 * Real.cos η ^ 2 + Real.sin η ^ 2 := by rw [ht]
      _ = 1 := by linarith
  rw [hdot, ofReal_one, one_smul, sigma0_def]

theorem boundaryMat2_sq {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (η : ℝ) :
    boundaryMat2 η t ^ 2 = 1 := by
  rw [sq, boundaryMat2_mul_self ht η]

@[simp]
theorem trace_boundaryMat2 (η : ℝ) (t : Fin 2 → ℝ) :
    (boundaryMat2 η t).trace = 0 := by
  rw [boundaryMat2_eq_pauli3D]
  exact trace_pauli3D _

theorem anticomm_pauli2D_boundaryMat2 (η : ℝ) (n : Fin 2 → ℝ) :
    pauli2D n * boundaryMat2 η (tangentOfNormal n) +
      boundaryMat2 η (tangentOfNormal n) * pauli2D n = 0 := by
  rw [pauli2D_def, ← pauli3D_def, boundaryMat2_eq_pauli3D]
  refine anticomm_pauli3D_of_dotProduct_eq_zero ?_
  simp only [dotProduct, Fin.sum_univ_three, tangentOfNormal_zero, tangentOfNormal_one,
    cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons]
  ring

/-! ### Four-component boundary matrices `M_Γ` -/

/-- Spinor unit vector `vec(ν) = (cos φ_ν sin θ_ν, sin φ_ν sin θ_ν, cos θ_ν)ᵀ`
(polar convention, `paper.tex:209`). -/
noncomputable def nuVecPolar (θν φν : ℝ) : Fin 3 → ℝ :=
  ![Real.cos φν * Real.sin θν, Real.sin φν * Real.sin θν, Real.cos θν]

/-- Spinor unit vector `vec(ν) = (cos φ_ν cos θ_ν, sin φ_ν cos θ_ν, sin θ_ν)ᵀ`
(latitude convention, `paper.tex:154`, `186`, `496`). -/
noncomputable def nuVecLat (θν φν : ℝ) : Fin 3 → ℝ :=
  ![Real.cos φν * Real.cos θν, Real.sin φν * Real.cos θν, Real.sin θν]

theorem nuVecLat_eq_nuVecPolar (θν φν : ℝ) :
    nuVecLat θν φν = nuVecPolar (Real.pi / 2 - θν) φν := by
  ext i
  fin_cases i <;> simp [nuVecLat, nuVecPolar, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]

theorem nuVecPolar_dot_self (θν φν : ℝ) :
    nuVecPolar θν φν ⬝ᵥ nuVecPolar θν φν = 1 := by
  simp only [nuVecPolar, dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one,
    cons_val_two, tail_cons, head_cons]
  have h1 := Real.cos_sq_add_sin_sq φν
  have h2 := Real.cos_sq_add_sin_sq θν
  calc
    Real.cos φν * Real.sin θν * (Real.cos φν * Real.sin θν) +
        Real.sin φν * Real.sin θν * (Real.sin φν * Real.sin θν) + Real.cos θν * Real.cos θν
      = (Real.cos φν ^ 2 + Real.sin φν ^ 2) * Real.sin θν ^ 2 + Real.cos θν ^ 2 := by ring
    _ = 1 * Real.sin θν ^ 2 + Real.cos θν ^ 2 := by rw [h1]
    _ = 1 := by linarith

theorem nuVecLat_dot_self (θν φν : ℝ) :
    nuVecLat θν φν ⬝ᵥ nuVecLat θν φν = 1 := by
  rw [nuVecLat_eq_nuVecPolar]
  exact nuVecPolar_dot_self _ _

/-- Four-component boundary matrix `M_Γ` in the polar `vec(ν)` convention. -/
noncomputable def boundaryMat4Polar (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) : Mat4 :=
  (Real.sin Λ : ℂ) • kron2 sigma0 (pauli3D (normalVec1 t Θ)) +
    (Real.cos Λ : ℂ) • kron2 (pauli3D (nuVecPolar θν φν)) (pauli3D (normalVec2 t Θ))

/-- Four-component boundary matrix `M_Γ` in the latitude `vec(ν)`
convention (`paper.tex:154-157`). -/
noncomputable def boundaryMat4Lat (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) : Mat4 :=
  (Real.sin Λ : ℂ) • kron2 sigma0 (pauli3D (normalVec1 t Θ)) +
    (Real.cos Λ : ℂ) • kron2 (pauli3D (nuVecLat θν φν)) (pauli3D (normalVec2 t Θ))

theorem boundaryMat4Lat_eq_polar (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    boundaryMat4Lat Λ Θ θν φν t = boundaryMat4Polar Λ Θ (Real.pi / 2 - θν) φν t := by
  simp only [boundaryMat4Lat, boundaryMat4Polar, nuVecLat_eq_nuVecPolar]

private lemma isHermitian_smul_real {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

@[simp]
theorem isHermitian_boundaryMat4Polar (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    (boundaryMat4Polar Λ Θ θν φν t).IsHermitian :=
  (isHermitian_smul_real (Real.sin Λ)
      (kron2_isHermitian isHermitian_sigma0 (isHermitian_pauli3D _))).add
    (isHermitian_smul_real (Real.cos Λ)
      (kron2_isHermitian (isHermitian_pauli3D _) (isHermitian_pauli3D _)))

@[simp]
theorem isHermitian_boundaryMat4Lat (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    (boundaryMat4Lat Λ Θ θν φν t).IsHermitian := by
  rw [boundaryMat4Lat_eq_polar]
  exact isHermitian_boundaryMat4Polar _ _ _ _ _

theorem boundaryMat4Polar_mul_self {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1)
    (Λ Θ θν φν : ℝ) :
    boundaryMat4Polar Λ Θ θν φν t * boundaryMat4Polar Λ Θ θν φν t = 1 := by
  set A := kron2 sigma0 (pauli3D (normalVec1 t Θ))
  set B := kron2 (pauli3D (nuVecPolar θν φν)) (pauli3D (normalVec2 t Θ))
  have hAA : A * A = 1 := by
    simp only [A, kron2_mul_kron2, pauli3D_mul_self, normalVec1_dot_self ht Θ,
      ofReal_one, one_smul]
    rw [sigma0_def, mul_one, ← sigma0_def, kron2_one_one]
  have hBB : B * B = 1 := by
    simp only [B, kron2_mul_kron2, pauli3D_mul_self, nuVecPolar_dot_self θν φν,
      normalVec2_dot_self ht Θ, ofReal_one, one_smul, kron2_one_one]
  have hAB : A * B + B * A = 0 := by
    simp only [A, B, kron2_mul_kron2, sigma0_def, one_mul, mul_one, ← kron2_add_right]
    rw [anticomm_pauli3D_of_dotProduct_eq_zero (normalVec1_dot_normalVec2 ht Θ)]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [kron2_apply]
  have hsc : (Real.sin Λ : ℂ) ^ 2 + (Real.cos Λ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq Λ
  simp only [boundaryMat4Polar]
  change ((Real.sin Λ : ℂ) • A + (Real.cos Λ : ℂ) • B) *
      ((Real.sin Λ : ℂ) • A + (Real.cos Λ : ℂ) • B) = 1
  calc
    ((Real.sin Λ : ℂ) • A + (Real.cos Λ : ℂ) • B) *
        ((Real.sin Λ : ℂ) • A + (Real.cos Λ : ℂ) • B)
      = ((Real.sin Λ : ℂ) ^ 2) • (A * A) + ((Real.cos Λ : ℂ) ^ 2) • (B * B) +
          ((Real.sin Λ : ℂ) * (Real.cos Λ : ℂ)) • (A * B + B * A) := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, sq]
        module
    _ = ((Real.sin Λ : ℂ) ^ 2 + (Real.cos Λ : ℂ) ^ 2) • (1 : Mat4) := by
        rw [hAA, hBB, hAB, smul_zero, add_zero, add_smul]
    _ = 1 := by rw [hsc, one_smul]

theorem boundaryMat4Polar_sq {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (Λ Θ θν φν : ℝ) :
    boundaryMat4Polar Λ Θ θν φν t ^ 2 = 1 := by
  rw [sq, boundaryMat4Polar_mul_self ht]

theorem boundaryMat4Lat_mul_self {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1)
    (Λ Θ θν φν : ℝ) :
    boundaryMat4Lat Λ Θ θν φν t * boundaryMat4Lat Λ Θ θν φν t = 1 := by
  rw [boundaryMat4Lat_eq_polar]
  exact boundaryMat4Polar_mul_self ht _ _ _ _

theorem boundaryMat4Lat_sq {t : Fin 2 → ℝ} (ht : t 0 ^ 2 + t 1 ^ 2 = 1) (Λ Θ θν φν : ℝ) :
    boundaryMat4Lat Λ Θ θν φν t ^ 2 = 1 := by
  rw [sq, boundaryMat4Lat_mul_self ht]

@[simp]
theorem trace_boundaryMat4Polar (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    (boundaryMat4Polar Λ Θ θν φν t).trace = 0 := by
  simp [boundaryMat4Polar, trace_add, trace_smul]

@[simp]
theorem trace_boundaryMat4Lat (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    (boundaryMat4Lat Λ Θ θν φν t).trace = 0 := by
  rw [boundaryMat4Lat_eq_polar]
  exact trace_boundaryMat4Polar _ _ _ _ _

theorem anticomm_boundaryMat4Polar (Λ Θ θν φν : ℝ) (n : Fin 2 → ℝ) :
    kron2 sigma0 (pauli2D n) * boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n) +
      boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n) * kron2 sigma0 (pauli2D n) = 0 := by
  have h1 : pauli2D n * pauli3D (normalVec1 (tangentOfNormal n) Θ) +
      pauli3D (normalVec1 (tangentOfNormal n) Θ) * pauli2D n = 0 := by
    rw [pauli2D_def, ← pauli3D_def]
    refine anticomm_pauli3D_of_dotProduct_eq_zero ?_
    rw [dotProduct_comm]
    exact normalVec1_dot_normal (dotProduct_normal_tangent n) Θ
  have h2 : pauli2D n * pauli3D (normalVec2 (tangentOfNormal n) Θ) +
      pauli3D (normalVec2 (tangentOfNormal n) Θ) * pauli2D n = 0 := by
    rw [pauli2D_def, ← pauli3D_def]
    refine anticomm_pauli3D_of_dotProduct_eq_zero ?_
    rw [dotProduct_comm]
    exact normalVec2_dot_normal (dotProduct_normal_tangent n) Θ
  have hterm1 : (Real.sin Λ : ℂ) • kron2 (1 : Mat2)
      (pauli2D n * pauli3D (normalVec1 (tangentOfNormal n) Θ) +
        pauli3D (normalVec1 (tangentOfNormal n) Θ) * pauli2D n) = 0 := by
    rw [h1]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [kron2_apply]
  have hterm2 : (Real.cos Λ : ℂ) • kron2 (pauli3D (nuVecPolar θν φν))
      (pauli2D n * pauli3D (normalVec2 (tangentOfNormal n) Θ) +
        pauli3D (normalVec2 (tangentOfNormal n) Θ) * pauli2D n) = 0 := by
    rw [h2]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [kron2_apply]
  calc
    kron2 sigma0 (pauli2D n) * boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n) +
        boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n) * kron2 sigma0 (pauli2D n)
      = (Real.sin Λ : ℂ) • kron2 (1 : Mat2)
          (pauli2D n * pauli3D (normalVec1 (tangentOfNormal n) Θ) +
            pauli3D (normalVec1 (tangentOfNormal n) Θ) * pauli2D n) +
        (Real.cos Λ : ℂ) • kron2 (pauli3D (nuVecPolar θν φν))
          (pauli2D n * pauli3D (normalVec2 (tangentOfNormal n) Θ) +
            pauli3D (normalVec2 (tangentOfNormal n) Θ) * pauli2D n) := by
        simp only [boundaryMat4Polar, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
          kron2_mul_kron2, sigma0_def, one_mul, mul_one, kron2_add_right, smul_add]
        abel
    _ = 0 := by rw [hterm1, hterm2, add_zero]

theorem anticomm_boundaryMat4Lat (Λ Θ θν φν : ℝ) (n : Fin 2 → ℝ) :
    kron2 sigma0 (pauli2D n) * boundaryMat4Lat Λ Θ θν φν (tangentOfNormal n) +
      boundaryMat4Lat Λ Θ θν φν (tangentOfNormal n) * kron2 sigma0 (pauli2D n) = 0 := by
  rw [boundaryMat4Lat_eq_polar]
  exact anticomm_boundaryMat4Polar _ _ _ _ _

/-! ### Proposition 2.1: Unitary block-diagonalization of `M_Γ` -/

/-- Effective 2-component boundary angle `η₊ = -Θ + (π / 2 - Λ)` (`Proposition 2.1`). -/
noncomputable def etaPlus (Λ Θ : ℝ) : ℝ :=
  -Θ + (Real.pi / 2 - Λ)

/-- Effective 2-component boundary angle `η₋ = -Θ - (π / 2 - Λ)` (`Proposition 2.1`). -/
noncomputable def etaMinus (Λ Θ : ℝ) : ℝ :=
  -Θ - (Real.pi / 2 - Λ)

private lemma linear_comb_normalVec_eq_boundaryMat2_plus (Λ Θ : ℝ) (t : Fin 2 → ℝ) :
    (Real.sin Λ : ℂ) • pauli3D (normalVec1 t Θ) + (Real.cos Λ : ℂ) • pauli3D (normalVec2 t Θ) =
      boundaryMat2 (etaPlus Λ Θ) t := by
  have heq : etaPlus Λ Θ = Real.pi / 2 - (Λ + Θ) := by unfold etaPlus; ring
  have hcos : Real.cos (etaPlus Λ Θ) = Real.sin Λ * Real.cos Θ + Real.cos Λ * Real.sin Θ := by
    rw [heq, Real.cos_pi_div_two_sub, Real.sin_add]
  have hsin : Real.sin (etaPlus Λ Θ) = -Real.sin Λ * Real.sin Θ + Real.cos Λ * Real.cos Θ := by
    rw [heq, Real.sin_pi_div_two_sub, Real.cos_add]
    ring
  rw [boundaryMat2_eq_pauli3D]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli3D_apply, normalVec1, normalVec2, hcos, hsin] <;> ring

private lemma linear_comb_normalVec_eq_boundaryMat2_minus (Λ Θ : ℝ) (t : Fin 2 → ℝ) :
    (Real.sin Λ : ℂ) • pauli3D (normalVec1 t Θ) - (Real.cos Λ : ℂ) • pauli3D (normalVec2 t Θ) =
      boundaryMat2 (etaMinus Λ Θ) t := by
  have heq : etaMinus Λ Θ = -(Real.pi / 2 - (Λ - Θ)) := by unfold etaMinus; ring
  have hcos : Real.cos (etaMinus Λ Θ) = Real.sin Λ * Real.cos Θ - Real.cos Λ * Real.sin Θ := by
    rw [heq, Real.cos_neg, Real.cos_pi_div_two_sub, Real.sin_sub]
  have hsin : Real.sin (etaMinus Λ Θ) = -Real.sin Λ * Real.sin Θ - Real.cos Λ * Real.cos Θ := by
    rw [heq, Real.sin_neg, Real.sin_pi_div_two_sub, Real.cos_sub]
    ring
  rw [boundaryMat2_eq_pauli3D]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli3D_apply, normalVec1, normalVec2, hcos, hsin] <;> ring

/-- Matrix identity of Proposition 2.1 in the polar
`vec(ν)` parameterization: `U_{vec(ν)} M_Γ U_{vec(ν)}^* = m_{η₊} ⊕ m_{η₋}`. -/
theorem unitaryNuPolar_conj_boundaryMat4Polar (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    unitaryNuPolar θν φν * boundaryMat4Polar Λ Θ θν φν t * (unitaryNuPolar θν φν)ᴴ =
      blockDiag2 (boundaryMat2 (etaPlus Λ Θ) t) (boundaryMat2 (etaMinus Λ Θ) t) := by
  set U := spinorRotY θν * spinorRotZ φν
  have hU_unit : U * Uᴴ = 1 := by
    simp only [U, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (spinorRotZ φν),
      spinorRotZ_mul_conjTranspose, one_mul, spinorRotY_mul_conjTranspose]
  have hU_nu : U * pauli3D (nuVecPolar θν φν) * Uᴴ = sigma3 := by
    have hnu_comm : nuVecPolar θν φν =
        ![Real.sin θν * Real.cos φν, Real.sin θν * Real.sin φν, Real.cos θν] := by
      ext k; fin_cases k <;> simp [nuVecPolar, mul_comm]
    have hz : spinorRotZ φν * pauli3D (nuVecPolar θν φν) * (spinorRotZ φν)ᴴ =
        pauli3D ![Real.sin θν, 0, Real.cos θν] := by
      rw [hnu_comm]
      exact spinorRotZ_conj_pauli3D φν (Real.sin θν) (Real.cos θν)
    calc
      U * pauli3D (nuVecPolar θν φν) * Uᴴ
        = spinorRotY θν * (spinorRotZ φν * pauli3D (nuVecPolar θν φν) * (spinorRotZ φν)ᴴ) *
            (spinorRotY θν)ᴴ := by
          simp only [U, conjTranspose_mul, Matrix.mul_assoc]
      _ = spinorRotY θν * pauli3D ![Real.sin θν, 0, Real.cos θν] * (spinorRotY θν)ᴴ := by
          rw [hz]
      _ = sigma3 := spinorRotY_conj_pauli3D θν
  calc
    unitaryNuPolar θν φν * boundaryMat4Polar Λ Θ θν φν t * (unitaryNuPolar θν φν)ᴴ
      = (Real.sin Λ : ℂ) • (kron2 U sigma0 * kron2 sigma0 (pauli3D (normalVec1 t Θ)) *
          kron2 Uᴴ sigma0) +
        (Real.cos Λ : ℂ) • (kron2 U sigma0 *
          kron2 (pauli3D (nuVecPolar θν φν)) (pauli3D (normalVec2 t Θ)) * kron2 Uᴴ sigma0) := by
        have hU_def : unitaryNuPolar θν φν = kron2 U sigma0 := rfl
        rw [hU_def, boundaryMat4Polar, kron2_conjTranspose, isHermitian_sigma0.eq]
        simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    _ = (Real.sin Λ : ℂ) • kron2 (U * sigma0 * Uᴴ) (sigma0 * pauli3D (normalVec1 t Θ) * sigma0) +
        (Real.cos Λ : ℂ) • kron2 (U * pauli3D (nuVecPolar θν φν) * Uᴴ)
          (sigma0 * pauli3D (normalVec2 t Θ) * sigma0) := by
        simp only [kron2_mul_kron2]
    _ = kron2 sigma0 ((Real.sin Λ : ℂ) • pauli3D (normalVec1 t Θ)) +
        kron2 sigma3 ((Real.cos Λ : ℂ) • pauli3D (normalVec2 t Θ)) := by
        have hs0 : U * sigma0 * Uᴴ = sigma0 := by
          rw [sigma0_def, mul_one, hU_unit]
        have hs1 : sigma0 * pauli3D (normalVec1 t Θ) * sigma0 = pauli3D (normalVec1 t Θ) := by
          rw [sigma0_def, one_mul, mul_one]
        have hs2 : sigma0 * pauli3D (normalVec2 t Θ) * sigma0 = pauli3D (normalVec2 t Θ) := by
          rw [sigma0_def, one_mul, mul_one]
        rw [hs0, hU_nu, hs1, hs2, kron2_smul_right, kron2_smul_right]
    _ = blockDiag2
          ((Real.sin Λ : ℂ) • pauli3D (normalVec1 t Θ) +
            (Real.cos Λ : ℂ) • pauli3D (normalVec2 t Θ))
          ((Real.sin Λ : ℂ) • pauli3D (normalVec1 t Θ) -
            (Real.cos Λ : ℂ) • pauli3D (normalVec2 t Θ)) :=
        kron2_sigma0_add_kron2_sigma3 _ _
    _ = blockDiag2 (boundaryMat2 (etaPlus Λ Θ) t) (boundaryMat2 (etaMinus Λ Θ) t) := by
        rw [linear_comb_normalVec_eq_boundaryMat2_plus,
          linear_comb_normalVec_eq_boundaryMat2_minus]

/-- Matrix identity of Proposition 2.1 in the latitude
`vec(ν)` parameterization (`paper.tex:186-190`). -/
theorem unitaryNuLat_conj_boundaryMat4Lat (Λ Θ θν φν : ℝ) (t : Fin 2 → ℝ) :
    unitaryNuLat θν φν * boundaryMat4Lat Λ Θ θν φν t * (unitaryNuLat θν φν)ᴴ =
      blockDiag2 (boundaryMat2 (etaPlus Λ Θ) t) (boundaryMat2 (etaMinus Λ Θ) t) := by
  rw [boundaryMat4Lat_eq_polar]
  exact unitaryNuPolar_conj_boundaryMat4Polar Λ Θ (Real.pi / 2 - θν) φν t

/-! ### Appendix A: Admissible boundary matrices and classification -/

/-- Admissibility conditions (`(A.3)`, `paper.tex:444`, `456-459`) for a local `4 × 4` boundary
matrix `M` along outward unit normal `n`: Hermitian, involutive (`M² = 1`), traceless, and
anticommuting with the boundary current `σ₀ ⊗ (σ · n)`. -/
def IsAdmissibleBoundaryMat (n : Fin 2 → ℝ) (M : Mat4) : Prop :=
  M.IsHermitian ∧ M * M = 1 ∧ M.trace = 0 ∧
    kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n) = 0

theorem isAdmissibleBoundaryMat_boundaryMat4Polar {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1)
    (Λ Θ θν φν : ℝ) :
    IsAdmissibleBoundaryMat n (boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n)) :=
  ⟨isHermitian_boundaryMat4Polar _ _ _ _ _,
   boundaryMat4Polar_mul_self (tangentOfNormal_norm_sq hn) _ _ _ _,
   trace_boundaryMat4Polar _ _ _ _ _,
   anticomm_boundaryMat4Polar _ _ _ _ _⟩

theorem isAdmissibleBoundaryMat_boundaryMat4Lat {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1)
    (Λ Θ θν φν : ℝ) :
    IsAdmissibleBoundaryMat n (boundaryMat4Lat Λ Θ θν φν (tangentOfNormal n)) :=
  ⟨isHermitian_boundaryMat4Lat _ _ _ _ _,
   boundaryMat4Lat_mul_self (tangentOfNormal_norm_sq hn) _ _ _ _,
   trace_boundaryMat4Lat _ _ _ _ _,
   anticomm_boundaryMat4Lat _ _ _ _ _⟩

private lemma star_mulVec_dotProduct (A : Mat4) (u w : Fin 2 × Fin 2 → ℂ) :
    star (A.mulVec u) ⬝ᵥ w = star u ⬝ᵥ (Aᴴ.mulVec w) := by
  simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul,
    Finset.mul_sum, conjTranspose_apply, RCLike.star_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Boundary-current midpoint identity (`(A.2)`, `paper.tex:452`): for `M` fixing `u` and `v`,
`(u, J_n v) = (1/2) ((M u, J_n v) + (u, J_n M v))`. -/
theorem boundaryCurrent_midpoint (n : Fin 2 → ℝ) {M : Mat4}
    {u v : Fin 2 × Fin 2 → ℂ} (hu : M.mulVec u = u) (hv : M.mulVec v = v) :
    star u ⬝ᵥ (kron2 sigma0 (pauli2D n)).mulVec v =
      (1 / 2 : ℂ) * (star (M.mulVec u) ⬝ᵥ (kron2 sigma0 (pauli2D n)).mulVec v +
        star u ⬝ᵥ (kron2 sigma0 (pauli2D n)).mulVec (M.mulVec v)) := by
  rw [hu, hv]
  ring

/-- Vanishing of the boundary-current form (`(A.1)`–`(A.2)`, `paper.tex:450-453`): if `M` is
Hermitian and anticommutes with `J_n = σ₀ ⊗ (σ · n)`, and `M u = u`, `M v = v`, then
`(u, J_n v) = 0`. -/
theorem boundaryCurrent_eq_zero (n : Fin 2 → ℝ) {M : Mat4} (hM : M.IsHermitian)
    (hanti : kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n) = 0)
    {u v : Fin 2 × Fin 2 → ℂ} (hu : M.mulVec u = u) (hv : M.mulVec v = v) :
    star u ⬝ᵥ (kron2 sigma0 (pauli2D n)).mulVec v = 0 := by
  set J := kron2 sigma0 (pauli2D n)
  have h1 : star (M.mulVec u) ⬝ᵥ J.mulVec v = star u ⬝ᵥ (M * J).mulVec v := by
    rw [star_mulVec_dotProduct, hM.eq, mulVec_mulVec]
  have h2 : star u ⬝ᵥ J.mulVec (M.mulVec v) = star u ⬝ᵥ (J * M).mulVec v := by
    rw [mulVec_mulVec]
  have hsum : star (M.mulVec u) ⬝ᵥ J.mulVec v + star u ⬝ᵥ J.mulVec (M.mulVec v) = 0 := by
    rw [h1, h2, ← dotProduct_add, ← add_mulVec, add_comm (M * J), hanti, zero_mulVec,
      dotProduct_zero]
  rw [boundaryCurrent_midpoint n hu hv, hsum, mul_zero]

/-- Kronecker-Pauli expansion coefficient `c_{ij} = (1 / 4) tr((σ_i ⊗ σ_j) M)` (`(A.4)`). -/
noncomputable def pauliCoeff (M : Mat4) (i j : Fin 4) : ℂ :=
  (1 / 4 : ℂ) * (kron2 (sigmaIndex i) (sigmaIndex j) * M).trace

/-- Any `4 × 4` complex matrix expands in the Kronecker-Pauli basis `{σ_i ⊗ σ_j}` (`(A.4)`). -/
theorem eq_sum_pauliCoeff (M : Mat4) :
    M = ∑ i : Fin 4, ∑ j : Fin 4, pauliCoeff M i j • kron2 (sigmaIndex i) (sigmaIndex j) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [pauliCoeff, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.trace, Matrix.diag,
      Fintype.sum_prod_type, Matrix.mul_apply] <;> ring_nf <;> simp [I_sq] <;> ring

private lemma star_trace_mul (A M : Mat4) :
    star (A * M).trace = (Mᴴ * Aᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, star_sum, star_mul',
    conjTranspose_apply, RCLike.star_def]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  ring

private lemma isHermitian_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Mat4)
    (hf : ∀ k ∈ s, (f k).IsHermitian) : (∑ k ∈ s, f k).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHermitian_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- A `4 × 4` matrix is Hermitian iff all 16 Kronecker-Pauli coefficients `c_{ij}` are real. -/
theorem isHermitian_iff_pauliCoeff_im_eq_zero (M : Mat4) :
    M.IsHermitian ↔ ∀ i j : Fin 4, (pauliCoeff M i j).im = 0 := by
  constructor
  · intro hM i j
    have hB : (kron2 (sigmaIndex i) (sigmaIndex j))ᴴ = kron2 (sigmaIndex i) (sigmaIndex j) :=
      (kron2_isHermitian (isHermitian_sigmaIndex i) (isHermitian_sigmaIndex j)).eq
    have hstar : star (pauliCoeff M i j) = pauliCoeff M i j := by
      simp only [pauliCoeff, star_mul', star_trace_mul, hM.eq, hB, Matrix.trace_mul_comm M]
      have h4 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by norm_num
      rw [h4]
    exact Complex.conj_eq_iff_im.mp hstar
  · intro him
    rw [eq_sum_pauliCoeff M]
    refine isHermitian_finset_sum _ _ fun i _ ↦ isHermitian_finset_sum _ _ fun j _ ↦ ?_
    have hreal : pauliCoeff M i j = ((pauliCoeff M i j).re : ℂ) :=
      Complex.ext rfl (by simp [him i j])
    rw [hreal]
    exact isHermitian_smul_real _
      (kron2_isHermitian (isHermitian_sigmaIndex i) (isHermitian_sigmaIndex j))

/-- Real 3-vector `vec(c)_i = (c_{i1}, c_{i2}, c_{i3})ᵀ` (`paper.tex:477`). -/
noncomputable def pauliVec (M : Mat4) (i : Fin 4) : Fin 3 → ℝ :=
  ![(pauliCoeff M i 1).re, (pauliCoeff M i 2).re, (pauliCoeff M i 3).re]

/-- `2 × 2` block matrix on `Fin 2 × Fin 2` (`(A.5)`, `(A.6)`). -/
noncomputable def blockMat2 (B00 B01 B10 B11 : Mat2) : Mat4 :=
  Matrix.of fun p q ↦
    if p.1 = 0 then (if q.1 = 0 then B00 p.2 q.2 else B01 p.2 q.2)
    else (if q.1 = 0 then B10 p.2 q.2 else B11 p.2 q.2)

private lemma blockMat2_eq_iff (A00 A01 A10 A11 B00 B01 B10 B11 : Mat2) :
    blockMat2 A00 A01 A10 A11 = blockMat2 B00 B01 B10 B11 ↔
      A00 = B00 ∧ A01 = B01 ∧ A10 = B10 ∧ A11 = B11 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext j l; simpa [blockMat2] using congrFun (congrFun h (0, j)) (0, l)
    · ext j l; simpa [blockMat2] using congrFun (congrFun h (0, j)) (1, l)
    · ext j l; simpa [blockMat2] using congrFun (congrFun h (1, j)) (0, l)
    · ext j l; simpa [blockMat2] using congrFun (congrFun h (1, j)) (1, l)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

private lemma blockMat2_mul (A00 A01 A10 A11 B00 B01 B10 B11 : Mat2) :
    blockMat2 A00 A01 A10 A11 * blockMat2 B00 B01 B10 B11 =
      blockMat2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
        (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases k <;>
    simp [blockMat2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma sum_kron2_sigmaIndex_pauli3D (v : Fin 4 → Fin 3 → ℝ) :
    (∑ i : Fin 4, kron2 (sigmaIndex i) (pauli3D (v i))) =
      blockMat2 (pauli3D (v 0 + v 3)) (pauli3D (v 1) - I • pauli3D (v 2))
        (pauli3D (v 1) + I • pauli3D (v 2)) (pauli3D (v 0 - v 3)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Fin.sum_univ_four, blockMat2, pauli3D_apply] <;> ring

private lemma trace_sigmaIndex_mul_sigmaIndex (i j : Fin 4) :
    (sigmaIndex i * sigmaIndex j).trace = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply] <;> norm_num

/-- Anticommutation reduction (`(A.5)`, `paper.tex:472-478`): for Hermitian `M` and unit normal
`n`, `{σ₀ ⊗ (σ · n), M} = 0` iff `c_{i0} = 0` and `vec(c)_i · vec(n) = 0` for all `i : Fin 4`. -/
theorem anticomm_pauli2D_iff_pauliCoeff {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1)
    {M : Mat4} (hM : M.IsHermitian) :
    kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n) = 0 ↔
      ∀ i : Fin 4, pauliCoeff M i 0 = 0 ∧
        (pauliCoeff M i 1).re * n 0 + (pauliCoeff M i 2).re * n 1 = 0 := by
  have him := (isHermitian_iff_pauliCoeff_im_eq_zero M).mp hM
  have hexp : kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n) =
      ∑ i : Fin 4, kron2 (sigmaIndex i)
        ((2 * pauliCoeff M i 0) • pauli2D n +
          (2 * (pauliCoeff M i 1 * (n 0 : ℂ) + pauliCoeff M i 2 * (n 1 : ℂ))) • sigma0) := by
    conv_lhs => rw [eq_sum_pauliCoeff M]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      kron2_mul_kron2, sigma0_def, one_mul, mul_one, ← Finset.sum_add_distrib, ← smul_add,
      ← kron2_add_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_four]
    simp only [← kron2_smul_right, ← kron2_add_right]
    refine congrArg (kron2 (sigmaIndex i)) ?_
    have h0 : pauli2D n * sigmaIndex 0 + sigmaIndex 0 * pauli2D n = (2 : ℂ) • pauli2D n := by
      rw [add_comm]
      simpa [pauli2D_def, ← pauli3D_def] using anticomm_sigmaIndex_pauli3D 0 ![n 0, n 1, 0]
    have h1 : pauli2D n * sigmaIndex 1 + sigmaIndex 1 * pauli2D n = (2 * (n 0 : ℂ)) • sigma0 := by
      rw [add_comm]
      simpa [pauli2D_def, ← pauli3D_def] using anticomm_sigmaIndex_pauli3D 1 ![n 0, n 1, 0]
    have h2 : pauli2D n * sigmaIndex 2 + sigmaIndex 2 * pauli2D n = (2 * (n 1 : ℂ)) • sigma0 := by
      rw [add_comm]
      simpa [pauli2D_def, ← pauli3D_def] using anticomm_sigmaIndex_pauli3D 2 ![n 0, n 1, 0]
    have h3 : pauli2D n * sigmaIndex 3 + sigmaIndex 3 * pauli2D n = 0 := by
      rw [add_comm]
      simpa [pauli2D_def, ← pauli3D_def] using anticomm_sigmaIndex_pauli3D 3 ![n 0, n 1, 0]
    rw [h0, h1, h2, h3]
    simp only [smul_smul, smul_zero, add_zero]
    rw [add_assoc, ← add_smul]
    congr 1
    · congr 1; ring
    · congr 1; ring
  constructor
  · intro hanti i
    have htr1 : (kron2 (sigmaIndex i) (pauli2D n) *
        (kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n))).trace = 0 := by
      rw [hanti, mul_zero, trace_zero]
    have htr2 : (kron2 (sigmaIndex i) sigma0 *
        (kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n))).trace = 0 := by
      rw [hanti, mul_zero, trace_zero]
    rw [hexp, Finset.mul_sum, trace_sum] at htr1 htr2
    have hpp : (pauli2D n * pauli2D n).trace = 2 := by
      rw [pauli2D_def, ← pauli3D_def, pauli3D_mul_self]
      have hd : ![n 0, n 1, 0] ⬝ᵥ ![n 0, n 1, 0] = 1 := by
        simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
          tail_cons, head_cons]
        linarith
      rw [hd, ofReal_one, one_smul]
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      norm_num
    have hps : (pauli2D n * sigma0).trace = 0 := by
      rw [sigma0_def, mul_one, trace_pauli2D]
    have hsp : (sigma0 * pauli2D n).trace = 0 := by
      rw [sigma0_def, one_mul, trace_pauli2D]
    have hss : (sigma0 * sigma0).trace = 2 := by
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      norm_num
    simp only [kron2_mul_kron2, kron2_trace, trace_sigmaIndex_mul_sigmaIndex, mul_add,
      mul_smul_comm, trace_add, trace_smul, hpp, hps, hsp, hss, smul_eq_mul, mul_zero, add_zero,
      zero_add, Fin.sum_univ_four] at htr1 htr2
    have hc0 : pauliCoeff M i 0 = 0 := by
      fin_cases i <;> simpa using htr1
    have hc12 : pauliCoeff M i 1 * (n 0 : ℂ) + pauliCoeff M i 2 * (n 1 : ℂ) = 0 := by
      fin_cases i <;> simp at htr2 ⊢ <;> linear_combination (1 / 2 : ℂ) * htr2
    refine ⟨hc0, ?_⟩
    have hre := congrArg Complex.re hc12
    simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, zero_re] at hre
    exact hre
  · intro hall
    rw [hexp]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    obtain ⟨hc0, hdot⟩ := hall i
    have hc1 : pauliCoeff M i 1 = ((pauliCoeff M i 1).re : ℂ) :=
      Complex.ext rfl (by simp [him i 1])
    have hc2 : pauliCoeff M i 2 = ((pauliCoeff M i 2).re : ℂ) :=
      Complex.ext rfl (by simp [him i 2])
    have hc12 : pauliCoeff M i 1 * (n 0 : ℂ) + pauliCoeff M i 2 * (n 1 : ℂ) = 0 := by
      rw [hc1, hc2]
      exact_mod_cast hdot
    rw [hc0, hc12]
    simp only [mul_zero, zero_smul, add_zero]
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [kron2_apply]

/-- Explicit `2 × 2` block form (`(A.5)`, `paper.tex:479-481`) for Hermitian `M` anticommuting
with `σ₀ ⊗ (σ · n)`. -/
theorem eq_blockMat2_of_isHermitian_of_anticomm {n : Fin 2 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 = 1)
    {M : Mat4} (hM : M.IsHermitian)
    (hanti : kron2 sigma0 (pauli2D n) * M + M * kron2 sigma0 (pauli2D n) = 0) :
    M = blockMat2 (pauli3D (pauliVec M 0 + pauliVec M 3))
      (pauli3D (pauliVec M 1) - I • pauli3D (pauliVec M 2))
      (pauli3D (pauliVec M 1) + I • pauli3D (pauliVec M 2))
      (pauli3D (pauliVec M 0 - pauliVec M 3)) := by
  have him := (isHermitian_iff_pauliCoeff_im_eq_zero M).mp hM
  have hall := (anticomm_pauli2D_iff_pauliCoeff hn hM).mp hanti
  rw [← sum_kron2_sigmaIndex_pauli3D (pauliVec M)]
  conv_lhs => rw [eq_sum_pauliCoeff M]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_four, (hall i).1, zero_smul, zero_add]
  have hc1 : pauliCoeff M i 1 = ((pauliCoeff M i 1).re : ℂ) := Complex.ext rfl (by simp [him i 1])
  have hc2 : pauliCoeff M i 2 = ((pauliCoeff M i 2).re : ℂ) := Complex.ext rfl (by simp [him i 2])
  have hc3 : pauliCoeff M i 3 = ((pauliCoeff M i 3).re : ℂ) := Complex.ext rfl (by simp [him i 3])
  rw [hc1, hc2, hc3, ← kron2_smul_right, ← kron2_smul_right, ← kron2_smul_right,
    ← kron2_add_right, ← kron2_add_right, pauli3D_eq_linear_comb]
  rfl

private lemma pauli3D_eq_zero_iff (v : Fin 3 → ℝ) :
    pauli3D v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    have h00 : (v 2 : ℂ) = 0 := by
      simpa [pauli3D_apply] using congrFun (congrFun hv 0) 0
    have h01 : (v 0 : ℂ) - (v 1 : ℂ) * I = 0 := by
      simpa [pauli3D_apply] using congrFun (congrFun hv 0) 1
    have hv2 : v 2 = 0 := ofReal_eq_zero.mp h00
    have hv0 : v 0 = 0 := by
      simpa using congrArg Complex.re h01
    have hv1 : v 1 = 0 := by
      have him := congrArg Complex.im h01
      simp only [sub_im, ofReal_im, mul_im, I_re, mul_zero, I_im, mul_one, add_zero, zero_sub,
        zero_im, neg_eq_zero] at him
      exact him
    ext k
    fin_cases k <;> simp [hv0, hv1, hv2]
  · intro hv
    rw [hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli3D_apply]

private lemma exists_cos_sin_eq {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hy1 : -1 ≤ y := by nlinarith [sq_nonneg x]
  have hy2 : y ≤ 1 := by nlinarith [sq_nonneg x]
  have hsqrt : Real.sqrt (1 - y ^ 2) = |x| := by
    have : 1 - y ^ 2 = x ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  by_cases hx : 0 ≤ x
  · refine ⟨Real.arcsin y, ?_, Real.sin_arcsin hy1 hy2⟩
    rw [Real.cos_arcsin, hsqrt, abs_of_nonneg hx]
  · refine ⟨Real.pi - Real.arcsin y, ?_, ?_⟩
    · rw [Real.cos_pi_sub, Real.cos_arcsin, hsqrt, abs_of_neg (lt_of_not_ge hx), neg_neg]
    · rw [Real.sin_pi_sub, Real.sin_arcsin hy1 hy2]

private lemma orth_proj_2d {u1 u2 a b : ℝ} (hu : u1 ^ 2 + u2 ^ 2 = 1)
    (horth : u1 * a + u2 * b = 0) :
    a = -(-u2 * a + u1 * b) * u2 ∧ b = (-u2 * a + u1 * b) * u1 := by
  constructor
  · calc
      a = a * (u1 ^ 2 + u2 ^ 2) - (u1 * a + u2 * b) * u1 := by rw [hu, horth]; ring
      _ = -(-u2 * a + u1 * b) * u2 := by ring
  · calc
      b = b * (u1 ^ 2 + u2 ^ 2) - (u1 * a + u2 * b) * u2 := by rw [hu, horth]; ring
      _ = (-u2 * a + u1 * b) * u1 := by ring

private lemma exists_frame_decomp_2d (a0 b0 a1 b1 a2 b2 a3 b3 : ℝ)
    (ho1 : a0 * a1 + b0 * b1 = 0) (ho2 : a0 * a2 + b0 * b2 = 0) (ho3 : a0 * a3 + b0 * b3 = 0)
    (hc12 : a1 * b2 - b1 * a2 = 0) (hc31 : a3 * b1 - b3 * a1 = 0) (hc32 : a3 * b2 - b3 * a2 = 0)
    (hsum : (a0 ^ 2 + b0 ^ 2) + (a1 ^ 2 + b1 ^ 2) + (a2 ^ 2 + b2 ^ 2) + (a3 ^ 2 + b3 ^ 2) = 1) :
    ∃ u1 u2 s0 s1 s2 s3 : ℝ,
      u1 ^ 2 + u2 ^ 2 = 1 ∧
      s0 ^ 2 + s1 ^ 2 + s2 ^ 2 + s3 ^ 2 = 1 ∧
      a0 = s0 * u1 ∧ b0 = s0 * u2 ∧
      a1 = -s1 * u2 ∧ b1 = s1 * u1 ∧
      a2 = -s2 * u2 ∧ b2 = s2 * u1 ∧
      a3 = -s3 * u2 ∧ b3 = s3 * u1 := by
  suffices h : ∃ u1 u2 s0 : ℝ,
      u1 ^ 2 + u2 ^ 2 = 1 ∧ a0 = s0 * u1 ∧ b0 = s0 * u2 ∧
      u1 * a1 + u2 * b1 = 0 ∧ u1 * a2 + u2 * b2 = 0 ∧ u1 * a3 + u2 * b3 = 0 by
    obtain ⟨u1, u2, s0, hu, ha0, hb0, hp1, hp2, hp3⟩ := h
    set s1 := -u2 * a1 + u1 * b1
    set s2 := -u2 * a2 + u1 * b2
    set s3 := -u2 * a3 + u1 * b3
    obtain ⟨ha1, hb1⟩ := orth_proj_2d hu hp1
    obtain ⟨ha2, hb2⟩ := orth_proj_2d hu hp2
    obtain ⟨ha3, hb3⟩ := orth_proj_2d hu hp3
    refine ⟨u1, u2, s0, s1, s2, s3, hu, ?_, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3⟩
    have h0 : a0 ^ 2 + b0 ^ 2 = s0 ^ 2 * (u1 ^ 2 + u2 ^ 2) := by
      calc
        a0 ^ 2 + b0 ^ 2 = (s0 * u1) ^ 2 + (s0 * u2) ^ 2 := by rw [ha0, hb0]
        _ = s0 ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
    have h1 : a1 ^ 2 + b1 ^ 2 = s1 ^ 2 * (u1 ^ 2 + u2 ^ 2) := by
      rw [congrArg₂ (fun x y : ℝ ↦ x ^ 2 + y ^ 2) ha1 hb1]
      dsimp only [s1]
      ring
    have h2 : a2 ^ 2 + b2 ^ 2 = s2 ^ 2 * (u1 ^ 2 + u2 ^ 2) := by
      rw [congrArg₂ (fun x y : ℝ ↦ x ^ 2 + y ^ 2) ha2 hb2]
      dsimp only [s2]
      ring
    have h3 : a3 ^ 2 + b3 ^ 2 = s3 ^ 2 * (u1 ^ 2 + u2 ^ 2) := by
      rw [congrArg₂ (fun x y : ℝ ↦ x ^ 2 + y ^ 2) ha3 hb3]
      dsimp only [s3]
      ring
    rw [h0, h1, h2, h3, hu] at hsum
    linarith
  by_cases h0 : a0 ^ 2 + b0 ^ 2 = 0
  · have ha0 : a0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg b0]
    have hb0 : b0 = 0 := by nlinarith [sq_nonneg a0, sq_nonneg b0]
    have hex : ∃ ak bk : ℝ, 0 < ak ^ 2 + bk ^ 2 ∧
        ak * b1 - bk * a1 = 0 ∧ ak * b2 - bk * a2 = 0 ∧ ak * b3 - bk * a3 = 0 := by
      by_cases h1 : 0 < a1 ^ 2 + b1 ^ 2
      · exact ⟨a1, b1, h1, by ring, hc12, by linarith⟩
      · by_cases h2 : 0 < a2 ^ 2 + b2 ^ 2
        · exact ⟨a2, b2, h2, by linarith, by ring, by linarith⟩
        · have h3 : 0 < a3 ^ 2 + b3 ^ 2 := by
            nlinarith [sq_nonneg a1, sq_nonneg b1, sq_nonneg a2, sq_nonneg b2]
          exact ⟨a3, b3, h3, hc31, hc32, by ring⟩
    obtain ⟨ak, bk, hpos, hk1, hk2, hk3⟩ := hex
    set r := Real.sqrt (ak ^ 2 + bk ^ 2)
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hr_sq : r ^ 2 = ak ^ 2 + bk ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨bk / r, -ak / r, 0, ?_, by simp [ha0], by simp [hb0], ?_, ?_, ?_⟩
    · field_simp [hr_ne]; linarith
    · field_simp [hr_ne]; linarith
    · field_simp [hr_ne]; linarith
    · field_simp [hr_ne]; linarith
  · have hpos : 0 < a0 ^ 2 + b0 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set r := Real.sqrt (a0 ^ 2 + b0 ^ 2)
    have hr_ne : r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    have hr_sq : r ^ 2 = a0 ^ 2 + b0 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    refine ⟨a0 / r, b0 / r, r, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · field_simp [hr_ne]; linarith
    · field_simp [hr_ne]
    · field_simp [hr_ne]
    · field_simp [hr_ne]; linarith
    · field_simp [hr_ne]; linarith
    · field_simp [hr_ne]; linarith

private lemma exists_nu_polar_params (s1 s2 s3 : ℝ) :
    ∃ (r θν φν : ℝ), 0 ≤ r ∧ r ^ 2 = s1 ^ 2 + s2 ^ 2 + s3 ^ 2 ∧
      ![s1, s2, s3] = r • nuVecPolar θν φν := by
  set r := Real.sqrt (s1 ^ 2 + s2 ^ 2 + s3 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = s1 ^ 2 + s2 ^ 2 + s3 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hr0 : r = 0
  · have hs1 : s1 = 0 := by nlinarith [sq_nonneg s1, sq_nonneg s2, sq_nonneg s3]
    have hs2 : s2 = 0 := by nlinarith [sq_nonneg s1, sq_nonneg s2, sq_nonneg s3]
    have hs3 : s3 = 0 := by nlinarith [sq_nonneg s1, sq_nonneg s2, sq_nonneg s3]
    refine ⟨r, 0, 0, hr_nn, hr_sq, ?_⟩
    ext k
    fin_cases k <;> simp [hr0, hs1, hs2, hs3]
  · set w1 := s1 / r
    set w2 := s2 / r
    set w3 := s3 / r
    have hw_sq : w1 ^ 2 + w2 ^ 2 + w3 ^ 2 = 1 := by
      dsimp [w1, w2, w3]
      field_simp [hr0]
      linarith
    set ρ := Real.sqrt (w1 ^ 2 + w2 ^ 2)
    have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
    have hρ_sq : ρ ^ 2 = w1 ^ 2 + w2 ^ 2 := Real.sq_sqrt (by positivity)
    obtain ⟨θν, hcosθ, hsinθ⟩ := exists_cos_sin_eq (x := w3) (y := ρ) (by linarith)
    by_cases hρ0 : ρ = 0
    · have hw1 : w1 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
      have hw2 : w2 = 0 := by nlinarith [sq_nonneg w1, sq_nonneg w2]
      have hs1 : s1 = 0 := (div_eq_zero_iff.mp hw1).resolve_right hr0
      have hs2 : s2 = 0 := (div_eq_zero_iff.mp hw2).resolve_right hr0
      refine ⟨r, θν, 0, hr_nn, hr_sq, ?_⟩
      ext k
      fin_cases k
      · simp [nuVecPolar, hsinθ, hρ0, hs1]
      · simp [nuVecPolar, hsinθ, hρ0, hs2]
      · simp [nuVecPolar, hcosθ, w3]
        field_simp [hr0]
    · obtain ⟨φν, hcosφ, hsinφ⟩ := exists_cos_sin_eq (x := w1 / ρ) (y := w2 / ρ) (by
        field_simp [hρ0]; linarith)
      refine ⟨r, θν, φν, hr_nn, hr_sq, ?_⟩
      ext k
      fin_cases k
      · simp [nuVecPolar, hcosφ, hsinθ, w1]
        field_simp [hρ0, hr0]
      · simp [nuVecPolar, hsinφ, hsinθ, w2]
        field_simp [hρ0, hr0]
      · simp [nuVecPolar, hcosθ, w3]
        field_simp [hr0]

/-- Classification of admissible four-component boundary matrices (`(A.6)`, `paper.tex:483-496`):
every Hermitian involutive traceless `4 × 4` matrix anticommuting with `σ₀ ⊗ (σ · n)` has the
form `boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n)` for some real `(Λ, Θ, θν, φν)`. -/
theorem exists_params_boundaryMat4Polar_of_isAdmissible {n : Fin 2 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1) {M : Mat4} (hM : IsAdmissibleBoundaryMat n M) :
    ∃ Λ Θ θν φν : ℝ, M = boundaryMat4Polar Λ Θ θν φν (tangentOfNormal n) := by
  obtain ⟨hHerm, hsq, _, hanti⟩ := hM
  have hblock := eq_blockMat2_of_isHermitian_of_anticomm hn hHerm hanti
  have hall := (anticomm_pauli2D_iff_pauliCoeff hn hHerm).mp hanti
  set c := pauliVec M
  set c0 := c 0
  set c1 := c 1
  set c2 := c 2
  set c3 := c 3
  have hsq_block : blockMat2 (pauli3D (c0 + c3)) (pauli3D c1 - I • pauli3D c2)
      (pauli3D c1 + I • pauli3D c2) (pauli3D (c0 - c3)) *
      blockMat2 (pauli3D (c0 + c3)) (pauli3D c1 - I • pauli3D c2)
      (pauli3D c1 + I • pauli3D c2) (pauli3D (c0 - c3)) = blockMat2 1 0 0 1 := by
    rw [← hblock, hsq]
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [blockMat2]
  rw [blockMat2_mul, blockMat2_eq_iff] at hsq_block
  obtain ⟨hb00, hb01, _, hb11⟩ := hsq_block
  have hprod01 : (pauli3D c1 - I • pauli3D c2) * (pauli3D c1 + I • pauli3D c2) =
      ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 - (2 : ℂ) • pauli3D (c1 ⨯₃ c2) := by
    calc
      (pauli3D c1 - I • pauli3D c2) * (pauli3D c1 + I • pauli3D c2)
        = pauli3D c1 * pauli3D c1 + I • (pauli3D c1 * pauli3D c2 - pauli3D c2 * pauli3D c1) -
            (I * I) • (pauli3D c2 * pauli3D c2) := by
          simp only [sub_mul, mul_add, mul_smul_comm, smul_mul_assoc]
          module
      _ = ((c1 ⬝ᵥ c1 : ℝ) : ℂ) • sigma0 +
            I • (I • pauli3D (c1 ⨯₃ c2) - I • pauli3D (c2 ⨯₃ c1)) +
            ((c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 := by
          rw [pauli3D_mul_self, pauli3D_mul_self, pauli3D_mul_pauli3D, pauli3D_mul_pauli3D,
            dotProduct_comm c2 c1, I_mul_I]
          module
      _ = ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 - (2 : ℂ) • pauli3D (c1 ⨯₃ c2) := by
          have hpauli_neg : ∀ v : Fin 3 → ℝ, pauli3D (-v) = -pauli3D v := by
            intro v; ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D_apply] <;> ring
          have hanti_c : c2 ⨯₃ c1 = -(c1 ⨯₃ c2) := (cross_anticomm c1 c2).symm
          rw [hanti_c, hpauli_neg]
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq] <;> ring
  have hprod10 : (pauli3D c1 + I • pauli3D c2) * (pauli3D c1 - I • pauli3D c2) =
      ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 + (2 : ℂ) • pauli3D (c1 ⨯₃ c2) := by
    calc
      (pauli3D c1 + I • pauli3D c2) * (pauli3D c1 - I • pauli3D c2)
        = pauli3D c1 * pauli3D c1 - I • (pauli3D c1 * pauli3D c2 - pauli3D c2 * pauli3D c1) -
            (I * I) • (pauli3D c2 * pauli3D c2) := by
          simp only [add_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
          module
      _ = ((c1 ⬝ᵥ c1 : ℝ) : ℂ) • sigma0 -
            I • (I • pauli3D (c1 ⨯₃ c2) - I • pauli3D (c2 ⨯₃ c1)) +
            ((c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 := by
          rw [pauli3D_mul_self, pauli3D_mul_self, pauli3D_mul_pauli3D, pauli3D_mul_pauli3D,
            dotProduct_comm c2 c1, I_mul_I]
          module
      _ = ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 + (2 : ℂ) • pauli3D (c1 ⨯₃ c2) := by
          have hpauli_neg : ∀ v : Fin 3 → ℝ, pauli3D (-v) = -pauli3D v := by
            intro v; ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D_apply] <;> ring
          have hanti_c : c2 ⨯₃ c1 = -(c1 ⨯₃ c2) := (cross_anticomm c1 c2).symm
          rw [hanti_c, hpauli_neg]
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq]
  rw [pauli3D_mul_self, hprod01] at hb00
  rw [pauli3D_mul_self, hprod10] at hb11
  have htr00 := congrArg Matrix.trace hb00
  have htr11 := congrArg Matrix.trace hb11
  have htr_sigma0 : sigma0.trace = 2 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  have htr_one : (1 : Mat2).trace = 2 := htr_sigma0
  simp only [trace_add, trace_sub, trace_smul, trace_pauli3D, htr_sigma0, htr_one,
    smul_eq_mul, mul_zero, sub_zero] at htr00 htr11
  have htr00_re : (c0 + c3) ⬝ᵥ (c0 + c3) + (c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2) = 1 := by
    have := congrArg Complex.re htr00
    simp only [add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero] at this
    linarith
  have htr11_re : (c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2) + (c0 - c3) ⬝ᵥ (c0 - c3) = 1 := by
    have := congrArg Complex.re htr11
    simp only [add_re, mul_re, ofReal_re, ofReal_im, re_ofNat, im_ofNat, mul_zero, sub_zero,
      zero_re] at this
    linarith
  have hd_plus : (c0 + c3) ⬝ᵥ (c0 + c3) = c0 ⬝ᵥ c0 + 2 * (c0 ⬝ᵥ c3) + c3 ⬝ᵥ c3 := by
    simp only [dotProduct, Pi.add_apply, Fin.sum_univ_three]
    ring
  have hd_minus : (c0 - c3) ⬝ᵥ (c0 - c3) = c0 ⬝ᵥ c0 - 2 * (c0 ⬝ᵥ c3) + c3 ⬝ᵥ c3 := by
    simp only [dotProduct, Pi.sub_apply, Fin.sum_univ_three]
    ring
  have hc03 : c0 ⬝ᵥ c3 = 0 := by linarith
  have hnorm_sum : c0 ⬝ᵥ c0 + c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 + c3 ⬝ᵥ c3 = 1 := by linarith
  have hc12_cross : c1 ⨯₃ c2 = 0 := by
    have hdiag_sum : (((c0 + c3) ⬝ᵥ (c0 + c3) : ℝ) : ℂ) • sigma0 +
        ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 = 1 := by
      rw [← add_smul, ← ofReal_add, htr00_re, ofReal_one, one_smul, sigma0_def]
    have hsub1 : (2 : ℂ) • pauli3D (c1 ⨯₃ c2) = 0 := by
      have : (((c0 + c3) ⬝ᵥ (c0 + c3) : ℝ) : ℂ) • sigma0 +
          (((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 - (2 : ℂ) • pauli3D (c1 ⨯₃ c2)) =
          (((c0 + c3) ⬝ᵥ (c0 + c3) : ℝ) : ℂ) • sigma0 +
          ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) • sigma0 := hb00.trans hdiag_sum.symm
      ext i j
      have hij : (((c0 + c3) ⬝ᵥ (c0 + c3) : ℝ) : ℂ) * sigma0 i j +
          (((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) * sigma0 i j - 2 * pauli3D (c1 ⨯₃ c2) i j) =
          (((c0 + c3) ⬝ᵥ (c0 + c3) : ℝ) : ℂ) * sigma0 i j +
          ((c1 ⬝ᵥ c1 + c2 ⬝ᵥ c2 : ℝ) : ℂ) * sigma0 i j := congrFun (congrFun this i) j
      change 2 * pauli3D (c1 ⨯₃ c2) i j = (0 : ℂ)
      linear_combination -hij
    have h0 : pauli3D (c1 ⨯₃ c2) = 0 := by
      ext i j
      have hij : 2 * pauli3D (c1 ⨯₃ c2) i j = (0 : ℂ) := congrFun (congrFun hsub1 i) j
      change pauli3D (c1 ⨯₃ c2) i j = (0 : ℂ)
      linear_combination (1 / 2 : ℂ) * hij
    exact (pauli3D_eq_zero_iff _).mp h0
  have hb01_exp : pauli3D (c0 + c3) * (pauli3D c1 - I • pauli3D c2) +
      (pauli3D c1 - I • pauli3D c2) * pauli3D (c0 - c3) =
      (2 * ((c0 ⬝ᵥ c1 : ℝ) : ℂ) - 2 * I * ((c0 ⬝ᵥ c2 : ℝ) : ℂ)) • sigma0 +
        (2 * I) • pauli3D (c3 ⨯₃ c1) + (2 : ℂ) • pauli3D (c3 ⨯₃ c2) := by
    have hadd : pauli3D (c0 + c3) = pauli3D c0 + pauli3D c3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D_apply] <;> ring
    have hsub : pauli3D (c0 - c3) = pauli3D c0 - pauli3D c3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D_apply] <;> ring
    rw [hadd, hsub]
    calc
      (pauli3D c0 + pauli3D c3) * (pauli3D c1 - I • pauli3D c2) +
          (pauli3D c1 - I • pauli3D c2) * (pauli3D c0 - pauli3D c3)
        = (pauli3D c0 * pauli3D c1 + pauli3D c1 * pauli3D c0) -
            I • (pauli3D c0 * pauli3D c2 + pauli3D c2 * pauli3D c0) +
            (pauli3D c3 * pauli3D c1 - pauli3D c1 * pauli3D c3) -
            I • (pauli3D c3 * pauli3D c2 - pauli3D c2 * pauli3D c3) := by
          simp only [add_mul, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc]
          module
      _ = (2 * ((c0 ⬝ᵥ c1 : ℝ) : ℂ)) • sigma0 -
            I • ((2 * ((c0 ⬝ᵥ c2 : ℝ) : ℂ)) • sigma0) +
            (I • pauli3D (c3 ⨯₃ c1) - I • pauli3D (c1 ⨯₃ c3)) -
            I • (I • pauli3D (c3 ⨯₃ c2) - I • pauli3D (c2 ⨯₃ c3)) := by
          rw [anticomm_pauli3D c0 c1, anticomm_pauli3D c0 c2,
            pauli3D_mul_pauli3D c3 c1, pauli3D_mul_pauli3D c1 c3,
            pauli3D_mul_pauli3D c3 c2, pauli3D_mul_pauli3D c2 c3,
            dotProduct_comm c1 c3, dotProduct_comm c2 c3]
          module
      _ = (2 * ((c0 ⬝ᵥ c1 : ℝ) : ℂ) - 2 * I * ((c0 ⬝ᵥ c2 : ℝ) : ℂ)) • sigma0 +
            (2 * I) • pauli3D (c3 ⨯₃ c1) + (2 : ℂ) • pauli3D (c3 ⨯₃ c2) := by
          have hpauli_neg : ∀ v : Fin 3 → ℝ, pauli3D (-v) = -pauli3D v := by
            intro v; ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D_apply] <;> ring
          have ha31 : c1 ⨯₃ c3 = -(c3 ⨯₃ c1) := (cross_anticomm c3 c1).symm
          have ha32 : c2 ⨯₃ c3 = -(c3 ⨯₃ c2) := (cross_anticomm c3 c2).symm
          rw [ha31, ha32, hpauli_neg, hpauli_neg]
          ext i j
          fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [I_sq]
  rw [hb01_exp] at hb01
  have htr01 := congrArg Matrix.trace hb01
  simp only [trace_add, trace_smul, trace_pauli3D, htr_sigma0, smul_eq_mul, mul_zero,
    add_zero, trace_zero] at htr01
  have hc01 : c0 ⬝ᵥ c1 = 0 := by
    have := congrArg Complex.re htr01
    simp only [mul_re, sub_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, sub_zero,
      I_re, I_im, zero_mul, zero_re] at this
    linarith
  have hc02 : c0 ⬝ᵥ c2 = 0 := by
    have := congrArg Complex.im htr01
    simp only [mul_im, sub_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, mul_zero, add_zero,
      I_re, I_im, zero_mul, zero_add, zero_im] at this
    linarith
  have hrem01 : (2 * I) • pauli3D (c3 ⨯₃ c1) + (2 : ℂ) • pauli3D (c3 ⨯₃ c2) = 0 := by
    simpa [hc01, hc02] using hb01
  have hrem01_adj : (-(2 * I)) • pauli3D (c3 ⨯₃ c1) + (2 : ℂ) • pauli3D (c3 ⨯₃ c2) = 0 := by
    have hadj := congrArg Matrix.conjTranspose hrem01
    have h1 := (isHermitian_pauli3D (c3 ⨯₃ c1)).eq
    have h2 := (isHermitian_pauli3D (c3 ⨯₃ c2)).eq
    rw [conjTranspose_add, conjTranspose_smul, conjTranspose_smul, h1, h2, conjTranspose_zero]
      at hadj
    simpa [star_mul', star_ofNat, Complex.star_def, conj_I] using hadj
  have hc31_cross : c3 ⨯₃ c1 = 0 := by
    refine (pauli3D_eq_zero_iff _).mp ?_
    ext i j
    have hij : 2 * I * pauli3D (c3 ⨯₃ c1) i j + 2 * pauli3D (c3 ⨯₃ c2) i j = (0 : ℂ) :=
      congrFun (congrFun hrem01 i) j
    have hij' : -(2 * I) * pauli3D (c3 ⨯₃ c1) i j + 2 * pauli3D (c3 ⨯₃ c2) i j = (0 : ℂ) :=
      congrFun (congrFun hrem01_adj i) j
    have hI2 : I * I = -1 := I_mul_I
    change pauli3D (c3 ⨯₃ c1) i j = (0 : ℂ)
    linear_combination (-I / 4 : ℂ) * hij + (I / 4 : ℂ) * hij' +
      (pauli3D (c3 ⨯₃ c1) i j) * hI2
  have hc32_cross : c3 ⨯₃ c2 = 0 := by
    refine (pauli3D_eq_zero_iff _).mp ?_
    ext i j
    have hij : 2 * I * pauli3D (c3 ⨯₃ c1) i j + 2 * pauli3D (c3 ⨯₃ c2) i j = (0 : ℂ) :=
      congrFun (congrFun hrem01 i) j
    have hij' : -(2 * I) * pauli3D (c3 ⨯₃ c1) i j + 2 * pauli3D (c3 ⨯₃ c2) i j = (0 : ℂ) :=
      congrFun (congrFun hrem01_adj i) j
    change pauli3D (c3 ⨯₃ c2) i j = (0 : ℂ)
    linear_combination (1 / 4 : ℂ) * hij + (1 / 4 : ℂ) * hij'
  set t := tangentOfNormal n
  have ht_norm : t 0 ^ 2 + t 1 ^ 2 = 1 := tangentOfNormal_norm_sq hn
  set α : Fin 4 → ℝ := fun i ↦ (c i 0) * t 0 + (c i 1) * t 1
  set β : Fin 4 → ℝ := fun i ↦ c i 2
  have hc_decomp : ∀ i : Fin 4, c i = ![α i * t 0, α i * t 1, β i] := by
    intro i
    have horth : (c i 0) * n 0 + (c i 1) * n 1 = 0 := (hall i).2
    ext k
    fin_cases k
    · simp only [α, t, tangentOfNormal_zero, tangentOfNormal_one]
      calc
        c i 0 = (c i 0) * (n 0 ^ 2 + n 1 ^ 2) - ((c i 0) * n 0 + (c i 1) * n 1) * n 0 := by
          rw [hn, horth]; ring
        _ = (c i 0 * -n 1 + c i 1 * n 0) * -n 1 := by ring
    · simp only [α, t, tangentOfNormal_zero, tangentOfNormal_one]
      calc
        c i 1 = (c i 1) * (n 0 ^ 2 + n 1 ^ 2) - ((c i 0) * n 0 + (c i 1) * n 1) * n 1 := by
          rw [hn, horth]; ring
        _ = (c i 0 * -n 1 + c i 1 * n 0) * n 0 := by ring
    · rfl
  have hdot_ab : ∀ i j : Fin 4, c i ⬝ᵥ c j = α i * α j + β i * β j := by
    intro i j
    rw [hc_decomp i, hc_decomp j]
    simp only [dotProduct, Fin.sum_univ_three, cons_val_zero, cons_val_one, cons_val_two,
      tail_cons, head_cons]
    calc
      α i * t 0 * (α j * t 0) + α i * t 1 * (α j * t 1) + β i * β j
        = α i * α j * (t 0 ^ 2 + t 1 ^ 2) + β i * β j := by ring
      _ = α i * α j + β i * β j := by rw [ht_norm, mul_one]
  have hcross_ab : ∀ i j : Fin 4, c i ⨯₃ c j = 0 → α i * β j - β i * α j = 0 := by
    intro i j hij
    have h0 := congrFun hij 0
    have h1 := congrFun hij 1
    rw [hc_decomp i, hc_decomp j] at h0 h1
    simp only [crossProduct, LinearMap.mk₂_apply, cons_val_zero, cons_val_one, cons_val_two,
      tail_cons, head_cons] at h0 h1
    have ht0 : α i * t 1 * β j - β i * (α j * t 1) = 0 := h0
    have ht1 : β i * (α j * t 0) - α i * t 0 * β j = 0 := h1
    calc
      α i * β j - β i * α j = (α i * β j - β i * α j) * (t 0 ^ 2 + t 1 ^ 2) := by
        rw [ht_norm, mul_one]
      _ = (α i * t 1 * β j - β i * (α j * t 1)) * t 1 -
            (β i * (α j * t 0) - α i * t 0 * β j) * t 0 := by ring
      _ = 0 := by rw [ht0, ht1]; ring
  have hsum_ab : (α 0 ^ 2 + β 0 ^ 2) + (α 1 ^ 2 + β 1 ^ 2) +
      (α 2 ^ 2 + β 2 ^ 2) + (α 3 ^ 2 + β 3 ^ 2) = 1 := by
    have hd0 := hdot_ab 0 0
    have hd1 := hdot_ab 1 1
    have hd2 := hdot_ab 2 2
    have hd3 := hdot_ab 3 3
    simp only [sq] at *
    linarith
  obtain ⟨u1, u2, s0, s1, s2, s3, hu_sq, hs_sq, ha0, hb0, ha1, hb1, ha2, hb2, ha3, hb3⟩ :=
    exists_frame_decomp_2d (α 0) (β 0) (α 1) (β 1) (α 2) (β 2) (α 3) (β 3)
      (by rwa [← hdot_ab 0 1]) (by rwa [← hdot_ab 0 2]) (by rwa [← hdot_ab 0 3])
      (hcross_ab 1 2 hc12_cross) (hcross_ab 3 1 hc31_cross) (hcross_ab 3 2 hc32_cross)
      hsum_ab
  obtain ⟨Θ, hcosΘ, hsinΘ⟩ := exists_cos_sin_eq (x := u1) (y := -u2) (by linarith)
  obtain ⟨r, θν, φν, hr_nn, hr_sq, hnu⟩ := exists_nu_polar_params s1 s2 s3
  obtain ⟨Λ, hcosΛ, hsinΛ⟩ := exists_cos_sin_eq (x := r) (y := s0) (by linarith)
  refine ⟨Λ, Θ, θν, φν, ?_⟩
  have hc0_eq : c 0 = Real.sin Λ • normalVec1 t Θ := by
    rw [hc_decomp 0]
    ext k
    fin_cases k <;> simp [normalVec1, ha0, hb0, hcosΘ, hsinΘ, hsinΛ] <;> ring
  have hc1_eq : c 1 = s1 • normalVec2 t Θ := by
    rw [hc_decomp 1]
    ext k
    fin_cases k <;> simp [normalVec2, ha1, hb1, hcosΘ, hsinΘ] <;> ring
  have hc2_eq : c 2 = s2 • normalVec2 t Θ := by
    rw [hc_decomp 2]
    ext k
    fin_cases k <;> simp [normalVec2, ha2, hb2, hcosΘ, hsinΘ] <;> ring
  have hc3_eq : c 3 = s3 • normalVec2 t Θ := by
    rw [hc_decomp 3]
    ext k
    fin_cases k <;> simp [normalVec2, ha3, hb3, hcosΘ, hsinΘ] <;> ring
  have hpauli_smul : ∀ (a : ℝ) (v : Fin 3 → ℝ), pauli3D (a • v) = (a : ℂ) • pauli3D v := by
    intro a v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauli3D_apply] <;> ring
  have hnu_vec : pauli3D ![s1, s2, s3] = (Real.cos Λ : ℂ) • pauli3D (nuVecPolar θν φν) := by
    rw [hnu, hpauli_smul, hcosΛ]
  have him := (isHermitian_iff_pauliCoeff_im_eq_zero M).mp hHerm
  rw [eq_sum_pauliCoeff M, Fin.sum_univ_four]
  have hterm : ∀ i : Fin 4,
      (∑ j : Fin 4, pauliCoeff M i j • kron2 (sigmaIndex i) (sigmaIndex j)) =
        kron2 (sigmaIndex i) (pauli3D (c i)) := by
    intro i
    rw [Fin.sum_univ_four, (hall i).1, zero_smul, zero_add]
    have h1 : pauliCoeff M i 1 = ((pauliCoeff M i 1).re : ℂ) := Complex.ext rfl (by simp [him i 1])
    have h2 : pauliCoeff M i 2 = ((pauliCoeff M i 2).re : ℂ) := Complex.ext rfl (by simp [him i 2])
    have h3 : pauliCoeff M i 3 = ((pauliCoeff M i 3).re : ℂ) := Complex.ext rfl (by simp [him i 3])
    rw [h1, h2, h3, ← kron2_smul_right, ← kron2_smul_right, ← kron2_smul_right,
      ← kron2_add_right, ← kron2_add_right, pauli3D_eq_linear_comb]
    rfl
  have hlin :
      (s1 : ℂ) • sigma1 + (s2 : ℂ) • sigma2 + (s3 : ℂ) • sigma3 = pauli3D ![s1, s2, s3] := by
    simpa using (pauli3D_eq_linear_comb ![s1, s2, s3]).symm
  rw [hterm 0, hterm 1, hterm 2, hterm 3]
  simp only [hc0_eq, hc1_eq, hc2_eq, hc3_eq, hpauli_smul, kron2_smul_right,
    ← kron2_smul_left, ← kron2_add_left, sigmaIndex_zero, sigmaIndex_one, sigmaIndex_two,
    sigmaIndex_three, add_assoc]
  rw [← add_assoc ((s1 : ℂ) • sigma1), hlin, hnu_vec, kron2_smul_left, kron2_smul_left,
    boundaryMat4Polar]

/-- Classification of admissible four-component boundary matrices in the latitude `vec(ν)`
parameterization (`paper.tex:494-496`). -/
theorem exists_params_boundaryMat4Lat_of_isAdmissible {n : Fin 2 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 = 1) {M : Mat4} (hM : IsAdmissibleBoundaryMat n M) :
    ∃ Λ Θ θν φν : ℝ, M = boundaryMat4Lat Λ Θ θν φν (tangentOfNormal n) := by
  obtain ⟨Λ, Θ, θν, φν, hEq⟩ := exists_params_boundaryMat4Polar_of_isAdmissible hn hM
  refine ⟨Λ, Θ, Real.pi / 2 - θν, φν, ?_⟩
  rw [boundaryMat4Lat_eq_polar, sub_sub_cancel]
  exact hEq

end Papers.arxiv_2211_07568
