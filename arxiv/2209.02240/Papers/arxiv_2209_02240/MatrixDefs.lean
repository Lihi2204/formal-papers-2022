module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.Matrix.EuclideanLin

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Functional Calculus, Inverse Square Roots, and Schatten Norms for `arXiv:2209.02240`

Defines the matrix-level functional calculus and norm primitives re-exported by
`Papers.arxiv_2209_02240.Defs` for the formalization of Li Gao and Nengkun Yu,
*Sample optimal tomography of quantum Markov chains* (`arXiv:2209.02240`):

* `matrixInvSqrt`, `supportProj`, and `cfcSqrt_eq_cfc_real_sqrt`: the Moore–Penrose inverse
  square root `ρ^{-1/2}`, support projection `P_{supp(ρ)}`, and continuous functional calculus
  identities for positive semidefinite matrices.
* `hilbertSchmidtNorm` and `schattenNorm`: the Hilbert–Schmidt (`ℓ₂`) and Schatten `p`-norms on
  complex matrices via `TauCeti.UnitarilyInvariantSeminorm.schatten` and `Matrix.toEuclideanLin`.
-/

public section

open Matrix Finset
open scoped ComplexOrder ENNReal MatrixOrder

namespace Papers.arxiv_2209_02240

/-! ### Inverse square root and support projection -/

section InvSqrt

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Real scalar function `x ↦ x^(-1/2)` on `(0, ∞)` and `0` elsewhere, used to define the
Moore–Penrose inverse square root of a positive semidefinite matrix via `cfc`. -/
noncomputable def invSqrtFn (x : ℝ) : ℝ :=
  if 0 < x then (Real.sqrt x)⁻¹ else 0

/-- Real indicator function of `(0, ∞)`, used to define the support projection of a positive
semidefinite matrix via `cfc`. -/
noncomputable def supportFn (x : ℝ) : ℝ :=
  if 0 < x then 1 else 0

/-- The Moore–Penrose inverse square root `ρ^{-1/2}` of a complex matrix `ρ`, defined via the
Hermitian continuous functional calculus. For positive definite `ρ`, this agrees with
`(CFC.sqrt ρ)⁻¹`. -/
noncomputable def matrixInvSqrt (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc invSqrtFn ρ

/-- The orthogonal projection onto the support (range) of a positive semidefinite matrix `ρ`. -/
noncomputable def supportProj (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc supportFn ρ

/-- Helper converting `CFC.sqrt ρ` to `cfc Real.sqrt ρ` for positive semidefinite `ρ`. -/
theorem cfcSqrt_eq_cfc_real_sqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ = cfc Real.sqrt ρ := by
  rw [CFC.sqrt_eq_real_sqrt ρ hρ.nonneg, cfcₙ_eq_cfc (hf0 := Real.sqrt_zero)]

/-- The matrix inverse square root of any matrix is positive semidefinite. -/
theorem posSemidef_matrixInvSqrt (ρ : Matrix ι ι ℂ) :
    (matrixInvSqrt ρ).PosSemidef := by
  have hnn : (0 : Matrix ι ι ℂ) ≤ matrixInvSqrt ρ := by
    rw [matrixInvSqrt]
    refine cfc_nonneg (R := ℝ) (f := invSqrtFn) (a := ρ) fun x _ => ?_
    unfold invSqrtFn
    split_ifs <;> positivity
  exact Matrix.nonneg_iff_posSemidef.mp hnn

/-- The matrix inverse square root of any matrix is Hermitian. -/
theorem isHermitian_matrixInvSqrt (ρ : Matrix ι ι ℂ) :
    (matrixInvSqrt ρ).IsHermitian :=
  (posSemidef_matrixInvSqrt ρ).isHermitian

/-- The support projection of any matrix is positive semidefinite. -/
theorem posSemidef_supportProj (ρ : Matrix ι ι ℂ) :
    (supportProj ρ).PosSemidef := by
  have hnn : (0 : Matrix ι ι ℂ) ≤ supportProj ρ := by
    rw [supportProj]
    refine cfc_nonneg (R := ℝ) (f := supportFn) (a := ρ) fun x _ => ?_
    unfold supportFn
    split_ifs <;> positivity
  exact Matrix.nonneg_iff_posSemidef.mp hnn

/-- The support projection of a positive semidefinite matrix is bounded above by the identity. -/
theorem supportProj_le_one {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    supportProj ρ ≤ 1 := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  have hsub : (0 : Matrix ι ι ℂ) ≤ 1 - supportProj ρ := by
    have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) ρ := by
      rw [cfc_const_one ℝ ρ]
    rw [h1, supportProj, ← cfc_sub (hf := continuousOn_const)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
    refine cfc_nonneg fun x _ => ?_
    unfold supportFn
    split_ifs <;> norm_num
  exact sub_nonneg.mp hsub

/-- The support projection of a positive semidefinite matrix is idempotent. -/
theorem supportProj_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    supportProj ρ * supportProj ρ = supportProj ρ := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  rw [supportProj, ← cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _)
    (hg := ρ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ => ?_
  unfold supportFn
  split_ifs <;> ring

/-- For positive semidefinite `ρ`, `ρ^{-1/2} * ρ^{1/2} = P_{supp(ρ)}`. -/
theorem matrixInvSqrt_mul_sqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    matrixInvSqrt ρ * CFC.sqrt ρ = supportProj ρ := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  rw [matrixInvSqrt, supportProj, cfcSqrt_eq_cfc_real_sqrt hρ,
    ← cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ => ?_
  unfold invSqrtFn supportFn
  split_ifs with hx
  · exact inv_mul_cancel₀ (Real.sqrt_pos.mpr hx).ne'
  · simp

/-- For positive semidefinite `ρ`, `ρ^{1/2} * ρ^{-1/2} = P_{supp(ρ)}`. -/
theorem sqrt_mul_matrixInvSqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ * matrixInvSqrt ρ = supportProj ρ := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  rw [matrixInvSqrt, supportProj, cfcSqrt_eq_cfc_real_sqrt hρ,
    ← cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ => ?_
  unfold invSqrtFn supportFn
  split_ifs with hx
  · exact mul_inv_cancel₀ (Real.sqrt_pos.mpr hx).ne'
  · simp

/-- For positive semidefinite `ρ`, every real spectral value is nonnegative. -/
theorem spectrum_nonneg_of_posSemidef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) {x : ℝ}
    (hx : x ∈ spectrum ℝ ρ) : 0 ≤ x := by
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hρ.eigenvalues_nonneg i

/-- For positive semidefinite `ρ`, `ρ^{-1/2} * ρ = ρ^{1/2}`. -/
theorem matrixInvSqrt_mul_self {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    matrixInvSqrt ρ * ρ = CFC.sqrt ρ := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  have hid : ρ = cfc (id : ℝ → ℝ) ρ := (cfc_id ℝ ρ).symm
  rw [matrixInvSqrt, cfcSqrt_eq_cfc_real_sqrt hρ]
  conv_lhs => rhs; rw [hid]
  rw [← cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _) (hg := continuousOn_id)]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef hρ hx
  unfold invSqrtFn
  split_ifs with hpos
  · change (Real.sqrt x)⁻¹ * x = Real.sqrt x
    rw [inv_mul_eq_iff_eq_mul₀ (Real.sqrt_pos.mpr hpos).ne', Real.mul_self_sqrt hx0]
  · have hxzero : x = 0 := le_antisymm (not_lt.mp hpos) hx0
    simp [hxzero]

/-- For positive semidefinite `ρ`, `ρ * ρ^{-1/2} = ρ^{1/2}`. -/
theorem self_mul_matrixInvSqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ρ * matrixInvSqrt ρ = CFC.sqrt ρ := by
  have h := congrArg Matrix.conjTranspose (matrixInvSqrt_mul_self hρ)
  rw [conjTranspose_mul, hρ.isHermitian.eq, (isHermitian_matrixInvSqrt ρ).eq,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian.eq] at h
  exact h

/-- For positive semidefinite `ρ`, `ρ^{-1/2} * ρ * ρ^{-1/2} = P_{supp(ρ)}`. -/
theorem matrixInvSqrt_mul_self_mul_matrixInvSqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    matrixInvSqrt ρ * ρ * matrixInvSqrt ρ = supportProj ρ := by
  rw [matrixInvSqrt_mul_self hρ, sqrt_mul_matrixInvSqrt hρ]

/-- For positive semidefinite `ρ`, `P_{supp(ρ)} * ρ = ρ`. -/
theorem supportProj_mul_self_eq {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    supportProj ρ * ρ = ρ := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  have hid : ρ = cfc (id : ℝ → ℝ) ρ := (cfc_id ℝ ρ).symm
  conv_lhs => rw [supportProj]; rhs; rw [hid]
  rw [← cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _) (hg := continuousOn_id)]
  conv_rhs => rw [hid]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef hρ hx
  unfold supportFn
  split_ifs with hpos
  · simp
  · have hxzero : x = 0 := le_antisymm (not_lt.mp hpos) hx0
    simp [hxzero]

/-- For positive semidefinite `ρ`, `ρ * P_{supp(ρ)} = ρ`. -/
theorem self_mul_supportProj_eq {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    ρ * supportProj ρ = ρ := by
  have h := congrArg Matrix.conjTranspose (supportProj_mul_self_eq hρ)
  rw [conjTranspose_mul, hρ.isHermitian.eq, (posSemidef_supportProj ρ).isHermitian.eq] at h
  exact h

/-- For positive semidefinite `ρ`, `P_{supp(ρ)} * ρ^{1/2} = ρ^{1/2}`. -/
theorem supportProj_mul_sqrt_eq {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    supportProj ρ * CFC.sqrt ρ = CFC.sqrt ρ := by
  have hsa : IsSelfAdjoint ρ := hρ.isHermitian.isSelfAdjoint
  rw [supportProj, cfcSqrt_eq_cfc_real_sqrt hρ,
    ← cfc_mul (hf := ρ.finite_real_spectrum.continuousOn _)
      (hg := ρ.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x hx => ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_posSemidef hρ hx
  unfold supportFn
  split_ifs with hpos
  · simp
  · have hxzero : x = 0 := le_antisymm (not_lt.mp hpos) hx0
    simp [hxzero]

/-- For positive definite `ρ`, every real spectral value is strictly positive. -/
theorem spectrum_pos_of_posDef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) {x : ℝ}
    (hx : x ∈ spectrum ℝ ρ) : 0 < x := by
  rw [hρ.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  rcases hx with ⟨i, rfl⟩
  exact hρ.eigenvalues_pos i

/-- For positive definite `ρ`, the support projection is the identity matrix. -/
theorem supportProj_eq_one_of_posDef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    supportProj ρ = 1 := by
  have h1 : (1 : Matrix ι ι ℂ) = cfc (fun _ : ℝ => (1 : ℝ)) ρ := by
    rw [cfc_const_one ℝ ρ]
  rw [supportProj, h1]
  refine cfc_congr fun x hx => ?_
  have hpos : 0 < x := spectrum_pos_of_posDef hρ hx
  simp [supportFn, hpos]

/-- For positive definite `ρ`, `ρ^{-1/2} * ρ * ρ^{-1/2} = 1`. -/
theorem matrixInvSqrt_mul_self_mul_matrixInvSqrt_of_posDef {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) :
    matrixInvSqrt ρ * ρ * matrixInvSqrt ρ = 1 := by
  rw [matrixInvSqrt_mul_self_mul_matrixInvSqrt hρ.posSemidef, supportProj_eq_one_of_posDef hρ]

/-- For positive semidefinite `ρ`, `ρ^{-1/2}` commutes with `ρ^{1/2}`. -/
theorem matrixInvSqrt_comm_sqrt {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    matrixInvSqrt ρ * CFC.sqrt ρ = CFC.sqrt ρ * matrixInvSqrt ρ := by
  rw [matrixInvSqrt_mul_sqrt hρ, sqrt_mul_matrixInvSqrt hρ]

/-- `invSqrtFn` evaluates to `(√x)⁻¹` on positive reals. -/
theorem invSqrtFn_of_pos {x : ℝ} (hx : 0 < x) : invSqrtFn x = (Real.sqrt x)⁻¹ := by
  simp [invSqrtFn, hx]

/-- `invSqrtFn` evaluates to `0` on nonpositive reals. -/
theorem invSqrtFn_of_nonpos {x : ℝ} (hx : x ≤ 0) : invSqrtFn x = 0 := by
  simp [invSqrtFn, not_lt.mpr hx]

/-- `supportFn` evaluates to `1` on positive reals. -/
theorem supportFn_of_pos {x : ℝ} (hx : 0 < x) : supportFn x = 1 := by
  simp [supportFn, hx]

/-- `supportFn` evaluates to `0` on nonpositive reals. -/
theorem supportFn_of_nonpos {x : ℝ} (hx : x ≤ 0) : supportFn x = 0 := by
  simp [supportFn, not_lt.mpr hx]

/-- Spectral decomposition of `matrixInvSqrt ρ` for Hermitian `ρ`. -/
theorem matrixInvSqrt_spectral {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    matrixInvSqrt ρ =
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ fun i => invSqrtFn (hρ.eigenvalues i)) *
        (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [matrixInvSqrt, hρ.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

/-- Spectral decomposition of `supportProj ρ` for Hermitian `ρ`. -/
theorem supportProj_spectral {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    supportProj ρ =
      (hρ.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ fun i => supportFn (hρ.eigenvalues i)) *
        (hρ.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [supportProj, hρ.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

/-- Spectral decomposition of `CFC.sqrt ρ` for positive semidefinite `ρ`. -/
theorem cfcSqrt_spectral {ρ : Matrix ι ι ℂ} (hρ : ρ.PosSemidef) :
    CFC.sqrt ρ =
      (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ fun i => Real.sqrt (hρ.isHermitian.eigenvalues i)) *
        (hρ.isHermitian.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ := by
  rw [cfcSqrt_eq_cfc_real_sqrt hρ, hρ.isHermitian.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  rfl

/-- For positive semidefinite `A` and `ρ`, `Re Tr(A * P_{supp(ρ)}) ≤ Re Tr(A)`. -/
theorem re_trace_mul_supportProj_le {A ρ : Matrix ι ι ℂ} (hA : A.PosSemidef) (hρ : ρ.PosSemidef) :
    (A * supportProj ρ).trace.re ≤ A.trace.re := by
  have hdiff : (1 - supportProj ρ).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr (supportProj_le_one hρ))
  have hnn : 0 ≤ (A * (1 - supportProj ρ)).trace.re :=
    (Complex.nonneg_iff.mp (hA.trace_mul_nonneg hdiff)).1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at hnn
  linarith

end InvSqrt

/-! ### Hilbert–Schmidt and Schatten norms on complex matrices -/

section Norms

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The Hilbert–Schmidt (`ℓ₂` / Frobenius) norm of a complex matrix `A`:
`‖A‖₂ = √(Re Tr(Aᴴ A))`. -/
noncomputable def hilbertSchmidtNorm (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (Aᴴ * A).trace.re

/-- The squared Hilbert–Schmidt norm equals `Re Tr(Aᴴ A)`. -/
theorem hilbertSchmidtNorm_sq (A : Matrix m n ℂ) :
    hilbertSchmidtNorm A ^ 2 = (Aᴴ * A).trace.re := by
  unfold hilbertSchmidtNorm
  exact Real.sq_sqrt (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg).1

/-- The Hilbert–Schmidt norm is nonnegative. -/
theorem hilbertSchmidtNorm_nonneg (A : Matrix m n ℂ) : 0 ≤ hilbertSchmidtNorm A :=
  Real.sqrt_nonneg _

/-- The Hilbert–Schmidt norm of zero is zero. -/
@[simp] theorem hilbertSchmidtNorm_zero : hilbertSchmidtNorm (0 : Matrix m n ℂ) = 0 := by
  simp [hilbertSchmidtNorm]

/-- The Hilbert–Schmidt norm of a matrix equals that of its conjugate transpose. -/
@[simp] theorem hilbertSchmidtNorm_conjTranspose (A : Matrix m n ℂ) :
    hilbertSchmidtNorm Aᴴ = hilbertSchmidtNorm A := by
  rw [hilbertSchmidtNorm, hilbertSchmidtNorm, conjTranspose_conjTranspose, trace_mul_comm]

/-- The Hilbert–Schmidt norm is invariant under negation. -/
@[simp] theorem hilbertSchmidtNorm_neg (A : Matrix m n ℂ) :
    hilbertSchmidtNorm (-A) = hilbertSchmidtNorm A := by
  simp [hilbertSchmidtNorm]

/-- The squared Hilbert–Schmidt norm equals the sum of squared entry norms. -/
theorem hilbertSchmidtNorm_sq_eq_sum (A : Matrix m n ℂ) :
    hilbertSchmidtNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rw [hilbertSchmidtNorm_sq, trace_mul_comm]
  simpa using Matrix.re_trace_mul_conjTranspose_self A

/-- The Hilbert–Schmidt norm agrees with Mathlib's Frobenius norm on `Matrix m n ℂ`. -/
theorem hilbertSchmidtNorm_eq_frobeniusNorm (A : Matrix m n ℂ) :
    hilbertSchmidtNorm A =
      @Norm.norm (Matrix m n ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  have h1 : hilbertSchmidtNorm A ^ 2 = ‖A‖ ^ 2 := by
    rw [hilbertSchmidtNorm_sq_eq_sum, Matrix.frobenius_norm_sq_eq_sum_normSq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact (Complex.normSq_eq_norm_sq (A i j)).symm
  nlinarith [hilbertSchmidtNorm_nonneg A, norm_nonneg A]

/-- Triangle inequality for the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_add_le (A B : Matrix m n ℂ) :
    hilbertSchmidtNorm (A + B) ≤ hilbertSchmidtNorm A + hilbertSchmidtNorm B := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  simpa only [hilbertSchmidtNorm_eq_frobeniusNorm] using norm_add_le A B

/-- Reverse triangle inequality for the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_sub_le (A B C : Matrix m n ℂ) :
    hilbertSchmidtNorm (A - C) ≤ hilbertSchmidtNorm (A - B) + hilbertSchmidtNorm (B - C) := by
  simpa only [sub_add_sub_cancel] using hilbertSchmidtNorm_add_le (A - B) (B - C)

/-- Symmetry of Hilbert–Schmidt distance. -/
theorem hilbertSchmidtNorm_sub_comm (A B : Matrix m n ℂ) :
    hilbertSchmidtNorm (A - B) = hilbertSchmidtNorm (B - A) := by
  rw [← hilbertSchmidtNorm_neg, neg_sub]

/-- Absolute homogeneity of the Hilbert–Schmidt norm. -/
theorem hilbertSchmidtNorm_smul (c : ℂ) (A : Matrix m n ℂ) :
    hilbertSchmidtNorm (c • A) = ‖c‖ * hilbertSchmidtNorm A := by
  let _ : SeminormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusSeminormedAddCommGroup
  let _ : NormedSpace ℂ (Matrix m n ℂ) := Matrix.frobeniusNormedSpace
  simpa only [hilbertSchmidtNorm_eq_frobeniusNorm] using norm_smul c A

/-- The Hilbert–Schmidt norm vanishes if and only if the matrix is zero. -/
theorem hilbertSchmidtNorm_eq_zero_iff (A : Matrix m n ℂ) :
    hilbertSchmidtNorm A = 0 ↔ A = 0 := by
  let _ : NormedAddCommGroup (Matrix m n ℂ) := Matrix.frobeniusNormedAddCommGroup
  simpa only [hilbertSchmidtNorm_eq_frobeniusNorm] using norm_eq_zero (a := A)

/-- The canonical Schatten `p`-norm (`1 ≤ p ≤ ∞`) on complex matrices, defined via
`TauCeti.UnitarilyInvariantSeminorm.schatten` applied to `Matrix.toEuclideanLin`. -/
noncomputable def schattenNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n]
    (A : Matrix m n ℂ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) p
    (Matrix.toEuclideanLin A)

/-- The Schatten `p`-norm equals `TauCeti.UnitarilyInvariantSeminorm.schatten` on
`Matrix.toEuclideanLin`. -/
theorem schattenNorm_eq_schatten (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n]
    (A : Matrix m n ℂ) :
    schattenNorm p A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) p
        (Matrix.toEuclideanLin A) := by
  unfold schattenNorm
  rfl

/-- The Schatten `p`-norm is nonnegative. -/
theorem schattenNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n]
    (A : Matrix m n ℂ) : 0 ≤ schattenNorm p A :=
  apply_nonneg (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
    (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) p).toSeminorm _

/-- The Schatten `p`-norm of zero is zero. -/
@[simp] theorem schattenNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n] :
    schattenNorm p (0 : Matrix m n ℂ) = 0 := by
  simp [schattenNorm]

/-- Triangle inequality for the Schatten `p`-norm. -/
theorem schattenNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n]
    (A B : Matrix m n ℂ) : schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  simpa [schattenNorm, map_add] using
    map_add_le_add (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
      (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) p)
      (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B)

/-- Symmetry of Schatten `p`-distance. -/
theorem schattenNorm_sub_comm (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n]
    (A B : Matrix m n ℂ) : schattenNorm p (A - B) = schattenNorm p (B - A) := by
  simpa [schattenNorm, map_sub] using
    map_sub_rev (TauCeti.UnitarilyInvariantSeminorm.schatten ℂ
      (EuclideanSpace ℂ n) (EuclideanSpace ℂ m) p)
      (Matrix.toEuclideanLin A) (Matrix.toEuclideanLin B)

/-- Triangle inequality for Schatten `p`-distance. -/
theorem schattenNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] [DecidableEq n]
    (A B C : Matrix m n ℂ) :
    schattenNorm p (A - C) ≤ schattenNorm p (A - B) + schattenNorm p (B - C) := by
  simpa only [sub_add_sub_cancel] using schattenNorm_add_le p (A - B) (B - C)

/-- The adjoint of `Matrix.toEuclideanLin A` is `Matrix.toEuclideanLin Aᴴ`. -/
theorem adjoint_toEuclideanLin [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    LinearMap.adjoint (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin Aᴴ := by
  apply LinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right]
  have h1 (M : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
      (Matrix.toEuclideanLin M v).ofLp = M *ᵥ v.ofLp := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have h2 (M : Matrix n m ℂ) (v : EuclideanSpace ℂ m) :
      (Matrix.toEuclideanLin M v).ofLp = M *ᵥ v.ofLp := by
    ext i
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    h1, h2, star_mulVec, dotProduct_comm x.ofLp, ← dotProduct_mulVec, dotProduct_comm]

/-- The Schatten `p`-norm is invariant under conjugate transpose. -/
@[simp] theorem schattenNorm_conjTranspose (p : ℝ≥0∞) [Fact (1 ≤ p)]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ) :
    schattenNorm p Aᴴ = schattenNorm p A := by
  rw [schattenNorm, ← adjoint_toEuclideanLin,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_adjoint, schattenNorm]

end Norms

end Papers.arxiv_2209_02240
