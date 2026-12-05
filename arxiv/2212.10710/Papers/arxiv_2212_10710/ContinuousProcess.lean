module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Quantum vs classical birth and
   death processes; exactly solvable examples", arXiv:2212.10710,
   https://arxiv.org/abs/2212.10710v1, DOI: https://doi.org/10.1063/5.0161779. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_10710.Defs
public import Papers.arxiv_2212_10710.SpectralBasis

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Continuous-Time Classical Birth and Death Generators, Similarity, and Finite Eigenbases

Formalization of the generator conservation laws, similarity transformations, bidiagonal
factorization, spectral simplicity, canonical sorted finite eigenbases, stationary distributions,
and master finite polynomial eigensystem identification bridge for `arXiv:2212.10710`
(`arXiv:2212.10710v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10710.finBDGenerator_col_sum`,
  `Papers.arxiv_2212_10710.finQuantumHamiltonian_eq_neg_inv_conj`,
  `Papers.arxiv_2212_10710.finQuantumHamiltonian_eq_transpose_mul_self`,
  `Papers.arxiv_2212_10710.finQuantumHamiltonian_posSemidef`,
  `Papers.arxiv_2212_10710.finDualHamiltonian_eq_conj`,
  `Papers.arxiv_2212_10710.finDualHamiltonian_mulVec`,
  `Papers.arxiv_2212_10710.finDiffOp_selfAdjoint`: generator conservation, similarity between
  `L`, `ℋ`, and `ℋ̃`, factorization `ℋ = 𝒜ᵀ 𝒜`, and weighted self-adjointness of `finDiffOp`.
* `Papers.arxiv_2212_10710.finEigenvalue`, `Papers.arxiv_2212_10710.finPhiHat`,
  `Papers.arxiv_2212_10710.finHilbertBasis`, `Papers.arxiv_2212_10710.finDualMode`: canonical
  sorted eigenvalues `ℰ(n)`, sign-normalized orthonormal eigenmodes `φ̂_n`, Hilbert basis of
  `ℓ²(Fin (N + 1), ℝ)`, and unit-normalized dual modes `v_n`.
* `Papers.arxiv_2212_10710.fin_polynomial_eigensystem_eq`: master finite polynomial eigensystem
  bridge identifying any strictly ordered difference-operator eigensystem with
  `(finEigenvalue, finPhiHat)`.

## Source correspondence

* `main.tex` (`arXiv:2212.10710v1`), Section 2:
  - `\eqref{bdproconv}`: `finBDGenerator_col_sum`.
  - `\eqref{LBDHrel}`–`\eqref{Hdef3}`: `finPhiDiag_det_ne_zero`,
    `finPhiDiag_mul_quantumHamiltonian`, `finQuantumHamiltonian_eq_neg_inv_conj`,
    `finQuantumHamiltonian_diag`, `finQuantumHamiltonian_of_dist_ge_two`,
    `finQuantumHamiltonian_succ_left`, `finQuantumHamiltonian_pred_left`,
    `natBDGeneratorApply_natPhi0_mul`.
  - `\eqref{Hsym}`–`\eqref{Azero}`: `finQuantumHamiltonian_eq_transpose_mul_self`,
    `finQuantumHamiltonian_isSymm`, `finQuantumHamiltonian_isHermitian`,
    `finQuantumHamiltonian_posSemidef`, `finFactorA_mulVec_finPhi0`,
    `finQuantumHamiltonian_mulVec_finPhi0`, `natFactorAApply_natPhi0`,
    `natQuantumHamiltonianApply_natPhi0`.
  - `\eqref{posE}`: `finEigenvalue_strictMono`, `finEigenvalue_zero`, `finEigenvalue_pos`.
  - `\eqref{htdef}`–`\eqref{vnorm}`: `finDualHamiltonian_eq_conj`, `finDualHamiltonian_row_sum`,
    `finDualHamiltonian_mulVec`, `finDiffOp_const_one`, `natDiffOp_const_one`,
    `not_memℓp_const_one`, `finQuantumHamiltonian_mulVec_finPhi0_mul`,
    `natQuantumHamiltonianApply_natPhi0_mul`, `finDualMode_zero`, `finDiffOp_finDualMode`.
  - `\eqref{phindef}`–`\eqref{pidef}`, `\eqref{phincomp}`:
    `finQuantumHamiltonian_mulVec_finPhiHat`, `finBDGenerator_mulVec_finPhi0_mul_finPhiHat`,
    `finPhiHat_orthonormal`, `finPhiHat_complete`, `finPhiHat_zero_sq`, `finStationaryDist_sum`,
    `finBDGenerator_mulVec_finStationaryDist`, `natBDGeneratorApply_natStationaryDist`,
    `fin_polynomial_eigensystem_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_10710

open Finset Filter
open scoped ENNReal BigOperators Matrix Topology RealInnerProductSpace

/-! ### Section 1: Generator Conservation, Similarity, Factorization, and Dual Operator -/

private lemma sum_ite_val_eq_succ {N : ℕ} (y : Fin (N + 1)) (f : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), if x.1 = y.1 + 1 then f x else 0) =
      if hy : y.1 < N then f ⟨y.1 + 1, Nat.succ_lt_succ hy⟩ else 0 := by
  split_ifs with hy
  · rw [Finset.sum_eq_single (⟨y.1 + 1, Nat.succ_lt_succ hy⟩ : Fin (N + 1))]
    · simp
    · intro x _ hne
      have hval : x.1 ≠ y.1 + 1 := fun hv ↦ hne (Fin.ext hv)
      simp [hval]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hval : x.1 ≠ y.1 + 1 := by have := x.2; omega
    simp [hval]

private lemma sum_ite_succ_eq_val {N : ℕ} (y : Fin (N + 1)) (f : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), if y.1 = x.1 + 1 then f x else 0) =
      if 0 < y.1 then f ⟨y.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) y.2⟩ else 0 := by
  split_ifs with hy
  · rw [Finset.sum_eq_single (⟨y.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) y.2⟩ : Fin (N + 1))]
    · simp [Nat.sub_add_cancel hy]
    · intro x _ hne
      have hval : y.1 ≠ x.1 + 1 := fun hv ↦ hne (Fin.ext (by dsimp; omega))
      simp [hval]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hval : y.1 ≠ x.1 + 1 := by omega
    simp [hval]

private lemma finPhi0_mul_sqrt_D_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {x y : Fin (N + 1)} (hxy : x.1 = y.1 + 1) :
    finPhi0 B D x * √(D x) = finPhi0 B D y * √(B y) := by
  have hy1 : y.1 + 1 < N + 1 := hxy ▸ x.2
  have hx_eq : x = ⟨y.1 + 1, hy1⟩ := Fin.ext hxy
  have hy_eq : y = ⟨y.1, Nat.lt_of_succ_lt hy1⟩ := Fin.ext rfl
  rw [hx_eq, finPhi0_succ B D hBD hy1, ← hy_eq, mul_assoc,
    div_mul_cancel₀ _ (Real.sqrt_pos.mpr
      ((isFinBirthDeathRates_iff B D).mp hBD |>.2.2.2 _ (Nat.succ_pos y.1))).ne']

/-- Column sums of the finite classical birth-and-death generator `L` vanish under reflecting
boundary conditions. -/
theorem finBDGenerator_col_sum {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (y : Fin (N + 1)) :
    ∑ x : Fin (N + 1), finBDGenerator B D x y = 0 := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨_, hBN, hD0, _⟩
  have hsplit : ∀ x : Fin (N + 1), finBDGenerator B D x y =
      (if x = y then -(B x + D x) else 0) + (if x.1 = y.1 + 1 then B y else 0) +
        (if y.1 = x.1 + 1 then D y else 0) := fun x ↦ by
    have : x = y ↔ x.1 = y.1 := Fin.ext_iff
    rw [finBDGenerator_apply]; split_ifs <;> first | ring1 | (exfalso; omega)
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sum_ite_val_eq_succ, sum_ite_succ_eq_val]
  have hB : (if hy : y.1 < N then B y else 0) = B y := by
    split_ifs with hy
    · rfl
    · rw [show y = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := y.2; omega), hBN]
  have hD : (if 0 < y.1 then D y else 0) = D y := by
    split_ifs with hy
    · rfl
    · rw [show y = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hD0]
  rw [hB, hD]; ring

/-- The diagonal similarity matrix `Φ = diag(φ₀)` has nonzero determinant. -/
theorem finPhiDiag_det_ne_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    (finPhiDiag B D).det ≠ 0 := by
  rw [finPhiDiag_def, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
  exact fun x _ ↦ (finPhi0_pos hBD x).ne'

/-- Intertwining similarity relation `Φ ℋ = -L Φ` between the quantum Hamiltonian `ℋ` and the
classical generator `L`. -/
theorem finPhiDiag_mul_quantumHamiltonian {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finPhiDiag B D * finQuantumHamiltonian B D = -finBDGenerator B D * finPhiDiag B D := by
  ext x y
  rw [finPhiDiag_def, Matrix.diagonal_mul, Matrix.neg_mul, Matrix.neg_apply, Matrix.mul_diagonal,
    finQuantumHamiltonian_apply, finBDGenerator_apply]
  split_ifs with h1 h2 h3
  · rw [show x = y from Fin.ext h1]; ring
  · rw [Real.sqrt_mul (hBD.B_nonneg y)]
    calc finPhi0 B D x * -(√(B y) * √(D x))
        = -(finPhi0 B D x * √(D x)) * √(B y) := by ring
      _ = -(finPhi0 B D y * √(B y)) * √(B y) := by rw [finPhi0_mul_sqrt_D_eq hBD h2]
      _ = -finPhi0 B D y * (√(B y) * √(B y)) := by ring
      _ = -(B y * finPhi0 B D y) := by rw [Real.mul_self_sqrt (hBD.B_nonneg y)]; ring
  · rw [Real.sqrt_mul (hBD.B_nonneg x)]
    calc finPhi0 B D x * -(√(B x) * √(D y))
        = -(finPhi0 B D x * √(B x)) * √(D y) := by ring
      _ = -(finPhi0 B D y * √(D y)) * √(D y) := by rw [← finPhi0_mul_sqrt_D_eq hBD h3]
      _ = -finPhi0 B D y * (√(D y) * √(D y)) := by ring
      _ = -(D y * finPhi0 B D y) := by rw [Real.mul_self_sqrt (hBD.D_nonneg y)]; ring
  · ring

/-- Explicit similarity formula `ℋ = -Φ⁻¹ L Φ` on `Fin (N + 1)`. -/
theorem finQuantumHamiltonian_eq_neg_inv_conj {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finQuantumHamiltonian B D = -(finPhiDiag B D)⁻¹ * finBDGenerator B D * finPhiDiag B D := by
  have hdet : IsUnit (finPhiDiag B D).det := isUnit_iff_ne_zero.mpr (finPhiDiag_det_ne_zero hBD)
  have hinv : (finPhiDiag B D)⁻¹ * finPhiDiag B D = 1 := (finPhiDiag B D).nonsing_inv_mul hdet
  have hmul := congr_arg ((finPhiDiag B D)⁻¹ * ·) (finPhiDiag_mul_quantumHamiltonian hBD)
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul] at hmul
  rw [hmul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.neg_mul]

/-- Diagonal entries of `ℋ` satisfy `ℋ_{x,x} = -L_{x,x} = B(x) + D(x)`. -/
theorem finQuantumHamiltonian_diag {N : ℕ} (B D : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finQuantumHamiltonian B D x x = -finBDGenerator B D x x ∧
      finQuantumHamiltonian B D x x = B x + D x := by
  simp

/-- Off-tridiagonal entries of `ℋ` vanish whenever `|x - y| ≥ 2`. -/
theorem finQuantumHamiltonian_of_dist_ge_two {N : ℕ} (B D : Fin (N + 1) → ℝ)
    {x y : Fin (N + 1)} (hxy : 2 ≤ |(x.1 : ℤ) - (y.1 : ℤ)|) :
    finQuantumHamiltonian B D x y = 0 := by
  rw [finQuantumHamiltonian_apply]
  rcases le_abs.mp hxy with h | h <;> (split_ifs <;> first | rfl | (exfalso; omega))

/-- Sub-diagonal similarity entry formula
`ℋ_{x+1, x} = -φ₀(x + 1)⁻¹ L_{x+1, x} φ₀(x) = -√(B(x) D(x + 1))`. -/
theorem finQuantumHamiltonian_succ_left {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) (hx : x.1 + 1 < N + 1) :
    let x' : Fin (N + 1) := ⟨x.1 + 1, hx⟩
    finQuantumHamiltonian B D x' x =
        -(finPhi0 B D x')⁻¹ * finBDGenerator B D x' x * finPhi0 B D x ∧
      finQuantumHamiltonian B D x' x = -√(B x * D x') := by
  intro x'
  have hL : finBDGenerator B D x' x = B x := by
    rw [finBDGenerator_apply]; split_ifs <;> first | rfl | (exfalso; dsimp [x'] at *; omega)
  have hH : finQuantumHamiltonian B D x' x = -√(B x * D x') := by
    rw [finQuantumHamiltonian_apply]
    split_ifs <;> first | rfl | (exfalso; dsimp [x'] at *; omega)
  refine ⟨?_, hH⟩
  rw [hH, hL, Real.sqrt_mul (hBD.B_nonneg x),
    ← inv_mul_cancel_left₀ (finPhi0_pos hBD x').ne' (√(B x) * √(D x'))]
  calc -((finPhi0 B D x')⁻¹ * (finPhi0 B D x' * (√(B x) * √(D x'))))
      = -(finPhi0 B D x')⁻¹ * ((finPhi0 B D x' * √(D x')) * √(B x)) := by ring
    _ = -(finPhi0 B D x')⁻¹ * ((finPhi0 B D x * √(B x)) * √(B x)) := by
      rw [finPhi0_mul_sqrt_D_eq hBD (rfl : x'.1 = x.1 + 1)]
    _ = -(finPhi0 B D x')⁻¹ * (finPhi0 B D x * (√(B x) * √(B x))) := by ring
    _ = -(finPhi0 B D x')⁻¹ * B x * finPhi0 B D x := by
      rw [Real.mul_self_sqrt (hBD.B_nonneg x)]; ring

/-- Super-diagonal similarity entry formula
`ℋ_{x-1, x} = -φ₀(x - 1)⁻¹ L_{x-1, x} φ₀(x) = -√(B(x - 1) D(x))`. -/
theorem finQuantumHamiltonian_pred_left {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) (hx : 0 < x.1) :
    let x' : Fin (N + 1) := ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩
    finQuantumHamiltonian B D x' x =
        -(finPhi0 B D x')⁻¹ * finBDGenerator B D x' x * finPhi0 B D x ∧
      finQuantumHamiltonian B D x' x = -√(B x' * D x) := by
  intro x'
  have h3 : x.1 = x'.1 + 1 := by dsimp [x']; omega
  have hL : finBDGenerator B D x' x = D x := by
    rw [finBDGenerator_apply]; split_ifs <;> first | rfl | (exfalso; omega)
  have hH : finQuantumHamiltonian B D x' x = -√(B x' * D x) := by
    rw [finQuantumHamiltonian_apply]; split_ifs <;> first | rfl | (exfalso; omega)
  refine ⟨?_, hH⟩
  rw [hH, hL, Real.sqrt_mul (hBD.B_nonneg x'),
    ← inv_mul_cancel_left₀ (finPhi0_pos hBD x').ne' (√(B x') * √(D x))]
  calc -((finPhi0 B D x')⁻¹ * (finPhi0 B D x' * (√(B x') * √(D x))))
      = -(finPhi0 B D x')⁻¹ * ((finPhi0 B D x' * √(B x')) * √(D x)) := by ring
    _ = -(finPhi0 B D x')⁻¹ * ((finPhi0 B D x * √(D x)) * √(D x)) := by
      rw [← finPhi0_mul_sqrt_D_eq hBD h3]
    _ = -(finPhi0 B D x')⁻¹ * (finPhi0 B D x * (√(D x) * √(D x))) := by ring
    _ = -(finPhi0 B D x')⁻¹ * D x * finPhi0 B D x := by
      rw [Real.mul_self_sqrt (hBD.D_nonneg x)]; ring

/-- Bidiagonal factorization `ℋ = 𝒜ᵀ 𝒜` of the finite quantum Hamiltonian. -/
theorem finQuantumHamiltonian_eq_transpose_mul_self {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finQuantumHamiltonian B D = (finFactorA B D)ᵀ * finFactorA B D := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨_, _, hD0, _⟩
  ext x y
  rw [Matrix.mul_apply, finQuantumHamiltonian_apply]
  have hterm : ∀ z : Fin (N + 1), (finFactorA B D)ᵀ x z * finFactorA B D z y =
      (if z = x then √(B x) * finFactorA B D x y else 0) +
        (if x.1 = z.1 + 1 then -√(D x) * finFactorA B D z y else 0) := fun z ↦ by
    have : z = x ↔ z.1 = x.1 := Fin.ext_iff
    rw [Matrix.transpose_apply, finFactorA_apply]
    split_ifs <;> first | (subst ‹z = x›; ring1) | ring1 | (exfalso; omega)
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sum_ite_succ_eq_val]
  by_cases h1 : x.1 = y.1
  · have hxy : x = y := Fin.ext h1
    subst hxy
    simp only [↓reduceIte, finFactorA_apply, Real.mul_self_sqrt (hBD.B_nonneg x)]
    split_ifs with hx0 ha hb
    · exfalso; omega
    · rw [neg_mul_neg, Real.mul_self_sqrt (hBD.D_nonneg x)]
    · exfalso; omega
    · rw [show x = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hD0, add_zero]
  · by_cases h2 : x.1 = y.1 + 1
    · have hpred : (⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ : Fin (N + 1)) = y :=
        Fin.ext (by dsimp; omega)
      rw [hpred]
      simp only [finFactorA_apply]
      split_ifs <;> first | (rw [Real.sqrt_mul (hBD.B_nonneg y)]; ring1) | (exfalso; omega)
    · simp only [finFactorA_apply]
      split_ifs <;>
        first | ring1 | (rw [Real.sqrt_mul (hBD.B_nonneg x)]; ring1) | (exfalso; dsimp at *; omega)

/-- Symmetry `ℋᵀ = ℋ` of the finite quantum Hamiltonian. -/
theorem finQuantumHamiltonian_isSymm {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    (finQuantumHamiltonian B D).IsSymm := by
  ext x y
  rw [Matrix.transpose_apply, finQuantumHamiltonian_apply, finQuantumHamiltonian_apply]
  by_cases h1 : x.1 = y.1
  · have hxy : x = y := Fin.ext h1; subst hxy; simp
  · split_ifs <;> first | rfl | (exfalso; omega)

/-- Hermitian property of the real finite quantum Hamiltonian `ℋ`. -/
theorem finQuantumHamiltonian_isHermitian {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    (finQuantumHamiltonian B D).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact finQuantumHamiltonian_isSymm B D

/-- Positive semi-definiteness of the finite quantum Hamiltonian `ℋ`. -/
theorem finQuantumHamiltonian_posSemidef {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    (finQuantumHamiltonian B D).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨finQuantumHamiltonian_isHermitian B D, fun u ↦ ?_⟩
  rw [finQuantumHamiltonian_eq_transpose_mul_self hBD, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose, star_trivial]
  exact Finset.sum_nonneg fun x _ ↦ mul_self_nonneg _

/-- Ground-state ratio vector `φ₀` is annihilated by `𝒜` on `Fin (N + 1)`. -/
theorem finFactorA_mulVec_finPhi0 {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finFactorA B D *ᵥ finPhi0 B D = 0 := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨_, hBN, _, _⟩
  ext x
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hterm : ∀ y : Fin (N + 1), finFactorA B D x y * finPhi0 B D y =
      (if y = x then √(B x) * finPhi0 B D x else 0) +
        (if y.1 = x.1 + 1 then -√(D y) * finPhi0 B D y else 0) := fun y ↦ by
    have : y = x ↔ x.1 = y.1 := ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
    rw [finFactorA_apply]
    split_ifs <;> first | (subst ‹y = x›; ring1) | ring1 | (exfalso; omega)
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sum_ite_val_eq_succ]
  split_ifs with hx
  · have hrel := finPhi0_mul_sqrt_D_eq hBD (x := ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) (y := x) rfl
    linarith
  · rw [show x = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := x.2; omega), hBN]; simp

/-- Ground-state ratio vector `φ₀` is a zero eigenvector of `ℋ` on `Fin (N + 1)`. -/
theorem finQuantumHamiltonian_mulVec_finPhi0 {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finQuantumHamiltonian B D *ᵥ finPhi0 B D = 0 := by
  rw [finQuantumHamiltonian_eq_transpose_mul_self hBD, ← Matrix.mulVec_mulVec,
    finFactorA_mulVec_finPhi0 hBD, Matrix.mulVec_zero]

/-- Ground-state ratio sequence `φ₀` is annihilated by the semi-infinite factor `𝒜`. -/
theorem natFactorAApply_natPhi0 {B D : ℕ → ℝ} (hBD : IsNatBirthDeathRates B D) (x : ℕ) :
    natFactorAApply B D (natPhi0 B D) x = 0 := by
  rw [natFactorAApply_apply, natPhi0_succ B D hBD x]
  have hDpos := (isNatBirthDeathRates_iff B D).mp hBD |>.2.2 (x + 1) (Nat.succ_pos x)
  have hDne : √(D (x + 1)) ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
  calc √(B x) * natPhi0 B D x - √(D (x + 1)) * (natPhi0 B D x * (√(B x) / √(D (x + 1))))
      = √(B x) * natPhi0 B D x -
          natPhi0 B D x * (√(D (x + 1)) * (√(B x) / √(D (x + 1)))) := by ring
    _ = 0 := by rw [mul_div_cancel₀ _ hDne]; ring

private lemma finDualHamiltonian_eq_neg_transpose {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    finDualHamiltonian B D = -(finBDGenerator B D)ᵀ := by
  ext x y
  rw [finDualHamiltonian_apply, Matrix.neg_apply, Matrix.transpose_apply, finBDGenerator_apply]
  by_cases h1 : x.1 = y.1
  · have hxy : x = y := Fin.ext h1; subst hxy; simp
  · split_ifs <;> first | ring1 | (exfalso; omega)

private lemma finPhiDiag_mul_dualHamiltonian {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finPhiDiag B D * finDualHamiltonian B D = finQuantumHamiltonian B D * finPhiDiag B D := by
  have htr := congr_arg Matrix.transpose (finPhiDiag_mul_quantumHamiltonian hBD)
  rw [Matrix.transpose_mul, (finQuantumHamiltonian_isSymm B D).eq, finPhiDiag_def,
    Matrix.diagonal_transpose, Matrix.transpose_mul, Matrix.diagonal_transpose,
    Matrix.transpose_neg, ← finDualHamiltonian_eq_neg_transpose, ← finPhiDiag_def] at htr
  exact htr.symm

/-- Dual similarity relation `ℋ̃ = Φ⁻¹ ℋ Φ` on `Fin (N + 1)`. -/
theorem finDualHamiltonian_eq_conj {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finDualHamiltonian B D = (finPhiDiag B D)⁻¹ * finQuantumHamiltonian B D * finPhiDiag B D := by
  have hdet : IsUnit (finPhiDiag B D).det := isUnit_iff_ne_zero.mpr (finPhiDiag_det_ne_zero hBD)
  have hinv : (finPhiDiag B D)⁻¹ * finPhiDiag B D = 1 := (finPhiDiag B D).nonsing_inv_mul hdet
  have hmul := congr_arg ((finPhiDiag B D)⁻¹ * ·) (finPhiDiag_mul_dualHamiltonian hBD)
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, ← Matrix.mul_assoc] at hmul
  exact hmul

/-- Row sums of the dual tridiagonal matrix `ℋ̃` vanish under reflecting boundary conditions. -/
theorem finDualHamiltonian_row_sum {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    ∑ y : Fin (N + 1), finDualHamiltonian B D x y = 0 := by
  rw [finDualHamiltonian_eq_neg_transpose]
  simp only [Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_neg_distrib, neg_eq_zero]
  exact finBDGenerator_col_sum hBD x

/-- Matrix-vector action of `ℋ̃` coincides with the difference operator `finDiffOp`. -/
theorem finDualHamiltonian_mulVec {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (v : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    (finDualHamiltonian B D *ᵥ v) x = finDiffOp B D v x := by
  rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨_, hBN, hD0, _⟩
  rw [Matrix.mulVec, dotProduct, finDiffOp_apply]
  have hsplit : ∀ y : Fin (N + 1), finDualHamiltonian B D x y * v y =
      (if y = x then (B x + D x) * v y else 0) + (if y.1 = x.1 + 1 then -B x * v y else 0) +
        (if x.1 = y.1 + 1 then -D x * v y else 0) := fun y ↦ by
    have : y = x ↔ x.1 = y.1 := ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
    rw [finDualHamiltonian_apply]; split_ifs <;> first | ring1 | (exfalso; omega)
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    sum_ite_val_eq_succ, sum_ite_succ_eq_val]
  have hB : B x * v x + (if hx : x.1 < N then -B x * v ⟨x.1 + 1, Nat.succ_lt_succ hx⟩ else 0) =
      if hx : x.1 < N then B x * (v x - v ⟨x.1 + 1, Nat.succ_lt_succ hx⟩) else 0 := by
    split_ifs with hx
    · ring
    · rw [show x = Fin.last N from Fin.ext (by rw [Fin.val_last]; have := x.2; omega), hBN]; ring
  have hD : D x * v x +
      (if 0 < x.1 then -D x * v ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩ else 0) =
      if 0 < x.1 then D x * (v x - v ⟨x.1 - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) x.2⟩)
      else 0 := by
    split_ifs with hx
    · ring
    · rw [show x = 0 from Fin.ext (by rw [Fin.val_zero]; omega), hD0]; ring
  linarith

/-- Constant vector `v₀(x) = 1` is annihilated by `finDiffOp`. -/
theorem finDiffOp_const_one {N : ℕ} (B D : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    finDiffOp B D (fun _ ↦ 1) x = 0 := by
  simp

/-- Constant sequence `v₀(x) = 1` is annihilated by `natDiffOp`. -/
theorem natDiffOp_const_one (B D : ℕ → ℝ) (x : ℕ) :
    natDiffOp B D (fun _ ↦ 1) x = 0 := by
  simp

/-- The constant zero-mode solution `v₀(x) = 1` on `ℕ` is not square-summable (`v₀ ∉ ℓ²(ℕ)`). -/
theorem not_memℓp_const_one : ¬ Memℓp (fun _ : ℕ ↦ (1 : ℝ)) 2 := by
  intro h
  have hsum : Summable (fun _ : ℕ ↦ (1 : ℝ)) := by
    simpa using h.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  exact zero_ne_one (tendsto_nhds_unique hsum.tendsto_atTop_zero tendsto_const_nhds)

/-- Similarity bridge `ℋ(φ₀ v)(x) = φ₀(x) (ℋ̃ v)(x)` on `Fin (N + 1)`. -/
theorem finQuantumHamiltonian_mulVec_finPhi0_mul {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (v : Fin (N + 1) → ℝ) (x : Fin (N + 1)) :
    (finQuantumHamiltonian B D *ᵥ fun y ↦ finPhi0 B D y * v y) x =
      finPhi0 B D x * finDiffOp B D v x := by
  have hdiag : (fun y ↦ finPhi0 B D y * v y) = finPhiDiag B D *ᵥ v := by
    ext y; simp [finPhiDiag_def, Matrix.mulVec_diagonal]
  rw [hdiag, Matrix.mulVec_mulVec, ← finPhiDiag_mul_dualHamiltonian hBD, ← Matrix.mulVec_mulVec,
    finPhiDiag_def, Matrix.mulVec_diagonal, finDualHamiltonian_mulVec hBD]

/-- Weighted self-adjointness of `finDiffOp` with respect to the measure `φ₀(x)²`. -/
theorem finDiffOp_selfAdjoint {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u v : Fin (N + 1) → ℝ) :
    (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D v x) =
      ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D u x * v x := by
  let phiU : Fin (N + 1) → ℝ := fun x ↦ finPhi0 B D x * u x
  let phiV : Fin (N + 1) → ℝ := fun x ↦ finPhi0 B D x * v x
  have hlhs : (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * u x * finDiffOp B D v x) =
      phiU ⬝ᵥ (finQuantumHamiltonian B D *ᵥ phiV) := by
    simp only [dotProduct, phiU, phiV, finQuantumHamiltonian_mulVec_finPhi0_mul hBD]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  have hrhs : (∑ x : Fin (N + 1), finPhi0 B D x ^ 2 * finDiffOp B D u x * v x) =
      (finQuantumHamiltonian B D *ᵥ phiU) ⬝ᵥ phiV := by
    simp only [dotProduct, phiU, phiV, finQuantumHamiltonian_mulVec_finPhi0_mul hBD]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlhs, hrhs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (finQuantumHamiltonian_isSymm B D).eq]

/-- Semi-infinite similarity bridge `(ℋ(φ₀ v))(x) = φ₀(x) (ℋ̃ v)(x)` on `ℕ`. -/
theorem natQuantumHamiltonianApply_natPhi0_mul {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D) (v : ℕ → ℝ) (x : ℕ) :
    natQuantumHamiltonianApply B D (fun y ↦ natPhi0 B D y * v y) x =
      natPhi0 B D x * natDiffOp B D v x := by
  have hrel : ∀ k : ℕ, natPhi0 B D (k + 1) * √(D (k + 1)) = natPhi0 B D k * √(B k) := fun k ↦ by
    have hDpos := (isNatBirthDeathRates_iff B D).mp hBD |>.2.2 (k + 1) (Nat.succ_pos k)
    rw [natPhi0_succ B D hBD k, mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hDpos).ne']
  have hstep : ∀ k : ℕ, √(B k * D (k + 1)) * (natPhi0 B D (k + 1) * v (k + 1)) =
      natPhi0 B D k * B k * v (k + 1) := fun k ↦ by
    rw [Real.sqrt_mul (hBD.B_nonneg k)]
    calc √(B k) * √(D (k + 1)) * (natPhi0 B D (k + 1) * v (k + 1))
        = (natPhi0 B D (k + 1) * √(D (k + 1))) * √(B k) * v (k + 1) := by ring
      _ = natPhi0 B D k * (√(B k) * √(B k)) * v (k + 1) := by rw [hrel k]; ring
      _ = natPhi0 B D k * B k * v (k + 1) := by rw [Real.mul_self_sqrt (hBD.B_nonneg k)]
  rw [natQuantumHamiltonianApply_apply, natDiffOp_apply]
  rcases x with _ | k
  · have hD0 := (isNatBirthDeathRates_iff B D).mp hBD |>.2.1
    simp only [↓reduceIte, hD0, add_zero, sub_zero, hstep 0]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hstep (k + 1)]
    have hprev : √(B k * D (k + 1)) * (natPhi0 B D k * v k) =
        natPhi0 B D (k + 1) * D (k + 1) * v k := by
      rw [Real.sqrt_mul (hBD.B_nonneg k)]
      calc √(B k) * √(D (k + 1)) * (natPhi0 B D k * v k)
          = (natPhi0 B D k * √(B k)) * √(D (k + 1)) * v k := by ring
        _ = natPhi0 B D (k + 1) * (√(D (k + 1)) * √(D (k + 1))) * v k := by rw [← hrel k]; ring
        _ = natPhi0 B D (k + 1) * D (k + 1) * v k := by
          rw [Real.mul_self_sqrt (hBD.D_nonneg (k + 1))]
    rw [hprev]; ring

/-- Ground-state ratio sequence `φ₀` is annihilated by the semi-infinite Hamiltonian `ℋ`. -/
theorem natQuantumHamiltonianApply_natPhi0 {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D) (x : ℕ) :
    natQuantumHamiltonianApply B D (natPhi0 B D) x = 0 := by
  have heq : natPhi0 B D = fun y ↦ natPhi0 B D y * 1 := funext fun y ↦ (mul_one _).symm
  rw [heq, natQuantumHamiltonianApply_natPhi0_mul hBD, natDiffOp_const_one, mul_zero]

/-- Semi-infinite generator intertwining `(L(φ₀ u))(x) = -φ₀(x) (ℋ u)(x)` on `ℕ`. -/
theorem natBDGeneratorApply_natPhi0_mul {B D : ℕ → ℝ}
    (hBD : IsNatBirthDeathRates B D) (u : ℕ → ℝ) (x : ℕ) :
    natBDGeneratorApply B D (fun y ↦ natPhi0 B D y * u y) x =
      -natPhi0 B D x * natQuantumHamiltonianApply B D u x := by
  have hrel : ∀ k : ℕ, natPhi0 B D (k + 1) * √(D (k + 1)) = natPhi0 B D k * √(B k) := fun k ↦ by
    have hDpos := (isNatBirthDeathRates_iff B D).mp hBD |>.2.2 (k + 1) (Nat.succ_pos k)
    rw [natPhi0_succ B D hBD k, mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hDpos).ne']
  have hnext : ∀ k : ℕ, D (k + 1) * (natPhi0 B D (k + 1) * u (k + 1)) =
      natPhi0 B D k * √(B k * D (k + 1)) * u (k + 1) := fun k ↦ by
    rw [Real.sqrt_mul (hBD.B_nonneg k)]
    calc D (k + 1) * (natPhi0 B D (k + 1) * u (k + 1))
        = (√(D (k + 1)) * √(D (k + 1))) * (natPhi0 B D (k + 1) * u (k + 1)) := by
          rw [Real.mul_self_sqrt (hBD.D_nonneg (k + 1))]
      _ = (natPhi0 B D (k + 1) * √(D (k + 1))) * √(D (k + 1)) * u (k + 1) := by ring
      _ = natPhi0 B D k * (√(B k) * √(D (k + 1))) * u (k + 1) := by rw [hrel k]; ring
  rw [natBDGeneratorApply_apply, natQuantumHamiltonianApply_apply]
  rcases x with _ | k
  · simp only [↓reduceIte, hnext 0]; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hnext (k + 1)]
    have hprev : B k * (natPhi0 B D k * u k) =
        natPhi0 B D (k + 1) * √(B k * D (k + 1)) * u k := by
      rw [Real.sqrt_mul (hBD.B_nonneg k)]
      calc B k * (natPhi0 B D k * u k)
          = (√(B k) * √(B k)) * (natPhi0 B D k * u k) := by
            rw [Real.mul_self_sqrt (hBD.B_nonneg k)]
        _ = (natPhi0 B D k * √(B k)) * √(B k) * u k := by ring
        _ = natPhi0 B D (k + 1) * (√(B k) * √(D (k + 1))) * u k := by rw [← hrel k]; ring
    rw [hprev]; ring

/-- Stationarity `(L π)(x) = 0` of `natStationaryDist B D` on `ℕ` under
`IsSummableNatBirthDeathRates B D`. -/
theorem natBDGeneratorApply_natStationaryDist {B D : ℕ → ℝ}
    (hBD : IsSummableNatBirthDeathRates B D) (x : ℕ) :
    natBDGeneratorApply B D (natStationaryDist B D) x = 0 := by
  have hRates : IsNatBirthDeathRates B D := ((isSummableNatBirthDeathRates_iff B D).mp hBD).1
  have hlin : natBDGeneratorApply B D (natStationaryDist B D) x =
      natNormConst0 B D ^ 2 *
        natBDGeneratorApply B D (fun y ↦ natPhi0 B D y * natPhi0 B D y) x := by
    simp only [natBDGeneratorApply_apply, natStationaryDist_apply, sq]
    split_ifs <;> ring
  rw [hlin, natBDGeneratorApply_natPhi0_mul hRates, natQuantumHamiltonianApply_natPhi0 hRates,
    mul_zero, mul_zero]

/-! ### Section 2: Spectral Simplicity, Strict Positivity, and Canonical Finite Eigenbasis -/

/-- Three-term recurrence uniqueness: any eigenvector of `ℋ` vanishing at `0` is zero. -/
theorem finQuantumHamiltonian_eigenvector_eq_zero_of_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {u : Fin (N + 1) → ℝ} {E : ℝ}
    (hu : finQuantumHamiltonian B D *ᵥ u = E • u) (hu0 : u 0 = 0) :
    u = 0 := by
  suffices hall : ∀ m : ℕ, ∀ hm : m < N + 1, u ⟨m, hm⟩ = 0 by
    ext ⟨m, hm⟩; exact hall m hm
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    rcases m with _ | k
    · exact hu0
    · have hkN : k < N := Nat.lt_of_succ_lt_succ hm
      let xk : Fin (N + 1) := ⟨k, Nat.lt_of_succ_lt hm⟩
      let xsucc : Fin (N + 1) := ⟨k + 1, hm⟩
      have huk : u xk = 0 := ih k (Nat.lt_succ_self k) (Nat.lt_of_succ_lt hm)
      have hrow := congr_fun hu xk
      rw [Pi.smul_apply, smul_eq_mul, huk, mul_zero, Matrix.mulVec, dotProduct] at hrow
      have hsplit : ∀ y : Fin (N + 1), finQuantumHamiltonian B D xk y * u y =
          (if y = xk then (B xk + D xk) * u y else 0) +
            (if k = y.1 + 1 then -√(B y * D xk) * u y else 0) +
            (if y.1 = k + 1 then -√(B xk * D y) * u y else 0) := fun y ↦ by
        have : y = xk ↔ k = y.1 := ⟨fun h ↦ h ▸ rfl, fun h ↦ Fin.ext h.symm⟩
        rw [finQuantumHamiltonian_apply]
        change (if k = y.1 then B xk + D xk else if k = y.1 + 1 then -√(B y * D xk)
            else if y.1 = k + 1 then -√(B xk * D y) else 0) * u y = _
        split_ifs <;> first | ring1 | (exfalso; omega)
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        huk, mul_zero, zero_add] at hrow
      have hprev : (∑ y : Fin (N + 1), if k = y.1 + 1 then -√(B y * D xk) * u y else 0) = 0 := by
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        split_ifs with hky
        · rw [ih y.1 (by omega) y.2, mul_zero]
        · rfl
      have hnext := sum_ite_val_eq_succ xk (fun y ↦ -√(B xk * D y) * u y)
      change (∑ y : Fin (N + 1), if y.1 = k + 1 then -√(B xk * D y) * u y else 0) =
        if hk : k < N then -√(B xk * D ⟨k + 1, Nat.succ_lt_succ hk⟩) *
          u ⟨k + 1, Nat.succ_lt_succ hk⟩ else 0 at hnext
      rw [hprev, zero_add, hnext] at hrow
      simp only [hkN] at hrow
      rcases (isFinBirthDeathRates_iff B D).mp hBD with ⟨hBpos, _, _, hDpos⟩
      have hprod_pos := mul_pos (hBpos xk hkN) (hDpos xsucc (Nat.succ_pos k))
      have hrad_ne : -√(B xk * D xsucc) ≠ 0 := neg_ne_zero.mpr (Real.sqrt_pos.mpr hprod_pos).ne'
      exact (mul_eq_zero.mp hrow).resolve_left hrad_ne

/-- Any two eigenvectors of `ℋ` sharing the same eigenvalue are proportional. -/
theorem finQuantumHamiltonian_eigenvector_proportional {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {u w : Fin (N + 1) → ℝ} {E : ℝ}
    (hu : finQuantumHamiltonian B D *ᵥ u = E • u)
    (hw : finQuantumHamiltonian B D *ᵥ w = E • w) (hw_ne : w ≠ 0) :
    u = (u 0 / w 0) • w := by
  have hw0 : w 0 ≠ 0 := fun h0 ↦
    hw_ne (finQuantumHamiltonian_eigenvector_eq_zero_of_zero hBD hw h0)
  have hsub : finQuantumHamiltonian B D *ᵥ (u - (u 0 / w 0) • w) = E • (u - (u 0 / w 0) • w) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hw, smul_sub, smul_comm]
  have hsub0 : (u - (u 0 / w 0) • w) 0 = 0 := by simp [div_mul_cancel₀ _ hw0]
  exact sub_eq_zero.mp (finQuantumHamiltonian_eigenvector_eq_zero_of_zero hBD hsub hsub0)

/-- Orthogonal nonzero eigenvectors of `ℋ` have distinct eigenvalues. -/
theorem finQuantumHamiltonian_eigenvalue_ne_of_orthogonal {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {u w : Fin (N + 1) → ℝ} {E₁ E₂ : ℝ}
    (hu : finQuantumHamiltonian B D *ᵥ u = E₁ • u)
    (hw : finQuantumHamiltonian B D *ᵥ w = E₂ • w)
    (hu_ne : u ≠ 0) (hw_ne : w ≠ 0) (horth : u ⬝ᵥ w = 0) :
    E₁ ≠ E₂ := by
  intro hEq
  subst hEq
  have hw0 : w 0 ≠ 0 := fun h0 ↦
    hw_ne (finQuantumHamiltonian_eigenvector_eq_zero_of_zero hBD hw h0)
  rw [finQuantumHamiltonian_eigenvector_proportional hBD hu hw hw_ne,
    smul_dotProduct, smul_eq_mul] at horth
  have hw_dot : 0 < w ⬝ᵥ w :=
    lt_of_lt_of_le (mul_self_pos.mpr hw0)
      (Finset.single_le_sum (fun x _ ↦ mul_self_nonneg (w x)) (Finset.mem_univ 0))
  have hu0 : u 0 = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp horth).resolve_right hw_dot.ne')).resolve_right hw0
  exact hu_ne (finQuantumHamiltonian_eigenvector_eq_zero_of_zero hBD hu hu0)

/-- Kernel characterization of `ℋ`: `ℋ u = 0` iff `u` is a scalar multiple of `φ₀`. -/
theorem finQuantumHamiltonian_mulVec_eq_zero_iff {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u : Fin (N + 1) → ℝ) :
    finQuantumHamiltonian B D *ᵥ u = 0 ↔ u = u 0 • finPhi0 B D := by
  constructor
  · intro hu
    have huE : finQuantumHamiltonian B D *ᵥ u = (0 : ℝ) • u := by simp [hu]
    have hphiE : finQuantumHamiltonian B D *ᵥ finPhi0 B D = (0 : ℝ) • finPhi0 B D := by
      simp [finQuantumHamiltonian_mulVec_finPhi0 hBD]
    have hphi_ne : finPhi0 B D ≠ 0 := fun h ↦ by have := congr_fun h 0; simp at this
    simpa using finQuantumHamiltonian_eigenvector_proportional hBD huE hphiE hphi_ne
  · rintro h
    rw [h, Matrix.mulVec_smul, finQuantumHamiltonian_mulVec_finPhi0 hBD, smul_zero]

/-- Kernel equivalence `𝒜 u = 0 ↔ u = u(0) φ₀` from the factorization `ℋ = 𝒜ᵀ 𝒜`. -/
theorem finFactorA_mulVec_eq_zero_iff {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (u : Fin (N + 1) → ℝ) :
    finFactorA B D *ᵥ u = 0 ↔ u = u 0 • finPhi0 B D := by
  rw [← finQuantumHamiltonian_mulVec_eq_zero_iff hBD]
  constructor
  · intro hA
    rw [finQuantumHamiltonian_eq_transpose_mul_self hBD, ← Matrix.mulVec_mulVec, hA,
      Matrix.mulVec_zero]
  · intro hH
    have hdot : (finFactorA B D *ᵥ u) ⬝ᵥ (finFactorA B D *ᵥ u) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
        ← finQuantumHamiltonian_eq_transpose_mul_self hBD, hH, zero_dotProduct]
    ext x
    have hsq : (finFactorA B D *ᵥ u) x * (finFactorA B D *ᵥ u) x ≤ 0 := by
      rw [← hdot]
      exact Finset.single_le_sum (fun y _ ↦ mul_self_nonneg _) (Finset.mem_univ x)
    exact mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg _))

/-- Canonical eigenvalues `ℰ(0) < ℰ(1) < ⋯ < ℰ(N)` of `ℋ` on `Fin (N + 1)` sorted in increasing
order. -/
def finEigenvalue {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D) :
    Fin (N + 1) → ℝ :=
  let hH := (finQuantumHamiltonian_posSemidef hBD).isHermitian
  fun n ↦ hH.eigenvalues (Tuple.sort hH.eigenvalues n)

private def rawEigenvector {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n : Fin (N + 1)) : Fin (N + 1) → ℝ :=
  let hH := (finQuantumHamiltonian_posSemidef hBD).isHermitian
  ⇑(hH.eigenvectorBasis (Tuple.sort hH.eigenvalues n))

/-- Canonical sign-normalized orthonormal eigenvectors `φ̂_n` of `ℋ` on `Fin (N + 1)` with
`φ̂_n(0) > 0`. -/
def finPhiHat {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n x : Fin (N + 1)) : ℝ :=
  (if 0 < rawEigenvector B D hBD n 0 then 1 else -1) * rawEigenvector B D hBD n x

private lemma rawEigenvector_mulVec {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    finQuantumHamiltonian B D *ᵥ rawEigenvector B D hBD n =
      finEigenvalue B D hBD n • rawEigenvector B D hBD n := by
  let hH := (finQuantumHamiltonian_posSemidef hBD).isHermitian
  exact hH.mulVec_eigenvectorBasis (Tuple.sort hH.eigenvalues n)

private lemma rawEigenvector_orthonormal {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1), rawEigenvector B D hBD n x * rawEigenvector B D hBD m x) =
      if n = m then 1 else 0 := by
  let hH := (finQuantumHamiltonian_posSemidef hBD).isHermitian
  let σ := Tuple.sort hH.eigenvalues
  have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal (σ n) (σ m)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct] at horth
  simp only [σ.injective.eq_iff] at horth
  simpa [rawEigenvector, hH, σ, mul_comm] using horth

/-- Each canonical eigenvector `φ̂_n` satisfies `ℋ φ̂_n = ℰ(n) φ̂_n`. -/
theorem finQuantumHamiltonian_mulVec_finPhiHat {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    finQuantumHamiltonian B D *ᵥ finPhiHat B D hBD n =
      finEigenvalue B D hBD n • finPhiHat B D hBD n := by
  have hsmul : finPhiHat B D hBD n =
      (if 0 < rawEigenvector B D hBD n 0 then (1 : ℝ) else -1) • rawEigenvector B D hBD n := rfl
  rw [hsmul, Matrix.mulVec_smul, rawEigenvector_mulVec hBD n, smul_comm]

/-- Orthonormality `∑_x φ̂_n(x) φ̂_m(x) = δ_{n,m}` on `Fin (N + 1)`. -/
theorem finPhiHat_orthonormal {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n m : Fin (N + 1)) :
    (∑ x : Fin (N + 1), finPhiHat B D hBD n x * finPhiHat B D hBD m x) =
      if n = m then 1 else 0 := by
  let s : Fin (N + 1) → ℝ := fun k ↦ if 0 < rawEigenvector B D hBD k 0 then 1 else -1
  have hterm : ∀ x : Fin (N + 1), finPhiHat B D hBD n x * finPhiHat B D hBD m x =
      (s n * s m) * (rawEigenvector B D hBD n x * rawEigenvector B D hBD m x) :=
    fun x ↦ by dsimp [finPhiHat, s]; ring
  simp_rw [hterm, ← Finset.mul_sum, rawEigenvector_orthonormal hBD n m]
  by_cases hnm : n = m
  · subst hnm
    have hsq : s n * s n = 1 := by dsimp [s]; split_ifs <;> norm_num
    simp [hsq]
  · simp [hnm]

/-- Completeness `∑_n φ̂_n(x) φ̂_n(y) = δ_{x,y}` of the canonical eigenmodes on `Fin (N + 1)`. -/
theorem finPhiHat_complete {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x y : Fin (N + 1)) :
    (∑ n : Fin (N + 1), finPhiHat B D hBD n x * finPhiHat B D hBD n y) =
      if x = y then 1 else 0 := by
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := Matrix.of (finPhiHat B D hBD)
  have hMMt : M * Mᵀ = 1 := by
    ext n m
    rw [Matrix.mul_apply, Matrix.one_apply]
    simpa [M] using finPhiHat_orthonormal hBD n m
  have hMtM : Mᵀ * M = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hMMt
  simpa [Matrix.mul_apply, Matrix.one_apply, M] using congr_fun (congr_fun hMtM x) y

/-- Strict positivity `φ̂_n(0) > 0` at the reflecting boundary `x = 0`. -/
theorem finPhiHat_zero_coord_pos {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    0 < finPhiHat B D hBD n 0 := by
  have hne : rawEigenvector B D hBD n ≠ 0 := fun h0 ↦ by
    have hnorm := rawEigenvector_orthonormal hBD n n; simp [h0] at hnorm
  have h0_ne : rawEigenvector B D hBD n 0 ≠ 0 := fun hz ↦
    hne (finQuantumHamiltonian_eigenvector_eq_zero_of_zero hBD (rawEigenvector_mulVec hBD n) hz)
  dsimp [finPhiHat]
  split_ifs with hpos
  · linarith
  · linarith [lt_of_le_of_ne (not_lt.mp hpos) h0_ne]

/-- Nonnegativity of all finite eigenvalues `ℰ(n) ≥ 0`. -/
theorem finEigenvalue_nonneg {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    0 ≤ finEigenvalue B D hBD n :=
  (finQuantumHamiltonian_posSemidef hBD).eigenvalues_nonneg _

/-- Strict monotonicity `ℰ(0) < ℰ(1) < ⋯ < ℰ(N)` of the finite spectrum. -/
theorem finEigenvalue_strictMono {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    StrictMono (finEigenvalue B D hBD) := by
  have hmono : Monotone (finEigenvalue B D hBD) :=
    Tuple.monotone_sort (finQuantumHamiltonian_posSemidef hBD).isHermitian.eigenvalues
  refine hmono.strictMono_of_injective fun n m hEq ↦ ?_
  by_contra hne
  have hn_ne : finPhiHat B D hBD n ≠ 0 :=
    fun h ↦ (finPhiHat_zero_coord_pos hBD n).ne' (congr_fun h 0)
  have hm_ne : finPhiHat B D hBD m ≠ 0 :=
    fun h ↦ (finPhiHat_zero_coord_pos hBD m).ne' (congr_fun h 0)
  have horth : finPhiHat B D hBD n ⬝ᵥ finPhiHat B D hBD m = 0 := by
    simpa [dotProduct, hne] using finPhiHat_orthonormal hBD n m
  exact finQuantumHamiltonian_eigenvalue_ne_of_orthogonal hBD
    (finQuantumHamiltonian_mulVec_finPhiHat hBD n)
    (finQuantumHamiltonian_mulVec_finPhiHat hBD m) hn_ne hm_ne horth hEq

private lemma exists_nonzero_dot_finPhiHat {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {u : Fin (N + 1) → ℝ} (hu0 : u 0 ≠ 0) :
    ∃ k : Fin (N + 1), finPhiHat B D hBD k ⬝ᵥ u ≠ 0 := by
  by_contra! hall
  apply hu0
  calc u 0
      = ∑ x : Fin (N + 1), (if 0 = x then 1 else 0) * u x := by simp
    _ = ∑ x : Fin (N + 1),
        (∑ k : Fin (N + 1), finPhiHat B D hBD k 0 * finPhiHat B D hBD k x) * u x := by
      simp_rw [finPhiHat_complete hBD]
    _ = ∑ k : Fin (N + 1), finPhiHat B D hBD k 0 * (finPhiHat B D hBD k ⬝ᵥ u) := by
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp [dotProduct, Finset.mul_sum]
    _ = 0 := by simp [hall]

/-- The ground eigenvalue vanishes: `ℰ(0) = 0`. -/
@[simp]
theorem finEigenvalue_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finEigenvalue B D hBD 0 = 0 := by
  rcases exists_nonzero_dot_finPhiHat hBD (by simp : finPhi0 B D 0 ≠ 0) with ⟨n, hn⟩
  have hdot : finEigenvalue B D hBD n * (finPhiHat B D hBD n ⬝ᵥ finPhi0 B D) = 0 := by
    calc finEigenvalue B D hBD n * (finPhiHat B D hBD n ⬝ᵥ finPhi0 B D)
        = (finQuantumHamiltonian B D *ᵥ finPhiHat B D hBD n) ⬝ᵥ finPhi0 B D := by
          rw [finQuantumHamiltonian_mulVec_finPhiHat hBD n, smul_dotProduct, smul_eq_mul]
      _ = finPhiHat B D hBD n ⬝ᵥ (finQuantumHamiltonian B D *ᵥ finPhi0 B D) := by
          rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            (finQuantumHamiltonian_isSymm B D).eq]
      _ = 0 := by rw [finQuantumHamiltonian_mulVec_finPhi0 hBD, dotProduct_zero]
  have hEn : finEigenvalue B D hBD n = 0 := (mul_eq_zero.mp hdot).resolve_right hn
  exact le_antisymm
    (hEn ▸ (finEigenvalue_strictMono hBD).monotone (Fin.zero_le n))
    (finEigenvalue_nonneg hBD 0)

/-- Strict positivity `ℰ(n) > 0` for all excited modes `n ≠ 0`. -/
theorem finEigenvalue_pos {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) {n : Fin (N + 1)} (hn : n ≠ 0) :
    0 < finEigenvalue B D hBD n := by
  rw [← finEigenvalue_zero hBD]
  exact finEigenvalue_strictMono hBD (Fin.pos_iff_ne_zero.mpr hn)

/-- Classical generator eigenvector identity `L(φ₀ φ̂_n) = -ℰ(n) (φ₀ φ̂_n)` on `Fin (N + 1)`. -/
theorem finBDGenerator_mulVec_finPhi0_mul_finPhiHat {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    (finBDGenerator B D *ᵥ fun x ↦ finPhi0 B D x * finPhiHat B D hBD n x) =
      -(finEigenvalue B D hBD n) • fun x ↦ finPhi0 B D x * finPhiHat B D hBD n x := by
  have hdiag : (fun x ↦ finPhi0 B D x * finPhiHat B D hBD n x) =
      finPhiDiag B D *ᵥ finPhiHat B D hBD n := by
    ext x; simp [finPhiDiag_def, Matrix.mulVec_diagonal]
  have hneg : finBDGenerator B D * finPhiDiag B D =
      -(finPhiDiag B D * finQuantumHamiltonian B D) := by
    rw [finPhiDiag_mul_quantumHamiltonian hBD, Matrix.neg_mul, neg_neg]
  rw [hdiag, Matrix.mulVec_mulVec, hneg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    finQuantumHamiltonian_mulVec_finPhiHat hBD n, Matrix.mulVec_smul, neg_smul]

/-- Canonical `HilbertBasis` of `ℓ²(Fin (N + 1), ℝ)` formed by `finPhiHat B D hBD`. -/
def finHilbertBasis {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D) :
    HilbertBasis (Fin (N + 1)) ℝ (lp (fun _ : Fin (N + 1) ↦ ℝ) 2) := by
  let v : Fin (N + 1) → lp (fun _ : Fin (N + 1) ↦ ℝ) 2 :=
    fun n ↦ ⟨finPhiHat B D hBD n, memℓp_gen (hasSum_fintype _).summable⟩
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro n m
    rw [lp.inner_eq_tsum, tsum_fintype]; simpa [v, mul_comm] using finPhiHat_orthonormal hBD n m
  have hbot : (Submodule.span ℝ (Set.range v))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw
    refine lp.ext (funext fun x ↦ ?_)
    have horth : ∀ n : Fin (N + 1),
        ∑ y : Fin (N + 1), finPhiHat B D hBD n y * w y = 0 := fun n ↦ by
      have hin : ⟪v n, w⟫ = 0 := hw (v n) (Submodule.subset_span ⟨n, rfl⟩)
      rw [lp.inner_eq_tsum, tsum_fintype] at hin; simpa [v, mul_comm] using hin
    calc w x
        = ∑ y : Fin (N + 1), (if x = y then 1 else 0) * w y := by simp
      _ = ∑ y : Fin (N + 1),
          (∑ n : Fin (N + 1), finPhiHat B D hBD n x * finPhiHat B D hBD n y) * w y := by
        simp_rw [finPhiHat_complete hBD]
      _ = ∑ n : Fin (N + 1),
          finPhiHat B D hBD n x * (∑ y : Fin (N + 1), finPhiHat B D hBD n y * w y) := by
        simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ = 0 := by simp [horth]
  exact HilbertBasis.mkOfOrthogonalEqBot hv hbot

@[simp]
theorem finHilbertBasis_apply {N : ℕ} (B D : Fin (N + 1) → ℝ)
    (hBD : IsFinBirthDeathRates B D) (n x : Fin (N + 1)) :
    finHilbertBasis B D hBD n x = finPhiHat B D hBD n x := by
  rw [finHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Strict positivity `d₀ > 0` of the ground-state normalization constant on `Fin (N + 1)`. -/
theorem finNormConst0_pos {N : ℕ} (B D : Fin (N + 1) → ℝ) :
    0 < finNormConst0 B D := by
  rw [finNormConst0_def]
  have hsum_pos : 0 < ∑ x : Fin (N + 1), finPhi0 B D x ^ 2 :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < finPhi0 B D 0 ^ 2)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  exact div_pos one_pos (Real.sqrt_pos.mpr hsum_pos)

/-- Ground eigenmode formula `φ̂₀(x) = d₀ φ₀(x)` on `Fin (N + 1)`. -/
theorem finPhiHat_zero_apply {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    finPhiHat B D hBD 0 x = finNormConst0 B D * finPhi0 B D x := by
  have hker : finQuantumHamiltonian B D *ᵥ finPhiHat B D hBD 0 = 0 := by
    rw [finQuantumHamiltonian_mulVec_finPhiHat hBD 0, finEigenvalue_zero hBD, zero_smul]
  have hprop := (finQuantumHamiltonian_mulVec_eq_zero_iff hBD _).mp hker
  have hsum1 := finPhiHat_orthonormal hBD 0 0
  simp only [↓reduceIte] at hsum1
  have hsum_sq : finPhiHat B D hBD 0 0 ^ 2 * (∑ y : Fin (N + 1), finPhi0 B D y ^ 2) = 1 := by
    rw [Finset.mul_sum, ← hsum1]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy := congr_fun hprop y; simp only [Pi.smul_apply, smul_eq_mul] at hy; rw [hy]; ring
  have hsum_pos : 0 < ∑ y : Fin (N + 1), finPhi0 B D y ^ 2 :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < finPhi0 B D 0 ^ 2)
      (Finset.single_le_sum (fun y _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hc0 : finPhiHat B D hBD 0 0 = finNormConst0 B D := by
    rw [finNormConst0_def]
    have hsq_eq : finPhiHat B D hBD 0 0 ^ 2 =
        (1 / √(∑ y : Fin (N + 1), finPhi0 B D y ^ 2)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hsum_pos.le, eq_div_iff hsum_pos.ne', hsum_sq]
    exact (sq_eq_sq₀ (finPhiHat_zero_coord_pos hBD 0).le
      (div_pos one_pos (Real.sqrt_pos.mpr hsum_pos)).le).mp hsq_eq
  simpa [hc0] using congr_fun hprop x

/-- Stationary distribution identity `φ̂₀(x)² = π(x)` on `Fin (N + 1)`. -/
theorem finPhiHat_zero_sq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    finPhiHat B D hBD 0 x ^ 2 = finStationaryDist B D x := by
  rw [finPhiHat_zero_apply hBD x, finStationaryDist_apply]; ring

/-- Normalization `∑_x π(x) = 1` of the finite stationary distribution. -/
theorem finStationaryDist_sum {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    ∑ x : Fin (N + 1), finStationaryDist B D x = 1 := by
  simp_rw [← finPhiHat_zero_sq hBD, sq]; simpa using finPhiHat_orthonormal hBD 0 0

/-- Strict positivity `π(x) > 0` everywhere on `Fin (N + 1)`. -/
theorem finStationaryDist_pos {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (x : Fin (N + 1)) :
    0 < finStationaryDist B D x := by
  rw [← finPhiHat_zero_sq hBD, finPhiHat_zero_apply hBD x]
  exact sq_pos_of_pos (mul_pos (finNormConst0_pos B D) (finPhi0_pos hBD x))

/-- Stationarity `L π = 0` of `π(x)` under the classical generator on `Fin (N + 1)`. -/
theorem finBDGenerator_mulVec_finStationaryDist {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) :
    finBDGenerator B D *ᵥ finStationaryDist B D = 0 := by
  have hpi : finStationaryDist B D =
      finNormConst0 B D • fun x ↦ finPhi0 B D x * finPhiHat B D hBD 0 x := by
    ext x
    rw [Pi.smul_apply, smul_eq_mul, finPhiHat_zero_apply hBD x, finStationaryDist_apply]
    ring
  rw [hpi, Matrix.mulVec_smul, finBDGenerator_mulVec_finPhi0_mul_finPhiHat hBD 0,
    finEigenvalue_zero hBD, neg_zero, zero_smul, smul_zero]

/-- Unit-normalized dual eigenmodes `v_n(x) = φ̂_n(x) / (φ̂_n(0) φ₀(x))` on `Fin (N + 1)`. -/
def finDualMode {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n x : Fin (N + 1)) : ℝ :=
  finPhiHat B D hBD n x / (finPhiHat B D hBD n 0 * finPhi0 B D x)

theorem finDualMode_def {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D) :
    finDualMode B D hBD = fun n x ↦
      finPhiHat B D hBD n x / (finPhiHat B D hBD n 0 * finPhi0 B D x) := by
  rfl

@[simp]
theorem finDualMode_apply {N : ℕ} (B D : Fin (N + 1) → ℝ) (hBD : IsFinBirthDeathRates B D)
    (n x : Fin (N + 1)) :
    finDualMode B D hBD n x =
      finPhiHat B D hBD n x / (finPhiHat B D hBD n 0 * finPhi0 B D x) := by
  rfl

/-- Universal boundary normalization `v_n(0) = 1` of the finite dual modes. -/
theorem finDualMode_zero {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n : Fin (N + 1)) :
    finDualMode B D hBD n 0 = 1 := by
  rw [finDualMode_apply, finPhi0_zero, mul_one, div_self (finPhiHat_zero_coord_pos hBD n).ne']

/-- Second-order difference equation `(ℋ̃ v_n)(x) = ℰ(n) v_n(x)` for the normalized dual modes. -/
theorem finDiffOp_finDualMode {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D) (n x : Fin (N + 1)) :
    finDiffOp B D (finDualMode B D hBD n) x =
      finEigenvalue B D hBD n * finDualMode B D hBD n x := by
  have hprod : (fun y ↦ finPhi0 B D y * finDualMode B D hBD n y) =
      (finPhiHat B D hBD n 0)⁻¹ • finPhiHat B D hBD n := by
    ext y; have := (finPhi0_pos hBD y).ne'; rw [finDualMode_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hsim := finQuantumHamiltonian_mulVec_finPhi0_mul hBD (finDualMode B D hBD n) x
  rw [hprod, Matrix.mulVec_smul, finQuantumHamiltonian_mulVec_finPhiHat hBD n] at hsim
  have hrhs : ((finPhiHat B D hBD n 0)⁻¹ • (finEigenvalue B D hBD n • finPhiHat B D hBD n)) x =
      finPhi0 B D x * (finEigenvalue B D hBD n * finDualMode B D hBD n x) := by
    have := (finPhi0_pos hBD x).ne'; simp only [Pi.smul_apply, smul_eq_mul, finDualMode_apply]
    field_simp
  exact mul_left_cancel₀ (finPhi0_pos hBD x).ne' (hrhs ▸ hsim).symm

/-! ### Section 3: Master Finite Polynomial Eigensystem Identification Bridge -/

private lemma strictMono_fin_eq_id {N : ℕ} {f : Fin (N + 1) → Fin (N + 1)} (hf : StrictMono f) :
    ∀ n : Fin (N + 1), f n = n := by
  have hstep : ∀ k : ℕ, ∀ a b : Fin (N + 1), b.1 - a.1 = k → a ≤ b → (f a).1 + k ≤ (f b).1 := by
    intro k; induction k with
    | zero => intro a b _ hab; have : (f a).1 ≤ (f b).1 := hf.monotone hab; omega
    | succ m ih =>
      intro a b hdiff hab
      let b' : Fin (N + 1) := ⟨b.1 - 1, by omega⟩
      have h1 := ih a b' (by dsimp [b']; omega) (Fin.le_def.mpr (by dsimp [b']; omega))
      have h2 : (f b').1 < (f b).1 := hf (Fin.lt_def.mpr (by dsimp [b']; omega))
      omega
  intro n
  have hlo := hstep n.1 0 n (by simp) (Fin.zero_le n)
  have hhi := hstep (N - n.1) n (Fin.last N) (by simp) (Fin.le_last n)
  have hlast := (f (Fin.last N)).2
  exact Fin.ext (by omega)

/-- Master identification bridge for finite solvable BD processes: any strictly ordered family of
difference-operator eigenfunctions `P_n` normalized by `P_n(0) = 1` yields orthogonal modes
`φ_n = φ₀ P_n` whose eigenvalues `E_n` and normalized modes `d_n φ_n` coincide with
`finEigenvalue B D hBD` and `finPhiHat B D hBD`. -/
theorem fin_polynomial_eigensystem_eq {N : ℕ} {B D : Fin (N + 1) → ℝ}
    (hBD : IsFinBirthDeathRates B D)
    {P : Fin (N + 1) → Fin (N + 1) → ℝ} {E : Fin (N + 1) → ℝ}
    (hP0 : ∀ n : Fin (N + 1), P n 0 = 1)
    (hE_mono : StrictMono E)
    (hDiff : ∀ n x : Fin (N + 1), finDiffOp B D (P n) x = E n * P n x) :
    let phi : Fin (N + 1) → Fin (N + 1) → ℝ := fun n x ↦ finPhi0 B D x * P n x
    let d : Fin (N + 1) → ℝ := fun n ↦ 1 / √(∑ x : Fin (N + 1), phi n x ^ 2)
    (∀ n : Fin (N + 1), 0 < ∑ x : Fin (N + 1), phi n x ^ 2) ∧
      (∀ n : Fin (N + 1), 0 < d n) ∧
      (∀ n m : Fin (N + 1), n ≠ m → ∑ x : Fin (N + 1), phi n x * phi m x = 0) ∧
      E = finEigenvalue B D hBD ∧
      ∀ n x : Fin (N + 1), d n * phi n x = finPhiHat B D hBD n x := by
  intro phi d
  have hphi0_one : ∀ n : Fin (N + 1), phi n 0 = 1 := fun n ↦ by simp [phi, hP0 n]
  have hsum_pos : ∀ n : Fin (N + 1), 0 < ∑ x : Fin (N + 1), phi n x ^ 2 := fun n ↦
    lt_of_lt_of_le (by simp [hphi0_one n] : (0 : ℝ) < phi n 0 ^ 2)
      (Finset.single_le_sum (fun x _ ↦ sq_nonneg _) (Finset.mem_univ 0))
  have hd_pos : ∀ n : Fin (N + 1), 0 < d n := fun n ↦
    div_pos one_pos (Real.sqrt_pos.mpr (hsum_pos n))
  have heig : ∀ n : Fin (N + 1), finQuantumHamiltonian B D *ᵥ phi n = E n • phi n := fun n ↦ by
    ext x; rw [finQuantumHamiltonian_mulVec_finPhi0_mul hBD, hDiff n x]; dsimp [phi]; ring
  have horth : ∀ n m : Fin (N + 1), n ≠ m → ∑ x : Fin (N + 1), phi n x * phi m x = 0 := by
    intro n m hnm
    have hsym : E n * (phi n ⬝ᵥ phi m) = E m * (phi n ⬝ᵥ phi m) := by
      calc E n * (phi n ⬝ᵥ phi m)
          = (finQuantumHamiltonian B D *ᵥ phi n) ⬝ᵥ phi m := by
            rw [heig n, smul_dotProduct, smul_eq_mul]
        _ = phi n ⬝ᵥ (finQuantumHamiltonian B D *ᵥ phi m) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              (finQuantumHamiltonian_isSymm B D).eq]
        _ = E m * (phi n ⬝ᵥ phi m) := by rw [heig m, dotProduct_smul, smul_eq_mul]
    have hsub : (E n - E m) * (phi n ⬝ᵥ phi m) = 0 := by linarith
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hE_mono.injective.ne hnm))
  have hex_idx : ∀ n : Fin (N + 1), ∃ k : Fin (N + 1), E n = finEigenvalue B D hBD k := fun n ↦ by
    rcases exists_nonzero_dot_finPhiHat hBD (by linarith [hphi0_one n] : phi n 0 ≠ 0) with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hsym : finEigenvalue B D hBD k * (finPhiHat B D hBD k ⬝ᵥ phi n) =
        E n * (finPhiHat B D hBD k ⬝ᵥ phi n) := by
      calc finEigenvalue B D hBD k * (finPhiHat B D hBD k ⬝ᵥ phi n)
          = (finQuantumHamiltonian B D *ᵥ finPhiHat B D hBD k) ⬝ᵥ phi n := by
            rw [finQuantumHamiltonian_mulVec_finPhiHat hBD k, smul_dotProduct, smul_eq_mul]
        _ = finPhiHat B D hBD k ⬝ᵥ (finQuantumHamiltonian B D *ᵥ phi n) := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              (finQuantumHamiltonian_isSymm B D).eq]
        _ = E n * (finPhiHat B D hBD k ⬝ᵥ phi n) := by rw [heig n, dotProduct_smul, smul_eq_mul]
    have hsub : (E n - finEigenvalue B D hBD k) * (finPhiHat B D hBD k ⬝ᵥ phi n) = 0 := by
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hk)
  let f : Fin (N + 1) → Fin (N + 1) := fun n ↦ (hex_idx n).choose
  have hf_eq : ∀ n : Fin (N + 1), E n = finEigenvalue B D hBD (f n) :=
    fun n ↦ (hex_idx n).choose_spec
  have hf_mono : StrictMono f := fun a b hab ↦ by
    by_contra! hle
    exact not_lt_of_ge ((finEigenvalue_strictMono hBD).monotone hle)
      (by rw [← hf_eq a, ← hf_eq b]; exact hE_mono hab)
  have hE_eq : E = finEigenvalue B D hBD := funext fun n ↦ by
    rw [hf_eq n, strictMono_fin_eq_id hf_mono n]
  refine ⟨hsum_pos, hd_pos, horth, hE_eq, fun n x ↦ ?_⟩
  have heig_d : finQuantumHamiltonian B D *ᵥ (d n • phi n) =
      finEigenvalue B D hBD n • (d n • phi n) := by
    rw [Matrix.mulVec_smul, heig n, hE_eq, smul_comm]
  have hhat_ne : finPhiHat B D hBD n ≠ 0 :=
    fun h ↦ (finPhiHat_zero_coord_pos hBD n).ne' (congr_fun h 0)
  have hprop := finQuantumHamiltonian_eigenvector_proportional hBD heig_d
    (finQuantumHamiltonian_mulVec_finPhiHat hBD n) hhat_ne
  let r : ℝ := (d n • phi n) 0 / finPhiHat B D hBD n 0
  have hr_pos : 0 < r := by
    change 0 < (d n * phi n 0) / finPhiHat B D hBD n 0
    rw [hphi0_one n, mul_one]
    exact div_pos (hd_pos n) (finPhiHat_zero_coord_pos hBD n)
  have hr_sq : r ^ 2 = 1 := by
    have hlhs : ∑ y : Fin (N + 1), ((d n • phi n) y) ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      dsimp [d]
      rw [div_pow, one_pow, Real.sq_sqrt (hsum_pos n).le, one_div_mul_cancel (hsum_pos n).ne']
    have hrhs : ∑ y : Fin (N + 1), (r * finPhiHat B D hBD n y) ^ 2 = r ^ 2 := by
      simp_rw [mul_pow, ← Finset.mul_sum, sq]
      simp [finPhiHat_orthonormal hBD n n]
    rw [← hrhs, ← hlhs]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy : d n * phi n y = r * finPhiHat B D hBD n y := congr_fun hprop y
    exact congr_arg (· ^ 2) hy.symm
  have hr_one : r = 1 := (sq_eq_one_iff.mp hr_sq).resolve_right (by linarith)
  have hx : d n * phi n x = r * finPhiHat B D hBD n x := congr_fun hprop x
  rwa [hr_one, one_mul] at hx

end Papers.arxiv_2212_10710
