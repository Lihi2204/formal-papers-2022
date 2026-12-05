module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v1), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.Defs

import Mathlib.Tactic.LinearCombination

/-!
# General Anti-Unitary Operator Theory for Two-Band Bloch Hamiltonians

This module formalizes the general algebraic classification of anti-unitary symmetry operators
`Θ = U ∘ *` on `ℂ²` from Section 3 of Avron and Turner's *Homotopy of periodic two by two
matrices* (`arXiv:2212.07529v1`).

## Main declarations

- `antiunitaryConj`: the conjugation action `A ↦ U * A.map star * star U` of an anti-unitary
  operator `U ∘ *` on a `2 × 2` matrix.
- `antiunitaryConj_basis_change`, `congruence_mem_unitaryGroup`: unitary basis changes induce
  congruence transformations `U ↦ W * U * Wᵀ`.
- `antiunitary_square_scalar_eq_pm_one`, `antiunitary_square_one_iff_transpose`,
  `antiunitary_square_neg_one_iff_transpose`: `U * U^* = ±1` iff `Uᵀ = ±U` for unitary `U`.
- `kennethMatrix`, `exists_kennethMatrix_of_symmetric_unitary`,
  `symmetric_unitary_congruent_one`: Oded Kenneth's parametrization `U(θ, φ, α)` of symmetric
  `2 × 2` unitaries, symmetric square roots, and congruence reduction of `Θ_+` to `*`.
- `antisymmetric_unitary_eq_smul_sigmaY`, `general_thetaMinus_not_gapped`: uniqueness of
  antisymmetric `2 × 2` unitaries up to a phase factor on `σ_y`, and obstruction to gappedness
  for general `Θ_-`-symmetric Bloch loops.
- `thetaPlus_and_cPlus_same_unitary_not_gapped`: incompatibility of `Θ_+` and `C_+` sharing
  the same unitary matrix `U`.

## Source correspondence

- `main.tex`:
  - Section 3.1 (`main.tex:285–334`, `\ref{e:cong}`, `\ref{e:anti}`): `antiunitaryConj`,
    `antiunitaryConj_basis_change`, `antiunitary_square_scalar_eq_pm_one`,
    `antiunitary_square_one_iff_transpose`, `antiunitary_square_neg_one_iff_transpose`.
  - Section 3.1.1 (`\label{s:trp}`, `main.tex:336–361`): `kennethMatrix`,
    `kennethMatrix_half_sq`, `exists_kennethMatrix_of_symmetric_unitary`,
    `symmetric_unitary_congruent_one`, `symmetric_unitary_conj_thetaPlus_iff`.
  - Section 3.1.2 (`\label{s:trn}`, `main.tex:365–386`): `antisymmetric_unitary_eq_smul_sigmaY`,
    `general_thetaMinus_not_gapped`.
  - Section 3.2.2 (`\label{s:cp}`, `main.tex:443` footnote):
    `thetaPlus_and_cPlus_same_unitary_not_gapped`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex

/-! ### Helper identities for entrywise conjugation and transpose -/

private lemma map_star_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (A * B).map star = A.map star * B.map star := by simp

private lemma map_star_map_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (A.map star).map star = A := by ext i j; simp

private lemma star_map_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (star A).map star = Aᵀ := by ext i j; simp

private lemma star_transpose_eq_map_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    star (Aᵀ) = A.map star := by ext i j; simp

private lemma map_star_eq_transpose_star (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.map star = (star A)ᵀ := by ext i j; simp

private lemma isHermitian_conj_star {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (A.map star).IsHermitian := by
  ext i j
  simpa [conjTranspose_apply] using congrArg star (congrFun₂ hA i j)

/-! ### Anti-unitary conjugation and basis-change congruence -/

/-- The conjugation action `A ↦ U * A^* * U†` of an anti-unitary operator `Θ = U ∘ *` on a
`2 × 2` complex matrix. -/
def antiunitaryConj (U A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U * A.map star * star U

theorem antiunitaryConj_def (U A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj U A = U * A.map star * star U := by
  unfold antiunitaryConj; rfl

@[simp]
theorem antiunitaryConj_one (A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj 1 A = A.map star := by
  simp [antiunitaryConj_def]

@[simp]
theorem antiunitaryConj_neg (U A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj U (-A) = -antiunitaryConj U A := by
  rw [antiunitaryConj_def, antiunitaryConj_def]
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Additivity of anti-unitary conjugation. -/
theorem antiunitaryConj_add (U A B : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj U (A + B) = antiunitaryConj U A + antiunitaryConj U B := by
  rw [antiunitaryConj_def, antiunitaryConj_def, antiunitaryConj_def]
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp]
theorem antiunitaryConj_smul_circle (c : Circle) (U A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj ((c : ℂ) • U) A = antiunitaryConj U A := by
  have hc : star (c : ℂ) * (c : ℂ) = 1 := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj c, ← Circle.coe_mul, inv_mul_cancel,
      Circle.coe_one]
  rw [antiunitaryConj_def, antiunitaryConj_def, star_smul, smul_mul_assoc, mul_smul_comm,
    smul_mul_assoc, smul_smul, hc, one_smul]

@[simp]
theorem antiunitaryConj_neg_left (U A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj (-U) A = antiunitaryConj U A := by
  simp [antiunitaryConj_def]

/-- Anti-unitary conjugation preserves Hermiticity of `2 × 2` matrices. -/
theorem isHermitian_antiunitaryConj {U A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    (antiunitaryConj U A).IsHermitian := by
  rw [antiunitaryConj_def]
  change (U * A.map star * star U)ᴴ = U * A.map star * star U
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [show (star U)ᴴ = U from conjTranspose_conjTranspose U, (isHermitian_conj_star hA).eq]
  rfl

/-- Unitary basis changes preserve membership in `U(2)` under congruence `U ↦ W * U * Wᵀ`. -/
theorem congruence_mem_unitaryGroup {W U : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    W * U * Wᵀ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hW1 : W * star W = 1 := Matrix.mem_unitaryGroup_iff.mp hW
  have hW2 : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hU1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).map star = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hWT : Wᵀ * star (Wᵀ) = 1 := by
    rw [star_transpose_eq_map_star, ← star_map_star W, ← map_star_mul, hW2, h1]
  calc
    (W * U * Wᵀ) * star (W * U * Wᵀ)
      = W * U * (Wᵀ * star (Wᵀ)) * star U * star W := by
          simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    _ = W * (U * star U) * star W := by rw [hWT, mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hU1, mul_one, hW1]

/-- Under a change of basis `W`, anti-unitary conjugation transforms `U` by congruence `W * U * Wᵀ`.
Holds for arbitrary `W : Matrix (Fin 2) (Fin 2) ℂ`, and in particular for unitary `W`. -/
theorem antiunitaryConj_basis_change (W U A : Matrix (Fin 2) (Fin 2) ℂ) :
    W * antiunitaryConj U (star W * A * W) * star W = antiunitaryConj (W * U * Wᵀ) A := by
  have hstar : star (W * U * Wᵀ) = W.map star * star U * star W := by
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul, Matrix.mul_assoc]
    rw [show (Wᵀ)ᴴ = W.map star from by ext i j; simp [conjTranspose_apply]]
  rw [antiunitaryConj_def, antiunitaryConj_def, map_star_mul, map_star_mul, star_map_star, hstar]
  simp only [Matrix.mul_assoc]

/-- Basis-change formula for anti-unitary conjugation using `W⁻¹` for unitary `W`. -/
theorem antiunitaryConj_basis_change_inv {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (U A : Matrix (Fin 2) (Fin 2) ℂ) :
    W * antiunitaryConj U (W⁻¹ * A * W) * W⁻¹ = antiunitaryConj (W * U * Wᵀ) A := by
  rw [Matrix.inv_eq_right_inv (Matrix.mem_unitaryGroup_iff.mp hW)]
  exact antiunitaryConj_basis_change W U A

/-- Equivalence of anti-unitary invariance under unitary basis change `A ↦ W * A * star W`. -/
theorem antiunitaryConj_basis_change_iff {W : Matrix (Fin 2) (Fin 2) ℂ}
    (hW : W ∈ Matrix.unitaryGroup (Fin 2) ℂ) (U A B : Matrix (Fin 2) (Fin 2) ℂ) :
    W * A * star W = antiunitaryConj (W * U * Wᵀ) (W * B * star W) ↔
      A = antiunitaryConj U B := by
  have hL : star W * W = 1 := Matrix.mem_unitaryGroup_iff'.mp hW
  have hB : star W * (W * B * star W) * W = B := by
    calc
      star W * (W * B * star W) * W = (star W * W) * B * (star W * W) := by
        simp only [Matrix.mul_assoc]
      _ = B := by rw [hL, one_mul, mul_one]
  have hconj : W * antiunitaryConj U B * star W =
      antiunitaryConj (W * U * Wᵀ) (W * B * star W) := by
    simpa [hB] using antiunitaryConj_basis_change W U (W * B * star W)
  rw [← hconj]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  calc
    A = (star W * W) * A * (star W * W) := by rw [hL, one_mul, mul_one]
    _ = star W * (W * antiunitaryConj U B * star W) * W := by
          rw [← h]; simp only [Matrix.mul_assoc]
    _ = (star W * W) * antiunitaryConj U B * (star W * W) := by simp only [Matrix.mul_assoc]
    _ = antiunitaryConj U B := by rw [hL, one_mul, mul_one]

/-! ### Squaring an anti-unitary operator -/

/-- Squaring `antiunitaryConj U` conjugates by `U * U.map star`. -/
theorem antiunitaryConj_antiunitaryConj (U A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj U (antiunitaryConj U A) =
      (U * U.map star) * A * star (U * U.map star) := by
  rw [antiunitaryConj_def, antiunitaryConj_def, map_star_mul, map_star_mul,
    map_star_map_star, star_map_star]
  have hstar : star (U * U.map star) = Uᵀ * star U := by
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_mul]
    rw [show (U.map star)ᴴ = Uᵀ from by ext i j; simp [conjTranspose_apply]]
  rw [hstar]
  simp only [Matrix.mul_assoc]

/-- If the square `U * U^*` of an anti-unitary operator `U ∘ *` is a scalar `c • 1`, then
`c = ±1`. -/
theorem antiunitary_square_scalar_eq_pm_one {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) {c : ℂ} (hc : U * U.map star = c • 1) :
    c = 1 ∨ c = -1 := by
  have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmap : U.map star = c • star U := by
    calc
      U.map star = (star U * U) * U.map star := by rw [hL, one_mul]
      _ = star U * (c • 1) := by rw [Matrix.mul_assoc, hc]
      _ = c • star U := by rw [mul_smul_comm, mul_one]
  have hUeq : U = star c • Uᵀ := by
    have h1 := congrArg (Matrix.map · star) hmap
    rw [map_star_map_star] at h1
    ext i j; simpa [Complex.star_def] using congrFun₂ h1 i j
  have hTeq : Uᵀ = star c • U := by
    simpa [Matrix.transpose_smul] using congrArg Matrix.transpose hUeq
  have hsq : (star c ^ 2 - 1) • U = 0 := by
    have hUU : U = (star c * star c) • U := by conv_lhs => rw [hUeq, hTeq, smul_smul]
    rw [sq, sub_smul, one_smul, ← hUU, sub_self]
  have hUne : U ≠ 0 := fun h0 ↦ one_ne_zero (by
    have h1 := congrArg (fun M ↦ star U * M) h0
    rwa [hL, mul_zero] at h1)
  have hcoeff : star c ^ 2 - 1 = 0 := by
    by_contra hne
    apply hUne
    have hinv := congrArg ((star c ^ 2 - 1)⁻¹ • ·) hsq
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at hinv
  have hfac : (star c - 1) * (star c + 1) = 0 := by linear_combination hcoeff
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; simpa using congrArg star (show star c = 1 by linear_combination h1)
  · right; simpa using congrArg star (show star c = -1 by linear_combination h2)

/-- A unitary `2 × 2` matrix satisfies `U * U^* = 1` if and only if `Uᵀ = U`. -/
theorem antiunitary_square_one_iff_transpose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : U * U.map star = 1 ↔ Uᵀ = U := by
  have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hR : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨fun h ↦ ?_, fun hT ↦ ?_⟩
  · have hmap : U.map star = star U := by
      calc
        U.map star = (star U * U) * U.map star := by rw [hL, one_mul]
        _ = star U := by rw [Matrix.mul_assoc, h, mul_one]
    ext i j; simpa using congrArg star (congrFun₂ hmap j i)
  · have hmap : U.map star = star U := by
      rw [map_star_eq_transpose_star]
      ext i j; exact congrArg star (congrFun₂ hT j i)
    rw [hmap, hR]

/-- A unitary `2 × 2` matrix satisfies `U * U^* = -1` if and only if `Uᵀ = -U`. -/
theorem antiunitary_square_neg_one_iff_transpose {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) : U * U.map star = -1 ↔ Uᵀ = -U := by
  have hL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hR : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  refine ⟨fun h ↦ ?_, fun hT ↦ ?_⟩
  · have hmap : U.map star = -star U := by
      calc
        U.map star = (star U * U) * U.map star := by rw [hL, one_mul]
        _ = -star U := by rw [Matrix.mul_assoc, h, mul_neg, mul_one]
    ext i j; simpa using congrArg star (congrFun₂ hmap j i)
  · have hmap : U.map star = -star U := by
      rw [map_star_eq_transpose_star]
      ext i j; simpa using congrArg star (congrFun₂ hT j i)
    rw [hmap, mul_neg, hR]

/-- When `U ∈ U(2)` is symmetric or antisymmetric, `antiunitaryConj U` is involutive. -/
theorem antiunitaryConj_involutive_of_transpose_eq {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = U ∨ Uᵀ = -U)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    antiunitaryConj U (antiunitaryConj U A) = A := by
  rw [antiunitaryConj_antiunitaryConj]
  rcases hT with h | h
  · rw [(antiunitary_square_one_iff_transpose hU).mpr h]; simp
  · rw [(antiunitary_square_neg_one_iff_transpose hU).mpr h]; simp

/-! ### Symmetric unitaries, Kenneth parametrization, and reduction of `Θ_+` -/

/-- Oded Kenneth's parametrization `e^{iα} (cos θ · 1 + i sin θ (cos φ · σ_x + sin φ · σ_z))`
of symmetric `2 × 2` unitary matrices. -/
noncomputable def kennethMatrix (θ φ α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp ((α : ℂ) * I) •
    ((Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (I * (Real.sin θ : ℂ)) •
        ((Real.cos φ : ℂ) • sigmaX + (Real.sin φ : ℂ) • sigmaZ))

theorem kennethMatrix_def (θ φ α : ℝ) :
    kennethMatrix θ φ α =
      Complex.exp ((α : ℂ) * I) •
        ((Real.cos θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (I * (Real.sin θ : ℂ)) •
            ((Real.cos φ : ℂ) • sigmaX + (Real.sin φ : ℂ) • sigmaZ)) := by
  unfold kennethMatrix; rfl

theorem kennethMatrix_apply (θ φ α : ℝ) :
    kennethMatrix θ φ α =
      Complex.exp ((α : ℂ) * I) •
        !![(Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ),
           I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ);
           I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ),
           (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)] := by
  rw [kennethMatrix_def]
  congr 1
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigmaX_apply, sigmaZ_apply]; ring

@[simp]
theorem kennethMatrix_zero (φ : ℝ) : kennethMatrix 0 φ 0 = 1 := by
  simp [kennethMatrix_def]

@[simp]
theorem transpose_kennethMatrix (θ φ α : ℝ) :
    (kennethMatrix θ φ α)ᵀ = kennethMatrix θ φ α := by
  rw [kennethMatrix_def, Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, transpose_sigmaX, transpose_sigmaZ]

@[simp]
theorem star_kennethMatrix (θ φ α : ℝ) :
    star (kennethMatrix θ φ α) = kennethMatrix (-θ) φ (-α) := by
  have hexp : star (Complex.exp ((α : ℂ) * I)) = Complex.exp (((-α : ℝ) : ℂ) * I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  rw [kennethMatrix_def, kennethMatrix_def, star_smul, hexp]
  congr 1
  rw [star_add, star_smul, star_smul, star_add, star_smul, star_smul, star_one,
    star_sigmaX, star_sigmaZ, star_mul, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, mul_neg, mul_comm (Real.sin θ : ℂ) I,
    ← mul_neg]

/-- Scalar multiplication by `e^{iβ}` shifts the phase parameter `α` of `kennethMatrix`. -/
theorem smul_exp_kennethMatrix (θ φ α β : ℝ) :
    Complex.exp ((β : ℂ) * I) • kennethMatrix θ φ α = kennethMatrix θ φ (β + α) := by
  rw [kennethMatrix_def, kennethMatrix_def, smul_smul, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- Multiplication law for `kennethMatrix` sharing the angle `φ`. -/
theorem kennethMatrix_mul_same_phi (θ₁ θ₂ φ α₁ α₂ : ℝ) :
    kennethMatrix θ₁ φ α₁ * kennethMatrix θ₂ φ α₂ =
      kennethMatrix (θ₁ + θ₂) φ (α₁ + α₂) := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    (Real.cos φ : ℂ) • sigmaX + (Real.sin φ : ℂ) • sigmaZ
  have hM2 : M * M = 1 := by
    have hsc : Complex.sin (φ : ℂ) ^ 2 + Complex.cos (φ : ℂ) ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq (φ : ℂ)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, sigmaX_apply, sigmaZ_apply]
    · linear_combination hsc
    · ring
    · ring
    · linear_combination hsc
  have hcos : (Real.cos (θ₁ + θ₂) : ℂ) =
      (Real.cos θ₁ : ℂ) * (Real.cos θ₂ : ℂ) - (Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ) := by
    exact_mod_cast Real.cos_add θ₁ θ₂
  have hsin : (Real.sin (θ₁ + θ₂) : ℂ) =
      (Real.sin θ₁ : ℂ) * (Real.cos θ₂ : ℂ) + (Real.cos θ₁ : ℂ) * (Real.sin θ₂ : ℂ) := by
    exact_mod_cast Real.sin_add θ₁ θ₂
  rw [kennethMatrix_def, kennethMatrix_def, kennethMatrix_def, smul_mul_smul_comm,
    ← Complex.exp_add, show (α₁ : ℂ) * I + (α₂ : ℂ) * I = ((α₁ + α₂ : ℝ) : ℂ) * I by
      push_cast; ring]
  congr 1
  change ((Real.cos θ₁ : ℂ) • 1 + (I * (Real.sin θ₁ : ℂ)) • M) *
      ((Real.cos θ₂ : ℂ) • 1 + (I * (Real.sin θ₂ : ℂ)) • M) =
    (Real.cos (θ₁ + θ₂) : ℂ) • 1 + (I * (Real.sin (θ₁ + θ₂) : ℂ)) • M
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_smul_comm, smul_mul_smul_comm,
    smul_mul_smul_comm, smul_mul_smul_comm, one_mul, one_mul, mul_one, hM2, hcos, hsin]
  have hI2 : (I * (Real.sin θ₁ : ℂ)) * (I * (Real.sin θ₂ : ℂ)) =
      -((Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ)) := by
    linear_combination (Real.sin θ₁ : ℂ) * (Real.sin θ₂ : ℂ) * Complex.I_sq
  rw [hI2]
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

@[simp]
theorem kennethMatrix_mem_unitaryGroup (θ φ α : ℝ) :
    kennethMatrix θ φ α ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_kennethMatrix, kennethMatrix_mul_same_phi,
    add_neg_cancel, add_neg_cancel, kennethMatrix_zero]

/-- `kennethMatrix (θ / 2) φ (α / 2)` is a symmetric square root `V * Vᵀ = kennethMatrix θ φ α`. -/
theorem kennethMatrix_half_sq (θ φ α : ℝ) :
    kennethMatrix (θ / 2) φ (α / 2) * (kennethMatrix (θ / 2) φ (α / 2))ᵀ =
      kennethMatrix θ φ α := by
  rw [transpose_kennethMatrix, kennethMatrix_mul_same_phi, add_halves, add_halves]

private lemma exists_sphere_angles {c a b : ℝ} (hcab : c ^ 2 + a ^ 2 + b ^ 2 = 1) :
    ∃ θ φ : ℝ, Real.cos θ = c ∧ Real.sin θ * Real.cos φ = b ∧ Real.sin θ * Real.sin φ = a := by
  refine ⟨Real.arccos c, ?_⟩
  have hcosθ : Real.cos (Real.arccos c) = c := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsinθ : Real.sin (Real.arccos c) = √(1 - c ^ 2) := Real.sin_arccos c
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · refine ⟨0, hcosθ, ?_, ?_⟩
    · have hb : b = 0 := by nlinarith
      simp [hsinθ, show 1 - c ^ 2 = 0 by linarith, hb]
    · have ha : a = 0 := by nlinarith
      simp [hsinθ, show 1 - c ^ 2 = 0 by linarith, ha]
  · have hab_pos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
    have h1c_pos : 0 < 1 - c ^ 2 := by linarith
    set s : ℝ := √(1 - c ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h1c_pos
    have hs_sq : s ^ 2 = a ^ 2 + b ^ 2 := by rw [Real.sq_sqrt h1c_pos.le]; linarith
    set w : ℂ := ((b / s : ℝ) : ℂ) + ((a / s : ℝ) : ℂ) * I
    have hw_norm : ‖w‖ = 1 := by
      have hw_ns : Complex.normSq w = 1 := by
        rw [Complex.normSq_apply, show w.re = b / s by simp [w], show w.im = a / s by simp [w]]
        calc
          b / s * (b / s) + a / s * (a / s) = (a ^ 2 + b ^ 2) / s ^ 2 := by ring
          _ = 1 := by rw [hs_sq, div_self hab_pos.ne']
      have hsq : ‖w‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hw_ns]
      nlinarith [norm_nonneg w]
    obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff w).mp hw_norm
    refine ⟨φ, hcosθ, ?_, ?_⟩
    · have hre : Real.cos φ = b / s := by
        simpa [w, Complex.exp_ofReal_mul_I_re] using congrArg Complex.re hφ
      rw [hsinθ, hre]; exact mul_div_cancel₀ b hs_pos.ne'
    · have him : Real.sin φ = a / s := by
        simpa [w, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hφ
      rw [hsinθ, him]; exact mul_div_cancel₀ a hs_pos.ne'

/-- Every symmetric `2 × 2` unitary matrix is of the form `kennethMatrix θ φ α`. -/
theorem exists_kennethMatrix_of_symmetric_unitary {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = U) :
    ∃ θ φ α : ℝ, U = kennethMatrix θ φ α := by
  have hUR : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUL : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  set d : ℂ := U.det
  have hd_mul : d * star d = 1 := by
    have hdet := congrArg Matrix.det hUR
    rwa [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose] at hdet
  have hd_norm : ‖d‖ = 1 := by
    have hns : (Complex.normSq d : ℂ) = 1 := by
      rw [← Complex.mul_conj]; simpa [Complex.star_def] using hd_mul
    have hsq : ‖d‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast hns
    nlinarith [norm_nonneg d]
  obtain ⟨β, hβ⟩ := (Complex.norm_eq_one_iff d).mp hd_norm
  set α : ℝ := β / 2
  set e : ℂ := Complex.exp (-((α : ℂ) * I))
  set V : Matrix (Fin 2) (Fin 2) ℂ := e • U
  have he_star : star e = Complex.exp ((α : ℂ) * I) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have he_inv : e * Complex.exp ((α : ℂ) * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hUV : U = Complex.exp ((α : ℂ) * I) • V := by
    rw [smul_smul, mul_comm (Complex.exp _), he_inv, one_smul]
  have hVT : Vᵀ = V := by rw [Matrix.transpose_smul, hT]
  have hVL : star V * V = 1 := by
    rw [star_smul, he_star, smul_mul_smul_comm, mul_comm (Complex.exp _), he_inv, one_smul, hUL]
  have hVdet : V.det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin]
    have he2 : e ^ 2 = d⁻¹ := by
      rw [sq, ← Complex.exp_add, ← hβ,
        show -((α : ℂ) * I) + -((α : ℂ) * I) = -(↑β * I) by simp only [α]; push_cast; ring,
        Complex.exp_neg]
    rw [he2]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [hd_norm]; exact one_ne_zero))
  have hadj : star V = V.adjugate := by
    have hmul := Matrix.mul_adjugate V
    rw [hVdet, one_smul] at hmul
    have h1 := congrArg (fun M ↦ star V * M) hmul
    rw [← Matrix.mul_assoc, hVL, one_mul, mul_one] at h1
    exact h1.symm
  have hV11 : V 1 1 = star (V 0 0) := by
    simpa [Matrix.adjugate_fin_two] using (congrFun₂ hadj 0 0).symm
  have h10 : V 1 0 = V 0 1 := congrFun₂ hVT 0 1
  have hV01_star : star (V 0 1) = -V 0 1 := by
    simpa [Matrix.adjugate_fin_two, h10] using congrFun₂ hadj 0 1
  have hV01_re : (V 0 1).re = 0 := by
    have := congrArg Complex.re hV01_star; simp at this; linarith
  set c : ℝ := (V 0 0).re
  set a : ℝ := (V 0 0).im
  set b : ℝ := (V 0 1).im
  have hV00_eq : V 0 0 = (c : ℂ) + (a : ℂ) * I := by simp [c, a]
  have hV11_eq : V 1 1 = (c : ℂ) - (a : ℂ) * I := by
    rw [hV11, hV00_eq]; simp [Complex.conj_I, sub_eq_add_neg]
  have hV01_eq : V 0 1 = (b : ℂ) * I := by apply Complex.ext <;> simp [hV01_re, b]
  have hV10_eq : V 1 0 = (b : ℂ) * I := by rw [h10, hV01_eq]
  have hcab : c ^ 2 + a ^ 2 + b ^ 2 = 1 := by
    have hdet2 := hVdet
    rw [Matrix.det_fin_two, hV00_eq, hV11_eq, hV01_eq, hV10_eq] at hdet2
    have hre := congrArg Complex.re hdet2
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
      Complex.add_im, zero_add, sub_self, Complex.sub_im, zero_sub, mul_neg,
      sub_neg_eq_add, Complex.one_re] at hre
    nlinarith
  obtain ⟨θ, φ, hcosθ, hφ_cos, hφ_sin⟩ := exists_sphere_angles hcab
  refine ⟨θ, φ, α, ?_⟩
  have hk0 : kennethMatrix θ φ 0 =
      !![(Real.cos θ : ℂ) + I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ),
         I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ);
         I * (Real.sin θ : ℂ) * (Real.cos φ : ℂ),
         (Real.cos θ : ℂ) - I * (Real.sin θ : ℂ) * (Real.sin φ : ℂ)] := by
    rw [kennethMatrix_apply]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
  have h00 : V 0 0 = kennethMatrix θ φ 0 0 0 := by
    rw [hk0, hV00_eq]; simp only [Matrix.of_apply, Matrix.cons_val_zero, hcosθ]
    rw [mul_assoc, ← Complex.ofReal_mul, hφ_sin, mul_comm I]
  have h01 : V 0 1 = kennethMatrix θ φ 0 0 1 := by
    rw [hk0, hV01_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_assoc, ← Complex.ofReal_mul, hφ_cos, mul_comm I]
  have h10 : V 1 0 = kennethMatrix θ φ 0 1 0 := by
    rw [hk0, hV10_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [mul_assoc, ← Complex.ofReal_mul, hφ_cos, mul_comm I]
  have h11 : V 1 1 = kennethMatrix θ φ 0 1 1 := by
    rw [hk0, hV11_eq]
    simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one, hcosθ]
    rw [mul_assoc, ← Complex.ofReal_mul, hφ_sin, mul_comm I]
  have hV_eq : V = kennethMatrix θ φ 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> [exact h00; exact h01; exact h10; exact h11]
  rw [hUV, hV_eq, smul_exp_kennethMatrix, add_zero]

/-- Any symmetric `2 × 2` unitary matrix is congruent to the identity via a symmetric unitary
square root: `U = V * Vᵀ`. -/
theorem symmetric_unitary_congruent_one {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = U) :
    ∃ V ∈ Matrix.unitaryGroup (Fin 2) ℂ, Vᵀ = V ∧ U = V * Vᵀ := by
  obtain ⟨θ, φ, α, rfl⟩ := exists_kennethMatrix_of_symmetric_unitary hU hT
  refine ⟨kennethMatrix (θ / 2) φ (α / 2), kennethMatrix_mem_unitaryGroup _ _ _,
    transpose_kennethMatrix _ _ _, (kennethMatrix_half_sq θ φ α).symm⟩

/-- Every symmetric `Θ_+` anti-unitary operator `U ∘ *` is unitarily equivalent to complex
conjugation `*`, turning `H(k) = U H^*(-k) U†` into `SatisfiesSymmetry .thetaPlus`. -/
theorem symmetric_unitary_conj_thetaPlus_iff {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = U) :
    ∃ W ∈ Matrix.unitaryGroup (Fin 2) ℂ, W * U * Wᵀ = 1 ∧
      ∀ H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ),
        (∀ z, H z = antiunitaryConj U (H z⁻¹)) ↔
          SatisfiesSymmetry .thetaPlus
            ⟨fun z ↦ W * H z * star W,
              (continuous_const.mul H.continuous).mul continuous_const⟩ := by
  obtain ⟨V, hV, _, hUV⟩ := symmetric_unitary_congruent_one hU hT
  have hVL : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hW : star V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]; exact hVL
  have hcong : star V * U * (star V)ᵀ = 1 := by
    have htr : Vᵀ * (star V)ᵀ = 1 := by rw [← Matrix.transpose_mul, hVL, Matrix.transpose_one]
    calc
      star V * U * (star V)ᵀ = (star V * V) * (Vᵀ * (star V)ᵀ) := by
        rw [hUV]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hVL, htr, mul_one]
  refine ⟨star V, hW, hcong, fun H ↦ ?_⟩
  rw [satisfiesSymmetry_thetaPlus]
  refine forall_congr' fun z ↦ ?_
  change H z = antiunitaryConj U (H z⁻¹) ↔
    star V * H z * star (star V) = (star V * H z⁻¹ * star (star V)).map star
  rw [← antiunitaryConj_one (star V * H z⁻¹ * star (star V)), ← hcong]
  simpa [star_star] using
    (antiunitaryConj_basis_change_iff (W := star V) hW U (H z) (H z⁻¹)).symm

/-! ### Antisymmetric unitaries, `Θ_-`, and incompatible `Θ_+` / `C_+` -/

/-- Every antisymmetric `2 × 2` unitary matrix is a unit-modulus scalar multiple of `σ_y`. -/
theorem antisymmetric_unitary_eq_smul_sigmaY {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = -U) :
    ∃ c : Circle, U = (c : ℂ) • sigmaY := by
  have h00 : U 0 0 = 0 := by
    have := congrFun₂ hT 0 0
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linear_combination this / 2
  have h11 : U 1 1 = 0 := by
    have := congrFun₂ hT 1 1
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at this; linear_combination this / 2
  have h01 : U 0 1 = -U 1 0 := by
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun₂ hT 1 0
  set z : ℂ := -I * U 1 0
  have hz_eq : U = z • sigmaY := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [z, sigmaY_apply, h00, h11, h01]
    · linear_combination -U 1 0 * Complex.I_sq
    · linear_combination U 1 0 * Complex.I_sq
  have hz_norm : ‖z‖ = 1 := by
    have hUR : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    rw [hz_eq, star_smul, smul_mul_smul_comm, star_sigmaY, sigmaY_mul_sigmaY] at hUR
    have h00_mul := congrFun₂ hUR 0 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00_mul
    have hns : (Complex.normSq z : ℂ) = 1 := by
      rw [← Complex.mul_conj]; simpa [Complex.star_def] using h00_mul
    have hsq : ‖z‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq]; exact_mod_cast hns
    nlinarith [norm_nonneg z]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff z).mp hz_norm
  exact ⟨Circle.exp θ, by rw [Circle.coe_exp, hθ, hz_eq]⟩

/-- Conjugation by `σ_y ∘ *` negates the Bloch vector of a Hermitian `2 × 2` matrix. -/
theorem blochVec_antiunitaryConj_sigmaY {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) :
    blochVec (antiunitaryConj sigmaY A) = -blochVec A := by
  have hdec : A.map star =
      TauCeti.pauli ![blochVec A 0, -blochVec A 1, blochVec A 2] + (traceHalf A : ℂ) • 1 := by
    conv_lhs => rw [← pauliDecomp_eq hA]
    ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply]
  rw [antiunitaryConj_def, star_sigmaY, hdec, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, sigmaY_mul_sigmaY,
    sigmaY_mul_pauli_mul_sigmaY, Complex.coe_smul (traceHalf A) 1, blochVec_pauli_add_smul]
  ext i; fin_cases i <;> simp

/-- Under any fermionic time-reversal symmetry `H z = antiunitaryConj U (H z⁻¹)` with `U ∈ U(2)`
and `Uᵀ = -U`, no continuous Bloch loop can be gapped (`blochVec (H 1) = 0`). -/
theorem general_thetaMinus_not_gapped {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hT : Uᵀ = -U)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hH : ∀ z, H z = antiunitaryConj U (H z⁻¹)) : ¬ IsGappedBlochLoop H := by
  intro hg
  have hg1 : IsGappedHermitian (H 1) := (isGappedBlochLoop_def H).mp hg 1
  obtain ⟨c, hc⟩ := antisymmetric_unitary_eq_smul_sigmaY hU hT
  have h1 : H 1 = antiunitaryConj sigmaY (H 1) := by
    have hz := hH 1; rwa [inv_one, hc, antiunitaryConj_smul_circle] at hz
  have hbv : blochVec (H 1) = -blochVec (H 1) := by
    conv_lhs => rw [h1]; exact blochVec_antiunitaryConj_sigmaY hg1.isHermitian
  have hz : blochVec (H 1) = 0 := by
    ext i; have hi := congrFun hbv i
    simp only [Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith
  exact hg1.blochVec_ne_zero hz

/-- If a Bloch loop `H` satisfies both time-reversal (`H z = antiunitaryConj U (H z⁻¹)`) and
particle-hole (`H z = -antiunitaryConj U (H z⁻¹)`) symmetry with the same matrix `U`, then
`H = 0` and `H` is not gapped. Holds for any `U : Matrix (Fin 2) (Fin 2) ℂ`, and in particular
for any unitary `U ∈ Matrix.unitaryGroup (Fin 2) ℂ`. -/
theorem thetaPlus_and_cPlus_same_unitary_not_gapped (U : Matrix (Fin 2) (Fin 2) ℂ)
    (H : C(Circle, Matrix (Fin 2) (Fin 2) ℂ))
    (hH : (∀ z, H z = antiunitaryConj U (H z⁻¹)) ∧
      (∀ z, H z = -antiunitaryConj U (H z⁻¹))) :
    H = 0 ∧ ¬ IsGappedBlochLoop H := by
  have hzero : H = 0 := by
    ext z i j
    have h1 := hH.1 z
    have h2 := hH.2 z
    have hneg : H z = -H z := by rw [← h1] at h2; exact h2
    have hij := congrFun₂ hneg i j
    simp only [Matrix.neg_apply, Matrix.zero_apply, ContinuousMap.zero_apply] at hij ⊢
    linear_combination hij / 2
  refine ⟨hzero, fun hg ↦ ?_⟩
  have hne := ((isGappedBlochLoop_def H).mp hg 1).blochVec_ne_zero
  rw [hzero] at hne
  apply hne
  ext i; fin_cases i <;> simp [blochVec_apply]

end Papers.arxiv_2212_07529
