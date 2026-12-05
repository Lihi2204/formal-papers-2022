module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.MatrixCalculus
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Off-Diagonal Submodules and Adjoint Equivalence for Schrieffer–Wolff Theory

Formalization under standard Lean axioms of the real submodules of skew-Hermitian and Hermitian
off-diagonal matrices, the Hermitian off-diagonal projection `symOffDiagCLM`, and the linear
equivalence `adDiagEquiv` inverting $[D_0, \cdot]$ on off-diagonal matrices, from Section 3 of
S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with Coulomb
interaction* (`arXiv:2206.07374`).
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2206_07374

/-- Real submodule of skew-Hermitian complex matrices with zero diagonal. -/
@[expose] def skewOffDiagSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := { X : Matrix ι ι ℂ | Xᴴ = -X ∧ ∀ i, X i i = 0 }
  zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
    fun i ↦ by simp [hX.2 i, hY.2 i]⟩
  smul_mem' r X hX := by
    refine ⟨?_, fun i ↦ by simp [hX.2 i]⟩
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
      Matrix.neg_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hX.1
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
    rw [← Complex.star_def, hij]
    ring

/-- Real submodule of Hermitian complex matrices with zero diagonal. -/
@[expose] def hermOffDiagSubmodule (ι : Type*) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := { Y : Matrix ι ι ℂ | Yᴴ = Y ∧ ∀ i, Y i i = 0 }
  zero_mem' := ⟨by simp, fun _ ↦ rfl⟩
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1],
    fun i ↦ by simp [hX.2 i, hY.2 i]⟩
  smul_mem' r X hX := by
    refine ⟨?_, fun i ↦ by simp [hX.2 i]⟩
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hX.1
    rw [Matrix.conjTranspose_apply] at hij
    rw [← Complex.star_def, hij]

/-- Symmetrized off-diagonal Hermitian projection of a complex matrix. -/
@[expose] def symOffDiag {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℂ) :
    hermOffDiagSubmodule ι :=
  ⟨(1 / 2 : ℝ) • (M + Mᴴ - Matrix.diagonal (Matrix.diag (M + Mᴴ))), by
    refine ⟨?_, fun i ↦ by simp [Matrix.diag_apply]⟩
    have hdiag : (Matrix.diagonal (Matrix.diag (M + Mᴴ))).IsHermitian := by
      refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i ↦ ?_)
      change star (M i i + star (M i i)) = M i i + star (M i i)
      simp [add_comm]
    have hadd : (M + Mᴴ).IsHermitian := Matrix.isHermitian_add_transpose_self M
    have hsub : (M + Mᴴ - Matrix.diagonal (Matrix.diag (M + Mᴴ))).IsHermitian := hadd.sub hdiag
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul,
      star_mul', Complex.star_def, Complex.conj_ofReal]
    have hij := congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hsub.eq
    rw [Matrix.conjTranspose_apply] at hij
    rw [← Complex.star_def, hij]⟩

lemma symOffDiag_eq_of_isHermitian {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) :
    (symOffDiag M : Matrix ι ι ℂ) = M - Matrix.diagonal (Matrix.diag M) := by
  ext i j
  simp only [symOffDiag, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
    Matrix.diagonal_apply, Matrix.diag_apply, Complex.real_smul]
  have hji : Mᴴ i j = M i j := congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hM.eq
  have hii : Mᴴ i i = M i i := congrArg (fun A : Matrix ι ι ℂ ↦ A i i) hM.eq
  rw [hji, hii]
  split_ifs <;> push_cast <;> ring

lemma symOffDiag_eq_zero_iff_of_isHermitian {ι : Type*} [DecidableEq ι] {M : Matrix ι ι ℂ}
    (hM : M.IsHermitian) :
    symOffDiag M = 0 ↔ M = Matrix.diagonal (Matrix.diag M) := by
  rw [← Subtype.coe_inj, ZeroMemClass.coe_zero, symOffDiag_eq_of_isHermitian hM, sub_eq_zero]

/-- `ℝ`-linear map underlying `symOffDiag`. -/
@[expose] def symOffDiagLinear {ι : Type*} [DecidableEq ι] :
    Matrix ι ι ℂ →ₗ[ℝ] hermOffDiagSubmodule ι where
  toFun := symOffDiag
  map_add' A B := by
    apply Subtype.ext
    ext i j
    change (symOffDiag (A + B) : Matrix ι ι ℂ) i j =
      ((symOffDiag A : Matrix ι ι ℂ) + (symOffDiag B : Matrix ι ι ℂ)) i j
    simp only [symOffDiag, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diag_apply,
      Complex.real_smul, star_add]
    split_ifs <;> ring
  map_smul' r A := by
    apply Subtype.ext
    ext i j
    change (symOffDiag (r • A) : Matrix ι ι ℂ) i j =
      (r • (symOffDiag A : Matrix ι ι ℂ)) i j
    simp only [symOffDiag, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Matrix.diag_apply,
      Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
    split_ifs <;> push_cast <;> ring

/-- Continuous `ℝ`-linear off-diagonal Hermitian projection. -/
@[expose] def symOffDiagCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix ι ι ℂ →L[ℝ] hermOffDiagSubmodule ι :=
  symOffDiagLinear.toContinuousLinearMap

lemma commutator_diag_mem_herm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (H : skewOffDiagSubmodule ι) :
    Matrix.diagonal (fun i ↦ (d i : ℂ)) * H.1 - H.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) ∈
      hermOffDiagSubmodule ι := by
  refine ⟨?_, fun i ↦ by simp [H.2.2 i]⟩
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.mul_diagonal, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
  have hij := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) H.2.1
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at hij
  rw [← Complex.star_def, hij]
  ring

/-- `ℝ`-linear equivalence $\mathrm{ad}_{D_0}$ between skew-Hermitian and Hermitian
off-diagonal matrices when $d$ has distinct entries. -/
@[expose] def adDiagEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j) :
    skewOffDiagSubmodule ι ≃ₗ[ℝ] hermOffDiagSubmodule ι where
  toFun H :=
    ⟨Matrix.diagonal (fun i ↦ (d i : ℂ)) * H.1 - H.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)),
      commutator_diag_mem_herm d H⟩
  invFun Y :=
    ⟨Matrix.of fun i j ↦ if i = j then 0 else Y.1 i j / ((d i - d j : ℝ) : ℂ), by
      refine ⟨?_, fun i ↦ by simp⟩
      ext i j
      rw [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte, Complex.star_def, map_div₀]
        have hY : starRingEnd ℂ (Y.1 j i) = Y.1 i j := by
          have h := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) Y.2.1
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using h
        have hden : starRingEnd ℂ ((d j - d i : ℝ) : ℂ) = -((d i - d j : ℝ) : ℂ) := by
          rw [Complex.conj_ofReal]; push_cast; ring
        rw [hY, hden, div_neg]⟩
  map_add' H₁ H₂ := by
    apply Subtype.ext
    change Matrix.diagonal (fun i ↦ (d i : ℂ)) * (H₁.1 + H₂.1) -
        (H₁.1 + H₂.1) * Matrix.diagonal (fun i ↦ (d i : ℂ)) =
      (Matrix.diagonal (fun i ↦ (d i : ℂ)) * H₁.1 - H₁.1 * Matrix.diagonal (fun i ↦ (d i : ℂ))) +
      (Matrix.diagonal (fun i ↦ (d i : ℂ)) * H₂.1 - H₂.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)))
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r H := by
    apply Subtype.ext
    change Matrix.diagonal (fun i ↦ (d i : ℂ)) * (r • H.1) -
        (r • H.1) * Matrix.diagonal (fun i ↦ (d i : ℂ)) =
      r • (Matrix.diagonal (fun i ↦ (d i : ℂ)) * H.1 - H.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)))
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  left_inv H := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp [H.2.2 i]
    · have hne : ((d i - d j : ℝ) : ℂ) ≠ 0 := by
        intro h
        apply hsim i j hij
        have h' : d i - d j = 0 := by exact_mod_cast h
        exact sub_eq_zero.mp h'
      simp only [hij, ↓reduceIte]
      have hsub : (d i : ℂ) * H.1 i j - H.1 i j * (d j : ℂ) =
          H.1 i j * ((d i - d j : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, mul_div_cancel_right₀ _ hne]
  right_inv Y := by
    apply Subtype.ext
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp [Y.2.2 i]
    · have hne : ((d i - d j : ℝ) : ℂ) ≠ 0 := by
        intro h
        apply hsim i j hij
        have h' : d i - d j = 0 := by exact_mod_cast h
        exact sub_eq_zero.mp h'
      simp only [hij, ↓reduceIte]
      have hsub : (d i : ℂ) * (Y.1 i j / ((d i - d j : ℝ) : ℂ)) -
          (Y.1 i j / ((d i - d j : ℝ) : ℂ)) * (d j : ℂ) =
          (Y.1 i j / ((d i - d j : ℝ) : ℂ)) * ((d i - d j : ℝ) : ℂ) := by push_cast; ring
      rw [hsub, div_mul_cancel₀ _ hne]

lemma adDiagEquiv_apply_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j) (H : skewOffDiagSubmodule ι) :
    (adDiagEquiv d hsim H : Matrix ι ι ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) * H.1 - H.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) :=
  rfl

lemma adDiagEquiv_symm_apply_val {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j) (Y : hermOffDiagSubmodule ι) (i j : ι) :
    ((adDiagEquiv d hsim).symm Y : Matrix ι ι ℂ) i j =
      if i = j then 0 else Y.1 i j / ((d i - d j : ℝ) : ℂ) :=
  rfl

end Papers.arxiv_2206_07374
