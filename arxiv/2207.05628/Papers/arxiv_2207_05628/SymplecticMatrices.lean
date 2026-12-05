module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Non-Uniqueness
   Theory in Sampled STFT Phase Retrieval", arXiv:2207.05628, https://arxiv.org/abs/2207.05628,
   DOI: https://doi.org/10.1137/22m1510224. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Gabor.Multidim.Metaplectic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.SymplecticGroup

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Euclidean, Phase-Space, and Symplectic Matrix Actions

This module develops the Euclidean, phase-space, and real symplectic matrix foundations for sampled
short-time Fourier transform phase retrieval under standard Lean axioms.

We formalize the matrix action on `EuclideanSpace ℝ (Fin d)` and on time-frequency phase space
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`, the transpose and `2 × 2` block
characterizations of the real symplectic group `Matrix.symplecticGroup (Fin d) ℝ`, the planar
(`d = 1`) identification `Sp_2(ℝ) = SL_2(ℝ)`, and the block-diagonal and inverse-transpose
constructions `blockDiagMatrix`, `blockDiagGL`, `dualMatrix`, and `symplecticBlockDiagMatrix`.

## Main declarations

* `Papers.«arxiv-2207.05628».euclidMatrixAct`, `Papers.«arxiv-2207.05628».euclidGeneralLinearEquiv`:
  action of `d × d` real matrices and `GL_d(ℝ)` automorphisms on `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2207.05628».phaseVecEquiv`, `Papers.«arxiv-2207.05628».phaseMatrixAct`:
  linear identification of `ℝ^d × ℝ^d` with `Fin d ⊕ Fin d → ℝ` and the `2d × 2d` matrix action.
* `Papers.«arxiv-2207.05628».mem_symplecticGroup_iff_transpose_J_mul`,
  `Papers.«arxiv-2207.05628».symplecticGroupToGL`,
  `Papers.«arxiv-2207.05628».fromBlocks_mem_symplecticGroup_iff`,
  `Papers.«arxiv-2207.05628».symplecticGroup_fin_one_iff_det_eq_one`:
  transpose characterization, `GL_{2d}(ℝ)` embedding, repaired `2 × 2` block characterization, and
  `Sp_2(ℝ) = SL_2(ℝ)`.
* `Papers.«arxiv-2207.05628».exists_symplecticGroup_fin_two_mul_transpose_ne`,
  `Papers.«arxiv-2207.05628».exists_gl_fin_two_paper_cond_not_symplecticGroup`:
  bidirectional `d = 2` counterexamples to the transposed block condition in
  `\label{lma:symplecticCharacterization}`.
* `Papers.«arxiv-2207.05628».blockDiagMatrix`, `Papers.«arxiv-2207.05628».blockDiagGL`,
  `Papers.«arxiv-2207.05628».dualMatrix`, `Papers.«arxiv-2207.05628».symplecticBlockDiagMatrix`:
  block-diagonal matrices, inverse-transpose `A^{-T}`, and symplectic block-diagonal
  `diag(A, A^{-T})`.

## Source correspondence

Corresponds to `arXiv:2207.05628` (`main.tex`):
* Section 2.2 (`\label{sec:symplectic_geometry}`, `\label{lma:symplecticCharacterization}`,
  `\label{lma:block_diag_representation}`): symplectic group characterization, block criteria,
  `d = 1` determinant characterization, and symplectic block-diagonal matrices.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_05628

open Set Matrix
open scoped InnerProductSpace

/-! ### 1. Euclidean and phase-space matrix actions -/

section MatrixActions

variable {d : ℕ}

/-- Action of a `d × d` real matrix `A` on `EuclideanSpace ℝ (Fin d)` by matrix-vector
multiplication, aliasing `Gabor.euclidMatrixAct`. -/
abbrev euclidMatrixAct (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  Gabor.euclidMatrixAct A x

theorem euclidMatrixAct_def (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := rfl

theorem euclidMatrixAct_apply (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    euclidMatrixAct A x i = (A *ᵥ x.ofLp) i := rfl

theorem ofLp_euclidMatrixAct (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (euclidMatrixAct A x).ofLp = A *ᵥ x.ofLp := rfl

theorem euclidMatrixAct_zero_right (A : Matrix (Fin d) (Fin d) ℝ) : euclidMatrixAct A 0 = 0 :=
  Gabor.euclidMatrixAct_zero_right A

theorem euclidMatrixAct_zero_left (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (0 : Matrix (Fin d) (Fin d) ℝ) x = 0 :=
  Gabor.euclidMatrixAct_zero_left x

theorem euclidMatrixAct_add (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (x + y) = euclidMatrixAct A x + euclidMatrixAct A y :=
  Gabor.euclidMatrixAct_add A x y

theorem euclidMatrixAct_sub (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (x - y) = euclidMatrixAct A x - euclidMatrixAct A y :=
  Gabor.euclidMatrixAct_sub A x y

theorem euclidMatrixAct_neg (A : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (-x) = -euclidMatrixAct A x :=
  Gabor.euclidMatrixAct_neg A x

theorem euclidMatrixAct_smul (A : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (c • x) = c • euclidMatrixAct A x :=
  Gabor.euclidMatrixAct_smul A c x

theorem euclidMatrixAct_zsmul (A : Matrix (Fin d) (Fin d) ℝ) (n : ℤ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct A (n • x) = n • euclidMatrixAct A x := by
  rw [← Int.cast_smul_eq_zsmul ℝ, euclidMatrixAct_smul, Int.cast_smul_eq_zsmul ℝ]

theorem euclidMatrixAct_smul_left (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (c • A) x = c • euclidMatrixAct A x := by ext i; simp [smul_mulVec]

theorem euclidMatrixAct_one (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (1 : Matrix (Fin d) (Fin d) ℝ) x = x :=
  Gabor.euclidMatrixAct_one x

theorem euclidMatrixAct_mul (A B : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidMatrixAct (A * B) x = euclidMatrixAct A (euclidMatrixAct B x) := by
  ext i; rw [euclidMatrixAct_apply, euclidMatrixAct_apply, ofLp_euclidMatrixAct, mulVec_mulVec]

/-- Transpose adjointness of `euclidMatrixAct` with respect to the Euclidean inner product. -/
theorem inner_euclidMatrixAct (A : Matrix (Fin d) (Fin d) ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪euclidMatrixAct A x, y⟫_ℝ = ⟪x, euclidMatrixAct Aᵀ y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, ofLp_euclidMatrixAct, dotProduct_mulVec, vecMul_transpose,
    dotProduct_comm]

/-- Continuous linear automorphism of `EuclideanSpace ℝ (Fin d)` induced by `A ∈ GL_d(ℝ)`. -/
@[expose] def euclidGeneralLinearEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := euclidMatrixAct A.1
      map_add' := euclidMatrixAct_add A.1
      map_smul' := euclidMatrixAct_smul A.1
      invFun := euclidMatrixAct (A⁻¹).1
      left_inv := fun x ↦ by rw [← euclidMatrixAct_mul, Units.inv_mul, euclidMatrixAct_one]
      right_inv := fun x ↦ by rw [← euclidMatrixAct_mul, Units.mul_inv, euclidMatrixAct_one] }

@[simp, grind =]
theorem euclidGeneralLinearEquiv_apply (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidGeneralLinearEquiv A x = euclidMatrixAct A.1 x := rfl

@[simp, grind =]
theorem euclidGeneralLinearEquiv_symm_apply (A : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (euclidGeneralLinearEquiv A).symm x = euclidMatrixAct (A⁻¹).1 x := rfl

/-- The linear endomorphism underlying `euclidGeneralLinearEquiv A` has determinant `det A`. -/
theorem det_euclidGeneralLinearEquiv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (euclidGeneralLinearEquiv A).toLinearMap.det = A.1.det := by
  have heq : (euclidGeneralLinearEquiv A).toLinearMap = Matrix.toEuclideanLin A.1 := by ext x i; rfl
  rw [heq, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

/-- Linear equivalence identifying phase space `ℝ^d × ℝ^d` with `(Fin d ⊕ Fin d) → ℝ`. -/
@[expose] def phaseVecEquiv :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ] (Fin d ⊕ Fin d → ℝ) where
  toFun p := Sum.elim p.1.ofLp p.2.ofLp
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl
  invFun v := (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr))
  left_inv _ := by ext i <;> rfl
  right_inv _ := by ext k; cases k <;> rfl

theorem phaseVecEquiv_apply (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseVecEquiv p = Sum.elim p.1.ofLp p.2.ofLp := rfl

theorem phaseVecEquiv_symm_apply (v : Fin d ⊕ Fin d → ℝ) :
    phaseVecEquiv.symm v = (WithLp.toLp 2 (v ∘ Sum.inl), WithLp.toLp 2 (v ∘ Sum.inr)) := rfl

/-- Action of a `2d × 2d` block-indexed real matrix on time-frequency phase space
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`, aliasing `Gabor.euclidPhaseAct`. -/
abbrev phaseMatrixAct (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
  Gabor.euclidPhaseAct M p

theorem phaseMatrixAct_def (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct M p = phaseVecEquiv.symm (M *ᵥ phaseVecEquiv p) := rfl

/-- Action of an explicit `2 × 2` block matrix on a phase-space pair `(x, ω)`. -/
theorem phaseMatrixAct_fromBlocks (A B C D : Matrix (Fin d) (Fin d) ℝ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (Matrix.fromBlocks A B C D) (x, ω) =
      (euclidMatrixAct A x + euclidMatrixAct B ω,
        euclidMatrixAct C x + euclidMatrixAct D ω) :=
  Gabor.euclidPhaseAct_fromBlocks A B C D (x, ω)

theorem phaseMatrixAct_fst (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (phaseMatrixAct M p).1 =
      euclidMatrixAct M.toBlocks₁₁ p.1 + euclidMatrixAct M.toBlocks₁₂ p.2 :=
  Gabor.euclidPhaseAct_fst M p

theorem phaseMatrixAct_snd (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    (phaseMatrixAct M p).2 =
      euclidMatrixAct M.toBlocks₂₁ p.1 + euclidMatrixAct M.toBlocks₂₂ p.2 :=
  Gabor.euclidPhaseAct_snd M p

theorem phaseMatrixAct_one (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) p = p :=
  Gabor.euclidPhaseAct_one p

theorem phaseMatrixAct_mul (M N : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (M * N) p = phaseMatrixAct M (phaseMatrixAct N p) :=
  Gabor.euclidPhaseAct_mul M N p

theorem phaseMatrixAct_add (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct M (p + q) = phaseMatrixAct M p + phaseMatrixAct M q :=
  Gabor.euclidPhaseAct_add M p q

theorem phaseMatrixAct_neg (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct M (-p) = -phaseMatrixAct M p :=
  Gabor.euclidPhaseAct_neg M p

theorem phaseMatrixAct_smul (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct M (c • p) = c • phaseMatrixAct M p :=
  Gabor.euclidPhaseAct_smul M c p

theorem phaseMatrixAct_smul_left (c : ℝ) (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (c • M) p = c • phaseMatrixAct M p := by
  rw [phaseMatrixAct_def, smul_mulVec, map_smul]; rfl

theorem phaseMatrixAct_J (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (Matrix.J (Fin d) ℝ) (x, ω) = (-ω, x) :=
  Gabor.euclidPhaseAct_J x ω

/-- Action of `-J` swaps time and frequency up to sign: `(-J)(x, ω) = (ω, -x)`. -/
theorem phaseMatrixAct_neg_J (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (-Matrix.J (Fin d) ℝ) (x, ω) = (ω, -x) :=
  Gabor.euclidPhaseAct_neg_J x ω

/-- Image of `ℝ^d × s` under `-J` equals `s × ℝ^d`. -/
theorem image_phaseMatrixAct_neg_J_univ_prod (s : Set (EuclideanSpace ℝ (Fin d))) :
    phaseMatrixAct (-Matrix.J (Fin d) ℝ) '' (Set.univ ×ˢ s) = s ×ˢ Set.univ := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨x, ω⟩, ⟨-, hω⟩, h⟩
    rw [phaseMatrixAct_neg_J, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hω, Set.mem_univ _⟩
  · rintro ⟨hu, -⟩
    exact ⟨(-v, u), ⟨Set.mem_univ _, hu⟩, by simp⟩

end MatrixActions

/-! ### 2. Symplectic matrices, block characterization, and errata counterexamples -/

section Symplectic

variable {d : ℕ}

/-- A real `2d × 2d` matrix lies in `Sp_{2d}(ℝ)` if and only if `Sᵀ J S = J`. -/
theorem mem_symplecticGroup_iff_transpose_J_mul
    {S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ} :
    S ∈ Matrix.symplecticGroup (Fin d) ℝ ↔
      Sᵀ * Matrix.J (Fin d) ℝ * S = Matrix.J (Fin d) ℝ :=
  SymplecticGroup.mem_iff'

/-- Canonical group embedding of `Sp_{2d}(ℝ)` into `GL_{2d}(ℝ)`. -/
@[expose] def symplecticGroupToGL :
    Matrix.symplecticGroup (Fin d) ℝ →* Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ where
  toFun S :=
    { val := S.1
      inv := (S⁻¹ : Matrix.symplecticGroup (Fin d) ℝ).1
      val_inv := congrArg Subtype.val (mul_inv_cancel S)
      inv_val := congrArg Subtype.val (inv_mul_cancel S) }
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

@[simp, grind =]
theorem coe_symplecticGroupToGL (S : Matrix.symplecticGroup (Fin d) ℝ) :
    (symplecticGroupToGL S : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) = S.1 := rfl

/-- Repaired block characterization of real symplectic matrices: `fromBlocks A B C D` is symplectic
if and only if `Cᵀ A = Aᵀ C`, `Dᵀ B = Bᵀ D`, and `Aᵀ D - Cᵀ B = I_d`. -/
theorem fromBlocks_mem_symplecticGroup_iff (A B C D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin d) ℝ ↔
      Cᵀ * A = Aᵀ * C ∧ Dᵀ * B = Bᵀ * D ∧ Aᵀ * D - Cᵀ * B = 1 := by
  rw [SymplecticGroup.fromBlocks_mem_iff]; tauto

/-- Counterexample in dimension `d = 2` showing that a genuine invertible symplectic block matrix
need not satisfy `A * Cᵀ = Aᵀ * C`. -/
theorem exists_symplecticGroup_fin_two_mul_transpose_ne :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit (Matrix.fromBlocks A B C D).det ∧
      Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin 2) ℝ ∧
      A * Cᵀ ≠ Aᵀ * C := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then 1 else if j = 0 then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else if j = 0 then -1 else 1
  have hsymp : Matrix.fromBlocks A B C D ∈ Matrix.symplecticGroup (Fin 2) ℝ := by
    rw [fromBlocks_mem_symplecticGroup_iff]
    refine ⟨?_, by simp [B], ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, C, Matrix.mul_apply, Function.swap]
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, B, C, D, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]
  refine ⟨A, B, C, D, SymplecticGroup.symplectic_det hsymp, hsymp, fun hEq ↦ ?_⟩
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hEq
  norm_num [A, C, Matrix.mul_apply, Fin.sum_univ_two, Function.swap] at h11

/-- Counterexample in dimension `d = 2` showing that an invertible block matrix satisfying
`A * Cᵀ = Aᵀ * C`, `B * Dᵀ = Bᵀ * D`, and `Aᵀ * D - Cᵀ * B = 1` need not be symplectic. -/
theorem exists_gl_fin_two_paper_cond_not_symplecticGroup :
    ∃ A B C D : Matrix (Fin 2) (Fin 2) ℝ,
      IsUnit (Matrix.fromBlocks A B C D).det ∧
      A * Cᵀ = Aᵀ * C ∧ B * Dᵀ = Bᵀ * D ∧ Aᵀ * D - Cᵀ * B = 1 ∧
      Matrix.fromBlocks A B C D ∉ Matrix.symplecticGroup (Fin 2) ℝ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := 0
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i = 0 then 1 else -1) else 0
  have hAt : Aᵀ = A := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hCt : Cᵀ = C := by ext i j; fin_cases i <;> fin_cases j <;> simp [C]
  have hAA : A * A = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hdetA : A.det = -1 := by simp [A, Matrix.det_fin_two]
  have hunit : IsUnit (Matrix.fromBlocks A B C A).det := by
    rw [show B = 0 from rfl, Matrix.det_fromBlocks_zero₁₂, hdetA]; norm_num
  refine ⟨A, B, C, A, hunit, by rw [hAt, hCt], by simp [B], by simp [B, hAt, hAA], ?_⟩
  rw [fromBlocks_mem_symplecticGroup_iff]
  rintro ⟨hCA, -, -⟩
  rw [hAt, hCt] at hCA
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hCA
  norm_num [A, C, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- For `d = 1`, the real symplectic group `Sp_2(ℝ)` coincides with `SL_2(ℝ)`: a `2 × 2` block
matrix is symplectic if and only if its determinant equals `1`. -/
theorem symplecticGroup_fin_one_iff_det_eq_one
    (S : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    S ∈ Matrix.symplecticGroup (Fin 1) ℝ ↔ S.det = 1 := by
  refine ⟨SymplecticGroup.det_eq_one, fun hdet ↦ ?_⟩
  have hdet2 :
      S (Sum.inl 0) (Sum.inl 0) * S (Sum.inr 0) (Sum.inr 0) -
        S (Sum.inl 0) (Sum.inr 0) * S (Sum.inr 0) (Sum.inl 0) = 1 := by
    have hre := Matrix.det_reindex_self (finSumFinEquiv (m := 1) (n := 1)) S
    rw [Matrix.det_fin_two, hdet] at hre
    have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := rfl
    have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := rfl
    simpa [h0, h1] using hre
  rw [← S.fromBlocks_toBlocks, fromBlocks_mem_symplecticGroup_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm]
  · ext i j; fin_cases i; fin_cases j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.transpose_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
      Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.one_apply_eq, Fin.zero_eta]
    linarith [hdet2]

/-- Block-diagonal `2d × 2d` matrix `diag(A, B)` built from two `d × d` blocks. -/
@[expose] def blockDiagMatrix (A B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks A 0 0 B

theorem blockDiagMatrix_def (A B : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagMatrix A B = Matrix.fromBlocks A 0 0 B := rfl

@[simp, grind =]
theorem phaseMatrixAct_blockDiagMatrix (A B : Matrix (Fin d) (Fin d) ℝ)
    (x ω : EuclideanSpace ℝ (Fin d)) :
    phaseMatrixAct (blockDiagMatrix A B) (x, ω) = (euclidMatrixAct A x, euclidMatrixAct B ω) := by
  simp [blockDiagMatrix_def, phaseMatrixAct_fromBlocks]

@[simp]
theorem blockDiagMatrix_one : blockDiagMatrix (1 : Matrix (Fin d) (Fin d) ℝ) 1 = 1 :=
  Matrix.fromBlocks_one

theorem blockDiagMatrix_mul (A₁ B₁ A₂ B₂ : Matrix (Fin d) (Fin d) ℝ) :
    blockDiagMatrix A₁ B₁ * blockDiagMatrix A₂ B₂ = blockDiagMatrix (A₁ * A₂) (B₁ * B₂) := by
  simp [blockDiagMatrix_def, Matrix.fromBlocks_multiply]

/-- Block-diagonal invertible matrix `diag(A, B) ∈ GL_{2d}(ℝ)` for `A, B ∈ GL_d(ℝ)`. -/
@[expose] def blockDiagGL (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.GeneralLinearGroup (Fin d ⊕ Fin d) ℝ where
  val := blockDiagMatrix A.1 B.1
  inv := blockDiagMatrix (A⁻¹).1 (B⁻¹).1
  val_inv := by rw [blockDiagMatrix_mul, Units.mul_inv, Units.mul_inv, blockDiagMatrix_one]
  inv_val := by rw [blockDiagMatrix_mul, Units.inv_mul, Units.inv_mul, blockDiagMatrix_one]

@[simp, grind =]
theorem coe_blockDiagGL (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (blockDiagGL A B : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) = blockDiagMatrix A.1 B.1 := rfl

/-- Inverse-transpose matrix `A^{-T} = (Aᵀ)⁻¹` as an element of `GL_d(ℝ)`. -/
@[expose] def dualMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.GeneralLinearGroup (Fin d) ℝ where
  val := (A.1ᵀ)⁻¹
  inv := A.1ᵀ
  val_inv := Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact A.det.isUnit)
  inv_val := Matrix.mul_nonsing_inv _ (by rw [Matrix.det_transpose]; exact A.det.isUnit)

@[simp, grind =]
theorem coe_dualMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (dualMatrix A : Matrix (Fin d) (Fin d) ℝ) = (A.1ᵀ)⁻¹ := rfl

theorem val_inv_dualMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ((dualMatrix A)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ).1 = A.1ᵀ := rfl

theorem coe_dualMatrix_eq_transpose_inv (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (dualMatrix A : Matrix (Fin d) (Fin d) ℝ) = (A⁻¹).1ᵀ :=
  Matrix.inv_eq_right_inv (by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one])

@[simp]
theorem dualMatrix_dualMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    dualMatrix (dualMatrix A) = A := by
  ext i j
  have h : (((A.1ᵀ)⁻¹)ᵀ)⁻¹ = A.1 := Matrix.inv_eq_left_inv <| by
    calc A.1 * ((A.1ᵀ)⁻¹)ᵀ = (A.1ᵀ)ᵀ * ((A.1ᵀ)⁻¹)ᵀ := by rw [Matrix.transpose_transpose]
      _ = ((A.1ᵀ)⁻¹ * A.1ᵀ)ᵀ := by rw [Matrix.transpose_mul]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ (by rw [Matrix.det_transpose]; exact A.det.isUnit),
          Matrix.transpose_one]
  exact congrFun (congrFun h i) j

/-- Symplectic block-diagonal matrix `S_A = diag(A, (Aᵀ)⁻¹) ∈ Sp_{2d}(ℝ)` associated with
`A ∈ GL_d(ℝ)`, aliasing `Gabor.symplecticBlockDiag`. -/
abbrev symplecticBlockDiagMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.symplecticGroup (Fin d) ℝ :=
  Gabor.symplecticBlockDiag A

theorem coe_symplecticBlockDiagMatrix (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (symplecticBlockDiagMatrix A : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) =
      blockDiagMatrix A.1 (A.1ᵀ)⁻¹ := rfl

theorem symplecticGroupToGL_symplecticBlockDiagMatrix
    (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    symplecticGroupToGL (symplecticBlockDiagMatrix A) = blockDiagGL A (dualMatrix A) :=
  Units.ext rfl

end Symplectic

end Papers.arxiv_2207_05628
