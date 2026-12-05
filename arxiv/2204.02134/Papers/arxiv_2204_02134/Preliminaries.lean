module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Anilkumar Parsi, Andrea Iannelli, and Roy S. Smith, "Scalable tube model predictive control of
uncertain linear systems using ellipsoidal sets", arXiv:2204.02134 (v1),
https://arxiv.org/abs/2204.02134. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.Conic.YakubovichSLemma
public import Mathlib.Data.Matrix.Block

import Mathlib.Tactic.Ring

/-!
# Preliminaries for Ellipsoidal Tube Model Predictive Control (`arXiv:2204.02134v1`)

Background matrix-inequality lemmas (quadratic-form homogenization, the $\mathcal{S}$-procedure,
and negative-definite Schur complements), positive-definite / negative-semidefinite matrix helpers,
block-diagonal projection and scaling calculus on partitioned perturbation spaces
`Σ j : Fin δ, nΔ j`, and symmetric diagonal-dominance Loewner criteria.

## Main declarations

- `Papers.«arxiv-2204.02134».quadBlockMatrix`,
  `Papers.«arxiv-2204.02134».quadForm_nonpos_iff_blockMatrix_le_zero`,
  `Papers.«arxiv-2204.02134».quadForm_nonpos_iff_blockMatrix_le_zero_of_isSymm`:
  equivalence between nonpositivity of an inhomogeneous real quadratic form and negative
  semidefiniteness of its homogenized block matrix.
- `Papers.«arxiv-2204.02134».sProcedure_sufficient`,
  `Papers.«arxiv-2204.02134».sProcedure_iff_of_slater`:
  sufficiency of the quadratic $\mathcal{S}$-procedure for finitely many constraints and exact
  necessity-and-sufficiency for a single quadratic constraint under Slater strict feasibility.
- `Papers.«arxiv-2204.02134».schurComplement_le_zero_iff_topLeft`,
  `Papers.«arxiv-2204.02134».schurComplement_le_zero_iff_botRight`:
  negative-semidefinite block Schur-complement equivalences for negative-definite pivots.
- `Papers.«arxiv-2204.02134».mulVec_eq_zero_of_le_zero_dotProduct_eq_zero`,
  `Papers.«arxiv-2204.02134».row_eq_zero_of_le_zero_diag_eq_zero`: kernel and zero-row properties of
  negative semidefinite matrices.
- `Papers.«arxiv-2204.02134».posDef_mul_inv_mulVec`,
  `Papers.«arxiv-2204.02134».posDef_inv_mul_mulVec`,
  `Papers.«arxiv-2204.02134».dotProduct_comm_of_isSymm`:
  symmetric positive-definite inverse and bilinear symmetry helpers.
- `Papers.«arxiv-2204.02134».blockProj`, `Papers.«arxiv-2204.02134».blockScale`,
  `Papers.«arxiv-2204.02134».blockInvScaleVec`, `Papers.«arxiv-2204.02134».IsBlockDiag`,
  `Papers.«arxiv-2204.02134».isBlockDiag_iff_eq_blockDiagonal'`,
  `Papers.«arxiv-2204.02134».IsBlockDiag.sum_smul_blockProj_mul_blockProj`,
  `Papers.«arxiv-2204.02134».sum_smul_blockProj_mul_self`,
  `Papers.«arxiv-2204.02134».blockScale_posDef_iff`,
  `Papers.«arxiv-2204.02134».posDef_blockDiagonal'`:
  block-diagonal coordinate projections, multiplier scalings, and quadratic identities on
  `Σ j : Fin δ, nΔ j`.
- `Papers.«arxiv-2204.02134».posDef_of_diag_dom`, `Papers.«arxiv-2204.02134».le_zero_of_diag_dom`:
  symmetric row-diagonal-dominance criteria for `PosDef` and `· ≤ 0`.

## Source correspondence

- `\label{Lem:Quadr}` (`main.tex`, lines 126--131):
  `Papers.«arxiv-2204.02134».quadForm_nonpos_iff_blockMatrix_le_zero`,
  `Papers.«arxiv-2204.02134».quadForm_nonpos_iff_blockMatrix_le_zero_of_isSymm`.
- `\label{Lem:S_Proc}` (`main.tex`, lines 133--139):
  `Papers.«arxiv-2204.02134».sProcedure_sufficient`,
  `Papers.«arxiv-2204.02134».sProcedure_iff_of_slater`.
- `\label{Lem:Schur}` (`main.tex`, lines 141--146):
  `Papers.«arxiv-2204.02134».schurComplement_le_zero_iff_topLeft`,
  `Papers.«arxiv-2204.02134».schurComplement_le_zero_iff_botRight`.

## Formalization notes

None in Section 1.1; the block-diagonal structure of $P_\Delta$ needed in Section 2 and
Proposition 1 is formalized explicitly via `Papers.«arxiv-2204.02134».IsBlockDiag`.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped MatrixOrder

namespace Papers.arxiv_2204_02134

/-! ### Section 1.1: Quadratic Forms, $\mathcal{S}$-Procedure, and Schur Complements -/

section BackgroundLemmas

variable {n : Type*}

/-- Homogenized symmetric block matrix `fromBlocks X (col y) (row y) z` associated with the
quadratic form `x ↦ x ⬝ᵥ X *ᵥ x + 2 * (y ⬝ᵥ x) + z`. -/
def quadBlockMatrix (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) :
    Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ :=
  fromBlocks X (Matrix.of fun i _ ↦ y i) (Matrix.of fun _ j ↦ y j) (Matrix.of fun _ _ ↦ z)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».quadBlockMatrix`. -/
lemma quadBlockMatrix_def (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) :
    quadBlockMatrix X y z =
      fromBlocks X (Matrix.of fun i _ ↦ y i) (Matrix.of fun _ j ↦ y j)
        (Matrix.of fun _ _ ↦ z) :=
  rfl

@[simp, grind =]
lemma quadBlockMatrix_inl_inl (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) (i j : n) :
    quadBlockMatrix X y z (Sum.inl i) (Sum.inl j) = X i j :=
  rfl

@[simp, grind =]
lemma quadBlockMatrix_inl_inr (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) (i : n) (u : Unit) :
    quadBlockMatrix X y z (Sum.inl i) (Sum.inr u) = y i :=
  rfl

@[simp, grind =]
lemma quadBlockMatrix_inr_inl (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) (u : Unit) (j : n) :
    quadBlockMatrix X y z (Sum.inr u) (Sum.inl j) = y j :=
  rfl

@[simp, grind =]
lemma quadBlockMatrix_inr_inr (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) (u v : Unit) :
    quadBlockMatrix X y z (Sum.inr u) (Sum.inr v) = z :=
  rfl

lemma quadBlockMatrix_eq_homogQuadMatrix (X : Matrix n n ℝ) (y : n → ℝ) (z : ℝ) :
    quadBlockMatrix X y z = homogQuadMatrix X y z := by
  ext (i | ⟨⟩) (j | ⟨⟩) <;> simp

/-- Symmetry of `Papers.«arxiv-2204.02134».quadBlockMatrix` when the quadratic block `X` is
symmetric. -/
theorem IsSymm.quadBlockMatrix {X : Matrix n n ℝ} (hX : X.IsSymm) (y : n → ℝ) (z : ℝ) :
    (quadBlockMatrix X y z).IsSymm := by
  rw [quadBlockMatrix_eq_homogQuadMatrix]
  exact hX.homogQuadMatrix y z

/-- **Background Lemma 1** (`\label{Lem:Quadr}`): the homogenized block matrix
`quadBlockMatrix X y z` is negative semidefinite if and only if `X` is symmetric and
`x ⬝ᵥ X *ᵥ x + 2 * (y ⬝ᵥ x) + z ≤ 0` for all `x : n → ℝ`. -/
theorem quadForm_nonpos_iff_blockMatrix_le_zero [Fintype n] (X : Matrix n n ℝ) (y : n → ℝ)
    (z : ℝ) :
    (X.IsSymm ∧ ∀ x : n → ℝ, x ⬝ᵥ X *ᵥ x + 2 * (y ⬝ᵥ x) + z ≤ 0) ↔
      quadBlockMatrix X y z ≤ 0 := by
  rw [quadBlockMatrix_eq_homogQuadMatrix, homogQuadMatrix_le_zero_iff]
  simp only [inhomogQuad_apply]

/-- **Background Lemma 1 (symmetric matrix form)** (`\label{Lem:Quadr}`): when `X` is symmetric,
`x ⬝ᵥ X *ᵥ x + 2 * (y ⬝ᵥ x) + z ≤ 0` for all `x : n → ℝ` if and only if
`quadBlockMatrix X y z ≤ 0`. -/
theorem quadForm_nonpos_iff_blockMatrix_le_zero_of_isSymm [Fintype n] {X : Matrix n n ℝ}
    (hX : X.IsSymm) (y : n → ℝ) (z : ℝ) :
    (∀ x : n → ℝ, x ⬝ᵥ X *ᵥ x + 2 * (y ⬝ᵥ x) + z ≤ 0) ↔ quadBlockMatrix X y z ≤ 0 := by
  rw [← quadForm_nonpos_iff_blockMatrix_le_zero, and_iff_right hX]

/-- **Background Lemma 2 (sufficiency for `m` constraints)** (`\label{Lem:S_Proc}`): if there
exist nonnegative scalars `τ : Fin m → ℝ` such that `F₀ x - ∑ i, τ i * F i x ≤ 0` for all `x`,
then `F₀ x ≤ 0` whenever `F i x ≤ 0` for all `i : Fin m`. -/
theorem sProcedure_sufficient {α : Type*} {m : ℕ} (F₀ : α → ℝ) (F : Fin m → α → ℝ)
    (hτ : ∃ τ : Fin m → ℝ, (∀ i, 0 ≤ τ i) ∧ ∀ x, F₀ x - ∑ i, τ i * F i x ≤ 0) :
    ∀ x, (∀ i, F i x ≤ 0) → F₀ x ≤ 0 := by
  obtain ⟨τ, hτ_nonneg, hcomb⟩ := hτ
  intro x hx
  have hle := hcomb x
  have hsum : ∑ i, τ i * F i x ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hτ_nonneg i) (hx i)
  linarith

/-- **Background Lemma 2 (necessity and sufficiency for `m = 1`)** (`\label{Lem:S_Proc}`): for two
quadratic functions `F₀` and `F₁` with symmetric quadratic parts, if there exists `xHat` with
`F₁ xHat < 0`, then `(∀ x, F₁ x ≤ 0 → F₀ x ≤ 0)` holds if and only if there exists `τ ≥ 0`
such that `∀ x, F₀ x - τ * F₁ x ≤ 0`. -/
theorem sProcedure_iff_of_slater [Fintype n] {Q₀ Q₁ : Matrix n n ℝ}
    (hQ₀ : Q₀.IsSymm) (hQ₁ : Q₁.IsSymm) {b₀ b₁ : n → ℝ} {c₀ c₁ : ℝ}
    (hSlater : ∃ xHat : n → ℝ, inhomogQuad Q₁ b₁ c₁ xHat < 0) :
    (∀ x : n → ℝ, inhomogQuad Q₁ b₁ c₁ x ≤ 0 → inhomogQuad Q₀ b₀ c₀ x ≤ 0) ↔
      ∃ τ : ℝ, 0 ≤ τ ∧ ∀ x : n → ℝ, inhomogQuad Q₀ b₀ c₀ x - τ * inhomogQuad Q₁ b₁ c₁ x ≤ 0 := by
  rw [sLemma_inhomog_iff hQ₀ hQ₁ hSlater]
  refine exists_congr fun τ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  exact sub_nonpos.symm

private lemma neg_inv_eq_inv_neg [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : (-Q).PosDef) : (-Q)⁻¹ = -Q⁻¹ := by
  let _ : Invertible (-Q) := hQ.isUnit.invertible
  have hmul : Q * (-(-Q)⁻¹) = 1 := by
    rw [Matrix.mul_neg, ← Matrix.neg_mul, Matrix.mul_inv_of_invertible]
  rw [Matrix.inv_eq_right_inv hmul, neg_neg]

/-- **Background Lemma 3 (top-left negative-definite Schur complement)** (`\label{Lem:Schur}`):
if `(-Q).PosDef` (i.e., `Q ≺ 0`), then `fromBlocks Q S Sᵀ R ≤ 0` if and only if
`R - Sᵀ * Q⁻¹ * S ≤ 0`. -/
theorem schurComplement_le_zero_iff_topLeft {m : Type*} [Fintype n] [DecidableEq n] [Finite m]
    {Q : Matrix n n ℝ} (hQ : (-Q).PosDef) (S : Matrix n m ℝ) (R : Matrix m m ℝ) :
    fromBlocks Q S Sᵀ R ≤ 0 ↔ R - Sᵀ * Q⁻¹ * S ≤ 0 := by
  have hQeq : fromBlocks Q S Sᵀ R = fromBlocks (-(-Q)) S Sᵀ R := by rw [neg_neg]
  have hSchur : R - Sᵀ * Q⁻¹ * S = R + Sᵀ * (-Q)⁻¹ * S := by
    rw [neg_inv_eq_inv_neg hQ, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [hQeq, hSchur]
  exact fromBlocks_le_zero_iff_of_posDef₁₁ hQ S R

/-- **Background Lemma 3 (bottom-right negative-definite Schur complement)** (`\label{Lem:Schur}`):
if `(-R).PosDef` (i.e., `R ≺ 0`), then `fromBlocks Q S Sᵀ R ≤ 0` if and only if
`Q - S * R⁻¹ * Sᵀ ≤ 0`. -/
theorem schurComplement_le_zero_iff_botRight {m : Type*} [Finite n] [Fintype m] [DecidableEq m]
    (Q : Matrix n n ℝ) (S : Matrix n m ℝ) {R : Matrix m m ℝ} (hR : (-R).PosDef) :
    fromBlocks Q S Sᵀ R ≤ 0 ↔ Q - S * R⁻¹ * Sᵀ ≤ 0 := by
  have hReq : fromBlocks Q S Sᵀ R = fromBlocks Q S Sᵀ (-(-R)) := by rw [neg_neg]
  have hSchur : Q - S * R⁻¹ * Sᵀ = Q + S * (-R)⁻¹ * Sᵀ := by
    rw [neg_inv_eq_inv_neg hR, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg]
  rw [hReq, hSchur]
  exact fromBlocks_le_zero_iff_of_posDef₂₂ Q S hR

end BackgroundLemmas

/-! ### Negative-Semidefinite Kernel and Positive-Definite Matrix Helpers -/

section LoewnerHelpers

private lemma posDef_isSymm {n : Type*} {P : Matrix n n ℝ} (hP : P.PosDef) : P.IsSymm := by
  simpa only [isHermitian_iff_isSymm] using hP.isHermitian

/-- If `M : Matrix n n ℝ` is negative semidefinite (`M ≤ 0`) and `x ⬝ᵥ M *ᵥ x = 0`, then
`M *ᵥ x = 0`. -/
theorem mulVec_eq_zero_of_le_zero_dotProduct_eq_zero {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M ≤ 0) {x : n → ℝ} (hx : x ⬝ᵥ M *ᵥ x = 0) : M *ᵥ x = 0 := by
  classical
  have hSymm : M.IsSymm := (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hM).1
  ext j
  let y : n → ℝ := Pi.single j 1
  set c : ℝ := y ⬝ᵥ M *ᵥ x
  set d : ℝ := y ⬝ᵥ M *ᵥ y
  have hd : d ≤ 0 := dotProduct_mulVec_nonpos_of_le_zero hM y
  have hxy : x ⬝ᵥ M *ᵥ y = c := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hSymm.eq, dotProduct_comm]
  let t : ℝ := c / (1 - d)
  have hquad := dotProduct_mulVec_nonpos_of_le_zero hM (x + t • y)
  have hexp :
      (x + t • y) ⬝ᵥ M *ᵥ (x + t • y) =
        x ⬝ᵥ M *ᵥ x + t * (x ⬝ᵥ M *ᵥ y) + t * (y ⬝ᵥ M *ᵥ x) + t ^ 2 * (y ⬝ᵥ M *ᵥ y) := by
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  rw [hexp, hx, hxy] at hquad
  have h1d : 0 < 1 - d := by linarith
  have h2d : 0 < 2 - d := by linarith
  have hid :
      0 + t * c + t * c + t ^ 2 * d = c ^ 2 * (2 - d) / (1 - d) ^ 2 := by
    dsimp [t]
    field_simp [h1d.ne']
    ring
  rw [hid] at hquad
  have hc2 : c ^ 2 * (2 - d) ≤ 0 := by
    have hmul : (c ^ 2 * (2 - d) / (1 - d) ^ 2) * (1 - d) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hquad (sq_nonneg _)
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 h1d.ne')] at hmul
  have hc0 : c = 0 := by nlinarith
  simpa [c, y, dotProduct] using hc0

/-- If `M : Matrix n n ℝ` is negative semidefinite (`M ≤ 0`) and its `i`-th diagonal entry
vanishes, then its `i`-th row and `i`-th column vanish identically. -/
theorem row_eq_zero_of_le_zero_diag_eq_zero {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M ≤ 0)
    {i : n} (hii : M i i = 0) : ∀ j : n, M i j = 0 ∧ M j i = 0 := by
  classical
  let _ : Fintype n := Fintype.ofFinite n
  have hSymm : M.IsSymm := (le_zero_iff_isSymm_and_forall_dotProduct_nonpos.mp hM).1
  have hquad : (Pi.single i (1 : ℝ)) ⬝ᵥ M *ᵥ (Pi.single i (1 : ℝ)) = 0 := by
    simp [hii]
  have hcol := mulVec_eq_zero_of_le_zero_dotProduct_eq_zero hM hquad
  intro j
  have hji : M j i = 0 := by
    simpa [mulVec_single] using congrFun hcol j
  exact ⟨(hSymm.apply j i).trans hji, hji⟩

variable {n : Type*} [Fintype n]

/-- Right inverse identity `P * P⁻¹ = 1` for a real positive definite matrix `P`. -/
theorem posDef_mul_inv_self [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    P * P⁻¹ = 1 := by
  let _ : Invertible P := hP.isUnit.invertible
  exact Matrix.mul_inv_of_invertible P

/-- Left inverse identity `P⁻¹ * P = 1` for a real positive definite matrix `P`. -/
theorem posDef_inv_mul_self [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    P⁻¹ * P = 1 := by
  let _ : Invertible P := hP.isUnit.invertible
  exact Matrix.inv_mul_of_invertible P

theorem posDef_mul_inv_mulVec [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    P *ᵥ (P⁻¹ *ᵥ x) = x := by
  rw [mulVec_mulVec, posDef_mul_inv_self hP, one_mulVec]

theorem posDef_inv_mul_mulVec [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    P⁻¹ *ᵥ (P *ᵥ x) = x := by
  rw [mulVec_mulVec, posDef_inv_mul_self hP, one_mulVec]

/-- The inverse `P⁻¹` of a positive definite real matrix `P` is positive definite. -/
theorem posDef_inv [DecidableEq n] {P : Matrix n n ℝ} (hP : P.PosDef) : P⁻¹.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, IsSymm, transpose_nonsing_inv,
      (isHermitian_iff_isSymm.mp hP.isHermitian).eq]
  · have hmul : P⁻¹ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      simpa [h0] using (posDef_mul_inv_mulVec hP x).symm
    have hpos := hP.dotProduct_mulVec_pos hmul
    simpa only [star_trivial, dotProduct_mulVec, vecMul_transpose,
      (isHermitian_iff_isSymm.mp hP.isHermitian).eq, posDef_mul_inv_mulVec hP x,
      dotProduct_comm] using hpos

/-- Symmetry of the bilinear form `x ⬝ᵥ P *ᵥ y` when `P.IsSymm`. -/
theorem dotProduct_comm_of_isSymm {P : Matrix n n ℝ} (hP : P.IsSymm) (x y : n → ℝ) :
    x ⬝ᵥ P *ᵥ y = y ⬝ᵥ P *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hP.eq, dotProduct_comm]

/-- For positive definite `P`, `x ⬝ᵥ P *ᵥ x = 0` if and only if `x = 0`. -/
theorem posDef_dotProduct_mulVec_eq_zero_iff {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    x ⬝ᵥ P *ᵥ x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hne
  exact absurd hx (ne_of_gt (by simpa only [star_trivial] using hP.dotProduct_mulVec_pos hne))

end LoewnerHelpers

section BlockMatrixHelpers

theorem isSymm_fromBlocks_symm {m n : Type*} {A : Matrix m m ℝ} {B : Matrix m n ℝ}
    {D : Matrix n n ℝ} (hA : A.IsSymm) (hD : D.IsSymm) :
    (fromBlocks A B Bᵀ D).IsSymm := by
  ext (i | i) (j | j)
  · exact hA.apply i j
  · simp
  · simp
  · exact hD.apply i j

theorem isSymm_fromBlocks_diag {m n : Type*} {A : Matrix m m ℝ} {D : Matrix n n ℝ}
    (hA : A.IsSymm) (hD : D.IsSymm) :
    (fromBlocks A (0 : Matrix m n ℝ) (0 : Matrix n m ℝ) D).IsSymm := by
  ext (i | i) (j | j)
  · exact hA.apply i j
  · simp
  · simp
  · exact hD.apply i j

theorem dotProduct_fromBlocks_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    Sum.elim x y ⬝ᵥ fromBlocks A B C D *ᵥ Sum.elim x y =
      x ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ y + y ⬝ᵥ C *ᵥ x + y ⬝ᵥ D *ᵥ y := by
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [dotProduct_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring

theorem dotProduct_fromBlocks_symm_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (D : Matrix n n ℝ)
    (x : m → ℝ) (y : n → ℝ) :
    Sum.elim x y ⬝ᵥ fromBlocks A B Bᵀ D *ᵥ Sum.elim x y =
      x ⬝ᵥ A *ᵥ x + 2 * (y ⬝ᵥ Bᵀ *ᵥ x) + y ⬝ᵥ D *ᵥ y := by
  rw [dotProduct_fromBlocks_mulVec]
  have hcross : x ⬝ᵥ B *ᵥ y = y ⬝ᵥ Bᵀ *ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
  rw [hcross]
  ring

/-- Block matrix stacking `A` above `B`. -/
def fromRows₂ {m₁ m₂ n : Type*} (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    Matrix (m₁ ⊕ m₂) n ℝ :=
  Matrix.of (Sum.elim A B)

/-- Block matrix placing `A` left of `B`. -/
def fromCols₂ {m n₁ n₂ : Type*} (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    Matrix m (n₁ ⊕ n₂) ℝ :=
  Matrix.of fun i ↦ Sum.elim (A i) (B i)

theorem fromRows₂_transpose {m₁ m₂ n : Type*}
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) :
    (fromRows₂ A B)ᵀ = fromCols₂ Aᵀ Bᵀ := by
  ext i (j | j) <;> rfl

theorem fromCols₂_transpose {m n₁ n₂ : Type*}
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) :
    (fromCols₂ A B)ᵀ = fromRows₂ Aᵀ Bᵀ := by
  ext (i | i) j <;> rfl

theorem fromCols₂_mulVec_elim {m n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A : Matrix m n₁ ℝ) (B : Matrix m n₂ ℝ) (x : n₁ → ℝ) (y : n₂ → ℝ) :
    fromCols₂ A B *ᵥ Sum.elim x y = A *ᵥ x + B *ᵥ y := by
  ext i
  simp [fromCols₂, mulVec, dotProduct]

theorem fromRows₂_mulVec {m₁ m₂ n : Type*} [Fintype n]
    (A : Matrix m₁ n ℝ) (B : Matrix m₂ n ℝ) (x : n → ℝ) :
    fromRows₂ A B *ᵥ x = Sum.elim (A *ᵥ x) (B *ᵥ x) := by
  ext (i | i) <;> rfl

theorem fromBlocks_transpose_eq {m₁ m₂ n₁ n₂ : Type*}
    (A₁₁ : Matrix m₁ n₁ ℝ) (A₁₂ : Matrix m₁ n₂ ℝ)
    (A₂₁ : Matrix m₂ n₁ ℝ) (A₂₂ : Matrix m₂ n₂ ℝ) :
    (fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)ᵀ = fromBlocks A₁₁ᵀ A₂₁ᵀ A₁₂ᵀ A₂₂ᵀ := by
  ext (i | i) (j | j) <;> rfl

theorem fromBlocks_mulVec_elim {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (A₁₁ : Matrix m₁ n₁ ℝ) (A₁₂ : Matrix m₁ n₂ ℝ)
    (A₂₁ : Matrix m₂ n₁ ℝ) (A₂₂ : Matrix m₂ n₂ ℝ)
    (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) :
    fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ *ᵥ Sum.elim x₁ x₂ =
      Sum.elim (A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂) (A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂) := by
  ext (i | i) <;> simp [fromBlocks_mulVec]

end BlockMatrixHelpers

/-! ### Block-Diagonal Projections and Multiplier Scalings -/

section BlockPartition

variable {δ : ℕ}

/-- Coordinate projection matrix `Π j` on `Σ i : Fin δ, nΔ i` selecting the `j`-th uncertainty
block and zeroing out all other blocks. -/
def blockProj (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (j : Fin δ) :
    Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ :=
  blockDiagonal' fun i ↦ if i = j then 1 else 0

/-- Definitional expansion of `Papers.«arxiv-2204.02134».blockProj`. -/
lemma blockProj_def (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (j : Fin δ) :
    blockProj nΔ j = blockDiagonal' fun i ↦ if i = j then 1 else 0 :=
  rfl

@[simp, grind =]
lemma blockProj_apply_same (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (j : Fin δ)
    (a b : nΔ j) :
    blockProj nΔ j ⟨j, a⟩ ⟨j, b⟩ = (1 : Matrix (nΔ j) (nΔ j) ℝ) a b := by
  simp [blockProj_def]

@[simp, grind =]
lemma blockProj_apply_ne (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] {j i k : Fin δ}
    (hik : i ≠ k) (a : nΔ i) (b : nΔ k) :
    blockProj nΔ j ⟨i, a⟩ ⟨k, b⟩ = 0 := by
  simp [blockProj_def, Matrix.blockDiagonal'_apply, hik]

lemma blockProj_apply_of_ne (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] {j i : Fin δ}
    (hij : i ≠ j) (a b : nΔ i) :
    blockProj nΔ j ⟨i, a⟩ ⟨i, b⟩ = 0 := by
  simp [blockProj_def, hij]

@[simp]
theorem blockProj_transpose (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (j : Fin δ) :
    (blockProj nΔ j)ᵀ = blockProj nΔ j := by
  rw [blockProj_def, blockDiagonal'_transpose]
  congr 1
  ext i a b
  split_ifs with h
  · subst h
    simp [Matrix.one_apply, eq_comm]
  · simp

@[simp]
theorem blockProj_mul_same (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (j : Fin δ) :
    blockProj nΔ j * blockProj nΔ j = blockProj nΔ j := by
  rw [blockProj_def, ← blockDiagonal'_mul]
  congr 1
  ext i a b
  split_ifs <;> simp

@[simp]
theorem blockProj_mul_ne (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] {j k : Fin δ} (hjk : j ≠ k) :
    blockProj nΔ j * blockProj nΔ k = 0 := by
  rw [blockProj_def, blockProj_def, ← blockDiagonal'_mul, ← blockDiagonal'_zero]
  congr 1
  ext i a b
  by_cases hij : i = j
  · subst hij
    simp [hjk]
  · simp [hij]

/-- Action of `blockProj nΔ j` on a block-partitioned vector `v`. -/
@[simp]
theorem blockProj_mulVec (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (j : Fin δ) (v : (Σ i, nΔ i) → ℝ) (i : Fin δ) (a : nΔ i) :
    (blockProj nΔ j *ᵥ v) ⟨i, a⟩ = if i = j then v ⟨i, a⟩ else 0 := by
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
    · intro k _ hk
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [blockProj_apply_ne nΔ hk.symm, zero_mul]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      rw [blockProj_apply_of_ne nΔ hij, zero_mul]
    · rw [blockProj_apply_ne nΔ hik, zero_mul]

/-- Block-diagonal scalar multiplier matrix
`T₂ τ = diag(τ 0 • I_{nΔ 0}, ..., τ (δ-1) • I_{nΔ (δ-1)})`. -/
def blockScale (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) :
    Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ :=
  blockDiagonal' fun i ↦ τ i • (1 : Matrix (nΔ i) (nΔ i) ℝ)

/-- Definitional expansion of `Papers.«arxiv-2204.02134».blockScale`. -/
lemma blockScale_def (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) :
    blockScale nΔ τ = blockDiagonal' fun i ↦ τ i • (1 : Matrix (nΔ i) (nΔ i) ℝ) :=
  rfl

@[simp, grind =]
lemma blockScale_apply_same (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ)
    (j : Fin δ) (a b : nΔ j) :
    blockScale nΔ τ ⟨j, a⟩ ⟨j, b⟩ = τ j * (1 : Matrix (nΔ j) (nΔ j) ℝ) a b := by
  simp [blockScale_def]

@[simp, grind =]
lemma blockScale_apply_ne (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ)
    {i k : Fin δ} (hik : i ≠ k) (a : nΔ i) (b : nΔ k) :
    blockScale nΔ τ ⟨i, a⟩ ⟨k, b⟩ = 0 := by
  simp [blockScale_def, Matrix.blockDiagonal'_apply, hik]

@[simp]
theorem blockScale_transpose (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) :
    (blockScale nΔ τ)ᵀ = blockScale nΔ τ := by
  rw [blockScale_def, blockDiagonal'_transpose]
  congr 1
  ext i a b
  simp [Matrix.one_apply, eq_comm]

@[simp]
theorem blockScale_one (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] :
    blockScale nΔ (fun _ ↦ (1 : ℝ)) = 1 := by
  rw [blockScale_def, ← blockDiagonal'_one]
  congr 1
  ext i a b
  simp

@[simp]
theorem blockScale_mul (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ σ : Fin δ → ℝ) :
    blockScale nΔ τ * blockScale nΔ σ = blockScale nΔ (fun i ↦ τ i * σ i) := by
  rw [blockScale_def, blockScale_def, blockScale_def, ← blockDiagonal'_mul]
  congr 1
  ext i a b
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_one, smul_smul, mul_comm]

private lemma matrix_sum_apply {ι m : Type*} (s : Finset ι) (f : ι → Matrix m m ℝ) (r c : m) :
    (∑ j ∈ s, f j) r c = ∑ j ∈ s, f j r c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha _ => simp

theorem blockScale_eq_sum_smul_blockProj (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)]
    (τ : Fin δ → ℝ) :
    blockScale nΔ τ = ∑ j : Fin δ, τ j • blockProj nΔ j := by
  ext ⟨i, a⟩ ⟨k, b⟩
  rw [matrix_sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  by_cases hik : i = k
  · subst hik
    rw [blockScale_apply_same, Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      rw [blockProj_apply_of_ne nΔ hij.symm, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · rw [blockScale_apply_ne nΔ τ hik]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [blockProj_apply_ne nΔ hik a b, mul_zero]

/-- Predicate asserting that `M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ` is block-diagonal with
respect to the partition `nΔ`, i.e., all off-diagonal blocks `i ≠ k` vanish. -/
def IsBlockDiag (nΔ : Fin δ → Type*) (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) : Prop :=
  ∀ i k : Fin δ, i ≠ k → ∀ (a : nΔ i) (b : nΔ k), M ⟨i, a⟩ ⟨k, b⟩ = 0

/-- Definitional characterization of `Papers.«arxiv-2204.02134».IsBlockDiag`. -/
theorem isBlockDiag_def (nΔ : Fin δ → Type*) (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) :
    IsBlockDiag nΔ M =
      (∀ i k : Fin δ, i ≠ k → ∀ (a : nΔ i) (b : nΔ k), M ⟨i, a⟩ ⟨k, b⟩ = 0) :=
  rfl

@[simp, grind =]
theorem isBlockDiag_iff {nΔ : Fin δ → Type*} (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) :
    IsBlockDiag nΔ M ↔
      ∀ i k : Fin δ, i ≠ k → ∀ (a : nΔ i) (b : nΔ k), M ⟨i, a⟩ ⟨k, b⟩ = 0 :=
  Iff.rfl

theorem isBlockDiag_blockDiagonal' {nΔ : Fin δ → Type*}
    (B : ∀ i : Fin δ, Matrix (nΔ i) (nΔ i) ℝ) :
    IsBlockDiag nΔ (blockDiagonal' B) := by
  intro i k hik a b
  simp [Matrix.blockDiagonal'_apply, hik]

theorem isBlockDiag_iff_eq_blockDiagonal' {nΔ : Fin δ → Type*}
    (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) :
    IsBlockDiag nΔ M ↔ M = blockDiagonal' (blockDiag' M) := by
  constructor
  · intro hM
    ext ⟨i, a⟩ ⟨k, b⟩
    by_cases hik : i = k
    · subst hik
      simp [blockDiag'_apply]
    · rw [hM i k hik a b]
      simp [Matrix.blockDiagonal'_apply, hik]
  · intro hM
    rw [hM]
    exact isBlockDiag_blockDiagonal' _

theorem isBlockDiag_one (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] :
    IsBlockDiag nΔ (1 : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) := by
  rw [← blockDiagonal'_one]
  exact isBlockDiag_blockDiagonal' _

theorem IsBlockDiag.transpose {nΔ : Fin δ → Type*} {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ}
    (hM : IsBlockDiag nΔ M) : IsBlockDiag nΔ Mᵀ := by
  intro i k hik a b
  exact hM k i hik.symm b a

theorem IsBlockDiag.blockScale_mul_comm {nΔ : Fin δ → Type*} [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ}
    (hM : IsBlockDiag nΔ M) (τ : Fin δ → ℝ) :
    blockScale nΔ τ * M = M * blockScale nΔ τ := by
  obtain ⟨B, rfl⟩ : ∃ B, M = blockDiagonal' B :=
    ⟨blockDiag' M, (isBlockDiag_iff_eq_blockDiagonal' M).mp hM⟩
  rw [blockScale_def, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
  congr 1
  ext i a b
  simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

theorem IsBlockDiag.isSymm_blockScale_mul {nΔ : Fin δ → Type*} [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ}
    (hM : IsBlockDiag nΔ M) (hSymm : M.IsSymm) (τ : Fin δ → ℝ) :
    (blockScale nΔ τ * M).IsSymm := by
  rw [IsSymm, transpose_mul, blockScale_transpose, hSymm.eq, ← hM.blockScale_mul_comm τ]

theorem IsBlockDiag.sum_smul_blockProj_mul_blockProj {nΔ : Fin δ → Type*}
    [∀ i, Fintype (nΔ i)] [∀ i, DecidableEq (nΔ i)] {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ}
    (hM : IsBlockDiag nΔ M) (σ : Fin δ → ℝ) :
    ∑ j : Fin δ, σ j • ((blockProj nΔ j)ᵀ * M * blockProj nΔ j) = blockScale nΔ σ * M := by
  obtain ⟨B, rfl⟩ : ∃ B, M = blockDiagonal' B :=
    ⟨blockDiag' M, (isBlockDiag_iff_eq_blockDiagonal' M).mp hM⟩
  ext ⟨i, a⟩ ⟨k, b⟩
  rw [matrix_sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, blockProj_transpose]
  by_cases hik : i = k
  · subst hik
    rw [blockScale_def, ← blockDiagonal'_mul, blockDiagonal'_apply_eq, Algebra.smul_mul_assoc,
      Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    symm
    rw [Finset.sum_eq_single i]
    · rw [blockProj_def, ← blockDiagonal'_mul, ← blockDiagonal'_mul, blockDiagonal'_apply_eq]
      simp
    · intro j _ hij
      have h0 : (blockProj nΔ j * blockDiagonal' B * blockProj nΔ j) ⟨i, a⟩ ⟨i, b⟩ = 0 := by
        rw [blockProj_def, ← blockDiagonal'_mul, ← blockDiagonal'_mul, blockDiagonal'_apply_eq]
        simp [hij.symm]
      rw [h0, mul_zero]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  · have hrhs : (blockScale nΔ σ * blockDiagonal' B) ⟨i, a⟩ ⟨k, b⟩ = 0 := by
      rw [blockScale_def, ← blockDiagonal'_mul]
      simp [Matrix.blockDiagonal'_apply, hik]
    rw [hrhs]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h0 : (blockProj nΔ j * blockDiagonal' B * blockProj nΔ j) ⟨i, a⟩ ⟨k, b⟩ = 0 := by
      rw [blockProj_def, ← blockDiagonal'_mul, ← blockDiagonal'_mul]
      simp [Matrix.blockDiagonal'_apply, hik]
    rw [h0, mul_zero]

theorem sum_smul_blockProj_mul_self (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (σ : Fin δ → ℝ) :
    ∑ j : Fin δ, σ j • ((blockProj nΔ j)ᵀ * blockProj nΔ j) = blockScale nΔ σ := by
  have h := (isBlockDiag_one nΔ).sum_smul_blockProj_mul_blockProj σ
  simpa only [Matrix.mul_one] using h

/-- Coordinate-wise inverse-scaled vector `v` with
`(v)_(i,a) = if τ i = 0 then 0 else (τ i)⁻¹ * x_(i,a)`. -/
def blockInvScaleVec (nΔ : Fin δ → Type*) (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) :
    (Σ i, nΔ i) → ℝ :=
  fun ⟨i, a⟩ ↦ if τ i = 0 then 0 else (τ i)⁻¹ * x ⟨i, a⟩

/-- Definitional evaluation of `Papers.«arxiv-2204.02134».blockInvScaleVec`. -/
@[simp, grind =]
lemma blockInvScaleVec_apply (nΔ : Fin δ → Type*) (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ)
    (i : Fin δ) (a : nΔ i) :
    blockInvScaleVec nΔ τ x ⟨i, a⟩ = if τ i = 0 then 0 else (τ i)⁻¹ * x ⟨i, a⟩ :=
  rfl

theorem blockScale_mulVec_apply (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ)
    (j : Fin δ) (a : nΔ j) :
    (blockScale nΔ τ *ᵥ x) ⟨j, a⟩ = τ j * x ⟨j, a⟩ := by
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      rw [blockScale_apply_same, Matrix.one_apply_ne hb.symm, mul_zero, zero_mul]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [blockScale_apply_ne nΔ τ hk.symm, zero_mul]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

theorem blockScale_mul_apply (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ)
    (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) (i : Fin δ) (a : nΔ i)
    (k : Fin δ) (b : nΔ k) :
    (blockScale nΔ τ * M) ⟨i, a⟩ ⟨k, b⟩ = τ i * M ⟨i, a⟩ ⟨k, b⟩ := by
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · simp
    · intro c _ hc
      rw [blockScale_apply_same, Matrix.one_apply_ne hc.symm, mul_zero, zero_mul]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro j _ hj
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [blockScale_apply_ne nΔ τ hj.symm, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

theorem mul_blockScale_apply (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ)
    (τ : Fin δ → ℝ) (i : Fin δ) (a : nΔ i) (k : Fin δ) (b : nΔ k) :
    (M * blockScale nΔ τ) ⟨i, a⟩ ⟨k, b⟩ = M ⟨i, a⟩ ⟨k, b⟩ * τ k := by
  rw [Matrix.mul_apply, ← Finset.univ_sigma_univ, Finset.sum_sigma, Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single b]
    · simp [mul_comm]
    · intro c _ hc
      rw [blockScale_apply_same, Matrix.one_apply_ne hc, mul_zero, mul_zero]
    · intro hb
      exact False.elim (hb (Finset.mem_univ b))
  · intro j _ hj
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rw [blockScale_apply_ne nΔ τ hj, mul_zero]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

theorem blockScale_mul_comm_comp {nΔ : Fin δ → Type*}
    [∀ i, Fintype (nΔ i)] [∀ i, DecidableEq (nΔ i)]
    {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ} {τ : Fin δ → ℝ}
    (hcomm : blockScale nΔ τ * M = M * blockScale nΔ τ) (f : ℝ → ℝ) :
    blockScale nΔ (f ∘ τ) * M = M * blockScale nΔ (f ∘ τ) := by
  ext ⟨i, a⟩ ⟨k, b⟩
  rw [blockScale_mul_apply, mul_blockScale_apply]
  by_cases h0 : M ⟨i, a⟩ ⟨k, b⟩ = 0
  · simp [h0]
  · have hik := congrFun (congrFun hcomm ⟨i, a⟩) ⟨k, b⟩
    rw [blockScale_mul_apply, mul_blockScale_apply, mul_comm (M ⟨i, a⟩ ⟨k, b⟩)] at hik
    have hτ : τ i = τ k := mul_right_cancel₀ h0 hik
    simp [hτ, mul_comm]

/-- Applying `blockScale nΔ τ` to `blockInvScaleVec nΔ τ x` recovers `x` on every block `i` where
`τ i ≠ 0` and gives `0` where `τ i = 0`. -/
lemma blockScale_mulVec_blockInvScaleVec (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) (i : Fin δ) (a : nΔ i) :
    (blockScale nΔ τ *ᵥ blockInvScaleVec nΔ τ x) ⟨i, a⟩ =
      if τ i = 0 then 0 else x ⟨i, a⟩ := by
  simp only [mulVec, dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single a]
    · rw [blockScale_apply_same, Matrix.one_apply_eq, mul_one, blockInvScaleVec_apply]
      by_cases h0 : τ i = 0
      · simp [h0]
      · simp [h0]
    · intro b _ hb
      rw [blockScale_apply_same, Matrix.one_apply_ne hb.symm, mul_zero, zero_mul]
    · intro ha
      exact False.elim (ha (Finset.mem_univ a))
  · intro k _ hk
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [blockScale_apply_ne nΔ τ hk.symm, zero_mul]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma blockProj_mulVec_blockInvScaleVec {nΔ : Fin δ → Type*} [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) (j : Fin δ) :
    blockProj nΔ j *ᵥ blockInvScaleVec nΔ τ x =
      (if τ j = 0 then (0 : ℝ) else (τ j)⁻¹) • (blockProj nΔ j *ᵥ x) := by
  ext ⟨i, a⟩
  simp only [Pi.smul_apply, smul_eq_mul, blockProj_mulVec, blockInvScaleVec_apply]
  by_cases hij : i = j
  · subst hij
    by_cases h0 : τ i = 0 <;> simp [h0]
  · simp [hij]

private lemma dotProduct_transpose_mul_mul_mulVec {nΔ : Fin δ → Type*} [∀ i, Fintype (nΔ i)]
    (P M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) (u v : (Σ i, nΔ i) → ℝ) :
    u ⬝ᵥ (Pᵀ * M * P) *ᵥ v = (P *ᵥ u) ⬝ᵥ M *ᵥ (P *ᵥ v) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- Block quadratic form identity for `blockScale nΔ τ * M` when `M` is block-diagonal. -/
theorem IsBlockDiag.dotProduct_blockScale_mul_mulVec {nΔ : Fin δ → Type*} [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ}
    (hM : IsBlockDiag nΔ M) (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) :
    x ⬝ᵥ (blockScale nΔ τ * M) *ᵥ x =
      ∑ j : Fin δ, τ j * (x ⬝ᵥ ((blockProj nΔ j)ᵀ * M * blockProj nΔ j) *ᵥ x) := by
  rw [← hM.sum_smul_blockProj_mul_blockProj τ]
  simp only [sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Block quadratic form identity for `blockScale nΔ τ`. -/
theorem dotProduct_blockScale_mulVec (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) :
    x ⬝ᵥ blockScale nΔ τ *ᵥ x =
      ∑ j : Fin δ, τ j * (x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ x) := by
  have h := (isBlockDiag_one nΔ).dotProduct_blockScale_mul_mulVec τ x
  simpa only [Matrix.mul_one] using h

/-- Block-partitioned dot-product identity along coordinate projections `blockProj nΔ j`. -/
theorem dotProduct_eq_sum_blockProj (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (x y : (Σ i, nΔ i) → ℝ) :
    x ⬝ᵥ y = ∑ j : Fin δ, x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ y := by
  have hterm :
      ∀ j : Fin δ,
        x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ y =
          ∑ a : nΔ j, x ⟨j, a⟩ * y ⟨j, a⟩ := by
    intro j
    have h1 : (blockProj nΔ j)ᵀ * blockProj nΔ j =
        (blockProj nΔ j)ᵀ * 1 * blockProj nΔ j := by
      rw [Matrix.mul_one]
    rw [h1, dotProduct_transpose_mul_mul_mulVec, one_mulVec]
    simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma, blockProj_mulVec]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [hij]
    · intro hj
      exact False.elim (hj (Finset.mem_univ j))
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp only [dotProduct, ← Finset.univ_sigma_univ, Finset.sum_sigma]

/-- Block quadratic form evaluation on `blockInvScaleVec nΔ τ x` for block-diagonal `M`. -/
theorem IsBlockDiag.dotProduct_blockScale_mul_blockInvScaleVec {nΔ : Fin δ → Type*}
    [∀ i, Fintype (nΔ i)] [∀ i, DecidableEq (nΔ i)] {M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ}
    (hM : IsBlockDiag nΔ M) (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) :
    blockInvScaleVec nΔ τ x ⬝ᵥ (blockScale nΔ τ * M) *ᵥ blockInvScaleVec nΔ τ x =
      ∑ j : Fin δ,
        if τ j = 0 then 0 else (τ j)⁻¹ * (x ⬝ᵥ ((blockProj nΔ j)ᵀ * M * blockProj nΔ j) *ᵥ x) := by
  rw [hM.dotProduct_blockScale_mul_mulVec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec,
    blockProj_mulVec_blockInvScaleVec]
  by_cases h0 : τ j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp [h0]

/-- Block quadratic form evaluation on `blockInvScaleVec nΔ τ x` for `M = 1`. -/
theorem dotProduct_blockScale_blockInvScaleVec (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) (x : (Σ i, nΔ i) → ℝ) :
    blockInvScaleVec nΔ τ x ⬝ᵥ blockScale nΔ τ *ᵥ blockInvScaleVec nΔ τ x =
      ∑ j : Fin δ,
        if τ j = 0 then 0 else (τ j)⁻¹ * (x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ x) := by
  have h := (isBlockDiag_one nΔ).dotProduct_blockScale_mul_blockInvScaleVec τ x
  simpa only [Matrix.mul_one] using h

/-- Dot product `blockInvScaleVec nΔ τ x ⬝ᵥ y` partitioned by blocks. -/
theorem dotProduct_blockInvScaleVec_left (nΔ : Fin δ → Type*) [∀ i, Fintype (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) (x y : (Σ i, nΔ i) → ℝ) :
    blockInvScaleVec nΔ τ x ⬝ᵥ y =
      ∑ j : Fin δ,
        if τ j = 0 then 0 else (τ j)⁻¹ * (x ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ y) := by
  rw [dotProduct_eq_sum_blockProj]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : (blockProj nΔ j)ᵀ * blockProj nΔ j = (blockProj nΔ j)ᵀ * 1 * blockProj nΔ j := by
    rw [Matrix.mul_one]
  rw [h1, dotProduct_transpose_mul_mul_mulVec, dotProduct_transpose_mul_mul_mulVec,
    blockProj_mulVec_blockInvScaleVec]
  simp_rw [one_mulVec]
  by_cases h0 : τ j = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, smul_dotProduct, smul_eq_mul]

theorem posDef_blockDiagonal' {nΔ : Fin δ → Type*} [∀ i, Finite (nΔ i)]
    {B : ∀ i : Fin δ, Matrix (nΔ i) (nΔ i) ℝ} (hB : ∀ i, (B i).PosDef) :
    (blockDiagonal' B).PosDef := by
  classical
  let _ : ∀ i, Fintype (nΔ i) := fun i ↦ Fintype.ofFinite (nΔ i)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [isHermitian_iff_isSymm, IsSymm, blockDiagonal'_transpose]
    congr 1
    ext i a b
    exact (posDef_isSymm (hB i)).apply a b
  · have hex : ∃ i : Fin δ, (fun a ↦ x ⟨i, a⟩) ≠ 0 := by
      by_contra! hall
      apply hx
      ext ⟨i, a⟩
      exact congrFun (hall i) a
    obtain ⟨i₀, hi₀⟩ := hex
    have hquad :
        star x ⬝ᵥ blockDiagonal' B *ᵥ x =
          ∑ i : Fin δ, star (fun a ↦ x ⟨i, a⟩) ⬝ᵥ B i *ᵥ (fun a ↦ x ⟨i, a⟩) := by
      simp only [star_trivial, dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hik
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Matrix.blockDiagonal'_apply, hik.symm]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hquad]
    refine Finset.sum_pos' (fun i _ ↦ (hB i).posSemidef.dotProduct_mulVec_nonneg _)
      ⟨i₀, Finset.mem_univ i₀, (hB i₀).dotProduct_mulVec_pos hi₀⟩

theorem blockScale_posDef_iff (nΔ : Fin δ → Type*) [∀ i, Finite (nΔ i)]
    [∀ i, DecidableEq (nΔ i)] [∀ i, Nonempty (nΔ i)] {τ : Fin δ → ℝ} :
    (blockScale nΔ τ).PosDef ↔ ∀ i, 0 < τ i := by
  classical
  let _ : ∀ i, Fintype (nΔ i) := fun i ↦ Fintype.ofFinite (nΔ i)
  constructor
  · intro hτ i
    obtain ⟨a₀⟩ := ‹∀ i, Nonempty (nΔ i)› i
    let x : (Σ k, nΔ k) → ℝ := fun p ↦
      if h : p.1 = i then if h ▸ p.2 = a₀ then 1 else 0 else 0
    have hx : x ≠ 0 := by
      intro h0
      have h1 := congrFun h0 ⟨i, a₀⟩
      simp [x] at h1
    have hpos := hτ.dotProduct_mulVec_pos hx
    have hval : star x ⬝ᵥ blockScale nΔ τ *ᵥ x = τ i := by
      simp only [star_trivial, dotProduct, mulVec, ← Finset.univ_sigma_univ, Finset.sum_sigma]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single a₀]
        · rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single a₀]
            · simp [x]
            · intro b _ hb
              have hxb : x ⟨i, b⟩ = 0 := by simp [x, hb]
              rw [hxb, mul_zero]
            · intro ha
              exact False.elim (ha (Finset.mem_univ a₀))
          · intro k _ hk
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            have hxk : x ⟨k, b⟩ = 0 := by simp [x, hk]
            rw [hxk, mul_zero]
          · intro hi
            exact False.elim (hi (Finset.mem_univ i))
        · intro a _ ha
          have hxa : x ⟨i, a⟩ = 0 := by simp [x, ha]
          rw [hxa, zero_mul]
        · intro ha
          exact False.elim (ha (Finset.mem_univ a₀))
      · intro k _ hk
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hxk : x ⟨k, a⟩ = 0 := by simp [x, hk]
        rw [hxk, zero_mul]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hval] at hpos
  · intro hτ
    rw [blockScale_def]
    exact posDef_blockDiagonal' fun i ↦ PosDef.one.smul (hτ i)

theorem blockScale_mulVec_blockInvScaleVec_eq_self (nΔ : Fin δ → Type*)
    [∀ i, Fintype (nΔ i)] [∀ i, DecidableEq (nΔ i)]
    {τ : Fin δ → ℝ} (hτ : ∀ i, 0 < τ i) (x : (Σ i, nΔ i) → ℝ) :
    blockScale nΔ τ *ᵥ blockInvScaleVec nΔ τ x = x := by
  ext ⟨i, a⟩
  rw [blockScale_mulVec_blockInvScaleVec]
  simp [(hτ i).ne']

theorem dotProduct_mulVec_blockInvScaleVec_eq_sum (nΔ : Fin δ → Type*)
    [∀ i, Fintype (nΔ i)] [∀ i, DecidableEq (nΔ i)]
    (τ : Fin δ → ℝ) (M : Matrix (Σ i, nΔ i) (Σ i, nΔ i) ℝ) (p : (Σ i, nΔ i) → ℝ) :
    blockInvScaleVec nΔ τ p ⬝ᵥ M *ᵥ p =
      ∑ j : Fin δ,
        if τ j = 0 then 0 else (τ j)⁻¹ * (p ⬝ᵥ ((blockProj nΔ j)ᵀ * blockProj nΔ j) *ᵥ (M *ᵥ p)) :=
  dotProduct_blockInvScaleVec_left nΔ τ p (M *ᵥ p)

theorem blockScale_isHermitian (nΔ : Fin δ → Type*) [∀ i, DecidableEq (nΔ i)] (τ : Fin δ → ℝ) :
    (blockScale nΔ τ).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact blockScale_transpose nΔ τ

end BlockPartition

/-! ### Symmetric Diagonal-Dominance Loewner Criteria -/

section DiagDominance

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma two_mul_dotProduct_mulVec_le {M : Matrix n n ℝ} (hM : M.IsSymm) (x : n → ℝ) :
    2 * (x ⬝ᵥ M *ᵥ x) ≤
      ∑ i : n, (2 * M i i + 2 * ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
  have hexpand :
      2 * (x ⬝ᵥ M *ᵥ x) =
        ∑ i : n, 2 * M i i * x i ^ 2 +
          ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * M i j * x i * x j := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    have hsplit :
        ∀ i : n,
          ∑ j : n, 2 * (x i * (M i j * x j)) =
            2 * M i i * x i ^ 2 + ∑ j ∈ Finset.univ.erase i, 2 * M i j * x i * x j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hpair :
      ∀ i : n, ∀ j ∈ Finset.univ.erase i,
        2 * M i j * x i * x j ≤ |M i j| * x i ^ 2 + |M j i| * x j ^ 2 := by
    intro i j _
    have hsym : |M j i| = |M i j| := by rw [hM.apply j i]
    rw [hsym]
    have hsq : 0 ≤ (x i - x j) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x i + x j) ^ 2 := sq_nonneg _
    rcases le_total 0 (M i j) with hm | hm
    · rw [abs_of_nonneg hm]
      nlinarith
    · rw [abs_of_nonpos hm]
      nlinarith
  have hsum_bound :
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * M i j * x i * x j ≤
        ∑ i : n, (2 * ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
    calc
      ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * M i j * x i * x j
          ≤ ∑ i : n, ∑ j ∈ Finset.univ.erase i, (|M i j| * x i ^ 2 + |M j i| * x j ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ hpair i j hj
      _ = ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| * x i ^ 2 +
            ∑ i : n, ∑ j ∈ Finset.univ.erase i, |M j i| * x j ^ 2 := by
            simp only [Finset.sum_add_distrib]
      _ = ∑ i : n, (∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 +
            ∑ j : n, (∑ i ∈ Finset.univ.erase j, |M j i|) * x j ^ 2 := by
            congr 1
            · refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
            · rw [Finset.sum_comm']
              · refine Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
              · intro i j
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                tauto
      _ = ∑ i : n, (2 * ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
  rw [hexpand]
  calc
    ∑ i : n, 2 * M i i * x i ^ 2 +
        ∑ i : n, ∑ j ∈ Finset.univ.erase i, 2 * M i j * x i * x j
        ≤ ∑ i : n, 2 * M i i * x i ^ 2 +
            ∑ i : n, (2 * ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
          gcongr
    _ = ∑ i : n, (2 * M i i + 2 * ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- A symmetric real matrix with nonpositive row diagonal-plus-off-diagonal-abs sums is negative
semidefinite (`M ≤ 0`). -/
theorem le_zero_of_diag_dom {M : Matrix n n ℝ} (hSymm : M.IsSymm)
    (hdom : ∀ i : n, M i i + ∑ j ∈ Finset.univ.erase i, |M i j| ≤ 0) :
    M ≤ 0 := by
  rw [le_zero_iff_isSymm_and_forall_dotProduct_nonpos]
  refine ⟨hSymm, fun x ↦ ?_⟩
  have h2 := two_mul_dotProduct_mulVec_le hSymm x
  have hsum :
      ∑ i : n, (2 * M i i + 2 * ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hi : 2 * M i i + 2 * ∑ j ∈ Finset.univ.erase i, |M i j| ≤ 0 := by linarith [hdom i]
    exact mul_nonpos_of_nonpos_of_nonneg hi (sq_nonneg _)
  linarith

/-- A symmetric real matrix with strictly positive diagonal dominance is positive definite. -/
theorem posDef_of_diag_dom {M : Matrix n n ℝ} (hSymm : M.IsSymm)
    (hdom : ∀ i : n, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.PosDef := by
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨hSymm, fun x hx ↦ ?_⟩
  have hneg : (-M).IsSymm := hSymm.neg
  have h2 := two_mul_dotProduct_mulVec_le hneg x
  have hrew :
      (∑ i : n, (2 * (-M) i i + 2 * ∑ j ∈ Finset.univ.erase i, |(-M) i j|) * x i ^ 2) =
        -(2 * ∑ i : n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.neg_apply]
    have habs : ∑ j ∈ Finset.univ.erase i, |(-M) i j| = ∑ j ∈ Finset.univ.erase i, |M i j| :=
      Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.neg_apply, abs_neg]
    rw [habs]
    ring
  have hquad : x ⬝ᵥ (-M) *ᵥ x = -(x ⬝ᵥ M *ᵥ x) := by
    simp only [neg_mulVec, dotProduct_neg]
  rw [hquad, hrew] at h2
  have hex : ∃ i₀ : n, x i₀ ≠ 0 := by
    by_contra! hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos : 0 < ∑ i : n, (M i i - ∑ j ∈ Finset.univ.erase i, |M i j|) * x i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (le_of_lt (hdom i))) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_ne_zero hi₀)⟩
  simp only [star_trivial]
  linarith

end DiagDominance

end Papers.arxiv_2204_02134
