module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rajendra Bhatia and Rajesh Sharma, "Eigenvalues and Diagonal Elements", arXiv:2205.02756
(2022-04-03), https://arxiv.org/abs/2205.02756. Original paper copyright (c) 2022 Rajendra Bhatia
and Rajesh Sharma, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Papers.arxiv_2205_02756.Defs
public import Papers.arxiv_2205_02756.Majorization
public import Papers.arxiv_2205_02756.SpectralTools

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Main Results: Theorems 1 and 2 of Bhatia–Sharma (`arXiv:2205.02756`)

This module formalizes the main theorems, proofs, and corollaries of Rajendra Bhatia and Rajesh
Sharma, *Eigenvalues and Diagonal Elements* (`arXiv:2205.02756`), scoped strictly inside
`namespace Papers.arxiv_2205_02756`:

- **Leading $3 \times 3$ Weyl estimate and determinant criterion (`Equations (8)`–`(9)`)**:
  Weyl's estimate for the leading $3 \times 3$ block
  (`eigenvaluesInc_leadingThree_le_offDiagPart_add`), the general determinant criterion
  $\det M_3 \ge 0 \implies \lambda_2(A) \le a_3$
  (`eigenvaluesInc_one_le_sortedDiag_two_of_submatrix_det_nonneg`), and an explicit $3 \times 3$
  witness outside $\mathcal{P} \cup \mathcal{I}$ satisfying $\det M_3 \ge 0$ and $\lambda_2 \le a_3$
  (`exists_not_P_not_I_det_nonneg_eigenvaluesInc_one_le_sortedDiag_two`).
- **Theorem 1 (`Equations (3)` and `(4)`)**:
  - For any $n \times n$ Hermitian matrix ($n \ge 3$) in $\mathcal{P}$ (over any `RCLike 𝕜`) or
    $\mathcal{I}$ (over `ℂ`), $\lambda_2 \le a_3$ (`theorem_one_upper`), including specializations
    to real symmetric entrywise nonnegative matrices (`[3]`), weighted signless Laplacians (`[1]`),
    and canonical unweighted graph signless Laplacians (`G.signlessLapMatrix ℝ`).
  - For $A \in \mathcal{I}$ ($n \ge 3$), $\lambda_{n-1} \ge a_{n-2}$ (`theorem_one_lower`),
    combined with `theorem_one_upper` in `theorem_one`.
- **Skew-symmetry of $i M_r$, $\pm$ eigenvalue pairing, and `Equation (10)`**: for any $r \times r$
  zero-diagonal matrix $M_r \in \mathcal{I}$, $i M_r$ is a real skew-symmetric matrix
  (`re_I_smul_isSkewSymm`), the eigenvalues of $M_r$ occur in $\pm$ pairs (conjugate imaginary
  eigenvector pairs for $i M_r$), and $\lambda_k(M_r) \le 0$ for $1 \le k \le \lceil r / 2 \rceil$
  (`eigenvaluesInc_nonpos_of_zeroDiag_pureImag`,
  `eigenvaluesInc_nonpos_of_zeroDiag_pureImag_oneBased`).
- **Theorem 2 (`Equation (5)`)**: for any $n \times n$ complex Hermitian matrix $A \in \mathcal{I}$
  and $1 \le k \le \lceil n / 2 \rceil$,
  $\lambda_k \le a_{2k-1}$ and $\lambda_{n-k+1} \ge a_{n-2k+2}$
  (`IsHermitianPureImagOffDiag.eigenvaluesInc_le_sortedDiag_two_mul`, `theorem_two`).
- **Intended-domain non-vacuity checks**: explicit non-degenerate examples in $\mathcal{I}$ and
  $\mathcal{P}$ (weighted signless Laplacian), including boundary witnesses for `theorem_two` at
  $k = \lceil n / 2 \rceil$ for even $n = 4, k = 2$ and odd $n = 5, k = 3$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_02756

open Finset Matrix
open scoped BigOperators Matrix

/-! ### Leading 3 × 3 Estimate (`Equation (9)`) and Determinant Criterion -/

section LeadingThreeCriterion

variable {𝕜 n : Type*} [RCLike 𝕜]

private lemma eigenvaluesInc_diagPart_eq_sortedDiag [Fintype n] [DecidableEq n]
    (A : Matrix n n 𝕜) (i : Fin (Fintype.card n)) :
    (isHermitian_diagPart A).eigenvaluesInc i = sortedDiag A i := by
  obtain ⟨e, he⟩ := exists_equiv_submatrix_sortedDiag A
  let D' : Matrix (Fin (Fintype.card n)) (Fin (Fintype.card n)) 𝕜 :=
    diagonal fun j ↦ (sortedDiag A j : 𝕜)
  have hsub : (diagPart A).submatrix e e = D' := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.submatrix_apply, diagPart_apply_self, D', Matrix.diagonal_apply_eq]
      exact congrArg (fun r : ℝ ↦ (r : 𝕜)) (he a)
    · simp [D', Matrix.submatrix_apply, Matrix.diagonal_apply_ne _ hab,
        diagPart_apply_ne A (e.injective.ne hab)]
  have hreidx : (diagPart A).submatrix e e = (diagPart A).reindex e.symm e.symm := by
    ext a b; simp [Matrix.reindex_apply]
  have hD' : D'.IsHermitian := isHermitian_diagonal_of_self_adjoint _ (by ext j; simp)
  rw [show (isHermitian_diagPart A).eigenvaluesInc i =
      (isHermitian_diagPart A).eigenvaluesInc
        (Fin.cast (Fintype.card_congr e.symm).symm (Fin.cast (Fintype.card_fin _).symm i)) from
      congrArg _ (Fin.ext rfl),
    ← (isHermitian_diagPart A).eigenvaluesInc_reindex e.symm,
    IsHermitian.eigenvaluesInc_congr hreidx.symm ((isHermitian_diagPart A).reindex e.symm)
      ((isHermitian_diagPart A).submatrix e),
    IsHermitian.eigenvaluesInc_congr hsub ((isHermitian_diagPart A).submatrix e) hD',
    hD'.eigenvaluesInc_diagonal (sortedDiag_mono A)]
  exact congrArg (sortedDiag A) (Fin.ext rfl)

/-- **Leading $3 \times 3$ Weyl estimate** (`Equation (9)`): for a Hermitian matrix `A` on
`Fin (m + 3)` with nondecreasing real diagonal parts, decomposing `A₃ = D₃ + M₃` yields
$\lambda_2(A_3) \le \lambda_2(M_3) + a_3$. -/
theorem eigenvaluesInc_leadingThree_le_offDiagPart_add {m : ℕ}
    {A : Matrix (Fin (m + 3)) (Fin (m + 3)) 𝕜} (hA : A.IsHermitian)
    (hmono : Monotone fun i ↦ RCLike.re (A i i)) :
    (hA.submatrix (Fin.castLEEmb (by omega : 3 ≤ m + 3))).eigenvaluesInc ⟨1, by decide⟩ ≤
      (isHermitian_offDiagPart
          (hA.submatrix (Fin.castLEEmb (by omega : 3 ≤ m + 3)))).eigenvaluesInc
          ⟨1, by decide⟩ +
        sortedDiag A ⟨2, by rw [Fintype.card_fin]; omega⟩ := by
  let f : Fin 3 ↪ Fin (m + 3) := Fin.castLEEmb (by omega)
  let A₃ := A.submatrix f f
  have hA₃ : A₃.IsHermitian := hA.submatrix f
  have hD₃ : (diagPart A₃).IsHermitian := isHermitian_diagPart A₃
  have hweyl := eigenvaluesInc_add_le (isHermitian_offDiagPart hA₃) hD₃ ⟨1, by decide⟩
  rw [IsHermitian.eigenvaluesInc_congr (offDiagPart_add_diagPart A₃)
    ((isHermitian_offDiagPart hA₃).add hD₃) hA₃] at hweyl
  have hlast : hD₃.eigenvaluesInc
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      sortedDiag A ⟨2, by rw [Fintype.card_fin]; omega⟩ := by
    rw [eigenvaluesInc_diagPart_eq_sortedDiag]
    have hmono₃ : Monotone fun i : Fin 3 ↦ RCLike.re (A₃ i i) := fun a b hab ↦ hmono hab
    rw [sortedDiag_eq_of_monotone hmono₃]
    have hA2 : sortedDiag A ⟨2, by rw [Fintype.card_fin]; omega⟩ =
        RCLike.re (A ⟨2, by omega⟩ ⟨2, by omega⟩) := by
      simpa using sortedDiag_eq_of_monotone hmono ⟨2, by rw [Fintype.card_fin]; omega⟩
    rw [hA2]
    rfl
  rwa [hlast] at hweyl

/-- **General $\det M_3 \ge 0$ criterion**: if a Hermitian matrix `A` ($n \ge 3$) admits a
$3 \times 3$ principal submatrix `A.submatrix e e` whose diagonal entries are at most $a_3$ and
whose off-diagonal part `offDiagPart (A.submatrix e e)` satisfies $\mathrm{Re}(\det M_3) \ge 0$,
then $\lambda_2(A) \le a_3$. -/
theorem eigenvaluesInc_one_le_sortedDiag_two_of_submatrix_det_nonneg
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    (hn : 3 ≤ Fintype.card n) (e : Fin 3 ↪ n)
    (hediag : ∀ i : Fin 3, RCLike.re (A (e i) (e i)) ≤ sortedDiag A ⟨2, hn⟩)
    (hdet : 0 ≤ RCLike.re (offDiagPart (A.submatrix e e)).det) :
    hA.eigenvaluesInc ⟨1, by omega⟩ ≤ sortedDiag A ⟨2, hn⟩ := by
  let A₃ := A.submatrix e e
  have hA₃ : A₃.IsHermitian := hA.submatrix e
  have hM₃ : (offDiagPart A₃).IsHermitian := isHermitian_offDiagPart hA₃
  have hD₃ : (diagPart A₃).IsHermitian := isHermitian_diagPart A₃
  have hinter : hA.eigenvaluesInc ⟨1, by omega⟩ ≤ hA₃.eigenvaluesInc ⟨1, by decide⟩ := by
    have hsub := eigenvaluesInc_le_submatrix hA e ⟨1, by decide⟩
    exact (le_of_eq (congrArg hA.eigenvaluesInc (Fin.ext rfl))).trans hsub
  have hweyl := eigenvaluesInc_add_le hM₃ hD₃ ⟨1, by decide⟩
  rw [IsHermitian.eigenvaluesInc_congr (offDiagPart_add_diagPart A₃) (hM₃.add hD₃) hA₃] at hweyl
  have htr : (offDiagPart A₃).trace = 0 := by
    rw [Matrix.trace_fin_three, offDiagPart_apply_self hA₃ 0, offDiagPart_apply_self hA₃ 1,
      offDiagPart_apply_self hA₃ 2, add_zero, add_zero]
  have hm_nonpos : hM₃.eigenvaluesInc ⟨1, by decide⟩ ≤ 0 :=
    eigenvaluesInc_one_le_zero_of_fin_three hM₃ htr hdet
  have hd_le : hD₃.eigenvaluesInc
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      sortedDiag A ⟨2, hn⟩ := by
    rw [eigenvaluesInc_diagPart_eq_sortedDiag, sortedDiag_last]
    exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hediag i
  linarith

/-- Any square matrix of order at least 3 admits a $3 \times 3$ principal submatrix realizing its
three smallest diagonal entries `a₁, a₂, a₃`. -/
theorem exists_embedding_sortedDiag_three [Fintype n] (A : Matrix n n 𝕜)
    (hn : 3 ≤ Fintype.card n) :
    ∃ e : Fin 3 ↪ n, ∀ i : Fin 3,
      RCLike.re (A (e i) (e i)) = sortedDiag A ⟨i.1, lt_of_lt_of_le i.isLt hn⟩ := by
  obtain ⟨φ, hφ⟩ := exists_equiv_submatrix_sortedDiag A
  refine ⟨(Fin.castLEEmb hn).trans φ.toEmbedding, fun i ↦ ?_⟩
  have hidx : Fin.castLE hn i = ⟨i.1, lt_of_lt_of_le i.isLt hn⟩ := rfl
  rw [← hidx]
  exact hφ (Fin.castLE hn i)

/-- **Witness outside $\mathcal{P} \cup \mathcal{I}$**: there exists a $3 \times 3$ complex
Hermitian matrix `A` lying in neither $\mathcal{P}$ nor $\mathcal{I}$ whose off-diagonal part has
nonnegative determinant ($\det M_3 = 2 \ge 0$), and which accordingly satisfies $\lambda_2 \le a_3$.
-/
theorem exists_not_P_not_I_det_nonneg_eigenvaluesInc_one_le_sortedDiag_two :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.IsHermitian),
      ¬IsHermitianNonnegOffDiag A ∧ ¬IsHermitianPureImagOffDiag A ∧
      0 ≤ (offDiagPart A).det.re ∧
      hA.eigenvaluesInc ⟨1, by decide⟩ ≤ sortedDiag A ⟨2, by decide⟩ := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => 1
    | 0, 2 => Complex.I
    | 1, 2 => Complex.I
    | 2, 0 => -Complex.I
    | 2, 1 => -Complex.I
    | _, _ => 0
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnotP : ¬IsHermitianNonnegOffDiag A := fun hP ↦ by
    have him := ((hasNonnegOffDiag_complex_iff A).mp
      ((isHermitianNonnegOffDiag_iff A).mp hP).2 (by decide : (0 : Fin 3) ≠ 2)).1
    simp [A] at him
  have hnotI : ¬IsHermitianPureImagOffDiag A := fun hI ↦ by
    have hre := (hasPureImagOffDiag_iff A).mp
      ((isHermitianPureImagOffDiag_iff A).mp hI).2 (by decide : (0 : Fin 3) ≠ 1)
    simp [A] at hre
  have hdet : 0 ≤ (offDiagPart A).det.re := by
    have hdiag : ∀ i : Fin 3, offDiagPart A i i = 0 := offDiagPart_apply_self hA
    rw [det_fin_three_of_isHermitian_zeroDiag (isHermitian_offDiagPart hA) hdiag]
    simp [A]
  have heig : hA.eigenvaluesInc ⟨1, by decide⟩ ≤ sortedDiag A ⟨2, by decide⟩ := by
    refine eigenvaluesInc_one_le_sortedDiag_two_of_submatrix_det_nonneg hA (by decide)
      (Function.Embedding.refl _) (fun i ↦ ?_) ?_
    · have hz : (A i i).re = 0 := by fin_cases i <;> simp [A]
      have hdiag2 : sortedDiag A ⟨2, by decide⟩ = 0 := by
        have hcongr := sortedDiag_congr (A := A) (B := 0) fun k ↦ by fin_cases k <;> simp [A]
        rw [hcongr, sortedDiag_eq_of_monotone (fun _ _ _ ↦ le_rfl)]
        simp
      rw [Function.Embedding.refl_apply, RCLike.re_to_complex, hz, hdiag2]
    · rw [show A.submatrix (Function.Embedding.refl (Fin 3)) (Function.Embedding.refl (Fin 3)) =
        A from rfl]
      simpa using hdet
  exact ⟨A, hA, hnotP, hnotI, hdet, heig⟩

end LeadingThreeCriterion

/-! ### Theorem 1 (`Equations (3)` and `(4)`) and Graph/Real-Symmetric Corollaries -/

section TheoremOne

/-- **Second-smallest eigenvalue bound for $\mathcal{P}$** (general `RCLike 𝕜`): if
`A : Matrix n n 𝕜` is Hermitian with nonnegative real off-diagonal entries and `3 ≤ Fintype.card n`,
then $\lambda_2 \le a_3$. -/
theorem IsHermitianNonnegOffDiag.eigenvaluesInc_one_le_sortedDiag_two {𝕜 n : Type*} [RCLike 𝕜]
    [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜} (hA : IsHermitianNonnegOffDiag A)
    (hn : 3 ≤ Fintype.card n) :
    hA.isHermitian.eigenvaluesInc ⟨1, by omega⟩ ≤ sortedDiag A ⟨2, hn⟩ := by
  obtain ⟨e, he⟩ := exists_embedding_sortedDiag_three A hn
  have hA₃ := hA.submatrix e
  have hM₃ := isHermitian_offDiagPart hA₃.isHermitian
  have hdet : 0 ≤ RCLike.re (offDiagPart (A.submatrix e e)).det := by
    rw [det_fin_three_of_isHermitian_zeroDiag hM₃ (offDiagPart_apply_self hA₃.isHermitian),
      RCLike.ofReal_re]
    have hoff := (hasNonnegOffDiag_def _).mp hA₃.hasNonnegOffDiag.offDiagPart
    obtain ⟨hr01, hn01⟩ := hoff (by decide : (0 : Fin 3) ≠ 1)
    obtain ⟨hr12, hn12⟩ := hoff (by decide : (1 : Fin 3) ≠ 2)
    obtain ⟨hr02, hn02⟩ := hoff (by decide : (0 : Fin 3) ≠ 2)
    rw [← hr01, ← hr12, ← hr02, RCLike.star_def, RCLike.conj_ofReal]
    simp only [← RCLike.ofReal_mul, RCLike.ofReal_re]
    positivity
  refine eigenvaluesInc_one_le_sortedDiag_two_of_submatrix_det_nonneg
    hA.isHermitian hn e (fun i ↦ ?_) hdet
  rw [he i]
  exact sortedDiag_mono A (by simp only [Fin.le_def]; omega)

/-- **Second-smallest eigenvalue bound for $\mathcal{I}$**: if `A : Matrix n n ℂ` is Hermitian
with purely imaginary off-diagonal entries and `3 ≤ Fintype.card n`, then $\lambda_2 \le a_3$. -/
theorem IsHermitianPureImagOffDiag.eigenvaluesInc_one_le_sortedDiag_two {n : Type*}
    [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : IsHermitianPureImagOffDiag A)
    (hn : 3 ≤ Fintype.card n) :
    hA.isHermitian.eigenvaluesInc ⟨1, by omega⟩ ≤ sortedDiag A ⟨2, hn⟩ := by
  obtain ⟨e, he⟩ := exists_embedding_sortedDiag_three A hn
  have hA₃ := hA.submatrix e
  have hM₃ := isHermitian_offDiagPart hA₃.isHermitian
  have hdet : 0 ≤ RCLike.re (offDiagPart (A.submatrix e e)).det := by
    rw [det_fin_three_of_isHermitian_zeroDiag hM₃ (offDiagPart_apply_self hA₃.isHermitian),
      RCLike.ofReal_re]
    have hoff := (hasPureImagOffDiag_iff _).mp hA₃.hasPureImagOffDiag.offDiagPart
    have h01 : (offDiagPart (A.submatrix e e) 0 1).re = 0 := hoff (by decide : (0 : Fin 3) ≠ 1)
    have h12 : (offDiagPart (A.submatrix e e) 1 2).re = 0 := hoff (by decide : (1 : Fin 3) ≠ 2)
    have h02 : (offDiagPart (A.submatrix e e) 0 2).re = 0 := hoff (by decide : (0 : Fin 3) ≠ 2)
    have hz01 : offDiagPart (A.submatrix e e) 0 1 =
        Complex.I * ((offDiagPart (A.submatrix e e) 0 1).im : ℂ) :=
      Complex.ext (by rw [h01]; simp) (by simp)
    have hz12 : offDiagPart (A.submatrix e e) 1 2 =
        Complex.I * ((offDiagPart (A.submatrix e e) 1 2).im : ℂ) :=
      Complex.ext (by rw [h12]; simp) (by simp)
    have hz02 : offDiagPart (A.submatrix e e) 0 2 =
        Complex.I * ((offDiagPart (A.submatrix e e) 0 2).im : ℂ) :=
      Complex.ext (by rw [h02]; simp) (by simp)
    rw [hz01, hz12, hz02]
    simp [mul_assoc]
  refine eigenvaluesInc_one_le_sortedDiag_two_of_submatrix_det_nonneg
    hA.isHermitian hn e (fun i ↦ ?_) hdet
  rw [he i]
  exact sortedDiag_mono A (by simp only [Fin.le_def]; omega)

/-- **Second-smallest eigenvalue bound for $\mathcal{P} \cup \mathcal{I}$** (`Equation (3)`): if
`A : Matrix n n ℂ` is Hermitian with off-diagonal entries either all nonnegative real or all purely
imaginary, and `3 ≤ Fintype.card n`, then $\lambda_2 \le a_3$. -/
theorem theorem_one_upper {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hclass : HasNonnegOffDiag A ∨ HasPureImagOffDiag A)
    (hn : 3 ≤ Fintype.card n) :
    hA.eigenvaluesInc ⟨1, by omega⟩ ≤ sortedDiag A ⟨2, hn⟩ := by
  rcases hclass with hP | hI
  · exact IsHermitianNonnegOffDiag.eigenvaluesInc_one_le_sortedDiag_two
      ((isHermitianNonnegOffDiag_iff A).mpr ⟨hA, hP⟩) hn
  · exact IsHermitianPureImagOffDiag.eigenvaluesInc_one_le_sortedDiag_two
      ((isHermitianPureImagOffDiag_iff A).mpr ⟨hA, hI⟩) hn

/-- **Second-largest eigenvalue bound for $\mathcal{I}$** (`Equation (4)`): if `A : Matrix n n ℂ`
belongs to $\mathcal{I}$ and `3 ≤ Fintype.card n`, then $\lambda_{n-1} \ge a_{n-2}$. -/
theorem theorem_one_lower {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : IsHermitianPureImagOffDiag A) (hn : 3 ≤ Fintype.card n) :
    sortedDiag A ⟨Fintype.card n - 3, by omega⟩ ≤
      hA.isHermitian.eigenvaluesInc ⟨Fintype.card n - 2, by omega⟩ := by
  have hneg := hA.neg.eigenvaluesInc_one_le_sortedDiag_two hn
  have hr1 : (⟨1, by omega⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 2, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  have hr2 : (⟨2, hn⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 3, by omega⟩ := by
    ext; simp only [Fin.val_rev]
  rw [hA.isHermitian.eigenvaluesInc_neg, sortedDiag_neg, hr1, hr2, neg_le_neg_iff] at hneg
  exact hneg

/-- **Theorem 1** (`Equations (3)` and `(4)`): for an $n \times n$ complex Hermitian matrix `A`
($n \ge 3$) whose off-diagonal entries are either all nonnegative real or all purely imaginary,
$\lambda_2 \le a_3$, and when the off-diagonal entries are purely imaginary,
$\lambda_{n-1} \ge a_{n-2}$. -/
theorem theorem_one {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (hclass : HasNonnegOffDiag A ∨ HasPureImagOffDiag A)
    (hn : 3 ≤ Fintype.card n) :
    hA.eigenvaluesInc ⟨1, by omega⟩ ≤ sortedDiag A ⟨2, hn⟩ ∧
      (HasPureImagOffDiag A →
        sortedDiag A ⟨Fintype.card n - 3, by omega⟩ ≤
          hA.eigenvaluesInc ⟨Fintype.card n - 2, by omega⟩) :=
  ⟨theorem_one_upper hA hclass hn, fun hI ↦
    theorem_one_lower ((isHermitianPureImagOffDiag_iff A).mpr ⟨hA, hI⟩) hn⟩

/-- Specialization of the $\lambda_2 \le a_3$ bound to real symmetric entrywise nonnegative
matrices (`[3]`). -/
theorem eigenvaluesInc_one_le_sortedDiag_two_of_isSymm_nonneg {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hSymm : A.IsSymm) (hnn : ∀ i j, 0 ≤ A i j)
    (hn : 3 ≤ Fintype.card n) :
    (isHermitianNonnegOffDiag_of_isSymm_nonneg hSymm hnn).1.isHermitian.eigenvaluesInc
        ⟨1, by omega⟩ ≤
      sortedDiag A ⟨2, hn⟩ :=
  (isHermitianNonnegOffDiag_of_isSymm_nonneg hSymm hnn).1.eigenvaluesInc_one_le_sortedDiag_two hn

/-- **Berman–Farber weighted signless Laplacian bound** (`[1]`): for any simple graph `G` on at
least 3 vertices with symmetric nonnegative edge weights `w`, the weighted signless Laplacian
satisfies $\lambda_2 \le a_3$. -/
theorem eigenvaluesInc_one_le_sortedDiag_two_weightedSignlessLapMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → V → ℝ}
    (hw_symm : ∀ u v, G.Adj u v → w u v = w v u) (hw_nonneg : ∀ u v, G.Adj u v → 0 ≤ w u v)
    (hV : 3 ≤ Fintype.card V) :
    (isHermitianNonnegOffDiag_weightedSignlessLapMatrix G hw_symm
        hw_nonneg).1.isHermitian.eigenvaluesInc ⟨1, by omega⟩ ≤
      sortedDiag (weightedSignlessLapMatrix G w) ⟨2, hV⟩ :=
  (isHermitianNonnegOffDiag_weightedSignlessLapMatrix G hw_symm
    hw_nonneg).1.eigenvaluesInc_one_le_sortedDiag_two hV

/-- **Berman–Farber signless Laplacian bound** (`[1]`): for any simple graph `G` on at least 3
vertices, the canonical signless Laplacian `G.signlessLapMatrix ℝ` satisfies $\lambda_2 \le a_3$. -/
theorem eigenvaluesInc_one_le_sortedDiag_two_signlessLapMatrix {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (hV : 3 ≤ Fintype.card V) :
    (isHermitianNonnegOffDiag_signlessLapMatrix G).isHermitian.eigenvaluesInc ⟨1, by omega⟩ ≤
      sortedDiag (G.signlessLapMatrix ℝ) ⟨2, hV⟩ :=
  (isHermitianNonnegOffDiag_signlessLapMatrix G).eigenvaluesInc_one_le_sortedDiag_two hV

/-- **Berman–Farber signless Laplacian bound on canonical weighted graphs** (`[1]`): for any
`G : Combinatorics.WeightedGraph V` on at least 3 vertices, its signless Laplacian
`Matrix.diagonal G.weightedDegree + G.weightMatrix` satisfies $\lambda_2 \le a_3$. -/
theorem eigenvaluesInc_one_le_sortedDiag_two_weightedGraph_signlessLap {V : Type*} [Fintype V]
    [DecidableEq V] (G : Combinatorics.WeightedGraph V) (hV : 3 ≤ Fintype.card V) :
    (isHermitianNonnegOffDiag_weightedGraph_signlessLap G).1.isHermitian.eigenvaluesInc
        ⟨1, by omega⟩ ≤
      sortedDiag (Matrix.diagonal G.weightedDegree + G.weightMatrix) ⟨2, hV⟩ :=
  (isHermitianNonnegOffDiag_weightedGraph_signlessLap G).1.eigenvaluesInc_one_le_sortedDiag_two hV

end TheoremOne

/-! ### Skew-Symmetry of $i M_r$, $\pm$ Eigenvalue Pairing, and Theorem 2 (`Equation (5)`) -/

section TheoremTwo

/-- For a complex zero-diagonal matrix `M` with purely imaginary off-diagonal entries, every entry
has zero real part. -/
theorem re_eq_zero_of_zeroDiag_pureImag {n : Type*} {M : Matrix n n ℂ}
    (hdiag : ∀ i, M i i = 0) (himag : HasPureImagOffDiag M) (i j : n) :
    (M i j).re = 0 := by
  by_cases hij : i = j
  · subst hij; simp [hdiag i]
  · exact (hasPureImagOffDiag_iff M).mp himag hij

/-- For a complex zero-diagonal matrix `M` with purely imaginary off-diagonal entries, the matrix
`i M` has purely real entries. -/
theorem I_smul_eq_map_re_of_zeroDiag_pureImag {n : Type*} {M : Matrix n n ℂ}
    (hdiag : ∀ i, M i i = 0) (himag : HasPureImagOffDiag M) :
    Complex.I • M = ((Complex.I • M).map Complex.re).map Complex.ofReal := by
  ext i j
  have hre := re_eq_zero_of_zeroDiag_pureImag hdiag himag i j
  apply Complex.ext
  · simp
  · simp [hre]

/-- For any complex Hermitian matrix `M`, the real matrix `Re(i M)` is skew-symmetric in the
canonical `Matrix.IsSkewSymm` sense. -/
theorem re_I_smul_isSkewSymm {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    Matrix.IsSkewSymm ((Complex.I • M).map Complex.re) := by
  refine Matrix.IsSkewSymm.ext fun i j ↦ ?_
  have hji : M j i = star (M i j) := (hM.apply j i).symm
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, hji, Complex.star_def,
    Complex.conj_im, neg_neg]

/-- For any complex Hermitian matrix `M`, the real matrix `Re(i M)` satisfies
`(Re(i M))ᵀ = -Re(i M)`. -/
theorem re_I_smul_transpose_eq_neg {n : Type*} {M : Matrix n n ℂ} (hM : M.IsHermitian) :
    ((Complex.I • M).map Complex.re)ᵀ = -((Complex.I • M).map Complex.re) :=
  (re_I_smul_isSkewSymm hM).transpose_eq

/-- For a complex zero-diagonal Hermitian matrix `M` in $\mathcal{I}$, `Mᵀ = -M`. -/
theorem transpose_eq_neg_of_zeroDiag_pureImag {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0) (himag : HasPureImagOffDiag M) :
    Mᵀ = -M := by
  ext i j
  have hji : M j i = star (M i j) := (hM.apply j i).symm
  have hre := re_eq_zero_of_zeroDiag_pureImag hdiag himag i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, hji, Complex.star_def]
  apply Complex.ext <;> simp [hre]

/-- For a complex zero-diagonal Hermitian matrix `M` in $\mathcal{I}$, `-M` and `M` have the
same characteristic polynomial. -/
theorem charpoly_neg_eq_of_zeroDiag_pureImag {r : ℕ} {M : Matrix (Fin r) (Fin r) ℂ}
    (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0) (himag : HasPureImagOffDiag M) :
    (-M).charpoly = M.charpoly := by
  rw [← transpose_eq_neg_of_zeroDiag_pureImag hM hdiag himag, Matrix.charpoly_transpose]

/-- **$\pm$ eigenvalue pairing for zero-diagonal matrices in $\mathcal{I}$**:
$\lambda_j(M_r) = -\lambda_{r - 1 - j}(M_r)$. -/
theorem eigenvaluesInc_eq_neg_rev_of_zeroDiag_pureImag {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    (himag : HasPureImagOffDiag M) (j : Fin (Fintype.card (Fin r))) :
    hM.eigenvaluesInc j = -hM.eigenvaluesInc j.rev := by
  have heig : hM.neg.eigenvalues = hM.eigenvalues :=
    (IsHermitian.eigenvalues_eq_eigenvalues_iff hM.neg hM).mpr
      (charpoly_neg_eq_of_zeroDiag_pureImag hM hdiag himag)
  have heigInc : hM.neg.eigenvaluesInc j = hM.eigenvaluesInc j := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
    have h0 := congrFun heig (e j.rev)
    simpa only [IsHermitian.eigenvalues, Equiv.symm_apply_apply, IsHermitian.eigenvaluesInc_def,
      e] using h0
  rw [← heigInc, hM.eigenvaluesInc_neg]

/-- For every index `j` of an `r × r` zero-diagonal complex Hermitian matrix `M` with purely
imaginary off-diagonal entries, the real matrix `Re(i M)` has eigenvectors realizing the conjugate
pair of eigenvalues `i λⱼ(M)` and `star (i λⱼ(M)) = -i λⱼ(M)` (distinct purely imaginary
conjugate pairs whenever `λⱼ(M) ≠ 0`). -/
theorem I_smul_eigenvector_conjugate_pair_of_zeroDiag_pureImag {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    (himag : HasPureImagOffDiag M) (j : Fin (Fintype.card (Fin r))) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))
    let v : Fin r → ℂ := ⇑(hM.eigenvectorBasis (e j.rev))
    let w : Fin r → ℂ := ⇑(hM.eigenvectorBasis (e j))
    v ≠ 0 ∧ w ≠ 0 ∧
      (((Complex.I • M).map Complex.re).map Complex.ofReal) *ᵥ v =
        (Complex.I * (hM.eigenvaluesInc j : ℂ)) • v ∧
      (((Complex.I • M).map Complex.re).map Complex.ofReal) *ᵥ w =
        star (Complex.I * (hM.eigenvaluesInc j : ℂ)) • w := by
  intro e v w
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hM.eigenvectorBasis.orthonormal.ne_zero (e j.rev))
  have hw_ne : w ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hM.eigenvectorBasis.orthonormal.ne_zero (e j))
  have hreal := (I_smul_eq_map_re_of_zeroDiag_pureImag hdiag himag).symm
  have hv_eig : M *ᵥ v = (hM.eigenvaluesInc j : ℂ) • v := by
    have h := hM.mulVec_eigenvectorBasis (e j.rev)
    have hlam : hM.eigenvalues (e j.rev) = hM.eigenvaluesInc j := by
      simp [IsHermitian.eigenvalues, IsHermitian.eigenvaluesInc_def, e]
    rwa [hlam, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  have hw_eig : M *ᵥ w = (-hM.eigenvaluesInc j : ℂ) • w := by
    have h := hM.mulVec_eigenvectorBasis (e j)
    have hlam : hM.eigenvalues (e j) = -hM.eigenvaluesInc j := by
      rw [eigenvaluesInc_eq_neg_rev_of_zeroDiag_pureImag hM hdiag himag j, neg_neg]
      simp [IsHermitian.eigenvalues, IsHermitian.eigenvaluesInc_def, e]
    rw [hlam, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
    simpa [Complex.ofReal_neg] using h
  refine ⟨hv_ne, hw_ne, ?_, ?_⟩
  · rw [hreal, Matrix.smul_mulVec, hv_eig, smul_smul]
  · rw [hreal, Matrix.smul_mulVec, hw_eig, smul_smul]
    simp

/-- Nonpositivity of the lower half of the spectrum of an `r × r` zero-diagonal Hermitian matrix
`M_r` in $\mathcal{I}$ (`Equation (10)`, 0-based indexing): $\lambda_k(M_r) \le 0$ for
`2 * j.1 < r`. -/
theorem eigenvaluesInc_nonpos_of_zeroDiag_pureImag {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    (himag : HasPureImagOffDiag M) {j : Fin (Fintype.card (Fin r))} (hj : 2 * j.1 < r) :
    hM.eigenvaluesInc j ≤ 0 := by
  have hjrev : j ≤ j.rev := by
    rw [Fin.le_def, Fin.val_rev]
    have hcard : Fintype.card (Fin r) = r := Fintype.card_fin r
    have hjlt : j.1 < r := by simpa [hcard] using j.isLt
    omega
  have hmono := hM.eigenvaluesInc_mono hjrev
  rw [eigenvaluesInc_eq_neg_rev_of_zeroDiag_pureImag hM hdiag himag j.rev, Fin.rev_rev] at hmono
  linarith

private lemma two_mul_pred_lt_of_le_ceil_half {m k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Nat.ceil ((m : ℝ) / 2)) : 2 * (k - 1) < m := by
  have hlt : ((k - 1 : ℕ) : ℝ) < (m : ℝ) / 2 := Nat.lt_ceil.mp (by omega)
  by_contra! hge
  have hge' : (m : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hge
  push_cast at hge'
  linarith

/-- Nonpositivity of the lower half of the spectrum of an `r × r` zero-diagonal Hermitian matrix
`M_r` in $\mathcal{I}$ (`Equation (10)`, 1-based indexing): $\lambda_k(M_r) \le 0$ for
$1 \le k \le \lceil r / 2 \rceil$. -/
theorem eigenvaluesInc_nonpos_of_zeroDiag_pureImag_oneBased {r : ℕ}
    {M : Matrix (Fin r) (Fin r) ℂ} (hM : M.IsHermitian) (hdiag : ∀ i, M i i = 0)
    (himag : HasPureImagOffDiag M) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Nat.ceil ((r : ℝ) / 2)) :
    hM.eigenvaluesInc ⟨k - 1, by
        have := two_mul_pred_lt_of_le_ceil_half hk1 hk2
        rw [Fintype.card_fin]; omega⟩ ≤ 0 := by
  have hj : 2 * (k - 1) < r := two_mul_pred_lt_of_le_ceil_half hk1 hk2
  exact eigenvaluesInc_nonpos_of_zeroDiag_pureImag hM hdiag himag (by simp; omega)

/-- **Upper and lower eigenvalue–diagonal bounds for $\mathcal{I}$ (0-based indexing)**: for any
complex Hermitian matrix `A : Matrix n n ℂ` in $\mathcal{I}$ and any `j : ℕ` with
`2 * j < Fintype.card n`, $\lambda_{j+1}(A) \le a_{2j+1}$ and
$\lambda_{n-j}(A) \ge a_{n-2j}$. -/
theorem IsHermitianPureImagOffDiag.eigenvaluesInc_le_sortedDiag_two_mul {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℂ} (hA : IsHermitianPureImagOffDiag A)
    {j : ℕ} (hj : 2 * j < Fintype.card n) :
    hA.isHermitian.eigenvaluesInc ⟨j, by omega⟩ ≤ sortedDiag A ⟨2 * j, hj⟩ ∧
      sortedDiag A ⟨Fintype.card n - 1 - 2 * j, by omega⟩ ≤
        hA.isHermitian.eigenvaluesInc ⟨Fintype.card n - 1 - j, by omega⟩ := by
  have hup : ∀ (B : Matrix n n ℂ) (hB : IsHermitianPureImagOffDiag B),
      hB.isHermitian.eigenvaluesInc ⟨j, by omega⟩ ≤ sortedDiag B ⟨2 * j, hj⟩ := by
    intro B hB
    set r : ℕ := 2 * j + 1
    have hr : r ≤ Fintype.card n := by omega
    obtain ⟨e, he⟩ := exists_equiv_submatrix_sortedDiag B
    let f : Fin r ↪ n := (Fin.castLEEmb hr).trans e.toEmbedding
    let Br : Matrix (Fin r) (Fin r) ℂ := B.submatrix f f
    have hBr : Br.IsHermitian := hB.isHermitian.submatrix f
    have hMr : (offDiagPart Br).IsHermitian := isHermitian_offDiagPart hBr
    have hDr : (diagPart Br).IsHermitian := isHermitian_diagPart Br
    have hinter : hB.isHermitian.eigenvaluesInc ⟨j, by omega⟩ ≤
        hBr.eigenvaluesInc ⟨j, by rw [Fintype.card_fin]; omega⟩ := by
      have hsub := eigenvaluesInc_le_submatrix hB.isHermitian f ⟨j, by rw [Fintype.card_fin]; omega⟩
      exact (le_of_eq (congrArg hB.isHermitian.eigenvaluesInc (Fin.ext rfl))).trans hsub
    have hweyl := eigenvaluesInc_add_le hMr hDr ⟨j, by rw [Fintype.card_fin]; omega⟩
    rw [IsHermitian.eigenvaluesInc_congr (offDiagPart_add_diagPart Br)
      (hMr.add hDr) hBr] at hweyl
    have hm_nonpos : hMr.eigenvaluesInc ⟨j, by rw [Fintype.card_fin]; omega⟩ ≤ 0 :=
      eigenvaluesInc_nonpos_of_zeroDiag_pureImag hMr (offDiagPart_apply_self hBr)
        (hB.hasPureImagOffDiag.submatrix f).offDiagPart (by simp [r])
    have hd_le : hDr.eigenvaluesInc
        ⟨Fintype.card (Fin r) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
        sortedDiag B ⟨2 * j, hj⟩ := by
      rw [eigenvaluesInc_diagPart_eq_sortedDiag, sortedDiag_last]
      refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
      have hi : RCLike.re (Br i i) =
          sortedDiag B ⟨i.1, lt_of_lt_of_le i.isLt hr⟩ := by
        have hidx : Fin.castLE hr i = ⟨i.1, lt_of_lt_of_le i.isLt hr⟩ := rfl
        rw [← hidx]
        exact he (Fin.castLE hr i)
      rw [hi]
      exact sortedDiag_mono B (by simp only [Fin.le_def]; have := i.isLt; omega)
    linarith
  refine ⟨hup A hA, ?_⟩
  have hneg := hup (-A) hA.neg
  have hrev1 : (⟨j, by omega⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1 - j, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  have hrev2 : (⟨2 * j, hj⟩ : Fin (Fintype.card n)).rev =
      ⟨Fintype.card n - 1 - 2 * j, by omega⟩ := by
    ext; simp only [Fin.val_rev]; omega
  rw [hA.isHermitian.eigenvaluesInc_neg, sortedDiag_neg, hrev1, hrev2, neg_le_neg_iff] at hneg
  exact hneg

/-- **Theorem 2** (`Equation (5)`): for any `n × n` complex Hermitian matrix `A` in $\mathcal{I}$
and any $1 \le k \le \lceil n / 2 \rceil$,
$\lambda_k \le a_{2k-1}$ and $\lambda_{n-k+1} \ge a_{n-2k+2}$. -/
theorem theorem_two {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : IsHermitianPureImagOffDiag A) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k ≤ Nat.ceil ((Fintype.card n : ℝ) / 2)) :
    hA.isHermitian.eigenvaluesInc ⟨k - 1, by
        have := two_mul_pred_lt_of_le_ceil_half hk1 hk2; omega⟩ ≤
      sortedDiag A ⟨2 * k - 2, by
        have := two_mul_pred_lt_of_le_ceil_half hk1 hk2; omega⟩ ∧
    sortedDiag A ⟨Fintype.card n + 1 - 2 * k, by
        have := two_mul_pred_lt_of_le_ceil_half hk1 hk2; omega⟩ ≤
      hA.isHermitian.eigenvaluesInc ⟨Fintype.card n - k, by
        have := two_mul_pred_lt_of_le_ceil_half hk1 hk2; omega⟩ := by
  have hj : 2 * (k - 1) < Fintype.card n := two_mul_pred_lt_of_le_ceil_half hk1 hk2
  have hres := hA.eigenvaluesInc_le_sortedDiag_two_mul hj
  have hidx1 : (⟨2 * (k - 1), hj⟩ : Fin (Fintype.card n)) = ⟨2 * k - 2, by omega⟩ := by
    ext; simp; omega
  have hidx2 : (⟨Fintype.card n - 1 - 2 * (k - 1), by omega⟩ : Fin (Fintype.card n)) =
      ⟨Fintype.card n + 1 - 2 * k, by omega⟩ := by
    ext; simp; omega
  have hidx3 : (⟨Fintype.card n - 1 - (k - 1), by omega⟩ : Fin (Fintype.card n)) =
      ⟨Fintype.card n - k, by omega⟩ := by
    ext; simp; omega
  rw [hidx1, hidx2, hidx3] at hres
  exact hres

end TheoremTwo

/-! ### Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private def witnessPureImagMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (i.1 : ℂ)
    else if i < j then Complex.I
    else -Complex.I

private lemma isHermitianPureImagOffDiag_witnessPureImagMatrix (m : ℕ) :
    IsHermitianPureImagOffDiag (witnessPureImagMatrix m) := by
  refine (isHermitianPureImagOffDiag_iff _).mpr ⟨?_, ?_⟩
  · ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hij' : i ≠ j := ne_of_lt hij
      have hji : j ≠ i := ne_of_gt hij
      have hn : ¬ j < i := not_lt_of_gt hij
      simp [witnessPureImagMatrix, hij, hij', hji, hn]
    · simp [witnessPureImagMatrix]
    · have hij' : i ≠ j := ne_of_gt hij
      have hji : j ≠ i := ne_of_lt hij
      have hn : ¬ i < j := not_lt_of_gt hij
      simp [witnessPureImagMatrix, hij, hij', hji, hn]
  · refine (hasPureImagOffDiag_iff _).mpr fun i j hij ↦ ?_
    simp [witnessPureImagMatrix, hij]
    split_ifs <;> simp

/-- Non-degenerate $4 \times 4$ matrix in $\mathcal{I}$ with distinct diagonal entries
`(0, 1, 2, 3)` and nonzero purely imaginary off-diagonal entries, simultaneously witnessing
$\lambda_2 \le a_3$ and $\lambda_3 \ge a_2$. -/
theorem exists_nondegenerate_isHermitianPureImagOffDiag :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsHermitianPureImagOffDiag A),
      (A 0 1).im ≠ 0 ∧ A 0 0 ≠ A 1 1 ∧
      hA.isHermitian.eigenvaluesInc ⟨1, by decide⟩ ≤ sortedDiag A ⟨2, by decide⟩ ∧
      sortedDiag A ⟨1, by decide⟩ ≤ hA.isHermitian.eigenvaluesInc ⟨2, by decide⟩ := by
  have hA := isHermitianPureImagOffDiag_witnessPureImagMatrix 4
  refine ⟨witnessPureImagMatrix 4, hA, by simp [witnessPureImagMatrix],
    by simp [witnessPureImagMatrix],
    theorem_one_upper hA.isHermitian (Or.inr hA.hasPureImagOffDiag) (by decide),
    theorem_one_lower hA (by decide)⟩

/-- Non-degenerate $4 \times 4$ weighted signless Laplacian of the complete graph $K_4$ with
unequal positive edge weights, simultaneously witnessing membership in $\mathcal{P}$ and
$\lambda_2 \le a_3$. -/
theorem exists_nondegenerate_weightedSignlessLapMatrix_P :
    ∃ (Q : Matrix (Fin 4) (Fin 4) ℝ) (hQ : IsHermitianNonnegOffDiag Q),
      Q 0 1 ≠ Q 0 2 ∧
      hQ.isHermitian.eigenvaluesInc ⟨1, by decide⟩ ≤ sortedDiag Q ⟨2, by decide⟩ := by
  let w : Fin 4 → Fin 4 → ℝ := fun u v ↦ (u.1 + v.1 + 1 : ℝ)
  have hw_symm : ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → w u v = w v u := fun u v _ ↦ by
    simp only [w]; ring
  have hw_nonneg : ∀ u v, (⊤ : SimpleGraph (Fin 4)).Adj u v → 0 ≤ w u v := fun u v _ ↦ by
    dsimp [w]; positivity
  have hQ := isHermitianNonnegOffDiag_weightedSignlessLapMatrix
    (⊤ : SimpleGraph (Fin 4)) hw_symm hw_nonneg
  refine ⟨weightedSignlessLapMatrix (⊤ : SimpleGraph (Fin 4)) w, hQ.1, ?_,
    eigenvaluesInc_one_le_sortedDiag_two_weightedSignlessLapMatrix
      (⊤ : SimpleGraph (Fin 4)) hw_symm hw_nonneg (by decide)⟩
  simp [weightedSignlessLapMatrix_apply_ne, w]

/-- Non-degenerate $4 \times 4$ complex matrix in $\mathcal{P}$ with distinct diagonal entries
`(0, 1, 2, 3)` and positive off-diagonal entries, witnessing `theorem_one` in the $\mathcal{P}$
branch over `ℂ`. -/
theorem exists_nondegenerate_theorem_one_P :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : A.IsHermitian),
      HasNonnegOffDiag A ∧ 0 < (A 0 1).re ∧ A 0 0 ≠ A 1 1 ∧
      hA.eigenvaluesInc ⟨1, by decide⟩ ≤ sortedDiag A ⟨2, by decide⟩ := by
  let A : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = j then (i.1 : ℂ) else 1
  have hA : A.IsHermitian := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [A]
    · have hji : j ≠ i := Ne.symm hij
      simp [A, hij, hji]
  have hP : HasNonnegOffDiag A := by
    rw [hasNonnegOffDiag_complex_iff]
    intro i j hij
    simp [A, hij]
  exact ⟨A, hA, hP, by simp [A], by simp [A], (theorem_one hA (Or.inl hP) (by decide)).1⟩

/-- Non-degenerate boundary witness for `theorem_two` in even dimension $n = 4$ at the top index
$k = \lceil 4 / 2 \rceil = 2$: $\lambda_2 \le a_3$ and $a_2 \le \lambda_3$. -/
theorem exists_nondegenerate_theorem_two_even :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℂ) (hA : IsHermitianPureImagOffDiag A),
      (2 : ℕ) ≤ Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 2) ∧
      (A 0 1).im ≠ 0 ∧ A 0 0 ≠ A 1 1 ∧
      hA.isHermitian.eigenvaluesInc ⟨1, by decide⟩ ≤ sortedDiag A ⟨2, by decide⟩ ∧
      sortedDiag A ⟨1, by decide⟩ ≤ hA.isHermitian.eigenvaluesInc ⟨2, by decide⟩ := by
  have hA := isHermitianPureImagOffDiag_witnessPureImagMatrix 4
  have hk2 : (2 : ℕ) ≤ Nat.ceil ((Fintype.card (Fin 4) : ℝ) / 2) := by
    rw [Fintype.card_fin]
    norm_num
  have htwo := theorem_two hA (k := 2) (by decide) hk2
  exact ⟨witnessPureImagMatrix 4, hA, hk2, by simp [witnessPureImagMatrix],
    by simp [witnessPureImagMatrix], htwo.1, htwo.2⟩

/-- Non-degenerate boundary witness for `theorem_two` in odd dimension $n = 5$ at the top index
$k = \lceil 5 / 2 \rceil = 3$: $\lambda_3 \le a_5$ and $a_1 \le \lambda_3$. -/
theorem exists_nondegenerate_theorem_two_odd :
    ∃ (A : Matrix (Fin 5) (Fin 5) ℂ) (hA : IsHermitianPureImagOffDiag A),
      (3 : ℕ) ≤ Nat.ceil ((Fintype.card (Fin 5) : ℝ) / 2) ∧
      (A 0 1).im ≠ 0 ∧ A 0 0 ≠ A 1 1 ∧
      hA.isHermitian.eigenvaluesInc ⟨2, by decide⟩ ≤ sortedDiag A ⟨4, by decide⟩ ∧
      sortedDiag A ⟨0, by decide⟩ ≤ hA.isHermitian.eigenvaluesInc ⟨2, by decide⟩ := by
  have hA := isHermitianPureImagOffDiag_witnessPureImagMatrix 5
  have hk2 : (3 : ℕ) ≤ Nat.ceil ((Fintype.card (Fin 5) : ℝ) / 2) := by
    rw [Fintype.card_fin]
    exact Nat.lt_ceil.mpr (by norm_num : ((2 : ℕ) : ℝ) < (5 : ℝ) / 2)
  have htwo := theorem_two hA (k := 3) (by decide) hk2
  exact ⟨witnessPureImagMatrix 5, hA, hk2, by simp [witnessPureImagMatrix],
    by simp [witnessPureImagMatrix], htwo.1, htwo.2⟩

end NonVacuity

end Papers.arxiv_2205_02756

end
