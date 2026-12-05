module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Labbé, Mélodie Lapointe, Wolfgang
   Steiner, "A $q$-analog of the Markoff injectivity conjecture holds", arXiv:2212.09852v4,
   https://arxiv.org/abs/2212.09852, DOI: https://doi.org/10.5802/alco.322. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_09852.MarkoffHomomorphism
public import Papers.arxiv_2212_09852.QMarkoffPolynomials

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Word Involutions, Transpose Conjugation, and First Collision Family

This module formalizes under standard Lean axioms Subsection 3.1 of Sébastien Labbé, Mélodie
Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity conjecture holds*
(`arXiv:2212.09852v4`, `qmarkoff.tex`, lines 594–647).

## Main declarations

- **Binary antipalindromic involution**: `barWord`, `barWord_def`, `barWord_nil`, `barWord_cons`,
  `barWord_singleton`, `barWord_append`, `barWord_barWord`, `length_barWord`,
  `barWord_false_append_true`, `barWord_sigmaWord`.
- **Transpose intertwining and Laurent conjugation**: `qMatrixQ_mul_qWordMatrix`,
  `laurentMatrixQ`, `laurentMatrixQInv`, `laurentMatrixQ_def`, `laurentMatrixQInv_def`,
  `laurentMatrixQ_mul_inv`, `inv_mul_laurentMatrixQ`,
  `laurentMatrixQ_mul_laurentWordMatrix_mul_inv`.
- **First family of $(1, 2)$-entry identities and Christoffel compatibility**:
  `qWordMatrix_identity1`, `qMu_identity1`, `laurentWordMatrix12_identity1`,
  `polyWordMatrix_identity1`, `laurentMu12_identity1`, `polyMu12_identity1`,
  `false_append_reverse_true_eq_of_isChristoffelWord`.

## Source correspondence

Anchored to `qmarkoff.tex`, Section 3, Subsection 3.1 (`arXiv:2212.09852v4`, lines 594–647):
- Antipalindromic involution $\overline{w}$, Eq. `\label{e:bar}`, and conjugation
  $Q_q M_q(w) Q_q^{-1} = M_q(\overline{w})^{\mathsf{T}}$.
- Theorem 3.1, Eqs. `\label{e:identityM1}` and `\label{e:identitymu1}`.
- Compatibility with Christoffel word injectivity via central word palindromicity (lines 645–647).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Binary Antipalindromic Involution -/

/-- Antipalindromic involution $\overline{w}$ on `List Bool`, reversing `w` and negating letters. -/
def barWord (w : List Bool) : List Bool := w.reverse.map (!·)

theorem barWord_def (w : List Bool) : barWord w = w.reverse.map (!·) := by rfl

@[simp, grind =] theorem barWord_nil : barWord [] = [] := by rfl

@[simp, grind =] theorem barWord_cons (b : Bool) (w : List Bool) :
    barWord (b :: w) = barWord w ++ [!b] := by
  simp [barWord]

@[grind =] theorem barWord_singleton (b : Bool) : barWord [b] = [!b] := by simp

@[simp, grind =] theorem barWord_append (u v : List Bool) :
    barWord (u ++ v) = barWord v ++ barWord u := by
  simp [barWord]

@[simp, grind =] theorem barWord_barWord (w : List Bool) : barWord (barWord w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [ih]

@[simp, grind =] theorem length_barWord (w : List Bool) : (barWord w).length = w.length := by
  simp [barWord]

/-- Antipalindromic invariance $\overline{\mathtt{0} w \mathtt{1}} = \mathtt{0} \overline{w}
\mathtt{1}$. -/
theorem barWord_false_append_true (w : List Bool) :
    barWord (false :: w ++ [true]) = false :: barWord w ++ [true] := by
  simp

/-- The antipalindromic involution intertwines `sigmaWord` with word reversal:
$\overline{\sigma(w)} = \sigma(\widetilde{w})$. -/
@[simp, grind =]
theorem barWord_sigmaWord (w : List Bool) : barWord (sigmaWord w) = sigmaWord w.reverse := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [ih, List.append_assoc]

/-! ### 2. Transpose Intertwining and First Collision Family over Commutative Rings -/

section FirstFamilyCommRing

variable {R : Type*} [CommRing R]

private lemma qMatrixQ_mul_qWordMatrixGen (q : R) (b : Bool) :
    qMatrixQ q * qWordMatrixGen q b = (qWordMatrixGen q (!b)).transpose * qMatrixQ q := by
  cases b <;> simp [qMatrixQ_mul_qMatrixL, qMatrixQ_mul_qMatrixR]

/-- Over any commutative ring $R$, $Q_q M_q(w) = M_q(\overline{w})^{\mathsf{T}} Q_q$. -/
theorem qMatrixQ_mul_qWordMatrix (q : R) (w : List Bool) :
    qMatrixQ q * qWordMatrix q w = (qWordMatrix q (barWord w)).transpose * qMatrixQ q := by
  induction w with
  | nil => simp
  | cons b w ih =>
    calc qMatrixQ q * qWordMatrix q (b :: w)
        = (qMatrixQ q * qWordMatrixGen q b) * qWordMatrix q w := by
            rw [qWordMatrix_cons, Matrix.mul_assoc]
      _ = (qWordMatrixGen q (!b)).transpose * (qMatrixQ q * qWordMatrix q w) := by
            rw [qMatrixQ_mul_qWordMatrixGen, Matrix.mul_assoc]
      _ = (qWordMatrix q (barWord w) * qWordMatrixGen q (!b)).transpose * qMatrixQ q := by
            rw [ih, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (qWordMatrix q (barWord (b :: w))).transpose * qMatrixQ q := by
            rw [barWord_cons, qWordMatrix_append, qWordMatrix_singleton]

private lemma qWordMatrix_true_append_true_01 (q : R) (w : List Bool) :
    qWordMatrix q ([true] ++ w ++ [true]) 0 1 =
      qWordMatrix q ([true] ++ barWord w ++ [true]) 0 1 := by
  have hL (A : Matrix (Fin 2) (Fin 2) R) : (qMatrixR q * A * qMatrixR q) 0 1 =
      (qMatrixQ q * A) 0 0 + (qMatrixQ q * A) 0 1 +
        (qMatrixQ q * A) 1 0 + (qMatrixQ q * A) 1 1 := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, qMatrixR_zero_zero, qMatrixR_zero_one,
      qMatrixR_one_one, qMatrixQ_zero_zero, qMatrixQ_zero_one, qMatrixQ_one_zero, qMatrixQ_one_one]
    ring
  have hR (B : Matrix (Fin 2) (Fin 2) R) : (qMatrixR q * B * qMatrixR q) 0 1 =
      (B.transpose * qMatrixQ q) 0 0 + (B.transpose * qMatrixQ q) 0 1 +
        (B.transpose * qMatrixQ q) 1 0 + (B.transpose * qMatrixQ q) 1 1 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, qMatrixR_zero_zero,
      qMatrixR_zero_one, qMatrixR_one_one, qMatrixQ_zero_zero, qMatrixQ_zero_one,
      qMatrixQ_one_zero, qMatrixQ_one_one]
    ring
  simp only [qWordMatrix_append, qWordMatrix_singleton, qWordMatrixGen_true]
  rw [hL, qMatrixQ_mul_qWordMatrix, ← hR]

/-- Over any commutative ring $R$, for all $w \in \{\mathtt{0}, \mathtt{1}\}^*$ and
$k, m, n \in \mathbb{N}$, $M_q(\mathtt{0}^k \mathtt{1} w \mathtt{1} \mathtt{0}^m)_{12} =
M_q(\mathtt{0}^k \mathtt{1} \overline{w} \mathtt{1} \mathtt{0}^n)_{12}$. -/
theorem qWordMatrix_identity1 (q : R) (w : List Bool) (k m n : ℕ) :
    qWordMatrix q
        (List.replicate k false ++ [true] ++ w ++ [true] ++ List.replicate m false) 0 1 =
      qWordMatrix q
        (List.replicate k false ++ [true] ++ barWord w ++ [true] ++
          List.replicate n false) 0 1 := by
  rw [show List.replicate k false ++ [true] ++ w ++ [true] ++ List.replicate m false =
        List.replicate k false ++ ([true] ++ w ++ [true]) ++ List.replicate m false by
          simp [List.append_assoc],
    show List.replicate k false ++ [true] ++ barWord w ++ [true] ++ List.replicate n false =
        List.replicate k false ++ ([true] ++ barWord w ++ [true]) ++ List.replicate n false by
          simp [List.append_assoc],
    qWordMatrix_replicate_false_mul_12, qWordMatrix_replicate_false_mul_12,
    qWordMatrix_true_append_true_01]

/-- Over any commutative ring $R$, $\mu_q(\mathtt{0} w \mathtt{1})_{12} =
\mu_q(\mathtt{0} \widetilde{w} \mathtt{1})_{12}$. -/
theorem qMu_identity1 (q : R) (w : List Bool) :
    qMu q (false :: w ++ [true]) 0 1 = qMu q (false :: w.reverse ++ [true]) 0 1 := by
  rw [qMu_eq_qWordMatrix_sigmaWord, qMu_eq_qWordMatrix_sigmaWord,
    show sigmaWord (false :: w ++ [true]) =
      List.replicate 0 false ++ [true] ++ (false :: sigmaWord w ++ [true]) ++ [true] ++
        List.replicate 2 false by simp [List.append_assoc],
    show sigmaWord (false :: w.reverse ++ [true]) =
      List.replicate 0 false ++ [true] ++ barWord (false :: sigmaWord w ++ [true]) ++ [true] ++
        List.replicate 2 false by
          rw [barWord_false_append_true, barWord_sigmaWord]; simp [List.append_assoc]]
  exact qWordMatrix_identity1 q (false :: sigmaWord w ++ [true]) 0 2 2

end FirstFamilyCommRing

/-! ### 3. Laurent Conjugation, Polynomial Identities, and Christoffel Compatibility -/

/-- Diagonal Laurent matrix $Q_q = \begin{pmatrix} q & 0 \\ 0 & 1 \end{pmatrix}$ at $q = T^1$. -/
noncomputable def laurentMatrixQ : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  qMatrixQ (LaurentPolynomial.T 1)

/-- Inverse diagonal Laurent matrix $Q_q^{-1} = \begin{pmatrix} q^{-1} & 0 \\ 0 & 1 \end{pmatrix}$
at $q = T^1$. -/
noncomputable def laurentMatrixQInv : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  qMatrixQ (LaurentPolynomial.T (-1))

theorem laurentMatrixQ_def : laurentMatrixQ = qMatrixQ (LaurentPolynomial.T 1) := by rfl

theorem laurentMatrixQInv_def : laurentMatrixQInv = qMatrixQ (LaurentPolynomial.T (-1)) := by rfl

private lemma qMatrixQ_T_mul (m n : ℤ) (h : m + n = 0) :
    qMatrixQ (LaurentPolynomial.T m : LaurentPolynomial ℤ) * qMatrixQ (LaurentPolynomial.T n) =
      1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      qMatrixQ_zero_zero, qMatrixQ_zero_one, qMatrixQ_one_zero, qMatrixQ_one_one,
      Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      mul_zero, zero_mul, add_zero, zero_add, mul_one]
  rw [← LaurentPolynomial.T_add, h, LaurentPolynomial.T_zero]

/-- Right-inverse identity $Q_q Q_q^{-1} = I_2$ in $\mathrm{Mat}_2(\mathbb{Z}[q^{\pm 1}])$. -/
@[simp, grind =] theorem laurentMatrixQ_mul_inv : laurentMatrixQ * laurentMatrixQInv = 1 :=
  qMatrixQ_T_mul 1 (-1) (by omega)

/-- Left-inverse identity $Q_q^{-1} Q_q = I_2$ in $\mathrm{Mat}_2(\mathbb{Z}[q^{\pm 1}])$. -/
@[simp, grind =] theorem inv_mul_laurentMatrixQ : laurentMatrixQInv * laurentMatrixQ = 1 :=
  qMatrixQ_T_mul (-1) 1 (by omega)

/-- Exact conjugation $Q_q M_q(w) Q_q^{-1} = M_q(\overline{w})^{\mathsf{T}}$ in
$\mathrm{Mat}_2(\mathbb{Z}[q^{\pm 1}])$. -/
theorem laurentMatrixQ_mul_laurentWordMatrix_mul_inv (w : List Bool) :
    laurentMatrixQ * laurentWordMatrix w * laurentMatrixQInv =
      (laurentWordMatrix (barWord w)).transpose := by
  rw [laurentMatrixQ_def, laurentWordMatrix_def, qMatrixQ_mul_qWordMatrix, ← laurentMatrixQ_def,
    ← laurentWordMatrix_def, Matrix.mul_assoc, laurentMatrixQ_mul_inv, mul_one]

/-- First family of Laurent $(1, 2)$-entry identities in $\mathbb{Z}[q^{\pm 1}]$. -/
theorem laurentWordMatrix12_identity1 (w : List Bool) (k m n : ℕ) :
    laurentWordMatrix12
        (List.replicate k false ++ [true] ++ w ++ [true] ++ List.replicate m false) =
      laurentWordMatrix12
        (List.replicate k false ++ [true] ++ barWord w ++ [true] ++ List.replicate n false) := by
  rw [laurentWordMatrix12_def, laurentWordMatrix12_def, laurentWordMatrix_def,
    laurentWordMatrix_def]
  exact qWordMatrix_identity1 _ w k m n

/-- First family of polynomial $(1, 2)$-entry identities in $\mathbb{Z}[X]$. -/
theorem polyWordMatrix_identity1 (w : List Bool) (k m n : ℕ) :
    polyWordMatrix
        (List.replicate k false ++ [true] ++ w ++ [true] ++ List.replicate m false) 0 1 =
      polyWordMatrix
        (List.replicate k false ++ [true] ++ barWord w ++ [true] ++
          List.replicate n false) 0 1 := by
  rw [polyWordMatrix_def, polyWordMatrix_def]
  exact qWordMatrix_identity1 _ w k m n

/-- Reversal symmetry $\mu_q(\mathtt{0} w \mathtt{1})_{12} =
\mu_q(\mathtt{0} \widetilde{w} \mathtt{1})_{12}$ in $\mathbb{Z}[q^{\pm 1}]$. -/
theorem laurentMu12_identity1 (w : List Bool) :
    laurentMu12 (false :: w ++ [true]) = laurentMu12 (false :: w.reverse ++ [true]) := by
  rw [laurentMu12_def, laurentMu12_def, laurentMu_def, laurentMu_def]
  exact qMu_identity1 _ w

/-- Reversal symmetry $\mu_X(\mathtt{0} w \mathtt{1})_{12} =
\mu_X(\mathtt{0} \widetilde{w} \mathtt{1})_{12}$ in $\mathbb{Z}[X]$. -/
theorem polyMu12_identity1 (w : List Bool) :
    polyMu12 (false :: w ++ [true]) = polyMu12 (false :: w.reverse ++ [true]) := by
  rw [polyMu12_def, polyMu12_def, polyMu_def, polyMu_def]
  exact qMu_identity1 _ w

/-- Whenever $\mathtt{0} w \mathtt{1}$ is a Christoffel word, $\mathtt{0} \widetilde{w} \mathtt{1}
= \mathtt{0} w \mathtt{1}$, so reversal symmetry yields no distinct Christoffel collision. -/
theorem false_append_reverse_true_eq_of_isChristoffelWord {w : List Bool}
    (hw : IsChristoffelWord (false :: w ++ [true])) :
    false :: w.reverse ++ [true] = false :: w ++ [true] := by
  rw [reverse_eq_of_isChristoffelWord_false_append_true hw]

end Papers.arxiv_2212_09852
