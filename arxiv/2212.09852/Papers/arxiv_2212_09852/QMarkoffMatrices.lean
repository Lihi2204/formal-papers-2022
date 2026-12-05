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

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Generic $q$-Markoff Matrix Morphisms over Commutative Rings

This module formalizes under standard Lean axioms the foundational $q$-Markoff matrix morphisms
over arbitrary commutative rings from Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner,
*A $q$-analog of the Markoff injectivity conjecture holds* (`arXiv:2212.09852v4`,
`qmarkoff.tex`).

Binary words over $\{\mathtt{0}, \mathtt{1}\}$ are represented on `List Bool`, with `false` encoding
$\mathtt{0}$ and `true` encoding $\mathtt{1}$.

## Main declarations

- **Elementary $q$-matrices**: `qMatrixL`, `qMatrixR`, `qMatrixQ`, determinant formulas
  `det_qMatrixL`, `det_qMatrixR`, `det_qMatrixQ`, and transpose intertwining identities
  `qMatrixQ_mul_qMatrixL`, `qMatrixQ_mul_qMatrixR`.
- **Elementary word morphism $M_q$**: `qWordMatrixGen`, `qWordMatrix`, `det_qWordMatrix`, and
  border-zeros identity `qWordMatrix_replicate_false_mul_12`.
- **$q$-Markoff word morphism $\mu_q$ and substitution $\sigma$**: `qMuGen`, `qMu`, `sigmaWord`,
  explicit $2 \times 2$ formulas `qMuGen_false`, `qMuGen_true`, classical $q = 1$ evaluations
  `qMuGen_one_false`, `qMuGen_one_true`, determinant formula `det_qMu`, and factorization
  `qMu_eq_qWordMatrix_sigmaWord`.
- **Ring-homomorphism functoriality**: `map_qWordMatrix`, `map_qWordMatrix_apply`, `map_qMu`,
  `map_qMu_apply`.

## Source correspondence

Anchored to `qmarkoff.tex` (`arXiv:2212.09852v4`):
- Section 1, lines 144–171: definitions of $L_q$, $R_q$, $\mu_q(\mathtt{0}) = R_q L_q$,
  $\mu_q(\mathtt{1}) = R_q^2 L_q^2$, and $\mu_1$ generators.
- Section 3, lines 596–603, 614–618, 634–635: homomorphism
  $M_q$, border-zeros identity $M_q(\mathtt{0}^k w \mathtt{0}^m)_{12} = q^k M_q(w)_{12}$, diagonal
  matrix $Q_q$, intertwining identities $Q_q L_q = R_q^{\mathsf{T}} Q_q$ and
  $Q_q R_q = L_q^{\mathsf{T}} Q_q$, and substitution morphism $\sigma$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### Generic $q$-Markoff Matrices over Commutative Rings -/

section CommRing

variable {R : Type*} [CommRing R]

/-- Left elementary $q$-matrix $L_q = \begin{pmatrix} q & 0 \\ q & 1 \end{pmatrix}$ over a
commutative ring $R$. -/
def qMatrixL (q : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![q, 0], ![q, 1]]

theorem qMatrixL_def (q : R) : qMatrixL q = Matrix.of ![![q, 0], ![q, 1]] := by rfl

@[simp, grind =] theorem qMatrixL_zero_zero (q : R) : qMatrixL q 0 0 = q := by rfl
@[simp, grind =] theorem qMatrixL_zero_one (q : R) : qMatrixL q 0 1 = 0 := by rfl
@[simp, grind =] theorem qMatrixL_one_zero (q : R) : qMatrixL q 1 0 = q := by rfl
@[simp, grind =] theorem qMatrixL_one_one (q : R) : qMatrixL q 1 1 = 1 := by rfl

/-- The determinant of $L_q$ equals $q$. -/
@[simp, grind =]
theorem det_qMatrixL (q : R) : (qMatrixL q).det = q := by
  simp [qMatrixL, Matrix.det_fin_two]

/-- Right elementary $q$-matrix $R_q = \begin{pmatrix} q & 1 \\ 0 & 1 \end{pmatrix}$ over a
commutative ring $R$. -/
def qMatrixR (q : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![q, 1], ![0, 1]]

theorem qMatrixR_def (q : R) : qMatrixR q = Matrix.of ![![q, 1], ![0, 1]] := by rfl

@[simp, grind =] theorem qMatrixR_zero_zero (q : R) : qMatrixR q 0 0 = q := by rfl
@[simp, grind =] theorem qMatrixR_zero_one (q : R) : qMatrixR q 0 1 = 1 := by rfl
@[simp, grind =] theorem qMatrixR_one_zero (q : R) : qMatrixR q 1 0 = 0 := by rfl
@[simp, grind =] theorem qMatrixR_one_one (q : R) : qMatrixR q 1 1 = 1 := by rfl

/-- The determinant of $R_q$ equals $q$. -/
@[simp, grind =]
theorem det_qMatrixR (q : R) : (qMatrixR q).det = q := by
  simp [qMatrixR, Matrix.det_fin_two]

/-- Diagonal $q$-matrix $Q_q = \begin{pmatrix} q & 0 \\ 0 & 1 \end{pmatrix}$ over a commutative
ring $R$, intertwining $L_q$ and $R_q$ with their transposes. -/
def qMatrixQ (q : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![q, 0], ![0, 1]]

theorem qMatrixQ_def (q : R) : qMatrixQ q = Matrix.of ![![q, 0], ![0, 1]] := by rfl

@[simp, grind =] theorem qMatrixQ_zero_zero (q : R) : qMatrixQ q 0 0 = q := by rfl
@[simp, grind =] theorem qMatrixQ_zero_one (q : R) : qMatrixQ q 0 1 = 0 := by rfl
@[simp, grind =] theorem qMatrixQ_one_zero (q : R) : qMatrixQ q 1 0 = 0 := by rfl
@[simp, grind =] theorem qMatrixQ_one_one (q : R) : qMatrixQ q 1 1 = 1 := by rfl

/-- The determinant of $Q_q$ equals $q$. -/
@[simp, grind =]
theorem det_qMatrixQ (q : R) : (qMatrixQ q).det = q := by
  simp [qMatrixQ, Matrix.det_fin_two]

/-- Intertwining identity $Q_q L_q = R_q^{\mathsf{T}} Q_q$. -/
theorem qMatrixQ_mul_qMatrixL (q : R) :
    qMatrixQ q * qMatrixL q = (qMatrixR q).transpose * qMatrixQ q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Intertwining identity $Q_q R_q = L_q^{\mathsf{T}} Q_q$. -/
theorem qMatrixQ_mul_qMatrixR (q : R) :
    qMatrixQ q * qMatrixR q = (qMatrixL q).transpose * qMatrixQ q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Generator assignment for $M_q$: maps `false` ($\mathtt{0}$) to $L_q$ and `true` ($\mathtt{1}$)
to $R_q$. -/
def qWordMatrixGen (q : R) (b : Bool) : Matrix (Fin 2) (Fin 2) R :=
  cond b (qMatrixR q) (qMatrixL q)

theorem qWordMatrixGen_def (q : R) (b : Bool) :
    qWordMatrixGen q b = cond b (qMatrixR q) (qMatrixL q) := by rfl

@[simp, grind =]
theorem qWordMatrixGen_false (q : R) : qWordMatrixGen q false = qMatrixL q := by rfl

@[simp, grind =]
theorem qWordMatrixGen_true (q : R) : qWordMatrixGen q true = qMatrixR q := by rfl

@[simp, grind =]
theorem det_qWordMatrixGen (q : R) (b : Bool) : (qWordMatrixGen q b).det = q := by
  cases b <;> simp

/-- Matrix product $M_q(w)$ associated to a binary word $w \in \{\mathtt{0}, \mathtt{1}\}^*$ at
parameter $q \in R$, mapping `false` to $L_q$ and `true` to $R_q$. -/
def qWordMatrix (q : R) (w : List Bool) : Matrix (Fin 2) (Fin 2) R :=
  (w.map (qWordMatrixGen q)).prod

theorem qWordMatrix_def (q : R) (w : List Bool) :
    qWordMatrix q w = (w.map (qWordMatrixGen q)).prod := by rfl

@[simp, grind =]
theorem qWordMatrix_nil (q : R) : qWordMatrix q [] = 1 := by rfl

@[simp, grind =]
theorem qWordMatrix_cons (q : R) (b : Bool) (w : List Bool) :
    qWordMatrix q (b :: w) = qWordMatrixGen q b * qWordMatrix q w := by
  simp [qWordMatrix]

@[grind =]
theorem qWordMatrix_singleton (q : R) (b : Bool) :
    qWordMatrix q [b] = qWordMatrixGen q b := by
  simp

@[simp, grind =]
theorem qWordMatrix_append (q : R) (u v : List Bool) :
    qWordMatrix q (u ++ v) = qWordMatrix q u * qWordMatrix q v := by
  simp [qWordMatrix]

@[simp, grind =]
theorem qWordMatrix_replicate_false (q : R) (k : ℕ) :
    qWordMatrix q (List.replicate k false) = qMatrixL q ^ k := by
  simp [qWordMatrix]

@[simp, grind =]
theorem qWordMatrix_replicate_true (q : R) (k : ℕ) :
    qWordMatrix q (List.replicate k true) = qMatrixR q ^ k := by
  simp [qWordMatrix]

/-- For every binary word $w$, the determinant of $M_q(w)$ equals $q^{|w|}$. -/
@[simp, grind =]
theorem det_qWordMatrix (q : R) (w : List Bool) :
    (qWordMatrix q w).det = q ^ w.length := by
  induction w with
  | nil => simp
  | cons b w ih => simp [ih, pow_succ']

private lemma qMatrixL_mul_zero_one (q : R) (A : Matrix (Fin 2) (Fin 2) R) :
    (qMatrixL q * A) 0 1 = q * A 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_qMatrixL_zero_one (q : R) (A : Matrix (Fin 2) (Fin 2) R) :
    (A * qMatrixL q) 0 1 = A 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma qMatrixL_pow_mul_zero_one (q : R) (k : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    (qMatrixL q ^ k * A) 0 1 = q ^ k * A 0 1 := by
  induction k generalizing A with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_assoc, ih, qMatrixL_mul_zero_one]
    ring

private lemma mul_qMatrixL_pow_zero_one (q : R) (m : ℕ) (A : Matrix (Fin 2) (Fin 2) R) :
    (A * qMatrixL q ^ m) 0 1 = A 0 1 := by
  induction m generalizing A with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mul_assoc, ih, mul_qMatrixL_zero_one]

/-- Border-zeros identity $M_q(\mathtt{0}^k w \mathtt{0}^m)_{12} = q^k M_q(w)_{12}$ for all
$k, m \in \mathbb{N}$ and $w \in \{\mathtt{0}, \mathtt{1}\}^*$. -/
theorem qWordMatrix_replicate_false_mul_12 (q : R) (k m : ℕ) (w : List Bool) :
    qWordMatrix q (List.replicate k false ++ w ++ List.replicate m false) 0 1 =
      q ^ k * qWordMatrix q w 0 1 := by
  rw [qWordMatrix_append, qWordMatrix_append, qWordMatrix_replicate_false,
    qWordMatrix_replicate_false, mul_qMatrixL_pow_zero_one, qMatrixL_pow_mul_zero_one]

/-- Generator assignment for the $q$-Markoff morphism $\mu_q$: maps `false` ($\mathtt{0}$) to
$R_q L_q$ and `true` ($\mathtt{1}$) to $R_q^2 L_q^2$. -/
def qMuGen (q : R) (b : Bool) : Matrix (Fin 2) (Fin 2) R :=
  cond b (qMatrixR q * qMatrixR q * qMatrixL q * qMatrixL q) (qMatrixR q * qMatrixL q)

theorem qMuGen_def (q : R) (b : Bool) :
    qMuGen q b =
      cond b (qMatrixR q * qMatrixR q * qMatrixL q * qMatrixL q) (qMatrixR q * qMatrixL q) := by
  rfl

theorem qMuGen_false_eq_mul (q : R) : qMuGen q false = qMatrixR q * qMatrixL q := by rfl

theorem qMuGen_true_eq_mul (q : R) :
    qMuGen q true = qMatrixR q * qMatrixR q * qMatrixL q * qMatrixL q := by rfl

/-- Explicit $2 \times 2$ matrix formula for $\mu_q(\mathtt{0}) = R_q L_q$. -/
theorem qMuGen_false (q : R) :
    qMuGen q false = Matrix.of ![![q + q ^ 2, 1], ![q, 1]] := by
  rw [qMuGen_false_eq_mul, qMatrixR_def, qMatrixL_def, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring)

/-- Explicit $2 \times 2$ matrix formula for $\mu_q(\mathtt{1}) = R_q^2 L_q^2$. -/
theorem qMuGen_true (q : R) :
    qMuGen q true = Matrix.of ![![q + 2 * q ^ 2 + q ^ 3 + q ^ 4, 1 + q], ![q + q ^ 2, 1]] := by
  rw [qMuGen_true_eq_mul, qMatrixR_def, qMatrixL_def, Matrix.mul_fin_two, Matrix.mul_fin_two,
    Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring)

@[simp, grind =]
theorem qMuGen_false_zero_zero (q : R) : qMuGen q false 0 0 = q + q ^ 2 := by
  rw [qMuGen_false]; rfl

@[simp, grind =]
theorem qMuGen_false_zero_one (q : R) : qMuGen q false 0 1 = 1 := by
  rw [qMuGen_false]; rfl

@[simp, grind =]
theorem qMuGen_false_one_zero (q : R) : qMuGen q false 1 0 = q := by
  rw [qMuGen_false]; rfl

@[simp, grind =]
theorem qMuGen_false_one_one (q : R) : qMuGen q false 1 1 = 1 := by
  rw [qMuGen_false]; rfl

@[simp, grind =]
theorem qMuGen_true_zero_zero (q : R) :
    qMuGen q true 0 0 = q + 2 * q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [qMuGen_true]; rfl

@[simp, grind =]
theorem qMuGen_true_zero_one (q : R) : qMuGen q true 0 1 = 1 + q := by
  rw [qMuGen_true]; rfl

@[simp, grind =]
theorem qMuGen_true_one_zero (q : R) : qMuGen q true 1 0 = q + q ^ 2 := by
  rw [qMuGen_true]; rfl

@[simp, grind =]
theorem qMuGen_true_one_one (q : R) : qMuGen q true 1 1 = 1 := by
  rw [qMuGen_true]; rfl

@[simp, grind =]
theorem det_qMuGen (q : R) (b : Bool) :
    (qMuGen q b).det = cond b (q ^ 4) (q ^ 2) := by
  cases b <;> simp [qMuGen] <;> ring

/-- At $q = 1$, $\mu_1(\mathtt{0}) = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem qMuGen_one_false :
    qMuGen (1 : ℤ) false = Matrix.of ![![2, 1], ![1, 1]] := by
  rw [qMuGen_false]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- At $q = 1$, $\mu_1(\mathtt{1}) = \begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$. -/
theorem qMuGen_one_true :
    qMuGen (1 : ℤ) true = Matrix.of ![![5, 2], ![2, 1]] := by
  rw [qMuGen_true]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The $q$-Markoff matrix product $\mu_q(w)$ associated to a binary word
$w \in \{\mathtt{0}, \mathtt{1}\}^*$ at parameter $q \in R$. -/
def qMu (q : R) (w : List Bool) : Matrix (Fin 2) (Fin 2) R :=
  (w.map (qMuGen q)).prod

theorem qMu_def (q : R) (w : List Bool) : qMu q w = (w.map (qMuGen q)).prod := by rfl

@[simp, grind =]
theorem qMu_nil (q : R) : qMu q [] = 1 := by rfl

@[simp, grind =]
theorem qMu_cons (q : R) (b : Bool) (w : List Bool) :
    qMu q (b :: w) = qMuGen q b * qMu q w := by
  simp [qMu]

@[grind =]
theorem qMu_singleton (q : R) (b : Bool) : qMu q [b] = qMuGen q b := by
  simp

@[simp, grind =]
theorem qMu_append (q : R) (u v : List Bool) :
    qMu q (u ++ v) = qMu q u * qMu q v := by
  simp [qMu]

/-- Binary word substitution
$\sigma : \{\mathtt{0}, \mathtt{1}\}^* \to \{\mathtt{0}, \mathtt{1}\}^*$ sending `false`
($\mathtt{0}$) to `[true, false]` ($\mathtt{10}$) and `true` ($\mathtt{1}$) to
`[true, true, false, false]` ($\mathtt{1100}$). -/
def sigmaWord (w : List Bool) : List Bool :=
  w.flatMap (fun b ↦ cond b [true, true, false, false] [true, false])

theorem sigmaWord_def (w : List Bool) :
    sigmaWord w = w.flatMap (fun b ↦ cond b [true, true, false, false] [true, false]) := by rfl

@[simp, grind =]
theorem sigmaWord_nil : sigmaWord [] = [] := by rfl

@[simp, grind =]
theorem sigmaWord_cons (b : Bool) (w : List Bool) :
    sigmaWord (b :: w) = cond b [true, true, false, false] [true, false] ++ sigmaWord w := by rfl

@[grind =]
theorem sigmaWord_singleton (b : Bool) :
    sigmaWord [b] = cond b [true, true, false, false] [true, false] := by
  simp

@[simp, grind =]
theorem sigmaWord_append (u v : List Bool) :
    sigmaWord (u ++ v) = sigmaWord u ++ sigmaWord v := by
  simp [sigmaWord]

@[simp, grind =]
theorem length_sigmaWord (w : List Bool) :
    (sigmaWord w).length = 2 * (w.length + w.count true) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [ih] <;> omega

/-- Factorization $\mu_q(w) = M_q(\sigma(w))$ of the $q$-Markoff morphism through the elementary
word morphism $M_q$ and the substitution $\sigma$. -/
theorem qMu_eq_qWordMatrix_sigmaWord (q : R) (w : List Bool) :
    qMu q w = qWordMatrix q (sigmaWord w) := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;> simp [ih, qMuGen_false_eq_mul, qMuGen_true_eq_mul, Matrix.mul_assoc]

/-- For every binary word $w$, $\det(\mu_q(w)) = q^{2(|w| + |w|_{\mathtt{1}})}$. -/
@[simp, grind =]
theorem det_qMu (q : R) (w : List Bool) :
    (qMu q w).det = q ^ (2 * (w.length + w.count true)) := by
  rw [qMu_eq_qWordMatrix_sigmaWord, det_qWordMatrix, length_sigmaWord]

end CommRing

/-! ### Ring-Homomorphism Functoriality -/

section Functoriality

variable {R S : Type*} [CommRing R] [CommRing S]

@[simp, grind =]
theorem map_qMatrixL (f : R →+* S) (q : R) :
    (qMatrixL q).map f = qMatrixL (f q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem map_qMatrixR (f : R →+* S) (q : R) :
    (qMatrixR q).map f = qMatrixR (f q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem map_qMatrixQ (f : R →+* S) (q : R) :
    (qMatrixQ q).map f = qMatrixQ (f q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem map_qWordMatrixGen (f : R →+* S) (q : R) (b : Bool) :
    (qWordMatrixGen q b).map f = qWordMatrixGen (f q) b := by
  cases b <;> simp

@[simp, grind =]
theorem map_qMuGen (f : R →+* S) (q : R) (b : Bool) :
    (qMuGen q b).map f = qMuGen (f q) b := by
  cases b <;>
    simp only [qMuGen_def, Bool.cond_false, Bool.cond_true, ← RingHom.mapMatrix_apply, map_mul] <;>
    simp only [RingHom.mapMatrix_apply, map_qMatrixR, map_qMatrixL]

/-- Ring homomorphisms commute with the elementary word matrix product $M_q(w)$. -/
@[simp, grind =]
theorem map_qWordMatrix (f : R →+* S) (q : R) (w : List Bool) :
    (qWordMatrix q w).map f = qWordMatrix (f q) w := by
  induction w with
  | nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | cons b w ih =>
    rw [qWordMatrix_cons, qWordMatrix_cons, ← RingHom.mapMatrix_apply, map_mul,
      RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, map_qWordMatrixGen, ih]

@[simp, grind =]
theorem map_qWordMatrix_apply (f : R →+* S) (q : R) (w : List Bool) (i j : Fin 2) :
    f (qWordMatrix q w i j) = qWordMatrix (f q) w i j := by
  change (qWordMatrix q w).map f i j = _
  rw [map_qWordMatrix]

/-- Ring homomorphisms commute with the $q$-Markoff matrix product $\mu_q(w)$. -/
@[simp, grind =]
theorem map_qMu (f : R →+* S) (q : R) (w : List Bool) :
    (qMu q w).map f = qMu (f q) w := by
  rw [qMu_eq_qWordMatrix_sigmaWord, map_qWordMatrix, ← qMu_eq_qWordMatrix_sigmaWord]

@[simp, grind =]
theorem map_qMu_apply (f : R →+* S) (q : R) (w : List Bool) (i j : Fin 2) :
    f (qMu q w i j) = qMu (f q) w i j := by
  change (qMu q w).map f i j = _
  rw [map_qMu]

end Functoriality

end Papers.arxiv_2212_09852
