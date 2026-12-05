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

public import Papers.arxiv_2212_09852.FourLetterMorphisms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Symplectic Matrix Identities and Vanishing of the Difference Functional

This module formalizes under standard Lean axioms the symplectic matrix identities and the
vanishing of the difference functional $\Delta_w(v)$ on alternating words from Section 3.2 of
Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner, *A $q$-analog of the Markoff injectivity
conjecture holds* (`arXiv:2212.09852v4`, `qmarkoff.tex`, lines
699–784).

## Main declarations

- **Symplectic matrix and difference functional**: `matrixS`, `deltaGen`, `deltaLaurent`,
  `deltaLaurent_eq_deltaGen`, `deltaGen_nil`, `deltaLaurent_nil`.
- **Commutator, determinant collapse, and row/column eigen-identities**:
  `qWordMatrix_0110_sub_1001`, `qWordMatrix_mul_matrixS_mul_qMatrixQ_mul_barWord`,
  `qMatrixR_mul_matrixS_mul_0110_row0`, `qMatrixR_mul_matrixS_mul_1001_row0`,
  `qWordMatrix_1001_mul_matrixS_mul_qMatrixR_col1`,
  `qWordMatrix_0110_mul_matrixS_mul_qMatrixR_col1`.
- **Difference factorizations and vanishing on $(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2},
  \mathtt{3}\})^*$**: `deltaGen_sub_of_isAlternating0123`,
  `deltaGen_sub_of_isAlternating0123ZeroOne`, `deltaGen_eq_of_isAlternating0123`,
  `deltaGen_eq_of_isAlternating0123ZeroOne`, `deltaGen_eq_zero_of_isAlternating0123`,
  `deltaLaurent_eq_of_isAlternating0123`, `deltaLaurent_eq_of_isAlternating0123ZeroOne`,
  `deltaLaurent_eq_zero_of_isAlternating0123`.

## Source correspondence

Anchored to `qmarkoff.tex`, Subsection 3.2 (`arXiv:2212.09852v4`,
lines 699–784):
- Difference functional $\Delta_w(v)$ (lines 699–702).
- Lemma 3.3 (`\label{l:Delta}`, lines 708–719; proof lines 721–762), proved here for arbitrary
  suffix words $v$ with $\Delta_w(v) = 0$ over any commutative ring $R$ as well as in
  $\mathbb{Z}[q^{\pm 1}]$.
- Lemma 3.4 (`\label{l:Delta2}`, lines 764–784): unconditional vanishing $\Delta_w(v) = 0$ for all
  $v \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$ and $w \in \{\mathtt{0},
  \mathtt{1}\}^*$. In the proof at line 783, matching $v_{k+1} \cdots v_{2k}$ for both parities of
  $k$ while preserving membership in $(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$
  uses the $\{\mathtt{0}, \mathtt{1}\} \leftrightarrow \{\mathtt{2}, \mathtt{3}\}$ letter-swapping
  reversal `dualFin4` ($\mathtt{0} \leftrightarrow \mathtt{3}$, $\mathtt{1} \leftrightarrow
  \mathtt{2}$).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### 1. Symplectic Matrix and Difference Functional over Commutative Rings -/

/-- Standard $2 \times 2$ symplectic matrix $S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$
over a commutative ring $R$. -/
def matrixS (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -1], ![1, 0]]

theorem matrixS_def (R : Type*) [CommRing R] :
    matrixS R = Matrix.of ![![0, -1], ![1, 0]] := by rfl

section DeltaCommRing

variable {R : Type*} [CommRing R]

/-- Difference functional $\Delta_w(v) = M_q(\mathtt{1} \eta_w(v) w \mathtt{1})_{12} -
M_q(\mathtt{1} w \eta'_w(\overline{v}) \mathtt{1})_{12}$ over a commutative ring $R$. -/
def deltaGen (q : R) (w : List Bool) (v : List (Fin 4)) : R :=
  qWordMatrix q ([true] ++ etaWord w v ++ w ++ [true]) 0 1 -
    qWordMatrix q ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ [true]) 0 1

theorem deltaGen_def (q : R) (w : List Bool) (v : List (Fin 4)) :
    deltaGen q w v =
      qWordMatrix q ([true] ++ etaWord w v ++ w ++ [true]) 0 1 -
        qWordMatrix q ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ [true]) 0 1 := by rfl

@[simp, grind =] theorem deltaGen_nil (q : R) (w : List Bool) : deltaGen q w [] = 0 := by
  simp [deltaGen]

@[simp, grind =] theorem matrixS_zero_zero : matrixS R 0 0 = 0 := by rfl
@[simp, grind =] theorem matrixS_zero_one : matrixS R 0 1 = -1 := by rfl
@[simp, grind =] theorem matrixS_one_zero : matrixS R 1 0 = 1 := by rfl
@[simp, grind =] theorem matrixS_one_one : matrixS R 1 1 = 0 := by rfl

private lemma mul_matrixS_mul_transpose (A : Matrix (Fin 2) (Fin 2) R) :
    A * matrixS R * A.transpose = A.det • matrixS R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.det_fin_two,
      Fin.sum_univ_two, Fin.zero_eta, Fin.isValue, Fin.mk_one, matrixS_zero_zero,
      matrixS_zero_one, matrixS_one_zero, matrixS_one_one, smul_eq_mul]; ring)

/-- Commutator-like difference identity
$M_q(\mathtt{0110}) - M_q(\mathtt{1001}) = (q^3 + 1) S Q_q$. -/
theorem qWordMatrix_0110_sub_1001 (q : R) :
    qWordMatrix q [false, true, true, false] - qWordMatrix q [true, false, false, true] =
      (q ^ 3 + 1) • (matrixS R * qMatrixQ q) := by
  simp only [qWordMatrix_cons, qWordMatrix_nil, mul_one, qWordMatrixGen_false, qWordMatrixGen_true,
    qMatrixL_def, qMatrixR_def, qMatrixQ_def, matrixS_def, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring)

/-- Symplectic determinant collapse $M_q(z) S Q_q M_q(\overline{z}) = q^{|z|} S Q_q$. -/
theorem qWordMatrix_mul_matrixS_mul_qMatrixQ_mul_barWord (q : R) (z : List Bool) :
    qWordMatrix q z * matrixS R * qMatrixQ q * qWordMatrix q (barWord z) =
      q ^ z.length • (matrixS R * qMatrixQ q) := by
  have hQ := qMatrixQ_mul_qWordMatrix q (barWord z)
  rw [barWord_barWord] at hQ
  calc qWordMatrix q z * matrixS R * qMatrixQ q * qWordMatrix q (barWord z)
      = qWordMatrix q z * matrixS R * (qMatrixQ q * qWordMatrix q (barWord z)) := by
          simp [Matrix.mul_assoc]
    _ = (qWordMatrix q z * matrixS R * (qWordMatrix q z).transpose) * qMatrixQ q := by
          rw [hQ]; simp [Matrix.mul_assoc]
    _ = q ^ z.length • (matrixS R * qMatrixQ q) := by
          rw [mul_matrixS_mul_transpose, det_qWordMatrix, smul_mul_assoc]

/-- Left row identity $(1, 0) R_q S Q_q M_q(\mathtt{0110}) = -q (1, 0) R_q$. -/
theorem qMatrixR_mul_matrixS_mul_0110_row0 (q : R) (j : Fin 2) :
    (qMatrixR q * matrixS R * qMatrixQ q * qWordMatrix q [false, true, true, false]) 0 j =
      -q * qMatrixR q 0 j := by
  simp only [qWordMatrix_cons, qWordMatrix_nil, mul_one, qWordMatrixGen_false, qWordMatrixGen_true,
    qMatrixL_def, qMatrixR_def, qMatrixQ_def, matrixS_def, Matrix.mul_fin_two]
  fin_cases j <;> (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

/-- Left row identity $(1, 0) R_q S Q_q M_q(\mathtt{1001}) = q^4 (1, 0) R_q$. -/
theorem qMatrixR_mul_matrixS_mul_1001_row0 (q : R) (j : Fin 2) :
    (qMatrixR q * matrixS R * qMatrixQ q * qWordMatrix q [true, false, false, true]) 0 j =
      q ^ 4 * qMatrixR q 0 j := by
  simp only [qWordMatrix_cons, qWordMatrix_nil, mul_one, qWordMatrixGen_false, qWordMatrixGen_true,
    qMatrixL_def, qMatrixR_def, qMatrixQ_def, matrixS_def, Matrix.mul_fin_two]
  fin_cases j <;> (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

/-- Right column identity $M_q(\mathtt{1001}) S Q_q R_q (0, 1)^{\mathsf{T}} =
q R_q (0, 1)^{\mathsf{T}}$. -/
theorem qWordMatrix_1001_mul_matrixS_mul_qMatrixR_col1 (q : R) (i : Fin 2) :
    (qWordMatrix q [true, false, false, true] * matrixS R * qMatrixQ q * qMatrixR q) i 1 =
      q * qMatrixR q i 1 := by
  simp only [qWordMatrix_cons, qWordMatrix_nil, mul_one, qWordMatrixGen_false, qWordMatrixGen_true,
    qMatrixL_def, qMatrixR_def, qMatrixQ_def, matrixS_def, Matrix.mul_fin_two]
  fin_cases i <;> (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

/-- Right column identity $M_q(\mathtt{0110}) S Q_q R_q (0, 1)^{\mathsf{T}} =
-q^4 R_q (0, 1)^{\mathsf{T}}$. -/
theorem qWordMatrix_0110_mul_matrixS_mul_qMatrixR_col1 (q : R) (i : Fin 2) :
    (qWordMatrix q [false, true, true, false] * matrixS R * qMatrixQ q * qMatrixR q) i 1 =
      -q ^ 4 * qMatrixR q i 1 := by
  simp only [qWordMatrix_cons, qWordMatrix_nil, mul_one, qWordMatrixGen_false, qWordMatrixGen_true,
    qMatrixL_def, qMatrixR_def, qMatrixQ_def, matrixS_def, Matrix.mul_fin_two]
  fin_cases i <;> (simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring)

private lemma row0_mul_01 {A B C : Matrix (Fin 2) (Fin 2) R} {c : R}
    (h : ∀ j, A 0 j = c * B 0 j) : (A * C) 0 1 = c * (B * C) 0 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h]; ring

private lemma mul_col1_01 {A B C : Matrix (Fin 2) (Fin 2) R} {c : R}
    (h : ∀ i, B i 1 = c * C i 1) : (A * B) 0 1 = c * (A * C) 0 1 := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h]; ring

private lemma sandwich_0110_sub_1001_01 (q : R) (x z y : List Bool) :
    qWordMatrix q (x ++ z ++ [false, true, true, false] ++ barWord z ++ y) 0 1 -
        qWordMatrix q (x ++ z ++ [true, false, false, true] ++ barWord z ++ y) 0 1 =
      (q ^ 3 + 1) * q ^ z.length *
        (qWordMatrix q x * matrixS R * qMatrixQ q * qWordMatrix q y) 0 1 := by
  simp only [qWordMatrix_append]
  have hval := congrArg (fun M ↦ M 0 1) (show
      (qWordMatrix q x * qWordMatrix q z * qWordMatrix q [false, true, true, false] *
          qWordMatrix q (barWord z) * qWordMatrix q y) -
        (qWordMatrix q x * qWordMatrix q z * qWordMatrix q [true, false, false, true] *
          qWordMatrix q (barWord z) * qWordMatrix q y) =
      qWordMatrix q x * (qWordMatrix q z * (qWordMatrix q [false, true, true, false] -
        qWordMatrix q [true, false, false, true]) * qWordMatrix q (barWord z)) * qWordMatrix q y by
      simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc])
  simp only [Matrix.sub_apply] at hval
  rw [hval, qWordMatrix_0110_sub_1001,
    show qWordMatrix q z * ((q ^ 3 + 1) • (matrixS R * qMatrixQ q)) * qWordMatrix q (barWord z) =
      ((q ^ 3 + 1) * q ^ z.length) • (matrixS R * qMatrixQ q) by
        rw [Matrix.mul_smul, Matrix.smul_mul,
          show qWordMatrix q z * (matrixS R * qMatrixQ q) * qWordMatrix q (barWord z) =
            qWordMatrix q z * matrixS R * qMatrixQ q * qWordMatrix q (barWord z) by
              simp [Matrix.mul_assoc],
          qWordMatrix_mul_matrixS_mul_qMatrixQ_mul_barWord, smul_smul],
    Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-! ### 2. Difference Factorizations and Alternating Invariance Steps -/

private lemma deltaGen_sub_core (q : R) (w : List Bool) {c₀ c₁ a : Fin 4} {u v : List (Fin 4)}
    (z₁ z₂ : List Bool) (hlen : z₂.length = z₁.length) (ha : a = 2 ∨ a = 3)
    (hL₀ : etaWord w (u ++ [c₀] ++ barWord4 u) ++ [a].flatMap (etaGen w) =
      z₁ ++ [false, true, true, false] ++ barWord z₁ ++
        (if a = 2 then [false, true, true, false] else [true, false, false, true]))
    (hL₁ : etaWord w (u ++ [c₁] ++ barWord4 u) ++ [a].flatMap (etaGen w) =
      z₁ ++ [true, false, false, true] ++ barWord z₁ ++
        (if a = 2 then [false, true, true, false] else [true, false, false, true]))
    (hR₀ : [barFin4 a].flatMap (etaPrimeGen w) ++
        etaPrimeWord w (u ++ [barFin4 c₁] ++ barWord4 u) =
      (if a = 2 then [true, false, false, true] else [false, true, true, false]) ++ z₂ ++
        [false, true, true, false] ++ barWord z₂)
    (hR₁ : [barFin4 a].flatMap (etaPrimeGen w) ++
        etaPrimeWord w (u ++ [barFin4 c₀] ++ barWord4 u) =
      (if a = 2 then [true, false, false, true] else [false, true, true, false]) ++ z₂ ++
        [true, false, false, true] ++ barWord z₂) :
    deltaGen q w (u ++ [c₀] ++ barWord4 u ++ [a] ++ v) -
        deltaGen q w (u ++ [c₁] ++ barWord4 u ++ [a] ++ v) =
      (q ^ 3 + 1) * q ^ z₁.length * (if a = 2 then -q else q ^ 4) * deltaGen q w v := by
  set pA : List Bool := if a = 2 then [false, true, true, false] else [true, false, false, true]
  set pB : List Bool := if a = 2 then [true, false, false, true] else [false, true, true, false]
  have hrearr :
      deltaGen q w (u ++ [c₀] ++ barWord4 u ++ [a] ++ v) -
        deltaGen q w (u ++ [c₁] ++ barWord4 u ++ [a] ++ v) =
      (qWordMatrix q ([true] ++ etaWord w (u ++ [c₀] ++ barWord4 u ++ [a] ++ v) ++ w ++ [true]) 0 1
        - qWordMatrix q
            ([true] ++ etaWord w (u ++ [c₁] ++ barWord4 u ++ [a] ++ v) ++ w ++ [true]) 0 1) +
      (qWordMatrix q ([true] ++ w ++
          etaPrimeWord w (barWord4 (u ++ [c₁] ++ barWord4 u ++ [a] ++ v)) ++ [true]) 0 1 -
        qWordMatrix q ([true] ++ w ++
          etaPrimeWord w (barWord4 (u ++ [c₀] ++ barWord4 u ++ [a] ++ v)) ++ [true]) 0 1) := by
    rw [deltaGen_def, deltaGen_def]; ring
  have hwL {c : Fin 4} {mid : List Bool}
      (hLc : etaWord w (u ++ [c] ++ barWord4 u) ++ [a].flatMap (etaGen w) =
        z₁ ++ mid ++ barWord z₁ ++ pA) :
      [true] ++ etaWord w (u ++ [c] ++ barWord4 u ++ [a] ++ v) ++ w ++ [true] =
        [true] ++ z₁ ++ mid ++ barWord z₁ ++ (pA ++ etaWord w v ++ w ++ [true]) := by
    calc [true] ++ etaWord w (u ++ [c] ++ barWord4 u ++ [a] ++ v) ++ w ++ [true]
        = [true] ++ (etaWord w (u ++ [c] ++ barWord4 u) ++ [a].flatMap (etaGen w)) ++
            etaWord w v ++ w ++ [true] := by simp [etaWord_def, List.append_assoc]
      _ = _ := by rw [hLc]; simp [List.append_assoc]
  have hwR {c : Fin 4} {mid : List Bool}
      (hRc : [barFin4 a].flatMap (etaPrimeGen w) ++
        etaPrimeWord w (u ++ [barFin4 c] ++ barWord4 u) = pB ++ z₂ ++ mid ++ barWord z₂) :
      [true] ++ w ++ etaPrimeWord w (barWord4 (u ++ [c] ++ barWord4 u ++ [a] ++ v)) ++ [true] =
        ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ pB) ++ z₂ ++ mid ++ barWord z₂ ++ [true] :=
    calc [true] ++ w ++ etaPrimeWord w (barWord4 (u ++ [c] ++ barWord4 u ++ [a] ++ v)) ++ [true]
        = [true] ++ w ++ etaPrimeWord w (barWord4 v) ++
            ([barFin4 a].flatMap (etaPrimeGen w) ++
              etaPrimeWord w (u ++ [barFin4 c] ++ barWord4 u)) ++ [true] := by
              simp [etaPrimeWord_def, List.append_assoc]
      _ = _ := by rw [hRc]; simp [List.append_assoc]
  rw [hrearr, hwL hL₀, hwL hL₁, hwR hR₀, hwR hR₁,
    sandwich_0110_sub_1001_01 q [true] z₁ (pA ++ etaWord w v ++ w ++ [true]),
    sandwich_0110_sub_1001_01 q ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ pB) z₂ [true], hlen]
  have hsplitL : qWordMatrix q [true] * matrixS R * qMatrixQ q *
        qWordMatrix q (pA ++ etaWord w v ++ w ++ [true]) =
      (qMatrixR q * matrixS R * qMatrixQ q * qWordMatrix q pA) *
        qWordMatrix q (etaWord w v ++ w ++ [true]) := by
    rw [show pA ++ etaWord w v ++ w ++ [true] = pA ++ (etaWord w v ++ w ++ [true]) by
        simp [List.append_assoc], qWordMatrix_append q pA _, qWordMatrix_singleton,
      qWordMatrixGen_true]
    simp [Matrix.mul_assoc]
  have hsplitR : qWordMatrix q ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ pB) *
        matrixS R * qMatrixQ q * qWordMatrix q [true] =
      qWordMatrix q ([true] ++ w ++ etaPrimeWord w (barWord4 v)) *
        (qWordMatrix q pB * matrixS R * qMatrixQ q * qMatrixR q) := by
    rw [qWordMatrix_append q ([true] ++ w ++ etaPrimeWord w (barWord4 v)) pB,
      qWordMatrix_singleton, qWordMatrixGen_true]
    simp [Matrix.mul_assoc]
  have hLv : (qMatrixR q * qWordMatrix q (etaWord w v ++ w ++ [true])) 0 1 =
      qWordMatrix q ([true] ++ etaWord w v ++ w ++ [true]) 0 1 := by
    rw [show [true] ++ etaWord w v ++ w ++ [true] = true :: (etaWord w v ++ w ++ [true]) by
      simp [List.append_assoc], qWordMatrix_cons, qWordMatrixGen_true]
  have hRv : (qWordMatrix q ([true] ++ w ++ etaPrimeWord w (barWord4 v)) * qMatrixR q) 0 1 =
      qWordMatrix q ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ [true]) 0 1 := by
    rw [qWordMatrix_append q ([true] ++ w ++ etaPrimeWord w (barWord4 v)) [true],
      qWordMatrix_singleton, qWordMatrixGen_true]
  rw [hsplitL, hsplitR]
  rcases ha with rfl | rfl
  · simp only [pA, pB, ↓reduceIte]
    rw [row0_mul_01 (qMatrixR_mul_matrixS_mul_0110_row0 q),
      mul_col1_01 (qWordMatrix_1001_mul_matrixS_mul_qMatrixR_col1 q), hLv, hRv, deltaGen_def]
    ring
  · have h32 : (3 : Fin 4) ≠ 2 := by decide
    simp only [pA, pB, h32, ↓reduceIte]
    rw [row0_mul_01 (qMatrixR_mul_matrixS_mul_1001_row0 q),
      mul_col1_01 (qWordMatrix_0110_mul_matrixS_mul_qMatrixR_col1 q), hLv, hRv, deltaGen_def]
    ring

/-- Exact polynomial factorization for even-length alternating prefixes: for $a \in \{2, 3\}$ and
$u \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$,
$\Delta_w(u \mathtt{0} \overline{u} a v) - \Delta_w(u \mathtt{1} \overline{u} a v) =
(q^3 + 1) q^{|\eta_w(u) w|} d_a \Delta_w(v)$. -/
theorem deltaGen_sub_of_isAlternating0123 (q : R) (w : List Bool) {a : Fin 4}
    {u : List (Fin 4)} (v : List (Fin 4)) (ha : a = 2 ∨ a = 3) (hu : IsAlternating0123 u) :
    deltaGen q w (u ++ [0] ++ barWord4 u ++ [a] ++ v) -
        deltaGen q w (u ++ [1] ++ barWord4 u ++ [a] ++ v) =
      (q ^ 3 + 1) * q ^ (etaWord w u ++ w).length * (if a = 2 then -q else q ^ 4) *
        deltaGen q w v := by
  have hz₁ := barWord_etaWord_append_of_isAlternating0123 w hu
  have hz₂ := barWord_append_etaPrimeWord_of_isAlternating0123 w hu
  refine deltaGen_sub_core q w (etaWord w u ++ w) (barWord w ++ etaPrimeWord w u)
    (by simp [Nat.add_comm]) ha ?_ ?_ ?_ ?_ <;>
    (rcases ha with rfl | rfl <;> simp [hz₁, hz₂, List.append_assoc])

/-- Exact polynomial factorization for odd-length alternating prefixes: for $a \in \{2, 3\}$ and
$u \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*\{\mathtt{0}, \mathtt{1}\}$,
$\Delta_w(u \mathtt{2} \overline{u} a v) - \Delta_w(u \mathtt{3} \overline{u} a v) =
(q^3 + 1) q^{|\eta_w(u) \overline{w}|} d_a \Delta_w(v)$. -/
theorem deltaGen_sub_of_isAlternating0123ZeroOne (q : R) (w : List Bool) {a : Fin 4}
    {u : List (Fin 4)} (v : List (Fin 4)) (ha : a = 2 ∨ a = 3)
    (hu : IsAlternating0123ZeroOne u) :
    deltaGen q w (u ++ [2] ++ barWord4 u ++ [a] ++ v) -
        deltaGen q w (u ++ [3] ++ barWord4 u ++ [a] ++ v) =
      (q ^ 3 + 1) * q ^ (etaWord w u ++ barWord w).length * (if a = 2 then -q else q ^ 4) *
        deltaGen q w v := by
  have hz₁ := barWord_etaWord_append_of_isAlternating0123ZeroOne w hu
  have hz₂ := barWord_append_etaPrimeWord_of_isAlternating0123ZeroOne w hu
  refine deltaGen_sub_core q w (etaWord w u ++ barWord w) (barWord w ++ etaPrimeWord w u)
    (by simp [Nat.add_comm]) ha ?_ ?_ ?_ ?_ <;>
    (rcases ha with rfl | rfl <;> simp [hz₁, hz₂, List.append_assoc])

/-- Over any commutative ring $R$, if $a \in \{2, 3\}$, $u \in
(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$, and $\Delta_w(v) = 0$, then
$\Delta_w(u \mathtt{0} \overline{u} a v) = \Delta_w(u \mathtt{1} \overline{u} a v)$. -/
theorem deltaGen_eq_of_isAlternating0123 (q : R) (w : List Bool) {a : Fin 4} {u v : List (Fin 4)}
    (ha : a = 2 ∨ a = 3) (hu : IsAlternating0123 u) (hΔ : deltaGen q w v = 0) :
    deltaGen q w (u ++ [0] ++ barWord4 u ++ [a] ++ v) =
      deltaGen q w (u ++ [1] ++ barWord4 u ++ [a] ++ v) := by
  have h := deltaGen_sub_of_isAlternating0123 q w v ha hu
  rw [hΔ, mul_zero] at h
  exact sub_eq_zero.mp h

/-- Over any commutative ring $R$, if $a \in \{2, 3\}$, $u \in
(\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*\{\mathtt{0}, \mathtt{1}\}$, and
$\Delta_w(v) = 0$, then
$\Delta_w(u \mathtt{2} \overline{u} a v) = \Delta_w(u \mathtt{3} \overline{u} a v)$. -/
theorem deltaGen_eq_of_isAlternating0123ZeroOne (q : R) (w : List Bool) {a : Fin 4}
    {u v : List (Fin 4)} (ha : a = 2 ∨ a = 3) (hu : IsAlternating0123ZeroOne u)
    (hΔ : deltaGen q w v = 0) :
    deltaGen q w (u ++ [2] ++ barWord4 u ++ [a] ++ v) =
      deltaGen q w (u ++ [3] ++ barWord4 u ++ [a] ++ v) := by
  have h := deltaGen_sub_of_isAlternating0123ZeroOne q w v ha hu
  rw [hΔ, mul_zero] at h
  exact sub_eq_zero.mp h

/-! ### 3. Unconditional Vanishing of $\Delta_w(v)$ on Alternating Words -/

private def dualFin4 : Fin 4 → Fin 4
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | 3 => 0

private def flipFin4 (x : Fin 4) : Fin 4 := barFin4 (dualFin4 x)

private lemma dualFin4_dualFin4 (x : Fin 4) : dualFin4 (dualFin4 x) = x := by
  fin_cases x <;> rfl

private lemma etaWord_append_eq_append_etaPrimeWord_map_flipFin4 (w : List Bool)
    {z : List (Fin 4)} (hz : IsAlternating0123 z) :
    etaWord w z ++ w = w ++ etaPrimeWord w (z.map flipFin4) := by
  induction hz with
  | nil => simp
  | @cons₂ a b v ha hb _ ih =>
    rw [show etaWord w (a :: b :: v) ++ w = etaGen w a ++ etaGen w b ++ (etaWord w v ++ w) by
      simp [List.append_assoc], ih]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [flipFin4, dualFin4, List.append_assoc]

private lemma barWord4_dual_append_self (s : List (Fin 4)) :
    barWord4 ((s.reverse.map dualFin4) ++ s) = ((s.reverse.map dualFin4) ++ s).map flipFin4 := by
  rw [barWord4_append, List.map_append]
  congr 1
  · simp only [barWord4_def, List.map_map]
    congr 1
    ext x
    simp [flipFin4, dualFin4_dualFin4]
  · simp [barWord4_def, flipFin4, ← List.map_reverse, List.map_map]

private def IsAltPrefix (u : List (Fin 4)) : Prop :=
  ∀ i (hi : i < u.length), (Even i → u[i] = 0 ∨ u[i] = 1) ∧ (¬ Even i → u[i] = 2 ∨ u[i] = 3)

private lemma isAltPrefix_of_isAlternating0123 {u : List (Fin 4)} (hu : IsAlternating0123 u) :
    IsAltPrefix u := by
  induction hu with
  | nil => intro i hi; simp at hi
  | @cons₂ a b v ha hb _ ih =>
    intro i hi
    match i with
    | 0 => simp [ha]
    | 1 => simp [hb]
    | i + 2 =>
      have h := ih i (by simp at hi; omega)
      have hpar : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
      simpa [hpar] using h

private lemma isAlternating0123_of_isAltPrefix_even :
    ∀ m {u : List (Fin 4)}, u.length = 2 * m → IsAltPrefix u → IsAlternating0123 u
  | 0, u, hlen, _ => by cases u with | nil => exact .nil | cons _ _ => simp at hlen
  | _ + 1, [], hlen, _ => by simp at hlen
  | _ + 1, [_], hlen, _ => by simp at hlen; omega
  | m + 1, a :: b :: v, hlen, hu => by
      have ha : a = 0 ∨ a = 1 := (hu 0 (by simp)).1 ⟨0, rfl⟩
      have hb : b = 2 ∨ b = 3 := (hu 1 (by simp)).2 (by decide)
      refine .cons₂ ha hb (isAlternating0123_of_isAltPrefix_even m (by simp at hlen; omega) ?_)
      intro i hi
      have h := hu (i + 2) (by simp; omega)
      have hpar : Even (i + 2) ↔ Even i := by simp [Nat.even_add]
      simpa [hpar] using h

private lemma isAlternating0123ZeroOne_of_isAltPrefix_odd {m : ℕ} {u : List (Fin 4)}
    (hlen : u.length = 2 * m + 1) (hu : IsAltPrefix u) : IsAlternating0123ZeroOne u := by
  rw [isAlternating0123ZeroOne_iff]
  refine ⟨u.take (2 * m), u[2 * m]'(by omega), ?_, (hu (2 * m) (by omega)).1 ⟨m, by omega⟩, ?_⟩
  · refine isAlternating0123_of_isAltPrefix_even m (by simp [hlen]) fun i hi ↦ ?_
    have hi_lt : i < 2 * m := by simp [hlen] at hi; omega
    simpa [List.getElem_take] using hu i (by omega)
  · have htake := List.take_add_one (l := u) (i := 2 * m)
    rw [List.getElem?_eq_getElem (by omega), Option.toList_some] at htake
    exact (List.take_of_length_le (by omega : u.length ≤ 2 * m + 1)).symm.trans htake

private lemma isAltPrefix_append_drop {k j : ℕ} {u v : List (Fin 4)}
    (hv_len : v.length = 2 * k) (hv : IsAltPrefix v) (hu_len : u.length = j) (hu : IsAltPrefix u) :
    IsAltPrefix (u ++ v.drop j) := by
  intro i hi
  by_cases hij : i < u.length
  · simpa [List.getElem_append_left hij] using hu i hij
  · have hge : u.length ≤ i := Nat.not_lt.mp hij
    have hi_v : i < v.length := by simp [hu_len, hv_len] at hi ⊢; omega
    have hget : (u ++ v.drop j)[i] = v[i] := by
      rw [List.getElem_append_right hge, List.getElem_drop]; congr 1; omega
    simpa [hget] using hv i hi_v

private lemma isAltPrefix_barWord4_slice {k j : ℕ} {v : List (Fin 4)}
    (hjk : j + 1 ≤ k) (hv_len : v.length = 2 * k) (hv : IsAltPrefix v) :
    IsAltPrefix (barWord4 ((v.drop (j + 1)).take j)) := by
  set m := (v.drop (j + 1)).take j
  have hm_len : m.length = j := by simp [m, hv_len]; omega
  intro r hr
  have hr_lt : r < j := by simpa [hm_len] using hr
  have hget : (barWord4 m)[r] = barFin4 (v[2 * j - r]'(by omega)) := by
    simp only [barWord4_def, List.getElem_map, List.getElem_reverse, hm_len, m, List.getElem_take,
      List.getElem_drop]
    congr 2; omega
  have hpar : Even (2 * j - r) ↔ Even r := by
    have hev : Even ((2 * j - r) + r) := ⟨j, by omega⟩
    rwa [Nat.even_add] at hev
  have hvr := hv (2 * j - r) (by omega)
  rw [hget]
  exact ⟨fun he ↦ by rcases hvr.1 (hpar.mpr he) with h | h <;> simp [h],
    fun ho ↦ by rcases hvr.2 (mt hpar.mp ho) with h | h <;> simp [h]⟩

private lemma isAltPrefix_dual_drop {k : ℕ} {v : List (Fin 4)}
    (hv_len : v.length = 2 * k) (hv : IsAltPrefix v) :
    IsAltPrefix ((v.drop k).reverse.map dualFin4) := by
  set s := v.drop k
  have hs_len : s.length = k := by simp [s, hv_len]; omega
  intro r hr
  have hr_lt : r < k := by simpa [hs_len] using hr
  have hget : ((s.reverse.map dualFin4))[r] = dualFin4 (v[2 * k - 1 - r]'(by omega)) := by
    simp only [List.getElem_map, List.getElem_reverse, hs_len, s, List.getElem_drop]
    congr 2; omega
  have hpar : Even (2 * k - 1 - r) ↔ ¬ Even r := by
    constructor
    · rintro ⟨t, ht⟩ ⟨m, hm⟩; omega
    · intro hne
      rcases Nat.even_or_odd r with hev | ⟨m, rfl⟩
      · exact absurd hev hne
      · exact ⟨k - 1 - m, by omega⟩
  have hvr := hv (2 * k - 1 - r) (by omega)
  rw [hget]
  exact ⟨fun he ↦ by
      rcases hvr.2 (fun h ↦ (hpar.mp h) he) with h | h <;> simp [h, dualFin4],
    fun ho ↦ by rcases hvr.1 (hpar.mpr ho) with h | h <;> simp [h, dualFin4]⟩

/-- Over any commutative ring $R$, $\Delta_w(v) = 0$ for every alternating word
$v \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$ and every binary word $w$. -/
theorem deltaGen_eq_zero_of_isAlternating0123 (q : R) (w : List Bool) {v : List (Fin 4)}
    (hv : IsAlternating0123 v) : deltaGen q w v = 0 := by
  obtain ⟨k, hk⟩ := hv.even_length
  have hlen : v.length = 2 * k := by omega
  clear hk; revert v
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    have hclaim : ∀ j ≤ k, ∀ v' : List (Fin 4), IsAlternating0123 v' → v'.length = 2 * k →
        ∀ u : List (Fin 4), u.length = j → IsAltPrefix u →
          deltaGen q w (u ++ v'.drop j) = deltaGen q w v' := by
      intro j
      induction j with
      | zero =>
        intro _ _ _ _ u hu_len _
        cases u with | nil => simp | cons _ _ => simp at hu_len
      | succ j ih_j =>
        intro hjk v' hv' hv'_len u hu_len hu_alt
        have hv'_alt : IsAltPrefix v' := isAltPrefix_of_isAlternating0123 hv'
        set u₀ := u.take j
        set c := u[j]'(by omega)
        have hu_sp : u = u₀ ++ [c] := by
          have ht := List.take_add_one (l := u) (i := j)
          rw [List.getElem?_eq_getElem (by omega), Option.toList_some] at ht
          exact (List.take_of_length_le (by omega : u.length ≤ j + 1)).symm.trans ht
        set v'' := u ++ v'.drop (j + 1)
        have hv''_len : v''.length = 2 * k := by simp [v'', hu_len, hv'_len]; omega
        have hv''_isAlt : IsAlternating0123 v'' :=
          isAlternating0123_of_isAltPrefix_even k hv''_len
            (isAltPrefix_append_drop hv'_len hv'_alt hu_len hu_alt)
        have hv''_drop : v''.drop j = [c] ++ v'.drop (j + 1) := by
          have hv''_eq : v'' = u₀ ++ ([c] ++ v'.drop (j + 1)) := by
            simp only [v'']; conv_lhs => rw [hu_sp]
            simp [List.append_assoc]
          rw [hv''_eq, List.drop_append_of_le_length (by simp [u₀, hu_len]),
            List.drop_eq_nil_of_le (by simp [u₀, hu_len]), List.nil_append]
        set m := (v'.drop (j + 1)).take j
        set a := v'[2 * j + 1]'(by omega)
        set V := v'.drop (2 * j + 2)
        set U := barWord4 m
        have hU_len : U.length = j := by simp [U, m, hv'_len]; omega
        have hU_alt : IsAltPrefix U := isAltPrefix_barWord4_slice hjk hv'_len hv'_alt
        have ha_mem : a = 2 ∨ a = 3 :=
          (hv'_alt (2 * j + 1) (by omega)).2 (by rintro ⟨t, ht⟩; omega)
        have hV_len : V.length = 2 * (k - (j + 1)) := by simp [V, hv'_len]; omega
        have hV_isAlt : IsAlternating0123 V := by
          refine isAlternating0123_of_isAltPrefix_even (k - (j + 1)) hV_len fun i hi ↦ ?_
          have hi_lt : i < 2 * (k - (j + 1)) := by simpa [hV_len] using hi
          have h := hv'_alt (2 * j + 2 + i) (by omega)
          have hpar : Even (2 * j + 2 + i) ↔ Even i := by
            rw [show 2 * j + 2 + i = i + 2 * (j + 1) by omega, Nat.even_add]; simp
          simpa [V, List.getElem_drop, hpar] using h
        have hV_zero : deltaGen q w V = 0 := ih_k (k - (j + 1)) (by omega) hV_isAlt hV_len
        have hv'_drop_j1 : v'.drop (j + 1) = barWord4 U ++ [a] ++ V := by
          rw [barWord4_barWord4]
          have h1 : v'.drop (j + 1) = m ++ (v'.drop (j + 1)).drop j :=
            (List.take_append_drop _ _).symm
          have h2 : (v'.drop (j + 1)).drop j = [a] ++ V := by
            rw [List.drop_drop, show j + 1 + j = 2 * j + 1 by omega,
              List.drop_eq_getElem_cons (by omega)]; rfl
          rw [h1, h2, List.append_assoc]
        have hv'_drop_j : v'.drop j = [v'[j]'(by omega)] ++ v'.drop (j + 1) := by
          rw [List.drop_eq_getElem_cons (by omega)]; rfl
        have hmid : deltaGen q w (U ++ [c] ++ barWord4 U ++ [a] ++ V) =
            deltaGen q w (U ++ [v'[j]'(by omega)] ++ barWord4 U ++ [a] ++ V) := by
          rcases Nat.even_or_odd j with ⟨t, hjt⟩ | ⟨t, hjt⟩
          · have hev : Even j := ⟨t, hjt⟩
            have hU_ev : IsAlternating0123 U :=
              isAlternating0123_of_isAltPrefix_even t (by omega) hU_alt
            have h01 := deltaGen_eq_of_isAlternating0123 q w ha_mem hU_ev hV_zero
            have hc01 : c = 0 ∨ c = 1 := (hu_alt j (by omega)).1 hev
            have hd01 : v'[j]'(by omega) = 0 ∨ v'[j]'(by omega) = 1 := (hv'_alt j (by omega)).1 hev
            rcases hc01 with hc | hc <;> rcases hd01 with hd | hd <;>
              rw [hc, hd] <;> first | exact h01 | exact h01.symm
          · have ho : ¬ Even j := by rintro ⟨r, hr⟩; omega
            have hU_od : IsAlternating0123ZeroOne U :=
              isAlternating0123ZeroOne_of_isAltPrefix_odd (by omega : U.length = 2 * t + 1) hU_alt
            have h23 := deltaGen_eq_of_isAlternating0123ZeroOne q w ha_mem hU_od hV_zero
            have hc23 : c = 2 ∨ c = 3 := (hu_alt j (by omega)).2 ho
            have hd23 : v'[j]'(by omega) = 2 ∨ v'[j]'(by omega) = 3 := (hv'_alt j (by omega)).2 ho
            rcases hc23 with hc | hc <;> rcases hd23 with hd | hd <;>
              rw [hc, hd] <;> first | exact h23 | exact h23.symm
        calc deltaGen q w (u ++ v'.drop (j + 1))
            = deltaGen q w (U ++ v''.drop j) :=
                (ih_j (by omega) v'' hv''_isAlt hv''_len U hU_len hU_alt).symm
          _ = deltaGen q w (U ++ [c] ++ barWord4 U ++ [a] ++ V) := by
                rw [hv''_drop, hv'_drop_j1]; simp [List.append_assoc]
          _ = deltaGen q w (U ++ [v'[j]'(by omega)] ++ barWord4 U ++ [a] ++ V) := hmid
          _ = deltaGen q w (U ++ v'.drop j) := by
                rw [hv'_drop_j, hv'_drop_j1]; simp [List.append_assoc]
          _ = deltaGen q w v' := ih_j (by omega) v' hv' hv'_len U hU_len hU_alt
    intro v hv hv_len
    have hv_alt : IsAltPrefix v := isAltPrefix_of_isAlternating0123 hv
    set s := v.drop k
    set uPref := s.reverse.map dualFin4
    have huPref_len : uPref.length = k := by simp [uPref, s, hv_len]; omega
    have huPref_alt : IsAltPrefix uPref := isAltPrefix_dual_drop hv_len hv_alt
    rw [← hclaim k le_rfl v hv hv_len uPref huPref_len huPref_alt]
    have hz_alt : IsAlternating0123 (uPref ++ s) :=
      isAlternating0123_of_isAltPrefix_even k (by simp [uPref, s, hv_len]; omega)
        (isAltPrefix_append_drop hv_len hv_alt huPref_len huPref_alt)
    have hword : etaWord w (uPref ++ s) ++ w = w ++ etaPrimeWord w (barWord4 (uPref ++ s)) := by
      rw [barWord4_dual_append_self, etaWord_append_eq_append_etaPrimeWord_map_flipFin4 w hz_alt]
    rw [deltaGen_def, show [true] ++ etaWord w (uPref ++ s) ++ w ++ [true] =
      [true] ++ w ++ etaPrimeWord w (barWord4 (uPref ++ s)) ++ [true] by
        calc [true] ++ etaWord w (uPref ++ s) ++ w ++ [true]
            = [true] ++ (etaWord w (uPref ++ s) ++ w) ++ [true] := by simp [List.append_assoc]
          _ = _ := by rw [hword]; simp [List.append_assoc], sub_self]

end DeltaCommRing

/-! ### 4. Laurent Polynomial Specialization $\Delta_w(v) \in \mathbb{Z}[q^{\pm 1}]$ -/

/-- Laurent polynomial difference functional $\Delta_w(v) \in \mathbb{Z}[q^{\pm 1}]$. -/
noncomputable def deltaLaurent (w : List Bool) (v : List (Fin 4)) : LaurentPolynomial ℤ :=
  laurentWordMatrix12 ([true] ++ etaWord w v ++ w ++ [true]) -
    laurentWordMatrix12 ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ [true])

theorem deltaLaurent_def (w : List Bool) (v : List (Fin 4)) :
    deltaLaurent w v = laurentWordMatrix12 ([true] ++ etaWord w v ++ w ++ [true]) -
      laurentWordMatrix12 ([true] ++ w ++ etaPrimeWord w (barWord4 v) ++ [true]) := by rfl

/-- Agreement of `deltaLaurent` with `deltaGen` at $q = T^1 \in \mathbb{Z}[q^{\pm 1}]$. -/
theorem deltaLaurent_eq_deltaGen (w : List Bool) (v : List (Fin 4)) :
    deltaLaurent w v = deltaGen (LaurentPolynomial.T 1) w v := by
  rw [deltaLaurent_def, deltaGen_def, laurentWordMatrix12_def, laurentWordMatrix12_def,
    laurentWordMatrix_def, laurentWordMatrix_def]

@[simp, grind =] theorem deltaLaurent_nil (w : List Bool) : deltaLaurent w [] = 0 := by
  rw [deltaLaurent_eq_deltaGen, deltaGen_nil]

/-- Even-length alternating invariance step for `deltaLaurent` in $\mathbb{Z}[q^{\pm 1}]$. -/
theorem deltaLaurent_eq_of_isAlternating0123 (w : List Bool) {a : Fin 4} {u v : List (Fin 4)}
    (ha : a = 2 ∨ a = 3) (hu : IsAlternating0123 u) (hΔ : deltaLaurent w v = 0) :
    deltaLaurent w (u ++ [0] ++ barWord4 u ++ [a] ++ v) =
      deltaLaurent w (u ++ [1] ++ barWord4 u ++ [a] ++ v) := by
  rw [deltaLaurent_eq_deltaGen] at hΔ ⊢
  rw [deltaLaurent_eq_deltaGen]
  exact deltaGen_eq_of_isAlternating0123 (LaurentPolynomial.T 1) w ha hu hΔ

/-- Odd-length alternating invariance step for `deltaLaurent` in $\mathbb{Z}[q^{\pm 1}]$. -/
theorem deltaLaurent_eq_of_isAlternating0123ZeroOne (w : List Bool) {a : Fin 4}
    {u v : List (Fin 4)} (ha : a = 2 ∨ a = 3) (hu : IsAlternating0123ZeroOne u)
    (hΔ : deltaLaurent w v = 0) :
    deltaLaurent w (u ++ [2] ++ barWord4 u ++ [a] ++ v) =
      deltaLaurent w (u ++ [3] ++ barWord4 u ++ [a] ++ v) := by
  rw [deltaLaurent_eq_deltaGen] at hΔ ⊢
  rw [deltaLaurent_eq_deltaGen]
  exact deltaGen_eq_of_isAlternating0123ZeroOne (LaurentPolynomial.T 1) w ha hu hΔ

/-- Unconditional vanishing $\Delta_w(v) = 0$ in $\mathbb{Z}[q^{\pm 1}]$ for all
$v \in (\{\mathtt{0}, \mathtt{1}\}\{\mathtt{2}, \mathtt{3}\})^*$. -/
theorem deltaLaurent_eq_zero_of_isAlternating0123 (w : List Bool) {v : List (Fin 4)}
    (hv : IsAlternating0123 v) : deltaLaurent w v = 0 := by
  rw [deltaLaurent_eq_deltaGen]
  exact deltaGen_eq_zero_of_isAlternating0123 _ w hv

end Papers.arxiv_2212_09852
