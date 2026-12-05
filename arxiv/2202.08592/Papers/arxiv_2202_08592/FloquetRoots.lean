module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghui Liu, Zhiyi Tang, "The Hausdorff
   dimension of spectrum of a class of gerneralized Thue-Morse Hamiltonians", arXiv:2202.08592,
   https://arxiv.org/abs/2202.08592. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Floquet–Toda Trace Polynomials, Real-Rootedness, and Toda Inequalities

Transfer matrix polynomials and trace polynomials of finite one-dimensional discrete Schrödinger
potential words, Hermitian Floquet–Bloch Jacobi realizations, real-rootedness in $[-2, 2]$,
non-vanishing first derivative in the open band interior $|p(t)| < 2$, and Toda's concavity
and convexity inequalities at critical points with $|p(t)| \ge 2$, formalized under standard
Lean axioms.

## Main declarations

- `stepTransferPoly`, `listTransferPoly`, `wordTracePoly`: one-step and word $\mathrm{SL}(2,
  \mathbb{R}[X])$ Schrödinger transfer matrix polynomials and trace polynomials, with contravariant
  concatenation (`listTransferPoly_append`), unit determinant (`det_listTransferPoly`), monicity
  (`monic_wordTracePoly`), and exact degree (`natDegree_wordTracePoly`).
- `blochJacobiMatrix`, `isHermitian_blochJacobiMatrix`, `charpoly_blochJacobiMatrix`: Hermitian
  Floquet–Bloch Jacobi matrix of a potential word and the Chambers determinant identity relating
  its characteristic polynomial to `wordTracePoly vs - C (2 * cos θ)`.
- `exists_prod_X_sub_C_wordTracePoly_sub_C`, `splits_wordTracePoly_sub_C`,
  `card_roots_wordTracePoly_sub_C`, `wordTracePoly_sub_two_roots_card`,
  `wordTracePoly_add_two_roots_card`, `wordTracePoly_roots_card`: real linear splitting and exact
  root count for $p(t) = c$ whenever $c \in [-2, 2]$.
- `deriv_wordTracePoly_ne_zero_of_abs_lt_two`, `second_deriv_wordTracePoly_neg`,
  `second_deriv_wordTracePoly_pos`: non-vanishing derivative on $|p(t)| < 2$ and Toda's concavity
  and convexity inequalities at critical points with $|p(t)| \ge 2$.

## Source correspondence

Corresponds to `gtm2022.tex`:
- Section 2, lines 170–182: `stepTransferPoly`, `listTransferPoly`, `wordTracePoly`,
  `monic_wordTracePoly`, `natDegree_wordTracePoly`.
- Section 2, lines 199–207 (`\eqref{Toda}`): `blochJacobiMatrix`, `charpoly_blochJacobiMatrix`,
  `splits_wordTracePoly_sub_C`, `wordTracePoly_sub_two_roots_card`,
  `wordTracePoly_add_two_roots_card`, `deriv_wordTracePoly_ne_zero_of_abs_lt_two`,
  `second_deriv_wordTracePoly_neg`, `second_deriv_wordTracePoly_pos`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_08592

open Polynomial

/-! ### 1. Word Transfer Matrix Polynomials and Trace Polynomials -/

/-- The one-step discrete Schrödinger transfer matrix polynomial
$\begin{pmatrix} X - v & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{Mat}_2(\mathbb{R}[X])$. -/
def stepTransferPoly (v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of ![![Polynomial.X - Polynomial.C v, -1], ![1, 0]]

/-- Definitional equality for `stepTransferPoly`. -/
lemma stepTransferPoly_def (v : ℝ) :
    stepTransferPoly v = Matrix.of ![![Polynomial.X - Polynomial.C v, -1], ![1, 0]] := by rfl

/-- Entry `(0, 0)` of `stepTransferPoly v`. -/
@[simp, grind =] lemma stepTransferPoly_apply_zero_zero (v : ℝ) :
    stepTransferPoly v 0 0 = Polynomial.X - Polynomial.C v := by rfl

/-- Entry `(0, 1)` of `stepTransferPoly v`. -/
@[simp, grind =] lemma stepTransferPoly_apply_zero_one (v : ℝ) :
    stepTransferPoly v 0 1 = -1 := by rfl

/-- Entry `(1, 0)` of `stepTransferPoly v`. -/
@[simp, grind =] lemma stepTransferPoly_apply_one_zero (v : ℝ) :
    stepTransferPoly v 1 0 = 1 := by rfl

/-- Entry `(1, 1)` of `stepTransferPoly v`. -/
@[simp, grind =] lemma stepTransferPoly_apply_one_one (v : ℝ) :
    stepTransferPoly v 1 1 = 0 := by rfl

/-- Every one-step Schrödinger transfer matrix polynomial has determinant $1$. -/
@[simp, grind =] theorem det_stepTransferPoly (v : ℝ) : (stepTransferPoly v).det = 1 := by
  rw [Matrix.det_fin_two]
  simp

/-- The ordered transfer matrix polynomial $T_{v_k} \cdots T_{v_1}$ of a finite potential word
$[v_1, \dots, v_k]$, multiplying from right to left along the word. -/
def listTransferPoly : List ℝ → Matrix (Fin 2) (Fin 2) ℝ[X]
  | [] => 1
  | v :: vs => listTransferPoly vs * stepTransferPoly v

/-- Structural recursion characterization for `listTransferPoly`. -/
lemma listTransferPoly_def (vs : List ℝ) :
    listTransferPoly vs = match vs with
      | [] => 1
      | v :: ws => listTransferPoly ws * stepTransferPoly v := by
  cases vs <;> rfl

/-- Base value `listTransferPoly [] = 1`. -/
@[simp, grind =] lemma listTransferPoly_nil : listTransferPoly [] = 1 := by rfl

/-- Cons recursion `listTransferPoly (v :: vs) = listTransferPoly vs * stepTransferPoly v`. -/
@[simp, grind =] lemma listTransferPoly_cons (v : ℝ) (vs : List ℝ) :
    listTransferPoly (v :: vs) = listTransferPoly vs * stepTransferPoly v := by rfl

/-- Singleton evaluation `listTransferPoly [v] = stepTransferPoly v`. -/
lemma listTransferPoly_singleton (v : ℝ) :
    listTransferPoly [v] = stepTransferPoly v := by
  simp [listTransferPoly]

/-- Contravariant multiplicativity of `listTransferPoly` under word concatenation:
`listTransferPoly (u ++ w) = listTransferPoly w * listTransferPoly u`. -/
theorem listTransferPoly_append (u w : List ℝ) :
    listTransferPoly (u ++ w) = listTransferPoly w * listTransferPoly u := by
  induction u with
  | nil => simp
  | cons v vs ih => simp [ih, Matrix.mul_assoc]

/-- Every finite potential word transfer matrix polynomial has determinant $1$. -/
@[simp, grind =] theorem det_listTransferPoly (vs : List ℝ) :
    (listTransferPoly vs).det = 1 := by
  induction vs with
  | nil => simp
  | cons v ws ih => simp [ih]

/-- The trace polynomial $\mathrm{Tr}(T_{v_k} \cdots T_{v_1}) \in \mathbb{R}[X]$ of a finite
potential word $vs = [v_1, \dots, v_k]$. -/
def wordTracePoly (vs : List ℝ) : ℝ[X] :=
  (listTransferPoly vs).trace

/-- Definitional equality for `wordTracePoly`. -/
lemma wordTracePoly_def (vs : List ℝ) :
    wordTracePoly vs = (listTransferPoly vs).trace := by rfl

/-- Empty-word trace polynomial `wordTracePoly [] = 2`. -/
@[simp, grind =] lemma wordTracePoly_nil : wordTracePoly [] = 2 := by
  simp [wordTracePoly, Matrix.trace]

/-- Length-one trace polynomial `wordTracePoly [v] = X - C v`. -/
@[simp, grind =] lemma wordTracePoly_singleton (v : ℝ) :
    wordTracePoly [v] = Polynomial.X - Polynomial.C v := by
  simp [wordTracePoly, Matrix.trace, Fin.sum_univ_two]

/-- Length-two trace polynomial `wordTracePoly [v₁, v₂] = (X - C v₁) * (X - C v₂) - 2`. -/
lemma wordTracePoly_pair (v₁ v₂ : ℝ) :
    wordTracePoly [v₁, v₂] = (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) -
      2 := by
  simp [wordTracePoly, listTransferPoly, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  ring

/-- Cyclic invariance of the word trace polynomial under concatenation swap. -/
theorem wordTracePoly_append_comm (u w : List ℝ) :
    wordTracePoly (u ++ w) = wordTracePoly (w ++ u) := by
  rw [wordTracePoly_def, wordTracePoly_def, listTransferPoly_append, listTransferPoly_append,
    Matrix.trace_mul_comm]

private lemma listTransferPoly_entry_degrees :
    ∀ {vs : List ℝ}, vs ≠ [] →
      (listTransferPoly vs 0 0).Monic ∧
      (listTransferPoly vs 0 0).natDegree = vs.length ∧
      (listTransferPoly vs 0 1).degree < (vs.length : WithBot ℕ) ∧
      (listTransferPoly vs 1 0).Monic ∧
      (listTransferPoly vs 1 0).natDegree = vs.length - 1 ∧
      (listTransferPoly vs 1 1).degree < ((vs.length - 1 : ℕ) : WithBot ℕ)
  | [], h => absurd rfl h
  | [v], _ => by
    refine ⟨by simpa using Polynomial.monic_X_sub_C v, by simp, by simp, by simp, by simp, by simp⟩
  | v :: w :: ws, _ => by
    obtain ⟨hm00, hd00, hd01, hm10, hd10, hd11⟩ :=
      listTransferPoly_entry_degrees (List.cons_ne_nil w ws)
    let M := listTransferPoly (w :: ws)
    have hmonX : (Polynomial.X - Polynomial.C v).Monic := Polynomial.monic_X_sub_C v
    have hdegX : (Polynomial.X - Polynomial.C v).natDegree = 1 := Polynomial.natDegree_X_sub_C v
    have he00 : listTransferPoly (v :: w :: ws) 0 0 =
        M 0 0 * (Polynomial.X - Polynomial.C v) + M 0 1 := by
      simp [M, listTransferPoly_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have he01 : listTransferPoly (v :: w :: ws) 0 1 = -M 0 0 := by
      simp [M, listTransferPoly_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have he10 : listTransferPoly (v :: w :: ws) 1 0 =
        M 1 0 * (Polynomial.X - Polynomial.C v) + M 1 1 := by
      simp [M, listTransferPoly_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have he11 : listTransferPoly (v :: w :: ws) 1 1 = -M 1 0 := by
      simp [M, listTransferPoly_cons, Matrix.mul_apply, Fin.sum_univ_two]
    have hm_prod00 : (M 0 0 * (Polynomial.X - Polynomial.C v)).Monic := hm00.mul hmonX
    have hd_prod00 : (M 0 0 * (Polynomial.X - Polynomial.C v)).natDegree = (w :: ws).length + 1 :=
      by rw [hm00.natDegree_mul hmonX, hd00, hdegX]
    have hlt00 : (M 0 1).degree < (M 0 0 * (Polynomial.X - Polynomial.C v)).degree := by
      rw [Polynomial.degree_eq_natDegree hm_prod00.ne_zero, hd_prod00]
      exact lt_trans hd01 (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    have hm_prod10 : (M 1 0 * (Polynomial.X - Polynomial.C v)).Monic := hm10.mul hmonX
    have hd_prod10 : (M 1 0 * (Polynomial.X - Polynomial.C v)).natDegree = (w :: ws).length := by
      rw [hm10.natDegree_mul hmonX, hd10, hdegX]
      simp
    have hlt10 : (M 1 1).degree < (M 1 0 * (Polynomial.X - Polynomial.C v)).degree := by
      rw [Polynomial.degree_eq_natDegree hm_prod10.ne_zero, hd_prod10]
      exact lt_trans hd11 (WithBot.coe_lt_coe.mpr (Nat.sub_lt (by simp) Nat.one_pos))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [he00]; exact hm_prod00.add_of_left hlt00
    · rw [he00, Polynomial.natDegree_add_eq_left_of_degree_lt hlt00, hd_prod00]; rfl
    · rw [he01, Polynomial.degree_neg, Polynomial.degree_eq_natDegree hm00.ne_zero, hd00]
      exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)
    · rw [he10]; exact hm_prod10.add_of_left hlt10
    · rw [he10, Polynomial.natDegree_add_eq_left_of_degree_lt hlt10, hd_prod10]; simp
    · rw [he11, Polynomial.degree_neg, Polynomial.degree_eq_natDegree hm10.ne_zero, hd10]
      simp only [List.length_cons, Nat.add_one_sub_one, Nat.cast_lt]
      exact Nat.sub_lt (Nat.succ_pos _) Nat.one_pos

/-- For any nonempty potential word `vs`, `wordTracePoly vs` is a monic polynomial. -/
theorem monic_wordTracePoly {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (wordTracePoly vs).Monic := by
  have hne : vs ≠ [] := List.ne_nil_of_length_pos hvs
  obtain ⟨hm00, hd00, _, _, _, hd11⟩ := listTransferPoly_entry_degrees hne
  have htr : wordTracePoly vs = listTransferPoly vs 0 0 + listTransferPoly vs 1 1 := by
    simp [wordTracePoly, Matrix.trace, Fin.sum_univ_two]
  rw [htr]
  refine hm00.add_of_left ?_
  rw [Polynomial.degree_eq_natDegree hm00.ne_zero, hd00]
  exact lt_of_lt_of_le hd11 (WithBot.coe_le_coe.mpr (Nat.sub_le _ _))

/-- Variant of `monic_wordTracePoly` taking `vs ≠ []`. -/
theorem monic_wordTracePoly_of_ne_nil {vs : List ℝ} (hvs : vs ≠ []) :
    (wordTracePoly vs).Monic :=
  monic_wordTracePoly (Nat.succ_le_of_lt (List.length_pos_iff.mpr hvs))

/-- For every potential word `vs`, `(wordTracePoly vs).natDegree = vs.length`. -/
@[simp, grind =] theorem natDegree_wordTracePoly (vs : List ℝ) :
    (wordTracePoly vs).natDegree = vs.length := by
  cases vs with
  | nil => simp
  | cons v ws =>
    obtain ⟨hm00, hd00, _, _, _, hd11⟩ := listTransferPoly_entry_degrees (List.cons_ne_nil v ws)
    have htr : wordTracePoly (v :: ws) =
        listTransferPoly (v :: ws) 0 0 + listTransferPoly (v :: ws) 1 1 := by
      simp [wordTracePoly, Matrix.trace, Fin.sum_univ_two]
    have hlt : (listTransferPoly (v :: ws) 1 1).degree <
        (listTransferPoly (v :: ws) 0 0).degree := by
      rw [Polynomial.degree_eq_natDegree hm00.ne_zero, hd00]
      exact lt_of_lt_of_le hd11 (WithBot.coe_le_coe.mpr (Nat.sub_le _ _))
    rw [htr, Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hd00]

/-! ### 2. Floquet–Bloch Hermitian Realization and Real-Rootedness -/

/-- The $k \times k$ Hermitian Floquet–Bloch Jacobi matrix associated with a potential word
`vs` of length $k \ge 3$ and quasi-momentum $\theta \in \mathbb{R}$, with diagonal `vs[i]`, unit
off-diagonals, $e^{-i\theta}$ at `(0, k - 1)`, and $e^{i\theta}$ at `(k - 1, 0)`. -/
def blochJacobiMatrix (vs : List ℝ) (θ : ℝ) : Matrix (Fin vs.length) (Fin vs.length) ℂ :=
  Matrix.of fun (i j : Fin vs.length) ↦
    if (i : ℕ) = (j : ℕ) then (vs[i.val] : ℂ)
    else if (i : ℕ) + 1 = (j : ℕ) then 1
    else if (j : ℕ) + 1 = (i : ℕ) then 1
    else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = vs.length then Complex.exp (-Complex.I * θ)
    else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = vs.length then Complex.exp (Complex.I * θ)
    else 0

/-- Definitional equality for `blochJacobiMatrix`. -/
lemma blochJacobiMatrix_def (vs : List ℝ) (θ : ℝ) :
    blochJacobiMatrix vs θ = Matrix.of fun (i j : Fin vs.length) ↦
      if (i : ℕ) = (j : ℕ) then (vs[i.val] : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = vs.length then Complex.exp (-Complex.I * θ)
      else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = vs.length then Complex.exp (Complex.I * θ)
      else 0 := by rfl

/-- Entrywise evaluation of `blochJacobiMatrix vs θ`. -/
@[simp, grind =] lemma blochJacobiMatrix_apply (vs : List ℝ) (θ : ℝ)
    (i j : Fin vs.length) :
    blochJacobiMatrix vs θ i j =
      if (i : ℕ) = (j : ℕ) then (vs[i.val] : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) + 1 = vs.length then Complex.exp (-Complex.I * θ)
      else if (j : ℕ) = 0 ∧ (i : ℕ) + 1 = vs.length then Complex.exp (Complex.I * θ)
      else 0 := by rfl

/-- The Floquet–Bloch Jacobi matrix `blochJacobiMatrix vs θ` is Hermitian for all `vs` and `θ`. -/
theorem isHermitian_blochJacobiMatrix (vs : List ℝ) (θ : ℝ) :
    (blochJacobiMatrix vs θ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, blochJacobiMatrix_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · have hfin : j = i := Fin.ext hij.symm
    subst hfin; simp
  · have hji : (j : ℕ) ≠ (i : ℕ) := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have h2 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
      simp [h1, h2]
    · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]
        by_cases h3 : (j : ℕ) = 0 ∧ (i : ℕ) + 1 = vs.length
        · have hi0 : (i : ℕ) ≠ 0 := by omega
          simp [h3.1, h3.2, hi0, ← Complex.exp_conj]
        · by_cases h4 : (i : ℕ) = 0 ∧ (j : ℕ) + 1 = vs.length
          · have hj0 : (j : ℕ) ≠ 0 := by omega
            simp [h4.1, h4.2, hj0, ← Complex.exp_conj]
          · simp [h3, h4]

private def tridiagPolyMat (b : ℕ → ℝ) (m N : ℕ) : Matrix (Fin N) (Fin N) ℝ[X] :=
  Matrix.of fun (i j : Fin N) ↦
    if (i : ℕ) = (j : ℕ) then Polynomial.X - Polynomial.C (b (m + i))
    else if (i : ℕ) + 1 = (j : ℕ) then -1
    else if (j : ℕ) + 1 = (i : ℕ) then -1
    else 0

private lemma tridiagPolyMat_apply (b : ℕ → ℝ) (m N : ℕ) (i j : Fin N) :
    tridiagPolyMat b m N i j =
      if (i : ℕ) = (j : ℕ) then Polynomial.X - Polynomial.C (b (m + i))
      else if (i : ℕ) + 1 = (j : ℕ) then -1
      else if (j : ℕ) + 1 = (i : ℕ) then -1
      else 0 := by rfl

private lemma tridiagPolyMat_diag (b : ℕ → ℝ) (m N : ℕ) (i : Fin N) :
    tridiagPolyMat b m N i i = Polynomial.X - Polynomial.C (b (m + i)) := by
  simp [tridiagPolyMat_apply]

private lemma tridiagPolyMat_off_one {b : ℕ → ℝ} {m N : ℕ} {i j : Fin N}
    (h : (i : ℕ) + 1 = (j : ℕ)) : tridiagPolyMat b m N i j = -1 := by
  have hne : (i : ℕ) ≠ (j : ℕ) := by omega
  simp [tridiagPolyMat_apply, hne, h]

private lemma tridiagPolyMat_off_neg_one {b : ℕ → ℝ} {m N : ℕ} {i j : Fin N}
    (h : (j : ℕ) + 1 = (i : ℕ)) : tridiagPolyMat b m N i j = -1 := by
  have hne : (i : ℕ) ≠ (j : ℕ) := by omega
  have h1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
  simp [tridiagPolyMat_apply, hne, h1, h]

private lemma tridiagPolyMat_zero_entry {b : ℕ → ℝ} {m N : ℕ} {i j : Fin N}
    (h0 : (i : ℕ) ≠ (j : ℕ)) (h1 : (i : ℕ) + 1 ≠ (j : ℕ)) (h2 : (j : ℕ) + 1 ≠ (i : ℕ)) :
    tridiagPolyMat b m N i j = 0 := by
  simp [tridiagPolyMat_apply, h0, h1, h2]

private lemma det_tridiagPolyMat_zero (b : ℕ → ℝ) (m : ℕ) :
    (tridiagPolyMat b m 0).det = 1 := by simp [tridiagPolyMat]

private lemma det_tridiagPolyMat_one (b : ℕ → ℝ) (m : ℕ) :
    (tridiagPolyMat b m 1).det = Polynomial.X - Polynomial.C (b m) := by
  rw [Matrix.det_unique]; simp [tridiagPolyMat_apply]

private lemma det_tridiagPolyMat_add_two (b : ℕ → ℝ) (m N : ℕ) :
    (tridiagPolyMat b m (N + 2)).det =
      (Polynomial.X - Polynomial.C (b (m + (N + 1)))) * (tridiagPolyMat b m (N + 1)).det -
        (tridiagPolyMat b m N).det := by
  let M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ[X] := tridiagPolyMat b m (N + 2)
  have hsucc_last : (Fin.last N).castSucc.succAbove (Fin.last N) = Fin.last (N + 1) := by
    ext; simp [Fin.succAbove]
  have hsub_last : M.submatrix Fin.castSucc Fin.castSucc = tridiagPolyMat b m (N + 1) := by
    ext i j; simp [M, tridiagPolyMat_apply]
  let B := M.submatrix Fin.castSucc ((Fin.last N).castSucc.succAbove)
  have hB_det : B.det = -(tridiagPolyMat b m N).det := by
    have hlast : B (Fin.last N) (Fin.last N) = -1 := by
      change tridiagPolyMat b m (N + 2) (Fin.last N).castSucc
        ((Fin.last N).castSucc.succAbove (Fin.last N)) = -1
      rw [hsucc_last]
      exact tridiagPolyMat_off_one (by simp)
    have hzero : ∀ i : Fin N, B i.castSucc (Fin.last N) = 0 := fun i ↦ by
      have hi : (i : ℕ) < N := i.isLt
      change tridiagPolyMat b m (N + 2) i.castSucc.castSucc
        ((Fin.last N).castSucc.succAbove (Fin.last N)) = 0
      rw [hsucc_last]
      exact tridiagPolyMat_zero_entry (by simp; omega) (by simp; omega) (by simp; omega)
    have hminor : B.submatrix Fin.castSucc Fin.castSucc = tridiagPolyMat b m N := by
      ext i j
      have hsucc_j : (Fin.last N).castSucc.succAbove j.castSucc = j.castSucc.castSucc := by
        ext; simp [Fin.succAbove]
      simp [B, M, hsucc_j, tridiagPolyMat_apply]
    rw [Matrix.det_succ_column B (Fin.last N), Fin.sum_univ_castSucc]
    simp only [hzero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      Fin.succAbove_last, hminor, hlast, Fin.val_last]
    rw [Even.neg_one_pow ⟨N, rfl⟩, one_mul, neg_one_mul]
  change M.det = _
  rw [Matrix.det_succ_row M (Fin.last (N + 1)), Fin.sum_univ_castSucc,
    Finset.sum_eq_single (Fin.last N)]
  · have hM_ll : M (Fin.last (N + 1)) (Fin.last (N + 1)) =
        Polynomial.X - Polynomial.C (b (m + (N + 1))) := by simp [M, tridiagPolyMat_apply]
    have hM_lp : M (Fin.last (N + 1)) (Fin.last N).castSucc = -1 :=
      tridiagPolyMat_off_neg_one (by simp)
    simp only [Fin.succAbove_last, hsub_last, hM_ll, hM_lp]
    change (-1 : ℝ[X]) ^ ((Fin.last (N + 1) : ℕ) + ((Fin.last N).castSucc : ℕ)) * (-1) * B.det +
        (-1 : ℝ[X]) ^ ((Fin.last (N + 1) : ℕ) + (Fin.last (N + 1) : ℕ)) *
          (Polynomial.X - Polynomial.C (b (m + (N + 1)))) * (tridiagPolyMat b m (N + 1)).det = _
    simp only [hB_det, Fin.val_last, Fin.val_castSucc]
    rw [Odd.neg_one_pow ⟨N, by omega⟩, Even.neg_one_pow ⟨N + 1, rfl⟩]
    ring
  · intro j _ hj
    have hjlt : (j : ℕ) < N := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (Fin.val_ne_of_ne hj)
    have hM0 : M (Fin.last (N + 1)) j.castSucc = 0 :=
      tridiagPolyMat_zero_entry (by simp; omega) (by simp; omega) (by simp; omega)
    simp [hM0]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma det_tridiagPolyMat_cons_front (b : ℕ → ℝ) (m N : ℕ) :
    (tridiagPolyMat b m (N + 2)).det =
      (Polynomial.X - Polynomial.C (b m)) * (tridiagPolyMat b (m + 1) (N + 1)).det -
        (tridiagPolyMat b (m + 2) N).det := by
  let M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ[X] := tridiagPolyMat b m (N + 2)
  have hsub0 : M.submatrix Fin.succ Fin.succ = tridiagPolyMat b (m + 1) (N + 1) := by
    refine Matrix.ext fun i j ↦ ?_
    change tridiagPolyMat b m (N + 2) i.succ j.succ = tridiagPolyMat b (m + 1) (N + 1) i j
    by_cases hij : (i : ℕ) = (j : ℕ)
    · have hij' : i = j := Fin.ext hij
      subst hij'
      rw [tridiagPolyMat_diag, tridiagPolyMat_diag]
      have hidx : m + (i.succ : ℕ) = m + 1 + (i : ℕ) := by simp only [Fin.val_succ]; omega
      rw [hidx]
    · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · rw [tridiagPolyMat_off_one (by simp [h1]), tridiagPolyMat_off_one h1]
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
        · rw [tridiagPolyMat_off_neg_one (by simp [h2]), tridiagPolyMat_off_neg_one h2]
        · rw [tridiagPolyMat_zero_entry (by simp [hij]) (by simp [h1]) (by simp [h2]),
            tridiagPolyMat_zero_entry hij h1 h2]
  let B := M.submatrix Fin.succ ((1 : Fin (N + 2)).succAbove)
  have hB_det : B.det = -(tridiagPolyMat b (m + 2) N).det := by
    have hB0 : B 0 0 = -1 := by
      change tridiagPolyMat b m (N + 2) (Fin.succ 0) ((1 : Fin (N + 2)).succAbove 0) = -1
      exact tridiagPolyMat_off_neg_one (by simp)
    have hBcol : ∀ i : Fin N, B i.succ 0 = 0 := fun i ↦ by
      change tridiagPolyMat b m (N + 2) (Fin.succ i.succ) ((1 : Fin (N + 2)).succAbove 0) = 0
      exact tridiagPolyMat_zero_entry (by simp) (by simp) (by simp)
    have hBsub : B.submatrix Fin.succ Fin.succ = tridiagPolyMat b (m + 2) N := by
      refine Matrix.ext fun i j ↦ ?_
      have hja : (1 : Fin (N + 2)).succAbove j.succ = j.succ.succ := by
        ext; simp [Fin.succAbove]
      change tridiagPolyMat b m (N + 2) i.succ.succ ((1 : Fin (N + 2)).succAbove j.succ) =
        tridiagPolyMat b (m + 2) N i j
      rw [hja]
      by_cases hij : (i : ℕ) = (j : ℕ)
      · have hij' : i = j := Fin.ext hij
        subst hij'
        rw [tridiagPolyMat_diag, tridiagPolyMat_diag]
        have hidx : m + (i.succ.succ : ℕ) = m + 2 + (i : ℕ) := by simp only [Fin.val_succ]; omega
        rw [hidx]
      · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
        · rw [tridiagPolyMat_off_one (by simp [h1]), tridiagPolyMat_off_one h1]
        · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
          · rw [tridiagPolyMat_off_neg_one (by simp [h2]), tridiagPolyMat_off_neg_one h2]
          · rw [tridiagPolyMat_zero_entry (by simp [hij]) (by simp [h1]) (by simp [h2]),
              tridiagPolyMat_zero_entry hij h1 h2]
    rw [Matrix.det_succ_column B 0, Fin.sum_univ_succ]
    have hsa0 : (0 : Fin (N + 1)).succAbove = Fin.succ := funext fun _ ↦ rfl
    simp [hB0, hBcol, hsa0, hBsub]
  change M.det = _
  rw [Matrix.det_succ_row M 0, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hM00 : M 0 0 = Polynomial.X - Polynomial.C (b m) := by simp [M, tridiagPolyMat_apply]
  have hM01 : M 0 1 = -1 := by simp [M, tridiagPolyMat_apply]
  have hM0rest : ∀ j : Fin N, M 0 j.succ.succ = 0 := fun j ↦
    tridiagPolyMat_zero_entry (by simp) (by simp) (by simp)
  have hsa1 : (0 : Fin (N + 2)).succAbove = Fin.succ := funext fun _ ↦ rfl
  have hsa2 : (Fin.succ 0 : Fin (N + 2)) = 1 := rfl
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hM00, hsa1, hsub0, hsa2, Fin.val_one,
    hM01, hM0rest, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
  change (Polynomial.X - Polynomial.C (b m)) * (tridiagPolyMat b (m + 1) (N + 1)).det +
      (-1 : ℝ[X]) ^ (1 : ℕ) * (-1) * B.det = _
  rw [pow_one, hB_det]; ring

private def dirichletQPoly (b : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | N + 1 => (tridiagPolyMat b 1 N).det

private def prefixTransferPoly (b : ℕ → ℝ) : ℕ → Matrix (Fin 2) (Fin 2) ℝ[X]
  | 0 => 1
  | N + 1 => stepTransferPoly (b N) * prefixTransferPoly b N

private lemma prefixTransferPoly_succ_eq_tridiag (b : ℕ → ℝ) (N : ℕ) :
    prefixTransferPoly b (N + 1) = Matrix.of
      ![![(tridiagPolyMat b 0 (N + 1)).det, -dirichletQPoly b (N + 1)],
        ![(tridiagPolyMat b 0 N).det, -dirichletQPoly b N]] := by
  induction N with
  | zero =>
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [prefixTransferPoly, mul_one, Matrix.of_apply, Fin.zero_eta, Fin.isValue,
        Matrix.cons_val_zero, stepTransferPoly_apply_zero_zero]
      rw [det_tridiagPolyMat_one]
    · simp [prefixTransferPoly, stepTransferPoly, dirichletQPoly]
    · simp only [prefixTransferPoly, mul_one, Matrix.of_apply, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_one, Fin.zero_eta, Matrix.cons_val_zero, stepTransferPoly_apply_one_zero]
      rw [det_tridiagPolyMat_zero]
    · simp [prefixTransferPoly, stepTransferPoly, dirichletQPoly]
  | succ N ih =>
    change stepTransferPoly (b (N + 1)) * prefixTransferPoly b (N + 1) = _
    rw [ih]
    have hP : (tridiagPolyMat b 0 (N + 2)).det =
        (Polynomial.X - Polynomial.C (b (N + 1))) * (tridiagPolyMat b 0 (N + 1)).det -
          (tridiagPolyMat b 0 N).det := by
      simpa using det_tridiagPolyMat_add_two b 0 N
    have hQ : dirichletQPoly b (N + 2) =
        (Polynomial.X - Polynomial.C (b (N + 1))) * dirichletQPoly b (N + 1) -
          dirichletQPoly b N := by
      cases N with
      | zero =>
        rw [dirichletQPoly, dirichletQPoly, dirichletQPoly, det_tridiagPolyMat_one,
          det_tridiagPolyMat_zero]; ring
      | succ k =>
        simpa [dirichletQPoly, show 1 + (k + 1) = k + 2 by omega] using
          det_tridiagPolyMat_add_two b 1 k
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change stepTransferPoly (b (N + 1)) 0 0 * (tridiagPolyMat b 0 (N + 1)).det +
          stepTransferPoly (b (N + 1)) 0 1 * (tridiagPolyMat b 0 N).det =
        (tridiagPolyMat b 0 (N + 2)).det
      rw [stepTransferPoly_apply_zero_zero, stepTransferPoly_apply_zero_one, hP]; ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      change stepTransferPoly (b (N + 1)) 0 0 * (-dirichletQPoly b (N + 1)) +
          stepTransferPoly (b (N + 1)) 0 1 * (-dirichletQPoly b N) = -dirichletQPoly b (N + 2)
      rw [stepTransferPoly_apply_zero_zero, stepTransferPoly_apply_zero_one, hQ]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma prefixTransferPoly_congr {b₁ b₂ : ℕ → ℝ} {N : ℕ} (h : ∀ k < N, b₁ k = b₂ k) :
    prefixTransferPoly b₁ N = prefixTransferPoly b₂ N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [prefixTransferPoly]
    rw [h N (Nat.lt_succ_self N), ih fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

private lemma listTransferPoly_eq_prefixTransferPoly (vs : List ℝ) :
    listTransferPoly vs = prefixTransferPoly (fun k ↦ vs.getD k 0) vs.length := by
  induction vs using List.reverseRecOn with
  | nil => rfl
  | append_singleton u w ih =>
    rw [listTransferPoly_append, listTransferPoly_singleton, List.length_append,
      List.length_singleton, prefixTransferPoly, ih]
    have hhead : (u ++ [w]).getD u.length 0 = w := by simp [List.getD_eq_getElem?_getD]
    rw [hhead]
    congr 1
    exact prefixTransferPoly_congr fun k hk ↦ by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

/-- **Chambers / Floquet determinant identity**: for any potential word `vs` of length at least $3$
and any $\theta \in \mathbb{R}$, the characteristic polynomial of `blochJacobiMatrix vs θ` is
`wordTracePoly vs - 2 cos θ` (mapped to $\mathbb{C}[X]$). -/
theorem charpoly_blochJacobiMatrix {vs : List ℝ} (hvs : 3 ≤ vs.length) (θ : ℝ) :
    (blochJacobiMatrix vs θ).charpoly =
      (wordTracePoly vs - Polynomial.C (2 * Real.cos θ)).map (algebraMap ℝ ℂ) := by
  let n : ℕ := vs.length - 3
  have hlen : vs.length = n + 3 := by omega
  let b : ℕ → ℝ := fun k ↦ vs.getD k 0
  have hb_get : ∀ i : Fin vs.length, vs[i.val] = b i.val := fun i ↦ by
    simp [b, List.getD_eq_getElem?_getD, i.isLt]
  let f : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  let α : ℂ := Complex.exp (-Complex.I * θ)
  let β : ℂ := Complex.exp (Complex.I * θ)
  have hαβ : α * β = 1 := by
    simp only [α, β, ← Complex.exp_add]
    rw [show -Complex.I * θ + Complex.I * θ = 0 by ring, Complex.exp_zero]
  have hcos : α + β = (2 * Real.cos θ : ℂ) := by
    have he1 : α = Complex.cos θ - Complex.sin θ * Complex.I := by
      simpa [α, mul_comm, sub_eq_add_neg] using Complex.exp_mul_I (-(θ : ℂ))
    have he2 : β = Complex.cos θ + Complex.sin θ * Complex.I := by
      simpa [β, mul_comm] using Complex.exp_mul_I (θ : ℂ)
    rw [he1, he2]; push_cast; ring
  let e : Fin vs.length ≃ Fin (n + 3) := finCongr hlen
  let J : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ :=
    Matrix.of fun (i j : Fin (n + 3)) ↦
      if (i : ℕ) = (j : ℕ) then (b i : ℂ)
      else if (i : ℕ) + 1 = (j : ℕ) then 1
      else if (j : ℕ) + 1 = (i : ℕ) then 1
      else if (i : ℕ) = 0 ∧ (j : ℕ) = n + 2 then α
      else if (j : ℕ) = 0 ∧ (i : ℕ) = n + 2 then β
      else 0
  have hJ_reindex : Matrix.reindex e e (blochJacobiMatrix vs θ) = J := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, blochJacobiMatrix_apply, J,
      Matrix.of_apply, hb_get]
    have hi_val : ((e.symm i : Fin vs.length) : ℕ) = (i : ℕ) := rfl
    have hj_val : ((e.symm j : Fin vs.length) : ℕ) = (j : ℕ) := rfl
    rw [hi_val, hj_val, hlen]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · simp [h1]
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
        · simp [h1, h2]
        · simp only [h1, h2, ↓reduceIte]
          by_cases hc1 : (i : ℕ) = 0 ∧ (j : ℕ) = n + 2
          · have hc1' : (i : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 3 := ⟨hc1.1, by omega⟩
            simp [hc1, α]
          · have hc1_fin : ¬ (i = 0 ∧ (j : ℕ) = n + 2) := fun h ↦ hc1 ⟨congrArg Fin.val h.1, h.2⟩
            have hc1' : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) + 1 = n + 3) := fun h ↦ hc1 ⟨h.1, by omega⟩
            by_cases hc2 : (j : ℕ) = 0 ∧ (i : ℕ) = n + 2
            · have hc2_fin : j = 0 ∧ (i : ℕ) = n + 2 := ⟨Fin.ext hc2.1, hc2.2⟩
              simp [hc2_fin, β]
            · have hc2_fin : ¬ (j = 0 ∧ (i : ℕ) = n + 2) :=
                fun h ↦ hc2 ⟨congrArg Fin.val h.1, h.2⟩
              simp [hc1_fin, hc2_fin]
  rw [← Matrix.charpoly_reindex e (blochJacobiMatrix vs θ), hJ_reindex]
  let M : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ[X] := J.charmatrix
  have hM_diag : ∀ i : Fin (n + 3), M i i = Polynomial.X - Polynomial.C (b i : ℂ) := fun i ↦ by
    simp [M, J]
  have hM_ne : ∀ i j : Fin (n + 3), i ≠ j → M i j = -Polynomial.C (J i j) :=
    fun i j hij ↦ Matrix.charmatrix_apply_ne J i j hij
  have hJ_diag_off : ∀ {i j : Fin (n + 3)}, (i : ℕ) + 1 = (j : ℕ) → J i j = 1 := fun {i j} h ↦ by
    have hne : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [J, hne, h]
  have hJ_sub_off : ∀ {i j : Fin (n + 3)}, (j : ℕ) + 1 = (i : ℕ) → J i j = 1 := fun {i j} h ↦ by
    have hne : (i : ℕ) ≠ (j : ℕ) := by omega
    have h1 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [J, hne, h1, h]
  have hJ_0last : J 0 (Fin.last (n + 2)) = α := by
    simp [J]
  have hJ_last0 : J (Fin.last (n + 2)) 0 = β := by
    simp [J]
  have hJ_zero : ∀ {i j : Fin (n + 3)}, (i : ℕ) ≠ (j : ℕ) → (i : ℕ) + 1 ≠ (j : ℕ) →
      (j : ℕ) + 1 ≠ (i : ℕ) → ¬((i : ℕ) = 0 ∧ (j : ℕ) = n + 2) →
      ¬((j : ℕ) = 0 ∧ (i : ℕ) = n + 2) → J i j = 0 := fun {i j} h0 h1 h2 h3 h4 ↦ by
    have h3' : ¬(i = 0 ∧ (j : ℕ) = n + 2) := fun h ↦ h3 ⟨congrArg Fin.val h.1, h.2⟩
    have h4' : ¬(j = 0 ∧ (i : ℕ) = n + 2) := fun h ↦ h4 ⟨congrArg Fin.val h.1, h.2⟩
    simp [J, h0, h1, h2, h3', h4']
  have hMin0 : M.submatrix Fin.succ Fin.succ = (tridiagPolyMat b 1 (n + 2)).map f := by
    ext i j
    by_cases hij : i = j
    · subst hij; rw [Matrix.submatrix_apply, hM_diag]
      simp [tridiagPolyMat_apply, f, Nat.add_comm 1 (i : ℕ)]
    · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
      rw [Matrix.submatrix_apply, hM_ne i.succ j.succ (Fin.succ_injective _ |>.ne hij)]
      simp only [J, Matrix.of_apply, Fin.val_succ, Nat.succ_inj, hval, ↓reduceIte,
        Nat.succ_ne_zero, false_and, Matrix.map_apply, tridiagPolyMat_apply, f,
        Polynomial.coe_mapRingHom]
      split_ifs <;> simp
  let B₁ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ[X] :=
    M.submatrix Fin.succ ((1 : Fin (n + 3)).succAbove)
  have hB₁_det : B₁.det = -f (tridiagPolyMat b 2 (n + 1)).det - Polynomial.C β := by
    have hB₁_0 : B₁ 0 0 = -1 := by
      change M 1 0 = -1
      have h10 : (1 : Fin (n + 3)) ≠ 0 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
      rw [hM_ne 1 0 h10, hJ_sub_off (by simp)]; simp
    have hB₁_last : B₁ (Fin.last (n + 1)) 0 = -Polynomial.C β := by
      change M (Fin.last (n + 2)) 0 = -Polynomial.C β
      rw [hM_ne _ _ Fin.last_pos.ne', hJ_last0]
    have hB₁_mid : ∀ i : Fin n, B₁ i.castSucc.succ 0 = 0 := fun i ↦ by
      have hi : (i : ℕ) < n := i.isLt
      change M i.castSucc.succ.succ 0 = 0
      rw [hM_ne _ _ (Fin.succ_ne_zero _),
        hJ_zero (by simp) (by simp) (by simp) (by simp) (by simp; omega)]
      simp
    have hB₁_sub0 : B₁.submatrix Fin.succ Fin.succ = (tridiagPolyMat b 2 (n + 1)).map f := by
      ext i j
      have hja : (1 : Fin (n + 3)).succAbove j.succ = j.succ.succ := by
        ext; simp [Fin.succAbove]
      simp only [B₁, Matrix.submatrix_apply, hja]
      by_cases hij : i = j
      · subst hij; rw [hM_diag]
        simp [tridiagPolyMat_apply, f, show (i : ℕ) + 1 + 1 = 2 + (i : ℕ) by omega]
      · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        rw [hM_ne i.succ.succ j.succ.succ
          (Fin.succ_injective _ |>.ne (Fin.succ_injective _ |>.ne hij))]
        simp only [J, Matrix.of_apply, Fin.val_succ, Nat.succ_inj, hval, ↓reduceIte,
          Nat.succ_ne_zero, false_and, Matrix.map_apply, tridiagPolyMat_apply, f,
          Polynomial.coe_mapRingHom]
        split_ifs <;> simp
    let C₁ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X] := B₁.submatrix Fin.castSucc Fin.succ
    have hC₁_tri : C₁.IsLowerTriangular := fun i j hij ↦ by
      have hja : (1 : Fin (n + 3)).succAbove j.succ = j.succ.succ := by
        ext; simp [Fin.succAbove]
      have hij_nat : (i : ℕ) < (j : ℕ) := hij
      simp only [C₁, B₁, Matrix.submatrix_apply, hja]
      have hne_ij : (i.castSucc.succ : Fin (n + 3)) ≠ j.succ.succ := by
        intro heq; exact absurd (congrArg Fin.val heq) (by simp; omega)
      rw [hM_ne _ _ hne_ij,
        hJ_zero (by simp; omega) (by simp; omega) (by simp; omega) (by simp) (by simp)]
      simp
    have hC₁_diag : ∀ i : Fin (n + 1), C₁ i i = -1 := fun i ↦ by
      have hja : (1 : Fin (n + 3)).succAbove i.succ = i.succ.succ := by
        ext; simp [Fin.succAbove]
      simp only [C₁, B₁, Matrix.submatrix_apply, hja]
      have hne_ii : (i.castSucc.succ : Fin (n + 3)) ≠ i.succ.succ := by
        intro heq; exact absurd (congrArg Fin.val heq) (by simp)
      rw [hM_ne _ _ hne_ii, hJ_diag_off (by simp)]; simp
    have hC₁_det : C₁.det = (-1 : ℂ[X]) ^ (n + 1) := by
      rw [Matrix.det_of_isLowerTriangular C₁ hC₁_tri]; simp [hC₁_diag]
    rw [Matrix.det_succ_column B₁ 0, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hsa0 : (0 : Fin (n + 2)).succAbove = Fin.succ := funext fun _ ↦ rfl
    simp only [Fin.val_zero, add_zero, pow_zero, one_mul, hB₁_0, hsa0, hB₁_sub0, hB₁_mid,
      mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hdet_map : ((tridiagPolyMat b 2 (n + 1)).map f).det =
        f (tridiagPolyMat b 2 (n + 1)).det := by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_det f (tridiagPolyMat b 2 (n + 1))).symm
    change (-1 : ℂ[X]) * ((tridiagPolyMat b 2 (n + 1)).map f).det +
        (-1 : ℂ[X]) ^ ((Fin.last (n + 1) : ℕ) + 0) * B₁ (Fin.last (n + 1)) 0 *
          (B₁.submatrix (Fin.last (n + 1)).succAbove Fin.succ).det = _
    have hsub_C₁ : B₁.submatrix (Fin.last (n + 1)).succAbove Fin.succ = C₁ := by
      ext i j; simp [C₁]
    rw [hdet_map, hB₁_last, hsub_C₁, hC₁_det, Fin.val_last, add_zero]
    have hpow : (-1 : ℂ[X]) ^ (n + 1) * -Polynomial.C β * (-1 : ℂ[X]) ^ (n + 1) =
        -Polynomial.C β := by
      calc (-1 : ℂ[X]) ^ (n + 1) * -Polynomial.C β * (-1 : ℂ[X]) ^ (n + 1)
          = (-1 : ℂ[X]) ^ ((n + 1) + (n + 1)) * -Polynomial.C β := by rw [pow_add]; ring
        _ = -Polynomial.C β := by rw [Even.neg_one_pow ⟨n + 1, by omega⟩, one_mul]
    rw [hpow]; ring
  let B₂ : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ[X] := M.submatrix Fin.succ Fin.castSucc
  have hB₂_det : B₂.det = (-1 : ℂ[X]) ^ (n + 2) *
      (Polynomial.C β * f (tridiagPolyMat b 1 (n + 1)).det + 1) := by
    have hB₂_0 : B₂ (Fin.last (n + 1)) 0 = -Polynomial.C β := by
      change M (Fin.last (n + 2)) 0 = -Polynomial.C β
      rw [hM_ne _ _ Fin.last_pos.ne', hJ_last0]
    have hB₂_last : B₂ (Fin.last (n + 1)) (Fin.last (n + 1)) = -1 := by
      change M (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc = -1
      have hne_ll : (Fin.last (n + 2) : Fin (n + 3)) ≠ (Fin.last (n + 1)).castSucc := by
        intro heq; exact absurd (congrArg Fin.val heq) (by simp)
      rw [hM_ne _ _ hne_ll, hJ_sub_off (by simp)]; simp
    have hB₂_mid : ∀ j : Fin n, B₂ (Fin.last (n + 1)) j.castSucc.succ = 0 := fun j ↦ by
      have hj : (j : ℕ) < n := j.isLt
      change M (Fin.last (n + 2)) j.castSucc.succ.castSucc = 0
      have hne_m : (Fin.last (n + 2) : Fin (n + 3)) ≠ j.castSucc.succ.castSucc := by
        intro heq; exact absurd (congrArg Fin.val heq) (by simp; omega)
      rw [hM_ne _ _ hne_m,
        hJ_zero (by simp; omega) (by simp; omega) (by simp; omega) (by simp) (by simp)]
      simp
    have hB₂_sub0 : B₂.submatrix Fin.castSucc Fin.succ = (tridiagPolyMat b 1 (n + 1)).map f := by
      ext i j
      by_cases hij : i = j
      · subst hij
        have heq_idx : (i.castSucc.succ : Fin (n + 3)) = i.succ.castSucc := by ext; simp
        simp only [B₂, Matrix.submatrix_apply, heq_idx, hM_diag]
        simp [tridiagPolyMat_apply, f, Nat.add_comm 1 (i : ℕ)]
      · have hval : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
        have hne_ij : (i.castSucc.succ : Fin (n + 3)) ≠ j.succ.castSucc := by
          intro heq; exact hval (by simpa using congrArg Fin.val heq)
        simp only [B₂, Matrix.submatrix_apply, hM_ne _ _ hne_ij]
        have hi_lt : (i : ℕ) < n + 1 := i.isLt
        have hj_lt : (j : ℕ) < n + 1 := j.isLt
        simp only [J, Matrix.of_apply, Fin.val_succ, Fin.val_castSucc, Matrix.map_apply,
          tridiagPolyMat_apply, hval, ↓reduceIte, f, Polynomial.coe_mapRingHom]
        split_ifs <;> try omega
        all_goals simp
    let C₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ[X] := B₂.submatrix Fin.castSucc Fin.castSucc
    have hC₂_tri : C₂.IsUpperTriangular := fun i j hij ↦ by
      have hij_nat : (j : ℕ) < (i : ℕ) := hij
      have hi_lt : (i : ℕ) < n + 1 := i.isLt
      change M i.castSucc.succ j.castSucc.castSucc = 0
      have hne_ij : (i.castSucc.succ : Fin (n + 3)) ≠ j.castSucc.castSucc := by
        intro heq; exact absurd (congrArg Fin.val heq) (by simp; omega)
      rw [hM_ne _ _ hne_ij,
        hJ_zero (by simp; omega) (by simp; omega) (by simp; omega) (by simp) (by simp; omega)]
      simp
    have hC₂_diag : ∀ i : Fin (n + 1), C₂ i i = -1 := fun i ↦ by
      change M i.castSucc.succ i.castSucc.castSucc = -1
      have hne_ii : (i.castSucc.succ : Fin (n + 3)) ≠ i.castSucc.castSucc := by
        intro heq; exact absurd (congrArg Fin.val heq) (by simp)
      rw [hM_ne _ _ hne_ii, hJ_sub_off (by simp)]; simp
    have hC₂_det : C₂.det = (-1 : ℂ[X]) ^ (n + 1) := by
      rw [Matrix.det_of_isUpperTriangular hC₂_tri]; simp [hC₂_diag]
    rw [Matrix.det_succ_row B₂ (Fin.last (n + 1)), Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have hsa0 : (0 : Fin (n + 2)).succAbove = Fin.succ := funext fun _ ↦ rfl
    simp only [Fin.val_last, Fin.val_zero, add_zero, hB₂_0, Fin.succAbove_last, hsa0, hB₂_sub0,
      hB₂_mid, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have hdet_map : ((tridiagPolyMat b 1 (n + 1)).map f).det =
        f (tridiagPolyMat b 1 (n + 1)).det := by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_det f (tridiagPolyMat b 1 (n + 1))).symm
    have hC₂_eq : B₂.submatrix Fin.castSucc (Fin.last (n + 1)).succAbove = C₂ := by
      ext i j; simp [C₂]
    have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
    change (-1 : ℂ[X]) ^ (n + 1) * -Polynomial.C β * ((tridiagPolyMat b 1 (n + 1)).map f).det +
        (-1 : ℂ[X]) ^ (n + 1 + ((Fin.last n).succ : ℕ)) *
          B₂ (Fin.last (n + 1)) (Fin.last n).succ *
          (B₂.submatrix Fin.castSucc (Fin.last n).succ.succAbove).det = _
    rw [hlast_succ, hB₂_last, hC₂_eq, hC₂_det, hdet_map, Fin.val_last,
      show n + 2 = (n + 1) + 1 by omega, pow_succ]
    have hsq_even : (-1 : ℂ[X]) ^ (n + 1 + (n + 1)) = 1 := Even.neg_one_pow ⟨n + 1, rfl⟩
    have hp_sq : (-1 : ℂ[X]) ^ (n + 1) * (-1 : ℂ[X]) ^ (n + 1) = 1 := by
      rw [← pow_add]; exact hsq_even
    calc (-1 : ℂ[X]) ^ (n + 1) * -Polynomial.C β * f (tridiagPolyMat b 1 (n + 1)).det +
          (-1 : ℂ[X]) ^ (n + 1 + (n + 1)) * -1 * ((-1 : ℂ[X]) ^ (n + 1))
        = ((-1 : ℂ[X]) ^ (n + 1) * (-1 : ℂ[X]) ^ (n + 1)) * ((-1 : ℂ[X]) ^ (n + 1)) *
            -Polynomial.C β * f (tridiagPolyMat b 1 (n + 1)).det +
            1 * -1 * ((-1 : ℂ[X]) ^ (n + 1)) := by rw [hp_sq, hsq_even]; ring
      _ = ((-1 : ℂ[X]) ^ (n + 1)) * (-1) *
            (Polynomial.C β * f (tridiagPolyMat b 1 (n + 1)).det + 1) := by rw [hp_sq]; ring
  change M.det = _
  rw [Matrix.det_succ_row M 0, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have hM00 : M 0 0 = Polynomial.X - Polynomial.C (b 0 : ℂ) := hM_diag 0
  have hM01 : M 0 1 = -1 := by
    have h01 : (0 : Fin (n + 3)) ≠ 1 := by intro h; exact absurd (congrArg Fin.val h) (by simp)
    rw [hM_ne 0 1 h01, hJ_diag_off (by simp)]; simp
  have hM0last : M 0 (Fin.last (n + 2)) = -Polynomial.C α := by
    rw [hM_ne _ _ Fin.last_pos.ne, hJ_0last]
  have hM0mid : ∀ j : Fin n, M 0 j.castSucc.succ.succ = 0 := fun j ↦ by
    have hj : (j : ℕ) < n := j.isLt
    rw [hM_ne _ _ (Fin.succ_ne_zero _).symm,
      hJ_zero (by simp) (by simp) (by simp) (by simp; omega) (by simp)]
    simp
  have hsa_0 : (0 : Fin (n + 3)).succAbove = Fin.succ := funext fun _ ↦ rfl
  have hsa_last : (Fin.last (n + 2)).succAbove = Fin.castSucc := Fin.succAbove_last
  have hlast_eq : ((Fin.last n).succ.succ : Fin (n + 3)) = Fin.last (n + 2) := by ext; simp
  simp only [Fin.val_zero, zero_add, pow_zero, one_mul, hM00, hsa_0, hMin0,
    show (Fin.succ 0 : Fin (n + 3)) = 1 from rfl, Fin.val_one, pow_one, hM01, hM0mid,
    mul_zero, zero_mul, Finset.sum_const_zero, zero_add, hlast_eq, hsa_last, hM0last,
    Fin.val_last]
  have hdet_map : ((tridiagPolyMat b 1 (n + 2)).map f).det =
      f (tridiagPolyMat b 1 (n + 2)).det := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det f (tridiagPolyMat b 1 (n + 2))).symm
  change (Polynomial.X - Polynomial.C (b 0 : ℂ)) * ((tridiagPolyMat b 1 (n + 2)).map f).det +
      ((-1 : ℂ[X]) * (-1) * B₁.det + (-1 : ℂ[X]) ^ (n + 2) * -Polynomial.C α * B₂.det) = _
  rw [hdet_map, hB₁_det, hB₂_det]
  have hlast_term : (-1 : ℂ[X]) ^ (n + 2) * -Polynomial.C α *
      ((-1 : ℂ[X]) ^ (n + 2) * (Polynomial.C β * f (tridiagPolyMat b 1 (n + 1)).det + 1)) =
      -f (tridiagPolyMat b 1 (n + 1)).det - Polynomial.C α := by
    have hp2 : (-1 : ℂ[X]) ^ (n + 2) * (-1 : ℂ[X]) ^ (n + 2) = 1 := by
      rw [← pow_add, Even.neg_one_pow ⟨n + 2, by omega⟩]
    calc (-1 : ℂ[X]) ^ (n + 2) * -Polynomial.C α *
          ((-1 : ℂ[X]) ^ (n + 2) * (Polynomial.C β * f (tridiagPolyMat b 1 (n + 1)).det + 1))
        = ((-1 : ℂ[X]) ^ (n + 2) * (-1 : ℂ[X]) ^ (n + 2)) *
            (-Polynomial.C (α * β) * f (tridiagPolyMat b 1 (n + 1)).det - Polynomial.C α) := by
            simp only [Polynomial.C_mul]; ring
      _ = -f (tridiagPolyMat b 1 (n + 1)).det - Polynomial.C α := by
          rw [hp2, one_mul, hαβ, Polynomial.C_1, neg_one_mul]
  rw [hlast_term]
  have htr : wordTracePoly vs =
      (tridiagPolyMat b 0 (n + 3)).det - (tridiagPolyMat b 1 (n + 1)).det := by
    rw [wordTracePoly_def, listTransferPoly_eq_prefixTransferPoly, hlen,
      prefixTransferPoly_succ_eq_tridiag]
    change (Matrix.of
      ![![(tridiagPolyMat b 0 (n + 3)).det, -dirichletQPoly b (n + 3)],
        ![(tridiagPolyMat b 0 (n + 2)).det, -dirichletQPoly b (n + 2)]]).trace = _
    simp [Matrix.trace, Fin.sum_univ_two, dirichletQPoly, sub_eq_add_neg]
  have hfront : (tridiagPolyMat b 0 (n + 3)).det =
      (Polynomial.X - Polynomial.C (b 0)) * (tridiagPolyMat b 1 (n + 2)).det -
        (tridiagPolyMat b 2 (n + 1)).det := det_tridiagPolyMat_cons_front b 0 (n + 1)
  rw [htr, hfront]
  have hf_X : f (Polynomial.X - Polynomial.C (b 0)) = Polynomial.X - Polynomial.C (b 0 : ℂ) := by
    simp [f]
  have hf_cos : f (Polynomial.C 2) * f (Polynomial.C (Real.cos θ)) =
      Polynomial.C α + Polynomial.C β := by
    simp only [f, Polynomial.coe_mapRingHom, Polynomial.map_C, Complex.coe_algebraMap,
      ← Polynomial.C_mul, ← Polynomial.C_add, hcos]
    norm_cast
  change (Polynomial.X - Polynomial.C (b 0 : ℂ)) * f (tridiagPolyMat b 1 (n + 2)).det +
      ((-1 : ℂ[X]) * (-1) * (-f (tridiagPolyMat b 2 (n + 1)).det - Polynomial.C β) +
        (-f (tridiagPolyMat b 1 (n + 1)).det - Polynomial.C α)) =
    f ((Polynomial.X - Polynomial.C (b 0)) * (tridiagPolyMat b 1 (n + 2)).det -
        (tridiagPolyMat b 2 (n + 1)).det - (tridiagPolyMat b 1 (n + 1)).det -
        Polynomial.C (2 * Real.cos θ))
  simp only [map_sub, map_mul, hf_X]
  change _ = _ - f (Polynomial.C 2) * f (Polynomial.C (Real.cos θ))
  rw [hf_cos]
  ring

/-- Real linear factorization of `wordTracePoly vs - C c` for `1 ≤ vs.length` and
$c \in [-2, 2]$. -/
theorem exists_prod_X_sub_C_wordTracePoly_sub_C {vs : List ℝ} (hvs : 1 ≤ vs.length)
    {c : ℝ} (hc : c ∈ Set.Icc (-2 : ℝ) 2) :
    ∃ r : Fin vs.length → ℝ,
      wordTracePoly vs - Polynomial.C c = ∏ i : Fin vs.length, (Polynomial.X - Polynomial.C (r i))
    := by
  rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, ws⟩⟩⟩
  · simp at hvs
  · refine ⟨fun _ ↦ v₁ + c, ?_⟩
    simp only [wordTracePoly_singleton, List.length_singleton, Fin.prod_univ_one, Polynomial.C_add]
    ring
  · have hdisc : 0 ≤ (v₁ - v₂) ^ 2 + 4 * (2 + c) := by
      have hc1 : -2 ≤ c := hc.1
      nlinarith [sq_nonneg (v₁ - v₂)]
    let s := Real.sqrt ((v₁ - v₂) ^ 2 + 4 * (2 + c))
    have hs_sq : s ^ 2 = (v₁ - v₂) ^ 2 + 4 * (2 + c) := Real.sq_sqrt hdisc
    refine ⟨![(v₁ + v₂ - s) / 2, (v₁ + v₂ + s) / 2], ?_⟩
    rw [wordTracePoly_pair]
    change (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) - 2 -
        Polynomial.C c =
      ∏ i : Fin 2, (Polynomial.X - Polynomial.C (![(v₁ + v₂ - s) / 2, (v₁ + v₂ + s) / 2] i))
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have h2 : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
    rw [h2]
    let a : ℝ := (v₁ + v₂ - s) / 2
    let b : ℝ := (v₁ + v₂ + s) / 2
    have hconst : v₁ * v₂ - 2 - c = a * b := by
      have : a * b = ((v₁ + v₂) ^ 2 - s ^ 2) / 4 := by dsimp [a, b]; ring
      rw [this, hs_sq]; ring
    have hsum : v₁ + v₂ = a + b := by dsimp [a, b]; ring
    calc (Polynomial.X - Polynomial.C v₁) * (Polynomial.X - Polynomial.C v₂) - Polynomial.C 2 -
          Polynomial.C c
        = Polynomial.X ^ 2 - Polynomial.C (v₁ + v₂) * Polynomial.X +
            Polynomial.C (v₁ * v₂ - 2 - c) := by
          simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) := by
          rw [hsum, hconst]
      _ = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
          simp only [Polynomial.C_add, Polynomial.C_mul]; ring
  · let θ := Real.arccos (c / 2)
    have hcos : 2 * Real.cos θ = c := by
      rw [Real.cos_arccos (by linarith [hc.1]) (by linarith [hc.2])]; ring
    let hH := isHermitian_blochJacobiMatrix (v₁ :: v₂ :: v₃ :: ws) θ
    refine ⟨hH.eigenvalues, ?_⟩
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
    have hcp := charpoly_blochJacobiMatrix (vs := v₁ :: v₂ :: v₃ :: ws) (by simp) θ
    rw [hcos] at hcp
    rw [← hcp, hH.charpoly_eq]
    simp [Polynomial.map_prod]

/-- For every nonempty potential word `vs` and every $c \in [-2, 2]$, the polynomial
`wordTracePoly vs - C c` splits into linear factors over $\mathbb{R}$. -/
theorem splits_wordTracePoly_sub_C {vs : List ℝ} (hvs : 1 ≤ vs.length) {c : ℝ}
    (hc : c ∈ Set.Icc (-2 : ℝ) 2) :
    (wordTracePoly vs - Polynomial.C c).Splits := by
  obtain ⟨r, hr⟩ := exists_prod_X_sub_C_wordTracePoly_sub_C hvs hc
  rw [hr]
  exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (r i)

/-- For every nonempty potential word `vs` and every $c \in [-2, 2]$, `wordTracePoly vs - C c`
has `vs.length` real roots counted with multiplicity. -/
theorem card_roots_wordTracePoly_sub_C {vs : List ℝ} (hvs : 1 ≤ vs.length) {c : ℝ}
    (hc : c ∈ Set.Icc (-2 : ℝ) 2) :
    (wordTracePoly vs - Polynomial.C c).roots.card = vs.length := by
  obtain ⟨r, hr⟩ := exists_prod_X_sub_C_wordTracePoly_sub_C hvs hc
  rw [hr, Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (r i)

/-- Floquet upper band-edge root count: `wordTracePoly vs - 2` has `vs.length` real roots counted
with multiplicity. -/
theorem wordTracePoly_sub_two_roots_card {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (wordTracePoly vs - 2).roots.card = vs.length := by
  have h2 : (2 : ℝ[X]) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
  rw [h2]
  exact card_roots_wordTracePoly_sub_C hvs ⟨by norm_num, by norm_num⟩

/-- Floquet lower band-edge root count: `wordTracePoly vs + 2` has `vs.length` real roots counted
with multiplicity. -/
theorem wordTracePoly_add_two_roots_card {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (wordTracePoly vs + 2).roots.card = vs.length := by
  have h2 : wordTracePoly vs + 2 = wordTracePoly vs - Polynomial.C (-2) := by
    rw [Polynomial.C_neg, map_ofNat Polynomial.C 2, sub_neg_eq_add]
  rw [h2]
  exact card_roots_wordTracePoly_sub_C hvs ⟨by norm_num, by norm_num⟩

/-- Band-center root count: `wordTracePoly vs` has `vs.length` real roots counted with
multiplicity. -/
theorem wordTracePoly_roots_card {vs : List ℝ} (hvs : 1 ≤ vs.length) :
    (wordTracePoly vs).roots.card = vs.length := by
  simpa using card_roots_wordTracePoly_sub_C hvs (c := 0) ⟨by norm_num, by norm_num⟩

/-! ### 3. Non-Vanishing Interior Derivative and Toda's Concavity Inequality -/

private def evalComplexHom (t : ℝ) : ℝ[X] →+* ℂ :=
  (algebraMap ℝ ℂ).comp (Polynomial.evalRingHom t)

private def blochStateVec {vs : List ℝ} (hvs : 3 ≤ vs.length) (θ : ℝ)
    (u : Fin vs.length → ℂ) (m : ℕ) : Fin 2 → ℂ :=
  if hm0 : m = 0 then
    ![u ⟨0, by omega⟩, Complex.exp (-Complex.I * θ) * u ⟨vs.length - 1, by omega⟩]
  else if hmk : m < vs.length then
    ![u ⟨m, hmk⟩, u ⟨m - 1, by omega⟩]
  else
    ![Complex.exp (Complex.I * θ) * u ⟨0, by omega⟩, u ⟨vs.length - 1, by omega⟩]

private lemma blochStateVec_step {vs : List ℝ} (hvs : 3 ≤ vs.length) (θ t : ℝ)
    {u : Fin vs.length → ℂ} (hu : Matrix.mulVec (blochJacobiMatrix vs θ) u = (t : ℂ) • u)
    {m : ℕ} (hm : m < vs.length) :
    blochStateVec hvs θ u (m + 1) =
      Matrix.mulVec ((stepTransferPoly vs[m]).map (evalComplexHom t))
        (blochStateVec hvs θ u m) := by
  let k := vs.length
  have hk : 3 ≤ k := hvs
  have hrow := congrFun hu ⟨m, hm⟩
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hrow
  have step_vec : ∀ a b : ℂ,
      Matrix.mulVec ((stepTransferPoly vs[m]).map (evalComplexHom t)) ![a, b] =
        ![((t : ℂ) - (vs[m] : ℂ)) * a - b, a] := fun a b ↦ by
    ext r; fin_cases r
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, evalComplexHom]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, evalComplexHom]
  by_cases hm0 : m = 0
  · subst hm0
    have hij_sum : ∑ j : Fin k, blochJacobiMatrix vs θ ⟨0, by omega⟩ j * u j =
        (vs[0] : ℂ) * u ⟨0, by omega⟩ + u ⟨1, by omega⟩ +
          Complex.exp (-Complex.I * θ) * u ⟨k - 1, by omega⟩ := by
      let i0 : Fin k := ⟨0, by omega⟩
      let i1 : Fin k := ⟨1, by omega⟩
      let ik : Fin k := ⟨k - 1, by omega⟩
      have h01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
      have h0k : i0 ≠ ik := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, ik]; omega)
      have h1k : i1 ≠ ik := by intro h; exact absurd (congrArg Fin.val h) (by simp [i1, ik]; omega)
      have hs : (Finset.univ : Finset (Fin k)) =
          insert i0 (insert i1 (insert ik ((Finset.univ.erase i0).erase i1 |>.erase ik))) := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, ne_eq, true_iff]
        tauto
      rw [hs, Finset.sum_insert (by simp [h01, h0k]), Finset.sum_insert (by simp [h1k]),
        Finset.sum_insert (by simp)]
      have hrest : ∑ j ∈ ((Finset.univ.erase i0).erase i1).erase ik,
          blochJacobiMatrix vs θ i0 j * u j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        simp only [Finset.mem_erase, ne_eq] at hj
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj.2.2.1 (Fin.ext h)
        have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj.2.1 (Fin.ext h)
        have hjk : (j : ℕ) + 1 ≠ k := fun h ↦ hj.1 (Fin.ext (by simp [ik]; omega))
        have hj_not : ¬((j : ℕ) = 0 ∧ 0 + 1 = vs.length) := fun h ↦ hj0 h.1
        simp only [blochJacobiMatrix_apply, i0, hj0.symm, hj1.symm, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceIte, hj_not]
        split_ifs with hc
        · exfalso; exact hjk hc.2
        · simp
      rw [hrest, add_zero]
      have he0 : blochJacobiMatrix vs θ i0 i0 = (vs[0] : ℂ) := by simp [blochJacobiMatrix_apply, i0]
      have he1 : blochJacobiMatrix vs θ i0 i1 = 1 := by simp [blochJacobiMatrix_apply, i0, i1]
      have hek : blochJacobiMatrix vs θ i0 ik = Complex.exp (-Complex.I * θ) := by
        have hne_nil : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
        have h1k' : (1 : ℕ) ≠ (ik : ℕ) := by simp [ik]; omega
        have hk0' : (ik : ℕ) + 1 ≠ 0 := by simp
        have hcond : (0 : ℕ) = 0 ∧ (ik : ℕ) + 1 = vs.length := by simp [ik, k]; omega
        have h0k' : (0 : ℕ) ≠ (ik : ℕ) := by simp [ik]; omega
        simp [blochJacobiMatrix_apply, i0, h0k', h1k', hcond, hne_nil]
      rw [he0, he1, hek]; ring
    rw [hij_sum] at hrow
    have h1lt : 1 < vs.length := by omega
    simp only [blochStateVec, Nat.succ_ne_zero, ↓reduceDIte, h1lt]
    rw [step_vec]
    ext r; fin_cases r
    · change u ⟨1, h1lt⟩ = ((t : ℂ) - (vs[0] : ℂ)) * u ⟨0, hm⟩ -
        Complex.exp (-Complex.I * θ) * u ⟨k - 1, by omega⟩
      linear_combination hrow
    · simp
  · by_cases hmk : m + 1 < vs.length
    · have hij_sum : ∑ j : Fin k, blochJacobiMatrix vs θ ⟨m, hm⟩ j * u j =
          u ⟨m - 1, by omega⟩ + (vs[m] : ℂ) * u ⟨m, hm⟩ + u ⟨m + 1, hmk⟩ := by
        let im1 : Fin k := ⟨m - 1, by omega⟩
        let im0 : Fin k := ⟨m, hm⟩
        let ip1 : Fin k := ⟨m + 1, hmk⟩
        have h_a : im1 ≠ im0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [im1, im0]; omega)
        have h_b : im1 ≠ ip1 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [im1, ip1])
        have h_c : im0 ≠ ip1 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [im0, ip1])
        have hs : (Finset.univ : Finset (Fin k)) =
            insert im1 (insert im0 (insert ip1 ((Finset.univ.erase im1).erase im0 |>.erase ip1))) :=
          by ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, ne_eq,
            true_iff]; tauto
        rw [hs, Finset.sum_insert (by simp [h_a, h_b]), Finset.sum_insert (by simp [h_c]),
          Finset.sum_insert (by simp)]
        have hrest : ∑ j ∈ ((Finset.univ.erase im1).erase im0).erase ip1,
            blochJacobiMatrix vs θ im0 j * u j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_erase, ne_eq] at hj
          have hj_m1 : (j : ℕ) + 1 ≠ m := fun h ↦ hj.2.2.1 (Fin.ext (by simp [im1]; omega))
          have hj_m0 : (j : ℕ) ≠ m := fun h ↦ hj.2.1 (Fin.ext h)
          have hj_p1 : m + 1 ≠ (j : ℕ) := fun h ↦ hj.1 (Fin.ext (by simp [ip1]; omega))
          simp only [blochJacobiMatrix_apply, im0, hj_m0.symm, hj_p1, hj_m1, hm0, false_and,
            ↓reduceIte]
          split_ifs with hc
          · exfalso; omega
          · simp
        rw [hrest, add_zero]
        have he_m1 : blochJacobiMatrix vs θ im0 im1 = 1 := by
          have hm1' : (im0 : ℕ) ≠ (im1 : ℕ) := Fin.val_ne_of_ne h_a.symm
          have hm2' : (im0 : ℕ) + 1 ≠ (im1 : ℕ) := by simp [im0, im1]; omega
          have hm3' : (im1 : ℕ) + 1 = (im0 : ℕ) := by simp [im0, im1]; omega
          simp [blochJacobiMatrix_apply, hm1', hm2', hm3']
        have he_m0 : blochJacobiMatrix vs θ im0 im0 = (vs[m] : ℂ) := by
          simp [blochJacobiMatrix_apply, im0]
        have he_p1 : blochJacobiMatrix vs θ im0 ip1 = 1 := by
          have hp1' : (im0 : ℕ) ≠ (ip1 : ℕ) := Fin.val_ne_of_ne h_c
          have hp2' : (im0 : ℕ) + 1 = (ip1 : ℕ) := by simp [im0, ip1]
          simp [blochJacobiMatrix_apply, hp1', hp2']
        rw [he_m1, he_m0, he_p1]; ring
      rw [hij_sum] at hrow
      simp only [blochStateVec, Nat.succ_ne_zero, hm0, hm, hmk, ↓reduceDIte, Nat.add_sub_cancel]
      rw [step_vec]
      ext r; fin_cases r
      · change u ⟨m + 1, hmk⟩ = ((t : ℂ) - (vs[m] : ℂ)) * u ⟨m, hm⟩ - u ⟨m - 1, by omega⟩
        linear_combination hrow
      · simp
    · have hmeq : m = vs.length - 1 := by omega
      have hij_sum : ∑ j : Fin k, blochJacobiMatrix vs θ ⟨m, hm⟩ j * u j =
          Complex.exp (Complex.I * θ) * u ⟨0, by omega⟩ + u ⟨m - 1, by omega⟩ +
            (vs[m] : ℂ) * u ⟨m, hm⟩ := by
        let i0 : Fin k := ⟨0, by omega⟩
        let im1 : Fin k := ⟨m - 1, by omega⟩
        let im0 : Fin k := ⟨m, hm⟩
        have h_a : i0 ≠ im1 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [i0, im1]; omega)
        have h_b : i0 ≠ im0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [i0, im0]; omega)
        have h_c : im1 ≠ im0 := by
          intro h; exact absurd (congrArg Fin.val h) (by simp [im1, im0]; omega)
        have hs : (Finset.univ : Finset (Fin k)) =
            insert i0 (insert im1 (insert im0 ((Finset.univ.erase i0).erase im1 |>.erase im0))) :=
          by ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_erase, ne_eq,
            true_iff]; tauto
        rw [hs, Finset.sum_insert (by simp [h_a, h_b]), Finset.sum_insert (by simp [h_c]),
          Finset.sum_insert (by simp)]
        have hrest : ∑ j ∈ ((Finset.univ.erase i0).erase im1).erase im0,
            blochJacobiMatrix vs θ im0 j * u j = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_erase, ne_eq] at hj
          have hj_0 : (j : ℕ) ≠ 0 := fun h ↦ hj.2.2.1 (Fin.ext h)
          have hj_m1 : (j : ℕ) + 1 ≠ m := fun h ↦ hj.2.1 (Fin.ext (by simp [im1]; omega))
          have hj_m0 : (j : ℕ) ≠ m := fun h ↦ hj.1 (Fin.ext h)
          have hj_lt : (j : ℕ) < vs.length := j.isLt
          have hm_p1 : m + 1 ≠ (j : ℕ) := by omega
          simp only [blochJacobiMatrix_apply, im0, hj_m0.symm, hm_p1, hj_m1, hm0, false_and,
            hj_0, ↓reduceIte, zero_mul]
        rw [hrest, add_zero]
        have he_0 : blochJacobiMatrix vs θ im0 i0 = Complex.exp (Complex.I * θ) := by
          have hne_nil : vs ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hm_ne0 : m ≠ 0 := hm0
          have h1_ne_m : 1 ≠ m := by omega
          have hm_last : m + 1 = vs.length := by omega
          simp [blochJacobiMatrix_apply, im0, i0, hm_ne0, h1_ne_m, hm_last, hne_nil]
        have he_m1 : blochJacobiMatrix vs θ im0 im1 = 1 := by
          have h1 : (im0 : ℕ) ≠ (im1 : ℕ) := Fin.val_ne_of_ne h_c.symm
          have h2 : (im0 : ℕ) + 1 ≠ (im1 : ℕ) := by simp [im0, im1]; omega
          have h3 : (im1 : ℕ) + 1 = (im0 : ℕ) := by simp [im0, im1]; omega
          simp [blochJacobiMatrix_apply, h1, h2, h3]
        have he_m0 : blochJacobiMatrix vs θ im0 im0 = (vs[m] : ℂ) := by
          simp [blochJacobiMatrix_apply, im0]
        rw [he_0, he_m1, he_m0]; ring
      rw [hij_sum] at hrow
      simp only [blochStateVec, Nat.succ_ne_zero, hm0, hm, hmk, ↓reduceDIte]
      have hum : u ⟨vs.length - 1, by omega⟩ = u ⟨m, hm⟩ := by congr 1; ext; exact hmeq.symm
      rw [hum, step_vec]
      ext r; fin_cases r
      · change Complex.exp (Complex.I * θ) * u ⟨0, by omega⟩ =
          ((t : ℂ) - (vs[m] : ℂ)) * u ⟨m, hm⟩ - u ⟨m - 1, by omega⟩
        linear_combination hrow
      · simp

private lemma blochStateVec_take {vs : List ℝ} (hvs : 3 ≤ vs.length) (θ t : ℝ)
    {u : Fin vs.length → ℂ} (hu : Matrix.mulVec (blochJacobiMatrix vs θ) u = (t : ℂ) • u) :
    ∀ {m : ℕ}, m ≤ vs.length →
      Matrix.mulVec ((listTransferPoly (vs.take m)).map (evalComplexHom t))
        (blochStateVec hvs θ u 0) = blochStateVec hvs θ u m
  | 0, _ => by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ[X]).map (evalComplexHom t) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [evalComplexHom]
    simp [h1]
  | m + 1, hm => by
    have hmlt : m < vs.length := Nat.lt_of_succ_le hm
    have htake : vs.take (m + 1) = vs.take m ++ [vs[m]] := List.take_succ_eq_append_getElem hmlt
    rw [htake, listTransferPoly_append, listTransferPoly_singleton,
      ← RingHom.mapMatrix_apply, map_mul, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
      ← Matrix.mulVec_mulVec, blochStateVec_take hvs θ t hu (Nat.le_of_lt hmlt),
      blochStateVec_step hvs θ t hu hmlt]

private lemma blochStateVec_eq_zero_imp {vs : List ℝ} (hvs : 3 ≤ vs.length) (θ t : ℝ)
    {u : Fin vs.length → ℂ} (hu : Matrix.mulVec (blochJacobiMatrix vs θ) u = (t : ℂ) • u)
    (h0 : blochStateVec hvs θ u 0 = 0) : u = 0 := by
  have hall : ∀ m ≤ vs.length, blochStateVec hvs θ u m = 0 := fun m hm ↦ by
    rw [← blochStateVec_take hvs θ t hu hm, h0, Matrix.mulVec_zero]
  ext i
  have hvec := congrFun (hall (i.val + 1) i.isLt) 1
  by_cases hlt : i.val + 1 < vs.length
  · simp only [blochStateVec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt,
      Nat.add_sub_cancel, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hvec
    exact hvec
  · have hge : vs.length ≤ i.val + 1 := Nat.not_lt.mp hlt
    have hi_eq : (i : ℕ) = vs.length - 1 := by have := i.isLt; omega
    have heq : i = ⟨vs.length - 1, by omega⟩ := Fin.ext hi_eq
    rw [heq]
    simp only [blochStateVec, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hlt,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply] at hvec
    exact hvec

/-- **Non-vanishing interior derivative**: for every nonempty potential word `vs` and every
$t \in \mathbb{R}$ with $|p(t)| < 2$ (`p = wordTracePoly vs`), we have $p'(t) \ne 0$. -/
theorem deriv_wordTracePoly_ne_zero_of_abs_lt_two {vs : List ℝ} (hvs : 1 ≤ vs.length) {t : ℝ}
    (ht : |(wordTracePoly vs).eval t| < 2) :
    (Polynomial.derivative (wordTracePoly vs)).eval t ≠ 0 := by
  rcases vs with _ | ⟨v₁, _ | ⟨v₂, _ | ⟨v₃, ws⟩⟩⟩
  · simp at hvs
  · simp
  · rw [wordTracePoly_pair]
    intro hd
    have hd' : (t - v₁) + (t - v₂) = 0 := by
      have h := hd
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul,
        Polynomial.derivative_ofNat, sub_zero, Polynomial.eval_add] at h
      simpa [add_comm] using h
    have hev : (wordTracePoly [v₁, v₂]).eval t = (t - v₁) * (t - v₂) - 2 := by
      simp [wordTracePoly_pair]
    have hle : (wordTracePoly [v₁, v₂]).eval t ≤ -2 := by
      rw [hev, show t - v₂ = -(t - v₁) by linarith]
      nlinarith [sq_nonneg (t - v₁)]
    have hgt : -2 < (wordTracePoly [v₁, v₂]).eval t := (abs_lt.mp ht).1
    linarith
  · intro hd
    let vs' := v₁ :: v₂ :: v₃ :: ws
    have hk : 3 ≤ vs'.length := by simp [vs']
    let c := (wordTracePoly vs').eval t
    have hc_bounds : -1 < c / 2 ∧ c / 2 < 1 := ⟨by linarith [(abs_lt.mp ht).1],
      by linarith [(abs_lt.mp ht).2]⟩
    let θ := Real.arccos (c / 2)
    have hcos : 2 * Real.cos θ = c := by
      rw [Real.cos_arccos hc_bounds.1.le hc_bounds.2.le]; ring
    have hθ_pos : 0 < θ := Real.arccos_pos.mpr hc_bounds.2
    have hθ_pi : θ < Real.pi := by
      have harc : Real.arccos (c / 2) = Real.pi / 2 - Real.arcsin (c / 2) :=
        Real.arccos_eq_pi_div_two_sub_arcsin (c / 2)
      change Real.arccos (c / 2) < Real.pi
      rw [harc]
      linarith [Real.neg_pi_div_two_lt_arcsin.mpr hc_bounds.1]
    have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_pi).ne'
    let J := blochJacobiMatrix vs' θ
    let hH := isHermitian_blochJacobiMatrix vs' θ
    have hq_prod : wordTracePoly vs' - Polynomial.C c =
        ∏ i : Fin vs'.length, (Polynomial.X - Polynomial.C (hH.eigenvalues i)) := by
      apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
      have hcp := charpoly_blochJacobiMatrix hk θ
      rw [hcos] at hcp
      rw [← hcp, hH.charpoly_eq]
      simp [Polynomial.map_prod]
    have hq_eval : (∏ i : Fin vs'.length, (t - hH.eigenvalues i)) = 0 := by
      have h0 : (wordTracePoly vs' - Polynomial.C c).eval t = 0 := by simp [c]
      rw [hq_prod, Polynomial.eval_prod] at h0; simpa using h0
    obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hq_eval
    have heig0 : hH.eigenvalues i₀ = t := by linarith
    let rem : ℝ[X] := ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (hH.eigenvalues i))
    have hq_split : wordTracePoly vs' - Polynomial.C c =
        (Polynomial.X - Polynomial.C t) * rem := by
      rw [hq_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), heig0]
    have hrem_eval : rem.eval t = 0 := by
      have hdq : (Polynomial.derivative (wordTracePoly vs' - Polynomial.C c)).eval t = 0 := by
        simpa using hd
      rw [hq_split, Polynomial.derivative_mul] at hdq; simpa using hdq
    have hrem_prod : (∏ i ∈ Finset.univ.erase i₀, (t - hH.eigenvalues i)) = 0 := by
      rw [Polynomial.eval_prod] at hrem_eval; simpa using hrem_eval
    obtain ⟨i₁, hi₁_mem, hi₁⟩ := Finset.prod_eq_zero_iff.mp hrem_prod
    have hi₁_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp hi₁_mem).1
    have heig1 : hH.eigenvalues i₁ = t := by linarith
    let e₀ := hH.eigenvectorBasis i₀
    let e₁ := hH.eigenvectorBasis i₁
    let u₀ : Fin vs'.length → ℂ := ⇑e₀
    let u₁ : Fin vs'.length → ℂ := ⇑e₁
    have hu₀ : Matrix.mulVec J u₀ = (t : ℂ) • u₀ := by
      have h := hH.mulVec_eigenvectorBasis i₀
      rw [heig0, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      exact h
    have hu₁ : Matrix.mulVec J u₁ = (t : ℂ) • u₁ := by
      have h := hH.mulVec_eigenvectorBasis i₁
      rw [heig1, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      exact h
    let w₀ := blochStateVec hk θ u₀ 0
    let w₁ := blochStateVec hk θ u₁ 0
    let A : Matrix (Fin 2) (Fin 2) ℂ := (listTransferPoly vs').map (evalComplexHom t)
    let β : ℂ := Complex.exp (Complex.I * θ)
    have hαβ : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * θ + -Complex.I * θ = 0 by ring, Complex.exp_zero]
    have hw_end : ∀ (u : Fin vs'.length → ℂ),
        blochStateVec hk θ u vs'.length = β • blochStateVec hk θ u 0 := fun u ↦ by
      have hnot0 : ¬ (vs'.length = 0) := by omega
      have hnotlt : ¬ (vs'.length < vs'.length) := lt_irrefl _
      ext r; fin_cases r
      · simp [blochStateVec, hnot0, β]
      · simp only [blochStateVec, hnot0, hnotlt, ↓reduceDIte, Pi.smul_apply, smul_eq_mul, β]
        calc u ⟨vs'.length - 1, by omega⟩
            = 1 * u ⟨vs'.length - 1, by omega⟩ := (one_mul _).symm
          _ = (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) *
                u ⟨vs'.length - 1, by omega⟩ := by rw [hαβ]
          _ = Complex.exp (Complex.I * θ) *
                (Complex.exp (-Complex.I * θ) * u ⟨vs'.length - 1, by omega⟩) := by ring
    have hAw₀ : Matrix.mulVec A w₀ = β • w₀ := by
      have h := blochStateVec_take hk θ t hu₀ (le_refl vs'.length)
      simpa [A, w₀, List.take_length, hw_end u₀] using h
    have hAw₁ : Matrix.mulVec A w₁ = β • w₁ := by
      have h := blochStateVec_take hk θ t hu₁ (le_refl vs'.length)
      simpa [A, w₁, List.take_length, hw_end u₁] using h
    have hlin : ∀ c₀ c₁ : ℂ, c₀ • w₀ + c₁ • w₁ = 0 → c₁ = 0 := fun c₀ c₁ hcomb ↦ by
      let u : Fin vs'.length → ℂ := c₀ • u₀ + c₁ • u₁
      have hu : Matrix.mulVec J u = (t : ℂ) • u := by
        simp [u, Matrix.mulVec_add, Matrix.mulVec_smul, hu₀, hu₁, smul_add, smul_comm c₀,
          smul_comm c₁]
      have hw_comb : blochStateVec hk θ u 0 = c₀ • w₀ + c₁ • w₁ := by
        ext r; fin_cases r
        · simp [blochStateVec, u, w₀, w₁]
        · simp [blochStateVec, u, w₀, w₁]; ring
      have hu_zero : u = 0 := blochStateVec_eq_zero_imp hk θ t hu (hw_comb.trans hcomb)
      have he_zero : c₀ • e₀ + c₁ • e₁ = 0 := by ext i; exact congrFun hu_zero i
      have hinn := congrArg (inner ℂ e₁) he_zero
      have horth := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
      have h10 : inner ℂ e₁ e₀ = 0 := by simp [e₁, e₀, horth i₁ i₀, hi₁_ne]
      have h11 : inner ℂ e₁ e₁ = 1 := by simp [e₁]
      have he₁_ne : e₁ ≠ 0 := hH.eigenvectorBasis.orthonormal.ne_zero i₁
      have hinn' : c₁ = 0 ∨ e₁ = 0 := by
        simpa [inner_add_right, inner_smul_right, h10, h11] using hinn
      exact hinn'.resolve_right he₁_ne
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c ↦ if c = 0 then w₀ r else w₁ r
    have hW_det : W.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp only [W, Fin.isValue, Matrix.of_apply, ↓reduceIte, one_ne_zero]
      intro hdet
      have hw₀_ne : w₀ ≠ 0 := fun hw0 ↦ by
        have he0_zero : e₀ = 0 := by
          ext i; exact congrFun (blochStateVec_eq_zero_imp hk θ t hu₀ hw0) i
        exact hH.eigenvectorBasis.orthonormal.ne_zero i₀ he0_zero
      by_cases hw00 : w₀ 0 = 0
      · have hw01 : w₀ 1 ≠ 0 := fun hw01 ↦ hw₀_ne (by ext r; fin_cases r <;> assumption)
        refine hw01 (hlin (-w₁ 1) (w₀ 1) ?_)
        ext r; fin_cases r
        · change (-w₁ 1) * w₀ 0 + w₀ 1 * w₁ 0 = 0
          have h01 : w₀ 1 * w₁ 0 = 0 := by linear_combination -hdet + w₁ 1 * hw00
          rw [hw00, mul_zero, zero_add, h01]
        · change (-w₁ 1) * w₀ 1 + w₀ 1 * w₁ 1 = 0; ring
      · refine hw00 (hlin (-w₁ 0) (w₀ 0) ?_)
        ext r; fin_cases r
        · change (-w₁ 0) * w₀ 0 + w₀ 0 * w₁ 0 = 0; ring
        · change (-w₁ 0) * w₀ 1 + w₀ 0 * w₁ 1 = 0
          linear_combination hdet
    have hAW : A * W = β • W := by
      ext r c; fin_cases c
      · simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun hAw₀ r
      · simpa [W, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun hAw₁ r
    have hA_scalar : W.det • A = W.det • (β • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      calc W.det • A = A * (W * W.adjugate) := by
            rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
        _ = (A * W) * W.adjugate := (Matrix.mul_assoc A W W.adjugate).symm
        _ = (β • W) * W.adjugate := by rw [hAW]
        _ = W.det • (β • 1) := by rw [Matrix.smul_mul, Matrix.mul_adjugate, smul_comm]
    have hA00_eq : A 0 0 = β := by
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hA_scalar
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, mul_one, smul_eq_mul] at h00
      exact mul_left_cancel₀ hW_det h00
    have hA00_im : (A 0 0).im = 0 := by simp [A, evalComplexHom]
    have hβ_im : β.im = Real.sin θ := by
      have he : β = Complex.cos θ + Complex.sin θ * Complex.I := by
        simpa [β, mul_comm] using Complex.exp_mul_I (θ : ℂ)
      rw [he, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; simp [Complex.sin_ofReal_re]
    exact hsin_ne (by rw [← hβ_im, ← hA00_eq, hA00_im])

private lemma second_deriv_prod_X_sub_C_formula {k : ℕ} (r : Fin k → ℝ) {t : ℝ}
    (hp : (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).eval t ≠ 0)
    (hd : (Polynomial.derivative (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)))).eval t = 0) :
    (Polynomial.derivative^[2] (∏ i : Fin k, (Polynomial.X - Polynomial.C (r i)))).eval t =
      -((∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))).eval t) *
        ∑ i : Fin k, ((t - r i)⁻¹) ^ 2 := by
  let p : ℝ[X] := ∏ i : Fin k, (Polynomial.X - Polynomial.C (r i))
  have hp_val : p.eval t = ∏ i : Fin k, (t - r i) := by simp [p, Polynomial.eval_prod]
  have hne : ∀ i : Fin k, t - r i ≠ 0 := fun i h0 ↦
    hp (by rw [hp_val]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  have herase1 : ∀ i : Fin k, (∏ j ∈ Finset.univ.erase i, (t - r j)) = p.eval t * (t - r i)⁻¹ :=
    fun i ↦ by
      apply mul_left_cancel₀ (hne i)
      rw [Finset.mul_prod_erase Finset.univ (fun j ↦ t - r j) (Finset.mem_univ i), ← hp_val]
      field_simp [hne i]
  have hsum_inv : ∑ i : Fin k, (t - r i)⁻¹ = 0 := by
    have hd1 : (Polynomial.derivative p).eval t =
        ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (t - r j) := by
      have hpoly : Polynomial.derivative p =
          ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j)) := by
        simp [p, Polynomial.derivative_prod_finset]
      rw [hpoly]
      change (Polynomial.evalRingHom t)
        (∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))) = _
      rw [map_sum]
      simp
    rw [hd1] at hd
    simp only [herase1, ← Finset.mul_sum] at hd
    exact (mul_eq_zero.mp hd).resolve_left hp
  have hd2_poly : Polynomial.derivative (Polynomial.derivative p) =
      ∑ i : Fin k, ∑ m ∈ Finset.univ.erase i,
        ∏ j ∈ (Finset.univ.erase i).erase m, (Polynomial.X - Polynomial.C (r j)) := by
    simp [p, Polynomial.derivative_prod_finset]
  have herase2 : ∀ (i : Fin k) {m : Fin k}, m ∈ Finset.univ.erase i →
      (∏ j ∈ (Finset.univ.erase i).erase m, (t - r j)) =
        p.eval t * (t - r i)⁻¹ * (t - r m)⁻¹ := fun i m hm ↦ by
    apply mul_left_cancel₀ (hne m)
    rw [Finset.mul_prod_erase (Finset.univ.erase i) (fun j ↦ t - r j) hm, herase1 i]
    field_simp [hne m]
  change (Polynomial.derivative (Polynomial.derivative p)).eval t =
    -p.eval t * ∑ i : Fin k, ((t - r i)⁻¹) ^ 2
  rw [hd2_poly]
  change (Polynomial.evalRingHom t) (∑ i : Fin k, ∑ m ∈ Finset.univ.erase i,
      ∏ j ∈ (Finset.univ.erase i).erase m, (Polynomial.X - Polynomial.C (r j))) =
    -p.eval t * ∑ i : Fin k, ((t - r i)⁻¹) ^ 2
  simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  have hinner : ∀ i : Fin k,
      ∑ m ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase m, (t - r j)) =
        -p.eval t * ((t - r i)⁻¹) ^ 2 := fun i ↦ by
    have hcongr : ∑ m ∈ Finset.univ.erase i, (∏ j ∈ (Finset.univ.erase i).erase m, (t - r j)) =
        ∑ m ∈ Finset.univ.erase i, p.eval t * (t - r i)⁻¹ * (t - r m)⁻¹ :=
      Finset.sum_congr rfl fun m hm ↦ herase2 i hm
    rw [hcongr, ← Finset.mul_sum,
      Finset.sum_erase_eq_sub (s := Finset.univ) (f := fun m ↦ (t - r m)⁻¹) (Finset.mem_univ i),
      hsum_inv, zero_sub]
    ring
  simp only [hinner, ← Finset.mul_sum]

/-- **Toda's concavity inequality**: for any nonempty potential word `vs` and any critical point
$t \in \mathbb{R}$ with $p'(t) = 0$ and $p(t) \ge 2$ (`p = wordTracePoly vs`), the second
derivative satisfies $p''(t) < 0$. -/
theorem second_deriv_wordTracePoly_neg {vs : List ℝ} (hvs : 1 ≤ vs.length) {t : ℝ}
    (hd : (Polynomial.derivative (wordTracePoly vs)).eval t = 0)
    (hp : 2 ≤ (wordTracePoly vs).eval t) :
    (Polynomial.derivative^[2] (wordTracePoly vs)).eval t < 0 := by
  obtain ⟨r, hr⟩ := exists_prod_X_sub_C_wordTracePoly_sub_C hvs (c := 0) ⟨by norm_num, by norm_num⟩
  have hp_eq : wordTracePoly vs = ∏ i : Fin vs.length, (Polynomial.X - Polynomial.C (r i)) := by
    simpa using hr
  have hp_pos : 0 < (wordTracePoly vs).eval t := by linarith
  rw [hp_eq] at hd hp_pos ⊢
  rw [second_deriv_prod_X_sub_C_formula r hp_pos.ne' hd]
  have hne0 : t - r ⟨0, hvs⟩ ≠ 0 := fun h0 ↦ hp_pos.ne' (by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hvs⟩) (by simpa using h0))
  have hsum_pos : 0 < ∑ i : Fin vs.length, ((t - r i)⁻¹) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨⟨0, hvs⟩, Finset.mem_univ _, sq_pos_of_ne_zero
      (inv_ne_zero hne0)⟩
  nlinarith

/-- Symmetric Toda convexity inequality at lower critical points: if $p'(t) = 0$ and
$p(t) \le -2$ (`p = wordTracePoly vs`, `1 ≤ vs.length`), then $0 < p''(t)$. -/
theorem second_deriv_wordTracePoly_pos {vs : List ℝ} (hvs : 1 ≤ vs.length) {t : ℝ}
    (hd : (Polynomial.derivative (wordTracePoly vs)).eval t = 0)
    (hp : (wordTracePoly vs).eval t ≤ -2) :
    0 < (Polynomial.derivative^[2] (wordTracePoly vs)).eval t := by
  obtain ⟨r, hr⟩ := exists_prod_X_sub_C_wordTracePoly_sub_C hvs (c := 0) ⟨by norm_num, by norm_num⟩
  have hp_eq : wordTracePoly vs = ∏ i : Fin vs.length, (Polynomial.X - Polynomial.C (r i)) := by
    simpa using hr
  have hp_neg : (wordTracePoly vs).eval t < 0 := by linarith
  rw [hp_eq] at hd hp_neg ⊢
  rw [second_deriv_prod_X_sub_C_formula r hp_neg.ne hd]
  have hne0 : t - r ⟨0, hvs⟩ ≠ 0 := fun h0 ↦ hp_neg.ne (by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hvs⟩) (by simpa using h0))
  have hsum_pos : 0 < ∑ i : Fin vs.length, ((t - r i)⁻¹) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨⟨0, hvs⟩, Finset.mem_univ _, sq_pos_of_ne_zero
      (inv_ne_zero hne0)⟩
  nlinarith


end Papers.arxiv_2202_08592
