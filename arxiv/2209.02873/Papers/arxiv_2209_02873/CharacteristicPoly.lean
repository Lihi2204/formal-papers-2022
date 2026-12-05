module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.PathTreeRecurrence

/-!
# Determinant Bridge, Characteristic Polynomial `D_N^1`, and Table 1 Formulas

Determinant identity connecting `compactPolyD1 A B C N` to the `(N - 1) × (N - 1)` tridiagonal
determinant, definition and evaluation of the characteristic polynomial `compactCharD1`, degree
and leading-coefficient bounds, and explicit symbolic expansions of `D_N^1` for `N = 4..8`
(Table 1).

## Main declarations (in `Papers.arxiv_2209_02873`)

* `compactPolyD1_eq_neg_one_pow_mul_det`.
* `compactCharD1`, `compactCharD1_def`, `eval_compactCharD1`.
* `natDegree_compactCharD1_le`, `coeff_compactCharD1_sub_one`,
  `compactCharD1_ne_zero_of_det_ne_zero`, `natDegree_compactCharD1_eq_of_det_ne_zero`.
* `compactPolyD1_four`, `compactPolyD1_five`, `compactPolyD1_six`,
  `compactPolyD1_seven`, `compactPolyD1_eight`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 2.1 and Table 1:
  - Degree bound (line 309) -> `natDegree_compactCharD1_le`
  - Table 1 (`\label{tab:eigen_test}`, `N = 4..8`) -> `compactPolyD1_four`..`compactPolyD1_eight`

## Formalization Notes

* In Table 1 (`\label{tab:eigen_test}`, lines 1030–1034), the printed expression for `D_7^1`
  duplicates `-A₁ B₃ B₄ B₅ B₆ C₂ + A₂ A₄ B₁ B₆ C₃ C₅` across lines 1031–1032 (listing 15 terms
  instead of `F_7 = 13`); `compactPolyD1_seven` proves the exact 13-term formula.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Polynomial Matrix

section RecurrenceAndDet

/-- **Determinant bridge for `D_N^1`.** Over any commutative ring `R`, for `N ≥ 2`,
`compactPolyD1 A B C N = (-1 : R) ^ (N - 1) * det (T_{N-1})` where `T_{N-1}` is the
`(N - 1) × (N - 1)` tridiagonal matrix with subdiagonal `C (j + 2)`, diagonal `B (j + 1)`, and
superdiagonal `A (j + 1)`. -/
theorem compactPolyD1_eq_neg_one_pow_mul_det {R : Type*} [CommRing R] (A B C : ℕ → R)
    {N : ℕ} (hN : 2 ≤ N) :
    compactPolyD1 A B C N =
      (-1 : R) ^ (N - 1) *
        (Matrix.tridiagonalMatrix
          (fun j ↦ C (j + 2)) (fun j ↦ B (j + 1)) (fun j ↦ A (j + 1)) (N - 1)).det := by
  let u : ℕ → R := fun k ↦ if k = 0 then 1 else (-1 : R) ^ k * compactPolyD1 A B C (k + 1)
  have hdet :
      (Matrix.tridiagonalMatrix
        (fun j ↦ C (j + 2)) (fun j ↦ B (j + 1)) (fun j ↦ A (j + 1)) (N - 1)).det =
        u (N - 1) := by
    refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (u := u) (by simp [u])
      (fun _ ↦ by simp [u, compactPolyD1_two]) fun k _ ↦ ?_
    cases k with
    | zero =>
      dsimp only [u]; simp only [zero_add, OfNat.ofNat_ne_zero, ↓reduceIte, one_ne_zero, pow_two,
        neg_one_mul, neg_neg, pow_one, mul_one]
      rw [compactPolyD1_three, compactPolyD1_two]; ring
    | succ m =>
      have hrec := compactPolyD1_add_two A B C (N := m + 2) (by omega)
      simp only [u, Nat.succ_ne_zero, ↓reduceIte, show m + 1 + 2 = m + 3 by omega,
        show m + 3 + 1 = m + 4 by omega, show m + 1 + 1 = m + 2 by omega, hrec]
      rw [pow_succ (-1 : R) (m + 2), pow_succ (-1 : R) (m + 1)]; ring
  rw [hdet]
  have hne : N - 1 ≠ 0 := by omega
  have hadd : N - 1 + 1 = N := by omega
  simp only [u, hne, ↓reduceIte, hadd]
  rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The characteristic polynomial `D_N^1(λ)` associated with sequences `p, q, r, l, m, n : ℕ → ℝ`,
obtained by substituting `A_j = n_j - λ r_j`, `B_j = m_j - λ q_j`, `C_j = l_j - λ p_j` into
`compactPolyD1`. -/
noncomputable def compactCharD1 (p q r l m n : ℕ → ℝ) (N : ℕ) : ℂ[X] :=
  compactPolyD1
    (fun j ↦ Polynomial.C (n j : ℂ) - Polynomial.X * Polynomial.C (r j : ℂ))
    (fun j ↦ Polynomial.C (m j : ℂ) - Polynomial.X * Polynomial.C (q j : ℂ))
    (fun j ↦ Polynomial.C (l j : ℂ) - Polynomial.X * Polynomial.C (p j : ℂ)) N

/-- Definitional equation for `compactCharD1`. -/
theorem compactCharD1_def (p q r l m n : ℕ → ℝ) (N : ℕ) :
    compactCharD1 p q r l m n N =
      compactPolyD1
        (fun j ↦ Polynomial.C (n j : ℂ) - Polynomial.X * Polynomial.C (r j : ℂ))
        (fun j ↦ Polynomial.C (m j : ℂ) - Polynomial.X * Polynomial.C (q j : ℂ))
        (fun j ↦ Polynomial.C (l j : ℂ) - Polynomial.X * Polynomial.C (p j : ℂ)) N := by rfl

/-- Evaluation of `compactCharD1 p q r l m n N` at `μ : ℂ`. -/
@[simp, grind =]
theorem eval_compactCharD1 (p q r l m n : ℕ → ℝ) (N : ℕ) (μ : ℂ) :
    Polynomial.eval μ (compactCharD1 p q r l m n N) =
      compactPolyD1 (fun j ↦ (n j : ℂ) - μ * (r j : ℂ)) (fun j ↦ (m j : ℂ) - μ * (q j : ℂ))
        (fun j ↦ (l j : ℂ) - μ * (p j : ℂ)) N := by
  rw [compactCharD1_def, ← Polynomial.coe_evalRingHom, map_compactPolyD1]
  simp only [RingHom.map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X]

private lemma natDegree_lin_sub_le (a b : ℂ) :
    (Polynomial.C a - Polynomial.X * Polynomial.C b).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])))

private lemma natDegree_compactPathWeight_le (p q r l m n : ℕ → ℝ) (j : ℕ)
    (t : CompactBranchTag) :
    (compactPathWeight
      (fun k ↦ Polynomial.C (n k : ℂ) - Polynomial.X * Polynomial.C (r k : ℂ))
      (fun k ↦ Polynomial.C (m k : ℂ) - Polynomial.X * Polynomial.C (q k : ℂ))
      (fun k ↦ Polynomial.C (l k : ℂ) - Polynomial.X * Polynomial.C (p k : ℂ))
      j t).natDegree ≤ 1 := by
  cases t
  · exact natDegree_lin_sub_le _ _
  · rw [compactPathWeight_tagNegB, Polynomial.natDegree_neg]; exact natDegree_lin_sub_le _ _
  · rw [compactPathWeight_tagNegC, Polynomial.natDegree_neg]; exact natDegree_lin_sub_le _ _

/-- **Degree bound for `D_N^1`.** For every `N ≥ 2`,
`(compactCharD1 p q r l m n N).natDegree ≤ N - 1`. -/
theorem natDegree_compactCharD1_le (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (compactCharD1 p q r l m n N).natDegree ≤ N - 1 := by
  rw [compactCharD1_def, compactPolyD1_eq_sum _ _ _ hN]
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  let wp : Fin (N - 1) → ℂ[X] := fun j ↦ compactPathWeight
    (fun k ↦ Polynomial.C (n k : ℂ) - Polynomial.X * Polynomial.C (r k : ℂ))
    (fun k ↦ Polynomial.C (m k : ℂ) - Polynomial.X * Polynomial.C (q k : ℂ))
    (fun k ↦ Polynomial.C (l k : ℂ) - Polynomial.X * Polynomial.C (p k : ℂ))
    (j.1 + 1) (s j)
  refine (Polynomial.natDegree_prod_le (Finset.univ : Finset (Fin (N - 1))) wp).trans ?_
  calc
    (∑ j : Fin (N - 1), (wp j).natDegree)
        ≤ ∑ _j : Fin (N - 1), 1 := Finset.sum_le_sum fun j _ ↦
          natDegree_compactPathWeight_le p q r l m n (j.1 + 1) (s j)
    _ = N - 1 := by simp

/-- **Leading `(N - 1)`-th coefficient of `D_N^1`.** For `N ≥ 2`, the coefficient of `X ^ (N - 1)`
in `compactCharD1 p q r l m n N` equals `(X.det : ℂ)` where
`X = tridiagonalMatrix (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)`. -/
theorem coeff_compactCharD1_sub_one (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    (compactCharD1 p q r l m n N).coeff (N - 1) =
      ((Matrix.tridiagonalMatrix
        (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)).det : ℂ) := by
  rw [compactCharD1_def, compactPolyD1_eq_neg_one_pow_mul_det _ _ _ hN]
  let Xmat := Matrix.tridiagonalMatrix
    (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)
  let Ymat := Matrix.tridiagonalMatrix
    (fun j ↦ l (j + 2)) (fun j ↦ m (j + 1)) (fun j ↦ n (j + 1)) (N - 1)
  let Xp : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ[X] :=
    Xmat.map (fun a ↦ Polynomial.X * Polynomial.C (a : ℂ))
  let Yp : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ[X] :=
    Ymat.map (fun a ↦ Polynomial.C (a : ℂ))
  let M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ[X] := Xp - Yp
  have hmat :
      Matrix.tridiagonalMatrix
        (fun j ↦ Polynomial.C (l (j + 2) : ℂ) - Polynomial.X * Polynomial.C (p (j + 2) : ℂ))
        (fun j ↦ Polynomial.C (m (j + 1) : ℂ) - Polynomial.X * Polynomial.C (q (j + 1) : ℂ))
        (fun j ↦ Polynomial.C (n (j + 1) : ℂ) - Polynomial.X * Polynomial.C (r (j + 1) : ℂ))
        (N - 1) = Yp - Xp := by
    ext i j; simp only [Xp, Yp, Xmat, Ymat, Matrix.sub_apply, Matrix.map_apply,
      Matrix.tridiagonalMatrix_apply]; split_ifs <;> simp
  have hneg : (-1 : ℂ[X]) ^ (N - 1) * (Yp - Xp).det = M.det := by
    have hsm : M = -(Yp - Xp) := by ext i j; simp [M]
    rw [hsm, Matrix.det_neg, Fintype.card_fin]
  have hdet_coe : (Xmat.det : ℂ) = (Xmat.map Complex.ofRealHom).det := by
    rw [← Complex.ofRealHom_eq_coe, RingHom.map_det Complex.ofRealHom Xmat,
      Complex.ofRealHom.mapMatrix_apply]
  rw [hmat, hneg, Matrix.det_apply', Polynomial.finsetSum_coeff, hdet_coe, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  congr 1
  have hdeg : ∀ i ∈ (Finset.univ : Finset (Fin (N - 1))), (M (σ i) i).natDegree ≤ 1 := fun i _ ↦ by
    simp only [M, Xp, Yp, Matrix.sub_apply, Matrix.map_apply]
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X])) (by simp))
  have hprod := Polynomial.coeff_prod_of_natDegree_le (Finset.univ : Finset (Fin (N - 1)))
    (fun i ↦ M (σ i) i) 1 hdeg
  simp only [Finset.card_univ, Fintype.card_fin, mul_one] at hprod
  rw [hprod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [M, Xp, Yp]

/-- Whenever `det X ≠ 0`, the characteristic polynomial `compactCharD1 p q r l m n N` is nonzero. -/
theorem compactCharD1_ne_zero_of_det_ne_zero (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hdet : (Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)).det ≠ 0) :
    compactCharD1 p q r l m n N ≠ 0 := by
  intro h0
  have hc := coeff_compactCharD1_sub_one p q r l m n hN
  rw [h0, Polynomial.coeff_zero, eq_comm, Complex.ofReal_eq_zero] at hc
  exact hdet hc

/-- Whenever `det X ≠ 0`, `compactCharD1 p q r l m n N` has exact degree `N - 1`. -/
theorem natDegree_compactCharD1_eq_of_det_ne_zero (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hdet : (Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)).det ≠ 0) :
    (compactCharD1 p q r l m n N).natDegree = N - 1 := by
  refine le_antisymm (natDegree_compactCharD1_le p q r l m n hN)
    (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_compactCharD1_sub_one p q r l m n hN]
  exact Complex.ofReal_ne_zero.mpr hdet

/-- Explicit 3-term symbolic expansion of `compactPolyD1 A B C 4`. -/
theorem compactPolyD1_four {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 4 = A 2 * B 1 * C 3 + A 1 * B 3 * C 2 - B 1 * B 2 * B 3 := by
  rw [compactPolyD1_add_two A B C (N := 2) le_rfl, compactPolyD1_three, compactPolyD1_two]; ring

/-- Explicit 5-term symbolic expansion of `compactPolyD1 A B C 5`. -/
theorem compactPolyD1_five {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 5 =
      A 1 * A 3 * C 2 * C 4 - A 1 * B 3 * B 4 * C 2 - A 2 * B 1 * B 4 * C 3 -
        A 3 * B 1 * B 2 * C 4 + B 1 * B 2 * B 3 * B 4 := by
  rw [compactPolyD1_add_two A B C (N := 3) (by decide), compactPolyD1_four, compactPolyD1_three]
  ring

/-- Explicit 8-term symbolic expansion of `compactPolyD1 A B C 6`. -/
theorem compactPolyD1_six {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 6 =
      A 1 * B 3 * B 4 * B 5 * C 2 - A 1 * A 4 * B 3 * C 2 * C 5 -
        A 1 * A 3 * B 5 * C 2 * C 4 - A 2 * A 4 * B 1 * C 3 * C 5 +
        A 2 * B 1 * B 4 * B 5 * C 3 + A 3 * B 1 * B 2 * B 5 * C 4 +
        A 4 * B 1 * B 2 * B 3 * C 5 - B 1 * B 2 * B 3 * B 4 * B 5 := by
  rw [compactPolyD1_add_two A B C (N := 4) (by decide), compactPolyD1_five, compactPolyD1_four]
  ring

/-- Explicit 13-term symbolic expansion of `compactPolyD1 A B C 7`. -/
theorem compactPolyD1_seven {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 7 =
      A 1 * A 3 * B 5 * B 6 * C 2 * C 4 - A 1 * A 3 * A 5 * C 2 * C 4 * C 6 +
        A 1 * A 4 * B 3 * B 6 * C 2 * C 5 + A 1 * A 5 * B 3 * B 4 * C 2 * C 6 -
        A 1 * B 3 * B 4 * B 5 * B 6 * C 2 + A 2 * A 4 * B 1 * B 6 * C 3 * C 5 +
        A 2 * A 5 * B 1 * B 4 * C 3 * C 6 - A 2 * B 1 * B 4 * B 5 * B 6 * C 3 +
        A 3 * A 5 * B 1 * B 2 * C 4 * C 6 - A 3 * B 1 * B 2 * B 5 * B 6 * C 4 -
        A 4 * B 1 * B 2 * B 3 * B 6 * C 5 - A 5 * B 1 * B 2 * B 3 * B 4 * C 6 +
        B 1 * B 2 * B 3 * B 4 * B 5 * B 6 := by
  rw [compactPolyD1_add_two A B C (N := 5) (by decide), compactPolyD1_six, compactPolyD1_five]; ring

/-- Explicit 21-term symbolic expansion of `compactPolyD1 A B C 8`. -/
theorem compactPolyD1_eight {R : Type*} [CommRing R] (A B C : ℕ → R) :
    compactPolyD1 A B C 8 =
      A 1 * A 3 * A 5 * B 7 * C 2 * C 4 * C 6 + A 1 * A 3 * A 6 * B 5 * C 2 * C 4 * C 7 -
        A 1 * A 3 * B 5 * B 6 * B 7 * C 2 * C 4 + A 1 * A 4 * A 6 * B 3 * C 2 * C 5 * C 7 -
        A 1 * A 4 * B 3 * B 6 * B 7 * C 2 * C 5 - A 1 * A 5 * B 3 * B 4 * B 7 * C 2 * C 6 -
        A 1 * A 6 * B 3 * B 4 * B 5 * C 2 * C 7 + A 1 * B 3 * B 4 * B 5 * B 6 * B 7 * C 2 +
        A 2 * A 4 * A 6 * B 1 * C 3 * C 5 * C 7 - A 2 * A 4 * B 1 * B 6 * B 7 * C 3 * C 5 -
        A 2 * A 5 * B 1 * B 4 * B 7 * C 3 * C 6 - A 2 * A 6 * B 1 * B 4 * B 5 * C 3 * C 7 +
        A 2 * B 1 * B 4 * B 5 * B 6 * B 7 * C 3 - A 3 * A 5 * B 1 * B 2 * B 7 * C 4 * C 6 -
        A 3 * A 6 * B 1 * B 2 * B 5 * C 4 * C 7 + A 3 * B 1 * B 2 * B 5 * B 6 * B 7 * C 4 -
        A 4 * A 6 * B 1 * B 2 * B 3 * C 5 * C 7 + A 4 * B 1 * B 2 * B 3 * B 6 * B 7 * C 5 +
        A 5 * B 1 * B 2 * B 3 * B 4 * B 7 * C 6 + A 6 * B 1 * B 2 * B 3 * B 4 * B 5 * C 7 -
        B 1 * B 2 * B 3 * B 4 * B 5 * B 6 * B 7 := by
  rw [compactPolyD1_add_two A B C (N := 6) (by decide), compactPolyD1_seven, compactPolyD1_six]
  ring

end RecurrenceAndDet

end Papers.arxiv_2209_02873
