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

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2212_09852.QMarkoffMatrices

import Mathlib.Tactic.FinCases

/-!
# Laurent $\mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$ Morphisms and Polynomial Lifts

This module formalizes under standard Lean axioms the Laurent polynomial and polynomial
specializations of $M_q$ and $\mu_q$ from Sébastien Labbé, Mélodie Lapointe, and Wolfgang Steiner,
*A $q$-analog of the Markoff injectivity conjecture holds* (`arXiv:2212.09852v4`,
`qmarkoff.tex`).

## Main declarations

- **Laurent polynomial $\mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$ homomorphisms and unit evaluation**:
  `laurentWordMatrix`, `laurentMu`, `laurentWordMatrix12`, `laurentMu12`,
  `laurentWordMatrix12_replicate_false_mul`, `laurentWordMatrixGL`, `laurentMuGL`,
  `evalLaurentUnit`.
- **Polynomial lifts in $\mathbb{Z}[X]$ and nonnegativity**:
  `polyWordMatrix`, `polyMu`, `polyMu12`, `toLaurent_polyWordMatrix`, `toLaurent_polyMu`,
  `toLaurent_polyMu12`, `laurentMu12_eq_iff_polyMu12_eq`,
  `laurentWordMatrix12_eq_iff_polyWordMatrix_eq`, `coeff_polyWordMatrix_nonneg`,
  `coeff_polyMu_nonneg`, `coeff_polyMu12_nonneg`, `eval_one_polyMu`, `eval_one_polyMu12`.
- **Worked examples and non-injectivity witnesses on $\{\mathtt{0}, \mathtt{1}\}^*$**:
  `qMu_one_false_false_true_false_true`, `polyMu12_false_false_true_false_true`,
  `eval_one_polyMu12_false_false_true_false_true`, `polyMu12_false_false_false_true_true`,
  `polyMu12_false_false_false_true_true_eq`, `laurentMu12_false_false_false_true_true_eq`,
  `not_injective_laurentMu12`, `not_injective_polyMu12`, `polyWordMatrix_example_01`,
  `laurentWordMatrix12_example_eq`.

## Source correspondence

Anchored to `qmarkoff.tex` (`arXiv:2212.09852v4`):
- Section 1, lines 170–187: $\mu_q : \{\mathtt{0}, \mathtt{1}\}^* \to
  \mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$, polynomiality of $\mu_q(w)_{12}$ with nonnegative
  integer coefficients, and worked example $\mu_q(\mathtt{00101})_{12}$.
- Section 3, lines 580–585, 596–602, 805–807:
  non-injectivity witness $\mu_q(\mathtt{00011})_{12} = \mu_q(\mathtt{01001})_{12}$, homomorphism
  $M_q : \{\mathtt{0}, \mathtt{1}\}^* \to \mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$, and example
  $M_q(\mathtt{110000011})_{12} = M_q(\mathtt{100010001})_{12}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_09852

/-! ### Canonical $\mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$ Homomorphisms (`LaurentPolynomial ℤ`) -/

section Laurent

/-- Elementary word matrix $M_q(w)$ in $\mathrm{Mat}_2(\mathbb{Z}[q^{\pm 1}])$ specialized at
$q = T^1$. -/
noncomputable def laurentWordMatrix (w : List Bool) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  qWordMatrix (LaurentPolynomial.T 1) w

/-- $q$-Markoff matrix $\mu_q(w)$ in $\mathrm{Mat}_2(\mathbb{Z}[q^{\pm 1}])$ specialized at
$q = T^1$. -/
noncomputable def laurentMu (w : List Bool) :
    Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ) :=
  qMu (LaurentPolynomial.T 1) w

/-- Upper-right entry $M_q(w)_{12} \in \mathbb{Z}[q^{\pm 1}]$ of `laurentWordMatrix w`. -/
noncomputable def laurentWordMatrix12 (w : List Bool) : LaurentPolynomial ℤ :=
  laurentWordMatrix w 0 1

/-- Upper-right entry $\mu_q(w)_{12} \in \mathbb{Z}[q^{\pm 1}]$ of `laurentMu w`. -/
noncomputable def laurentMu12 (w : List Bool) : LaurentPolynomial ℤ :=
  laurentMu w 0 1

theorem laurentWordMatrix_def (w : List Bool) :
    laurentWordMatrix w = qWordMatrix (LaurentPolynomial.T 1) w := by rfl

theorem laurentMu_def (w : List Bool) :
    laurentMu w = qMu (LaurentPolynomial.T 1) w := by rfl

theorem laurentWordMatrix12_def (w : List Bool) :
    laurentWordMatrix12 w = laurentWordMatrix w 0 1 := by rfl

theorem laurentMu12_def (w : List Bool) :
    laurentMu12 w = laurentMu w 0 1 := by rfl

@[simp, grind =]
theorem laurentWordMatrix_nil : laurentWordMatrix [] = 1 :=
  qWordMatrix_nil _

@[simp, grind =]
theorem laurentWordMatrix_cons (b : Bool) (w : List Bool) :
    laurentWordMatrix (b :: w) =
      qWordMatrixGen (LaurentPolynomial.T 1) b * laurentWordMatrix w :=
  qWordMatrix_cons _ b w

@[grind =]
theorem laurentWordMatrix_singleton (b : Bool) :
    laurentWordMatrix [b] = qWordMatrixGen (LaurentPolynomial.T 1) b :=
  qWordMatrix_singleton _ b

@[simp, grind =]
theorem laurentWordMatrix_append (u v : List Bool) :
    laurentWordMatrix (u ++ v) = laurentWordMatrix u * laurentWordMatrix v :=
  qWordMatrix_append _ u v

@[simp, grind =]
theorem det_laurentWordMatrix (w : List Bool) :
    (laurentWordMatrix w).det = LaurentPolynomial.T w.length := by
  simp [laurentWordMatrix_def]

@[simp, grind =]
theorem laurentMu_nil : laurentMu [] = 1 :=
  qMu_nil _

@[simp, grind =]
theorem laurentMu_cons (b : Bool) (w : List Bool) :
    laurentMu (b :: w) = qMuGen (LaurentPolynomial.T 1) b * laurentMu w :=
  qMu_cons _ b w

@[grind =]
theorem laurentMu_singleton (b : Bool) :
    laurentMu [b] = qMuGen (LaurentPolynomial.T 1) b :=
  qMu_singleton _ b

@[simp, grind =]
theorem laurentMu_append (u v : List Bool) :
    laurentMu (u ++ v) = laurentMu u * laurentMu v :=
  qMu_append _ u v

@[simp, grind =]
theorem det_laurentMu (w : List Bool) :
    (laurentMu w).det = LaurentPolynomial.T (2 * (w.length + w.count true)) := by
  rw [laurentMu_def, det_qMu, LaurentPolynomial.T_pow, mul_one]
  push_cast
  rfl

theorem laurentMu_eq_laurentWordMatrix_sigmaWord (w : List Bool) :
    laurentMu w = laurentWordMatrix (sigmaWord w) :=
  qMu_eq_qWordMatrix_sigmaWord _ w

@[simp, grind =]
theorem laurentWordMatrix12_nil : laurentWordMatrix12 [] = 0 := by
  rw [laurentWordMatrix12_def, laurentWordMatrix_nil]
  simp

@[simp, grind =]
theorem laurentMu12_nil : laurentMu12 [] = 0 := by
  rw [laurentMu12_def, laurentMu_nil]
  simp

theorem laurentMu12_eq_laurentWordMatrix12_sigmaWord (w : List Bool) :
    laurentMu12 w = laurentWordMatrix12 (sigmaWord w) := by
  rw [laurentMu12_def, laurentWordMatrix12_def, laurentMu_eq_laurentWordMatrix_sigmaWord]

/-- Border-zeros identity for `laurentWordMatrix12`: prepending `k` zeros multiplies by
`LaurentPolynomial.T k` and appending `m` zeros leaves the $(1, 2)$-entry unchanged. -/
theorem laurentWordMatrix12_replicate_false_mul (k m : ℕ) (w : List Bool) :
    laurentWordMatrix12 (List.replicate k false ++ w ++ List.replicate m false) =
      LaurentPolynomial.T k * laurentWordMatrix12 w := by
  rw [laurentWordMatrix12_def, laurentWordMatrix12_def, laurentWordMatrix_def,
    qWordMatrix_replicate_false_mul_12, LaurentPolynomial.T_pow, mul_one, ← laurentWordMatrix_def]

/-- Canonical monoid homomorphism
$M_q : \{\mathtt{0}, \mathtt{1}\}^* \to \mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$ sending `false` to
$L_q$ and `true` to $R_q$. -/
noncomputable def laurentWordMatrixGL :
    FreeMonoid Bool →* Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) :=
  FreeMonoid.lift fun b ↦
    Matrix.GeneralLinearGroup.mk'' (qWordMatrixGen (LaurentPolynomial.T 1) b)
      (by rw [det_qWordMatrixGen]; exact LaurentPolynomial.isUnit_T 1)

@[simp, grind =]
theorem coe_laurentWordMatrixGL (x : FreeMonoid Bool) :
    (laurentWordMatrixGL x : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      laurentWordMatrix x.toList := by
  change Units.coeHom (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) (laurentWordMatrixGL x) = _
  rw [laurentWordMatrixGL, FreeMonoid.lift_apply, map_list_prod, List.map_map,
    laurentWordMatrix_def, qWordMatrix_def]
  rfl

/-- Canonical monoid homomorphism
$\mu_q : \{\mathtt{0}, \mathtt{1}\}^* \to \mathrm{GL}_2(\mathbb{Z}[q^{\pm 1}])$ sending `false` to
$R_q L_q$ and `true` to $R_q^2 L_q^2$. -/
noncomputable def laurentMuGL :
    FreeMonoid Bool →* Matrix.GeneralLinearGroup (Fin 2) (LaurentPolynomial ℤ) :=
  FreeMonoid.lift fun b ↦
    Matrix.GeneralLinearGroup.mk'' (qMuGen (LaurentPolynomial.T 1) b)
      (by cases b <;> simp [LaurentPolynomial.isUnit_T])

@[simp, grind =]
theorem coe_laurentMuGL (x : FreeMonoid Bool) :
    (laurentMuGL x : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) =
      laurentMu x.toList := by
  change Units.coeHom (Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℤ)) (laurentMuGL x) = _
  rw [laurentMuGL, FreeMonoid.lift_apply, map_list_prod, List.map_map, laurentMu_def, qMu_def]
  rfl

/-- Ring homomorphism $\mathbb{Z}[q^{\pm 1}] \to R$ evaluating the Laurent indeterminate $T^1$ at
a unit $u \in R^\times$. -/
noncomputable def evalLaurentUnit {R : Type*} [CommRing R] (u : Rˣ) :
    LaurentPolynomial ℤ →+* R :=
  LaurentPolynomial.eval₂ (Int.castRingHom R) u

theorem evalLaurentUnit_def {R : Type*} [CommRing R] (u : Rˣ) :
    evalLaurentUnit u = LaurentPolynomial.eval₂ (Int.castRingHom R) u := by rfl

@[simp, grind =]
theorem evalLaurentUnit_T {R : Type*} [CommRing R] (u : Rˣ) (n : ℤ) :
    evalLaurentUnit u (LaurentPolynomial.T n) = ((u ^ n : Rˣ) : R) :=
  LaurentPolynomial.eval₂_T (Int.castRingHom R) u n

@[grind =]
theorem evalLaurentUnit_C {R : Type*} [CommRing R] (u : Rˣ) (c : ℤ) :
    evalLaurentUnit u (LaurentPolynomial.C c) = (c : R) := by
  simp

@[simp, grind =]
theorem evalLaurentUnit_toLaurent {R : Type*} [CommRing R] (u : Rˣ) (p : Polynomial ℤ) :
    evalLaurentUnit u p.toLaurent = Polynomial.eval₂ (Int.castRingHom R) (u : R) p :=
  LaurentPolynomial.eval₂_toLaurent (Int.castRingHom R) u p

@[simp, grind =]
theorem evalLaurentUnit_laurentWordMatrix {R : Type*} [CommRing R] (u : Rˣ) (w : List Bool)
    (i j : Fin 2) :
    evalLaurentUnit u (laurentWordMatrix w i j) = qWordMatrix (u : R) w i j := by
  rw [laurentWordMatrix_def, map_qWordMatrix_apply, evalLaurentUnit_T, zpow_one]

@[simp, grind =]
theorem evalLaurentUnit_laurentMu {R : Type*} [CommRing R] (u : Rˣ) (w : List Bool)
    (i j : Fin 2) :
    evalLaurentUnit u (laurentMu w i j) = qMu (u : R) w i j := by
  rw [laurentMu_def, map_qMu_apply, evalLaurentUnit_T, zpow_one]

@[simp, grind =]
theorem evalLaurentUnit_laurentMu12 {R : Type*} [CommRing R] (u : Rˣ) (w : List Bool) :
    evalLaurentUnit u (laurentMu12 w) = qMu (u : R) w 0 1 :=
  evalLaurentUnit_laurentMu u w 0 1

@[simp, grind =]
theorem evalLaurentUnit_laurentWordMatrix12 {R : Type*} [CommRing R] (u : Rˣ) (w : List Bool) :
    evalLaurentUnit u (laurentWordMatrix12 w) = qWordMatrix (u : R) w 0 1 :=
  evalLaurentUnit_laurentWordMatrix u w 0 1

end Laurent

/-! ### Polynomial Lifts, Nonnegative Integer Coefficients, and Worked Examples -/

section Polynomial

open Polynomial

/-- Elementary word matrix $M_X(w) \in \mathrm{Mat}_2(\mathbb{Z}[X])$ over $\mathbb{Z}[X]$. -/
noncomputable def polyWordMatrix (w : List Bool) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  qWordMatrix Polynomial.X w

/-- $q$-Markoff matrix $\mu_X(w) \in \mathrm{Mat}_2(\mathbb{Z}[X])$ over $\mathbb{Z}[X]$. -/
noncomputable def polyMu (w : List Bool) : Matrix (Fin 2) (Fin 2) (Polynomial ℤ) :=
  qMu Polynomial.X w

/-- Upper-right polynomial entry $\mu_X(w)_{12} \in \mathbb{Z}[X]$. -/
noncomputable def polyMu12 (w : List Bool) : Polynomial ℤ :=
  polyMu w 0 1

theorem polyWordMatrix_def (w : List Bool) :
    polyWordMatrix w = qWordMatrix Polynomial.X w := by rfl

theorem polyMu_def (w : List Bool) :
    polyMu w = qMu Polynomial.X w := by rfl

theorem polyMu12_def (w : List Bool) :
    polyMu12 w = polyMu w 0 1 := by rfl

@[simp, grind =]
theorem polyWordMatrix_nil : polyWordMatrix [] = 1 :=
  qWordMatrix_nil _

@[simp, grind =]
theorem polyWordMatrix_cons (b : Bool) (w : List Bool) :
    polyWordMatrix (b :: w) = qWordMatrixGen Polynomial.X b * polyWordMatrix w :=
  qWordMatrix_cons _ b w

@[grind =]
theorem polyWordMatrix_singleton (b : Bool) :
    polyWordMatrix [b] = qWordMatrixGen Polynomial.X b :=
  qWordMatrix_singleton _ b

@[simp, grind =]
theorem polyWordMatrix_append (u v : List Bool) :
    polyWordMatrix (u ++ v) = polyWordMatrix u * polyWordMatrix v :=
  qWordMatrix_append _ u v

@[simp, grind =]
theorem det_polyWordMatrix (w : List Bool) :
    (polyWordMatrix w).det = Polynomial.X ^ w.length :=
  det_qWordMatrix _ w

@[simp, grind =]
theorem polyMu_nil : polyMu [] = 1 :=
  qMu_nil _

@[simp, grind =]
theorem polyMu_cons (b : Bool) (w : List Bool) :
    polyMu (b :: w) = qMuGen Polynomial.X b * polyMu w :=
  qMu_cons _ b w

@[grind =]
theorem polyMu_singleton (b : Bool) :
    polyMu [b] = qMuGen Polynomial.X b :=
  qMu_singleton _ b

@[simp, grind =]
theorem polyMu_append (u v : List Bool) :
    polyMu (u ++ v) = polyMu u * polyMu v :=
  qMu_append _ u v

@[simp, grind =]
theorem det_polyMu (w : List Bool) :
    (polyMu w).det = Polynomial.X ^ (2 * (w.length + w.count true)) :=
  det_qMu _ w

theorem polyMu_eq_polyWordMatrix_sigmaWord (w : List Bool) :
    polyMu w = polyWordMatrix (sigmaWord w) :=
  qMu_eq_qWordMatrix_sigmaWord _ w

@[simp, grind =]
theorem polyMu12_nil : polyMu12 [] = 0 := by
  rw [polyMu12_def, polyMu_nil]
  simp

@[simp, grind =]
theorem toLaurent_polyWordMatrix (w : List Bool) (i j : Fin 2) :
    (polyWordMatrix w i j).toLaurent = laurentWordMatrix w i j := by
  rw [polyWordMatrix_def, laurentWordMatrix_def, map_qWordMatrix_apply, Polynomial.toLaurent_X]

@[simp, grind =]
theorem toLaurent_polyMu (w : List Bool) (i j : Fin 2) :
    (polyMu w i j).toLaurent = laurentMu w i j := by
  rw [polyMu_def, laurentMu_def, map_qMu_apply, Polynomial.toLaurent_X]

@[simp, grind =]
theorem toLaurent_polyMu12 (w : List Bool) :
    (polyMu12 w).toLaurent = laurentMu12 w :=
  toLaurent_polyMu w 0 1

/-- Two binary words have the same Laurent $(1, 2)$-entry $\mu_q(w)_{12}$ if and only if they have
the same polynomial $(1, 2)$-entry in $\mathbb{Z}[X]$. -/
theorem laurentMu12_eq_iff_polyMu12_eq (w w' : List Bool) :
    laurentMu12 w = laurentMu12 w' ↔ polyMu12 w = polyMu12 w' := by
  rw [← toLaurent_polyMu12, ← toLaurent_polyMu12, Polynomial.toLaurent_inj]

/-- Two binary words have the same Laurent $(1, 2)$-entry $M_q(w)_{12}$ if and only if they have
the same polynomial $(1, 2)$-entry in $\mathbb{Z}[X]$. -/
theorem laurentWordMatrix12_eq_iff_polyWordMatrix_eq (w w' : List Bool) :
    laurentWordMatrix12 w = laurentWordMatrix12 w' ↔
      polyWordMatrix w 0 1 = polyWordMatrix w' 0 1 := by
  rw [laurentWordMatrix12_def, laurentWordMatrix12_def, ← toLaurent_polyWordMatrix,
    ← toLaurent_polyWordMatrix, Polynomial.toLaurent_inj]

private lemma coeff_mul_nonneg {p q : Polynomial ℤ}
    (hp : ∀ n, 0 ≤ p.coeff n) (hq : ∀ n, 0 ≤ q.coeff n) (n : ℕ) :
    0 ≤ (p * q).coeff n := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private lemma coeff_qWordMatrixGen_nonneg (b : Bool) (i j : Fin 2) (n : ℕ) :
    0 ≤ (qWordMatrixGen (Polynomial.X : Polynomial ℤ) b i j).coeff n := by
  cases b <;> fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, qWordMatrixGen_false, qWordMatrixGen_true,
      qMatrixL_zero_zero, qMatrixL_zero_one, qMatrixL_one_zero, qMatrixL_one_one,
      qMatrixR_zero_zero, qMatrixR_zero_one, qMatrixR_one_zero, qMatrixR_one_one]
  all_goals
    first
    | rw [Polynomial.coeff_zero]
    | (rw [Polynomial.coeff_one]; split_ifs <;> omega)
    | (rw [Polynomial.coeff_X]; split_ifs <;> omega)

/-- Every entry of $M_X(w) \in \mathrm{Mat}_2(\mathbb{Z}[X])$ has nonnegative integer
coefficients. -/
theorem coeff_polyWordMatrix_nonneg (w : List Bool) (i j : Fin 2) (n : ℕ) :
    0 ≤ (polyWordMatrix w i j).coeff n := by
  induction w generalizing i j n with
  | nil =>
    by_cases hij : i = j
    · subst hij
      rw [polyWordMatrix_nil, Matrix.one_apply_eq, Polynomial.coeff_one]
      split_ifs <;> omega
    · rw [polyWordMatrix_nil, Matrix.one_apply_ne hij, Polynomial.coeff_zero]
  | cons b w ih =>
    rw [polyWordMatrix_cons, Matrix.mul_apply, Fin.sum_univ_two, Polynomial.coeff_add]
    exact add_nonneg
      (coeff_mul_nonneg (coeff_qWordMatrixGen_nonneg b i 0) (ih 0 j) n)
      (coeff_mul_nonneg (coeff_qWordMatrixGen_nonneg b i 1) (ih 1 j) n)

/-- Every entry of $\mu_X(w) \in \mathrm{Mat}_2(\mathbb{Z}[X])$ has nonnegative integer
coefficients. -/
theorem coeff_polyMu_nonneg (w : List Bool) (i j : Fin 2) (n : ℕ) :
    0 ≤ (polyMu w i j).coeff n := by
  rw [polyMu_eq_polyWordMatrix_sigmaWord]
  exact coeff_polyWordMatrix_nonneg (sigmaWord w) i j n

/-- For every binary word $w$, the polynomial $\mu_X(w)_{12} \in \mathbb{Z}[X]$ has nonnegative
integer coefficients. -/
theorem coeff_polyMu12_nonneg (w : List Bool) (n : ℕ) :
    0 ≤ (polyMu12 w).coeff n :=
  coeff_polyMu_nonneg w 0 1 n

@[simp, grind =]
theorem eval₂_polyWordMatrix {R : Type*} [CommRing R] (q : R) (w : List Bool) (i j : Fin 2) :
    Polynomial.eval₂ (Int.castRingHom R) q (polyWordMatrix w i j) = qWordMatrix q w i j := by
  rw [polyWordMatrix_def, ← Polynomial.coe_eval₂RingHom, map_qWordMatrix_apply,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

@[simp, grind =]
theorem eval₂_polyMu {R : Type*} [CommRing R] (q : R) (w : List Bool) (i j : Fin 2) :
    Polynomial.eval₂ (Int.castRingHom R) q (polyMu w i j) = qMu q w i j := by
  rw [polyMu_def, ← Polynomial.coe_eval₂RingHom, map_qMu_apply,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

@[simp, grind =]
theorem eval₂_polyMu12 {R : Type*} [CommRing R] (q : R) (w : List Bool) :
    Polynomial.eval₂ (Int.castRingHom R) q (polyMu12 w) = qMu q w 0 1 :=
  eval₂_polyMu q w 0 1

@[simp, grind =]
theorem eval_polyWordMatrix (x : ℤ) (w : List Bool) (i j : Fin 2) :
    (polyWordMatrix w i j).eval x = qWordMatrix x w i j := by
  rw [polyWordMatrix_def, ← Polynomial.coe_evalRingHom, map_qWordMatrix_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_X]

@[simp, grind =]
theorem eval_polyMu (x : ℤ) (w : List Bool) (i j : Fin 2) :
    (polyMu w i j).eval x = qMu x w i j := by
  rw [polyMu_def, ← Polynomial.coe_evalRingHom, map_qMu_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_X]

@[simp, grind =]
theorem eval_polyMu12 (x : ℤ) (w : List Bool) :
    (polyMu12 w).eval x = qMu x w 0 1 :=
  eval_polyMu x w 0 1

/-- Evaluating $\mu_X(w)$ at $X = 1$ recovers the classical integer Markoff matrix $\mu_1(w)$. -/
theorem eval_one_polyMu (w : List Bool) (i j : Fin 2) :
    (polyMu w i j).eval 1 = qMu (1 : ℤ) w i j :=
  eval_polyMu 1 w i j

/-- Evaluating $\mu_X(w)_{12}$ at $X = 1$ recovers the classical upper-right entry
$\mu_1(w)_{12}$. -/
theorem eval_one_polyMu12 (w : List Bool) :
    (polyMu12 w).eval 1 = qMu (1 : ℤ) w 0 1 :=
  eval_polyMu12 1 w

/-! ### Worked Examples and Non-Injectivity on $\{\mathtt{0}, \mathtt{1}\}^*$ -/

/-- Classical Markoff matrix evaluation
$\mu_1(\mathtt{00101}) = \begin{pmatrix} 463 & 194 \\ 284 & 119 \end{pmatrix}$. -/
theorem qMu_one_false_false_true_false_true :
    qMu (1 : ℤ) [false, false, true, false, true] =
      Matrix.of ![![463, 194], ![284, 119]] := by
  simp only [qMu_cons, qMu_nil, mul_one, qMuGen_one_false, qMuGen_one_true, Matrix.mul_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Explicit $q$-Markoff polynomial associated to the Christoffel word $\mathtt{00101}$. -/
theorem polyMu12_false_false_true_false_true :
    polyMu12 [false, false, true, false, true] =
      1 + 4 * X + 10 * X ^ 2 + 18 * X ^ 3 + 27 * X ^ 4 + 33 * X ^ 5 + 33 * X ^ 6 +
        29 * X ^ 7 + 21 * X ^ 8 + 12 * X ^ 9 + 5 * X ^ 10 + X ^ 11 := by
  rw [polyMu12_def]
  simp only [polyMu_cons, polyMu_nil, mul_one, qMuGen_false, qMuGen_true, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Evaluating $\mu_X(\mathtt{00101})_{12}$ at $X = 1$ yields the Markoff number $194$. -/
theorem eval_one_polyMu12_false_false_true_false_true :
    (polyMu12 [false, false, true, false, true]).eval 1 = 194 := by
  rw [polyMu12_false_false_true_false_true]
  simp

/-- Explicit $q$-Markoff polynomial associated to the non-Christoffel word $\mathtt{00011}$. -/
theorem polyMu12_false_false_false_true_true :
    polyMu12 [false, false, false, true, true] =
      1 + 4 * X + 10 * X ^ 2 + 19 * X ^ 3 + 27 * X ^ 4 + 33 * X ^ 5 + 34 * X ^ 6 +
        29 * X ^ 7 + 21 * X ^ 8 + 12 * X ^ 9 + 5 * X ^ 10 + X ^ 11 := by
  rw [polyMu12_def]
  simp only [polyMu_cons, polyMu_nil, mul_one, qMuGen_false, qMuGen_true, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Collision $\mu_X(\mathtt{00011})_{12} = \mu_X(\mathtt{01001})_{12}$ in $\mathbb{Z}[X]$. -/
theorem polyMu12_false_false_false_true_true_eq :
    polyMu12 [false, false, false, true, true] =
      polyMu12 [false, true, false, false, true] := by
  rw [polyMu12_false_false_false_true_true, polyMu12_def]
  simp only [polyMu_cons, polyMu_nil, mul_one, qMuGen_false, qMuGen_true, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Collision $\mu_q(\mathtt{00011})_{12} = \mu_q(\mathtt{01001})_{12}$ in
$\mathbb{Z}[q^{\pm 1}]$. -/
theorem laurentMu12_false_false_false_true_true_eq :
    laurentMu12 [false, false, false, true, true] =
      laurentMu12 [false, true, false, false, true] :=
  (laurentMu12_eq_iff_polyMu12_eq _ _).mpr polyMu12_false_false_false_true_true_eq

/-- The map $w \mapsto \mu_q(w)_{12}$ is not injective on arbitrary binary words
$\{\mathtt{0}, \mathtt{1}\}^*$. -/
theorem not_injective_laurentMu12 : ¬ Function.Injective laurentMu12 := by
  intro h
  have h_eq := h laurentMu12_false_false_false_true_true_eq
  simp at h_eq

/-- The polynomial map $w \mapsto \mu_X(w)_{12}$ is not injective on arbitrary binary words
$\{\mathtt{0}, \mathtt{1}\}^*$. -/
theorem not_injective_polyMu12 : ¬ Function.Injective polyMu12 := by
  intro h
  have h_eq := h polyMu12_false_false_false_true_true_eq
  simp at h_eq

/-- Explicit $(1, 2)$-entry of $M_X(\mathtt{110000011})$ in $\mathbb{Z}[X]$. -/
theorem polyWordMatrix_example_01 :
    polyWordMatrix [true, true, false, false, false, false, false, true, true] 0 1 =
      1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3 + 4 * X ^ 4 + 4 * X ^ 5 + 3 * X ^ 6 +
        2 * X ^ 7 + X ^ 8 := by
  simp only [polyWordMatrix_cons, polyWordMatrix_nil, mul_one, qWordMatrixGen_false,
    qWordMatrixGen_true, qMatrixL_def, qMatrixR_def, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Collision $M_q(\mathtt{110000011})_{12} = M_q(\mathtt{100010001})_{12}$ in
$\mathbb{Z}[q^{\pm 1}]$. -/
theorem laurentWordMatrix12_example_eq :
    laurentWordMatrix12 [true, true, false, false, false, false, false, true, true] =
      laurentWordMatrix12 [true, false, false, false, true, false, false, false, true] := by
  rw [laurentWordMatrix12_eq_iff_polyWordMatrix_eq, polyWordMatrix_example_01]
  simp only [polyWordMatrix_cons, polyWordMatrix_nil, mul_one, qWordMatrixGen_false,
    qWordMatrixGen_true, qMatrixL_def, qMatrixR_def, Matrix.mul_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

end Polynomial

end Papers.arxiv_2212_09852
