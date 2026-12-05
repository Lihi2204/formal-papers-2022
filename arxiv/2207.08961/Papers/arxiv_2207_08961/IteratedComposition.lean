module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.LocalIntegrability

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Iterated Slice Composition and Polynomial Matrix Power Representation

This module develops the $N$-fold iterated last-coordinate slice composition $\phi^N$ of a
polydegree $(n, 1)$ rational inner function on `unitPolydisc (m + 1)` together with its
polynomial matrix power representation $M_{\phi}^N$, exact reflection duality, polydisc stability,
and rational inner property. All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Iterated slice composition**: `iteratedSliceFun`, `iteratedSliceFun_zero`,
  `iteratedSliceFun_succ`, `iteratedSliceFun_one`, `iteratedSliceFun_two`,
  `iteratedSliceFun_snoc_eq_iterate`, `iteratedSliceFun_add`,
  `norm_iteratedSliceFun_lt_one_of_mem_unitPolydisc`.
* **Polynomial matrix power and rational representation**: `iteratedSliceMatrixPoly`,
  `iteratedNum`, `iteratedDenom`, `slicePoly₁_rename_add_X_mul_rename`,
  `slicePoly₂_rename_add_X_mul_rename`, `slicePoly₁_iteratedDenom`, `slicePoly₂_iteratedDenom`,
  `slicePoly₁_iteratedNum`, `slicePoly₂_iteratedNum`, `degreeOf_sliceMatrixPoly_pow_le`,
  `degreeOf_iteratedDenom_castSucc_le`, `degreeOf_iteratedDenom_last_le`,
  `degreeOf_iteratedNum_castSucc_le`, `degreeOf_iteratedNum_last_le`,
  `sliceMatrixPoly_pow_zero_zero_eq_reflectWith`, `sliceMatrixPoly_pow_zero_one_eq_reflectWith`,
  `iteratedNum_eq_C_mul_reflection`, `sliceMatrixPoly_iteratedDenom_eq_pow`,
  `sliceDetPoly_iteratedDenom_eq_pow`, `sliceDet_iteratedDenom_eq_pow`,
  `eval_iteratedDenom_succ_eq_mul`, `eval_iteratedNum_succ_eq_mul`,
  `isStableOnPolydisc_iteratedDenom`, `iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc`,
  `isPolydiscInner_iteratedSliceFun`, `isPolydiscRationalInner_iteratedSliceFun`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Definition `\label{iterdef}` (`main.tex:208-212`): `iteratedSliceFun`,
  `iteratedSliceFun_snoc_eq_iterate`, `norm_iteratedSliceFun_lt_one_of_mem_unitPolydisc`.
* Slice matrix powers, degree bounds, reflection duality, and rational inner property
  (`main.tex:213, 219-222`): `iteratedSliceMatrixPoly`, `iteratedNum`, `iteratedDenom`,
  `degreeOf_iteratedDenom_castSucc_le`, `degreeOf_iteratedDenom_last_le`,
  `iteratedNum_eq_C_mul_reflection`, `sliceMatrixPoly_iteratedDenom_eq_pow`,
  `sliceDet_iteratedDenom_eq_pow`, `isStableOnPolydisc_iteratedDenom`,
  `iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc`, `isPolydiscRationalInner_iteratedSliceFun`.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Section 1: Iterated slice composition -/

section IteratedSliceFun

/-- The $N$-fold iterated last-coordinate slice composition $\phi^N$ of a function
`f : (Fin (m + 1) → ℂ) → ℂ`, satisfying `iteratedSliceFun f 0 z = z (Fin.last m)` and
`iteratedSliceFun f (N + 1) z = f (Fin.snoc (Fin.init z) (iteratedSliceFun f N z))`. -/
noncomputable def iteratedSliceFun {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) :
    ℕ → (Fin (m + 1) → ℂ) → ℂ
  | 0, z => z (Fin.last m)
  | N + 1, z => f (Fin.snoc (Fin.init z) (iteratedSliceFun f N z))

@[simp]
theorem iteratedSliceFun_zero {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (z : Fin (m + 1) → ℂ) :
    iteratedSliceFun f 0 z = z (Fin.last m) := by rfl

@[simp]
theorem iteratedSliceFun_succ {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (N : ℕ)
    (z : Fin (m + 1) → ℂ) :
    iteratedSliceFun f (N + 1) z = f (Fin.snoc (Fin.init z) (iteratedSliceFun f N z)) := by rfl

theorem iteratedSliceFun_one {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (z : Fin (m + 1) → ℂ) :
    iteratedSliceFun f 1 z = f z := by
  simp [iteratedSliceFun_succ, Fin.snoc_init_self]

/-- Explicit expansion of the $2$-fold iterated slice composition. -/
theorem iteratedSliceFun_two {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (z : Fin (m + 1) → ℂ) :
    iteratedSliceFun f 2 z = f (Fin.snoc (Fin.init z) (f z)) := by
  simp [show (2 : ℕ) = 1 + 1 from rfl]

/-- On a slice `Fin.snoc ξ w`, `iteratedSliceFun f N` equals the $N$-fold iterate of the
one-variable slice function `s ↦ f (Fin.snoc ξ s)`. -/
theorem iteratedSliceFun_snoc_eq_iterate {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (N : ℕ)
    (ξ : Fin m → ℂ) (w : ℂ) :
    iteratedSliceFun f N (Fin.snoc ξ w) = (fun s ↦ f (Fin.snoc ξ s))^[N] w := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iteratedSliceFun_succ, Fin.init_snoc, ih, Function.iterate_succ_apply']

/-- Semigroup composition identity for `iteratedSliceFun`. -/
theorem iteratedSliceFun_add {m : ℕ} (f : (Fin (m + 1) → ℂ) → ℂ) (M N : ℕ)
    (z : Fin (m + 1) → ℂ) :
    iteratedSliceFun f (M + N) z =
      iteratedSliceFun f M (Fin.snoc (Fin.init z) (iteratedSliceFun f N z)) := by
  have hN : iteratedSliceFun f N z =
      (fun s ↦ f (Fin.snoc (Fin.init z) s))^[N] (z (Fin.last m)) := by
    conv_lhs => rw [← Fin.snoc_init_self z]
    exact iteratedSliceFun_snoc_eq_iterate f N (Fin.init z) (z (Fin.last m))
  conv_lhs => rw [← Fin.snoc_init_self z, iteratedSliceFun_snoc_eq_iterate]
  rw [iteratedSliceFun_snoc_eq_iterate, hN, Function.iterate_add_apply]

/-- For a finite-singularity polydegree `(n, 1)` polynomial `p` and `‖c‖ = 1`, every iterate
`iteratedSliceFun (ratInner p c 0) N` maps `unitPolydisc (m + 1)` strictly into the open unit
disc. -/
theorem norm_iteratedSliceFun_lt_one_of_mem_unitPolydisc {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    ‖iteratedSliceFun (ratInner p c 0) N z‖ < 1 := by
  induction N with
  | zero => simpa using mem_unitPolydisc_iff.mp hz (Fin.last m)
  | succ N ih =>
    rw [iteratedSliceFun_succ]
    refine norm_ratInner_lt_one_of_mem_unitPolydisc hp hc (mem_unitPolydisc_iff.mpr fun i ↦ ?_)
    cases i using Fin.lastCases with
    | last => simpa using ih
    | cast j => simpa [Fin.init_def] using mem_unitPolydisc_iff.mp hz j.castSucc

end IteratedSliceFun

/-! ### Section 2: Polynomial matrix powers and rational representation -/

section MatrixPower

/-- The $N$-th power `(sliceMatrixPoly p c) ^ N` of the polynomial slice matrix. -/
noncomputable def iteratedSliceMatrixPoly {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    (c : ℂ) (N : ℕ) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin m) ℂ) :=
  sliceMatrixPoly p c ^ N

theorem iteratedSliceMatrixPoly_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    iteratedSliceMatrixPoly p c N = sliceMatrixPoly p c ^ N := by rfl

/-- The uncancelled numerator polynomial of the $N$-fold iterated slice composition, read off
from the top row of `sliceMatrixPoly p c ^ N`. -/
noncomputable def iteratedNum {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    MvPolynomial (Fin (m + 1)) ℂ :=
  rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 0 1) +
    X (Fin.last m) * rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 0 0)

theorem iteratedNum_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    iteratedNum p c N =
      rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 0 1) +
        X (Fin.last m) * rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 0 0) := by rfl

/-- The uncancelled denominator polynomial of the $N$-fold iterated slice composition, read off
from the bottom row of `sliceMatrixPoly p c ^ N`. -/
noncomputable def iteratedDenom {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    MvPolynomial (Fin (m + 1)) ℂ :=
  rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 1 1) +
    X (Fin.last m) * rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 1 0)

theorem iteratedDenom_def {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    iteratedDenom p c N =
      rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 1 1) +
        X (Fin.last m) * rename Fin.castSucc ((sliceMatrixPoly p c ^ N) 1 0) := by rfl

@[simp]
theorem iteratedNum_zero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    iteratedNum p c 0 = X (Fin.last m) := by
  simp [iteratedNum_def]

@[simp]
theorem iteratedDenom_zero {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) :
    iteratedDenom p c 0 = 1 := by
  simp [iteratedDenom_def]

/-- For `p.degreeOf (Fin.last m) = 1`, `iteratedNum p c 1` equals `C c * p.reflection`. -/
theorem iteratedNum_one {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) = 1) (c : ℂ) :
    iteratedNum p c 1 = C c * p.reflection := by
  rw [iteratedNum_def, pow_one, sliceMatrixPoly_zero_one, sliceMatrixPoly_zero_zero,
    reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ hp]
  simp only [map_mul, rename_C]
  ring

/-- For `p.degreeOf (Fin.last m) ≤ 1`, `iteratedDenom p c 1` equals `p`. -/
theorem iteratedDenom_one {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) ≤ 1) (c : ℂ) :
    iteratedDenom p c 1 = p := by
  rw [iteratedDenom_def, pow_one, sliceMatrixPoly_one_one, sliceMatrixPoly_one_zero,
    ← eq_slicePoly₁_add_X_mul_slicePoly₂ hp]

private lemma finSuccEquiv'_last_rename_castSucc {m : ℕ} (a : MvPolynomial (Fin m) ℂ) :
    finSuccEquiv' ℂ (Fin.last m) (rename Fin.castSucc a) = Polynomial.C a := by
  have h : rename Fin.castSucc a = (finSuccEquiv' ℂ (Fin.last m)).symm (Polynomial.C a) := by
    rw [finSuccEquiv'_symm_C, Fin.succAbove_last]
  rw [h, AlgEquiv.apply_symm_apply]

/-- Extracting the degree-0 slice coefficient from a polynomial written in the form
`rename Fin.castSucc a + X (Fin.last m) * rename Fin.castSucc b`. -/
theorem slicePoly₁_rename_add_X_mul_rename {m : ℕ} (a b : MvPolynomial (Fin m) ℂ) :
    slicePoly₁ (rename Fin.castSucc a + X (Fin.last m) * rename Fin.castSucc b) = a := by
  rw [slicePoly₁_def, map_add, map_mul, finSuccEquiv'_last_rename_castSucc,
    finSuccEquiv'_last_rename_castSucc, finSuccEquiv'_X_self]
  simp

/-- Extracting the degree-1 slice coefficient from a polynomial written in the form
`rename Fin.castSucc a + X (Fin.last m) * rename Fin.castSucc b`. -/
theorem slicePoly₂_rename_add_X_mul_rename {m : ℕ} (a b : MvPolynomial (Fin m) ℂ) :
    slicePoly₂ (rename Fin.castSucc a + X (Fin.last m) * rename Fin.castSucc b) = b := by
  rw [slicePoly₂_def, map_add, map_mul, finSuccEquiv'_last_rename_castSucc,
    finSuccEquiv'_last_rename_castSucc, finSuccEquiv'_X_self]
  simp

@[simp]
theorem slicePoly₁_iteratedDenom {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    slicePoly₁ (iteratedDenom p c N) = (sliceMatrixPoly p c ^ N) 1 1 := by
  rw [iteratedDenom_def]
  exact slicePoly₁_rename_add_X_mul_rename _ _

@[simp]
theorem slicePoly₂_iteratedDenom {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    slicePoly₂ (iteratedDenom p c N) = (sliceMatrixPoly p c ^ N) 1 0 := by
  rw [iteratedDenom_def]
  exact slicePoly₂_rename_add_X_mul_rename _ _

@[simp]
theorem slicePoly₁_iteratedNum {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    slicePoly₁ (iteratedNum p c N) = (sliceMatrixPoly p c ^ N) 0 1 := by
  rw [iteratedNum_def]
  exact slicePoly₁_rename_add_X_mul_rename _ _

@[simp]
theorem slicePoly₂_iteratedNum {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ) :
    slicePoly₂ (iteratedNum p c N) = (sliceMatrixPoly p c ^ N) 0 0 := by
  rw [iteratedNum_def]
  exact slicePoly₂_rename_add_X_mul_rename _ _

private lemma degreeOf_sliceMatrixPoly_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (a b : Fin 2) (i : Fin m) :
    (sliceMatrixPoly p c a b).degreeOf i ≤ p.degreeOf i.castSucc := by
  fin_cases a <;> fin_cases b
  · exact (degreeOf_mul_le i _ _).trans
      (by rw [degreeOf_C, zero_add]; exact degreeOf_sliceRefl₁_le p i)
  · exact (degreeOf_mul_le i _ _).trans
      (by rw [degreeOf_C, zero_add]; exact degreeOf_sliceRefl₂_le p i)
  · exact degreeOf_slicePoly₂_le p i
  · exact degreeOf_slicePoly₁_le p i

/-- Every entry of `(sliceMatrixPoly p c) ^ N` has degree in variable `i` at most
`N * p.degreeOf i.castSucc`. -/
theorem degreeOf_sliceMatrixPoly_pow_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (N : ℕ) (a b : Fin 2) (i : Fin m) :
    ((sliceMatrixPoly p c ^ N) a b).degreeOf i ≤ N * p.degreeOf i.castSucc := by
  induction N generalizing a b with
  | zero =>
    rw [pow_zero, zero_mul]
    by_cases h : a = b
    · subst h; simp
    · simp [Matrix.one_apply_ne h]
  | succ N ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    refine (degreeOf_add_le i _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le i _ _).trans
        (by linarith [degreeOf_sliceMatrixPoly_le p c a 0 i, ih 0 b])
    · exact (degreeOf_mul_le i _ _).trans
        (by linarith [degreeOf_sliceMatrixPoly_le p c a 1 i, ih 1 b])

private lemma degreeOf_last_rename_castSucc {m : ℕ} (q : MvPolynomial (Fin m) ℂ) :
    (rename Fin.castSucc q).degreeOf (Fin.last m) = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  conv_lhs => rw [q.as_sum, map_sum]
  refine (degreeOf_sum_le (Fin.last m) _ _).trans (Finset.sup_le fun s _ ↦ ?_)
  rw [rename_monomial]
  by_cases hc : q.coeff s = 0
  · rw [hc, map_zero, degreeOf_zero]
  · rw [degreeOf_monomial_eq _ _ hc, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj

private lemma degreeOf_rename_castSucc_eq {m : ℕ} (q : MvPolynomial (Fin m) ℂ) (i : Fin m) :
    (rename Fin.castSucc q).degreeOf i.castSucc = q.degreeOf i :=
  degreeOf_rename_of_injective (Fin.castSucc_injective m) i

/-- For every `i : Fin m`, `(iteratedDenom p c N).degreeOf i.castSucc` is at most
`N * p.degreeOf i.castSucc`. -/
theorem degreeOf_iteratedDenom_castSucc_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (N : ℕ) (i : Fin m) :
    (iteratedDenom p c N).degreeOf i.castSucc ≤ N * p.degreeOf i.castSucc := by
  rw [iteratedDenom_def]
  refine (degreeOf_add_le i.castSucc _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_rename_castSucc_eq]; exact degreeOf_sliceMatrixPoly_pow_le p c N 1 1 i
  · refine (degreeOf_mul_le i.castSucc _ _).trans ?_
    rw [degreeOf_X_of_ne (Fin.castSucc_lt_last i).ne, zero_add, degreeOf_rename_castSucc_eq]
    exact degreeOf_sliceMatrixPoly_pow_le p c N 1 0 i

/-- The degree of `iteratedDenom p c N` in the last variable `Fin.last m` is at most `1`. -/
theorem degreeOf_iteratedDenom_last_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (N : ℕ) :
    (iteratedDenom p c N).degreeOf (Fin.last m) ≤ 1 := by
  rw [iteratedDenom_def]
  refine (degreeOf_add_le (Fin.last m) _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_last_rename_castSucc]; exact zero_le_one
  · refine (degreeOf_mul_le (Fin.last m) _ _).trans ?_
    simp [degreeOf_last_rename_castSucc]

/-- For every `i : Fin m`, `(iteratedNum p c N).degreeOf i.castSucc` is at most
`N * p.degreeOf i.castSucc`. -/
theorem degreeOf_iteratedNum_castSucc_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (N : ℕ) (i : Fin m) :
    (iteratedNum p c N).degreeOf i.castSucc ≤ N * p.degreeOf i.castSucc := by
  rw [iteratedNum_def]
  refine (degreeOf_add_le i.castSucc _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_rename_castSucc_eq]; exact degreeOf_sliceMatrixPoly_pow_le p c N 0 1 i
  · refine (degreeOf_mul_le i.castSucc _ _).trans ?_
    rw [degreeOf_X_of_ne (Fin.castSucc_lt_last i).ne, zero_add, degreeOf_rename_castSucc_eq]
    exact degreeOf_sliceMatrixPoly_pow_le p c N 0 0 i

/-- The degree of `iteratedNum p c N` in the last variable `Fin.last m` is at most `1`. -/
theorem degreeOf_iteratedNum_last_le {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ)
    (N : ℕ) :
    (iteratedNum p c N).degreeOf (Fin.last m) ≤ 1 := by
  rw [iteratedNum_def]
  refine (degreeOf_add_le (Fin.last m) _ _).trans (max_le ?_ ?_)
  · rw [degreeOf_last_rename_castSucc]; exact zero_le_one
  · refine (degreeOf_mul_le (Fin.last m) _ _).trans ?_
    simp [degreeOf_last_rename_castSucc]

private lemma star_mul_eq_one_of_norm_eq_one' {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

private lemma sliceMatrixPoly_pow_reflectWith {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    (sliceMatrixPoly p c ^ N) 0 0 =
        C (c ^ N) * ((sliceMatrixPoly p c ^ N) 1 1).reflectWith
          (fun i ↦ N * p.degreeOf i.castSucc) ∧
      (sliceMatrixPoly p c ^ N) 0 1 =
        C (c ^ N) * ((sliceMatrixPoly p c ^ N) 1 0).reflectWith
          (fun i ↦ N * p.degreeOf i.castSucc) := by
  let d : Fin m → ℕ := fun i ↦ p.degreeOf i.castSucc
  have hc_conj : c * star c = 1 := star_mul_eq_one_of_norm_eq_one' hc
  induction N with
  | zero =>
    constructor
    · simp only [pow_zero, Matrix.one_apply_eq, zero_mul, map_one, one_mul]
      conv_rhs => rw [← map_one C, reflectWith_C]
      have h0 : Finsupp.equivFunOnFinite.symm (fun _ : Fin m ↦ 0) = 0 := by
        ext i; simp
      rw [h0, star_one, monomial_zero', map_one]
    · simp [reflectWith_zero]
  | succ N ih =>
    rcases ih with ⟨ih00, ih01⟩
    let A := sliceMatrixPoly p c
    let B := sliceMatrixPoly p c ^ N
    let dN : Fin m → ℕ := fun i ↦ N * p.degreeOf i.castSucc
    have hd_add : (fun i : Fin m ↦ (N + 1) * p.degreeOf i.castSucc) = d + dN := by
      ext i; simp only [Pi.add_apply, d, dN]; ring
    have hA_deg : ∀ a b i, (A a b).degreeOf i ≤ d i := fun a b i ↦
      degreeOf_sliceMatrixPoly_le p c a b i
    have hB_deg : ∀ a b i, (B a b).degreeOf i ≤ dN i := fun a b i ↦
      degreeOf_sliceMatrixPoly_pow_le p c N a b i
    have hcN_conj : c ^ N * star (c ^ N) = 1 := by
      rw [star_pow, ← mul_pow, hc_conj, one_pow]
    have hB00 : B 0 0 = C (c ^ N) * (B 1 1).reflectWith dN := ih00
    have hB01 : B 0 1 = C (c ^ N) * (B 1 0).reflectWith dN := ih01
    have hB00_refl : (B 0 0).reflectWith dN = C (star (c ^ N)) * B 1 1 := by
      rw [hB00, reflectWith_C_mul _ (fun i ↦ degreeOf_reflectWith_le _ _ i),
        reflectWith_reflectWith (hB_deg 1 1)]
    have hB01_refl : (B 0 1).reflectWith dN = C (star (c ^ N)) * B 1 0 := by
      rw [hB01, reflectWith_C_mul _ (fun i ↦ degreeOf_reflectWith_le _ _ i),
        reflectWith_reflectWith (hB_deg 1 0)]
    have hA00 : A 0 0 = C c * (A 1 1).reflectWith d := by
      simp only [A, sliceMatrixPoly_zero_zero, sliceMatrixPoly_one_one, sliceRefl₁_def, d]
    have hA01 : A 0 1 = C c * (A 1 0).reflectWith d := by
      simp only [A, sliceMatrixPoly_zero_one, sliceMatrixPoly_one_zero, sliceRefl₂_def, d]
    have hprod_deg (a₁ b₁ a₂ b₂ : Fin 2) (i : Fin m) :
        (A a₁ b₁ * B a₂ b₂).degreeOf i ≤ (d + dN) i :=
      (degreeOf_mul_le i _ _).trans (Nat.add_le_add (hA_deg a₁ b₁ i) (hB_deg a₂ b₂ i))
    rw [pow_succ', hd_add]
    change (A * B) 0 0 = C (c ^ (N + 1)) * ((A * B) 1 1).reflectWith (d + dN) ∧
      (A * B) 0 1 = C (c ^ (N + 1)) * ((A * B) 1 0).reflectWith (d + dN)
    constructor
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        reflectWith_add (hprod_deg 1 0 0 1) (hprod_deg 1 1 1 1),
        reflectWith_mul (hA_deg 1 0) (hB_deg 0 1), reflectWith_mul (hA_deg 1 1) (hB_deg 1 1),
        hB01_refl]
      have hmul : C (c ^ (N + 1)) * (A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 0) =
          A 0 1 * B 1 0 := by
        rw [hA01, pow_succ, map_mul]
        calc C (c ^ N) * C c * (A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 0)
            = (C (c ^ N) * C (star (c ^ N))) * (C c * (A 1 0).reflectWith d * B 1 0) := by ring
          _ = C c * (A 1 0).reflectWith d * B 1 0 := by
              rw [← map_mul, hcN_conj, map_one, one_mul]
      have hmul2 : C (c ^ (N + 1)) * ((A 1 1).reflectWith d * (B 1 1).reflectWith dN) =
          A 0 0 * B 0 0 := by
        rw [hA00, hB00, pow_succ, map_mul]
        ring
      calc A 0 0 * B 0 0 + A 0 1 * B 1 0
          = C (c ^ (N + 1)) * ((A 1 1).reflectWith d * (B 1 1).reflectWith dN) +
              C (c ^ (N + 1)) * (A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 0) := by
            rw [hmul, hmul2]
        _ = C (c ^ (N + 1)) * ((A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 0) +
              (A 1 1).reflectWith d * (B 1 1).reflectWith dN) := by ring
    · rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
        reflectWith_add (hprod_deg 1 0 0 0) (hprod_deg 1 1 1 0),
        reflectWith_mul (hA_deg 1 0) (hB_deg 0 0), reflectWith_mul (hA_deg 1 1) (hB_deg 1 0),
        hB00_refl]
      have hmul : C (c ^ (N + 1)) * (A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 1) =
          A 0 1 * B 1 1 := by
        rw [hA01, pow_succ, map_mul]
        calc C (c ^ N) * C c * (A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 1)
            = (C (c ^ N) * C (star (c ^ N))) * (C c * (A 1 0).reflectWith d * B 1 1) := by ring
          _ = C c * (A 1 0).reflectWith d * B 1 1 := by
              rw [← map_mul, hcN_conj, map_one, one_mul]
      have hmul2 : C (c ^ (N + 1)) * ((A 1 1).reflectWith d * (B 1 0).reflectWith dN) =
          A 0 0 * B 0 1 := by
        rw [hA00, hB01, pow_succ, map_mul]
        ring
      calc A 0 0 * B 0 1 + A 0 1 * B 1 1
          = C (c ^ (N + 1)) * ((A 1 1).reflectWith d * (B 1 0).reflectWith dN) +
              C (c ^ (N + 1)) * (A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 1) := by
            rw [hmul, hmul2]
        _ = C (c ^ (N + 1)) * ((A 1 0).reflectWith d * (C (star (c ^ N)) * B 1 1) +
              (A 1 1).reflectWith d * (B 1 0).reflectWith dN) := by ring

/-- Exact $(0, 0)$-entry reflection duality for `(sliceMatrixPoly p c) ^ N`. -/
theorem sliceMatrixPoly_pow_zero_zero_eq_reflectWith {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    (sliceMatrixPoly p c ^ N) 0 0 =
      C (c ^ N) * ((sliceMatrixPoly p c ^ N) 1 1).reflectWith
        (fun i ↦ N * p.degreeOf i.castSucc) :=
  (sliceMatrixPoly_pow_reflectWith p hc N).1

/-- Exact $(0, 1)$-entry reflection duality for `(sliceMatrixPoly p c) ^ N`. -/
theorem sliceMatrixPoly_pow_zero_one_eq_reflectWith {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    (sliceMatrixPoly p c ^ N) 0 1 =
      C (c ^ N) * ((sliceMatrixPoly p c ^ N) 1 0).reflectWith
        (fun i ↦ N * p.degreeOf i.castSucc) :=
  (sliceMatrixPoly_pow_reflectWith p hc N).2

/-- When `iteratedDenom p c N` achieves the full ambient multidegree
`(N * p.degreeOf i.castSucc, 1)`, `iteratedNum p c N` equals
`C (c ^ N) * (iteratedDenom p c N).reflection`. -/
theorem iteratedNum_eq_C_mul_reflection {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ}
    (hdeg_i : ∀ i : Fin m,
      (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc)
    (hdeg_last : (iteratedDenom p c N).degreeOf (Fin.last m) = 1) :
    iteratedNum p c N = C (c ^ N) * (iteratedDenom p c N).reflection := by
  have hfun : (fun i : Fin m ↦ (iteratedDenom p c N).degreeOf i.castSucc) =
      fun i ↦ N * p.degreeOf i.castSucc := funext hdeg_i
  have hr1 : sliceRefl₁ (iteratedDenom p c N) =
      ((sliceMatrixPoly p c ^ N) 1 1).reflectWith (fun i ↦ N * p.degreeOf i.castSucc) := by
    rw [sliceRefl₁_def, slicePoly₁_iteratedDenom, hfun]
  have hr2 : sliceRefl₂ (iteratedDenom p c N) =
      ((sliceMatrixPoly p c ^ N) 1 0).reflectWith (fun i ↦ N * p.degreeOf i.castSucc) := by
    rw [sliceRefl₂_def, slicePoly₂_iteratedDenom, hfun]
  rw [iteratedNum_def, sliceMatrixPoly_pow_zero_zero_eq_reflectWith p hc N,
    sliceMatrixPoly_pow_zero_one_eq_reflectWith p hc N, ← hr1, ← hr2,
    reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ hdeg_last]
  simp only [map_mul, rename_C]
  ring

/-- Under full multidegree of `iteratedDenom p c N`, the slice matrix of `iteratedDenom p c N`
with phase `c ^ N` equals `(sliceMatrixPoly p c) ^ N`. -/
theorem sliceMatrixPoly_iteratedDenom_eq_pow {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ}
    (hdeg_i : ∀ i : Fin m,
      (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc) :
    sliceMatrixPoly (iteratedDenom p c N) (c ^ N) = sliceMatrixPoly p c ^ N := by
  have hfun : (fun i : Fin m ↦ (iteratedDenom p c N).degreeOf i.castSucc) =
      fun i ↦ N * p.degreeOf i.castSucc := funext hdeg_i
  refine Matrix.ext fun a b ↦ ?_
  fin_cases a <;> fin_cases b <;> simp only [Fin.zero_eta, Fin.mk_one]
  · rw [sliceMatrixPoly_zero_zero, sliceRefl₁_def, slicePoly₁_iteratedDenom, hfun,
      ← sliceMatrixPoly_pow_zero_zero_eq_reflectWith p hc N]
  · rw [sliceMatrixPoly_zero_one, sliceRefl₂_def, slicePoly₂_iteratedDenom, hfun,
      ← sliceMatrixPoly_pow_zero_one_eq_reflectWith p hc N]
  · rw [sliceMatrixPoly_one_zero, slicePoly₂_iteratedDenom]
  · rw [sliceMatrixPoly_one_one, slicePoly₁_iteratedDenom]

/-- Under full multidegree of `iteratedDenom p c N`, its slice determinant polynomial equals
`(sliceDetPoly p c) ^ N`. -/
theorem sliceDetPoly_iteratedDenom_eq_pow {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ}
    (hdeg_i : ∀ i : Fin m,
      (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc) :
    sliceDetPoly (iteratedDenom p c N) (c ^ N) = sliceDetPoly p c ^ N := by
  rw [sliceDetPoly_def, sliceDetPoly_def, sliceMatrixPoly_iteratedDenom_eq_pow hc hdeg_i,
    Matrix.det_pow]

/-- Under full multidegree of `iteratedDenom p c N`, its slice determinant at `ζ'` equals
`(sliceDet p c ζ') ^ N`. -/
theorem sliceDet_iteratedDenom_eq_pow {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    {c : ℂ} (hc : ‖c‖ = 1) {N : ℕ}
    (hdeg_i : ∀ i : Fin m,
      (iteratedDenom p c N).degreeOf i.castSucc = N * p.degreeOf i.castSucc)
    (ζ' : Fin m → ℂ) :
    sliceDet (iteratedDenom p c N) (c ^ N) ζ' = sliceDet p c ζ' ^ N := by
  rw [← eval_sliceDetPoly, sliceDetPoly_iteratedDenom_eq_pow hc hdeg_i, map_pow,
    eval_sliceDetPoly]

private lemma eval_iteratedNum_succ {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ)
    (z : Fin (m + 1) → ℂ) :
    eval z (iteratedNum p c (N + 1)) =
      c * (eval (Fin.init z) (sliceRefl₁ p) * eval z (iteratedNum p c N) +
        eval (Fin.init z) (sliceRefl₂ p) * eval z (iteratedDenom p c N)) := by
  have hcomp : z ∘ Fin.castSucc = Fin.init z := by ext i; rfl
  simp only [iteratedNum_def, iteratedDenom_def, pow_succ', Matrix.mul_apply, Fin.sum_univ_two,
    sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one, map_add, map_mul, eval_rename, hcomp,
    eval_C, eval_X]
  ring

private lemma eval_iteratedDenom_succ {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ) (c : ℂ) (N : ℕ)
    (z : Fin (m + 1) → ℂ) :
    eval z (iteratedDenom p c (N + 1)) =
      eval (Fin.init z) (slicePoly₂ p) * eval z (iteratedNum p c N) +
        eval (Fin.init z) (slicePoly₁ p) * eval z (iteratedDenom p c N) := by
  have hcomp : z ∘ Fin.castSucc = Fin.init z := by ext i; rfl
  simp only [iteratedNum_def, iteratedDenom_def, pow_succ', Matrix.mul_apply, Fin.sum_univ_two,
    sliceMatrixPoly_one_zero, sliceMatrixPoly_one_one, map_add, map_mul, eval_rename, hcomp,
    eval_X]
  ring

/-- Multiplicative step formula for `eval z (iteratedDenom p c (N + 1))` whenever
`eval z (iteratedDenom p c N) ≠ 0`. -/
theorem eval_iteratedDenom_succ_eq_mul {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) ≤ 1) (c : ℂ) (N : ℕ) {z : Fin (m + 1) → ℂ}
    (hv : eval z (iteratedDenom p c N) ≠ 0) :
    eval z (iteratedDenom p c (N + 1)) =
      eval z (iteratedDenom p c N) *
        eval (Fin.snoc (Fin.init z) (eval z (iteratedNum p c N) / eval z (iteratedDenom p c N)))
          p := by
  rw [eval_iteratedDenom_succ, eval_snoc_eq_of_degreeOf_last_le_one hp]
  field_simp [hv]
  ring

/-- Multiplicative step formula for `eval z (iteratedNum p c (N + 1))` whenever
`eval z (iteratedDenom p c N) ≠ 0`. -/
theorem eval_iteratedNum_succ_eq_mul {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : p.degreeOf (Fin.last m) = 1) (c : ℂ) (N : ℕ) {z : Fin (m + 1) → ℂ}
    (hv : eval z (iteratedDenom p c N) ≠ 0) :
    eval z (iteratedNum p c (N + 1)) =
      eval z (iteratedDenom p c N) *
        (c * eval (Fin.snoc (Fin.init z)
          (eval z (iteratedNum p c N) / eval z (iteratedDenom p c N))) p.reflection) := by
  rw [eval_iteratedNum_succ, eval_snoc_reflection_eq hp]
  field_simp [hv]
  ring

private lemma iteratedDenom_ne_zero_and_iteratedSliceFun_eq {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    eval z (iteratedDenom p c N) ≠ 0 ∧
      iteratedSliceFun (ratInner p c 0) N z =
        eval z (iteratedNum p c N) / eval z (iteratedDenom p c N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases ih with ⟨hv, hrat⟩
    let w : ℂ := iteratedSliceFun (ratInner p c 0) N z
    have hw_mem : Fin.snoc (Fin.init z) w ∈ unitPolydisc (m + 1) := by
      refine mem_unitPolydisc_iff.mpr fun i ↦ ?_
      cases i using Fin.lastCases with
      | last => simpa [w] using norm_iteratedSliceFun_lt_one_of_mem_unitPolydisc hp hc N hz
      | cast j => simpa [Fin.init_def] using mem_unitPolydisc_iff.mp hz j.castSucc
    have hp_ne : eval (Fin.snoc (Fin.init z) w) p ≠ 0 := hp.2.1 _ hw_mem
    have hden_eq : eval z (iteratedDenom p c (N + 1)) =
        eval z (iteratedDenom p c N) * eval (Fin.snoc (Fin.init z) w) p := by
      simpa [w, hrat] using eval_iteratedDenom_succ_eq_mul hp.2.2.2.1.le c N hv
    have hnum_eq : eval z (iteratedNum p c (N + 1)) =
        eval z (iteratedDenom p c N) * (c * eval (Fin.snoc (Fin.init z) w) p.reflection) := by
      simpa [w, hrat] using eval_iteratedNum_succ_eq_mul hp.2.2.2.1 c N hv
    refine ⟨by rw [hden_eq]; exact mul_ne_zero hv hp_ne, ?_⟩
    rw [iteratedSliceFun_succ, ratInner_apply]
    simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one]
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hv]

/-- The uncancelled iterated denominator `iteratedDenom p c N` is polydisc-stable for every
`N : ℕ`. -/
theorem isStableOnPolydisc_iteratedDenom {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    (iteratedDenom p c N).IsStableOnPolydisc := fun _ hz ↦
  (iteratedDenom_ne_zero_and_iteratedSliceFun_eq hp hc N hz).1

/-- On `unitPolydisc (m + 1)`, `iteratedSliceFun (ratInner p c 0) N` equals the quotient
`eval z (iteratedNum p c N) / eval z (iteratedDenom p c N)`. -/
theorem iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc {m : ℕ}
    {p : MvPolynomial (Fin (m + 1)) ℂ} (hp : IsFiniteSingularityPoly p)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) {z : Fin (m + 1) → ℂ} (hz : z ∈ unitPolydisc (m + 1)) :
    iteratedSliceFun (ratInner p c 0) N z =
      eval z (iteratedNum p c N) / eval z (iteratedDenom p c N) :=
  (iteratedDenom_ne_zero_and_iteratedSliceFun_eq hp hc N hz).2

private lemma norm_eval_iteratedNum_eq_polytorus {m : ℕ} (p : MvPolynomial (Fin (m + 1)) ℂ)
    {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) {ζ : Fin (m + 1) → ℂ} (hζ : ζ ∈ polytorus (Fin (m + 1))) :
    ‖eval ζ (iteratedNum p c N)‖ = ‖eval ζ (iteratedDenom p c N)‖ := by
  let ξ : Fin m → ℂ := Fin.init ζ
  let w : ℂ := ζ (Fin.last m)
  have hξ_torus : ξ ∈ polytorus (Fin m) :=
    mem_polytorus_iff.mpr fun i ↦ mem_polytorus_iff.mp hζ i.castSucc
  have hw_norm : ‖w‖ = 1 := mem_polytorus_iff.mp hζ (Fin.last m)
  have hw_conj : w * star w = 1 := star_mul_eq_one_of_norm_eq_one' hw_norm
  let ω : ℂ := ∏ i : Fin m, ξ i ^ (N * p.degreeOf i.castSucc)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]; rw [norm_prod]
    exact Finset.prod_eq_one fun i _ ↦ by rw [norm_pow, mem_polytorus_iff.mp hξ_torus i, one_pow]
  have hcomp : ζ ∘ Fin.castSucc = ξ := by ext i; rfl
  have h00 : eval ξ ((sliceMatrixPoly p c ^ N) 0 0) =
      c ^ N * (ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 1))) := by
    rw [sliceMatrixPoly_pow_zero_zero_eq_reflectWith p hc N, map_mul, eval_C,
      eval_reflectWith_polytorus (degreeOf_sliceMatrixPoly_pow_le p c N 1 1) hξ_torus]
  have h01 : eval ξ ((sliceMatrixPoly p c ^ N) 0 1) =
      c ^ N * (ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 0))) := by
    rw [sliceMatrixPoly_pow_zero_one_eq_reflectWith p hc N, map_mul, eval_C,
      eval_reflectWith_polytorus (degreeOf_sliceMatrixPoly_pow_le p c N 1 0) hξ_torus]
  have hrel : eval ζ (iteratedNum p c N) =
      c ^ N * ω * w * star (eval ζ (iteratedDenom p c N)) := by
    simp only [iteratedNum_def, iteratedDenom_def, map_add, map_mul, eval_rename, hcomp, eval_X,
      star_add, star_mul']
    rw [h00, h01]
    change c ^ N * (ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 0))) +
        w * (c ^ N * (ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 1)))) =
      c ^ N * ω * w * (star (eval ξ ((sliceMatrixPoly p c ^ N) 1 1)) +
        star w * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 0)))
    calc c ^ N * (ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 0))) +
          w * (c ^ N * (ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 1))))
        = (w * star w) * (c ^ N * ω * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 0))) +
            c ^ N * ω * w * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 1)) := by
          rw [hw_conj, one_mul]; ring
      _ = c ^ N * ω * w * (star (eval ξ ((sliceMatrixPoly p c ^ N) 1 1)) +
            star w * star (eval ξ ((sliceMatrixPoly p c ^ N) 1 0))) := by ring
  rw [hrel, norm_mul, norm_mul, norm_mul, norm_pow, hc, one_pow, hω_norm, hw_norm, one_mul,
    one_mul, one_mul, norm_star]

/-- Every iterate `iteratedSliceFun (ratInner p c 0) N` is a polydisc inner function. -/
theorem isPolydiscInner_iteratedSliceFun {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    IsPolydiscInner (iteratedSliceFun (ratInner p c 0) N) := by
  have hstab := isStableOnPolydisc_iteratedDenom hp hc N
  refine ⟨?_, fun z hz ↦ (norm_iteratedSliceFun_lt_one_of_mem_unitPolydisc hp hc N hz).le, ?_⟩
  · have hdiff : DifferentiableOn ℂ
        (fun z ↦ eval z (iteratedNum p c N) / eval z (iteratedDenom p c N))
        (unitPolydisc (m + 1)) := by
      have heq : (fun z ↦ eval z (iteratedNum p c N) / eval z (iteratedDenom p c N)) =
          fun z ↦ eval z (iteratedNum p c N) * (eval z (iteratedDenom p c N))⁻¹ := by
        ext z; rw [div_eq_mul_inv]
      rw [heq]
      intro z hz
      exact ((differentiable_eval (iteratedNum p c N) z).mul
        ((differentiable_eval (iteratedDenom p c N) z).inv (hstab z hz))).differentiableWithinAt
    exact hdiff.congr fun z hz ↦ iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc hp hc N hz
  · have hae : ∀ᵐ θ ∂(polydiscTorusMeasure (m + 1)),
        eval (polydiscRadialPoint (fun _ ↦ 1) θ) (iteratedDenom p c N) ≠ 0 :=
      ae_iff.mpr (by simpa using polydiscTorusMeasure_eval_eq_zero_eq_zero hstab.ne_zero)
    filter_upwards [hae] with θ hθ
    let ζ := polydiscRadialPoint (fun _ ↦ 1) θ
    have hζ_torus : ζ ∈ polytorus (Fin (m + 1)) := polydiscRadialPoint_one_mem_polytorus θ
    refine ⟨eval ζ (iteratedNum p c N) / eval ζ (iteratedDenom p c N), ?_, ?_⟩
    · rw [norm_div, norm_eval_iteratedNum_eq_polytorus p hc N hζ_torus,
        div_self (norm_ne_zero_iff.mpr hθ)]
    · have htend_div : Tendsto
          (fun r : ℝ ↦ eval (polydiscRadialPoint (fun _ ↦ r) θ) (iteratedNum p c N) /
            eval (polydiscRadialPoint (fun _ ↦ r) θ) (iteratedDenom p c N))
          (𝓝[<] 1) (𝓝 (eval ζ (iteratedNum p c N) / eval ζ (iteratedDenom p c N))) :=
        (((continuous_eval (iteratedNum p c N)).tendsto ζ).comp
          (tendsto_polydiscRadialPoint_one θ)).div
          (((continuous_eval (iteratedDenom p c N)).tendsto ζ).comp
            (tendsto_polydiscRadialPoint_one θ)) hθ
      refine htend_div.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      exact (iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc hp hc N
        (polydiscRadialPoint_mem_unitPolydisc (fun _ ↦ ⟨hr.1.le, hr.2⟩) θ)).symm

/-- Every iterate `iteratedSliceFun (ratInner p c 0) N` is a rational inner function on
`unitPolydisc (m + 1)`. -/
theorem isPolydiscRationalInner_iteratedSliceFun {m : ℕ} {p : MvPolynomial (Fin (m + 1)) ℂ}
    (hp : IsFiniteSingularityPoly p) {c : ℂ} (hc : ‖c‖ = 1) (N : ℕ) :
    IsPolydiscRationalInner (iteratedSliceFun (ratInner p c 0) N) := by
  have hstab := isStableOnPolydisc_iteratedDenom hp hc N
  refine ⟨isPolydiscInner_iteratedSliceFun hp hc N, ?_⟩
  let _ : GCDMonoid (MvPolynomial (Fin (m + 1)) ℂ) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin (m + 1)) ℂ)
  set g := gcd (iteratedDenom p c N) (iteratedNum p c N) with hg_def
  obtain ⟨P, hP_eq⟩ := gcd_dvd_left (iteratedDenom p c N) (iteratedNum p c N)
  obtain ⟨Q, hQ_eq⟩ := gcd_dvd_right (iteratedDenom p c N) (iteratedNum p c N)
  rw [← hg_def] at hP_eq hQ_eq
  have hg_ne : g ≠ 0 := fun h0 ↦ hstab.ne_zero (by rw [hP_eq, h0, zero_mul])
  have hP_ne : P ≠ 0 := fun h0 ↦ hstab.ne_zero (by rw [hP_eq, h0, mul_zero])
  have hrel : IsRelPrime P Q := by
    intro d hdP hdQ
    have hgd_left : g * d ∣ iteratedDenom p c N := by
      rw [hP_eq]; exact mul_dvd_mul_left g hdP
    have hgd_right : g * d ∣ iteratedNum p c N := by
      rw [hQ_eq]; exact mul_dvd_mul_left g hdQ
    have hgd_gcd : g * d ∣ g * 1 := by
      rw [mul_one]; exact dvd_gcd hgd_left hgd_right
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg_ne).mp hgd_gcd)
  refine ⟨P, Q, hP_ne, hrel, fun z hz ↦ ?_⟩
  have hden_ne : eval z (iteratedDenom p c N) ≠ 0 := hstab z hz
  have hg_eval_ne : eval z g ≠ 0 := fun h0 ↦ hden_ne (by rw [hP_eq, map_mul, h0, zero_mul])
  have hmul : eval z g * (eval z P * iteratedSliceFun (ratInner p c 0) N z) =
      eval z g * eval z Q := by
    rw [← mul_assoc, ← map_mul, ← hP_eq,
      iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc hp hc N hz,
      mul_div_cancel₀ _ hden_ne, ← map_mul, ← hQ_eq]
  exact mul_left_cancel₀ hg_eval_ne hmul

end MatrixPower

end Papers.arxiv_2207_08961
