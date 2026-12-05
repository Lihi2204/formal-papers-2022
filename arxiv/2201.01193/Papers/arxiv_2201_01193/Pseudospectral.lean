module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Linders, "On an eigenvalue property
   of Summation-By-Parts operators", arXiv:2201.01193v1, https://arxiv.org/abs/2201.01193v1.
   Original paper copyright (c) 2022 Viktor Linders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_01193.Defs

import Papers.arxiv_2201_01193.ImaginaryEigenvalues

/-!
# Pseudospectral Summation-By-Parts Operators and the Eigenvalue Property

Complete formalization of Section 4 (`\label{sec:Pseudospectral}`, lines 347–413) of V. Linders,
*On an eigenvalue property of Summation-By-Parts operators* (`arXiv:2201.01193`), establishing that
every pseudospectral Summation-By-Parts (SBP) operator on an arbitrary `(n + 1)`-point grid
satisfies both nullspace consistency and the SBP eigenvalue property, without requiring diagonal
norm matrices, closed-grid boundary nodes, or Gaussian quadrature exactness beyond order `n`.

1. **Polynomial differentiation exactness, sharp order bound `q ≤ n`, and pseudospectrality**:
   linearity of discrete differentiation on polynomials of degree at most `q`
   (`SBPOperator.mulVec_DPlus_eval_poly`, `SBPOperator.mulVec_DMinus_eval_poly`), the sharp nodal
   bound `q ≤ n` (`SBPOperator.order_le_n`, `IsSBPOperatorPair.order_le_n`), and the maximal-order
   predicate `SBPOperator.IsPseudospectral` (`q = n`).
2. **Vandermonde characterization, uniqueness of `D_+`, vanishing of `S`, and non-uniqueness of
   `H`**: invertibility of `Matrix.vandermonde op.x` and its transpose, the row-wise and matrix
   Vandermonde equations determining `op.DPlus` uniquely from the grid `op.x`
   (`SBPOperator.DPlus_eq_of_x_eq`), vanishing of upwind dissipation `op.S = 0` and coincidence
   `op.DMinus = op.DPlus` in the pseudospectral regime, and an explicit non-diagonal positive
   definite norm witness `coupledTrapezoidalSBPOperator` demonstrating that `op.H` is not uniquely
   determined by `op.x` and `op.DPlus`.
3. **Nullspace consistency on arbitrary grids**
   (`\label{lemma:pseudospectral_nullspace_consistency}`): expansion in the Vandermonde basis proves
   `ker(D_+) = span{1}` for every pseudospectral SBP operator
   (`SBPOperator.isNullspaceConsistent_pseudospectral`,
   `SBPOperator.IsPseudospectral.isNullspaceConsistent`).
4. **The eigenvalue property on arbitrary grids** (`\label{thm:pseudospectral}`):
   combining nullspace consistency with grid-monomial `H`-orthogonality and invertibility of both
   `(Matrix.vandermonde op.x)ᵀ` and `op.H` proves `op.HasEigenvalueProperty` (equivalently Hurwitz
   stability of `-op.tildeDPlus`) for every pseudospectral SBP operator, instantiated on general
   `(n + 1)`-point Gauss–Lobatto–Legendre operators `gllSBPOperator`, the non-diagonal operator
   `coupledTrapezoidalSBPOperator`, and unbundled `IsSBPOperatorPair`s of order `n`.

## Main declarations

- `Papers.arxiv_2201_01193` (polynomial bound & pseudospectral predicate):
  `SBPOperator.mulVec_DPlus_eval_poly`, `SBPOperator.mulVec_DMinus_eval_poly`,
  `SBPOperator.order_le_n`, `IsSBPOperatorPair.order_le_n`, `SBPOperator.IsPseudospectral`,
  `SBPOperator.isPseudospectral_def`, `SBPOperator.isPseudospectral_iff`,
  `SBPOperator.isPseudospectral_self`.
- `Papers.arxiv_2201_01193` (Vandermonde uniqueness & `H` non-uniqueness):
  `SBPOperator.det_vandermonde_x_ne_zero`, `SBPOperator.isUnit_vandermonde_x`,
  `SBPOperator.isUnit_transpose_vandermonde_x`,
  `SBPOperator.transpose_vandermonde_mulVec_DPlus_row`, `SBPOperator.DPlus_mul_vandermonde_x`,
  `SBPOperator.DPlus_eq_of_x_eq`, `SBPOperator.IsPseudospectral.DPlus_eq_of_x_eq`,
  `SBPOperator.S_eq_zero_pseudospectral`, `SBPOperator.IsPseudospectral.S_eq_zero`,
  `SBPOperator.DMinus_eq_DPlus_pseudospectral`, `SBPOperator.IsPseudospectral.DMinus_eq_DPlus`,
  `coupledTrapezoidalH`, `coupledTrapezoidalH_def`, `coupledTrapezoidalSBPOperator`,
  `coupledTrapezoidalSBPOperator_x_DPlus_and_H_ne`.
- `Papers.arxiv_2201_01193` (nullspace consistency, eigenvalue property & witnesses):
  `SBPOperator.isNullspaceConsistent_pseudospectral`,
  `SBPOperator.IsPseudospectral.isNullspaceConsistent`,
  `SBPOperator.hasEigenvalueProperty_pseudospectral`,
  `SBPOperator.IsPseudospectral.hasEigenvalueProperty`,
  `SBPOperator.isHurwitzStable_neg_tildeDPlus_pseudospectral`,
  `SBPOperator.isUnit_tildeDPlus_pseudospectral`,
  `isPseudospectral_gllSBPOperator`, `isNullspaceConsistent_gllSBPOperator`,
  `hasEigenvalueProperty_gllSBPOperator`, `hasEigenvalueProperty_coupledTrapezoidalSBPOperator`,
  `IsSBPOperatorPair.DMinus_eq_DPlus_pseudospectral`,
  `IsSBPOperatorPair.exists_sbpOperator_hasEigenvalueProperty`.

## Source correspondence

- `SBPeig.tex` (`\label{sec:Pseudospectral}`, Section 4,
  lines 347–413):
  - Order `q = n` characterization & sharp upper bound `q ≤ n` (line 349):
    `SBPOperator.order_le_n`, `IsSBPOperatorPair.order_le_n`, `SBPOperator.IsPseudospectral`,
    `SBPOperator.isPseudospectral_iff`, `SBPOperator.isPseudospectral_self`.
  - Vandermonde linear system & uniqueness of `D_+` given `\vec{x}` (lines 350–371):
    `SBPOperator.isUnit_vandermonde_x`, `SBPOperator.isUnit_transpose_vandermonde_x`,
    `SBPOperator.transpose_vandermonde_mulVec_DPlus_row`, `SBPOperator.DPlus_mul_vandermonde_x`,
    `SBPOperator.DPlus_eq_of_x_eq`, `SBPOperator.IsPseudospectral.DPlus_eq_of_x_eq`.
  - Remark 3 (lines 373–376, non-uniqueness of `H` from the Vandermonde system, together with
    `S = 0` and `D_- = D_+` when full SBP axioms hold):
    `SBPOperator.S_eq_zero_pseudospectral`, `SBPOperator.DMinus_eq_DPlus_pseudospectral`,
    `coupledTrapezoidalH`, `coupledTrapezoidalSBPOperator`,
    `coupledTrapezoidalSBPOperator_x_DPlus_and_H_ne`.
  - `\label{lemma:pseudospectral_nullspace_consistency}` (Lemma 5, lines 383–396):
    `SBPOperator.isNullspaceConsistent_pseudospectral`,
    `SBPOperator.IsPseudospectral.isNullspaceConsistent`.
  - `\label{thm:pseudospectral}` (Theorem 3, lines 401–412):
    `SBPOperator.hasEigenvalueProperty_pseudospectral`,
    `SBPOperator.IsPseudospectral.hasEigenvalueProperty`,
    `SBPOperator.isHurwitzStable_neg_tildeDPlus_pseudospectral`,
    `isNullspaceConsistent_gllSBPOperator`, `hasEigenvalueProperty_gllSBPOperator`,
    `IsSBPOperatorPair.exists_sbpOperator_hasEigenvalueProperty`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2201_01193

open NumericalAnalysis.SummationByParts

/-! ### 1. Polynomial Differentiation, Sharp Order Bound `q ≤ n`, and Pseudospectrality -/

namespace SBPOperator

section OrderBoundAndPredicate

variable {n q : ℕ} {a b : ℝ}

private theorem poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (t : ℝ) :
    (∑ k ∈ s, f k).eval t = ∑ k ∈ s, (f k).eval t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Polynomial.eval_add, ih, Finset.sum_insert hk]

private theorem mulVec_eval_poly_of_pow (D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (x : Fin (n + 1) → ℝ) (h1 : D *ᵥ 1 = 0)
    (hpow : ∀ k : ℕ, k + 1 ≤ q → D *ᵥ (x ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) • (x ^ k))
    {P : ℝ[X]} (hP : P.natDegree ≤ q) :
    D *ᵥ (fun i ↦ P.eval (x i)) = fun i ↦ P.derivative.eval (x i) := by
  have hmon : ∀ {k : ℕ}, k ≤ q →
      D *ᵥ (fun i ↦ ((Polynomial.X ^ k : ℝ[X]).eval (x i))) =
        fun i ↦ (Polynomial.X ^ k : ℝ[X]).derivative.eval (x i) := by
    intro k hk
    rcases k with _ | m
    · have hc : (fun i : Fin (n + 1) ↦ ((Polynomial.X ^ 0 : ℝ[X]).eval (x i))) = 1 := by
        ext i; simp
      rw [hc, h1]
      ext i; simp
    · have hm : (fun i : Fin (n + 1) ↦ ((Polynomial.X ^ (m + 1) : ℝ[X]).eval (x i))) =
          x ^ (m + 1) := by
        ext i; simp
      rw [hm, hpow m hk]
      ext i; simp
  have hsum_eval :
      (fun i ↦ P.eval (x i)) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k • fun i ↦ (Polynomial.X ^ k : ℝ[X]).eval (x i) := by
    ext i
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [poly_eval_finset_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Pi.smul_apply, smul_eq_mul]
  have hsum_deriv :
      (fun i ↦ P.derivative.eval (x i)) =
        ∑ k ∈ Finset.range (P.natDegree + 1),
          P.coeff k • fun i ↦ (Polynomial.X ^ k : ℝ[X]).derivative.eval (x i) := by
    ext i
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow P]
    rw [map_sum, poly_eval_finset_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Pi.smul_apply,
      smul_eq_mul]
  rw [hsum_eval, Matrix.mulVec_sum, hsum_deriv]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.mulVec_smul, hmon ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hP)]

/-- Exact nodal differentiation by $D_+$ on every polynomial $P \in \mathbb{R}[X]$ of degree at
most $q$. -/
theorem mulVec_DPlus_eval_poly (op : SBPOperator n q a b) {P : ℝ[X]} (hP : P.natDegree ≤ q) :
    op.DPlus *ᵥ (fun i ↦ P.eval (op.x i)) = fun i ↦ P.derivative.eval (op.x i) :=
  mulVec_eval_poly_of_pow op.DPlus op.x op.mulVec_DPlus_one op.mulVec_DPlus_pow hP

/-- Exact nodal differentiation by $D_-$ on every polynomial $P \in \mathbb{R}[X]$ of degree at
most $q$. -/
theorem mulVec_DMinus_eval_poly (op : SBPOperator n q a b) {P : ℝ[X]} (hP : P.natDegree ≤ q) :
    op.DMinus *ᵥ (fun i ↦ P.eval (op.x i)) = fun i ↦ P.derivative.eval (op.x i) :=
  mulVec_eval_poly_of_pow op.DMinus op.x op.mulVec_DMinus_one op.mulVec_DMinus_pow hP

/-- Sharp upper bound on the polynomial accuracy order of an SBP operator on $(n + 1)$ distinct
nodes: $q \le n$. -/
theorem order_le_n (op : SBPOperator n q a b) : q ≤ n := by
  by_contra! hgt
  have hnq : n + 1 ≤ q := hgt
  set P : ℝ[X] := ∏ i : Fin (n + 1), (Polynomial.X - Polynomial.C (op.x i))
  have hdeg : P.natDegree = n + 1 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (op.x i)]
    simp
  have heval_zero : (fun i : Fin (n + 1) ↦ P.eval (op.x i)) = 0 := by
    ext j
    rw [Pi.zero_apply, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hderiv_zero : P.derivative.eval (op.x 0) = 0 := by
    have hmul := congrFun (op.mulVec_DPlus_eval_poly (hdeg.le.trans hnq)) 0
    rw [heval_zero, Matrix.mulVec_zero, Pi.zero_apply] at hmul
    exact hmul.symm
  set Q₀ : ℝ[X] :=
    ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (Polynomial.X - Polynomial.C (op.x i))
  have hP_fac : P = (Polynomial.X - Polynomial.C (op.x 0)) * Q₀ := by
    dsimp only [P, Q₀]
    exact (Finset.mul_prod_erase Finset.univ
      (fun i : Fin (n + 1) ↦ Polynomial.X - Polynomial.C (op.x i)) (Finset.mem_univ 0)).symm
  have hderiv_eq : P.derivative.eval (op.x 0) =
      ∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (op.x 0 - op.x i) := by
    rw [hP_fac, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul]
    simp [Q₀, Polynomial.eval_prod]
  have hprod_ne : (∏ i ∈ Finset.univ.erase (0 : Fin (n + 1)), (op.x 0 - op.x i)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    exact sub_ne_zero.mpr fun hxi ↦ hi0 (op.injective_x hxi.symm)
  exact hprod_ne (hderiv_eq ▸ hderiv_zero)

/-- Predicate asserting that an SBP operator `op : SBPOperator n q a b` on $(n + 1)$ distinct nodes
is **pseudospectral**, i.e., achieves maximal polynomial accuracy order $q = n$. -/
def IsPseudospectral (_op : SBPOperator n q a b) : Prop :=
  q = n

theorem isPseudospectral_def (op : SBPOperator n q a b) :
    op.IsPseudospectral = (q = n) := rfl

@[simp, grind =]
theorem isPseudospectral_iff (op : SBPOperator n q a b) :
    op.IsPseudospectral ↔ q = n := Iff.rfl

/-- Every `SBPOperator n n a b` of order `q = n` is pseudospectral. -/
theorem isPseudospectral_self (op : SBPOperator n n a b) : op.IsPseudospectral := rfl

end OrderBoundAndPredicate

end SBPOperator

/-- Sharp polynomial accuracy bound $q \le n$ for any unbundled SBP operator pair on $(n + 1)$
nodes. -/
theorem IsSBPOperatorPair.order_le_n {n q : ℕ} {a b : ℝ}
    {DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsSBPOperatorPair q a b DPlus DMinus) : q ≤ n := by
  obtain ⟨op, _, _⟩ := isSBPOperatorPair_iff_exists_sbpOperator.mp h
  exact op.order_le_n

/-! ### 2. Vandermonde Characterization, Uniqueness of `D_+`, and Non-Uniqueness of `H` -/

namespace SBPOperator

section VandermondeAndUniqueness

variable {n q : ℕ} {a b : ℝ}

/-- Nonvanishing determinant of the nodal Vandermonde matrix `Matrix.vandermonde op.x`. -/
theorem det_vandermonde_x_ne_zero (op : SBPOperator n q a b) :
    (Matrix.vandermonde op.x).det ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr op.injective_x

/-- Invertibility of the nodal Vandermonde matrix `Matrix.vandermonde op.x`. -/
theorem isUnit_vandermonde_x (op : SBPOperator n q a b) :
    IsUnit (Matrix.vandermonde op.x) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ op.det_vandermonde_x_ne_zero)

/-- Invertibility of the transposed nodal Vandermonde matrix `(Matrix.vandermonde op.x)ᵀ`. -/
theorem isUnit_transpose_vandermonde_x (op : SBPOperator n q a b) :
    IsUnit (Matrix.vandermonde op.x)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact IsUnit.mk0 _ op.det_vandermonde_x_ne_zero

/-- Row-wise Vandermonde system satisfied by the $i$-th row of a pseudospectral differentiation
matrix $D_+$: $(V^\top \mathbf{d}_i)_0 = 0$ and $(V^\top \mathbf{d}_i)_{k+1} = (k + 1) x_i^k$ for
$0 \le k < n$. -/
theorem transpose_vandermonde_mulVec_DPlus_row (op : SBPOperator n n a b) (i : Fin (n + 1)) :
    (Matrix.vandermonde op.x)ᵀ *ᵥ op.DPlus i =
      Fin.cases 0 (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ) * op.x i ^ (k : ℕ)) := by
  ext j
  have hrow : ((Matrix.vandermonde op.x)ᵀ *ᵥ op.DPlus i) j =
      (op.DPlus *ᵥ (op.x ^ (j : ℕ))) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.pow_apply, mul_comm]
  rw [hrow]
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [op.mulVec_DPlus_one]
  · simp only [Fin.val_succ, Fin.cases_succ]
    have hpow := congrFun (op.mulVec_DPlus_pow (k : ℕ) (Nat.succ_le_of_lt k.isLt)) i
    simpa [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one] using hpow

/-- Matrix Vandermonde identity $D_+ V = [0, \mathbf{1}, 2\mathbf{x}, \dots, n\mathbf{x}^{n-1}]$
for any pseudospectral SBP operator `op : SBPOperator n n a b`. -/
theorem DPlus_mul_vandermonde_x (op : SBPOperator n n a b) :
    op.DPlus * Matrix.vandermonde op.x =
      Matrix.of (fun i j : Fin (n + 1) ↦
        Fin.cases 0 (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ) * op.x i ^ (k : ℕ)) j) := by
  ext i j
  have hentry : (op.DPlus * Matrix.vandermonde op.x) i j =
      ((Matrix.vandermonde op.x)ᵀ *ᵥ op.DPlus i) j := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm]
  rw [hentry, op.transpose_vandermonde_mulVec_DPlus_row i, Matrix.of_apply]

/-- Uniqueness of the pseudospectral differentiation matrix $D_+$ on a fixed grid $\mathbf{x}$: if
two pseudospectral SBP operators share the same nodal vector $\mathbf{x}$, then their forward
differentiation matrices coincide. -/
theorem DPlus_eq_of_x_eq {op₁ op₂ : SBPOperator n n a b} (hx : op₁.x = op₂.x) :
    op₁.DPlus = op₂.DPlus := by
  have hmul : op₁.DPlus * Matrix.vandermonde op₂.x = op₂.DPlus * Matrix.vandermonde op₂.x := by
    calc
      op₁.DPlus * Matrix.vandermonde op₂.x
        = op₁.DPlus * Matrix.vandermonde op₁.x := by rw [hx]
      _ = Matrix.of (fun i j : Fin (n + 1) ↦
            Fin.cases 0 (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ) * op₁.x i ^ (k : ℕ)) j) :=
          op₁.DPlus_mul_vandermonde_x
      _ = Matrix.of (fun i j : Fin (n + 1) ↦
            Fin.cases 0 (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ) * op₂.x i ^ (k : ℕ)) j) := by
          simp_rw [hx]
      _ = op₂.DPlus * Matrix.vandermonde op₂.x := op₂.DPlus_mul_vandermonde_x.symm
  have hdet : IsUnit (Matrix.vandermonde op₂.x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp op₂.isUnit_vandermonde_x
  calc
    op₁.DPlus = (op₁.DPlus * Matrix.vandermonde op₂.x) * (Matrix.vandermonde op₂.x)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (op₂.DPlus * Matrix.vandermonde op₂.x) * (Matrix.vandermonde op₂.x)⁻¹ := by rw [hmul]
    _ = op₂.DPlus := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- `IsPseudospectral` form of uniqueness of $D_+$ on a fixed grid $\mathbf{x}$. -/
theorem IsPseudospectral.DPlus_eq_of_x_eq {q₁ q₂ : ℕ}
    {op₁ : SBPOperator n q₁ a b} {op₂ : SBPOperator n q₂ a b}
    (hps₁ : op₁.IsPseudospectral) (hps₂ : op₂.IsPseudospectral) (hx : op₁.x = op₂.x) :
    op₁.DPlus = op₂.DPlus := by
  rw [isPseudospectral_iff] at hps₁ hps₂
  subst hps₁; subst hps₂
  exact SBPOperator.DPlus_eq_of_x_eq hx

/-- Every pseudospectral SBP operator has zero upwind dissipation matrix ($S = 0$), because $S$
annihilates all columns $\mathbf{x}^0, \dots, \mathbf{x}^n$ of the invertible Vandermonde matrix. -/
theorem S_eq_zero_pseudospectral (op : SBPOperator n n a b) : op.S = 0 := by
  have hSV : op.S * Matrix.vandermonde op.x = 0 := by
    ext i j
    have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    have hcol := congrFun (op.mulVec_S_pow hj) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.pow_apply]
      using hcol
  have hdet : IsUnit (Matrix.vandermonde op.x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp op.isUnit_vandermonde_x
  calc
    op.S = (op.S * Matrix.vandermonde op.x) * (Matrix.vandermonde op.x)⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = 0 := by rw [hSV, Matrix.zero_mul]

/-- `IsPseudospectral` form of dissipation vanishing $S = 0$. -/
theorem IsPseudospectral.S_eq_zero {op : SBPOperator n q a b} (hps : op.IsPseudospectral) :
    op.S = 0 := by
  rw [isPseudospectral_iff] at hps
  subst hps
  exact op.S_eq_zero_pseudospectral

/-- Every pseudospectral SBP operator is central ($D_- = D_+$). -/
theorem DMinus_eq_DPlus_pseudospectral (op : SBPOperator n n a b) : op.DMinus = op.DPlus := by
  rw [op.DMinus_eq, op.S_eq_zero_pseudospectral, Matrix.mul_zero, sub_zero]

/-- `IsPseudospectral` form of $D_- = D_+$. -/
theorem IsPseudospectral.DMinus_eq_DPlus {op : SBPOperator n q a b} (hps : op.IsPseudospectral) :
    op.DMinus = op.DPlus := by
  rw [isPseudospectral_iff] at hps
  subst hps
  exact op.DMinus_eq_DPlus_pseudospectral

end VandermondeAndUniqueness

end SBPOperator

section NonUniquenessOfH

/-- Non-diagonal $2 \times 2$ symmetric positive definite norm matrix
$H = \begin{pmatrix} 1 & -1/2 \\ -1/2 & 1 \end{pmatrix}$ compatible with `trapezoidalDiff` on the
two-node grid $(0, 1)^\top$. -/
noncomputable def coupledTrapezoidalH : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 : ℝ), -1 / 2], ![-1 / 2, 1]]

theorem coupledTrapezoidalH_def :
    coupledTrapezoidalH = Matrix.of ![![(1 : ℝ), -1 / 2], ![-1 / 2, 1]] := rfl

private theorem posDef_coupledTrapezoidalH : coupledTrapezoidalH.PosDef := by
  rw [coupledTrapezoidalH_def]
  set H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), -1 / 2], ![-1 / 2, 1]]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  · have hstar : star u = u := rfl
    have h0 : (H *ᵥ u) 0 = u 0 - 1 / 2 * u 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H]
      ring
    have h1 : (H *ᵥ u) 1 = -1 / 2 * u 0 + u 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, H]
    have hquad : star u ⬝ᵥ (H *ᵥ u) = (u 0 - u 1 / 2) ^ 2 + 3 / 4 * u 1 ^ 2 := by
      rw [hstar, dotProduct, Fin.sum_univ_two, h0, h1]
      ring
    rw [hquad]
    have hsq0 : 0 ≤ (u 0 - u 1 / 2) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ u 1 ^ 2 := sq_nonneg _
    by_contra! hle
    have hu1 : u 1 = 0 := sq_eq_zero_iff.mp (by linarith)
    have hu0 : u 0 - u 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith)
    apply hu
    ext i
    fin_cases i <;> simp <;> linarith

private theorem sbp_coupledTrapezoidal :
    coupledTrapezoidalH * trapezoidalDiff + trapezoidalDiffᵀ * coupledTrapezoidalH =
      -Matrix.vecMulVec (Pi.single 0 1) (Pi.single 0 1) +
        Matrix.vecMulVec (Pi.single 1 1) (Pi.single 1 1) := by
  rw [coupledTrapezoidalH_def, trapezoidalDiff_def]
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
    Matrix.neg_apply, Matrix.vecMulVec_apply, Pi.single_apply, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Two-node pseudospectral SBP operator on $[0, 1]$ sharing the exact same grid
$\mathbf{x} = (0, 1)^\top$, differentiation matrices $D_+ = D_- = \text{trapezoidalDiff}$,
dissipation $S = 0$, and boundary vectors $\mathbf{p}_0, \mathbf{p}_1$ as
`trapezoidalSBPOperator`, but equipped with the non-diagonal norm matrix `coupledTrapezoidalH`. -/
noncomputable def coupledTrapezoidalSBPOperator : SBPOperator 1 1 0 1 where
  DPlus := trapezoidalDiff
  DMinus := trapezoidalDiff
  H := coupledTrapezoidalH
  S := 0
  p₀ := Pi.single 0 1
  pₙ := Pi.single 1 1
  x := trapezoidalGrid
  lt_endpoints := by norm_num
  one_le_order := le_rfl
  mulVec_DPlus_one := trapezoidalSBPOperator.mulVec_DPlus_one
  mulVec_DPlus_pow := trapezoidalSBPOperator.mulVec_DPlus_pow
  mulVec_DMinus_one := trapezoidalSBPOperator.mulVec_DMinus_one
  mulVec_DMinus_pow := trapezoidalSBPOperator.mulVec_DMinus_pow
  dotProduct_p₀_pow := trapezoidalSBPOperator.dotProduct_p₀_pow
  dotProduct_pₙ_pow := trapezoidalSBPOperator.dotProduct_pₙ_pow
  posDef_H := by exact posDef_coupledTrapezoidalH
  posSemidef_S := Matrix.PosSemidef.zero
  sbp_DPlus := by rw [sbp_coupledTrapezoidal, add_zero]
  sbp_DMinus := by exact sbp_coupledTrapezoidal
  injective_x := trapezoidalSBPOperator.injective_x

@[simp] theorem coupledTrapezoidalSBPOperator_DPlus :
    coupledTrapezoidalSBPOperator.DPlus = trapezoidalDiff := rfl

@[simp] theorem coupledTrapezoidalSBPOperator_DMinus :
    coupledTrapezoidalSBPOperator.DMinus = trapezoidalDiff := rfl

@[simp] theorem coupledTrapezoidalSBPOperator_H :
    coupledTrapezoidalSBPOperator.H = coupledTrapezoidalH := rfl

@[simp] theorem coupledTrapezoidalSBPOperator_S :
    coupledTrapezoidalSBPOperator.S = 0 := rfl

@[simp] theorem coupledTrapezoidalSBPOperator_x :
    coupledTrapezoidalSBPOperator.x = trapezoidalGrid := rfl

/-- Concrete witness that the norm matrix $H$ of a pseudospectral SBP operator is not uniquely
determined by the grid $\mathbf{x}$ and differentiation matrix $D_+$:
`coupledTrapezoidalSBPOperator` and `trapezoidalSBPOperator` share $\mathbf{x}$ and $D_+$ yet have
distinct positive definite norm matrices $H$. -/
theorem coupledTrapezoidalSBPOperator_x_DPlus_and_H_ne :
    coupledTrapezoidalSBPOperator.x = trapezoidalSBPOperator.x ∧
      coupledTrapezoidalSBPOperator.DPlus = trapezoidalSBPOperator.DPlus ∧
      coupledTrapezoidalSBPOperator.H ≠ trapezoidalSBPOperator.H := by
  refine ⟨rfl, rfl, fun hH ↦ ?_⟩
  have h01 : coupledTrapezoidalH 0 1 = (Matrix.diagonal trapezoidalWeights) 0 1 :=
    congrFun (congrFun hH 0) 1
  rw [coupledTrapezoidalH_def] at h01
  norm_num at h01

end NonUniquenessOfH

/-! ### 3. Nullspace Consistency of Pseudospectral Operators -/

namespace SBPOperator

section NullspaceConsistency

variable {n q : ℕ} {a b : ℝ}

/-- Every pseudospectral SBP operator `op : SBPOperator n n a b` on an arbitrary grid of $(n + 1)$
distinct nodes is nullspace consistent ($\ker(D_+) = \mathrm{span}\{\mathbf{1}\}$). -/
theorem isNullspaceConsistent_pseudospectral (op : SBPOperator n n a b) :
    op.IsNullspaceConsistent := by
  rw [op.isNullspaceConsistent_iff_eq_smul_one_of_mulVec_eq_zero]
  intro v hv
  have hdet : IsUnit (Matrix.vandermonde op.x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp op.isUnit_vandermonde_x
  set c : Fin (n + 1) → ℝ := (Matrix.vandermonde op.x)⁻¹ *ᵥ v
  have hVc : Matrix.vandermonde op.x *ᵥ c = v := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hDVc : (op.DPlus * Matrix.vandermonde op.x) *ᵥ c = 0 := by
    rw [← Matrix.mulVec_mulVec, hVc, hv]
  set d : Fin (n + 1) → ℝ := Fin.snoc (fun k : Fin n ↦ ((k : ℕ) + 1 : ℝ) * c k.succ) 0
  have hVd : Matrix.vandermonde op.x *ᵥ d = 0 := by
    ext i
    have hi := congrFun hDVc i
    rw [op.DPlus_mul_vandermonde_x, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_succ] at hi
    simp only [Matrix.of_apply, Fin.cases_zero, zero_mul, Fin.cases_succ, zero_add] at hi
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    simp only [Matrix.vandermonde_apply, Fin.val_castSucc, d, Fin.snoc_castSucc, Fin.snoc_last,
      mul_zero, add_zero]
    rw [← hi]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hd0 : d = 0 := Matrix.eq_zero_of_mulVec_eq_zero op.det_vandermonde_x_ne_zero hVd
  have hc_succ : ∀ k : Fin n, c k.succ = 0 := fun k ↦ by
    have hk : ((k : ℕ) + 1 : ℝ) * c k.succ = 0 := by
      simpa [d] using congrFun hd0 k.castSucc
    have hk_ne : ((k : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hk).resolve_left hk_ne
  refine ⟨c 0, ?_⟩
  ext i
  rw [← hVc, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simp [Matrix.vandermonde_apply, hc_succ]

/-- `IsPseudospectral` form of nullspace consistency: every pseudospectral SBP operator is
nullspace consistent. -/
theorem IsPseudospectral.isNullspaceConsistent {op : SBPOperator n q a b}
    (hps : op.IsPseudospectral) : op.IsNullspaceConsistent := by
  rw [isPseudospectral_iff] at hps
  subst hps
  exact op.isNullspaceConsistent_pseudospectral

end NullspaceConsistency

/-! ### 4. The Eigenvalue Property for Pseudospectral Operators -/

section EigenvalueProperty

variable {n q : ℕ} {a b : ℝ}

/-- Every pseudospectral SBP operator `op : SBPOperator n n a b` on an arbitrary grid satisfies the
SBP eigenvalue property ($\mathrm{Re}(\lambda) > 0$ for every complex eigenvalue $\lambda$ of
$\tilde{D}_+$). -/
theorem hasEigenvalueProperty_pseudospectral (op : SBPOperator n n a b) :
    op.HasEigenvalueProperty := by
  by_contra hnot
  obtain ⟨lam, v, heig, hre⟩ := op.exists_imaginary_eigenpair_of_not_hasEigenvalueProperty hnot
  have hnc : op.IsNullspaceConsistent := op.isNullspaceConsistent_pseudospectral
  set u : Fin (n + 1) → ℂ := op.H.map (algebraMap ℝ ℂ) *ᵥ v
  have hVu : ((Matrix.vandermonde op.x)ᵀ.map (algebraMap ℝ ℂ)) *ᵥ u = 0 := by
    ext j
    have horth := op.innerH_pow_eq_zero_of_re_eq_zero hnc heig hre (Nat.le_of_lt_succ j.isLt)
    rw [op.innerH_def] at horth
    have hstar : star (fun i : Fin (n + 1) ↦ ((op.x i ^ (j : ℕ) : ℝ) : ℂ)) =
        fun i ↦ ((op.x i ^ (j : ℕ) : ℝ) : ℂ) :=
      funext fun i ↦ Complex.conj_ofReal _
    rw [hstar] at horth
    simpa [u, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
      using horth
  have hdet_V : ((Matrix.vandermonde op.x)ᵀ.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
    exact Complex.ofReal_ne_zero.mpr op.det_vandermonde_x_ne_zero
  have hu0 : u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet_V hVu
  have hdet_H : (op.H.map (algebraMap ℝ ℂ)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr op.isUnit_det_H.ne_zero
  exact heig.ne_zero (Matrix.eq_zero_of_mulVec_eq_zero hdet_H hu0)

/-- `IsPseudospectral` form of the pseudospectral eigenvalue property: every pseudospectral SBP
operator satisfies `HasEigenvalueProperty`. -/
theorem IsPseudospectral.hasEigenvalueProperty {op : SBPOperator n q a b}
    (hps : op.IsPseudospectral) : op.HasEigenvalueProperty := by
  rw [isPseudospectral_iff] at hps
  subst hps
  exact op.hasEigenvalueProperty_pseudospectral

/-- Hurwitz stability consequence: for every pseudospectral SBP operator, $-\tilde{D}_+$ is Hurwitz
stable. -/
theorem isHurwitzStable_neg_tildeDPlus_pseudospectral (op : SBPOperator n n a b) :
    Matrix.IsHurwitzStable (-op.tildeDPlus) :=
  op.hasEigenvalueProperty_iff_isHurwitzStable_neg.mp op.hasEigenvalueProperty_pseudospectral

/-- Invertibility consequence: for every pseudospectral SBP operator, $\tilde{D}_+$ is invertible.
-/
theorem isUnit_tildeDPlus_pseudospectral (op : SBPOperator n n a b) :
    IsUnit op.tildeDPlus :=
  op.hasEigenvalueProperty_pseudospectral.isUnit_tildeDPlus

end EigenvalueProperty

end SBPOperator

/-! ### 5. General-Degree Non-Vacuity & Unbundled Pair Corollaries -/

section NonVacuityAndCorollaries

/-- Every $(n + 1)$-point Gauss–Lobatto–Legendre SBP operator (`1 ≤ n`) is pseudospectral. -/
theorem isPseudospectral_gllSBPOperator {n : ℕ} (hn : 1 ≤ n) :
    (gllSBPOperator hn).IsPseudospectral :=
  (gllSBPOperator hn).isPseudospectral_self

/-- General-degree intended-domain witness: for every `1 ≤ n`, the $(n + 1)$-point
Gauss–Lobatto–Legendre SBP operator `gllSBPOperator hn` is nullspace consistent. -/
theorem isNullspaceConsistent_gllSBPOperator {n : ℕ} (hn : 1 ≤ n) :
    (gllSBPOperator hn).IsNullspaceConsistent :=
  (gllSBPOperator hn).isNullspaceConsistent_pseudospectral

/-- General-degree intended-domain witness: for every `1 ≤ n`, the $(n + 1)$-point
Gauss–Lobatto–Legendre SBP operator `gllSBPOperator hn` satisfies the SBP eigenvalue property. -/
theorem hasEigenvalueProperty_gllSBPOperator {n : ℕ} (hn : 1 ≤ n) :
    (gllSBPOperator hn).HasEigenvalueProperty :=
  (gllSBPOperator hn).hasEigenvalueProperty_pseudospectral

/-- Non-diagonal norm intended-domain witness: `coupledTrapezoidalSBPOperator` satisfies the SBP
eigenvalue property despite having a non-diagonal norm matrix $H$. -/
theorem hasEigenvalueProperty_coupledTrapezoidalSBPOperator :
    coupledTrapezoidalSBPOperator.HasEigenvalueProperty :=
  coupledTrapezoidalSBPOperator.hasEigenvalueProperty_pseudospectral

/-- Any unbundled SBP operator pair `(DPlus, DMinus)` of pseudospectral order `q = n` satisfies
`DMinus = DPlus`. -/
theorem IsSBPOperatorPair.DMinus_eq_DPlus_pseudospectral {n : ℕ} {a b : ℝ}
    {DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsSBPOperatorPair n a b DPlus DMinus) : DMinus = DPlus := by
  obtain ⟨op, rfl, rfl⟩ := isSBPOperatorPair_iff_exists_sbpOperator.mp h
  exact op.DMinus_eq_DPlus_pseudospectral

/-- Unbundled pseudospectral SBP pair corollary: if `(DPlus, DMinus)` satisfies
`IsSBPOperatorPair n a b DPlus DMinus` (order `q = n`), then `DMinus = DPlus`, there exists a
witnessing `op : SBPOperator n n a b` with `op.DPlus = DPlus` and `op.DMinus = DMinus`, and every
such witnessing `op : SBPOperator n n a b` satisfies `op.IsNullspaceConsistent` and
`op.HasEigenvalueProperty`. -/
theorem IsSBPOperatorPair.exists_sbpOperator_hasEigenvalueProperty {n : ℕ} {a b : ℝ}
    {DPlus DMinus : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : IsSBPOperatorPair n a b DPlus DMinus) :
    DMinus = DPlus ∧
      (∃ op : SBPOperator n n a b, op.DPlus = DPlus ∧ op.DMinus = DMinus ∧
        op.IsNullspaceConsistent ∧ op.HasEigenvalueProperty) ∧
      ∀ op : SBPOperator n n a b, op.DPlus = DPlus → op.DMinus = DMinus →
        op.IsNullspaceConsistent ∧ op.HasEigenvalueProperty := by
  obtain ⟨op₀, hopP, hopM⟩ := isSBPOperatorPair_iff_exists_sbpOperator.mp h
  refine ⟨hopM ▸ hopP ▸ op₀.DMinus_eq_DPlus_pseudospectral,
    ⟨op₀, hopP, hopM, op₀.isNullspaceConsistent_pseudospectral,
      op₀.hasEigenvalueProperty_pseudospectral⟩,
    fun op _ _ ↦ ⟨op.isNullspaceConsistent_pseudospectral,
      op.hasEigenvalueProperty_pseudospectral⟩⟩

end NonVacuityAndCorollaries

end Papers.arxiv_2201_01193
