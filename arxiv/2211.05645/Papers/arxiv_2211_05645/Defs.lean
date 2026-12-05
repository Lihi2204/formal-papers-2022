module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v1), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.Optimization.Conic.SymmFrobenius
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.KrullDimension

import Mathlib.Algebra.Order.Star.Real

/-!
# Foundations for SDP Exactness Regions in Quadratic Programming

This module develops the shared definitions and foundational API for the formalization of
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming"
(`arXiv:2211.05645v1`), including:

1. **Quadratic polynomials and symmetric matrix representations**: the symmetric matrix carrier
   `Matrix.SymmFrobenius (Fin n)` ($\mathrm{Sym}_n(\mathbb{R})$), the polynomial constructor
   `quadPoly`, the linear extractors `quadMatrix`, `quadLinear`, and `quadConst`, evaluation and
   degree bounds, round-trip reconstruction on $\mathbb{R}[x_1, \dots, x_n]_{\le 2}$, and
   identification of the degree-two homogeneous component.
2. **Linear changes of variables**: right-contravariant linear substitution `compLinear` and the
   genuine left action `actPolyLeft` of $\mathrm{GL}_n(\mathbb{R})$ on $\mathbb{R}[x_1,\dots,x_n]$,
   together with real/complex evaluation, degree preservation, and quadratic coefficient
   transformation formulas.
3. **Polynomial systems, ideals, varieties, and dimension**: real ideal `polyIdeal`, complexified
   ideal `complexPolyIdeal`, real and complex varieties `realVariety` and `complexVariety`, and
   affine Zariski Krull dimension `complexVarietyDim`.
4. **QCQP, Shor SDP relaxation, Lagrangian, spectrahedral shadows, and SDP exact region**:
   the quadratic objective `qcqpObj`, Shor rank-one lifting (`shorLiftVec`, `shorLiftMatrix`,
   `shorBlockMatrix`, `shorObjMatrix`, `shorConstraintMatrix`, `shorA0Matrix`), Shor feasible set
   `shorFeasible`, Lagrangian `lagrangian` and Hessian `lagrangianHessian`, spectrahedral shadows
   `spectrahedralShadow`, and the SDP exact region `sdpExactRegion`, together with unique global
   minimality, Shor relaxation lower bounds, disjointness of spectrahedral shadows, and the
   emptiness characterization `sdpExactRegion_eq_empty_iff`.

## Main declarations

- `Papers.«arxiv-2211.05645».quadPoly`, `Papers.«arxiv-2211.05645».quadMatrix`,
  `Papers.«arxiv-2211.05645».quadLinear`, `Papers.«arxiv-2211.05645».quadConst`,
  `Papers.«arxiv-2211.05645».quadPoly_eval`,
  `Papers.«arxiv-2211.05645».quadPoly_quadMatrix_quadLinear_quadConst`,
  `Papers.«arxiv-2211.05645».homogeneousComponent_two_eq_quadPoly`.
- `Papers.«arxiv-2211.05645».compLinear`, `Papers.«arxiv-2211.05645».actPolyLeft`,
  `Papers.«arxiv-2211.05645».eval_compLinear`, `Papers.«arxiv-2211.05645».eval_actPolyLeft`,
  `Papers.«arxiv-2211.05645».aeval_compLinear_complex`,
  `Papers.«arxiv-2211.05645».aeval_actPolyLeft_complex`,
  `Papers.«arxiv-2211.05645».totalDegree_compLinear_le`,
  `Papers.«arxiv-2211.05645».totalDegree_actPolyLeft_le`,
  `Papers.«arxiv-2211.05645».quadMatrix_compLinear`,
  `Papers.«arxiv-2211.05645».quadMatrix_actPolyLeft`,
  `Papers.«arxiv-2211.05645».quadLinear_compLinear`,
  `Papers.«arxiv-2211.05645».quadLinear_actPolyLeft`,
  `Papers.«arxiv-2211.05645».quadConst_compLinear`,
  `Papers.«arxiv-2211.05645».quadConst_actPolyLeft`.
- `Papers.«arxiv-2211.05645».polyIdeal`, `Papers.«arxiv-2211.05645».mem_polyIdeal_self`,
  `Papers.«arxiv-2211.05645».polyIdeal_le_iff`,
  `Papers.«arxiv-2211.05645».mem_polyIdeal_iff_exists_fin`,
  `Papers.«arxiv-2211.05645».complexPolyIdeal`, `Papers.«arxiv-2211.05645».realVariety`,
  `Papers.«arxiv-2211.05645».complexVariety`, `Papers.«arxiv-2211.05645».complexVarietyDim`.
- `Papers.«arxiv-2211.05645».qcqpObj`, `Papers.«arxiv-2211.05645».shorLiftVec`,
  `Papers.«arxiv-2211.05645».shorLiftMatrix`, `Papers.«arxiv-2211.05645».shorBlockMatrix`,
  `Papers.«arxiv-2211.05645».shorObjMatrix`, `Papers.«arxiv-2211.05645».shorConstraintMatrix`,
  `Papers.«arxiv-2211.05645».shorA0Matrix`, `Papers.«arxiv-2211.05645».shorFeasible`,
  `Papers.«arxiv-2211.05645».rank_shorLiftMatrix_eq_one`,
  `Papers.«arxiv-2211.05645».exists_shorLiftMatrix_of_rank_one_of_trace_shorA0`,
  `Papers.«arxiv-2211.05645».shorFeasible_rank_one_iff_mem_realVariety`,
  `Papers.«arxiv-2211.05645».shorA0_eq_zero_not_rankOne_lift`.
- `Papers.«arxiv-2211.05645».lagrangian`, `Papers.«arxiv-2211.05645».lagrangianHessian`,
  `Papers.«arxiv-2211.05645».lagrangianHessian_apply`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow`, `Papers.«arxiv-2211.05645».sdpExactRegion`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_eq_iUnion_spectrahedralShadow`,
  `Papers.«arxiv-2211.05645».mem_spectrahedralShadow_isUniqueGlobalMin`,
  `Papers.«arxiv-2211.05645».mem_spectrahedralShadow_shor_lower_bound`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_disjoint`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_eq_empty_iff`.

## Source correspondence

Compiled source: `arXiv:2211.05645v1` (`revision1-arxiv.tex`):
- `\label{eq:1}`, `\label{QP}` (Section 1): `quadPoly`, `quadMatrix`, `quadLinear`, `quadConst`,
  `qcqpObj`.
- `\label{QP-Relax}` (Section 1): `shorLiftVec`, `shorLiftMatrix`, `shorBlockMatrix`,
  `shorObjMatrix`, `shorConstraintMatrix`, `shorA0Matrix`, `shorFeasible`,
  `shorLiftMatrix_mem_shorFeasible`, `shorFeasible_rank_one_iff_mem_realVariety`,
  `shorA0_eq_zero_not_rankOne_lift`.
- `\label{def:sdpExact}` (Section 1): `lagrangian`, `lagrangianHessian`, `isSymm_lagrangianHessian`,
  `spectrahedralShadow`, `sdpExactRegion`, `sdpExactRegion_eq_iUnion_spectrahedralShadow`.
- Section 2 definitions: `polyIdeal`, `complexPolyIdeal`, `realVariety`, `complexVariety`,
  `complexVarietyDim`.
- `\label{prop:Rf_empty}` (Section 2): `sdpExactRegion_eq_empty_iff`.
- Section 3 linear action: `compLinear`, `actPolyLeft`.

## Formalization notes

- In `arXiv:2211.05645v1`, Section 1 (`\label{QP-Relax}`, line 269 of `revision1-arxiv.tex`), the
  displayed Shor relaxation writes $\langle \mathcal{A}_0, X \rangle = 0$ instead of
  $\langle \mathcal{A}_0, X \rangle = 1$ (as written in the equivalent lifted formulation just
  above on lines 230 and 260). Here `shorFeasible` enforces the intended normalization
  `((shorA0Matrix n).toMatrix * X.toMatrix).trace = 1`, and `shorA0_eq_zero_not_rankOne_lift`
  records that no rank-one lift `shorLiftMatrix x` satisfies `⟨A₀, X⟩ = 0`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### Private Finsupp degree helpers -/

private lemma single_add_single_eq_iff {n : ℕ} (i j k l : Fin n) :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 =
      Finsupp.single k 1 + Finsupp.single l 1 ↔
      (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hi := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true] at hi
    by_cases hki : k = i
    · subst hki
      exact Or.inl ⟨rfl, (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp (add_left_cancel h)⟩
    · by_cases hli : l = i
      · subst hli
        rw [add_comm (Finsupp.single k 1)] at h
        exact Or.inr ⟨rfl,
          (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp (add_left_cancel h)⟩
      · simp [hki, hli] at hi
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

private lemma single_add_single_ne_zero {n : ℕ} (i j : Fin n) :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 ≠ 0 := fun h ↦ by
  have hd := congrArg Finsupp.degree h
  simp only [map_add, Finsupp.degree_single, map_zero] at hd; omega

private lemma single_add_single_ne_single {n : ℕ} (i j k : Fin n) :
    Finsupp.single i (1 : ℕ) + Finsupp.single j 1 ≠ Finsupp.single k 1 := fun h ↦ by
  have hd := congrArg Finsupp.degree h
  simp only [map_add, Finsupp.degree_single] at hd; omega

private lemma single_one_ne_zero {n : ℕ} (i : Fin n) :
    Finsupp.single i (1 : ℕ) ≠ 0 := fun h ↦ by
  have hd := congrArg Finsupp.degree h
  simp only [Finsupp.degree_single, map_zero] at hd; omega

private lemma exists_single_add_single_of_degree_eq_two {n : ℕ} {d : Fin n →₀ ℕ}
    (hd : d.degree = 2) :
    ∃ i j : Fin n, d = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hd0 : d ≠ 0 := fun h ↦ by simp [h] at hd
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hi_pos : 1 ≤ d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hle : Finsupp.single i 1 ≤ d := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simpa using hi_pos
    · simp [Ne.symm hk]
  let d' : Fin n →₀ ℕ := d - Finsupp.single i 1
  have hadd : Finsupp.single i 1 + d' = d := add_tsub_cancel_of_le hle
  have hd' : d'.degree = 1 := by
    have hdeg := congrArg Finsupp.degree hadd
    rw [map_add, Finsupp.degree_single, hd] at hdeg; omega
  have hmem : d' ∈ Set.range (fun a : Fin n ↦ Finsupp.single a 1) := by
    rw [Finsupp.range_single_one]; exact hd'
  obtain ⟨j, hj⟩ := hmem
  exact ⟨i, j, by rw [← hadd, ← hj]⟩

private lemma coeff_add_apply {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) (d : Fin n →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by
  simpa only [MvPolynomial.lcoeff_apply] using map_add (MvPolynomial.lcoeff ℝ d) p q

private lemma coeff_C_mul_X_mul_X {n : ℕ} (r : ℝ) (i j : Fin n) (d : Fin n →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X i * MvPolynomial.X j).coeff d =
      if Finsupp.single i 1 + Finsupp.single j 1 = d then r else 0 := by
  have hmon :
      (MvPolynomial.C r * MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin n) ℝ) =
        MvPolynomial.monomial (Finsupp.single i 1 + Finsupp.single j 1) r := by
    rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      mul_one]
  rw [hmon, MvPolynomial.coeff_monomial]

private lemma coeff_C_mul_X {n : ℕ} (r : ℝ) (i : Fin n) (d : Fin n →₀ ℕ) :
    (MvPolynomial.C r * MvPolynomial.X i).coeff d =
      if Finsupp.single i 1 = d then r else 0 := by
  rw [MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial]

private lemma sum_sum_ite_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∑ k : Fin n, ∑ l : Fin n, if k = i ∧ l = j then A k l else 0) = A i j := by
  have h1 : ∀ k : Fin n,
      (∑ l : Fin n, if k = i ∧ l = j then A k l else 0) = if k = i then A i j else 0 := fun k ↦ by
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk]
  simp [h1]

/-! ### Quadratic polynomials and symmetric matrix representations -/

section QuadPoly

/-- The quadratic polynomial $x^\top A x + 2 a^\top x + \alpha$ in $\mathbb{R}[x_1,\dots,x_n]$. -/
noncomputable def quadPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j +
    ∑ i : Fin n, MvPolynomial.C (2 * a i) * MvPolynomial.X i + MvPolynomial.C α

/-- Definitional formula for `quadPoly`. -/
lemma quadPoly_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    quadPoly A a α =
      ∑ i : Fin n, ∑ j : Fin n, MvPolynomial.C (A i j) * MvPolynomial.X i * MvPolynomial.X j +
        ∑ i : Fin n, MvPolynomial.C (2 * a i) * MvPolynomial.X i + MvPolynomial.C α :=
  (rfl)

private noncomputable def quadMatrixFun {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ℝ) else 1 / 2) *
      f.coeff (Finsupp.single i 1 + Finsupp.single j 1)

private lemma isSymm_quadMatrixFun {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    (quadMatrixFun f).IsSymm := by
  ext i j
  simp only [quadMatrixFun, Matrix.transpose_apply, Matrix.of_apply, add_comm (Finsupp.single j 1)]
  by_cases hij : j = i
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Linear map extracting the symmetric matrix of the degree-two part of a polynomial in
$\mathbb{R}[x_1,\dots,x_n]$. Entry `(i, j)` equals the coefficient of $x_i^2$ when `i = j` and half
the coefficient of $x_i x_j$ when `i ≠ j`. -/
noncomputable def quadMatrix {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] Matrix.SymmFrobenius (Fin n) where
  toFun f := Matrix.SymmFrobenius.ofIsSymm (quadMatrixFun f) (isSymm_quadMatrixFun f)
  map_add' f g := Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, quadMatrixFun, Matrix.of_apply, map_add,
      Matrix.add_apply, coeff_add_apply, mul_add]
  map_smul' r f := Matrix.SymmFrobenius.toMatrix_injective <| by
    ext i j
    simp only [Matrix.SymmFrobenius.toMatrix_ofIsSymm, quadMatrixFun, Matrix.of_apply,
      RingHom.id_apply, map_smul, Matrix.smul_apply, smul_eq_mul, MvPolynomial.coeff_smul]
    ring

/-- Definitional formula for `(quadMatrix f).toMatrix`. -/
lemma quadMatrix_def {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    (quadMatrix f).toMatrix =
      Matrix.of fun i j ↦
        (if i = j then (1 : ℝ) else 1 / 2) *
          f.coeff (Finsupp.single i 1 + Finsupp.single j 1) := (rfl)

/-- Entrywise formula for `(quadMatrix f).toMatrix`. -/
@[simp] lemma quadMatrix_toMatrix_apply {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (i j : Fin n) :
    (quadMatrix f).toMatrix i j =
      (if i = j then (1 : ℝ) else 1 / 2) *
        f.coeff (Finsupp.single i 1 + Finsupp.single j 1) := (rfl)

/-- Linear map extracting the half-linear vector $a \in \mathbb{R}^n$ of a polynomial
$x^\top A x + 2 a^\top x + \alpha$. -/
noncomputable def quadLinear {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun f i := (1 / 2 : ℝ) * f.coeff (Finsupp.single i 1)
  map_add' f g := by
    ext i
    simp only [Pi.add_apply, coeff_add_apply, mul_add]
  map_smul' r f := by
    ext i
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_smul]
    ring

/-- Definitional formula for `quadLinear`. -/
lemma quadLinear_def {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    quadLinear f = fun i ↦ (1 / 2 : ℝ) * f.coeff (Finsupp.single i 1) := (rfl)

/-- Coordinatewise formula for `quadLinear`. -/
@[simp] lemma quadLinear_apply {n : ℕ} (f : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    quadLinear f i = (1 / 2 : ℝ) * f.coeff (Finsupp.single i 1) := (rfl)

/-- Linear map extracting the constant term $\alpha \in \mathbb{R}$ of a polynomial. -/
noncomputable def quadConst {n : ℕ} : MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun := MvPolynomial.constantCoeff
  map_add' f g := map_add MvPolynomial.constantCoeff f g
  map_smul' r f := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
      RingHom.id_apply, smul_eq_mul]

/-- Definitional formula for `quadConst`. -/
lemma quadConst_def {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    quadConst f = MvPolynomial.constantCoeff f := (rfl)

/-- `quadConst f` equals the degree-zero coefficient `f.coeff 0`. -/
lemma quadConst_eq_coeff_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    quadConst f = f.coeff 0 := MvPolynomial.constantCoeff_eq f

/-- Evaluating `quadPoly A a α` at `x : Fin n → ℝ` gives $x^\top A x + 2 a^\top x + \alpha$. -/
@[simp] theorem quadPoly_eval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ)
    (x : Fin n → ℝ) :
    MvPolynomial.eval x (quadPoly A a α) =
      dotProduct x (A.mulVec x) + 2 * dotProduct a x + α := by
  simp only [quadPoly, map_add, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The zero matrix, zero linear part, and zero constant yield the zero polynomial. -/
@[simp] theorem quadPoly_zero {n : ℕ} :
    quadPoly (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 = 0 := by
  simp [quadPoly]

/-- `quadPoly` is additive in `(A, a, α)`. -/
theorem quadPoly_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) (α β : ℝ) :
    quadPoly (A + B) (a + b) (α + β) = quadPoly A a α + quadPoly B b β := by
  simp only [quadPoly, Matrix.add_apply, Pi.add_apply, mul_add, map_add, add_mul,
    Finset.sum_add_distrib]
  abel

/-- `quadPoly` respects real scalar multiplication in `(A, a, α)`. -/
theorem quadPoly_smul {n : ℕ} (r : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    quadPoly (r • A) (r • a) (r * α) = r • quadPoly A a α := by
  simp only [quadPoly, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.smul_eq_C_mul,
    mul_add, Finset.mul_sum, map_mul]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- `quadPoly` distributes over finite sums. -/
theorem quadPoly_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (A : ι → Matrix (Fin n) (Fin n) ℝ) (a : ι → Fin n → ℝ) (α : ι → ℝ) :
    quadPoly (∑ k ∈ s, A k) (∑ k ∈ s, a k) (∑ k ∈ s, α k) =
      ∑ k ∈ s, quadPoly (A k) (a k) (α k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hks ih =>
    rw [Finset.sum_insert hks, Finset.sum_insert hks, Finset.sum_insert hks,
      Finset.sum_insert hks, quadPoly_add, ih]

/-- Every polynomial produced by `quadPoly` has total degree at most `2`. -/
theorem totalDegree_quadPoly_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    (quadPoly A a α).totalDegree ≤ 2 := by
  rw [quadPoly_def]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦
      MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have h1 : (MvPolynomial.C (A i j) * MvPolynomial.X i).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    have hX : (MvPolynomial.X j : MvPolynomial (Fin n) ℝ).totalDegree = 1 :=
      MvPolynomial.totalDegree_X j
    omega
  · refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
    omega

private lemma coeff_quadPoly_single_add_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (a : Fin n → ℝ) (α : ℝ) (i j : Fin n) :
    (quadPoly A a α).coeff (Finsupp.single i 1 + Finsupp.single j 1) =
      if i = j then A i i else A i j + A j i := by
  rw [quadPoly_def, coeff_add_apply, coeff_add_apply]
  have hC : (MvPolynomial.C α).coeff (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
    rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm (single_add_single_ne_zero i j))]
  have hL :
      (∑ k : Fin n, MvPolynomial.C (2 * a k) * MvPolynomial.X k).coeff
        (Finsupp.single i 1 + Finsupp.single j 1) = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeff_C_mul_X, ite_eq_right (Ne.symm (single_add_single_ne_single i j k))]
  rw [hC, hL, add_zero, add_zero, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_sum, coeff_C_mul_X_mul_X, single_add_single_eq_iff]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, or_self]
    exact sum_sum_ite_eq A i i
  · rw [ite_eq_right hij]
    have hsplit : ∀ k l : Fin n,
        (if (k = i ∧ l = j) ∨ (k = j ∧ l = i) then A k l else 0) =
          (if k = i ∧ l = j then A k l else 0) + (if k = j ∧ l = i then A k l else 0) := by
      intro k l
      by_cases h1 : k = i ∧ l = j
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij]
      · by_cases h2 : k = j ∧ l = i
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij, Ne.symm hij]
        · simp [h1, h2]
    simp_rw [hsplit, Finset.sum_add_distrib, sum_sum_ite_eq]

/-- Extracting the symmetric matrix from `quadPoly A.toMatrix a α` recovers `A`. -/
@[simp] theorem quadMatrix_quadPoly {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) (a : Fin n → ℝ)
    (α : ℝ) :
    quadMatrix (quadPoly A.toMatrix a α) = A := by
  ext i j
  rw [quadMatrix_toMatrix_apply, coeff_quadPoly_single_add_single]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, ite_eq_right hij, A.toMatrix_apply_comm j i]
    ring

/-- Extracting the linear part from `quadPoly A a α` recovers `a`. -/
@[simp] theorem quadLinear_quadPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ)
    (α : ℝ) :
    quadLinear (quadPoly A a α) = a := by
  ext i
  rw [quadLinear_apply, quadPoly_def, coeff_add_apply, coeff_add_apply]
  have hQ :
      (∑ k : Fin n, ∑ l : Fin n, MvPolynomial.C (A k l) * MvPolynomial.X k * MvPolynomial.X l).coeff
        (Finsupp.single i 1) = 0 := by
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [coeff_C_mul_X_mul_X, ite_eq_right (single_add_single_ne_single k l i)]
  have hC : (MvPolynomial.C α).coeff (Finsupp.single i 1) = 0 := by
    rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm (single_one_ne_zero i))]
  have hL :
      (∑ k : Fin n, MvPolynomial.C (2 * a k) * MvPolynomial.X k).coeff
        (Finsupp.single i 1) = 2 * a i := by
    rw [MvPolynomial.coeff_sum]
    simp_rw [coeff_C_mul_X, Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
    simp
  rw [hQ, hL, hC]
  ring

/-- Extracting the constant term from `quadPoly A a α` recovers `α`. -/
@[simp] theorem quadConst_quadPoly {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    quadConst (quadPoly A a α) = α := by
  simp [quadConst_def, quadPoly_def]

/-- A symmetric quadratic polynomial vanishes if and only if its matrix, linear vector, and constant
term all vanish. -/
theorem quadPoly_eq_zero_iff {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) (a : Fin n → ℝ) (α : ℝ) :
    quadPoly A.toMatrix a α = 0 ↔ A = 0 ∧ a = 0 ∧ α = 0 := by
  refine ⟨fun h ↦ ⟨by simpa [h] using (quadMatrix_quadPoly A a α).symm,
    by simpa [h] using (quadLinear_quadPoly A.toMatrix a α).symm,
    by simpa [h] using (quadConst_quadPoly A.toMatrix a α).symm⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩
  simp

/-- The homogeneous degree-two component of any polynomial `f` equals
`quadPoly (quadMatrix f).toMatrix 0 0`. -/
theorem homogeneousComponent_two_eq_quadPoly {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.homogeneousComponent 2 f = quadPoly (quadMatrix f).toMatrix 0 0 := by
  ext d
  rw [MvPolynomial.coeff_homogeneousComponent]
  by_cases hd : d.degree = 2
  · rw [ite_eq_left hd]
    obtain ⟨i, j, rfl⟩ := exists_single_add_single_of_degree_eq_two hd
    rw [coeff_quadPoly_single_add_single]
    by_cases hij : i = j
    · subst hij; simp
    · rw [ite_eq_right hij, quadMatrix_toMatrix_apply, quadMatrix_toMatrix_apply,
        ite_eq_right hij, ite_eq_right (Ne.symm hij), add_comm (Finsupp.single j 1)]
      ring
  · rw [ite_eq_right hd, quadPoly_def]
    simp only [Pi.zero_apply, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
      MvPolynomial.coeff_sum, coeff_C_mul_X_mul_X]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hd ?_
    rw [← h, map_add, Finsupp.degree_single, Finsupp.degree_single]

/-- Every polynomial of total degree at most `2` is reconstructed from its `quadMatrix`,
`quadLinear`, and `quadConst`. -/
theorem quadPoly_quadMatrix_quadLinear_quadConst {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ 2) :
    quadPoly (quadMatrix f).toMatrix (quadLinear f) (quadConst f) = f := by
  have h2 : MvPolynomial.homogeneousComponent 2 f = quadPoly (quadMatrix f).toMatrix 0 0 :=
    homogeneousComponent_two_eq_quadPoly f
  have h1 :
      MvPolynomial.homogeneousComponent 1 f =
        ∑ i : Fin n, MvPolynomial.C (2 * quadLinear f i) * MvPolynomial.X i := by
    ext d
    rw [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_sum]
    simp_rw [coeff_C_mul_X, quadLinear_apply]
    by_cases hd : d.degree = 1
    · rw [ite_eq_left hd]
      have hmem : d ∈ Set.range (fun a : Fin n ↦ Finsupp.single a 1) := by
        rw [Finsupp.range_single_one]; exact hd
      obtain ⟨i, rfl⟩ := hmem
      simp_rw [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    · rw [ite_eq_right hd]
      symm
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hd ?_
      rw [← h, Finsupp.degree_single]
  have h0 : MvPolynomial.homogeneousComponent 0 f = MvPolynomial.C (quadConst f) := by
    rw [MvPolynomial.homogeneousComponent_zero, quadConst_eq_coeff_zero]
  have hdecomp :
      f = MvPolynomial.homogeneousComponent 2 f + MvPolynomial.homogeneousComponent 1 f +
        MvPolynomial.homogeneousComponent 0 f := by
    have hr :
        ∑ k ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent k f =
          ∑ k ∈ Finset.range 3, MvPolynomial.homogeneousComponent k f := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
      simp only [Finset.mem_range] at hk hnot
      exact MvPolynomial.homogeneousComponent_eq_zero k f (by omega)
    calc f
      _ = ∑ k ∈ Finset.range (f.totalDegree + 1), MvPolynomial.homogeneousComponent k f :=
          (MvPolynomial.sum_homogeneousComponent f).symm
      _ = ∑ k ∈ Finset.range 3, MvPolynomial.homogeneousComponent k f := hr
      _ = MvPolynomial.homogeneousComponent 2 f + MvPolynomial.homogeneousComponent 1 f +
            MvPolynomial.homogeneousComponent 0 f := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
          abel
  conv_rhs => rw [hdecomp, h2, h1, h0]
  rw [quadPoly_def, quadPoly_def]
  simp only [Pi.zero_apply, mul_zero, map_zero, zero_mul, Finset.sum_const_zero, add_zero]

/-- Evaluating a polynomial of total degree at most `2` at `x : Fin n → ℝ` matches its symmetric
quadratic form representation. -/
theorem eval_eq_quadForm_of_totalDegree_le_two {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ 2) (x : Fin n → ℝ) :
    MvPolynomial.eval x f =
      dotProduct x ((quadMatrix f).toMatrix.mulVec x) + 2 * dotProduct (quadLinear f) x +
        quadConst f := by
  conv_lhs => rw [← quadPoly_quadMatrix_quadLinear_quadConst hf]
  exact quadPoly_eval _ _ _ x

end QuadPoly

/-! ### Linear changes of variables on polynomials -/

section LinearChangeOfVars

/-- The `ℝ`-algebra endomorphism `f ↦ f(M x)` substituting `x ↦ M x` into a polynomial in
$\mathbb{R}[x_1,\dots,x_n]$. -/
noncomputable def compLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  MvPolynomial.aeval fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j

/-- Definitional formula for `compLinear`. -/
lemma compLinear_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    compLinear M =
      MvPolynomial.aeval fun i ↦ ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j :=
  (rfl)

/-- Action of `compLinear M` on a coordinate indeterminate `X i`. -/
@[simp] lemma compLinear_X {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    compLinear M (MvPolynomial.X i) = ∑ j : Fin n, MvPolynomial.C (M i j) * MvPolynomial.X j :=
  MvPolynomial.aeval_X _ i

/-- Action of `compLinear M` on a constant polynomial `C r`. -/
lemma compLinear_C {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (r : ℝ) :
    compLinear M (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

/-- Left action of $\mathrm{GL}_n(\mathbb{R})$ on $\mathbb{R}[x_1,\dots,x_n]$ via
`(M • f)(x) = f(M⁻¹ x)`. -/
noncomputable def actPolyLeft {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ :=
  compLinear (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val

/-- Definitional formula for `actPolyLeft`. -/
lemma actPolyLeft_def {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) :
    actPolyLeft M = compLinear (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val := (rfl)

/-- Action of `actPolyLeft M` on a coordinate indeterminate `X i`. -/
@[simp] lemma actPolyLeft_X {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (i : Fin n) :
    actPolyLeft M (MvPolynomial.X i) =
      ∑ j : Fin n,
        MvPolynomial.C ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val i j) * MvPolynomial.X j :=
  compLinear_X _ i

/-- Action of `actPolyLeft M` on a constant polynomial `C r`. -/
lemma actPolyLeft_C {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (r : ℝ) :
    actPolyLeft M (MvPolynomial.C r) = MvPolynomial.C r :=
  compLinear_C _ r

/-- Real evaluation commutes with linear change of variables `compLinear M`. -/
@[simp] theorem eval_compLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (compLinear M f) = MvPolynomial.eval (M.mulVec x) f := by
  have h : (MvPolynomial.aeval x).comp (compLinear M) = MvPolynomial.aeval (M.mulVec x) := by
    apply MvPolynomial.algHom_ext; intro i; simp [Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun h f

/-- Real evaluation of `actPolyLeft M f` at `x` evaluates `f` at `M⁻¹ x`. -/
@[simp] theorem eval_actPolyLeft {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ) (x : Fin n → ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.eval x (actPolyLeft M f) =
      MvPolynomial.eval ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.mulVec x) f :=
  eval_compLinear _ x f

/-- Complex evaluation commutes with linear change of variables `compLinear M`. -/
@[simp] theorem aeval_compLinear_complex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ)
    (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval x (compLinear M f) =
      MvPolynomial.aeval ((M.map (algebraMap ℝ ℂ)).mulVec x) f := by
  have h :
      (MvPolynomial.aeval x).comp (compLinear M) =
        MvPolynomial.aeval ((M.map (algebraMap ℝ ℂ)).mulVec x) := by
    apply MvPolynomial.algHom_ext; intro i; simp [Matrix.mulVec, dotProduct]
  exact DFunLike.congr_fun h f

/-- Complex evaluation of `actPolyLeft M f` at `x` evaluates `f` at `M⁻¹ x`. -/
@[simp] theorem aeval_actPolyLeft_complex {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (x : Fin n → ℂ) (f : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval x (actPolyLeft M f) =
      MvPolynomial.aeval
        (((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val.map (algebraMap ℝ ℂ)).mulVec x) f :=
  aeval_compLinear_complex _ x f

/-- Linear substitution does not increase total degree. -/
theorem totalDegree_compLinear_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    (compLinear M f).totalDegree ≤ f.totalDegree := by
  have hX : ∀ i : Fin n, (compLinear M (MvPolynomial.X i)).totalDegree ≤ 1 := fun i ↦ by
    rw [compLinear_X]
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun d hd ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, compLinear_C]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ d.support, (compLinear M (MvPolynomial.X i ^ d i)).totalDegree
    _ = ∑ i ∈ d.support, (compLinear M (MvPolynomial.X i) ^ d i).totalDegree :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_pow]
    _ ≤ ∑ i ∈ d.support, d i * (compLinear M (MvPolynomial.X i)).totalDegree :=
        Finset.sum_le_sum fun i _ ↦ MvPolynomial.totalDegree_pow _ _
    _ ≤ ∑ i ∈ d.support, d i * 1 :=
        Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left (d i) (hX i)
    _ = ∑ i ∈ d.support, d i := by simp
    _ ≤ f.totalDegree := MvPolynomial.le_totalDegree hd

/-- Contravariant functoriality of `compLinear` under matrix multiplication. -/
theorem compLinear_mul {n : ℕ} (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ) (f : MvPolynomial (Fin n) ℝ) :
    compLinear (M₁ * M₂) f = compLinear M₂ (compLinear M₁ f) := by
  have h : compLinear (M₁ * M₂) = (compLinear M₂).comp (compLinear M₁) := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, compLinear_X, compLinear_C, map_sum, map_mul, Matrix.mul_apply,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact DFunLike.congr_fun h f

/-- Substituting the identity matrix leaves every polynomial unchanged. -/
@[simp] theorem compLinear_one {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    compLinear (1 : Matrix (Fin n) (Fin n) ℝ) f = f := by
  have h : compLinear (1 : Matrix (Fin n) (Fin n) ℝ) = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext; intro i; simp [Matrix.one_apply]
  exact DFunLike.congr_fun h f

/-- `actPolyLeft` is multiplicative (a genuine left group action). -/
theorem actPolyLeft_mul {n : ℕ} (M₁ M₂ : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    actPolyLeft (M₁ * M₂) f = actPolyLeft M₁ (actPolyLeft M₂ f) := by
  rw [actPolyLeft_def, actPolyLeft_def, actPolyLeft_def, mul_inv_rev, Units.val_mul,
    compLinear_mul]

/-- The identity matrix acts trivially under `actPolyLeft`. -/
@[simp] theorem actPolyLeft_one {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    actPolyLeft (1 : Matrix.GeneralLinearGroup (Fin n) ℝ) f = f := by
  rw [actPolyLeft_def, inv_one, Units.val_one, compLinear_one]

/-- `actPolyLeft M⁻¹` is a left inverse to `actPolyLeft M`. -/
@[simp] theorem actPolyLeft_inv {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    actPolyLeft M⁻¹ (actPolyLeft M f) = f := by
  rw [← actPolyLeft_mul, inv_mul_cancel, actPolyLeft_one]

/-- `actPolyLeft M⁻¹` is a right inverse to `actPolyLeft M`. -/
@[simp] theorem actPolyLeft_inv_right {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    actPolyLeft M (actPolyLeft M⁻¹ f) = f := by
  rw [← actPolyLeft_mul, mul_inv_cancel, actPolyLeft_one]

/-- Acting by `M ∈ GL_n(ℝ)` does not increase total degree. -/
theorem totalDegree_actPolyLeft_le {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    (actPolyLeft M f).totalDegree ≤ f.totalDegree :=
  totalDegree_compLinear_le _ f

/-- Acting by `M ∈ GL_n(ℝ)` preserves total degree. -/
@[simp] theorem totalDegree_actPolyLeft {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    (actPolyLeft M f).totalDegree = f.totalDegree :=
  le_antisymm (totalDegree_actPolyLeft_le M f)
    (by simpa using totalDegree_actPolyLeft_le M⁻¹ (actPolyLeft M f))

private lemma mvPoly_eq_of_eval_eq {n : ℕ} {p q : MvPolynomial (Fin n) ℝ}
    (h : ∀ x : Fin n → ℝ, MvPolynomial.eval x p = MvPolynomial.eval x q) : p = q := by
  have hmem : p - q ∈ MvPolynomial.vanishingIdeal ℝ {x : Fin n → ℝ | ∀ i, 0 < x i} :=
    fun x _ ↦ by rw [map_sub, sub_eq_zero]; exact h x
  rwa [MvPolynomial.vanishingIdeal_posOrthant_eq_bot, Ideal.mem_bot, sub_eq_zero] at hmem

/-- Applying `compLinear M` to `quadPoly A a α` transforms `(A, a, α)` to
`(Mᵀ * A * M, Mᵀ.mulVec a, α)`. -/
theorem compLinear_quadPoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    compLinear M (quadPoly A a α) = quadPoly (Mᵀ * A * M) (Mᵀ.mulVec a) α := by
  refine mvPoly_eq_of_eval_eq fun x ↦ ?_
  rw [eval_compLinear, quadPoly_eval, quadPoly_eval]
  have hQ :
      dotProduct (M.mulVec x) (A.mulVec (M.mulVec x)) =
        dotProduct x ((Mᵀ * A * M).mulVec x) := by
    conv_lhs => arg 1; rw [← Matrix.transpose_transpose M, Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hL : dotProduct a (M.mulVec x) = dotProduct (Mᵀ.mulVec a) x := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hQ, hL]

/-- Applying `actPolyLeft M` to `quadPoly A a α` transforms `(A, a, α)` by `(M⁻¹)ᵀ` and `M⁻¹`. -/
theorem actPolyLeft_quadPoly {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (a : Fin n → ℝ) (α : ℝ) :
    actPolyLeft M (quadPoly A a α) =
      quadPoly
        ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * A *
          (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val)
        ((M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ.mulVec a) α :=
  compLinear_quadPoly _ A a α

/-- Congruence transformation of `quadMatrix` under `compLinear M` for quadratic polynomials. -/
theorem quadMatrix_compLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ 2) :
    (quadMatrix (compLinear M f)).toMatrix = Mᵀ * (quadMatrix f).toMatrix * M := by
  have hsymm : (Mᵀ * (quadMatrix f).toMatrix * M).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (quadMatrix f).transpose_toMatrix, Matrix.mul_assoc]
  let B : Matrix.SymmFrobenius (Fin n) := Matrix.SymmFrobenius.ofIsSymm _ hsymm
  have heq : compLinear M f = quadPoly B.toMatrix (Mᵀ.mulVec (quadLinear f)) (quadConst f) := by
    conv_lhs => rw [← quadPoly_quadMatrix_quadLinear_quadConst hf]
    exact compLinear_quadPoly M (quadMatrix f).toMatrix (quadLinear f) (quadConst f)
  rw [heq, quadMatrix_quadPoly]
  rfl

/-- Congruence transformation of `quadMatrix` under `actPolyLeft M` for quadratic polynomials. -/
theorem quadMatrix_actPolyLeft {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ 2) :
    (quadMatrix (actPolyLeft M f)).toMatrix =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ * (quadMatrix f).toMatrix *
        (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).val :=
  quadMatrix_compLinear _ hf

/-- Transformation of `quadLinear` under `compLinear M` for quadratic polynomials. -/
theorem quadLinear_compLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ 2) :
    quadLinear (compLinear M f) = Mᵀ.mulVec (quadLinear f) := by
  conv_lhs => rw [← quadPoly_quadMatrix_quadLinear_quadConst hf]
  rw [compLinear_quadPoly, quadLinear_quadPoly]

/-- Transformation of `quadLinear` under `actPolyLeft M` for quadratic polynomials. -/
theorem quadLinear_actPolyLeft {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.totalDegree ≤ 2) :
    quadLinear (actPolyLeft M f) =
      (M⁻¹ : Matrix.GeneralLinearGroup (Fin n) ℝ).valᵀ.mulVec (quadLinear f) :=
  quadLinear_compLinear _ hf

/-- Linear substitution preserves the constant term of any polynomial. -/
@[simp] theorem quadConst_compLinear {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    quadConst (compLinear M f) = quadConst f := by
  rw [quadConst_def, quadConst_def, ← MvPolynomial.eval_zero, eval_compLinear, Matrix.mulVec_zero]

/-- `actPolyLeft M` preserves the constant term of any polynomial. -/
@[simp] theorem quadConst_actPolyLeft {n : ℕ} (M : Matrix.GeneralLinearGroup (Fin n) ℝ)
    (f : MvPolynomial (Fin n) ℝ) :
    quadConst (actPolyLeft M f) = quadConst f :=
  quadConst_compLinear _ f

end LinearChangeOfVars

/-! ### Polynomial systems, ideals, varieties, and dimension -/

section Varieties

/-- The real polynomial ideal $\mathcal{I}(F)$ generated by a system $F = (f_1,\dots,f_m)$. -/
noncomputable def polyIdeal {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Ideal (MvPolynomial (Fin n) ℝ) :=
  Ideal.span (Set.range F)

/-- Definitional formula for `polyIdeal`. -/
lemma polyIdeal_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    polyIdeal F = Ideal.span (Set.range F) := (rfl)

/-- Every generator `F i` belongs to `polyIdeal F`. -/
theorem mem_polyIdeal_self {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) (i : Fin m) :
    F i ∈ polyIdeal F :=
  Ideal.subset_span ⟨i, rfl⟩

/-- `polyIdeal F` is contained in an ideal `I` if and only if every generator `F i` lies in `I`. -/
theorem polyIdeal_le_iff {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {I : Ideal (MvPolynomial (Fin n) ℝ)} :
    polyIdeal F ≤ I ↔ ∀ i : Fin m, F i ∈ I := by
  rw [polyIdeal_def, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- Membership in `polyIdeal F` is equivalent to being an `MvPolynomial`-linear combination of
`F`. -/
theorem mem_polyIdeal_iff_exists_fin {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {p : MvPolynomial (Fin n) ℝ} :
    p ∈ polyIdeal F ↔ ∃ h : Fin m → MvPolynomial (Fin n) ℝ, p = ∑ i : Fin m, h i * F i := by
  rw [polyIdeal_def, Ideal.mem_span_range_iff_exists_fun]
  simp only [eq_comm]

/-- The complexified ideal generated by $F$ in $\mathbb{C}[x_1,\dots,x_n]$. -/
noncomputable def complexPolyIdeal {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Ideal (MvPolynomial (Fin n) ℂ) :=
  (polyIdeal F).map (MvPolynomial.map (algebraMap ℝ ℂ))

/-- Definitional formula for `complexPolyIdeal`. -/
lemma complexPolyIdeal_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexPolyIdeal F = (polyIdeal F).map (MvPolynomial.map (algebraMap ℝ ℂ)) := (rfl)

/-- The real affine variety $\mathcal{V}_{\mathbb{R}}(F) \subseteq \mathbb{R}^n$. -/
noncomputable def realVariety {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℝ) :=
  MvPolynomial.zeroLocus ℝ (polyIdeal F)

/-- Definitional formula for `realVariety`. -/
lemma realVariety_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    realVariety F = MvPolynomial.zeroLocus ℝ (polyIdeal F) := (rfl)

/-- The complex affine variety $\mathcal{V}_{\mathbb{C}}(F) \subseteq \mathbb{C}^n$. -/
noncomputable def complexVariety {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Fin n → ℂ) :=
  MvPolynomial.zeroLocus ℂ (polyIdeal F)

/-- Definitional formula for `complexVariety`. -/
lemma complexVariety_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexVariety F = MvPolynomial.zeroLocus ℂ (polyIdeal F) := (rfl)

/-- The affine Zariski Krull dimension $\dim(\mathcal{V}_{\mathbb{C}}(F))$. -/
noncomputable def complexVarietyDim {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    WithBot ℕ∞ :=
  @topologicalKrullDim (complexVariety F)
    (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n)))

/-- Definitional formula for `complexVarietyDim`. -/
lemma complexVarietyDim_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexVarietyDim F =
      @topologicalKrullDim (complexVariety F)
        (@instTopologicalSpaceSubtype _ _ (AlgebraicGeometry.affineZariskiTopology ℂ (Fin n))) :=
  (rfl)

/-- Membership in `realVariety F` is vanishing of every polynomial `F i` at `x`. -/
@[simp] theorem mem_realVariety_iff {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} :
    x ∈ realVariety F ↔ ∀ i : Fin m, MvPolynomial.eval x (F i) = 0 := by
  rw [realVariety_def, polyIdeal_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range]
  rfl

/-- Membership in `complexVariety F` is vanishing of every polynomial `F i` at `x : Fin n → ℂ`. -/
@[simp] theorem mem_complexVariety_iff {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℂ} :
    x ∈ complexVariety F ↔ ∀ i : Fin m, MvPolynomial.aeval x (F i) = 0 := by
  rw [complexVariety_def, polyIdeal_def, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range]

/-- Systems generating the same real ideal cut out the same real variety. -/
theorem realVariety_eq_of_polyIdeal_eq {n m k : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {G : Fin k → MvPolynomial (Fin n) ℝ} (h : polyIdeal F = polyIdeal G) :
    realVariety F = realVariety G := by
  rw [realVariety_def, realVariety_def, h]

/-- Systems generating the same real ideal cut out the same complex variety. -/
theorem complexVariety_eq_of_polyIdeal_eq {n m k : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {G : Fin k → MvPolynomial (Fin n) ℝ} (h : polyIdeal F = polyIdeal G) :
    complexVariety F = complexVariety G := by
  rw [complexVariety_def, complexVariety_def, h]

/-- `complexPolyIdeal F` is spanned by the base-changed polynomials `F i` over `ℂ`. -/
theorem complexPolyIdeal_eq_span_range {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexPolyIdeal F =
      Ideal.span (Set.range fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (F i)) := by
  rw [complexPolyIdeal_def, polyIdeal_def, Ideal.map_span, ← Set.range_comp]
  rfl

/-- `complexVariety F` coincides with the `ℂ`-zero locus of `complexPolyIdeal F`. -/
theorem complexVariety_eq_zeroLocus_complexPolyIdeal {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℝ) :
    complexVariety F = MvPolynomial.zeroLocus ℂ (complexPolyIdeal F) := by
  ext x
  rw [mem_complexVariety_iff, complexPolyIdeal_eq_span_range, MvPolynomial.zeroLocus_span]
  simp only [Set.mem_ofPred_eq, Set.forall_mem_range, MvPolynomial.aeval_map_algebraMap]

/-- If the real variety $\mathcal{V}_{\mathbb{R}}(F)$ is nonempty, then the complex variety
$\mathcal{V}_{\mathbb{C}}(F)$ is nonempty. -/
theorem realVariety_nonempty_imp_complexVariety_nonempty {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (h : (realVariety F).Nonempty) :
    (complexVariety F).Nonempty := by
  obtain ⟨x, hx⟩ := h
  refine ⟨fun i ↦ algebraMap ℝ ℂ (x i), mem_complexVariety_iff.mpr fun i ↦ ?_⟩
  have hmap :
      MvPolynomial.aeval (fun j ↦ algebraMap ℝ ℂ (x j)) (F i) =
        algebraMap ℝ ℂ (MvPolynomial.eval x (F i)) := by
    have hcomp :
        MvPolynomial.aeval (fun j ↦ algebraMap ℝ ℂ (x j)) =
          (Algebra.ofId ℝ ℂ).comp (MvPolynomial.aeval x) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp
    exact DFunLike.congr_fun hcomp (F i)
  rw [hmap, (mem_realVariety_iff.mp hx) i, map_zero]

end Varieties

/-! ### QCQP, Shor relaxation, Lagrangian, spectrahedral shadows, and SDP exact region -/

section ShorAndSDPExact

/-- The QCQP objective function $f_0(x) = x^\top C x + 2 c^\top x$. -/
noncomputable def qcqpObj {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  dotProduct x (C.toMatrix.mulVec x) + 2 * dotProduct c x

/-- Definitional formula for `qcqpObj`. -/
lemma qcqpObj_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (x : Fin n → ℝ) :
    qcqpObj C c x = dotProduct x (C.toMatrix.mulVec x) + 2 * dotProduct c x := (rfl)

/-- `qcqpObj C c x` equals evaluation of `quadPoly C.toMatrix c 0` at `x`. -/
theorem qcqpObj_eq_eval_quadPoly {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    qcqpObj C c x = MvPolynomial.eval x (quadPoly C.toMatrix c 0) := by
  rw [quadPoly_eval, add_zero, qcqpObj_def]

/-- The Shor homogenized vector $v(x) = (1, x_1, \dots, x_n) \in \mathbb{R}^{n+1}$. -/
noncomputable def shorLiftVec {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 x

/-- Definitional formula for `shorLiftVec`. -/
lemma shorLiftVec_def {n : ℕ} (x : Fin n → ℝ) : shorLiftVec x = Fin.cons 1 x := (rfl)

/-- Leading coordinate of `shorLiftVec x` is `1`. -/
@[simp] lemma shorLiftVec_zero {n : ℕ} (x : Fin n → ℝ) : shorLiftVec x 0 = 1 := (rfl)

/-- Trailing coordinates of `shorLiftVec x` recover `x`. -/
@[simp] lemma shorLiftVec_succ {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    shorLiftVec x i.succ = x i := (rfl)

/-- The rank-one lifted matrix $v(x) v(x)^\top \in \mathrm{Sym}_{n+1}(\mathbb{R})$. -/
noncomputable def shorLiftMatrix {n : ℕ} (x : Fin n → ℝ) : Matrix.SymmFrobenius (Fin (n + 1)) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.vecMulVec (shorLiftVec x) (shorLiftVec x))
    (by ext i j; simp [Matrix.vecMulVec_apply, mul_comm])

/-- Underlying matrix of `shorLiftMatrix x`. -/
lemma shorLiftMatrix_toMatrix {n : ℕ} (x : Fin n → ℝ) :
    (shorLiftMatrix x).toMatrix = Matrix.vecMulVec (shorLiftVec x) (shorLiftVec x) := (rfl)

/-- Entrywise formula for `(shorLiftMatrix x).toMatrix`. -/
@[simp] lemma shorLiftMatrix_toMatrix_apply {n : ℕ} (x : Fin n → ℝ) (i j : Fin (n + 1)) :
    (shorLiftMatrix x).toMatrix i j = shorLiftVec x i * shorLiftVec x j := (rfl)

/-- The symmetric block matrix $\begin{bmatrix} \alpha & a^\top \\ a & A \end{bmatrix}$ in
$\mathrm{Sym}_{n+1}(\mathbb{R})$. -/
noncomputable def shorBlockMatrix {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) (a : Fin n → ℝ)
    (α : ℝ) : Matrix.SymmFrobenius (Fin (n + 1)) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦
      Fin.cases (Fin.cases α a j) (fun i' ↦ Fin.cases (a i') (fun j' ↦ A.toMatrix i' j') j) i)
    (by
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;>
        simp [Matrix.transpose_apply, Matrix.of_apply, A.toMatrix_apply_comm])

/-- Top-left entry `(0, 0)` of `shorBlockMatrix A a α` is `α`. -/
@[simp] lemma shorBlockMatrix_toMatrix_zero_zero {n : ℕ} (A : Matrix.SymmFrobenius (Fin n))
    (a : Fin n → ℝ) (α : ℝ) :
    (shorBlockMatrix A a α).toMatrix 0 0 = α := (rfl)

/-- Top-right entries `(0, j.succ)` of `shorBlockMatrix A a α` equal `a j`. -/
@[simp] lemma shorBlockMatrix_toMatrix_zero_succ {n : ℕ} (A : Matrix.SymmFrobenius (Fin n))
    (a : Fin n → ℝ) (α : ℝ) (j : Fin n) :
    (shorBlockMatrix A a α).toMatrix 0 j.succ = a j := (rfl)

/-- Bottom-left entries `(i.succ, 0)` of `shorBlockMatrix A a α` equal `a i`. -/
@[simp] lemma shorBlockMatrix_toMatrix_succ_zero {n : ℕ} (A : Matrix.SymmFrobenius (Fin n))
    (a : Fin n → ℝ) (α : ℝ) (i : Fin n) :
    (shorBlockMatrix A a α).toMatrix i.succ 0 = a i := (rfl)

/-- Bottom-right block entries `(i.succ, j.succ)` of `shorBlockMatrix A a α` equal
`A.toMatrix i j`. -/
@[simp] lemma shorBlockMatrix_toMatrix_succ_succ {n : ℕ} (A : Matrix.SymmFrobenius (Fin n))
    (a : Fin n → ℝ) (α : ℝ) (i j : Fin n) :
    (shorBlockMatrix A a α).toMatrix i.succ j.succ = A.toMatrix i j := (rfl)

/-- The Shor objective matrix $\mathcal{C} = \begin{bmatrix} 0 & c^\top \\ c & C \end{bmatrix}$. -/
noncomputable def shorObjMatrix {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    Matrix.SymmFrobenius (Fin (n + 1)) := shorBlockMatrix C c 0

/-- Definitional formula for `shorObjMatrix`. -/
lemma shorObjMatrix_def {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) :
    shorObjMatrix C c = shorBlockMatrix C c 0 := (rfl)

/-- The Shor constraint matrix
$\mathcal{A}_f = \begin{bmatrix} \alpha & a^\top \\ a & A \end{bmatrix}$ associated to a polynomial
`f`. -/
noncomputable def shorConstraintMatrix {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    Matrix.SymmFrobenius (Fin (n + 1)) :=
  shorBlockMatrix (quadMatrix f) (quadLinear f) (quadConst f)

/-- Definitional formula for `shorConstraintMatrix`. -/
lemma shorConstraintMatrix_def {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    shorConstraintMatrix f = shorBlockMatrix (quadMatrix f) (quadLinear f) (quadConst f) := (rfl)

/-- The Shor normalization matrix
$\mathcal{A}_0 = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix} \in \mathrm{Sym}_{n+1}(\mathbb{R})$.
-/
noncomputable def shorA0Matrix (n : ℕ) : Matrix.SymmFrobenius (Fin (n + 1)) :=
  shorBlockMatrix (0 : Matrix.SymmFrobenius (Fin n)) 0 1

/-- Definitional formula for `shorA0Matrix`. -/
lemma shorA0Matrix_def (n : ℕ) :
    shorA0Matrix n = shorBlockMatrix (0 : Matrix.SymmFrobenius (Fin n)) 0 1 := (rfl)

/-- Quadratic form as a trace pairing with the rank-one outer product:
$v^\top A v = \mathrm{tr}(A (v v^\top))$. -/
theorem quadForm_eq_trace_vecMulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    dotProduct v (A.mulVec v) = (A * Matrix.vecMulVec v v).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Trace pairing of a Shor block matrix with the rank-one lift `shorLiftMatrix x` equals the
quadratic form $x^\top A x + 2 a^\top x + \alpha$. -/
theorem shorBlockMatrix_trace_lift {n : ℕ} (A : Matrix.SymmFrobenius (Fin n)) (a : Fin n → ℝ)
    (α : ℝ) (x : Fin n → ℝ) :
    ((shorBlockMatrix A a α).toMatrix * (shorLiftMatrix x).toMatrix).trace =
      dotProduct x (A.toMatrix.mulVec x) + 2 * dotProduct a x + α := by
  rw [shorLiftMatrix_toMatrix, ← quadForm_eq_trace_vecMulVec]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, shorLiftVec_zero, shorLiftVec_succ,
    shorBlockMatrix_toMatrix_zero_zero, shorBlockMatrix_toMatrix_zero_succ,
    shorBlockMatrix_toMatrix_succ_zero, shorBlockMatrix_toMatrix_succ_succ, one_mul, mul_one,
    mul_add, Finset.sum_add_distrib]
  have hax : ∑ i : Fin n, x i * a i = ∑ i : Fin n, a i * x i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hax]; ring

/-- Trace pairing of `shorObjMatrix C c` with `shorLiftMatrix x` equals `qcqpObj C c x`. -/
@[simp] theorem shorObjMatrix_trace_lift {n : ℕ} (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (x : Fin n → ℝ) :
    ((shorObjMatrix C c).toMatrix * (shorLiftMatrix x).toMatrix).trace = qcqpObj C c x := by
  rw [shorObjMatrix_def, shorBlockMatrix_trace_lift, add_zero, qcqpObj_def]

/-- Trace pairing of `shorConstraintMatrix f` with `shorLiftMatrix x` equals `eval x f` whenever
`f.totalDegree ≤ 2`. -/
theorem shorConstraintMatrix_trace_lift {n : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.totalDegree ≤ 2) (x : Fin n → ℝ) :
    ((shorConstraintMatrix f).toMatrix * (shorLiftMatrix x).toMatrix).trace =
      MvPolynomial.eval x f := by
  rw [shorConstraintMatrix_def, shorBlockMatrix_trace_lift,
    eval_eq_quadForm_of_totalDegree_le_two hf]

/-- Trace pairing of `shorA0Matrix n` with `shorLiftMatrix x` equals `1`. -/
@[simp] theorem shorA0Matrix_trace_lift {n : ℕ} (x : Fin n → ℝ) :
    ((shorA0Matrix n).toMatrix * (shorLiftMatrix x).toMatrix).trace = 1 := by
  rw [shorA0Matrix_def, shorBlockMatrix_trace_lift]; simp

/-- Every rank-one Shor lift `shorLiftMatrix x` is positive semidefinite. -/
theorem shorLiftMatrix_posSemidef {n : ℕ} (x : Fin n → ℝ) :
    (shorLiftMatrix x).toMatrix.PosSemidef := by
  simpa only [shorLiftMatrix_toMatrix, star_trivial] using
    Matrix.posSemidef_vecMulVec_self_star (shorLiftVec x)

/-- The feasible region of the Shor semidefinite relaxation: symmetric positive semidefinite
$(n+1) \times (n+1)$ matrices satisfying $\langle \mathcal{A}_i, X \rangle = 0$ for all $i$ and
$\langle \mathcal{A}_0, X \rangle = 1$. -/
noncomputable def shorFeasible {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Matrix.SymmFrobenius (Fin (n + 1))) :=
  {X | X.toMatrix.PosSemidef ∧
    (∀ i : Fin m, ((shorConstraintMatrix (F i)).toMatrix * X.toMatrix).trace = 0) ∧
    ((shorA0Matrix n).toMatrix * X.toMatrix).trace = 1}

/-- Membership characterization for `shorFeasible`. -/
lemma mem_shorFeasible_iff {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {X : Matrix.SymmFrobenius (Fin (n + 1))} :
    X ∈ shorFeasible F ↔
      X.toMatrix.PosSemidef ∧
        (∀ i : Fin m, ((shorConstraintMatrix (F i)).toMatrix * X.toMatrix).trace = 0) ∧
        ((shorA0Matrix n).toMatrix * X.toMatrix).trace = 1 := Iff.rfl

/-- Every feasible point `x ∈ realVariety F` of a quadratic system lifts to a Shor-feasible
rank-one matrix `shorLiftMatrix x ∈ shorFeasible F`. -/
theorem shorLiftMatrix_mem_shorFeasible {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i, (F i).totalDegree ≤ 2) {x : Fin n → ℝ} (hx : x ∈ realVariety F) :
    shorLiftMatrix x ∈ shorFeasible F := by
  refine ⟨shorLiftMatrix_posSemidef x, fun i ↦ ?_, shorA0Matrix_trace_lift x⟩
  rw [shorConstraintMatrix_trace_lift (hF i), (mem_realVariety_iff.mp hx) i]

/-- No rank-one lifted matrix `shorLiftMatrix x` satisfies the zero-normalization equation
$\langle \mathcal{A}_0, X \rangle = 0$, since
$\langle \mathcal{A}_0, \mathrm{shorLiftMatrix}(x) \rangle = 1$. -/
theorem shorA0_eq_zero_not_rankOne_lift {n : ℕ} {X : Matrix.SymmFrobenius (Fin (n + 1))}
    (hX : ((shorA0Matrix n).toMatrix * X.toMatrix).trace = 0) (x : Fin n → ℝ) :
    X ≠ shorLiftMatrix x := fun h ↦ by
  rw [h, shorA0Matrix_trace_lift] at hX; exact one_ne_zero hX

/-- The Lagrangian
$\mathcal{L}(\lambda, x) = x^\top C x + 2 c^\top x - \sum_{i=1}^m \lambda_i f_i(x)$ of the QCQP with
constraints `F`. -/
noncomputable def lagrangian {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  qcqpObj C c x - ∑ i : Fin m, lam i * MvPolynomial.eval x (F i)

/-- Definitional formula for `lagrangian`. -/
lemma lagrangian_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (lam : Fin m → ℝ) (x : Fin n → ℝ) :
    lagrangian F C c lam x = qcqpObj C c x - ∑ i : Fin m, lam i * MvPolynomial.eval x (F i) :=
  (rfl)

/-- On the feasible variety `realVariety F`, the Lagrangian agrees with `qcqpObj C c`. -/
theorem lagrangian_eq_qcqpObj_of_mem {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ) (lam : Fin m → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ realVariety F) :
    lagrangian F C c lam x = qcqpObj C c x := by
  rw [lagrangian_def]
  have hsum : ∑ i : Fin m, lam i * MvPolynomial.eval x (F i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [(mem_realVariety_iff.mp hx) i, mul_zero]
  rw [hsum, sub_zero]

/-- The Hessian $H(\lambda) = C - \sum_{i=1}^m \lambda_i A_i \in \mathbb{R}^{n \times n}$ of the
Lagrangian of the QCQP. -/
noncomputable def lagrangianHessian {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  C.toMatrix - ∑ i : Fin m, lam i • (quadMatrix (F i)).toMatrix

/-- Definitional formula for `lagrangianHessian`. -/
lemma lagrangianHessian_def {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) :
    lagrangianHessian F C lam = C.toMatrix - ∑ i : Fin m, lam i • (quadMatrix (F i)).toMatrix :=
  (rfl)

/-- Entrywise formula for `lagrangianHessian`. -/
@[simp] lemma lagrangianHessian_apply {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) (i j : Fin n) :
    lagrangianHessian F C lam i j =
      C.toMatrix i j - ∑ k : Fin m, lam k * (quadMatrix (F k)).toMatrix i j := by
  simp [lagrangianHessian_def, Matrix.sum_apply]

/-- The Lagrangian Hessian `lagrangianHessian F C lam` is symmetric. -/
theorem isSymm_lagrangianHessian {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (C : Matrix.SymmFrobenius (Fin n)) (lam : Fin m → ℝ) :
    (lagrangianHessian F C lam).IsSymm := by
  have heq :
      lagrangianHessian F C lam = (C - ∑ i : Fin m, lam i • quadMatrix (F i)).toMatrix := by
    simp [lagrangianHessian_def]
  rw [heq]; exact Matrix.SymmFrobenius.isSymm_toMatrix _

/-- The spectrahedral shadow $S_x \subseteq \mathrm{Sym}_n(\mathbb{R}) \times \mathbb{R}^n$
associated to a feasible point `x`: the set of objective pairs `(C, c)` admitting a multiplier
`lam : Fin m → ℝ` with $x \in \mathcal{V}_{\mathbb{R}}(F)$, $H(\lambda) \succ 0$, and
$c - \sum_{i=1}^m \lambda_i a_i + H(\lambda) x = 0$. -/
noncomputable def spectrahedralShadow {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ)
    (x : Fin n → ℝ) :
    Set (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :=
  {p | x ∈ realVariety F ∧ ∃ lam : Fin m → ℝ,
    (lagrangianHessian F p.1 lam).PosDef ∧
    p.2 - ∑ i : Fin m, lam i • quadLinear (F i) +
      (lagrangianHessian F p.1 lam).mulVec x = 0}

/-- Membership characterization for `spectrahedralShadow`. -/
lemma mem_spectrahedralShadow_iff {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {x : Fin n → ℝ} {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ} :
    (C, c) ∈ spectrahedralShadow F x ↔
      x ∈ realVariety F ∧ ∃ lam : Fin m → ℝ,
        (lagrangianHessian F C lam).PosDef ∧
        c - ∑ i : Fin m, lam i • quadLinear (F i) +
          (lagrangianHessian F C lam).mulVec x = 0 :=
  Iff.rfl

/-- The SDP exact region $\mathcal{R}_F \subseteq \mathrm{Sym}_n(\mathbb{R}) \times \mathbb{R}^n$:
the set of objective pairs `(C, c)` for which there exist $x \in \mathcal{V}_{\mathbb{R}}(F)$ and
$\lambda \in \mathbb{R}^m$ with $H(\lambda) \succ 0$ and
$c - \sum_{i=1}^m \lambda_i a_i + H(\lambda) x = 0$. -/
noncomputable def sdpExactRegion {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    Set (Matrix.SymmFrobenius (Fin n) × (Fin n → ℝ)) :=
  {p | ∃ x ∈ realVariety F, ∃ lam : Fin m → ℝ,
    (lagrangianHessian F p.1 lam).PosDef ∧
    p.2 - ∑ i : Fin m, lam i • quadLinear (F i) +
      (lagrangianHessian F p.1 lam).mulVec x = 0}

/-- Membership characterization for `sdpExactRegion`. -/
lemma mem_sdpExactRegion_iff {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ} :
    (C, c) ∈ sdpExactRegion F ↔
      ∃ x ∈ realVariety F, ∃ lam : Fin m → ℝ,
        (lagrangianHessian F C lam).PosDef ∧
        c - ∑ i : Fin m, lam i • quadLinear (F i) +
          (lagrangianHessian F C lam).mulVec x = 0 :=
  Iff.rfl

/-- The SDP exact region decomposes as the union of its spectrahedral shadows:
$\mathcal{R}_F = \bigcup_{x \in \mathcal{V}_{\mathbb{R}}(F)} S_x$. -/
theorem sdpExactRegion_eq_iUnion_spectrahedralShadow {n m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) ℝ) :
    sdpExactRegion F = ⋃ x ∈ realVariety F, spectrahedralShadow F x := by
  ext ⟨C, c⟩
  simp only [mem_sdpExactRegion_iff, Set.mem_iUnion, mem_spectrahedralShadow_iff]
  exact ⟨fun ⟨x, hx, lam, hpos, hstat⟩ ↦ ⟨x, hx, hx, lam, hpos, hstat⟩,
    fun ⟨x, hx, _, lam, hpos, hstat⟩ ↦ ⟨x, hx, lam, hpos, hstat⟩⟩

/-- Quadratic-form expansion of the Lagrangian for a system of degree at most `2`. -/
theorem lagrangian_eq_quadForm {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i, (F i).totalDegree ≤ 2)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (lam : Fin m → ℝ) (x : Fin n → ℝ) :
    lagrangian F C c lam x =
      dotProduct x ((lagrangianHessian F C lam).mulVec x) +
        2 * dotProduct (c - ∑ i : Fin m, lam i • quadLinear (F i)) x -
        ∑ i : Fin m, lam i * quadConst (F i) := by
  rw [lagrangian_def, qcqpObj_def, lagrangianHessian_def]
  have hFeval :
      ∑ i : Fin m, lam i * MvPolynomial.eval x (F i) =
        ∑ i : Fin m, lam i * dotProduct x ((quadMatrix (F i)).toMatrix.mulVec x) +
          2 * ∑ i : Fin m, lam i * dotProduct (quadLinear (F i)) x +
          ∑ i : Fin m, lam i * quadConst (F i) := by
    simp_rw [fun i ↦ eval_eq_quadForm_of_totalDegree_le_two (hF i) x, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hQ :
      dotProduct x ((C.toMatrix - ∑ i : Fin m, lam i • (quadMatrix (F i)).toMatrix).mulVec x) =
        dotProduct x (C.toMatrix.mulVec x) -
          ∑ i : Fin m, lam i * dotProduct x ((quadMatrix (F i)).toMatrix.mulVec x) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.sum_mulVec, dotProduct_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl
  have hL :
      dotProduct (c - ∑ i : Fin m, lam i • quadLinear (F i)) x =
        dotProduct c x - ∑ i : Fin m, lam i * dotProduct (quadLinear (F i)) x := by
    rw [sub_dotProduct, sum_dotProduct]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_dotProduct]; rfl
  rw [hFeval, hQ, hL]
  ring

private lemma dotProduct_mulVec_comm_of_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (u v : Fin n → ℝ) :
    dotProduct u (H.mulVec v) = dotProduct v (H.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hH.eq, dotProduct_comm]

/-- At a stationary point `x` of the Lagrangian, the difference
$\mathcal{L}(\lambda, y) - \mathcal{L}(\lambda, x)$ equals the exact quadratic form
$(y - x)^\top H(\lambda) (y - x)$. -/
theorem lagrangian_sub_eq_quadForm {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i, (F i).totalDegree ≤ 2)
    (C : Matrix.SymmFrobenius (Fin n)) (c : Fin n → ℝ)
    (lam : Fin m → ℝ) {x : Fin n → ℝ}
    (hstat :
      c - ∑ i : Fin m, lam i • quadLinear (F i) +
        (lagrangianHessian F C lam).mulVec x = 0)
    (y : Fin n → ℝ) :
    lagrangian F C c lam y - lagrangian F C c lam x =
      dotProduct (y - x) ((lagrangianHessian F C lam).mulVec (y - x)) := by
  let H := lagrangianHessian F C lam
  have hHsymm : H.IsSymm := isSymm_lagrangianHessian F C lam
  have hg : c - ∑ i : Fin m, lam i • quadLinear (F i) = -H.mulVec x :=
    eq_neg_of_add_eq_zero_left hstat
  have hHsub :
      dotProduct (y - x) (H.mulVec (y - x)) =
        dotProduct y (H.mulVec y) - 2 * dotProduct (H.mulVec x) y + dotProduct x (H.mulVec x) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (H.mulVec x) y, dotProduct_mulVec_comm_of_isSymm hHsymm y x]
    ring
  rw [lagrangian_eq_quadForm hF C c lam y, lagrangian_eq_quadForm hF C c lam x, hg,
    neg_dotProduct, neg_dotProduct, dotProduct_comm (H.mulVec x) x]
  change (dotProduct y (H.mulVec y) + 2 * -dotProduct (H.mulVec x) y -
      ∑ i : Fin m, lam i * quadConst (F i)) -
    (dotProduct x (H.mulVec x) + 2 * -dotProduct x (H.mulVec x) -
      ∑ i : Fin m, lam i * quadConst (F i)) =
    dotProduct (y - x) (H.mulVec (y - x))
  rw [hHsub]
  ring

/-- If `(C, c) ∈ spectrahedralShadow F x` for a quadratic system `F`, then `x` is the unique
global minimizer of `qcqpObj C c` on `realVariety F`. -/
theorem mem_spectrahedralShadow_isUniqueGlobalMin {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i, (F i).totalDegree ≤ 2) {x : Fin n → ℝ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hp : (C, c) ∈ spectrahedralShadow F x) :
    ∀ y ∈ realVariety F, y ≠ x → qcqpObj C c x < qcqpObj C c y := by
  rcases hp with ⟨hx, lam, hpos, hstat⟩
  intro y hy hyx
  have hdiff :
      qcqpObj C c y - qcqpObj C c x =
        dotProduct (y - x) ((lagrangianHessian F C lam).mulVec (y - x)) := by
    rw [← lagrangian_eq_qcqpObj_of_mem C c lam hy, ← lagrangian_eq_qcqpObj_of_mem C c lam hx]
    exact lagrangian_sub_eq_quadForm hF C c lam hstat y
  have hpos_diff : 0 < qcqpObj C c y - qcqpObj C c x := by
    rw [hdiff]
    simpa only [star_trivial] using hpos.dotProduct_mulVec_pos (sub_ne_zero.mpr hyx)
  linarith

/-- If `(C, c) ∈ spectrahedralShadow F x` for a quadratic system `F`, then `qcqpObj C c x` is a
lower bound on the Shor SDP objective over all `X ∈ shorFeasible F`. -/
theorem mem_spectrahedralShadow_shor_lower_bound {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i, (F i).totalDegree ≤ 2) {x : Fin n → ℝ}
    {C : Matrix.SymmFrobenius (Fin n)} {c : Fin n → ℝ}
    (hp : (C, c) ∈ spectrahedralShadow F x)
    {X : Matrix.SymmFrobenius (Fin (n + 1))} (hX : X ∈ shorFeasible F) :
    qcqpObj C c x ≤ ((shorObjMatrix C c).toMatrix * X.toMatrix).trace := by
  rcases hp with ⟨hx, lam, hpos, hstat⟩
  rcases hX with ⟨hXpsd, hXcon, hXA0⟩
  let H := lagrangianHessian F C lam
  let S : Matrix.SymmFrobenius (Fin (n + 1)) :=
    shorObjMatrix C c - ∑ i : Fin m, lam i • shorConstraintMatrix (F i) -
      qcqpObj C c x • shorA0Matrix n
  have hH_symm : H.IsSymm := isSymm_lagrangianHessian F C lam
  have hS_00 : S.toMatrix 0 0 = dotProduct x (H.mulVec x) := by
    have hLx : lagrangian F C c lam x = qcqpObj C c x :=
      lagrangian_eq_qcqpObj_of_mem C c lam hx
    rw [lagrangian_eq_quadForm hF C c lam x, eq_neg_of_add_eq_zero_left hstat,
      neg_dotProduct, dotProduct_comm _ x] at hLx
    simp only [S, map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, shorObjMatrix_def, shorConstraintMatrix_def,
      shorA0Matrix_def, shorBlockMatrix_toMatrix_zero_zero, mul_one, zero_sub]
    linarith
  have hS_0j : ∀ j : Fin n, S.toMatrix 0 j.succ = -(H.mulVec x j) := fun j ↦ by
    have h0 := congrFun hstat j
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h0
    simp only [S, map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, shorObjMatrix_def, shorConstraintMatrix_def,
      shorA0Matrix_def, shorBlockMatrix_toMatrix_zero_succ, Pi.zero_apply, mul_zero, sub_zero]
    linarith
  have hS_i0 : ∀ i : Fin n, S.toMatrix i.succ 0 = -(H.mulVec x i) := fun i ↦ by
    rw [S.toMatrix_apply_comm i.succ 0, hS_0j i]
  have hS_ij : ∀ i j : Fin n, S.toMatrix i.succ j.succ = H i j := fun i j ↦ by
    simp only [S, map_sub, map_sum, map_smul, Matrix.sub_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, shorObjMatrix_def, shorConstraintMatrix_def,
      shorA0Matrix_def, shorBlockMatrix_toMatrix_succ_succ, map_zero, Matrix.zero_apply,
      mul_zero, sub_zero, H, lagrangianHessian_def]
  have hS_psd : S.toMatrix.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg S.isHermitian_toMatrix fun v ↦ ?_
    let v0 : ℝ := v 0
    let u : Fin n → ℝ := fun i ↦ v i.succ
    let w : Fin n → ℝ := u - v0 • x
    have hquad : star v ⬝ᵥ (S.toMatrix *ᵥ v) = dotProduct w (H.mulVec w) := by
      have hrhs :
          dotProduct w (H.mulVec w) =
            dotProduct u (H.mulVec u) - 2 * v0 * dotProduct u (H.mulVec x) +
              v0 ^ 2 * dotProduct x (H.mulVec x) := by
        simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub,
          smul_dotProduct, dotProduct_smul, smul_eq_mul,
          dotProduct_mulVec_comm_of_isSymm hH_symm x u]
        ring
      have hSv0 :
          (S.toMatrix *ᵥ v) 0 = dotProduct x (H.mulVec x) * v0 - dotProduct u (H.mulVec x) := by
        rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hS_00]
        simp_rw [hS_0j, neg_mul]
        rw [Finset.sum_neg_distrib, sub_eq_add_neg]
        congr 2
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hSvi : ∀ i : Fin n, (S.toMatrix *ᵥ v) i.succ = -(H.mulVec x i) * v0 + H.mulVec u i :=
        fun i ↦ by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hS_i0, hS_ij, v0, u]
      have hsum :
          ∑ i : Fin n, u i * (-(H.mulVec x i) * v0 + H.mulVec u i) =
            -v0 * dotProduct u (H.mulVec x) + dotProduct u (H.mulVec u) := by
        simp only [mul_add, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hrhs, star_trivial, dotProduct, Fin.sum_univ_succ, hSv0]
      simp_rw [hSvi]
      change v0 * (dotProduct x (H.mulVec x) * v0 - dotProduct u (H.mulVec x)) +
          ∑ i : Fin n, u i * (-(H.mulVec x i) * v0 + H.mulVec u i) = _
      rw [hsum]
      ring
    rw [hquad]
    simpa only [star_trivial] using hpos.posSemidef.dotProduct_mulVec_nonneg w
  have htr_nonneg : 0 ≤ (S.toMatrix * X.toMatrix).trace :=
    hS_psd.trace_mul_nonneg hXpsd
  have htr_eq :
      (S.toMatrix * X.toMatrix).trace =
        ((shorObjMatrix C c).toMatrix * X.toMatrix).trace - qcqpObj C c x := by
    simp only [S, map_sub, map_sum, map_smul, Matrix.sub_mul, Matrix.sum_mul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, hXA0, mul_one]
    have hzero :
        ∑ i : Fin m, lam i * ((shorConstraintMatrix (F i)).toMatrix * X.toMatrix).trace = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hXcon i, mul_zero]
    rw [hzero, sub_zero]
  linarith

/-- For a quadratic system `F`, the spectrahedral shadows $S_x$ and $S_y$ corresponding to distinct
points $x \ne y$ are disjoint. -/
theorem spectrahedralShadow_disjoint {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i, (F i).totalDegree ≤ 2) {x y : Fin n → ℝ} (hxy : x ≠ y) :
    Disjoint (spectrahedralShadow F x) (spectrahedralShadow F y) := by
  rw [Set.disjoint_left]
  rintro ⟨C, c⟩ hpx hpy
  exact lt_asymm
    (mem_spectrahedralShadow_isUniqueGlobalMin hF hpx y hpy.1 hxy.symm)
    (mem_spectrahedralShadow_isUniqueGlobalMin hF hpy x hpx.1 hxy)

/-- The SDP exact region $\mathcal{R}_F$ is empty if and only if the real variety
$\mathcal{V}_{\mathbb{R}}(F)$ is empty. -/
theorem sdpExactRegion_eq_empty_iff {n m : ℕ} (F : Fin m → MvPolynomial (Fin n) ℝ) :
    sdpExactRegion F = ∅ ↔ realVariety F = ∅ := by
  refine ⟨fun hR ↦ ?_, fun hV ↦ ?_⟩
  · by_contra hV
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hV
    let C : Matrix.SymmFrobenius (Fin n) :=
      Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.isSymm_one
    have hH : lagrangianHessian F C 0 = 1 := by simp [lagrangianHessian_def, C]
    have hmem : (C, -x) ∈ sdpExactRegion F :=
      ⟨x, hx, 0, by rw [hH]; exact Matrix.PosDef.one, by simp [hH]⟩
    rw [hR] at hmem
    exact Set.notMem_empty _ hmem
  · ext ⟨C, c⟩
    simp only [mem_sdpExactRegion_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨x, hx, _⟩
    rw [hV] at hx
    exact Set.notMem_empty _ hx

private lemma trace_shorA0Matrix_mul {n : ℕ} (X : Matrix.SymmFrobenius (Fin (n + 1))) :
    ((shorA0Matrix n).toMatrix * X.toMatrix).trace = X.toMatrix 0 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, shorA0Matrix_def,
    Fin.sum_univ_succ, shorBlockMatrix_toMatrix_zero_zero, shorBlockMatrix_toMatrix_zero_succ,
    shorBlockMatrix_toMatrix_succ_zero, shorBlockMatrix_toMatrix_succ_succ, Pi.zero_apply,
    map_zero, Matrix.zero_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero]

/-- Every rank-one lifted matrix `shorLiftMatrix x` has matrix rank `1`. -/
theorem rank_shorLiftMatrix_eq_one {n : ℕ} (x : Fin n → ℝ) :
    (shorLiftMatrix x).toMatrix.rank = 1 := by
  have hle : (shorLiftMatrix x).toMatrix.rank ≤ 1 := by
    rw [shorLiftMatrix_toMatrix]; exact Matrix.rank_vecMulVec_le _ _
  have hge : 1 ≤ (shorLiftMatrix x).toMatrix.rank := by
    rw [Matrix.rank, Submodule.one_le_finrank_iff, Submodule.ne_bot_iff]
    refine ⟨_, LinearMap.mem_range_self _ (Pi.single 0 1), fun h ↦ ?_⟩
    have h0 := congrFun h 0
    simp only [Pi.zero_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      shorLiftMatrix_toMatrix_apply, shorLiftVec_zero, Pi.single_eq_same,
      Pi.single_eq_of_ne (Fin.succ_ne_zero _), mul_zero, Finset.sum_const_zero, add_zero,
      mul_one] at h0
    exact one_ne_zero h0
  exact le_antisymm hle hge

/-- Any symmetric matrix `X` of rank `1` satisfying $\langle \mathcal{A}_0, X \rangle = 1$
equals `shorLiftMatrix x` for a unique `x : Fin n → ℝ` (given by the first row/column). -/
theorem exists_shorLiftMatrix_of_rank_one_of_trace_shorA0 {n : ℕ}
    {X : Matrix.SymmFrobenius (Fin (n + 1))} (hXrank : X.toMatrix.rank = 1)
    (hXA0 : ((shorA0Matrix n).toMatrix * X.toMatrix).trace = 1) :
    ∃ x : Fin n → ℝ, X = shorLiftMatrix x := by
  have hX00 : X.toMatrix 0 0 = 1 := by rw [← trace_shorA0Matrix_mul X, hXA0]
  rw [Matrix.rank, finrank_eq_one_iff'] at hXrank
  obtain ⟨v, _, hvspan⟩ := hXrank
  have hcol : ∀ j : Fin (n + 1), ∃ r : ℝ, ∀ i : Fin (n + 1), r * v.1 i = X.toMatrix i j :=
    fun j ↦ by
      obtain ⟨r, hr⟩ := hvspan ⟨X.toMatrix.mulVecLin (Pi.single j 1),
        LinearMap.mem_range_self _ _⟩
      refine ⟨r, fun i ↦ ?_⟩
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] using
        congrFun (congrArg Subtype.val hr) i
  choose r hr using hcol
  refine ⟨fun i ↦ X.toMatrix 0 i.succ, Matrix.SymmFrobenius.toMatrix_injective ?_⟩
  ext i j
  rw [shorLiftMatrix_toMatrix_apply]
  have hwi : ∀ k : Fin (n + 1),
      shorLiftVec (fun m ↦ X.toMatrix 0 m.succ) k = X.toMatrix 0 k :=
    Fin.cases (by rw [shorLiftVec_zero, hX00]) (fun _ ↦ rfl)
  rw [hwi i, hwi j]
  calc X.toMatrix i j = X.toMatrix i j * 1 := (mul_one _).symm
    _ = (r j * v.1 i) * (r 0 * v.1 0) := by rw [hr j i, ← hX00, hr 0 0]
    _ = (r 0 * v.1 i) * (r j * v.1 0) := by ring
    _ = X.toMatrix i 0 * X.toMatrix 0 j := by rw [hr 0 i, hr j 0]
    _ = X.toMatrix 0 i * X.toMatrix 0 j := by rw [X.toMatrix_apply_comm i 0]

/-- A Shor-feasible matrix `X ∈ shorFeasible F` has rank `1` if and only if it is the rank-one
lift `shorLiftMatrix x` of a point `x ∈ realVariety F`. -/
theorem shorFeasible_rank_one_iff_mem_realVariety {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hF : ∀ i, (F i).totalDegree ≤ 2)
    {X : Matrix.SymmFrobenius (Fin (n + 1))} :
    (X ∈ shorFeasible F ∧ X.toMatrix.rank = 1) ↔
      ∃ x ∈ realVariety F, X = shorLiftMatrix x := by
  refine ⟨fun ⟨hX, hrank⟩ ↦ ?_, fun ⟨x, hx, hX⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_shorLiftMatrix_of_rank_one_of_trace_shorA0 hrank hX.2.2
    refine ⟨x, mem_realVariety_iff.mpr fun i ↦ ?_, rfl⟩
    rw [← shorConstraintMatrix_trace_lift (hF i), hX.2.1 i]
  · subst hX
    exact ⟨shorLiftMatrix_mem_shorFeasible hF hx, rank_shorLiftMatrix_eq_one x⟩

end ShorAndSDPExact

end Papers.arxiv_2211_05645
