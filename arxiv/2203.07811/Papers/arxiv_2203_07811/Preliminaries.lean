module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andre Ran, Michal Wojtylak, "Global
   properties of eigenvalues of parametric rank one perturbations for unstructured and
   structured matrices II", arXiv:2203.07811, https://arxiv.org/abs/2203.07811. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Algebra.Polynomial

/-!
# Preliminaries on Parametric Rank-One Matrix Perturbations

This module formalizes the foundational definitions, determinant and characteristic-polynomial
identities, resolvent power-series and multiplicity criteria, and the degenerate and degree
parts of the main perturbation theorem for parametric rank-one perturbations
$B(\tau) = A + \tau u v^*$ of an $n \times n$ complex matrix $A$ with $u, v \in \mathbb{C}^n$.

## Main declarations

- `Papers.arxiv_2203_07811.perturbMatrix`, `Papers.arxiv_2203_07811.perturbMatrix_def`,
  `Papers.arxiv_2203_07811.perturbMatrix_zero`:
  parametric rank-one perturbation $B(\tau) = A + \tau u v^*$ and vanishing at $\tau = 0$.
- `Papers.arxiv_2203_07811.resolventForm`, `Papers.arxiv_2203_07811.resolventForm_def`,
  `Papers.arxiv_2203_07811.resolventMoment`, `Papers.arxiv_2203_07811.resolventMoment_def`,
  `Papers.arxiv_2203_07811.resolventMoment_zero`,
  `Papers.arxiv_2203_07811.resolventMoment_one`:
  scalar resolvent form $Q(\lambda) = v^* (\lambda I_n - A)^{-1} u$ and resolvent moments
  $a_m(\zeta) = v^* (\zeta I_n - A)^{-m} u$.
- `Papers.arxiv_2203_07811.mem_spectrum_iff_isRoot_charpoly`,
  `Papers.arxiv_2203_07811.isUnit_sub_iff_notMem_spectrum`,
  `Papers.arxiv_2203_07811.notMem_spectrum_of_eval_minpoly_ne_zero`:
  spectral characterizations via characteristic and minimal polynomials.
- `Papers.arxiv_2203_07811.perturbPoly`, `Papers.arxiv_2203_07811.perturbPoly_def`,
  `Papers.arxiv_2203_07811.eval_perturbPoly_eq_mul_resolventForm`,
  `Papers.arxiv_2203_07811.charpolyCofactor`,
  `Papers.arxiv_2203_07811.charpoly_eq_charpolyCofactor_mul_minpoly`,
  `Papers.arxiv_2203_07811.det_sub_perturbMatrix_eq`,
  `Papers.arxiv_2203_07811.charpoly_perturbMatrix`:
  the perturbation polynomial $p_{uv}(\lambda) = v^* m_A(\lambda) (\lambda I_n - A)^{-1} u$,
  Weinstein–Aronszajn determinant identity, and global characteristic polynomial factorization
  $\det(\lambda I_n - B(\tau)) = \frac{\det(\lambda I_n - A)}{m_A(\lambda)}
  (m_A(\lambda) - \tau p_{uv}(\lambda))$.
- `Papers.arxiv_2203_07811.isOpen_compl_spectrum`,
  `Papers.arxiv_2203_07811.hasFPowerSeriesOnBall_resolventForm`,
  `Papers.arxiv_2203_07811.analyticAt_resolventForm`,
  `Papers.arxiv_2203_07811.analyticOnNhd_resolventForm`,
  `Papers.arxiv_2203_07811.iteratedDeriv_resolventForm_eq`,
  `Papers.arxiv_2203_07811.rootMultiplicity_charpoly_perturbMatrix_eq_iff`,
  `Papers.arxiv_2203_07811.finrank_ker_perturbMatrix_eq_one`:
  analyticity and Taylor expansion of $Q(\lambda)$ on $\mathbb{C} \setminus \sigma(A)$,
  resolvent-derivative characterization of algebraic eigenvalue multiplicity $\kappa \ge 1$, and
  geometric multiplicity one for new eigenvalues.
- `Papers.arxiv_2203_07811.perturbPoly_eq_zero_and_spectrum_eq`,
  `Papers.arxiv_2203_07811.natDegree_perturbPoly_eq`:
  vanishing of $p_{uv}(\lambda)$ and spectral invariance in the completely degenerate case
  $v^* u = \cdots = v^* A^{l-1} u = 0$, and exact degree $l - \kappa - 1$ and leading
  coefficient $v^* A^\kappa u$ when $\kappa < l$ is the minimal nonvanishing moment index.

## Source correspondence

Corresponds to Section 1 (Introduction and Preliminaries) and the degenerate and degree parts
of Theorem 1 in Section 2 of `Erratum_2021_12_13_arXiv_version.tex`
(arXiv:2203.07811).

## Formalization Notes

None.
-/

@[expose] public section

open Complex Polynomial
open scoped Matrix NNReal

namespace Papers.arxiv_2203_07811

section PerturbMatrix

variable {n : Type*}

/-- The parametric rank-one perturbation `A + τ u v*` of a complex square matrix `A`. -/
def perturbMatrix (A : Matrix n n ℂ) (u v : n → ℂ) (τ : ℂ) : Matrix n n ℂ :=
  A + τ • Matrix.vecMulVec u (star v)

/-- Defining formula for `perturbMatrix`. -/
theorem perturbMatrix_def (A : Matrix n n ℂ) (u v : n → ℂ) (τ : ℂ) :
    perturbMatrix A u v τ = A + τ • Matrix.vecMulVec u (star v) :=
  rfl

/-- At parameter `τ = 0`, the rank-one perturbation reduces to `A`. -/
@[simp]
theorem perturbMatrix_zero (A : Matrix n n ℂ) (u v : n → ℂ) :
    perturbMatrix A u v 0 = A := by
  simp [perturbMatrix]

end PerturbMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### 1. Resolvent Forms and Spectral Characterizations -/

/-- The scalar resolvent form `Q(z) = v* (z I - A)⁻¹ u`. -/
noncomputable def resolventForm (A : Matrix n n ℂ) (u v : n → ℂ) (z : ℂ) : ℂ :=
  dotProduct (star v) ((z • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ u)

/-- Defining formula for `resolventForm`. -/
theorem resolventForm_def (A : Matrix n n ℂ) (u v : n → ℂ) (z : ℂ) :
    resolventForm A u v z = dotProduct (star v) ((z • (1 : Matrix n n ℂ) - A)⁻¹ *ᵥ u) :=
  rfl

/-- The `m`-th resolvent moment `a_m(ζ) = v* (ζ I - A)⁻ᵐ u`. -/
noncomputable def resolventMoment (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (m : ℕ) : ℂ :=
  dotProduct (star v) (((ζ • (1 : Matrix n n ℂ) - A)⁻¹ ^ m) *ᵥ u)

/-- Defining formula for `resolventMoment`. -/
theorem resolventMoment_def (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) (m : ℕ) :
    resolventMoment A u v ζ m =
      dotProduct (star v) (((ζ • (1 : Matrix n n ℂ) - A)⁻¹ ^ m) *ᵥ u) :=
  rfl

/-- The zeroth resolvent moment equals the inner product `v* u`. -/
@[simp]
theorem resolventMoment_zero (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) :
    resolventMoment A u v ζ 0 = dotProduct (star v) u := by
  simp [resolventMoment]

/-- The first resolvent moment equals `resolventForm A u v ζ`. -/
@[simp]
theorem resolventMoment_one (A : Matrix n n ℂ) (u v : n → ℂ) (ζ : ℂ) :
    resolventMoment A u v ζ 1 = resolventForm A u v ζ := by
  simp [resolventMoment, resolventForm]

private lemma scalar_eq_smul_one (z : ℂ) :
    Matrix.scalar n z = z • (1 : Matrix n n ℂ) := by
  ext i j
  obtain rfl | hij := eq_or_ne i j <;> simp [*]

private lemma eval_charpoly_eq_det (A : Matrix n n ℂ) (z : ℂ) :
    A.charpoly.eval z = (z • (1 : Matrix n n ℂ) - A).det := by
  rw [Matrix.eval_charpoly, scalar_eq_smul_one]

/-- A complex number belongs to `spectrum ℂ A` if and only if it is a root of `A.charpoly`. -/
theorem mem_spectrum_iff_isRoot_charpoly (A : Matrix n n ℂ) (z : ℂ) :
    z ∈ spectrum ℂ A ↔ A.charpoly.IsRoot z := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    ← eval_charpoly_eq_det, isUnit_iff_ne_zero, not_ne_iff, Polynomial.IsRoot.def]

/-- `z • 1 - A` is a unit if and only if `z ∉ spectrum ℂ A`. -/
theorem isUnit_sub_iff_notMem_spectrum (A : Matrix n n ℂ) (z : ℂ) :
    IsUnit (z • (1 : Matrix n n ℂ) - A) ↔ z ∉ spectrum ℂ A := by
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_not]

/-! ### 2. Perturbation Polynomial and Determinant Identities -/

/-- The perturbation polynomial `p_{uv}(λ) = v* m_A(λ) (λ I - A)⁻¹ u` expanded explicitly in
terms of the coefficients of `minpoly ℂ A` and moments `v* A^j u`. -/
noncomputable def perturbPoly (A : Matrix n n ℂ) (u v : n → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.Icc 1 (minpoly ℂ A).natDegree,
    ∑ j ∈ Finset.range k,
      C ((minpoly ℂ A).coeff k * dotProduct (star v) ((A ^ j) *ᵥ u)) * X ^ (k - 1 - j)

/-- Defining formula for `perturbPoly`. -/
theorem perturbPoly_def (A : Matrix n n ℂ) (u v : n → ℂ) :
    perturbPoly A u v =
      ∑ k ∈ Finset.Icc 1 (minpoly ℂ A).natDegree,
        ∑ j ∈ Finset.range k,
          C ((minpoly ℂ A).coeff k * dotProduct (star v) ((A ^ j) *ᵥ u)) * X ^ (k - 1 - j) :=
  rfl

private noncomputable def resolventNumeratorMatrix (A : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  ∑ k ∈ Finset.Icc 1 (minpoly ℂ A).natDegree,
    ∑ j ∈ Finset.range k, ((minpoly ℂ A).coeff k * z ^ (k - 1 - j)) • A ^ j

private lemma sub_mul_resolventNumeratorMatrix (A : Matrix n n ℂ) (z : ℂ) :
    (z • (1 : Matrix n n ℂ) - A) * resolventNumeratorMatrix A z =
      (minpoly ℂ A).eval z • (1 : Matrix n n ℂ) := by
  have hcomm : Commute A (z • (1 : Matrix n n ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commute_algebraMap_left z A).symm
  have hterm : ∀ k : ℕ,
      (z • (1 : Matrix n n ℂ) - A) * ∑ j ∈ Finset.range k, z ^ (k - 1 - j) • A ^ j =
        z ^ k • (1 : Matrix n n ℂ) - A ^ k := by
    intro k
    have hmul := hcomm.mul_geom_sum₂ k
    rw [smul_pow, one_pow] at hmul
    have hsum : (∑ i ∈ Finset.range k, A ^ i * (z • (1 : Matrix n n ℂ)) ^ (k - 1 - i)) =
        ∑ j ∈ Finset.range k, z ^ (k - 1 - j) • A ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_pow, one_pow, mul_smul_comm, Matrix.mul_one]
    rw [hsum] at hmul
    rw [← neg_sub (A ^ k), ← hmul, ← neg_mul, neg_sub]
  rw [resolventNumeratorMatrix, Matrix.mul_sum]
  have hre : (∑ k ∈ Finset.Icc 1 (minpoly ℂ A).natDegree,
      (z • (1 : Matrix n n ℂ) - A) *
        ∑ j ∈ Finset.range k, ((minpoly ℂ A).coeff k * z ^ (k - 1 - j)) • A ^ j) =
      ∑ k ∈ Finset.Icc 1 (minpoly ℂ A).natDegree,
        (minpoly ℂ A).coeff k • (z ^ k • (1 : Matrix n n ℂ) - A ^ k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : (∑ j ∈ Finset.range k,
        ((minpoly ℂ A).coeff k * z ^ (k - 1 - j)) • A ^ j) =
        (minpoly ℂ A).coeff k • ∑ j ∈ Finset.range k, z ^ (k - 1 - j) • A ^ j := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
    rw [hinner, Matrix.mul_smul, hterm k]
  rw [hre]
  have hzero : (minpoly ℂ A).coeff 0 • (z ^ 0 • (1 : Matrix n n ℂ) - A ^ 0) = 0 := by
    simp
  have hico_set : Finset.Ico 1 ((minpoly ℂ A).natDegree + 1) =
      Finset.Icc 1 (minpoly ℂ A).natDegree := by
    ext k
    simp [Finset.mem_Ico, Finset.mem_Icc]
  have hico : (∑ k ∈ Finset.Icc 1 (minpoly ℂ A).natDegree,
      (minpoly ℂ A).coeff k • (z ^ k • (1 : Matrix n n ℂ) - A ^ k)) =
      ∑ k ∈ Finset.range ((minpoly ℂ A).natDegree + 1),
        (minpoly ℂ A).coeff k • (z ^ k • (1 : Matrix n n ℂ) - A ^ k) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _), hzero, zero_add,
      hico_set]
  rw [hico]
  simp_rw [smul_sub, Finset.sum_sub_distrib, smul_smul]
  have heval : (∑ x ∈ Finset.range ((minpoly ℂ A).natDegree + 1),
      ((minpoly ℂ A).coeff x * z ^ x) • (1 : Matrix n n ℂ)) =
      (minpoly ℂ A).eval z • (1 : Matrix n n ℂ) := by
    rw [← Finset.sum_smul, eval_eq_sum_range]
  have haeval : (∑ x ∈ Finset.range ((minpoly ℂ A).natDegree + 1),
      (minpoly ℂ A).coeff x • A ^ x) = aeval A (minpoly ℂ A) := by
    rw [aeval_eq_sum_range]
  rw [heval, haeval, minpoly.aeval, sub_zero]

private lemma dotProduct_resolventNumeratorMatrix (A : Matrix n n ℂ) (u v : n → ℂ) (z : ℂ) :
    dotProduct (star v) (resolventNumeratorMatrix A z *ᵥ u) = (perturbPoly A u v).eval z := by
  rw [resolventNumeratorMatrix, perturbPoly, ← coe_evalRingHom, map_sum]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
    map_sum, coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Outside the spectrum of `A`, `p_{uv}(z) = m_A(z) Q(z)`. -/
theorem eval_perturbPoly_eq_mul_resolventForm (A : Matrix n n ℂ) (u v : n → ℂ) {z : ℂ}
    (hz : z ∉ spectrum ℂ A) :
    (perturbPoly A u v).eval z = (minpoly ℂ A).eval z * resolventForm A u v z := by
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - A) :=
    (isUnit_sub_iff_notMem_spectrum A z).mpr hz
  have hdet : IsUnit (z • (1 : Matrix n n ℂ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hmat : resolventNumeratorMatrix A z =
      (minpoly ℂ A).eval z • (z • (1 : Matrix n n ℂ) - A)⁻¹ := by
    calc resolventNumeratorMatrix A z
        = 1 * resolventNumeratorMatrix A z := (Matrix.one_mul _).symm
      _ = ((z • (1 : Matrix n n ℂ) - A)⁻¹ * (z • (1 : Matrix n n ℂ) - A)) *
            resolventNumeratorMatrix A z := by
          rw [Matrix.nonsing_inv_mul _ hdet]
      _ = (z • (1 : Matrix n n ℂ) - A)⁻¹ *
            ((z • (1 : Matrix n n ℂ) - A) * resolventNumeratorMatrix A z) :=
          Matrix.mul_assoc _ _ _
      _ = (z • (1 : Matrix n n ℂ) - A)⁻¹ * ((minpoly ℂ A).eval z • (1 : Matrix n n ℂ)) := by
          rw [sub_mul_resolventNumeratorMatrix]
      _ = (minpoly ℂ A).eval z • (z • (1 : Matrix n n ℂ) - A)⁻¹ := by
          rw [Matrix.mul_smul, Matrix.mul_one]
  rw [← dotProduct_resolventNumeratorMatrix, hmat, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, resolventForm_def]

/-- The cofactor polynomial `charpolyCofactor A` satisfying
`A.charpoly = charpolyCofactor A * minpoly ℂ A`. -/
noncomputable def charpolyCofactor (A : Matrix n n ℂ) : ℂ[X] :=
  Classical.choose (Matrix.minpoly_dvd_charpoly A)

/-- Factorization `A.charpoly = charpolyCofactor A * minpoly ℂ A`. -/
theorem charpoly_eq_charpolyCofactor_mul_minpoly (A : Matrix n n ℂ) :
    A.charpoly = charpolyCofactor A * minpoly ℂ A := by
  rw [mul_comm]
  exact Classical.choose_spec (Matrix.minpoly_dvd_charpoly A)

/-- Weinstein–Aronszajn determinant identity for rank-one perturbations outside `spectrum ℂ A`. -/
theorem det_sub_perturbMatrix_eq (A : Matrix n n ℂ) (u v : n → ℂ) (τ : ℂ) {z : ℂ}
    (hz : z ∉ spectrum ℂ A) :
    (z • (1 : Matrix n n ℂ) - perturbMatrix A u v τ).det =
      (z • (1 : Matrix n n ℂ) - A).det * (1 - τ * resolventForm A u v z) := by
  have hunit : IsUnit (z • (1 : Matrix n n ℂ) - A) :=
    (isUnit_sub_iff_notMem_spectrum A z).mpr hz
  have hdet : IsUnit (z • (1 : Matrix n n ℂ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hsplit : z • (1 : Matrix n n ℂ) - perturbMatrix A u v τ =
      (z • (1 : Matrix n n ℂ) - A) +
        Matrix.replicateCol Unit ((-τ) • u) * Matrix.replicateRow Unit (star v) := by
    rw [perturbMatrix_def, ← Matrix.vecMulVec_eq Unit, Matrix.smul_vecMulVec, neg_smul,
      ← sub_sub, sub_eq_add_neg]
  rw [hsplit, Matrix.det_add_replicateCol_mul_replicateRow hdet]
  congr 1
  rw [Matrix.det_unique, Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_assoc,
    ← Matrix.replicateCol_mulVec, Matrix.replicateRow_mul_replicateCol_apply,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, ← resolventForm_def]
  ring

/-- Global factorization of the characteristic polynomial of `perturbMatrix A u v τ`. -/
theorem charpoly_perturbMatrix (A : Matrix n n ℂ) (u v : n → ℂ) (τ : ℂ) :
    (perturbMatrix A u v τ).charpoly =
      charpolyCofactor A * (minpoly ℂ A - C τ * perturbPoly A u v) := by
  set P := (perturbMatrix A u v τ).charpoly
  set Q := charpolyCofactor A * (minpoly ℂ A - C τ * perturbPoly A u v)
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hchar_ne : A.charpoly ≠ 0 := (Matrix.charpoly_monic A).ne_zero
  have hsub_compl : {z : ℂ | z ∉ spectrum ℂ A} ⊆ (P - Q).roots.toFinset := by
    intro z hz
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      eval_sub, sub_eq_zero]
    rw [eval_charpoly_eq_det, det_sub_perturbMatrix_eq A u v τ hz, ← eval_charpoly_eq_det,
      charpoly_eq_charpolyCofactor_mul_minpoly A]
    simp only [Q, eval_mul, eval_sub, eval_C]
    rw [eval_perturbPoly_eq_mul_resolventForm A u v hz]
    ring
  have hfin_compl : ({z : ℂ | z ∉ spectrum ℂ A} : Set ℂ).Finite :=
    (P - Q).roots.toFinset.finite_toSet.subset hsub_compl
  have hspec_eq : spectrum ℂ A = (A.charpoly.roots.toFinset : Set ℂ) := by
    ext z
    simp [mem_spectrum_iff_isRoot_charpoly, hchar_ne]
  have hfin_spec : (spectrum ℂ A).Finite := by
    rw [hspec_eq]
    exact A.charpoly.roots.toFinset.finite_toSet
  have huniv : (Set.univ : Set ℂ).Finite :=
    Set.union_compl_self (spectrum ℂ A) ▸ hfin_spec.union hfin_compl
  exact Set.infinite_univ huniv

/-- Any complex number where `minpoly ℂ A` does not vanish lies outside `spectrum ℂ A`. -/
theorem notMem_spectrum_of_eval_minpoly_ne_zero (A : Matrix n n ℂ) {z : ℂ}
    (hz : (minpoly ℂ A).eval z ≠ 0) : z ∉ spectrum ℂ A := by
  rw [← isUnit_sub_iff_notMem_spectrum, Matrix.isUnit_iff_isUnit_det]
  have hmul : (z • (1 : Matrix n n ℂ) - A) *
      (((minpoly ℂ A).eval z)⁻¹ • resolventNumeratorMatrix A z) = 1 := by
    rw [Matrix.mul_smul, sub_mul_resolventNumeratorMatrix, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have hdet : (z • (1 : Matrix n n ℂ) - A).det *
      (((minpoly ℂ A).eval z)⁻¹ • resolventNumeratorMatrix A z).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)

/-! ### 3. Analyticity, Higher Derivatives, and Multiplicity Criterion -/

/-- The resolvent set `{z : ℂ | z ∉ spectrum ℂ A}` is open in `ℂ`. -/
theorem isOpen_compl_spectrum (A : Matrix n n ℂ) : IsOpen {z : ℂ | z ∉ spectrum ℂ A} := by
  have heq : {z : ℂ | z ∉ spectrum ℂ A} = (fun z ↦ A.charpoly.eval z) ⁻¹' {0}ᶜ := by
    ext z
    simp [mem_spectrum_iff_isRoot_charpoly]
  rw [heq]
  exact A.charpoly.continuous.isOpen_preimage _ isOpen_compl_singleton

section AnalyticResolvent

open scoped Matrix.Norms.L2Operator

private noncomputable def resolventFunctional (u v : n → ℂ) : Matrix n n ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ dotProduct (star v) (M *ᵥ u)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

/-- Local power series expansion of `resolventForm A u v` around any `z₀ ∉ spectrum ℂ A`. -/
theorem hasFPowerSeriesOnBall_resolventForm (A : Matrix n n ℂ) (u v : n → ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ spectrum ℂ A) :
    ∃ r : ℝ, 0 < r ∧
      HasFPowerSeriesOnBall (resolventForm A u v)
        (FormalMultilinearSeries.ofScalars ℂ
          fun m ↦ (-1 : ℂ) ^ m * resolventMoment A u v z₀ (m + 1))
        z₀ (ENNReal.ofReal r) := by
  set M₀ : Matrix n n ℂ := (z₀ • (1 : Matrix n n ℂ) - A)⁻¹
  set Φ := resolventFunctional u v
  let r : ℝ≥0 := ⟨(‖M₀‖ + 1)⁻¹, inv_nonneg.mpr (by positivity)⟩
  have hr_pos : 0 < (r : ℝ) := inv_pos.mpr (by positivity)
  refine ⟨r, hr_pos, ?_⟩
  let c : ℕ → ℂ := fun m ↦ (-1 : ℂ) ^ m * resolventMoment A u v z₀ (m + 1)
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hunit₀ : IsUnit (z₀ • (1 : Matrix n n ℂ) - A) :=
    (isUnit_sub_iff_notMem_spectrum A z₀).mpr hz₀
  have hdet₀ : IsUnit (z₀ • (1 : Matrix n n ℂ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit₀
  have hM₀_mul : (z₀ • (1 : Matrix n n ℂ) - A) * M₀ = 1 :=
    Matrix.mul_nonsing_inv _ hdet₀
  rw [ENNReal.ofReal_coe_nnreal]
  refine
    { r_le := by
        refine FormalMultilinearSeries.le_radius_of_bound p (‖Φ‖ * ‖M₀‖) fun m ↦ ?_
        rw [FormalMultilinearSeries.ofScalars_norm]
        have hcm : ‖c m‖ ≤ ‖Φ‖ * ‖M₀‖ ^ (m + 1) := by
          simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            resolventMoment_def]
          change ‖Φ (M₀ ^ (m + 1))‖ ≤ ‖Φ‖ * ‖M₀‖ ^ (m + 1)
          exact (Φ.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (norm_pow_le' M₀ (Nat.succ_pos m)) (norm_nonneg Φ))
        have hmr : ‖M₀‖ * (r : ℝ) ≤ 1 := by
          change ‖M₀‖ * (‖M₀‖ + 1)⁻¹ ≤ 1
          rw [← div_eq_mul_inv, div_le_one (by positivity)]
          linarith
        calc ‖c m‖ * (r : ℝ) ^ m
            ≤ (‖Φ‖ * ‖M₀‖ ^ (m + 1)) * (r : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right hcm (pow_nonneg hr_pos.le m)
          _ = (‖Φ‖ * ‖M₀‖) * (‖M₀‖ * (r : ℝ)) ^ m := by
              rw [pow_succ', mul_pow]
              ring
          _ ≤ (‖Φ‖ * ‖M₀‖) * 1 ^ m := by
              gcongr
          _ = ‖Φ‖ * ‖M₀‖ := by simp
      r_pos := ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr_pos)
      hasSum := fun {w} hw ↦ ?_ }
  rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe, coe_nnNorm] at hw
  have hnorm_lt : ‖(-w) • M₀‖ < 1 := by
    rw [norm_smul, norm_neg]
    calc ‖w‖ * ‖M₀‖
        ≤ (r : ℝ) * ‖M₀‖ := mul_le_mul_of_nonneg_right hw.le (norm_nonneg M₀)
      _ < 1 := by
          change (‖M₀‖ + 1)⁻¹ * ‖M₀‖ < 1
          rw [mul_comm, ← div_eq_mul_inv, div_lt_one (by positivity)]
          linarith
  have hgeom : HasSum (fun m ↦ ((-w) • M₀) ^ m) (Ring.inverse (1 - (-w) • M₀)) := by
    rw [NormedRing.inverse_one_sub _ hnorm_lt]
    exact (summable_geometric_of_norm_lt_one hnorm_lt).hasSum
  have hgeom_mul : HasSum (fun m ↦ ((-w) • M₀) ^ m * M₀)
      (Ring.inverse (1 - (-w) • M₀) * M₀) :=
    hgeom.mul_right M₀
  have hΦ_sum := Φ.hasSum hgeom_mul
  have hinv_eq : Ring.inverse (1 - (-w) • M₀) * M₀ =
      ((z₀ + w) • (1 : Matrix n n ℂ) - A)⁻¹ := by
    set U₁ := Units.oneSub ((-w) • M₀) hnorm_lt
    let V₁ : Matrix n n ℂ := ↑(U₁⁻¹)
    rw [NormedRing.inverse_one_sub _ hnorm_lt]
    have hprod : ((z₀ + w) • (1 : Matrix n n ℂ) - A) * (V₁ * M₀) = 1 := by
      have hfac : (z₀ + w) • (1 : Matrix n n ℂ) - A =
          (z₀ • (1 : Matrix n n ℂ) - A) * (1 - (-w) • M₀) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hM₀_mul, neg_smul, sub_neg_eq_add,
          add_smul, sub_add_eq_add_sub]
      have hU₁ : (1 - (-w) • M₀ : Matrix n n ℂ) * V₁ = 1 := U₁.mul_inv
      calc ((z₀ + w) • (1 : Matrix n n ℂ) - A) * (V₁ * M₀)
          = (z₀ • (1 : Matrix n n ℂ) - A) *
              (((1 - (-w) • M₀ : Matrix n n ℂ) * V₁) * M₀) := by
              rw [hfac]
              simp only [Matrix.mul_assoc]
        _ = (z₀ • (1 : Matrix n n ℂ) - A) * M₀ := by
              rw [hU₁, Matrix.one_mul]
        _ = 1 := hM₀_mul
    have hdet₁ : IsUnit ((z₀ + w) • (1 : Matrix n n ℂ) - A).det := by
      have hdet_prod : ((z₀ + w) • (1 : Matrix n n ℂ) - A).det * (V₁ * M₀).det = 1 := by
        rw [← Matrix.det_mul, hprod, Matrix.det_one]
      exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet_prod)
    calc V₁ * M₀
        = 1 * (V₁ * M₀) := (Matrix.one_mul _).symm
      _ = (((z₀ + w) • (1 : Matrix n n ℂ) - A)⁻¹ *
            ((z₀ + w) • (1 : Matrix n n ℂ) - A)) * (V₁ * M₀) := by
          rw [Matrix.nonsing_inv_mul _ hdet₁]
      _ = ((z₀ + w) • (1 : Matrix n n ℂ) - A)⁻¹ *
            (((z₀ + w) • (1 : Matrix n n ℂ) - A) * (V₁ * M₀)) :=
          Matrix.mul_assoc _ _ _
      _ = ((z₀ + w) • (1 : Matrix n n ℂ) - A)⁻¹ := by
          rw [hprod, Matrix.mul_one]
  have hterm_eq : (fun m ↦ (FormalMultilinearSeries.ofScalars ℂ c m) fun _ ↦ w) =
      (fun m ↦ Φ ((-w • M₀) ^ m * M₀)) := by
    ext m
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, smul_pow, smul_mul_assoc,
      Φ.map_smul, ← pow_succ, neg_pow, smul_eq_mul]
    dsimp only [c]
    rw [resolventMoment_def]
    change (-1 : ℂ) ^ m * (star v ⬝ᵥ (M₀ ^ (m + 1) *ᵥ u)) * w ^ m =
      ((-1 : ℂ) ^ m * w ^ m) * (star v ⬝ᵥ (M₀ ^ (m + 1) *ᵥ u))
    ring
  have hval_eq : Φ (Ring.inverse (1 - (-w) • M₀) * M₀) = resolventForm A u v (z₀ + w) := by
    rw [hinv_eq, resolventForm_def]
    rfl
  rw [hterm_eq, ← hval_eq]
  exact hΦ_sum

end AnalyticResolvent

/-- `resolventForm A u v` is analytic at every point `z₀ ∉ spectrum ℂ A`. -/
theorem analyticAt_resolventForm (A : Matrix n n ℂ) (u v : n → ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ spectrum ℂ A) : AnalyticAt ℂ (resolventForm A u v) z₀ := by
  obtain ⟨r, _, hball⟩ := hasFPowerSeriesOnBall_resolventForm A u v hz₀
  exact hball.hasFPowerSeriesAt.analyticAt

/-- `resolventForm A u v` is analytic on `{z : ℂ | z ∉ spectrum ℂ A}`. -/
theorem analyticOnNhd_resolventForm (A : Matrix n n ℂ) (u v : n → ℂ) :
    AnalyticOnNhd ℂ (resolventForm A u v) {z : ℂ | z ∉ spectrum ℂ A} :=
  fun _ hz ↦ analyticAt_resolventForm A u v hz

/-- Exact formula for the `m`-th derivative of `resolventForm A u v` outside `spectrum ℂ A`. -/
theorem iteratedDeriv_resolventForm_eq (A : Matrix n n ℂ) (u v : n → ℂ) {z₀ : ℂ}
    (hz₀ : z₀ ∉ spectrum ℂ A) (m : ℕ) :
    iteratedDeriv m (resolventForm A u v) z₀ =
      (-1 : ℂ) ^ m * (m.factorial : ℂ) * resolventMoment A u v z₀ (m + 1) := by
  obtain ⟨r, _, hball⟩ := hasFPowerSeriesOnBall_resolventForm A u v hz₀
  have hfact := hball.factorial_smul 1 m
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfact
  rw [← hfact]
  ring

private lemma analyticOrderAt_polynomial_eval (P : ℂ[X]) (hP : P ≠ 0) (z₀ : ℂ) :
    analyticOrderAt (fun z ↦ P.eval z) z₀ = (P.rootMultiplicity z₀ : ℕ∞) := by
  obtain ⟨R, hfac, hndvd⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP z₀
  have hR_ne : (fun z : ℂ ↦ R.eval z) z₀ ≠ 0 := by
    intro hroot
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr hroot)
  have hR : AnalyticAt ℂ (fun z : ℂ ↦ R.eval z) z₀ := by
    simpa using (analyticAt_id (𝕜 := ℂ) (z := z₀)).aeval_polynomial R
  have hR0 : analyticOrderAt (fun z : ℂ ↦ R.eval z) z₀ = 0 :=
    hR.analyticOrderAt_eq_zero.mpr hR_ne
  have hpow_an : AnalyticAt ℂ ((· - z₀) ^ P.rootMultiplicity z₀) z₀ :=
    (analyticAt_id.sub analyticAt_const).pow _
  have hpow : analyticOrderAt ((· - z₀) ^ P.rootMultiplicity z₀) z₀ =
      (P.rootMultiplicity z₀ : ℕ∞) :=
    analyticOrderAt_centeredMonomial
  have heq : (fun z ↦ P.eval z) =
      ((· - z₀) ^ P.rootMultiplicity z₀) * (fun z ↦ R.eval z) := by
    ext z
    conv_lhs => rw [hfac]
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, Pi.mul_apply, Pi.pow_apply]
  rw [heq, analyticOrderAt_mul hpow_an hR, hpow, hR0, add_zero]

/-- Outside `spectrum ℂ A`, `lam₀` is an eigenvalue of `perturbMatrix A u v τ₀` of algebraic
multiplicity `κ ≥ 1` if and only if `τ₀ Q(lam₀) = 1`, `Q^(j)(lam₀) = 0` for `1 ≤ j < κ`, and
`Q^(κ)(lam₀) ≠ 0`. -/
theorem rootMultiplicity_charpoly_perturbMatrix_eq_iff (A : Matrix n n ℂ) (u v : n → ℂ)
    (τ₀ lam₀ : ℂ) (hlam : lam₀ ∉ spectrum ℂ A) {κ : ℕ} (hκ : 1 ≤ κ) :
    (perturbMatrix A u v τ₀).charpoly.rootMultiplicity lam₀ = κ ↔
      τ₀ * resolventForm A u v lam₀ = 1 ∧
        (∀ j : ℕ, 1 ≤ j → j < κ → iteratedDeriv j (resolventForm A u v) lam₀ = 0) ∧
        iteratedDeriv κ (resolventForm A u v) lam₀ ≠ 0 := by
  set B := perturbMatrix A u v τ₀
  have hB_ne : B.charpoly ≠ 0 := (Matrix.charpoly_monic B).ne_zero
  let Q : ℂ → ℂ := resolventForm A u v
  let g : ℂ → ℂ := fun z ↦ 1 - τ₀ * Q z
  have hQ : AnalyticAt ℂ Q lam₀ := analyticAt_resolventForm A u v hlam
  have hg : AnalyticAt ℂ g lam₀ := analyticAt_const.sub (analyticAt_const.mul hQ)
  have hev : (fun z ↦ B.charpoly.eval z) =ᶠ[nhds lam₀]
      (fun z ↦ A.charpoly.eval z * g z) := by
    filter_upwards [(isOpen_compl_spectrum A).mem_nhds hlam] with z (hz : z ∉ spectrum ℂ A)
    rw [eval_charpoly_eq_det, det_sub_perturbMatrix_eq A u v τ₀ hz, ← eval_charpoly_eq_det]
  have hA_ne : (fun z : ℂ ↦ A.charpoly.eval z) lam₀ ≠ 0 := by
    intro hroot
    exact hlam ((mem_spectrum_iff_isRoot_charpoly A lam₀).mpr hroot)
  have hA_an : AnalyticAt ℂ (fun z : ℂ ↦ A.charpoly.eval z) lam₀ := by
    simpa using (analyticAt_id (𝕜 := ℂ) (z := lam₀)).aeval_polynomial A.charpoly
  have hA0 : analyticOrderAt (fun z : ℂ ↦ A.charpoly.eval z) lam₀ = 0 :=
    hA_an.analyticOrderAt_eq_zero.mpr hA_ne
  have hord : (B.charpoly.rootMultiplicity lam₀ : ℕ∞) = analyticOrderAt g lam₀ := by
    rw [← analyticOrderAt_polynomial_eval B.charpoly hB_ne lam₀, analyticOrderAt_congr hev]
    change analyticOrderAt ((fun z : ℂ ↦ A.charpoly.eval z) * g) lam₀ = analyticOrderAt g lam₀
    rw [analyticOrderAt_mul hA_an hg, hA0, zero_add]
  have hnat_iff : B.charpoly.rootMultiplicity lam₀ = κ ↔
      (∀ j < κ, iteratedDeriv j g lam₀ = 0) ∧ iteratedDeriv κ g lam₀ ≠ 0 := by
    rw [← Nat.cast_inj (R := ℕ∞), hord, analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hg]
  have hderiv_pos : ∀ j : ℕ, 1 ≤ j →
      iteratedDeriv j g lam₀ = -τ₀ * iteratedDeriv j Q lam₀ := by
    intro j hj
    have hj0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj
    have hsub : iteratedDeriv j (fun z ↦ (1 : ℂ) - τ₀ * Q z) lam₀ =
        iteratedDeriv j (fun _ : ℂ ↦ (1 : ℂ)) lam₀ -
          iteratedDeriv j (fun z ↦ τ₀ * Q z) lam₀ :=
      iteratedDeriv_fun_sub analyticAt_const.contDiffAt (analyticAt_const.mul hQ).contDiffAt
    have hconst : iteratedDeriv j (fun _ : ℂ ↦ (1 : ℂ)) lam₀ = 0 := by
      rw [iteratedDeriv_const, ite_eq_right_iff.mpr fun h ↦ (hj0 h).elim]
    have hmul : iteratedDeriv j (fun z ↦ τ₀ * Q z) lam₀ = τ₀ * iteratedDeriv j Q lam₀ :=
      iteratedDeriv_const_mul τ₀ hQ.contDiffAt
    change iteratedDeriv j (fun z ↦ (1 : ℂ) - τ₀ * Q z) lam₀ = -τ₀ * iteratedDeriv j Q lam₀
    rw [hsub, hconst, hmul]
    ring
  rw [hnat_iff]
  constructor
  · rintro ⟨hz, hnz⟩
    have h0 : τ₀ * Q lam₀ = 1 := by
      have hz0 := hz 0 hκ
      rw [iteratedDeriv_zero] at hz0
      exact sub_eq_zero.mp hz0 |>.symm
    have hτ : τ₀ ≠ 0 := by
      intro h0'
      simp [h0'] at h0
    refine ⟨h0, fun j hj1 hjκ ↦ ?_, ?_⟩
    · have hzj := hz j hjκ
      rw [hderiv_pos j hj1, neg_mul, neg_eq_zero, mul_eq_zero] at hzj
      exact hzj.resolve_left hτ
    · rw [hderiv_pos κ hκ, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, not_or] at hnz
      exact hnz.2
  · rintro ⟨h0, hj, hnz⟩
    have hτ : τ₀ ≠ 0 := by
      intro h0'
      simp [h0'] at h0
    refine ⟨fun j hjκ ↦ ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [iteratedDeriv_zero]
        exact sub_eq_zero.mpr h0.symm
      · rw [hderiv_pos j hj1, hj j hj1 hjκ, mul_zero]
    · rw [hderiv_pos κ hκ, neg_mul, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      exact ⟨hτ, hnz⟩

/-- Every eigenvalue of `perturbMatrix A u v τ₀` outside `spectrum ℂ A` has geometric multiplicity
equal to `1`. -/
theorem finrank_ker_perturbMatrix_eq_one (A : Matrix n n ℂ) (u v : n → ℂ) (τ₀ lam₀ : ℂ)
    (hlam : lam₀ ∉ spectrum ℂ A) (heig : lam₀ ∈ spectrum ℂ (perturbMatrix A u v τ₀)) :
    Module.finrank ℂ
      (LinearMap.ker (Matrix.toLin' (lam₀ • (1 : Matrix n n ℂ) - perturbMatrix A u v τ₀))) = 1 := by
  set M₀ := lam₀ • (1 : Matrix n n ℂ) - A
  set M := lam₀ • (1 : Matrix n n ℂ) - perturbMatrix A u v τ₀
  have hunit₀ : IsUnit M₀ := (isUnit_sub_iff_notMem_spectrum A lam₀).mpr hlam
  have hdet₀ : IsUnit M₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit₀
  have hle : LinearMap.ker (Matrix.toLin' M) ≤ Submodule.span ℂ {M₀⁻¹ *ᵥ u} := by
    intro x hx
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hx
    have hM_mulVec : M *ᵥ x = M₀ *ᵥ x - (τ₀ * dotProduct (star v) x) • u := by
      have hM : M = M₀ - τ₀ • Matrix.vecMulVec u (star v) := by
        simp [M, M₀, perturbMatrix_def, sub_add_eq_sub_sub]
      rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul,
        smul_smul]
    have hM₀x : M₀ *ᵥ x = (τ₀ * dotProduct (star v) x) • u :=
      sub_eq_zero.mp (hM_mulVec ▸ hx)
    have hx_eq : x = (τ₀ * dotProduct (star v) x) • (M₀⁻¹ *ᵥ u) := by
      calc x = (1 : Matrix n n ℂ) *ᵥ x := (Matrix.one_mulVec x).symm
        _ = (M₀⁻¹ * M₀) *ᵥ x := by rw [Matrix.nonsing_inv_mul _ hdet₀]
        _ = M₀⁻¹ *ᵥ (M₀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = M₀⁻¹ *ᵥ ((τ₀ * dotProduct (star v) x) • u) := by rw [hM₀x]
        _ = (τ₀ * dotProduct (star v) x) • (M₀⁻¹ *ᵥ u) := Matrix.mulVec_smul _ _ _
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hspan_le : Module.finrank ℂ (Submodule.span ℂ {M₀⁻¹ *ᵥ u}) ≤ 1 := by
    by_cases hw : M₀⁻¹ *ᵥ u = 0
    · rw [hw, Submodule.span_zero_singleton, finrank_bot]
      exact zero_le_one
    · exact (finrank_span_singleton hw).le
  have hfin_le : Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M)) ≤ 1 :=
    (Submodule.finrank_mono hle).trans hspan_le
  have hnot_unit : ¬ IsUnit M := (isUnit_sub_iff_notMem_spectrum _ lam₀).not.mpr (not_not.mpr heig)
  have hdet_zero : M.det = 0 := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hnot_unit
    exact hnot_unit
  obtain ⟨x, hx_ne, hx_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
  have hfin_pos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.toLin' M)) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    exact ⟨⟨x, LinearMap.mem_ker.mpr (by simpa [Matrix.toLin'_apply] using hx_mul)⟩,
      Subtype.coe_ne_coe.mp hx_ne⟩
  omega

/-! ### 4. Degenerate Case and Degree of `p_{uv}(λ)` -/

/-- If `v* A^j u = 0` for all `0 ≤ j < deg(m_A)`, then `p_{uv}(λ) = 0` and
`spectrum ℂ (A + τ u v*) = spectrum ℂ A` for all `τ ∈ ℂ`. -/
theorem perturbPoly_eq_zero_and_spectrum_eq (A : Matrix n n ℂ) (u v : n → ℂ)
    (hvan : ∀ j : ℕ, j < (minpoly ℂ A).natDegree → dotProduct (star v) ((A ^ j) *ᵥ u) = 0) :
    perturbPoly A u v = 0 ∧ ∀ τ : ℂ, spectrum ℂ (perturbMatrix A u v τ) = spectrum ℂ A := by
  have hp : perturbPoly A u v = 0 := by
    rw [perturbPoly_def]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < (minpoly ℂ A).natDegree :=
      lt_of_lt_of_le (Finset.mem_range.mp hj) (Finset.mem_Icc.mp hk).2
    simp [hvan j hjk]
  refine ⟨hp, fun τ ↦ ?_⟩
  have hchar : (perturbMatrix A u v τ).charpoly = A.charpoly := by
    rw [charpoly_perturbMatrix, hp, mul_zero, sub_zero, ← charpoly_eq_charpolyCofactor_mul_minpoly]
  ext z
  simp [mem_spectrum_iff_isRoot_charpoly, hchar]

private lemma nontrivial_matrix_of_natDegree_minpoly_pos (A : Matrix n n ℂ)
    (hd : 0 < (minpoly ℂ A).natDegree) : Nontrivial (Matrix n n ℂ) := by
  by_contra hnot
  have hsub : Subsingleton (Matrix n n ℂ) := not_nontrivial_iff_subsingleton.mp hnot
  have hmin : minpoly ℂ A = 1 := minpoly.subsingleton ℂ A
  simp [hmin] at hd

/-- If `κ < deg(m_A)` satisfies `v* A^j u = 0` for `j < κ` and `v* A^κ u ≠ 0`, then
`p_{uv}(λ) ≠ 0`, `deg(p_{uv}) = deg(m_A) - κ - 1`, and `leadingCoeff(p_{uv}) = v* A^κ u`. -/
theorem natDegree_perturbPoly_eq (A : Matrix n n ℂ) (u v : n → ℂ) (κ : ℕ)
    (hκ : κ < (minpoly ℂ A).natDegree)
    (hzero : ∀ j : ℕ, j < κ → dotProduct (star v) ((A ^ j) *ᵥ u) = 0)
    (hne : dotProduct (star v) ((A ^ κ) *ᵥ u) ≠ 0) :
    perturbPoly A u v ≠ 0 ∧
      (perturbPoly A u v).natDegree = (minpoly ℂ A).natDegree - κ - 1 ∧
      (perturbPoly A u v).leadingCoeff = dotProduct (star v) ((A ^ κ) *ᵥ u) := by
  set d := (minpoly ℂ A).natDegree
  set m := d - κ - 1
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.zero_le κ) hκ
  have hnontriv : Nontrivial (Matrix n n ℂ) := nontrivial_matrix_of_natDegree_minpoly_pos A hd_pos
  have hmonic : (minpoly ℂ A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A)
  have hcoeff_r : ∀ r : ℕ, (perturbPoly A u v).coeff r =
      ∑ k ∈ Finset.Icc 1 d, ∑ j ∈ Finset.range k,
        if r = k - 1 - j then
          (minpoly ℂ A).coeff k * dotProduct (star v) ((A ^ j) *ᵥ u)
        else 0 := by
    intro r
    rw [perturbPoly_def]
    simp only [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
    rfl
  have hcoeff_gt : ∀ r : ℕ, m < r → (perturbPoly A u v).coeff r = 0 := by
    intro r hr
    rw [hcoeff_r]
    refine Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
    have hjk : j < k := Finset.mem_range.mp hj
    split_ifs with heq
    · by_cases hj_lt : j < κ
      · simp [hzero j hj_lt]
      · omega
    · rfl
  have hcoeff_m : (perturbPoly A u v).coeff m = dotProduct (star v) ((A ^ κ) *ᵥ u) := by
    rw [hcoeff_r]
    have hd_mem : d ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨hd_pos, le_rfl⟩
    have hκ_mem : κ ∈ Finset.range d := Finset.mem_range.mpr hκ
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single κ]
      · have hm_eq : m = d - 1 - κ := by omega
        rw [hm_eq]
        simp only [ite_true]
        rw [← Polynomial.leadingCoeff, hmonic.leadingCoeff, one_mul]
      · intro j hj hj_ne
        have hjd : j < d := Finset.mem_range.mp hj
        split_ifs with heq
        · rcases lt_trichotomy j κ with hj_lt | rfl | hj_gt
          · simp [hzero j hj_lt]
          · exact (hj_ne rfl).elim
          · omega
        · rfl
      · intro hnot
        exact (hnot hκ_mem).elim
    · intro k hk hk_ne
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hkd : k ≤ d := (Finset.mem_Icc.mp hk).2
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      split_ifs with heq
      · by_cases hj_lt : j < κ
        · simp [hzero j hj_lt]
        · omega
      · rfl
    · intro hnot
      exact (hnot hd_mem).elim
  have hne_poly : perturbPoly A u v ≠ 0 := by
    intro hp0
    rw [hp0, coeff_zero] at hcoeff_m
    exact hne hcoeff_m.symm
  have hdeg_le : (perturbPoly A u v).natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hcoeff_gt
  have hdeg_eq : (perturbPoly A u v).natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (hcoeff_m ▸ hne)
  refine ⟨hne_poly, hdeg_eq, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg_eq, hcoeff_m]

end Papers.arxiv_2203_07811
