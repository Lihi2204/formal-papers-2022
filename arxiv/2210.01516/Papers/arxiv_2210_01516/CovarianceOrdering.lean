module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Małgorzata Łazęcka, Bartosz Kołodziejek,
   Jan Mielniczuk, "Analysis of Conditional Randomisation and Permutation schemes with
   application to conditional independence testing", arXiv:2210.01516 (v2),
   https://arxiv.org/abs/2210.01516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2210_01516.Preliminaries
public import Papers.arxiv_2210_01516.SimplexCovariance

/-!
# Asymptotic Covariance Matrices and Loewner Ordering for CP and CR Schemes

This module defines, under standard Lean axioms, the asymptotic covariance matrices for the
Conditional Permutation (CP) and Conditional Randomisation (CR) resampling schemes on discrete
triple distributions `p : PMF (𝒳 × 𝒴 × 𝒵)`, establishes their block factorizations, symmetry,
and unconditional positive semidefiniteness, proves the Loewner covariance ordering
`cpCovMatrix p ≤ crCovMatrix p`, and exhibits a strictness witness on `Fin 2 × Fin 2 × Fin 1`.

## Main declarations

* `Papers.arxiv_2210_01516.cpCovMatrix`: CP asymptotic covariance matrix (`\eqref{perm_ii_2}`),
  together with `cpCovMatrix_eq_block`, `isSymm_cpCovMatrix`, `dotProduct_mulVec_cpCovMatrix`,
  and `posSemidef_cpCovMatrix`.
* `Papers.arxiv_2210_01516.crCovMatrix`: CR asymptotic covariance matrix (Theorem 5), together
  with `crCovMatrix_eq_block`, `isSymm_crCovMatrix`, `dotProduct_mulVec_crCovMatrix`, and
  `posSemidef_crCovMatrix`.
* `Papers.arxiv_2210_01516.crCovMatrix_sub_cpCovMatrix_apply`,
  `Papers.arxiv_2210_01516.dotProduct_mulVec_crCovMatrix_sub_cpCovMatrix`,
  `Papers.arxiv_2210_01516.posSemidef_crCovMatrix_sub_cpCovMatrix`,
  `Papers.arxiv_2210_01516.cpCovMatrix_le_crCovMatrix`: Lemma 12
  establishing `crCovMatrix p - cpCovMatrix p` is positive semidefinite and
  `cpCovMatrix p ≤ crCovMatrix p`.
* `Papers.arxiv_2210_01516.exists_strict_covariance_ordering_witness`: Remark 3 witness on
  `Fin 2 × Fin 2 × Fin 1` showing `cpCovMatrix p < crCovMatrix p` can hold strictly under full
  support and conditional independence.

## Source correspondence

In `Resampling_CMI_revised.tex` (`arXiv:2210.01516v2`):
* Theorem 2 `\eqref{perm_ii_2}` (lines 254–258): `cpCovMatrix`, `cpCovMatrix_eq_block`,
  `isSymm_cpCovMatrix`, `dotProduct_mulVec_cpCovMatrix`, `posSemidef_cpCovMatrix`.
* Theorem 5 `\label{theorem_CR}` (line 351): `crCovMatrix`, `crCovMatrix_eq_block`,
  `isSymm_crCovMatrix`, `dotProduct_mulVec_crCovMatrix`, `posSemidef_crCovMatrix`.
* Remark 3 (lines 354–359) and Appendix Lemma 12 `\label{lemma_matrix_order}` (lines 968–995):
  `crCovMatrix_sub_cpCovMatrix_apply`, `dotProduct_mulVec_crCovMatrix_sub_cpCovMatrix`,
  `posSemidef_crCovMatrix_sub_cpCovMatrix`, `cpCovMatrix_le_crCovMatrix`,
  `exists_strict_covariance_ordering_witness`.
-/

public section

noncomputable section

open Finset Matrix Real
open scoped ENNReal MatrixOrder

namespace Papers.arxiv_2210_01516

private lemma sum_triple_eq_sum_z_sum_xy {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [Fintype 𝒵]
    (f : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    ∑ a : 𝒳 × 𝒴 × 𝒵, f a = ∑ z : 𝒵, ∑ xy : 𝒳 × 𝒴, f (xy.1, xy.2, z) := by
  simp_rw [Fintype.sum_prod_type]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma sum_triple_eq_sum_z_sum_y_sum_x {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴]
    [Fintype 𝒵] (f : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    ∑ a : 𝒳 × 𝒴 × 𝒵, f a = ∑ z : 𝒵, ∑ y : 𝒴, ∑ x : 𝒳, f (x, y, z) := by
  rw [sum_triple_eq_sum_z_sum_xy]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-! ### 1. Conditional Permutation Asymptotic Covariance Matrix -/

section CPCovariance

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]

/-- Asymptotic covariance matrix $\Sigma$ of the centered resampled empirical proportions
$\sqrt{n}(\hat p^*(x, y, z) - \hat p(x \mid z)\hat p(y \mid z)\hat p(z))$ under the Conditional
Permutation (CP) scheme (`\eqref{perm_ii_2}`). -/
def cpCovMatrix (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ :=
  Matrix.of fun a b ↦
    if a.2.2 = b.2.2 then
      marginalZ p a.2.2 *
        (condProbXGivenZ p a.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2 *
            condProbXGivenZ p b.1 a.2.2 * condProbYGivenZ p b.2.1 a.2.2 -
          (if a.1 = b.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
            condProbYGivenZ p a.2.1 a.2.2 * condProbYGivenZ p b.2.1 a.2.2 -
          (if a.2.1 = b.2.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
            condProbXGivenZ p b.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2 +
          (if a.1 = b.1 ∧ a.2.1 = b.2.1 then 1 else 0) *
            condProbXGivenZ p a.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2)
    else 0

/-- Definitional unfolding of `cpCovMatrix`. -/
theorem cpCovMatrix_def (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cpCovMatrix p = Matrix.of fun a b ↦
      if a.2.2 = b.2.2 then
        marginalZ p a.2.2 *
          (condProbXGivenZ p a.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2 *
              condProbXGivenZ p b.1 a.2.2 * condProbYGivenZ p b.2.1 a.2.2 -
            (if a.1 = b.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
              condProbYGivenZ p a.2.1 a.2.2 * condProbYGivenZ p b.2.1 a.2.2 -
            (if a.2.1 = b.2.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
              condProbXGivenZ p b.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2 +
            (if a.1 = b.1 ∧ a.2.1 = b.2.1 then 1 else 0) *
              condProbXGivenZ p a.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2)
      else 0 := by rfl

/-- Entrywise evaluation of `cpCovMatrix`. -/
@[simp, grind =]
theorem cpCovMatrix_apply (p : PMF (𝒳 × 𝒴 × 𝒵)) (a b : 𝒳 × 𝒴 × 𝒵) :
    cpCovMatrix p a b =
      if a.2.2 = b.2.2 then
        marginalZ p a.2.2 *
          (condProbXGivenZ p a.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2 *
              condProbXGivenZ p b.1 a.2.2 * condProbYGivenZ p b.2.1 a.2.2 -
            (if a.1 = b.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
              condProbYGivenZ p a.2.1 a.2.2 * condProbYGivenZ p b.2.1 a.2.2 -
            (if a.2.1 = b.2.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
              condProbXGivenZ p b.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2 +
            (if a.1 = b.1 ∧ a.2.1 = b.2.1 then 1 else 0) *
              condProbXGivenZ p a.1 a.2.2 * condProbYGivenZ p a.2.1 a.2.2)
      else 0 := by rfl

/-- Block-diagonal decomposition of `cpCovMatrix p`: within each stratum `Z = z`, the block is
`marginalZ p z` times the contingency-table hypergeometric covariance `tableHypergeomCov`. -/
theorem cpCovMatrix_eq_block (p : PMF (𝒳 × 𝒴 × 𝒵)) (x x' : 𝒳) (y y' : 𝒴) (z z' : 𝒵) :
    cpCovMatrix p (x, y, z) (x', y', z') =
      if z = z' then
        marginalZ p z *
          tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) (x, y) (x', y')
      else 0 := by
  by_cases hzz : z = z'
  · by_cases hxx : x = x' <;> by_cases hyy : y = y' <;>
      simp only [cpCovMatrix_apply, tableHypergeomCov_apply, hzz, hxx, hyy, ↓reduceIte,
        and_self, and_false, false_and] <;>
      ring
  · simp only [cpCovMatrix_apply, hzz, ↓reduceIte]

/-- `cpCovMatrix p` is symmetric. -/
theorem isSymm_cpCovMatrix (p : PMF (𝒳 × 𝒴 × 𝒵)) : (cpCovMatrix p).IsSymm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp only [Matrix.transpose_apply, cpCovMatrix_eq_block]
  by_cases hzz : z = z'
  · subst hzz
    have hsym := congrFun (congrFun
      (isSymm_tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z)).eq
      (x, y)) (x', y')
    simp only [Matrix.transpose_apply] at hsym
    simp only [↓reduceIte]
    rw [hsym]
  · have hzz' : z' ≠ z := Ne.symm hzz
    simp only [hzz, hzz', ↓reduceIte]

/-- Quadratic-form decomposition of `cpCovMatrix p` across strata `z : 𝒵`. -/
theorem dotProduct_mulVec_cpCovMatrix [Fintype 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (v : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    v ⬝ᵥ (cpCovMatrix p *ᵥ v) =
      ∑ z : 𝒵, marginalZ p z *
        ((fun xy : 𝒳 × 𝒴 ↦ v (xy.1, xy.2, z)) ⬝ᵥ
          (tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) *ᵥ
            (fun xy : 𝒳 × 𝒴 ↦ v (xy.1, xy.2, z)))) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_triple_eq_sum_z_sum_xy]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [sum_triple_eq_sum_z_sum_xy]
  have hinner : ∑ z' : 𝒵, ∑ xy' : 𝒳 × 𝒴,
      cpCovMatrix p (xy.1, xy.2, z) (xy'.1, xy'.2, z') * v (xy'.1, xy'.2, z') =
      ∑ xy' : 𝒳 × 𝒴, marginalZ p z *
        tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) xy xy' *
        v (xy'.1, xy'.2, z) := by
    calc
      ∑ z' : 𝒵, ∑ xy' : 𝒳 × 𝒴,
          cpCovMatrix p (xy.1, xy.2, z) (xy'.1, xy'.2, z') * v (xy'.1, xy'.2, z')
          = ∑ z' : 𝒵, if z = z' then ∑ xy' : 𝒳 × 𝒴, marginalZ p z *
              tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) xy xy' *
              v (xy'.1, xy'.2, z') else 0 := by
            refine Finset.sum_congr rfl fun z' _ ↦ ?_
            by_cases hzz : z = z'
            · simp only [hzz, ↓reduceIte]
              refine Finset.sum_congr rfl fun xy' _ ↦ ?_
              rw [cpCovMatrix_eq_block]
              simp only [↓reduceIte]
            · simp only [hzz, ↓reduceIte]
              exact Finset.sum_eq_zero fun xy' _ ↦ by
                rw [cpCovMatrix_eq_block]
                simp only [hzz, ↓reduceIte, zero_mul]
      _ = ∑ xy' : 𝒳 × 𝒴, marginalZ p z *
            tableHypergeomCov (condProbXGivenZ p · z) (condProbYGivenZ p · z) xy xy' *
            v (xy'.1, xy'.2, z) := by
          simp
  rw [hinner]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun xy' _ ↦ ?_
  ring

/-- `cpCovMatrix p` is unconditionally positive semidefinite for every PMF `p`. -/
theorem posSemidef_cpCovMatrix [Finite 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    (cpCovMatrix p).PosSemidef := by
  let _ : Fintype 𝒵 := Fintype.ofFinite 𝒵
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_iff_isSymm (A := cpCovMatrix p)).mpr (isSymm_cpCovMatrix p),
    fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mulVec_cpCovMatrix]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  by_cases hz : marginalZ p z = 0
  · simp [hz]
  · have hpsd := posSemidef_tableHypergeomCov_of_nonneg
      (fun x ↦ condProbXGivenZ_nonneg p x z) (sum_condProbXGivenZ_of_ne_zero hz)
      (fun y ↦ condProbYGivenZ_nonneg p y z) (sum_condProbYGivenZ_of_ne_zero hz)
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
      (fun xy : 𝒳 × 𝒴 ↦ v (xy.1, xy.2, z))
    simp only [star_trivial] at hquad
    exact mul_nonneg (marginalZ_nonneg p z) hquad

end CPCovariance

/-! ### 2. Conditional Randomisation Asymptotic Covariance Matrix -/

section CRCovariance

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]

/-- Asymptotic covariance matrix $\tilde{\Sigma}$ of the centered resampled empirical proportions
$\sqrt{n}(\hat p^*(x, y, z) - p(x \mid z)\hat p(y \mid z)\hat p(z))$ under the Conditional
Randomisation (CR) scheme (Theorem 5). -/
def crCovMatrix (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    Matrix (𝒳 × 𝒴 × 𝒵) (𝒳 × 𝒴 × 𝒵) ℝ :=
  Matrix.of fun a b ↦
    if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then
      (if a.1 = b.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
          condProbYGivenZ p a.2.1 a.2.2 * marginalZ p a.2.2 -
        condProbXGivenZ p a.1 a.2.2 * condProbXGivenZ p b.1 b.2.2 *
          condProbYGivenZ p a.2.1 a.2.2 * marginalZ p a.2.2
    else 0

/-- Definitional unfolding of `crCovMatrix`. -/
theorem crCovMatrix_def (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    crCovMatrix p = Matrix.of fun a b ↦
      if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then
        (if a.1 = b.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
            condProbYGivenZ p a.2.1 a.2.2 * marginalZ p a.2.2 -
          condProbXGivenZ p a.1 a.2.2 * condProbXGivenZ p b.1 b.2.2 *
            condProbYGivenZ p a.2.1 a.2.2 * marginalZ p a.2.2
      else 0 := by rfl

/-- Entrywise evaluation of `crCovMatrix`. -/
@[simp, grind =]
theorem crCovMatrix_apply (p : PMF (𝒳 × 𝒴 × 𝒵)) (a b : 𝒳 × 𝒴 × 𝒵) :
    crCovMatrix p a b =
      if a.2.1 = b.2.1 ∧ a.2.2 = b.2.2 then
        (if a.1 = b.1 then 1 else 0) * condProbXGivenZ p a.1 a.2.2 *
            condProbYGivenZ p a.2.1 a.2.2 * marginalZ p a.2.2 -
          condProbXGivenZ p a.1 a.2.2 * condProbXGivenZ p b.1 b.2.2 *
            condProbYGivenZ p a.2.1 a.2.2 * marginalZ p a.2.2
      else 0 := by rfl

/-- Block-diagonal decomposition of `crCovMatrix p`: within each `(y, z)` fiber, the block is
`marginalYZ p y z` times `multinomialCenteredCov (condProbXGivenZ p · z)`. -/
theorem crCovMatrix_eq_block (p : PMF (𝒳 × 𝒴 × 𝒵)) (x x' : 𝒳) (y y' : 𝒴) (z z' : 𝒵) :
    crCovMatrix p (x, y, z) (x', y', z') =
      if y = y' ∧ z = z' then
        marginalYZ p y z * multinomialCenteredCov (condProbXGivenZ p · z) x x'
      else 0 := by
  by_cases hyz : y = y' ∧ z = z'
  · rcases hyz with ⟨hy, hz⟩
    rw [← condProbYGivenZ_mul_marginalZ p y z]
    by_cases hxx : x = x' <;>
      simp only [crCovMatrix_apply, multinomialCenteredCov_apply, hy, hz, hxx, ↓reduceIte,
        and_self] <;>
      ring
  · simp only [crCovMatrix_apply, hyz, ↓reduceIte]

/-- `crCovMatrix p` is symmetric. -/
theorem isSymm_crCovMatrix (p : PMF (𝒳 × 𝒴 × 𝒵)) : (crCovMatrix p).IsSymm := by
  ext ⟨x, y, z⟩ ⟨x', y', z'⟩
  simp only [Matrix.transpose_apply, crCovMatrix_eq_block]
  by_cases hyz : y = y' ∧ z = z'
  · rcases hyz with ⟨rfl, rfl⟩
    have hsym := congrFun (congrFun
      (isSymm_multinomialCenteredCov (condProbXGivenZ p · z)).eq x) x'
    simp only [Matrix.transpose_apply] at hsym
    simp only [and_self, ↓reduceIte]
    rw [hsym]
  · have hyz' : ¬ (y' = y ∧ z' = z) := fun h ↦ hyz ⟨h.1.symm, h.2.symm⟩
    simp only [hyz, hyz', ↓reduceIte]

/-- Quadratic-form decomposition of `crCovMatrix p` across `(y, z)` fibers. -/
theorem dotProduct_mulVec_crCovMatrix [Fintype 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (v : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    v ⬝ᵥ (crCovMatrix p *ᵥ v) =
      ∑ z : 𝒵, ∑ y : 𝒴, marginalYZ p y z *
        ((fun x : 𝒳 ↦ v (x, y, z)) ⬝ᵥ
          (multinomialCenteredCov (condProbXGivenZ p · z) *ᵥ (fun x : 𝒳 ↦ v (x, y, z)))) := by
  simp only [dotProduct, Matrix.mulVec]
  rw [sum_triple_eq_sum_z_sum_y_sum_x]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sum_triple_eq_sum_z_sum_y_sum_x]
  have hinner : ∑ z' : 𝒵, ∑ y' : 𝒴, ∑ x' : 𝒳,
      crCovMatrix p (x, y, z) (x', y', z') * v (x', y', z') =
      ∑ x' : 𝒳, marginalYZ p y z *
        multinomialCenteredCov (condProbXGivenZ p · z) x x' * v (x', y, z) := by
    calc
      ∑ z' : 𝒵, ∑ y' : 𝒴, ∑ x' : 𝒳,
          crCovMatrix p (x, y, z) (x', y', z') * v (x', y', z')
          = ∑ z' : 𝒵, if z = z' then ∑ y' : 𝒴, if y = y' then
              ∑ x' : 𝒳, marginalYZ p y z *
                multinomialCenteredCov (condProbXGivenZ p · z) x x' * v (x', y', z')
              else 0 else 0 := by
            refine Finset.sum_congr rfl fun z' _ ↦ ?_
            by_cases hzz : z = z'
            · simp only [hzz, ↓reduceIte]
              refine Finset.sum_congr rfl fun y' _ ↦ ?_
              by_cases hyy : y = y'
              · simp only [hyy, ↓reduceIte]
                refine Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [crCovMatrix_eq_block]
                simp only [and_self, ↓reduceIte]
              · simp only [hyy, ↓reduceIte]
                exact Finset.sum_eq_zero fun x' _ ↦ by
                  rw [crCovMatrix_eq_block]
                  simp only [hyy, false_and, ↓reduceIte, zero_mul]
            · simp only [hzz, ↓reduceIte]
              exact Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun x' _ ↦ by
                rw [crCovMatrix_eq_block]
                simp only [hzz, and_false, ↓reduceIte, zero_mul]
      _ = ∑ x' : 𝒳, marginalYZ p y z *
            multinomialCenteredCov (condProbXGivenZ p · z) x x' * v (x', y, z) := by
          simp
  rw [hinner]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  ring

/-- `crCovMatrix p` is unconditionally positive semidefinite for every PMF `p`. -/
theorem posSemidef_crCovMatrix [Finite 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    (crCovMatrix p).PosSemidef := by
  let _ : Fintype 𝒵 := Fintype.ofFinite 𝒵
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(Matrix.isHermitian_iff_isSymm (A := crCovMatrix p)).mpr (isSymm_crCovMatrix p),
    fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mulVec_crCovMatrix]
  refine Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  by_cases hz : marginalZ p z = 0
  · have hyz0 : marginalYZ p y z = 0 :=
      le_antisymm ((marginalYZ_le_marginalZ p y z).trans_eq hz) (marginalYZ_nonneg p y z)
    simp [hyz0]
  · have hpsd := posSemidef_multinomialCenteredCov
      (fun x ↦ condProbXGivenZ_nonneg p x z) (sum_condProbXGivenZ_of_ne_zero hz)
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (fun x : 𝒳 ↦ v (x, y, z))
    simp only [star_trivial] at hquad
    exact mul_nonneg (marginalYZ_nonneg p y z) hquad

end CRCovariance

/-! ### 3. Covariance Matrix Ordering (Lemma 12) and Remark 3 Strictness Witness -/

section LoewnerOrdering

variable {𝒳 𝒴 𝒵 : Type*} [Fintype 𝒳] [Fintype 𝒴] [DecidableEq 𝒳] [DecidableEq 𝒴] [DecidableEq 𝒵]

/-- Entrywise representation of the covariance difference `crCovMatrix p - cpCovMatrix p`
(Lemma 12). -/
theorem crCovMatrix_sub_cpCovMatrix_apply (p : PMF (𝒳 × 𝒴 × 𝒵))
    (x x' : 𝒳) (y y' : 𝒴) (z z' : 𝒵) :
    (crCovMatrix p - cpCovMatrix p) (x, y, z) (x', y', z') =
      if z = z' then
        marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
          multinomialCenteredCov (condProbXGivenZ p · z) x x'
      else 0 := by
  rw [Matrix.sub_apply, crCovMatrix_eq_block, cpCovMatrix_eq_block]
  by_cases hzz : z = z'
  · rw [← condProbYGivenZ_mul_marginalZ p y z]
    by_cases hyy : y = y' <;> by_cases hxx : x = x' <;>
      simp only [hzz, hyy, hxx, ↓reduceIte, and_self, and_true,
        multinomialCenteredCov_apply, tableHypergeomCov_apply] <;>
      ring
  · simp only [hzz, and_false, ↓reduceIte, sub_self]

/-- Quadratic-form factorization of `crCovMatrix p - cpCovMatrix p`. -/
theorem dotProduct_mulVec_crCovMatrix_sub_cpCovMatrix [Fintype 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵))
    (a : 𝒳 × 𝒴 × 𝒵 → ℝ) :
    a ⬝ᵥ ((crCovMatrix p - cpCovMatrix p) *ᵥ a) =
      ∑ z : 𝒵, marginalZ p z *
        ((fun x : 𝒳 ↦ ∑ y : 𝒴, condProbYGivenZ p y z * a (x, y, z)) ⬝ᵥ
          (multinomialCenteredCov (condProbXGivenZ p · z) *ᵥ
            (fun x : 𝒳 ↦ ∑ y : 𝒴, condProbYGivenZ p y z * a (x, y, z)))) := by
  simp only [dotProduct, Matrix.mulVec]
  simp_rw [sum_triple_eq_sum_z_sum_y_sum_x]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hlhs : ∑ y : 𝒴, ∑ x : 𝒳, a (x, y, z) *
      ∑ z' : 𝒵, ∑ y' : 𝒴, ∑ x' : 𝒳,
        (crCovMatrix p - cpCovMatrix p) (x, y, z) (x', y', z') * a (x', y', z') =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ x' : 𝒳, ∑ y' : 𝒴,
        a (x, y, z) * (marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
          multinomialCenteredCov (condProbXGivenZ p · z) x x') * a (x', y', z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hsum_z' : ∑ z' : 𝒵, ∑ y' : 𝒴, ∑ x' : 𝒳,
        (crCovMatrix p - cpCovMatrix p) (x, y, z) (x', y', z') * a (x', y', z') =
        ∑ x' : 𝒳, ∑ y' : 𝒴,
          (marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
            multinomialCenteredCov (condProbXGivenZ p · z) x x') * a (x', y', z) := by
      calc
        ∑ z' : 𝒵, ∑ y' : 𝒴, ∑ x' : 𝒳,
            (crCovMatrix p - cpCovMatrix p) (x, y, z) (x', y', z') * a (x', y', z')
            = ∑ z' : 𝒵, if z = z' then ∑ y' : 𝒴, ∑ x' : 𝒳,
                (marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
                  multinomialCenteredCov (condProbXGivenZ p · z) x x') * a (x', y', z')
              else 0 := by
              refine Finset.sum_congr rfl fun z' _ ↦ ?_
              by_cases hzz : z = z'
              · simp only [hzz, ↓reduceIte]
                refine Finset.sum_congr rfl fun y' _ ↦ Finset.sum_congr rfl fun x' _ ↦ ?_
                rw [crCovMatrix_sub_cpCovMatrix_apply]
                simp only [↓reduceIte]
              · simp only [hzz, ↓reduceIte]
                exact Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun x' _ ↦ by
                  rw [crCovMatrix_sub_cpCovMatrix_apply]
                  simp only [hzz, ↓reduceIte, zero_mul]
        _ = ∑ y' : 𝒴, ∑ x' : 𝒳,
              (marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
                multinomialCenteredCov (condProbXGivenZ p · z) x x') * a (x', y', z) := by
            simp
        _ = ∑ x' : 𝒳, ∑ y' : 𝒴,
              (marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
                multinomialCenteredCov (condProbXGivenZ p · z) x x') * a (x', y', z) :=
            Finset.sum_comm
    rw [hsum_z', Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ by ring
  have hrhs : marginalZ p z * ∑ x : 𝒳,
      (∑ y : 𝒴, condProbYGivenZ p y z * a (x, y, z)) *
      ∑ x' : 𝒳, multinomialCenteredCov (condProbXGivenZ p · z) x x' *
        (∑ y' : 𝒴, condProbYGivenZ p y' z * a (x', y', z)) =
      ∑ x : 𝒳, ∑ y : 𝒴, ∑ x' : 𝒳, ∑ y' : 𝒴,
        a (x, y, z) * (marginalZ p z * condProbYGivenZ p y z * condProbYGivenZ p y' z *
          multinomialCenteredCov (condProbXGivenZ p · z) x x') * a (x', y', z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_lhs =>
      rw [← mul_assoc]
      arg 1
      rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ ↦ by ring
  exact hlhs.trans hrhs.symm

/-- **Lemma 12**: the difference `crCovMatrix p - cpCovMatrix p` is
unconditionally positive semidefinite. -/
theorem posSemidef_crCovMatrix_sub_cpCovMatrix [Finite 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    (crCovMatrix p - cpCovMatrix p).PosSemidef := by
  let _ : Fintype 𝒵 := Fintype.ofFinite 𝒵
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hsym : (crCovMatrix p - cpCovMatrix p).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, (isSymm_crCovMatrix p).eq,
      (isSymm_cpCovMatrix p).eq]
  refine ⟨(Matrix.isHermitian_iff_isSymm (A := crCovMatrix p - cpCovMatrix p)).mpr hsym,
    fun a ↦ ?_⟩
  simp only [star_trivial]
  rw [dotProduct_mulVec_crCovMatrix_sub_cpCovMatrix]
  refine Finset.sum_nonneg fun z _ ↦ ?_
  by_cases hz : marginalZ p z = 0
  · simp [hz]
  · have hpsd := posSemidef_multinomialCenteredCov
      (fun x ↦ condProbXGivenZ_nonneg p x z) (sum_condProbXGivenZ_of_ne_zero hz)
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2
      (fun x : 𝒳 ↦ ∑ y : 𝒴, condProbYGivenZ p y z * a (x, y, z))
    simp only [star_trivial] at hquad
    exact mul_nonneg (marginalZ_nonneg p z) hquad

/-- Loewner ordering of asymptotic covariance matrices (Remark 3 and Lemma 12):
`cpCovMatrix p ≤ crCovMatrix p`. -/
theorem cpCovMatrix_le_crCovMatrix [Finite 𝒵] (p : PMF (𝒳 × 𝒴 × 𝒵)) :
    cpCovMatrix p ≤ crCovMatrix p :=
  Matrix.le_iff.mpr (posSemidef_crCovMatrix_sub_cpCovMatrix p)

/-- **Remark 3 strictness witness**: on the binary triple `Fin 2 × Fin 2 × Fin 1`, the uniform
distribution `PMF.ofFintype (fun _ ↦ (4 : ℝ≥0∞)⁻¹)` has full support and satisfies conditional
independence `IsCondIndepPMF p`, yet for `v (x, y, z) = if x = 0 then 1 else 0`,
`v ⬝ᵥ (cpCovMatrix p *ᵥ v) = 0` while `v ⬝ᵥ (crCovMatrix p *ᵥ v) = 1 / 4`, witnessing
`cpCovMatrix p ≠ crCovMatrix p`, `¬ (cpCovMatrix p - crCovMatrix p).PosSemidef`, and
`cpCovMatrix p < crCovMatrix p`. -/
theorem exists_strict_covariance_ordering_witness :
    ∃ (p : PMF (Fin 2 × Fin 2 × Fin 1)) (v : Fin 2 × Fin 2 × Fin 1 → ℝ),
      (∀ w, 0 < p w) ∧ IsCondIndepPMF p ∧
        v ⬝ᵥ (cpCovMatrix p *ᵥ v) = 0 ∧
        v ⬝ᵥ (crCovMatrix p *ᵥ v) = 1 / 4 ∧
        cpCovMatrix p ≠ crCovMatrix p ∧
        ¬ (cpCovMatrix p - crCovMatrix p).PosSemidef ∧
        cpCovMatrix p < crCovMatrix p := by
  let p : PMF (Fin 2 × Fin 2 × Fin 1) :=
    PMF.ofFintype (fun _ ↦ (4 : ℝ≥0∞)⁻¹) (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Nat.reduceMul, nsmul_eq_mul, Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num))
  let v : Fin 2 × Fin 2 × Fin 1 → ℝ := fun w ↦ if w.1 = 0 then 1 else 0
  have hp_pos : ∀ w, 0 < p w := by
    intro w
    simp [p]
  have hjoint : ∀ x y z, jointProb p x y z = 1 / 4 := by
    intro x y z
    simp [p, jointProb_def]
  have hmargZ : ∀ z, marginalZ p z = 1 := by
    intro z
    simp [marginalZ_def, hjoint]
    norm_num
  have hmargXZ : ∀ x z, marginalXZ p x z = 1 / 2 := by
    intro x z
    simp [marginalXZ_def, hjoint]
    norm_num
  have hmargYZ : ∀ y z, marginalYZ p y z = 1 / 2 := by
    intro y z
    simp [marginalYZ_def, hjoint]
    norm_num
  have hcondX : ∀ x z, condProbXGivenZ p x z = 1 / 2 := by
    intro x z
    simp [condProbXGivenZ_def, hmargXZ, hmargZ]
  have hcondY : ∀ y z, condProbYGivenZ p y z = 1 / 2 := by
    intro y z
    simp [condProbYGivenZ_def, hmargYZ, hmargZ]
  have hci : IsCondIndepPMF p := by
    rw [isCondIndepPMF_iff]
    intro x y z
    have h1 := hjoint x y z
    have h2 := hmargZ z
    have h3 := hmargXZ x z
    have h4 := hmargYZ y z
    simp only [← jointProb_def, ← marginalXZ_def, ← marginalYZ_def, sum_marginalXZ_eq_marginalZ]
    rw [h1, h2, h3, h4]
    norm_num
  have hv_cp : v ⬝ᵥ (cpCovMatrix p *ᵥ v) = 0 := by
    rw [dotProduct_mulVec_cpCovMatrix]
    simp [dotProduct, Matrix.mulVec, tableHypergeomCov_apply, hmargZ, hcondX, hcondY, v,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hv_cr : v ⬝ᵥ (crCovMatrix p *ᵥ v) = 1 / 4 := by
    rw [dotProduct_mulVec_crCovMatrix]
    simp [dotProduct, Matrix.mulVec, multinomialCenteredCov_apply, hmargYZ, hcondX, v]
    norm_num
  have hnpsd : ¬ (cpCovMatrix p - crCovMatrix p).PosSemidef := by
    intro hpsd
    have hnn := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 v
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hv_cp, hv_cr] at hnn
    linarith
  have hne : cpCovMatrix p ≠ crCovMatrix p := by
    intro heq
    apply hnpsd
    rw [heq, sub_self]
    exact Matrix.PosSemidef.zero
  have hlt : cpCovMatrix p < crCovMatrix p := by
    rw [lt_iff_le_not_ge]
    refine ⟨cpCovMatrix_le_crCovMatrix p, fun hge ↦ hnpsd ?_⟩
    exact Matrix.le_iff.mp hge
  exact ⟨p, v, hp_pos, hci, hv_cp, hv_cr, hne, hnpsd, hlt⟩

end LoewnerOrdering

end Papers.arxiv_2210_01516

end
