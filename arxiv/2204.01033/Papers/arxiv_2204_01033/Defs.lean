module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shun Xu, "Two iterative formulas of largest and smallest singular value of nonsingular matrices",
arXiv:2204.01033, https://arxiv.org/abs/2204.01033. Original paper copyright (c) 2022 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Foundational Definitions and Spectral Identities for Singular Value Bounds and Iterations

Foundational definitions, Frobenius and singular value identities, and concrete benchmark witnesses
for Shun Xu, *Two iterative formulas of largest and smallest singular value of nonsingular
matrices* (`arXiv:2204.01033`, `document.tex`).

## Main declarations

- Classical lower bounds and equation solution set: `yuGuBound`, `zouBound`, `linXieSolutionSet`,
  `linXieBound`, together with `_def`, `_nonneg`, `_sq`, and `mem_linXieSolutionSet_iff` API
  lemmas.
- Iterative sequences for the smallest and largest singular values: `smallestSVStep`,
  `smallestSVIter`, `largestSVStep`, `largestSVIter`, together with `_def`, `_nonneg`, `_zero`, and
  `_succ` API lemmas.
- Frobenius and spectral identities on `Matrix (Fin n) (Fin n) ℂ`:
  - `frobenius_norm_sq_eq_re_trace_conjTranspose_mul`:
    $\|A\|_F^2 = \mathrm{Re}\,\mathrm{tr}(A^H A)$.
  - `frobenius_norm_sq_eq_sum_sq_singularValues`:
    $\|A\|_F^2 = \sum_i \sigma_i(A)^2$.
  - `prod_singularValues_eq_norm_det_complex`: $\prod_i \sigma_i(A) = |\det A|$.
  - `isUnit_iff_forall_singularValues_pos_complex`, `singularValues_pos_of_isUnit`:
    nonsingularity equivalence and positivity of singular values.
  - `norm_det_smul_one_sub_conjTranspose_mul_self`,
    `det_smul_one_sub_conjTranspose_mul_self_eq_zero_iff`,
    `singularValues_last_le_of_det_smul_one_sub_eq_zero`: characteristic determinant
    factorization $|\det(t I_n - A^H A)| = \prod_i |t - \sigma_i(A)^2|$ and eigenvalue bounds.
  - `yuGuBound_sq_le_frobenius_norm_sq`: upper bound `yuGuBound A ^ 2 ≤ ‖A‖ ^ 2`.
- Concrete benchmark witnesses: `witnessMatrix2` (non-diagonal `2 × 2` complex matrix) and
  `witnessMatrix3` (diagonal `3 × 3` matrix with distinct singular values), along with verified
  determinant, Frobenius norm, bound, solution-set, and iteration-step theorems.

## Source correspondence

- `document.tex`, lines 38–76: Frobenius norm identities, Yu–Gu
  lower bound $l$, Zou lower bound $l_0$, and Lin–Xie lower bound $a$.
- `document.tex`, lines 139–145, 206–216: iterative step and
  sequence for the smallest singular value.
- `document.tex`, lines 228–234, 296–300: iterative step and
  sequence for the largest singular value.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_01033

open Matrix
open scoped Matrix.Norms.Frobenius

section BoundsAndIterations

variable {n : ℕ}

/-- Yu–Gu lower bound for the smallest singular value of an $n \times n$ complex matrix $A$:
$|\det A| \left(\frac{n - 1}{\|A\|_F^2}\right)^{(n - 1)/2}$. -/
def yuGuBound (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖A.det‖ * (((n : ℝ) - 1) / ‖A‖ ^ 2) ^ (((n : ℝ) - 1) / 2)

/-- Definitional formula for `yuGuBound`. -/
theorem yuGuBound_def (A : Matrix (Fin n) (Fin n) ℂ) :
    yuGuBound A = ‖A.det‖ * (((n : ℝ) - 1) / ‖A‖ ^ 2) ^ (((n : ℝ) - 1) / 2) := by
  rfl

/-- `yuGuBound` is always nonnegative. -/
theorem yuGuBound_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ yuGuBound A := by
  rw [yuGuBound_def]
  rcases eq_or_ne n 0 with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim A 0
    simp [hA0]
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg hn1 (sq_nonneg _)) _)

private lemma mul_rpow_half_sq {a b : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n) :
    (a * b ^ (((n : ℝ) - 1) / 2)) ^ 2 = a ^ 2 * b ^ (n - 1) := by
  rw [mul_pow]
  congr 1
  rw [← Real.rpow_natCast (b ^ _), ← Real.rpow_mul hb]
  have hexp : (((n : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]
    norm_num
  rw [hexp, Real.rpow_natCast]

/-- Squared formula for `yuGuBound` when `1 ≤ n`. -/
theorem yuGuBound_sq (A : Matrix (Fin n) (Fin n) ℂ) (hn : 1 ≤ n) :
    yuGuBound A ^ 2 = ‖A.det‖ ^ 2 * (((n : ℝ) - 1) / ‖A‖ ^ 2) ^ (n - 1) := by
  rw [yuGuBound_def]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_rpow_half_sq (div_nonneg hn1 (sq_nonneg _)) hn

/-- Zou lower bound for the smallest singular value of an $n \times n$ complex matrix $A$:
$|\det A| \left(\frac{n - 1}{\|A\|_F^2 - l^2}\right)^{(n - 1)/2}$, where $l$ is `yuGuBound A`. -/
def zouBound (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ‖A.det‖ * (((n : ℝ) - 1) / (‖A‖ ^ 2 - yuGuBound A ^ 2)) ^ (((n : ℝ) - 1) / 2)

/-- Definitional formula for `zouBound`. -/
theorem zouBound_def (A : Matrix (Fin n) (Fin n) ℂ) :
    zouBound A =
      ‖A.det‖ * (((n : ℝ) - 1) / (‖A‖ ^ 2 - yuGuBound A ^ 2)) ^ (((n : ℝ) - 1) / 2) := by
  rfl

/-- Squared formula for `zouBound` when `1 ≤ n` and `0 ≤ ‖A‖ ^ 2 - yuGuBound A ^ 2`. -/
theorem zouBound_sq (A : Matrix (Fin n) (Fin n) ℂ) (hn : 1 ≤ n)
    (h : 0 ≤ ‖A‖ ^ 2 - yuGuBound A ^ 2) :
    zouBound A ^ 2 =
      ‖A.det‖ ^ 2 * (((n : ℝ) - 1) / (‖A‖ ^ 2 - yuGuBound A ^ 2)) ^ (n - 1) := by
  rw [zouBound_def]
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact mul_rpow_half_sq (div_nonneg hn1 h) hn

/-- Solution set of positive reals satisfying the Lin–Xie equation
$x^2 (\|A\|_F^2 - x^2)^{n - 1} = |\det A|^2 (n - 1)^{n - 1}$. -/
def linXieSolutionSet (A : Matrix (Fin n) (Fin n) ℂ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ x ^ 2 * (‖A‖ ^ 2 - x ^ 2) ^ (n - 1) = ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1)}

/-- Definitional formula for `linXieSolutionSet`. -/
theorem linXieSolutionSet_def (A : Matrix (Fin n) (Fin n) ℂ) :
    linXieSolutionSet A =
      {x : ℝ |
        0 < x ∧ x ^ 2 * (‖A‖ ^ 2 - x ^ 2) ^ (n - 1) = ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1)} := by
  rfl

@[simp, grind =]
theorem mem_linXieSolutionSet_iff (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    x ∈ linXieSolutionSet A ↔
      0 < x ∧ x ^ 2 * (‖A‖ ^ 2 - x ^ 2) ^ (n - 1) = ‖A.det‖ ^ 2 * ((n : ℝ) - 1) ^ (n - 1) := by
  exact Iff.rfl

/-- Lin–Xie lower bound for the smallest singular value of $A$, defined as the infimum of
`linXieSolutionSet A`. -/
def linXieBound (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  sInf (linXieSolutionSet A)

/-- Definitional formula for `linXieBound`. -/
theorem linXieBound_def (A : Matrix (Fin n) (Fin n) ℂ) :
    linXieBound A = sInf (linXieSolutionSet A) := by
  rfl

/-- `linXieBound` is always nonnegative. -/
theorem linXieBound_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ linXieBound A := by
  rw [linXieBound_def]
  exact Real.sInf_nonneg fun x hx => hx.1.le

/-- One iteration step of the increasing formula converging to the smallest singular value of
$A$. -/
def smallestSVStep (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 +
    ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
      (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2)) ^ (n - 1))

/-- Definitional formula for `smallestSVStep`. -/
theorem smallestSVStep_def (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    smallestSVStep A x = Real.sqrt (x ^ 2 +
      ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (‖A‖ ^ 2 - ((n : ℝ) - 1) * x ^ 2)) ^ (n - 1)) := by
  rfl

/-- `smallestSVStep` is always nonnegative. -/
theorem smallestSVStep_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    0 ≤ smallestSVStep A x :=
  Real.sqrt_nonneg _

/-- Iterative sequence starting at `a₁` obtained by repeatedly applying
`smallestSVStep A`. -/
def smallestSVIter (A : Matrix (Fin n) (Fin n) ℂ) (a₁ : ℝ) : ℕ → ℝ
  | 0 => a₁
  | k + 1 => smallestSVStep A (smallestSVIter A a₁ k)

@[simp, grind =]
theorem smallestSVIter_zero (A : Matrix (Fin n) (Fin n) ℂ) (a₁ : ℝ) :
    smallestSVIter A a₁ 0 = a₁ := by
  rfl

@[simp, grind =]
theorem smallestSVIter_succ (A : Matrix (Fin n) (Fin n) ℂ) (a₁ : ℝ) (k : ℕ) :
    smallestSVIter A a₁ (k + 1) = smallestSVStep A (smallestSVIter A a₁ k) := by
  rfl

/-- Every term of `smallestSVIter A a₁` is nonnegative when `0 ≤ a₁`. -/
theorem smallestSVIter_nonneg (A : Matrix (Fin n) (Fin n) ℂ) {a₁ : ℝ} (ha₁ : 0 ≤ a₁) (k : ℕ) :
    0 ≤ smallestSVIter A a₁ k := by
  cases k with
  | zero => exact ha₁
  | succ m => exact smallestSVStep_nonneg A _

/-- One iteration step of the decreasing formula converging to the largest singular value of
$A$. -/
def largestSVStep (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) : ℝ :=
  Real.sqrt (x ^ 2 -
    ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
      (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1))

/-- Definitional formula for `largestSVStep`. -/
theorem largestSVStep_def (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    largestSVStep A x = Real.sqrt (x ^ 2 -
      ‖(((x ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ *
        (((n : ℝ) - 1) / (((n : ℝ) + 1) * x ^ 2 - ‖A‖ ^ 2)) ^ (n - 1)) := by
  rfl

/-- `largestSVStep` is always nonnegative. -/
theorem largestSVStep_nonneg (A : Matrix (Fin n) (Fin n) ℂ) (x : ℝ) :
    0 ≤ largestSVStep A x :=
  Real.sqrt_nonneg _

/-- Iterative sequence starting at `a₁` obtained by repeatedly applying
`largestSVStep A`. -/
def largestSVIter (A : Matrix (Fin n) (Fin n) ℂ) (a₁ : ℝ) : ℕ → ℝ
  | 0 => a₁
  | k + 1 => largestSVStep A (largestSVIter A a₁ k)

@[simp, grind =]
theorem largestSVIter_zero (A : Matrix (Fin n) (Fin n) ℂ) (a₁ : ℝ) :
    largestSVIter A a₁ 0 = a₁ := by
  rfl

@[simp, grind =]
theorem largestSVIter_succ (A : Matrix (Fin n) (Fin n) ℂ) (a₁ : ℝ) (k : ℕ) :
    largestSVIter A a₁ (k + 1) = largestSVStep A (largestSVIter A a₁ k) := by
  rfl

/-- Every term of `largestSVIter A a₁` is nonnegative when `0 ≤ a₁`. -/
theorem largestSVIter_nonneg (A : Matrix (Fin n) (Fin n) ℂ) {a₁ : ℝ} (ha₁ : 0 ≤ a₁) (k : ℕ) :
    0 ≤ largestSVIter A a₁ k := by
  cases k with
  | zero => exact ha₁
  | succ m => exact largestSVStep_nonneg A _

end BoundsAndIterations

section SpectralAndFrobenius

variable {n : ℕ}

/-- The squared Frobenius norm of an $n \times n$ complex matrix $A$ equals
$\mathrm{Re}\,\mathrm{tr}(A^H A)$. -/
theorem frobenius_norm_sq_eq_re_trace_conjTranspose_mul (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = (Aᴴ * A).trace.re := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) A, frobenius_inner_eq_trace_conjTranspose_mul]
  rfl

/-- The squared Frobenius norm of an $n \times n$ complex matrix $A$ equals the sum of the
squares of its singular values. -/
theorem frobenius_norm_sq_eq_sum_sq_singularValues (A : Matrix (Fin n) (Fin n) ℂ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, A.toEuclideanLin.singularValues i ^ 2 := by
  let b := EuclideanSpace.basisFun (Fin n) ℂ
  have hmat : A.toEuclideanLin.toMatrix b.toBasis b.toBasis = A := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin b.toBasis b.toBasis A
  have hnorm : ‖A‖ =
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ (EuclideanSpace ℂ (Fin n))
        (EuclideanSpace ℂ (Fin n)) A.toEuclideanLin := by
    conv_lhs => rw [← hmat]
    exact LinearMap.frobenius_norm_toMatrix A.toEuclideanLin b b
  rw [hnorm, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues]
  exact Fintype.sum_equiv (finCongr finrank_euclideanSpace_fin) _ _ (fun i => by simp)

/-- The product of the singular values of an $n \times n$ complex matrix $A$ equals $|\det A|$. -/
theorem prod_singularValues_eq_norm_det_complex (A : Matrix (Fin n) (Fin n) ℂ) :
    ∏ i : Fin n, A.toEuclideanLin.singularValues i = ‖A.det‖ := by
  have hdet : LinearMap.normDet A.toEuclideanLin = ‖A.det‖ := by
    rw [LinearMap.normDet_eq_norm_det]
    congr 1
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin n) ℂ).toBasis A
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  rw [← hdet, LinearMap.normDet_eq_prod_singularValues, hcard, ← Fin.prod_univ_eq_prod_range]

/-- An $n \times n$ complex matrix is nonsingular (`IsUnit`) if and only if all of its $n$
singular values are strictly positive. -/
theorem isUnit_iff_forall_singularValues_pos_complex (A : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit A ↔ ∀ i : Fin n, 0 < A.toEuclideanLin.singularValues i := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← norm_ne_zero_iff,
    ← prod_singularValues_eq_norm_det_complex, Finset.prod_ne_zero_iff]
  simp [LinearMap.singularValues_pos_iff_ne_zero]

/-- All $n$ singular values of a nonsingular complex matrix are strictly positive. -/
theorem singularValues_pos_of_isUnit {A : Matrix (Fin n) (Fin n) ℂ} (hA : IsUnit A) (i : Fin n) :
    0 < A.toEuclideanLin.singularValues i :=
  (isUnit_iff_forall_singularValues_pos_complex A).mp hA i

private lemma toEuclideanLin_conjTranspose_mul_self (A : Matrix (Fin n) (Fin n) ℂ) :
    (Aᴴ * A).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin := by
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  exact Matrix.toLpLin_mul_same 2 Aᴴ A

/-- The modulus of the characteristic determinant $|\det(t I_n - A^H A)|$ for real $t$ equals
$\prod_{i=0}^{n-1} |t - \sigma_i(A)^2|$. -/
theorem norm_det_smul_one_sub_conjTranspose_mul_self (A : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    ‖((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det‖ =
      ∏ i : Fin n, |t - A.toEuclideanLin.singularValues i ^ 2| := by
  have hscalar : (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) (t : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  have hH : (Aᴴ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  rw [hscalar, ← Matrix.eval_charpoly (Aᴴ * A) (t : ℂ), hH.charpoly_eq,
    Polynomial.eval_prod, norm_prod]
  trans ∏ i : Fin n, |t - hH.eigenvalues i|
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    change ‖(t : ℂ) - ((hH.eigenvalues i : ℝ) : ℂ)‖ = |t - hH.eigenvalues i|
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let e₁ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  have heig : ∀ i : Fin n, hH.eigenvalues i = hH.eigenvalues₀ (e₁ i) := fun _ => rfl
  simp_rw [heig]
  rw [Fintype.prod_equiv e₁ _ (fun j => |t - hH.eigenvalues₀ j|) (fun _ => rfl)]
  have hlin := toEuclideanLin_conjTranspose_mul_self A
  have heig_eq :
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hH).eigenvalues finrank_euclideanSpace =
        A.toEuclideanLin.isSymmetric_adjoint_comp_self.eigenvalues finrank_euclideanSpace := by
    rw [LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, hlin]
  have hsq : ∀ j : Fin (Fintype.card (Fin n)),
      hH.eigenvalues₀ j = A.toEuclideanLin.singularValues j ^ 2 := by
    intro j
    rw [Matrix.IsHermitian.eigenvalues₀, heig_eq,
      ← LinearMap.sq_singularValues_fin A.toEuclideanLin finrank_euclideanSpace j]
  simp_rw [hsq]
  let e₂ : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  exact Fintype.prod_equiv e₂ _ (fun i => |t - A.toEuclideanLin.singularValues i ^ 2|)
    (fun j => by simp [e₂])

/-- For real $t$, $\det(t I_n - A^H A) = 0$ if and only if $t = \sigma_i(A)^2$ for some
$i \in \mathrm{Fin}\,n$. -/
theorem det_smul_one_sub_conjTranspose_mul_self_eq_zero_iff (A : Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) :
    ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det = 0 ↔
      ∃ i : Fin n, t = A.toEuclideanLin.singularValues i ^ 2 := by
  rw [← norm_eq_zero, norm_det_smul_one_sub_conjTranspose_mul_self,
    Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

/-- If $0 < n$ and $\det(t I_n - A^H A) = 0$ for real $t$, then $t$ lies between the smallest
squared singular value $\sigma_{n-1}(A)^2$ and the largest squared singular value
$\sigma_0(A)^2$. -/
theorem singularValues_last_le_of_det_smul_one_sub_eq_zero {A : Matrix (Fin n) (Fin n) ℂ}
    (hn : 0 < n) {t : ℝ}
    (ht : ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - Aᴴ * A).det = 0) :
    A.toEuclideanLin.singularValues (n - 1) ^ 2 ≤ t ∧
      t ≤ A.toEuclideanLin.singularValues 0 ^ 2 := by
  obtain ⟨i, rfl⟩ := (det_smul_one_sub_conjTranspose_mul_self_eq_zero_iff A t).mp ht
  have hle_last : i.1 ≤ n - 1 := by
    refine Nat.le_of_lt_succ ?_
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
    exact i.isLt
  have h_last : A.toEuclideanLin.singularValues (n - 1) ≤ A.toEuclideanLin.singularValues i :=
    A.toEuclideanLin.singularValues_antitone hle_last
  have h_zero : A.toEuclideanLin.singularValues i ≤ A.toEuclideanLin.singularValues 0 :=
    A.toEuclideanLin.singularValues_antitone (Nat.zero_le i.1)
  have hnn_last : 0 ≤ A.toEuclideanLin.singularValues (n - 1) :=
    A.toEuclideanLin.singularValues_nonneg _
  have hnn_i : 0 ≤ A.toEuclideanLin.singularValues i :=
    A.toEuclideanLin.singularValues_nonneg _
  exact ⟨sq_le_sq' (by linarith) h_last, sq_le_sq' (by linarith) h_zero⟩

/-- The square of `yuGuBound A` never exceeds `‖A‖ ^ 2`. -/
theorem yuGuBound_sq_le_frobenius_norm_sq (A : Matrix (Fin n) (Fin n) ℂ) :
    yuGuBound A ^ 2 ≤ ‖A‖ ^ 2 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    have hA0 : A = 0 := Subsingleton.elim A 0
    simp [yuGuBound_def, hA0]
  · rw [yuGuBound_sq A le_rfl, pow_zero, mul_one,
      ← prod_singularValues_eq_norm_det_complex, frobenius_norm_sq_eq_sum_sq_singularValues]
    simp
  · by_cases hA : ‖A‖ = 0
    · rw [yuGuBound_sq A (by omega), hA]
      have hn1 : n - 1 ≠ 0 := by omega
      simp [zero_pow hn1]
    · have hA_pos : 0 < ‖A‖ ^ 2 := sq_pos_of_ne_zero hA
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      let σ : Fin n → ℝ := fun i => A.toEuclideanLin.singularValues i
      have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
        (fun _ : Fin n => (n : ℝ)⁻¹) (fun i => σ i ^ 2)
        (fun _ _ => by positivity)
        (by simp [hn_pos.ne'])
        (fun _ _ => sq_nonneg _)
      have hsum : ∑ i : Fin n, (n : ℝ)⁻¹ * σ i ^ 2 = ‖A‖ ^ 2 / n := by
        rw [← Finset.mul_sum, ← frobenius_norm_sq_eq_sum_sq_singularValues,
          div_eq_inv_mul]
      rw [hsum] at hamgm
      have hpow : (∏ i : Fin n, (σ i ^ 2) ^ (n : ℝ)⁻¹) ^ n ≤ (‖A‖ ^ 2 / n) ^ n :=
        pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _) hamgm n
      have hlhs : (∏ i : Fin n, (σ i ^ 2) ^ (n : ℝ)⁻¹) ^ n = ‖A.det‖ ^ 2 := by
        rw [← Finset.prod_pow]
        have hterm : ∀ i : Fin n, ((σ i ^ 2) ^ (n : ℝ)⁻¹) ^ n = σ i ^ 2 := by
          intro i
          rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (sq_nonneg _),
            inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
        simp_rw [hterm, Finset.prod_pow]
        dsimp only [σ]
        rw [← prod_singularValues_eq_norm_det_complex]
      rw [hlhs] at hpow
      rw [yuGuBound_sq A (by omega)]
      have hpos_ratio : 0 ≤ ((n : ℝ) - 1) / ‖A‖ ^ 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact div_nonneg (by linarith) (sq_nonneg _)
      have hpow_n : (‖A‖ ^ 2 / n) ^ n = (‖A‖ ^ 2 / n) * (‖A‖ ^ 2 / n) ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have hratio_nonneg : 0 ≤ ((n : ℝ) - 1) / n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact div_nonneg (by linarith) hn_pos.le
      have hratio_le_one : ((n : ℝ) - 1) / n ≤ 1 :=
        div_le_one_of_le₀ (by linarith) hn_pos.le
      calc
        ‖A.det‖ ^ 2 * (((n : ℝ) - 1) / ‖A‖ ^ 2) ^ (n - 1)
          ≤ (‖A‖ ^ 2 / n) ^ n * (((n : ℝ) - 1) / ‖A‖ ^ 2) ^ (n - 1) :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg hpos_ratio _)
        _ = (‖A‖ ^ 2 / n) * (((n : ℝ) - 1) / n) ^ (n - 1) := by
            rw [hpow_n, mul_assoc, ← mul_pow]
            congr 1
            have : (‖A‖ ^ 2 / n) * (((n : ℝ) - 1) / ‖A‖ ^ 2) = ((n : ℝ) - 1) / n := by
              field_simp [hA, hn_pos.ne']
            rw [this]
        _ ≤ (‖A‖ ^ 2 / n) * 1 := by
            exact mul_le_mul_of_nonneg_left (pow_le_one₀ hratio_nonneg hratio_le_one)
              (div_nonneg hA_pos.le hn_pos.le)
        _ ≤ ‖A‖ ^ 2 := by
            have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
            rw [mul_one]
            exact div_le_self hA_pos.le this

/-- `zouBound` is always nonnegative. -/
theorem zouBound_nonneg (A : Matrix (Fin n) (Fin n) ℂ) : 0 ≤ zouBound A := by
  rw [zouBound_def]
  rcases eq_or_ne n 0 with rfl | hn
  · have hA0 : A = 0 := Subsingleton.elim A 0
    simp [yuGuBound_def, hA0]
  · have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      linarith
    have hsub : 0 ≤ ‖A‖ ^ 2 - yuGuBound A ^ 2 :=
      sub_nonneg.mpr (yuGuBound_sq_le_frobenius_norm_sq A)
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg hn1 hsub) _)

end SpectralAndFrobenius

section Witnesses

/-- Non-diagonal `2 × 2` complex benchmark matrix with entries `[[2, I], [0, 1]]`. -/
def witnessMatrix2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 =>
    if i = 0 ∧ j = 0 then (2 : ℂ)
    else if i = 0 ∧ j = 1 then Complex.I
    else if i = 1 ∧ j = 1 then 1
    else 0

/-- `witnessMatrix2` has determinant `2`, so `‖witnessMatrix2.det‖ = 2` and it is
nonsingular. -/
theorem witnessMatrix2_det_and_isUnit :
    ‖witnessMatrix2.det‖ = 2 ∧ IsUnit witnessMatrix2 := by
  have hdet : witnessMatrix2.det = 2 := by
    simp [witnessMatrix2, Matrix.det_fin_two]
  refine ⟨by simp [hdet], (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [hdet]
  norm_num

/-- `witnessMatrix2` has squared Frobenius norm `6` and `0 < yuGuBound witnessMatrix2`. -/
theorem witnessMatrix2_frobenius_and_yuGuBound :
    ‖witnessMatrix2‖ ^ 2 = 6 ∧ 0 < yuGuBound witnessMatrix2 := by
  have hsq : ‖witnessMatrix2‖ ^ 2 = 6 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp [Fin.sum_univ_two, witnessMatrix2, Complex.normSq_I]
    norm_num
  have hdet : ‖witnessMatrix2.det‖ = 2 := witnessMatrix2_det_and_isUnit.1
  have hyu : 0 < yuGuBound witnessMatrix2 := by
    rw [yuGuBound_def, hdet, hsq]
    positivity
  exact ⟨hsq, hyu⟩

/-- All singular values of `witnessMatrix2` are strictly positive. -/
theorem witnessMatrix2_singularValues_pos (i : Fin 2) :
    0 < witnessMatrix2.toEuclideanLin.singularValues i :=
  singularValues_pos_of_isUnit witnessMatrix2_det_and_isUnit.2 i

/-- `witnessMatrix2` satisfies `0 < zouBound witnessMatrix2`, admits an explicit element in
`linXieSolutionSet witnessMatrix2`, and evaluates `largestSVStep` explicitly at `‖witnessMatrix2‖`.
-/
theorem witnessMatrix2_zouBound_linXie_and_largestSVStep :
    0 < zouBound witnessMatrix2 ∧
      Real.sqrt (3 - Real.sqrt 5) ∈ linXieSolutionSet witnessMatrix2 ∧
      largestSVStep witnessMatrix2 ‖witnessMatrix2‖ = Real.sqrt (17 / 3) := by
  obtain ⟨hsq, _⟩ := witnessMatrix2_frobenius_and_yuGuBound
  have hdet : ‖witnessMatrix2.det‖ = 2 := witnessMatrix2_det_and_isUnit.1
  have hyu_sq : yuGuBound witnessMatrix2 ^ 2 = 2 / 3 := by
    rw [yuGuBound_sq witnessMatrix2 (by omega), hdet, hsq]
    norm_num
  have hzou : 0 < zouBound witnessMatrix2 := by
    rw [zouBound_def, hdet, hsq, hyu_sq]
    norm_num
    positivity
  have h3_gt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hmem : Real.sqrt (3 - Real.sqrt 5) ∈ linXieSolutionSet witnessMatrix2 := by
    rw [mem_linXieSolutionSet_iff]
    refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
    rw [Real.sq_sqrt (by linarith), hsq, hdet]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    nlinarith
  have h6 : (((‖witnessMatrix2‖ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      witnessMatrix2ᴴ * witnessMatrix2).det = 4 := by
    rw [hsq]
    simp [witnessMatrix2, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
    ring_nf
    norm_num [Complex.I_sq]
  have hstep : largestSVStep witnessMatrix2 ‖witnessMatrix2‖ = Real.sqrt (17 / 3) := by
    rw [largestSVStep_def, h6]
    simp [hsq]
    norm_num
  exact ⟨hzou, hmem, hstep⟩

/-- Non-degenerate `3 × 3` diagonal benchmark matrix with distinct diagonal entries
`![4, 2, 1]`. -/
def witnessMatrix3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(4 : ℂ), 2, 1]

/-- `witnessMatrix3` has `‖witnessMatrix3.det‖ = 8` and is nonsingular. -/
theorem witnessMatrix3_det_and_isUnit :
    ‖witnessMatrix3.det‖ = 8 ∧ IsUnit witnessMatrix3 := by
  have hdet : witnessMatrix3.det = 8 := by
    simp [witnessMatrix3, Fin.prod_univ_three]
    norm_num
  refine ⟨by simp [hdet], (Matrix.isUnit_iff_isUnit_det _).mpr ?_⟩
  rw [hdet]
  norm_num

/-- `witnessMatrix3` has squared Frobenius norm `21` and
`yuGuBound witnessMatrix3 = 16 / 21 > 0`. -/
theorem witnessMatrix3_frobenius_and_yuGuBound :
    ‖witnessMatrix3‖ ^ 2 = 21 ∧ yuGuBound witnessMatrix3 = 16 / 21 ∧
      0 < yuGuBound witnessMatrix3 := by
  have hsq : ‖witnessMatrix3‖ ^ 2 = 21 := by
    rw [frobenius_norm_sq_eq_sum_normSq]
    simp [Fin.sum_univ_three, witnessMatrix3]
    norm_num
  have hdet : ‖witnessMatrix3.det‖ = 8 := witnessMatrix3_det_and_isUnit.1
  have hyu : yuGuBound witnessMatrix3 = 16 / 21 := by
    rw [yuGuBound_def, hdet, hsq]
    norm_num
  exact ⟨hsq, hyu, by linarith⟩

/-- `witnessMatrix3` has strictly positive `zouBound`, strictly positive singular values, and
strictly increasing `smallestSVStep` at `yuGuBound witnessMatrix3`. -/
theorem witnessMatrix3_zouBound_and_singularValues_pos :
    0 < zouBound witnessMatrix3 ∧
      (∀ i : Fin 3, 0 < witnessMatrix3.toEuclideanLin.singularValues i) ∧
      yuGuBound witnessMatrix3 < smallestSVStep witnessMatrix3 (yuGuBound witnessMatrix3) := by
  obtain ⟨hsq, hyu, _⟩ := witnessMatrix3_frobenius_and_yuGuBound
  have hdet : ‖witnessMatrix3.det‖ = 8 := witnessMatrix3_det_and_isUnit.1
  have hzou : 0 < zouBound witnessMatrix3 := by
    rw [zouBound_def, hdet, hsq, hyu]
    norm_num
  have hdet_ne :
      (((yuGuBound witnessMatrix3 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
          witnessMatrix3ᴴ * witnessMatrix3).det ≠ 0 := by
    rw [hyu]
    have hdiag : witnessMatrix3ᴴ * witnessMatrix3 = Matrix.diagonal ![(16 : ℂ), 4, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [witnessMatrix3, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
    rw [hdiag]
    simp only [Matrix.det_fin_three, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul]
    norm_num
  have hstep_gt :
      yuGuBound witnessMatrix3 < smallestSVStep witnessMatrix3 (yuGuBound witnessMatrix3) := by
    rw [smallestSVStep_def]
    refine Real.lt_sqrt_of_sq_lt ?_
    have hnorm_pos :
        0 < ‖(((yuGuBound witnessMatrix3 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) -
            witnessMatrix3ᴴ * witnessMatrix3).det‖ :=
      norm_pos_iff.mpr hdet_ne
    have hfac_pos :
        0 < (((3 : ℝ) - 1) / (‖witnessMatrix3‖ ^ 2 -
            ((3 : ℝ) - 1) * yuGuBound witnessMatrix3 ^ 2)) ^ (3 - 1) := by
      rw [hsq, hyu]
      norm_num
    linarith [mul_pos hnorm_pos hfac_pos]
  exact ⟨hzou, fun i => singularValues_pos_of_isUnit witnessMatrix3_det_and_isUnit.2 i, hstep_gt⟩

end Witnesses

end Papers.arxiv_2204_01033
