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

public import Papers.arxiv_2207_08961.ContactOrder

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.AbsMax

/-!
# BPS20 Example 7.4 and Refutation of the Literal Maximum in Definition 1

This module formalizes Section 4 Example 7.4 of Bickel--Pascoe--Sola (`main.tex:258-268`),
analyzing the bidegree $(3, 1)$ rational inner function
$$
\phi(z_1, z_2) = \frac{4 z_1^3 z_2 + z_1^3 - z_1^2 + 3 z_1 + 1}
  {4 + z_2 - z_1 z_2 + 3 z_1^2 z_2 + z_1^3 z_2}
$$
on `unitPolydisc 2` via its $2 \times 2$ slice matrix and slice determinant
$P_\phi(\zeta_1) = -(\zeta_1 - 1)^2 (\zeta_1 + 1)^4$. We prove stability, irreducibility,
atorality, exact boundary singularity set $\{(-1, -1), (1, -1)\}$, contact orders $4$ and $2$,
local $z_2$-derivative integrability indices $5/4$ and $3/2$, and global index $5/4$.

Using this finite-singularity rational inner function, we also establish a concrete counterexample
refuting the literal "maximum" wording in Definition 1 (`main.tex:157`): the supremum of the local
$z_2$-derivative integrability indices is $3/2$, whereas the global $z_2$-derivative integrability
index is the infimum $5/4$. All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Example definitions and polydegree**: `bpsDenom`, `bpsDenom_def`, `eval_bpsDenom`, `bpsNum`,
  `bpsNum_def`, `eval_bpsNum`, `bpsRatInner`, `bpsRatInner_def`, `bpsRatInner_apply`,
  `degreeOf_bpsDenom_zero`, `degreeOf_bpsDenom_one`, `reflection_bpsDenom`, `bpsRatInner_eq`.
* **Slice polynomials, slice matrix, and slice determinant**: `slicePoly₁_bpsDenom`,
  `slicePoly₂_bpsDenom`, `sliceRefl₁_bpsDenom`, `sliceRefl₂_bpsDenom`, `sliceMatrix_bpsDenom`,
  `sliceDetUnivar_bpsDenom`, `sliceDet_bpsDenom`.
* **Stability, irreducibility, atorality, singularities, and contact orders**:
  `isStableOnPolydisc_bpsDenom`, `irreducible_bpsDenom`, `isAtoral_bpsDenom`,
  `polydiscSingularitySet_bpsRatInner`, `isFiniteSingularityPoly_bpsDenom`,
  `isPolydiscRationalInner_bpsRatInner`, `contactOrder_bpsDenom_neg_one`,
  `contactOrder_bpsDenom_one`,
  `localDerivIntegrabilityIndex_bpsRatInner_neg_one`,
  `localDerivIntegrabilityIndex_bpsRatInner_one`, `globalDerivIntegrabilityIndex_bpsRatInner`.
* **Refutation of the literal maximum wording in Definition 1**:
  `sSup_localDerivIntegrabilityIndex_bpsRatInner`,
  `globalDerivIntegrabilityIndex_ne_sSup_bpsRatInner`,
  `not_forall_globalDerivIntegrabilityIndex_eq_sSup`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Section 4 Example (`main.tex:258-268`): `bpsDenom`, `bpsNum`, `bpsRatInner`,
  `reflection_bpsDenom`, `bpsRatInner_eq`, `sliceMatrix_bpsDenom`, `sliceDetUnivar_bpsDenom`,
  `sliceDet_bpsDenom`, `polydiscSingularitySet_bpsRatInner`, `contactOrder_bpsDenom_neg_one`,
  `contactOrder_bpsDenom_one`, `localDerivIntegrabilityIndex_bpsRatInner_neg_one`,
  `localDerivIntegrabilityIndex_bpsRatInner_one`, `globalDerivIntegrabilityIndex_bpsRatInner`.
* Section 2 Definition 1 (`main.tex:157`, literal "maximum" erratum):
  `sSup_localDerivIntegrabilityIndex_bpsRatInner`,
  `globalDerivIntegrabilityIndex_ne_sSup_bpsRatInner`,
  `not_forall_globalDerivIntegrabilityIndex_eq_sSup`.

## Formalization notes

Definition 1 (`main.tex:157`) states that the global $z_d$-derivative integrability index is the
maximum of the local indices; this is a typo for the minimum
(`globalDerivIntegrabilityIndex_eq_sInf`), refuted here by `bpsRatInner` in
`not_forall_globalDerivIntegrabilityIndex_eq_sSup`.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Part A: Example 7.4 of Bickel--Pascoe--Sola -/

section BPSExample

/-- The bidegree `(3, 1)` denominator polynomial
$p(z_1, z_2) = 4 + z_2 - z_1 z_2 + 3 z_1^2 z_2 + z_1^3 z_2$ from Section 4 (`main.tex:260`). -/
noncomputable def bpsDenom : MvPolynomial (Fin 2) ℂ :=
  C 4 + X 1 - X 0 * X 1 + C 3 * X 0 ^ 2 * X 1 + X 0 ^ 3 * X 1

theorem bpsDenom_def :
    bpsDenom = C 4 + X 1 - X 0 * X 1 + C 3 * X 0 ^ 2 * X 1 + X 0 ^ 3 * X 1 := by rfl

@[simp]
theorem eval_bpsDenom (z : Fin 2 → ℂ) :
    eval z bpsDenom = 4 + z 1 - z 0 * z 1 + 3 * z 0 ^ 2 * z 1 + z 0 ^ 3 * z 1 := by
  simp [bpsDenom_def]

/-- The reflection numerator polynomial
$\tilde{p}(z_1, z_2) = 4 z_1^3 z_2 + z_1^3 - z_1^2 + 3 z_1 + 1$ from Section 4 (`main.tex:260`). -/
noncomputable def bpsNum : MvPolynomial (Fin 2) ℂ :=
  C 4 * X 0 ^ 3 * X 1 + X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1

theorem bpsNum_def :
    bpsNum = C 4 * X 0 ^ 3 * X 1 + X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1 := by rfl

@[simp]
theorem eval_bpsNum (z : Fin 2 → ℂ) :
    eval z bpsNum = 4 * z 0 ^ 3 * z 1 + z 0 ^ 3 - z 0 ^ 2 + 3 * z 0 + 1 := by
  simp [bpsNum_def]

/-- The bidegree `(3, 1)` rational inner function $\phi = \tilde{p} / p$ of Section 4. -/
noncomputable def bpsRatInner (z : Fin 2 → ℂ) : ℂ :=
  ratInner bpsDenom 1 0 z

theorem bpsRatInner_def : bpsRatInner = ratInner bpsDenom 1 0 := by rfl

@[simp]
theorem bpsRatInner_apply (z : Fin 2 → ℂ) : bpsRatInner z = ratInner bpsDenom 1 0 z := by rfl

private lemma star_mul_eq_one_of_norm_eq_one_bps {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

private lemma bpsDenom_as_monomials :
    bpsDenom =
      monomial (0 : Fin 2 →₀ ℕ) (4 : ℂ) +
      monomial (Finsupp.single 1 1) 1 +
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) (-1) +
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 3 +
      monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
  rw [bpsDenom_def]
  have h0 : (C (4 : ℂ) : MvPolynomial (Fin 2) ℂ) = monomial 0 4 := C_apply
  have h1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 1) 1 := rfl
  have h01 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, one_mul]
  have h02 : (X (0 : Fin 2) ^ 2 * X 1 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
  have h03 : (X (0 : Fin 2) ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
    rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
  rw [mul_assoc (C (3 : ℂ)), h0, h01, h02, h03, h1, C_mul_monomial, mul_one, map_neg]
  ring

private lemma bpsDenom_coeff_top :
    bpsDenom.coeff (Finsupp.single (0 : Fin 2) 3 + Finsupp.single 1 1) = 1 := by
  rw [bpsDenom_as_monomials]
  have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 3 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have h1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 3 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have h2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠
      Finsupp.single 0 3 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  have h3 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠
      Finsupp.single 0 3 + Finsupp.single 1 1 := by
    intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
  simp [coeff_monomial, h0, h1, h2, h3]

/-- The degree of `bpsDenom` in the first variable $z_1$ is `3`. -/
theorem degreeOf_bpsDenom_zero : bpsDenom.degreeOf 0 = 3 := by
  have hle : bpsDenom.degreeOf 0 ≤ 3 := by
    rw [bpsDenom_as_monomials]
    refine (degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_add_le 0 _ _).trans (max_le
      ((degreeOf_add_le 0 _ _).trans (max_le ((degreeOf_add_le 0 _ _).trans (max_le ?_ ?_)) ?_))
      ?_)) ?_)
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1
  have hge : 3 ≤ bpsDenom.degreeOf 0 := by
    calc (3 : ℕ) = s 0 := by simp [s]
      _ ≤ bpsDenom.degreeOf 0 :=
        monomial_le_degreeOf 0 (mem_support_iff.mpr (by rw [bpsDenom_coeff_top]; exact one_ne_zero))
  exact le_antisymm hle hge

/-- The degree of `bpsDenom` in the second variable $z_2$ is `1`. -/
theorem degreeOf_bpsDenom_one : bpsDenom.degreeOf 1 = 1 := by
  have hle : bpsDenom.degreeOf 1 ≤ 1 := by
    rw [bpsDenom_as_monomials]
    refine (degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_add_le 1 _ _).trans (max_le
      ((degreeOf_add_le 1 _ _).trans (max_le ((degreeOf_add_le 1 _ _).trans (max_le ?_ ?_)) ?_))
      ?_)) ?_)
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
    · rw [degreeOf_monomial_eq _ _ (by norm_num)]; simp
  let s : Fin 2 →₀ ℕ := Finsupp.single 0 3 + Finsupp.single 1 1
  have hge : 1 ≤ bpsDenom.degreeOf 1 := by
    calc (1 : ℕ) = s 1 := by simp [s]
      _ ≤ bpsDenom.degreeOf 1 :=
        monomial_le_degreeOf 1 (mem_support_iff.mpr (by rw [bpsDenom_coeff_top]; exact one_ne_zero))
  exact le_antisymm hle hge

/-- The reflection of `bpsDenom` is `bpsNum`. -/
theorem reflection_bpsDenom : bpsDenom.reflection = bpsNum := by
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  rw [eval_reflection_polytorus _ hζ, eval_bpsDenom, eval_bpsNum, Fin.prod_univ_two,
    degreeOf_bpsDenom_zero, degreeOf_bpsDenom_one, pow_one]
  have h0 : ζ 0 * star (ζ 0) = 1 := star_mul_eq_one_of_norm_eq_one_bps (mem_polytorus_iff.mp hζ 0)
  have h1 : ζ 1 * star (ζ 1) = 1 := star_mul_eq_one_of_norm_eq_one_bps (mem_polytorus_iff.mp hζ 1)
  simp only [star_add, star_sub, star_mul, star_pow, star_ofNat]
  linear_combination
    ζ 0 ^ 3 * (1 - star (ζ 0) + 3 * star (ζ 0) ^ 2 + star (ζ 0) ^ 3) * h1 -
    ζ 0 ^ 2 * h0 + 3 * ζ 0 * (ζ 0 * star (ζ 0) + 1) * h0 +
    (ζ 0 ^ 2 * star (ζ 0) ^ 2 + ζ 0 * star (ζ 0) + 1) * h0

/-- Explicit rational formula for `bpsRatInner` matching Section 4 (`main.tex:260`). -/
theorem bpsRatInner_eq (z : Fin 2 → ℂ) :
    bpsRatInner z =
      (4 * z 0 ^ 3 * z 1 + z 0 ^ 3 - z 0 ^ 2 + 3 * z 0 + 1) /
      (4 + z 1 - z 0 * z 1 + 3 * z 0 ^ 2 * z 1 + z 0 ^ 3 * z 1) := by
  rw [bpsRatInner_apply, ratInner_apply, reflection_bpsDenom, eval_bpsNum, eval_bpsDenom]
  simp

private lemma slicePoly₁_rename_add_X_mul_rename_bps (a b : MvPolynomial (Fin 1) ℂ) :
    slicePoly₁ (rename Fin.castSucc a + X (Fin.last 1) * rename Fin.castSucc b) = a := by
  rw [slicePoly₁_def, map_add, map_mul, finSuccEquiv'_X_self, ← Fin.succAbove_last,
    finSuccEquiv'_rename_succAbove, finSuccEquiv'_rename_succAbove]
  simp

private lemma slicePoly₂_rename_add_X_mul_rename_bps (a b : MvPolynomial (Fin 1) ℂ) :
    slicePoly₂ (rename Fin.castSucc a + X (Fin.last 1) * rename Fin.castSucc b) = b := by
  rw [slicePoly₂_def, map_add, map_mul, finSuccEquiv'_X_self, ← Fin.succAbove_last,
    finSuccEquiv'_rename_succAbove, finSuccEquiv'_rename_succAbove]
  simp

private lemma bpsDenom_eq_rename :
    bpsDenom =
      rename Fin.castSucc (C 4) +
        X (Fin.last 1) * rename Fin.castSucc (X 0 ^ 3 + C 3 * X 0 ^ 2 - X 0 + 1) := by
  rw [bpsDenom_def, show (Fin.last 1 : Fin 2) = 1 from rfl]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, rename_C, rename_X]
  change C 4 + X 1 - X 0 * X 1 + C 3 * X 0 ^ 2 * X 1 + X 0 ^ 3 * X 1 =
    C 4 + X 1 * (X 0 ^ 3 + C 3 * X 0 ^ 2 - X 0 + 1)
  ring

private lemma bpsNum_eq_rename :
    bpsNum =
      rename Fin.castSucc (X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1) +
        X (Fin.last 1) * rename Fin.castSucc (C 4 * X 0 ^ 3) := by
  rw [bpsNum_def, show (Fin.last 1 : Fin 2) = 1 from rfl]
  simp only [map_add, map_sub, map_mul, map_pow, map_one, rename_C, rename_X]
  change C 4 * X 0 ^ 3 * X 1 + X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1 =
    X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1 + X 1 * (C 4 * X 0 ^ 3)
  ring

/-- The degree-$0$ slice polynomial of `bpsDenom` is `4`. -/
theorem slicePoly₁_bpsDenom : slicePoly₁ bpsDenom = C 4 := by
  rw [bpsDenom_eq_rename, slicePoly₁_rename_add_X_mul_rename_bps]

/-- The degree-$1$ slice polynomial of `bpsDenom` is $z_1^3 + 3 z_1^2 - z_1 + 1$. -/
theorem slicePoly₂_bpsDenom :
    slicePoly₂ bpsDenom = X 0 ^ 3 + C 3 * X 0 ^ 2 - X 0 + 1 := by
  rw [bpsDenom_eq_rename, slicePoly₂_rename_add_X_mul_rename_bps]

/-- The degree-$1$ reflected slice polynomial of `bpsDenom` is $4 z_1^3$. -/
theorem sliceRefl₁_bpsDenom : sliceRefl₁ bpsDenom = C 4 * X 0 ^ 3 := by
  have h1 : bpsDenom.reflection =
      rename Fin.castSucc (sliceRefl₂ bpsDenom) +
        X (Fin.last 1) * rename Fin.castSucc (sliceRefl₁ bpsDenom) :=
    reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ degreeOf_bpsDenom_one
  have h2 : bpsDenom.reflection =
      rename Fin.castSucc (X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1) +
        X (Fin.last 1) * rename Fin.castSucc (C 4 * X 0 ^ 3) := by
    rw [reflection_bpsDenom, bpsNum_eq_rename]
  have h := congrArg slicePoly₂ (h1.symm.trans h2)
  rwa [slicePoly₂_rename_add_X_mul_rename_bps, slicePoly₂_rename_add_X_mul_rename_bps] at h

/-- The degree-$0$ reflected slice polynomial of `bpsDenom` is $z_1^3 - z_1^2 + 3 z_1 + 1$. -/
theorem sliceRefl₂_bpsDenom :
    sliceRefl₂ bpsDenom = X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1 := by
  have h1 : bpsDenom.reflection =
      rename Fin.castSucc (sliceRefl₂ bpsDenom) +
        X (Fin.last 1) * rename Fin.castSucc (sliceRefl₁ bpsDenom) :=
    reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁ degreeOf_bpsDenom_one
  have h2 : bpsDenom.reflection =
      rename Fin.castSucc (X 0 ^ 3 - X 0 ^ 2 + C 3 * X 0 + 1) +
        X (Fin.last 1) * rename Fin.castSucc (C 4 * X 0 ^ 3) := by
    rw [reflection_bpsDenom, bpsNum_eq_rename]
  have h := congrArg slicePoly₁ (h1.symm.trans h2)
  rwa [slicePoly₁_rename_add_X_mul_rename_bps, slicePoly₁_rename_add_X_mul_rename_bps] at h

/-- Explicit $2 \times 2$ slice matrix of `bpsDenom` matching Section 4 (`main.tex:264`). -/
theorem sliceMatrix_bpsDenom (ζ₁ : ℂ) :
    sliceMatrix bpsDenom 1 (fun _ : Fin 1 ↦ ζ₁) =
      !![4 * ζ₁ ^ 3, ζ₁ ^ 3 - ζ₁ ^ 2 + 3 * ζ₁ + 1;
         ζ₁ ^ 3 + 3 * ζ₁ ^ 2 - ζ₁ + 1, 4] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [sliceMatrix_apply, slicePoly₁_bpsDenom, slicePoly₂_bpsDenom,
      sliceRefl₁_bpsDenom, sliceRefl₂_bpsDenom]

/-- Exact univariate slice determinant $P_\phi(X) = -(X - 1)^2 (X + 1)^4$ (`main.tex:266`). -/
theorem sliceDetUnivar_bpsDenom :
    sliceDetUnivar bpsDenom 1 = -(Polynomial.X - 1) ^ 2 * (Polynomial.X + 1) ^ 4 := by
  rw [sliceDetUnivar_def, sliceDetPoly_eq, slicePoly₁_bpsDenom, slicePoly₂_bpsDenom,
    sliceRefl₁_bpsDenom, sliceRefl₂_bpsDenom]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, mvPolyFinOneEquiv_X]
  ring

/-- Pointwise slice determinant identity $P_\phi(\zeta_1) = -(\zeta_1 - 1)^2 (\zeta_1 + 1)^4$. -/
theorem sliceDet_bpsDenom (ζ₁ : ℂ) :
    sliceDet bpsDenom 1 (fun _ : Fin 1 ↦ ζ₁) = -(ζ₁ - 1) ^ 2 * (ζ₁ + 1) ^ 4 := by
  rw [← eval_sliceDetUnivar, sliceDetUnivar_bpsDenom]
  simp

private def bpsQ (z : ℂ) : ℂ :=
  z ^ 3 + 3 * z ^ 2 - z + 1

private lemma eval_bpsDenom_eq_bpsQ (z : Fin 2 → ℂ) :
    eval z bpsDenom = 4 + bpsQ (z 0) * z 1 := by
  rw [eval_bpsDenom, bpsQ]
  ring

private lemma sixteen_sub_norm_sq_bpsQ {z : ℂ} (hz : ‖z‖ = 1) :
    16 - ‖bpsQ z‖ ^ 2 = ‖z - 1‖ ^ 2 * ‖z + 1‖ ^ 4 := by
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hmul : z * star z = 1 := star_mul_eq_one_of_norm_eq_one_bps hz
  have hnorm_sq (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, starRingEnd_apply]
  refine Complex.ofReal_injective ?_
  have hpow4 : ((‖z + 1‖ ^ 4 : ℝ) : ℂ) = ((z + 1) * star (z + 1)) ^ 2 := by
    have h4 : ‖z + 1‖ ^ 4 = (‖z + 1‖ ^ 2) ^ 2 := by ring
    rw [h4, Complex.ofReal_pow, hnorm_sq]
  rw [Complex.ofReal_sub, Complex.ofReal_ofNat, Complex.ofReal_mul, hnorm_sq, hnorm_sq, hpow4]
  refine mul_left_cancel₀ (pow_ne_zero 3 hz_ne) ?_
  have hq_star : z ^ 3 * star (bpsQ z) = z ^ 3 - z ^ 2 + 3 * z + 1 := by
    simp only [bpsQ, star_add, star_sub, star_mul, star_pow, star_one, star_ofNat]
    linear_combination
      (z ^ 2 * star z ^ 2 + z * star z + 1) * hmul +
      3 * z * (z * star z + 1) * hmul - z ^ 2 * hmul
  have hsub : z * ((z - 1) * star (z - 1)) = -(z - 1) ^ 2 := by
    simp only [star_sub, star_one]
    linear_combination (z - 1) * hmul
  have hadd : z * ((z + 1) * star (z + 1)) = (z + 1) ^ 2 := by
    simp only [star_add, star_one]
    linear_combination (z + 1) * hmul
  calc z ^ 3 * (16 - bpsQ z * star (bpsQ z))
      = 16 * z ^ 3 - bpsQ z * (z ^ 3 * star (bpsQ z)) := by ring
    _ = 16 * z ^ 3 - bpsQ z * (z ^ 3 - z ^ 2 + 3 * z + 1) := by rw [hq_star]
    _ = -(z - 1) ^ 2 * (z + 1) ^ 4 := by dsimp [bpsQ]; ring
    _ = (z * ((z - 1) * star (z - 1))) * (z * ((z + 1) * star (z + 1))) ^ 2 := by
        rw [hsub, hadd]; ring
    _ = z ^ 3 * ((z - 1) * star (z - 1) * ((z + 1) * star (z + 1)) ^ 2) := by ring

private lemma norm_bpsQ_le_four_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : ‖bpsQ z‖ ≤ 4 := by
  have hsq : ‖bpsQ z‖ ^ 2 ≤ 4 ^ 2 := by
    have h := sixteen_sub_norm_sq_bpsQ hz
    have hnn : 0 ≤ ‖z - 1‖ ^ 2 * ‖z + 1‖ ^ 4 := by positivity
    linarith
  nlinarith [norm_nonneg (bpsQ z)]

private lemma norm_bpsQ_le_four_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖bpsQ z‖ ≤ 4 := by
  have hdiff : Differentiable ℂ bpsQ := by
    change Differentiable ℂ (fun w : ℂ ↦ w ^ 3 + 3 * w ^ 2 - w + 1)
    fun_prop
  have hz_cl : z ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) one_ne_zero, Metric.mem_closedBall, dist_zero_right]
    exact hz
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    hdiff.diffContOnCl (fun w hw ↦ ?_) hz_cl
  rw [frontier_ball (0 : ℂ) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
  exact norm_bpsQ_le_four_of_norm_eq_one hw

/-- `bpsDenom` is stable (zero-free) on `unitPolydisc 2`. -/
theorem isStableOnPolydisc_bpsDenom : bpsDenom.IsStableOnPolydisc := by
  intro z hz h0
  rw [eval_bpsDenom_eq_bpsQ] at h0
  have hz0 : ‖z 0‖ < 1 := mem_unitPolydisc_iff.mp hz 0
  have hz1 : ‖z 1‖ < 1 := mem_unitPolydisc_iff.mp hz 1
  have hq : ‖bpsQ (z 0)‖ ≤ 4 := norm_bpsQ_le_four_of_norm_le_one hz0.le
  have hprod : ‖bpsQ (z 0) * z 1‖ < 4 := by
    rw [norm_mul]
    calc ‖bpsQ (z 0)‖ * ‖z 1‖ ≤ 4 * ‖z 1‖ :=
          mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ < 4 * 1 := mul_lt_mul_of_pos_left hz1 (by norm_num)
      _ = 4 := mul_one 4
  have heq : bpsQ (z 0) * z 1 = -4 := eq_neg_of_add_eq_zero_right h0
  rw [heq, norm_neg, Complex.norm_ofNat] at hprod
  exact lt_irrefl 4 hprod

private lemma irreducible_C_mul_X_add_C_of_isRelPrime_bps {R : Type*} [CommRing R] [IsDomain R]
    {a b : R} (ha : a ≠ 0) (hab : IsRelPrime a b) :
    Irreducible (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  have h1_deg : (Polynomial.C a * Polynomial.X).natDegree = 1 :=
    Polynomial.natDegree_C_mul_X a ha
  have hdeg_f : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree = 1 := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact h1_deg
    · rw [h1_deg, Polynomial.natDegree_C]; exact zero_lt_one
  have hne_f : Polynomial.C a * Polynomial.X + Polynomial.C b ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdeg_f; exact one_ne_zero hdeg_f.symm
  refine ⟨fun hu ↦ ?_, fun {u v} huv ↦ ?_⟩
  · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [hdeg_f] at h0; exact one_ne_zero h0
  · have hu0 : u ≠ 0 := fun h0 ↦ hne_f (by rw [huv, h0, zero_mul])
    have hv0 : v ≠ 0 := fun h0 ↦ hne_f (by rw [huv, h0, mul_zero])
    have hdeg_sum : u.natDegree + v.natDegree = 1 := by
      rw [← Polynomial.natDegree_mul hu0 hv0, ← huv, hdeg_f]
    rcases (by omega : u.natDegree = 0 ∨ v.natDegree = 0) with hu_deg | hv_deg
    · left
      have huC : u = Polynomial.C (u.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hu_deg
      rw [huC] at huv ⊢
      have hdvd_a : u.coeff 0 ∣ a := ⟨v.coeff 1, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero] at h
        exact h⟩
      have hdvd_b : u.coeff 0 ∣ b := ⟨v.coeff 0, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C, ↓reduceIte, zero_add] at h
        exact h⟩
      exact IsUnit.map Polynomial.C (hab hdvd_a hdvd_b)
    · right
      have hvC : v = Polynomial.C (v.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hv_deg
      rw [hvC] at huv ⊢
      have hdvd_a : v.coeff 0 ∣ a := ⟨u.coeff 1, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 1) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one,
          mul_one, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, add_zero,
          Polynomial.coeff_mul_C] at h
        rw [mul_comm] at h
        exact h⟩
      have hdvd_b : v.coeff 0 ∣ b := ⟨u.coeff 0, by
        have h := congrArg (fun p : Polynomial R ↦ p.coeff 0) huv
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero,
          mul_zero, Polynomial.coeff_C, ↓reduceIte, zero_add, Polynomial.coeff_mul_C] at h
        rw [mul_comm] at h
        exact h⟩
      exact IsUnit.map Polynomial.C (hab hdvd_a hdvd_b)

/-- `bpsDenom` is irreducible in `MvPolynomial (Fin 2) ℂ`. -/
theorem irreducible_bpsDenom : Irreducible bpsDenom := by
  let a : MvPolynomial (Fin 1) ℂ := X 0 ^ 3 + C 3 * X 0 ^ 2 - X 0 + 1
  let b : MvPolynomial (Fin 1) ℂ := C 4
  have ha : a ≠ 0 := by
    intro h0
    have hev := congrArg (eval (0 : Fin 1 → ℂ)) h0
    simp [a] at hev
  have hb_unit : IsUnit b := by
    change IsUnit (C (4 : ℂ))
    exact IsUnit.map C (isUnit_iff_ne_zero.mpr (by norm_num))
  refine (MulEquiv.irreducible_iff (f := (finSuccEquiv' ℂ (Fin.last 1)).toMulEquiv)).mp ?_
  change Irreducible (finSuccEquiv' ℂ (Fin.last 1) bpsDenom)
  have hmap : finSuccEquiv' ℂ (Fin.last 1) bpsDenom =
      Polynomial.C a * Polynomial.X + Polynomial.C b := by
    rw [bpsDenom_eq_rename, map_add, map_mul, finSuccEquiv'_X_self, ← Fin.succAbove_last,
      finSuccEquiv'_rename_succAbove, finSuccEquiv'_rename_succAbove]
    dsimp [a, b]
    ring
  rw [hmap]
  exact irreducible_C_mul_X_add_C_of_isRelPrime_bps ha hb_unit.isRelPrime_right

/-- `bpsDenom` is atoral. -/
theorem isAtoral_bpsDenom : bpsDenom.IsAtoral := by
  refine isAtoral_of_irreducible_not_dvd irreducible_bpsDenom fun hdvd ↦ ?_
  rw [reflection_bpsDenom] at hdvd
  obtain ⟨q, hq⟩ := hdvd
  have hev := congrArg (eval ![(0 : ℂ), -4]) hq
  simp [eval_bpsNum, eval_bpsDenom] at hev

/-- On `polytorus (Fin 2)`, `bpsDenom` vanishes if and only if $\zeta \in \{(-1, -1), (1, -1)\}$. -/
private lemma eval_bpsDenom_eq_zero_iff_of_mem_polytorus {ζ : Fin 2 → ℂ}
    (hζ : ζ ∈ polytorus (Fin 2)) :
    eval ζ bpsDenom = 0 ↔ ζ = ![(-1 : ℂ), -1] ∨ ζ = ![(1 : ℂ), -1] := by
  constructor
  · intro h0
    rw [eval_bpsDenom_eq_bpsQ] at h0
    have hζ0 : ‖ζ 0‖ = 1 := mem_polytorus_iff.mp hζ 0
    have hζ1 : ‖ζ 1‖ = 1 := mem_polytorus_iff.mp hζ 1
    have hq_norm : ‖bpsQ (ζ 0)‖ = 4 := by
      have heq : bpsQ (ζ 0) * ζ 1 = -4 := eq_neg_of_add_eq_zero_right h0
      have hn := congrArg norm heq
      rw [norm_mul, hζ1, mul_one, norm_neg, Complex.norm_ofNat] at hn
      exact hn
    have hprod_zero : ‖ζ 0 - 1‖ ^ 2 * ‖ζ 0 + 1‖ ^ 4 = 0 := by
      have h := sixteen_sub_norm_sq_bpsQ hζ0
      rw [hq_norm] at h
      linarith
    rcases mul_eq_zero.mp hprod_zero with h1 | h2
    · have hz0 : ζ 0 = 1 := sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero h1))
      have hz1 : ζ 1 = -1 := by
        rw [hz0] at h0
        simp only [bpsQ] at h0
        linear_combination (1 / 4 : ℂ) * h0
      right
      ext i; fin_cases i <;> simp [hz0, hz1]
    · have hz0 : ζ 0 = -1 :=
        eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (eq_zero_of_pow_eq_zero h2))
      have hz1 : ζ 1 = -1 := by
        rw [hz0] at h0
        simp only [bpsQ] at h0
        linear_combination (1 / 4 : ℂ) * h0
      left
      ext i; fin_cases i <;> simp [hz0, hz1]
  · rintro (rfl | rfl) <;> simp [eval_bpsDenom] <;> norm_num

/-- The boundary singularity set of `bpsRatInner` on `polytorus (Fin 2)` is
$\{(-1, -1), (1, -1)\}$ (`main.tex:262,267`). -/
theorem polydiscSingularitySet_bpsRatInner :
    polydiscSingularitySet bpsRatInner = {![(-1 : ℂ), -1], ![(1 : ℂ), -1]} := by
  rw [bpsRatInner_def, polydiscSingularitySet_ratInner_eq isStableOnPolydisc_bpsDenom
    isAtoral_bpsDenom norm_one 0 fun _ _ ↦ rfl]
  ext ζ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hζ_tor, hζ_zero⟩
    exact (eval_bpsDenom_eq_zero_iff_of_mem_polytorus hζ_tor).mp hζ_zero
  · rintro (rfl | rfl)
    · refine ⟨mem_polytorus_iff.mpr fun i ↦ by fin_cases i <;> simp, ?_⟩
      simp [eval_bpsDenom]; norm_num
    · refine ⟨mem_polytorus_iff.mpr fun i ↦ by fin_cases i <;> simp, ?_⟩
      simp [eval_bpsDenom]; norm_num

/-- `bpsDenom` is a finite-singularity polydegree `(3, 1)` polynomial on `unitPolydisc 2`. -/
theorem isFiniteSingularityPoly_bpsDenom : IsFiniteSingularityPoly bpsDenom :=
  isFiniteSingularityPoly_of_bidisc irreducible_bpsDenom isStableOnPolydisc_bpsDenom
    isAtoral_bpsDenom degreeOf_bpsDenom_one
    ⟨![(-1 : ℂ), -1], by rw [← bpsRatInner_def, polydiscSingularitySet_bpsRatInner]; simp⟩

/-- `bpsRatInner` is a rational inner function on `unitPolydisc 2`. -/
theorem isPolydiscRationalInner_bpsRatInner : IsPolydiscRationalInner bpsRatInner :=
  Complex.rudinStout_iff.mpr
    ⟨bpsDenom, 1, 0, norm_one, isStableOnPolydisc_bpsDenom, isAtoral_bpsDenom, fun _ _ ↦ rfl⟩

/-- The $z_2$-contact order of `bpsDenom` at $(-1, -1)$ is `4` (`main.tex:262`). -/
theorem contactOrder_bpsDenom_neg_one :
    contactOrder bpsDenom ![(-1 : ℂ), -1] = 4 := by
  rw [contactOrder_def, sliceDetUnivar_bpsDenom]
  change (-(Polynomial.X - (1 : Polynomial ℂ)) ^ 2 *
    (Polynomial.X + 1) ^ 4).rootMultiplicity (-1 : ℂ) = 4
  have h1 : (Polynomial.X + (1 : Polynomial ℂ)) = Polynomial.X - Polynomial.C (-1 : ℂ) := by
    simp [sub_eq_add_neg]
  have hne1 : -(Polynomial.X - (1 : Polynomial ℂ)) ^ 2 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (-1 : ℂ)) h0
    simp at hev
    norm_num at hev
  have hne2 : (Polynomial.X - Polynomial.C (-1 : ℂ)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (Polynomial.X_sub_C_ne_zero (-1 : ℂ))
  have hrm1 : (-(Polynomial.X - (1 : Polynomial ℂ)) ^ 2).rootMultiplicity (-1 : ℂ) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦ by
      simp only [Polynomial.IsRoot, Polynomial.eval_neg, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at hr
      norm_num at hr
  rw [h1, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2), hrm1, zero_add,
    Polynomial.rootMultiplicity_X_sub_C_pow]

/-- The $z_2$-contact order of `bpsDenom` at $(1, -1)$ is `2` (`main.tex:267`). -/
theorem contactOrder_bpsDenom_one :
    contactOrder bpsDenom ![(1 : ℂ), -1] = 2 := by
  rw [contactOrder_def, sliceDetUnivar_bpsDenom]
  change (-(Polynomial.X - (1 : Polynomial ℂ)) ^ 2 *
    (Polynomial.X + 1) ^ 4).rootMultiplicity (1 : ℂ) = 2
  have hfac : -(Polynomial.X - (1 : Polynomial ℂ)) ^ 2 * (Polynomial.X + 1) ^ 4 =
      (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 * (-(Polynomial.X + 1) ^ 4) := by
    simp only [map_one]; ring
  have hne1 : (Polynomial.X - Polynomial.C (1 : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero (1 : ℂ))
  have hne2 : -(Polynomial.X + (1 : Polynomial ℂ)) ^ 4 ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (1 : ℂ)) h0
    simp at hev
  have hrm2 : (-(Polynomial.X + (1 : Polynomial ℂ)) ^ 4).rootMultiplicity (1 : ℂ) = 0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr fun hr ↦ by
      simp only [Polynomial.IsRoot, Polynomial.eval_neg, Polynomial.eval_pow,
        Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hr
      norm_num at hr
  rw [hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hne1 hne2),
    Polynomial.rootMultiplicity_X_sub_C_pow, hrm2, add_zero]

/-- The local $z_2$-derivative integrability index of `bpsRatInner` at $(-1, -1)$ is $5 / 4$. -/
theorem localDerivIntegrabilityIndex_bpsRatInner_neg_one :
    localDerivIntegrabilityIndex bpsRatInner ![(-1 : ℂ), -1] = ((5 / 4 : ℝ) : EReal) := by
  have hmem : ![(-1 : ℂ), -1] ∈ polydiscSingularitySet (ratInner bpsDenom 1 0) := by
    rw [← bpsRatInner_def, polydiscSingularitySet_bpsRatInner]
    simp
  rw [bpsRatInner_def, localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder
    isFiniteSingularityPoly_bpsDenom norm_one hmem, contactOrder_bpsDenom_neg_one]
  norm_num

/-- The local $z_2$-derivative integrability index of `bpsRatInner` at $(1, -1)$ is $3 / 2$. -/
theorem localDerivIntegrabilityIndex_bpsRatInner_one :
    localDerivIntegrabilityIndex bpsRatInner ![(1 : ℂ), -1] = ((3 / 2 : ℝ) : EReal) := by
  have hmem : ![(1 : ℂ), -1] ∈ polydiscSingularitySet (ratInner bpsDenom 1 0) := by
    rw [← bpsRatInner_def, polydiscSingularitySet_bpsRatInner]
    simp
  rw [bpsRatInner_def, localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder
    isFiniteSingularityPoly_bpsDenom norm_one hmem, contactOrder_bpsDenom_one]
  norm_num

/-- The global $z_2$-derivative integrability index of `bpsRatInner` is $\min(5/4, 3/2) = 5/4$. -/
theorem globalDerivIntegrabilityIndex_bpsRatInner :
    globalDerivIntegrabilityIndex bpsRatInner = ((5 / 4 : ℝ) : EReal) := by
  rw [bpsRatInner_def, globalDerivIntegrabilityIndex_eq_sInf isFiniteSingularityPoly_bpsDenom
    norm_one, ← bpsRatInner_def, polydiscSingularitySet_bpsRatInner, Set.image_pair,
    localDerivIntegrabilityIndex_bpsRatInner_neg_one, localDerivIntegrabilityIndex_bpsRatInner_one,
    sInf_pair, min_eq_left (EReal.coe_le_coe_iff.mpr (by norm_num))]

end BPSExample

/-! ### Part B: Refutation of the literal "maximum" in Definition 1 (`main.tex:157`) -/

section DefinitionOneErratum

/-- The supremum of the local $z_2$-derivative integrability indices of `bpsRatInner` over its
boundary singularity set is $\max(5/4, 3/2) = 3/2$. -/
theorem sSup_localDerivIntegrabilityIndex_bpsRatInner :
    sSup (localDerivIntegrabilityIndex bpsRatInner '' polydiscSingularitySet bpsRatInner) =
      ((3 / 2 : ℝ) : EReal) := by
  rw [polydiscSingularitySet_bpsRatInner, Set.image_pair,
    localDerivIntegrabilityIndex_bpsRatInner_neg_one, localDerivIntegrabilityIndex_bpsRatInner_one,
    sSup_pair, max_eq_right (EReal.coe_le_coe_iff.mpr (by norm_num))]

/-- For `bpsRatInner`, the global $z_2$-derivative integrability index ($5/4$) differs strictly
from the supremum ($3/2$) of its local indices over the singularity set. -/
theorem globalDerivIntegrabilityIndex_ne_sSup_bpsRatInner :
    globalDerivIntegrabilityIndex bpsRatInner ≠
      sSup (localDerivIntegrabilityIndex bpsRatInner '' polydiscSingularitySet bpsRatInner) := by
  rw [globalDerivIntegrabilityIndex_bpsRatInner, sSup_localDerivIntegrabilityIndex_bpsRatInner,
    ne_eq, EReal.coe_eq_coe_iff]
  norm_num

/-- **Refutation of the literal "maximum" wording in Definition 1 (`main.tex:157`)**:
not every finite-singularity polydegree `(n₁, 1)` rational inner function on `unitPolydisc 2` has
its global $z_2$-derivative integrability index equal to the supremum (`sSup`) of its local
$z_2$-derivative integrability indices across its boundary singularities. -/
theorem not_forall_globalDerivIntegrabilityIndex_eq_sSup :
    ¬ (∀ (p : MvPolynomial (Fin 2) ℂ), IsFiniteSingularityPoly p →
      globalDerivIntegrabilityIndex (ratInner p 1 0) =
        sSup (localDerivIntegrabilityIndex (ratInner p 1 0) ''
          polydiscSingularitySet (ratInner p 1 0))) := by
  intro h
  exact globalDerivIntegrabilityIndex_ne_sSup_bpsRatInner
    (h bpsDenom isFiniteSingularityPoly_bpsDenom)

end DefinitionOneErratum

end Papers.arxiv_2207_08961
