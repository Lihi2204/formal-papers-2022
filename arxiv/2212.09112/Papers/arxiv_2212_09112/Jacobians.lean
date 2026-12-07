module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yury A. Neretin, "On the Dotsenko-Fateev
   complex twin of the Selberg integral and its extensions", arXiv:2212.09112 (arXiv:2212.09112v2),
   https://arxiv.org/abs/2212.09112, DOI: https://doi.org/10.1007/s11139-023-00804-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Basic
public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.Jacobian

import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Neretin Primary and Dual Jacobians and Complex-Field Integrand Pullbacks

This module specializes the interpolation maps, exact Jacobian determinants, and Weyl-chamber
change-of-variables theorems of `PaperLib.Analysis.SpecialFunctions.SelbergIntegral.Jacobian`
to `Complex.FieldExponent` and `Complex.fieldPow` from
`PaperLib.Analysis.SpecialFunctions.ComplexFieldBeta.Basic`, covering both the primary change of
variables (with Step 4–5 pullbacks and `neretinStep5Equiv`) and the dual change of variables,
together with explicit counterexamples for source Jacobian discrepancies.

## Main declarations

* `Papers.arxiv_2212_09112.fieldPow_prod`, `Papers.arxiv_2212_09112.fieldPow_neg_one_sum`,
  `Papers.arxiv_2212_09112.prod_erase_fieldPow_sub_mul_Ioi_unit`
* `Papers.arxiv_2212_09112.neretinPrimaryJacobianDet`,
  `Papers.arxiv_2212_09112.fieldPow_neretinPrimaryJacobianDet_unit`,
  `Papers.arxiv_2212_09112.neretinPrimaryJacobianMatrix_le_witness`,
  `Papers.arxiv_2212_09112.not_det_neretinPrimaryJacobianMatrix_eq_le_formula`,
  `Papers.arxiv_2212_09112.neretinPrimaryJacobianMatrix_unsigned_lt_witness`,
  `Papers.arxiv_2212_09112.not_det_neretinPrimaryJacobianMatrix_eq_unsigned_lt_formula`
* `Papers.arxiv_2212_09112.prod_u_sub_zero`, `Papers.arxiv_2212_09112.prod_one_sub_u`,
  `Papers.arxiv_2212_09112.prod_u_sub_z`,
  `Papers.arxiv_2212_09112.neretinPrimaryIntegrand_pullback`
* `Papers.arxiv_2212_09112.neretinStep5Equiv`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_def`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_apply_castSucc`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_apply_last`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_apply_snoc`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_symm_apply_castSucc`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_symm_apply_last`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_symm_apply_snoc`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_last_sub_sum`,
  `Papers.arxiv_2212_09112.neretinStep5Equiv_one_sub_last_sub_sum`,
  `Papers.arxiv_2212_09112.det_neretinStep5Equiv`,
  `Papers.arxiv_2212_09112.det_restrictScalars_neretinStep5Equiv`,
  `Papers.arxiv_2212_09112.integrable_neretinStep5Equiv_iff`,
  `Papers.arxiv_2212_09112.lintegral_neretinStep5Equiv`,
  `Papers.arxiv_2212_09112.integral_neretinStep5Equiv`,
  `Papers.arxiv_2212_09112.integrable_neretinPrimary_step5_iff`,
  `Papers.arxiv_2212_09112.lintegral_neretinPrimary_step5`,
  `Papers.arxiv_2212_09112.integral_neretinPrimary_step5`
* `Papers.arxiv_2212_09112.neretinDualJacobianDet`,
  `Papers.arxiv_2212_09112.fieldPow_neretinDualJacobianDet_unit`,
  `Papers.arxiv_2212_09112.neretinDualJacobianMatrix_unsigned_witness`,
  `Papers.arxiv_2212_09112.not_det_neretinDualJacobianMatrix_eq_unsigned_formula`,
  `Papers.arxiv_2212_09112.prod_z_sub_u`,
  `Papers.arxiv_2212_09112.prod_neretinDualW_eq_neretinDualMap`,
  `Papers.arxiv_2212_09112.neretinDualIntegrand_pullback`,
  `Papers.arxiv_2212_09112.integrable_neretinDual_iff`,
  `Papers.arxiv_2212_09112.lintegral_neretinDual`,
  `Papers.arxiv_2212_09112.integral_neretinDual`

## Source correspondence

* Yu. A. Neretin, *On the Dotsenko-Fateev complex twin of the Selberg integral and its
  extensions*, `arXiv:2212.09112v2`:
  - `\label{l:main}` (Steps 1–5) and `\label{eq:sum-res}`: `prod_u_sub_zero`, `prod_one_sub_u`,
    `prod_u_sub_z`, `neretinStep5Equiv`, `integral_neretinPrimary_step5`.
  - `\label{eq:Jacobian1}`: `neretinPrimaryJacobianDet`.
  - `\label{l:dual}`: `prod_z_sub_u`, `integral_neretinDual`.
  - `\label{l:Jacobian2}`: `neretinDualJacobianDet`.

## Formalization Notes

* In `arXiv:2212.09112v2`, `\label{eq:Jacobian1}` writes `1 ≤ p ≤ q ≤ n` instead of `1 ≤ p < q ≤ n`,
  making the numerator vanish identically
  (`not_det_neretinPrimaryJacobianMatrix_eq_le_formula`). After replacing `p ≤ q` by `p < q`, the
  formula still omits `(-1) ^ (m * (m - 1) / 2)` (`m = n - 1`,
  `not_det_neretinPrimaryJacobianMatrix_eq_unsigned_lt_formula` at `n = 3`).
* In `arXiv:2212.09112v2`, `\label{l:Jacobian2}` omits `(-1) ^ (n * (n + 1) / 2)`
  (`not_det_neretinDualJacobianMatrix_eq_unsigned_formula` at `n = 1`).
-/

@[expose] public section

namespace Papers.arxiv_2212_09112

open Complex Filter MeasureTheory Set
open scoped BigOperators ENNReal

/-! ### 1. Finite-product helpers for `Complex.fieldPow` -/

section FieldPowProd

/-- Multiplicativity of `Complex.fieldPow` over finite products. -/
theorem fieldPow_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ) (α : FieldExponent) :
    fieldPow (∏ i ∈ s, f i) α = ∏ i ∈ s, fieldPow (f i) α := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, fieldPow_mul, ih]

/-- Evaluation of `Complex.fieldPow (-1)` at a finite sum of `FieldExponent`s. -/
theorem fieldPow_neg_one_sum {ι : Type*} (s : Finset ι) (θ : ι → FieldExponent) :
    fieldPow (-1) (∑ i ∈ s, θ i) = (-1 : ℂ) ^ (∑ i ∈ s, (θ i).diff) := by
  classical
  have hdiff : (∑ i ∈ s, θ i).diff = ∑ i ∈ s, (θ i).diff := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, FieldExponent.add_diff, ih]
  rw [fieldPow_neg_one_left, hdiff]

private theorem prod_univ_erase_eq_prod_Ioi_complex {n : ℕ} {R : Type*} [CommMonoid R]
    (f : Fin n → Fin n → R) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f j i := by
  have huniv : ∀ i : Fin n, Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := fun i ↦ by
    ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
  have hdisj : ∀ i : Fin n, Disjoint (Finset.Iio i) (Finset.Ioi i) := fun i ↦
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm (Finset.mem_Iio.mp h1) (Finset.mem_Ioi.mp h2)
  have hswap : (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) =
      ∏ j : Fin n, ∏ i ∈ Finset.Ioi j, f i j := by
    rw [Finset.prod_sigma' Finset.univ Finset.Iio f,
      Finset.prod_sigma' Finset.univ Finset.Ioi (fun i j ↦ f j i)]
    exact Finset.prod_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun _ hp ↦ by simpa [Finset.mem_sigma] using hp)
      (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl)
      (fun q hq ↦ ⟨⟨q.2, q.1⟩, by simpa [Finset.mem_sigma] using hq, rfl⟩) (fun _ _ ↦ rfl)
  rw [show (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, f i j) =
      (∏ i : Fin n, ∏ j ∈ Finset.Iio i, f i j) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, f i j by
    simp_rw [huniv, Finset.prod_union (hdisj _), Finset.prod_mul_distrib], hswap, mul_comm]

/-- Combining off-diagonal differences raised to `θ i - FieldExponent.unit` with the ordered
difference product raised to `FieldExponent.unit` yields off-diagonal differences raised to
`θ i - FieldExponent.half`. -/
theorem prod_erase_fieldPow_sub_mul_Ioi_unit {n : ℕ} (x : Fin n → ℂ) (θ : Fin n → FieldExponent) :
    (∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, fieldPow (x j - x i) (θ i - FieldExponent.unit)) *
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (x j - x i) FieldExponent.unit) =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, fieldPow (x j - x i) (θ i - FieldExponent.half) := by
  have hunit_split :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (x j - x i) FieldExponent.unit) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (x j - x i) FieldExponent.half) *
          ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (x i - x j) FieldExponent.half := by
    rw [show (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (x j - x i) FieldExponent.unit) =
        ∏ i : Fin n, ∏ j ∈ Finset.Ioi i,
          (fieldPow (x j - x i) FieldExponent.half * fieldPow (x i - x j) FieldExponent.half) from
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
        rw [← neg_sub (x j), fieldPow_neg_left, FieldExponent.half_diff, zpow_zero, one_mul,
          ← fieldPow_add, FieldExponent.half_add_half]]; simp_rw [Finset.prod_mul_distrib]
  have hexp : ∀ e : FieldExponent,
      e - FieldExponent.unit + FieldExponent.half = e - FieldExponent.half := fun e ↦ by
    ext
    · simp only [FieldExponent.add_fst, FieldExponent.sub_fst, FieldExponent.unit_fst,
        FieldExponent.half_fst]; ring
    · simp [FieldExponent.sub_diff, FieldExponent.add_diff, FieldExponent.unit_diff,
        FieldExponent.half_diff]
  have hmerge : ∀ (g : Fin n → Fin n → ℂ) (e : Fin n → Fin n → FieldExponent),
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (g i j) (e i j - FieldExponent.unit)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (g i j) FieldExponent.half) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, fieldPow (g i j) (e i j - FieldExponent.half) := fun g e ↦ by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← fieldPow_add, hexp (e i j)]
  rw [prod_univ_erase_eq_prod_Ioi_complex
      (fun i j ↦ fieldPow (x j - x i) (θ i - FieldExponent.unit)),
    prod_univ_erase_eq_prod_Ioi_complex (fun i j ↦ fieldPow (x j - x i) (θ i - FieldExponent.half)),
    hunit_split, ← hmerge (fun i j ↦ x j - x i) (fun i _ ↦ θ i),
    ← hmerge (fun i j ↦ x i - x j) (fun _ j ↦ θ j)]; ring

end FieldPowProd

/-! ### 2. Primary change of variables and Jacobian witnesses -/

section Primary

/-- Exact complex Jacobian determinant of `Polynomial.neretinPrimaryMap z` at `u` when `z` is
injective. -/
theorem neretinPrimaryJacobianDet {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (u : Fin (m + 1) → ℂ) :
    (fderiv ℂ (Polynomial.neretinPrimaryMap z) u).det =
      (-1 : ℂ) ^ (m * (m - 1) / 2) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) /
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α) := by
  rw [(hasFDerivAt_neretinPrimaryMap z u).fderiv, ContinuousLinearMap.det,
    LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_neretinPrimaryJacobianMatrix hz u]

/-- Squared modulus `Complex.fieldPow _ FieldExponent.unit` of the complex Jacobian determinant of
`Polynomial.neretinPrimaryMap z` at `u` when `z` is injective. -/
theorem fieldPow_neretinPrimaryJacobianDet_unit {m : ℕ} {z : Fin m → ℂ}
    (hz : Function.Injective z) (u : Fin (m + 1) → ℂ) :
    fieldPow (fderiv ℂ (Polynomial.neretinPrimaryMap z) u).det FieldExponent.unit =
      (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) /
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit := by
  rw [neretinPrimaryJacobianDet hz u, fieldPow_div, fieldPow_mul, show ∀ k : ℕ,
    fieldPow ((-1 : ℂ) ^ k) FieldExponent.unit = 1 from fun k ↦ by
    rw [fieldPow_unit, norm_pow, norm_neg, norm_one, one_pow, ofReal_one, one_pow],
    one_mul, fieldPow_prod, fieldPow_prod]; simp_rw [fieldPow_prod]

/-- Explicit counterexample witnessing the `1 ≤ p ≤ q ≤ n` indexing discrepancy in the primary
Jacobian formula at `n = 2`, `z = ![0]`, `u = ![0, 1]`. -/
theorem neretinPrimaryJacobianMatrix_le_witness :
    Function.Injective (![0] : Fin 1 → ℂ) ∧
    Function.Injective (![0, 1] : Fin 2 → ℂ) ∧
    (Matrix.neretinPrimaryJacobianMatrix (![0] : Fin 1 → ℂ) (![0, 1] : Fin 2 → ℂ)).det = -1 ∧
    (∏ p : Fin 2, ∏ q ∈ Finset.Ici p, ((![0, 1] : Fin 2 → ℂ) p - ![0, 1] q)) /
      (∏ α : Fin 1, ∏ β ∈ Finset.Ioi α, ((![0] : Fin 1 → ℂ) β - ![0] α)) = 0 := by
  have hz : Function.Injective (![0] : Fin 1 → ℂ) := fun a b _ ↦ Subsingleton.elim a b
  have hu : Function.Injective (![0, 1] : Fin 2 → ℂ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hdet : (Matrix.neretinPrimaryJacobianMatrix (![0] : Fin 1 → ℂ)
      (![0, 1] : Fin 2 → ℂ)).det = -1 := by
    rw [Matrix.det_fin_two, show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl,
      show (1 : Fin 2) = Fin.last 1 from rfl, Matrix.neretinPrimaryJacobianMatrix_apply_castSucc,
      Matrix.neretinPrimaryJacobianMatrix_apply_castSucc,
      Matrix.neretinPrimaryJacobianMatrix_apply_last,
      Matrix.neretinPrimaryJacobianMatrix_apply_last,
      show Finset.univ.erase (0 : Fin 1).castSucc = {1} by decide,
      show Finset.univ.erase (Fin.last 1) = {0} by decide,
      show Finset.univ.erase (0 : Fin 1) = ∅ by decide]
    norm_num
  have hnum : (∏ p : Fin 2, ∏ q ∈ Finset.Ici p, ((![0, 1] : Fin 2 → ℂ) p - ![0, 1] q)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
      (Finset.prod_eq_zero (Finset.mem_Ici.mpr le_rfl) (sub_self _))
  exact ⟨hz, hu, hdet, by rw [hnum, zero_div]⟩

/-- Refutation of the primary Jacobian formula written with `p ≤ q` (`Finset.Ici p`): on
`z = ![0]` and `u = ![0, 1]`, the matrix determinant is `-1` whereas the `p ≤ q` formula evaluates
to `0`. -/
theorem not_det_neretinPrimaryJacobianMatrix_eq_le_formula :
    ¬ ∀ (m : ℕ) (z : Fin m → ℂ) (u : Fin (m + 1) → ℂ),
      Function.Injective z → Function.Injective u →
        (Matrix.neretinPrimaryJacobianMatrix z u).det =
          (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ici p, (u p - u q)) /
            ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α) := by
  intro h; obtain ⟨hz, hu, hdet, hprod⟩ := neretinPrimaryJacobianMatrix_le_witness
  have heq := h 1 ![0] ![0, 1] hz hu; rw [hdet, hprod] at heq; norm_num at heq

/-- Explicit counterexample witnessing the omitted sign `(-1) ^ (m * (m - 1) / 2)` in the primary
Jacobian formula at `n = 3` (`m = 2`), `z = ![0, 1]`, `u = ![0, 1, 2]`: the matrix determinant is
`2` while the unsigned `p < q` quotient equals `-2`. -/
theorem neretinPrimaryJacobianMatrix_unsigned_lt_witness :
    Function.Injective (![0, 1] : Fin 2 → ℂ) ∧
    Function.Injective (![0, 1, 2] : Fin 3 → ℂ) ∧
    (Matrix.neretinPrimaryJacobianMatrix (![0, 1] : Fin 2 → ℂ)
      (![0, 1, 2] : Fin 3 → ℂ)).det = 2 ∧
    (∏ p : Fin 3, ∏ q ∈ Finset.Ioi p, ((![0, 1, 2] : Fin 3 → ℂ) p - ![0, 1, 2] q)) /
      (∏ α : Fin 2, ∏ β ∈ Finset.Ioi α, ((![0, 1] : Fin 2 → ℂ) β - ![0, 1] α)) = -2 := by
  have hz : Function.Injective (![0, 1] : Fin 2 → ℂ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hu : Function.Injective (![0, 1, 2] : Fin 3 → ℂ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hrhs :
      (∏ p : Fin 3, ∏ q ∈ Finset.Ioi p, ((![0, 1, 2] : Fin 3 → ℂ) p - ![0, 1, 2] q)) /
        (∏ α : Fin 2, ∏ β ∈ Finset.Ioi α, ((![0, 1] : Fin 2 → ℂ) β - ![0, 1] α)) = -2 := by
    rw [Fin.prod_univ_three, Fin.prod_univ_two, show Finset.Ioi (0 : Fin 3) = {1, 2} by decide,
      show Finset.Ioi (1 : Fin 3) = {2} by decide, show Finset.Ioi (2 : Fin 3) = ∅ by decide,
      show Finset.Ioi (0 : Fin 2) = {1} by decide, show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    simp only [Fin.isValue, Finset.prod_empty, mul_one, Finset.prod_singleton]
    rw [Finset.prod_pair (by decide)]; norm_num
  have hdet :
      (Matrix.neretinPrimaryJacobianMatrix (![0, 1] : Fin 2 → ℂ)
        (![0, 1, 2] : Fin 3 → ℂ)).det = 2 := by
    rw [Matrix.det_neretinPrimaryJacobianMatrix hz, mul_div_assoc, hrhs]; norm_num
  exact ⟨hz, hu, hdet, hrhs⟩

/-- Refutation of the unsigned `p < q` primary Jacobian formula: at `m = 2`, `z = ![0, 1]`, and
`u = ![0, 1, 2]`, the Jacobian determinant is `2` while the unsigned formula yields `-2`. -/
theorem not_det_neretinPrimaryJacobianMatrix_eq_unsigned_lt_formula :
    ¬ ∀ (m : ℕ) (z : Fin m → ℂ) (u : Fin (m + 1) → ℂ),
      Function.Injective z → Function.Injective u →
        (Matrix.neretinPrimaryJacobianMatrix z u).det =
          (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q)) /
            ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α) := by
  intro h; obtain ⟨hz, hu, hdet, hrhs⟩ := neretinPrimaryJacobianMatrix_unsigned_lt_witness
  have heq := h 2 ![0, 1] ![0, 1, 2] hz hu; rw [hdet, hrhs] at heq; norm_num at heq

/-- Primary Step 4 specialization for `∏ p, fieldPow (u p) (σ - FieldExponent.unit)` in terms of
`Polynomial.neretinPrimaryMap z u`. -/
theorem prod_u_sub_zero {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (u : Fin (m + 1) → ℂ) (σ : FieldExponent) :
    (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit)) =
      (∏ α : Fin m, fieldPow (z α) (σ - FieldExponent.unit)) *
        fieldPow (Polynomial.neretinPrimaryMap z u (Fin.last m) -
          ∑ α : Fin m, Polynomial.neretinPrimaryMap z u α.castSucc / z α)
          (σ - FieldExponent.unit) := by
  have heval := Polynomial.prod_add_eq_neretinPrimary_eval hz u (a := (0 : ℂ))
    (fun β ↦ by simpa only [add_zero] using hz0 β)
  simp only [add_zero, zero_add] at heval
  rw [← fieldPow_prod, heval, fieldPow_mul, fieldPow_prod, mul_comm]
  simp only [Polynomial.neretinPrimaryMap_apply_last, Polynomial.neretinPrimaryMap_apply_castSucc]

/-- Primary Step 4 specialization for `∏ p, fieldPow (1 - u p) (τ - FieldExponent.unit)` in terms
of `Polynomial.neretinPrimaryMap z u`. -/
theorem prod_one_sub_u {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz1 : ∀ α, z α ≠ 1) (u : Fin (m + 1) → ℂ) (τ : FieldExponent) :
    (∏ p : Fin (m + 1), fieldPow (1 - u p) (τ - FieldExponent.unit)) =
      (∏ α : Fin m, fieldPow (1 - z α) (τ - FieldExponent.unit)) *
        fieldPow (1 - Polynomial.neretinPrimaryMap z u (Fin.last m) -
          ∑ α : Fin m, Polynomial.neretinPrimaryMap z u α.castSucc / (1 - z α))
          (τ - FieldExponent.unit) := by
  have heval := Polynomial.prod_add_eq_neretinPrimary_eval hz u (a := (-1 : ℂ))
    (fun β ↦ by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr (hz1 β))
  have hu_flip : (∏ p : Fin (m + 1), (1 - u p)) =
      (-1 : ℂ) ^ (m + 1) * ∏ p : Fin (m + 1), (u p + (-1)) := by
    rw [show (∏ p : Fin (m + 1), (1 - u p)) = ∏ p : Fin (m + 1), (-1 : ℂ) * (u p + (-1)) from
      Finset.prod_congr rfl fun _ _ ↦ by ring, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin]
  have hz_flip : (∏ α : Fin m, (z α + (-1))) = (-1 : ℂ) ^ m * ∏ α : Fin m, (1 - z α) := by
    rw [show (∏ α : Fin m, (z α + (-1))) = ∏ α : Fin m, (-1 : ℂ) * (1 - z α) from
      Finset.prod_congr rfl fun _ _ ↦ by ring, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_fin]
  have hsum_flip : (-1 + Polynomial.neretinPrimaryY z u -
        ∑ α : Fin m, Polynomial.neretinPrimaryX z u α / (z α + (-1))) =
      -(1 - Polynomial.neretinPrimaryY z u -
        ∑ α : Fin m, Polynomial.neretinPrimaryX z u α / (1 - z α)) := by
    simp_rw [show ∀ α : Fin m, Polynomial.neretinPrimaryX z u α / (z α + (-1)) =
      -(Polynomial.neretinPrimaryX z u α / (1 - z α)) from fun α ↦ by
      rw [show z α + (-1) = -(1 - z α) by ring, div_neg], Finset.sum_neg_distrib]; ring
  have hsign : (-1 : ℂ) ^ (m + 1) * ((-1 : ℂ) * (-1 : ℂ) ^ m) = 1 := by
    rw [← pow_succ', ← sq, ← pow_mul, mul_comm (m + 1) 2, pow_mul]; simp
  have hprod_eq : (∏ p : Fin (m + 1), (1 - u p)) =
      (1 - Polynomial.neretinPrimaryY z u -
        ∑ α : Fin m, Polynomial.neretinPrimaryX z u α / (1 - z α)) * ∏ α : Fin m, (1 - z α) := by
    rw [hu_flip, heval, hz_flip, hsum_flip]
    linear_combination (1 - Polynomial.neretinPrimaryY z u -
      ∑ α : Fin m, Polynomial.neretinPrimaryX z u α / (1 - z α)) * (∏ α : Fin m, (1 - z α)) * hsign
  rw [← fieldPow_prod, hprod_eq, fieldPow_mul, fieldPow_prod, mul_comm]
  simp [Polynomial.neretinPrimaryMap_apply_last, Polynomial.neretinPrimaryMap_apply_castSucc]

/-- Primary Step 4 specialization for `∏ α, ∏ p, fieldPow (u p - z α) (θ α - FieldExponent.unit)`
in terms of `Polynomial.neretinPrimaryMap z u`. -/
theorem prod_u_sub_z {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (u : Fin (m + 1) → ℂ) (θ : Fin m → FieldExponent) :
    (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) =
      (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
        (∏ α : Fin m, fieldPow (Polynomial.neretinPrimaryMap z u α.castSucc)
          (θ α - FieldExponent.unit)) *
        ∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z β - z α) (θ α - FieldExponent.unit) := by
  have hrow : ∀ α : Fin m,
      (∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) =
        (-1 : ℂ) ^ (θ α).diff *
          fieldPow (Polynomial.neretinPrimaryMap z u α.castSucc) (θ α - FieldExponent.unit) *
          ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α - FieldExponent.unit) := fun α ↦ by
    have hden : (∏ β ∈ Finset.univ.erase α, (z β - z α)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun β hβ ↦ sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hβ))
    have hprod : (∏ p : Fin (m + 1), (u p - z α)) =
        (-(Polynomial.neretinPrimaryX z u α)) * ∏ β ∈ Finset.univ.erase α, (z β - z α) := by
      rw [Polynomial.neretinPrimaryX_def]; field_simp [hden]
    rw [← fieldPow_prod, hprod, fieldPow_mul, fieldPow_neg_left, FieldExponent.sub_diff,
      FieldExponent.unit_diff, sub_zero, fieldPow_prod, Polynomial.neretinPrimaryMap_apply_castSucc]
  simp_rw [hrow, Finset.prod_mul_distrib]
  have hsign : (∏ α : Fin m, (-1 : ℂ) ^ (θ α).diff) = (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) := by
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  rw [hsign]

/-- Complete Steps 1–4 pullback of the primary Selberg integrand to
`Polynomial.neretinPrimaryMap z u` times the real Jacobian factor of
`Polynomial.neretinPrimaryMap z`. -/
theorem neretinPrimaryIntegrand_pullback {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (u : Fin (m + 1) → ℂ)
    (σ τ : FieldExponent) (θ : Fin m → FieldExponent) :
    (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
        fieldPow (1 - u p) (τ - FieldExponent.unit)) *
      (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
      (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) =
      ((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) •
      ((-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
        (∏ α : Fin m, fieldPow (z α) (σ - FieldExponent.unit) *
          fieldPow (1 - z α) (τ - FieldExponent.unit)) *
        (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z β - z α) (θ α - FieldExponent.half)) *
        (fieldPow (Polynomial.neretinPrimaryMap z u (Fin.last m) -
          ∑ α : Fin m, Polynomial.neretinPrimaryMap z u α.castSucc / z α)
            (σ - FieldExponent.unit) *
          fieldPow (1 - Polynomial.neretinPrimaryMap z u (Fin.last m) -
            ∑ α : Fin m, Polynomial.neretinPrimaryMap z u α.castSucc / (1 - z α))
            (τ - FieldExponent.unit) *
          ∏ α : Fin m, fieldPow (Polynomial.neretinPrimaryMap z u α.castSucc)
            (θ α - FieldExponent.unit))) := by
  have hz_den_pos : 0 < ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2 :=
    Finset.prod_pos fun α _ ↦ Finset.prod_pos fun β hβ ↦
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp hβ).ne')))
  have hjac_cancel :
      (((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
          ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2 : ℝ) : ℂ) *
        (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit) =
      ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit := by
    simp only [fieldPow_unit, ← ofReal_pow, ← ofReal_prod, ← ofReal_mul,
      div_mul_cancel₀ _ hz_den_pos.ne']
  rw [Finset.prod_mul_distrib, prod_u_sub_zero hz hz0 u σ, prod_one_sub_u hz hz1 u τ,
    prod_u_sub_z hz u θ, real_smul, ← hjac_cancel, ← prod_erase_fieldPow_sub_mul_Ioi_unit z θ,
    Finset.prod_mul_distrib]
  ring

/-! ### 3. Step 5 affine linear change of variables -/

/-- The Step 5 complex-linear equivalence on `Fin (m + 1) → ℂ` mapping `(t, s)`
(`t α = v α.castSucc`, `s = v (Fin.last m)`) to `x α = z α * (1 - z α) * t α`,
`y = s + ∑ α, (1 - z α) * t α`. -/
noncomputable def neretinStep5Equiv {m : ℕ} (z : Fin m → ℂ)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) :
    (Fin (m + 1) → ℂ) ≃L[ℂ] (Fin (m + 1) → ℂ) where
  toFun v := Fin.snoc (fun α : Fin m ↦ z α * (1 - z α) * v α.castSucc)
    (v (Fin.last m) + ∑ α : Fin m, (1 - z α) * v α.castSucc)
  invFun w := Fin.snoc (fun α : Fin m ↦ w α.castSucc / (z α * (1 - z α)))
    (w (Fin.last m) - ∑ α : Fin m, w α.castSucc / z α)
  map_add' u v := by
    ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i
    · simp only [Pi.add_apply, Fin.snoc_last]; simp_rw [mul_add, Finset.sum_add_distrib]; ring
    · simp only [Pi.add_apply, Fin.snoc_castSucc]; ring
  map_smul' c v := by
    ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i
    · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_last]
      rw [show (∑ α : Fin m, (1 - z α) * (c * v α.castSucc)) =
        c * ∑ α : Fin m, (1 - z α) * v α.castSucc from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring
    · simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Fin.snoc_castSucc]; ring
  left_inv v := by
    ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      simp_rw [show ∀ α : Fin m, z α * (1 - z α) * v α.castSucc / z α =
        (1 - z α) * v α.castSucc from fun α ↦ by have h0 := hz0 α; field_simp [h0]]; ring
    · simp only [Fin.snoc_castSucc]
      have h0 := hz0 α; have h1 : 1 - z α ≠ 0 := sub_ne_zero.mpr (hz1 α).symm; field_simp [h0, h1]
  right_inv w := by
    ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      simp_rw [show ∀ α : Fin m, (1 - z α) * (w α.castSucc / (z α * (1 - z α))) =
        w α.castSucc / z α from fun α ↦ by
        have h0 := hz0 α; have h1 : 1 - z α ≠ 0 := sub_ne_zero.mpr (hz1 α).symm
        field_simp [h0, h1]]; ring
    · simp only [Fin.snoc_castSucc]
      have h0 := hz0 α; have h1 : 1 - z α ≠ 0 := sub_ne_zero.mpr (hz1 α).symm; field_simp [h0, h1]
  continuous_toFun := continuous_pi_iff.mpr <| Fin.lastCases
    (by simp only [Fin.snoc_last]; fun_prop) (fun α ↦ by simp only [Fin.snoc_castSucc]; fun_prop)
  continuous_invFun := continuous_pi_iff.mpr <| Fin.lastCases
    (by simp only [Fin.snoc_last]; fun_prop) (fun α ↦ by simp only [Fin.snoc_castSucc]; fun_prop)

/-- Unfolding identity for `neretinStep5Equiv`. -/
theorem neretinStep5Equiv_def {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1)
    (v : Fin (m + 1) → ℂ) :
    neretinStep5Equiv z hz0 hz1 v =
      Fin.snoc (fun α : Fin m ↦ z α * (1 - z α) * v α.castSucc)
        (v (Fin.last m) + ∑ α : Fin m, (1 - z α) * v α.castSucc) := rfl

/-- First `m` coordinates of `neretinStep5Equiv`. -/
@[simp, grind =]
theorem neretinStep5Equiv_apply_castSucc {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (v : Fin (m + 1) → ℂ) (α : Fin m) :
    neretinStep5Equiv z hz0 hz1 v α.castSucc = z α * (1 - z α) * v α.castSucc := by
  simp [neretinStep5Equiv_def]

/-- Last coordinate of `neretinStep5Equiv`. -/
@[simp, grind =]
theorem neretinStep5Equiv_apply_last {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (v : Fin (m + 1) → ℂ) :
    neretinStep5Equiv z hz0 hz1 v (Fin.last m) =
      v (Fin.last m) + ∑ α : Fin m, (1 - z α) * v α.castSucc := by simp [neretinStep5Equiv_def]

/-- Evaluation of `neretinStep5Equiv` on `Fin.snoc t s`. -/
@[simp]
theorem neretinStep5Equiv_apply_snoc {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (t : Fin m → ℂ) (s : ℂ) :
    neretinStep5Equiv z hz0 hz1 (Fin.snoc t s) =
      Fin.snoc (fun α : Fin m ↦ z α * (1 - z α) * t α) (s + ∑ α : Fin m, (1 - z α) * t α) := by
  ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i <;> simp

/-- First `m` coordinates of `(neretinStep5Equiv z hz0 hz1).symm`. -/
@[simp, grind =]
theorem neretinStep5Equiv_symm_apply_castSucc {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (w : Fin (m + 1) → ℂ) (α : Fin m) :
    (neretinStep5Equiv z hz0 hz1).symm w α.castSucc = w α.castSucc / (z α * (1 - z α)) := by
  have h := congrFun ((neretinStep5Equiv z hz0 hz1).apply_symm_apply w) α.castSucc
  rw [neretinStep5Equiv_apply_castSucc] at h
  have h0 := hz0 α; have h1 : 1 - z α ≠ 0 := sub_ne_zero.mpr (hz1 α).symm
  field_simp [h0, h1]; linear_combination h

/-- Last coordinate of `(neretinStep5Equiv z hz0 hz1).symm`. -/
@[simp, grind =]
theorem neretinStep5Equiv_symm_apply_last {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (w : Fin (m + 1) → ℂ) :
    (neretinStep5Equiv z hz0 hz1).symm w (Fin.last m) =
      w (Fin.last m) - ∑ α : Fin m, w α.castSucc / z α := by
  have h := congrFun ((neretinStep5Equiv z hz0 hz1).apply_symm_apply w) (Fin.last m)
  rw [neretinStep5Equiv_apply_last] at h
  simp_rw [show ∀ α : Fin m, (1 - z α) * (neretinStep5Equiv z hz0 hz1).symm w α.castSucc =
    w α.castSucc / z α from fun α ↦ by
    rw [neretinStep5Equiv_symm_apply_castSucc]
    have h0 := hz0 α; have h1 : 1 - z α ≠ 0 := sub_ne_zero.mpr (hz1 α).symm
    field_simp [h0, h1]] at h
  linear_combination h

/-- Evaluation of `(neretinStep5Equiv z hz0 hz1).symm` on `Fin.snoc x y`. -/
@[simp]
theorem neretinStep5Equiv_symm_apply_snoc {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (x : Fin m → ℂ) (y : ℂ) :
    (neretinStep5Equiv z hz0 hz1).symm (Fin.snoc x y) =
      Fin.snoc (fun α : Fin m ↦ x α / (z α * (1 - z α))) (y - ∑ α : Fin m, x α / z α) := by
  ext i; refine Fin.lastCases ?_ (fun α ↦ ?_) i <;> simp

/-- Simplification of `y - ∑ α, x α / z α` under `neretinStep5Equiv`. -/
theorem neretinStep5Equiv_last_sub_sum {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (v : Fin (m + 1) → ℂ) :
    neretinStep5Equiv z hz0 hz1 v (Fin.last m) -
        ∑ α : Fin m, neretinStep5Equiv z hz0 hz1 v α.castSucc / z α =
      v (Fin.last m) := by
  simp only [neretinStep5Equiv_apply_last, neretinStep5Equiv_apply_castSucc]
  simp_rw [show ∀ α : Fin m, z α * (1 - z α) * v α.castSucc / z α =
    (1 - z α) * v α.castSucc from fun α ↦ by have h0 := hz0 α; field_simp [h0]]
  ring

/-- Simplification of `1 - y - ∑ α, x α / (1 - z α)` under `neretinStep5Equiv`. -/
theorem neretinStep5Equiv_one_sub_last_sub_sum {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (v : Fin (m + 1) → ℂ) :
    1 - neretinStep5Equiv z hz0 hz1 v (Fin.last m) -
        ∑ α : Fin m, neretinStep5Equiv z hz0 hz1 v α.castSucc / (1 - z α) =
      1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc := by
  simp only [neretinStep5Equiv_apply_last, neretinStep5Equiv_apply_castSucc]
  simp_rw [show ∀ α : Fin m, z α * (1 - z α) * v α.castSucc / (1 - z α) = z α * v α.castSucc
    from fun α ↦ by have h1 : 1 - z α ≠ 0 := sub_ne_zero.mpr (hz1 α).symm; field_simp [h1]]
  have hsum : (∑ α : Fin m, (1 - z α) * v α.castSucc) + ∑ α : Fin m, z α * v α.castSucc =
      ∑ α : Fin m, v α.castSucc := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination -hsum

/-- Complex linear determinant of `neretinStep5Equiv`. -/
theorem det_neretinStep5Equiv {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) :
    LinearMap.det (neretinStep5Equiv z hz0 hz1 : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)) =
      ∏ α : Fin m, z α * (1 - z α) := by
  classical
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of (Fin.snoc
    (fun α : Fin m ↦ fun j : Fin (m + 1) ↦ if j = α.castSucc then z α * (1 - z α) else 0)
    (Fin.snoc (fun α : Fin m ↦ 1 - z α) 1))
  have hlin : (neretinStep5Equiv z hz0 hz1 : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)) =
      Matrix.toLin' M := by
    refine LinearMap.ext fun v ↦ funext fun i ↦ Fin.lastCases ?_ (fun α ↦ ?_) i
    · change neretinStep5Equiv z hz0 hz1 v (Fin.last m) = (Matrix.mulVec M v) (Fin.last m)
      rw [neretinStep5Equiv_apply_last, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
      simp [M, add_comm]
    · change neretinStep5Equiv z hz0 hz1 v α.castSucc = (Matrix.mulVec M v) α.castSucc
      rw [neretinStep5Equiv_apply_castSucc, Matrix.mulVec, dotProduct]; simp [M]
  have htri : M.IsLowerTriangular := fun i j hij ↦ by
    change i < j at hij
    cases i using Fin.lastCases with
    | last => exact False.elim (Fin.not_lt.mpr (Fin.le_last j) hij)
    | cast α => have hne : j ≠ α.castSucc := hij.ne'; simp [M, hne]
  rw [hlin, LinearMap.det_toLin', Matrix.det_of_isLowerTriangular M htri, Fin.prod_univ_castSucc]
  simp [M]

/-- Real linear determinant of `neretinStep5Equiv`, restricted to `ℝ`-scalars. -/
theorem det_restrictScalars_neretinStep5Equiv {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) :
    LinearMap.det ((neretinStep5Equiv z hz0 hz1 :
        (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)).restrictScalars ℝ) =
      ∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars_eq_normSq, det_neretinStep5Equiv, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [normSq_mul, normSq_eq_norm_sq, normSq_eq_norm_sq]

private lemma step5Jac_pos {m : ℕ} {z : Fin m → ℂ} (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) :
    0 < ∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2 :=
  Finset.prod_pos fun α _ ↦ mul_pos (sq_pos_of_pos (norm_pos_iff.mpr (hz0 α)))
    (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz1 α).symm)))

private lemma map_volume_neretinStep5Equiv {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) :
    Measure.map (neretinStep5Equiv z hz0 hz1) (volume : Measure (Fin (m + 1) → ℂ)) =
      ENNReal.ofReal (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2)⁻¹ •
        (volume : Measure (Fin (m + 1) → ℂ)) := by
  let L : (Fin (m + 1) → ℂ) →ₗ[ℝ] (Fin (m + 1) → ℂ) :=
    (neretinStep5Equiv z hz0 hz1 : (Fin (m + 1) → ℂ) →ₗ[ℂ] (Fin (m + 1) → ℂ)).restrictScalars ℝ
  have hpos := step5Jac_pos hz0 hz1
  have hL_det : LinearMap.det L = ∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2 :=
    det_restrictScalars_neretinStep5Equiv z hz0 hz1
  change Measure.map L volume = _
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (hL_det ▸ hpos.ne'), hL_det,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]

/-- `neretinStep5Equiv` preserves Bochner integrability on `Fin (m + 1) → ℂ`. -/
theorem integrable_neretinStep5Equiv_iff {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (f : (Fin (m + 1) → ℂ) → E) :
    Integrable (fun v ↦ f (neretinStep5Equiv z hz0 hz1 v)) ↔ Integrable f := by
  let e : (Fin (m + 1) → ℂ) ≃ᵐ (Fin (m + 1) → ℂ) :=
    (neretinStep5Equiv z hz0 hz1).toHomeomorph.toMeasurableEquiv
  rw [show (fun v ↦ f (neretinStep5Equiv z hz0 hz1 v)) = f ∘ e from rfl, ← integrable_map_equiv e f]
  change Integrable f (Measure.map (neretinStep5Equiv z hz0 hz1) volume) ↔ Integrable f
  rw [map_volume_neretinStep5Equiv z hz0 hz1, integrable_smul_measure
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (step5Jac_pos hz0 hz1))).ne' ENNReal.ofReal_ne_top]

/-- Lebesgue integral change-of-variables formula for `neretinStep5Equiv`. -/
theorem lintegral_neretinStep5Equiv {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (g : (Fin (m + 1) → ℂ) → ℝ≥0∞) :
    ∫⁻ w : Fin (m + 1) → ℂ, g w =
      ENNReal.ofReal (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2) *
        ∫⁻ v : Fin (m + 1) → ℂ, g (neretinStep5Equiv z hz0 hz1 v) := by
  let e : (Fin (m + 1) → ℂ) ≃ᵐ (Fin (m + 1) → ℂ) :=
    (neretinStep5Equiv z hz0 hz1).toHomeomorph.toMeasurableEquiv
  have hpos := step5Jac_pos hz0 hz1
  have hlin : ∫⁻ v, g (neretinStep5Equiv z hz0 hz1 v) =
      (ENNReal.ofReal (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2))⁻¹ * ∫⁻ w, g w := by
    rw [show (fun v ↦ g (neretinStep5Equiv z hz0 hz1 v)) = fun v ↦ g (e v) from rfl,
      ← lintegral_map_equiv g e]
    change ∫⁻ w, g w ∂Measure.map (neretinStep5Equiv z hz0 hz1) volume = _
    rw [map_volume_neretinStep5Equiv z hz0 hz1, lintegral_smul_measure, smul_eq_mul,
      ENNReal.ofReal_inv_of_pos hpos]
  rw [hlin, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top, one_mul]

/-- Bochner integral change-of-variables formula for `neretinStep5Equiv`. -/
theorem integral_neretinStep5Equiv {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (f : (Fin (m + 1) → ℂ) → E) :
    ∫ w : Fin (m + 1) → ℂ, f w =
      (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2) •
        ∫ v : Fin (m + 1) → ℂ, f (neretinStep5Equiv z hz0 hz1 v) := by
  classical
  by_cases hE : CompleteSpace E
  · let e : (Fin (m + 1) → ℂ) ≃ᵐ (Fin (m + 1) → ℂ) :=
      (neretinStep5Equiv z hz0 hz1).toHomeomorph.toMeasurableEquiv
    have hpos := step5Jac_pos hz0 hz1
    have hlin : ∫ v, f (neretinStep5Equiv z hz0 hz1 v) =
        (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2)⁻¹ • ∫ w, f w := by
      rw [show (fun v ↦ f (neretinStep5Equiv z hz0 hz1 v)) = fun v ↦ f (e v) from rfl,
        ← integral_map_equiv e f]
      change ∫ w, f w ∂Measure.map (neretinStep5Equiv z hz0 hz1) volume = _
      rw [map_volume_neretinStep5Equiv z hz0 hz1, integral_smul_measure,
        ENNReal.toReal_ofReal (inv_nonneg.mpr hpos.le)]
    rw [hlin, smul_inv_smul₀ hpos.ne']
  · simp [integral_of_not_completeSpace, hE]

private noncomputable def primaryIntegrand {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (u : Fin (m + 1) → ℂ) : ℂ :=
  (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
      fieldPow (1 - u p) (τ - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
    (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit)

private noncomputable def primaryDirichlet {m : ℕ} (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (v : Fin (m + 1) → ℂ) : ℂ :=
  fieldPow (v (Fin.last m)) (σ - FieldExponent.unit) *
    (∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit)) *
    fieldPow (1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc) (τ - FieldExponent.unit)

private noncomputable def primaryStep5Prefactor {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) : ℂ :=
  (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
    (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
      fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α - FieldExponent.half))

private lemma primaryStep5Prefactor_ne_zero {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) : primaryStep5Prefactor z σ τ θ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (Finset.prod_ne_zero_iff.mpr fun α _ ↦ mul_ne_zero (fieldPow_ne_zero (hz0 α) _)
      (fieldPow_ne_zero (sub_ne_zero.mpr (hz1 α).symm) _)))
    (Finset.prod_ne_zero_iff.mpr fun α _ ↦ Finset.prod_ne_zero_iff.mpr fun _ hβ ↦
      fieldPow_ne_zero (sub_ne_zero.mpr (hz.ne (Finset.ne_of_mem_erase hβ)))
        (θ α - FieldExponent.half))

private noncomputable def primaryStep4Target {m : ℕ} (z : Fin m → ℂ) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) (w : Fin (m + 1) → ℂ) : ℂ :=
  (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
    (∏ α : Fin m, fieldPow (z α) (σ - FieldExponent.unit) *
      fieldPow (1 - z α) (τ - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α - FieldExponent.half)) *
    (fieldPow (w (Fin.last m) - ∑ α : Fin m, w α.castSucc / z α) (σ - FieldExponent.unit) *
      fieldPow (1 - w (Fin.last m) - ∑ α : Fin m, w α.castSucc / (1 - z α))
        (τ - FieldExponent.unit) *
      ∏ α : Fin m, fieldPow (w α.castSucc) (θ α - FieldExponent.unit))

private lemma primaryIntegrand_eq_pullback {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (σ τ : FieldExponent) (θ : Fin m → FieldExponent) :
    primaryIntegrand z σ τ θ = fun u ↦
      ((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) •
        primaryStep4Target z σ τ θ (Polynomial.neretinPrimaryMap z u) :=
  funext fun u ↦ neretinPrimaryIntegrand_pullback hz hz0 hz1 u σ τ θ

private lemma primaryStep4Target_comp_step5 {m : ℕ} (z : Fin m → ℂ) (hz0 : ∀ α, z α ≠ 0)
    (hz1 : ∀ α, z α ≠ 1) (σ τ : FieldExponent) (θ : Fin m → FieldExponent) (v : Fin (m + 1) → ℂ) :
    (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2) •
        primaryStep4Target z σ τ θ (neretinStep5Equiv z hz0 hz1 v) =
      primaryStep5Prefactor z σ τ θ * primaryDirichlet σ τ θ v := by
  have hjac : ((∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2 : ℝ) : ℂ) =
      ∏ α : Fin m, fieldPow (z α * (1 - z α)) FieldExponent.unit := by
    simp only [ofReal_prod, ofReal_mul, ofReal_pow, fieldPow_unit, norm_mul]
    exact Finset.prod_congr rfl fun _ _ ↦ by ring
  have hmerge : (∏ α : Fin m, fieldPow (z α) (σ - FieldExponent.unit) *
        fieldPow (1 - z α) (τ - FieldExponent.unit)) *
      ((∏ α : Fin m, fieldPow (z α * (1 - z α)) FieldExponent.unit) *
        ∏ α : Fin m, fieldPow (z α * (1 - z α)) (θ α - FieldExponent.unit)) =
      ∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
        fieldPow (1 - z α) (τ + θ α - FieldExponent.unit) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [show fieldPow (z α * (1 - z α)) FieldExponent.unit *
        fieldPow (z α * (1 - z α)) (θ α - FieldExponent.unit) =
        fieldPow (z α) (θ α) * fieldPow (1 - z α) (θ α) by
      rw [← fieldPow_add, add_sub_cancel, fieldPow_mul],
      ← show fieldPow (z α) (σ - FieldExponent.unit) * fieldPow (z α) (θ α) =
        fieldPow (z α) (σ + θ α - FieldExponent.unit) by
        rw [← fieldPow_add, show σ - FieldExponent.unit + θ α = σ + θ α - FieldExponent.unit by
          abel],
      ← show fieldPow (1 - z α) (τ - FieldExponent.unit) * fieldPow (1 - z α) (θ α) =
        fieldPow (1 - z α) (τ + θ α - FieldExponent.unit) by
        rw [← fieldPow_add, show τ - FieldExponent.unit + θ α = τ + θ α - FieldExponent.unit by
          abel]]; ring
  have hprod_v : (∏ α : Fin m,
        fieldPow (neretinStep5Equiv z hz0 hz1 v α.castSucc) (θ α - FieldExponent.unit)) =
      (∏ α : Fin m, fieldPow (z α * (1 - z α)) (θ α - FieldExponent.unit)) *
        ∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ by rw [neretinStep5Equiv_apply_castSucc, fieldPow_mul]
  rw [real_smul, hjac, primaryStep4Target, neretinStep5Equiv_last_sub_sum,
    neretinStep5Equiv_one_sub_last_sub_sum, hprod_v, primaryStep5Prefactor, primaryDirichlet,
    ← hmerge]; ring

/-- Equivalence of Bochner integrability between the primary Selberg integrand and the Step 5
Dirichlet integrand. -/
theorem integrable_neretinPrimary_step5_iff {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) :
    Integrable (fun u : Fin (m + 1) → ℂ ↦
        (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
            fieldPow (1 - u p) (τ - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
          (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit)) ↔
      Integrable (fun v : Fin (m + 1) → ℂ ↦
        fieldPow (v (Fin.last m)) (σ - FieldExponent.unit) *
          (∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit)) *
          fieldPow (1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc)
            (τ - FieldExponent.unit)) := by
  change Integrable (primaryIntegrand z σ τ θ) ↔ Integrable (primaryDirichlet σ τ θ)
  have hjac_ne : (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2) ≠ 0 := (step5Jac_pos hz0 hz1).ne'
  have hpre_ne := primaryStep5Prefactor_ne_zero hz hz0 hz1 σ τ θ
  rw [primaryIntegrand_eq_pullback hz hz0 hz1 σ τ θ,
    integrable_neretinPrimaryMap_iff hz (primaryStep4Target z σ τ θ),
    ← integrable_neretinStep5Equiv_iff z hz0 hz1 (primaryStep4Target z σ τ θ),
    ← integrable_smul_iff hjac_ne]
  change Integrable (fun v ↦ (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2) •
    primaryStep4Target z σ τ θ (neretinStep5Equiv z hz0 hz1 v)) ↔ _
  rw [funext (primaryStep4Target_comp_step5 z hz0 hz1 σ τ θ)]
  exact integrable_const_mul_iff hpre_ne.isUnit _

/-- Lebesgue integral reduction of the primary Selberg integrand norm via
`Complex.lintegral_neretinPrimaryMap` and `Complex.lintegral_neretinStep5Equiv`. -/
theorem lintegral_neretinPrimary_step5 {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) :
    ∫⁻ u : Fin (m + 1) → ℂ,
        ‖(∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
            fieldPow (1 - u p) (τ - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
          (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p,
            fieldPow (u p - u q) FieldExponent.unit)‖ₑ =
      ((m + 1).factorial : ℝ≥0∞) *
        ‖(-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
          (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
            fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
            fieldPow (z β - z α) (θ α - FieldExponent.half))‖ₑ *
        ∫⁻ v : Fin (m + 1) → ℂ,
          ‖fieldPow (v (Fin.last m)) (σ - FieldExponent.unit) *
            (∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit)) *
            fieldPow (1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc)
              (τ - FieldExponent.unit)‖ₑ := by
  change ∫⁻ u, ‖primaryIntegrand z σ τ θ u‖ₑ =
    ((m + 1).factorial : ℝ≥0∞) * ‖primaryStep5Prefactor z σ τ θ‖ₑ *
      ∫⁻ v, ‖primaryDirichlet σ τ θ v‖ₑ
  have heq : (fun u ↦ ‖primaryIntegrand z σ τ θ u‖ₑ) = fun u ↦
      ENNReal.ofReal ((∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) /
        ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) *
        ‖primaryStep4Target z σ τ θ (Polynomial.neretinPrimaryMap z u)‖ₑ := funext fun u ↦ by
    rw [primaryIntegrand_eq_pullback hz hz0 hz1 σ τ θ, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))]
  have hstep5_enorm : ∀ v : Fin (m + 1) → ℂ,
      ENNReal.ofReal (∏ α : Fin m, ‖z α‖ ^ 2 * ‖1 - z α‖ ^ 2) *
          ‖primaryStep4Target z σ τ θ (neretinStep5Equiv z hz0 hz1 v)‖ₑ =
        ‖primaryStep5Prefactor z σ τ θ‖ₑ * ‖primaryDirichlet σ τ θ v‖ₑ := fun v ↦ by
    rw [← abs_of_nonneg (step5Jac_pos hz0 hz1).le, ← Real.eNorm_eq_ofReal_abs, ← eNorm_smul,
      primaryStep4Target_comp_step5 z hz0 hz1 σ τ θ v, eNorm_mul]
  rw [heq, lintegral_neretinPrimaryMap hz (fun w ↦ ‖primaryStep4Target z σ τ θ w‖ₑ),
    lintegral_neretinStep5Equiv z hz0 hz1 (fun w ↦ ‖primaryStep4Target z σ τ θ w‖ₑ),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp_rw [hstep5_enorm]; rw [lintegral_const_mul' _ _ eNorm_ne_top, ← mul_assoc]

/-- Bochner integral reduction of the primary Selberg integral via
`Complex.integral_neretinPrimaryMap` and `Complex.integral_neretinStep5Equiv`. -/
theorem integral_neretinPrimary_step5 {m : ℕ} {z : Fin m → ℂ} (hz : Function.Injective z)
    (hz0 : ∀ α, z α ≠ 0) (hz1 : ∀ α, z α ≠ 1) (σ τ : FieldExponent)
    (θ : Fin m → FieldExponent) :
    ∫ u : Fin (m + 1) → ℂ,
        (∏ p : Fin (m + 1), fieldPow (u p) (σ - FieldExponent.unit) *
            fieldPow (1 - u p) (τ - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (u p - z α) (θ α - FieldExponent.unit)) *
          (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) =
      ((m + 1).factorial : ℂ) * (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
        (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
          fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
        (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α,
          fieldPow (z β - z α) (θ α - FieldExponent.half)) *
        ∫ v : Fin (m + 1) → ℂ,
          fieldPow (v (Fin.last m)) (σ - FieldExponent.unit) *
            (∏ α : Fin m, fieldPow (v α.castSucc) (θ α - FieldExponent.unit)) *
            fieldPow (1 - v (Fin.last m) - ∑ α : Fin m, v α.castSucc)
              (τ - FieldExponent.unit) := by
  change ∫ u, primaryIntegrand z σ τ θ u = _
  rw [primaryIntegrand_eq_pullback hz hz0 hz1 σ τ θ,
    integral_neretinPrimaryMap hz (primaryStep4Target z σ τ θ),
    integral_neretinStep5Equiv z hz0 hz1 (primaryStep4Target z σ τ θ), ← integral_smul]
  simp_rw [primaryStep4Target_comp_step5 z hz0 hz1 σ τ θ]
  rw [integral_const_mul, real_smul, primaryStep5Prefactor]
  change _ = ((m + 1).factorial : ℂ) * (-1 : ℂ) ^ (∑ α : Fin m, (θ α).diff) *
    (∏ α : Fin m, fieldPow (z α) (σ + θ α - FieldExponent.unit) *
      fieldPow (1 - z α) (τ + θ α - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ β ∈ Finset.univ.erase α, fieldPow (z β - z α) (θ α - FieldExponent.half)) *
    ∫ v, primaryDirichlet σ τ θ v
  push_cast; ring

end Primary

/-! ### 4. Dual change of variables and Jacobian witness -/

section Dual

/-- Exact complex Jacobian determinant of `Polynomial.neretinDualMap u` at `z` when `u` is
injective. -/
theorem neretinDualJacobianDet {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (z : Fin m → ℂ) :
    (fderiv ℂ (Polynomial.neretinDualMap u) z).det =
      (-1 : ℂ) ^ (m * (m + 1) / 2) *
        (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α)) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
  rw [(hasFDerivAt_neretinDualMap u z).fderiv, ContinuousLinearMap.det,
    LinearMap.coe_toContinuousLinearMap, LinearMap.det_toLin',
    Matrix.det_neretinDualJacobianMatrix hu z]

/-- Squared modulus `Complex.fieldPow _ FieldExponent.unit` of the complex Jacobian determinant of
`Polynomial.neretinDualMap u` at `z` when `u` is injective. -/
theorem fieldPow_neretinDualJacobianDet_unit {m : ℕ} {u : Fin (m + 1) → ℂ}
    (hu : Function.Injective u) (z : Fin m → ℂ) :
    fieldPow (fderiv ℂ (Polynomial.neretinDualMap u) z).det FieldExponent.unit =
      (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit) /
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit := by
  rw [neretinDualJacobianDet hu z, fieldPow_div, fieldPow_mul, show ∀ k : ℕ,
    fieldPow ((-1 : ℂ) ^ k) FieldExponent.unit = 1 from fun k ↦ by
    rw [fieldPow_unit, norm_pow, norm_neg, norm_one, one_pow, ofReal_one, one_pow],
    one_mul, fieldPow_prod, fieldPow_prod]; simp_rw [fieldPow_prod]

/-- Explicit counterexample witnessing the omitted sign `(-1) ^ (m * (m + 1) / 2)` in the dual
Jacobian formula at `n = 1` (`m = 1`), `u = ![0, 1]`, `z = ![0]`: the matrix determinant is `1`
while the unsigned quotient equals `-1`. -/
theorem neretinDualJacobianMatrix_unsigned_witness :
    Function.Injective (![0, 1] : Fin 2 → ℂ) ∧
    (Matrix.neretinDualJacobianMatrix (![0, 1] : Fin 2 → ℂ) (![0] : Fin 1 → ℂ)).det = 1 ∧
    (∏ α : Fin 1, ∏ β ∈ Finset.Ioi α, ((![0] : Fin 1 → ℂ) β - ![0] α)) /
      (∏ p : Fin 2, ∏ q ∈ Finset.Ioi p, ((![0, 1] : Fin 2 → ℂ) p - ![0, 1] q)) = -1 := by
  have hu : Function.Injective (![0, 1] : Fin 2 → ℂ) := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hdet :
      (Matrix.neretinDualJacobianMatrix (![0, 1] : Fin 2 → ℂ) (![0] : Fin 1 → ℂ)).det = 1 := by
    rw [Matrix.det_fin_one, Matrix.neretinDualJacobianMatrix_apply,
      show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl,
      show Finset.univ.erase (0 : Fin 1) = ∅ by decide,
      show Finset.univ.erase (0 : Fin 2) = {1} by decide]; norm_num
  have hrhs :
      (∏ α : Fin 1, ∏ β ∈ Finset.Ioi α, ((![0] : Fin 1 → ℂ) β - ![0] α)) /
        (∏ p : Fin 2, ∏ q ∈ Finset.Ioi p, ((![0, 1] : Fin 2 → ℂ) p - ![0, 1] q)) = -1 := by
    rw [Fin.prod_univ_two, show Finset.Ioi (0 : Fin 2) = {1} by decide,
      show Finset.Ioi (1 : Fin 2) = ∅ by decide]
    simp only [Fin.isValue, Finset.prod_empty, Finset.prod_singleton, mul_one]; norm_num
  exact ⟨hu, hdet, hrhs⟩

/-- Refutation of the unsigned dual Jacobian formula: at `m = 1`, `u = ![0, 1]`, and `z = ![0]`,
the Jacobian determinant is `1` while the unsigned formula yields `-1`. -/
theorem not_det_neretinDualJacobianMatrix_eq_unsigned_formula :
    ¬ ∀ (m : ℕ) (u : Fin (m + 1) → ℂ) (z : Fin m → ℂ),
      Function.Injective u →
        (Matrix.neretinDualJacobianMatrix u z).det =
          (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, (z β - z α)) /
            ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, (u p - u q) := by
  intro h; obtain ⟨hu, hdet, hrhs⟩ := neretinDualJacobianMatrix_unsigned_witness
  have heq := h 1 ![0, 1] ![0] hu; rw [hdet, hrhs] at heq; norm_num at heq

private theorem prod_univ_erase_comm {n : ℕ} {R : Type*} [CommMonoid R] (f : Fin n → Fin n → R) :
    (∏ p : Fin n, ∏ q ∈ Finset.univ.erase p, f q p) =
      ∏ p : Fin n, ∏ q ∈ Finset.univ.erase p, f p q := by
  rw [prod_univ_erase_eq_prod_Ioi_complex (fun p q ↦ f q p),
    prod_univ_erase_eq_prod_Ioi_complex f, mul_comm]

/-- Dual `Complex.fieldPow` pullback identity expressing
`∏ α, ∏ p, fieldPow (z α - u p) (θ - FieldExponent.unit)` in terms of
`Polynomial.neretinDualW u z` and the off-diagonal differences `u p - u q`. -/
theorem prod_z_sub_u {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (z : Fin m → ℂ) (θ : FieldExponent) :
    (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) =
      (∏ p : Fin (m + 1), fieldPow (Polynomial.neretinDualW u z p) (θ - FieldExponent.unit)) *
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.unit) := by
  have hcol_pow : ∀ p : Fin (m + 1),
      (∏ α : Fin m, fieldPow (z α - u p) (θ - FieldExponent.unit)) =
        fieldPow (Polynomial.neretinDualW u z p) (θ - FieldExponent.unit) *
          ∏ q ∈ Finset.univ.erase p, fieldPow (u q - u p) (θ - FieldExponent.unit) := fun p ↦ by
    have hden : (∏ q ∈ Finset.univ.erase p, (u q - u p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq ↦ sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hq))
    have hcol : (∏ α : Fin m, (z α - u p)) =
        Polynomial.neretinDualW u z p * ∏ q ∈ Finset.univ.erase p, (u q - u p) := by
      rw [Polynomial.neretinDualW_def]; field_simp [hden]
    rw [← fieldPow_prod, hcol, fieldPow_mul, fieldPow_prod]
  rw [Finset.prod_comm]; simp_rw [hcol_pow, Finset.prod_mul_distrib]
  rw [prod_univ_erase_comm fun q p ↦ fieldPow (u q - u p) (θ - FieldExponent.unit)]

/-- Splitting `∏ p, fieldPow (Polynomial.neretinDualW u z p) α` into `Polynomial.neretinDualMap u z`
and `1 - ∑ α, Polynomial.neretinDualMap u z α` using `Polynomial.sum_neretinDualW_eq_one`. -/
theorem prod_neretinDualW_eq_neretinDualMap {m : ℕ} {u : Fin (m + 1) → ℂ}
    (hu : Function.Injective u) (z : Fin m → ℂ) (α : FieldExponent) :
    (∏ p : Fin (m + 1), fieldPow (Polynomial.neretinDualW u z p) α) =
      (∏ β : Fin m, fieldPow (Polynomial.neretinDualMap u z β) α) *
        fieldPow (1 - ∑ β : Fin m, Polynomial.neretinDualMap u z β) α := by
  have hsum := Polynomial.sum_neretinDualW_eq_one hu z
  rw [Fin.sum_univ_castSucc] at hsum
  have hlast : Polynomial.neretinDualW u z (Fin.last m) =
      1 - ∑ β : Fin m, Polynomial.neretinDualMap u z β := by
    simp only [Polynomial.neretinDualMap_apply]; linear_combination hsum
  rw [Fin.prod_univ_castSucc, hlast]; simp [Polynomial.neretinDualMap_apply]

/-- Full pullback of the dual Selberg integrand to `Polynomial.neretinDualMap u z` times the real
Jacobian factor of `Polynomial.neretinDualMap u`. -/
theorem neretinDualIntegrand_pullback {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (z : Fin m → ℂ) (θ : FieldExponent) :
    (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
      (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit) =
      ((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) •
      ((∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.half)) *
        ((∏ α : Fin m, fieldPow (Polynomial.neretinDualMap u z α) (θ - FieldExponent.unit)) *
          fieldPow (1 - ∑ α : Fin m, Polynomial.neretinDualMap u z α)
            (θ - FieldExponent.unit))) := by
  have hu_den_pos : 0 < ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2 :=
    Finset.prod_pos fun p _ ↦ Finset.prod_pos fun q hq ↦
      sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hu.ne (Finset.mem_Ioi.mp hq).ne)))
  have hjac_cancel :
      (((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
          ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2 : ℝ) : ℂ) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) =
      ∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit := by
    simp only [fieldPow_unit, ← ofReal_pow, ← ofReal_prod, ← ofReal_mul,
      div_mul_cancel₀ _ hu_den_pos.ne']
  have hcombine :
      (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.unit)) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) =
      ∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p,
        fieldPow (u p - u q) (θ - FieldExponent.half) := by
    rw [(prod_univ_erase_comm fun p q ↦ fieldPow (u p - u q) (θ - FieldExponent.unit)).symm,
      (prod_univ_erase_comm fun p q ↦ fieldPow (u p - u q) (θ - FieldExponent.half)).symm,
      show (∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u p - u q) FieldExponent.unit) =
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, fieldPow (u q - u p) FieldExponent.unit from
        Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by
          simp [fieldPow_unit, norm_sub_rev]]
    exact prod_erase_fieldPow_sub_mul_Ioi_unit u (fun _ ↦ θ)
  rw [prod_z_sub_u hu z θ, prod_neretinDualW_eq_neretinDualMap hu z (θ - FieldExponent.unit),
    real_smul, ← hjac_cancel, ← hcombine]; ring

private noncomputable def dualIntegrand {m : ℕ} (u : Fin (m + 1) → ℂ) (θ : FieldExponent)
    (z : Fin m → ℂ) : ℂ :=
  (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
    (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit)

private noncomputable def dualDirichlet {m : ℕ} (θ : FieldExponent) (w : Fin m → ℂ) : ℂ :=
  (∏ α : Fin m, fieldPow (w α) (θ - FieldExponent.unit)) *
    fieldPow (1 - ∑ α : Fin m, w α) (θ - FieldExponent.unit)

private noncomputable def dualPrefactor {m : ℕ} (u : Fin (m + 1) → ℂ) (θ : FieldExponent) : ℂ :=
  ∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p, fieldPow (u p - u q) (θ - FieldExponent.half)

private lemma dualIntegrand_eq_pullback {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (θ : FieldExponent) :
    dualIntegrand u θ = fun z ↦
      ((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) •
        (dualPrefactor u θ * dualDirichlet θ (Polynomial.neretinDualMap u z)) :=
  funext fun z ↦ neretinDualIntegrand_pullback hu z θ

/-- Equivalence of Bochner integrability between the dual Selberg integrand and the symmetric
Dirichlet integrand on `Fin m → ℂ`. -/
theorem integrable_neretinDual_iff {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (θ : FieldExponent) :
    Integrable (fun z : Fin m → ℂ ↦
        (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit)) ↔
      Integrable (fun w : Fin m → ℂ ↦
        (∏ α : Fin m, fieldPow (w α) (θ - FieldExponent.unit)) *
          fieldPow (1 - ∑ α : Fin m, w α) (θ - FieldExponent.unit)) := by
  change Integrable (dualIntegrand u θ) ↔ Integrable (dualDirichlet θ)
  have hpre_ne : dualPrefactor u θ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Finset.prod_ne_zero_iff.mpr fun _ hq ↦
      fieldPow_ne_zero (sub_ne_zero.mpr (hu.ne (Finset.ne_of_mem_erase hq).symm))
        (θ - FieldExponent.half)
  rw [dualIntegrand_eq_pullback hu θ,
    integrable_neretinDualMap_iff hu (fun w ↦ dualPrefactor u θ * dualDirichlet θ w)]
  exact integrable_const_mul_iff hpre_ne.isUnit _

/-- Lebesgue integral reduction of the dual Selberg integrand norm via
`Complex.lintegral_neretinDualMap`. -/
theorem lintegral_neretinDual {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (θ : FieldExponent) :
    ∫⁻ z : Fin m → ℂ,
        ‖(∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit)‖ₑ =
      (m.factorial : ℝ≥0∞) *
        ‖∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.half)‖ₑ *
        ∫⁻ w : Fin m → ℂ,
          ‖(∏ α : Fin m, fieldPow (w α) (θ - FieldExponent.unit)) *
            fieldPow (1 - ∑ α : Fin m, w α) (θ - FieldExponent.unit)‖ₑ := by
  change ∫⁻ z, ‖dualIntegrand u θ z‖ₑ =
    (m.factorial : ℝ≥0∞) * ‖dualPrefactor u θ‖ₑ * ∫⁻ w, ‖dualDirichlet θ w‖ₑ
  have heq : (fun z ↦ ‖dualIntegrand u θ z‖ₑ) = fun z ↦
      ENNReal.ofReal ((∏ α : Fin m, ∏ β ∈ Finset.Ioi α, ‖z β - z α‖ ^ 2) /
        ∏ p : Fin (m + 1), ∏ q ∈ Finset.Ioi p, ‖u p - u q‖ ^ 2) *
        ‖dualPrefactor u θ * dualDirichlet θ (Polynomial.neretinDualMap u z)‖ₑ := funext fun z ↦ by
    rw [dualIntegrand_eq_pullback hu θ, eNorm_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (div_nonneg
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))]
  rw [heq, lintegral_neretinDualMap hu (fun w ↦ ‖dualPrefactor u θ * dualDirichlet θ w‖ₑ)]
  simp_rw [eNorm_mul]; rw [lintegral_const_mul' _ _ eNorm_ne_top, ← mul_assoc]

/-- Bochner integral reduction of the dual Selberg integral via
`Complex.integral_neretinDualMap`. -/
theorem integral_neretinDual {m : ℕ} {u : Fin (m + 1) → ℂ} (hu : Function.Injective u)
    (θ : FieldExponent) :
    ∫ z : Fin m → ℂ,
        (∏ α : Fin m, ∏ p : Fin (m + 1), fieldPow (z α - u p) (θ - FieldExponent.unit)) *
          (∏ α : Fin m, ∏ β ∈ Finset.Ioi α, fieldPow (z β - z α) FieldExponent.unit) =
      (m.factorial : ℂ) *
        (∏ p : Fin (m + 1), ∏ q ∈ Finset.univ.erase p,
          fieldPow (u p - u q) (θ - FieldExponent.half)) *
        ∫ w : Fin m → ℂ,
          (∏ α : Fin m, fieldPow (w α) (θ - FieldExponent.unit)) *
            fieldPow (1 - ∑ α : Fin m, w α) (θ - FieldExponent.unit) := by
  change ∫ z, dualIntegrand u θ z = (m.factorial : ℂ) * dualPrefactor u θ * ∫ w, dualDirichlet θ w
  rw [dualIntegrand_eq_pullback hu θ,
    integral_neretinDualMap hu (fun w ↦ dualPrefactor u θ * dualDirichlet θ w),
    real_smul, integral_const_mul]; push_cast; ring

end Dual

end Papers.arxiv_2212_09112
