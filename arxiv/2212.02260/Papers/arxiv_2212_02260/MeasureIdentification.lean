module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2212_02260.Defs
public import Papers.arxiv_2212_02260.ExplicitWeight
public import Papers.arxiv_2212_02260.OpucRealization
public import Papers.arxiv_2212_02260.Orthogonality

import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Bochner.Herglotz
import TauCeti.Analysis.Fourier.Pontryagin.Uniqueness
import TauCeti.MeasureTheory.Group.Circle

/-!
# Identification of the `k = 0` CRR Orthogonality Measure and Printed-Formula Failure

This module bridges the abstract OPUC realization of Theorem 3.4 (`Orthogonality`) with the
explicit $k = 0$ weight formula (`ExplicitWeight`) in Section 3 of Ribeiro, Sri Ranga, and Lun
(`arXiv:2212.02260v1`):

1. **Parameter correspondence and arbitrary-measure uniqueness**: `crrMaxParamZero_eq_crrMaxParam`,
   `crrOrthoConstZero_eq_crrGamma`, `eq_crrOpucMeasure_of_verblunskyAlpha_eq`, and universal
   formulations `crr_rational_orthogonality_of_verblunsky` and
   `crrAssocIntegral_eq_assocCrrPoly_pred_of_verblunsky` for any infinite-support probability
   measure on `Circle` with the CRR Verblunsky coefficients.
2. **Explicit `k = 0` measure identification ($\lambda > 1/2$)**: proves via rational-moment
   matching on `crrRPoly` and Pontryagin transform uniqueness that
   `(crrMeasureZero lam eta).map cayleyToCircle = crrOpucMeasure 0 lam eta` and
   `crrLineMeasure 0 lam eta = crrMeasureZero lam eta`.
3. **Measure-level orthogonality failure for the printed $\beta_{n-1}$ formula (Erratum 1)**:
   constructs an explicit unit-circle probability measure `ν` (`ν.support.Infinite`, `ν {1} = 0`)
   matching the printed $n = 1$ Verblunsky coefficient (`printedCrrVerblunskyBeta 0 1 0 0 = 1/2`)
   and proves that for *any* such measure, the Cayley pullback yields
   $\int_{\mathbb{R}} x \frac{\mathcal{P}_1(1; x)}{x^2 + 1}\, d\varphi(x) = \frac{3}{4} \ne
   \frac{1}{2} = \gamma_1^{(1;0)}$.

## Main declarations

* `crrMaxParamZero_eq_crrMaxParam`, `crrOrthoConstZero_eq_crrGamma`.
* `eq_crrOpucMeasure_of_verblunskyAlpha_eq`, `eq_crrOpucMeasure_of_verblunskyBeta_eq`,
  `crr_rational_orthogonality_of_verblunsky`,
  `crrAssocIntegral_eq_assocCrrPoly_pred_of_verblunsky`.
* `map_cayleyToCircle_crrMeasureZero`, `crrLineMeasure_zero_eq_crrMeasureZero`.
* `exists_opucMeasure_printedBeta_zero_one_zero`,
  `erratum1_printedVerblunskyBeta_orthogonality_failure`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v1`):
  - Section 3, Theorem 3.4 (L590–612) and Eq. (3.7): arbitrary-measure
    uniqueness and rational orthogonality.
  - Section 3, unnumbered display following Theorem 3.4 (L619–623): `crrLineMeasure 0 lam eta =
    crrMeasureZero lam eta`.

## Formalization Notes

* Supplements Theorem 3.4 (L594) by proving that any infinite-support probability measure on
  `Circle` without an atom at `1` realizing the printed $n = 1$ Verblunsky coefficient at
  $(k, \lambda, \eta) = (0, 1, 0)$ violates the $n = j = 1$ rational orthogonality relation
  (`3/4 ≠ 1/2`); see `exists_opucMeasure_printedBeta_zero_one_zero` and
  `erratum1_printedVerblunskyBeta_orthogonality_failure`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Filter Finset MeasureTheory Metric Polynomial
open scoped ComplexConjugate ENNReal Nat Topology

/-! ### 1. Parameter Match and Arbitrary-Measure Forms of Theorem 3.4 -/

section ArbitraryMeasureUniqueness

/-- For `1 / 2 < lam` and `1 ≤ n`, `crrMaxParamZero lam n` agrees with `crrMaxParam 0 lam n`. -/
theorem crrMaxParamZero_eq_crrMaxParam {lam : ℝ} (hlam : 1 / 2 < lam) {n : ℕ} (hn : 1 ≤ n) :
    crrMaxParamZero lam n = crrMaxParam 0 lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [crrMaxParamZero_def, crrMaxParam_succ_of_half_lt 0 hlam m]
  have h1 : lam + ((m + 1 : ℕ) : ℝ) - 1 = lam + m := by push_cast; ring
  have h2 : lam + ((0 : ℕ) : ℝ) + m = lam + m := by simp
  have h3 : 2 * lam + ((m + 1 : ℕ) : ℝ) - 2 = 2 * lam + m - 1 := by push_cast; ring
  have h4 : 2 * lam + ((0 : ℕ) : ℝ) + m - 1 = 2 * lam + m - 1 := by simp
  rw [h1, h2, h3, h4]
  have hden : lam + (m : ℝ) ≠ 0 := by positivity
  field_simp

/-- For `1 / 2 < lam` and every `n : ℕ`, `crrOrthoConstZero lam n` agrees with
`crrGamma 0 lam n`. -/
theorem crrOrthoConstZero_eq_crrGamma {lam : ℝ} (hlam : 1 / 2 < lam) (n : ℕ) :
    crrOrthoConstZero lam n = crrGamma 0 lam n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [crrOrthoConstZero_succ, crrGamma_succ, ih,
      crrMaxParamZero_eq_crrMaxParam hlam (Nat.succ_pos m)]

/-- Uniqueness of the CRR unit-circle OPUC measure: any infinite-support probability measure on
`Circle` with `verblunskyAlpha ν (n + 1) = crrVerblunskyAlpha k lam eta n` for all `n` equals
`crrOpucMeasure k lam eta`. -/
theorem eq_crrOpucMeasure_of_verblunskyAlpha_eq {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) {eta : ℝ} {ν : Measure Circle}
    [IsProbabilityMeasure ν] (hsupp : ν.support.Infinite)
    (hα : ∀ n : ℕ, verblunskyAlpha ν (n + 1) = crrVerblunskyAlpha k lam eta n) :
    ν = crrOpucMeasure k lam eta := by
  have := isProbabilityMeasure_crrOpucMeasure hk eta
  exact measure_eq_of_verblunskyAlpha_eq hsupp (infinite_support_crrOpucMeasure hk eta)
    (by simp) (fun n ↦ (hα n).trans (verblunskyAlpha_crrOpucMeasure hk eta n).symm)

/-- Conjugate-coefficient variant of `eq_crrOpucMeasure_of_verblunskyAlpha_eq` stated directly in
terms of the Theorem 3.4 Verblunsky coefficients `-starRingEnd ℂ (verblunskyAlpha ν (n + 1)) =
crrVerblunskyBeta k lam eta n`. -/
theorem eq_crrOpucMeasure_of_verblunskyBeta_eq {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) {eta : ℝ} {ν : Measure Circle}
    [IsProbabilityMeasure ν] (hsupp : ν.support.Infinite)
    (hβ : ∀ n : ℕ, -starRingEnd ℂ (verblunskyAlpha ν (n + 1)) = crrVerblunskyBeta k lam eta n) :
    ν = crrOpucMeasure k lam eta :=
  eq_crrOpucMeasure_of_verblunskyAlpha_eq hk hsupp fun n ↦ by
    have h := congrArg (fun z : ℂ ↦ -starRingEnd ℂ z) (hβ n)
    simpa [crrVerblunskyAlpha_def] using h

/-- **Theorem 3.4 (arbitrary-measure rational orthogonality)**: for any infinite-support
probability measure `ν` on `Circle` realizing the Verblunsky coefficients
`crrVerblunskyBeta k lam eta`, its Cayley pullback `ν.map circleToReal` satisfies the
Theorem 3.4 rational orthogonality relations. -/
theorem crr_rational_orthogonality_of_verblunsky {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) {eta : ℝ} {ν : Measure Circle}
    [IsProbabilityMeasure ν] (hsupp : ν.support.Infinite)
    (hβ : ∀ n : ℕ, -starRingEnd ℂ (verblunskyAlpha ν (n + 1)) = crrVerblunskyBeta k lam eta n)
    {n j : ℕ} (hj : j ≤ n) :
    ∫ x : ℝ, x ^ j * ((assocCrrPoly k lam eta n).eval x / (x ^ 2 + 1) ^ n)
      ∂(ν.map circleToReal) = if j = n then crrGamma k lam n else 0 := by
  rw [eq_crrOpucMeasure_of_verblunskyBeta_eq hk hsupp hβ, ← crrLineMeasure_def]
  exact crr_rational_orthogonality hk eta hj

/-- **Theorem 3.4 (arbitrary-measure repaired Eq. (3.7))**: for any infinite-support probability
measure `ν` on `Circle` realizing `crrVerblunskyBeta k lam eta`, the divided-difference integral
with respect to `ν.map circleToReal` equals `0` at `n = 0` and `(assocCrrPoly (k + 1) lam eta
(n - 1)).eval x` for `n ≥ 1`. -/
theorem crrAssocIntegral_eq_assocCrrPoly_pred_of_verblunsky {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) {eta : ℝ} {ν : Measure Circle}
    [IsProbabilityMeasure ν] (hsupp : ν.support.Infinite)
    (hβ : ∀ n : ℕ, -starRingEnd ℂ (verblunskyAlpha ν (n + 1)) = crrVerblunskyBeta k lam eta n)
    (x : ℝ) (n : ℕ) :
    (1 / crrMaxParam k lam 1) *
        ∫ t : ℝ, (crrAssocDivDiff k lam eta x n).eval t / (1 + t ^ 2) ^ n
          ∂(ν.map circleToReal) =
      if n = 0 then 0 else (assocCrrPoly (k + 1) lam eta (n - 1)).eval x := by
  rw [eq_crrOpucMeasure_of_verblunskyBeta_eq hk hsupp hβ, ← crrLineMeasure_def,
    ← crrAssocIntegral_def]
  exact crrAssocIntegral_eq_assocCrrPoly_pred hk eta x n

/-- **Theorem 3.4 (arbitrary Cayley-related real-line measure)**: for any infinite-support
probability measure `ν` on `Circle` realizing `crrVerblunskyBeta k lam eta` and any measure
`μ : Measure ℝ` with `μ.map cayleyToCircle = ν`, `μ` satisfies the Theorem 3.4 rational
orthogonality relations. -/
theorem crr_rational_orthogonality_of_cayley {k : ℕ} {lam : ℝ}
    (hk : (k = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ k ∧ 0 < lam)) {eta : ℝ} {ν : Measure Circle}
    [IsProbabilityMeasure ν] (hsupp : ν.support.Infinite)
    (hβ : ∀ n : ℕ, -starRingEnd ℂ (verblunskyAlpha ν (n + 1)) = crrVerblunskyBeta k lam eta n)
    {μ : Measure ℝ} (hμ : μ.map cayleyToCircle = ν) {n j : ℕ} (hj : j ≤ n) :
    ∫ x : ℝ, x ^ j * ((assocCrrPoly k lam eta n).eval x / (x ^ 2 + 1) ^ n) ∂μ =
      if j = n then crrGamma k lam n else 0 := by
  have hν := eq_crrOpucMeasure_of_verblunskyBeta_eq hk hsupp hβ
  exact crr_rational_orthogonality_of_map_cayleyToCircle hk eta (hμ.trans hν) hj

end ArbitraryMeasureUniqueness

/-! ### 2. Identification of `crrLineMeasure 0 lam eta` with `crrMeasureZero lam eta` -/

section MeasureIdentification

private lemma one_add_I_mul_real_ne_zero (c : ℝ) : (1 : ℂ) + Complex.I * (c : ℂ) ≠ 0 :=
  fun h ↦ by have := congrArg Complex.re h; simp at this

private lemma real_sub_I_ne_zero (x : ℝ) : (x : ℂ) - Complex.I ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

private lemma real_add_I_ne_zero (x : ℝ) : (x : ℂ) + Complex.I ≠ 0 :=
  fun h ↦ by have := congrArg Complex.im h; simp at this

private lemma deg_lin_binom (a b : ℕ) :
    ((X + 1 : ℂ[X]) ^ a * (X - 1) ^ b).degree ≤ ((a + b : ℕ) : WithBot ℕ) := by
  have h1 := nsmul_le_nsmul_right (by compute_degree! : (X + 1 : ℂ[X]).degree ≤ 1) a
  have h2 := nsmul_le_nsmul_right (by compute_degree! : (X - 1 : ℂ[X]).degree ≤ 1) b
  refine (degree_mul_le _ _).trans ((add_le_add (degree_pow_le _ _) (degree_pow_le _ _)).trans
    ((add_le_add h1 h2).trans ?_))
  simp [Nat.cast_add]

private lemma circleStar_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → ℂ[X]) :
    circleStar n (∑ i ∈ s, f i) = ∑ i ∈ s, circleStar n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleStar_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, circleStar_add, ih, Finset.sum_insert ha]

private lemma circleStar_X_pow_self (n : ℕ) : circleStar n (X ^ n : ℂ[X]) = 1 := by
  ext k
  rw [coeff_circleStar, coeff_one]
  by_cases hk : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), coeff_X_pow]
    by_cases hk0 : k = 0
    · subst hk0; simp
    · rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), map_zero]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      ite_eq_right_iff.mpr (fun h ↦ by omega)]

private lemma two_pow_C_eq_sum_circleStar (n : ℕ) :
    C ((2 : ℂ) ^ n) = ∑ j ∈ Finset.range (n + 1),
      C ((Nat.choose n j : ℂ)) * circleStar n ((X + 1) ^ j * (X - 1) ^ (n - j)) := by
  have hpoly : C ((2 : ℂ) ^ n) * X ^ n =
      ∑ j ∈ Finset.range (n + 1), C ((Nat.choose n j : ℂ)) * ((X + 1) ^ j * (X - 1) ^ (n - j)) := by
    have hadd : (X + 1 : ℂ[X]) + (X - 1) = C (2 : ℂ) * X := by
      rw [map_ofNat]; ring
    rw [show C ((2 : ℂ) ^ n) * X ^ n = (C (2 : ℂ) * X) ^ n by rw [mul_pow, ← map_pow],
      ← hadd, add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_natCast]; ring
  have hstar := congrArg (circleStar n) hpoly
  rw [circleStar_C_mul, circleStar_X_pow_self, mul_one,
    show starRingEnd ℂ ((2 : ℂ) ^ n) = (2 : ℂ) ^ n by simp only [map_pow, map_ofNat],
    circleStar_sum] at hstar
  refine hstar.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [circleStar_C_mul, map_natCast, map_natCast]

private lemma integrable_pow_mul_crrPoly_div_real {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n j : ℕ} (hj : j ≤ n) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x : ℝ ↦ x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n)) μ := by
  let P : ℝ[X] := X ^ j * crrPoly lam eta n
  have hdeg : P.natDegree ≤ 2 * n := natDegree_mul_le.trans
    (by rw [natDegree_X_pow, natDegree_crrPoly hlam eta n]; omega)
  refine Integrable.of_bound ((((continuous_pow j).mul ((crrPoly lam eta n).continuous.div
    ((continuous_pow 2 |>.add continuous_const).pow n)
    fun x ↦ (pow_pos (by positivity : 0 < x ^ 2 + 1) n).ne'))).aestronglyMeasurable)
    ((∑ m ∈ Finset.range (P.natDegree + 1), |P.coeff m|) * (2 : ℝ) ^ n)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1x : 0 < 1 + x ^ 2 := by positivity
  have hev : x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) =
      P.eval x / (1 + x ^ 2) ^ n := by
    simp [P, mul_div_assoc, add_comm]
  rw [hev, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos h1x n), div_le_iff₀ (pow_pos h1x n),
    P.eval_eq_sum_range, mul_assoc, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
  rw [abs_mul, abs_pow]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc |x| ^ m ≤ (1 + |x|) ^ m := pow_le_pow_left₀ (abs_nonneg x) (by linarith) m
    _ ≤ (1 + |x|) ^ (2 * n) := pow_le_pow_right₀ (by linarith [abs_nonneg x])
        (by have := Finset.mem_range.mp hm; omega)
    _ = ((1 + |x|) ^ 2) ^ n := by rw [pow_mul]
    _ ≤ (2 * (1 + x ^ 2)) ^ n :=
        pow_le_pow_left₀ (sq_nonneg _) (by nlinarith [sq_nonneg (|x| - 1), sq_abs x]) n
    _ = (2 : ℝ) ^ n * (1 + x ^ 2) ^ n := mul_pow 2 (1 + x ^ 2) n

private lemma cayley_circlePolyInner_eq_real_integral {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ)
    {n j : ℕ} (hj : j ≤ n) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∏ r ∈ Finset.Ico 1 (n + 1), (1 + Complex.I * (crrCoeffC lam eta r : ℂ))) *
        Complex.I ^ j / (4 * Complex.I) ^ n *
        circlePolyInner (μ.map cayleyToCircle) (crrRPoly 0 lam eta n)
          (circleStar n ((X + 1) ^ j * (X - 1) ^ (n - j))) =
      ((∫ x : ℝ, x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) ∂μ : ℝ) : ℂ) := by
  have hk : (0 = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ (0 : ℕ) ∧ 0 < lam) := Or.inl ⟨rfl, hlam⟩
  have hlam0 : 0 < lam := by linarith
  set Pprod : ℂ := ∏ r ∈ Finset.Ico 1 (n + 1), (1 + Complex.I * (crrCoeffC lam eta r : ℂ))
  have hPprod_ne : Pprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ one_add_I_mul_real_ne_zero _
  let Q : ℂ[X] := (X + 1) ^ j * (X - 1) ^ (n - j)
  have hQ_deg : Q.degree ≤ (n : WithBot ℕ) := by
    simpa [Q, Nat.add_sub_of_le hj] using deg_lin_binom j (n - j)
  set Cconst : ℂ := Pprod * Complex.I ^ j / (4 * Complex.I) ^ n
  let g : Circle → ℂ := fun z ↦ Cconst * ((crrRPoly 0 lam eta n).eval (z : ℂ) *
    starRingEnd ℂ ((circleStar n Q).eval (z : ℂ)))
  have hg_cont : Continuous g := continuous_const.mul
    (((crrRPoly 0 lam eta n).continuous.comp continuous_subtype_val).mul
      (continuous_star.comp ((circleStar n Q).continuous.comp continuous_subtype_val)))
  have hpt : ∀ x : ℝ, g (cayleyToCircle x) =
      (((x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n) : ℝ) : ℂ)) := by
    intro x
    let z := cayleyToCircle x
    have hzx : (z : ℂ) = ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I) := coe_cayleyToCircle x
    have hxi := real_sub_I_ne_zero x
    have hR := eval_crrRPoly_cayleyToCircle hk eta n x
    have hstar_z : starRingEnd ℂ (z : ℂ) = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := by
      apply mul_right_cancel₀ z.coe_ne_zero
      rw [Complex.conj_mul', z.norm_coe, Complex.ofReal_one, one_pow, hzx,
        div_mul_div_cancel₀ (real_add_I_ne_zero x), div_self hxi]
    dsimp only [g, Cconst, Pprod]; push_cast
    rw [eval_circleStar_circle n hQ_deg z, map_mul, starRingEnd_self_apply]
    simp only [Nat.zero_add] at hR
    rw [hR, map_pow, hstar_z]
    simp only [Q, eval_mul, eval_pow, eval_add, eval_sub, eval_X, eval_one,
      show (z : ℂ) + 1 = 2 * (x : ℂ) / ((x : ℂ) - Complex.I) by rw [hzx]; field_simp [hxi]; ring,
      show (z : ℂ) - 1 = 2 * Complex.I / ((x : ℂ) - Complex.I) by
        rw [hzx]; field_simp [hxi]; ring]
    rw [mul_pow, div_pow, div_pow, div_pow, mul_pow, mul_pow,
      show Complex.I ^ n = Complex.I ^ j * Complex.I ^ (n - j) by
        rw [← pow_add, Nat.add_sub_of_le hj],
      show (4 : ℂ) ^ n = (2 : ℂ) ^ n * ((2 : ℂ) ^ j * (2 : ℂ) ^ (n - j)) by
        rw [← pow_add, Nat.add_sub_of_le hj, ← mul_pow]; norm_num,
      show (x : ℂ) ^ 2 + 1 = ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I) by
        linear_combination Complex.I_sq, mul_pow, ← crrPoly_def]
    have hP_ne : (∏ r ∈ Finset.Ico 1 (n + 1),
        (1 + Complex.I * (crrCoeffC lam eta r : ℂ))) ≠ 0 := hPprod_ne
    field_simp [hxi, real_add_I_ne_zero x, hP_ne, Complex.I_ne_zero]
    rw [show ((x : ℂ) - Complex.I) ^ n = ((x : ℂ) - Complex.I) ^ j *
      ((x : ℂ) - Complex.I) ^ (n - j) by rw [← pow_add, Nat.add_sub_of_le hj]]
    ring_nf
  have hint_r := integrable_pow_mul_crrPoly_div_real hlam0 eta hj μ
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_r]
  have hcomp : (fun x : ℝ ↦ Complex.ofRealCLM
      (x ^ j * ((crrPoly lam eta n).eval x / (x ^ 2 + 1) ^ n))) = g ∘ cayleyToCircle := by
    ext x; exact (hpt x).symm
  have himap : ∫ z : Circle, g z ∂(μ.map cayleyToCircle) = ∫ x : ℝ, g (cayleyToCircle x) ∂μ :=
    integral_map measurable_cayleyToCircle.aemeasurable hg_cont.aestronglyMeasurable
  rw [hcomp]
  change _ = ∫ x : ℝ, g (cayleyToCircle x) ∂μ
  rw [← himap, show ∫ z : Circle, g z ∂(μ.map cayleyToCircle) =
      Cconst * ∫ z : Circle, (crrRPoly 0 lam eta n).eval (z : ℂ) *
        starRingEnd ℂ ((circleStar n Q).eval (z : ℂ)) ∂(μ.map cayleyToCircle) from
      integral_const_mul Cconst _, ← circlePolyInner_def]

/-- **Explicit `k = 0` Cayley pushforward identification ($\lambda > 1/2$)**:
pushing the explicit real-line measure `crrMeasureZero lam eta` forward via `cayleyToCircle`
recovers the canonical OPUC measure `crrOpucMeasure 0 lam eta`. -/
theorem map_cayleyToCircle_crrMeasureZero {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    (crrMeasureZero lam eta).map cayleyToCircle = crrOpucMeasure 0 lam eta := by
  have hk : (0 = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ (0 : ℕ) ∧ 0 < lam) := Or.inl ⟨rfl, hlam⟩
  let ν₂ : Measure Circle := (crrMeasureZero lam eta).map cayleyToCircle
  let ν₁ : Measure Circle := crrOpucMeasure 0 lam eta
  have := isProbabilityMeasure_crrMeasureZero hlam eta
  have := isProbabilityMeasure_crrLineMeasure hk eta
  have hν₂_prob : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_cayleyToCircle.aemeasurable).mpr inferInstance
  have hν₁_prob : IsProbabilityMeasure ν₁ := isProbabilityMeasure_crrOpucMeasure hk eta
  have hcs_eq (n j : ℕ) (hj : j ≤ n) :
      circlePolyInner ν₂ (crrRPoly 0 lam eta n) (circleStar n ((X + 1) ^ j * (X - 1) ^ (n - j))) =
        circlePolyInner ν₁ (crrRPoly 0 lam eta n)
          (circleStar n ((X + 1) ^ j * (X - 1) ^ (n - j))) := by
    set Pprod : ℂ := ∏ r ∈ Finset.Ico 1 (n + 1), (1 + Complex.I * (crrCoeffC lam eta r : ℂ))
    have hPprod_ne : Pprod ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ one_add_I_mul_real_ne_zero _
    set Cconst : ℂ := Pprod * Complex.I ^ j / (4 * Complex.I) ^ n
    have hC_ne : Cconst ≠ 0 := div_ne_zero (mul_ne_zero hPprod_ne (pow_ne_zero j Complex.I_ne_zero))
      (pow_ne_zero n (mul_ne_zero (by norm_num) Complex.I_ne_zero))
    have h2 := cayley_circlePolyInner_eq_real_integral hlam eta hj (crrMeasureZero lam eta)
    have h1 := cayley_circlePolyInner_eq_real_integral hlam eta hj (crrLineMeasure 0 lam eta)
    rw [map_cayleyToCircle_crrLineMeasure hk eta] at h1
    have hint2 := integral_pow_mul_crrPoly_div_crrMeasureZero hlam eta hj
    have hint1 := crr_rational_orthogonality hk eta hj
    rw [← crrPoly_def] at hint1
    rw [hint2, crrOrthoConstZero_eq_crrGamma hlam n] at h2
    change Cconst * circlePolyInner ν₂ _ _ = _ at h2
    change Cconst * circlePolyInner ν₁ _ _ = _ at h1
    rw [← hint1] at h2
    exact mul_left_cancel₀ hC_ne (h2.trans h1.symm)
  have hR_one (n : ℕ) :
      circlePolyInner ν₂ (crrRPoly 0 lam eta n) 1 =
        circlePolyInner ν₁ (crrRPoly 0 lam eta n) 1 := by
    have h2n_ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    apply mul_left_cancel₀ h2n_ne
    have hside (ν : Measure Circle) [IsFiniteMeasure ν] :
        (2 : ℂ) ^ n * circlePolyInner ν (crrRPoly 0 lam eta n) 1 =
          ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℂ) *
            circlePolyInner ν (crrRPoly 0 lam eta n)
              (circleStar n ((X + 1) ^ j * (X - 1) ^ (n - j))) := by
      have hc : (2 : ℂ) ^ n * circlePolyInner ν (crrRPoly 0 lam eta n) 1 =
          circlePolyInner ν (crrRPoly 0 lam eta n) (C ((2 : ℂ) ^ n) * 1) := by
        rw [circlePolyInner_C_mul_right]; simp only [map_pow, map_ofNat]
      rw [hc, mul_one, two_pow_C_eq_sum_circleStar n, circlePolyInner_sum_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [circlePolyInner_C_mul_right]; simp
    rw [hside ν₂, hside ν₁]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [hcs_eq n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
  have hinner (k : ℕ) : circlePolyInner ν₂ (X ^ k) 1 = circlePolyInner ν₁ (X ^ k) 1 := by
    induction k using Nat.strong_induction_on with | ind k ih => cases k with
      | zero => simp [circlePolyInner_def, integral_const]
      | succ m =>
        let r : ℂ[X] := crrRPoly 0 lam eta (m + 1) - X ^ (m + 1)
        have hr_deg : r.degree < ((m + 1 : ℕ) : WithBot ℕ) := by
          rw [← degree_crrRPoly 0 lam eta (m + 1)]
          exact degree_sub_lt_left
            ((degree_crrRPoly 0 lam eta (m + 1)).trans (degree_X_pow (m + 1)).symm)
            (crrRPoly_monic 0 lam eta (m + 1)).ne_zero
            ((crrRPoly_monic 0 lam eta (m + 1)).leadingCoeff.trans
              (monic_X_pow (R := ℂ) (m + 1)).leadingCoeff.symm)
        have hr_eq : circlePolyInner ν₂ r 1 = circlePolyInner ν₁ r 1 := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · have hnat : r.natDegree < m + 1 := by
              rw [degree_eq_natDegree hr0] at hr_deg; exact WithBot.coe_lt_coe.mp hr_deg
            conv_lhs => lhs; rw [r.as_sum_range_C_mul_X_pow]
            conv_rhs => lhs; rw [r.as_sum_range_C_mul_X_pow]
            rw [circlePolyInner_sum_left, circlePolyInner_sum_left]
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [circlePolyInner_C_mul_left, circlePolyInner_C_mul_left,
                ih j ((Finset.mem_range.mp hj).trans_le hnat)]
        have hX : (X : ℂ[X]) ^ (m + 1) = crrRPoly 0 lam eta (m + 1) - r := by
          dsimp only [r]; ring
        rw [hX]
        calc
          circlePolyInner ν₂ (crrRPoly 0 lam eta (m + 1) - r) 1
            = circlePolyInner ν₂ (crrRPoly 0 lam eta (m + 1)) 1 - circlePolyInner ν₂ r 1 :=
              circlePolyInner_sub_left ν₂ _ r 1
          _ = circlePolyInner ν₁ (crrRPoly 0 lam eta (m + 1)) 1 - circlePolyInner ν₁ r 1 := by
              rw [hR_one (m + 1), hr_eq]
          _ = circlePolyInner ν₁ (crrRPoly 0 lam eta (m + 1) - r) 1 :=
              (circlePolyInner_sub_left ν₁ _ r 1).symm
  have hmom_int (n : ℤ) : ∫ z : Circle, (z : ℂ) ^ n ∂ν₂ = ∫ z : Circle, (z : ℂ) ^ n ∂ν₁ := by
    rcases n with k | k
    · simpa [circlePolyInner_def] using hinner k
    · have hneg (z : Circle) : (z : ℂ) ^ (Int.negSucc k) = starRingEnd ℂ ((z : ℂ) ^ (k + 1)) := by
        rw [zpow_negSucc, map_pow, inv_eq_of_mul_eq_one_right]
        rw [← mul_pow, mul_comm, Complex.conj_mul', z.norm_coe]; simp
      simp_rw [hneg]; rw [integral_conj, integral_conj]
      exact congrArg (starRingEnd ℂ) (by simpa [circlePolyInner_def] using hinner (k + 1))
  borelize (PontryaginDual (Multiplicative ℤ))
  let ν₂f : FiniteMeasure Circle := ⟨ν₂, inferInstance⟩
  let ν₁f : FiniteMeasure Circle := ⟨ν₁, inferInstance⟩
  let e := TauCeti.circleEquivPontryaginDualInt
  have hP := FiniteMeasure.ext_of_forall_pontryaginMeasureTransform_eq
    (P := ν₂f.map e) (Q := ν₁f.map e) fun n ↦ by
      rw [FiniteMeasure.pontryaginMeasureTransform_map_circleEquivPontryaginDualInt,
        FiniteMeasure.pontryaginMeasureTransform_map_circleEquivPontryaginDualInt]
      exact hmom_int n
  have hm : Measurable (e : Circle → _) := (map_continuous _).measurable
  have hms : Measurable (e.symm : _ → Circle) := (map_continuous _).measurable
  have hmap (ν : FiniteMeasure Circle) : (ν.map e).map e.symm = ν := by
    ext s hs; simp [Measure.map_map hms hm]
  exact congrArg FiniteMeasure.toMeasure
    ((hmap ν₂f).symm.trans ((congrArg (·.map e.symm) hP).trans (hmap ν₁f)))

/-- **Explicit `k = 0` real-line measure identification ($\lambda > 1/2$)**:
the Theorem 3.4 Cayley pullback `crrLineMeasure 0 lam eta` coincides with the explicit
weighted Lebesgue probability measure `crrMeasureZero lam eta`. -/
theorem crrLineMeasure_zero_eq_crrMeasureZero {lam : ℝ} (hlam : 1 / 2 < lam) (eta : ℝ) :
    crrLineMeasure 0 lam eta = crrMeasureZero lam eta := by
  have hmap := congrArg (Measure.map circleToReal) (map_cayleyToCircle_crrMeasureZero hlam eta)
  rw [Measure.map_map measurable_circleToReal measurable_cayleyToCircle] at hmap
  have hid : circleToReal ∘ cayleyToCircle = id := funext circleToReal_cayleyToCircle
  rw [hid, Measure.map_id, ← crrLineMeasure_def] at hmap
  exact hmap.symm

/-- Raw pointwise quotient formulation of Eq. (3.7) at $k = 0$
($\lambda > 1/2$): because `crrMeasureZero lam eta` is atomless, the pointwise divided
difference agrees almost everywhere with the desingularized polynomial integrand. -/
theorem integral_crrAssoc_quotient_eq_crrAssocIntegral {lam : ℝ} (hlam : 1 / 2 < lam)
    (eta x : ℝ) (n : ℕ) :
    ∫ t : ℝ,
        ((1 + x ^ 2) ^ n * (crrPoly lam eta n).eval t -
          (1 + t ^ 2) ^ n * (crrPoly lam eta n).eval x) /
          (crrMaxParam 0 lam 1 * (t - x) * (1 + t ^ 2) ^ n)
        ∂crrMeasureZero lam eta =
      if n = 0 then 0 else (assocCrrPoly 1 lam eta (n - 1)).eval x := by
  have hk : (0 = 0 ∧ 1 / 2 < lam) ∨ (1 ≤ (0 : ℕ) ∧ 0 < lam) := Or.inl ⟨rfl, hlam⟩
  have hM1 : crrMaxParam 0 lam 1 ≠ 0 := (crrMaxParam_pos hk le_rfl).ne'
  have hae :
      (fun t : ℝ ↦
        ((1 + x ^ 2) ^ n * (crrPoly lam eta n).eval t -
          (1 + t ^ 2) ^ n * (crrPoly lam eta n).eval x) /
          (crrMaxParam 0 lam 1 * (t - x) * (1 + t ^ 2) ^ n)) =ᵐ[crrMeasureZero lam eta]
      fun t : ℝ ↦
        (1 / crrMaxParam 0 lam 1) *
          ((crrAssocDivDiff 0 lam eta x n).eval t / (1 + t ^ 2) ^ n) := by
    have hne : ∀ᵐ t : ℝ ∂crrMeasureZero lam eta, t ≠ x := by
      rw [ae_iff]
      have hset : {a : ℝ | ¬a ≠ x} = {x} := by ext a; simp
      rw [hset, crrMeasureZero_def, withDensity_apply _ (measurableSet_singleton x),
        Measure.restrict_singleton, lintegral_smul_measure, Real.volume_singleton, zero_smul]
    refine hne.mono fun t ht ↦ ?_
    dsimp only
    rw [crrAssocDivDiff_eval_of_ne 0 lam eta x n ht, crrPoly_def]
    have h1t : (1 + t ^ 2) ^ n ≠ 0 := pow_ne_zero n (by positivity)
    field_simp [hM1, sub_ne_zero.mpr ht, h1t]
  rw [integral_congr_ae hae, integral_const_mul,
    ← crrLineMeasure_zero_eq_crrMeasureZero hlam eta, ← crrAssocIntegral_def]
  exact crrAssocIntegral_eq_assocCrrPoly_pred hk eta x n

end MeasureIdentification

/-! ### 3. Measure-Level Orthogonality Failure of the Printed `β` Formula (Erratum 1) -/

section PrintedBetaFailure

private lemma circleDensityMeasure_singleton_one_eq_zero {dens : ℂ → ℝ}
    (hc : Continuous dens) (hd : ∀ z ∈ Metric.sphere (0 : ℂ) 1, 0 ≤ dens z)
    [IsFiniteMeasure (TauCeti.circleDensityMeasure dens)] :
    (TauCeti.circleDensityMeasure dens) {1} = 0 := by
  let ν := TauCeti.circleDensityMeasure dens
  refine (measureReal_eq_zero_iff (measure_ne_top ν {1})).mp ?_
  have h1 : ν.real {1} =
      ∫ z : Circle, ({1} : Set ℂ).indicator (fun _ ↦ (1 : ℝ)) (z : ℂ) ∂ν := by
    have heq : (fun z : Circle ↦ ({1} : Set ℂ).indicator (fun _ ↦ (1 : ℝ)) (z : ℂ)) =
        ({1} : Set Circle).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; by_cases hz : z = 1
      · simp [hz]
      · have hz1 : (z : ℂ) ≠ 1 := fun h ↦ hz (Circle.coe_injective h)
        simp [hz, hz1]
    rw [heq, integral_indicator (measurableSet_singleton 1),
      setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, TauCeti.integral_circleDensityMeasure (E := ℝ)
      (hc.comp (continuous_circleMap 0 1)).aestronglyMeasurable hd,
    Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero ?_, smul_zero]
  intro θ hθ
  have hne : circleMap 0 1 θ ≠ (1 : ℂ) := by
    intro heq
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
      simpa [circleMap] using heq
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
    have hk' : (θ : ℂ) = (k : ℂ) * (2 * Real.pi) :=
      mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk)
    have hk_real : θ = (k : ℝ) * (2 * Real.pi) := by simpa using congrArg Complex.re hk'
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk_pos : (0 : ℤ) < k := by
      by_contra hle; push Not at hle
      have hk0 : (k : ℝ) ≤ 0 := by exact_mod_cast hle
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 h2pi.le
      linarith [hθ.1, hk_real]
    have hk_lt : k < 1 := by
      by_contra hge; push Not at hge
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hge
      have hmul : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith
      linarith [hθ.2, hk_real]
    omega
  simp [hne]

/-- Existence of an absolutely continuous Bernstein–Szegő probability measure `ν` on `Circle`
with infinite support, `ν {1} = 0`, and $n = 1$ Verblunsky coefficient matching the printed
(un-doubled) Theorem 3.4 formula at $(k, \lambda, \eta) = (0, 1, 0)$. -/
theorem exists_opucMeasure_printedBeta_zero_one_zero :
    ∃ ν : Measure Circle, IsProbabilityMeasure ν ∧ ν.support.Infinite ∧ ν {1} = 0 ∧
      verblunskyAlpha ν 1 = -starRingEnd ℂ (printedCrrVerblunskyBeta 0 1 0 0) := by
  let a : ℕ → ℂ := fun _ ↦ (-1 / 2 : ℂ)
  have ha : ∀ j < 1, ‖a j‖ < 1 := fun _ _ ↦ by norm_num [a]
  let ν := bernsteinSzegoMeasure a 1
  have ⟨hprob, _, hα, _⟩ := bernsteinSzegoMeasure_opuc_properties ha
  have ⟨_, hsupp⟩ := bernsteinSzegoMeasure_finite_and_infinite_support ha
  have hprinted : printedCrrVerblunskyBeta 0 1 0 0 = 1 / 2 := by
    have hM1 : crrMaxParam 0 1 1 = 1 / 2 := by rw [crrMaxParam_def]; norm_num
    rw [printedCrrVerblunskyBeta_def, crrTau_zero, hM1]
    simp [crrCoeffC_succ]; norm_num
  refine ⟨ν, hprob, hsupp, ?_, ?_⟩
  · have hfin : IsFiniteMeasure (TauCeti.circleDensityMeasure (bernsteinSzegoDensity a 1)) := by
      rw [← bernsteinSzegoMeasure_def]; exact inferInstance
    rw [show ν = TauCeti.circleDensityMeasure (bernsteinSzegoDensity a 1) from
      bernsteinSzegoMeasure_def a 1]
    exact circleDensityMeasure_singleton_one_eq_zero (continuous_bernsteinSzegoDensity a ha)
      (fun w _ ↦ (bernsteinSzegoDensity_pos ha w).le)
  · rw [hα 0 Nat.zero_lt_one, hprinted]
    simp only [a, map_div₀, map_one, map_ofNat]; norm_num

/-- **Measure-level orthogonality failure for the printed $\beta_{n-1}$ formula (Erratum 1)**:
for *every* infinite-support probability measure `ν` on `Circle` with `ν {1} = 0` whose first
Verblunsky coefficient satisfies `verblunskyAlpha ν 1 = -starRingEnd ℂ
(printedCrrVerblunskyBeta 0 1 0 0)` (`= -1/2`), its Cayley pullback fails the $n = j = 1$
Theorem 3.4 rational orthogonality identity (`3/4 ≠ 1/2 = crrGamma 0 1 1`). -/
theorem erratum1_printedVerblunskyBeta_orthogonality_failure {ν : Measure Circle}
    [IsProbabilityMeasure ν] (hsupp : ν.support.Infinite) (h1 : ν {1} = 0)
    (hα : verblunskyAlpha ν 1 = -starRingEnd ℂ (printedCrrVerblunskyBeta 0 1 0 0)) :
    ∫ x : ℝ, x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1) ∂(ν.map circleToReal) =
        3 / 4 ∧
      ∫ x : ℝ, x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1) ∂(ν.map circleToReal) ≠
        crrGamma 0 1 1 := by
  have hprinted : printedCrrVerblunskyBeta 0 1 0 0 = 1 / 2 := by
    have hM1 : crrMaxParam 0 1 1 = 1 / 2 := by rw [crrMaxParam_def]; norm_num
    rw [printedCrrVerblunskyBeta_def, crrTau_zero, hM1]
    simp [crrCoeffC_succ]; norm_num
  have hα_val : verblunskyAlpha ν 1 = (-1 / 2 : ℂ) := by
    rw [hα, hprinted, map_div₀, map_one, map_ofNat]; norm_num
  have hΦ1 : opucPhi ν 1 = X + C (-1 / 2 : ℂ) := by
    rw [opucPhi_succ_eq hsupp 0, opucPhi_zero, opucPhiStar_zero, hα_val]; simp
  have horth := opucPhi_orthog_X_pow hsupp 1 Nat.zero_lt_one
  rw [hΦ1, pow_zero, circlePolyInner_add_left, ← mul_one (C (-1 / 2 : ℂ)),
    circlePolyInner_C_mul_left, circlePolyInner_def, circlePolyInner_def] at horth
  simp only [eval_X, eval_one, map_one, mul_one, integral_const, Measure.real,
    measure_univ, ENNReal.toReal_one, one_smul] at horth
  have hmom1 : ∫ z : Circle, (z : ℂ) ∂ν = (1 / 2 : ℂ) := by linear_combination horth
  have hmom_conj : ∫ z : Circle, starRingEnd ℂ (z : ℂ) ∂ν = (1 / 2 : ℂ) := by
    rw [integral_conj, hmom1, map_div₀, map_one, map_ofNat]
  have hint_r : Integrable (fun x : ℝ ↦ x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1))
      (ν.map circleToReal) := by
    have := (Measure.isProbabilityMeasure_map_iff measurable_circleToReal.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure ν)
    exact integrable_pow_mul_crrPoly_div_real zero_lt_one 0 le_rfl (ν.map circleToReal)
  have hint_z : Integrable (fun z : Circle ↦ (z : ℂ)) ν :=
    Integrable.of_bound Circle.measurable_coe.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z ↦ by simp [z.norm_coe])
  have hint_zc : Integrable (fun z : Circle ↦ starRingEnd ℂ (z : ℂ)) ν := by
    simpa [Complex.conjCLE_apply] using Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_z
  have hae_ne : ∀ᵐ z ∂ν, z ≠ 1 := ae_iff.mpr (by simpa using h1)
  have hae : (fun z : Circle ↦ Complex.ofRealCLM ((circleToReal z) ^ 1 *
        ((crrPoly 1 0 1).eval (circleToReal z) / ((circleToReal z) ^ 2 + 1) ^ 1))) =ᵐ[ν]
      fun z : Circle ↦ (1 / 4 : ℂ) * ((z : ℂ) + 2 + starRingEnd ℂ (z : ℂ)) := by
    refine hae_ne.mono fun z hz ↦ ?_
    dsimp only; generalize hxe : circleToReal z = x
    have hzx : (z : ℂ) = ((x : ℂ) + Complex.I) / ((x : ℂ) - Complex.I) := by
      rw [← coe_cayleyToCircle, ← hxe, cayleyToCircle_circleToReal hz]
    have hxi := real_sub_I_ne_zero x
    have hstar_z : starRingEnd ℂ (z : ℂ) = ((x : ℂ) - Complex.I) / ((x : ℂ) + Complex.I) := by
      apply mul_right_cancel₀ z.coe_ne_zero
      rw [Complex.conj_mul', z.norm_coe, Complex.ofReal_one, one_pow, hzx,
        div_mul_div_cancel₀ (real_add_I_ne_zero x), div_self hxi]
    have hP1 : (crrPoly 1 0 1).eval x = x := by
      rw [crrPoly_one, crrCoeffC_succ]; simp
    simp only [Complex.ofRealCLM_apply, hP1, pow_one]; push_cast
    rw [hstar_z, hzx]
    have hx2 : (x : ℂ) ^ 2 + 1 = ((x : ℂ) + Complex.I) * ((x : ℂ) - Complex.I) := by
      linear_combination Complex.I_sq
    rw [hx2]; field_simp [hxi, real_add_I_ne_zero x]; ring
  have hc_eq : ((∫ x : ℝ, x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1)
        ∂(ν.map circleToReal) : ℝ) : ℂ) = (3 / 4 : ℂ) := by
    have hcomp_int : Integrable ((fun x : ℝ ↦
        x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1)) ∘ circleToReal) ν :=
      hint_r.comp_aemeasurable measurable_circleToReal.aemeasurable
    rw [integral_map measurable_circleToReal.aemeasurable hint_r.aestronglyMeasurable,
      ← Complex.ofRealCLM_apply]
    change Complex.ofRealCLM (∫ z : Circle, ((fun x : ℝ ↦
      x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1)) ∘ circleToReal) z ∂ν) = _
    rw [← Complex.ofRealCLM.integral_comp_comm hcomp_int]
    change ∫ z : Circle, Complex.ofRealCLM ((circleToReal z) ^ 1 *
      ((crrPoly 1 0 1).eval (circleToReal z) / ((circleToReal z) ^ 2 + 1) ^ 1)) ∂ν = _
    have hadd1 : Integrable (fun z : Circle ↦ (z : ℂ) + 2) ν := by
      simpa using hint_z.add (integrable_const (2 : ℂ))
    have hsum : ∫ z : Circle, ((z : ℂ) + 2 + starRingEnd ℂ (z : ℂ)) ∂ν =
        (∫ z : Circle, ((z : ℂ) + 2) ∂ν) + ∫ z : Circle, starRingEnd ℂ (z : ℂ) ∂ν :=
      integral_add (f := fun z : Circle ↦ (z : ℂ) + 2)
        (g := fun z : Circle ↦ starRingEnd ℂ (z : ℂ)) hadd1 hint_zc
    have hsum1 : ∫ z : Circle, ((z : ℂ) + 2) ∂ν =
        (∫ z : Circle, (z : ℂ) ∂ν) + ∫ _ : Circle, (2 : ℂ) ∂ν :=
      integral_add (f := fun z : Circle ↦ (z : ℂ)) (g := fun _ : Circle ↦ (2 : ℂ))
        hint_z (integrable_const (2 : ℂ))
    rw [integral_congr_ae hae, integral_const_mul, hsum, hsum1, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, one_smul, hmom1, hmom_conj]
    norm_num
  have hreal : ∫ x : ℝ, x ^ 1 * ((crrPoly 1 0 1).eval x / (x ^ 2 + 1) ^ 1)
      ∂(ν.map circleToReal) = 3 / 4 := by
    apply Complex.ofReal_injective; simpa using hc_eq
  have hγ : crrGamma 0 1 1 = 1 / 2 := by
    rw [crrGamma_succ, crrGamma_zero, crrMaxParam_def]; norm_num
  exact ⟨hreal, by rw [hreal, hγ]; norm_num⟩

end PrintedBetaFailure

end Papers.arxiv_2212_02260

end
