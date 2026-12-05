module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail A. Komarov, "A Newman type bound
   for $L_p[-1,1]$-means of the logarithmic derivative of polynomials having all zeros on the
   unit circle", arXiv:2209.06689, https://arxiv.org/abs/2209.06689, DOI:
   https://doi.org/10.1007/s00365-023-09622-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06689.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2209_06689.PoissonLevelSets

/-!
# Superlevel Measure Lower Bound, Endpoint Concentration, and Sharpness (Theorem 2)

Proof of Theorem 2, Remark 4, sharpness of Theorem 2 via `extremalLogDeriv n`,
and Remark 1 from Mikhail A. Komarov, *A Newman type bound for $L_p[-1,1]$-means of the
logarithmic derivative of polynomials having all zeros on the unit circle* (`arXiv:2209.06689`,
`main.tex`, Section 1 lines 133–174 and Section 3 lines 458–617).

## Main declarations

* `theorem2_measure_inter_ge`, `theorem2_measure_ge`: Lebesgue measure lower bound
  `komarovK δ / n ≤ volume.real (weakZeroSet z δ ∩ endpointZone n δ)` and
  `komarovK δ / n ≤ volume.real (weakZeroSet z δ)`.
* `remark4_strict_on_interval`, `remark4_exists_interval_subset`: open subinterval
  `(α, β) ⊆ weakZeroSet z δ ∩ endpointZone n δ` inside `(-1, 1) \ {0}` of length at least
  `(1 / 2) * (komarovK δ / n)` (Remark 4).
* `extremal_poles_on_sphere`, `re_mul_extremalLogDeriv`, `extremal_measure_upper_bound`,
  `remark1_extremal_measure_zero`: sharpness of Theorem 2 via the `n`-th roots of `-Complex.I`
  and vanishing superlevel measure for `1 / 2 ≤ δ` (Remark 1).

## Source correspondence

* `main.tex`, Section 1 (`lines 133–144`),
  Section 3 (`lines 458–611`): `theorem2_measure_inter_ge`, `theorem2_measure_ge`.
* `main.tex`, Section 3 (`lines 613–617`):
  `remark4_strict_on_interval`, `remark4_exists_interval_subset`.
* `main.tex`, Section 1 (`lines 161–174`):
  `extremal_poles_on_sphere`, `re_mul_extremalLogDeriv`, `extremal_measure_upper_bound`,
  `remark1_extremal_measure_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_06689

open scoped Polynomial Real
open MeasureTheory

section MeasureHelpers

private lemma volume_Icc_ne_top (a b : ℝ) : volume (Set.Icc a b) ≠ ⊤ := by
  rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top

private lemma volume_Ioo_ne_top (a b : ℝ) : volume (Set.Ioo a b) ≠ ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

end MeasureHelpers

section SharpnessAndRemark1

private noncomputable def extremalPole (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp ((((-(Real.pi / 2) + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma norm_extremalPole (n : ℕ) (k : Fin n) : ‖extremalPole n k‖ = 1 := by
  rw [extremalPole]; exact Complex.norm_exp_ofReal_mul_I _

private lemma extremalPole_pow_eq_neg_I {n : ℕ} (hn : 1 ≤ n) (k : Fin n) :
    extremalPole n k ^ n = -Complex.I := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [extremalPole, ← Complex.exp_nat_mul]
  have harg :
      (n : ℂ) * ((((-(Real.pi / 2) + 2 * Real.pi * (k : ℝ)) / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
        (-(Real.pi / 2) : ℝ) * Complex.I + (k : ℕ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hn_ne]
  rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one,
    Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I, Complex.inv_I]

private lemma injective_extremalPole {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (extremalPole n) := by
  intro j k hjk
  rw [extremalPole, extremalPole, Complex.exp_eq_exp_iff_exists_int] at hjk
  obtain ⟨m, hm⟩ := hjk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hre : (-(Real.pi / 2) + 2 * Real.pi * (j : ℝ)) / (n : ℝ) =
      (-(Real.pi / 2) + 2 * Real.pi * (k : ℝ)) / (n : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hm
    simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using this
  have hmul : 2 * Real.pi * ((j : ℝ) - (k : ℝ)) = 2 * Real.pi * ((m : ℝ) * (n : ℝ)) := by
    have h1 := congrArg (fun t : ℝ ↦ t * (n : ℝ)) hre
    rw [div_mul_cancel₀ _ hn_pos.ne', add_mul, div_mul_cancel₀ _ hn_pos.ne'] at h1; linarith
  have hdiff : ((j : ℤ) - (k : ℤ)) = m * (n : ℤ) := by
    exact_mod_cast mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hmul
  have hj_lt : (j : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr j.isLt
  have hk_lt : (k : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr k.isLt
  have hm_zero : m = 0 := by
    by_contra hm_ne; rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · have : m * (n : ℤ) ≤ -1 * (n : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · exact hm_ne rfl
    · have : 1 * (n : ℤ) ≤ m * (n : ℤ) := mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
  subst hm_zero; simp only [zero_mul, sub_eq_zero] at hdiff
  exact Fin.ext (Int.ofNat.inj hdiff)

private noncomputable def extremalPoly (n : ℕ) : Polynomial ℂ :=
  Polynomial.X ^ n + Polynomial.C Complex.I

private lemma monic_extremalPoly {n : ℕ} (hn : 1 ≤ n) : (extremalPoly n).Monic := by
  rw [extremalPoly]; refine (Polynomial.monic_X_pow n).add_of_left ?_
  simp only [Polynomial.degree_C Complex.I_ne_zero, Polynomial.degree_X_pow]
  exact Nat.cast_pos.mpr (by omega)

private lemma natDegree_extremalPoly {n : ℕ} (hn : 1 ≤ n) : (extremalPoly n).natDegree = n := by
  rw [extremalPoly]
  have hdeg : (Polynomial.C Complex.I).natDegree < (Polynomial.X ^ n : Polynomial ℂ).natDegree := by
    simp; omega
  exact (Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg).trans (Polynomial.natDegree_X_pow n)

private lemma unitCirclePoly_extremalPole_eq {n : ℕ} (hn : 1 ≤ n) :
    unitCirclePoly (extremalPole n) = extremalPoly n := by
  have hdvd : ∀ s : Finset (Fin n),
      (∏ k ∈ s, (Polynomial.X - Polynomial.C (extremalPole n k))) ∣ extremalPoly n := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_dvd : (Polynomial.X - Polynomial.C (extremalPole n a)) ∣ extremalPoly n := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, extremalPoly, Polynomial.eval_add,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          extremalPole_pow_eq_neg_I hn a, neg_add_cancel]
      have hcop : IsCoprime (Polynomial.X - Polynomial.C (extremalPole n a))
          (∏ k ∈ s, (Polynomial.X - Polynomial.C (extremalPole n k))) :=
        IsCoprime.prod_right fun k hk ↦ Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (IsUnit.mk0 _ (sub_ne_zero.mpr fun heq ↦ ha (injective_extremalPole hn heq ▸ hk)))
      exact hcop.mul_dvd ha_dvd ih
  have hdvd_all : unitCirclePoly (extremalPole n) ∣ extremalPoly n := by
    rw [unitCirclePoly_def]; exact hdvd Finset.univ
  refine (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (unitCirclePoly_monic (extremalPole n)) (monic_extremalPoly hn) hdvd_all ?_).symm
  rw [natDegree_extremalPoly hn, natDegree_unitCirclePoly]

/-- Sharpness extremal configuration on the unit circle: taking `z` to be the `n` roots of
`-Complex.I` gives `‖z k‖ = 1` and `unitCircleLogDeriv z x = extremalLogDeriv n x` for every
`x : ℝ`. -/
theorem extremal_poles_on_sphere {n : ℕ} (hn : 1 ≤ n) :
    ∃ z : Fin n → ℂ, (∀ k, ‖z k‖ = 1) ∧
      ∀ x : ℝ, unitCircleLogDeriv z (x : ℂ) = extremalLogDeriv n (x : ℂ) := by
  refine ⟨extremalPole n, norm_extremalPole n, fun x ↦ ?_⟩
  have hne_pole : ∀ k, (x : ℂ) ≠ extremalPole n k := by
    intro k heq
    have hpow := congrArg (fun w : ℂ ↦ (w ^ n).im) heq
    rw [extremalPole_pow_eq_neg_I hn k, ← Complex.ofReal_pow, Complex.ofReal_im,
      Complex.neg_im, Complex.I_im] at hpow; linarith
  rw [unitCircleLogDeriv_eq_derivative_div (extremalPole n) hne_pole,
    unitCirclePoly_extremalPole_eq hn, extremalPoly, extremalLogDeriv_def,
    Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_C, add_zero,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]

/-- Real part identity
`((x : ℂ) * extremalLogDeriv n (x : ℂ)).re = n * x ^ (2 * n) / (x ^ (2 * n) + 1)`
for `1 ≤ n` and `x : ℝ`. -/
theorem re_mul_extremalLogDeriv {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((x : ℂ) * extremalLogDeriv n (x : ℂ)).re = (n : ℝ) * x ^ (2 * n) / (x ^ (2 * n) + 1) := by
  rw [extremalLogDeriv_def]
  have hmul : (x : ℂ) * ((n : ℂ) * (x : ℂ) ^ (n - 1)) = (n : ℂ) * (x : ℂ) ^ n := by
    rw [← mul_assoc, mul_comm (x : ℂ) (n : ℂ), mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
  rw [mul_div_assoc', hmul, ← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
  set u : ℝ := x ^ n
  rw [Complex.div_re, show Complex.normSq ((u : ℂ) + Complex.I) = u ^ 2 + 1 by
    rw [Complex.normSq_apply]; simp [sq]]
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re, add_zero,
    Complex.add_im, Complex.I_im, zero_add, zero_mul, zero_div]
  rw [show u ^ 2 = x ^ (2 * n) by dsimp only [u]; rw [← pow_mul, Nat.mul_comm n 2]]; ring

/-- Sharpness upper bound for Theorem 2: for `1 ≤ n` and `δ ∈ (0, 1 / 2)`, the superlevel set
`E_δ(g̃_n)` has Lebesgue measure strictly less than `Real.log (δ⁻¹ - 1) / n`. -/
theorem extremal_measure_upper_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        δ * (n : ℝ) ≤ |((x : ℂ) * extremalLogDeriv n (x : ℂ)).re|} <
      Real.log (δ⁻¹ - 1) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ₀ : 0 < δ := hδ.1; have hδ₁ : δ < 1 / 2 := hδ.2
  have ha_gt_one : 1 < δ⁻¹ - 1 := by
    have : 2 < δ⁻¹ := (lt_inv_comm₀ zero_lt_two hδ₀).mpr (by linarith); linarith
  set a : ℝ := δ⁻¹ - 1
  have ha_pos : 0 < a := zero_lt_one.trans ha_gt_one
  set t : ℝ := Real.log a / (2 * (n : ℝ))
  have ht_pos : 0 < t := div_pos (Real.log_pos ha_gt_one) (by positivity)
  set r : ℝ := Real.exp (-t)
  have hr_pos : 0 < r := Real.exp_pos (-t)
  have hr_lt_one : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hr_pow : r ^ (2 * n) = a⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.exp_mul,
      show -t * ((2 * n : ℕ) : ℝ) = -Real.log a by
        dsimp only [t]; push_cast; field_simp [hn_pos.ne'],
      Real.exp_neg, Real.exp_log ha_pos]
  have hsub : {x ∈ Set.Icc (-1 : ℝ) 1 |
      δ * (n : ℝ) ≤ |((x : ℂ) * extremalLogDeriv n (x : ℂ)).re|} ⊆
      Set.Icc (-1 : ℝ) (-r) ∪ Set.Icc r 1 := by
    intro x hx; rw [Set.mem_ofPred_eq, re_mul_extremalLogDeriv hn x] at hx
    have hx2n_nonneg : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    have hden_pos : 0 < x ^ (2 * n) + 1 := by linarith
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hden_pos] at hx
    have ha_inv_eq : a⁻¹ = δ / (1 - δ) := by
      dsimp only [a]; have h1δ : 1 - δ ≠ 0 := by linarith
      field_simp [hδ₀.ne', h1δ]
    have ha_inv_le : a⁻¹ ≤ |x| ^ (2 * n) := by
      rw [ha_inv_eq, div_le_iff₀ (by linarith : 0 < 1 - δ), Even.pow_abs (even_two_mul n)]
      nlinarith
    have hr_le_abs : r ≤ |x| := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (abs_nonneg x) (by omega : 2 * n ≠ 0); linarith
    rcases le_or_gt 0 x with hx0 | hx0
    · right; rw [abs_of_nonneg hx0] at hr_le_abs; exact ⟨hr_le_abs, hx.1.2⟩
    · left; rw [abs_of_neg hx0] at hr_le_abs; exact ⟨hx.1.1, by linarith⟩
  have hdisj : Disjoint (Set.Icc (-1 : ℝ) (-r)) (Set.Icc r 1) :=
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  have hvol_union : volume.real (Set.Icc (-1 : ℝ) (-r) ∪ Set.Icc r 1) = 2 * (1 - r) := by
    rw [measureReal_union hdisj measurableSet_Icc (volume_Icc_ne_top (-1) (-r))
        (volume_Icc_ne_top r 1), Real.volume_real_Icc_of_le (by linarith),
      Real.volume_real_Icc_of_le (by linarith)]; ring
  have hunion_ne_top : volume (Set.Icc (-1 : ℝ) (-r) ∪ Set.Icc r 1) ≠ ⊤ :=
    (measure_union_lt_top (volume_Icc_ne_top (-1) (-r)).lt_top (volume_Icc_ne_top r 1).lt_top).ne
  have hexp_bound : 1 - r < t := by
    have := Real.add_one_lt_exp (neg_ne_zero.mpr ht_pos.ne'); dsimp only [r]; linarith
  have h2t : 2 * t = Real.log a / (n : ℝ) := by dsimp only [t]; ring
  calc volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
        δ * (n : ℝ) ≤ |((x : ℂ) * extremalLogDeriv n (x : ℂ)).re|}
      ≤ 2 * (1 - r) := hvol_union ▸ measureReal_mono hsub hunion_ne_top
    _ < Real.log (δ⁻¹ - 1) / (n : ℝ) := by linarith

/-- Remark 1: for all `1 ≤ n` and `1 / 2 ≤ δ`, the superlevel set `E_δ(g̃_n)` has Lebesgue
measure zero. -/
theorem remark1_extremal_measure_zero {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 1 / 2 ≤ δ) :
    volume.real {x ∈ Set.Icc (-1 : ℝ) 1 |
      δ * (n : ℝ) ≤ |((x : ℂ) * extremalLogDeriv n (x : ℂ)).re|} = 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsub : {x ∈ Set.Icc (-1 : ℝ) 1 |
      δ * (n : ℝ) ≤ |((x : ℂ) * extremalLogDeriv n (x : ℂ)).re|} ⊆ ({-1, 1} : Set ℝ) := by
    intro x hx; rw [Set.mem_ofPred_eq, re_mul_extremalLogDeriv hn x] at hx
    have hx2n_nonneg : 0 ≤ x ^ (2 * n) := Even.pow_nonneg (even_two_mul n) x
    have hden_pos : 0 < x ^ (2 * n) + 1 := by linarith
    rw [abs_of_nonneg (by positivity), le_div_iff₀ hden_pos] at hx
    have hx2n_abs : x ^ (2 * n) = |x| ^ (2 * n) := (Even.pow_abs (even_two_mul n) x).symm
    have hpow_ge : 1 ≤ |x| ^ (2 * n) := by
      have hmul : (1 / 2 : ℝ) * (n : ℝ) * (x ^ (2 * n) + 1) ≤ δ * (n : ℝ) * (x ^ (2 * n) + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hn_pos.le) hden_pos.le
      nlinarith [hx.2, hmul, hx2n_abs]
    have habs_le : |x| ≤ 1 := abs_le.mpr hx.1
    have hpow_eq : |x| ^ (2 * n) = 1 := le_antisymm (pow_le_one₀ (abs_nonneg x) habs_le) hpow_ge
    have habs_eq : |x| = 1 := by
      by_contra hne
      have := pow_lt_one₀ (abs_nonneg x) (lt_of_le_of_ne habs_le hne) (by omega : 2 * n ≠ 0)
      linarith
    rcases abs_eq zero_le_one |>.mp habs_eq with rfl | rfl <;> simp
  rw [measureReal_def, measure_mono_null hsub ((Set.toFinite _).measure_zero volume),
    ENNReal.toReal_zero]

end SharpnessAndRemark1

section Theorem2AndRemark4

private noncomputable def komarovRho (n : ℕ) (δ : ℝ) : ℝ := (2 * (2 + 4 * δ) * (n : ℝ))⁻¹

private lemma komarovRho_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) : 0 < komarovRho n δ := by
  have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [komarovRho]; positivity

private lemma komarovRho_le_quarter {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) :
    komarovRho n δ ≤ 1 / 4 := by
  have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  rw [komarovRho, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith

private lemma inv_two_mul_komarovRho {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) :
    (2 * komarovRho n δ)⁻¹ = (2 + 4 * δ) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_pos : 0 < 2 + 4 * δ := by linarith
  rw [komarovRho]; field_simp [hn_pos.ne', hM_pos.ne']

private lemma komarovK_lt_one {δ : ℝ} (hδ₀ : 0 < δ) : komarovK δ < 1 := by
  rw [komarovK_def]; rw [div_lt_one (sq_pos_of_pos (by linarith : 0 < 1 + 2 * δ))]; nlinarith

private lemma mul_rpow_sub_eq {n : ℕ} (hn : 1 ≤ n) (c e : ℝ) :
    c * (n : ℝ) ^ (1 - e) = (n : ℝ) * (c / (n : ℝ) ^ e) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_pos : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos hn_pos e
  have hadd : (n : ℝ) ^ e * (n : ℝ) ^ (1 - e) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
  calc c * (n : ℝ) ^ (1 - e)
      = (c / (n : ℝ) ^ e) * ((n : ℝ) ^ e * (n : ℝ) ^ (1 - e)) := by field_simp [hrpow_pos.ne']
    _ = (n : ℝ) * (c / (n : ℝ) ^ e) := by rw [hadd]; ring

private noncomputable def seqH (n : ℕ) (δ : ℝ) (m j : ℕ) : ℝ :=
  (2 + 4 * δ) * (n : ℝ) ^ (1 - (j : ℝ) / ((m : ℝ) + 1))

private noncomputable def seqS (n : ℕ) (δ : ℝ) (m j : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (1 - 2 * δ) * (n : ℝ) ^ ((1 - 1 / ((m : ℝ) + 1)) - (j : ℝ) / ((m : ℝ) + 1))

private lemma seqH_mem_Icc {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) {m j : ℕ} (hj : j ≤ m) :
    seqH n δ m j ∈ Set.Icc 1 (2 * komarovRho n δ)⁻¹ := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hj_le : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
  have hdiv_nonneg : 0 ≤ (j : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg j) hm1_pos.le
  have hdiv_le_one : (j : ℝ) / ((m : ℝ) + 1) ≤ 1 := (div_le_one hm1_pos).mpr (by linarith)
  rw [seqH, inv_two_mul_komarovRho hn hδ₀, Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · have := Real.one_le_rpow hn_ge (by linarith : 0 ≤ 1 - (j : ℝ) / ((m : ℝ) + 1)); nlinarith
  · have : (n : ℝ) ^ (1 - (j : ℝ) / ((m : ℝ) + 1)) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn_ge
        (by linarith : 1 - (j : ℝ) / ((m : ℝ) + 1) ≤ 1)
    nlinarith

private lemma antitone_threshold {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) (m : ℕ)
    {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m) :
    komarovT (komarovRho n δ) (seqH n δ m j) ≤ komarovT (komarovRho n δ) (seqH n δ m i) := by
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hdiv : (i : ℝ) / ((m : ℝ) + 1) ≤ (j : ℝ) / ((m : ℝ) + 1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
  have hH_le : seqH n δ m j ≤ seqH n δ m i := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn_ge (by linarith)) (by linarith)
  exact ((strictMonoOn_komarovT_Ici (komarovRho_pos hn hδ₀)).monotoneOn
    (seqH_mem_Icc hn hδ₀ hjm).1 (seqH_mem_Icc hn hδ₀ (hij.trans hjm)).1 hH_le)

private noncomputable def levelBucket {n : ℕ} (z : Fin n → ℂ) (δ : ℝ) (m j : ℕ) :
    Finset (Fin n) :=
  if j = 0 then
    Finset.univ.filter fun k ↦ komarovT (komarovRho n δ) (seqH n δ m 0) ≤ |(z k).re|
  else if j ≤ m then
    Finset.univ.filter fun k ↦
      komarovT (komarovRho n δ) (seqH n δ m j) ≤ |(z k).re| ∧
        |(z k).re| < komarovT (komarovRho n δ) (seqH n δ m (j - 1))
  else
    Finset.univ.filter fun k ↦ |(z k).re| < komarovT (komarovRho n δ) (seqH n δ m m)

private lemma levelBucket_mem_ge {n : ℕ} {z : Fin n → ℂ} {δ : ℝ} {m j : ℕ} (hjm : j ≤ m)
    {k : Fin n} (hk : k ∈ levelBucket z δ m j) :
    komarovT (komarovRho n δ) (seqH n δ m j) ≤ |(z k).re| := by
  rw [levelBucket] at hk; split_ifs at hk with hj0
  · subst hj0; exact (Finset.mem_filter.mp hk).2
  · exact (Finset.mem_filter.mp hk).2.1

private lemma levelBucket_mem_lt {n : ℕ} {z : Fin n → ℂ} {δ : ℝ} {m j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j ≤ m + 1) {k : Fin n} (hk : k ∈ levelBucket z δ m j) :
    |(z k).re| < komarovT (komarovRho n δ) (seqH n δ m (j - 1)) := by
  rw [levelBucket] at hk; split_ifs at hk with hj0 hle
  · omega
  · exact (Finset.mem_filter.mp hk).2.2
  · have hj_eq : j = m + 1 := by omega
    subst hj_eq; simpa using (Finset.mem_filter.mp hk).2

private lemma pairwiseDisjoint_levelBucket {n : ℕ} (hn : 1 ≤ n) (z : Fin n → ℂ)
    {δ : ℝ} (hδ₀ : 0 < δ) (m : ℕ) :
    (Set.Iio (m + 2)).PairwiseDisjoint (levelBucket z δ m) := by
  intro i hi j hj hij
  change Disjoint (levelBucket z δ m i) (levelBucket z δ m j)
  rw [Finset.disjoint_left]; intro k hki hkj
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm hkj hki (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have hi_le : i ≤ m := by have := Set.mem_Iio.mp hj; omega
  have hj_le : j ≤ m + 1 := by have := Set.mem_Iio.mp hj; omega
  linarith [levelBucket_mem_ge hi_le hki, levelBucket_mem_lt (by omega) hj_le hkj,
    antitone_threshold hn hδ₀ m (by omega : i ≤ j - 1) (by omega)]

private lemma biUnion_levelBucket {n : ℕ} (z : Fin n → ℂ) (δ : ℝ) (m : ℕ) :
    (Finset.range (m + 2)).biUnion (levelBucket z δ m) = Finset.univ := by
  classical
  ext k; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, iff_true]
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun j ↦
    komarovT (komarovRho n δ) (seqH n δ m j) ≤ |(z k).re|
  by_cases hS : S.Nonempty
  · let j := S.min' hS
    have hj_mem : j ∈ S := Finset.min'_mem S hS
    have hj_lt : j < m + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_le : komarovT (komarovRho n δ) (seqH n δ m j) ≤ |(z k).re| :=
      (Finset.mem_filter.mp hj_mem).2
    refine ⟨j, by omega, ?_⟩
    rw [levelBucket]; split_ifs with hj0 hjm
    · rw [hj0] at hj_le; exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj_le⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, hj_le, ?_⟩
      by_contra hge; push Not at hge
      have hmin_le : j ≤ j - 1 := Finset.min'_le S (j - 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩)
      omega
    · omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨m + 1, by omega, ?_⟩
    rw [levelBucket, ite_eq_right_iff.mpr (fun _ ↦ by omega),
      ite_eq_right_iff.mpr (fun _ ↦ by omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ k, ?_⟩
    by_contra hge; push Not at hge
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hge⟩
    rw [hS] at hm_mem; simp at hm_mem

private noncomputable def alphaWeight {n : ℕ} (z : Fin n → ℂ) (δ : ℝ) (m j : ℕ) : ℝ :=
  ((levelBucket z δ m j).card : ℝ) / (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1))

private lemma endpointZone_contains_star {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) :
    lemma1StarSegment (komarovRho n δ) ⊆ endpointZone n δ := by
  intro x hx
  have hρ₀ := komarovRho_pos hn hδ₀; have hρ₁ := komarovRho_le_quarter hn hδ₀
  have hioo := lemma1StarSegment_subset_Ioo_zero_one hρ₀ hρ₁ hx
  have hgt := lemma1StarSegment_gt_one_sub_three_mul hρ₀ hρ₁ hx
  have hzone_eq : 3 / ((2 + 4 * δ) * (n : ℝ)) = 6 * komarovRho n δ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hM_pos : 0 < 2 + 4 * δ := by linarith
    rw [komarovRho]; field_simp [hn_pos.ne', hM_pos.ne']; ring
  rw [mem_endpointZone_iff]; refine ⟨⟨by linarith [hioo.1], hioo.2.le⟩, ?_⟩
  rw [abs_of_pos hioo.1, hzone_eq]; linarith

private lemma komarovK_div_lt_five_quarter_rho {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ) :
    komarovK δ / (n : ℝ) < 5 * komarovRho n δ / 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12δ : 0 < 1 + 2 * δ := by linarith
  have h24δ : 0 < 2 + 4 * δ := by linarith
  rw [komarovK_def, komarovRho]
  have hpos1 : 0 < 32 * ((1 + 2 * δ) ^ 2 * (n : ℝ)) := by positivity
  have hpos2 : 0 < 4 * (2 * (2 + 4 * δ) * (n : ℝ)) := by positivity
  have hlhs : (3 / 32 : ℝ) * (1 - 2 * δ) / (1 + 2 * δ) ^ 2 / (n : ℝ) =
      3 * (1 - 2 * δ) / (32 * ((1 + 2 * δ) ^ 2 * (n : ℝ))) := by field_simp [hn_pos.ne', h12δ.ne']
  have hrhs : 5 * (2 * (2 + 4 * δ) * (n : ℝ))⁻¹ / 4 = 5 / (4 * (2 * (2 + 4 * δ) * (n : ℝ))) := by
    field_simp [hn_pos.ne', h24δ.ne']
  rw [hlhs, hrhs, div_lt_div_iff₀ hpos1 hpos2]; nlinarith

private lemma case1_pos_branch {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (_hδ₁ : δ < 1 / 2) (m : ℕ)
    (hpos_sum : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (m + 1),
      (((levelBucket z δ m j).filter fun k ↦ 0 < (z k).re).card : ℝ) /
        (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1))) :
    lemma1StarSegment (komarovRho n δ) ⊆ weakZeroSet z δ ∩ endpointZone n δ := by
  intro x hx
  have hρ₀ := komarovRho_pos hn hδ₀; have hρ₁ := komarovRho_le_quarter hn hδ₀
  have hioo := lemma1StarSegment_subset_Ioo_zero_one hρ₀ hρ₁ hx
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hioo.1], hioo.2.le⟩
  refine ⟨?_, endpointZone_contains_star hn hδ₀ hx⟩
  rw [mem_weakZeroSet_iff]; refine ⟨hx_icc, ?_⟩
  let Bpos : ℕ → Finset (Fin n) := fun j ↦ (levelBucket z δ m j).filter fun k ↦ 0 < (z k).re
  have hB_disj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint Bpos := fun i hi j hj hij ↦
    ((pairwiseDisjoint_levelBucket hn z hδ₀ m)
      (Set.mem_Iio.mpr (by have := Finset.mem_range.mp hi; omega))
      (Set.mem_Iio.mpr (by have := Finset.mem_range.mp hj; omega)) hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_ge : ∑ j ∈ Finset.range (m + 1), ((Bpos j).card : ℝ) * seqH n δ m j ≤
      ∑ k : Fin n, unitPoissonKernel (z k) x := by
    calc ∑ j ∈ Finset.range (m + 1), ((Bpos j).card : ℝ) * seqH n δ m j
        = ∑ j ∈ Finset.range (m + 1), ∑ _k ∈ Bpos j, seqH n δ m j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Bpos j, unitPoissonKernel (z k) x := by
          refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ ?_
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hk_mem := Finset.mem_filter.mp hk
          exact lemma1_poisson_ge (hz k) hρ₀ hρ₁ (seqH_mem_Icc hn hδ₀ hj_le)
            (by rw [← abs_of_pos hk_mem.2]; exact levelBucket_mem_ge hj_le hk_mem.1)
            (lemma1StarSegment_subset hρ₀ hρ₁ (seqH_mem_Icc hn hδ₀ hj_le) hx)
      _ = ∑ k ∈ (Finset.range (m + 1)).biUnion Bpos, unitPoissonKernel (z k) x :=
          (Finset.sum_biUnion hB_disj).symm
      _ ≤ ∑ k : Fin n, unitPoissonKernel (z k) x :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦
            unitPoissonKernel_nonneg (hz k) hx_icc
  have hterm_eq : ∑ j ∈ Finset.range (m + 1), ((Bpos j).card : ℝ) * seqH n δ m j =
      (2 + 4 * δ) * (n : ℝ) * ∑ j ∈ Finset.range (m + 1),
        ((Bpos j).card : ℝ) / (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [seqH]; rw [← mul_assoc, mul_comm (((Bpos j).card : ℝ)) (2 + 4 * δ), mul_assoc,
      mul_rpow_sub_eq hn ((Bpos j).card : ℝ) ((j : ℝ) / ((m : ℝ) + 1))]; ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlower : (n : ℝ) + 2 * δ * (n : ℝ) ≤ ∑ k : Fin n, unitPoissonKernel (z k) x := by
    have := mul_le_mul_of_nonneg_left hpos_sum (by positivity : 0 ≤ (2 + 4 * δ) * (n : ℝ))
    nlinarith [hsum_ge, hterm_eq]
  have hdiff_nonneg : 0 ≤ ∑ k : Fin n, unitPoissonKernel (z k) x - (n : ℝ) := by
    have : 0 < 2 * δ * (n : ℝ) := by positivity
    linarith
  rw [abs_re_mul_unitCircleLogDeriv_eq_of_mem_Ioo hz ⟨by linarith [hioo.1], hioo.2⟩,
    abs_of_nonneg hdiff_nonneg]; linarith

private lemma neg_poles_reflection_iff {n : ℕ} (z : Fin n → ℂ) (δ x : ℝ) :
    x ∈ weakZeroSet z δ ∩ endpointZone n δ ↔
      -x ∈ weakZeroSet (fun k ↦ -z k) δ ∩ endpointZone n δ := by
  have hlog : ((-x : ℝ) : ℂ) * unitCircleLogDeriv (fun k ↦ -z k) ((-x : ℝ) : ℂ) =
      (x : ℂ) * unitCircleLogDeriv z (x : ℂ) := by
    rw [unitCircleLogDeriv_def, unitCircleLogDeriv_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Complex.ofReal_neg]
    rw [show -(x : ℂ) - -z k = -((x : ℂ) - z k) by ring, div_neg, neg_mul_neg]
  simp only [Set.mem_inter_iff, mem_weakZeroSet_iff, mem_endpointZone_iff, Set.mem_Icc,
    abs_neg, hlog]
  constructor <;> rintro ⟨⟨⟨h1, h2⟩, h3⟩, ⟨_, h4⟩⟩ <;>
    exact ⟨⟨⟨by linarith, by linarith⟩, h3⟩, ⟨⟨by linarith, by linarith⟩, h4⟩⟩

private lemma exists_pow_exponent_bound {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ₀ : 0 < δ)
    (hδ₁ : δ < 1 / 2) {x : ℝ} (hx_end : 1 - komarovK δ / (2 * (n : ℝ)) < |x|) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 - komarovK δ / (2 * (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1))) ≤ |x| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < komarovK δ := komarovK_pos hδ₀.le hδ₁
  by_cases hn1 : n = 1
  · subst hn1; refine ⟨1, le_rfl, ?_⟩
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at hx_end ⊢; exact hx_end.le
  · have hn_gt : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr (by omega)
    by_cases h1x : 1 - |x| ≤ 0
    · refine ⟨1, le_rfl, ?_⟩
      have : 0 < komarovK δ / (2 * (n : ℝ) ^ (1 + 1 / ((1 : ℝ) + 1))) := by positivity
      linarith
    · push Not at h1x
      set C : ℝ := (komarovK δ / (2 * (n : ℝ))) / (1 - |x|)
      have hC_gt : 1 < C := (one_lt_div h1x).mpr (by linarith)
      obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (n : ℝ) / Real.log C)
      refine ⟨max N 1, le_max_right N 1, ?_⟩
      set m : ℕ := max N 1
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hN_le : Real.log (n : ℝ) / Real.log C ≤ (m : ℝ) + 1 := by
        have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (le_max_left N 1); linarith
      have hlog_le : Real.log (n : ℝ) * (1 / ((m : ℝ) + 1)) ≤ Real.log C := by
        have h1 := (div_le_iff₀ hm1_pos).mpr
          ((div_le_iff₀ (Real.log_pos hC_gt)).mp hN_le |>.trans_eq (mul_comm _ _))
        have h2 : Real.log (n : ℝ) * (1 / ((m : ℝ) + 1)) = Real.log (n : ℝ) / ((m : ℝ) + 1) := by
          ring
        linarith
      have hrpow_le : (n : ℝ) ^ (1 / ((m : ℝ) + 1)) ≤ C := by
        rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log (zero_lt_one.trans hC_gt), Real.exp_le_exp]
        exact hlog_le
      have hprod_le : (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1)) ≤ komarovK δ / (2 * (1 - |x|)) := by
        rw [Real.rpow_add hn_pos, Real.rpow_one, ← show (n : ℝ) * C = komarovK δ / (2 * (1 - |x|))
          by dsimp only [C]; field_simp [hn_pos.ne', h1x.ne']]
        exact mul_le_mul_of_nonneg_left hrpow_le hn_pos.le
      have hdiv_le : 1 - |x| ≤ komarovK δ / (2 * (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1))) := by
        rw [le_div_iff₀ (by positivity)]
        have := (le_div_iff₀ (by positivity : 0 < 2 * (1 - |x|))).mp hprod_le; linarith
      linarith

private lemma case2_pointwise_bound {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hcase2 : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.range (m + 1), alphaWeight z δ m j < 1)
    {x : ℝ} (hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_end : 1 - komarovK δ / (2 * (n : ℝ)) < |x|) :
    δ * (n : ℝ) < |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hK_pos : 0 < komarovK δ := komarovK_pos hδ₀.le hδ₁
  obtain ⟨m, hm1, hm_bound⟩ := exists_pow_exponent_bound hn hδ₀ hδ₁ hx_end
  have hsum_lt_one : ∑ j ∈ Finset.range (m + 1), alphaWeight z δ m j < 1 := hcase2 m hm1
  have hα0_lt : alphaWeight z δ m 0 < 1 :=
    (Finset.single_le_sum (fun j _ ↦ by dsimp only [alphaWeight]; positivity)
      (Finset.mem_range.mpr (by omega))).trans_lt hsum_lt_one
  have hI0_empty : levelBucket z δ m 0 = ∅ := by
    rw [alphaWeight, Nat.cast_zero, zero_div, Real.rpow_zero, div_one] at hα0_lt
    exact Finset.card_eq_zero.mp (Nat.cast_lt_one.mp hα0_lt)
  have hρ₀ := komarovRho_pos hn hδ₀; have hρ₁ := komarovRho_le_quarter hn hδ₀
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨hx_ioo.1.le, hx_ioo.2.le⟩
  have hratio_eq : ∀ j : ℕ, 3 * seqS n δ m j * komarovRho n δ / (4 * seqH n δ m j) =
      komarovK δ / (2 * (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1))) := by
    intro j
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hM_pos : 0 < 2 + 4 * δ := by linarith
    have h12δ : 0 < 1 + 2 * δ := by linarith
    rw [komarovK_def]; dsimp only [seqS, seqH, komarovRho]
    have hrpow_div : (n : ℝ) ^ (1 - 1 / ((m : ℝ) + 1) - (j : ℝ) / ((m : ℝ) + 1)) /
        (n : ℝ) ^ (1 - (j : ℝ) / ((m : ℝ) + 1)) = ((n : ℝ) ^ (1 / ((m : ℝ) + 1)))⁻¹ := by
      rw [← Real.rpow_sub hn_pos,
        show (1 - 1 / ((m : ℝ) + 1) - (j : ℝ) / ((m : ℝ) + 1)) - (1 - (j : ℝ) / ((m : ℝ) + 1)) =
          -(1 / ((m : ℝ) + 1)) by ring, Real.rpow_neg hn_pos.le]
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    set r2 : ℝ := (n : ℝ) ^ (1 - (j : ℝ) / ((m : ℝ) + 1))
    set r3 : ℝ := (n : ℝ) ^ (1 / ((m : ℝ) + 1))
    have hr2_ne : r2 ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hr3_ne : r3 ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    rw [((div_eq_iff hr2_ne).mp hrpow_div).trans (mul_comm _ _)]
    field_simp [hn_pos.ne', hM_pos.ne', h12δ.ne', hr2_ne, hr3_ne]; ring
  have hP_lt : ∀ j ∈ Finset.Icc 1 (m + 1), ∀ k ∈ levelBucket z δ m j,
      unitPoissonKernel (z k) x < seqS n δ m (j - 1) := by
    intro j hj k hk; rw [Finset.mem_Icc] at hj
    have hj1_le : j - 1 ≤ m := by omega
    have hs₀ : 0 < seqS n δ m (j - 1) := by
      dsimp only [seqS]
      have : 0 < 1 - 2 * δ := by linarith
      positivity
    have hs₁ : seqS n δ m (j - 1) < 4 * seqH n δ m (j - 1) / (3 * komarovRho n δ) := by
      have hpos_den : 0 < 4 * seqH n δ m (j - 1) := by linarith [(seqH_mem_Icc hn hδ₀ hj1_le).1]
      have hratio_lt :
          3 * seqS n δ m (j - 1) * komarovRho n δ / (4 * seqH n δ m (j - 1)) < 1 := by
        rw [hratio_eq (j - 1), div_lt_one (by positivity)]
        have : 1 ≤ (n : ℝ) ^ (1 + 1 / ((m : ℝ) + 1)) := Real.one_le_rpow hn_ge (by positivity)
        linarith [komarovK_lt_one hδ₀]
      have := (div_lt_one hpos_den).mp hratio_lt; rw [lt_div_iff₀ (by positivity)]; linarith
    exact lemma2_poisson_lt (hz k) hρ₀ hρ₁ (seqH_mem_Icc hn hδ₀ hj1_le)
      (levelBucket_mem_lt hj.1 hj.2 hk) hs₀ hs₁ hx_icc (by rw [hratio_eq (j - 1)]; exact hm_bound)
  have hsum_all : ∑ k : Fin n, unitPoissonKernel (z k) x =
      (∑ j ∈ Finset.range m, ∑ k ∈ levelBucket z δ m (j + 1), unitPoissonKernel (z k) x) +
        ∑ k ∈ levelBucket z δ m (m + 1), unitPoissonKernel (z k) x := by
    rw [← biUnion_levelBucket z δ m,
      Finset.sum_biUnion ((pairwiseDisjoint_levelBucket hn z hδ₀ m).subset (by simp)),
      Finset.sum_range_succ', hI0_empty, Finset.sum_empty, add_zero, Finset.sum_range_succ]
  have hmid_bound :
      ∑ j ∈ Finset.range m, ∑ k ∈ levelBucket z δ m (j + 1), unitPoissonKernel (z k) x ≤
        (1 / 2 : ℝ) * (1 - 2 * δ) * (n : ℝ) * ∑ j ∈ Finset.range m, alphaWeight z δ m (j + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_icc : j + 1 ∈ Finset.Icc 1 (m + 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
    have hle_j : ∑ k ∈ levelBucket z δ m (j + 1), unitPoissonKernel (z k) x ≤
        ((levelBucket z δ m (j + 1)).card : ℝ) * seqS n δ m j :=
      (Finset.sum_le_sum fun k hk ↦ by simpa using (hP_lt (j + 1) hj_icc k hk).le).trans_eq
        (by simp [nsmul_eq_mul])
    refine hle_j.trans_eq ?_; dsimp only [seqS, alphaWeight]
    rw [show 1 - 1 / ((m : ℝ) + 1) - (j : ℝ) / ((m : ℝ) + 1) =
        1 - ((j + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) by push_cast; ring,
      ← mul_assoc, mul_comm (((levelBucket z δ m (j + 1)).card : ℝ)) _, mul_assoc,
      mul_rpow_sub_eq hn (((levelBucket z δ m (j + 1)).card : ℝ)) _]; ring
  have htop_bound : ∑ k ∈ levelBucket z δ m (m + 1), unitPoissonKernel (z k) x ≤
      (1 / 2 : ℝ) * (1 - 2 * δ) * (n : ℝ) := by
    have hle_top : ∑ k ∈ levelBucket z δ m (m + 1), unitPoissonKernel (z k) x ≤
        ((levelBucket z δ m (m + 1)).card : ℝ) * seqS n δ m m :=
      (Finset.sum_le_sum fun k hk ↦
        (hP_lt (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) k hk).le).trans_eq
        (by simp [nsmul_eq_mul])
    have hsm : seqS n δ m m = (1 / 2 : ℝ) * (1 - 2 * δ) := by
      dsimp only [seqS]; have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [show 1 - 1 / ((m : ℝ) + 1) - (m : ℝ) / ((m : ℝ) + 1) = 0 by field_simp [hm1_ne]; ring,
        Real.rpow_zero, mul_one]
    have hcard_le : ((levelBucket z δ m (m + 1)).card : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (by simpa using Finset.card_le_univ (levelBucket z δ m (m + 1)))
    rw [hsm] at hle_top
    linarith [mul_le_mul_of_nonneg_right hcard_le (by linarith : 0 ≤ (1 / 2 : ℝ) * (1 - 2 * δ))]
  have hα_mid_lt : ∑ j ∈ Finset.range m, alphaWeight z δ m (j + 1) < 1 := by
    have hα0_eq : alphaWeight z δ m 0 = 0 := by
      rw [alphaWeight, hI0_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    rw [Finset.sum_range_succ', hα0_eq, add_zero] at hsum_lt_one; exact hsum_lt_one
  have hcoeff_pos : 0 < (1 / 2 : ℝ) * (1 - 2 * δ) * (n : ℝ) := by
    have : 0 < 1 - 2 * δ := by linarith
    positivity
  have hsum_lt : ∑ k : Fin n, unitPoissonKernel (z k) x < (1 - 2 * δ) * (n : ℝ) := by
    have := mul_lt_mul_of_pos_left hα_mid_lt hcoeff_pos; linarith [hsum_all, hmid_bound, htop_bound]
  have hdiff_neg : ∑ k : Fin n, unitPoissonKernel (z k) x - (n : ℝ) < 0 := by
    have : 0 < 2 * δ * (n : ℝ) := by positivity
    linarith
  rw [abs_re_mul_unitCircleLogDeriv_eq_of_mem_Ioo hz hx_ioo, abs_of_neg hdiff_neg]; linarith

private lemma case2_sub_endpointZone {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ₀ : 0 < δ) (_hδ₁ : δ < 1 / 2) {x : ℝ} (hx_ioo : x ∈ Set.Ioo (-1 : ℝ) 1)
    (hx_end : 1 - komarovK δ / (2 * (n : ℝ)) < |x|) :
    x ∈ endpointZone n δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h12δ : 0 < 1 + 2 * δ := by linarith
  have h24δ : 0 < 2 + 4 * δ := by linarith
  have hpos1 : 0 < 64 * ((1 + 2 * δ) ^ 2 * (n : ℝ)) := by positivity
  have hpos2 : 0 < (2 + 4 * δ) * (n : ℝ) := by positivity
  have hK_lt : komarovK δ / (2 * (n : ℝ)) < 3 / ((2 + 4 * δ) * (n : ℝ)) := by
    rw [komarovK_def, show (3 / 32 : ℝ) * (1 - 2 * δ) / (1 + 2 * δ) ^ 2 / (2 * (n : ℝ)) =
        3 * (1 - 2 * δ) / (64 * ((1 + 2 * δ) ^ 2 * (n : ℝ))) by
      field_simp [hn_pos.ne', h12δ.ne']; ring, div_lt_div_iff₀ hpos1 hpos2]
    nlinarith [show 0 < 1 - 2 * δ by linarith]
  rw [mem_endpointZone_iff]; exact ⟨⟨hx_ioo.1.le, hx_ioo.2.le⟩, by linarith⟩

private abbrev HasTwoDisjointIntervals (n : ℕ) (z : Fin n → ℂ) (δ : ℝ) : Prop :=
  ∃ α₁ β₁ α₂ β₂ : ℝ, α₁ ≤ β₁ ∧ α₂ ≤ β₂ ∧
    Disjoint (Set.Ioo α₁ β₁) (Set.Ioo α₂ β₂) ∧
    komarovK δ / (n : ℝ) ≤ (β₁ - α₁) + (β₂ - α₂) ∧
    Set.Ioo α₁ β₁ ∪ Set.Ioo α₂ β₂ ⊆ weakZeroSet z δ ∩ endpointZone n δ ∧
    Set.Ioo α₁ β₁ ∪ Set.Ioo α₂ β₂ ⊆ Set.Ioo (-1 : ℝ) 1 \ {0}

private lemma case1_intervals {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hcase1 : ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ ∑ j ∈ Finset.range (m + 1), alphaWeight z δ m j) :
    HasTwoDisjointIntervals n z δ := by
  obtain ⟨m, _, hm_sum⟩ := hcase1
  let Bpos : ℕ → Finset (Fin n) := fun j ↦ (levelBucket z δ m j).filter fun k ↦ 0 < (z k).re
  let Bneg : ℕ → Finset (Fin n) := fun j ↦ (levelBucket z δ m j).filter fun k ↦ (z k).re < 0
  have hsplit_alpha : ∑ j ∈ Finset.range (m + 1), alphaWeight z δ m j =
      (∑ j ∈ Finset.range (m + 1), ((Bpos j).card : ℝ) / (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1))) +
      (∑ j ∈ Finset.range (m + 1),
        ((Bneg j).card : ℝ) / (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hunion : Bpos j ∪ Bneg j = levelBucket z δ m j := by
      ext k; simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hk ↦ ?_⟩
      have hT_pos := komarovT_pos (komarovRho_pos hn hδ₀).le
        ((komarovRho_le_quarter hn hδ₀).trans_lt (by norm_num)) (seqH_mem_Icc hn hδ₀ hj_le).1
      have hge := levelBucket_mem_ge hj_le hk
      rcases lt_trichotomy (z k).re 0 with hlt | heq0 | hgt
      · exact Or.inr ⟨hk, hlt⟩
      · rw [heq0, abs_zero] at hge; linarith
      · exact Or.inl ⟨hk, hgt⟩
    have hcard_eq : (levelBucket z δ m j).card = (Bpos j).card + (Bneg j).card := by
      rw [← hunion, Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2)]
    dsimp only [alphaWeight]; rw [hcard_eq, Nat.cast_add, add_div]
  have hρ₀ := komarovRho_pos hn hδ₀; have hρ₁ := komarovRho_le_quarter hn hδ₀
  set ρ : ℝ := komarovRho n δ
  set α₀ : ℝ := (Real.sqrt (1 - 3 * ρ ^ 2) - ρ) / (1 + 2 * ρ); set β₀ : ℝ := 1 - ρ
  have hvol_pos : (5 * ρ / 4 : ℝ) < volume.real (lemma1StarSegment ρ) :=
    lemma1_volume_SStar_gt hρ₀ hρ₁
  have hαβ_lt : α₀ < β₀ := by
    by_contra hge; push Not at hge
    have hemp : lemma1StarSegment ρ = ∅ := by
      rw [lemma1StarSegment_def, Set.Icc_eq_empty (not_le.mpr (lt_of_le_of_ne' hge fun heq ↦ by
        have hsing : Set.Icc α₀ β₀ = {α₀} := by rw [heq, Set.Icc_self]
        rw [lemma1StarSegment_def, hsing, measureReal_def, measure_singleton,
          ENNReal.toReal_zero] at hvol_pos; linarith))]
    rw [hemp, measureReal_def, measure_empty, ENNReal.toReal_zero] at hvol_pos; linarith
  have hlen_full : komarovK δ / (n : ℝ) ≤ β₀ - α₀ := by
    have : volume.real (lemma1StarSegment ρ) = β₀ - α₀ := by
      rw [lemma1StarSegment_def, Real.volume_real_Icc_of_le hαβ_lt.le]
    linarith [komarovK_div_lt_five_quarter_rho hn hδ₀]
  have hioo_sub_star : Set.Ioo α₀ β₀ ⊆ lemma1StarSegment ρ := by
    rw [lemma1StarSegment_def]; exact Set.Ioo_subset_Icc_self
  have hioo_sub_Ioo : Set.Ioo α₀ β₀ ⊆ Set.Ioo (-1 : ℝ) 1 \ {0} := fun x hx ↦ by
    have h01 := lemma1StarSegment_subset_Ioo_zero_one hρ₀ hρ₁ (hioo_sub_star hx)
    exact ⟨⟨by linarith [h01.1], h01.2⟩, fun h0 ↦ h01.1.ne' (Set.mem_singleton_iff.mp h0)⟩
  rcases le_or_gt (1 / 2 : ℝ) (∑ j ∈ Finset.range (m + 1),
      ((Bpos j).card : ℝ) / (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1))) with hpos | hpos_lt
  · have hstar := case1_pos_branch hn hz hδ₀ hδ₁ m hpos
    refine ⟨α₀, β₀, 0, 0, hαβ_lt.le, le_rfl, ?_, by linarith, ?_, ?_⟩
    · rw [Set.Ioo_self]; exact disjoint_bot_right
    · rw [Set.Ioo_self, Set.union_empty]; exact fun x hx ↦ hstar (hioo_sub_star hx)
    · rw [Set.Ioo_self, Set.union_empty]; exact hioo_sub_Ioo
  · have hneg : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (m + 1),
        ((Bneg j).card : ℝ) / (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1)) := by linarith
    let z' : Fin n → ℂ := fun k ↦ -z k
    have hB_eq : ∀ j, (levelBucket z' δ m j).filter (fun k ↦ 0 < (z' k).re) = Bneg j := by
      intro j
      have hb : levelBucket z' δ m j = levelBucket z δ m j := by
        dsimp only [levelBucket, z']; simp only [Complex.neg_re, abs_neg]
      rw [hb]; exact Finset.filter_congr fun k _ ↦ by simp [z']
    have hneg' : (1 / 2 : ℝ) ≤ ∑ j ∈ Finset.range (m + 1),
        (((levelBucket z' δ m j).filter fun k ↦ 0 < (z' k).re).card : ℝ) /
          (n : ℝ) ^ ((j : ℝ) / ((m : ℝ) + 1)) := by simpa only [hB_eq] using hneg
    have hstar' := case1_pos_branch hn (fun k ↦ by simp [z', hz k]) hδ₀ hδ₁ m hneg'
    refine ⟨-β₀, -α₀, 0, 0, by linarith, le_rfl, ?_, by linarith, ?_, ?_⟩
    · rw [Set.Ioo_self]; exact disjoint_bot_right
    · rw [Set.Ioo_self, Set.union_empty]; intro x hx
      have hneg_x : -x ∈ Set.Ioo α₀ β₀ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      exact (neg_poles_reflection_iff z δ x).mpr (hstar' (hioo_sub_star hneg_x))
    · rw [Set.Ioo_self, Set.union_empty]; intro x hx
      have hneg_x : -x ∈ Set.Ioo α₀ β₀ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h01 := hioo_sub_Ioo hneg_x
      refine ⟨⟨by linarith [h01.1.2], by linarith [h01.1.1]⟩, fun h0 ↦ h01.2 ?_⟩
      rw [Set.mem_singleton_iff.mp h0, neg_zero]; exact Set.mem_singleton 0

private lemma case2_intervals {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2)
    (hcase2 : ∀ m : ℕ, 1 ≤ m → ∑ j ∈ Finset.range (m + 1), alphaWeight z δ m j < 1) :
    HasTwoDisjointIntervals n z δ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hK_pos : 0 < komarovK δ := komarovK_pos hδ₀.le hδ₁
  set c : ℝ := 1 - komarovK δ / (2 * (n : ℝ))
  have hc_half : 0 < komarovK δ / (2 * (n : ℝ)) := by positivity
  have hc_lt_one : c < 1 := by linarith
  have hc_pos : 0 < c := by
    have : komarovK δ / (2 * (n : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]; linarith [komarovK_lt_one hδ₀]
    linarith
  have hmem_props : ∀ x ∈ Set.Ioo (-1 : ℝ) (-c) ∪ Set.Ioo c 1,
      x ∈ Set.Ioo (-1 : ℝ) 1 ∧ 1 - komarovK δ / (2 * (n : ℝ)) < |x| := fun x hx ↦ hx.elim
    (fun h ↦ ⟨⟨h.1, by linarith [h.2]⟩, by rw [abs_of_neg (by linarith [h.2])]; linarith [h.2]⟩)
    (fun h ↦ ⟨⟨by linarith [h.1], h.2⟩, by rw [abs_of_pos (hc_pos.trans h.1)]; exact h.1⟩)
  refine ⟨-1, -c, c, 1, by linarith, hc_lt_one.le,
    Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1],
    by dsimp only [c]; ring_nf; exact le_rfl, ?_, ?_⟩
  · intro x hx; obtain ⟨hx_ioo, hx_end⟩ := hmem_props x hx
    exact ⟨(mem_weakZeroSet_iff z δ x).mpr
      ⟨⟨hx_ioo.1.le, hx_ioo.2.le⟩, (case2_pointwise_bound hn hz hδ₀ hδ₁ hcase2 hx_ioo hx_end).le⟩,
      case2_sub_endpointZone hn hδ₀ hδ₁ hx_ioo hx_end⟩
  · intro x hx; obtain ⟨hx_ioo, hx_end⟩ := hmem_props x hx
    exact ⟨hx_ioo, fun h0 ↦ by rw [Set.mem_singleton_iff.mp h0, abs_zero] at hx_end; linarith⟩

private lemma exists_disjoint_intervals_measure_ge {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ}
    (hz : ∀ k, ‖z k‖ = 1) {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    HasTwoDisjointIntervals n z δ := by
  by_cases hcase1 : ∃ m : ℕ, 1 ≤ m ∧ 1 ≤ ∑ j ∈ Finset.range (m + 1), alphaWeight z δ m j
  · exact case1_intervals hn hz hδ₀ hδ₁ hcase1
  · push Not at hcase1; exact case2_intervals hn hz hδ₀ hδ₁ hcase1

/-- Remark 4: for `1 ≤ n` and `0 < δ < 1 / 2`, the intersection
`weakZeroSet z δ ∩ endpointZone n δ` contains an open interval `(α, β) ⊆ (-1, 1) \ {0}`
of length at least `(1 / 2) * (komarovK δ / n)`. -/
theorem remark4_exists_interval_subset {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    ∃ α β : ℝ, α < β ∧ (1 / 2 : ℝ) * (komarovK δ / (n : ℝ)) ≤ β - α ∧
      Set.Ioo α β ⊆ weakZeroSet z δ ∩ endpointZone n δ ∧
      Set.Ioo α β ⊆ Set.Ioo (-1 : ℝ) 1 \ {0} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : 0 < komarovK δ := komarovK_pos hδ₀.le hδ₁
  have hhalf_pos : 0 < (1 / 2 : ℝ) * (komarovK δ / (n : ℝ)) := by positivity
  obtain ⟨α₁, β₁, α₂, β₂, _, _, _, hlen, hsub, hioo⟩ :=
    exists_disjoint_intervals_measure_ge hn hz hδ₀ hδ₁
  rcases le_or_gt ((1 / 2 : ℝ) * (komarovK δ / (n : ℝ))) (β₁ - α₁) with h1 | h1_lt
  · exact ⟨α₁, β₁, by linarith, h1, Set.subset_union_left.trans hsub,
      Set.subset_union_left.trans hioo⟩
  · exact ⟨α₂, β₂, by linarith, by linarith, Set.subset_union_right.trans hsub,
      Set.subset_union_right.trans hioo⟩

/-- Remark 4 (with pointwise derivative lower bound): there exists an open subinterval
`(α, β) ⊆ (-1, 1) \ {0}` of length at least `(1 / 2) * (komarovK δ / n)` contained in
`endpointZone n δ` on which `δ * n ≤ |Re(x * g_n(x))|`. -/
theorem remark4_strict_on_interval {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    ∃ α β : ℝ, α < β ∧ (1 / 2 : ℝ) * (komarovK δ / (n : ℝ)) ≤ β - α ∧
      (∀ x ∈ Set.Ioo α β, δ * (n : ℝ) ≤ |((x : ℂ) * unitCircleLogDeriv z (x : ℂ)).re|) ∧
      Set.Ioo α β ⊆ endpointZone n δ ∧
      Set.Ioo α β ⊆ Set.Ioo (-1 : ℝ) 1 \ {0} := by
  obtain ⟨α, β, hαβ, hlen, hsub, hioo⟩ := remark4_exists_interval_subset hn hz hδ₀ hδ₁
  exact ⟨α, β, hαβ, hlen, fun x hx ↦ ((mem_weakZeroSet_iff z δ x).mp (hsub hx).1).2,
    fun x hx ↦ (hsub hx).2, hioo⟩

/-- Theorem 2 (`\label{th2}`, endpoint-zone form): for `1 ≤ n`, `‖z k‖ = 1` for all `k`, and
`0 < δ < 1 / 2`, we have `komarovK δ / n ≤ volume.real (weakZeroSet z δ ∩ endpointZone n δ)`. -/
theorem theorem2_measure_inter_ge {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    komarovK δ / (n : ℝ) ≤ volume.real (weakZeroSet z δ ∩ endpointZone n δ) := by
  obtain ⟨α₁, β₁, α₂, β₂, h1, h2, hdisj, hlen, hsub, _⟩ :=
    exists_disjoint_intervals_measure_ge hn hz hδ₀ hδ₁
  have hfin : volume (weakZeroSet z δ ∩ endpointZone n δ) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_Icc_ne_top (-1) 1)
      (measure_mono fun x hx ↦ ((mem_weakZeroSet_iff z δ x).mp hx.1).1)
  have hvol_union : volume.real (Set.Ioo α₁ β₁ ∪ Set.Ioo α₂ β₂) = (β₁ - α₁) + (β₂ - α₂) := by
    rw [measureReal_union hdisj measurableSet_Ioo
        (volume_Ioo_ne_top α₁ β₁) (volume_Ioo_ne_top α₂ β₂),
      Real.volume_real_Ioo_of_le h1, Real.volume_real_Ioo_of_le h2]
  exact hlen.trans (hvol_union ▸ measureReal_mono hsub hfin)

/-- Theorem 2 (`\label{th2}`, superlevel-set form): for `1 ≤ n`, `‖z k‖ = 1` for all `k`, and
`0 < δ < 1 / 2`, we have `komarovK δ / n ≤ volume.real (weakZeroSet z δ)`. -/
theorem theorem2_measure_ge {n : ℕ} (hn : 1 ≤ n) {z : Fin n → ℂ} (hz : ∀ k, ‖z k‖ = 1)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) :
    komarovK δ / (n : ℝ) ≤ volume.real (weakZeroSet z δ) := by
  have hfin : volume (weakZeroSet z δ) ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_Icc_ne_top (-1) 1)
      (measure_mono fun x hx ↦ ((mem_weakZeroSet_iff z δ x).mp hx).1)
  exact (theorem2_measure_inter_ge hn hz hδ₀ hδ₁).trans
    (measureReal_mono Set.inter_subset_left hfin)

end Theorem2AndRemark4

end Papers.arxiv_2209_06689
