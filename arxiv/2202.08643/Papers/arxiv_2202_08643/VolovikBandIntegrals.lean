module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_08643.Defs
public import Papers.arxiv_2202_08643.VolovikSpectralAsymmetry
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2202_08643.CoordCalculus

/-!
# Band-Separated Resolvent Integrals and Operator Berry Curvature

Formalization of the scalar Cauchy-Lebesgue resolvent integral, the gap-separated imaginary-axis
resolvent trace integral, operator-derivative band Berry curvature, and occupied-band Chern sum
from Section VI of S. A. R. Horsley, *Tutorial: Topology, waves,
and the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* Scalar and gap-separated resolvent integrals: `integrable_cubic_resolvent_scalar`,
  `integral_cubic_resolvent_scalar`, `integral_resolvent_product_trace_gap`,
  `sum_antisymm_eq_zero`.
* Band operator Berry curvature and occupied-band Chern sum: `bandOperatorCurvature`,
  `bandOperatorCurvature_def`, `bandOperatorCurvature_im_eq_zero`, `negativeBandChernSum`,
  `negativeBandChernSum_def`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI:
* : `integral_cubic_resolvent_scalar`,
  `integral_resolvent_product_trace_gap`.
* , :
  `bandOperatorCurvature`, `bandOperatorCurvature_im_eq_zero`, `negativeBandChernSum`.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter
open scoped Matrix Topology

private lemma integral_inv_pow_complex_resolvent {a : ℝ} (ha : a ≠ 0) (k : ℕ) (hk : 2 ≤ k) :
    (∫ lam : ℝ, (((a : ℂ) - Complex.I * (lam : ℂ)) ^ k)⁻¹) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
  have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hprim : ∀ lam : ℝ, HasDerivAt
      (fun t : ℝ ↦ (((m + 1 : ℕ) : ℂ) * Complex.I *
        ((a : ℂ) - Complex.I * (t : ℂ)) ^ (m + 1))⁻¹)
      ((((a : ℂ) - Complex.I * (lam : ℂ)) ^ (m + 2))⁻¹) lam := fun lam ↦ by
    have hnz := sub_I_mul_ne_zero ha lam
    have hlin : HasDerivAt (fun t : ℝ ↦ (a : ℂ) - Complex.I * (t : ℂ)) (-Complex.I) lam := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul Complex.I).const_sub (a : ℂ)
    have hpow_d : HasDerivAt (fun t : ℝ ↦ ((a : ℂ) - Complex.I * (t : ℂ)) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * ((a : ℂ) - Complex.I * (lam : ℂ)) ^ m * (-Complex.I)) lam :=
      (hlin.pow (m + 1)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hden := hpow_d.const_mul (((m + 1 : ℕ) : ℂ) * Complex.I)
    have hinv := hden.inv (mul_ne_zero (mul_ne_zero hm_ne Complex.I_ne_zero) (pow_ne_zero _ hnz))
    refine hinv.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    set w : ℂ := (a : ℂ) - Complex.I * (lam : ℂ)
    have hmul : (((m + 1 : ℕ) : ℂ) * Complex.I) * (((m + 1 : ℕ) : ℂ) * w ^ m * (-Complex.I)) =
        ((m + 1 : ℕ) : ℂ) ^ 2 * w ^ m := by
      linear_combination -(((m + 1 : ℕ) : ℂ) ^ 2 * w ^ m) * hI2
    have hsq : (((m + 1 : ℕ) : ℂ) * Complex.I * w ^ (m + 1)) ^ 2 =
        -(((m + 1 : ℕ) : ℂ) ^ 2 * w ^ (m + 2) * w ^ m) := by
      calc (((m + 1 : ℕ) : ℂ) * Complex.I * w ^ (m + 1)) ^ 2
          = Complex.I ^ 2 * (((m + 1 : ℕ) : ℂ) ^ 2 * (w ^ (m + 1)) ^ 2) := by ring
        _ = -(((m + 1 : ℕ) : ℂ) ^ 2 * w ^ (m + 2) * w ^ m) := by
          rw [hI2, neg_one_mul]; congr 1
          calc ((m + 1 : ℕ) : ℂ) ^ 2 * (w ^ (m + 1)) ^ 2
              = ((m + 1 : ℕ) : ℂ) ^ 2 * w ^ (2 * (m + 1)) := by rw [← pow_mul]; ring_nf
            _ = ((m + 1 : ℕ) : ℂ) ^ 2 * (w ^ ((m + 2) + m)) := by
              rw [show 2 * (m + 1) = (m + 2) + m by omega]
            _ = ((m + 1 : ℕ) : ℂ) ^ 2 * w ^ (m + 2) * w ^ m := by rw [pow_add, mul_assoc]
    rw [hmul, hsq]
    field_simp [hm_ne, hnz]
  have hcont : Continuous (fun lam : ℝ ↦ (((a : ℂ) - Complex.I * (lam : ℂ)) ^ (m + 2))⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun lam ↦ pow_ne_zero _ (sub_I_mul_ne_zero ha lam)
  have hint : Integrable (fun lam : ℝ ↦ (((a : ℂ) - Complex.I * (lam : ℂ)) ^ (m + 2))⁻¹) :=
    ((integrable_inv_sq_add_sq ha).const_mul (|a| ^ m)⁻¹).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun lam ↦ by
        have ha_le : |a| ≤ ‖(a : ℂ) - Complex.I * (lam : ℂ)‖ := by
          simpa using Complex.abs_re_le_norm ((a : ℂ) - Complex.I * (lam : ℂ))
        have hsq : ‖(a : ℂ) - Complex.I * (lam : ℂ)‖ ^ 2 = a ^ 2 + lam ^ 2 := by
          rw [Complex.sq_norm, normSq_sub_I_mul]
        rw [norm_inv, norm_pow]
        have hle : (a ^ 2 + lam ^ 2) * |a| ^ m ≤ ‖(a : ℂ) - Complex.I * (lam : ℂ)‖ ^ (m + 2) := by
          rw [add_comm m 2, pow_add, hsq]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ha_le m) (by positivity)
        simpa [mul_inv] using inv_anti₀ (mul_pos (by positivity) (pow_pos (abs_pos.mpr ha) m)) hle)
  have htend : ∀ (F : Filter ℝ), Tendsto (fun t : ℝ ↦ |t|) F atTop →
      Tendsto (fun t : ℝ ↦ (((m + 1 : ℕ) : ℂ) * Complex.I *
        ((a : ℂ) - Complex.I * (t : ℂ)) ^ (m + 1))⁻¹) F (𝓝 0) := fun F hF ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun t : ℝ ↦ (|t| ^ (m + 1))⁻¹) ?_
      (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (Nat.succ_ne_zero m)).comp hF))
    filter_upwards [hF.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_I, mul_one, norm_pow]
    have ht_le : |t| ≤ ‖(a : ℂ) - Complex.I * (t : ℂ)‖ := by
      simpa using Complex.abs_im_le_norm ((a : ℂ) - Complex.I * (t : ℂ))
    have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    exact inv_anti₀ (pow_pos ht _)
      (calc |t| ^ (m + 1) = 1 * |t| ^ (m + 1) := (one_mul _).symm
        _ ≤ ((m + 1 : ℕ) : ℝ) * ‖(a : ℂ) - Complex.I * (t : ℂ)‖ ^ (m + 1) :=
          mul_le_mul h1 (pow_le_pow_left₀ (abs_nonneg _) ht_le _) (by positivity) (by positivity))
  rw [integral_of_hasDerivAt_of_tendsto hprim hint
    (htend atBot (tendsto_atTop_mono (fun x ↦ neg_le_abs x) tendsto_neg_atBot_atTop))
    (htend atTop (tendsto_atTop_mono (fun x ↦ le_abs_self x) tendsto_id)), sub_self]

/-- Integrability of $\lambda \mapsto ((a - i\lambda)^2 (b - i\lambda))^{-1}$ on $\mathbb{R}$
for nonzero real $a, b$. -/
lemma integrable_cubic_resolvent_scalar {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Integrable (fun lam : ℝ ↦
      (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2 * ((b : ℂ) - Complex.I * (lam : ℂ)))⁻¹) := by
  have hcont : Continuous (fun lam : ℝ ↦
      (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2 * ((b : ℂ) - Complex.I * (lam : ℂ)))⁻¹) :=
    Continuous.inv₀ (by fun_prop) fun lam ↦
      mul_ne_zero (pow_ne_zero 2 (sub_I_mul_ne_zero ha lam)) (sub_I_mul_ne_zero hb lam)
  refine ((integrable_inv_sq_add_sq ha).const_mul |b|⁻¹).mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun lam ↦ ?_)
  rw [norm_inv, norm_mul, norm_pow, Complex.sq_norm, normSq_sub_I_mul]
  have hb_le : |b| ≤ ‖(b : ℂ) - Complex.I * (lam : ℂ)‖ := by
    simpa using Complex.abs_re_le_norm ((b : ℂ) - Complex.I * (lam : ℂ))
  have hle : (a ^ 2 + lam ^ 2) * |b| ≤ (a ^ 2 + lam ^ 2) * ‖(b : ℂ) - Complex.I * (lam : ℂ)‖ :=
    mul_le_mul_of_nonneg_left hb_le (by positivity)
  simpa [mul_inv, mul_comm] using inv_anti₀ (mul_pos (by positivity) (abs_pos.mpr hb)) hle

/-- Exact scalar Cauchy-Lebesgue resolvent integral:
$\int_{\mathbb{R}} ((a - i\lambda)^2 (b - i\lambda))^{-1}\,d\lambda$ equals
$\frac{2\pi}{(a - b)^2}$ when $a < 0 < b$, $-\frac{2\pi}{(a - b)^2}$ when $b < 0 < a$, and $0$
when $a$ and $b$ share the same sign. -/
theorem integral_cubic_resolvent_scalar {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∫ lam : ℝ, (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
      ((b : ℂ) - Complex.I * (lam : ℂ)))⁻¹) =
      if a < 0 ∧ 0 < b then ((2 * Real.pi / (a - b) ^ 2 : ℝ) : ℂ)
      else if b < 0 ∧ 0 < a then (-(2 * Real.pi / (a - b) ^ 2 : ℝ) : ℂ)
      else 0 := by
  by_cases hab : a = b
  · subst hab
    have hnot : ¬(a < 0 ∧ 0 < a) := fun h ↦ absurd (h.1.trans h.2) (lt_irrefl a)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    have hrew : (fun lam : ℝ ↦ (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
        ((a : ℂ) - Complex.I * (lam : ℂ)))⁻¹) =
        fun lam : ℝ ↦ (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 3)⁻¹ := by ext lam; ring
    rw [hrew]; exact integral_inv_pow_complex_resolvent ha 3 (by norm_num)
  · have hsub : (b : ℂ) - (a : ℂ) ≠ 0 := fun h ↦
      hab (sub_eq_zero.mp (by simpa using congrArg Complex.re h)).symm
    have hpf : ∀ lam : ℝ,
        (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2 * ((b : ℂ) - Complex.I * (lam : ℂ)))⁻¹ =
          ((b : ℂ) - (a : ℂ))⁻¹ * (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2)⁻¹ -
            (((b : ℂ) - (a : ℂ)) ^ 2)⁻¹ *
              (((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ - ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹) :=
      fun lam ↦ by field_simp [sub_I_mul_ne_zero ha lam, sub_I_mul_ne_zero hb lam, hsub]; ring
    have hint_diff : Integrable (fun lam : ℝ ↦
        ((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ - ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹) := by
      have hsimp : (fun lam : ℝ ↦
          ((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ - ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹) =
          fun lam : ℝ ↦ ((b : ℂ) - (a : ℂ)) *
            (((a : ℂ) - Complex.I * (lam : ℂ)) * ((b : ℂ) - Complex.I * (lam : ℂ)))⁻¹ := by
        ext lam; field_simp [sub_I_mul_ne_zero ha lam, sub_I_mul_ne_zero hb lam]; ring
      rw [hsimp]
      set c := min |a| |b|
      have hc : 0 < c := lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)
      have hcont : Continuous (fun lam : ℝ ↦
          (((a : ℂ) - Complex.I * (lam : ℂ)) * ((b : ℂ) - Complex.I * (lam : ℂ)))⁻¹) :=
        Continuous.inv₀ (by fun_prop) fun lam ↦
          mul_ne_zero (sub_I_mul_ne_zero ha lam) (sub_I_mul_ne_zero hb lam)
      refine ((integrable_inv_sq_add_sq hc.ne').mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun lam ↦ ?_)).const_mul _
      rw [norm_inv, norm_mul]
      have hna : Real.sqrt (c ^ 2 + lam ^ 2) ≤ ‖(a : ℂ) - Complex.I * (lam : ℂ)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, normSq_sub_I_mul]
        have : c ≤ |a| := min_le_left _ _
        exact Real.sqrt_le_sqrt (by nlinarith [sq_abs a])
      have hnb : Real.sqrt (c ^ 2 + lam ^ 2) ≤ ‖(b : ℂ) - Complex.I * (lam : ℂ)‖ := by
        rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, normSq_sub_I_mul]
        have : c ≤ |b| := min_le_right _ _
        exact Real.sqrt_le_sqrt (by nlinarith [sq_abs b])
      exact inv_anti₀ (by positivity)
        (calc c ^ 2 + lam ^ 2 = Real.sqrt (c ^ 2 + lam ^ 2) * Real.sqrt (c ^ 2 + lam ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(a : ℂ) - Complex.I * (lam : ℂ)‖ * ‖(b : ℂ) - Complex.I * (lam : ℂ)‖ := by gcongr)
    have hcont_sq : Continuous (fun lam : ℝ ↦ (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun lam ↦ pow_ne_zero 2 (sub_I_mul_ne_zero ha lam)
    have hint_sq : Integrable (fun lam : ℝ ↦
        ((b : ℂ) - (a : ℂ))⁻¹ * (((a : ℂ) - Complex.I * (lam : ℂ)) ^ 2)⁻¹) :=
      ((integrable_inv_sq_add_sq ha).mono' hcont_sq.aestronglyMeasurable
        (Filter.Eventually.of_forall fun lam ↦ by
          rw [norm_inv, norm_pow, Complex.sq_norm, normSq_sub_I_mul])).const_mul _
    have hdiff_eval :
        (∫ lam : ℝ, ((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ -
          ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹) =
          ((Real.pi * (realSign a - realSign b) : ℝ) : ℂ) := by
      have hre : (∫ lam : ℝ, (((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ -
          ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹).re) = Real.pi * (realSign a - realSign b) := by
        have hpt : ∀ lam : ℝ,
            (((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ - ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹).re =
              a / (a ^ 2 + lam ^ 2) - b / (b ^ 2 + lam ^ 2) := fun lam ↦ by
          rw [Complex.sub_re, Complex.inv_re, Complex.inv_re, normSq_sub_I_mul, normSq_sub_I_mul]
          simp
        simp_rw [hpt]
        rw [integral_sub (integrable_div_sq_add_sq ha) (integrable_div_sq_add_sq hb),
          integral_div_sq_add_sq_eq ha, integral_div_sq_add_sq_eq hb]; ring
      have him : (∫ lam : ℝ, (((a : ℂ) - Complex.I * (lam : ℂ))⁻¹ -
          ((b : ℂ) - Complex.I * (lam : ℂ))⁻¹).im) = 0 :=
        integral_odd_real fun lam ↦ by
          rw [Complex.sub_im, Complex.sub_im, Complex.inv_im, Complex.inv_im, Complex.inv_im,
            Complex.inv_im, normSq_sub_I_mul, normSq_sub_I_mul, normSq_sub_I_mul,
            normSq_sub_I_mul]
          simp [neg_div]; ring
      have hreim := integral_re_add_im hint_diff
      simp only [RCLike.re_to_complex, RCLike.im_to_complex, RCLike.I_to_complex] at hreim
      rw [← hreim, hre, him]; simp
    simp_rw [hpf]
    rw [integral_sub hint_sq (hint_diff.const_mul _), integral_const_mul, integral_const_mul,
      integral_inv_pow_complex_resolvent ha 2 (by norm_num), mul_zero, zero_sub, hdiff_eval]
    have hsq_eq : (((b : ℂ) - (a : ℂ)) ^ 2)⁻¹ = (((a - b) ^ 2 : ℝ) : ℂ)⁻¹ := by
      push_cast; congr 1; ring
    rw [hsq_eq]
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
    · have h1 : ¬(a < 0 ∧ 0 < b) := fun h ↦ absurd h.2 (not_lt.mpr hb_neg.le)
      have h2 : ¬(b < 0 ∧ 0 < a) := fun h ↦ absurd h.2 (not_lt.mpr ha_neg.le)
      simp only [h1, h2, ↓reduceIte, realSign_of_neg ha_neg, realSign_of_neg hb_neg]; simp
    · have h1 : a < 0 ∧ 0 < b := ⟨ha_neg, hb_pos⟩
      simp only [h1.1, h1.2, and_self, ↓reduceIte, realSign_of_neg ha_neg, realSign_of_pos hb_pos,
        Complex.ofReal_div]
      push_cast; ring
    · have h1 : ¬(a < 0 ∧ 0 < b) := fun h ↦ absurd h.1 (not_lt.mpr ha_pos.le)
      have h2 : b < 0 ∧ 0 < a := ⟨hb_neg, ha_pos⟩
      simp only [h1, h2.1, h2.2, and_self, ↓reduceIte, realSign_of_pos ha_pos,
        realSign_of_neg hb_neg, Complex.ofReal_div]
      push_cast; ring
    · have h1 : ¬(a < 0 ∧ 0 < b) := fun h ↦ absurd h.1 (not_lt.mpr ha_pos.le)
      have h2 : ¬(b < 0 ∧ 0 < a) := fun h ↦ absurd h.1 (not_lt.mpr hb_pos.le)
      simp only [h1, h2, ↓reduceIte, realSign_of_pos ha_pos, realSign_of_pos hb_pos]; simp

/-- Gap-separated resolvent trace integral over the imaginary axis. -/
theorem integral_resolvent_product_trace_gap {N : ℕ} {L D₁ D₂ : Matrix (Fin N) (Fin N) ℂ}
    {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, L *ᵥ v n = (eig n : ℂ) • v n)
    (hnz : ∀ n : Fin N, eig n ≠ 0) :
    (∫ lam : ℝ,
      (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 * D₁ *
        (L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * D₂).trace) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ∑ n : Fin N, ∑ m : Fin N,
          if eig n < 0 ∧ 0 < eig m then
            (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
              hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
              (((eig n - eig m) ^ 2 : ℝ) : ℂ)
          else 0 := by
  have htr : ∀ lam : ℝ,
      (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹) ^ 2 * D₁ *
        (L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ * D₂).trace =
        ∑ n : Fin N, ∑ m : Fin N,
          (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
            ((((eig n : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
              ((eig m : ℂ) - Complex.I * (lam : ℂ)))⁻¹) := fun lam ↦ by
    set U := eigenbasisMatrix v
    set Δ := Matrix.diagonal (fun n : Fin N ↦ ((eig n : ℂ) - Complex.I * (lam : ℂ))⁻¹)
    have hR := resolvent_eq_eigenbasis_diagonal hortho heig (fun n ↦ sub_I_mul_ne_zero (hnz n) lam)
    have hUU := eigenbasisMatrix_conjTranspose_mul hortho
    have hR2 : (U * Δ * Uᴴ) ^ 2 = U * (Δ * Δ) * Uᴴ := by
      rw [sq]
      calc U * Δ * Uᴴ * (U * Δ * Uᴴ) = U * Δ * (Uᴴ * U) * Δ * Uᴴ := by simp [Matrix.mul_assoc]
        _ = U * (Δ * Δ) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
    rw [hR, hR2]
    set B₁ := Uᴴ * D₁ * U
    set B₂ := Uᴴ * D₂ * U
    have hcyc : (U * (Δ * Δ) * Uᴴ * D₁ * (U * Δ * Uᴴ) * D₂).trace =
        ((Δ * Δ) * B₁ * Δ * B₂).trace := by
      have h1 : U * (Δ * Δ) * Uᴴ * D₁ * (U * Δ * Uᴴ) * D₂ =
          U * ((Δ * Δ) * B₁ * Δ * (Uᴴ * D₂)) := by simp [B₁, Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      have h2 : (Δ * Δ) * B₁ * Δ * (Uᴴ * D₂) * U = (Δ * Δ) * B₁ * Δ * B₂ := by
        simp [B₂, Matrix.mul_assoc]
      rw [h2]
    have hB : ∀ (M : Matrix (Fin N) (Fin N) ℂ) (n m : Fin N),
        (Uᴴ * M * U) n m = hermitianInner (v n) (M *ᵥ v m) := fun M n m ↦ by
      simp only [U, eigenbasisMatrix_apply, hermitianInner_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp only [star_def]
    rw [hcyc]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Δ, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [mul_ite, ite_mul, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [B₁, B₂]
    rw [hB D₁ n m, hB D₂ m n]
    have hinv : ((((eig n : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
        ((eig m : ℂ) - Complex.I * (lam : ℂ)))⁻¹) =
        ((eig n : ℂ) - Complex.I * (lam : ℂ))⁻¹ ^ 2 *
          ((eig m : ℂ) - Complex.I * (lam : ℂ))⁻¹ := by rw [mul_inv, inv_pow]
    rw [hinv]; ring
  simp_rw [htr]
  rw [MeasureTheory.integral_finsetSum _ fun n _ ↦
    MeasureTheory.integrable_finsetSum _ fun m _ ↦
      (integrable_cubic_resolvent_scalar (hnz n) (hnz m)).const_mul _]
  have hstep :
      (∑ n : Fin N, ∫ lam : ℝ, ∑ m : Fin N,
        (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
          ((((eig n : ℂ) - Complex.I * (lam : ℂ)) ^ 2 *
            ((eig m : ℂ) - Complex.I * (lam : ℂ)))⁻¹)) =
        ∑ n : Fin N, ∑ m : Fin N,
          (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
            (if eig n < 0 ∧ 0 < eig m then ((2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ)
             else if eig m < 0 ∧ 0 < eig n then (-(2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ)
             else 0) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦
      (integrable_cubic_resolvent_scalar (hnz n) (hnz m)).const_mul _]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_cubic_resolvent_scalar (hnz n) (hnz m)]
  rw [hstep]
  have hsplit : ∀ n m : Fin N,
      (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
        (if eig n < 0 ∧ 0 < eig m then ((2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ)
         else if eig m < 0 ∧ 0 < eig n then (-(2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ)
         else 0) =
      (if eig n < 0 ∧ 0 < eig m then
        (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
          ((2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ) else 0) -
      (if eig m < 0 ∧ 0 < eig n then
        (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
          ((2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ) else 0) := fun n m ↦ by
    by_cases h1 : eig n < 0 ∧ 0 < eig m <;> by_cases h2 : eig m < 0 ∧ 0 < eig n
    · exfalso; linarith [h1.1, h1.2, h2.1, h2.2]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hswap :
      (∑ n : Fin N, ∑ m : Fin N, if eig m < 0 ∧ 0 < eig n then
          (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n)) *
            ((2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ) else 0) =
      (∑ n : Fin N, ∑ m : Fin N, if eig n < 0 ∧ 0 < eig m then
          (hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) *
            ((2 * Real.pi / (eig n - eig m) ^ 2 : ℝ) : ℂ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : eig n < 0 ∧ 0 < eig m
    · have hsq : (eig m - eig n) ^ 2 = (eig n - eig m) ^ 2 := by ring
      simp only [h.1, h.2, and_self, ↓reduceIte, hsq]; ring
    · simp only [h, ↓reduceIte]
  rw [hswap, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h : eig n < 0 ∧ 0 < eig m
  · simp only [h.1, h.2, and_self, ↓reduceIte, Complex.ofReal_div, Complex.ofReal_mul]
    rw [show ((eig n - eig m) ^ 2 : ℝ) = (eig n - eig m) ^ 2 from rfl]
    push_cast; ring
  · simp only [h, ↓reduceIte]; ring

/-- Vanishing of a double finite sum of an antisymmetric complex matrix-indexed kernel. -/
lemma sum_antisymm_eq_zero {N : ℕ} {F : Fin N → Fin N → ℂ}
    (hanti : ∀ n m : Fin N, F m n = -F n m) : (∑ n : Fin N, ∑ m : Fin N, F n m) = 0 := by
  have hself : (∑ n : Fin N, ∑ m : Fin N, F n m) = -(∑ n : Fin N, ∑ m : Fin N, F n m) := by
    calc (∑ n : Fin N, ∑ m : Fin N, F n m)
        = ∑ m : Fin N, ∑ n : Fin N, F n m := Finset.sum_comm
      _ = ∑ m : Fin N, ∑ n : Fin N, (-F m n) :=
          Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ (hanti n m).symm ▸ by ring
      _ = -(∑ n : Fin N, ∑ m : Fin N, F n m) := by simp [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * (∑ n : Fin N, ∑ m : Fin N, F n m) = 0 := by
    calc (2 : ℂ) * _ = _ + _ := two_mul _
      _ = _ + -_ := by rw [← hself]
      _ = 0 := add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Operator-derivative Berry curvature of band $n$. -/
noncomputable def bandOperatorCurvature {N : ℕ} (eig : Fin N → ℝ) (v : Fin N → Fin N → ℂ)
    (D₁ D₂ : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) : ℂ :=
  -Complex.I * ∑ m : Fin N,
    if m ≠ n then
      (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
        hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
        (((eig n - eig m) ^ 2 : ℝ) : ℂ)
    else 0

lemma bandOperatorCurvature_def {N : ℕ} (eig : Fin N → ℝ) (v : Fin N → Fin N → ℂ)
    (D₁ D₂ : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    bandOperatorCurvature eig v D₁ D₂ n =
      -Complex.I * ∑ m : Fin N,
        if m ≠ n then
          (hermitianInner (v n) (D₁ *ᵥ v m) * hermitianInner (v m) (D₂ *ᵥ v n) -
            hermitianInner (v n) (D₂ *ᵥ v m) * hermitianInner (v m) (D₁ *ᵥ v n)) /
            (((eig n - eig m) ^ 2 : ℝ) : ℂ)
        else 0 := by rfl

/-- Reality of `bandOperatorCurvature` when both operator derivatives `D₁, D₂` are Hermitian. -/
theorem bandOperatorCurvature_im_eq_zero {N : ℕ} {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    {D₁ D₂ : Matrix (Fin N) (Fin N) ℂ}
    (hD₁ : D₁.IsHermitian) (hD₂ : D₂.IsHermitian) (n : Fin N) :
    (bandOperatorCurvature eig v D₁ D₂ n).im = 0 := by
  rw [← Complex.conj_eq_iff_im, bandOperatorCurvature_def]
  simp only [map_mul, map_neg, Complex.conj_I, neg_neg, map_sum]
  rw [show Complex.I * ∑ m : Fin N, starRingEnd ℂ (if m ≠ n then _ else 0) =
      -Complex.I * ∑ m : Fin N, -(starRingEnd ℂ (if m ≠ n then _ else 0)) by
    rw [Finset.sum_neg_distrib]; ring]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  split_ifs
  · simp only [map_div₀, map_sub, map_mul, Complex.conj_ofReal]
    rw [hermitianInner_conj_symm (v n) (D₁ *ᵥ v m), hermitianInner_conj_symm (v m) (D₂ *ᵥ v n),
      hermitianInner_conj_symm (v n) (D₂ *ᵥ v m), hermitianInner_conj_symm (v m) (D₁ *ᵥ v n),
      ← hermitianInner_hermitian_mulVec hD₁ (v m) (v n),
      ← hermitianInner_hermitian_mulVec hD₂ (v n) (v m),
      ← hermitianInner_hermitian_mulVec hD₂ (v m) (v n),
      ← hermitianInner_hermitian_mulVec hD₁ (v n) (v m), ← neg_div]
    congr 1; ring
  · simp

/-- Sum of occupied-band ($\lambda_n < 0$) first Chern numbers $\bar{\nu} = \sum_{\lambda_n < 0}
\mathrm{Ch}_{1,n}$. -/
noncomputable def negativeBandChernSum {N : ℕ} (eig : Fin N → ℝ) (ch : Fin N → ℂ) : ℂ :=
  ∑ n : Fin N, if eig n < 0 then ch n else 0

lemma negativeBandChernSum_def {N : ℕ} (eig : Fin N → ℝ) (ch : Fin N → ℂ) :
    negativeBandChernSum eig ch = ∑ n : Fin N, if eig n < 0 then ch n else 0 := by rfl

end Papers.arxiv_2202_08643
