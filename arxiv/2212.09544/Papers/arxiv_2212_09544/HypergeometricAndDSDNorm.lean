module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aldo Gardini, Fedele Greco, Carlo
   Trivisano, "Design and Structure Dependent Priors for Scale Parameters in Latent Gaussian
   Models", arXiv:2212.09544 (v1), https://arxiv.org/abs/2212.09544, DOI:
   https://doi.org/10.1214/24-BA1454. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2212_09544.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.BetaEuler
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Summation
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Pfaff Continuation `₂F₁` and DSD Prior Normalization

Formalizes the analytic properties of the Pfaff-continued Gauss hypergeometric function
`gaussHypergeomNeg` on `(-∞, 1)` and the positivity, real Mellin moments, and probability
normalization of the Design and Structure Dependent (DSD) prior density `dsdPDFReal`
(`3_Balanced_priors.tex` Section 3.2, `\eqref{eq:dens_balpri}`).

## Main results

* `gaussHypergeomNeg_eq_ordinaryHypergeometric`, `gaussHypergeomNeg_eq_euler_integral`,
  `gaussHypergeomNeg_pos_of_lt`, `gaussHypergeomNeg_self_right`, `gaussHypergeomNeg_self_left`:
  agreement with `ordinaryHypergeometric`, Euler–Beta integral representation, strict positivity
  for `0 < b < c` and `x ≤ 0`, and confluent reductions.
* `dsdNormConst_pos`, `dsdPDFReal_pos`, `dsdPDFReal_nonneg`, `measurable_dsdPDFReal`,
  `measurable_dsdPDF`: positivity and measurability of the DSD density when `p ≤ α̃`.
* `integrableOn_rpow_mul_dsdPDFReal`, `integral_rpow_mul_dsdPDFReal`,
  `integral_dsdPDFReal_eq_one`, `isProbabilityMeasure_dsdMeasure`: real Mellin moments across
  `max (1 - p) (1 - α) < σ < 1 + q` and exact probability normalization.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2212_09544

/-! ### 1. Pfaff continuation `gaussHypergeomNeg` and Euler integral representation -/

private lemma ordinaryHypergeometric_zero_left (b c x : ℝ) :
    ordinaryHypergeometric 0 b c x = 1 := by
  rw [ordinaryHypergeometric_eq_tsum]; dsimp only
  rw [tsum_eq_single 0 fun n hn ↦ by simp [ascPochhammer_ne_zero_eval_zero ℝ hn]]; simp

private lemma ordinaryHypergeometric_zero_right (a c x : ℝ) :
    ordinaryHypergeometric a 0 c x = 1 := by
  rw [ordinaryHypergeometric_symm, ordinaryHypergeometric_zero_left]

/-- On `(-1, 1 / 2)`, `gaussHypergeomNeg` agrees with Mathlib's `ordinaryHypergeometric` when
`c` is non-resonant (`∀ n : ℕ, c + n ≠ 0`). -/
theorem gaussHypergeomNeg_eq_ordinaryHypergeometric (a b : ℝ) {c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hx₁ : -1 < x) (hx₂ : x < 1 / 2) :
    gaussHypergeomNeg a b c x = ordinaryHypergeometric a b c x := by
  rw [gaussHypergeomNeg_of_lt_one _ _ _ (by linarith),
    (Real.ordinaryHypergeometric_pfaff_transform a b hc hx₁ hx₂).symm]

/-- **Euler's integral representation for `gaussHypergeomNeg`**: for `a : ℝ`, `0 < b`, `b < c`,
and every `x < 1 / 2` (in particular all `x ≤ 0`, including `x ≤ -1` where the `₂F₁` series
diverges), `gaussHypergeomNeg a b c x` equals the Euler–Beta integral. -/
theorem gaussHypergeomNeg_eq_euler_integral (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x < 1 / 2) :
    gaussHypergeomNeg a b c x =
      Real.Gamma c / (Real.Gamma b * Real.Gamma (c - b)) *
        ∫ t in (0 : ℝ)..1, t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * x) ^ (-a) := by
  have hx1 : x < 1 := by linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hcb : 0 < c - b := sub_pos.mpr hbc
  let w : ℝ := x / (x - 1)
  have hw_abs : |w| < 1 := by
    rw [abs_lt]; have hx1_neg : x - 1 < 0 := sub_neg.mpr hx1
    exact ⟨by rw [lt_div_iff_of_neg hx1_neg]; linarith,
      by rw [div_lt_iff_of_neg hx1_neg]; linarith⟩
  rw [gaussHypergeomNeg_of_lt_one _ _ _ hx1, ordinaryHypergeometric_symm a (c - b) c w,
    Real.ordinaryHypergeometric_eq_euler_integral a hcb (sub_lt_self c hb) hw_abs]
  have hrefl :
      ∫ s in (0 : ℝ)..1,
          s ^ (c - b - 1) * (1 - s) ^ (c - (c - b) - 1) * (1 - w * s) ^ (-a) =
        ∫ t in (0 : ℝ)..1,
          t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - w * (1 - t)) ^ (-a) := by
    have hcomp := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
      (fun s ↦ s ^ (c - b - 1) * (1 - s) ^ (c - (c - b) - 1) * (1 - w * s) ^ (-a)) 1
    simp only [sub_zero, sub_self] at hcomp; rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [show c - (c - b) - 1 = b - 1 by ring, show 1 - (1 - t) = t by ring]; ring
  rw [hrefl, show c - (c - b) = b by ring, mul_comm (Real.Gamma (c - b)) (Real.Gamma b),
    ← mul_assoc, mul_comm ((1 - x) ^ (-a)), mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have h1wt : 0 < 1 - w * (1 - t) := by
    have hlin : 0 < 1 - t * x := by
      rcases le_or_gt x 0 with hx0 | hx0 <;> nlinarith [ht.1, ht.2]
    have hid : 1 - w * (1 - t) = (1 - t * x) / (1 - x) := by
      dsimp only [w]; field_simp [h1x.ne', show x - 1 ≠ 0 by linarith]; ring
    rw [hid]; exact div_pos hlin h1x
  have hid2 : (1 - x) * (1 - w * (1 - t)) = 1 - t * x := by
    dsimp only [w]; field_simp [show x - 1 ≠ 0 by linarith]; ring
  rw [mul_left_comm, ← Real.mul_rpow h1x.le h1wt.le, hid2]

/-- For `0 < b < c` and `x ≤ 0`, `gaussHypergeomNeg a b c x` is strictly positive. -/
theorem gaussHypergeomNeg_pos_of_lt (a : ℝ) {b c x : ℝ}
    (hb : 0 < b) (hbc : b < c) (hx : x ≤ 0) :
    0 < gaussHypergeomNeg a b c x := by
  rw [gaussHypergeomNeg_eq_euler_integral a hb hbc (by linarith)]
  have hcb : 0 < c - b := sub_pos.mpr hbc
  refine mul_pos (div_pos (Real.Gamma_pos_of_pos (hb.trans hbc))
    (mul_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos hcb))) ?_
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 - t * x) ^ (-a)) (uIcc 0 1) := by
    intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
    have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2]
    exact ((continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).rpow_const
      (Or.inl hpos.ne')).continuousWithinAt
  have hint := (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow hb hcb ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩).mul_continuousOn hcont
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    setIntegral_pos_iff_support_of_nonneg_ae _
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)]
  · have hsup : Ioo (0 : ℝ) 1 ⊆ Function.support
        (fun t : ℝ ↦ t ^ (b - 1) * (1 - t) ^ (c - b - 1) * (1 - t * x) ^ (-a)) := by
      intro t ht; have hpos : 0 < 1 - t * x := by nlinarith [ht.1, ht.2]
      exact (mul_pos (mul_pos (Real.rpow_pos_of_pos ht.1 _)
        (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)) (Real.rpow_pos_of_pos hpos _)).ne'
    rw [inter_eq_right.mpr hsup, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    exact zero_lt_one
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpos : 0 ≤ 1 - t * x := by nlinarith [ht.1, ht.2]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)) (Real.rpow_nonneg hpos _)

/-- Reduction of `gaussHypergeomNeg` when the second and third parameters coincide. -/
theorem gaussHypergeomNeg_self_right (a b : ℝ) {x : ℝ} (hx : x < 1) :
    gaussHypergeomNeg a b b x = (1 - x) ^ (-a) := by
  rw [gaussHypergeomNeg_of_lt_one _ _ _ hx, sub_self, ordinaryHypergeometric_zero_right, mul_one]

/-- Reduction of `gaussHypergeomNeg` when the first and third parameters coincide and `a` is
non-resonant on `x < 1 / 2`. -/
theorem gaussHypergeomNeg_self_left {a : ℝ} (b : ℝ) (ha : ∀ n : ℕ, a + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    gaussHypergeomNeg a b a x = (1 - x) ^ (-b) := by
  have hx1 : x < 1 := by linarith
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hx1_neg : x - 1 < 0 := sub_neg.mpr hx1
  have hw_abs : |x / (x - 1)| < 1 := by
    rw [abs_lt]
    exact ⟨by rw [lt_div_iff_of_neg hx1_neg]; linarith,
      by rw [div_lt_iff_of_neg hx1_neg]; linarith⟩
  rw [gaussHypergeomNeg_of_lt_one _ _ _ hx1,
    Real.ordinaryHypergeometric_euler_transform a (a - b) ha hw_abs,
    sub_self, ordinaryHypergeometric_zero_left, mul_one]
  have h1w : 1 - x / (x - 1) = (1 - x)⁻¹ := by field_simp [h1x.ne', hx1_neg.ne]; ring
  rw [h1w, Real.inv_rpow h1x.le, ← Real.rpow_neg h1x.le, ← Real.rpow_add h1x]; congr 1; ring

/-! ### 2. Positivity, moments, and normalization of `dsdPDFReal` -/

/-- Positivity of the DSD normalizing constant `𝒦_DSD` for positive parameters. -/
theorem dsdNormConst_pos {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    0 < dsdNormConst α β αTilde βTilde b p q := by
  rw [dsdNormConst_def]
  have hB := ProbabilityTheory.beta_pos hp hq
  have h1 := Real.Gamma_pos_of_pos hαT
  have h2 := Real.Gamma_pos_of_pos (add_pos hq hαT)
  have h3 := Real.Gamma_pos_of_pos (add_pos hq hα)
  have h4 := Real.Gamma_pos_of_pos hα
  positivity

/-- Positivity of the DSD prior density on `(0, ∞)` when `p ≤ αTilde`. -/
theorem dsdPDFReal_pos {α β αTilde βTilde b p q s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde) (hs : 0 < s) :
    0 < dsdPDFReal α β αTilde βTilde b p q s := by
  rw [dsdPDFReal_of_pos hα hβ hαT hβT hb hp hq hs]
  refine mul_pos (mul_pos (dsdNormConst_pos hα hβ hαT hβT hb hp hq)
    (Real.rpow_pos_of_pos hs _)) ?_
  rcases hpαT.lt_or_eq with hlt | rfl
  · exact gaussHypergeomNeg_pos_of_lt (q + α) (add_pos hq hp) (by linarith)
      (neg_nonpos.mpr (by positivity))
  · have hpos : 0 < 1 - -(b * βTilde / (s * β)) := by
      linarith [show 0 < b * βTilde / (s * β) by positivity]
    rw [gaussHypergeomNeg_self_right _ _ (by linarith)]
    exact Real.rpow_pos_of_pos hpos _

/-- Nonnegativity of `dsdPDFReal` everywhere when `p ≤ αTilde`. -/
theorem dsdPDFReal_nonneg {α β αTilde βTilde b p q : ℝ} (hpαT : p ≤ αTilde) (s : ℝ) :
    0 ≤ dsdPDFReal α β αTilde βTilde b p q s := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < αTilde ∧ 0 < βTilde ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧ 0 < s
  · exact (dsdPDFReal_pos h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1
      h.2.2.2.2.2.2.1 hpαT h.2.2.2.2.2.2.2).le
  · rw [dsdPDFReal_def, ite_eq_right h]

/-- Continuity of `dsdPDFReal` on `(0, ∞)` for positive parameters. -/
lemma continuousOn_dsdPDFReal_Ioi {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    ContinuousOn (dsdPDFReal α β αTilde βTilde b p q) (Ioi 0) := by
  let A : ℝ := b * βTilde / β
  have hA : 0 < A := by positivity
  let f : ℝ → ℝ := fun s ↦
    dsdNormConst α β αTilde βTilde b p q * s ^ (-q - 1) *
      ((1 + A / s) ^ (-(q + α)) *
        ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) (A / (s + A)))
  have hcont : ContinuousOn f (Ioi 0) := by
    refine (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hs ↦
      Or.inl (ne_of_gt hs))).mul (ContinuousOn.mul ?_ ?_)
    · refine ((continuousOn_const.add (continuousOn_const.div continuousOn_id
        fun _ hs ↦ ne_of_gt hs)).rpow_const fun s hs ↦ Or.inl ?_)
      simp only [Pi.add_apply, Pi.div_apply, id_eq]; have := div_pos hA hs; linarith
    · refine (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ
        (q + α) (αTilde - p) (q + αTilde)).continuousOn.comp
        (continuousOn_const.div (continuousOn_id.add continuousOn_const) fun s hs ↦ ?_)
        fun s hs ↦ ?_
      · have hs0 : 0 < s := hs; linarith
      · have hs0 : 0 < s := hs
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hA.le (by linarith))]
        exact (div_lt_one (by linarith)).mpr (by linarith)
  refine hcont.congr fun s hs ↦ ?_
  have hs0 : 0 < s := hs
  rw [dsdPDFReal_of_pos hα hβ hαT hβT hb hp hq hs0,
    gaussHypergeomNeg_of_lt_one _ _ _ (by linarith [show 0 < b * βTilde / (s * β) by positivity])]
  have hid1 : 1 - -(b * βTilde / (s * β)) = 1 + A / s := by dsimp only [A]; ring
  have hid2 : -(b * βTilde / (s * β)) / (-(b * βTilde / (s * β)) - 1) = A / (s + A) := by
    dsimp only [A]
    have hd1 : -(b * βTilde / (s * β)) - 1 ≠ 0 := by
      linarith [show 0 < b * βTilde / (s * β) by positivity]
    have hd2 : -(b * βTilde) - s * β ≠ 0 := by
      linarith [show 0 < s * β by positivity, show 0 < b * βTilde by positivity]
    field_simp [hs0.ne', hβ.ne', hd1, hd2, show s + b * βTilde / β ≠ 0 by positivity]
    ring
  rw [hid1, hid2, show q + αTilde - (q + p) = αTilde - p by ring]

/-- Measurability of `dsdPDFReal α β αTilde βTilde b p q`. -/
lemma measurable_dsdPDFReal (α β αTilde βTilde b p q : ℝ) :
    Measurable (dsdPDFReal α β αTilde βTilde b p q) := by
  by_cases h : 0 < α ∧ 0 < β ∧ 0 < αTilde ∧ 0 < βTilde ∧ 0 < b ∧ 0 < p ∧ 0 < q
  · have hpw : dsdPDFReal α β αTilde βTilde b p q =
        (Ioi (0 : ℝ)).piecewise (dsdPDFReal α β αTilde βTilde b p q) 0 := by
      ext s; by_cases hs : 0 < s
      · simp [Set.piecewise, hs]
      · simp [Set.piecewise, hs, dsdPDFReal_of_nonpos (not_lt.mp hs)]
    rw [hpw]
    exact (continuousOn_dsdPDFReal_Ioi h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2.1 h.2.2.2.2.2.2).measurable_piecewise continuousOn_const measurableSet_Ioi
  · have hz : dsdPDFReal α β αTilde βTilde b p q = 0 := by
      ext s; rw [dsdPDFReal_def, ite_eq_right fun hs ↦ h ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2.1⟩, Pi.zero_apply]
    rw [hz]; exact measurable_const

/-- Measurability of `dsdPDF α β αTilde βTilde b p q`. -/
lemma measurable_dsdPDF (α β αTilde βTilde b p q : ℝ) :
    Measurable (dsdPDF α β αTilde βTilde b p q) := by
  have heq : dsdPDF α β αTilde βTilde b p q =
      fun s ↦ ENNReal.ofReal (dsdPDFReal α β αTilde βTilde b p q s) :=
    funext (dsdPDF_def α β αTilde βTilde b p q)
  rw [heq]; exact (measurable_dsdPDFReal α β αTilde βTilde b p q).ennreal_ofReal

private lemma image_scale_one_sub_div_Ioo {A : ℝ} (hA : 0 < A) :
    (fun w : ℝ ↦ A * (1 - w) / w) '' Ioo 0 1 = Ioi 0 := by
  ext s; constructor
  · rintro ⟨w, ⟨hw0, hw1⟩, rfl⟩; exact div_pos (mul_pos hA (sub_pos.mpr hw1)) hw0
  · intro hs
    refine ⟨A / (s + A), ⟨div_pos hA (by linarith [mem_Ioi.mp hs]),
      (div_lt_one (by linarith [mem_Ioi.mp hs])).mpr (by linarith [mem_Ioi.mp hs])⟩, ?_⟩
    have hs0 : 0 < s := hs; field_simp [hA.ne', show s + A ≠ 0 by linarith]; ring

private lemma strictAntiOn_scale_one_sub_div {A : ℝ} (hA : 0 < A) :
    StrictAntiOn (fun w : ℝ ↦ A * (1 - w) / w) (Ioo 0 1) := by
  intro w₁ hw₁ w₂ hw₂ hlt; rw [div_lt_div_iff₀ hw₂.1 hw₁.1]
  nlinarith [hA, hw₁.1, hw₁.2, hw₂.1, hw₂.2]

private lemma hasDerivAt_scale_one_sub_div (A : ℝ) {w : ℝ} (hw : w ≠ 0) :
    HasDerivAt (fun w : ℝ ↦ A * (1 - w) / w) (-A / w ^ 2) w := by
  have hd : HasDerivAt (fun w : ℝ ↦ A * (1 - w)) (-A) w := by
    simpa using ((hasDerivAt_id w).const_sub (1 : ℝ)).const_mul A
  simpa [div_eq_mul_inv] using (hd.fun_div (hasDerivAt_id w) hw).congr_deriv (by
    simp only [id_eq]; field_simp [hw]; ring)

private lemma abs_deriv_smul_rpow_mul_dsdPDFReal
    {α β αTilde βTilde b p q σ w : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hw : w ∈ Ioo 0 1) :
    |-(b * βTilde / β) / w ^ 2| •
        (((b * βTilde / β) * (1 - w) / w) ^ (σ - 1) *
          dsdPDFReal α β αTilde βTilde b p q ((b * βTilde / β) * (1 - w) / w)) =
      dsdNormConst α β αTilde βTilde b p q * (b * βTilde / β) ^ (σ - 1 - q) *
        (w ^ ((q + 1 - σ) - 1) * (1 - w) ^ ((α + σ - 1) - 1) *
          ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) w) := by
  set A : ℝ := b * βTilde / β
  have hA : 0 < A := by positivity
  have hw0 : 0 < w := hw.1
  have h1w : 0 < 1 - w := sub_pos.mpr hw.2
  set s : ℝ := A * (1 - w) / w
  have hs : 0 < s := div_pos (mul_pos hA h1w) hw0
  rw [dsdPDFReal_of_pos hα hβ hαT hβT hb hp hq hs,
    gaussHypergeomNeg_of_lt_one _ _ _ (by linarith [show 0 < b * βTilde / (s * β) by positivity])]
  have hid_arg : -(b * βTilde / (s * β)) = -(w / (1 - w)) := by
    dsimp only [s, A]; field_simp [hβ.ne', h1w.ne', hw0.ne', hA.ne']
  have hid1 : 1 - -(w / (1 - w)) = (1 - w)⁻¹ := by field_simp [h1w.ne']; ring
  have hid2 : -(w / (1 - w)) / (-(w / (1 - w)) - 1) = w := by
    have hne : -(w / (1 - w)) - 1 ≠ 0 := by linarith [div_pos hw0 h1w]
    field_simp [h1w.ne', hne]; ring
  rw [hid_arg, hid1, hid2, show q + αTilde - (q + p) = αTilde - p by ring]
  have habs : |-A / w ^ 2| = A * w ^ (-2 : ℝ) := by
    rw [neg_div, abs_neg, abs_of_pos (div_pos hA (sq_pos_of_pos hw0)), div_eq_mul_inv]
    congr 1; rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hw0.le, Real.rpow_natCast]
  have h1w_pow : ((1 - w)⁻¹) ^ (-(q + α)) = (1 - w) ^ (q + α) := by
    rw [Real.inv_rpow h1w.le, ← Real.rpow_neg h1w.le, neg_neg]
  have hs_pow : s ^ (σ - 1) * s ^ (-q - 1) = s ^ (σ - q - 2) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  have hs_split : s ^ (σ - q - 2) =
      A ^ (σ - q - 2) * (1 - w) ^ (σ - q - 2) * w ^ (q + 2 - σ) := by
    dsimp only [s]
    rw [Real.div_rpow (mul_pos hA h1w).le hw0.le, Real.mul_rpow hA.le h1w.le,
      div_eq_mul_inv, ← Real.rpow_neg hw0.le]
    congr 2; ring
  have hA_pow : A * A ^ (σ - q - 2) = A ^ (σ - 1 - q) := by
    nth_rw 1 [← Real.rpow_one A]; rw [← Real.rpow_add hA]; congr 1; ring
  have hw_pow : w ^ (-2 : ℝ) * w ^ (q + 2 - σ) = w ^ ((q + 1 - σ) - 1) := by
    rw [← Real.rpow_add hw0]; congr 1; ring
  have h1w_pow2 : (1 - w) ^ (σ - q - 2) * (1 - w) ^ (q + α) =
      (1 - w) ^ ((α + σ - 1) - 1) := by
    rw [← Real.rpow_add h1w]; congr 1; ring
  rw [smul_eq_mul, habs, h1w_pow]
  calc (A * w ^ (-2 : ℝ)) * (s ^ (σ - 1) * (dsdNormConst α β αTilde βTilde b p q *
        s ^ (-q - 1) * ((1 - w) ^ (q + α) *
          ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) w)))
      = dsdNormConst α β αTilde βTilde b p q * (A * (s ^ (σ - 1) * s ^ (-q - 1))) *
          (w ^ (-2 : ℝ) * (1 - w) ^ (q + α) *
            ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) w) := by ring
    _ = dsdNormConst α β αTilde βTilde b p q * (A * A ^ (σ - q - 2)) *
          ((w ^ (-2 : ℝ) * w ^ (q + 2 - σ)) * ((1 - w) ^ (σ - q - 2) * (1 - w) ^ (q + α)) *
            ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) w) := by
        rw [hs_pow, hs_split]; ring
    _ = _ := by rw [hA_pow, hw_pow, h1w_pow2]

/-- Integrability of `s ↦ s ^ (σ - 1) * dsdPDFReal ... s` on `(0, ∞)` across the open strip
`max (1 - p) (1 - α) < σ < 1 + q`. -/
theorem integrableOn_rpow_mul_dsdPDFReal
    {α β αTilde βTilde b p q σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    IntegrableOn (fun s : ℝ ↦ s ^ (σ - 1) * dsdPDFReal α β αTilde βTilde b p q s) (Ioi 0) := by
  set A : ℝ := b * βTilde / β
  have hA : 0 < A := by positivity
  rw [← image_scale_one_sub_div_Ioo hA,
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hasDerivAt_scale_one_sub_div A hw.1.ne').hasDerivWithinAt)
      (strictAntiOn_scale_one_sub_div hA).injOn]
  have hd : 0 < q + 1 - σ := by linarith
  have he : 0 < α + σ - 1 := by linarith [le_max_right (1 - p) (1 - α)]
  have hc : ∀ n : ℕ, (q + αTilde) + n ≠ 0 := fun n ↦ by positivity
  have hceab : 0 < (q + αTilde) + (α + σ - 1) - (q + α) - (αTilde - p) := by
    have : 1 - p < σ := (le_max_left (1 - p) (1 - α)).trans_lt hσ_bot; linarith
  have hIoo : IntegrableOn
      (fun w : ℝ ↦ dsdNormConst α β αTilde βTilde b p q * A ^ (σ - 1 - q) *
        (w ^ ((q + 1 - σ) - 1) * (1 - w) ^ ((α + σ - 1) - 1) *
          ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) w)) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Real.intervalIntegrable_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric
        hd he hc hceab)).const_mul _
  exact hIoo.congr_fun (fun w hw ↦
    (abs_deriv_smul_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hw (σ := σ)).symm)
    measurableSet_Ioo

/-- Exact real Mellin moments of `dsdPDFReal` across the strip
`max (1 - p) (1 - α) < σ < 1 + q` (proved directly from the Euler–Beta `₂F₁` transform and
Gauss's summation theorem `₂F₁(a, b; c; 1)` without external axioms). -/
theorem integral_rpow_mul_dsdPDFReal
    {α β αTilde βTilde b p q σ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (hσ_bot : max (1 - p) (1 - α) < σ) (hσ_top : σ < 1 + q) :
    ∫ s in Ioi (0 : ℝ), s ^ (σ - 1) * dsdPDFReal α β αTilde βTilde b p q s =
      (b * βTilde / β) ^ (σ - 1) *
        (Real.Gamma αTilde / (Real.Gamma α * Real.Gamma p * Real.Gamma q)) *
        Real.Gamma (α + σ - 1) * Real.Gamma (p + σ - 1) * Real.Gamma (q - σ + 1) /
        Real.Gamma (αTilde + σ - 1) := by
  set A : ℝ := b * βTilde / β
  have hA : 0 < A := by positivity
  have hd : 0 < q + 1 - σ := by linarith
  have he : 0 < α + σ - 1 := by linarith [le_max_right (1 - p) (1 - α)]
  have hpσ : 0 < p + σ - 1 := by linarith [le_max_left (1 - p) (1 - α)]
  have hc : ∀ n : ℕ, (q + αTilde) + n ≠ 0 := fun n ↦ by positivity
  have hceab : 0 < (q + αTilde) + (α + σ - 1) - (q + α) - (αTilde - p) := by linarith
  rw [← image_scale_one_sub_div_Ioo hA,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun w hw ↦ (hasDerivAt_scale_one_sub_div A hw.1.ne').hasDerivWithinAt)
      (strictAntiOn_scale_one_sub_div hA).injOn]
  have hcongr :
      ∫ w in Ioo (0 : ℝ) 1,
          |-A / w ^ 2| • ((A * (1 - w) / w) ^ (σ - 1) *
            dsdPDFReal α β αTilde βTilde b p q (A * (1 - w) / w)) =
        dsdNormConst α β αTilde βTilde b p q * A ^ (σ - 1 - q) *
          ∫ w in (0 : ℝ)..1,
            w ^ ((q + 1 - σ) - 1) * (1 - w) ^ ((α + σ - 1) - 1) *
              ordinaryHypergeometric (q + α) (αTilde - p) (q + αTilde) w := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun w hw ↦
      abs_deriv_smul_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq hw
  rw [hcongr,
    Real.integral_rpow_mul_one_sub_rpow_mul_ordinaryHypergeometric hd he hc hceab,
    Hypergeometric.generalized_three_two_perm_lower,
    show (q + 1 - σ) + (α + σ - 1) = q + α by ring,
    Hypergeometric.generalized_three_two_cancel_left_eq_ordinaryHypergeometric_of_pos
      _ _ _ _ (add_pos hq hα),
    ordinaryHypergeometric_eq_tsum]
  dsimp only
  have htsum : (∑' n : ℕ,
      (ordinaryHypergeometricCoefficient (αTilde - p) (q + 1 - σ) (q + αTilde) n) •
        (1 : ℝ) ^ n) =
      Real.Gamma (q + αTilde) * Real.Gamma (p + σ - 1) /
        (Real.Gamma (q + p) * Real.Gamma (αTilde + σ - 1)) := by
    simp_rw [one_pow, smul_eq_mul, mul_one]
    rw [Real.tsum_ordinaryHypergeometricCoefficient hc (by linarith),
      show (q + αTilde) - (αTilde - p) - (q + 1 - σ) = p + σ - 1 by ring,
      show (q + αTilde) - (αTilde - p) = q + p by ring,
      show (q + αTilde) - (q + 1 - σ) = αTilde + σ - 1 by ring]
  rw [htsum, dsdNormConst_def]
  dsimp only [ProbabilityTheory.beta]
  have hAq : A ^ q * A ^ (σ - 1 - q) = A ^ (σ - 1) := by
    rw [← Real.rpow_add hA]; congr 1; ring
  rw [show b * βTilde / β = A from rfl, show q + p = p + q by ring,
    show q + 1 - σ = q - σ + 1 by ring, show q - σ + 1 + (α + σ - 1) = q + α by ring]
  calc (A ^ q / (Real.Gamma p * Real.Gamma q / Real.Gamma (p + q)) *
        (Real.Gamma αTilde / Real.Gamma (q + αTilde)) * (Real.Gamma (q + α) / Real.Gamma α)) *
        A ^ (σ - 1 - q) *
        ((Real.Gamma (q - σ + 1) * Real.Gamma (α + σ - 1) / Real.Gamma (q + α)) *
        (Real.Gamma (q + αTilde) * Real.Gamma (p + σ - 1) /
          (Real.Gamma (p + q) * Real.Gamma (αTilde + σ - 1))))
      = ((A ^ q * A ^ (σ - 1 - q)) *
          ((Real.Gamma (p + q) / (Real.Gamma p * Real.Gamma q)) *
            (Real.Gamma αTilde / Real.Gamma (q + αTilde)) * (Real.Gamma (q + α) / Real.Gamma α) *
            (Real.Gamma (q - σ + 1) * Real.Gamma (α + σ - 1) / Real.Gamma (q + α)) *
            (Real.Gamma (q + αTilde) * Real.Gamma (p + σ - 1) / Real.Gamma (p + q)))) /
          Real.Gamma (αTilde + σ - 1) := by ring_nf; simp only [inv_inv]; ring
    _ = _ := by
        congr 1; rw [hAq]
        field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos hp).ne',
          (Real.Gamma_pos_of_pos hq).ne', (Real.Gamma_pos_of_pos hαT).ne',
          (Real.Gamma_pos_of_pos (add_pos hq hα)).ne',
          (Real.Gamma_pos_of_pos (add_pos hq hαT)).ne',
          (Real.Gamma_pos_of_pos (add_pos hp hq)).ne']

/-- Integrability of `dsdPDFReal` on `(0, ∞)`. -/
theorem integrableOn_dsdPDFReal
    {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (dsdPDFReal α β αTilde βTilde b p q) (Ioi 0) :=
  (integrableOn_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq (σ := 1)
    (max_lt (by linarith) (by linarith)) (by linarith)).congr_fun
    (fun _ _ ↦ by simp) measurableSet_Ioi

/-- **Normalization of the DSD prior density** (Theorem 3.1, Gradshteyn–Ryzhik 7.511 proved
directly under standard Lean axioms): `∫ s in Ioi 0, dsdPDFReal α β αTilde βTilde b p q s = 1`. -/
theorem integral_dsdPDFReal_eq_one
    {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) :
    ∫ s in Ioi (0 : ℝ), dsdPDFReal α β αTilde βTilde b p q s = 1 := by
  have h1 := integral_rpow_mul_dsdPDFReal hα hβ hαT hβT hb hp hq (σ := 1)
    (max_lt (by linarith) (by linarith)) (by linarith)
  have hcongr : ∫ s in Ioi (0 : ℝ), dsdPDFReal α β αTilde βTilde b p q s =
      ∫ s in Ioi (0 : ℝ), s ^ ((1 : ℝ) - 1) * dsdPDFReal α β αTilde βTilde b p q s :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
  rw [hcongr, h1]
  simp only [sub_self, Real.rpow_zero, one_mul, add_sub_cancel_right, sub_add_cancel]
  field_simp [(Real.Gamma_pos_of_pos hα).ne', (Real.Gamma_pos_of_pos hp).ne',
    (Real.Gamma_pos_of_pos hq).ne', (Real.Gamma_pos_of_pos hαT).ne']

/-- For positive parameters with `p ≤ αTilde`, `dsdMeasure` is a probability measure. -/
theorem isProbabilityMeasure_dsdMeasure
    {α β αTilde βTilde b p q : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hαT : 0 < αTilde) (hβT : 0 < βTilde)
    (hb : 0 < b) (hp : 0 < p) (hq : 0 < q) (hpαT : p ≤ αTilde) :
    IsProbabilityMeasure (dsdMeasure α β αTilde βTilde b p q) := by
  refine ⟨?_⟩
  rw [dsdMeasure_of_pos hα hβ hαT hβT hb hp hq hpαT, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi,
    setLIntegral_eq_zero measurableSet_Iic fun _ hs ↦ dsdPDF_of_nonpos hs _ _ _ _ _ _ _,
    add_zero]
  have hofReal := ofReal_integral_eq_lintegral_ofReal
    (integrableOn_dsdPDFReal hα hβ hαT hβT hb hp hq)
    (Filter.Eventually.of_forall fun s ↦ dsdPDFReal_nonneg hpαT s)
  rw [integral_dsdPDFReal_eq_one hα hβ hαT hβT hb hp hq, ENNReal.ofReal_one] at hofReal
  simpa only [dsdPDF_eq_ofReal] using hofReal.symm

end Papers.arxiv_2212_09544
