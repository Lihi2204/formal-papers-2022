module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. A. Pathan, M. I. Qureshi, Javid Majid,
   "Analytical expression for the exact curved surface area and volume of a hyperboloid of one
   sheet via Mellin-Barnes type contour integration", arXiv:2210.08446 (v1),
   https://arxiv.org/abs/2210.08446. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2210_08446.Volume

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Curved Surface Area Definitions and Polar Integral Representation

This module defines the geometric and surface-integral quantities of Section 3 of Pathan, Qureshi,
and Majid for a finite frustum of a hyperboloid of one sheet
$$\frac{x^2}{a^2} + \frac{y^2}{b^2} - \frac{z^2}{c^2} = 1, \qquad a > b > 0,\ c > 0,$$
bounded between the horizontal planes $z = 0$ and $z = H > 0$, and establishes its polar integral
representation under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `hyperboloidHeight`, `ellipticAnnulus`, `surfaceAreaIntegrand`, and `curvedSurfaceArea`,
   together with `surfaceAreaIntegrand_eq_sqrt_one_add_gradSq` identifying the surface area
   element with $\sqrt{1 + (\partial z / \partial x)^2 + (\partial z / \partial y)^2}$.
2. `curvedSurfaceArea_eq_polar_integral`, transforming the elliptic annular double integral
   into $a b \int_{-\pi}^{\pi} \int_{1}^{\lambda}
   \sqrt{1 + \frac{c^2 r^2}{r^2 - 1}\left(\frac{\cos^2\theta}{a^2} +
   \frac{\sin^2\theta}{b^2}\right)}\,r\,dr\,d\theta$.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08446

open MeasureTheory Set
open scoped ENNReal Topology

/-! ### 1. Geometric and Surface Area Definitions -/

/-- Upper sheet height $z = c \sqrt{x^2 / a^2 + y^2 / b^2 - 1}$ of the hyperboloid of one
sheet over the exterior of the waist ellipse $x^2 / a^2 + y^2 / b^2 = 1$. -/
@[expose] def hyperboloidHeight (a b c x y : ℝ) : ℝ :=
  c * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)

/-- Definitional expansion of `hyperboloidHeight`. -/
theorem hyperboloidHeight_def (a b c x y : ℝ) :
    hyperboloidHeight a b c x y = c * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) :=
  rfl

/-- Open planar elliptic annulus $1 < x^2 / a^2 + y^2 / b^2 < \lambda^2$ bounded by the waist
ellipse and the projection of the upper cross-section $z = H$. -/
def ellipticAnnulus (a b lam : ℝ) : Set (ℝ × ℝ) :=
  {p | 1 < p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ∧ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 < lam ^ 2}

/-- Membership characterization for `ellipticAnnulus`. -/
@[simp]
theorem mem_ellipticAnnulus (a b lam : ℝ) (p : ℝ × ℝ) :
    p ∈ ellipticAnnulus a b lam ↔
      1 < p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 ∧ p.1 ^ 2 / a ^ 2 + p.2 ^ 2 / b ^ 2 < lam ^ 2 :=
  Iff.rfl

/-- Surface area element
$\sqrt{1 + \frac{c^2 x^2}{a^4 (x^2/a^2 + y^2/b^2 - 1)} +
\frac{c^2 y^2}{b^4 (x^2/a^2 + y^2/b^2 - 1)}}$ on the upper hyperboloid sheet. -/
@[expose] def surfaceAreaIntegrand (a b c x y : ℝ) : ℝ :=
  Real.sqrt
    (1 + c ^ 2 * x ^ 2 / (a ^ 4 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)) +
      c ^ 2 * y ^ 2 / (b ^ 4 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)))

/-- Definitional expansion of `surfaceAreaIntegrand`. -/
theorem surfaceAreaIntegrand_def (a b c x y : ℝ) :
    surfaceAreaIntegrand a b c x y =
      Real.sqrt
        (1 + c ^ 2 * x ^ 2 / (a ^ 4 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)) +
          c ^ 2 * y ^ 2 / (b ^ 4 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1))) :=
  rfl

/-- Exact curved surface area $\hat{S}$ of the hyperboloid of one sheet between $z = 0$ and
$z = H$, defined as the planar integral of `surfaceAreaIntegrand` over `ellipticAnnulus`. -/
@[expose] def curvedSurfaceArea (a b c H : ℝ) : ℝ :=
  ∫ p in ellipticAnnulus a b (scaleFactor c H), surfaceAreaIntegrand a b c p.1 p.2

/-- Definitional expansion of `curvedSurfaceArea`. -/
theorem curvedSurfaceArea_def (a b c H : ℝ) :
    curvedSurfaceArea a b c H =
      ∫ p in ellipticAnnulus a b (scaleFactor c H), surfaceAreaIntegrand a b c p.1 p.2 :=
  rfl

private lemma deriv_hyperboloidHeight_fst {a b c x y : ℝ}
    (ha : a ≠ 0) (hgt : 1 < x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) :
    deriv (fun t : ℝ ↦ hyperboloidHeight a b c t y) x =
      c * x / (a ^ 2 * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)) := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1
  have hg_pos : 0 < g x := sub_pos.mpr hgt
  have hg_deriv : HasDerivAt g (2 * x / a ^ 2) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / a ^ 2) (2 * x / a ^ 2) x := by
      simpa using (hasDerivAt_pow 2 x).div_const (a ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) (2 * x / a ^ 2) x := by
      simpa using (h1.add_const (y ^ 2 / b ^ 2)).sub_const (1 : ℝ)
    exact h2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (g t))
      ((2 * x / a ^ 2) * (1 / 2 : ℝ) * (g x) ^ ((1 / 2 : ℝ) - 1)) x := by
    have hrp := hg_deriv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hg_pos.ne')
    simpa only [← Real.sqrt_eq_rpow] using hrp
  have hfull : HasDerivAt (fun t : ℝ ↦ hyperboloidHeight a b c t y)
      (c * ((2 * x / a ^ 2) * (1 / 2 : ℝ) * (g x) ^ ((1 / 2 : ℝ) - 1))) x := by
    simpa only [hyperboloidHeight_def, g] using hsqrt.const_mul c
  rw [hfull.deriv]
  have hsq_ne : Real.sqrt (g x) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hpow_eq : (g x) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (g x))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hg_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow_eq]
  dsimp only [g]
  field_simp [ha, hsq_ne]

private lemma deriv_hyperboloidHeight_snd {a b c x y : ℝ}
    (hb : b ≠ 0) (hgt : 1 < x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) :
    deriv (fun t : ℝ ↦ hyperboloidHeight a b c x t) y =
      c * y / (b ^ 2 * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)) := by
  let g : ℝ → ℝ := fun t ↦ x ^ 2 / a ^ 2 + t ^ 2 / b ^ 2 - 1
  have hg_pos : 0 < g y := sub_pos.mpr hgt
  have hg_deriv : HasDerivAt g (2 * y / b ^ 2) y := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / b ^ 2) (2 * y / b ^ 2) y := by
      simpa using (hasDerivAt_pow 2 y).div_const (b ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ x ^ 2 / a ^ 2 + t ^ 2 / b ^ 2 - 1) (2 * y / b ^ 2) y := by
      simpa using (h1.const_add (x ^ 2 / a ^ 2)).sub_const (1 : ℝ)
    exact h2
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (g t))
      ((2 * y / b ^ 2) * (1 / 2 : ℝ) * (g y) ^ ((1 / 2 : ℝ) - 1)) y := by
    have hrp := hg_deriv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hg_pos.ne')
    simpa only [← Real.sqrt_eq_rpow] using hrp
  have hfull : HasDerivAt (fun t : ℝ ↦ hyperboloidHeight a b c x t)
      (c * ((2 * y / b ^ 2) * (1 / 2 : ℝ) * (g y) ^ ((1 / 2 : ℝ) - 1))) y := by
    simpa only [hyperboloidHeight_def, g] using hsqrt.const_mul c
  rw [hfull.deriv]
  have hsq_ne : Real.sqrt (g y) ≠ 0 := (Real.sqrt_pos.mpr hg_pos).ne'
  have hpow_eq : (g y) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (g y))⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hg_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [hpow_eq]
  dsimp only [g]
  field_simp [hb, hsq_ne]

/-- Identification of `surfaceAreaIntegrand a b c x y` with the Euclidean surface area density
$\sqrt{1 + (\partial z / \partial x)^2 + (\partial z / \partial y)^2}$ of `hyperboloidHeight`
outside the waist ellipse. -/
theorem surfaceAreaIntegrand_eq_sqrt_one_add_gradSq {a b c x y : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgt : 1 < x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) :
    surfaceAreaIntegrand a b c x y =
      Real.sqrt (1 + (deriv (fun t : ℝ ↦ hyperboloidHeight a b c t y) x) ^ 2 +
        (deriv (fun t : ℝ ↦ hyperboloidHeight a b c x t) y) ^ 2) := by
  have hD : 0 < x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1 := sub_pos.mpr hgt
  have hsq : Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) ^ 2 =
      x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1 :=
    Real.sq_sqrt hD.le
  rw [surfaceAreaIntegrand_def, deriv_hyperboloidHeight_fst ha hgt,
    deriv_hyperboloidHeight_snd hb hgt]
  congr 1
  have hx_term : (c * x / (a ^ 2 * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1))) ^ 2 =
      c ^ 2 * x ^ 2 / (a ^ 4 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)) := by
    rw [div_pow, mul_pow, mul_pow, hsq]
    field_simp [ha, hD.ne']
  have hy_term : (c * y / (b ^ 2 * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1))) ^ 2 =
      c ^ 2 * y ^ 2 / (b ^ 4 * (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)) := by
    rw [div_pow, mul_pow, mul_pow, hsq]
    field_simp [hb, hD.ne']
  rw [hx_term, hy_term]

/-! ### 2. Polar Integral Representation -/

private def circularAnnulus (lam : ℝ) : Set (ℝ × ℝ) :=
  {q | 1 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < lam ^ 2}

private lemma measurableSet_circularAnnulus (lam : ℝ) : MeasurableSet (circularAnnulus lam) := by
  have h1 : MeasurableSet {q : ℝ × ℝ | 1 < q.1 ^ 2 + q.2 ^ 2} :=
    (isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurableSet
  have h2 : MeasurableSet {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < lam ^ 2} :=
    (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).measurableSet
  exact h1.inter h2

private lemma surfaceAreaIntegrand_scale {a b c X Y : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hgt : 1 < X ^ 2 + Y ^ 2) :
    surfaceAreaIntegrand a b c (a * X) (b * Y) =
      Real.sqrt (1 + c ^ 2 / (X ^ 2 + Y ^ 2 - 1) * (X ^ 2 / a ^ 2 + Y ^ 2 / b ^ 2)) := by
  have hD : 0 < X ^ 2 + Y ^ 2 - 1 := sub_pos.mpr hgt
  rw [surfaceAreaIntegrand_def]
  congr 1
  have hbase : (a * X) ^ 2 / a ^ 2 + (b * Y) ^ 2 / b ^ 2 - 1 = X ^ 2 + Y ^ 2 - 1 := by
    field_simp [ha, hb]
  rw [hbase]
  field_simp [ha, hb, hD.ne']
  ring

private lemma integrableOn_polar_surface_integrand {a b c lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hlam : 1 < lam) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦
        p.1 * Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
          ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2)))
      (Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  let S : Set (ℝ × ℝ) := Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p ↦
    p.1 * Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
      ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2))
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hf_meas : AEStronglyMeasurable f (volume.restrict S) := by
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) hS_meas
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ c ^ 2 * q.1 ^ 2 / (q.1 ^ 2 - 1)) S :=
      (continuous_const.mul (continuous_fst.pow 2)).continuousOn.div
        ((continuous_fst.pow 2).sub continuous_const).continuousOn (fun q hq ↦ by
          nlinarith [hq.1.1])
    have h2 : ContinuousOn
        (fun q : ℝ × ℝ ↦ (Real.cos q.2) ^ 2 / a ^ 2 + (Real.sin q.2) ^ 2 / b ^ 2) S :=
      ((((Real.continuous_cos.comp continuous_snd).pow 2).div_const _).add
        (((Real.continuous_sin.comp continuous_snd).pow 2).div_const _)).continuousOn
    exact continuous_fst.continuousWithinAt.mul
      (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
        (continuousWithinAt_const.add (h1.mul h2 p hp)))
  let K : ℝ := lam * Real.sqrt (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2))
  have hK_nonneg : 0 ≤ K := by positivity
  let dom : ℝ × ℝ → ℝ := fun p ↦ K * (p.1 - 1) ^ (-1 / 2 : ℝ)
  have hdom_int : IntegrableOn dom S volume := by
    have hr_int : IntegrableOn (fun r : ℝ ↦ K * (r - 1) ^ (-1 / 2 : ℝ)) (Ioo 1 lam) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hlam.le]
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume (1 - 1) (lam - 1) :=
        intervalIntegral.intervalIntegrable_rpow' (by norm_num)
      have h2 := (h1.comp_sub_right 1).const_mul K
      simpa only [sub_add_cancel] using h2
    have hth_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
      integrableOn_const (by simp)
    have hprod := hr_int.mul_prod hth_int
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    simpa only [dom, mul_one] using hprod
  refine hdom_int.mono' hf_meas ?_
  filter_upwards [ae_restrict_mem hS_meas] with p hp
  rcases hp with ⟨⟨hr1, hrlam⟩, _⟩
  have hr_pos : 0 < p.1 := zero_lt_one.trans hr1
  have hr21_pos : 0 < p.1 ^ 2 - 1 := by nlinarith
  have hrlam_sq : p.1 ^ 2 < lam ^ 2 := by nlinarith
  have htrig_le : (Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2 ≤
      1 / a ^ 2 + 1 / b ^ 2 := by
    have hc1 : (Real.cos p.2) ^ 2 ≤ 1 := Real.cos_sq_le_one p.2
    have hs1 : (Real.sin p.2) ^ 2 ≤ 1 := Real.sin_sq_le_one p.2
    gcongr
  have hrad_le : 1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
      ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2) ≤
      (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) / (p.1 - 1) := by
    have hr1_sub : 0 < p.1 - 1 := sub_pos.mpr hr1
    have hr_fac : p.1 ^ 2 - 1 = (p.1 - 1) * (p.1 + 1) := by ring
    have hp1_gt : 1 < p.1 + 1 := by linarith
    have hstep1 : c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
        ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2) ≤
        c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) / (p.1 - 1) := by
      rw [hr_fac, div_mul_eq_div_div]
      calc c ^ 2 * p.1 ^ 2 / (p.1 - 1) / (p.1 + 1) *
            ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2)
          ≤ c ^ 2 * lam ^ 2 / (p.1 - 1) / 1 * (1 / a ^ 2 + 1 / b ^ 2) := by
            gcongr
        _ = c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2) / (p.1 - 1) := by ring
    have hstep2 : (1 : ℝ) ≤ lam / (p.1 - 1) := by
      rw [le_div_iff₀ hr1_sub]
      linarith
    have hadd := add_div lam (c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) (p.1 - 1)
    linarith
  have hsqrt_le : Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
      ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2)) ≤
      Real.sqrt (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) * (p.1 - 1) ^ (-1 / 2 : ℝ) := by
    have hr1_sub : 0 < p.1 - 1 := sub_pos.mpr hr1
    calc Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
            ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2))
        ≤ Real.sqrt ((lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) / (p.1 - 1)) :=
          Real.sqrt_le_sqrt hrad_le
      _ = Real.sqrt (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) / Real.sqrt (p.1 - 1) :=
          Real.sqrt_div (by positivity) (p.1 - 1)
      _ = Real.sqrt (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) *
            (p.1 - 1) ^ (-1 / 2 : ℝ) := by
          rw [Real.sqrt_eq_rpow (p.1 - 1), show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num,
            Real.rpow_neg hr1_sub.le, div_eq_mul_inv]
  have hf_nonneg : 0 ≤ f p := by dsimp only [f]; positivity
  rw [Real.norm_of_nonneg hf_nonneg]
  dsimp only [f, dom, K]
  calc p.1 * Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
          ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2))
      ≤ lam * (Real.sqrt (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) *
          (p.1 - 1) ^ (-1 / 2 : ℝ)) := by gcongr
    _ = lam * Real.sqrt (lam + c ^ 2 * lam ^ 2 * (1 / a ^ 2 + 1 / b ^ 2)) *
          (p.1 - 1) ^ (-1 / 2 : ℝ) := by ring

/-- Polar integral representation of the curved surface area of a hyperboloid of one sheet:
$$\hat{S} = a b \int_{-\pi}^{\pi} \int_{1}^{\lambda}
\sqrt{1 + \frac{c^2 r^2}{r^2 - 1}\left(\frac{\cos^2\theta}{a^2} +
\frac{\sin^2\theta}{b^2}\right)}\,r\,dr\,d\theta.$$ -/
theorem curvedSurfaceArea_eq_polar_integral {a b c H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) :
    curvedSurfaceArea a b c H =
      a * b * ∫ theta in (-Real.pi)..Real.pi,
        ∫ r in (1 : ℝ)..scaleFactor c H,
          Real.sqrt (1 + c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
            ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)) * r := by
  set lam : ℝ := scaleFactor c H
  have hlam : 1 < lam := one_lt_scaleFactor hc.ne' hH.ne'
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.mulLeft₀ a ha.ne').prodCongr (MeasurableEquiv.mulLeft₀ b hb.ne')
  have he_apply : ∀ X Y : ℝ, e (X, Y) = (a * X, b * Y) := fun _ _ ↦ rfl
  have he_map : Measure.map e (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (a * b)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
    have hcoe : (⇑e : ℝ × ℝ → ℝ × ℝ) = Prod.map (fun x : ℝ ↦ a * x) (fun y : ℝ ↦ b * y) := by
      ext ⟨x, y⟩ <;> rfl
    rw [Measure.volume_eq_prod, hcoe, ← Measure.map_prod_map _ _
      (measurable_const_mul a) (measurable_const_mul b)]
    have hma : Measure.map (fun x : ℝ ↦ a * x) volume = ENNReal.ofReal a⁻¹ • volume := by
      simpa [abs_of_pos ha] using (Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) ha.ne')
    have hmb : Measure.map (fun y : ℝ ↦ b * y) volume = ENNReal.ofReal b⁻¹ • volume := by
      simpa [abs_of_pos hb] using (Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hb.ne')
    rw [hma, hmb, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), mul_inv]
  have he_pre : e ⁻¹' ellipticAnnulus a b lam = circularAnnulus lam := by
    ext ⟨X, Y⟩
    simp only [mem_preimage, he_apply, mem_ellipticAnnulus, circularAnnulus, mem_ofPred_eq]
    have h1 : (a * X) ^ 2 / a ^ 2 + (b * Y) ^ 2 / b ^ 2 = X ^ 2 + Y ^ 2 := by
      field_simp [ha.ne', hb.ne']
    rw [h1]
  have hscale_int : curvedSurfaceArea a b c H =
      a * b * ∫ q in circularAnnulus lam,
        Real.sqrt (1 + c ^ 2 / (q.1 ^ 2 + q.2 ^ 2 - 1) * (q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2)) := by
    rw [curvedSurfaceArea_def]
    let F : ℝ × ℝ → ℝ := fun p ↦ surfaceAreaIntegrand a b c p.1 p.2
    have h1 : (a * b)⁻¹ * ∫ p in ellipticAnnulus a b lam, F p =
        ∫ q in e ⁻¹' ellipticAnnulus a b lam, F (e q) := by
      rw [← e.measurableEmbedding.setIntegral_map, he_map, Measure.restrict_smul,
        integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (mul_pos ha hb).le),
        smul_eq_mul]
    rw [he_pre] at h1
    have h2 : ∫ p in ellipticAnnulus a b lam, F p =
        (a * b) * ∫ q in circularAnnulus lam, F (e q) := by
      rw [← h1, ← mul_assoc, mul_inv_cancel₀ (mul_pos ha hb).ne', one_mul]
    change ∫ p in ellipticAnnulus a b lam, F p = _
    rw [h2]
    congr 1
    refine setIntegral_congr_fun (measurableSet_circularAnnulus lam) fun ⟨X, Y⟩ hq ↦ ?_
    dsimp only [F]
    rw [he_apply]
    exact surfaceAreaIntegrand_scale ha.ne' hb.ne' hq.1
  let g : ℝ × ℝ → ℝ := (circularAnnulus lam).indicator fun q ↦
    Real.sqrt (1 + c ^ 2 / (q.1 ^ 2 + q.2 ^ 2 - 1) * (q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2))
  have hpolar : ∫ q in circularAnnulus lam,
      Real.sqrt (1 + c ^ 2 / (q.1 ^ 2 + q.2 ^ 2 - 1) * (q.1 ^ 2 / a ^ 2 + q.2 ^ 2 / b ^ 2)) =
      ∫ p in Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 * Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
          ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2)) := by
    rw [← integral_indicator (measurableSet_circularAnnulus lam)]
    change ∫ q, g q = _
    rw [← integral_comp_polarCoord_symm g]
    have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
      polarCoord_target
    rw [htarget]
    have hsub : Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi ⊆
        Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
      Set.prod_mono (fun r hr ↦ zero_lt_one.trans hr.1) Subset.rfl
    have hsupp : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi \
        Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 • g (polarCoord.symm p) = 0 := by
      rintro ⟨r, theta⟩ ⟨⟨hr0, hth⟩, hnot⟩
      have hnot_r : ¬ (1 < r ∧ r < lam) := fun h ↦ hnot ⟨h, hth⟩
      have hnot_mem : polarCoord.symm (r, theta) ∉ circularAnnulus lam := by
        simp only [circularAnnulus, polarCoord_symm_apply, mem_ofPred_eq]
        have hsq : (r * Real.cos theta) ^ 2 + (r * Real.sin theta) ^ 2 = r ^ 2 := by
          calc (r * Real.cos theta) ^ 2 + (r * Real.sin theta) ^ 2
              = r ^ 2 * (Real.cos theta ^ 2 + Real.sin theta ^ 2) := by ring
            _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
        rw [hsq]
        intro ⟨h1, h2⟩
        apply hnot_r
        refine ⟨?_, ?_⟩
        · by_contra hle
          push Not at hle
          nlinarith [show (0 : ℝ) < r from hr0]
        · by_contra hle
          push Not at hle
          nlinarith [zero_lt_one.trans hlam]
      dsimp only [g]
      rw [indicator_of_notMem hnot_mem, smul_zero]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ioi.prod measurableSet_Ioo) hsub hsupp]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨r, theta⟩ hp ↦ ?_
    rcases hp with ⟨⟨hr1, hrlam⟩, _⟩
    have hr_pos : 0 < r := zero_lt_one.trans hr1
    have hsq : (r * Real.cos theta) ^ 2 + (r * Real.sin theta) ^ 2 = r ^ 2 := by
      calc (r * Real.cos theta) ^ 2 + (r * Real.sin theta) ^ 2
          = r ^ 2 * (Real.cos theta ^ 2 + Real.sin theta ^ 2) := by ring
        _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem : polarCoord.symm (r, theta) ∈ circularAnnulus lam := by
      simp only [circularAnnulus, polarCoord_symm_apply, mem_ofPred_eq, hsq]
      exact ⟨one_lt_pow₀ hr1 (by decide), pow_lt_pow_left₀ hrlam hr_pos.le (by decide)⟩
    dsimp only [g]
    rw [indicator_of_mem hmem, smul_eq_mul]
    simp only [polarCoord_symm_apply, hsq]
    congr 2
    have hr21_ne : r ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp [ha.ne', hb.ne', hr21_ne]
  have hint_prod := integrableOn_polar_surface_integrand ha hb hc hlam
  have hswap : ∫ p in Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 * Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
        ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2)) =
      ∫ theta in (-Real.pi)..Real.pi, ∫ r in (1 : ℝ)..lam,
        Real.sqrt (1 + c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
          ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)) * r := by
    rw [Measure.volume_eq_prod] at hint_prod ⊢
    rw [← setIntegral_prod_swap,
      setIntegral_prod (fun z : ℝ × ℝ ↦
        z.swap.1 * Real.sqrt (1 + c ^ 2 * z.swap.1 ^ 2 / (z.swap.1 ^ 2 - 1) *
          ((Real.cos z.swap.2) ^ 2 / a ^ 2 + (Real.sin z.swap.2) ^ 2 / b ^ 2)))
        hint_prod.swap,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun theta _ ↦ ?_
    rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    dsimp only [Prod.swap]
    ring
  rw [hscale_int, hpolar, hswap]

/-- Strict positivity of the curved surface area `curvedSurfaceArea a b c H` whenever
`a, b, c, H > 0`. -/
theorem curvedSurfaceArea_pos {a b c H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) :
    0 < curvedSurfaceArea a b c H := by
  set lam : ℝ := scaleFactor c H
  have hlam : 1 < lam := one_lt_scaleFactor hc.ne' hH.ne'
  let S : Set (ℝ × ℝ) := Ioo (1 : ℝ) lam ×ˢ Ioo (-Real.pi) Real.pi
  let f : ℝ × ℝ → ℝ := fun p ↦
    p.1 * Real.sqrt (1 + c ^ 2 * p.1 ^ 2 / (p.1 ^ 2 - 1) *
      ((Real.cos p.2) ^ 2 / a ^ 2 + (Real.sin p.2) ^ 2 / b ^ 2))
  have hf_int := integrableOn_polar_surface_integrand ha hb hc hlam
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have h1_le : ∀ p ∈ S, (1 : ℝ) ≤ f p := by
    rintro ⟨r, theta⟩ ⟨⟨hr1, _⟩, _⟩
    have hrad_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
        ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)) := by
      refine Real.one_le_sqrt.mpr ?_
      have hr21 : 0 < r ^ 2 - 1 := by nlinarith
      linarith [show 0 ≤ c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
        ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2) by positivity]
    dsimp only [f]
    nlinarith
  have hvol_lt : volume S < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ × ℝ ↦ (1 : ℝ)) S volume :=
    integrableOn_const hvol_lt.ne
  have hmono : (∫ _ in S, (1 : ℝ)) ≤ ∫ p in S, f p :=
    setIntegral_mono_on hconst_int hf_int hS_meas h1_le
  have hconst_val : (∫ _ in S, (1 : ℝ)) = (lam - 1) * (2 * Real.pi) := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlam.le),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  have hf_eq : (∫ p in S, f p) =
      ∫ theta in (-Real.pi)..Real.pi, ∫ r in (1 : ℝ)..lam,
        Real.sqrt (1 + c ^ 2 * r ^ 2 / (r ^ 2 - 1) *
          ((Real.cos theta) ^ 2 / a ^ 2 + (Real.sin theta) ^ 2 / b ^ 2)) * r := by
    rw [Measure.volume_eq_prod] at hf_int ⊢
    rw [← setIntegral_prod_swap,
      setIntegral_prod (fun z : ℝ × ℝ ↦ f z.swap) hf_int.swap,
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun theta _ ↦ ?_
    rw [intervalIntegral.integral_of_le hlam.le, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
    dsimp only [f, Prod.swap]
    ring
  rw [curvedSurfaceArea_eq_polar_integral ha hb hc hH, ← hf_eq]
  have hpos_const : 0 < (lam - 1) * (2 * Real.pi) :=
    mul_pos (sub_pos.mpr hlam) (by linarith [Real.pi_pos])
  have hf_pos : 0 < ∫ p in S, f p := lt_of_lt_of_le hpos_const (hconst_val ▸ hmono)
  exact mul_pos (mul_pos ha hb) hf_pos

end Papers.arxiv_2210_08446
