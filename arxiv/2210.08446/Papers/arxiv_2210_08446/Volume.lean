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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Volume of a Hyperboloid of One Sheet

This module formalizes Section 4 of Pathan, Qureshi, and Majid on the volume of a finite
frustum of a hyperboloid of one sheet
$$\frac{x^2}{a^2} + \frac{y^2}{b^2} - \frac{z^2}{c^2} = 1$$
bounded between the horizontal planes $z = 0$ and $z = H > 0$.

Main results:
- `scaleFactor` ($\lambda = \sqrt{1 + H^2 / c^2}$) and `semiAxisRatio_eq`, expressing the ratio
  of the semi-axes of the upper elliptic base ($z = H$) to those of the waist ($z = 0$) and the
  relation $c^2 = H^2 / (\lambda^2 - 1)$.
- `hyperboloidSolid`, `enclosingCylinder`, and `complementaryRegion`, together with the
  geometric decomposition of the enclosing elliptic cylinder into the hyperboloid solid and the
  complementary region outside the hyperboloid sheet.
- `complementaryVolume_eq`, evaluating the volume $V_b = \frac{2}{3}\pi a b c (\lambda^2 - 1)^{3/2}$
  of the complementary region via cylindrical/polar integration.
- `cylinderVolume_sub_complementaryVolume_eq_lambda` and `hyperboloid_volume_formula`, establishing
  $V = V_c - V_b = \pi a b H \left(1 + \frac{H^2}{3 c^2}\right)$.
- `volume_real_hyperboloidSolid`, verifying that the three-dimensional Lebesgue measure of
  `hyperboloidSolid a b c H` equals $\pi a b H \left(1 + \frac{H^2}{3 c^2}\right)$, and the
  concrete witness `hyperboloid_volume_witness`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2210_08446

open MeasureTheory Set
open scoped ENNReal Pointwise

/-! ### Geometric Definitions and Parameters -/

/-- The radial expansion ratio $\lambda = \sqrt{1 + H^2 / c^2}$ between the upper elliptic base
at height $z = H$ and the waist ellipse at $z = 0$. -/
@[expose] noncomputable def scaleFactor (c H : ℝ) : ℝ :=
  Real.sqrt (1 + H ^ 2 / c ^ 2)

/-- Unfolding lemma for `scaleFactor`. -/
theorem scaleFactor_def (c H : ℝ) :
    scaleFactor c H = Real.sqrt (1 + H ^ 2 / c ^ 2) :=
  rfl

/-- The square of `scaleFactor c H` equals $1 + H^2 / c^2$. -/
theorem sq_scaleFactor (c H : ℝ) :
    (scaleFactor c H) ^ 2 = 1 + H ^ 2 / c ^ 2 := by
  rw [scaleFactor_def, Real.sq_sqrt]
  positivity

/-- The expansion factor $\lambda = \sqrt{1 + H^2 / c^2}$ satisfies $1 \le \lambda$. -/
theorem one_le_scaleFactor (c H : ℝ) :
    1 ≤ scaleFactor c H := by
  rw [scaleFactor_def]
  exact Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg H) (sq_nonneg c)])

/-- For nonzero $c$ and $H$, the expansion factor satisfies $1 < \lambda$. -/
theorem one_lt_scaleFactor {c H : ℝ} (hc : c ≠ 0) (hH : H ≠ 0) :
    1 < scaleFactor c H := by
  rw [scaleFactor_def, Real.lt_sqrt (by norm_num)]
  have hpos : 0 < H ^ 2 / c ^ 2 := div_pos (sq_pos_of_ne_zero hH) (sq_pos_of_ne_zero hc)
  linarith

/-- The three-dimensional solid bounded by the planes $z = 0$ and $z = H$ and the hyperboloid
of one sheet $x^2 / a^2 + y^2 / b^2 - z^2 / c^2 = 1$. -/
def hyperboloidSolid (a b c H : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ H ∧ p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 ≤ 1 + p.2.2 ^ 2 / c ^ 2}

@[simp]
theorem mem_hyperboloidSolid (a b c H : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ hyperboloidSolid a b c H ↔
      0 ≤ p.2.2 ∧ p.2.2 ≤ H ∧ p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 ≤ 1 + p.2.2 ^ 2 / c ^ 2 :=
  Iff.rfl

/-- The enclosing right elliptic cylinder of height $H$ whose horizontal cross-section is the
upper elliptic base of semi-axes $a\lambda$ and $b\lambda$. -/
def enclosingCylinder (a b c H : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ H ∧
    p.1 ^ 2 / (a * scaleFactor c H) ^ 2 + p.2.1 ^ 2 / (b * scaleFactor c H) ^ 2 ≤ 1}

@[simp]
theorem mem_enclosingCylinder (a b c H : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ enclosingCylinder a b c H ↔
      0 ≤ p.2.2 ∧ p.2.2 ≤ H ∧
        p.1 ^ 2 / (a * scaleFactor c H) ^ 2 + p.2.1 ^ 2 / (b * scaleFactor c H) ^ 2 ≤ 1 :=
  Iff.rfl

/-- The complementary region lying inside the enclosing elliptic cylinder and outside the
hyperboloid sheet $z = c \sqrt{x^2 / a^2 + y^2 / b^2 - 1}$ between $z = 0$ and $z = H$. -/
def complementaryRegion (a b c H : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.2.2 ∧ p.2.2 ≤ H ∧ 1 < p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 ∧
    p.1 ^ 2 / (a * scaleFactor c H) ^ 2 + p.2.1 ^ 2 / (b * scaleFactor c H) ^ 2 ≤ 1 ∧
    p.2.2 ≤ c * Real.sqrt (p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 - 1)}

@[simp]
theorem mem_complementaryRegion (a b c H : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ complementaryRegion a b c H ↔
      0 ≤ p.2.2 ∧ p.2.2 ≤ H ∧ 1 < p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 ∧
        p.1 ^ 2 / (a * scaleFactor c H) ^ 2 + p.2.1 ^ 2 / (b * scaleFactor c H) ^ 2 ≤ 1 ∧
        p.2.2 ≤ c * Real.sqrt (p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 - 1) :=
  Iff.rfl

/-- The volume $V_c = \pi a b \lambda^2 H$ of the enclosing right elliptic cylinder. -/
@[expose] noncomputable def cylinderVolume (a b c H : ℝ) : ℝ :=
  Real.pi * a * b * (scaleFactor c H) ^ 2 * H

/-- Unfolding lemma for `cylinderVolume`. -/
theorem cylinderVolume_def (a b c H : ℝ) :
    cylinderVolume a b c H = Real.pi * a * b * (scaleFactor c H) ^ 2 * H :=
  rfl

/-- The volume $V_b = a b c \left(\int_{-\pi}^{\pi} d\theta\right)
\left(\int_{1}^{\lambda} r \sqrt{r^2 - 1}\,dr\right)$ of the complementary region in polar
coordinates. -/
@[expose] noncomputable def complementaryVolume (a b c H : ℝ) : ℝ :=
  a * b * c * (∫ _theta in (-Real.pi)..Real.pi, (1 : ℝ)) *
    (∫ r in (1 : ℝ)..scaleFactor c H, r * Real.sqrt (r ^ 2 - 1))

/-- Unfolding lemma for `complementaryVolume`. -/
theorem complementaryVolume_def (a b c H : ℝ) :
    complementaryVolume a b c H =
      a * b * c * (∫ _theta in (-Real.pi)..Real.pi, (1 : ℝ)) *
        (∫ r in (1 : ℝ)..scaleFactor c H, r * Real.sqrt (r ^ 2 - 1)) :=
  rfl

/-! ### Algebraic Identities and Polar Volume Evaluation -/

/-- The semi-axis ratios $(a\lambda)/a = \lambda$, $(b\lambda)/b = \lambda$, and the parameter
relation $c^2 = H^2 / (\lambda^2 - 1)$ for $H \ne 0$. -/
theorem semiAxisRatio_eq {a b c H : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : H ≠ 0) :
    (a * scaleFactor c H) / a = scaleFactor c H ∧
      (b * scaleFactor c H) / b = scaleFactor c H ∧
      c ^ 2 = H ^ 2 / ((scaleFactor c H) ^ 2 - 1) := by
  refine ⟨mul_div_cancel_left₀ _ ha.ne', mul_div_cancel_left₀ _ hb.ne', ?_⟩
  rw [sq_scaleFactor]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp
  ring

/-- Evaluation of the polar integral for the complementary region volume:
$$V_b = \frac{2\pi a b c (\lambda^2 - 1)^{3/2}}{3}.$$ -/
theorem complementaryVolume_eq {a b c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    complementaryVolume a b c H =
      2 * Real.pi * a * b * c * ((scaleFactor c H) ^ 2 - 1) ^ (3 / 2 : ℝ) / 3 := by
  rw [complementaryVolume_def]
  have htheta : (∫ _theta in (-Real.pi)..Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  set lam : ℝ := scaleFactor c H
  have hlam_gt : 1 < lam := one_lt_scaleFactor hc.ne' hH.ne'
  let F : ℝ → ℝ := fun r ↦ (r ^ 2 - 1) ^ (3 / 2 : ℝ) / 3
  have hF_cont : ContinuousOn F (Icc 1 lam) := by
    refine Continuous.continuousOn ?_
    exact (((continuous_pow 2).sub continuous_const).rpow_const
      (fun _ ↦ Or.inr (by norm_num))).div_const 3
  have hF_deriv : ∀ r ∈ Ioo 1 lam, HasDerivAt F (r * Real.sqrt (r ^ 2 - 1)) r := by
    intro r hr
    have hr1 : 1 < r := hr.1
    have hpos : 0 < r ^ 2 - 1 := by nlinarith
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1) (2 * r) r := by
      simpa using ((hasDerivAt_pow 2 r).sub_const (1 : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1) ^ (3 / 2 : ℝ))
        ((2 * r) * (3 / 2 : ℝ) * (r ^ 2 - 1) ^ ((3 / 2 : ℝ) - 1)) r :=
      h1.rpow_const (Or.inl hpos.ne')
    have h3 : HasDerivAt F (((2 * r) * (3 / 2 : ℝ) * (r ^ 2 - 1) ^ ((3 / 2 : ℝ) - 1)) / 3) r :=
      h2.div_const 3
    convert h3 using 1
    have hexp : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [hexp, ← Real.sqrt_eq_rpow]
    ring
  have hint_integrable : IntervalIntegrable (fun r ↦ r * Real.sqrt (r ^ 2 - 1)) volume 1 lam :=
    (continuous_id.mul ((continuous_pow 2).sub continuous_const).sqrt).intervalIntegrable 1 lam
  have hr : (∫ r in (1 : ℝ)..lam, r * Real.sqrt (r ^ 2 - 1)) =
      ((lam ^ 2 - 1) ^ (3 / 2 : ℝ)) / 3 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlam_gt.le hF_cont hF_deriv
      hint_integrable]
    dsimp [F]
    have hzero : ((1 : ℝ) ^ 2 - 1) ^ (3 / 2 : ℝ) = 0 := by norm_num
    rw [hzero]
    ring
  rw [htheta, hr]
  ring

/-- The volume difference $V_c - V_b$ expressed in terms of the expansion parameter $\lambda$. -/
theorem cylinderVolume_sub_complementaryVolume_eq_lambda {a b c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    cylinderVolume a b c H - complementaryVolume a b c H =
      Real.pi * a * b * (scaleFactor c H) ^ 2 * H -
        2 * Real.pi * a * b * c * ((scaleFactor c H) ^ 2 - 1) ^ (3 / 2 : ℝ) / 3 := by
  rw [cylinderVolume_def, complementaryVolume_eq hc hH]

/-- Eliminating $\lambda = \sqrt{1 + H^2 / c^2}$ yields the closed-form hyperboloid volume
$$V_c - V_b = \pi a b H \left(1 + \frac{H^2}{3 c^2}\right).$$ -/
theorem hyperboloid_volume_formula {a b c H : ℝ} (hc : 0 < c) (hH : 0 < H) :
    cylinderVolume a b c H - complementaryVolume a b c H =
      Real.pi * a * b * H * (1 + H ^ 2 / (3 * c ^ 2)) := by
  rw [cylinderVolume_sub_complementaryVolume_eq_lambda hc hH, sq_scaleFactor]
  have hc0 : c ≠ 0 := hc.ne'
  have hsub : 1 + H ^ 2 / c ^ 2 - 1 = (H / c) ^ 2 := by
    field_simp
    ring
  have hnonneg : 0 ≤ H / c := div_nonneg hH.le hc.le
  have hrpow : ((H / c) ^ 2) ^ (3 / 2 : ℝ) = (H / c) ^ 3 := by
    rw [← Real.rpow_natCast (H / c) 2, ← Real.rpow_mul hnonneg]
    have h23 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = (3 : ℕ) := by norm_num
    rw [h23, Real.rpow_natCast]
  rw [hsub, hrpow]
  field_simp
  ring

/-! ### Three-Dimensional Lebesgue Volume of the Hyperboloid Solid -/

private def unitDisk : Set (ℝ × ℝ) :=
  {xy | xy.1 ^ 2 + xy.2 ^ 2 ≤ 1}

private def ellipseDisk (α β : ℝ) : Set (ℝ × ℝ) :=
  {xy | xy.1 ^ 2 / α ^ 2 + xy.2 ^ 2 / β ^ 2 ≤ 1}

private lemma measurableSet_unitDisk : MeasurableSet unitDisk :=
  isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const |>.measurableSet

private lemma measurableSet_ellipseDisk (α β : ℝ) : MeasurableSet (ellipseDisk α β) :=
  isClosed_le
    (((continuous_fst.pow 2).div_const _).add ((continuous_snd.pow 2).div_const _))
    continuous_const |>.measurableSet

private lemma measurable_measure_slice {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure β) [SFinite ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    Measurable (fun x : α ↦ ν (Prod.mk x ⁻¹' s)) := by
  have h : (fun x : α ↦ ν (Prod.mk x ⁻¹' s)) =
      fun x : α ↦ ∫⁻ y : β, s.indicator (fun _ : α × β ↦ (1 : ℝ≥0∞)) (x, y) ∂ν := by
    ext x
    rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
    rfl
  rw [h]
  exact Measurable.lintegral_prod_left ((measurable_const.indicator hs).comp measurable_swap)

private lemma volume_unitDisk : volume unitDisk = ENNReal.ofReal Real.pi := by
  have hpre : Complex.measurableEquivRealProd ⁻¹' unitDisk = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [mem_preimage, unitDisk, mem_ofPred_eq, Complex.measurableEquivRealProd_apply,
      Metric.mem_closedBall, dist_zero_right]
    rw [← sq_le_one_iff₀ (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring_nf
  have hmp := Complex.volume_preserving_equiv_real_prod.measure_preimage
    measurableSet_unitDisk.nullMeasurableSet
  rw [hpre, Complex.volume_closedBall] at hmp
  simpa [ENNReal.coe_nnreal_eq] using hmp.symm

private lemma volume_ellipseDisk {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    volume (ellipseDisk α β) = ENNReal.ofReal (Real.pi * α * β) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_ellipseDisk α β)]
  have hslice : ∀ x : ℝ,
      volume (Prod.mk x ⁻¹' ellipseDisk α β) =
        ENNReal.ofReal β * volume {u : ℝ | (x / α, u) ∈ unitDisk} := by
    intro x
    have hset : Prod.mk x ⁻¹' ellipseDisk α β = β • {u : ℝ | (x / α, u) ∈ unitDisk} := by
      ext y
      simp only [mem_preimage, ellipseDisk, unitDisk, mem_ofPred_eq, mem_smul_set, smul_eq_mul]
      constructor
      · intro hxy
        refine ⟨y / β, ?_, mul_div_cancel₀ y hβ.ne'⟩
        convert hxy using 1
        field_simp
      · rintro ⟨u, hu, rfl⟩
        convert hu using 1
        field_simp
    rw [hset, Measure.addHaar_smul_of_nonneg (μ := (volume : Measure ℝ)) hβ.le]
    simp
  simp_rw [hslice]
  let g : ℝ → ℝ≥0∞ := fun t ↦ volume {u : ℝ | (t, u) ∈ unitDisk}
  have hg_meas : Measurable g := measurable_measure_slice volume measurableSet_unitDisk
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmap : Measure.map (fun t : ℝ ↦ α * t) volume = ENNReal.ofReal α⁻¹ • volume := by
    simpa [abs_of_pos hα] using (Measure.map_addHaar_smul (μ := (volume : Measure ℝ)) hα.ne')
  have hscale : ∫⁻ x : ℝ, g (x / α) ∂volume = ENNReal.ofReal α * ∫⁻ t : ℝ, g t ∂volume := by
    have h1 : ∫⁻ t : ℝ, g t ∂volume =
        ∫⁻ x : ℝ, g (x / α) ∂(Measure.map (fun t : ℝ ↦ α * t) volume) := by
      change ∫⁻ t : ℝ, g t ∂volume =
        ∫⁻ x : ℝ, (g ∘ fun y : ℝ ↦ y / α) x ∂(Measure.map (fun t : ℝ ↦ α * t) volume)
      rw [lintegral_map (hg_meas.comp (measurable_id'.div_const α)) (measurable_const_mul α)]
      refine lintegral_congr fun t ↦ ?_
      simp [mul_div_cancel_left₀ t hα.ne']
    rw [h1, hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hα.le,
      mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one, one_mul]
  have hunit : ∫⁻ t : ℝ, g t ∂volume = volume unitDisk := by
    rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_unitDisk]
    rfl
  change ENNReal.ofReal β * ∫⁻ x : ℝ, g (x / α) ∂volume = ENNReal.ofReal (Real.pi * α * β)
  rw [hscale, hunit, volume_unitDisk, ← ENNReal.ofReal_mul hα.le, ← ENNReal.ofReal_mul hβ.le]
  ring_nf

private lemma volume_prod3_eq_lintegral_z {S : Set (ℝ × ℝ × ℝ)} (hS : MeasurableSet S) :
    volume S = ∫⁻ z : ℝ, volume {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ S} ∂volume := by
  have he : MeasurePreserving MeasurableEquiv.prodAssoc.symm
      (volume : Measure (ℝ × ℝ × ℝ)) (volume : Measure ((ℝ × ℝ) × ℝ)) :=
    volume_preserving_prodAssoc.symm
  have hpre :
      MeasurableEquiv.prodAssoc.symm ⁻¹' {p : (ℝ × ℝ) × ℝ | (p.1.1, p.1.2, p.2) ∈ S} = S := by
    ext ⟨x, y, z⟩
    rfl
  have hm' : MeasurableSet {p : (ℝ × ℝ) × ℝ | (p.1.1, p.1.2, p.2) ∈ S} :=
    MeasurableEquiv.prodAssoc.symm.measurableSet_preimage.mp (hpre ▸ hS)
  rw [← hpre, he.measure_preimage hm'.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hm']
  rfl

private lemma measurableSet_zSlab (H : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2 ∧ p.2.2 ≤ H} := by
  have h1 : MeasurableSet {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
    isClosed_le continuous_const (continuous_snd.comp continuous_snd) |>.measurableSet
  have h2 : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.2 ≤ H} :=
    isClosed_le (continuous_snd.comp continuous_snd) continuous_const |>.measurableSet
  exact h1.inter h2

private lemma measurableSet_scaledEllipseCylinder (α β : ℝ) :
    MeasurableSet {p : ℝ × ℝ × ℝ | p.1 ^ 2 / α ^ 2 + p.2.1 ^ 2 / β ^ 2 ≤ 1} :=
  isClosed_le
    (((continuous_fst.pow 2).div_const _).add
      (((continuous_fst.comp continuous_snd).pow 2).div_const _))
    continuous_const |>.measurableSet

private lemma measurableSet_hyperboloidSolid (a b c H : ℝ) :
    MeasurableSet (hyperboloidSolid a b c H) := by
  have h3 : MeasurableSet
      {p : ℝ × ℝ × ℝ | p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 ≤ 1 + p.2.2 ^ 2 / c ^ 2} :=
    isClosed_le
      (((continuous_fst.pow 2).div_const _).add
        (((continuous_fst.comp continuous_snd).pow 2).div_const _))
      (continuous_const.add (((continuous_snd.comp continuous_snd).pow 2).div_const _))
      |>.measurableSet
  convert (measurableSet_zSlab H).inter h3 using 1
  ext p
  simp [and_assoc]

private lemma measurableSet_enclosingCylinder (a b c H : ℝ) :
    MeasurableSet (enclosingCylinder a b c H) := by
  convert (measurableSet_zSlab H).inter
    (measurableSet_scaledEllipseCylinder (a * scaleFactor c H) (b * scaleFactor c H)) using 1
  ext p
  simp [and_assoc]

private lemma measurableSet_complementaryRegion (a b c H : ℝ) :
    MeasurableSet (complementaryRegion a b c H) := by
  have h3 : MeasurableSet
      {p : ℝ × ℝ × ℝ | 1 < p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2} :=
    isOpen_lt continuous_const
      (((continuous_fst.pow 2).div_const _).add
        (((continuous_fst.comp continuous_snd).pow 2).div_const _))
      |>.measurableSet
  have h5 : MeasurableSet
      {p : ℝ × ℝ × ℝ | p.2.2 ≤ c * Real.sqrt (p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 - 1)} :=
    isClosed_le (continuous_snd.comp continuous_snd)
      (continuous_const.mul
        ((((continuous_fst.pow 2).div_const _).add
          (((continuous_fst.comp continuous_snd).pow 2).div_const _)).sub continuous_const).sqrt)
      |>.measurableSet
  convert (measurableSet_zSlab H).inter
    (h3.inter
      ((measurableSet_scaledEllipseCylinder (a * scaleFactor c H) (b * scaleFactor c H)).inter h5))
    using 1
  ext p
  simp [and_assoc]

/-- The enclosing elliptic cylinder decomposes as the union of the hyperboloid solid and the
complementary region outside the hyperboloid sheet. -/
theorem enclosingCylinder_eq_union {a b c H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 ≤ H) :
    enclosingCylinder a b c H = hyperboloidSolid a b c H ∪ complementaryRegion a b c H := by
  ext ⟨x, y, z⟩
  simp only [mem_enclosingCylinder, mem_union, mem_hyperboloidSolid, mem_complementaryRegion]
  have hlam2 : (scaleFactor c H) ^ 2 = 1 + H ^ 2 / c ^ 2 := sq_scaleFactor c H
  have hlam_pos : 0 < 1 + H ^ 2 / c ^ 2 := by positivity
  have hscale_eq :
      x ^ 2 / (a * scaleFactor c H) ^ 2 + y ^ 2 / (b * scaleFactor c H) ^ 2 =
        (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) / (1 + H ^ 2 / c ^ 2) := by
    have ha0 : a ≠ 0 := ha.ne'
    have hb0 : b ≠ 0 := hb.ne'
    have hlam0 : (scaleFactor c H) ^ 2 ≠ 0 := by linarith
    rw [mul_pow, mul_pow, hlam2]
    field_simp
  constructor
  · rintro ⟨hz0, hzH, hcyl⟩
    by_cases hhyp : x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 ≤ 1 + z ^ 2 / c ^ 2
    · exact Or.inl ⟨hz0, hzH, hhyp⟩
    · push Not at hhyp
      right
      have hz_nonneg : 0 ≤ z ^ 2 / c ^ 2 := div_nonneg (sq_nonneg z) (sq_nonneg c)
      have hgt1 : 1 < x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 := by linarith
      refine ⟨hz0, hzH, hgt1, hcyl, ?_⟩
      have hrad : z ^ 2 / c ^ 2 < x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1 := by linarith
      have hz_sq : (z / c) ^ 2 ≤ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1 := by
        have : z ^ 2 / c ^ 2 = (z / c) ^ 2 := by ring
        linarith
      have hz_div : z / c ≤ Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) :=
        Real.le_sqrt_of_sq_le hz_sq
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hz_div
  · rintro (⟨hz0, hzH, hhyp⟩ | ⟨hz0, hzH, _, hcyl, _⟩)
    · refine ⟨hz0, hzH, ?_⟩
      rw [hscale_eq, div_le_one hlam_pos]
      have hz_le : z ^ 2 / c ^ 2 ≤ H ^ 2 / c ^ 2 :=
        div_le_div_of_nonneg_right
          (sq_le_sq.mpr (by rw [abs_of_nonneg hz0, abs_of_nonneg hH]; exact hzH))
          (sq_nonneg c)
      linarith
    · exact ⟨hz0, hzH, hcyl⟩

/-- The overlap of `hyperboloidSolid` and `complementaryRegion` lies on the hyperboloid boundary
surface $z = c \sqrt{x^2 / a^2 + y^2 / b^2 - 1}$ and therefore has three-dimensional Lebesgue
measure zero. -/
theorem volume_hyperboloidSolid_inter_complementaryRegion {a b c H : ℝ} (hc : 0 < c) :
    volume (hyperboloidSolid a b c H ∩ complementaryRegion a b c H) = 0 := by
  let surf : Set (ℝ × ℝ × ℝ) :=
    {p | p.2.2 = c * Real.sqrt (p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 - 1)}
  have hsub : hyperboloidSolid a b c H ∩ complementaryRegion a b c H ⊆ surf := by
    rintro ⟨x, y, z⟩ ⟨⟨hz0, _, hhyp⟩, ⟨_, _, hgt1, _, hcomp⟩⟩
    change z = c * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)
    have hrad_nonneg : 0 ≤ x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1 := by linarith
    have hz_ge : c * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1) ≤ z := by
      rw [mul_comm, ← le_div_iff₀ hc, Real.sqrt_le_left (div_nonneg hz0 hc.le)]
      have hsq : (z / c) ^ 2 = z ^ 2 / c ^ 2 := by ring
      linarith
    exact le_antisymm hcomp hz_ge
  have hsurf_meas : MeasurableSet surf := by
    have hcont : Continuous
        (fun p : ℝ × ℝ × ℝ ↦ c * Real.sqrt (p.1 ^ 2 / a ^ 2 + p.2.1 ^ 2 / b ^ 2 - 1)) :=
      continuous_const.mul
        ((((continuous_fst.pow 2).div_const _).add
          (((continuous_fst.comp continuous_snd).pow 2).div_const _)).sub continuous_const).sqrt
    exact isClosed_eq (continuous_snd.comp continuous_snd) hcont |>.measurableSet
  refine measure_mono_null hsub ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply hsurf_meas]
  refine (lintegral_eq_zero_iff (measurable_measure_slice volume hsurf_meas)).mpr
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [Measure.volume_eq_prod, Measure.prod_apply (hsurf_meas.preimage measurable_prodMk_left)]
  refine (lintegral_eq_zero_iff
    (measurable_measure_slice volume (hsurf_meas.preimage measurable_prodMk_left))).mpr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  have hsec : Prod.mk y ⁻¹' (Prod.mk x ⁻¹' surf) =
      {c * Real.sqrt (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2 - 1)} := by
    ext z
    rfl
  rw [hsec, measure_singleton]
  rfl

private lemma volume_enclosingCylinder_eq_ofReal {a b c H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    volume (enclosingCylinder a b c H) = ENNReal.ofReal (cylinderVolume a b c H) := by
  have hlam : 0 < scaleFactor c H := lt_of_lt_of_le zero_lt_one (one_le_scaleFactor c H)
  have _ := hc
  rw [volume_prod3_eq_lintegral_z (measurableSet_enclosingCylinder a b c H)]
  have hslice : ∀ z : ℝ,
      volume {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ enclosingCylinder a b c H} =
        (Icc 0 H).indicator
          (fun _ ↦ ENNReal.ofReal (Real.pi * a * b * (scaleFactor c H) ^ 2)) z := by
    intro z
    by_cases hz : z ∈ Icc 0 H
    · rw [indicator_of_mem hz]
      have hset : {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ enclosingCylinder a b c H} =
          ellipseDisk (a * scaleFactor c H) (b * scaleFactor c H) := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_enclosingCylinder, ellipseDisk]
        exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hz.1, hz.2, h⟩⟩
      rw [hset, volume_ellipseDisk (mul_pos ha hlam) (mul_pos hb hlam)]
      congr 1
      ring
    · rw [indicator_of_notMem hz]
      have hset : {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ enclosingCylinder a b c H} = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_enclosingCylinder, mem_empty_iff_false, iff_false, not_and]
        intro hz0 hzH _
        exact hz ⟨hz0, hzH⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (by positivity), cylinderVolume_def]

/-- The three-dimensional Lebesgue volume of `enclosingCylinder a b c H` equals
`cylinderVolume a b c H`. -/
theorem volume_real_enclosingCylinder {a b c H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) :
    volume.real (enclosingCylinder a b c H) = cylinderVolume a b c H := by
  rw [Measure.real, volume_enclosingCylinder_eq_ofReal ha hb hc, ENNReal.toReal_ofReal,
    cylinderVolume_def]
  exact mul_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le ha.le) hb.le) (sq_nonneg _)) hH.le

/-- The three-dimensional Lebesgue volume of `hyperboloidSolid a b c H` equals
$\pi a b H \left(1 + \frac{H^2}{3 c^2}\right)$ via Cavalieri/Fubini horizontal elliptic slicing. -/
theorem volume_real_hyperboloidSolid {a b c H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) :
    volume.real (hyperboloidSolid a b c H) =
      Real.pi * a * b * H * (1 + H ^ 2 / (3 * c ^ 2)) := by
  rw [Measure.real, volume_prod3_eq_lintegral_z (measurableSet_hyperboloidSolid a b c H)]
  let f : ℝ → ℝ := fun z ↦ Real.pi * a * b * (1 + z ^ 2 / c ^ 2)
  have hslice : ∀ z : ℝ,
      volume {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ hyperboloidSolid a b c H} =
        (Icc 0 H).indicator (fun z ↦ ENNReal.ofReal (f z)) z := by
    intro z
    by_cases hz : z ∈ Icc 0 H
    · rw [indicator_of_mem hz]
      let rz : ℝ := Real.sqrt (1 + z ^ 2 / c ^ 2)
      have hpos : 0 < 1 + z ^ 2 / c ^ 2 := by positivity
      have hrz : 0 < rz := Real.sqrt_pos.mpr hpos
      have hrz2 : rz ^ 2 = 1 + z ^ 2 / c ^ 2 := Real.sq_sqrt hpos.le
      have hset : {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ hyperboloidSolid a b c H} =
          ellipseDisk (a * rz) (b * rz) := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_hyperboloidSolid, ellipseDisk]
        refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun h ↦ ⟨hz.1, hz.2, ?_⟩⟩
        · rw [mul_pow, mul_pow, hrz2]
          have : x ^ 2 / (a ^ 2 * (1 + z ^ 2 / c ^ 2)) + y ^ 2 / (b ^ 2 * (1 + z ^ 2 / c ^ 2)) =
              (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) / (1 + z ^ 2 / c ^ 2) := by
            have ha0 : a ≠ 0 := ha.ne'
            have hb0 : b ≠ 0 := hb.ne'
            have hp0 : 1 + z ^ 2 / c ^ 2 ≠ 0 := hpos.ne'
            field_simp
          rw [this, div_le_one hpos]
          exact h
        · rw [mul_pow, mul_pow, hrz2] at h
          have : x ^ 2 / (a ^ 2 * (1 + z ^ 2 / c ^ 2)) + y ^ 2 / (b ^ 2 * (1 + z ^ 2 / c ^ 2)) =
              (x ^ 2 / a ^ 2 + y ^ 2 / b ^ 2) / (1 + z ^ 2 / c ^ 2) := by
            have ha0 : a ≠ 0 := ha.ne'
            have hb0 : b ≠ 0 := hb.ne'
            have hp0 : 1 + z ^ 2 / c ^ 2 ≠ 0 := hpos.ne'
            field_simp
          rw [this, div_le_one hpos] at h
          exact h
      rw [hset, volume_ellipseDisk (mul_pos ha hrz) (mul_pos hb hrz)]
      congr 1
      dsimp [f]
      calc
        Real.pi * (a * rz) * (b * rz) = Real.pi * a * b * rz ^ 2 := by ring
        _ = Real.pi * a * b * (1 + z ^ 2 / c ^ 2) := by rw [hrz2]
    · rw [indicator_of_notMem hz]
      have hset : {xy : ℝ × ℝ | (xy.1, xy.2, z) ∈ hyperboloidSolid a b c H} = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_hyperboloidSolid, mem_empty_iff_false, iff_false, not_and]
        intro hz0 hzH _
        exact hz ⟨hz0, hzH⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hf_nonneg : ∀ z ∈ Icc 0 H, 0 ≤ f z := fun z _ ↦ by dsimp [f]; positivity
  have hf_ae_nonneg : ∀ᵐ z ∂volume.restrict (Icc 0 H), 0 ≤ f z :=
    (ae_restrict_mem measurableSet_Icc).mono fun z hz ↦ hf_nonneg z hz
  have hf_int : IntegrableOn f (Icc 0 H) volume :=
    (continuous_const.mul (continuous_const.add ((continuous_pow 2).div_const _))).integrableOn_Icc
  have hf_uint : IntervalIntegrable f volume 0 H := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hH.le]
    exact hf_int
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_ae_nonneg,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc hf_nonneg),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH.le]
  let F : ℝ → ℝ := fun z ↦ Real.pi * a * b * (z + z ^ 3 / (3 * c ^ 2))
  have hF_deriv : ∀ z ∈ uIcc 0 H, HasDerivAt F (f z) z := by
    intro z _
    have h1 : HasDerivAt (fun t : ℝ ↦ t + t ^ 3 / (3 * c ^ 2))
        (1 + 3 * z ^ 2 / (3 * c ^ 2)) z := by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 3 / (3 * c ^ 2)) (3 * z ^ 2 / (3 * c ^ 2)) z := by
        simpa using (hasDerivAt_pow 3 z).div_const (3 * c ^ 2)
      exact (hasDerivAt_id z).add hpow
    convert h1.const_mul (Real.pi * a * b) using 1
    dsimp [f]
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hf_uint]
  dsimp [F]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp
  ring

/-- The three-dimensional Lebesgue volume of `complementaryRegion a b c H` equals
`complementaryVolume a b c H`. -/
theorem volume_real_complementaryRegion {a b c H : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hH : 0 < H) :
    volume.real (complementaryRegion a b c H) = complementaryVolume a b c H := by
  have hunion : volume (enclosingCylinder a b c H) =
      volume (hyperboloidSolid a b c H) + volume (complementaryRegion a b c H) := by
    have h0 := measure_union_add_inter (μ := (volume : Measure (ℝ × ℝ × ℝ)))
      (hyperboloidSolid a b c H) (measurableSet_complementaryRegion a b c H)
    rw [← enclosingCylinder_eq_union ha hb hc hH.le,
      volume_hyperboloidSolid_inter_complementaryRegion hc, add_zero] at h0
    exact h0
  have hfin : volume (enclosingCylinder a b c H) ≠ ⊤ := by
    rw [volume_enclosingCylinder_eq_ofReal ha hb hc]
    exact ENNReal.ofReal_ne_top
  have hfin_hyp : volume (hyperboloidSolid a b c H) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hunion
    exact hfin hunion
  have hfin_comp : volume (complementaryRegion a b c H) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hunion
    exact hfin hunion
  have hreal_union :
      volume.real (enclosingCylinder a b c H) =
        volume.real (hyperboloidSolid a b c H) + volume.real (complementaryRegion a b c H) := by
    simp only [Measure.real, hunion, ENNReal.toReal_add hfin_hyp hfin_comp]
  rw [volume_real_enclosingCylinder ha hb hc hH,
    volume_real_hyperboloidSolid ha hb hc hH] at hreal_union
  linarith [hyperboloid_volume_formula (a := a) (b := b) hc hH]

/-- Concrete non-vacuity witness: for $a = 2$, $b = 1$, $c = 3$, and $H = 3$, the volume of the
hyperboloid solid equals $8\pi$. -/
theorem hyperboloid_volume_witness :
    volume.real (hyperboloidSolid 2 1 3 3) = 8 * Real.pi := by
  rw [volume_real_hyperboloidSolid (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ring

end Papers.arxiv_2210_08446
