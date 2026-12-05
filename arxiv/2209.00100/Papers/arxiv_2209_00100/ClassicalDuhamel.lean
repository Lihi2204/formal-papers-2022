module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Basic

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.DuhamelPotential.Holder
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Topology.MetricSpace.Holder

/-!
# Clamped Shifted-Duhamel Picard Iteration on Finite Time Slabs

Clamped forcing operators and shifted-Duhamel Picard iteration constructing continuous bounded
fixed points on arbitrary finite time slabs `[0, ε * T] × ℝ` for the one-dimensional
nutrient-consumption reaction-diffusion system (`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.clamp0`, `Papers.arxiv_2209_00100.clampedNutrient`,
  `Papers.arxiv_2209_00100.clampedForcing`:
  clamped non-negative truncation and coupled nutrient/forcing operators.
- `Papers.arxiv_2209_00100.continuousOn_heatDuhamelPotential_slab_real`,
  `Papers.arxiv_2209_00100.aestronglyMeasurable_iteratedFDeriv_heatCauchy_slice`,
  `Papers.arxiv_2209_00100.aestronglyMeasurable_iteratedFDeriv_heatDuhamel_slice`: measurability
  and slab
  continuity helpers for one-dimensional heat potentials.
- `Papers.arxiv_2209_00100.exists_slab_duhamel_limit`: existence of a bounded strongly
  measurable fixed point
  of the clamped shifted-Duhamel operator on `[0, ε * T] × ℝ`.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `eq:full`, `sec:full` — `Papers.arxiv_2209_00100.exists_slab_duhamel_limit`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function MeasureTheory Metric Set TauCeti
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

private lemma abs_exp_sub_exp_le' {C a b : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  have h := convex_Iic C |>.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
    (fun _ _ ↦ Real.differentiableAt_exp)
    (fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hξ) hb ha
  simpa [Real.norm_eq_abs] using h

private lemma integral_pow_div_factorial' {L : ℝ} (hL : L ≠ 0) (k : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, L * ((L * s) ^ k / (k.factorial : ℝ))) =
      (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (L * r) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (L * ((L * s) ^ k / (k.factorial : ℝ))) s := fun s _ ↦ by
    have h1 := (((hasDerivAt_id s).const_mul L).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    refine h1.congr_deriv ?_
    rw [Nat.factorial_succ, id_eq]
    push_cast
    field_simp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)

/-! ### Global classical existence via clamped shifted-Duhamel Picard iteration -/

/-- Clamps `z` to the interval `[0, U]`. -/
def clamp0 (U z : ℝ) : ℝ := max 0 (min z U)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.clamp0`. -/
lemma clamp0_def (U z : ℝ) : clamp0 U z = max 0 (min z U) := (rfl)

/-- Nonnegativity of the clamping operator `clamp0 U z`. -/
lemma clamp0_nonneg (U z : ℝ) : 0 ≤ clamp0 U z := le_max_left _ _

/-- Upper bound `clamp0 U z ≤ U` when `0 ≤ U`. -/
lemma clamp0_le {U : ℝ} (hU : 0 ≤ U) (z : ℝ) : clamp0 U z ≤ U :=
  max_le hU (min_le_right _ _)

/-- Comparison `clamp0 U z ≤ z` when `0 ≤ z`. -/
lemma clamp0_le_self {z : ℝ} (hz : 0 ≤ z) (U : ℝ) : clamp0 U z ≤ z :=
  max_le hz (min_le_left _ _)

/-- Identity `clamp0 U z = z` when `z ∈ [0, U]`. -/
lemma clamp0_eq_self {U z : ℝ} (hz0 : 0 ≤ z) (hzU : z ≤ U) : clamp0 U z = z := by
  simp only [clamp0, min_eq_left hzU, max_eq_right hz0]

/-- Nonexpansiveness (`1`-Lipschitz property) of `clamp0 U`. -/
lemma abs_clamp0_sub_le (U z₁ z₂ : ℝ) : |clamp0 U z₁ - clamp0 U z₂| ≤ |z₁ - z₂| := by
  have hmax : ∀ a b : ℝ, |max 0 a - max 0 b| ≤ |a - b| := fun a b ↦ by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha,
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb,
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmin : ∀ a b : ℝ, |min a U - min b U| ≤ |a - b| := fun a b ↦ by
    rcases le_total a U with ha | ha <;> rcases le_total b U with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax _ _).trans (hmin z₁ z₂)

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h := abs_exp_sub_exp_le' (C := 0) (neg_nonpos.mpr ha) (neg_nonpos.mpr hb)
  have hneg : |-a - -b| = |a - b| := by
    rw [show -a - -b = -(a - b) by ring, abs_neg]
  rw [Real.exp_zero, one_mul, hneg] at h
  exact h

/-- Joint space-time continuity of `heatDuhamelPotential H` on `[0, T] × ℝ` for bounded,
spatially `1`-Hölder forcing `H`. -/
lemma continuousOn_heatDuhamelPotential_slab_real {H : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    {M : ℝ≥0} {Lip : ℝ≥0} (hH_meas : StronglyMeasurable (Function.uncurry H))
    (hH_bd : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, ‖H r y‖ ≤ (M : ℝ))
    (hH_holder : ∀ r ∈ Icc (0 : ℝ) T, HolderWith Lip 1 (H r)) :
    ContinuousOn (Function.uncurry (heatDuhamelPotential H)) (Icc (0 : ℝ) T ×ˢ univ) := by
  set Tnn : ℝ≥0 := ⟨T, hT.le⟩
  have hH := (holderWith_heatDuhamelPotential (E := ℝ) (F := ℝ) (T := Tnn) (M := M) hH_meas hH_bd
    hH_holder zero_lt_one (by norm_num)).continuous zero_lt_one
  rw [continuousOn_iff_continuous_domRestrict]
  let map : (Icc (0 : ℝ) T ×ˢ (univ : Set ℝ)) → ParabolicSpaceTime.slab (E := ℝ) 0 Tnn :=
    fun p ↦ ParabolicSpaceTime.slabMk (a := (0 : ℝ)) (b := Tnn) p.1.2 ⟨p.1.1, p.2.1⟩
  have hmap : Continuous map := ParabolicSpaceTime.continuous_slabMk.comp
    ((continuous_snd.comp continuous_subtype_val).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _))
  convert hH.comp hmap using 1
  ext ⟨⟨t, x⟩, hx⟩
  simp [map, ParabolicSpaceTime.time_slabMk, ParabolicSpaceTime.space_slabMk]

private lemma stronglyMeasurable_heatCauchyPotential_comp_real {α : Type*} [MeasurableSpace α]
    {g : ℝ → ℝ → ℝ} (hg : StronglyMeasurable (Function.uncurry g))
    {s t x : α → ℝ} (hs : Measurable s) (ht : Measurable t) (hx : Measurable x) :
    StronglyMeasurable fun a ↦ heatCauchyPotential (g (s a)) (t a) (x a) := by
  have hK₁ : StronglyMeasurable fun q : α × ℝ ↦ heatKernel (1 : ℝ) q.2 :=
    ((contDiff_heatKernel (E := ℝ) (k := 0) 1).continuous.measurable.comp
      measurable_snd).stronglyMeasurable
  have harg := hK₁.mul (hg.comp_measurable ((hs.comp measurable_fst).prodMk
    ((hx.comp measurable_fst).sub
      ((Real.continuous_sqrt.measurable.comp (ht.comp measurable_fst)).mul measurable_snd))))
  simpa [heatCauchyPotential_def, smul_eq_mul] using harg.integral_prod_right'

private lemma stronglyMeasurable_heatDuhamelPotential_pos {H : ℝ → ℝ → ℝ}
    (hH : StronglyMeasurable (Function.uncurry H)) :
    StronglyMeasurable fun p : ℝ × ℝ ↦ if 0 < p.1 then heatDuhamelPotential H p.1 p.2 else 0 := by
  have hind : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
      if 0 < q.2 ∧ q.2 ≤ q.1.1 then heatCauchyPotential (H q.2) (q.1.1 - q.2) q.1.2 else 0 :=
    (stronglyMeasurable_heatCauchyPotential_comp_real hH measurable_snd
      (measurable_fst.fst.sub measurable_snd) measurable_fst.snd).ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst)) stronglyMeasurable_const
  have hne_ae : ∀ t : ℝ, ∀ᵐ s : ℝ, s ≠ t := fun t ↦ by simp [ae_iff]
  have heq : (fun p : ℝ × ℝ ↦ if 0 < p.1 then heatDuhamelPotential H p.1 p.2 else 0) =
      fun p ↦ if 0 < p.1 then ∫ s : ℝ, (if 0 < s ∧ s ≤ p.1 then
        heatCauchyPotential (H s) (p.1 - s) p.2 else 0) else 0 := by
    ext ⟨t, x⟩
    split_ifs with ht
    · rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le ht.le,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [hne_ae t] with s hne
      split_ifs with hs
      · rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) t from hs)]
        exact (heatCauchyPotential_eq_convolution (H s)
          (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) x).symm
      · exact indicator_of_notMem (show s ∉ Ioc (0 : ℝ) t from hs) _
    · rfl
  exact heq ▸ hind.integral_prod_right'.ite
    (measurableSet_lt measurable_const measurable_fst) stronglyMeasurable_const

private lemma stronglyMeasurable_intervalIntegral_clamp (U : ℝ) {w : ℝ → ℝ → ℝ}
    (hw : StronglyMeasurable (Function.uncurry w)) :
    StronglyMeasurable fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then ∫ r' in (0 : ℝ)..p.1, clamp0 U (w r' p.2) else 0 := by
  have hc : Continuous (clamp0 U) :=
    continuous_const.max (continuous_id.min continuous_const)
  have hind : StronglyMeasurable fun q : (ℝ × ℝ) × ℝ ↦
      if 0 < q.2 ∧ q.2 ≤ q.1.1 then clamp0 U (w q.2 q.1.2) else 0 :=
    (hc.comp_stronglyMeasurable (hw.comp_measurable
      (measurable_snd.prodMk measurable_fst.snd))).ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd measurable_fst.fst)) stronglyMeasurable_const
  have heq : (fun p : ℝ × ℝ ↦
        if 0 ≤ p.1 then ∫ r' in (0 : ℝ)..p.1, clamp0 U (w r' p.2) else 0) =
      fun p ↦ if 0 ≤ p.1 then
        ∫ r' : ℝ, (if 0 < r' ∧ r' ≤ p.1 then clamp0 U (w r' p.2) else 0) else 0 := by
    ext ⟨s, y⟩
    split_ifs with hs
    · rw [intervalIntegral.integral_of_le hs, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (ae_of_all _ fun r' ↦ ?_)
      dsimp only
      split_ifs with hr
      · exact indicator_of_mem (show r' ∈ Ioc (0 : ℝ) s from hr) _
      · exact indicator_of_notMem (show r' ∉ Ioc (0 : ℝ) s from hr) _
    · rfl
  exact heq ▸ hind.integral_prod_right'.ite
    (measurableSet_le measurable_const measurable_fst) stronglyMeasurable_const

private lemma intervalIntegrable_clamp0 {U : ℝ} (hU : 0 ≤ U) {w : ℝ → ℝ → ℝ}
    (hw : StronglyMeasurable (Function.uncurry w)) (y a b : ℝ) :
    IntervalIntegrable (fun r' ↦ clamp0 U (w r' y)) volume a b := by
  have hc : Continuous (clamp0 U) := continuous_const.max (continuous_id.min continuous_const)
  refine (intervalIntegrable_const (c := U)).mono_fun'
    (hc.comp_stronglyMeasurable
      (hw.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
    (ae_of_all _ fun r' ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (clamp0_nonneg U _)]
  exact clamp0_le hU _

/-- Almost-everywhere strong measurability in time of the `k`-th spatial Fréchet derivative of
`heatCauchyPotential u₀ (ε * s) x` on `(0, t)`. -/
lemma aestronglyMeasurable_iteratedFDeriv_heatCauchy_slice {ε t : ℝ} (hε : 0 < ε)
    (ht : 0 < t) {u₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) {Mu : ℝ} (hu₀_bd : ∀ y, ‖u₀ y‖ ≤ Mu)
    (k : ℕ) (x : ℝ) :
    AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (heatCauchyPotential u₀ (ε * s)) x)
      (volume.restrict (Ι 0 t)) := by
  obtain ⟨Φ, hΦ_sm, hΦ_eq⟩ := exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution
    (E := ℝ) (F := ℝ) (f := fun _ y ↦ u₀ y)
    ((hu₀_cont.comp continuous_snd).stronglyMeasurable) k x
  rw [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
  have hmeas : Measurable (fun s : ℝ ↦ ((0 : ℝ), ε * s)) := by fun_prop
  refine (hΦ_sm.comp_measurable hmeas).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [heatCauchyPotential_eq_convolution_fun u₀ (mul_pos hε hs.1)]
  exact hΦ_eq 0 (ε * s) Mu (mul_pos hε hs.1) (ae_of_all _ hu₀_bd)

/-- Almost-everywhere strong measurability in time of the `k`-th spatial Fréchet derivative
(`k ≤ 2`) of `heatDuhamelPotential H (ε * s) x` on `(0, t)`. -/
lemma aestronglyMeasurable_iteratedFDeriv_heatDuhamel_slice {ε T t M_F : ℝ} (hε : 0 < ε)
    (ht : 0 < t) (htT : t ≤ T) {H : ℝ → ℝ → ℝ} (hH_sm : StronglyMeasurable (Function.uncurry H))
    (hH_bd : ∀ s ∈ Icc 0 (ε * T), ∀ y, ‖H s y‖ ≤ M_F)
    {Lip_F : ℝ≥0} (hH_lip : ∀ s ∈ Icc 0 (ε * T), HolderWith Lip_F 1 (H s))
    {k : ℕ} (hk : k ≤ 2) (x : ℝ) :
    AEStronglyMeasurable (fun s ↦ iteratedFDeriv ℝ k (heatDuhamelPotential H (ε * s)) x)
      (volume.restrict (Ι 0 t)) := by
  obtain ⟨Φ, hΦ_sm, hΦ_eq⟩ := exists_stronglyMeasurable_eq_iteratedFDeriv_heatKernel_convolution
    (E := ℝ) (F := ℝ) hH_sm k x
  let G : ℝ × ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ) ℝ := fun q ↦
    if 0 < q.2 ∧ q.2 < ε * q.1 then Φ (q.2, ε * q.1 - q.2) else 0
  have hmeas : Measurable (fun q : ℝ × ℝ ↦ (q.2, ε * q.1 - q.2)) := by fun_prop
  have hG_sm : StronglyMeasurable G :=
    (hΦ_sm.comp_measurable hmeas).ite
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd (measurable_const.mul measurable_fst)))
      stronglyMeasurable_const
  rw [uIoc_of_le ht.le, ← restrict_Ioo_eq_restrict_Ioc]
  refine (hG_sm.integral_prod_right' (ν := volume)).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hεs : 0 < ε * s := mul_pos hε hs.1
  have hεs_le : ε * s ≤ ε * T := mul_le_mul_of_nonneg_left (hs.2.le.trans htT) hε.le
  have hbd_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), ∀ᵐ y, ‖H r' y‖ ≤ M_F :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦ ae_of_all _ fun y ↦
      hH_bd r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩ y
  have hholder_ae : ∀ᵐ r' ∂volume.restrict (Ioo 0 (ε * s)), HolderWith Lip_F 1 (H r') :=
    ae_restrict_of_forall_mem measurableSet_Ioo fun r' hr' ↦
      hH_lip r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩
  rw [congrFun (iteratedFDeriv_heatDuhamelPotential_of_holderWith hH_sm hbd_ae hholder_ae
    zero_lt_one hεs hk) x, intervalIntegral.integral_of_le hεs.le, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun r' ↦ ?_)
  dsimp only [G]
  split_ifs with hr'
  · rw [indicator_of_mem (show r' ∈ Ioo 0 (ε * s) from hr')]
    exact hΦ_eq r' (ε * s - r') M_F (sub_pos.mpr hr'.2)
      (ae_of_all _ fun y ↦ hH_bd r' ⟨hr'.1.le, hr'.2.le.trans hεs_le⟩ y)
  · exact (indicator_of_notMem (show r' ∉ Ioo 0 (ε * s) from hr') _).symm

/-- Clamped nutrient density used in the slab Duhamel Picard iteration. -/
def clampedNutrient (ε U_max : ℝ) (v₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  v₀ y * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w r' y)))

/-- Definitional unfolding of `Papers.arxiv_2209_00100.clampedNutrient`. -/
lemma clampedNutrient_def (ε U_max : ℝ) (v₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s y : ℝ) :
    clampedNutrient ε U_max v₀ w s y =
      v₀ y * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w r' y))) := (rfl)

/-- Clamped shifted forcing used in the slab Duhamel Picard iteration. -/
def clampedForcing (ε μ K U_max : ℝ) (v₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s y : ℝ) : ℝ :=
  if 0 ≤ s then
    Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) + K) *
      clamp0 U_max (w s y)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2209_00100.clampedForcing`. -/
lemma clampedForcing_def (ε μ K U_max : ℝ) (v₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) (s y : ℝ) :
    clampedForcing ε μ K U_max v₀ w s y =
      (if 0 ≤ s then
        Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) + K) *
          clamp0 U_max (w s y)
      else 0) := (rfl)

/-- Explicit formula for `clampedForcing` at nonnegative times `0 ≤ s`. -/
@[simp, grind =]
lemma clampedForcing_of_nonneg (ε μ K U_max : ℝ) (v₀ : ℝ → ℝ) (w : ℝ → ℝ → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (y : ℝ) :
    clampedForcing ε μ K U_max v₀ w s y =
      Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) + K) *
        clamp0 U_max (w s y) := by
  rw [clampedForcing_def, ite_eq_left hs]

/-- Pointwise bounds `0 ≤ clampedNutrient ε U_max v₀ w s y ≤ Mv` for nonnegative `s`. -/
lemma clampedNutrient_bd {ε U_max Mv : ℝ} (hε : 0 < ε) {v₀ : ℝ → ℝ}
    (hv₀_nn : ∀ y, 0 ≤ v₀ y) (hv₀_le : ∀ y, v₀ y ≤ Mv) (w : ℝ → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (y : ℝ) : 0 ≤ clampedNutrient ε U_max v₀ w s y ∧ clampedNutrient ε U_max v₀ w s y ≤ Mv := by
  have hint_nn : 0 ≤ ∫ r' in (0 : ℝ)..s, clamp0 U_max (w r' y) :=
    intervalIntegral.integral_nonneg hs fun r' _ ↦ clamp0_nonneg U_max _
  have hexp_le : Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w r' y))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (inv_nonneg.mpr hε.le) hint_nn))
  exact ⟨mul_nonneg (hv₀_nn y) (Real.exp_pos _).le,
    (mul_le_of_le_one_right (hv₀_nn y) hexp_le).trans (hv₀_le y)⟩

/-- Lower and upper bounds `[1, 2 * K]` on the shifted reaction coefficient in
`clampedForcing`. -/
lemma clampedForcing_coef_bd {ε μ Mv U_max : ℝ} (hε : 0 < ε) {v₀ : ℝ → ℝ}
    (hv₀_nn : ∀ y, 0 ≤ v₀ y) (hv₀_le : ∀ y, v₀ y ≤ Mv) (w : ℝ → ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (y : ℝ) :
    let K := (Mv + |μ|) / ε ^ 2 + 1
    1 ≤ ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) + K ∧
      ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) + K ≤ 2 * K := by
  intro K
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  obtain ⟨hv0, hvM⟩ := clampedNutrient_bd (U_max := U_max) hε hv₀_nn hv₀_le w hs y
  have h1 : -|μ| ≤ clampedNutrient ε U_max v₀ w s y - μ := by linarith [hv0, le_abs_self μ]
  have h2 : clampedNutrient ε U_max v₀ w s y - μ ≤ Mv + |μ| := by linarith [hvM, neg_abs_le μ]
  have hinv_sq : ε⁻¹ ^ 2 * (Mv + |μ|) = (Mv + |μ|) / ε ^ 2 := by
    rw [inv_pow, div_eq_mul_inv, mul_comm]
  constructor
  · have hmul : -(ε⁻¹ ^ 2 * |μ|) ≤ ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) := by
      simpa [mul_neg] using mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε⁻¹ ^ 2)
    have hmv : 0 ≤ Mv / ε ^ 2 := by positivity
    dsimp only [K]
    rw [show (Mv + |μ|) / ε ^ 2 = Mv / ε ^ 2 + ε⁻¹ ^ 2 * |μ| by ring]
    linarith
  · have hmul : ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w s y - μ) ≤ (Mv + |μ|) / ε ^ 2 :=
      (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ε⁻¹ ^ 2)).trans_eq hinv_sq
    dsimp only [K]; linarith

/-- Joint strong measurability of `clampedForcing` for continuous `v₀` and jointly strongly
measurable `w`. -/
lemma stronglyMeasurable_clampedForcing {ε μ K U_max : ℝ} {v₀ : ℝ → ℝ}
    (hv₀_cont : Continuous v₀) {w : ℝ → ℝ → ℝ} (hw : StronglyMeasurable (Function.uncurry w)) :
    StronglyMeasurable (Function.uncurry (clampedForcing ε μ K U_max v₀ w)) := by
  have hI_sm := stronglyMeasurable_intervalIntegral_clamp U_max hw
  have hV_sm : StronglyMeasurable fun p : ℝ × ℝ ↦
      v₀ p.2 * Real.exp (-(ε⁻¹ * (if 0 ≤ p.1 then
        ∫ r' in (0 : ℝ)..p.1, clamp0 U_max (w r' p.2) else 0))) :=
    (hv₀_cont.comp continuous_snd).stronglyMeasurable.mul
      (Real.continuous_exp.comp_stronglyMeasurable ((hI_sm.const_mul ε⁻¹).neg))
  have hc_cont : Continuous (clamp0 U_max) :=
    continuous_const.max (continuous_id.min continuous_const)
  have heq : Function.uncurry (clampedForcing ε μ K U_max v₀ w) = fun p : ℝ × ℝ ↦
      if 0 ≤ p.1 then Real.exp (K * p.1) * (ε⁻¹ ^ 2 * (v₀ p.2 * Real.exp (-(ε⁻¹ *
        (if 0 ≤ p.1 then ∫ r' in (0 : ℝ)..p.1, clamp0 U_max (w r' p.2) else 0))) - μ) + K) *
        clamp0 U_max (w p.1 p.2) else 0 := by
    ext ⟨s, y⟩; split_ifs with hs <;> simp [clampedForcing, clampedNutrient, hs]
  rw [heq]
  refine StronglyMeasurable.ite (measurableSet_le measurable_const measurable_fst) ?_
    stronglyMeasurable_const
  have hexp_sm : StronglyMeasurable fun p : ℝ × ℝ ↦ Real.exp (K * p.1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable
  have hfac_sm : StronglyMeasurable fun p : ℝ × ℝ ↦
      ε⁻¹ ^ 2 * (v₀ p.2 * Real.exp (-(ε⁻¹ * (if 0 ≤ p.1 then
        ∫ r' in (0 : ℝ)..p.1, clamp0 U_max (w r' p.2) else 0))) - μ) + K :=
    ((continuous_sub_right μ |>.comp_stronglyMeasurable hV_sm).const_mul _).add_const K
  exact (hexp_sm.mul hfac_sm).mul (hc_cont.comp_stronglyMeasurable hw)

/-- Nonnegativity and exponential upper bounds for `clampedForcing` on `[0, R] × ℝ`. -/
lemma clampedForcing_bd {ε μ R Mv U_max : ℝ} (hε : 0 < ε) (hU0 : 0 ≤ U_max)
    {v₀ : ℝ → ℝ} (hv₀_nn : ∀ y, 0 ≤ v₀ y) (hv₀_le : ∀ y, v₀ y ≤ Mv)
    (w : ℝ → ℝ → ℝ) {s : ℝ} (hs : s ∈ Icc 0 R) (y : ℝ) :
    let K := (Mv + |μ|) / ε ^ 2 + 1
    0 ≤ clampedForcing ε μ K U_max v₀ w s y ∧
      clampedForcing ε μ K U_max v₀ w s y ≤ Real.exp (K * s) * (2 * K * U_max) ∧
      ‖clampedForcing ε μ K U_max v₀ w s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) := by
  intro K
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hcoef := clampedForcing_coef_bd (μ := μ) (U_max := U_max) hε hv₀_nn hv₀_le w hs.1 y
  have hcl0 : 0 ≤ clamp0 U_max (w s y) := clamp0_nonneg U_max _
  have hclU : clamp0 U_max (w s y) ≤ U_max := clamp0_le hU0 _
  have h0 : 0 ≤ clampedForcing ε μ K U_max v₀ w s y := by
    simp only [clampedForcing, hs.1, ↓reduceIte]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith [hcoef.1])) hcl0
  have hle : clampedForcing ε μ K U_max v₀ w s y ≤ Real.exp (K * s) * (2 * K * U_max) := by
    simp only [clampedForcing, hs.1, ↓reduceIte]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hcoef.2 hclU hcl0 (by positivity)) (Real.exp_pos _).le
  have hMF : ‖clampedForcing ε μ K U_max v₀ w s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) := by
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hKpos.le)) (by positivity))
  exact ⟨h0, hle, hMF⟩

/-- Stability estimate for `clampedNutrient` with respect to initial nutrient variation and
uniform difference in the density argument on `[0, s]`. -/
lemma abs_clampedNutrient_sub_le {ε U_max Mv R : ℝ} (hε : 0 < ε) (hU0 : 0 ≤ U_max)
    {v₀ : ℝ → ℝ} (hv₀_nn : ∀ y, 0 ≤ v₀ y) (hv₀_le : ∀ y, v₀ y ≤ Mv)
    {w₁ w₂ : ℝ → ℝ → ℝ} (hw₁ : StronglyMeasurable (Function.uncurry w₁))
    (hw₂ : StronglyMeasurable (Function.uncurry w₂))
    {s : ℝ} (hs : s ∈ Icc 0 R) {y₁ y₂ : ℝ} {D_v D_I : ℝ}
    (hv_diff : |v₀ y₁ - v₀ y₂| ≤ D_v)
    (hI_diff : ∀ r' ∈ Icc 0 s, |w₁ r' y₁ - w₂ r' y₂| ≤ D_I) (hDI0 : 0 ≤ D_I) :
    |clampedNutrient ε U_max v₀ w₁ s y₁ - clampedNutrient ε U_max v₀ w₂ s y₂| ≤
      D_v + Mv * ε⁻¹ * R * D_I := by
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hI1 := intervalIntegrable_clamp0 hU0 hw₁ y₁ 0 s
  have hI2 := intervalIntegrable_clamp0 hU0 hw₂ y₂ 0 s
  have hA1 : 0 ≤ ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁) :=
    mul_nonneg (inv_nonneg.mpr hε.le)
      (intervalIntegral.integral_nonneg hs.1 fun r' _ ↦ clamp0_nonneg _ _)
  have hA2 : 0 ≤ ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₂ r' y₂) :=
    mul_nonneg (inv_nonneg.mpr hε.le)
      (intervalIntegral.integral_nonneg hs.1 fun r' _ ↦ clamp0_nonneg _ _)
  have hexp_d := abs_exp_neg_sub_exp_neg_le hA1 hA2
  have hI_d : |(∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁)) -
        (∫ r' in (0 : ℝ)..s, clamp0 U_max (w₂ r' y₂))| ≤ R * D_I := by
    rw [← intervalIntegral.integral_sub hI1 hI2, ← Real.norm_eq_abs]
    have hmono : (∫ r' in (0 : ℝ)..s, ‖clamp0 U_max (w₁ r' y₁) - clamp0 U_max (w₂ r' y₂)‖) ≤
        ∫ _ in (0 : ℝ)..s, D_I := by
      refine intervalIntegral.integral_mono_on hs.1 (hI1.sub hI2).norm
        intervalIntegrable_const fun r' hr' ↦ ?_
      rw [Real.norm_eq_abs]
      exact (abs_clamp0_sub_le U_max _ _).trans (hI_diff r' hr')
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans (hmono.trans ?_)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hs.2 hDI0
  have hsplit : clampedNutrient ε U_max v₀ w₁ s y₁ - clampedNutrient ε U_max v₀ w₂ s y₂ =
      (v₀ y₁ - v₀ y₂) * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁))) +
      v₀ y₂ * (Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁))) -
        Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₂ r' y₂)))) := by
    dsimp only [clampedNutrient]; ring
  rw [hsplit]
  have ht1 : |(v₀ y₁ - v₀ y₂) * Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁)))|
      ≤ D_v := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hA1))).trans hv_diff
  have ht2 : |v₀ y₂ * (Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁))) -
      Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₂ r' y₂))))| ≤ Mv * ε⁻¹ * R * D_I := by
    rw [abs_mul, abs_of_nonneg (hv₀_nn y₂)]
    have hexp_d' : |Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁))) -
          Real.exp (-(ε⁻¹ * ∫ r' in (0 : ℝ)..s, clamp0 U_max (w₂ r' y₂)))| ≤
        ε⁻¹ * |(∫ r' in (0 : ℝ)..s, clamp0 U_max (w₁ r' y₁)) -
          (∫ r' in (0 : ℝ)..s, clamp0 U_max (w₂ r' y₂))| := by
      refine hexp_d.trans_eq ?_
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hε)]
    calc v₀ y₂ * |Real.exp (-(ε⁻¹ * _)) - Real.exp (-(ε⁻¹ * _))|
        ≤ Mv * (ε⁻¹ * (R * D_I)) :=
          mul_le_mul (hv₀_le y₂) (hexp_d'.trans (mul_le_mul_of_nonneg_left hI_d
            (inv_nonneg.mpr hε.le))) (abs_nonneg _) hMv0
      _ = Mv * ε⁻¹ * R * D_I := by ring
  exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma slab_picard_step_props {ε μ R Mu Mv U_max : ℝ} (hε : 0 < ε) (hU0 : 0 ≤ U_max)
    {u₀ v₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x) (hu₀_le : ∀ x, u₀ x ≤ Mu)
    (hv₀_cont : Continuous v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv) :
    let K := (Mv + |μ|) / ε ^ 2 + 1
    let step : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun w r x ↦
      if 0 < r then Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w) r x) else u₀ x
    ∀ {w : ℝ → ℝ → ℝ}, StronglyMeasurable (Function.uncurry w) →
      StronglyMeasurable (Function.uncurry (step w)) ∧
      (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ step w r x ∧ step w r x ≤ Mu + 2 * U_max) := by
  intro K step w hw
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ Mu := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_nn y)]; exact hu₀_le y
  have hF_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
    hv₀_cont hw
  have hF_bd : ∀ s ∈ Icc 0 R, ∀ y, 0 ≤ clampedForcing ε μ K U_max v₀ w s y ∧
      clampedForcing ε μ K U_max v₀ w s y ≤ Real.exp (K * s) * (2 * K * U_max) ∧
      ‖clampedForcing ε μ K U_max v₀ w s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) :=
    fun s hs y ↦ clampedForcing_bd hε hU0 hv₀_nn hv₀_le w hs y
  have hcp_sm : StronglyMeasurable fun p : ℝ × ℝ ↦ heatCauchyPotential u₀ p.1 p.2 :=
    (continuous_heatCauchyPotential hu₀_cont hu₀_norm).stronglyMeasurable
  have hduh_sm := stronglyMeasurable_heatDuhamelPotential_pos hF_sm
  have hst_sm : StronglyMeasurable (Function.uncurry (step w)) := by
    have heq : Function.uncurry (step w) = fun p : ℝ × ℝ ↦
        if 0 < p.1 then Real.exp (-K * p.1) * (heatCauchyPotential u₀ p.1 p.2 +
          (if 0 < p.1 then heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w) p.1 p.2 else 0))
        else u₀ p.2 := by
      ext ⟨r, x⟩; split_ifs with hr <;> simp [step, hr]
    rw [heq]
    refine StronglyMeasurable.ite (measurableSet_lt measurable_const measurable_fst) ?_
      (hu₀_cont.comp continuous_snd).stronglyMeasurable
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).stronglyMeasurable).mul
      (hcp_sm.add hduh_sm)
  refine ⟨hst_sm, fun r hr x ↦ ?_⟩
  dsimp only [step]
  split_ifs with hrpos
  · have hcp0 : 0 ≤ heatCauchyPotential u₀ r x := by
      rw [heatCauchyPotential_def]
      exact integral_nonneg fun z ↦ mul_nonneg (heatKernel_pos one_pos z).le (hu₀_nn _)
    have hcpM : heatCauchyPotential u₀ r x ≤ Mu := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hu₀_norm r x)
    have hF_int := intervalIntegrable_heatKernel_convolution hF_sm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
        (hF_bd s ⟨hs.1.le, hs.2.le.trans hr.2⟩ y).2.2) hrpos x
    have hduh0 : 0 ≤ heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w) r x := by
      rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le hrpos.le]
      refine setIntegral_nonneg_of_ae_restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff])] with s hs hne
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      exact integral_nonneg fun z ↦ mul_nonneg
        (heatKernel_pos (sub_pos.mpr (lt_of_le_of_ne hs.2 hne)) z).le
        (hF_bd s ⟨hs.1.le, hs.2.trans hr.2⟩ _).1
    have hduhM : heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w) r x ≤
        2 * U_max * (Real.exp (K * r) - 1) := by
      have hftc : (∫ s in (0 : ℝ)..r, Real.exp (K * s) * (2 * K * U_max)) =
          2 * U_max * (Real.exp (K * r) - 1) := by
        have hd : ∀ s ∈ uIcc (0 : ℝ) r,
            HasDerivAt (fun s' ↦ 2 * U_max * Real.exp (K * s'))
              (Real.exp (K * s) * (2 * K * U_max)) s := fun s _ ↦ by
          refine (((hasDerivAt_id s).const_mul K).exp.const_mul (2 * U_max)).congr_deriv ?_
          simp only [id_eq]; ring
        simpa [mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (Continuous.intervalIntegrable (by fun_prop) 0 r)
      rw [heatDuhamelPotential_def, ← hftc, intervalIntegral.integral_of_le hrpos.le,
        intervalIntegral.integral_of_le hrpos.le]
      refine setIntegral_mono_ae_restrict ((intervalIntegrable_iff_integrableOn_Ioc_of_le
        hrpos.le).mp hF_int) ((Continuous.intervalIntegrable (by fun_prop) 0 r).1) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff])] with s hs hne
      have hrs : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
      have hnorm := norm_heatKernel_convolution_le (E := ℝ) (F := ℝ)
        (g := clampedForcing ε μ K U_max v₀ w s) (M := Real.exp (K * s) * (2 * K * U_max)) hrs
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hF_bd s ⟨hs.1.le, hs.2.trans hr.2⟩ y).1]
          exact (hF_bd s ⟨hs.1.le, hs.2.trans hr.2⟩ y).2.1) x
      exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hnorm)
    refine ⟨mul_nonneg (Real.exp_pos _).le (add_nonneg hcp0 hduh0), ?_⟩
    have hexp_le1 : Real.exp (-K * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hKpos.le) hrpos.le)
    have hduh_bd : Real.exp (-K * r) * (2 * U_max * (Real.exp (K * r) - 1)) ≤ 2 * U_max := by
      rw [show Real.exp (-K * r) * (2 * U_max * (Real.exp (K * r) - 1)) =
        2 * U_max * (1 - Real.exp (-K * r)) by
          rw [mul_left_comm, mul_sub, mul_one, ← Real.exp_add]; simp]
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.exp_pos (-K * r)])
    calc Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
            heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w) r x)
        ≤ Real.exp (-K * r) * (Mu + 2 * U_max * (Real.exp (K * r) - 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hcpM hduhM) (Real.exp_pos _).le
      _ = Real.exp (-K * r) * Mu + Real.exp (-K * r) * (2 * U_max * (Real.exp (K * r) - 1)) := by
          ring
      _ ≤ 1 * Mu + 2 * U_max := add_le_add (mul_le_mul_of_nonneg_right hexp_le1 hMu0) hduh_bd
      _ = Mu + 2 * U_max := by ring
  · exact ⟨hu₀_nn x, (hu₀_le x).trans (by linarith)⟩

private lemma slab_picard_contraction_step {ε μ R Mv U_max B₀ : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (hU0 : 0 ≤ U_max) (hB₀0 : 0 ≤ B₀) {v₀ : ℝ → ℝ} (hv₀_cont : Continuous v₀)
    (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv) {w₁ w₂ : ℝ → ℝ → ℝ}
    (hw₁ : StronglyMeasurable (Function.uncurry w₁))
    (hw₂ : StronglyMeasurable (Function.uncurry w₂)) (n : ℕ)
    (hih : ∀ r ∈ Icc 0 R, ∀ x,
      |w₁ r x - w₂ r x| ≤
        B₀ * ((2 * ((Mv + |μ|) / ε ^ 2 + 1) + ε⁻¹ ^ 3 * Mv * R * U_max + 1) * r) ^ n /
          (n.factorial : ℝ)) :
    let K := (Mv + |μ|) / ε ^ 2 + 1
    let L_p := 2 * K + ε⁻¹ ^ 3 * Mv * R * U_max + 1
    ∀ r ∈ Icc 0 R, ∀ x,
      Real.exp (-K * r) *
        |heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w₁) r x -
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w₂) r x| ≤
        B₀ * (L_p * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  intro K L_p r hr x
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hKpos : 0 < K := by dsimp only [K]; positivity
  have hL_p_pos : 0 < L_p := by dsimp only [L_p, K]; positivity
  rcases hr.1.eq_or_lt with rfl | hrpos
  · simp [heatDuhamelPotential_zero]
  have hF1_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
    hv₀_cont hw₁
  have hF2_sm := stronglyMeasurable_clampedForcing (ε := ε) (μ := μ) (K := K) (U_max := U_max)
    hv₀_cont hw₂
  have hF1_bd : ∀ (s : ℝ) (_ : s ∈ Icc 0 R) (y : ℝ),
      0 ≤ clampedForcing ε μ K U_max v₀ w₁ s y ∧
        clampedForcing ε μ K U_max v₀ w₁ s y ≤ Real.exp (K * s) * (2 * K * U_max) ∧
        ‖clampedForcing ε μ K U_max v₀ w₁ s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) :=
    fun s hs y ↦ clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le w₁ hs y
  have hF2_bd : ∀ (s : ℝ) (_ : s ∈ Icc 0 R) (y : ℝ),
      0 ≤ clampedForcing ε μ K U_max v₀ w₂ s y ∧
        clampedForcing ε μ K U_max v₀ w₂ s y ≤ Real.exp (K * s) * (2 * K * U_max) ∧
        ‖clampedForcing ε μ K U_max v₀ w₂ s y‖ ≤ Real.exp (K * R) * (2 * K * U_max) :=
    fun s hs y ↦ clampedForcing_bd (μ := μ) (R := R) hε hU0 hv₀_nn hv₀_le w₂ hs y
  have hInt1 := intervalIntegrable_heatKernel_convolution hF1_sm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
      (hF1_bd s ⟨hs.1.le, hs.2.le.trans hr.2⟩ y).2.2) hrpos x
  have hInt2 := intervalIntegrable_heatKernel_convolution hF2_sm
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
      (hF2_bd s ⟨hs.1.le, hs.2.le.trans hr.2⟩ y).2.2) hrpos x
  have hbound_int : (∫ s in (0 : ℝ)..r, L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ))) =
      B₀ * (L_p * r) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    have hfac : ∀ s : ℝ, L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) =
        B₀ * (L_p * ((L_p * s) ^ n / (n.factorial : ℝ))) := fun s ↦ by ring
    rw [intervalIntegral.integral_congr (fun s _ ↦ hfac s), intervalIntegral.integral_const_mul,
      integral_pow_div_factorial' hL_p_pos.ne' n r, mul_div_assoc]
  rw [heatDuhamelPotential_def, heatDuhamelPotential_def,
    ← intervalIntegral.integral_sub hInt1 hInt2, ← Real.norm_eq_abs, ← hbound_int,
    ← Real.norm_of_nonneg (Real.exp_pos (-K * r)).le, ← norm_smul, smul_eq_mul,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.norm_integral_le_integral_norm hrpos.le).trans ?_
  rw [intervalIntegral.integral_of_le hrpos.le, intervalIntegral.integral_of_le hrpos.le]
  refine setIntegral_mono_ae_restrict (((hInt1.sub hInt2).const_mul _).norm.1)
    ((Continuous.intervalIntegrable (by fun_prop) 0 r).1) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff])] with s hs hne
  have hrs : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
  have hsR : s ∈ Icc 0 R := ⟨hs.1.le, hs.2.trans hr.2⟩
  have hLs0 : 0 ≤ L_p * s := mul_nonneg hL_p_pos.le hsR.1
  have hterm0 : 0 ≤ B₀ * (L_p * s) ^ n / (n.factorial : ℝ) := by positivity
  have hdiff_F : ∀ y, |clampedForcing ε μ K U_max v₀ w₁ s y -
        clampedForcing ε μ K U_max v₀ w₂ s y| ≤
      Real.exp (K * s) * (L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ))) := fun y ↦ by
    have hV_diff := abs_clampedNutrient_sub_le (w₁ := w₁) (w₂ := w₂) hε hU0 hv₀_nn hv₀_le hw₁ hw₂
      hsR (y₁ := y) (y₂ := y) (D_v := 0) (D_I := B₀ * (L_p * s) ^ n / (n.factorial : ℝ))
      (by simp) (fun r' hr' ↦ (hih r' ⟨hr'.1, hr'.2.trans hsR.2⟩ y).trans (by
        have hr'0 : 0 ≤ L_p * r' := mul_nonneg hL_p_pos.le hr'.1
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr'0 (mul_le_mul_of_nonneg_left hr'.2 hL_p_pos.le) n) hB₀0)
          (Nat.cast_nonneg _))) hterm0
    rw [zero_add] at hV_diff
    simp only [clampedForcing, hs.1.le, ↓reduceIte]
    have hsplit : Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y - μ) + K) *
          clamp0 U_max (w₁ s y) -
        Real.exp (K * s) * (ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₂ s y - μ) + K) *
          clamp0 U_max (w₂ s y) =
        Real.exp (K * s) * ((ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y - μ) + K) *
            (clamp0 U_max (w₁ s y) - clamp0 U_max (w₂ s y)) +
          ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y - clampedNutrient ε U_max v₀ w₂ s y) *
            clamp0 U_max (w₂ s y)) := by ring
    rw [hsplit, abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hc1 := clampedForcing_coef_bd (μ := μ) (U_max := U_max) hε hv₀_nn hv₀_le w₁ hs.1.le y
    have hterm1 : |(ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y - μ) + K) *
        (clamp0 U_max (w₁ s y) - clamp0 U_max (w₂ s y))| ≤
        2 * K * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hc1.1])]
      exact mul_le_mul hc1.2 ((abs_clamp0_sub_le U_max _ _).trans (hih s hsR y))
        (abs_nonneg _) (by positivity)
    have hterm2 : |ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y -
          clampedNutrient ε U_max v₀ w₂ s y) * clamp0 U_max (w₂ s y)| ≤
        ε⁻¹ ^ 3 * Mv * R * U_max * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε⁻¹ ^ 2),
        abs_of_nonneg (clamp0_nonneg U_max _)]
      calc ε⁻¹ ^ 2 * |clampedNutrient ε U_max v₀ w₁ s y - clampedNutrient ε U_max v₀ w₂ s y| *
            clamp0 U_max (w₂ s y)
          ≤ ε⁻¹ ^ 2 * (Mv * ε⁻¹ * R * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ))) * U_max :=
            mul_le_mul (mul_le_mul_of_nonneg_left hV_diff (by positivity))
              (clamp0_le hU0 _) (clamp0_nonneg U_max _) (by positivity)
        _ = ε⁻¹ ^ 3 * Mv * R * U_max * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) := by ring
    calc |(ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y - μ) + K) *
            (clamp0 U_max (w₁ s y) - clamp0 U_max (w₂ s y)) +
          ε⁻¹ ^ 2 * (clampedNutrient ε U_max v₀ w₁ s y - clampedNutrient ε U_max v₀ w₂ s y) *
            clamp0 U_max (w₂ s y)|
        ≤ 2 * K * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) +
            ε⁻¹ ^ 3 * Mv * R * U_max * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) :=
          (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
      _ ≤ L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) := by dsimp only [L_p]; nlinarith
  have hdiff_conv : (heatKernel (r - s) ⋆ clampedForcing ε μ K U_max v₀ w₁ s) x -
      (heatKernel (r - s) ⋆ clampedForcing ε μ K U_max v₀ w₂ s) x =
      (heatKernel (r - s) ⋆ fun y ↦ clampedForcing ε μ K U_max v₀ w₁ s y -
        clampedForcing ε μ K U_max v₀ w₂ s y) x := by
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have hi : ∀ {w : ℝ → ℝ → ℝ}, StronglyMeasurable (Function.uncurry w) →
        (∀ y, ‖clampedForcing ε μ K U_max v₀ w s y‖ ≤ Real.exp (K * R) * (2 * K * U_max)) →
        Integrable (fun z ↦ heatKernel (r - s) z * clampedForcing ε μ K U_max v₀ w s (x - z)) :=
      fun hw hwb ↦ convolutionExists_of_integrable_of_ae_norm_le (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_heatKernel hrs)
        (((stronglyMeasurable_clampedForcing hv₀_cont hw).comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
        (ae_of_all _ hwb) x
    rw [← integral_sub (hi hw₁ (fun y ↦ (hF1_bd s hsR y).2.2))
      (hi hw₂ (fun y ↦ (hF2_bd s hsR y).2.2))]
    congr 1; ext z; ring
  rw [hdiff_conv, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnb := norm_heatKernel_convolution_le (E := ℝ) (F := ℝ)
    (g := fun y ↦ clampedForcing ε μ K U_max v₀ w₁ s y - clampedForcing ε μ K U_max v₀ w₂ s y)
    (M := Real.exp (K * s) * (L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)))) hrs
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hdiff_F y) x
  calc Real.exp (-K * r) * ‖(heatKernel (r - s) ⋆ _) x‖
      ≤ Real.exp (-K * (r - s)) * (L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ))) :=
        (mul_le_mul_of_nonneg_left hnb (Real.exp_pos _).le).trans_eq
          (by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring)
    _ ≤ L_p * (B₀ * (L_p * s) ^ n / (n.factorial : ℝ)) :=
        mul_le_of_le_one_left (mul_nonneg hL_p_pos.le hterm0)
          (Real.exp_le_one_iff.mpr (by nlinarith [hrs]))

/-- Existence of a bounded, jointly strongly measurable fixed point of the clamped shifted-Duhamel
operator on `[0, ε * T] × ℝ` via Picard iteration. -/
lemma exists_slab_duhamel_limit {T ε μ Mu Mv : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} (hu₀_cont : Continuous u₀) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_le : ∀ x, u₀ x ≤ Mu) (hv₀_cont : Continuous v₀) (hv₀_nn : ∀ x, 0 ≤ v₀ x)
    (hv₀_le : ∀ x, v₀ x ≤ Mv) :
    let R := ε * T
    let U_max := Mu * Real.exp (max (Mv - μ) 0 * T / ε) + 1
    let K := (Mv + |μ|) / ε ^ 2 + 1
    ∃ ũ : ℝ → ℝ → ℝ, StronglyMeasurable (Function.uncurry ũ) ∧
      (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ ũ r x ∧ ũ r x ≤ Mu + 2 * U_max) ∧
      (∀ x, ũ 0 x = u₀ x) ∧
      (∀ r ∈ Ioc 0 R, ∀ x, ũ r x = Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
        heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) := by
  intro R U_max K
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  have hMv0 : 0 ≤ Mv := (hv₀_nn 0).trans (hv₀_le 0)
  have hR : 0 < R := mul_pos hε hT
  have hU0 : 0 ≤ U_max := by dsimp only [U_max]; positivity
  set M_F : ℝ := Real.exp (K * R) * (2 * K * U_max)
  let step : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ := fun w r x ↦
    if 0 < r then Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
      heatDuhamelPotential (clampedForcing ε μ K U_max v₀ w) r x) else u₀ x
  let uSeq : ℕ → ℝ → ℝ → ℝ := Nat.rec (fun _ _ ↦ 0) (fun _ w ↦ step w)
  have hmem : ∀ n, StronglyMeasurable (Function.uncurry (uSeq n)) ∧
      (∀ r ∈ Icc 0 R, ∀ x, 0 ≤ uSeq n r x ∧ uSeq n r x ≤ Mu + 2 * U_max) := by
    intro n
    induction n with
    | zero => exact ⟨stronglyMeasurable_const, fun _ _ _ ↦ ⟨le_rfl, by positivity⟩⟩
    | succ n ih =>
      exact slab_picard_step_props (μ := μ) (R := R) (Mu := Mu) (Mv := Mv) hε hU0 hu₀_cont
        hu₀_nn hu₀_le hv₀_cont hv₀_nn hv₀_le ih.1
  set B₀ : ℝ := Mu + 2 * U_max
  have hB₀0 : 0 ≤ B₀ := by positivity
  set L_p : ℝ := 2 * K + ε⁻¹ ^ 3 * Mv * R * U_max + 1
  have hdiff_bd : ∀ n, ∀ r ∈ Icc 0 R, ∀ x,
      |uSeq (n + 1) r x - uSeq n r x| ≤ B₀ * (L_p * r) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro r hr x; have h1 := (hmem 1).2 r hr x
      have h0 : uSeq 0 r x = 0 := rfl
      rw [zero_add, h0, sub_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
        abs_of_nonneg h1.1]
      exact h1.2
    | succ n ih =>
      intro r hr x
      rcases hr.1.eq_or_lt with rfl | hrpos
      · simp [uSeq, step]
      have hsub : uSeq (n + 2) r x - uSeq (n + 1) r x = Real.exp (-K * r) *
          (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ (uSeq (n + 1))) r x -
            heatDuhamelPotential (clampedForcing ε μ K U_max v₀ (uSeq n)) r x) := by
        simp only [uSeq, step, hrpos, ↓reduceIte]; ring
      rw [hsub, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact slab_picard_contraction_step hε hR.le hU0 hB₀0 hv₀_cont hv₀_nn hv₀_le
        (hmem (n + 1)).1 (hmem n).1 n ih r hr x
  let ũ : ℝ → ℝ → ℝ := fun r x ↦
    if r ∈ Icc 0 R then limUnder atTop fun n ↦ uSeq n r x else 0
  have htend : ∀ r ∈ Icc 0 R, ∀ x, Tendsto (fun n ↦ uSeq n r x) atTop (𝓝 (ũ r x)) :=
    fun r hr x ↦ by
      have hc : CauchySeq fun n ↦ uSeq n r x := cauchySeq_of_summable_dist <|
        Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
          (fun n ↦ by simpa [Real.dist_eq, abs_sub_comm] using hdiff_bd n r hr x)
          ((Real.summable_pow_div_factorial (L_p * r)).mul_left B₀ |>.congr fun n ↦ by ring)
      have hũ_eq : ũ r x = limUnder atTop fun n ↦ uSeq n r x := by
        simp only [ũ, ite_eq_left hr]
      rw [hũ_eq]
      exact hc.tendsto_limUnder
  have hũ_sm : StronglyMeasurable (Function.uncurry ũ) := by
    let uSeq' : ℕ → ℝ → ℝ → ℝ := fun n r x ↦ if r ∈ Icc 0 R then uSeq n r x else 0
    have hsm' : ∀ n, StronglyMeasurable (Function.uncurry (uSeq' n)) := fun n ↦
      (hmem n).1.ite (measurableSet_Icc.preimage measurable_fst) stronglyMeasurable_const
    refine stronglyMeasurable_of_tendsto atTop hsm' (tendsto_pi_nhds.mpr fun ⟨r, x⟩ ↦ ?_)
    by_cases hr : r ∈ Icc 0 R
    · have heq : (fun i ↦ Function.uncurry (uSeq' i) (r, x)) = fun i ↦ uSeq i r x :=
        funext fun i ↦ by simp only [Function.uncurry_apply_pair, uSeq', ite_eq_left hr]
      rw [heq]
      exact htend r hr x
    · have heq : (fun i ↦ Function.uncurry (uSeq' i) (r, x)) = fun _ ↦ (0 : ℝ) :=
        funext fun i ↦ by simp only [Function.uncurry_apply_pair, uSeq', ite_eq_right hr]
      have hũ0 : Function.uncurry ũ (r, x) = 0 := by
        simp only [Function.uncurry_apply_pair, ũ, ite_eq_right hr]
      rw [heq, hũ0]
      exact tendsto_const_nhds
  refine ⟨ũ, hũ_sm, fun r hr x ↦ ⟨ge_of_tendsto (htend r hr x) (Eventually.of_forall fun n ↦
      (hmem n).2 r hr x |>.1), le_of_tendsto (htend r hr x) (Eventually.of_forall fun n ↦
      (hmem n).2 r hr x |>.2)⟩, fun x ↦ ?_, fun r hr x ↦ ?_⟩
  · have hconst : ∀ n, uSeq (n + 1) 0 x = u₀ x := fun n ↦ by simp [uSeq, step]
    exact tendsto_nhds_unique ((htend 0 ⟨le_rfl, hR.le⟩ x).comp (tendsto_add_atTop_nat 1))
      (by simp only [Function.comp_def, hconst]; exact tendsto_const_nhds)
  · have hV_lim : ∀ s ∈ Ioc 0 r, ∀ y, Tendsto (fun n ↦ clampedNutrient ε U_max v₀ (uSeq n) s y)
        atTop (𝓝 (clampedNutrient ε U_max v₀ ũ s y)) := fun s hs y ↦ by
      have hI_lim : Tendsto (fun n ↦ ∫ r' in (0 : ℝ)..s, clamp0 U_max (uSeq n r' y)) atTop
          (𝓝 (∫ r' in (0 : ℝ)..s, clamp0 U_max (ũ r' y))) := by
        simp_rw [intervalIntegral.integral_of_le hs.1.le]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ U_max)
          (fun n ↦ (intervalIntegrable_clamp0 hU0 (hmem n).1 y 0 s).1.aestronglyMeasurable)
          (integrableOn_const (by simp : volume (Ioc (0 : ℝ) s) ≠ ⊤))
          (fun n ↦ ae_of_all _ fun r' ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (clamp0_nonneg U_max _)]
            exact clamp0_le hU0 _)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r' hr' ↦ by
            have hc : Continuous (clamp0 U_max) :=
              continuous_const.max (continuous_id.min continuous_const)
            exact (hc.tendsto _).comp (htend r' ⟨hr'.1.le, hr'.2.trans hs.2 |>.trans hr.2⟩ y))
      exact tendsto_const_nhds.mul
        ((Real.continuous_exp.tendsto _).comp (hI_lim.const_mul ε⁻¹).neg)
    have hF_lim : ∀ s ∈ Ioc 0 r, ∀ y,
        Tendsto (fun n ↦ clampedForcing ε μ K U_max v₀ (uSeq n) s y) atTop
          (𝓝 (clampedForcing ε μ K U_max v₀ ũ s y)) := fun s hs y ↦ by
      simp only [clampedForcing, hs.1.le, ↓reduceIte]
      have hc : Continuous (clamp0 U_max) :=
        continuous_const.max (continuous_id.min continuous_const)
      exact (tendsto_const_nhds.mul
        ((((hV_lim s hs y).sub tendsto_const_nhds).const_mul (ε⁻¹ ^ 2)).add
          tendsto_const_nhds)).mul ((hc.tendsto _).comp (htend s ⟨hs.1.le, hs.2.trans hr.2⟩ y))
    have hduh_lim : Tendsto (fun n ↦
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ (uSeq n)) r x) atTop
        (𝓝 (heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x)) := by
      simp_rw [heatDuhamelPotential_def, intervalIntegral.integral_of_le hr.1.le]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_F)
        (fun n ↦ ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mp
          (intervalIntegrable_heatKernel_convolution (stronglyMeasurable_clampedForcing hv₀_cont
            (hmem n).1) (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ae_of_all _ fun y ↦
              (clampedForcing_bd hε hU0 hv₀_nn hv₀_le (uSeq n) ⟨hs.1.le, hs.2.le.trans hr.2⟩
                y).2.2) hr.1 x)).aestronglyMeasurable)
        (integrableOn_const (by simp : volume (Ioc (0 : ℝ) r) ≠ ⊤))
        (fun n ↦ ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff])] with s hs hne
        exact norm_heatKernel_convolution_le (sub_pos.mpr (lt_of_le_of_ne hs.2 hne))
          (ae_of_all _ fun y ↦ (clampedForcing_bd hε hU0 hv₀_nn hv₀_le (uSeq n)
            ⟨hs.1.le, hs.2.trans hr.2⟩ y).2.2) x
      · filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ r by simp [ae_iff])] with s hs hne
        have hrs : 0 < r - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
        simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        refine tendsto_integral_of_dominated_convergence
          (fun z ↦ heatKernel (r - s) z * M_F)
          (fun n ↦
            ((contDiff_heatKernel (E := ℝ) (k := 0) (r - s)).continuous.aestronglyMeasurable).mul
              (((stronglyMeasurable_clampedForcing hv₀_cont (hmem n).1).comp_measurable
                (measurable_const.prodMk
                  (measurable_const.sub measurable_id))).aestronglyMeasurable))
          ((integrable_heatKernel hrs).mul_const M_F)
          (fun n ↦ ae_of_all _ fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (heatKernel_pos hrs z).le]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using (clampedForcing_bd hε hU0 hv₀_nn hv₀_le (uSeq n)
                ⟨hs.1.le, hs.2.trans hr.2⟩ (x - z)).2.2) (heatKernel_pos hrs z).le)
          (ae_of_all _ fun z ↦ tendsto_const_nhds.mul (hF_lim s hs (x - z)))
    have hstep_lim : Tendsto (fun n ↦ uSeq (n + 1) r x) atTop
        (𝓝 (Real.exp (-K * r) * (heatCauchyPotential u₀ r x +
          heatDuhamelPotential (clampedForcing ε μ K U_max v₀ ũ) r x))) := by
      simpa [uSeq, step, hr.1] using
        ((tendsto_const_nhds (x := heatCauchyPotential u₀ r x)).add hduh_lim).const_mul
          (Real.exp (-K * r))
    exact tendsto_nhds_unique ((htend r (Ioc_subset_Icc_self hr) x).comp (tendsto_add_atTop_nat 1))
      hstep_lim


end

end Papers.arxiv_2209_00100
