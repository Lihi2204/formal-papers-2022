module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xh. Z. Krasniqi, P. Kórus, B. Szal,
   "Approximation by double second type delayed arithmetic mean of periodic functions in
   $H_{p}^{(\omega, \omega)}$ space", arXiv:2203.01989, https://arxiv.org/abs/2203.01989.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01989.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Torus Integration, Generalized Minkowski Inequality, and Space Inclusions

This module establishes the measure-theoretic foundations and function-space inclusions for
`arXiv:2203.01989`:

1. **Torus Integration and Supremum Norm Bridge**: equivalence between integrability/integration on
   `T2` with normalized Haar measure `haarT2` and Lebesgue integration on `(-π, π] × (-π, π]`,
   periodicity of translation differences, and equality `lpNorm2D f ⊤ = supNorm2D f` for continuous
   `f`.
2. **Generalized Minkowski Inequality (`le1`)**: 1D and 2D interval-integral Minkowski inequalities
   on `L^p(T2)` for `1 ≤ p ≤ ∞`.
3. **Generalized Hölder and Lipschitz Space Inclusions**: norm comparison under bounded modulus
   ratios and exponent monotonicity `Lip(α, β, p) ⊆ Lip(γ, δ, p)`.

## Main declarations

* `integrable_haarT2_iff`, `integral_haarT2_eq_intervalIntegral`, `shiftDiff2D_periodic_left`,
  `shiftDiff2D_periodic_right`, `lpNorm2D_shiftDiff2D_le`, `lpNorm2D_top_eq_supNorm2D`: Haar
  measure integration on `T2` and identification of `L^∞` and uniform norms for continuous
  functions.
* `ae_intervalIntegrable_T2`, `minkowski_intervalIntegral_T2`, `minkowski_integral_T2`:
  generalized Minkowski inequality (`le1`).
* `holderModulusNorm_le_of_ratio_bdd`, `inLipExp_mono`: generalized Hölder norm comparison and
  Lipschitz exponent inclusion.

## Source correspondence

Corresponds to Section 2 (lines 134–197) and Lemma 1 (`le1`, lines 369–382) of
`arXiv:2203.01989`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2203_01989

open scoped Papers.arxiv_2203_01989

/-! ### 1. Torus Integration Bridge and `L^∞` Norm of Continuous Functions -/

private noncomputable def equivIocPi :
    Ioc (-Real.pi) Real.pi ≃ᵐ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, ⟨x.2.1, by linarith [x.2.2]⟩⟩
      invFun := fun x ↦ ⟨x.1, ⟨x.2.1, by linarith [x.2.2]⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_subtype_coe.subtype_mk
  measurable_invFun := measurable_subtype_coe.subtype_mk

private noncomputable def equivIocT2 :
    (Ioc (-Real.pi) Real.pi × Ioc (-Real.pi) Real.pi) ≃ᵐ T2 :=
  let e : Ioc (-Real.pi) Real.pi ≃ᵐ AddCircle (2 * Real.pi) :=
    equivIocPi.trans (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).symm
  e.prodCongr e

private lemma equivIocT2_apply
    (p : Ioc (-Real.pi) Real.pi × Ioc (-Real.pi) Real.pi) :
    equivIocT2 p = mkT2 p.1.1 p.2.1 := by
  rw [mkT2_def]
  rfl

private lemma isFiniteMeasure_comap_subtype {s : Set ℝ} (hs : MeasurableSet s)
    (hfin : volume s ≠ ⊤) :
    IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) : Measure s) := by
  refine ⟨?_⟩
  rw [(MeasurableEmbedding.subtype_coe hs).comap_apply, Set.image_univ, Subtype.range_coe]
  exact hfin.lt_top

private lemma measurePreserving_equivIocT2 :
    MeasurePreserving equivIocT2
      ((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume))
      (volume.prod volume) := by
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hfin : volume (Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Ioc (-Real.pi) Real.pi)) :=
    isFiniteMeasure_comap_subtype measurableSet_Ioc hfin
  have hfin' : volume (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) ≠ ⊤ := by
    rw [hpi]; exact hfin
  have : IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi))) :=
    isFiniteMeasure_comap_subtype measurableSet_Ioc hfin'
  have h1 : MeasurePreserving
      (equivIocPi.trans (AddCircle.measurableEquivIoc (2 * Real.pi) (-Real.pi)).symm)
      (Measure.comap Subtype.val volume) volume := by
    refine MeasurePreserving.trans ?_ (AddCircle.measurePreserving_equivIoc (2 * Real.pi)).symm
    have hmap : Measure.map equivIocPi
        (Measure.comap Subtype.val volume) = Measure.comap Subtype.val volume := by
      have hemb1 := MeasurableEmbedding.subtype_coe
        (measurableSet_Ioc : MeasurableSet (Ioc (-Real.pi) Real.pi))
      have hemb2 := MeasurableEmbedding.subtype_coe
        (measurableSet_Ioc : MeasurableSet (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)))
      refine hemb2.map_injective ?_
      rw [Measure.map_map hemb2.measurable equivIocPi.measurable,
        map_comap_subtype_coe measurableSet_Ioc]
      have hcomp : (Subtype.val : Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) → ℝ) ∘
          ⇑equivIocPi = (Subtype.val : Ioc (-Real.pi) Real.pi → ℝ) := rfl
      rw [hcomp, map_comap_subtype_coe measurableSet_Ioc, hpi]
    exact ⟨equivIocPi.measurable, hmap⟩
  exact h1.prod h1

private lemma volume_T2_eq_smul_haarT2 :
    (volume : Measure T2) = ENNReal.ofReal ((2 * Real.pi) ^ 2) • haarT2 := by
  have hv : (volume : Measure T2) =
      (volume : Measure (AddCircle (2 * Real.pi))).prod
        (volume : Measure (AddCircle (2 * Real.pi))) := rfl
  rw [hv, haarT2_def, AddCircle.volume_eq_smul_haarAddCircle, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul Real.two_pi_pos.le, sq]

private lemma haarT2_eq_smul_volume :
    haarT2 = (ENNReal.ofReal ((2 * Real.pi) ^ 2))⁻¹ • (volume : Measure T2) := by
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((2 * Real.pi) ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos Real.two_pi_pos)
  rw [volume_T2_eq_smul_haarT2, smul_smul,
    ENNReal.inv_mul_cancel hpos.ne' ENNReal.ofReal_ne_top, one_smul]

private lemma integrableOn_Ioc_prod_iff {g : ℝ × ℝ → ℝ} {s t : Set ℝ}
    (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hfin_s : volume s ≠ ⊤) (hfin_t : volume t ≠ ⊤) :
    IntegrableOn g (s ×ˢ t) ↔
      Integrable (fun p : s × t ↦ g (p.1.1, p.2.1))
        ((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume)) := by
  have : IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) : Measure s) :=
    isFiniteMeasure_comap_subtype hs hfin_s
  have : IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) : Measure t) :=
    isFiniteMeasure_comap_subtype ht hfin_t
  have hemb : MeasurableEmbedding (fun p : s × t ↦ (p.1.1, p.2.1)) :=
    (MeasurableEmbedding.subtype_coe hs).prodMap (MeasurableEmbedding.subtype_coe ht)
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hmap : Measure.map (fun p : s × t ↦ (p.1.1, p.2.1))
      ((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume)) =
      (volume : Measure (ℝ × ℝ)).restrict (s ×ˢ t) := by
    rw [hvol2, ← Measure.prod_restrict, ← map_comap_subtype_coe hs, ← map_comap_subtype_coe ht,
      Measure.map_prod_map _ _ (MeasurableEmbedding.subtype_coe hs).measurable
        (MeasurableEmbedding.subtype_coe ht).measurable]
    rfl
  rw [IntegrableOn, ← hmap, hemb.integrable_map_iff]
  rfl

/-- A function `f : T2 → ℝ` is `haarT2`-integrable if and only if `(u, v) ↦ f (mkT2 u v)` is
integrable on `(-π, π] × (-π, π]`. -/
theorem integrable_haarT2_iff {f : T2 → ℝ} :
    Integrable f haarT2 ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2))
        (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi) := by
  have hfin : volume (Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hmp := measurePreserving_equivIocT2
  have hvol : (volume : Measure T2) = volume.prod volume := rfl
  rw [haarT2_eq_smul_volume,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos Real.two_pi_pos)).ne'),
    hvol, ← hmp.integrable_comp_emb equivIocT2.measurableEmbedding]
  have hfun : (f ∘ ⇑equivIocT2) =
      fun p : Ioc (-Real.pi) Real.pi × Ioc (-Real.pi) Real.pi ↦ f (mkT2 p.1.1 p.2.1) := by
    ext p; simp only [Function.comp_def, equivIocT2_apply]
  rw [hfun]
  exact (integrableOn_Ioc_prod_iff (g := fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2))
    measurableSet_Ioc measurableSet_Ioc hfin hfin).symm

/-- The integral over `T2` with normalized Haar measure equals `(2π)⁻² ∫_{-π}^{π} ∫_{-π}^{π}`. -/
theorem integral_haarT2_eq_intervalIntegral {f : T2 → ℝ} (hf : Integrable f haarT2) :
    ∫ z, f z ∂haarT2 =
      (1 / (2 * Real.pi) ^ 2) *
        ∫ u in (-Real.pi)..Real.pi, ∫ v in (-Real.pi)..Real.pi, f (mkT2 u v) := by
  have hfin : volume (Ioc (-Real.pi) Real.pi) ≠ ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have : IsFiniteMeasure (Measure.comap Subtype.val (volume : Measure ℝ) :
      Measure (Ioc (-Real.pi) Real.pi)) :=
    isFiniteMeasure_comap_subtype measurableSet_Ioc hfin
  have hmp := measurePreserving_equivIocT2
  have hvol : (volume : Measure T2) = volume.prod volume := rfl
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hIntOn : IntegrableOn (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2))
      (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi) :=
    integrable_haarT2_iff.mp hf
  have hle : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hemb : MeasurableEmbedding (fun p : Ioc (-Real.pi) Real.pi × Ioc (-Real.pi) Real.pi ↦
      (p.1.1, p.2.1)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).prodMap
      (MeasurableEmbedding.subtype_coe measurableSet_Ioc)
  have hmap : Measure.map (fun p : Ioc (-Real.pi) Real.pi × Ioc (-Real.pi) Real.pi ↦
      (p.1.1, p.2.1))
      ((Measure.comap Subtype.val volume).prod (Measure.comap Subtype.val volume)) =
      (volume : Measure (ℝ × ℝ)).restrict
        (Ioc (-Real.pi) Real.pi ×ˢ Ioc (-Real.pi) Real.pi) := by
    rw [hvol2, ← Measure.prod_restrict, ← map_comap_subtype_coe measurableSet_Ioc,
      Measure.map_prod_map _ _ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable
        (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurable]
    rfl
  rw [haarT2_eq_smul_volume, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, one_div, hvol,
    ← hmp.integral_comp' f]
  congr 1
  have hIntProd : Integrable (fun p : ℝ × ℝ ↦ f (mkT2 p.1 p.2))
      ((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi) |>.prod
        ((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi))) := by
    rw [IntegrableOn, hvol2, ← Measure.prod_restrict] at hIntOn
    exact hIntOn
  rw [intervalIntegral.integral_of_le hle]
  simp_rw [intervalIntegral.integral_of_le hle]
  rw [← integral_prod _ hIntProd, Measure.prod_restrict, ← hvol2, ← hmap, hemb.integral_map]
  simp only [equivIocT2_apply]

/-- `shiftDiff2D` is `2π`-periodic in its first shift parameter. -/
theorem shiftDiff2D_periodic_left (t₁ t₂ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D (t₁ + 2 * Real.pi) t₂ f = shiftDiff2D t₁ t₂ f := by
  ext z
  simp only [shiftDiff2D_apply, mkT2_def]
  have h : ((t₁ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      (t₁ : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  rw [h]

/-- `shiftDiff2D` is `2π`-periodic in its second shift parameter. -/
theorem shiftDiff2D_periodic_right (t₁ t₂ : ℝ) (f : T2 → ℝ) :
    shiftDiff2D t₁ (t₂ + 2 * Real.pi) f = shiftDiff2D t₁ t₂ f := by
  ext z
  simp only [shiftDiff2D_apply, mkT2_def]
  have h : ((t₂ + 2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      (t₂ : AddCircle (2 * Real.pi)) := by
    rw [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]
  rw [h]

/-- Triangle bound `‖f(· + (t₁, t₂)) - f‖_p ≤ 2 ‖f‖_p` for `1 ≤ p` and `f ∈ L^p(T2)`. -/
theorem lpNorm2D_shiftDiff2D_le (t₁ t₂ : ℝ) {f : T2 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p haarT2) :
    lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤ 2 * lpNorm2D f p := by
  have hshift : MemLp (shift2D t₁ t₂ f) p haarT2 := by
    rw [shift2D_def]
    exact hf.comp_measurePreserving (measurePreserving_add_right haarT2 (mkT2 t₁ t₂))
  have heq : shiftDiff2D t₁ t₂ f = shift2D t₁ t₂ f - f := by
    ext z; simp [shiftDiff2D_apply, shift2D_apply]
  rw [heq]
  calc
    lpNorm2D (shift2D t₁ t₂ f - f) p ≤ lpNorm2D (shift2D t₁ t₂ f) p + lpNorm2D f p :=
      lpNorm2D_sub_le hp hshift hf
    _ = 2 * lpNorm2D f p := by
      rw [lpNorm2D_shift2D t₁ t₂ hf.aestronglyMeasurable p]; ring

private instance instIsOpenPosMeasureHaarT2 : haarT2.IsOpenPosMeasure := by
  rw [haarT2_eq_smul_volume]
  have hne : (ENNReal.ofReal ((2 * Real.pi) ^ 2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  exact Measure.isOpenPosMeasure_smul (μ := (volume : Measure T2)) hne

/-- For a continuous function `f : T2 → ℝ`, the `L^∞(T2)` norm equals the uniform norm. -/
theorem lpNorm2D_top_eq_supNorm2D {f : T2 → ℝ} (hf : Continuous f) :
    lpNorm2D f ⊤ = supNorm2D f := by
  have hcont_abs : Continuous fun z : T2 ↦ |f z| := hf.abs
  have hbdd : BddAbove ((fun z : T2 ↦ |f z|) '' univ) :=
    (isCompact_univ.image hcont_abs).bddAbove
  have hae : ∀ᵐ z ∂haarT2, |f z| ≤ lpNorm2D f ⊤ := by
    have hfin : eLpNormEssSup f haarT2 ≠ ⊤ := by
      obtain ⟨M, hM⟩ := hbdd
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := M))
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun z ↦ ?_))
      rw [Real.norm_eq_abs]
      exact hM ⟨z, mem_univ z, rfl⟩
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := haarT2)] with z hz
    rw [Real.eNorm_eq_ofReal_abs, lpNorm2D_def, eLpNorm_exponent_top hf.aestronglyMeasurable] at *
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp hz
  have hall : ∀ z : T2, |f z| ≤ lpNorm2D f ⊤ := by
    have hdense : Dense {z : T2 | |f z| ≤ lpNorm2D f ⊤} := haarT2.dense_of_ae hae
    have huniv : {z : T2 | |f z| ≤ lpNorm2D f ⊤} = univ :=
      (isClosed_le hcont_abs continuous_const).closure_eq.symm.trans hdense.closure_eq
    exact fun z ↦ Set.eq_univ_iff_forall.mp huniv z
  refine le_antisymm ?_ ?_
  · rw [lpNorm2D_def, eLpNorm_exponent_top hf.aestronglyMeasurable]
    have hle_ess : eLpNormEssSup f haarT2 ≤ ENNReal.ofReal (supNorm2D f) :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, supNorm2D_def]
        exact le_csSup hbdd ⟨z, mem_univ z, rfl⟩)
    have hsup_nn : 0 ≤ supNorm2D f := by
      rw [supNorm2D_def]
      exact le_csSup_of_le hbdd ⟨0, mem_univ 0, rfl⟩ (abs_nonneg _)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ess).trans
      (ENNReal.toReal_ofReal hsup_nn).le
  · rw [supNorm2D_def]
    exact csSup_le (univ_nonempty.image _) (by rintro _ ⟨z, _, rfl⟩; exact hall z)

/-! ### 2. Generalized Minkowski Inequality (`le1`) -/

/-- Under the hypotheses of the 2D generalized Minkowski inequality, for `haarT2`-a.e. `z`,
`q ↦ g z q.1 q.2` is integrable on `Ioc a₁ b₁ ×ˢ Ioc a₂ b₂`. -/
theorem ae_intervalIntegrable_T2 {g : T2 → ℝ → ℝ → ℝ} {p : ℝ≥0∞} {a₁ b₁ a₂ b₂ : ℝ}
    (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (haarT2.prod ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂)))))
    (hg_ae_memLp : ∀ᵐ q ∂(volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂)),
      MemLp (fun z ↦ g z q.1 q.2) p haarT2)
    (hg_int : IntegrableOn (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p)
      (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)) :
    ∀ᵐ z ∂haarT2,
      IntegrableOn (fun q : ℝ × ℝ ↦ g z q.1 q.2) (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) := by
  let ν₁ := volume.restrict (Ioc a₁ b₁)
  let ν₂ := volume.restrict (Ioc a₂ b₂)
  let ν := ν₁.prod ν₂
  have hν_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) = ν :=
    (Measure.prod_restrict _ _).symm
  have hg_int' : Integrable (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p) ν := by
    rw [IntegrableOn, hν_eq] at hg_int; exact hg_int
  have hL1_le : ∀ᵐ q ∂ν, ∫⁻ z, ‖g z q.1 q.2‖ₑ ∂haarT2 ≤
      ENNReal.ofReal (lpNorm2D (fun z ↦ g z q.1 q.2) p) := by
    filter_upwards [hg_ae_memLp] with q hq
    have h1 : eLpNorm (fun z ↦ g z q.1 q.2) 1 haarT2 ≤
        eLpNorm (fun z ↦ g z q.1 q.2) p haarT2 :=
      eLpNorm_le_eLpNorm_of_exponent_le hp
    rw [eLpNorm_one_eq_lintegral_eNorm hq.aestronglyMeasurable] at h1
    rw [lpNorm2D_def, ENNReal.ofReal_toReal hq.eLpNorm_ne_top]
    exact h1
  have hfin_int : HasFiniteIntegral (fun r : T2 × ℝ × ℝ ↦ g r.1 r.2.1 r.2.2) (haarT2.prod ν) := by
    rw [HasFiniteIntegral, lintegral_prod _ hg_meas.eNorm, lintegral_lintegral_swap hg_meas.eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae hL1_le) ?_
    have h2 := hg_int'.2
    rw [HasFiniteIntegral] at h2
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)] using h2
  have hjoint : Integrable (fun r : T2 × ℝ × ℝ ↦ g r.1 r.2.1 r.2.2) (haarT2.prod ν) :=
    ⟨hg_meas, hfin_int⟩
  filter_upwards [hjoint.prod_right_ae] with z hz
  rw [IntegrableOn, hν_eq]
  exact hz

/-- One-dimensional generalized Minkowski inequality on `a..b` for `T2 → ℝ → ℝ` functions. -/
theorem minkowski_intervalIntegral_T2 {g : T2 → ℝ → ℝ} {p : ℝ≥0∞} {a b : ℝ}
    (hab : a ≤ b) (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ ↦ g q.1 q.2)
      (haarT2.prod (volume.restrict (Ioc a b))))
    (hg_ae_memLp : ∀ᵐ t ∂volume.restrict (Ioc a b), MemLp (fun z ↦ g z t) p haarT2)
    (hg_int : IntervalIntegrable (fun t ↦ lpNorm2D (fun z ↦ g z t) p) volume a b) :
    lpNorm2D (fun z ↦ ∫ t in a..b, g z t) p ≤
      ∫ t in a..b, lpNorm2D (fun z ↦ g z t) p := by
  let ν := volume.restrict (Ioc a b)
  have hg_int' : Integrable (fun t ↦ lpNorm2D (fun z ↦ g z t) p) ν :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg_int
  have hL1_le : ∀ᵐ t ∂ν, ∫⁻ z, ‖g z t‖ₑ ∂haarT2 ≤ ENNReal.ofReal (lpNorm2D (fun z ↦ g z t) p) := by
    filter_upwards [hg_ae_memLp] with t ht
    have h1 : eLpNorm (fun z ↦ g z t) 1 haarT2 ≤ eLpNorm (fun z ↦ g z t) p haarT2 :=
      eLpNorm_le_eLpNorm_of_exponent_le hp
    rw [eLpNorm_one_eq_lintegral_eNorm ht.aestronglyMeasurable] at h1
    rw [lpNorm2D_def, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]
    exact h1
  have hfin_int : HasFiniteIntegral (fun q : T2 × ℝ ↦ g q.1 q.2) (haarT2.prod ν) := by
    rw [HasFiniteIntegral, lintegral_prod _ hg_meas.eNorm, lintegral_lintegral_swap hg_meas.eNorm]
    refine lt_of_le_of_lt (lintegral_mono_ae hL1_le) ?_
    have h2 := hg_int'.2
    rw [HasFiniteIntegral] at h2
    simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)] using h2
  have hjoint : Integrable (fun q : T2 × ℝ ↦ g q.1 q.2) (haarT2.prod ν) := ⟨hg_meas, hfin_int⟩
  have hLHS_meas : AEStronglyMeasurable (fun z ↦ ∫ t in a..b, g z t) haarT2 := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact hg_meas.integral_prod_right'
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hR_nonneg : 0 ≤ ∫ t in a..b, lpNorm2D (fun z ↦ g z t) p :=
    intervalIntegral.integral_nonneg hab fun t _ ↦ lpNorm2D_nonneg _ p
  have hR_eq : ENNReal.ofReal (∫ t in a..b, lpNorm2D (fun z ↦ g z t) p) =
      ∫⁻ t, ENNReal.ofReal (lpNorm2D (fun z ↦ g z t) p) ∂ν := by
    rw [intervalIntegral.integral_of_le hab,
      ofReal_integral_eq_lintegral_ofReal hg_int'
        (Eventually.of_forall fun t ↦ lpNorm2D_nonneg _ p)]
  suffices h : eLpNorm (fun z ↦ ∫ t in a..b, g z t) p haarT2 ≤
      ENNReal.ofReal (∫ t in a..b, lpNorm2D (fun z ↦ g z t) p) by
    rw [lpNorm2D_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hR_nonneg).le
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · rw [eLpNorm_exponent_top hLHS_meas, hR_eq]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hswap_meas : AEStronglyMeasurable (fun r : ℝ × T2 ↦ g r.2 r.1) (ν.prod haarT2) :=
      hg_meas.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν) (ν := haarT2))
    obtain ⟨φ, hφ_meas, hφ_ae⟩ := hswap_meas.eLpNorm_prod_right (p := ⊤)
    let gm : T2 × ℝ → ℝ≥0∞ := hg_meas.eNorm.mk _
    have hgm_meas : Measurable gm := hg_meas.eNorm.measurable_mk
    have hgm_ae : (fun q : T2 × ℝ ↦ ‖g q.1 q.2‖ₑ) =ᵐ[haarT2.prod ν] gm :=
      hg_meas.eNorm.ae_eq_mk
    have hgm_swap : (fun r : ℝ × T2 ↦ gm (r.2, r.1)) =ᵐ[ν.prod haarT2]
        fun r : ℝ × T2 ↦ ‖g r.2 r.1‖ₑ :=
      (Measure.measurePreserving_swap (μ := ν) (ν := haarT2)).quasiMeasurePreserving.ae
        hgm_ae.symm
    have hset_meas : MeasurableSet {q : T2 × ℝ | gm q ≤ φ q.2} :=
      measurableSet_le hgm_meas (hφ_meas.measurable.comp measurable_snd)
    have hset_swap : MeasurableSet {r : ℝ × T2 | gm (r.2, r.1) ≤ φ r.1} :=
      measurableSet_le (hgm_meas.comp measurable_swap) (hφ_meas.measurable.comp measurable_fst)
    have hae_swap : ∀ᵐ r ∂ν.prod haarT2, gm (r.2, r.1) ≤ φ r.1 := by
      refine (Measure.ae_prod_iff_ae_ae hset_swap).mpr ?_
      filter_upwards [hg_ae_memLp, hφ_ae, Measure.ae_ae_of_ae_prod hgm_swap] with t ht hφt hgmt
      filter_upwards [ae_le_eLpNormEssSup (f := fun z ↦ g z t) (μ := haarT2), hgmt] with z hzt hgmz
      rw [hgmz, ← hφt, eLpNorm_exponent_top ht.aestronglyMeasurable]
      exact hzt
    have hae_prod : ∀ᵐ q ∂haarT2.prod ν, gm q ≤ φ q.2 :=
      (Measure.measurePreserving_swap (μ := haarT2) (ν := ν)).quasiMeasurePreserving.ae hae_swap
    filter_upwards [hjoint.prod_right_ae, (Measure.ae_prod_iff_ae_ae hset_meas).mp hae_prod,
      Measure.ae_ae_of_ae_prod hgm_ae] with z hz hle_z hgm_z
    rw [intervalIntegral.integral_of_le hab]
    calc
      ‖∫ t, g z t ∂ν‖ₑ ≤ ∫⁻ t, ‖g z t‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ t, φ t ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hle_z, hgm_z] with t ht1 ht2
        rw [ht2]; exact ht1
      _ = ∫⁻ t, ENNReal.ofReal (lpNorm2D (fun z' ↦ g z' t) ⊤) ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [hg_ae_memLp, hφ_ae] with t ht hφt
        rw [← hφt, lpNorm2D_def, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]
  · have hr1 : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp
    have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr1
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hLHS_meas, hR_eq]
    have hL_le : (∫⁻ z, ‖∫ t in a..b, g z t‖ₑ ^ p.toReal ∂haarT2) ^ (1 / p.toReal) ≤
        (∫⁻ z, (∫⁻ t, ‖g z t‖ₑ ∂ν) ^ p.toReal ∂haarT2) ^ (1 / p.toReal) := by
      refine ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) (by positivity)
      refine ENNReal.rpow_le_rpow ?_ hr0.le
      rw [intervalIntegral.integral_of_le hab]
      exact eNorm_integral_le_lintegral_eNorm _
    have hR_le : ∫⁻ t, (∫⁻ z, ‖g z t‖ₑ ^ p.toReal ∂haarT2) ^ (1 / p.toReal) ∂ν =
        ∫⁻ t, ENNReal.ofReal (lpNorm2D (fun z ↦ g z t) p) ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_ae_memLp] with t ht
      rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ht.aestronglyMeasurable,
        lpNorm2D_def, ENNReal.ofReal_toReal ht.eLpNorm_ne_top]
    exact hL_le.trans ((TauCeti.lintegral_Lp_lintegral_le hg_meas.eNorm hr1).trans hR_le.le)

/-- Two-dimensional generalized Minkowski inequality (`le1`) on `(a₁..b₁) × (a₂..b₂)` for
`T2 → ℝ → ℝ → ℝ` functions and `1 ≤ p ≤ ∞`. -/
theorem minkowski_integral_T2 {g : T2 → ℝ → ℝ → ℝ} {p : ℝ≥0∞} {a₁ b₁ a₂ b₂ : ℝ}
    (ha₁ : a₁ ≤ b₁) (ha₂ : a₂ ≤ b₂) (hp : 1 ≤ p)
    (hg_meas : AEStronglyMeasurable (fun q : T2 × ℝ × ℝ ↦ g q.1 q.2.1 q.2.2)
      (haarT2.prod ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂)))))
    (hg_ae_memLp : ∀ᵐ q ∂(volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂)),
      MemLp (fun z ↦ g z q.1 q.2) p haarT2)
    (hg_int : IntegrableOn (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p)
      (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂)) :
    lpNorm2D (fun z ↦ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, g z t₁ t₂) p ≤
      ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p := by
  let ν₁ := volume.restrict (Ioc a₁ b₁)
  let ν₂ := volume.restrict (Ioc a₂ b₂)
  let G : T2 → ℝ → ℝ := fun z t₁ ↦ ∫ t₂ in a₂..b₂, g z t₁ t₂
  have hvol2 : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  have hprod_eq : (volume : Measure (ℝ × ℝ)).restrict (Ioc a₁ b₁ ×ˢ Ioc a₂ b₂) = ν₁.prod ν₂ := by
    rw [hvol2, ← Measure.prod_restrict]
  have hg_int_prod :
      Integrable (fun q : ℝ × ℝ ↦ lpNorm2D (fun z ↦ g z q.1 q.2) p) (ν₁.prod ν₂) := by
    rw [IntegrableOn, hprod_eq] at hg_int; exact hg_int
  have hG_meas : AEStronglyMeasurable (fun q : T2 × ℝ ↦ G q.1 q.2) (haarT2.prod ν₁) := by
    have hassoc : AEStronglyMeasurable (fun r : (T2 × ℝ) × ℝ ↦ g r.1.1 r.1.2 r.2)
        ((haarT2.prod ν₁).prod ν₂) :=
      hg_meas.comp_measurePreserving (measurePreserving_prodAssoc haarT2 ν₁ ν₂)
    have hG_eq : (fun q : T2 × ℝ ↦ G q.1 q.2) = fun q : T2 × ℝ ↦ ∫ t₂, g q.1 q.2 t₂ ∂ν₂ := by
      ext q; exact intervalIntegral.integral_of_le ha₂
    rw [hG_eq]
    exact hassoc.integral_prod_right'
  have hswap_meas : AEStronglyMeasurable (fun r : ℝ × (T2 × ℝ) ↦ g r.2.1 r.1 r.2.2)
      (ν₁.prod (haarT2.prod ν₂)) := by
    have h1 : MeasurePreserving (fun r : ℝ × (T2 × ℝ) ↦ (r.2, r.1))
        (ν₁.prod (haarT2.prod ν₂)) ((haarT2.prod ν₂).prod ν₁) :=
      Measure.measurePreserving_swap
    have h2 : MeasurePreserving (fun p : (T2 × ℝ) × ℝ ↦ (p.1.1, (p.1.2, p.2)))
        ((haarT2.prod ν₂).prod ν₁) (haarT2.prod (ν₂.prod ν₁)) :=
      measurePreserving_prodAssoc haarT2 ν₂ ν₁
    have h3 : MeasurePreserving (Prod.map id Prod.swap)
        (haarT2.prod (ν₂.prod ν₁)) (haarT2.prod (ν₁.prod ν₂)) :=
      (MeasurePreserving.id haarT2).prod (Measure.measurePreserving_swap (μ := ν₂) (ν := ν₁))
    exact hg_meas.comp_measurePreserving ((h3.comp h2).comp h1)
  have hinner_bound : ∀ᵐ t₁ ∂ν₁,
      MemLp (fun z ↦ G z t₁) p haarT2 ∧
      lpNorm2D (fun z ↦ G z t₁) p ≤ ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p := by
    filter_upwards [hswap_meas.prodMk_left, Measure.ae_ae_of_ae_prod hg_ae_memLp,
      hg_int_prod.prod_right_ae] with t₁ hm1 hmLp1 hint1
    have hint1' : IntervalIntegrable (fun t₂ ↦ lpNorm2D (fun z ↦ g z t₁ t₂) p) volume a₂ b₂ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₂).mpr hint1
    have hmink1 : lpNorm2D (fun z ↦ G z t₁) p ≤ ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p :=
      minkowski_intervalIntegral_T2 ha₂ hp hm1 hmLp1 hint1'
    have hmeas_z : AEStronglyMeasurable (fun z ↦ G z t₁) haarT2 := by
      have : (fun z ↦ G z t₁) = fun z ↦ ∫ t₂, g z t₁ t₂ ∂ν₂ := by
        ext z; exact intervalIntegral.integral_of_le ha₂
      rw [this]
      exact hm1.integral_prod_right'
    have heLp_lt : eLpNorm (fun z ↦ G z t₁) p haarT2 < ⊤ := by
      have hL1_le : ∀ᵐ t₂ ∂ν₂, ∫⁻ z, ‖g z t₁ t₂‖ₑ ∂haarT2 ≤
          ENNReal.ofReal (lpNorm2D (fun z ↦ g z t₁ t₂) p) := by
        filter_upwards [hmLp1] with t₂ ht₂
        have h1 := eLpNorm_le_eLpNorm_of_exponent_le (f := fun z ↦ g z t₁ t₂) (μ := haarT2) hp
        rw [eLpNorm_one_eq_lintegral_eNorm ht₂.aestronglyMeasurable] at h1
        rw [lpNorm2D_def, ENNReal.ofReal_toReal ht₂.eLpNorm_ne_top]
        exact h1
      have hR_fin : ∫⁻ t₂, ENNReal.ofReal (lpNorm2D (fun z ↦ g z t₁ t₂) p) ∂ν₂ < ⊤ := by
        have h2 := hint1.2
        rw [HasFiniteIntegral] at h2
        simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)] using h2
      by_cases hp_top : p = ⊤
      · subst hp_top
        rw [eLpNorm_exponent_top hmeas_z]
        refine lt_of_le_of_lt ?_ hR_fin
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        have hjoint1 : Integrable (fun q : T2 × ℝ ↦ g q.1 t₁ q.2) (haarT2.prod ν₂) := by
          refine ⟨hm1, ?_⟩
          rw [HasFiniteIntegral, lintegral_prod _ hm1.eNorm, lintegral_lintegral_swap hm1.eNorm]
          exact lt_of_le_of_lt (lintegral_mono_ae hL1_le) hR_fin
        have hswap1 : AEStronglyMeasurable (fun r : ℝ × T2 ↦ g r.2 t₁ r.1) (ν₂.prod haarT2) :=
          hm1.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν₂) (ν := haarT2))
        obtain ⟨φ, hφ_meas, hφ_ae⟩ := hswap1.eLpNorm_prod_right (p := ⊤)
        let gm : T2 × ℝ → ℝ≥0∞ := hm1.eNorm.mk _
        have hgm_meas : Measurable gm := hm1.eNorm.measurable_mk
        have hgm_ae : (fun q : T2 × ℝ ↦ ‖g q.1 t₁ q.2‖ₑ) =ᵐ[haarT2.prod ν₂] gm := hm1.eNorm.ae_eq_mk
        have hgm_swap : (fun r : ℝ × T2 ↦ gm (r.2, r.1)) =ᵐ[ν₂.prod haarT2]
            fun r : ℝ × T2 ↦ ‖g r.2 t₁ r.1‖ₑ :=
          (Measure.measurePreserving_swap (μ := ν₂) (ν := haarT2)).quasiMeasurePreserving.ae
            hgm_ae.symm
        have hae_swap : ∀ᵐ r ∂ν₂.prod haarT2, gm (r.2, r.1) ≤ φ r.1 := by
          refine (Measure.ae_prod_iff_ae_ae
            (measurableSet_le (hgm_meas.comp measurable_swap)
              (hφ_meas.measurable.comp measurable_fst))).mpr ?_
          filter_upwards [hmLp1, hφ_ae, Measure.ae_ae_of_ae_prod hgm_swap] with t₂ ht₂ hφt₂ hgmt₂
          filter_upwards [ae_le_eLpNormEssSup (f := fun z ↦ g z t₁ t₂) (μ := haarT2), hgmt₂]
            with z hzt₂ hgmz
          simp only [Function.comp_apply, Prod.swap_prod_mk]
          rw [hgmz, ← hφt₂, eLpNorm_exponent_top ht₂.aestronglyMeasurable]
          exact hzt₂
        have hae_prod : ∀ᵐ q ∂haarT2.prod ν₂, gm q ≤ φ q.2 :=
          (Measure.measurePreserving_swap (μ := haarT2) (ν := ν₂)).quasiMeasurePreserving.ae
            hae_swap
        filter_upwards [hjoint1.prod_right_ae,
          (Measure.ae_prod_iff_ae_ae
            (measurableSet_le hgm_meas (hφ_meas.measurable.comp measurable_snd))).mp
            hae_prod, Measure.ae_ae_of_ae_prod hgm_ae] with z hz hle_z hgm_z
        have hG_eq : G z t₁ = ∫ t₂, g z t₁ t₂ ∂ν₂ := intervalIntegral.integral_of_le ha₂
        rw [hG_eq]
        calc
          ‖∫ t₂, g z t₁ t₂ ∂ν₂‖ₑ ≤ ∫⁻ t₂, ‖g z t₁ t₂‖ₑ ∂ν₂ :=
            eNorm_integral_le_lintegral_eNorm _
          _ ≤ ∫⁻ t₂, φ t₂ ∂ν₂ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hle_z, hgm_z] with t₂ ht1 ht2
            rw [ht2]; exact ht1
          _ = ∫⁻ t₂, ENNReal.ofReal (lpNorm2D (fun z' ↦ g z' t₁ t₂) ⊤) ∂ν₂ := by
            refine lintegral_congr_ae ?_
            filter_upwards [hmLp1, hφ_ae] with t₂ ht₂ hφt₂
            rw [← hφt₂, lpNorm2D_def, ENNReal.ofReal_toReal ht₂.eLpNorm_ne_top]
      · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
        have hr1 : 1 ≤ p.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp
        have hr0 : 0 < p.toReal := zero_lt_one.trans_le hr1
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas_z]
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
        have hstep1 : ∫⁻ z, ‖G z t₁‖ₑ ^ p.toReal ∂haarT2 ≤
            ∫⁻ z, (∫⁻ t₂, ‖g z t₁ t₂‖ₑ ∂ν₂) ^ p.toReal ∂haarT2 := by
          refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ hr0.le
          dsimp only [G]
          rw [intervalIntegral.integral_of_le ha₂]
          exact eNorm_integral_le_lintegral_eNorm _
        have hstep2 : (∫⁻ z, (∫⁻ t₂, ‖g z t₁ t₂‖ₑ ∂ν₂) ^ p.toReal ∂haarT2) ^ (1 / p.toReal) ≤
            ∫⁻ t₂, ENNReal.ofReal (lpNorm2D (fun z ↦ g z t₁ t₂) p) ∂ν₂ := by
          refine (TauCeti.lintegral_Lp_lintegral_le hm1.eNorm hr1).trans_eq ?_
          refine lintegral_congr_ae ?_
          filter_upwards [hmLp1] with t₂ ht₂
          rw [← eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top ht₂.aestronglyMeasurable,
            lpNorm2D_def, ENNReal.ofReal_toReal ht₂.eLpNorm_ne_top]
        have hstep3 := ENNReal.rpow_le_rpow hstep2 hr0.le
        rw [one_div, ENNReal.rpow_inv_rpow hr0.ne'] at hstep3
        exact lt_of_le_of_lt (hstep1.trans hstep3) (ENNReal.rpow_lt_top_of_nonneg hr0.le hR_fin.ne)
    exact ⟨heLp_lt, hmink1⟩
  have hG_int_ν₁ : Integrable (fun t₁ ↦ lpNorm2D (fun z ↦ G z t₁) p) ν₁ := by
    have hG_norm_meas : AEStronglyMeasurable (fun t₁ ↦ lpNorm2D (fun z ↦ G z t₁) p) ν₁ := by
      have hG_swap : AEStronglyMeasurable (fun r : ℝ × T2 ↦ G r.2 r.1) (ν₁.prod haarT2) :=
        hG_meas.comp_measurePreserving (Measure.measurePreserving_swap (μ := ν₁) (ν := haarT2))
      obtain ⟨ψ, hψ_meas, hψ_ae⟩ := hG_swap.eLpNorm_prod_right (p := p)
      refine hψ_meas.measurable.ennreal_toReal.aestronglyMeasurable.congr ?_
      filter_upwards [hψ_ae] with t₁ ht₁
      rw [lpNorm2D_def, ht₁]
    have hR_int_ν₁ : Integrable (fun t₁ ↦ ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p) ν₁ := by
      have h1 := hg_int_prod.integral_prod_left
      have heq : (fun t₁ ↦ ∫ t₂, lpNorm2D (fun z ↦ g z t₁ t₂) p ∂ν₂) =
          fun t₁ ↦ ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p := by
        ext t₁; exact (intervalIntegral.integral_of_le ha₂).symm
      rwa [heq] at h1
    refine hR_int_ν₁.mono' hG_norm_meas ?_
    filter_upwards [hinner_bound] with t₁ ht₁
    rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm2D_nonneg _ p)]
    exact ht₁.2
  have hG_int : IntervalIntegrable (fun t₁ ↦ lpNorm2D (fun z ↦ G z t₁) p) volume a₁ b₁ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha₁).mpr hG_int_ν₁
  have hR_int_ν₁' : Integrable (fun t₁ ↦ ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p) ν₁ := by
    have h1 := hg_int_prod.integral_prod_left
    have heq : (fun t₁ ↦ ∫ t₂, lpNorm2D (fun z ↦ g z t₁ t₂) p ∂ν₂) =
        fun t₁ ↦ ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p := by
      ext t₁; exact (intervalIntegral.integral_of_le ha₂).symm
    rwa [heq] at h1
  calc
    lpNorm2D (fun z ↦ ∫ t₁ in a₁..b₁, G z t₁) p ≤
        ∫ t₁ in a₁..b₁, lpNorm2D (fun z ↦ G z t₁) p :=
      minkowski_intervalIntegral_T2 ha₁ hp hG_meas (hinner_bound.mono fun _ h ↦ h.1) hG_int
    _ ≤ ∫ t₁ in a₁..b₁, ∫ t₂ in a₂..b₂, lpNorm2D (fun z ↦ g z t₁ t₂) p := by
      rw [intervalIntegral.integral_of_le ha₁, intervalIntegral.integral_of_le ha₁]
      exact integral_mono_ae hG_int_ν₁ hR_int_ν₁' (hinner_bound.mono fun _ h ↦ h.2)

/-! ### 3. Space Inclusions and Norm Comparison (Section 2) -/

/-- Norm comparison `‖f‖_p^{(v₁, v₂)} ≤ max 1 M * ‖f‖_p^{(ω₁, ω₂)}` and inclusion
`H_p^{(ω₁, ω₂)} ⊆ H_p^{(v₁, v₂)}` when `(ω₁ |t₁| + ω₂ |t₂|) / (v₁ |t₁| + v₂ |t₂|) ≤ M`. -/
theorem holderModulusNorm_le_of_ratio_bdd {f : T2 → ℝ} {p : ℝ≥0∞}
    {ω₁ ω₂ v₁ v₂ : ModulusOfContinuity} {M : ℝ}
    (hM : ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
      (ω₁ |t₁| + ω₂ |t₂|) / (v₁ |t₁| + v₂ |t₂|) ≤ M)
    (hf : MemGeneralizedHolder f p ω₁ ω₂) :
    MemGeneralizedHolder f p v₁ v₂ ∧
      holderModulusNorm f p v₁ v₂ ≤ max 1 M * holderModulusNorm f p ω₁ ω₂ := by
  rw [memGeneralizedHolder_def] at hf ⊢
  have hquot : ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
      lpNorm2D (shiftDiff2D t₁ t₂ f) p / (v₁ |t₁| + v₂ |t₂|) ≤
        M * holderModulusSeminorm f p ω₁ ω₂ := by
    intro t₁ t₂ ht₁ ht₂
    have hv_pos : 0 < v₁ |t₁| + v₂ |t₂| :=
      add_pos (v₁.pos_of_pos (abs_pos.mpr ht₁)) (v₂.pos_of_pos (abs_pos.mpr ht₂))
    have h1 := lpNorm2D_shiftDiff2D_le_of_mem ((memGeneralizedHolder_def _ _ _ _).mpr hf) ht₁ ht₂
    have h2 : ω₁ |t₁| + ω₂ |t₂| ≤ M * (v₁ |t₁| + v₂ |t₂|) :=
      (div_le_iff₀ hv_pos).mp (hM t₁ t₂ ht₁ ht₂)
    rw [div_le_iff₀ hv_pos]
    calc
      lpNorm2D (shiftDiff2D t₁ t₂ f) p ≤
          holderModulusSeminorm f p ω₁ ω₂ * (ω₁ |t₁| + ω₂ |t₂|) := h1
      _ ≤ holderModulusSeminorm f p ω₁ ω₂ * (M * (v₁ |t₁| + v₂ |t₂|)) :=
        mul_le_mul_of_nonneg_left h2 (holderModulusSeminorm_nonneg f p ω₁ ω₂)
      _ = M * holderModulusSeminorm f p ω₁ ω₂ * (v₁ |t₁| + v₂ |t₂|) := by ring
  have hbdd : BddAbove (holderQuotientSet f p v₁ v₂) := by
    refine ⟨M * holderModulusSeminorm f p ω₁ ω₂, ?_⟩
    intro r hr
    rw [holderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    exact hquot t₁ t₂ ht₁ ht₂
  refine ⟨⟨hf.1, hbdd⟩, ?_⟩
  have hnonempty : (holderQuotientSet f p v₁ v₂).Nonempty := by
    refine ⟨lpNorm2D (shiftDiff2D 1 1 f) p / (v₁ |1| + v₂ |1|), ?_⟩
    rw [holderQuotientSet_def]
    exact ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩
  have hsemi : holderModulusSeminorm f p v₁ v₂ ≤ M * holderModulusSeminorm f p ω₁ ω₂ := by
    rw [holderModulusSeminorm_def]
    refine csSup_le hnonempty ?_
    intro r hr
    rw [holderQuotientSet_def] at hr
    rcases hr with ⟨t₁, t₂, ht₁, ht₂, rfl⟩
    exact hquot t₁ t₂ ht₁ ht₂
  rw [holderModulusNorm_def, holderModulusNorm_def]
  have h1 : lpNorm2D f p ≤ max 1 M * lpNorm2D f p :=
    le_mul_of_one_le_left (lpNorm2D_nonneg f p) (le_max_left 1 M)
  have h2 : M * holderModulusSeminorm f p ω₁ ω₂ ≤ max 1 M * holderModulusSeminorm f p ω₁ ω₂ :=
    mul_le_mul_of_nonneg_right (le_max_right 1 M) (holderModulusSeminorm_nonneg f p ω₁ ω₂)
  linarith

private lemma rpow_le_rpow_two_pi_mul {t α γ : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ Real.pi)
    (hγ0 : 0 ≤ γ) (hγα : γ ≤ α) :
    t ^ α ≤ (2 * Real.pi) ^ (α - γ) * t ^ γ := by
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hdiv0 : 0 ≤ t / (2 * Real.pi) := div_nonneg ht0 h2pi.le
  have hdiv1 : t / (2 * Real.pi) ≤ 1 := (div_le_one h2pi).mpr (by linarith [Real.pi_pos])
  have hpow : (t / (2 * Real.pi)) ^ α ≤ (t / (2 * Real.pi)) ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge' hdiv0 hdiv1 hγ0 hγα
  rw [Real.div_rpow ht0 h2pi.le, Real.div_rpow ht0 h2pi.le,
    div_le_div_iff₀ (Real.rpow_pos_of_pos h2pi α) (Real.rpow_pos_of_pos h2pi γ)] at hpow
  have hsplit : (2 * Real.pi) ^ α = (2 * Real.pi) ^ (α - γ) * (2 * Real.pi) ^ γ := by
    rw [← Real.rpow_add h2pi, sub_add_cancel]
  rw [hsplit] at hpow
  have hposγ : 0 < (2 * Real.pi) ^ γ := Real.rpow_pos_of_pos h2pi γ
  nlinarith

/-- Exponent monotonicity `Lip(α, β, p) ⊆ Lip(γ, δ, p)` for `0 ≤ γ ≤ α ≤ 1` and `0 ≤ δ ≤ β ≤ 1`. -/
theorem inLipExp_mono {f : T2 → ℝ} {p : ℝ≥0∞} {α β γ δ : ℝ}
    (hγ0 : 0 ≤ γ) (hγα : γ ≤ α) (hδ0 : 0 ≤ δ) (hδβ : δ ≤ β)
    (hf : InLipExp f p α β) : InLipExp f p γ δ := by
  rw [inLipExp_def] at hf ⊢
  rcases hf with ⟨hfLp, C, hC, hbound⟩
  let K : ℝ := max ((2 * Real.pi) ^ (α - γ)) ((2 * Real.pi) ^ (β - δ))
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos Real.two_pi_pos _) (le_max_left _ _)
  refine ⟨hfLp, C * K, mul_pos hC hK_pos, fun t₁ t₂ ↦ ?_⟩
  let s₁ : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₁ : AddCircle (2 * Real.pi))).1
  let s₂ : ℝ := (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₂ : AddCircle (2 * Real.pi))).1
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  have hs₁_mem : s₁ ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [hpi] using
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₁ : AddCircle (2 * Real.pi))).2
  have hs₂_mem : s₂ ∈ Ioc (-Real.pi) Real.pi := by
    simpa only [hpi] using
      (AddCircle.equivIoc (2 * Real.pi) (-Real.pi) (t₂ : AddCircle (2 * Real.pi))).2
  have hs₁_coe : (s₁ : AddCircle (2 * Real.pi)) = (t₁ : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc
  have hs₂_coe : (s₂ : AddCircle (2 * Real.pi)) = (t₂ : AddCircle (2 * Real.pi)) :=
    AddCircle.coe_equivIoc
  have hshift_eq : shiftDiff2D t₁ t₂ f = shiftDiff2D s₁ s₂ f := by
    ext z
    simp only [shiftDiff2D_apply, mkT2_def, hs₁_coe, hs₂_coe]
  have hs₁_abs_le : |s₁| ≤ Real.pi := abs_le.mpr ⟨hs₁_mem.1.le, hs₁_mem.2⟩
  have hs₂_abs_le : |s₂| ≤ Real.pi := abs_le.mpr ⟨hs₂_mem.1.le, hs₂_mem.2⟩
  have hs₁_le_t₁ : |s₁| ≤ |t₁| := by
    by_cases ht₁ : |t₁| ≤ Real.pi
    · have ht₁_mem : t₁ ∈ Ioc (-Real.pi) Real.pi ∨ t₁ = -Real.pi := by
        rcases (abs_le.mp ht₁).1.eq_or_lt with h1 | h1
        · exact Or.inr h1.symm
        · exact Or.inl ⟨h1, (abs_le.mp ht₁).2⟩
      rcases ht₁_mem with hmem | rfl
      · have hs₁_eq : s₁ = t₁ := by
          have hmem' : t₁ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by rwa [hpi]
          exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem')
        rw [hs₁_eq]
      · exact hs₁_abs_le.trans (by simp)
    · push Not at ht₁
      exact hs₁_abs_le.trans ht₁.le
  have hs₂_le_t₂ : |s₂| ≤ |t₂| := by
    by_cases ht₂ : |t₂| ≤ Real.pi
    · have ht₂_mem : t₂ ∈ Ioc (-Real.pi) Real.pi ∨ t₂ = -Real.pi := by
        rcases (abs_le.mp ht₂).1.eq_or_lt with h2 | h2
        · exact Or.inr h2.symm
        · exact Or.inl ⟨h2, (abs_le.mp ht₂).2⟩
      rcases ht₂_mem with hmem | rfl
      · have hs₂_eq : s₂ = t₂ := by
          have hmem' : t₂ ∈ Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by rwa [hpi]
          exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hmem')
        rw [hs₂_eq]
      · exact hs₂_abs_le.trans (by simp)
    · push Not at ht₂
      exact hs₂_abs_le.trans ht₂.le
  have h1 : |s₁| ^ α ≤ K * |t₁| ^ γ :=
    (rpow_le_rpow_two_pi_mul (abs_nonneg s₁) hs₁_abs_le hγ0 hγα).trans
      (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (abs_nonneg s₁) hs₁_le_t₁ hγ0)
        (Real.rpow_nonneg (abs_nonneg s₁) γ) hK_pos.le)
  have h2 : |s₂| ^ β ≤ K * |t₂| ^ δ :=
    (rpow_le_rpow_two_pi_mul (abs_nonneg s₂) hs₂_abs_le hδ0 hδβ).trans
      (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow (abs_nonneg s₂) hs₂_le_t₂ hδ0)
        (Real.rpow_nonneg (abs_nonneg s₂) δ) hK_pos.le)
  rw [hshift_eq]
  calc
    lpNorm2D (shiftDiff2D s₁ s₂ f) p ≤ C * (|s₁| ^ α + |s₂| ^ β) := hbound s₁ s₂
    _ ≤ C * (K * |t₁| ^ γ + K * |t₂| ^ δ) := by gcongr
    _ = C * K * (|t₁| ^ γ + |t₂| ^ δ) := by ring

end Papers.arxiv_2203_01989
