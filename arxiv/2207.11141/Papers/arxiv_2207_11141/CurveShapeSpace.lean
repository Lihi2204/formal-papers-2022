module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Celledoni, Helge Glöckner, Jørgen
   Riseth, Alexander Schmeding, "Deep neural networks on diffeomorphism groups for optimal shape
   reparameterization", arXiv:2207.11141 (v2), https://arxiv.org/abs/2207.11141, DOI:
   https://doi.org/10.1007/s10543-023-00989-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_11141.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Curve Shape Space, SRVT, and Curve $Q$-Transform Pseudometrics

Differential-geometric shape metrics for smooth curve immersions `[0, 1] → ℝ^d` modulo
orientation-preserving reparametrizations `CurveDiffPlus`:

* Smooth square-root velocity transform `srvt` and curve `Q`-transform `curveQTransform` valued in
  `CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`, together with exact right-action
  `√φ'`-equivariance under `CurveImmersion.reparam`.
* `L²` distance `curveL2Dist` on smooth maps `[0, 1] → ℝ^d`, Minkowski triangle inequality, 1D
  change-of-variables isometric reparametrization invariance, squared `L²` registration energies
  `curveSrvtEnergy` and `curveQEnergy`, orbit-quotient pseudometrics `curveSrvtShapeDist` and
  `curveQShapeDist` with `PseudoMetricSpace` instances on `CurveShapeSpace d` and
  `CurveQShapeSpace d`, and squared-metric energy infimum identities.

## Main declarations

* `Papers.arxiv_2207_11141.srvt`, `Papers.arxiv_2207_11141.srvt_reparam`,
  `Papers.arxiv_2207_11141.curveQTransform`, `Papers.arxiv_2207_11141.curveQTransform_reparam`.
* `Papers.arxiv_2207_11141.curveL2DistSq`, `Papers.arxiv_2207_11141.curveL2Dist`,
  `Papers.arxiv_2207_11141.curveL2Dist_triangle`,
  `Papers.arxiv_2207_11141.curveL2DistSq_srvt_reparam`,
  `Papers.arxiv_2207_11141.curveL2DistSq_curveQTransform_reparam`.
* `Papers.arxiv_2207_11141.curveSrvtEnergy`, `Papers.arxiv_2207_11141.curveQEnergy`,
  `Papers.arxiv_2207_11141.curveSrvtShapeDist`, `Papers.arxiv_2207_11141.curveQShapeDist`,
  `Papers.arxiv_2207_11141.CurveQShapeSpace`,
  `Papers.arxiv_2207_11141.sInf_curveSrvtEnergy_eq_sq`,
  `Papers.arxiv_2207_11141.sInf_curveQEnergy_eq_sq`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`, Sections 2.1–2.2,
  eqs. (2.3)–(2.4) and (2.6), lines 234–262 and 316–323).

## Formalization notes

None.
-/

public noncomputable section

open Filter Function LocallyConvex MeasureTheory Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2207_11141

/-! ### 1. Smooth SRVT and Curve `Q`-Transform -/

section CurveTransforms

variable {d : ℕ}

private lemma contDiffOn_srvtRaw (c : CurveImmersion d) :
    ContDiffOn ℝ ∞
      (fun x ↦ (Real.sqrt ‖derivWithin c.extend unitIntervalSet x‖)⁻¹ •
        derivWithin c.extend unitIntervalSet x)
      unitIntervalSet := by
  have hd : ContDiffOn ℝ ∞ (derivWithin c.extend unitIntervalSet) unitIntervalSet :=
    ((contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mp c.contDiffOn_extend).2
  exact (((hd.norm ℝ fun _ ht ↦ c.extend_deriv_ne_zero ht).sqrt
    fun _ ht ↦ (norm_pos_iff.mpr (c.extend_deriv_ne_zero ht)).ne').inv
    fun _ ht ↦ (Real.sqrt_pos.mpr (norm_pos_iff.mpr (c.extend_deriv_ne_zero ht))).ne').smul hd

/-- Square-root velocity transform `R(c)(t) = c'(t) / √‖c'(t)‖` of a smooth curve immersion,
bundled as a smooth map `[0, 1] → ℝ^d`. -/
def srvt (c : CurveImmersion d) :
    CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)) :=
  CompactContDiffMap.ofContDiffOn
    (fun x ↦ (Real.sqrt ‖derivWithin c.extend unitIntervalSet x‖)⁻¹ •
      derivWithin c.extend unitIntervalSet x)
    (contDiffOn_srvtRaw c)

@[simp, grind =]
theorem srvt_apply (c : CurveImmersion d) (t : unitIntervalSet) :
    srvt c t = (Real.sqrt ‖c.derivAt t‖)⁻¹ • c.derivAt t := by
  change (Real.sqrt ‖derivWithin c.extend unitIntervalSet t.1‖)⁻¹ •
    derivWithin c.extend unitIntervalSet t.1 = _
  rw [← c.derivAt_def]

/-- Pointwise evaluation of `(srvt c).extend` at `x ∈ unitIntervalSet`. -/
theorem srvt_extend_of_mem (c : CurveImmersion d) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    (srvt c).extend x = (Real.sqrt ‖c.derivAt ⟨x, hx⟩‖)⁻¹ • c.derivAt ⟨x, hx⟩ := by
  rw [(srvt c).extend_apply_of_mem hx, srvt_apply]

/-- Nonvanishing of `srvt c` at every point of `[0, 1]`. -/
theorem srvt_ne_zero (c : CurveImmersion d) (t : unitIntervalSet) : srvt c t ≠ 0 := by
  rw [srvt_apply]
  exact smul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr (norm_pos_iff.mpr (c.derivAt_ne_zero t))))
    (c.derivAt_ne_zero t)

/-- The SRVT of any curve immersion is nonzero in `CompactSmoothMap`. -/
theorem srvt_map_ne_zero (c : CurveImmersion d) : srvt c ≠ 0 := fun h ↦
  srvt_ne_zero c ⟨0, zero_mem_unitIntervalSet⟩ (by rw [h]; rfl)

/-- Right-action equivariance of the SRVT under orientation-preserving reparametrization:
`R(c ∘ φ)(t) = √(φ'(t)) • R(c)(φ(t))`. -/
theorem srvt_reparam (c : CurveImmersion d) (φ : CurveDiffPlus) (t : unitIntervalSet) :
    srvt (c.reparam φ) t = Real.sqrt (φ.derivAt t) • srvt c (φ.eval t) := by
  have hφ := φ.derivAt_pos t
  have hsφ := Real.sqrt_pos.mpr hφ
  simp only [srvt_apply, CurveImmersion.derivAt_reparam, norm_smul, Real.norm_eq_abs,
    abs_of_pos hφ, Real.sqrt_mul hφ.le, mul_inv, smul_smul]
  congr 1
  have hmul : (Real.sqrt (φ.derivAt t))⁻¹ * φ.derivAt t = Real.sqrt (φ.derivAt t) := by
    rw [inv_mul_eq_iff_eq_mul₀ hsφ.ne', Real.mul_self_sqrt hφ.le]
  calc (Real.sqrt (φ.derivAt t))⁻¹ * (Real.sqrt ‖c.derivAt (φ.eval t)‖)⁻¹ * φ.derivAt t
      = ((Real.sqrt (φ.derivAt t))⁻¹ * φ.derivAt t) *
          (Real.sqrt ‖c.derivAt (φ.eval t)‖)⁻¹ := by ring
    _ = Real.sqrt (φ.derivAt t) * (Real.sqrt ‖c.derivAt (φ.eval t)‖)⁻¹ := by rw [hmul]

private lemma contDiffOn_curveQTransformRaw (c : CurveImmersion d) :
    ContDiffOn ℝ ∞
      (fun x ↦ Real.sqrt ‖derivWithin c.extend unitIntervalSet x‖ • c.extend x)
      unitIntervalSet := by
  have hd : ContDiffOn ℝ ∞ (derivWithin c.extend unitIntervalSet) unitIntervalSet :=
    ((contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mp c.contDiffOn_extend).2
  exact ((hd.norm ℝ fun _ ht ↦ c.extend_deriv_ne_zero ht).sqrt
    fun _ ht ↦ (norm_pos_iff.mpr (c.extend_deriv_ne_zero ht)).ne').smul c.contDiffOn_extend

/-- Curve `Q`-transform `Q(c)(t) = √‖c'(t)‖ • c(t)` of a smooth curve immersion, bundled as a
smooth map `[0, 1] → ℝ^d`. -/
def curveQTransform (c : CurveImmersion d) :
    CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)) :=
  CompactContDiffMap.ofContDiffOn
    (fun x ↦ Real.sqrt ‖derivWithin c.extend unitIntervalSet x‖ • c.extend x)
    (contDiffOn_curveQTransformRaw c)

@[simp, grind =]
theorem curveQTransform_apply (c : CurveImmersion d) (t : unitIntervalSet) :
    curveQTransform c t = Real.sqrt ‖c.derivAt t‖ • c t := by
  change Real.sqrt ‖derivWithin c.extend unitIntervalSet t.1‖ • c.extend t.1 = _
  rw [← c.derivAt_def, c.extend_coe]

/-- Pointwise evaluation of `(curveQTransform c).extend` at `x ∈ unitIntervalSet`. -/
theorem curveQTransform_extend_of_mem (c : CurveImmersion d) {x : ℝ}
    (hx : x ∈ unitIntervalSet) :
    (curveQTransform c).extend x = Real.sqrt ‖c.derivAt ⟨x, hx⟩‖ • c ⟨x, hx⟩ := by
  rw [(curveQTransform c).extend_apply_of_mem hx, curveQTransform_apply]

/-- Right-action equivariance of the curve `Q`-transform under orientation-preserving
reparametrization: `Q(c ∘ φ)(t) = √(φ'(t)) • Q(c)(φ(t))`. -/
theorem curveQTransform_reparam (c : CurveImmersion d) (φ : CurveDiffPlus)
    (t : unitIntervalSet) :
    curveQTransform (c.reparam φ) t =
      Real.sqrt (φ.derivAt t) • curveQTransform c (φ.eval t) := by
  have hφ := φ.derivAt_pos t
  simp only [curveQTransform_apply, CurveImmersion.derivAt_reparam, CurveImmersion.reparam_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos hφ, Real.sqrt_mul hφ.le, smul_smul]

end CurveTransforms

/-! ### 2. 1D `L²` Distance, Isometric Invariance, Registration Energy, and Shape Pseudometrics -/

section CurveMetrics

variable {d : ℕ}

private lemma measurableSet_unitIntervalSet : MeasurableSet unitIntervalSet :=
  isClosed_unitIntervalSet.measurableSet

/-- Squared `L²` distance on `CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`. -/
def curveL2DistSq (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x in unitIntervalSet, ‖f.extend x - g.extend x‖ ^ 2

theorem curveL2DistSq_def (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2DistSq f g = ∫ x in unitIntervalSet, ‖f.extend x - g.extend x‖ ^ 2 := by rfl

/-- `L²` distance on `CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`. -/
def curveL2Dist (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) : ℝ :=
  Real.sqrt (curveL2DistSq f g)

theorem curveL2Dist_def (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2Dist f g = Real.sqrt (curveL2DistSq f g) := by rfl

/-- Interval-integral representation of `curveL2DistSq`. -/
theorem curveL2DistSq_eq_intervalIntegral
    (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2DistSq f g = ∫ x in (0 : ℝ)..1, ‖f.extend x - g.extend x‖ ^ 2 := by
  have hmeas : Measure.restrict volume unitIntervalSet =
      Measure.restrict volume (Icc (0 : ℝ) 1) := by
    rw [unitIntervalSet_def]
  rw [curveL2DistSq_def, hmeas, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Nonnegativity of `curveL2DistSq`. -/
theorem curveL2DistSq_nonneg
    (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    0 ≤ curveL2DistSq f g :=
  setIntegral_nonneg measurableSet_unitIntervalSet fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `curveL2Dist`. -/
theorem curveL2Dist_nonneg
    (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    0 ≤ curveL2Dist f g :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem curveL2DistSq_self (f : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2DistSq f f = 0 := by
  simp [curveL2DistSq_def]

@[simp, grind =]
theorem curveL2Dist_self (f : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2Dist f f = 0 := by
  simp [curveL2Dist_def]

/-- Symmetry of `curveL2DistSq`. -/
theorem curveL2DistSq_comm
    (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2DistSq f g = curveL2DistSq g f := by
  simp only [curveL2DistSq_def, norm_sub_rev]

/-- Symmetry of `curveL2Dist`. -/
theorem curveL2Dist_comm
    (f g : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2Dist f g = curveL2Dist g f := by
  rw [curveL2Dist_def, curveL2Dist_def, curveL2DistSq_comm]

private lemma setIntegral_mul_le_sqrt_mul_sqrt {a b : ℝ → ℝ}
    (ha : ContinuousOn a unitIntervalSet) (hb : ContinuousOn b unitIntervalSet) :
    (∫ x in unitIntervalSet, a x * b x) ≤
      Real.sqrt (∫ x in unitIntervalSet, a x ^ 2) *
        Real.sqrt (∫ x in unitIntervalSet, b x ^ 2) := by
  have ha2 : IntegrableOn (fun x ↦ a x ^ 2) unitIntervalSet volume :=
    (ha.pow 2).integrableOn_compact isCompact_unitIntervalSet
  have hb2 : IntegrableOn (fun x ↦ b x ^ 2) unitIntervalSet volume :=
    (hb.pow 2).integrableOn_compact isCompact_unitIntervalSet
  have hab : IntegrableOn (fun x ↦ a x * b x) unitIntervalSet volume :=
    (ha.mul hb).integrableOn_compact isCompact_unitIntervalSet
  set A := ∫ x in unitIntervalSet, a x ^ 2
  set B := ∫ x in unitIntervalSet, a x * b x
  set C := ∫ x in unitIntervalSet, b x ^ 2
  have hA : 0 ≤ A := setIntegral_nonneg measurableSet_unitIntervalSet fun _ _ ↦ sq_nonneg _
  have hquad : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := fun r ↦ by
    have hnn : 0 ≤ ∫ x in unitIntervalSet, (r * a x + b x) ^ 2 :=
      setIntegral_nonneg measurableSet_unitIntervalSet fun _ _ ↦ sq_nonneg _
    have h12 : IntegrableOn (fun x ↦ r ^ 2 * a x ^ 2 + (2 * r) * (a x * b x))
        unitIntervalSet volume := (ha2.const_mul (r ^ 2)).add (hab.const_mul (2 * r))
    have hcongr : (∫ x in unitIntervalSet, (r * a x + b x) ^ 2) =
        ∫ x in unitIntervalSet, (r ^ 2 * a x ^ 2 + (2 * r) * (a x * b x)) + b x ^ 2 :=
      setIntegral_congr_fun measurableSet_unitIntervalSet fun _ _ ↦ by ring
    rw [hcongr, integral_add h12 hb2,
      integral_add (ha2.const_mul (r ^ 2)) (hab.const_mul (2 * r)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hnn
    dsimp only [A, B, C]
    linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hlt; push Not at hlt; rw [hA0, zero_mul] at hlt
      have hBne : B ≠ 0 := fun h0 ↦ by rw [h0] at hlt; norm_num at hlt
      have h1 := hquad (-(C + 1) / (2 * B))
      rw [hA0, zero_mul, zero_add, show 2 * B * (-(C + 1) / (2 * B)) = -(C + 1) by
        field_simp [hBne]] at h1
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (-B / A)
      rw [show A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A by
        field_simp [hApos.ne']; ring] at h1
      linarith [(div_nonneg_iff.mp h1).elim (fun h ↦ h.1)
        (fun h ↦ absurd h.2 (not_le_of_gt hApos))]
  calc B ≤ |B| := le_abs_self B
    _ = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Minkowski triangle inequality for `curveL2Dist`. -/
theorem curveL2Dist_triangle
    (f g h : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    curveL2Dist f h ≤ curveL2Dist f g + curveL2Dist g h := by
  let a : ℝ → ℝ := fun x ↦ ‖f.extend x - g.extend x‖
  let b : ℝ → ℝ := fun x ↦ ‖g.extend x - h.extend x‖
  let c : ℝ → ℝ := fun x ↦ ‖f.extend x - h.extend x‖
  have ha : ContinuousOn a unitIntervalSet :=
    (f.contDiffOn_extend.continuousOn.sub g.contDiffOn_extend.continuousOn).norm
  have hb : ContinuousOn b unitIntervalSet :=
    (g.contDiffOn_extend.continuousOn.sub h.contDiffOn_extend.continuousOn).norm
  have hc : ContinuousOn c unitIntervalSet :=
    (f.contDiffOn_extend.continuousOn.sub h.contDiffOn_extend.continuousOn).norm
  have ha2 : IntegrableOn (fun x ↦ a x ^ 2) unitIntervalSet volume :=
    (ha.pow 2).integrableOn_compact isCompact_unitIntervalSet
  have hb2 : IntegrableOn (fun x ↦ b x ^ 2) unitIntervalSet volume :=
    (hb.pow 2).integrableOn_compact isCompact_unitIntervalSet
  have hab : IntegrableOn (fun x ↦ a x * b x) unitIntervalSet volume :=
    (ha.mul hb).integrableOn_compact isCompact_unitIntervalSet
  have h12 : IntegrableOn (fun x ↦ a x ^ 2 + 2 * (a x * b x)) unitIntervalSet volume :=
    ha2.add (hab.const_mul 2)
  have hle : ∫ x in unitIntervalSet, c x ^ 2 ≤ ∫ x in unitIntervalSet, (a x + b x) ^ 2 :=
    setIntegral_mono_on ((hc.pow 2).integrableOn_compact isCompact_unitIntervalSet)
      (((ha.add hb).pow 2).integrableOn_compact isCompact_unitIntervalSet)
      measurableSet_unitIntervalSet fun _ _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub _ _ _) 2
  have hexp : (∫ x in unitIntervalSet, (a x + b x) ^ 2) =
      (∫ x in unitIntervalSet, a x ^ 2) + 2 * (∫ x in unitIntervalSet, a x * b x) +
        (∫ x in unitIntervalSet, b x ^ 2) := by
    have hcongr : (∫ x in unitIntervalSet, (a x + b x) ^ 2) =
        ∫ x in unitIntervalSet, (a x ^ 2 + 2 * (a x * b x)) + b x ^ 2 :=
      setIntegral_congr_fun measurableSet_unitIntervalSet fun _ _ ↦ by ring
    rw [hcongr, integral_add h12 hb2, integral_add ha2 (hab.const_mul 2),
      MeasureTheory.integral_const_mul]
  have hcs := setIntegral_mul_le_sqrt_mul_sqrt ha hb
  have hA : 0 ≤ curveL2DistSq f g := curveL2DistSq_nonneg f g
  have hB : 0 ≤ curveL2DistSq g h := curveL2DistSq_nonneg g h
  rw [curveL2Dist_def, curveL2Dist_def, curveL2Dist_def]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  rw [curveL2DistSq_def, curveL2DistSq_def, curveL2DistSq_def]
  change ∫ x in unitIntervalSet, c x ^ 2 ≤
    (∫ x in unitIntervalSet, a x ^ 2) +
      2 * Real.sqrt (∫ x in unitIntervalSet, a x ^ 2) *
        Real.sqrt (∫ x in unitIntervalSet, b x ^ 2) +
      ∫ x in unitIntervalSet, b x ^ 2
  linarith

private lemma curveL2DistSq_equivariant_reparam
    (T : CurveImmersion d → CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (hT : ∀ (c : CurveImmersion d) (φ : CurveDiffPlus) (t : unitIntervalSet),
      T (c.reparam φ) t = Real.sqrt (φ.derivAt t) • T c (φ.eval t))
    (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveL2DistSq (T (c₁.reparam φ)) (T (c₂.reparam φ)) = curveL2DistSq (T c₁) (T c₂) := by
  rw [curveL2DistSq_eq_intervalIntegral, curveL2DistSq_eq_intervalIntegral]
  let g : ℝ → ℝ := fun u ↦ ‖(T c₁).extend u - (T c₂).extend u‖ ^ 2
  have hcongr : EqOn
      (fun t ↦ ‖(T (c₁.reparam φ)).extend t - (T (c₂.reparam φ)).extend t‖ ^ 2)
      (fun t ↦ (g ∘ φ.extend) t * derivWithin φ.extend unitIntervalSet t)
      (uIcc (0 : ℝ) 1) := fun t ht ↦ by
    rw [uIcc_of_le zero_le_one, ← unitIntervalSet_def] at ht
    have hEq : ∀ c : CurveImmersion d, (T c).extend (φ.extend t) = T c (φ.eval ⟨t, ht⟩) :=
      fun c ↦ by
        rw [(T c).extend_apply_of_mem (φ.mapsTo_extend ht)]
        exact congrArg (T c) (Subtype.ext (φ.eval_mk_eq_extend ht).symm)
    have hφt : 0 < derivWithin φ.extend unitIntervalSet t := φ.extend_deriv_pos ht
    simp only [(T (c₁.reparam φ)).extend_apply_of_mem ht,
      (T (c₂.reparam φ)).extend_apply_of_mem ht, hT, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Function.comp_apply, g, hEq,
      CurveDiffPlus.derivAt_def, mul_comm, Real.sq_sqrt hφt.le]
  rw [intervalIntegral.integral_congr hcongr]
  have hcont : ContinuousOn φ.extend (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one, ← unitIntervalSet_def]
    exact φ.contDiffOn_extend.continuousOn
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    (a := (0 : ℝ)) (b := 1) hcont
    (fun x hx ↦ by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      exact φ.hasDerivAt_extend_Ioo hx)
    (fun x hx ↦ by
      simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      exact (φ.extend_deriv_pos (mem_unitIntervalSet_iff.mpr ⟨hx.1.le, hx.2.le⟩)).le)
  simpa [g, φ.extend_zero, φ.extend_one] using hsub

/-- Isometric invariance of the squared SRVT `L²` distance under simultaneous reparametrization. -/
theorem curveL2DistSq_srvt_reparam (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveL2DistSq (srvt (c₁.reparam φ)) (srvt (c₂.reparam φ)) =
      curveL2DistSq (srvt c₁) (srvt c₂) :=
  curveL2DistSq_equivariant_reparam srvt srvt_reparam c₁ c₂ φ

/-- Isometric invariance of the SRVT `L²` distance under simultaneous reparametrization. -/
theorem curveL2Dist_srvt_reparam (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveL2Dist (srvt (c₁.reparam φ)) (srvt (c₂.reparam φ)) =
      curveL2Dist (srvt c₁) (srvt c₂) := by
  rw [curveL2Dist_def, curveL2Dist_def, curveL2DistSq_srvt_reparam]

/-- Isometric invariance of the squared curve `Q`-transform `L²` distance under simultaneous
reparametrization. -/
theorem curveL2DistSq_curveQTransform_reparam (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveL2DistSq (curveQTransform (c₁.reparam φ)) (curveQTransform (c₂.reparam φ)) =
      curveL2DistSq (curveQTransform c₁) (curveQTransform c₂) :=
  curveL2DistSq_equivariant_reparam curveQTransform curveQTransform_reparam c₁ c₂ φ

/-- Isometric invariance of the curve `Q`-transform `L²` distance under simultaneous
reparametrization. -/
theorem curveL2Dist_curveQTransform_reparam (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveL2Dist (curveQTransform (c₁.reparam φ)) (curveQTransform (c₂.reparam φ)) =
      curveL2Dist (curveQTransform c₁) (curveQTransform c₂) := by
  rw [curveL2Dist_def, curveL2Dist_def, curveL2DistSq_curveQTransform_reparam]

/-- Squared `L²` SRVT registration energy `E(φ) = ‖R(c₁) - R(c₂ ∘ φ)‖²_{L²}` on `CurveDiffPlus`. -/
def curveSrvtEnergy (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) : ℝ :=
  curveL2DistSq (srvt c₁) (srvt (c₂.reparam φ))

theorem curveSrvtEnergy_def (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveSrvtEnergy c₁ c₂ φ = curveL2DistSq (srvt c₁) (srvt (c₂.reparam φ)) := by rfl

/-- Explicit equivariant integral form `∫_{[0, 1]} ‖q₁(t) - √(φ'(t)) • q₂(φ(t))‖² dt` of
`curveSrvtEnergy`. -/
theorem curveSrvtEnergy_eq_integral (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveSrvtEnergy c₁ c₂ φ =
      ∫ t in unitIntervalSet,
        ‖(srvt c₁).extend t -
          Real.sqrt (derivWithin φ.extend unitIntervalSet t) •
            (srvt c₂).extend (φ.extend t)‖ ^ 2 := by
  rw [curveSrvtEnergy_def, curveL2DistSq_def]
  refine setIntegral_congr_fun measurableSet_unitIntervalSet fun t ht ↦ ?_
  have hEq : (srvt c₂).extend (φ.extend t) = srvt c₂ (φ.eval ⟨t, ht⟩) := by
    rw [(srvt c₂).extend_apply_of_mem (φ.mapsTo_extend ht)]
    exact congrArg (srvt c₂) (Subtype.ext (φ.eval_mk_eq_extend ht).symm)
  rw [(srvt (c₂.reparam φ)).extend_apply_of_mem ht, srvt_reparam, CurveDiffPlus.derivAt_def, hEq]

/-- Squared `L²` curve `Q`-transform registration energy `E_Q(φ) = ‖Q(c₁) - Q(c₂ ∘ φ)‖²_{L²}`. -/
def curveQEnergy (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) : ℝ :=
  curveL2DistSq (curveQTransform c₁) (curveQTransform (c₂.reparam φ))

theorem curveQEnergy_def (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveQEnergy c₁ c₂ φ =
      curveL2DistSq (curveQTransform c₁) (curveQTransform (c₂.reparam φ)) := by rfl

/-- Explicit equivariant integral form `∫_{[0, 1]} ‖q₁(t) - √(φ'(t)) • q₂(φ(t))‖² dt` of
`curveQEnergy`. -/
theorem curveQEnergy_eq_integral (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveQEnergy c₁ c₂ φ =
      ∫ t in unitIntervalSet,
        ‖(curveQTransform c₁).extend t -
          Real.sqrt (derivWithin φ.extend unitIntervalSet t) •
            (curveQTransform c₂).extend (φ.extend t)‖ ^ 2 := by
  rw [curveQEnergy_def, curveL2DistSq_def]
  refine setIntegral_congr_fun measurableSet_unitIntervalSet fun t ht ↦ ?_
  have hEq : (curveQTransform c₂).extend (φ.extend t) =
      curveQTransform c₂ (φ.eval ⟨t, ht⟩) := by
    rw [(curveQTransform c₂).extend_apply_of_mem (φ.mapsTo_extend ht)]
    exact congrArg (curveQTransform c₂) (Subtype.ext (φ.eval_mk_eq_extend ht).symm)
  rw [(curveQTransform (c₂.reparam φ)).extend_apply_of_mem ht, curveQTransform_reparam,
    CurveDiffPlus.derivAt_def, hEq]

private lemma orbitInf_congr {distFn : CurveImmersion d → CurveImmersion d → ℝ}
    (hinv : ∀ x y φ, distFn (x.reparam φ) (y.reparam φ) = distFn x y)
    {c₁ c₂ c₁' c₂' : CurveImmersion d}
    (h₁ : @HasEquiv.Equiv (CurveImmersion d)
      (@instHasEquivOfSetoid _ (curveShapeSetoid d)) c₁ c₁')
    (h₂ : @HasEquiv.Equiv (CurveImmersion d)
      (@instHasEquivOfSetoid _ (curveShapeSetoid d)) c₂ c₂') :
    sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁ (c₂.reparam φ)) =
      sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁' (c₂'.reparam φ)) := by
  rcases h₁ with ⟨ψ₁, rfl⟩; rcases h₂ with ⟨ψ₂, rfl⟩
  congr 1; ext r; constructor
  · rintro ⟨φ, rfl⟩; refine ⟨ψ₂⁻¹ * φ * ψ₁, ?_⟩; dsimp only
    rw [CurveImmersion.reparam_mul (c₂.reparam ψ₂) (ψ₂⁻¹ * φ) ψ₁, ← hinv c₁ _ ψ₁,
      ← CurveImmersion.reparam_mul c₂ ψ₂ (ψ₂⁻¹ * φ)]
    congr 2; group
  · rintro ⟨φ, rfl⟩; refine ⟨ψ₂ * φ * ψ₁⁻¹, ?_⟩; dsimp only
    rw [← hinv (c₁.reparam ψ₁) _ ψ₁⁻¹, ← CurveImmersion.reparam_mul c₁ ψ₁ ψ₁⁻¹, mul_inv_cancel,
      CurveImmersion.reparam_one, ← CurveImmersion.reparam_mul c₂ ψ₂ φ,
      ← CurveImmersion.reparam_mul c₂ (ψ₂ * φ) ψ₁⁻¹]

private lemma orbitInf_self {distFn : CurveImmersion d → CurveImmersion d → ℝ}
    (hnn : ∀ x y, 0 ≤ distFn x y) (hself : ∀ x, distFn x x = 0) (c : CurveImmersion d) :
    sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c (c.reparam φ)) = 0 := by
  have hbdd : BddBelow (Set.range fun φ : CurveDiffPlus ↦ distFn c (c.reparam φ)) :=
    ⟨0, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hnn _ _⟩
  have hle := csInf_le hbdd ⟨1, rfl⟩
  dsimp only at hle
  rw [CurveImmersion.reparam_one, hself] at hle
  exact le_antisymm hle (le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hnn _ _)

private lemma orbitInf_comm {distFn : CurveImmersion d → CurveImmersion d → ℝ}
    (hcomm : ∀ x y, distFn x y = distFn y x)
    (hinv : ∀ x y φ, distFn (x.reparam φ) (y.reparam φ) = distFn x y)
    (c₁ c₂ : CurveImmersion d) :
    sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁ (c₂.reparam φ)) =
      sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₂ (c₁.reparam φ)) := by
  congr 1; ext r; constructor <;>
    (rintro ⟨φ, rfl⟩; refine ⟨φ⁻¹, ?_⟩; dsimp only
     rw [hcomm, ← hinv _ _ φ, ← CurveImmersion.reparam_mul, inv_mul_cancel,
       CurveImmersion.reparam_one])

private lemma orbitInf_triangle {distFn : CurveImmersion d → CurveImmersion d → ℝ}
    (hnn : ∀ x y, 0 ≤ distFn x y) (htri : ∀ x y z, distFn x z ≤ distFn x y + distFn y z)
    (hinv : ∀ x y φ, distFn (x.reparam φ) (y.reparam φ) = distFn x y)
    (c₁ c₂ c₃ : CurveImmersion d) :
    sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁ (c₃.reparam φ)) ≤
      sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁ (c₂.reparam φ)) +
        sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₂ (c₃.reparam φ)) := by
  have hbdd : BddBelow (Set.range fun χ : CurveDiffPlus ↦ distFn c₁ (c₃.reparam χ)) :=
    ⟨0, fun _ ⟨χ, hχ⟩ ↦ hχ ▸ hnn _ _⟩
  have hstep : ∀ φ ψ : CurveDiffPlus,
      sInf (Set.range fun χ : CurveDiffPlus ↦ distFn c₁ (c₃.reparam χ)) ≤
        distFn c₁ (c₂.reparam φ) + distFn c₂ (c₃.reparam ψ) := fun φ ψ ↦
    calc sInf (Set.range fun χ : CurveDiffPlus ↦ distFn c₁ (c₃.reparam χ))
        ≤ distFn c₁ (c₃.reparam (ψ * φ)) := csInf_le hbdd ⟨ψ * φ, rfl⟩
      _ = distFn c₁ ((c₃.reparam ψ).reparam φ) := by rw [CurveImmersion.reparam_mul]
      _ ≤ distFn c₁ (c₂.reparam φ) + distFn (c₂.reparam φ) ((c₃.reparam ψ).reparam φ) :=
          htri _ _ _
      _ = distFn c₁ (c₂.reparam φ) + distFn c₂ (c₃.reparam ψ) := by rw [hinv]
  have h1 : ∀ ψ : CurveDiffPlus,
      sInf (Set.range fun χ : CurveDiffPlus ↦ distFn c₁ (c₃.reparam χ)) -
        distFn c₂ (c₃.reparam ψ) ≤
        sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁ (c₂.reparam φ)) := fun ψ ↦
    le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ by subst hφ; linarith [hstep φ ψ]
  have h2 : sInf (Set.range fun χ : CurveDiffPlus ↦ distFn c₁ (c₃.reparam χ)) -
      sInf (Set.range fun φ : CurveDiffPlus ↦ distFn c₁ (c₂.reparam φ)) ≤
      sInf (Set.range fun ψ : CurveDiffPlus ↦ distFn c₂ (c₃.reparam ψ)) :=
    le_csInf (Set.range_nonempty _) fun _ ⟨ψ, hψ⟩ ↦ by subst hψ; linarith [h1 ψ]
  linarith

private lemma sInf_energy_eq_sq_sInf_sqrt {E : CurveDiffPlus → ℝ} (hE_nn : ∀ φ, 0 ≤ E φ) :
    sInf (Set.range E) = (sInf (Set.range fun φ : CurveDiffPlus ↦ Real.sqrt (E φ))) ^ 2 := by
  set S : Set ℝ := Set.range fun φ : CurveDiffPlus ↦ Real.sqrt (E φ)
  set T : Set ℝ := Set.range E
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨φ, hφ⟩ ↦ hφ ▸ Real.sqrt_nonneg _⟩
  have hT_nn : ∀ r ∈ T, 0 ≤ r := fun _ ⟨φ, hφ⟩ ↦ hφ ▸ hE_nn φ
  have hsS : 0 ≤ sInf S :=
    le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ hφ ▸ Real.sqrt_nonneg _
  apply le_antisymm
  · by_contra hlt; push Not at hlt
    rcases (csInf_lt_iff hS_bdd (Set.range_nonempty _)).mp ((Real.lt_sqrt hsS).mpr hlt) with
      ⟨r, ⟨φ, rfl⟩, hr⟩
    have hT_le : sInf T ≤ (Real.sqrt (E φ)) ^ 2 := by
      rw [Real.sq_sqrt (hE_nn φ)]; exact csInf_le ⟨0, hT_nn⟩ ⟨φ, rfl⟩
    linarith [(Real.lt_sqrt (Real.sqrt_nonneg _)).mp hr]
  · refine le_csInf (Set.range_nonempty _) fun _ ⟨φ, hφ⟩ ↦ ?_
    subst hφ
    calc (sInf S) ^ 2 ≤ (Real.sqrt (E φ)) ^ 2 :=
          pow_le_pow_left₀ hsS (csInf_le hS_bdd ⟨φ, rfl⟩) 2
      _ = E φ := Real.sq_sqrt (hE_nn φ)

/-- Quotient SRVT shape distance `d_S([c₁], [c₂]) = inf_{φ ∈ Diff⁺([0, 1])} ‖R(c₁) - R(c₂ ∘ φ)‖`. -/
def curveSrvtShapeDist : CurveShapeSpace d → CurveShapeSpace d → ℝ :=
  Quotient.lift₂
    (fun c₁ c₂ ↦ sInf (Set.range fun φ : CurveDiffPlus ↦
      curveL2Dist (srvt c₁) (srvt (c₂.reparam φ))))
    fun _ _ _ _ ↦ orbitInf_congr (distFn := fun x y ↦ curveL2Dist (srvt x) (srvt y))
      curveL2Dist_srvt_reparam

@[simp, grind =]
theorem curveSrvtShapeDist_mk (c₁ c₂ : CurveImmersion d) :
    curveSrvtShapeDist (Quotient.mk (curveShapeSetoid d) c₁)
      (Quotient.mk (curveShapeSetoid d) c₂) =
      sInf (Set.range fun φ : CurveDiffPlus ↦ curveL2Dist (srvt c₁) (srvt (c₂.reparam φ))) := by
  rfl

/-- Nonnegativity of `curveSrvtShapeDist`. -/
theorem curveSrvtShapeDist_nonneg (x y : CurveShapeSpace d) : 0 ≤ curveSrvtShapeDist x y := by
  refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
  rw [curveSrvtShapeDist_mk]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨_, h⟩ ↦ h ▸ curveL2Dist_nonneg _ _

@[simp, grind =]
theorem curveSrvtShapeDist_self (x : CurveShapeSpace d) : curveSrvtShapeDist x x = 0 := by
  refine Quotient.inductionOn x fun c ↦ ?_
  rw [curveSrvtShapeDist_mk]
  exact orbitInf_self (distFn := fun a b ↦ curveL2Dist (srvt a) (srvt b))
    (fun _ _ ↦ curveL2Dist_nonneg _ _) (fun _ ↦ curveL2Dist_self _) c

/-- Symmetry of `curveSrvtShapeDist`. -/
theorem curveSrvtShapeDist_comm (x y : CurveShapeSpace d) :
    curveSrvtShapeDist x y = curveSrvtShapeDist y x := by
  refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
  rw [curveSrvtShapeDist_mk, curveSrvtShapeDist_mk]
  exact orbitInf_comm (distFn := fun a b ↦ curveL2Dist (srvt a) (srvt b))
    (fun _ _ ↦ curveL2Dist_comm _ _) curveL2Dist_srvt_reparam c₁ c₂

/-- Triangle inequality for `curveSrvtShapeDist` on `CurveShapeSpace d`. -/
theorem curveSrvtShapeDist_triangle (x y z : CurveShapeSpace d) :
    curveSrvtShapeDist x z ≤ curveSrvtShapeDist x y + curveSrvtShapeDist y z := by
  refine Quotient.inductionOn₃ x y z fun c₁ c₂ c₃ ↦ ?_
  rw [curveSrvtShapeDist_mk, curveSrvtShapeDist_mk, curveSrvtShapeDist_mk]
  exact orbitInf_triangle (distFn := fun a b ↦ curveL2Dist (srvt a) (srvt b))
    (fun _ _ ↦ curveL2Dist_nonneg _ _) (fun _ _ _ ↦ curveL2Dist_triangle _ _ _)
    curveL2Dist_srvt_reparam c₁ c₂ c₃

/-- Canonical SRVT quotient `PseudoMetricSpace` structure on `CurveShapeSpace d`. -/
instance instPseudoMetricSpaceCurveShapeSpace : PseudoMetricSpace (CurveShapeSpace d) where
  dist := curveSrvtShapeDist
  dist_self := curveSrvtShapeDist_self
  dist_comm := curveSrvtShapeDist_comm
  dist_triangle := curveSrvtShapeDist_triangle

/-- Quotient curve `Q`-transform shape distance
`d_Q([c₁], [c₂]) = inf_{φ ∈ Diff⁺([0, 1])} ‖Q(c₁) - Q(c₂ ∘ φ)‖`. -/
def curveQShapeDist : CurveShapeSpace d → CurveShapeSpace d → ℝ :=
  Quotient.lift₂
    (fun c₁ c₂ ↦ sInf (Set.range fun φ : CurveDiffPlus ↦
      curveL2Dist (curveQTransform c₁) (curveQTransform (c₂.reparam φ))))
    fun _ _ _ _ ↦ orbitInf_congr (distFn := fun x y ↦ curveL2Dist (curveQTransform x)
      (curveQTransform y)) curveL2Dist_curveQTransform_reparam

@[simp, grind =]
theorem curveQShapeDist_mk (c₁ c₂ : CurveImmersion d) :
    curveQShapeDist (Quotient.mk (curveShapeSetoid d) c₁)
      (Quotient.mk (curveShapeSetoid d) c₂) =
      sInf (Set.range fun φ : CurveDiffPlus ↦
        curveL2Dist (curveQTransform c₁) (curveQTransform (c₂.reparam φ))) := by
  rfl

/-- Nonnegativity of `curveQShapeDist`. -/
theorem curveQShapeDist_nonneg (x y : CurveShapeSpace d) : 0 ≤ curveQShapeDist x y := by
  refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
  rw [curveQShapeDist_mk]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨_, h⟩ ↦ h ▸ curveL2Dist_nonneg _ _

@[simp, grind =]
theorem curveQShapeDist_self (x : CurveShapeSpace d) : curveQShapeDist x x = 0 := by
  refine Quotient.inductionOn x fun c ↦ ?_
  rw [curveQShapeDist_mk]
  exact orbitInf_self (distFn := fun a b ↦ curveL2Dist (curveQTransform a) (curveQTransform b))
    (fun _ _ ↦ curveL2Dist_nonneg _ _) (fun _ ↦ curveL2Dist_self _) c

/-- Symmetry of `curveQShapeDist`. -/
theorem curveQShapeDist_comm (x y : CurveShapeSpace d) :
    curveQShapeDist x y = curveQShapeDist y x := by
  refine Quotient.inductionOn₂ x y fun c₁ c₂ ↦ ?_
  rw [curveQShapeDist_mk, curveQShapeDist_mk]
  exact orbitInf_comm (distFn := fun a b ↦ curveL2Dist (curveQTransform a) (curveQTransform b))
    (fun _ _ ↦ curveL2Dist_comm _ _) curveL2Dist_curveQTransform_reparam c₁ c₂

/-- Triangle inequality for `curveQShapeDist` on `CurveShapeSpace d`. -/
theorem curveQShapeDist_triangle (x y z : CurveShapeSpace d) :
    curveQShapeDist x z ≤ curveQShapeDist x y + curveQShapeDist y z := by
  refine Quotient.inductionOn₃ x y z fun c₁ c₂ c₃ ↦ ?_
  rw [curveQShapeDist_mk, curveQShapeDist_mk, curveQShapeDist_mk]
  exact orbitInf_triangle (distFn := fun a b ↦ curveL2Dist (curveQTransform a) (curveQTransform b))
    (fun _ _ ↦ curveL2Dist_nonneg _ _) (fun _ _ _ ↦ curveL2Dist_triangle _ _ _)
    curveL2Dist_curveQTransform_reparam c₁ c₂ c₃

/-- Type wrapper around `CurveShapeSpace d` carrying the quotient `Q`-transform pseudometric. -/
structure CurveQShapeSpace (d : ℕ) where
  /-- Construct an element of `CurveQShapeSpace d` from an unparametrized curve shape class. -/
  ofQuotient ::
  /-- Underlying element of `CurveShapeSpace d`. -/
  toQuotient : CurveShapeSpace d

/-- `PseudoMetricSpace` structure on `CurveQShapeSpace d` induced by `curveQShapeDist`. -/
instance instPseudoMetricSpaceCurveQShapeSpace : PseudoMetricSpace (CurveQShapeSpace d) where
  dist x y := curveQShapeDist x.toQuotient y.toQuotient
  dist_self x := curveQShapeDist_self x.toQuotient
  dist_comm x y := curveQShapeDist_comm x.toQuotient y.toQuotient
  dist_triangle x y z := curveQShapeDist_triangle x.toQuotient y.toQuotient z.toQuotient

/-- Infimum of the SRVT registration energy `curveSrvtEnergy c₁ c₂` equals the squared quotient
SRVT shape distance. -/
theorem sInf_curveSrvtEnergy_eq_sq (c₁ c₂ : CurveImmersion d) :
    sInf (Set.range (curveSrvtEnergy c₁ c₂)) =
      (curveSrvtShapeDist (Quotient.mk (curveShapeSetoid d) c₁)
        (Quotient.mk (curveShapeSetoid d) c₂)) ^ 2 := by
  rw [curveSrvtShapeDist_mk]
  have h1 : curveSrvtEnergy c₁ c₂ =
      fun φ : CurveDiffPlus ↦ curveL2DistSq (srvt c₁) (srvt (c₂.reparam φ)) :=
    funext (curveSrvtEnergy_def c₁ c₂)
  have h2 : (fun φ : CurveDiffPlus ↦ curveL2Dist (srvt c₁) (srvt (c₂.reparam φ))) =
      fun φ ↦ Real.sqrt (curveL2DistSq (srvt c₁) (srvt (c₂.reparam φ))) :=
    funext fun φ ↦ curveL2Dist_def _ _
  rw [h1, h2]
  exact sInf_energy_eq_sq_sInf_sqrt fun φ ↦ curveL2DistSq_nonneg (srvt c₁) (srvt (c₂.reparam φ))

/-- Infimum of the curve `Q`-transform registration energy `curveQEnergy c₁ c₂` equals the squared
quotient `Q`-transform shape distance. -/
theorem sInf_curveQEnergy_eq_sq (c₁ c₂ : CurveImmersion d) :
    sInf (Set.range (curveQEnergy c₁ c₂)) =
      (curveQShapeDist (Quotient.mk (curveShapeSetoid d) c₁)
        (Quotient.mk (curveShapeSetoid d) c₂)) ^ 2 := by
  rw [curveQShapeDist_mk]
  have h1 : curveQEnergy c₁ c₂ =
      fun φ : CurveDiffPlus ↦ curveL2DistSq (curveQTransform c₁) (curveQTransform (c₂.reparam φ)) :=
    funext (curveQEnergy_def c₁ c₂)
  have h2 : (fun φ : CurveDiffPlus ↦
        curveL2Dist (curveQTransform c₁) (curveQTransform (c₂.reparam φ))) =
      fun φ ↦ Real.sqrt (curveL2DistSq (curveQTransform c₁) (curveQTransform (c₂.reparam φ))) :=
    funext fun φ ↦ curveL2Dist_def _ _
  rw [h1, h2]
  exact sInf_energy_eq_sq_sInf_sqrt fun φ ↦
    curveL2DistSq_nonneg (curveQTransform c₁) (curveQTransform (c₂.reparam φ))

end CurveMetrics

end Papers.arxiv_2207_11141
