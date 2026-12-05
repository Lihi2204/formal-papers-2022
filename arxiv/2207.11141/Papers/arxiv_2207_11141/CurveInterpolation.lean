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

public import Papers.arxiv_2207_11141.CurveShapeSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# SRVT Curve Geodesics, Convex Shape Interpolation, and Analytic Curve Registration Benchmark

Inverse square-root velocity transform, SRVT constant-speed geodesic curve interpolation, direct
and reparametrized convex curve interpolation, and the analytic figure-eight Lissajous curve
registration benchmark:

* `Papers.arxiv_2207_11141.srvtInv`, `Papers.arxiv_2207_11141.srvtInvCurve`:
  integral SRVT inverse $\mathcal{R}^{-1}(q)(x) = \int_0^x \|q(\xi)\| \cdot q(\xi)\, d\xi$ valued
  in $C^1([0, 1], \mathbb{R}^d)$ for arbitrary smooth $q$, left-inverse identity
  $\mathcal{R}^{-1}(\mathcal{R}(c))(t) = c(t) - c(0)$, smooth immersion lift `srvtInvCurve` for
  everywhere-nonvanishing $q$, and exact right-inverse identity $\mathcal{R}(\mathcal{R}^{-1}(q)) =
  q$.
* `Papers.arxiv_2207_11141.curveSrvtGeodesic`: SRVT geodesic curve interpolation
  $\tau \mapsto \mathcal{R}^{-1}(\tau \mathcal{R}(c_1) + (1 - \tau) \mathcal{R}(c_2))$ under the
  pointwise nonvanishing hypothesis, with endpoint evaluations, exact constant-speed SRVT $L^2$
  distance identity, and segment distance additivity.
* `Papers.arxiv_2207_11141.curveLinearInterp`,
  `Papers.arxiv_2207_11141.curveReparamLinearInterp`: direct and reparametrized convex curve
  interpolations valued in `CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`.
* `Papers.arxiv_2207_11141.lissajousCurve`, `Papers.arxiv_2207_11141.section51StatedPhi`,
  `Papers.arxiv_2207_11141.section51Phi`, `Papers.arxiv_2207_11141.section51CurveDiff`:
  the figure-eight Lissajous immersion $c(t) = (\cos(2\pi t), \sin(4\pi t))$, the endpoint
  discrepancy proof for the printed analytic formula `section51StatedPhi`, the endpoint-normalized
  diffeomorphism `section51CurveDiff : CurveDiffPlus`, and zero quotient SRVT and $Q$-transform
  shape distances between `lissajousCurve.reparam section51CurveDiff` and `lissajousCurve`, proved
  under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2207_11141.srvtInv`, `Papers.arxiv_2207_11141.srvtInv_zero`,
  `Papers.arxiv_2207_11141.srvtInv_srvt`, `Papers.arxiv_2207_11141.srvtInvCurve`,
  `Papers.arxiv_2207_11141.srvt_srvtInvCurve`.
* `Papers.arxiv_2207_11141.curveSrvtGeodesic`,
  `Papers.arxiv_2207_11141.srvt_curveSrvtGeodesic`,
  `Papers.arxiv_2207_11141.curveSrvtGeodesic_zero`,
  `Papers.arxiv_2207_11141.curveSrvtGeodesic_one`,
  `Papers.arxiv_2207_11141.curveL2DistSq_srvt_curveSrvtGeodesic`,
  `Papers.arxiv_2207_11141.curveL2Dist_srvt_curveSrvtGeodesic`,
  `Papers.arxiv_2207_11141.curveL2Dist_srvt_curveSrvtGeodesic_add_endpoints`,
  `Papers.arxiv_2207_11141.curveSrvtGeodesic_nonvacuity`.
* `Papers.arxiv_2207_11141.curveLinearInterp`,
  `Papers.arxiv_2207_11141.curveReparamLinearInterp`.
* `Papers.arxiv_2207_11141.lissajousCurve`,
  `Papers.arxiv_2207_11141.section51_log_arg_pos`,
  `Papers.arxiv_2207_11141.section51StatedPhi`,
  `Papers.arxiv_2207_11141.section51StatedPhi_endpoint_discrepancy`,
  `Papers.arxiv_2207_11141.section51Phi`,
  `Papers.arxiv_2207_11141.section51CurveDiff`,
  `Papers.arxiv_2207_11141.section51CurveDiff_ne_one`,
  `Papers.arxiv_2207_11141.lissajousCurve_reparam_section51CurveDiff_ne`,
  `Papers.arxiv_2207_11141.lissajousCurve_reparam_section51CurveDiff_srvtShapeDist`,
  `Papers.arxiv_2207_11141.lissajousCurve_reparam_section51CurveDiff_qShapeDist`.

## Source correspondence

* `main.tex` (`arXiv:2207.11141v2`):
  * Section 5.3 (, eqs. (5.11)–(5.13),
    , lines 1061–1085): `srvtInv`, `srvtInv_srvt`, `srvtInvCurve`,
    `srvt_srvtInvCurve`, `curveSrvtGeodesic`, `srvt_curveSrvtGeodesic`,
    `curveL2Dist_srvt_curveSrvtGeodesic`, `curveLinearInterp`, `curveReparamLinearInterp`.
  * Section 6.1 (, eq. (6.1) ,
    lines 1112–1121): `lissajousCurve`, `section51_log_arg_pos`, `section51StatedPhi`,
    `section51StatedPhi_endpoint_discrepancy`, `section51Phi`, `section51CurveDiff`,
    `section51CurveDiff_ne_one`, `lissajousCurve_reparam_section51CurveDiff_srvtShapeDist`,
    `lissajousCurve_reparam_section51CurveDiff_qShapeDist`.

## Formalization notes

* Section 6.1 (`main.tex`, line 1118, eq. (6.1), `arXiv:2207.11141v2`; see
  `Papers/arxiv_2207_11141/README.md`): the printed test formula $\varphi(t) =
  \frac{\log(20 t + 1)}{2 \log 21} + \frac{1 + \tanh(20(t - 0.5))}{4 \tanh 10}$ satisfies
  $\varphi(0) = \frac{1 - \tanh 10}{4 \tanh 10} > 0$ and $\varphi(1) =
  1 + \frac{1 - \tanh 10}{4 \tanh 10} > 1$, so it does not map $[0, 1]$ into $[0, 1]$
  (`section51StatedPhi_endpoint_discrepancy`). Replacing the numerator constant $1$ by $\tanh 10$
  gives the exact affine normalization `section51Phi` belonging to `CurveDiffPlus`
  (`section51CurveDiff`).
-/

public noncomputable section

open Filter Function LocallyConvex MeasureTheory Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2207_11141

/-! ### 1. SRVT Inverse and Smooth Immersion Lift -/

section SrvtInverse

variable {d : ℕ}

private lemma hasDerivWithinAt_integral_unitInterval {g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : ContinuousOn g unitIntervalSet) {x : ℝ} (hx : x ∈ unitIntervalSet) :
    HasDerivWithinAt (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (g x) unitIntervalSet x := by
  have hx' : 0 ≤ x ∧ x ≤ 1 := mem_unitIntervalSet_iff.mp hx
  have hsub : Icc (0 : ℝ) x ⊆ unitIntervalSet := fun _ hz ↦
    mem_unitIntervalSet_iff.mpr ⟨hz.1, hz.2.trans hx'.2⟩
  have hint : IntervalIntegrable g volume 0 x := (hg.mono hsub).intervalIntegrable_of_Icc hx'.1
  rcases eq_or_lt_of_le hx'.1 with rfl | hx0
  · have hd : HasDerivWithinAt (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (g 0) (Ici 0) 0 := by
      rw [unitIntervalSet_def] at hg
      exact intervalIntegral.integral_hasDerivWithinAt_right hint
        ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 0).filter_mono
          (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT zero_lt_one)))
        ((hg 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT zero_lt_one))
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, HasFDerivWithinAt, unitIntervalSet_def,
      nhdsWithin_Icc_eq_nhdsGE zero_lt_one]
    exact hd.hasFDerivWithinAt
  · rcases eq_or_lt_of_le hx'.2 with rfl | hx1
    · have hd : HasDerivWithinAt (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (g 1) (Iic 1) 1 := by
        rw [unitIntervalSet_def] at hg
        exact intervalIntegral.integral_hasDerivWithinAt_right hint
          ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc 1).filter_mono
            (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLE zero_lt_one)))
          ((hg 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE zero_lt_one))
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt, HasFDerivWithinAt, unitIntervalSet_def,
        nhdsWithin_Icc_eq_nhdsLE zero_lt_one]
      exact hd.hasFDerivWithinAt
    · rw [unitIntervalSet_def] at hg
      exact (intervalIntegral.integral_hasDerivAt_right hint
        ((hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
          (by rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hx0 hx1)]))
        ((hg x ⟨hx0.le, hx1.le⟩).continuousAt (Icc_mem_nhds hx0 hx1))).hasDerivWithinAt

private lemma contDiffOn_srvtInvRaw
    (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    ContDiffOn ℝ 1 (fun x ↦ ∫ ξ in (0 : ℝ)..x, ‖q.extend ξ‖ • q.extend ξ) unitIntervalSet := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ ‖q.extend ξ‖ • q.extend ξ
  have hg_cont : ContinuousOn g unitIntervalSet :=
    q.contDiffOn_extend.continuousOn.norm.smul q.contDiffOn_extend.continuousOn
  have hF : ∀ x ∈ unitIntervalSet,
      HasDerivWithinAt (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (g x) unitIntervalSet x :=
    fun _ hx ↦ hasDerivWithinAt_integral_unitInterval hg_cont hx
  refine (contDiffOn_succ_iff_derivWithin uniqueDiffOn_unitIntervalSet (n := 0)).mpr
    ⟨fun x hx ↦ (hF x hx).differentiableWithinAt, by simp, contDiffOn_zero.mpr
      (hg_cont.congr fun x hx ↦ (hF x hx).derivWithin (uniqueDiffOn_unitIntervalSet x hx))⟩

/-- Integral SRVT inverse `R⁻¹(q)(x) = ∫₀ˣ ‖q(ξ)‖ • q(ξ) dξ` mapping a smooth map `q` on `[0, 1]`
to a bundled `C¹` curve on `[0, 1]`. -/
def srvtInv (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    CompactContDiffMap 1 unitIntervalSet (EuclideanSpace ℝ (Fin d)) :=
  CompactContDiffMap.ofContDiffOn
    (fun x ↦ ∫ ξ in (0 : ℝ)..x, ‖q.extend ξ‖ • q.extend ξ) (contDiffOn_srvtInvRaw q)

@[simp, grind =]
theorem srvtInv_apply (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (t : unitIntervalSet) :
    srvtInv q t = ∫ ξ in (0 : ℝ)..t.1, ‖q.extend ξ‖ • q.extend ξ := by rfl

theorem srvtInv_coe_def (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    (srvtInv q : unitIntervalSet → EuclideanSpace ℝ (Fin d)) =
      fun t ↦ ∫ ξ in (0 : ℝ)..t.1, ‖q.extend ξ‖ • q.extend ξ := funext (srvtInv_apply q)

@[simp, grind =]
theorem srvtInv_zero :
    srvtInv (0 : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) = 0 := by
  ext t; simp [CompactContDiffMap.extend_zero]

/-- Basepoint normalization `R⁻¹(q)(0) = 0` for every smooth map `q` on `[0, 1]`. -/
@[grind =]
theorem srvtInv_basepoint (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))) :
    srvtInv q ⟨0, zero_mem_unitIntervalSet⟩ = 0 := by simp

private lemma norm_smul_srvt_eq (c : CurveImmersion d) (t : unitIntervalSet) :
    ‖srvt c t‖ • srvt c t = c.derivAt t := by
  have hpos := norm_pos_iff.mpr (c.derivAt_ne_zero t)
  have hspos := Real.sqrt_pos.mpr hpos
  simp only [srvt_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hspos), smul_smul]
  rw [show (Real.sqrt ‖c.derivAt t‖)⁻¹ * ‖c.derivAt t‖ * (Real.sqrt ‖c.derivAt t‖)⁻¹ = 1 by
    have hsq := Real.mul_self_sqrt hpos.le; field_simp [hspos.ne']; linarith, one_smul]

/-- Left-inverse identity up to translation: `R⁻¹(R(c))(t) = c(t) - c(0)` for every smooth curve
immersion `c` and `t ∈ [0, 1]`. -/
theorem srvtInv_srvt (c : CurveImmersion d) (t : unitIntervalSet) :
    srvtInv (srvt c) t = c t - c ⟨0, zero_mem_unitIntervalSet⟩ := by
  rw [srvtInv_apply]
  have ht' : 0 ≤ t.1 ∧ t.1 ≤ 1 := mem_unitIntervalSet_iff.mp t.2
  have hsub : Icc (0 : ℝ) t.1 ⊆ unitIntervalSet := fun _ hz ↦
    mem_unitIntervalSet_iff.mpr ⟨hz.1, hz.2.trans ht'.2⟩
  have hcongr : EqOn (fun ξ ↦ ‖(srvt c).extend ξ‖ • (srvt c).extend ξ)
      (derivWithin c.extend unitIntervalSet) (uIcc (0 : ℝ) t.1) := fun ξ hξ ↦ by
    rw [uIcc_of_le ht'.1] at hξ
    simpa [(srvt c).extend_apply_of_mem (hsub hξ), CurveImmersion.derivAt_def] using
      norm_smul_srvt_eq c ⟨ξ, hsub hξ⟩
  rw [intervalIntegral.integral_congr hcongr]
  have hd_cont : ContinuousOn (derivWithin c.extend unitIntervalSet) unitIntervalSet :=
    ((contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mp
      c.contDiffOn_extend).2.continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht'.1
    (c.contDiffOn_extend.continuousOn.mono hsub)
    (fun ξ hξ ↦ by
      have hnhds : unitIntervalSet ∈ 𝓝 ξ := by
        rw [unitIntervalSet_def]; exact Icc_mem_nhds hξ.1 (lt_of_lt_of_le hξ.2 ht'.2)
      exact (c.hasDerivWithinAt_extend (hsub (Ioo_subset_Icc_self hξ))).hasDerivAt hnhds)
    ((hd_cont.mono hsub).intervalIntegrable_of_Icc ht'.1)
  rwa [c.extend_coe t, c.extend_of_mem zero_mem_unitIntervalSet] at hint

private lemma contDiffOn_srvtInvSmooth
    (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (hq : ∀ t : unitIntervalSet, q t ≠ 0) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ ξ in (0 : ℝ)..x, ‖q.extend ξ‖ • q.extend ξ) unitIntervalSet := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ ‖q.extend ξ‖ • q.extend ξ
  have hg_smooth : ContDiffOn ℝ ∞ g unitIntervalSet :=
    (q.contDiffOn_extend.norm ℝ fun x hx ↦ by
      rw [q.extend_apply_of_mem hx]; exact hq ⟨x, hx⟩).smul q.contDiffOn_extend
  have hF : ∀ x ∈ unitIntervalSet,
      HasDerivWithinAt (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (g x) unitIntervalSet x :=
    fun _ hx ↦ hasDerivWithinAt_integral_unitInterval hg_smooth.continuousOn hx
  exact (contDiffOn_infty_iff_derivWithin uniqueDiffOn_unitIntervalSet).mpr
    ⟨fun x hx ↦ (hF x hx).differentiableWithinAt,
      hg_smooth.congr fun x hx ↦ (hF x hx).derivWithin (uniqueDiffOn_unitIntervalSet x hx)⟩

/-- Smooth curve immersion `R⁻¹(q) ∈ CurveImmersion d` reconstructed from an everywhere-nonvanishing
smooth map `q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`. -/
def srvtInvCurve (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (hq : ∀ t : unitIntervalSet, q t ≠ 0) : CurveImmersion d where
  toCompactContDiffMap := CompactContDiffMap.ofContDiffOn
    (fun x ↦ ∫ ξ in (0 : ℝ)..x, ‖q.extend ξ‖ • q.extend ξ) (contDiffOn_srvtInvSmooth q hq)
  deriv_ne_zero x hx := by
    let g : ℝ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ ‖q.extend ξ‖ • q.extend ξ
    have hg_cont : ContinuousOn g unitIntervalSet :=
      q.contDiffOn_extend.continuousOn.norm.smul q.contDiffOn_extend.continuousOn
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) (contDiffOn_srvtInvSmooth q hq)
    rw [((hasDerivWithinAt_integral_unitInterval hg_cont hx).congr hEq (hEq hx)).derivWithin
      (uniqueDiffOn_unitIntervalSet x hx)]
    simp only [g, q.extend_apply_of_mem hx]
    exact smul_ne_zero (norm_pos_iff.mpr (hq ⟨x, hx⟩)).ne' (hq ⟨x, hx⟩)

@[simp, grind =]
theorem srvtInvCurve_apply (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (hq : ∀ t : unitIntervalSet, q t ≠ 0) (t : unitIntervalSet) :
    srvtInvCurve q hq t = srvtInv q t := by rfl

/-- Velocity vector of `srvtInvCurve q hq`: `(R⁻¹(q))'(t) = ‖q(t)‖ • q(t)`. -/
theorem derivAt_srvtInvCurve (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (hq : ∀ t : unitIntervalSet, q t ≠ 0) (t : unitIntervalSet) :
    (srvtInvCurve q hq).derivAt t = ‖q t‖ • q t := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun ξ ↦ ‖q.extend ξ‖ • q.extend ξ
  have hg_cont : ContinuousOn g unitIntervalSet :=
    q.contDiffOn_extend.continuousOn.norm.smul q.contDiffOn_extend.continuousOn
  have hEq : EqOn (srvtInvCurve q hq).extend (fun u ↦ ∫ ξ in (0 : ℝ)..u, g ξ) unitIntervalSet := by
    rw [(srvtInvCurve q hq).extend_def]
    exact CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet) _
      (contDiffOn_srvtInvSmooth q hq)
  rw [CurveImmersion.derivAt_def,
    ((hasDerivWithinAt_integral_unitInterval hg_cont t.2).congr hEq (hEq t.2)).derivWithin
      (uniqueDiffOn_unitIntervalSet t.1 t.2)]
  dsimp only [g]; rw [q.extend_coe t]

/-- Right-inverse identity: `R(R⁻¹(q)) = q` for every everywhere-nonvanishing smooth map `q`. -/
@[simp, grind =]
theorem srvt_srvtInvCurve (q : CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)))
    (hq : ∀ t : unitIntervalSet, q t ≠ 0) :
    srvt (srvtInvCurve q hq) = q := by
  ext t
  have hpos := norm_pos_iff.mpr (hq t)
  simp only [srvt_apply, derivAt_srvtInvCurve, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
    ← sq, Real.sqrt_sq hpos.le, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

end SrvtInverse

/-! ### 2. SRVT Geodesic Curve Interpolation and Constant-Speed Distance Identity -/

section SrvtGeodesic

variable {d : ℕ}

/-- SRVT geodesic curve interpolation `τ ↦ R⁻¹(τ R(c₁) + (1 - τ) R(c₂))` between smooth curve
immersions `c₁, c₂ : CurveImmersion d` under the pointwise nonvanishing condition
`∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0`. -/
def curveSrvtGeodesic (c₁ c₂ : CurveImmersion d) (τ : ℝ)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) :
    CurveImmersion d :=
  srvtInvCurve (τ • srvt c₁ + (1 - τ) • srvt c₂) fun x ↦ by simpa using hτ x

theorem curveSrvtGeodesic_def (c₁ c₂ : CurveImmersion d) (τ : ℝ)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) :
    curveSrvtGeodesic c₁ c₂ τ hτ =
      srvtInvCurve (τ • srvt c₁ + (1 - τ) • srvt c₂) (fun x ↦ by simpa using hτ x) := by rfl

@[simp, grind =]
theorem curveSrvtGeodesic_apply (c₁ c₂ : CurveImmersion d) (τ : ℝ)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0)
    (t : unitIntervalSet) :
    curveSrvtGeodesic c₁ c₂ τ hτ t = srvtInv (τ • srvt c₁ + (1 - τ) • srvt c₂) t := by rfl

/-- The SRVT of `curveSrvtGeodesic c₁ c₂ τ hτ` is the affine combination
`τ • srvt c₁ + (1 - τ) • srvt c₂`. -/
@[simp, grind =]
theorem srvt_curveSrvtGeodesic (c₁ c₂ : CurveImmersion d) (τ : ℝ)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) :
    srvt (curveSrvtGeodesic c₁ c₂ τ hτ) = τ • srvt c₁ + (1 - τ) • srvt c₂ :=
  srvt_srvtInvCurve _ _

/-- Left endpoint identity at `τ = 0`: `curveSrvtGeodesic c₁ c₂ 0 _ t = c₂ t - c₂ 0`. -/
theorem curveSrvtGeodesic_zero (c₁ c₂ : CurveImmersion d) (t : unitIntervalSet) :
    curveSrvtGeodesic c₁ c₂ 0 (fun x ↦ by simpa using srvt_ne_zero c₂ x) t =
      c₂ t - c₂ ⟨0, zero_mem_unitIntervalSet⟩ := by
  rw [curveSrvtGeodesic_apply, zero_smul, sub_zero, one_smul, zero_add, srvtInv_srvt]

/-- Right endpoint identity at `τ = 1`: `curveSrvtGeodesic c₁ c₂ 1 _ t = c₁ t - c₁ 0`. -/
theorem curveSrvtGeodesic_one (c₁ c₂ : CurveImmersion d) (t : unitIntervalSet) :
    curveSrvtGeodesic c₁ c₂ 1 (fun x ↦ by simpa using srvt_ne_zero c₁ x) t =
      c₁ t - c₁ ⟨0, zero_mem_unitIntervalSet⟩ := by
  rw [curveSrvtGeodesic_apply, one_smul, sub_self, zero_smul, add_zero, srvtInv_srvt]

/-- Squared constant-speed geodesic distance identity in SRVT space:
`curveL2DistSq (srvt (γ σ)) (srvt (γ τ)) = (τ - σ)^2 * curveL2DistSq (srvt c₁) (srvt c₂)`. -/
theorem curveL2DistSq_srvt_curveSrvtGeodesic (c₁ c₂ : CurveImmersion d) (σ τ : ℝ)
    (hσ : ∀ x : unitIntervalSet, σ • srvt c₁ x + (1 - σ) • srvt c₂ x ≠ 0)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) :
    curveL2DistSq (srvt (curveSrvtGeodesic c₁ c₂ σ hσ))
        (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) =
      (τ - σ) ^ 2 * curveL2DistSq (srvt c₁) (srvt c₂) := by
  rw [srvt_curveSrvtGeodesic, srvt_curveSrvtGeodesic, curveL2DistSq_def, curveL2DistSq_def,
    ← MeasureTheory.integral_const_mul]
  refine setIntegral_congr_fun isClosed_unitIntervalSet.measurableSet fun x _ ↦ ?_
  simp only [CompactContDiffMap.extend_add, CompactContDiffMap.extend_smul, Pi.add_apply,
    Pi.smul_apply]
  have hdiff : (σ • (srvt c₁).extend x + (1 - σ) • (srvt c₂).extend x) -
      (τ • (srvt c₁).extend x + (1 - τ) • (srvt c₂).extend x) =
      (σ - τ) • ((srvt c₁).extend x - (srvt c₂).extend x) := by module
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

/-- Constant-speed geodesic distance identity in SRVT space:
`curveL2Dist (srvt (γ σ)) (srvt (γ τ)) = |τ - σ| * curveL2Dist (srvt c₁) (srvt c₂)`. -/
theorem curveL2Dist_srvt_curveSrvtGeodesic (c₁ c₂ : CurveImmersion d) (σ τ : ℝ)
    (hσ : ∀ x : unitIntervalSet, σ • srvt c₁ x + (1 - σ) • srvt c₂ x ≠ 0)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) :
    curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ σ hσ))
        (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) =
      |τ - σ| * curveL2Dist (srvt c₁) (srvt c₂) := by
  rw [curveL2Dist_def, curveL2Dist_def, curveL2DistSq_srvt_curveSrvtGeodesic,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

/-- Geodesic metric additivity along `[0, 1]`: for every `τ ∈ [0, 1]` satisfying the nonvanishing
condition, the sum of SRVT distances from `c₂` to `curveSrvtGeodesic c₁ c₂ τ hτ` and from
`curveSrvtGeodesic c₁ c₂ τ hτ` to `c₁` equals `curveL2Dist (srvt c₁) (srvt c₂)`. -/
theorem curveL2Dist_srvt_curveSrvtGeodesic_add_endpoints (c₁ c₂ : CurveImmersion d) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hτ : ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) :
    curveL2Dist (srvt c₂) (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) +
        curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) (srvt c₁) =
      curveL2Dist (srvt c₁) (srvt c₂) := by
  have h0 : ∀ x : unitIntervalSet, (0 : ℝ) • srvt c₁ x + ((1 : ℝ) - 0) • srvt c₂ x ≠ 0 :=
    fun x ↦ by simpa using srvt_ne_zero c₂ x
  have h1 : ∀ x : unitIntervalSet, (1 : ℝ) • srvt c₁ x + ((1 : ℝ) - 1) • srvt c₂ x ≠ 0 :=
    fun x ↦ by simpa using srvt_ne_zero c₁ x
  have hEq0 : srvt (curveSrvtGeodesic c₁ c₂ 0 h0) = srvt c₂ := by simp
  have hEq1 : srvt (curveSrvtGeodesic c₁ c₂ 1 h1) = srvt c₁ := by simp
  calc curveL2Dist (srvt c₂) (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) +
        curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) (srvt c₁)
      = curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ 0 h0)) (srvt (curveSrvtGeodesic c₁ c₂ τ hτ)) +
          curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ τ hτ))
            (srvt (curveSrvtGeodesic c₁ c₂ 1 h1)) := by rw [hEq0, hEq1]
    _ = |τ - 0| * curveL2Dist (srvt c₁) (srvt c₂) +
          |1 - τ| * curveL2Dist (srvt c₁) (srvt c₂) := by
        rw [curveL2Dist_srvt_curveSrvtGeodesic, curveL2Dist_srvt_curveSrvtGeodesic]
    _ = curveL2Dist (srvt c₁) (srvt c₂) := by
        rw [sub_zero, abs_of_nonneg hτ0, abs_of_nonneg (sub_nonneg.mpr hτ1)]; ring

/-- Non-vacuity witness for `curveSrvtGeodesic` at `τ = 1 / 2 ∈ (0, 1)`: the two distinct smooth
immersions `c₁(t) = (t, 0)` and `c₂(t) = (t, t)` lie in distinct `CurveDiffPlus` orbits, satisfy
the pointwise nonvanishing hypothesis for every `τ ∈ [0, 1]`, have positive `L²` SRVT distance,
and yield a constant-speed geodesic midpoint realizing metric additivity. -/
theorem curveSrvtGeodesic_nonvacuity :
    ∃ c₁ c₂ : CurveImmersion 2,
      c₁ ≠ c₂ ∧
      ¬ (curveShapeSetoid 2).r c₁ c₂ ∧
      (∀ τ ∈ Set.Icc (0 : ℝ) 1,
        ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0) ∧
      ∃ hτ : ∀ x : unitIntervalSet,
          (1 / 2 : ℝ) • srvt c₁ x + (1 - (1 / 2 : ℝ)) • srvt c₂ x ≠ 0,
        0 < curveL2Dist (srvt c₁) (srvt c₂) ∧
        curveL2Dist (srvt c₂) (srvt (curveSrvtGeodesic c₁ c₂ (1 / 2) hτ)) +
            curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ (1 / 2) hτ)) (srvt c₁) =
          curveL2Dist (srvt c₁) (srvt c₂) ∧
        curveL2Dist (srvt (curveSrvtGeodesic c₁ c₂ (1 / 2) hτ)) (srvt c₁) =
          (1 / 2 : ℝ) * curveL2Dist (srvt c₁) (srvt c₂) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  have he₀_0 : EuclideanSpace.equiv (Fin 2) ℝ e₀ 0 = 1 := by simp [e₀]
  have he₀_1 : EuclideanSpace.equiv (Fin 2) ℝ e₀ 1 = 0 := by simp [e₀]
  have he₁_0 : EuclideanSpace.equiv (Fin 2) ℝ e₁ 0 = 0 := by simp [e₁]
  have he₁_1 : EuclideanSpace.equiv (Fin 2) ℝ e₁ 1 = 1 := by simp [e₁]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v ↦ EuclideanSpace.equiv (Fin 2) ℝ v 0) h
    simp [e₀] at h0
  have he₀₁_ne : e₀ + e₁ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v ↦ EuclideanSpace.equiv (Fin 2) ℝ v 0) h
    simp [e₀, e₁] at h0
  have hcd : ∀ w : EuclideanSpace ℝ (Fin 2), ContDiffOn ℝ ∞ (fun t : ℝ ↦ t • w) unitIntervalSet :=
    fun w ↦ (contDiff_id.smul contDiff_const).contDiffOn
  have hderiv : ∀ w : EuclideanSpace ℝ (Fin 2), w ≠ 0 → ∀ t ∈ unitIntervalSet,
      derivWithin (CompactContDiffMap.ofContDiffOn (fun s : ℝ ↦ s • w) (hcd w)).extend
        unitIntervalSet t ≠ 0 := fun w hw t ht ↦ by
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      (fun s : ℝ ↦ s • w) (hcd w)
    have hd : HasDerivAt (fun s : ℝ ↦ s • w) w t := by simpa using (hasDerivAt_id t).smul_const w
    rw [(hd.hasDerivWithinAt.congr hEq (hEq ht)).derivWithin (uniqueDiffOn_unitIntervalSet t ht)]
    exact hw
  let c₁ : CurveImmersion 2 :=
    { toCompactContDiffMap := CompactContDiffMap.ofContDiffOn (fun s : ℝ ↦ s • e₀) (hcd e₀)
      deriv_ne_zero := hderiv e₀ he₀_ne }
  let c₂ : CurveImmersion 2 :=
    { toCompactContDiffMap :=
        CompactContDiffMap.ofContDiffOn (fun s : ℝ ↦ s • (e₀ + e₁)) (hcd (e₀ + e₁))
      deriv_ne_zero := hderiv (e₀ + e₁) he₀₁_ne }
  have hc₁_deriv : ∀ t : unitIntervalSet, c₁.derivAt t = e₀ := fun t ↦ by
    rw [CurveImmersion.derivAt_def, CurveImmersion.extend_def]
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      (fun s : ℝ ↦ s • e₀) (hcd e₀)
    have hd : HasDerivAt (fun s : ℝ ↦ s • e₀) e₀ t.1 := by
      simpa using (hasDerivAt_id t.1).smul_const e₀
    exact (hd.hasDerivWithinAt.congr hEq (hEq t.2)).derivWithin
      (uniqueDiffOn_unitIntervalSet t.1 t.2)
  have hc₂_deriv : ∀ t : unitIntervalSet, c₂.derivAt t = e₀ + e₁ := fun t ↦ by
    rw [CurveImmersion.derivAt_def, CurveImmersion.extend_def]
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      (fun s : ℝ ↦ s • (e₀ + e₁)) (hcd (e₀ + e₁))
    have hd : HasDerivAt (fun s : ℝ ↦ s • (e₀ + e₁)) (e₀ + e₁) t.1 := by
      simpa using (hasDerivAt_id t.1).smul_const (e₀ + e₁)
    exact (hd.hasDerivWithinAt.congr hEq (hEq t.2)).derivWithin
      (uniqueDiffOn_unitIntervalSet t.1 t.2)
  have hnot_equiv : ¬ (curveShapeSetoid 2).r c₁ c₂ := by
    rintro ⟨φ, hφ⟩
    have h1 := congrArg (fun c : CurveImmersion 2 ↦
      EuclideanSpace.equiv (Fin 2) ℝ (c ⟨1, one_mem_unitIntervalSet⟩) 1) hφ
    have hc1_eval : ∀ t : unitIntervalSet, EuclideanSpace.equiv (Fin 2) ℝ (c₁ t) 1 = 0 := fun t ↦ by
      change EuclideanSpace.equiv (Fin 2) ℝ (t.1 • e₀) 1 = 0
      simp [e₀]
    have hc2_eval : EuclideanSpace.equiv (Fin 2) ℝ (c₂ ⟨1, one_mem_unitIntervalSet⟩) 1 = 1 := by
      change EuclideanSpace.equiv (Fin 2) ℝ ((1 : ℝ) • (e₀ + e₁)) 1 = 1
      simp [e₀, e₁]
    rw [CurveImmersion.reparam_apply, hc1_eval, hc2_eval] at h1
    norm_num at h1
  have hne : c₁ ≠ c₂ := fun heq ↦ hnot_equiv ⟨1, by rw [CurveImmersion.reparam_one, heq]⟩
  have hnonvanish : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      ∀ x : unitIntervalSet, τ • srvt c₁ x + (1 - τ) • srvt c₂ x ≠ 0 := by
    intro τ hτ x hzero
    have h0 := congrArg (fun v ↦ EuclideanSpace.equiv (Fin 2) ℝ v 0) hzero
    simp only [map_add, map_smul, map_zero, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      srvt_apply, hc₁_deriv x, hc₂_deriv x, he₀_0, he₁_0, add_zero, smul_eq_mul,
      mul_one] at h0
    have ha : 0 < (Real.sqrt ‖e₀‖)⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr he₀_ne))
    have hb : 0 < (Real.sqrt ‖e₀ + e₁‖)⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (norm_pos_iff.mpr he₀₁_ne))
    have hpos : 0 < τ * (Real.sqrt ‖e₀‖)⁻¹ + (1 - τ) * (Real.sqrt ‖e₀ + e₁‖)⁻¹ := by
      rcases eq_or_lt_of_le hτ.1 with rfl | hτpos
      · simpa using hb
      · exact add_pos_of_pos_of_nonneg (mul_pos hτpos ha)
          (mul_nonneg (sub_nonneg.mpr hτ.2) hb.le)
    linarith
  have hhalf : ∀ x : unitIntervalSet,
      (1 / 2 : ℝ) • srvt c₁ x + (1 - (1 / 2 : ℝ)) • srvt c₂ x ≠ 0 :=
    hnonvanish (1 / 2) ⟨by norm_num, by norm_num⟩
  let v : EuclideanSpace ℝ (Fin 2) :=
    (Real.sqrt ‖e₀‖)⁻¹ • e₀ - (Real.sqrt ‖e₀ + e₁‖)⁻¹ • (e₀ + e₁)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hv1 := congrArg (fun w ↦ EuclideanSpace.equiv (Fin 2) ℝ w 1) hv0
    simp only [v, map_sub, map_smul, map_add, map_zero, Pi.sub_apply, Pi.smul_apply,
      Pi.add_apply, Pi.zero_apply, he₀_1, he₁_1, zero_add, smul_eq_mul, mul_zero, mul_one,
      zero_sub, neg_eq_zero, inv_eq_zero] at hv1
    exact (Real.sqrt_pos.mpr (norm_pos_iff.mpr he₀₁_ne)).ne' hv1
  have hdist_sq : curveL2DistSq (srvt c₁) (srvt c₂) = ‖v‖ ^ 2 := by
    rw [curveL2DistSq_def]
    have hcongr : EqOn (fun x ↦ ‖(srvt c₁).extend x - (srvt c₂).extend x‖ ^ 2)
        (fun _ ↦ ‖v‖ ^ 2) unitIntervalSet := fun x hx ↦ by
      dsimp only
      rw [(srvt c₁).extend_apply_of_mem hx, (srvt c₂).extend_apply_of_mem hx,
        srvt_apply, srvt_apply, hc₁_deriv ⟨x, hx⟩, hc₂_deriv ⟨x, hx⟩]
    rw [setIntegral_congr_fun isClosed_unitIntervalSet.measurableSet hcongr,
      MeasureTheory.setIntegral_const, unitIntervalSet_def,
      Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_smul]
  have hdist_pos : 0 < curveL2Dist (srvt c₁) (srvt c₂) := by
    rw [curveL2Dist_def, hdist_sq, Real.sqrt_sq (norm_nonneg v)]
    exact norm_pos_iff.mpr hv_ne
  refine ⟨c₁, c₂, hne, hnot_equiv, hnonvanish, hhalf, hdist_pos,
    curveL2Dist_srvt_curveSrvtGeodesic_add_endpoints c₁ c₂ (by norm_num) (by norm_num) hhalf, ?_⟩
  have h1 : ∀ x : unitIntervalSet, (1 : ℝ) • srvt c₁ x + ((1 : ℝ) - 1) • srvt c₂ x ≠ 0 :=
    fun x ↦ by simpa using srvt_ne_zero c₁ x
  have hEq1 : srvt (curveSrvtGeodesic c₁ c₂ 1 h1) = srvt c₁ := by simp
  rw [← hEq1, curveL2Dist_srvt_curveSrvtGeodesic]
  norm_num

end SrvtGeodesic

/-! ### 3. Direct and Reparametrized Convex Curve Interpolation -/

section ConvexCurveInterpolation

variable {d : ℕ}

/-- Direct convex curve interpolation `γ(c₁, c₂, τ) = τ c₁ + (1 - τ) c₂` valued in
`CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`. -/
def curveLinearInterp (c₁ c₂ : CurveImmersion d) (τ : ℝ) :
    CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)) :=
  τ • c₁.toCompactContDiffMap + (1 - τ) • c₂.toCompactContDiffMap

theorem curveLinearInterp_def (c₁ c₂ : CurveImmersion d) (τ : ℝ) :
    curveLinearInterp c₁ c₂ τ =
      τ • c₁.toCompactContDiffMap + (1 - τ) • c₂.toCompactContDiffMap := by rfl

@[simp, grind =]
theorem curveLinearInterp_apply (c₁ c₂ : CurveImmersion d) (τ : ℝ) (t : unitIntervalSet) :
    curveLinearInterp c₁ c₂ τ t = τ • c₁ t + (1 - τ) • c₂ t := by rfl

@[simp, grind =]
theorem curveLinearInterp_zero (c₁ c₂ : CurveImmersion d) :
    curveLinearInterp c₁ c₂ 0 = c₂.toCompactContDiffMap := by ext t; simp

@[simp, grind =]
theorem curveLinearInterp_one (c₁ c₂ : CurveImmersion d) :
    curveLinearInterp c₁ c₂ 1 = c₁.toCompactContDiffMap := by ext t; simp

/-- Reparametrized convex curve interpolation `τ ↦ γ(c₁, c₂ ∘ φ, τ)` valued in
`CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d))`. -/
def curveReparamLinearInterp (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) (τ : ℝ) :
    CompactSmoothMap unitIntervalSet (EuclideanSpace ℝ (Fin d)) :=
  curveLinearInterp c₁ (c₂.reparam φ) τ

theorem curveReparamLinearInterp_def (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) (τ : ℝ) :
    curveReparamLinearInterp c₁ c₂ φ τ = curveLinearInterp c₁ (c₂.reparam φ) τ := by rfl

@[simp, grind =]
theorem curveReparamLinearInterp_apply (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) (τ : ℝ)
    (t : unitIntervalSet) :
    curveReparamLinearInterp c₁ c₂ φ τ t = τ • c₁ t + (1 - τ) • c₂ (φ.eval t) := by
  simp [curveReparamLinearInterp_def]

@[simp, grind =]
theorem curveReparamLinearInterp_zero (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveReparamLinearInterp c₁ c₂ φ 0 = (c₂.reparam φ).toCompactContDiffMap :=
  curveLinearInterp_zero c₁ (c₂.reparam φ)

@[simp, grind =]
theorem curveReparamLinearInterp_one (c₁ c₂ : CurveImmersion d) (φ : CurveDiffPlus) :
    curveReparamLinearInterp c₁ c₂ φ 1 = c₁.toCompactContDiffMap :=
  curveLinearInterp_one c₁ (c₂.reparam φ)

end ConvexCurveInterpolation

/-! ### 4. Lissajous Test Curve and Analytic Test Diffeomorphism -/

section LissajousAndTestDiffeomorphism

private def lissajousE0 : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

private def lissajousE1 : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]

private def lissajousRaw (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos (2 * Real.pi * t) • lissajousE0 + Real.sin (4 * Real.pi * t) • lissajousE1

private lemma contDiff_lissajousRaw : ContDiff ℝ ∞ lissajousRaw :=
  ((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
    ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const)

private lemma hasDerivAt_lissajousRaw (t : ℝ) :
    HasDerivAt lissajousRaw
      ((-(2 * Real.pi * Real.sin (2 * Real.pi * t))) • lissajousE0 +
        (4 * Real.pi * Real.cos (4 * Real.pi * t)) • lissajousE1) t := by
  have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * Real.pi * s))
      (-(2 * Real.pi * Real.sin (2 * Real.pi * t))) t := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_cos (2 * Real.pi * t)).comp t ((hasDerivAt_id t).const_mul (2 * Real.pi))
  have hs : HasDerivAt (fun s : ℝ ↦ Real.sin (4 * Real.pi * s))
      (4 * Real.pi * Real.cos (4 * Real.pi * t)) t := by
    simpa [Function.comp_def, mul_comm, mul_left_comm, mul_assoc] using
      (Real.hasDerivAt_sin (4 * Real.pi * t)).comp t ((hasDerivAt_id t).const_mul (4 * Real.pi))
  exact (hc.smul_const _).add (hs.smul_const _)

/-- Figure-eight Lissajous smooth curve immersion `c(t) = (cos(2π t), sin(4π t))` in `ℝ²`. -/
def lissajousCurve : CurveImmersion 2 where
  toCompactContDiffMap :=
    CompactContDiffMap.ofContDiffOn lissajousRaw contDiff_lissajousRaw.contDiffOn
  deriv_ne_zero t ht := by
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      lissajousRaw contDiff_lissajousRaw.contDiffOn
    rw [(((hasDerivAt_lissajousRaw t).hasDerivWithinAt).congr hEq (hEq ht)).derivWithin
      (uniqueDiffOn_unitIntervalSet t ht)]
    intro hzero
    have h0 : -(2 * Real.pi * Real.sin (2 * Real.pi * t)) = 0 := by
      simpa [lissajousE0, lissajousE1] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.equiv (Fin 2) ℝ v 0) hzero
    have h1 : 4 * Real.pi * Real.cos (4 * Real.pi * t) = 0 := by
      simpa [lissajousE0, lissajousE1] using
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ EuclideanSpace.equiv (Fin 2) ℝ v 1) hzero
    have hpi : 0 < 2 * Real.pi := by positivity
    have hsin : Real.sin (2 * Real.pi * t) = 0 := by nlinarith
    have hcos : Real.cos (4 * Real.pi * t) = 1 := by
      have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
      rw [hsin] at hsc
      rw [show (4 * Real.pi * t : ℝ) = 2 * (2 * Real.pi * t) by ring, Real.cos_two_mul', hsin]
      nlinarith
    rw [hcos, mul_one] at h1; linarith

@[simp, grind =]
theorem lissajousCurve_apply (t : unitIntervalSet) :
    lissajousCurve t =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
        ![Real.cos (2 * Real.pi * t.1), Real.sin (4 * Real.pi * t.1)] := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
  ext i
  have hlhs : lissajousCurve t = lissajousRaw t.1 := rfl
  rw [hlhs]
  fin_cases i <;> simp [lissajousRaw, lissajousE0, lissajousE1]

/-- Closedness of `lissajousCurve`: `c(0) = c(1) = (1, 0)`. -/
theorem lissajousCurve_closed :
    lissajousCurve ⟨0, zero_mem_unitIntervalSet⟩ =
      lissajousCurve ⟨1, one_mem_unitIntervalSet⟩ := by
  ext i; fin_cases i
  · simp [Real.cos_two_pi]
  · simp [show (4 * Real.pi : ℝ) = 2 * (2 * Real.pi) by ring, Real.sin_two_mul]

/-- Strict positivity of the logarithm argument `20 * t + 1` for every `t ∈ [0, 1]`
(`20 * t + 1 ≥ 1 > 0`), guarding `Real.log` away from nonpositive inputs. -/
theorem section51_log_arg_pos {t : ℝ} (ht : t ∈ unitIntervalSet) : 0 < 20 * t + 1 := by
  linarith [(mem_unitIntervalSet_iff.mp ht).1]

private lemma tanh_ten_bounds : 0 < Real.tanh 10 ∧ Real.tanh 10 < 1 := by
  refine ⟨?_, ?_⟩
  · rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos 10)
  · rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 10)]
    nlinarith [Real.cosh_sq_sub_sinh_sq 10, Real.cosh_pos 10,
      Real.sinh_pos_iff.mpr (by norm_num : (0 : ℝ) < 10)]

private lemma contDiff_real_tanh : ContDiff ℝ ∞ Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x ↦ (Real.cosh_pos x).ne'

private lemma hasDerivAt_real_tanh (x : ℝ) :
    HasDerivAt Real.tanh (1 / (Real.cosh x) ^ 2) x := by
  rw [show Real.tanh = fun u ↦ Real.sinh u / Real.cosh u from funext Real.tanh_eq_sinh_div_cosh]
  refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne').congr_deriv
    ?_
  congr 1; linarith [Real.cosh_sq_sub_sinh_sq x]

/-- Literal printed analytic test formula
`φ_stated(t) = log(20 t + 1) / (2 log 21) + (1 + tanh(20(t - 1/2))) / (4 tanh 10)`. -/
def section51StatedPhi (t : ℝ) : ℝ :=
  Real.log (20 * t + 1) / (2 * Real.log 21) +
    (1 + Real.tanh (20 * (t - 1 / 2))) / (4 * Real.tanh 10)

theorem section51StatedPhi_def :
    section51StatedPhi = fun t : ℝ ↦
      Real.log (20 * t + 1) / (2 * Real.log 21) +
        (1 + Real.tanh (20 * (t - 1 / 2))) / (4 * Real.tanh 10) := by rfl

@[simp, grind =]
theorem section51StatedPhi_apply (t : ℝ) :
    section51StatedPhi t =
      Real.log (20 * t + 1) / (2 * Real.log 21) +
        (1 + Real.tanh (20 * (t - 1 / 2))) / (4 * Real.tanh 10) := by rfl

/-- Exact evaluation of `section51StatedPhi` at `t = 0`:
`section51StatedPhi 0 = (1 - tanh 10) / (4 tanh 10)`. -/
theorem section51StatedPhi_zero :
    section51StatedPhi 0 = (1 - Real.tanh 10) / (4 * Real.tanh 10) := by
  rw [section51StatedPhi_apply, mul_zero, zero_add, Real.log_one, zero_div, zero_add,
    show (20 * ((0 : ℝ) - 1 / 2)) = -10 by norm_num, Real.tanh_neg, sub_eq_add_neg]

/-- Exact evaluation of `section51StatedPhi` at `t = 1`:
`section51StatedPhi 1 = 1 + (1 - tanh 10) / (4 tanh 10)`. -/
theorem section51StatedPhi_one :
    section51StatedPhi 1 = 1 + (1 - Real.tanh 10) / (4 * Real.tanh 10) := by
  have hlog21 : 0 < Real.log 21 := Real.log_pos (by norm_num)
  have htpos : 0 < Real.tanh 10 := tanh_ten_bounds.1
  rw [section51StatedPhi_apply, show (20 * (1 : ℝ) + 1) = 21 by norm_num,
    show (20 * ((1 : ℝ) - 1 / 2)) = 10 by norm_num]
  field_simp [hlog21.ne', htpos.ne']; ring

/-- Endpoint discrepancy of `section51StatedPhi`: `0 < section51StatedPhi 0`,
`1 < section51StatedPhi 1`, and `section51StatedPhi` does not map `[0, 1]` into `[0, 1]`. -/
theorem section51StatedPhi_endpoint_discrepancy :
    0 < section51StatedPhi 0 ∧ 1 < section51StatedPhi 1 ∧
      ¬ MapsTo section51StatedPhi unitIntervalSet unitIntervalSet := by
  obtain ⟨htpos, htlt⟩ := tanh_ten_bounds
  have hoff : 0 < (1 - Real.tanh 10) / (4 * Real.tanh 10) :=
    div_pos (sub_pos.mpr htlt) (by linarith)
  have h0 : 0 < section51StatedPhi 0 := by rw [section51StatedPhi_zero]; exact hoff
  have h1 : 1 < section51StatedPhi 1 := by rw [section51StatedPhi_one]; linarith
  exact ⟨h0, h1, fun hmaps ↦
    by linarith [(mem_unitIntervalSet_iff.mp (hmaps one_mem_unitIntervalSet)).2]⟩

/-- Repaired endpoint-normalized analytic test formula
`φ̃(t) = log(20 t + 1) / (2 log 21) + (tanh 10 + tanh(20(t - 1/2))) / (4 tanh 10)`. -/
def section51Phi (t : ℝ) : ℝ :=
  Real.log (20 * t + 1) / (2 * Real.log 21) +
    (Real.tanh 10 + Real.tanh (20 * (t - 1 / 2))) / (4 * Real.tanh 10)

theorem section51Phi_def :
    section51Phi = fun t : ℝ ↦
      Real.log (20 * t + 1) / (2 * Real.log 21) +
        (Real.tanh 10 + Real.tanh (20 * (t - 1 / 2))) / (4 * Real.tanh 10) := by rfl

@[simp, grind =]
theorem section51Phi_apply (t : ℝ) :
    section51Phi t =
      Real.log (20 * t + 1) / (2 * Real.log 21) +
        (Real.tanh 10 + Real.tanh (20 * (t - 1 / 2))) / (4 * Real.tanh 10) := by rfl

private lemma contDiffOn_section51Phi : ContDiffOn ℝ ∞ section51Phi unitIntervalSet := by
  have hlog : ContDiffOn ℝ ∞ (fun t : ℝ ↦ Real.log (20 * t + 1)) unitIntervalSet :=
    ((contDiffOn_const.mul contDiffOn_id).add contDiffOn_const).log
      fun _ ht ↦ (section51_log_arg_pos ht).ne'
  have htanh : ContDiffOn ℝ ∞
      (fun t : ℝ ↦ Real.tanh 10 + Real.tanh (20 * (t - 1 / 2))) unitIntervalSet :=
    (contDiff_const.add (contDiff_real_tanh.comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const)))).contDiffOn
  exact (hlog.div_const (2 * Real.log 21)).add (htanh.div_const (4 * Real.tanh 10))

private lemma hasDerivAt_section51Phi {t : ℝ} (ht : t ∈ unitIntervalSet) :
    HasDerivAt section51Phi
      (20 / ((20 * t + 1) * (2 * Real.log 21)) +
        20 / ((Real.cosh (20 * (t - 1 / 2))) ^ 2 * (4 * Real.tanh 10))) t := by
  have harg : 0 < 20 * t + 1 := section51_log_arg_pos ht
  have hlin1 : HasDerivAt (fun s : ℝ ↦ 20 * s + 1) 20 t := by
    simpa using ((hasDerivAt_id t).const_mul (20 : ℝ)).add_const (1 : ℝ)
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (20 * s + 1) / (2 * Real.log 21))
      (20 / ((20 * t + 1) * (2 * Real.log 21))) t :=
    (((Real.hasDerivAt_log harg.ne').comp t hlin1).div_const (2 * Real.log 21)).congr_deriv
      (by rw [inv_mul_eq_div, div_div])
  have hlin2 : HasDerivAt (fun s : ℝ ↦ 20 * (s - 1 / 2)) 20 t := by
    simpa using ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).const_mul (20 : ℝ)
  have htanh : HasDerivAt
      (fun s : ℝ ↦ (Real.tanh 10 + Real.tanh (20 * (s - 1 / 2))) / (4 * Real.tanh 10))
      (20 / ((Real.cosh (20 * (t - 1 / 2))) ^ 2 * (4 * Real.tanh 10))) t :=
    ((((hasDerivAt_real_tanh (20 * (t - 1 / 2))).comp t hlin2).const_add
      (Real.tanh 10)).div_const (4 * Real.tanh 10)).congr_deriv
      (by rw [one_div, inv_mul_eq_div, div_div])
  exact hlog.add htanh

/-- Endpoint-normalized smooth orientation-preserving test diffeomorphism `φ̃ ∈ CurveDiffPlus`. -/
def section51CurveDiff : CurveDiffPlus where
  toCompactContDiffMap := CompactContDiffMap.ofContDiffOn section51Phi contDiffOn_section51Phi
  map_zero := by
    change section51Phi 0 = 0
    rw [section51Phi_apply, mul_zero, zero_add, Real.log_one, zero_div, zero_add,
      show (20 * ((0 : ℝ) - 1 / 2)) = -10 by norm_num, Real.tanh_neg, add_neg_cancel, zero_div]
  map_one := by
    change section51Phi 1 = 1
    have hlog21 : 0 < Real.log 21 := Real.log_pos (by norm_num)
    have htpos : 0 < Real.tanh 10 := tanh_ten_bounds.1
    rw [section51Phi_apply, show (20 * (1 : ℝ) + 1) = 21 by norm_num,
      show (20 * ((1 : ℝ) - 1 / 2)) = 10 by norm_num]
    field_simp [hlog21.ne', htpos.ne']; ring
  deriv_pos t ht := by
    have hEq := CompactContDiffMap.extend_ofContDiffOn_eqOn (m := ⊤) (Ω := unitIntervalSet)
      section51Phi contDiffOn_section51Phi
    rw [(((hasDerivAt_section51Phi ht).hasDerivWithinAt).congr hEq (hEq ht)).derivWithin
      (uniqueDiffOn_unitIntervalSet t ht)]
    have harg : 0 < 20 * t + 1 := section51_log_arg_pos ht
    have hlog21 : 0 < Real.log 21 := Real.log_pos (by norm_num)
    have htpos : 0 < Real.tanh 10 := tanh_ten_bounds.1
    have hcosh : 0 < Real.cosh (20 * (t - 1 / 2)) := Real.cosh_pos _
    positivity

@[simp, grind =]
theorem section51CurveDiff_apply (t : unitIntervalSet) :
    section51CurveDiff t = section51Phi t.1 := by rfl

private lemma section51Phi_half_ne_half : section51Phi (1 / 2) ≠ 1 / 2 := by
  intro hval
  rw [section51Phi_apply, show (20 * (1 / 2 : ℝ) + 1) = 11 by norm_num, sub_self, mul_zero,
    Real.tanh_zero, add_zero] at hval
  have hlog21 : 0 < Real.log 21 := Real.log_pos (by norm_num)
  have htpos : 0 < Real.tanh 10 := tanh_ten_bounds.1
  rw [show Real.tanh 10 / (4 * Real.tanh 10) = 1 / 4 by field_simp [htpos.ne']] at hval
  have h2log11 : 2 * Real.log 11 = Real.log 21 := by field_simp [hlog21.ne'] at hval; linarith
  have hpow : 2 * Real.log 11 = Real.log 121 := by
    rw [show (121 : ℝ) = (11 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_lt_log (by norm_num : (0 : ℝ) < 21) (by norm_num : (21 : ℝ) < 121)]

/-- `section51CurveDiff` is a nontrivial orientation-preserving diffeomorphism (`≠ 1`). -/
theorem section51CurveDiff_ne_one : section51CurveDiff ≠ 1 := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ unitIntervalSet :=
    mem_unitIntervalSet_iff.mpr ⟨by norm_num, by norm_num⟩
  have hval := congrArg (fun φ : CurveDiffPlus ↦ φ ⟨1 / 2, hhalf⟩) h
  exact section51Phi_half_ne_half (by simpa using hval)

/-- Reparametrizing `lissajousCurve` by `section51CurveDiff` produces a genuinely distinct
parametrized immersion in `CurveImmersion 2`. -/
theorem lissajousCurve_reparam_section51CurveDiff_ne :
    lissajousCurve.reparam section51CurveDiff ≠ lissajousCurve := by
  intro h
  have hhalf : (1 / 2 : ℝ) ∈ unitIntervalSet :=
    mem_unitIntervalSet_iff.mpr ⟨by norm_num, by norm_num⟩
  have hval := congrArg
    (fun c : CurveImmersion 2 ↦ EuclideanSpace.equiv (Fin 2) ℝ (c ⟨1 / 2, hhalf⟩) 0) h
  rw [CurveImmersion.reparam_apply, lissajousCurve_apply, lissajousCurve_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_zero, CurveDiffPlus.coe_eval,
    section51CurveDiff_apply] at hval
  rw [show 2 * Real.pi * (⟨1 / 2, hhalf⟩ : unitIntervalSet).1 = Real.pi by
    change 2 * Real.pi * (1 / 2) = _; ring, Real.cos_pi] at hval
  have h0lt : 0 < section51Phi (1 / 2) := by
    have hlt := section51CurveDiff.strictMonoOn_extend zero_mem_unitIntervalSet hhalf
      (by norm_num : (0 : ℝ) < 1 / 2)
    rwa [section51CurveDiff.extend_zero, section51CurveDiff.extend_of_mem hhalf,
      section51CurveDiff_apply] at hlt
  have hlt1 : section51Phi (1 / 2) < 1 := by
    have hlt := section51CurveDiff.strictMonoOn_extend hhalf one_mem_unitIntervalSet
      (by norm_num : (1 / 2 : ℝ) < 1)
    rwa [section51CurveDiff.extend_one, section51CurveDiff.extend_of_mem hhalf,
      section51CurveDiff_apply] at hlt
  have hcos2 := Real.cos_two_mul (Real.pi * section51Phi (1 / 2))
  rw [show 2 * (Real.pi * section51Phi (1 / 2)) = 2 * Real.pi * section51Phi (1 / 2) by ring,
    hval] at hcos2
  have hcos0 : Real.cos (Real.pi * section51Phi (1 / 2)) = 0 := sq_eq_zero_iff.mp (by linarith)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have heq : Real.pi * section51Phi (1 / 2) = Real.pi / 2 :=
    Real.strictAntiOn_cos.injOn ⟨by positivity, by nlinarith⟩ ⟨by positivity, by linarith⟩
      (hcos0.trans Real.cos_pi_div_two.symm)
  exact section51Phi_half_ne_half (by nlinarith)

/-- Zero SRVT registration energy at `section51CurveDiff` between
`lissajousCurve.reparam section51CurveDiff` and `lissajousCurve`. -/
@[simp, grind =]
theorem curveSrvtEnergy_lissajousCurve_section51CurveDiff :
    curveSrvtEnergy (lissajousCurve.reparam section51CurveDiff) lissajousCurve
      section51CurveDiff = 0 := by simp [curveSrvtEnergy_def]

/-- Zero curve `Q`-transform registration energy at `section51CurveDiff` between
`lissajousCurve.reparam section51CurveDiff` and `lissajousCurve`. -/
@[simp, grind =]
theorem curveQEnergy_lissajousCurve_section51CurveDiff :
    curveQEnergy (lissajousCurve.reparam section51CurveDiff) lissajousCurve
      section51CurveDiff = 0 := by simp [curveQEnergy_def]

/-- Reparametrizing `lissajousCurve` by `section51CurveDiff` yields zero quotient SRVT shape
distance to `lissajousCurve`. -/
theorem lissajousCurve_reparam_section51CurveDiff_srvtShapeDist :
    curveSrvtShapeDist
      (Quotient.mk (curveShapeSetoid 2) (lissajousCurve.reparam section51CurveDiff))
      (Quotient.mk (curveShapeSetoid 2) lissajousCurve) = 0 := by
  have horb : Quotient.mk (curveShapeSetoid 2) (lissajousCurve.reparam section51CurveDiff) =
      Quotient.mk (curveShapeSetoid 2) lissajousCurve :=
    (Quotient.sound (s := curveShapeSetoid 2) ⟨section51CurveDiff, rfl⟩).symm
  rw [horb, curveSrvtShapeDist_self]

/-- Reparametrizing `lissajousCurve` by `section51CurveDiff` yields zero quotient curve
`Q`-transform shape distance to `lissajousCurve`. -/
theorem lissajousCurve_reparam_section51CurveDiff_qShapeDist :
    curveQShapeDist
      (Quotient.mk (curveShapeSetoid 2) (lissajousCurve.reparam section51CurveDiff))
      (Quotient.mk (curveShapeSetoid 2) lissajousCurve) = 0 := by
  have horb : Quotient.mk (curveShapeSetoid 2) (lissajousCurve.reparam section51CurveDiff) =
      Quotient.mk (curveShapeSetoid 2) lissajousCurve :=
    (Quotient.sound (s := curveShapeSetoid 2) ⟨section51CurveDiff, rfl⟩).symm
  rw [horb, curveQShapeDist_self]

end LissajousAndTestDiffeomorphism

end Papers.arxiv_2207_11141
