module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2206_08314.Defs

import PaperLib.Analysis.PDE.Green.ComplexPompeiu
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.UniformSpace.Compact
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Green.Examples.CurveArea.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle

/-!
# Section 3 Pompeiu Identities and Singular Disk Integrals (`arXiv:2206.08314v1`)

This module formalizes the integral operator bounds, Cauchy–Pompeiu formulas, and singular disk
integral identities from Section 3 of Yifei Pan's paper *On local existence of solutions for
nonlinear systems of Cauchy-Riemann operator of any order in the plane* (`arXiv:2206.08314v1`),
under standard Lean axioms:

- Supremum estimates `|T f| ≤ 4 R |f|` and `|T_Δ f| ≤ 2 diam(Δ) |f|_Δ` (`norm_cauchyGreenOp_le`,
  `norm_cauchyGreenDomainOp_le`).
- Disk Cauchy–Pompeiu formulas on `ball 0 R` and translated disks `ball z₀ r` (Lemma 3.1:
  `cauchyGreenOp_conjWirtingerDerivOn`, `conjCauchyGreenOp_wirtingerDerivOn`,
  `cauchyGreenDomainOp_ball_conjWirtingerDerivOn`).
- Iterated Cauchy–Pompeiu identities (Lemma 3.2: `iteratedCauchyOp_wirtingerIter_conj`,
  `iteratedCauchyOp_wirtingerIter_holo`, `iteratedCauchyOp_wirtingerIter`).
- Anti-holomorphicity of `∫_Δ conj(φ(ζ)) / (ζ - w)` and exact monomial evaluation on balls
  (Lemma 3.5 & Corollary 3.6: `integral_conj_sub_pow_div_sub_ball`,
  `differentiableOn_conj_integral_conj_holomorphic_ball`).
- Vanishing of singular disk and punctured-disk monomial integrals and Wirtinger Taylor integrals
  (Lemma 3.7: `integral_conj_sub_pow_div_sub_pow_succ_ball`; Lemma 3.8:
  `integral_conj_sub_pow_div_sub_pow_sdiff_ball`, `integral_wirtingerTaylor_div_pow_sdiff_ball`).

## Source correspondence

- `main.tex` (`arXiv:2206.08314v1`), Section 3, lines 234–396.
-/

public section

namespace Papers.arxiv_2206_08314

open MeasureTheory Complex Set Metric Filter
open scoped NNReal Real Topology ComplexConjugate

/-! ### 1. Supremum Bounds for `T` and `T_Δ` -/

section SupBounds

private theorem integrableOn_norm_sub_inv {Δ : Set ℂ} (hΔ : Bornology.IsBounded Δ) (w : ℂ) :
    IntegrableOn (fun ζ : ℂ ↦ ‖ζ - w‖⁻¹) Δ := by
  obtain ⟨R, hR⟩ := hΔ.subset_closedBall w
  have hloc : IntegrableOn (fun ζ : ℂ ↦ ‖(w - ζ)⁻¹‖) (closedBall w R) :=
    ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall w R)).norm
  exact (hloc.congr_fun (fun ζ _ ↦ by simp [norm_sub_rev]) measurableSet_closedBall).mono_set hR

/-- Integrability of `(z - ζ)⁻¹ * f ζ` on a bounded measurable set `Δ` for bounded measurable
`f`. -/
theorem integrableOn_sub_inv_mul_of_bounded {Δ : Set ℂ} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bdd : Bornology.IsBounded Δ) {f : ℂ → ℂ} {M : ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict Δ))
    (hf_bdd : ∀ ζ ∈ Δ, ‖f ζ‖ ≤ M) (z : ℂ) :
    IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * f ζ) Δ := by
  have hker : IntegrableOn (fun ζ : ℂ ↦ ‖(z - ζ)⁻¹‖) Δ :=
    (integrableOn_norm_sub_inv hΔ_bdd z).congr_fun (fun ζ _ ↦ by simp [norm_sub_rev]) hΔ_meas
  refine (hker.const_mul (max M 0)).mono'
    ((((continuous_const.sub continuous_id).measurable.inv.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self).mul hf_meas) ?_
  filter_upwards [ae_restrict_mem hΔ_meas] with ζ hζ
  rw [norm_mul, mul_comm (max M 0)]
  exact mul_le_mul_of_nonneg_left ((hf_bdd ζ hζ).trans (le_max_left M 0)) (norm_nonneg _)

private theorem integrableOn_div_sub_of_bounded {Δ : Set ℂ} (hΔm : MeasurableSet Δ)
    (hΔb : Bornology.IsBounded Δ) {g : ℂ → ℂ} {M : ℝ}
    (hgm : AEStronglyMeasurable g (volume.restrict Δ))
    (hgb : ∀ ζ ∈ Δ, ‖g ζ‖ ≤ M) (w : ℂ) :
    IntegrableOn (fun ζ ↦ g ζ / (ζ - w)) Δ := by
  refine (integrableOn_sub_inv_mul_of_bounded hΔm hΔb hgm.neg
    (fun ζ hζ ↦ by simpa using hgb ζ hζ) w).congr_fun (fun ζ _ ↦ ?_) hΔm
  dsimp only
  have hinv : (w - ζ)⁻¹ = -(ζ - w)⁻¹ := by rw [← inv_neg, neg_sub]
  rw [hinv, Pi.neg_apply, div_eq_mul_inv]; ring

/-- Supremum estimate `|T_Δ f(z)| ≤ 2 diam(Δ) M` on a bounded measurable set `Δ` when
`‖f ζ‖ ≤ M` on `Δ` (`main.tex:253`). -/
theorem norm_cauchyGreenDomainOp_le {Δ : Set ℂ} (hΔ_meas : MeasurableSet Δ)
    (hΔ_bdd : Bornology.IsBounded Δ) {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f (volume.restrict Δ))
    (hf_bdd : ∀ ζ ∈ Δ, ‖f ζ‖ ≤ M) {z : ℂ} (hz : z ∈ Δ) :
    ‖cauchyGreenDomainOp Δ f z‖ ≤ 2 * Metric.diam Δ * M := by
  rw [cauchyGreenDomainOp_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hsub : Δ ⊆ closedBall z (Metric.diam Δ) := fun ζ hζ ↦
    mem_closedBall.mpr (Metric.dist_le_diam_of_mem hΔ_bdd hζ hz)
  have hker_int : IntegrableOn (fun ζ : ℂ ↦ ‖ζ - z‖⁻¹) (closedBall z (Metric.diam Δ)) :=
    integrableOn_norm_sub_inv isBounded_closedBall z
  have hbound : ‖∫ ζ in Δ, (z - ζ)⁻¹ * f ζ‖ ≤ M * ∫ ζ in Δ, ‖ζ - z‖⁻¹ := by
    calc
      ‖∫ ζ in Δ, (z - ζ)⁻¹ * f ζ‖ ≤ ∫ ζ in Δ, ‖(z - ζ)⁻¹ * f ζ‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ζ in Δ, M * ‖ζ - z‖⁻¹ := by
        refine setIntegral_mono_on
          (integrableOn_sub_inv_mul_of_bounded hΔ_meas hΔ_bdd hf_meas hf_bdd z).norm
          ((hker_int.mono_set hsub).const_mul M) hΔ_meas fun ζ hζ ↦ ?_
        rw [norm_mul, norm_inv, norm_sub_rev, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf_bdd ζ hζ) (inv_nonneg.mpr (norm_nonneg _))
      _ = M * ∫ ζ in Δ, ‖ζ - z‖⁻¹ := integral_const_mul M _
  have hmono : ∫ ζ in Δ, ‖ζ - z‖⁻¹ ≤ ∫ ζ in closedBall z (Metric.diam Δ), ‖ζ - z‖⁻¹ :=
    setIntegral_mono_set hker_int (ae_of_all _ fun _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (Eventually.of_forall hsub)
  have hball := TauCeti.integral_norm_sub_inv_closedBall (Metric.diam_nonneg (s := Δ)) z
  have hpi := Real.pi_ne_zero
  calc
    Real.pi⁻¹ * ‖∫ ζ in Δ, (z - ζ)⁻¹ * f ζ‖
        ≤ Real.pi⁻¹ * (M * (2 * Real.pi * Metric.diam Δ)) := by
          gcongr; exact hbound.trans (mul_le_mul_of_nonneg_left (hmono.trans_eq hball) hM)
    _ = 2 * Metric.diam Δ * M := by field_simp [hpi]

/-- Supremum estimate `|T f(z)| ≤ 4 R |f|_D` on `closedBall 0 R` (`main.tex:248`). -/
theorem norm_cauchyGreenOp_le {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) R) :
    ‖cauchyGreenOp R f z‖ ≤ 4 * R * diskSupNorm R f := by
  rw [cauchyGreenOp_eq_setIntegral_closedBall]
  have hM := diskSupNorm_nonneg hR.le hf
  have h := norm_cauchyGreenDomainOp_le measurableSet_closedBall isBounded_closedBall
    hM (hf.aestronglyMeasurable measurableSet_closedBall)
    (fun ζ hζ ↦ norm_le_diskSupNorm hf hζ) hz
  rw [cauchyGreenDomainOp_apply] at h
  have hdiam : Metric.diam (closedBall (0 : ℂ) R) ≤ 2 * R := Metric.diam_closedBall hR.le
  calc
    ‖(Real.pi : ℂ)⁻¹ * ∫ ζ in closedBall (0 : ℂ) R, (z - ζ)⁻¹ * f ζ‖
        ≤ 2 * Metric.diam (closedBall (0 : ℂ) R) * diskSupNorm R f := h
    _ ≤ 2 * (2 * R) * diskSupNorm R f := by gcongr
    _ = 4 * R * diskSupNorm R f := by ring

/-- `cauchyGreenOp` is linear on pairs of bounded measurable functions on `ball 0 R`. -/
theorem cauchyGreenOp_sub_of_integrableOn {R : ℝ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * f ζ) (ball (0 : ℂ) R))
    (hg : IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * g ζ) (ball (0 : ℂ) R)) :
    cauchyGreenOp R (fun ζ ↦ f ζ - g ζ) z = cauchyGreenOp R f z - cauchyGreenOp R g z := by
  simp only [cauchyGreenOp_apply, mul_sub]
  rw [integral_sub hf hg, mul_sub]

/-- `conjCauchyGreenOp` is linear on pairs of functions whose conjugates yield integrable
Cauchy–Green integrands on `ball 0 R`. -/
theorem conjCauchyGreenOp_sub_of_integrableOn {R : ℝ} {f g : ℂ → ℂ} {z : ℂ}
    (hf : IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * conj (f ζ)) (ball (0 : ℂ) R))
    (hg : IntegrableOn (fun ζ ↦ (z - ζ)⁻¹ * conj (g ζ)) (ball (0 : ℂ) R)) :
    conjCauchyGreenOp R (fun ζ ↦ f ζ - g ζ) z =
      conjCauchyGreenOp R f z - conjCauchyGreenOp R g z := by
  simp only [conjCauchyGreenOp_apply, map_sub]
  rw [cauchyGreenOp_sub_of_integrableOn hf hg, map_sub]

/-- `cauchyGreenOp` depends only on the values of `f` on `ball 0 R`. -/
theorem cauchyGreenOp_congr_ball {R : ℝ} {f g : ℂ → ℂ}
    (hfg : EqOn f g (ball (0 : ℂ) R)) (z : ℂ) :
    cauchyGreenOp R f z = cauchyGreenOp R g z := by
  simp only [cauchyGreenOp_apply]
  congr 1
  exact setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by rw [hfg hζ]

/-- `conjCauchyGreenOp` depends only on the values of `f` on `ball 0 R`. -/
theorem conjCauchyGreenOp_congr_ball {R : ℝ} {f g : ℂ → ℂ}
    (hfg : EqOn f g (ball (0 : ℂ) R)) (z : ℂ) :
    conjCauchyGreenOp R f z = conjCauchyGreenOp R g z := by
  simp only [conjCauchyGreenOp_apply]
  congr 1
  exact cauchyGreenOp_congr_ball (fun ζ hζ ↦ by rw [hfg hζ]) z

end SupBounds

/-! ### 2. Disk Cauchy–Pompeiu Formulas (Lemma 3.1) -/

section DiskPompeiu

/-- For `‖z‖ < r < R` and `f` of class `C¹` on `ball 0 R`, Cauchy–Pompeiu holds on `ball 0 r`. -/
private theorem cauchy_pompeiu_ball_zero_strict {R r : ℝ} (hr : 0 < r) (hrR : r < R)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f (ball (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    cauchyGreenOp r (fun ζ ↦ TauCeti.conjWirtingerDeriv f ζ 1) z =
      f z - cauchyBoundaryOp r f z := by
  have hz_lt : dist z 0 < r := mem_ball.mp hz
  have htrace : circleMap (0 : ℂ) r '' uIcc (0 : ℝ) (2 * Real.pi) ⊆ ball (0 : ℂ) R := by
    rintro _ ⟨t, -, rfl⟩
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrR
  have hz_not_tr : z ∉ circleMap (0 : ℂ) r '' uIcc (0 : ℝ) (2 * Real.pi) := by
    rintro ⟨t, -, rfl⟩
    exact hz_lt.ne (by simp [norm_circleMap_zero, abs_of_pos hr])
  have hindex : ∀ w ∉ ball (0 : ℂ) R,
      TauCeti.Contour.windingNumber (circleMap (0 : ℂ) r) 0 (2 * Real.pi) w = 0 := fun w hw ↦
    TauCeti.Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le
      (hrR.trans_le (not_lt.mp (by simpa [mem_ball] using hw)))
  have hac := TauCeti.absolutelyContinuousOnInterval_circleMap (0 : ℂ) r 0 (2 * Real.pi)
  have hclosed : circleMap (0 : ℂ) r 0 = circleMap (0 : ℂ) r (2 * Real.pi) := by
    simpa using ((periodic_circleMap (0 : ℂ) r) 0).symm
  have hcp := (PaperLib.Green.cauchy_pompeiu_ac_winding Real.two_pi_pos hac hclosed isOpen_ball
    htrace hf hindex (ball_subset_ball hrR.le hz) hz_not_tr).2.2
  rw [TauCeti.Contour.windingNumber_circleMap_eq_one_of_dist_lt hz_lt, one_smul] at hcp
  simp only [smul_eq_mul] at hcp
  have harea :
      (∫ ζ in ball (0 : ℂ) R,
        (TauCeti.Green.windingWeight (circleMap (0 : ℂ) r) 0 (2 * Real.pi) ζ : ℂ) *
          ((z - ζ)⁻¹ * TauCeti.conjWirtingerDeriv f ζ 1)) =
      ∫ ζ in ball (0 : ℂ) r, (z - ζ)⁻¹ * TauCeti.conjWirtingerDeriv f ζ 1 := by
    have hfun : (fun ζ ↦
        (TauCeti.Green.windingWeight (circleMap (0 : ℂ) r) 0 (2 * Real.pi) ζ : ℂ) *
          ((z - ζ)⁻¹ * TauCeti.conjWirtingerDeriv f ζ 1)) =
        (ball (0 : ℂ) r).indicator
          (fun ζ ↦ (z - ζ)⁻¹ * TauCeti.conjWirtingerDeriv f ζ 1) := by
      ext ζ
      rw [TauCeti.Green.Examples.windingWeight_circleMap hr]
      by_cases hζ : ζ ∈ ball (0 : ℂ) r <;> simp [hζ]
    rw [hfun, setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball hrR.le)]
  have hbnd :
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        (circleMap (0 : ℂ) r t - z)⁻¹ *
          (deriv (circleMap (0 : ℂ) r) t * f (circleMap (0 : ℂ) r t))) =
      ∮ ζ in C((0 : ℂ), r), (ζ - z)⁻¹ * f ζ := by
    rw [circleIntegral]
    exact intervalIntegral.integral_congr fun t _ ↦ by simp only [smul_eq_mul]; ring
  rw [harea, hbnd] at hcp
  rw [cauchyGreenOp_apply, cauchyBoundaryOp_apply]
  linear_combination -hcp

/-- **Lemma 3.1 (first formula, `main.tex:257`)**: If `f ∈ C¹(closedBall 0 R)` (`R > 0`), then
`T(∂̄f)(z) = f(z) - S(f)(z)` for every `z ∈ ball 0 R`. -/
theorem cauchyGreenOp_conjWirtingerDerivOn {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    cauchyGreenOp R (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f) z =
      f z - cauchyBoundaryOp R f z := by
  have hz_lt : ‖z‖ < R := mem_ball_zero_iff.mp hz
  let r : ℕ → ℝ := fun n ↦ R - (R - ‖z‖) / (n + 2 : ℝ)
  have hseq : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hpos : 0 < R - ‖z‖ := sub_pos.mpr hz_lt
    have hlt : (R - ‖z‖) / (n + 2 : ℝ) < R - ‖z‖ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    dsimp [r]; linarith [norm_nonneg z]
  have hr_tendsto : Tendsto r atTop (𝓝 R) := by
    have h0 : Tendsto (fun n : ℕ ↦ (R - ‖z‖) / (n + 2 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [r] using tendsto_const_nhds.sub h0
  have hr_lt : ∀ n, r n < R := fun n ↦ by
    dsimp [r]; linarith [div_pos (sub_pos.mpr hz_lt) (by positivity : (0 : ℝ) < n + 2)]
  have hz_lt_r : ∀ n, ‖z‖ < r n := fun n ↦ by
    have hpos : 0 < R - ‖z‖ := sub_pos.mpr hz_lt
    have hlt : (R - ‖z‖) / (n + 2 : ℝ) < R - ‖z‖ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    dsimp [r]; linarith
  have hstep : ∀ n : ℕ,
      cauchyGreenOp (r n) (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f) z =
        f z - cauchyBoundaryOp (r n) f z := fun n ↦ by
    rw [← cauchy_pompeiu_ball_zero_strict (hseq n) (hr_lt n) (hf.mono ball_subset_closedBall)
      (mem_ball_zero_iff.mpr (hz_lt_r n))]
    exact cauchyGreenOp_congr_ball (fun ζ hζ ↦ conjWirtingerDerivOn_eq_tauCeti_of_mem_nhds
      (closedBall_mem_nhds_of_mem (ball_subset_ball (hr_lt n).le hζ))) z
  have hdg_cont : ContinuousOn (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f)
      (closedBall (0 : ℂ) R) :=
    (contDiffOn_conjWirtingerDerivOn (uniqueDiffOn_closedBall_zero hR) hf).continuousOn
  have hdg_int : IntegrableOn
      (fun ζ ↦ (z - ζ)⁻¹ * conjWirtingerDerivOn (closedBall (0 : ℂ) R) f ζ) (ball (0 : ℂ) R) :=
    integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball
      ((hdg_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
      (fun ζ hζ ↦ norm_le_diskSupNorm hdg_cont (ball_subset_closedBall hζ)) z
  have harea_tendsto :
      Tendsto (fun n ↦ cauchyGreenOp (r n) (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f) z)
        atTop (𝓝 (cauchyGreenOp R (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f) z)) := by
    simp only [cauchyGreenOp_apply]
    refine tendsto_const_nhds.mul ?_
    have heq_ind : ∀ n,
        (∫ ζ in ball (0 : ℂ) (r n),
            (z - ζ)⁻¹ * conjWirtingerDerivOn (closedBall (0 : ℂ) R) f ζ) =
          ∫ ζ in ball (0 : ℂ) R, (ball (0 : ℂ) (r n)).indicator
            (fun ζ ↦ (z - ζ)⁻¹ * conjWirtingerDerivOn (closedBall (0 : ℂ) R) f ζ) ζ :=
      fun n ↦ by rw [setIntegral_indicator measurableSet_ball,
        inter_eq_right.mpr (ball_subset_ball (hr_lt n).le)]
    simp_rw [heq_ind]
    refine tendsto_integral_of_dominated_convergence
      (fun ζ ↦ ‖(z - ζ)⁻¹ * conjWirtingerDerivOn (closedBall (0 : ℂ) R) f ζ‖)
      (fun _ ↦ hdg_int.aestronglyMeasurable.indicator measurableSet_ball) hdg_int.norm ?_ ?_
    · refine fun n ↦ ae_of_all _ fun ζ ↦ ?_
      by_cases hζ : ζ ∈ ball (0 : ℂ) (r n)
      · simp [hζ]
      · simp only [indicator_of_notMem hζ, norm_zero, norm_nonneg]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      have hev : ∀ᶠ n in atTop, ζ ∈ ball (0 : ℂ) (r n) :=
        (hr_tendsto.eventually (Ioi_mem_nhds (mem_ball_zero_iff.mp hζ))).mono
          fun _ hn ↦ mem_ball_zero_iff.mpr hn
      exact tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ by simp [hn])
  have hbnd_tendsto :
      Tendsto (fun n ↦ cauchyBoundaryOp (r n) f z) atTop (𝓝 (cauchyBoundaryOp R f z)) := by
    simp only [cauchyBoundaryOp_apply, circleIntegral]
    refine tendsto_const_nhds.mul ?_
    have hf_cont : ContinuousOn f (closedBall (0 : ℂ) R) := hf.continuousOn
    set Mf := diskSupNorm R f
    have hMf : 0 ≤ Mf := diskSupNorm_nonneg hR.le hf_cont
    have hgap : ∀ n, (R - ‖z‖) / 2 ≤ r n - ‖z‖ := fun n ↦ by
      have hpos : 0 < R - ‖z‖ := sub_pos.mpr hz_lt
      have : (R - ‖z‖) / (n + 2 : ℝ) ≤ (R - ‖z‖) / 2 := by gcongr; linarith
      dsimp [r]; linarith
    have hgap_pos : 0 < (R - ‖z‖) / 2 := by linarith
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ ((R - ‖z‖) / 2)⁻¹ * Mf * R) ?_ ?_ intervalIntegrable_const ?_
    · refine Eventually.of_forall fun n ↦ Continuous.aestronglyMeasurable ?_
      have hcont_d : Continuous (deriv (circleMap (0 : ℂ) (r n))) :=
        ((continuous_circleMap (0 : ℂ) (r n)).mul continuous_const).congr
          fun θ ↦ (deriv_circleMap (0 : ℂ) (r n) θ).symm
      refine hcont_d.smul (Continuous.mul ?_ ?_)
      · refine ((continuous_circleMap (0 : ℂ) (r n)).sub continuous_const).inv₀ fun θ h0 ↦ ?_
        have hnorm : ‖circleMap (0 : ℂ) (r n) θ‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
        rw [norm_circleMap_zero, abs_of_pos (hseq n)] at hnorm
        linarith [hz_lt_r n]
      · exact hf_cont.comp_continuous (continuous_circleMap (0 : ℂ) (r n)) fun θ ↦ by
          rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (hseq n)]
          exact (hr_lt n).le
    · refine Eventually.of_forall fun n ↦ ae_of_all _ fun θ _ ↦ ?_
      rw [smul_eq_mul, deriv_circleMap, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
        norm_circleMap_zero, abs_of_pos (hseq n), norm_inv]
      have hmem : circleMap (0 : ℂ) (r n) θ ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (hseq n)]; exact (hr_lt n).le
      have hdist : (R - ‖z‖) / 2 ≤ ‖circleMap (0 : ℂ) (r n) θ - z‖ := by
        have h1 := norm_sub_norm_le (circleMap (0 : ℂ) (r n) θ) z
        rw [norm_circleMap_zero, abs_of_pos (hseq n)] at h1; exact (hgap n).trans h1
      have hinv_le := inv_anti₀ hgap_pos hdist
      calc
        r n * (‖circleMap (0 : ℂ) (r n) θ - z‖⁻¹ * ‖f (circleMap (0 : ℂ) (r n) θ)‖)
            ≤ R * (((R - ‖z‖) / 2)⁻¹ * Mf) := by
              gcongr; exacts [(hr_lt n).le, norm_le_diskSupNorm hf_cont hmem]
        _ = ((R - ‖z‖) / 2)⁻¹ * Mf * R := by ring
    · refine ae_of_all _ fun θ _ ↦ ?_
      have hcmap : Tendsto (fun n ↦ circleMap (0 : ℂ) (r n) θ) atTop
          (𝓝 (circleMap (0 : ℂ) R θ)) := by
        simp only [circleMap, zero_add]
        exact (Complex.continuous_ofReal.tendsto R |>.comp hr_tendsto).mul tendsto_const_nhds
      have hderiv : Tendsto (fun n ↦ deriv (circleMap (0 : ℂ) (r n)) θ) atTop
          (𝓝 (deriv (circleMap (0 : ℂ) R) θ)) := by
        simp only [deriv_circleMap]; exact hcmap.mul tendsto_const_nhds
      have hne : circleMap (0 : ℂ) R θ - z ≠ 0 := fun h0 ↦ by
        have hnorm : ‖circleMap (0 : ℂ) R θ‖ = ‖z‖ := by rw [sub_eq_zero.mp h0]
        rw [norm_circleMap_zero, abs_of_pos hR] at hnorm; linarith
      have hf_lim : Tendsto (fun n ↦ f (circleMap (0 : ℂ) (r n) θ)) atTop
          (𝓝 (f (circleMap (0 : ℂ) R θ))) := by
        have hmem_R : circleMap (0 : ℂ) R θ ∈ closedBall (0 : ℂ) R := by
          rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]
        refine (hf_cont _ hmem_R).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hcmap, ?_⟩)
        refine Eventually.of_forall fun n ↦ ?_
        rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos (hseq n)]; exact (hr_lt n).le
      exact hderiv.smul (((hcmap.sub tendsto_const_nhds).inv₀ hne).mul hf_lim)
  exact tendsto_nhds_unique (harea_tendsto.congr hstep) (tendsto_const_nhds.sub hbnd_tendsto)

/-- **Lemma 3.1 (second formula, `main.tex:258`)**: If `f ∈ C¹(closedBall 0 R)` (`R > 0`), then
`T̄(∂f)(z) = f(z) - S̄(f)(z)` for every `z ∈ ball 0 R`. -/
theorem conjCauchyGreenOp_wirtingerDerivOn {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    conjCauchyGreenOp R (wirtingerDerivOn (closedBall (0 : ℂ) R) f) z =
      f z - conjCauchyBoundaryBarOp R f z := by
  have hcf : ContDiffOn ℝ 1 (fun w ↦ conj (f w)) (closedBall (0 : ℂ) R) :=
    (Complex.conjCLE.contDiff (n := 1)).comp_contDiffOn hf
  have hcp := cauchyGreenOp_conjWirtingerDerivOn hR hcf hz
  have hcongr : EqOn (fun ζ ↦ conj (wirtingerDerivOn (closedBall (0 : ℂ) R) f ζ))
      (conjWirtingerDerivOn (closedBall (0 : ℂ) R) (fun w ↦ conj (f w))) (ball (0 : ℂ) R) :=
    fun _ hζ ↦ conj_wirtingerDerivOn
      (hf.differentiableOn one_ne_zero _ (ball_subset_closedBall hζ))
      (uniqueDiffOn_closedBall_zero hR _ (ball_subset_closedBall hζ))
  rw [conjCauchyGreenOp_apply, cauchyGreenOp_congr_ball hcongr z, hcp, map_sub,
    Complex.conj_conj, conjCauchyBoundaryBarOp_apply]

/-- Translated-disk Cauchy–Pompeiu formula on `closedBall z₀ r` (`r > 0`) for `w ∈ ball z₀ r`. -/
theorem cauchyGreenDomainOp_ball_conjWirtingerDerivOn {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : ContDiffOn ℝ 1 f (closedBall z₀ r)) {w : ℂ} (hw : w ∈ ball z₀ r) :
    cauchyGreenDomainOp (ball z₀ r) (conjWirtingerDerivOn (closedBall z₀ r) f) w =
      f w - (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ζ in C(z₀, r), (ζ - w)⁻¹ * f ζ := by
  let g : ℂ → ℂ := fun u ↦ f (z₀ + u)
  have hmaps : MapsTo (fun u : ℂ ↦ z₀ + u) (closedBall (0 : ℂ) r) (closedBall z₀ r) :=
    fun u hu ↦ by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact mem_closedBall_zero_iff.mp hu
  have hg : ContDiffOn ℝ 1 g (closedBall (0 : ℂ) r) :=
    hf.comp ((contDiff_const.add contDiff_id).contDiffOn) hmaps
  have hwu : w - z₀ ∈ ball (0 : ℂ) r := by simpa [mem_ball, dist_eq_norm] using hw
  have hcp := cauchyGreenOp_conjWirtingerDerivOn hr hg hwu
  have hdg : ∀ u ∈ ball (0 : ℂ) r,
      conjWirtingerDerivOn (closedBall (0 : ℂ) r) g u =
        conjWirtingerDerivOn (closedBall z₀ r) f (z₀ + u) := by
    intro u hu
    have hu1 : closedBall (0 : ℂ) r ∈ 𝓝 u := closedBall_mem_nhds_of_mem hu
    have hu2 : closedBall z₀ r ∈ 𝓝 (z₀ + u) :=
      closedBall_mem_nhds_of_mem (by simpa [mem_ball, dist_eq_norm] using hu)
    rw [conjWirtingerDerivOn_apply, conjWirtingerDerivOn_apply,
      fderivWithin_of_mem_nhds hu1, fderivWithin_of_mem_nhds hu2]
    have hcomp : HasFDerivAt g (fderiv ℝ f (z₀ + u)) u := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        ((hf.differentiableOn one_ne_zero).differentiableAt hu2).hasFDerivAt.comp u
          ((hasFDerivAt_id (𝕜 := ℝ) u).const_add z₀)
    rw [hcomp.fderiv]
  have harea :
      cauchyGreenOp r (conjWirtingerDerivOn (closedBall (0 : ℂ) r) g) (w - z₀) =
        cauchyGreenDomainOp (ball z₀ r) (conjWirtingerDerivOn (closedBall z₀ r) f) w := by
    rw [cauchyGreenOp_congr_ball hdg (w - z₀), cauchyGreenOp_apply, cauchyGreenDomainOp_apply]
    congr 1
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    rw [← MeasureTheory.integral_add_left_eq_self
      (fun ζ ↦ (ball z₀ r).indicator
        (fun ζ ↦ (w - ζ)⁻¹ * conjWirtingerDerivOn (closedBall z₀ r) f ζ) ζ) z₀]
    congr 1; funext u
    by_cases hu : u ∈ ball (0 : ℂ) r
    · have hzu : z₀ + u ∈ ball z₀ r := by simpa [mem_ball, dist_eq_norm] using hu
      simp only [indicator_of_mem hu, indicator_of_mem hzu, sub_sub]
    · have hzu : z₀ + u ∉ ball z₀ r := by simpa [mem_ball, dist_eq_norm] using hu
      simp [hu, hzu]
  have hbnd :
      cauchyBoundaryOp r g (w - z₀) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ ζ in C(z₀, r), (ζ - w)⁻¹ * f ζ := by
    simp only [cauchyBoundaryOp_apply, circleIntegral]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hc : circleMap z₀ r θ = z₀ + circleMap (0 : ℂ) r θ := by simp [circleMap]
    have hd : deriv (circleMap z₀ r) θ = deriv (circleMap (0 : ℂ) r) θ := by
      simp [deriv_circleMap, circleMap]
    have hsub : circleMap (0 : ℂ) r θ - (w - z₀) = z₀ + circleMap (0 : ℂ) r θ - w := by ring
    rw [hc, hd]; simp only [g, hsub]
  rw [← harea, hcp, hbnd]; simp [g]

end DiskPompeiu

/-! ### 3. Iterated Cauchy–Pompeiu Formula (Lemma 3.2) -/

section IteratedPompeiu

/-- For any bounded measurable function `f` on `ball 0 R`, `cauchyGreenOp R f` is continuous on
all of `ℂ`. -/
private theorem continuous_cauchyGreenOp_of_bounded {R : ℝ} {f : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (ball (0 : ℂ) R)))
    (hf_bdd : ∀ ζ ∈ ball (0 : ℂ) R, ‖f ζ‖ ≤ M) :
    Continuous (cauchyGreenOp R f) := by
  rw [continuous_iff_continuousAt]
  intro w
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpi : 0 < Real.pi := Real.pi_pos
  have htend := TauCeti.tendsto_integral_norm_sub_inv_sub_sub_inv_closedBall
    (tendsto_id : Tendsto id (𝓝 w) (𝓝 w)) (0 : ℂ) R
  have hbound_pos : 0 < Real.pi * ε / (M + 1) := by positivity
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp htend _ hbound_pos
  refine ⟨δ, hδ, fun z hz ↦ ?_⟩
  rw [dist_eq_norm, cauchyGreenOp_apply, cauchyGreenOp_apply, ← mul_sub, norm_mul,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg hpi.le]
  have hint_z := integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball
    hf_meas hf_bdd z
  have hint_w := integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball
    hf_meas hf_bdd w
  have hdiff_int :
      (∫ ζ in ball (0 : ℂ) R, (z - ζ)⁻¹ * f ζ) - (∫ ζ in ball (0 : ℂ) R, (w - ζ)⁻¹ * f ζ) =
        ∫ ζ in ball (0 : ℂ) R, ((z - ζ)⁻¹ - (w - ζ)⁻¹) * f ζ := by
    rw [← integral_sub hint_z hint_w]
    exact setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ by ring
  rw [hdiff_int]
  have hker_int : IntegrableOn (fun ζ ↦ ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖) (ball (0 : ℂ) R) := by
    have h1 : IntegrableOn (fun ζ : ℂ ↦ (ζ - z)⁻¹) (ball (0 : ℂ) R) :=
      (((Complex.locallyIntegrable_sub_inv z).integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) R)).mono_set ball_subset_closedBall).neg.congr_fun
        (fun ζ _ ↦ by simp [← inv_neg, neg_sub]) measurableSet_ball
    have h2 : IntegrableOn (fun ζ : ℂ ↦ (ζ - w)⁻¹) (ball (0 : ℂ) R) :=
      (((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact
        (isCompact_closedBall (0 : ℂ) R)).mono_set ball_subset_closedBall).neg.congr_fun
        (fun ζ _ ↦ by simp [← inv_neg, neg_sub]) measurableSet_ball
    exact (h1.sub h2).norm
  have hnorm_le :
      ‖∫ ζ in ball (0 : ℂ) R, ((z - ζ)⁻¹ - (w - ζ)⁻¹) * f ζ‖ ≤
        (M + 1) * ∫ ζ in closedBall (0 : ℂ) R, ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖ := by
    rw [← setIntegral_congr_set (ball_ae_eq_closedBall (0 : ℂ) R)]
    calc
      ‖∫ ζ in ball (0 : ℂ) R, ((z - ζ)⁻¹ - (w - ζ)⁻¹) * f ζ‖
          ≤ ∫ ζ in ball (0 : ℂ) R, ‖((z - ζ)⁻¹ - (w - ζ)⁻¹) * f ζ‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ζ in ball (0 : ℂ) R, (M + 1) * ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖ := by
        refine setIntegral_mono_on ?_ (hker_int.const_mul _) measurableSet_ball fun ζ hζ ↦ ?_
        · exact ((hint_z.sub hint_w).congr_fun (fun ζ _ ↦ by simp only [Pi.sub_apply]; ring)
            measurableSet_ball).norm
        · rw [norm_mul, mul_comm (M + 1)]
          have hsub : (z - ζ)⁻¹ - (w - ζ)⁻¹ = -((ζ - z)⁻¹ - (ζ - w)⁻¹) := by
            have ha : -(ζ - z)⁻¹ = (z - ζ)⁻¹ := by rw [← inv_neg, neg_sub]
            have hb : -(ζ - w)⁻¹ = (w - ζ)⁻¹ := by rw [← inv_neg, neg_sub]
            rw [← ha, ← hb]; ring
          rw [hsub, norm_neg]
          exact mul_le_mul_of_nonneg_left ((hf_bdd ζ hζ).trans (by linarith)) (norm_nonneg _)
      _ = (M + 1) * ∫ ζ in ball (0 : ℂ) R, ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖ := integral_const_mul _ _
  have hsmall := hball hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_closedBall
    fun _ _ ↦ norm_nonneg _)] at hsmall
  have hmul : (M + 1) *
      ∫ ζ in closedBall (0 : ℂ) R, ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖ < Real.pi * ε := by
    have hpos : 0 < M + 1 := by linarith
    have := mul_lt_mul_of_pos_left hsmall hpos
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  calc
    Real.pi⁻¹ * ‖∫ ζ in ball (0 : ℂ) R, ((z - ζ)⁻¹ - (w - ζ)⁻¹) * f ζ‖
        ≤ Real.pi⁻¹ * ((M + 1) *
            ∫ ζ in closedBall (0 : ℂ) R, ‖(ζ - z)⁻¹ - (ζ - w)⁻¹‖) := by gcongr
    _ < Real.pi⁻¹ * (Real.pi * ε) := by gcongr
    _ = ε := by field_simp [hpi.ne']

/-- Boundedness and measurability on `ball 0 R` for any iterate `T^j g` of a bounded measurable
function `g` on `ball 0 R`. -/
private theorem bounded_measurable_iter_cauchyGreenOp {R : ℝ} (hR : 0 < R) :
    ∀ (j : ℕ) {g : ℂ → ℂ} {M : ℝ},
      0 ≤ M →
      AEStronglyMeasurable g (volume.restrict (ball (0 : ℂ) R)) →
      (∀ ζ ∈ ball (0 : ℂ) R, ‖g ζ‖ ≤ M) →
      ∃ M' : ℝ, 0 ≤ M' ∧
        AEStronglyMeasurable ((cauchyGreenOp R)^[j] g) (volume.restrict (ball (0 : ℂ) R)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R, ‖(cauchyGreenOp R)^[j] g ζ‖ ≤ M')
  | 0, _, M, hM, hmeas, hbdd => ⟨M, hM, hmeas, hbdd⟩
  | j + 1, g, M, hM, hmeas, hbdd => by
    obtain ⟨M₁, hM₁, hmeas₁, hbdd₁⟩ := bounded_measurable_iter_cauchyGreenOp hR j hM hmeas hbdd
    refine ⟨4 * R * M₁, by positivity, ?_, fun z hz ↦ ?_⟩
    · have hcont := continuous_cauchyGreenOp_of_bounded hM₁ hmeas₁ hbdd₁
      simpa only [Function.iterate_succ_apply'] using
        hcont.aestronglyMeasurable.mono_measure Measure.restrict_le_self
    · rw [Function.iterate_succ_apply']
      have hdom :=
        norm_cauchyGreenDomainOp_le measurableSet_ball isBounded_ball hM₁ hmeas₁ hbdd₁ hz
      have hdiam : Metric.diam (ball (0 : ℂ) R) ≤ 2 * R := Metric.diam_ball hR.le
      have heq_dom : cauchyGreenOp R ((cauchyGreenOp R)^[j] g) z =
          cauchyGreenDomainOp (ball (0 : ℂ) R) ((cauchyGreenOp R)^[j] g) z := by
        rw [cauchyGreenOp_apply, cauchyGreenDomainOp_apply]
      rw [heq_dom]
      calc
        ‖cauchyGreenDomainOp (ball (0 : ℂ) R) ((cauchyGreenOp R)^[j] g) z‖
            ≤ 2 * Metric.diam (ball (0 : ℂ) R) * M₁ := hdom
        _ ≤ 2 * (2 * R) * M₁ := by gcongr
        _ = 4 * R * M₁ := by ring

/-- Linearity of `(cauchyGreenOp R)^[k]` on sums of bounded measurable functions on `ball 0 R`. -/
private theorem iter_cauchyGreenOp_add {R : ℝ} (hR : 0 < R) :
    ∀ (k : ℕ) {f g : ℂ → ℂ} {Mf Mg : ℝ},
      0 ≤ Mf → 0 ≤ Mg →
      AEStronglyMeasurable f (volume.restrict (ball (0 : ℂ) R)) →
      AEStronglyMeasurable g (volume.restrict (ball (0 : ℂ) R)) →
      (∀ ζ ∈ ball (0 : ℂ) R, ‖f ζ‖ ≤ Mf) →
      (∀ ζ ∈ ball (0 : ℂ) R, ‖g ζ‖ ≤ Mg) →
      ∀ z : ℂ, (cauchyGreenOp R)^[k] (fun ζ ↦ f ζ + g ζ) z =
        (cauchyGreenOp R)^[k] f z + (cauchyGreenOp R)^[k] g z
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, f, g, Mf, Mg, hMf, hMg, hfm, hgm, hfb, hgb, z => by
    have hih := iter_cauchyGreenOp_add hR k hMf hMg hfm hgm hfb hgb
    obtain ⟨Mf', _, hfm', hfb'⟩ := bounded_measurable_iter_cauchyGreenOp hR k hMf hfm hfb
    obtain ⟨Mg', _, hgm', hgb'⟩ := bounded_measurable_iter_cauchyGreenOp hR k hMg hgm hgb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [cauchyGreenOp_congr_ball (fun ζ _ ↦ hih ζ) z]
    simp only [cauchyGreenOp_apply, mul_add]
    rw [integral_add
      (integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball hfm' hfb' z)
      (integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball hgm' hgb' z),
      mul_add]

/-- Linearity of `(cauchyGreenOp R)^[k]` on differences of bounded measurable functions on
`ball 0 R`. -/
private theorem iter_cauchyGreenOp_sub {R : ℝ} (hR : 0 < R) :
    ∀ (k : ℕ) {f g : ℂ → ℂ} {Mf Mg : ℝ},
      0 ≤ Mf → 0 ≤ Mg →
      AEStronglyMeasurable f (volume.restrict (ball (0 : ℂ) R)) →
      AEStronglyMeasurable g (volume.restrict (ball (0 : ℂ) R)) →
      (∀ ζ ∈ ball (0 : ℂ) R, ‖f ζ‖ ≤ Mf) →
      (∀ ζ ∈ ball (0 : ℂ) R, ‖g ζ‖ ≤ Mg) →
      ∀ z : ℂ, (cauchyGreenOp R)^[k] (fun ζ ↦ f ζ - g ζ) z =
        (cauchyGreenOp R)^[k] f z - (cauchyGreenOp R)^[k] g z
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, f, g, Mf, Mg, hMf, hMg, hfm, hgm, hfb, hgb, z => by
    have hih := iter_cauchyGreenOp_sub hR k hMf hMg hfm hgm hfb hgb
    obtain ⟨Mf', _, hfm', hfb'⟩ := bounded_measurable_iter_cauchyGreenOp hR k hMf hfm hfb
    obtain ⟨Mg', _, hgm', hgb'⟩ := bounded_measurable_iter_cauchyGreenOp hR k hMg hgm hgb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [cauchyGreenOp_congr_ball (fun ζ _ ↦ hih ζ) z]
    exact cauchyGreenOp_sub_of_integrableOn
      (integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball hfm' hfb' z)
      (integrableOn_sub_inv_mul_of_bounded measurableSet_ball isBounded_ball hgm' hgb' z)

/-- `(cauchyGreenOp R)^[k]` sends the zero function to `0`. -/
private theorem iter_cauchyGreenOp_zero (R : ℝ) :
    ∀ (k : ℕ) (z : ℂ), (cauchyGreenOp R)^[k] (fun _ ↦ (0 : ℂ)) z = 0
  | 0, _ => rfl
  | k + 1, z => by
    rw [Function.iterate_succ_apply',
      cauchyGreenOp_congr_ball (fun ζ _ ↦ iter_cauchyGreenOp_zero R k ζ) z]
    simp [cauchyGreenOp_apply]

/-- Boundedness and measurability of a finite range sum of bounded measurable functions on
`ball 0 R`. -/
private theorem bounded_measurable_sum_range {R : ℝ} {F : ℕ → ℂ → ℂ} :
    ∀ (n : ℕ),
      (∀ j < n, ∃ Mj : ℝ, 0 ≤ Mj ∧
        AEStronglyMeasurable (F j) (volume.restrict (ball (0 : ℂ) R)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R, ‖F j ζ‖ ≤ Mj)) →
      ∃ Mn : ℝ, 0 ≤ Mn ∧
        AEStronglyMeasurable (fun ζ ↦ ∑ j ∈ Finset.range n, F j ζ)
          (volume.restrict (ball (0 : ℂ) R)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R, ‖∑ j ∈ Finset.range n, F j ζ‖ ≤ Mn)
  | 0, _ => ⟨0, le_rfl, aestronglyMeasurable_const, fun _ _ ↦ by simp⟩
  | n + 1, hF => by
    obtain ⟨M1, hM1, hm1, hb1⟩ :=
      bounded_measurable_sum_range n fun j hj ↦ hF j (Nat.lt_succ_of_lt hj)
    obtain ⟨M2, hM2, hm2, hb2⟩ := hF n (Nat.lt_succ_self n)
    refine ⟨M1 + M2, add_nonneg hM1 hM2, ?_, fun ζ hζ ↦ ?_⟩
    · have hadd : (fun ζ ↦ ∑ j ∈ Finset.range (n + 1), F j ζ) =
          (fun ζ ↦ ∑ j ∈ Finset.range n, F j ζ) + F n := funext fun ζ ↦ Finset.sum_range_succ _ n
      rw [hadd]; exact hm1.add hm2
    · rw [Finset.sum_range_succ]; exact (norm_add_le _ _).trans (add_le_add (hb1 ζ hζ) (hb2 ζ hζ))

/-- Linearity of `(cauchyGreenOp R)^[k]` over `Finset.range m` for bounded measurable summands. -/
private theorem iter_cauchyGreenOp_sum_range {R : ℝ} (hR : 0 < R) (k : ℕ) :
    ∀ (m : ℕ) {F : ℕ → ℂ → ℂ},
      (∀ j < m, ∃ Mj : ℝ, 0 ≤ Mj ∧
        AEStronglyMeasurable (F j) (volume.restrict (ball (0 : ℂ) R)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R, ‖F j ζ‖ ≤ Mj)) →
      ∀ z : ℂ, (cauchyGreenOp R)^[k] (fun ζ ↦ ∑ j ∈ Finset.range m, F j ζ) z =
        ∑ j ∈ Finset.range m, (cauchyGreenOp R)^[k] (F j) z
  | 0, _, _, z => by simp [iter_cauchyGreenOp_zero]
  | m + 1, F, hF, z => by
    have hprev := fun j (hj : j < m) ↦ hF j (Nat.lt_succ_of_lt hj)
    obtain ⟨Mm, hMm, hmm, hbm⟩ := hF m (Nat.lt_succ_self m)
    obtain ⟨Ms, hMs, hsm, hsb⟩ := bounded_measurable_sum_range m hprev
    have hstep : (fun ζ ↦ ∑ j ∈ Finset.range (m + 1), F j ζ) =
        fun ζ ↦ (∑ j ∈ Finset.range m, F j ζ) + F m ζ := funext fun ζ ↦ Finset.sum_range_succ _ m
    rw [hstep, iter_cauchyGreenOp_add hR k hMs hMm hsm hmm hsb hbm z,
      iter_cauchyGreenOp_sum_range hR k m hprev z, Finset.sum_range_succ]

/-- Congruence of `(cauchyGreenOp R)^[k]` on functions agreeing on `ball 0 R`. -/
private theorem iter_cauchyGreenOp_congr_ball {R : ℝ} :
    ∀ (k : ℕ) {f g : ℂ → ℂ},
      EqOn f g (ball (0 : ℂ) R) → ∀ z ∈ ball (0 : ℂ) R,
        (cauchyGreenOp R)^[k] f z = (cauchyGreenOp R)^[k] g z
  | 0, _, _, hfg, z, hz => hfg hz
  | k + 1, f, g, hfg, z, _ => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact cauchyGreenOp_congr_ball (fun ζ hζ ↦ iter_cauchyGreenOp_congr_ball k hfg ζ hζ) z

/-- `cauchyBoundaryOp R f` is bounded and measurable on `ball 0 R` whenever
`f ∈ C¹(closedBall 0 R)` (since `S f = f - T (∂̄ f)` on `ball 0 R`). -/
private theorem bounded_measurable_cauchyBoundaryOp {R : ℝ} (hR : 0 < R) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ 1 f (closedBall (0 : ℂ) R)) :
    ∃ M : ℝ, 0 ≤ M ∧
      AEStronglyMeasurable (cauchyBoundaryOp R f) (volume.restrict (ball (0 : ℂ) R)) ∧
      (∀ ζ ∈ ball (0 : ℂ) R, ‖cauchyBoundaryOp R f ζ‖ ≤ M) := by
  have hfc : ContinuousOn f (closedBall (0 : ℂ) R) := hf.continuousOn
  have hdf : ContinuousOn (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f)
      (closedBall (0 : ℂ) R) :=
    (contDiffOn_conjWirtingerDerivOn (uniqueDiffOn_closedBall_zero hR) hf).continuousOn
  have heq : EqOn (cauchyBoundaryOp R f)
      (fun z ↦ f z - cauchyGreenOp R (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f) z)
      (ball (0 : ℂ) R) := fun z hz ↦ by
    have hcp := cauchyGreenOp_conjWirtingerDerivOn hR hf hz; linear_combination hcp
  have hT_cont := continuous_cauchyGreenOp_of_bounded (diskSupNorm_nonneg hR.le hdf)
    ((hdf.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    (fun ζ hζ ↦ norm_le_diskSupNorm hdf (ball_subset_closedBall hζ))
  refine ⟨diskSupNorm R f + 4 * R * diskSupNorm R (conjWirtingerDerivOn (closedBall (0 : ℂ) R) f),
    by linarith [diskSupNorm_nonneg hR.le hfc,
      mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * R) (diskSupNorm_nonneg hR.le hdf)],
    (((hfc.mono ball_subset_closedBall).sub hT_cont.continuousOn).congr heq).aestronglyMeasurable
      measurableSet_ball, fun z hz ↦ ?_⟩
  rw [heq hz]
  have hz_cl : z ∈ closedBall (0 : ℂ) R := ball_subset_closedBall hz
  exact (norm_sub_le _ _).trans (add_le_add (norm_le_diskSupNorm hfc hz_cl)
    (norm_cauchyGreenOp_le hR hdf hz_cl))

/-- **Lemma 3.2 (pure `∂̄` case, `main.tex:265`)**: If `0 < R` and `f ∈ C^m(closedBall 0 R)`, then
`T^m(∂̄^m f)(z) = f(z) - ∑_{j=0}^{m-1} T^j(S(∂̄^j f))(z)` on `ball 0 R`. -/
theorem iteratedCauchyOp_wirtingerIter_conj {R : ℝ} (hR : 0 < R) :
    ∀ (m : ℕ) {f : ℂ → ℂ}, ContDiffOn ℝ m f (closedBall (0 : ℂ) R) →
      ∀ z ∈ ball (0 : ℂ) R,
        iteratedCauchyOp R m 0 (wirtingerIter (closedBall (0 : ℂ) R) 0 m f) z =
          f z - ∑ j ∈ Finset.range m,
            (cauchyGreenOp R)^[j]
              (cauchyBoundaryOp R (wirtingerIter (closedBall (0 : ℂ) R) 0 j f)) z
  | 0, _, _, _, _ => by simp
  | m + 1, f, hf, z, hz => by
    have hu := uniqueDiffOn_closedBall_zero hR
    have hfm : ContDiffOn ℝ m f (closedBall (0 : ℂ) R) := hf.of_le (by norm_cast; omega)
    have hdm : ContDiffOn ℝ 1 (wirtingerIter (closedBall (0 : ℂ) R) 0 m f)
        (closedBall (0 : ℂ) R) := by
      simpa using contDiffOn_wirtingerIter hu hf (i := 0) (j := m) (by omega)
    have hcp_eq : EqOn
        (cauchyGreenOp R (wirtingerIter (closedBall (0 : ℂ) R) 0 (m + 1) f))
        (fun w ↦ wirtingerIter (closedBall (0 : ℂ) R) 0 m f w -
          cauchyBoundaryOp R (wirtingerIter (closedBall (0 : ℂ) R) 0 m f) w)
        (ball (0 : ℂ) R) := fun w hw ↦ by
      rw [wirtingerIter_zero_succ]; exact cauchyGreenOp_conjWirtingerDerivOn hR hdm hw
    have hiter_shift :
        iteratedCauchyOp R (m + 1) 0 (wirtingerIter (closedBall (0 : ℂ) R) 0 (m + 1) f) z =
          (cauchyGreenOp R)^[m]
            (cauchyGreenOp R (wirtingerIter (closedBall (0 : ℂ) R) 0 (m + 1) f)) z := by
      rw [iteratedCauchyOp_def, Function.iterate_zero_apply, Function.iterate_succ_apply]
    rw [hiter_shift, iter_cauchyGreenOp_congr_ball m hcp_eq z hz]
    have hdm_c := hdm.continuousOn
    obtain ⟨Mb, hMb, hbm, hbb⟩ := bounded_measurable_cauchyBoundaryOp hR hdm
    rw [iter_cauchyGreenOp_sub hR m (diskSupNorm_nonneg hR.le hdm_c) hMb
      ((hdm_c.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) hbm
      (fun ζ hζ ↦ norm_le_diskSupNorm hdm_c (ball_subset_closedBall hζ)) hbb z]
    have hih := iteratedCauchyOp_wirtingerIter_conj hR m hfm z hz
    rw [iteratedCauchyOp_def, Function.iterate_zero_apply] at hih
    rw [hih, Finset.sum_range_succ]; ring

/-- Conjugation commutes with iteration of `cauchyGreenOp` / `conjCauchyGreenOp`. -/
private theorem iter_conjCauchyGreenOp_apply (R : ℝ) :
    ∀ (k : ℕ) (g : ℂ → ℂ) (z : ℂ),
      (conjCauchyGreenOp R)^[k] g z = conj ((cauchyGreenOp R)^[k] (fun w ↦ conj (g w)) z)
  | 0, g, z => by simp
  | k + 1, g, z => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', conjCauchyGreenOp_apply]
    congr 1
    exact cauchyGreenOp_congr_ball (fun ζ _ ↦ by
      rw [iter_conjCauchyGreenOp_apply R k g ζ, Complex.conj_conj]) z

/-- Conjugation intertwines `wirtingerIter s k 0 f` and `wirtingerIter s 0 k (conj ∘ f)` on
`closedBall 0 R`. -/
private theorem conj_wirtingerIter_holo {R : ℝ} (hR : 0 < R) :
    ∀ (k : ℕ) {f : ℂ → ℂ}, ContDiffOn ℝ k f (closedBall (0 : ℂ) R) →
      EqOn (fun z ↦ conj (wirtingerIter (closedBall (0 : ℂ) R) k 0 f z))
        (wirtingerIter (closedBall (0 : ℂ) R) 0 k (fun w ↦ conj (f w)))
        (closedBall (0 : ℂ) R)
  | 0, _, _, _, _ => by simp
  | k + 1, f, hf, z, hz => by
    have hu := uniqueDiffOn_closedBall_zero hR
    have hih := conj_wirtingerIter_holo hR k (hf.of_le (by norm_cast; omega))
    have hdk : ContDiffOn ℝ 1 (wirtingerIter (closedBall (0 : ℂ) R) k 0 f)
        (closedBall (0 : ℂ) R) := by
      simpa using contDiffOn_wirtingerIter hu hf (i := k) (j := 0) (by omega)
    simp only [wirtingerIter_succ_left, wirtingerIter_zero_succ]
    rw [conj_wirtingerDerivOn (hdk.differentiableOn one_ne_zero z hz) (hu z hz)]
    exact conjWirtingerDerivOn_congr hih hz

/-- **Lemma 3.2 (pure `∂` case, `main.tex:266`)**: If `0 < R` and `f ∈ C^m(closedBall 0 R)`, then
`T̄^m(∂^m f)(z) = f(z) - ∑_{j=0}^{m-1} T̄^j(S̄(∂^j f))(z)` on `ball 0 R`. -/
theorem iteratedCauchyOp_wirtingerIter_holo {R : ℝ} (hR : 0 < R) (m : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ m f (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    iteratedCauchyOp R 0 m (wirtingerIter (closedBall (0 : ℂ) R) m 0 f) z =
      f z - ∑ j ∈ Finset.range m,
        (conjCauchyGreenOp R)^[j]
          (conjCauchyBoundaryBarOp R (wirtingerIter (closedBall (0 : ℂ) R) j 0 f)) z := by
  have hcf : ContDiffOn ℝ m (fun w ↦ conj (f w)) (closedBall (0 : ℂ) R) :=
    (Complex.conjCLE.contDiff (n := m)).comp_contDiffOn hf
  have hconj := iteratedCauchyOp_wirtingerIter_conj hR m hcf z hz
  rw [iteratedCauchyOp_def, Function.iterate_zero_apply] at hconj
  rw [iteratedCauchyOp_def, Function.iterate_zero_apply, iter_conjCauchyGreenOp_apply]
  rw [iter_cauchyGreenOp_congr_ball m
    ((conj_wirtingerIter_holo hR m hf).mono ball_subset_closedBall) z hz, hconj, map_sub,
    Complex.conj_conj, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ m := (Finset.mem_range.mp hj).le
  have hfj : ContDiffOn ℝ j f (closedBall (0 : ℂ) R) := hf.of_le (by norm_cast)
  rw [iter_conjCauchyGreenOp_apply]
  congr 1
  refine iter_cauchyGreenOp_congr_ball j (fun w _ ↦ ?_) z hz
  rw [conjCauchyBoundaryBarOp_apply, Complex.conj_conj]
  simp only [cauchyBoundaryOp_apply]
  congr 1
  exact circleIntegral.integral_congr hR.le fun ζ hζ ↦ by
    have heq := conj_wirtingerIter_holo hR j hfj (sphere_subset_closedBall hζ)
    dsimp only at heq; rw [heq]

/-- **Lemma 3.2 (general mixed case, `main.tex:262-263`)**: If `0 < R` and
`f ∈ C^{μ + ν}(closedBall 0 R)`, then for every `z ∈ ball 0 R`,
`T^ν T̄^μ (∂^μ ∂̄^ν f)(z) =`
`f(z) - ∑_{j < ν} T^j(S(∂̄^j f))(z) - ∑_{j < μ} T^ν T̄^j(S̄(∂^j ∂̄^ν f))(z)`. -/
theorem iteratedCauchyOp_wirtingerIter {R : ℝ} (hR : 0 < R) (μ ν : ℕ) {f : ℂ → ℂ}
    (hf : ContDiffOn ℝ (μ + ν : ℕ) f (closedBall (0 : ℂ) R)) {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) :
    iteratedCauchyOp R ν μ (wirtingerIter (closedBall (0 : ℂ) R) μ ν f) z =
      f z -
        (∑ j ∈ Finset.range ν,
          (cauchyGreenOp R)^[j]
            (cauchyBoundaryOp R (wirtingerIter (closedBall (0 : ℂ) R) 0 j f)) z) -
        (∑ j ∈ Finset.range μ,
          (cauchyGreenOp R)^[ν] ((conjCauchyGreenOp R)^[j]
            (conjCauchyBoundaryBarOp R (wirtingerIter (closedBall (0 : ℂ) R) j ν f))) z) := by
  have hu := uniqueDiffOn_closedBall_zero hR
  set g : ℂ → ℂ := wirtingerIter (closedBall (0 : ℂ) R) 0 ν f
  have hg : ContDiffOn ℝ μ g (closedBall (0 : ℂ) R) := by
    simpa [g] using contDiffOn_wirtingerIter hu hf (i := 0) (j := ν) (by omega)
  have hfv : ContDiffOn ℝ ν f (closedBall (0 : ℂ) R) := hf.of_le (by norm_cast; omega)
  have hiter_g : ∀ j : ℕ,
      wirtingerIter (closedBall (0 : ℂ) R) j 0 g =
        wirtingerIter (closedBall (0 : ℂ) R) j ν f := fun j ↦ by
    simp only [wirtingerIter_def, Function.iterate_zero_apply, g]
  let F : ℕ → ℂ → ℂ := fun j ↦
    (conjCauchyGreenOp R)^[j]
      (conjCauchyBoundaryBarOp R (wirtingerIter (closedBall (0 : ℂ) R) j ν f))
  have hholo : EqOn
      ((conjCauchyGreenOp R)^[μ] (wirtingerIter (closedBall (0 : ℂ) R) μ ν f))
      (fun w ↦ g w - ∑ j ∈ Finset.range μ, F j w) (ball (0 : ℂ) R) := fun w hw ↦ by
    have h1 := iteratedCauchyOp_wirtingerIter_holo hR μ hg hw
    rw [iteratedCauchyOp_def, Function.iterate_zero_apply] at h1
    simpa only [hiter_g, F] using h1
  rw [iteratedCauchyOp_def, iter_cauchyGreenOp_congr_ball ν hholo z hz]
  have hterm_bm : ∀ j < μ,
      ∃ Mj : ℝ, 0 ≤ Mj ∧
        AEStronglyMeasurable (F j) (volume.restrict (ball (0 : ℂ) R)) ∧
        (∀ ζ ∈ ball (0 : ℂ) R, ‖F j ζ‖ ≤ Mj) := by
    intro j hj
    have hdj : ContDiffOn ℝ 1 (wirtingerIter (closedBall (0 : ℂ) R) j ν f)
        (closedBall (0 : ℂ) R) :=
      (contDiffOn_wirtingerIter hu hf (i := j) (j := ν) (by omega)).of_le (by norm_cast; omega)
    have hcdj : ContDiffOn ℝ 1 (fun w ↦ conj (wirtingerIter (closedBall (0 : ℂ) R) j ν f w))
        (closedBall (0 : ℂ) R) := (Complex.conjCLE.contDiff (n := 1)).comp_contDiffOn hdj
    obtain ⟨Mb, hMb, hbm, hbb⟩ := bounded_measurable_cauchyBoundaryOp hR hcdj
    obtain ⟨Mj, hMj, hjm, hjb⟩ := bounded_measurable_iter_cauchyGreenOp hR j hMb hbm hbb
    have hFj_eq : EqOn (F j)
        (fun w ↦ conj ((cauchyGreenOp R)^[j]
          (cauchyBoundaryOp R
            (fun u ↦ conj (wirtingerIter (closedBall (0 : ℂ) R) j ν f u))) w))
        (ball (0 : ℂ) R) := fun w hw ↦ by
      dsimp [F]; rw [iter_conjCauchyGreenOp_apply]
      congr 1; exact iter_cauchyGreenOp_congr_ball j (fun u _ ↦ by simp) w hw
    refine ⟨Mj, hMj, ?_, fun ζ hζ ↦ by rw [hFj_eq hζ, Complex.norm_conj]; exact hjb ζ hζ⟩
    exact (Complex.conjCLE.continuous.comp_aestronglyMeasurable hjm).congr
      (ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ (hFj_eq hw).symm)
  obtain ⟨Ms, hMs, hsm, hsb⟩ := bounded_measurable_sum_range μ hterm_bm
  have hgc := hg.continuousOn
  rw [iter_cauchyGreenOp_sub hR ν (diskSupNorm_nonneg hR.le hgc) hMs
    ((hgc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball) hsm
    (fun ζ hζ ↦ norm_le_diskSupNorm hgc (ball_subset_closedBall hζ)) hsb z]
  rw [iter_cauchyGreenOp_sum_range hR ν μ hterm_bm z]
  have hconj := iteratedCauchyOp_wirtingerIter_conj hR ν hfv z hz
  rw [iteratedCauchyOp_def, Function.iterate_zero_apply] at hconj; rw [hconj]

end IteratedPompeiu

/-! ### 4. Holomorphic/Anti-Holomorphic Disk Integrals (Lemma 3.5 & Corollary 3.6) -/

section DiskMonomialIntegrals

/-- On `circleMap z₀ r`, `conj (ζ - z₀) = r^2 / (ζ - z₀)` for `r ≠ 0`. -/
private theorem conj_sub_eq_sq_div_of_mem_sphere {z₀ ζ : ℂ} {r : ℝ} (hζ : ζ ∈ sphere z₀ r) :
    conj (ζ - z₀) = (r : ℂ) ^ 2 / (ζ - z₀) := by
  have hnorm : ‖ζ - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hζ
  by_cases h0 : ζ - z₀ = 0
  · simp [h0, show r = 0 by rw [← hnorm, h0, norm_zero]]
  · rw [eq_div_iff h0, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_cast

/-- Contour integral `∮_{C(z₀, r)} ((ζ - z₀)^{l+1} * (ζ - w))⁻¹ dζ = 0` for `w ∈ ball z₀ r`. -/
private theorem circleIntegral_inv_sub_pow_mul_sub_eq_zero {z₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ ball z₀ r) (l : ℕ) :
    (∮ ζ in C(z₀, r), ((ζ - z₀) ^ (l + 1) * (ζ - w))⁻¹) = 0 := by
  have hwu : ‖w - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hw
  have hcont : ContinuousOn (fun ζ : ℂ ↦ (ζ - z₀) ^ (-((l + 1 : ℕ) : ℤ))) (sphere z₀ r) := by
    refine ContinuousOn.zpow₀ (continuous_id.sub continuous_const).continuousOn _ fun ζ hζ ↦
      Or.inl fun h0 ↦ ?_
    have hnorm : ‖ζ - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hζ
    rw [show ζ - z₀ = 0 from h0, norm_zero] at hnorm; linarith
  have hsum := hasSum_two_pi_I_cauchyPowerSeries_integral (hcont.circleIntegrable hr.le) hwu
  have hcongr_lhs :
      (∮ ζ in C(z₀, r), (ζ - (z₀ + (w - z₀)))⁻¹ • (ζ - z₀) ^ (-((l + 1 : ℕ) : ℤ))) =
        ∮ ζ in C(z₀, r), ((ζ - z₀) ^ (l + 1) * (ζ - w))⁻¹ :=
    circleIntegral.integral_congr hr.le fun ζ _ ↦ by
      rw [show ζ - (z₀ + (w - z₀)) = ζ - w by ring, smul_eq_mul, zpow_neg, zpow_natCast,
        mul_inv, mul_comm]
  have hterm_zero : ∀ m : ℕ,
      (∮ ζ in C(z₀, r),
        ((w - z₀) / (ζ - z₀)) ^ m • (ζ - z₀)⁻¹ • (ζ - z₀) ^ (-((l + 1 : ℕ) : ℤ))) = 0 := by
    intro m
    have heq : EqOn
        (fun ζ : ℂ ↦ ((w - z₀) / (ζ - z₀)) ^ m • (ζ - z₀)⁻¹ • (ζ - z₀) ^ (-((l + 1 : ℕ) : ℤ)))
        (fun ζ : ℂ ↦ (w - z₀) ^ m • (ζ - z₀) ^ (-((m + l + 2 : ℕ) : ℤ))) (sphere z₀ r) := by
      intro ζ hζ
      have hne : ζ - z₀ ≠ 0 := fun h0 ↦ by
        have hnorm : ‖ζ - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hζ
        rw [h0, norm_zero] at hnorm; linarith
      simp only [smul_eq_mul, div_pow, zpow_neg, zpow_natCast]; field_simp [hne]; ring
    rw [circleIntegral.integral_congr hr.le heq, circleIntegral.integral_smul,
      circleIntegral.integral_sub_zpow_of_ne (by omega : -((m + l + 2 : ℕ) : ℤ) ≠ -1), smul_zero]
  rw [← hcongr_lhs]
  exact (hsum.congr_fun fun m ↦ (hterm_zero m).symm).unique hasSum_zero

/-- **Corollary 3.6 (`main.tex:317`)**: For `r > 0`, `z₀ : ℂ`, `w ∈ ball z₀ r`, and `l : ℕ`,
`∫ ζ in ball z₀ r, (conj (ζ - z₀)) ^ l / (ζ - w) = -(π / (l + 1)) * (conj (w - z₀)) ^ (l + 1)`.
(Recall `dζ̄ ∧ dζ = 2i dA`, so `(-2πi / (l + 1)) / (2i) = -π / (l + 1)`.) -/
theorem integral_conj_sub_pow_div_sub_ball {z₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hw : w ∈ ball z₀ r) (l : ℕ) :
    (∫ ζ in ball z₀ r, (conj (ζ - z₀)) ^ l / (ζ - w)) =
      -(Real.pi : ℂ) / ((l + 1 : ℕ) : ℂ) * (conj (w - z₀)) ^ (l + 1) := by
  let F : ℂ → ℂ := fun ζ ↦ (conj (ζ - z₀)) ^ (l + 1)
  have hF_cd : ContDiff ℝ 1 F :=
    ((Complex.conjCLE.contDiff (n := 1)).comp (contDiff_id.sub contDiff_const)).pow (l + 1)
  have hdF : ∀ ζ ∈ ball z₀ r,
      conjWirtingerDerivOn (closedBall z₀ r) F ζ =
        ((l + 1 : ℕ) : ℂ) * (conj (ζ - z₀)) ^ l := by
    intro ζ hζ
    rw [conjWirtingerDerivOn_apply, fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hζ)]
    have hsub : HasFDerivAt (fun x : ℂ ↦ conj (x - z₀)) (Complex.conjCLE : ℂ →L[ℝ] ℂ) ζ := by
      have h1 : HasFDerivAt (fun x : ℂ ↦ x - z₀) (ContinuousLinearMap.id ℝ ℂ) ζ :=
        (hasFDerivAt_id (𝕜 := ℝ) ζ).sub_const z₀
      have h2 := Complex.conjCLE.hasFDerivAt.comp ζ h1
      change HasFDerivAt (fun x : ℂ ↦ Complex.conjCLE (x - z₀)) _ ζ
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using h2
    have hpow : HasFDerivAt (fun y : ℂ ↦ y ^ (l + 1))
        ((((l + 1 : ℕ) : ℂ) * (conj (ζ - z₀)) ^ l) • (ContinuousLinearMap.id ℝ ℂ))
        (conj (ζ - z₀)) := by
      have hC := (hasDerivAt_pow (l + 1) (conj (ζ - z₀))).hasFDerivAt.restrictScalars ℝ
      convert hC using 1
      ext v
      simp [mul_comm]
    have hF_fd : HasFDerivAt F
        ((((l + 1 : ℕ) : ℂ) * (conj (ζ - z₀)) ^ l) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) ζ := by
      simpa only [Function.comp_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp]
        using hpow.comp ζ hsub
    rw [hF_fd.fderiv]
    have h1 : (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 := map_one (starRingEnd ℂ)
    have hI : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := Complex.conj_I
    simp only [smul_apply, smul_eq_mul, h1, hI]
    linear_combination -((2 : ℂ)⁻¹ * (((l + 1 : ℕ) : ℂ) * (conj (ζ - z₀)) ^ l)) * Complex.I_sq
  have hcp := cauchyGreenDomainOp_ball_conjWirtingerDerivOn hr hF_cd.contDiffOn hw
  have hbnd_zero : (∮ ζ in C(z₀, r), (ζ - w)⁻¹ * F ζ) = 0 := by
    have heq : EqOn (fun ζ ↦ (ζ - w)⁻¹ * F ζ)
        (fun ζ ↦ ((r : ℂ) ^ 2) ^ (l + 1) • ((ζ - z₀) ^ (l + 1) * (ζ - w))⁻¹) (sphere z₀ r) := by
      intro ζ hζ
      simp only [F, conj_sub_eq_sq_div_of_mem_sphere hζ, div_pow, smul_eq_mul, mul_inv]
      ring
    rw [circleIntegral.integral_congr hr.le heq, circleIntegral.integral_smul,
      circleIntegral_inv_sub_pow_mul_sub_eq_zero hr hw l, smul_zero]
  rw [hbnd_zero, mul_zero, sub_zero, cauchyGreenDomainOp_apply] at hcp
  have harea :
      (∫ ζ in ball z₀ r, (w - ζ)⁻¹ * conjWirtingerDerivOn (closedBall z₀ r) F ζ) =
        -((l + 1 : ℕ) : ℂ) * ∫ ζ in ball z₀ r, (conj (ζ - z₀)) ^ l / (ζ - w) := by
    rw [setIntegral_congr_fun measurableSet_ball fun ζ hζ ↦ by rw [hdF ζ hζ],
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_ball fun ζ _ ↦ ?_
    have hinv : (w - ζ)⁻¹ = -(ζ - w)⁻¹ := by rw [← inv_neg, neg_sub]
    rw [hinv, div_eq_mul_inv]
    ring
  rw [harea] at hcp
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hl : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
  have hcp' : (Real.pi : ℂ)⁻¹ * (-((l + 1 : ℕ) : ℂ) *
      ∫ ζ in ball z₀ r, (conj (ζ - z₀)) ^ l / (ζ - w)) = (conj (w - z₀)) ^ (l + 1) := hcp
  field_simp [hpi, hl] at hcp' ⊢
  linear_combination -hcp'

/-- **Lemma 3.5 (`main.tex:298-302`)**: If `φ : ℂ → ℂ` is entire (`Differentiable ℂ φ`), `r > 0`,
and `z₀ : ℂ`, then `w ↦ conj (∫ ζ in ball z₀ r, conj (φ ζ) / (ζ - w))` is holomorphic
(`DifferentiableOn ℂ`) on `ball z₀ r` (equivalently, the integral is anti-holomorphic on
`ball z₀ r`). -/
theorem differentiableOn_conj_integral_conj_holomorphic_ball {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    {z₀ : ℂ} {r : ℝ} (hr : 0 < r) :
    DifferentiableOn ℂ (fun w ↦ conj (∫ ζ in ball z₀ r, conj (φ ζ) / (ζ - w))) (ball z₀ r) := by
  let R : ℝ≥0 := ⟨r, hr.le⟩
  have hR_pos : (0 : ℝ≥0) < R := hr
  have hfps := hφ.hasFPowerSeriesOnBall z₀ hR_pos
  set a : ℕ → ℂ := fun l ↦ cauchyPowerSeries φ z₀ R l (fun _ ↦ 1)
  have ha_eq : ∀ (l : ℕ) (u : ℂ), cauchyPowerSeries φ z₀ R l (fun _ ↦ u) = a l * u ^ l := by
    intro l u
    have h := (cauchyPowerSeries φ z₀ R l).map_smul_univ (fun _ : Fin l ↦ u)
      (fun _ : Fin l ↦ (1 : ℂ))
    simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
    rw [h, mul_comm]
  have hsum_phi : ∀ ζ : ℂ, HasSum (fun l ↦ a l * (ζ - z₀) ^ l) (φ ζ) := by
    intro ζ
    have hmem : ζ - z₀ ∈ Metric.eball (0 : ℂ) ⊤ := by simp
    have hs := hfps.hasSum hmem
    simpa only [add_sub_cancel, ha_eq] using hs
  have hsum_norm : Summable (fun l : ℕ ↦ ‖a l‖ * r ^ l) := by
    have hrad : (cauchyPowerSeries φ z₀ R).radius = ⊤ :=
      top_le_iff.mp hfps.r_le
    have hlt : (R : ENNReal) < (cauchyPowerSeries φ z₀ R).radius := by
      rw [hrad]; exact ENNReal.coe_lt_top
    have h1 := (cauchyPowerSeries φ z₀ R).summable_norm_mul_pow hlt
    refine h1.congr fun l ↦ ?_
    have ha_norm : ‖a l‖ = ‖cauchyPowerSeries φ z₀ R l‖ := by
      apply le_antisymm
      · exact (cauchyPowerSeries φ z₀ R l).le_opNorm (fun _ ↦ (1 : ℂ)) |>.trans (by simp)
      · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg (a l)) fun m ↦ ?_
        have hm : cauchyPowerSeries φ z₀ R l m = a l * ∏ i : Fin l, m i := by
          have h := (cauchyPowerSeries φ z₀ R l).map_smul_univ m (fun _ : Fin l ↦ (1 : ℂ))
          simp only [smul_eq_mul, mul_one] at h
          rw [h, mul_comm]
        rw [hm, norm_mul, norm_prod]
    rw [ha_norm]
    rfl
  let ψ : ℂ → ℂ := fun w ↦
    -(Real.pi : ℂ) * ∑' l : ℕ, (a l / ((l + 1 : ℕ) : ℂ)) * (w - z₀) ^ (l + 1)
  have hψ_diff : DifferentiableOn ℂ ψ (ball z₀ r) := by
    let term : ℕ → ℂ → ℂ := fun l w ↦ (a l / ((l + 1 : ℕ) : ℂ)) * (w - z₀) ^ (l + 1)
    have hterm_le : ∀ (l : ℕ) (w : ℂ), w ∈ ball z₀ r → ‖term l w‖ ≤ ‖a l‖ * r ^ l * r := by
      intro l w hw
      have hwl : ‖w - z₀‖ ≤ r := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hw).le
      have hdiv_le : ‖a l‖ / ((l + 1 : ℕ) : ℝ) ≤ ‖a l‖ :=
        div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos l)
      dsimp [term]
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, pow_succ]
      calc
        ‖a l‖ / ((l + 1 : ℕ) : ℝ) * (‖w - z₀‖ ^ l * ‖w - z₀‖)
            ≤ ‖a l‖ * (r ^ l * r) := by gcongr
        _ = ‖a l‖ * r ^ l * r := by ring
    have htend : TendstoUniformlyOn (fun N w ↦ ∑ l ∈ Finset.range N, term l w)
        (fun w ↦ ∑' l : ℕ, term l w) atTop (ball z₀ r) :=
      tendstoUniformlyOn_tsum_nat (hsum_norm.mul_right r) hterm_le
    have hsum_diff : DifferentiableOn ℂ (fun w ↦ ∑' l : ℕ, term l w) (ball z₀ r) := by
      refine htend.differentiableOn (Eventually.of_forall fun N ↦ ?_) isOpen_ball
      refine DifferentiableOn.fun_sum fun l _ ↦ ?_
      exact (((differentiable_id.sub (differentiable_const z₀)).pow
        (l + 1)).const_mul _).differentiableOn
    exact hsum_diff.const_mul (-(Real.pi : ℂ))
  refine hψ_diff.congr fun w hw ↦ ?_
  have hsum_int :
      (∫ ζ in ball z₀ r, conj (φ ζ) / (ζ - w)) =
        ∑' l : ℕ, ∫ ζ in ball z₀ r, conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w) := by
    have hpt : ∀ ζ : ℂ,
        conj (φ ζ) / (ζ - w) = ∑' l : ℕ, conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w) := by
      intro ζ
      have h1 : HasSum (fun l ↦ conj (a l) * (conj (ζ - z₀)) ^ l) (conj (φ ζ)) :=
        ((hsum_phi ζ).map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous).congr_fun
          fun l ↦ by simp
      exact (h1.div_const (ζ - w)).tsum_eq.symm
    simp_rw [hpt]
    have hker_int : IntegrableOn (fun ζ : ℂ ↦ ‖(ζ - w)⁻¹‖) (ball z₀ r) :=
      (integrableOn_norm_sub_inv isBounded_ball w (Δ := ball z₀ r)).congr_fun
        (fun ζ _ ↦ by simp) measurableSet_ball
    have hint_l : ∀ l : ℕ,
        IntegrableOn (fun ζ ↦ conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w)) (ball z₀ r) :=
      fun l ↦ integrableOn_div_sub_of_bounded measurableSet_ball isBounded_ball
        ((continuous_const.mul ((Complex.conjCLE.continuous.comp
          (continuous_id.sub continuous_const)).pow l)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self)
        (fun ζ hζ ↦ by
          have hζr : ‖ζ - z₀‖ ≤ r := by simpa [dist_eq_norm] using (mem_ball.mp hζ).le
          change ‖conj (a l) * (conj (ζ - z₀)) ^ l‖ ≤ ‖a l‖ * r ^ l
          rw [norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj]; gcongr) w
    have hnorm_sum :
        Summable (fun l : ℕ ↦
          ∫ ζ in ball z₀ r, ‖conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w)‖) := by
      refine Summable.of_nonneg_of_le
        (fun l ↦ setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _)
        (fun l ↦ ?_) (hsum_norm.mul_right (∫ ζ in ball z₀ r, ‖(ζ - w)⁻¹‖))
      calc
        ∫ ζ in ball z₀ r, ‖conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w)‖
            ≤ ∫ ζ in ball z₀ r, (‖a l‖ * r ^ l) * ‖(ζ - w)⁻¹‖ := by
          refine setIntegral_mono_on (hint_l l).norm (hker_int.const_mul _) measurableSet_ball
            fun ζ hζ ↦ ?_
          have hζr : ‖ζ - z₀‖ ≤ r := by simpa [dist_eq_norm] using (mem_ball.mp hζ).le
          rw [div_eq_mul_inv, norm_mul, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_conj]
          gcongr
        _ = (‖a l‖ * r ^ l) * ∫ ζ in ball z₀ r, ‖(ζ - w)⁻¹‖ := integral_const_mul _ _
    exact (MeasureTheory.integral_tsum_of_summable_integral_norm hint_l hnorm_sum).symm
  rw [hsum_int]
  have hterm_eval : ∀ l : ℕ,
      (∫ ζ in ball z₀ r, conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w)) =
        -(Real.pi : ℂ) * (conj (a l) / ((l + 1 : ℕ) : ℂ) * (conj (w - z₀)) ^ (l + 1)) := by
    intro l
    have hpull : (fun ζ ↦ conj (a l) * (conj (ζ - z₀)) ^ l / (ζ - w)) =
        fun ζ ↦ conj (a l) * ((conj (ζ - z₀)) ^ l / (ζ - w)) := funext fun _ ↦ by ring
    rw [hpull, integral_const_mul, integral_conj_sub_pow_div_sub_ball hr hw l]
    ring
  simp_rw [hterm_eval]
  rw [tsum_mul_left, map_mul, map_neg, Complex.conj_ofReal]
  dsimp [ψ]
  congr 1
  have hsum_c : Summable (fun l : ℕ ↦
      conj (a l) / ((l + 1 : ℕ) : ℂ) * (conj (w - z₀)) ^ (l + 1)) := by
    refine Summable.of_norm_bounded (g := fun l ↦ (‖a l‖ * r ^ l) * r)
      (hsum_norm.mul_right r) fun l ↦ ?_
    have hwl : ‖w - z₀‖ ≤ r := by simpa [mem_ball, dist_eq_norm] using (mem_ball.mp hw).le
    rw [norm_mul, norm_div, Complex.norm_conj, Complex.norm_natCast, norm_pow,
      Complex.norm_conj, pow_succ]
    have hdiv_le : ‖a l‖ / ((l + 1 : ℕ) : ℝ) ≤ ‖a l‖ :=
      div_le_self (norm_nonneg _) (by exact_mod_cast Nat.succ_pos l)
    calc
      ‖a l‖ / ((l + 1 : ℕ) : ℝ) * (‖w - z₀‖ ^ l * ‖w - z₀‖)
          ≤ ‖a l‖ * (r ^ l * r) := by gcongr
      _ = ‖a l‖ * r ^ l * r := by ring
  have hmap := hsum_c.hasSum.map Complex.conjCLE.toAddMonoidHom Complex.conjCLE.continuous
  have hmap' : HasSum (fun l : ℕ ↦ a l / ((l + 1 : ℕ) : ℂ) * (w - z₀) ^ (l + 1))
      (conj (∑' l : ℕ, conj (a l) / ((l + 1 : ℕ) : ℂ) * (conj (w - z₀)) ^ (l + 1))) :=
    hmap.congr_fun fun l ↦ by simp
  exact hmap'.tsum_eq.symm

end DiskMonomialIntegrals

/-! ### 5. Singular Disk and Punctured-Disk Integrals (Lemmas 3.7 & 3.8) -/

section SingularIntegrals

/-- If `F : ℂ → ℂ` is holomorphic (`DifferentiableOn ℂ F U`) and `conj ∘ F` is also holomorphic on
an open set `U`, then `deriv F z = 0` for every `z ∈ U`. -/
private theorem deriv_eq_zero_of_holo_and_antiholo {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (hFc : DifferentiableOn ℂ (fun w ↦ conj (F w)) U)
    {z : ℂ} (hz : z ∈ U) : deriv F z = 0 := by
  have h1 := (hF.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h2 := (hFc.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h1_r : HasFDerivAt F ((deriv F z) • (ContinuousLinearMap.id ℝ ℂ)) z := by
    convert h1.hasFDerivAt.restrictScalars ℝ using 1; ext v; simp [mul_comm]
  have h2_r : HasFDerivAt (fun w ↦ conj (F w))
      ((deriv (fun w ↦ conj (F w)) z) • (ContinuousLinearMap.id ℝ ℂ)) z := by
    convert h2.hasFDerivAt.restrictScalars ℝ using 1; ext v; simp [mul_comm]
  have heq := (Complex.conjCLE.hasFDerivAt.comp z h1_r).unique h2_r
  have h_one := DFunLike.congr_fun heq (1 : ℂ)
  have h_I := DFunLike.congr_fun heq Complex.I
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one] at h_one h_I
  have h_one' : conj (deriv F z) = deriv (fun w ↦ conj (F w)) z := h_one
  have h_I' : conj (deriv F z * Complex.I) = deriv (fun w ↦ conj (F w)) z * Complex.I := h_I
  rw [map_mul, Complex.conj_I, ← h_one'] at h_I'
  have hc0 : conj (deriv F z) = 0 := by
    have : 2 * (conj (deriv F z) * Complex.I) = 0 := by linear_combination -h_I'
    rcases mul_eq_zero.mp this with h20 | h
    · norm_num at h20
    · exact (mul_eq_zero.mp h).resolve_right Complex.I_ne_zero
  simpa using congr_arg conj hc0

/-- If `F` is holomorphic and `conj ∘ F` is holomorphic on an open set `U`, then
`iteratedDeriv k F z = 0` for every `k ≥ 1` and `z ∈ U`. -/
private theorem iteratedDeriv_eq_zero_of_holo_and_antiholo {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (hFc : DifferentiableOn ℂ (fun w ↦ conj (F w)) U)
    {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : z ∈ U) : iteratedDeriv k F z = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedDeriv_succ']
  have hev : deriv F =ᶠ[𝓝 z] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU.mem_nhds hz, fun w hw ↦ deriv_eq_zero_of_holo_and_antiholo hU hF hFc hw⟩
  rw [hev.iteratedDeriv_eq m]
  simp

/-- Differentiating `w ↦ ∫ ζ in A, g ζ / (ζ - w) ^ (k + 1)` under the integral sign when `A` is
bounded measurable and stays at positive distance from `w`. -/
private theorem hasDerivAt_setIntegral_div_pow {A : Set ℂ} (hA_meas : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) {g : ℂ → ℂ} {Mg : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict A))
    (hg_bdd : ∀ ζ ∈ A, ‖g ζ‖ ≤ Mg) {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ζ ∈ A, δ ≤ ‖ζ - w‖) (k : ℕ) :
    HasDerivAt (fun u ↦ ∫ ζ in A, g ζ / (ζ - u) ^ (k + 1))
      (((k + 1 : ℕ) : ℂ) * ∫ ζ in A, g ζ / (ζ - w) ^ (k + 2)) w := by
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hA_bdd.measure_lt_top⟩
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsep_ball : ∀ u ∈ ball w (δ / 2), ∀ ζ ∈ A, δ / 2 ≤ ‖ζ - u‖ := by
    intro u hu ζ hζ
    have huw : ‖u - w‖ < δ / 2 := by simpa [mem_ball, dist_eq_norm] using hu
    have htri : ‖ζ - w‖ ≤ ‖ζ - u‖ + ‖u - w‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - u) (u - w)
    linarith [hsep ζ hζ]
  have hMg : 0 ≤ max Mg 0 := le_max_right Mg 0
  set C : ℝ := ((k + 1 : ℕ) : ℝ) * max Mg 0 / (δ / 2) ^ (k + 2)
  have hderiv : HasDerivAt (fun u ↦ ∫ ζ in A, g ζ / (ζ - u) ^ (k + 1))
      (∫ ζ in A, ((k + 1 : ℕ) : ℂ) * (g ζ / (ζ - w) ^ (k + 2))) w := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume.restrict A)
      (F' := fun u ζ ↦ ((k + 1 : ℕ) : ℂ) * (g ζ / (ζ - u) ^ (k + 2)))
      (ball_mem_nhds w hδ2) ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
    · refine Eventually.of_forall fun u ↦ hg_meas.div₀ ?_
      exact (((continuous_id.sub continuous_const).pow (k + 1)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self)
    · refine (integrable_const (max Mg 0 / δ ^ (k + 1))).mono' (hg_meas.div₀
        (((continuous_id.sub continuous_const).pow (k + 1)).aestronglyMeasurable.mono_measure
          Measure.restrict_le_self)) ?_
      filter_upwards [ae_restrict_mem hA_meas] with ζ hζ
      rw [norm_div, norm_pow]
      exact div_le_div₀ hMg ((hg_bdd ζ hζ).trans (le_max_left _ _)) (pow_pos hδ (k + 1))
        (pow_le_pow_left₀ hδ.le (hsep ζ hζ) (k + 1))
    · refine AEStronglyMeasurable.const_mul (hg_meas.div₀ ?_) _
      exact (((continuous_id.sub continuous_const).pow (k + 2)).aestronglyMeasurable.mono_measure
        Measure.restrict_le_self)
    · filter_upwards [ae_restrict_mem hA_meas] with ζ hζ u hu
      rw [norm_mul, Complex.norm_natCast, norm_div, norm_pow]
      dsimp [C]; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div₀ hMg ((hg_bdd ζ hζ).trans (le_max_left _ _)) (pow_pos hδ2 (k + 2))
          (pow_le_pow_left₀ hδ2.le (hsep_ball u hu ζ hζ) (k + 2))) (Nat.cast_nonneg _)
    · filter_upwards [ae_restrict_mem hA_meas] with ζ hζ u hu
      have hne : ζ - u ≠ 0 := by
        intro h0; have := hsep_ball u hu ζ hζ; rw [h0, norm_zero] at this; linarith
      have hsub : HasDerivAt (fun x : ℂ ↦ ζ - x) (-1) u := (hasDerivAt_id u).const_sub ζ
      have hpow : HasDerivAt (fun x : ℂ ↦ (ζ - x) ^ (k + 1))
          (-(((k + 1 : ℕ) : ℂ) * (ζ - u) ^ k)) u := by
        simpa [mul_comm] using hsub.fun_pow (k + 1)
      have hmul := (hpow.inv (pow_ne_zero (k + 1) hne)).const_mul (g ζ)
      have hmul' : HasDerivAt (fun x : ℂ ↦ g ζ / (ζ - x) ^ (k + 1))
          (g ζ * (-(-(((k + 1 : ℕ) : ℂ) * (ζ - u) ^ k)) / ((ζ - u) ^ (k + 1)) ^ 2)) u :=
        hmul.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by dsimp; rw [div_eq_mul_inv])
      exact hmul'.congr_deriv (by field_simp [hne]; ring)
  rwa [integral_const_mul] at hderiv

/-- Iterated `ℂ`-derivative of `w ↦ ∫ ζ in A, g ζ / (ζ - w)` on an open set `U` at positive
distance from bounded measurable `A`. -/
private theorem iteratedDeriv_setIntegral_div {A U : Set ℂ} (hA_meas : MeasurableSet A)
    (hA_bdd : Bornology.IsBounded A) (hU : IsOpen U) {g : ℂ → ℂ} {Mg : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict A))
    (hg_bdd : ∀ ζ ∈ A, ‖g ζ‖ ≤ Mg)
    (hsep : ∀ w ∈ U, ∃ δ > 0, ∀ ζ ∈ A, δ ≤ ‖ζ - w‖) :
    ∀ (k : ℕ) {w : ℂ}, w ∈ U →
      iteratedDeriv k (fun u ↦ ∫ ζ in A, g ζ / (ζ - u)) w =
        (Nat.factorial k : ℂ) * ∫ ζ in A, g ζ / (ζ - w) ^ (k + 1)
  | 0, _, _ => by simp
  | k + 1, w, hw => by
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun u ↦ ∫ ζ in A, g ζ / (ζ - u)) =ᶠ[𝓝 w]
        fun u ↦ (Nat.factorial k : ℂ) * ∫ ζ in A, g ζ / (ζ - u) ^ (k + 1) := by
      filter_upwards [hU.mem_nhds hw] with u hu
      exact iteratedDeriv_setIntegral_div hA_meas hA_bdd hU hg_meas hg_bdd hsep k hu
    rw [hev.deriv_eq]
    obtain ⟨δ, hδ, hsep_w⟩ := hsep w hw
    have hd :=
      (hasDerivAt_setIntegral_div_pow hA_meas hA_bdd hg_meas hg_bdd hδ hsep_w k).const_mul
        (Nat.factorial k : ℂ)
    rw [hd.deriv]
    push_cast [Nat.factorial_succ]; ring

/-- **Lemma 3.8 (general nested-balls version, `main.tex:383-389`)**: For nested open balls
`ball c ρ ⊆ ball z₀ R` (`0 < ρ`, `0 < R`), `s ∈ ball c ρ`, `m ≥ 2`, and `n : ℕ`,
`∫ ζ in ball z₀ R \ ball c ρ, (conj (ζ - s)) ^ n / (ζ - s) ^ m = 0`. -/
theorem integral_conj_sub_pow_div_sub_pow_sdiff_ball_general {z₀ c s : ℂ} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hsub : ball c ρ ⊆ ball z₀ R) (hs : s ∈ ball c ρ)
    {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (∫ ζ in ball z₀ R \ ball c ρ, (conj (ζ - s)) ^ n / (ζ - s) ^ m) = 0 := by
  let A : Set ℂ := ball z₀ R \ ball c ρ
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hA_bdd : Bornology.IsBounded A := isBounded_ball.subset Set.sdiff_subset
  let g : ℂ → ℂ := fun ζ ↦ (conj (ζ - s)) ^ n
  have hg_cont : Continuous g :=
    (Complex.conjCLE.continuous.comp (continuous_id.sub continuous_const)).pow n
  have hg_bdd_ball : ∀ ζ ∈ ball z₀ R, ‖g ζ‖ ≤ (R + ‖z₀ - s‖) ^ n := by
    intro ζ hζ
    have hζR : ‖ζ - z₀‖ < R := by simpa [dist_eq_norm] using mem_ball.mp hζ
    have htri : ‖ζ - s‖ ≤ R + ‖z₀ - s‖ := by
      have : ‖ζ - s‖ ≤ ‖ζ - z₀‖ + ‖z₀ - s‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z₀) (z₀ - s)
      linarith
    dsimp [g]; rw [norm_pow, Complex.norm_conj]
    exact pow_le_pow_left₀ (norm_nonneg _) htri n
  have hg_bdd : ∀ ζ ∈ A, ‖g ζ‖ ≤ (R + ‖z₀ - s‖) ^ n := fun ζ hζ ↦ hg_bdd_ball ζ hζ.1
  have hsep : ∀ w ∈ ball c ρ, ∃ δ > 0, ∀ ζ ∈ A, δ ≤ ‖ζ - w‖ := by
    intro w hw
    have hwc : ‖w - c‖ < ρ := by simpa [dist_eq_norm] using mem_ball.mp hw
    refine ⟨ρ - ‖w - c‖, sub_pos.mpr hwc, fun ζ hζ ↦ ?_⟩
    have hζc : ρ ≤ ‖ζ - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hζ.2)
    have htri : ‖ζ - c‖ ≤ ‖ζ - w‖ + ‖w - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - w) (w - c)
    linarith
  let F : ℂ → ℂ := fun w ↦ ∫ ζ in A, g ζ / (ζ - w)
  have hF_holo : DifferentiableOn ℂ F (ball c ρ) := by
    intro w hw
    obtain ⟨δ, hδ, hsep_w⟩ := hsep w hw
    have hd := hasDerivAt_setIntegral_div_pow hA_meas hA_bdd
      (hg_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hg_bdd hδ hsep_w 0
    have hd' : HasDerivAt F (((1 : ℕ) : ℂ) * ∫ ζ in A, g ζ / (ζ - w) ^ 2) w := by
      simpa [F] using hd
    exact hd'.differentiableAt.differentiableWithinAt
  have hF_anti : DifferentiableOn ℂ (fun w ↦ conj (F w)) (ball c ρ) := by
    have hφ : Differentiable ℂ (fun ζ : ℂ ↦ (ζ - s) ^ n) :=
      (differentiable_id.sub (differentiable_const s)).pow n
    have h1 := differentiableOn_conj_integral_conj_holomorphic_ball hφ hR (z₀ := z₀)
    have h2 := differentiableOn_conj_integral_conj_holomorphic_ball hφ hρ (z₀ := c)
    refine ((h1.mono hsub).sub h2).congr fun w _ ↦ ?_
    have hsplit : (∫ ζ in ball z₀ R, g ζ / (ζ - w)) =
        (∫ ζ in A, g ζ / (ζ - w)) + ∫ ζ in ball c ρ, g ζ / (ζ - w) := by
      have hunion : A ∪ ball c ρ = ball z₀ R := Set.sdiff_union_of_subset hsub
      have hint_R := integrableOn_div_sub_of_bounded measurableSet_ball isBounded_ball
        (hg_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hg_bdd_ball w
      rw [← hunion, setIntegral_union disjoint_sdiff_self_left measurableSet_ball
        (hint_R.mono_set Set.sdiff_subset) (hint_R.mono_set hsub)]
    have hF_eq : F w = (∫ ζ in ball z₀ R, conj ((ζ - s) ^ n) / (ζ - w)) -
        ∫ ζ in ball c ρ, conj ((ζ - s) ^ n) / (ζ - w) := by
      have hg_eq : ∀ ζ, conj ((ζ - s) ^ n) = g ζ := fun ζ ↦ by simp [g]
      simp_rw [hg_eq]; dsimp [F]; linear_combination -hsplit
    rw [hF_eq, map_sub]; rfl
  have hiter_zero := iteratedDeriv_eq_zero_of_holo_and_antiholo isOpen_ball hF_holo hF_anti
    (Nat.le_sub_of_add_le' hm) hs
  have hiter_eq := iteratedDeriv_setIntegral_div hA_meas hA_bdd isOpen_ball
    (hg_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self) hg_bdd hsep (m - 1) hs
  have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.le_of_succ_le hm)
  rw [hm_eq] at hiter_eq
  exact (mul_eq_zero.mp (hiter_eq.symm.trans hiter_zero)).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- **Lemma 3.8 (`main.tex:383-389`)**: For `0 < R`, `0 < ρ`, `ball c ρ ⊆ ball 0 R`,
`s ∈ ball c ρ`, `m ≥ 2`, and `n : ℕ`,
`∫ ζ in ball 0 R \ ball c ρ, (conj (ζ - s)) ^ n / (ζ - s) ^ m = 0`. -/
theorem integral_conj_sub_pow_div_sub_pow_sdiff_ball {c s : ℂ} {R ρ : ℝ}
    (hR : 0 < R) (hρ : 0 < ρ) (hsub : ball c ρ ⊆ ball (0 : ℂ) R) (hs : s ∈ ball c ρ)
    {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (∫ ζ in ball (0 : ℂ) R \ ball c ρ, (conj (ζ - s)) ^ n / (ζ - s) ^ m) = 0 :=
  integral_conj_sub_pow_div_sub_pow_sdiff_ball_general hR hρ hsub hs hm n

/-- **Lemma 3.7 (`main.tex:320-324`)**: For `r > 0`, `z₀ : ℂ`, `z ∈ ball z₀ r`, and `l ≥ 1`,
`∫ ζ in ball z₀ r, (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1) = 0`. -/
theorem integral_conj_sub_pow_div_sub_pow_succ_ball {z₀ z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : z ∈ ball z₀ r) {l : ℕ} (hl : 1 ≤ l) :
    (∫ ζ in ball z₀ r, (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)) = 0 := by
  have hz_lt : ‖z - z₀‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hz
  have hgap : 0 < r - ‖z - z₀‖ := sub_pos.mpr hz_lt
  have hε_pos : ∀ n : ℕ, 0 < (r - ‖z - z₀‖) / (n + 2 : ℝ) := fun n ↦ by positivity
  let ε : ℕ → ℝ := fun n ↦ (r - ‖z - z₀‖) / (n + 2 : ℝ)
  have hε_sub : ∀ n : ℕ, ball z (ε n) ⊆ ball z₀ r := fun n ζ hζ ↦ by
    have h1 : ‖ζ - z‖ < ε n := by simpa [dist_eq_norm] using mem_ball.mp hζ
    have h2 : ε n < r - ‖z - z₀‖ := by dsimp [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    have htri : ‖ζ - z₀‖ ≤ ‖ζ - z‖ + ‖z - z₀‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - z₀)
    exact mem_ball.mpr (by rw [dist_eq_norm]; linarith)
  have hnorm_simp : ∀ ζ : ℂ, ‖(conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)‖ = ‖ζ - z‖⁻¹ := by
    intro ζ
    by_cases h0 : ζ - z = 0
    · simp [h0, zero_pow (by omega : l ≠ 0)]
    · rw [norm_div, norm_pow, norm_pow, Complex.norm_conj, pow_succ]
      have hpow_ne : ‖ζ - z‖ ^ l ≠ 0 := pow_ne_zero l (norm_pos_iff.mpr h0).ne'
      rw [div_mul_eq_div_div, div_self hpow_ne, one_div]
  have hint_full : IntegrableOn (fun ζ ↦ (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)) (ball z₀ r) := by
    have hker : IntegrableOn (fun ζ : ℂ ↦ ‖(z - ζ)⁻¹‖) (ball z₀ r) :=
      (integrableOn_norm_sub_inv isBounded_ball z (Δ := ball z₀ r)).congr_fun
        (fun ζ _ ↦ by simp [norm_sub_rev]) measurableSet_ball
    refine hker.mono' ?_ (ae_of_all _ fun ζ ↦ by rw [hnorm_simp, norm_inv, norm_sub_rev])
    have hmeas : Measurable (fun ζ : ℂ ↦ (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)) :=
      ((Complex.conjCLE.continuous.comp
        (continuous_id.sub continuous_const)).pow l).measurable.div
        ((continuous_id.sub continuous_const).pow (l + 1)).measurable
    exact hmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hsplit : ∀ n : ℕ,
      (∫ ζ in ball z₀ r, (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)) =
        ∫ ζ in ball z (ε n), (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1) := by
    intro n
    have hunion : (ball z₀ r \ ball z (ε n)) ∪ ball z (ε n) = ball z₀ r :=
      Set.sdiff_union_of_subset (hε_sub n)
    rw [← hunion, setIntegral_union disjoint_sdiff_self_left measurableSet_ball
      (hint_full.mono_set Set.sdiff_subset) (hint_full.mono_set (hε_sub n))]
    rw [integral_conj_sub_pow_div_sub_pow_sdiff_ball_general hr (hε_pos n) (hε_sub n)
      (mem_ball_self (hε_pos n)) (by omega : 2 ≤ l + 1) l, zero_add]
  have hbound : ∀ n : ℕ,
      ‖∫ ζ in ball z₀ r, (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)‖ ≤ 2 * Real.pi * ε n := by
    intro n
    rw [hsplit n]
    have hker := integrableOn_norm_sub_inv isBounded_closedBall z (Δ := closedBall z (ε n))
    calc
      ‖∫ ζ in ball z (ε n), (conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)‖
          ≤ ∫ ζ in ball z (ε n), ‖(conj (ζ - z)) ^ l / (ζ - z) ^ (l + 1)‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ ζ in ball z (ε n), ‖ζ - z‖⁻¹ := setIntegral_mono_on
        (hint_full.mono_set (hε_sub n)).norm (hker.mono_set ball_subset_closedBall)
        measurableSet_ball fun ζ _ ↦ (hnorm_simp ζ).le
      _ = ∫ ζ in closedBall z (ε n), ‖ζ - z‖⁻¹ :=
        setIntegral_congr_set (ball_ae_eq_closedBall z (ε n))
      _ = 2 * Real.pi * ε n := TauCeti.integral_norm_sub_inv_closedBall (hε_pos n).le z
  have hε_tendsto : Tendsto (fun n : ℕ ↦ 2 * Real.pi * ε n) atTop (𝓝 0) := by
    have h0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using h0.const_mul (2 * Real.pi)
  exact norm_eq_zero.mp (le_antisymm (ge_of_tendsto hε_tendsto (Eventually.of_forall hbound))
    (norm_nonneg _))

/-- Immediate Taylor corollary of Lemma 3.8 (`main.tex:397-398, 411, 419`):
For any `k : ℕ`, `m ≥ k + 2`, `ball c ρ ⊆ ball 0 R`, and `s ∈ ball c ρ`,
`∫ ζ in ball 0 R \ ball c ρ, wirtingerTaylor s_dom k f ζ s / (ζ - s) ^ m = 0`. -/
theorem integral_wirtingerTaylor_div_pow_sdiff_ball (s_dom : Set ℂ) (k : ℕ) (f : ℂ → ℂ)
    {c s : ℂ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ)
    (hsub : ball c ρ ⊆ ball (0 : ℂ) R) (hs : s ∈ ball c ρ) {m : ℕ} (hm : k + 2 ≤ m) :
    (∫ ζ in ball (0 : ℂ) R \ ball c ρ, wirtingerTaylor s_dom k f ζ s / (ζ - s) ^ m) = 0 := by
  let A : Set ℂ := ball (0 : ℂ) R \ ball c ρ
  have hA_meas : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have : IsFiniteMeasure (volume.restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact (isBounded_ball.subset Set.sdiff_subset).measure_lt_top⟩
  have hsep : ∃ δ > 0, ∀ ζ ∈ A, δ ≤ ‖ζ - s‖ := by
    have hsc : ‖s - c‖ < ρ := by simpa [dist_eq_norm] using mem_ball.mp hs
    refine ⟨ρ - ‖s - c‖, sub_pos.mpr hsc, fun ζ hζ ↦ ?_⟩
    have hζc : ρ ≤ ‖ζ - c‖ := not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hζ.2)
    have htri : ‖ζ - c‖ ≤ ‖ζ - s‖ + ‖s - c‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ - s) (s - c)
    linarith
  obtain ⟨δ, hδ, hsep_s⟩ := hsep
  have hterm_int : ∀ (i j : ℕ) (c₀ : ℂ),
      IntegrableOn (fun ζ ↦ c₀ * (ζ - s) ^ i * (conj (ζ - s)) ^ j / (ζ - s) ^ m) A := by
    intro i j c₀
    have hcont :
        ContinuousOn (fun ζ ↦ c₀ * (ζ - s) ^ i * (conj (ζ - s)) ^ j / (ζ - s) ^ m) A := by
      refine ((continuous_const.mul ((continuous_id.sub continuous_const).pow i)).mul
        ((Complex.conjCLE.continuous.comp
          (continuous_id.sub continuous_const)).pow j)).continuousOn.div
        ((continuous_id.sub continuous_const).pow m).continuousOn fun ζ hζ ↦ ?_
      refine pow_ne_zero m fun h0 ↦ ?_
      have := hsep_s ζ hζ; rw [h0, norm_zero] at this; linarith
    refine (integrable_const (‖c₀‖ * (R + ‖s‖) ^ (i + j) / δ ^ m)).mono'
      (hcont.aestronglyMeasurable hA_meas) ?_
    filter_upwards [ae_restrict_mem hA_meas] with ζ hζ
    have hζR : ‖ζ‖ < R := mem_ball_zero_iff.mp hζ.1
    have htri : ‖ζ - s‖ ≤ R + ‖s‖ := (norm_sub_le ζ s).trans (by linarith)
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, Complex.norm_conj,
      mul_assoc, ← pow_add]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri (i + j)) (norm_nonneg _))
      (pow_pos hδ m) (pow_le_pow_left₀ hδ.le (hsep_s ζ hζ) m)
  simp_rw [wirtingerTaylor_apply, Finset.sum_div]
  rw [MeasureTheory.integral_finsetSum _ fun l _ ↦
    integrable_finsetSum _ fun i _ ↦ hterm_int i (l - i) _]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hterm_int i (l - i) _]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_le : i ≤ l := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hmi : 2 ≤ m - i := by omega
  have hrewrite :
      (∫ ζ in A,
        (((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) *
          wirtingerIter s_dom i (l - i) f s * (ζ - s) ^ i * (conj (ζ - s)) ^ (l - i) /
          (ζ - s) ^ m) =
      (((Nat.factorial i * Nat.factorial (l - i) : ℕ) : ℂ)⁻¹) *
        wirtingerIter s_dom i (l - i) f s *
        ∫ ζ in A, (conj (ζ - s)) ^ (l - i) / (ζ - s) ^ (m - i) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hA_meas fun ζ hζ ↦ ?_
    have hne : ζ - s ≠ 0 := by
      intro h0; have := hsep_s ζ hζ; rw [h0, norm_zero] at this; linarith
    have hpow : (ζ - s) ^ m = (ζ - s) ^ i * (ζ - s) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]; field_simp [hne]
  rw [hrewrite, integral_conj_sub_pow_div_sub_pow_sdiff_ball hR hρ hsub hs hmi (l - i), mul_zero]

end SingularIntegrals

end Papers.arxiv_2206_08314

