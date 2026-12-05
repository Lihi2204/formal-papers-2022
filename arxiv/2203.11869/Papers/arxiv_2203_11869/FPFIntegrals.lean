/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CubicTaylor
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.FPF
public import Papers.arxiv_2203_11869.FPFConjugate
public import Papers.arxiv_2203_11869.FPFTaylor
public import Papers.arxiv_2203_11869.FPFMoments

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Conjugacy Bounds, Integrability, and Taylor Cutoff Estimates for FPF

This module establishes the conjugate measurability, `L¹` dual admissibility, potential product
integral, and `O(Δt³)` Taylor cutoff remainder bounds used in Proposition 2 (,
`main.tex` lines 585–600) of Taghvaei and Hosseini (`arXiv:2203.11869v2`):

1. **Conjugate measurability and global bounds**:
   `measurable_realPartialFenchelConjugate_of_continuous`,
   `abs_conjugate_fpfPotential_sub_half_sq_le`, `obs_aemeasurable`, `obs_integrability`, and
   `isDualIntegrable_fpfPotential`.
2. **Product integral, regularity helpers, and Taylor cutoff bound**:
   `integral_fpfPotential_prod`, `contDiff5_fderiv_continuous`, `continuous_fpfConjugateWeight4`,
   `integrable_fpfConjugateWeight4`, and `abs_integral_conjugate_sub_weight4_le`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Conjugate Measurability, Quadratic Bounds, and Dual Integrability -/

section MeasurabilityAndIntegrability

/-- The partial Fenchel conjugate of a jointly measurable potential `f : E → F → ℝ` that is
continuous in `x` for each `y` is jointly measurable on `E × F`. -/
theorem measurable_realPartialFenchelConjugate_of_continuous {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F]
    {f : E → F → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_cont : ∀ y : F, Continuous (fun x ↦ f x y)) :
    Measurable (Function.uncurry (realPartialFenchelConjugate f)) := by
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.SeparableSpace.exists_countable_dense (α := E)
  have : Countable s := hs_cnt.to_subtype
  have heq : Function.uncurry (realPartialFenchelConjugate f) =
      fun p : E × F ↦ ⨆ z : s, ((⟪(z : E), p.1⟫ - f z p.2 : ℝ) : EReal) := by
    ext ⟨x, y⟩
    simp only [Function.uncurry_apply_pair, realPartialFenchelConjugate_def,
      TauCeti.fenchelConjugate_apply, innerₗ_apply_apply]
    refine le_antisymm (iSup_le fun z ↦ ?_) (iSup_le fun z ↦ le_iSup (fun w : E ↦
      (⟪w, x⟫ : EReal) - (f w y : EReal)) z.1)
    have hg : Continuous fun w : E ↦ ((⟪w, x⟫ - f w y : ℝ) : EReal) :=
      continuous_coe_real_ereal.comp ((continuous_id.inner continuous_const).sub (hf_cont y))
    have : (𝓝[(s : Set E)] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (hs_dense.closure_eq ▸ Set.mem_univ z)
    have ht : Tendsto (fun w : E ↦ ((⟪w, x⟫ - f w y : ℝ) : EReal))
        (𝓝[(s : Set E)] z) (𝓝 ((⟪z, x⟫ - f z y : ℝ) : EReal)) :=
      hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := (s : Set E)))
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin (s := (s : Set E))] with w hw
    exact le_iSup (fun v : s ↦ ((⟪(v : E), x⟫ - f v y : ℝ) : EReal)) ⟨w, hw⟩
  rw [heq]
  refine Measurable.iSup fun z ↦ continuous_coe_real_ereal.measurable.comp ?_
  exact ((continuous_const.inner continuous_id).measurable.comp measurable_fst).sub
    (hf_meas.comp (measurable_const.prodMk measurable_snd))

/-- Uniform `x`-independent bound on
`|(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal - (1 / 2) * ‖x‖^2|`. -/
theorem abs_conjugate_fpfPotential_sub_half_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (x : E) (y dt : ℝ) :
    |(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y).toReal - (1 / 2 : ℝ) * ‖x‖ ^ 2| ≤
      (ContDiff.contDiffBoundedNorm 5 ϕ + ContDiff.contDiffBoundedNorm 5 ψ) * (|y| + |dt|) := by
  set K := (ContDiff.contDiffBoundedNorm 5 ϕ + ContDiff.contDiffBoundedNorm 5 ψ) * (|y| + |dt|)
  have hpert_bd : ∀ z : E, |fpfPerturb ϕ ψ y dt z| ≤ K := by
    intro z
    have hϕz : |ϕ z| ≤ ContDiff.contDiffBoundedNorm 5 ϕ := by
      simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hϕ z
    have hψz : |ψ z| ≤ ContDiff.contDiffBoundedNorm 5 ψ := by
      simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hψ z
    have hϕn := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have hψn := ContDiff.contDiffBoundedNorm_nonneg 5 ψ
    calc |fpfPerturb ϕ ψ y dt z|
        ≤ |ϕ z| * |y| + |ψ z| * |dt| := by
          rw [fpfPerturb_apply, ← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ ContDiff.contDiffBoundedNorm 5 ϕ * |y| + ContDiff.contDiffBoundedNorm 5 ψ * |dt| := by
          gcongr
      _ ≤ K := by dsimp [K]; nlinarith [abs_nonneg y, abs_nonneg dt]
  have hupper : realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y ≤
      (((1 / 2 : ℝ) * ‖x‖ ^ 2 + K : ℝ) : EReal) := by
    rw [realPartialFenchelConjugate_def]
    refine TauCeti.fenchelConjugate_le (innerₗ E) fun z ↦ ?_
    simp only [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hsq : ‖z - x‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, x⟫ + ‖x‖ ^ 2 := norm_sub_sq_real z x
    have h0 : 0 ≤ ‖z - x‖ ^ 2 := sq_nonneg _
    have hp := (abs_le.mp (hpert_bd z)).1
    rw [fpfPerturb_apply] at hp
    rw [fpfPotential_def]
    linarith
  have hlower : ((((1 / 2 : ℝ) * ‖x‖ ^ 2 - K : ℝ) : EReal)) ≤
      realPartialFenchelConjugate (fpfPotential ϕ ψ dt) x y := by
    rw [realPartialFenchelConjugate_def]
    have hx := TauCeti.sub_le_fenchelConjugate (innerₗ E)
      (fun z ↦ (fpfPotential ϕ ψ dt z y : EReal)) x x
    simp only [innerₗ_apply_apply, ← EReal.coe_sub] at hx
    refine le_trans ?_ hx
    rw [EReal.coe_le_coe_iff, fpfPotential_def]
    have hp := (abs_le.mp (hpert_bd x)).2
    rw [fpfPerturb_apply] at hp
    have hxx : ⟪x, x⟫ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
    linarith
  obtain ⟨hne_top, hne_bot, _⟩ :=
    realPartialFenchelConjugate_fpfPotential_bounds hϕ hψ x y dt
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 := EReal.toReal_le_toReal hlower (EReal.coe_ne_bot _) hne_top
    rw [EReal.toReal_coe] at h1; linarith
  · have h2 := EReal.toReal_le_toReal hupper hne_bot (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at h2; linarith

private lemma pow_le_one_add_pow_six {u : ℝ} (hu : 0 ≤ u) {k : ℕ} (hk : k ≤ 6) :
    u ^ k ≤ 1 + u ^ 6 := by
  rcases le_total u 1 with h1 | h1
  · exact (pow_le_one₀ hu h1).trans (le_add_of_nonneg_right (pow_nonneg hu 6))
  · exact (pow_le_pow_right₀ h1 hk).trans (le_add_of_nonneg_left zero_le_one)

private lemma abs_add_pow_six_le (a b : ℝ) : |a + b| ^ 6 ≤ 64 * (|a| ^ 6 + |b| ^ 6) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| :=
    (abs_add_le a b).trans (by linarith [le_max_left |a| |b|, le_max_right |a| |b|])
  have h2 : |a + b| ^ 6 ≤ (2 * max |a| |b|) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) h1 6
  have h3 : (max |a| |b|) ^ 6 ≤ |a| ^ 6 + |b| ^ 6 := by
    rcases le_total |a| |b| with hab | hab
    · rw [max_eq_right hab]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) 6)
    · rw [max_eq_left hab]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) 6)
  calc |a + b| ^ 6 ≤ (2 * max |a| |b|) ^ 6 := h2
    _ = 64 * (max |a| |b|) ^ 6 := by ring
    _ ≤ 64 * (|a| ^ 6 + |b| ^ 6) := by gcongr

/-- Lower-order `L^k` integrability (`k ≤ 6`) from `MemLp f 6 μ` on a finite measure space. -/
theorem integrable_pow_of_memLp_six {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 6 μ) {k : ℕ} (hk : k ≤ 6) :
    Integrable (fun x ↦ |f x| ^ k) μ ∧ Integrable (fun x ↦ f x ^ k) μ := by
  have hint6 : Integrable (fun x ↦ |f x| ^ 6) μ := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (by positivity)
  have habs : Integrable (fun x ↦ |f x| ^ k) μ := by
    refine ((integrable_const (1 : ℝ)).add hint6).mono'
      (hf.aestronglyMeasurable.norm.pow k) (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_one_add_pow_six (abs_nonneg _) hk
  have hpow : Integrable (fun x ↦ f x ^ k) μ :=
    habs.mono' (hf.aestronglyMeasurable.pow k) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_pow])
  exact ⟨habs, hpow⟩

/-- Joint `AEMeasurable` regularity of the FPF observation coupling map
`(x, w) ↦ (x, h x * dt + σw * w)`. -/
theorem obs_aemeasurable {E : Type*} [MeasurableSpace E] {P_X : Measure E}
    {h : E → ℝ} (hh : MemLp h 6 P_X) (σw : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    AEMeasurable (fun q : E × ℝ ↦ (q.1, h q.1 * dt + σw * q.2))
        (P_X.prod (gaussianReal 0 ⟨dt, hdt.le⟩)) ∧
      AEMeasurable (fun q : E × ℝ ↦ h q.1 * dt + σw * q.2)
        (P_X.prod (gaussianReal 0 ⟨dt, hdt.le⟩)) := by
  have hh_fst : AEMeasurable (fun q : E × ℝ ↦ h q.1)
      (P_X.prod (gaussianReal 0 ⟨dt, hdt.le⟩)) :=
    hh.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hy : AEMeasurable (fun q : E × ℝ ↦ h q.1 * dt + σw * q.2)
      (P_X.prod (gaussianReal 0 ⟨dt, hdt.le⟩)) :=
    (hh_fst.mul_const dt).add (measurable_snd.aemeasurable.const_mul σw)
  exact ⟨measurable_fst.aemeasurable.prodMk hy, hy⟩

/-- Probability-measure, marginal law, polynomial-moment integrability, and `O(Δt³)` sixth-moment
bounds for `fpfObsJointMeasure P_X h σw dt hdt`. -/
theorem obs_integrability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P_X : Measure E}
    [IsProbabilityMeasure P_X] (hPX2 : MemLp id 2 P_X) {h : E → ℝ} (hh : MemLp h 6 P_X)
    (σw : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    let ν := gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)
    let P_XY := fpfObsJointMeasure P_X h σw dt hdt
    let P_Y := P_XY.map Prod.snd
    IsProbabilityMeasure P_XY ∧ IsProbabilityMeasure P_Y ∧
      P_Y = (P_X.prod ν).map (fun q : E × ℝ ↦ h q.1 * dt + σw * q.2) ∧
      Integrable (fun p : E × ℝ ↦ ‖p.1‖ ^ 2) P_XY ∧
      (∀ k ≤ 6, Integrable (fun p : E × ℝ ↦ |p.2| ^ k) P_XY) ∧
      (Integrable (fun y : ℝ ↦ |y|) P_Y ∧ Integrable (fun y : ℝ ↦ y) P_Y) ∧
      ∫ p : E × ℝ, |p.2| ^ 6 ∂P_XY ≤
        64 * ((∫ x, |h x| ^ 6 ∂P_X) * dt ^ 6 + 15 * |σw| ^ 6 * dt ^ 3) := by
  intro ν P_XY P_Y
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨dt, hdt.le⟩
  obtain ⟨hΦ, hΨ⟩ := obs_aemeasurable hh σw hdt
  let Φ : E × ℝ → E × ℝ := fun q ↦ (q.1, h q.1 * dt + σw * q.2)
  let Ψ : E × ℝ → ℝ := fun q ↦ h q.1 * dt + σw * q.2
  have hΦ' : AEMeasurable Φ (P_X.prod ν) := hΦ
  have hΨ' : AEMeasurable Ψ (P_X.prod ν) := hΨ
  have hPXY_eq : P_XY = (P_X.prod ν).map Φ := fpfObsJointMeasure_def P_X h σw dt hdt
  have hPXY_prob : IsProbabilityMeasure P_XY := by rw [hPXY_eq]; infer_instance
  have hPY_eq : P_Y = (P_X.prod ν).map Ψ := by
    dsimp [P_Y]; rw [hPXY_eq]
    exact AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hΦ'
  have hPY_prob : IsProbabilityMeasure P_Y := by rw [hPY_eq]; infer_instance
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hp1_sq : Integrable (fun p : E × ℝ ↦ ‖p.1‖ ^ 2) P_XY := by
    rw [hPXY_eq]
    exact (integrable_map_measure (g := fun p : E × ℝ ↦ ‖p.1‖ ^ 2)
      (continuous_norm.pow 2 |>.comp continuous_fst).aestronglyMeasurable hΦ').mpr
      (hPX_sq.comp_fst ν)
  obtain ⟨hh6, _⟩ := integrable_pow_of_memLp_six hh le_rfl
  obtain ⟨hν_int, _, _, _, _, _, _, hν6⟩ := gaussianReal_zero_moments hdt
  have hν6' : Integrable (fun w : ℝ ↦ w ^ 6) ν := hν_int 6 le_rfl
  have hdom_prod : Integrable (fun q : E × ℝ ↦
      64 * (|h q.1| ^ 6 * dt ^ 6 + |σw| ^ 6 * q.2 ^ 6)) (P_X.prod ν) :=
    (((hh6.comp_fst ν).mul_const (dt ^ 6)).add
      ((hν6'.comp_snd P_X).const_mul (|σw| ^ 6))).const_mul 64
  have hq6 : ∀ z : ℝ, |z| ^ 6 = z ^ 6 := fun z ↦ by
    rw [← abs_pow, show z ^ 6 = (z ^ 3) ^ 2 by ring, abs_sq]
  have hprod6 : Integrable (fun q : E × ℝ ↦ |h q.1 * dt + σw * q.2| ^ 6) (P_X.prod ν) := by
    refine hdom_prod.mono' (hΨ'.aestronglyMeasurable.norm.pow 6) (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 6)]
    refine (abs_add_pow_six_le (h q.1 * dt) (σw * q.2)).trans (le_of_eq ?_)
    simp only [abs_mul, mul_pow, abs_of_nonneg hdt.le, hq6]
  have hp2_6 : Integrable (fun p : E × ℝ ↦ |p.2| ^ 6) P_XY := by
    rw [hPXY_eq]
    exact (integrable_map_measure (g := fun p : E × ℝ ↦ |p.2| ^ 6)
      ((continuous_abs.pow 6).comp continuous_snd).aestronglyMeasurable hΦ').mpr hprod6
  have hp2_k : ∀ k ≤ 6, Integrable (fun p : E × ℝ ↦ |p.2| ^ k) P_XY := by
    intro k hk
    refine ((integrable_const (1 : ℝ)).add hp2_6).mono'
      ((continuous_abs.pow k).comp continuous_snd).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_one_add_pow_six (abs_nonneg _) hk
  have hpy_abs : Integrable (fun y : ℝ ↦ |y|) P_Y := by
    rw [hPY_eq]
    refine (integrable_map_measure (g := fun y : ℝ ↦ |y|)
      continuous_abs.aestronglyMeasurable hΨ').mpr ?_
    have H := hp2_k 1 (by norm_num)
    rw [hPXY_eq] at H
    have H' := (integrable_map_measure (g := fun p : E × ℝ ↦ |p.2| ^ 1)
      ((continuous_abs.pow 1).comp continuous_snd).aestronglyMeasurable hΦ').mp H
    simpa only [Function.comp_def, Ψ, Φ, pow_one] using H'
  have hpy_id : Integrable (fun y : ℝ ↦ y) P_Y :=
    hpy_abs.mono' continuous_id.aestronglyMeasurable (.of_forall fun y ↦ by rw [Real.norm_eq_abs])
  have hint6_le : ∫ p : E × ℝ, |p.2| ^ 6 ∂P_XY ≤
      64 * ((∫ x, |h x| ^ 6 ∂P_X) * dt ^ 6 + 15 * |σw| ^ 6 * dt ^ 3) := by
    rw [hPXY_eq, integral_map (f := fun p : E × ℝ ↦ |p.2| ^ 6) hΦ'
      ((continuous_abs.pow 6).comp continuous_snd).aestronglyMeasurable]
    have hle := integral_mono hprod6 hdom_prod fun q ↦ by
      refine (abs_add_pow_six_le (h q.1 * dt) (σw * q.2)).trans (le_of_eq ?_)
      simp only [abs_mul, mul_pow, abs_of_nonneg hdt.le, hq6]
    have hdom_eval : ∫ q : E × ℝ, 64 * (|h q.1| ^ 6 * dt ^ 6 + |σw| ^ 6 * q.2 ^ 6) ∂(P_X.prod ν) =
        64 * ((∫ x, |h x| ^ 6 ∂P_X) * dt ^ 6 + 15 * |σw| ^ 6 * dt ^ 3) := by
      rw [integral_const_mul, MeasureTheory.integral_add ((hh6.comp_fst ν).mul_const _)
        ((hν6'.comp_snd P_X).const_mul _), integral_prod _ ((hh6.comp_fst ν).mul_const _),
        integral_prod _ ((hν6'.comp_snd P_X).const_mul _)]
      simp_rw [integral_const, probReal_univ, one_smul, integral_mul_const, integral_const_mul]
      dsimp only [ν]
      rw [hν6]
      ring
    exact hle.trans_eq hdom_eval
  exact ⟨hPXY_prob, hPY_prob, hPY_eq, hp1_sq, hp2_k, ⟨hpy_abs, hpy_id⟩, hint6_le⟩

/-- Admissibility `IsDualIntegrable` of `fpfPotential ϕ ψ dt` under the discretized FPF joint law
`fpfObsJointMeasure P_X h σw dt hdt` and its `Y`-marginal. -/
theorem isDualIntegrable_fpfPotential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} [IsProbabilityMeasure P_X] (hPX2 : MemLp id 2 P_X)
    {h ϕ ψ : E → ℝ} (hh : MemLp h 6 P_X)
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (σw : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    let P_XY := fpfObsJointMeasure P_X h σw dt hdt
    IsDualIntegrable P_X (P_XY.map Prod.snd) P_XY (fpfPotential ϕ ψ dt) := by
  intro P_XY
  let P_Y := P_XY.map Prod.snd
  obtain ⟨_, hPY_prob, _, hp1_sq, hp2_k, ⟨hpy_abs, _⟩, _⟩ :=
    obs_integrability hPX2 hh σw hdt
  have : IsProbabilityMeasure P_Y := hPY_prob
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hf_meas : Measurable (Function.uncurry (fpfPotential ϕ ψ dt)) := by
    have hfun : Function.uncurry (fpfPotential ϕ ψ dt) = fun p : E × ℝ ↦
        (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + ϕ p.1 * p.2 + ψ p.1 * dt := by
      ext ⟨x, y⟩; simp only [Function.uncurry_apply_pair, fpfPotential_def]
    rw [hfun]
    have hϕ_m : Measurable (fun p : E × ℝ ↦ ϕ p.1) :=
      hϕ.contDiff.continuous.measurable.comp measurable_fst
    have hψ_m : Measurable (fun p : E × ℝ ↦ ψ p.1) :=
      hψ.contDiff.continuous.measurable.comp measurable_fst
    exact (((measurable_fst.norm.pow_const 2).const_mul _).add (hϕ_m.mul measurable_snd)).add
      (hψ_m.mul_const dt)
  have hf_prod_int : Integrable (fun p : E × ℝ ↦ fpfPotential ϕ ψ dt p.1 p.2) (P_X.prod P_Y) := by
    have h1 : Integrable (fun p : E × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) (P_X.prod P_Y) :=
      (hPX_sq.const_mul (1 / 2 : ℝ)).comp_fst P_Y
    have h2 : Integrable (fun p : E × ℝ ↦ ϕ p.1 * p.2) (P_X.prod P_Y) := by
      refine ((hpy_abs.const_mul (ContDiff.contDiffBoundedNorm 5 ϕ)).comp_snd P_X).mono'
        ((hϕ.contDiff.continuous.comp continuous_fst).mul continuous_snd).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      have hϕp : |ϕ p.1| ≤ ContDiff.contDiffBoundedNorm 5 ϕ := by
        simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hϕ p.1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hϕp (abs_nonneg _)
    have h3 : Integrable (fun p : E × ℝ ↦ ψ p.1 * dt) (P_X.prod P_Y) := by
      refine (integrable_const (ContDiff.contDiffBoundedNorm 5 ψ * |dt|)).mono'
        ((hψ.contDiff.continuous.comp continuous_fst).mul continuous_const).aestronglyMeasurable
        (.of_forall fun p ↦ ?_)
      have hψp : |ψ p.1| ≤ ContDiff.contDiffBoundedNorm 5 ψ := by
        simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hψ p.1
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right hψp (abs_nonneg _)
    exact ((h1.add h2).add h3).congr (.of_forall fun p ↦ by
      simp only [Pi.add_apply, fpfPotential_def])
  have hfin : ∀ᵐ p ∂P_XY, realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2 ≠ ⊤ ∧
      realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2 ≠ ⊥ :=
    .of_forall fun p ↦ ⟨(realPartialFenchelConjugate_fpfPotential_bounds hϕ hψ p.1 p.2 dt).1,
      (realPartialFenchelConjugate_fpfPotential_bounds hϕ hψ p.1 p.2 dt).2.1⟩
  have hconj_meas : Measurable
      (fun p : E × ℝ ↦ (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal) :=
    (measurable_realPartialFenchelConjugate_of_continuous hf_meas fun y ↦
      (((continuous_norm.pow 2).const_mul _).add (hϕ.contDiff.continuous.mul continuous_const)).add
        (hψ.contDiff.continuous.mul continuous_const)).ereal_toReal
  have hconj_int : Integrable
      (fun p : E × ℝ ↦ (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal)
      P_XY := by
    let C := ContDiff.contDiffBoundedNorm 5 ϕ + ContDiff.contDiffBoundedNorm 5 ψ
    have hp2_1 := by simpa only [pow_one] using hp2_k 1 (by norm_num)
    have hdom : Integrable (fun p : E × ℝ ↦
        (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + C * (|p.2| + |dt|)) P_XY :=
      (hp1_sq.const_mul _).add ((hp2_1.add (integrable_const _)).const_mul C)
    refine hdom.mono' hconj_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    have hbd := abs_conjugate_fpfPotential_sub_half_sq_le hϕ hψ p.1 p.2 dt
    have h1 := (abs_sub_abs_le_abs_sub
      (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal
      ((1 / 2 : ℝ) * ‖p.1‖ ^ 2)).trans hbd
    rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)] at h1
    linarith
  exact ⟨hf_prod_int, hfin, hconj_int⟩

end MeasurabilityAndIntegrability

/-! ### 2. Potential Integral, Joint Continuity, and Taylor Cutoff Remainder -/

section TaylorCutoff

/-- Continuity of `η`, `∇η`, and all Fréchet derivatives up to order `4` when `η` is `C⁵`. -/
theorem contDiff5_fderiv_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {η : E → ℝ} (hη : ContDiff ℝ 5 η) :
    Continuous η ∧ Continuous (gradient η) ∧
      Continuous (fderiv ℝ (fderiv ℝ η)) ∧ Continuous (fderiv ℝ (gradient η)) ∧
      Continuous (fderiv ℝ (fderiv ℝ (gradient η))) ∧
      Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) ∧
      Continuous (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ η)))) := by
  have hg : ContDiff ℝ 4 (gradient η) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp
      (hη.fderiv_right (m := 4) (by norm_num))
  have hc1 : ContDiff ℝ 4 (fderiv ℝ η) := hη.fderiv_right (m := 4) (by norm_num)
  have hc2 : ContDiff ℝ 3 (fderiv ℝ (fderiv ℝ η)) := hc1.fderiv_right (m := 3) (by norm_num)
  have hc3 : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ η))) :=
    hc2.fderiv_right (m := 2) (by norm_num)
  have hcg1 : ContDiff ℝ 3 (fderiv ℝ (gradient η)) := hg.fderiv_right (m := 3) (by norm_num)
  exact ⟨hη.continuous, hg.continuous, hc1.continuous_fderiv (by norm_num),
    hg.continuous_fderiv (by norm_num), hcg1.continuous_fderiv (by norm_num),
    hc2.continuous_fderiv (by norm_num), hc3.continuous_fderiv (by norm_num)⟩

/-- Joint continuity of `(x, y) ↦ fpfConjugateWeight4 ϕ ψ x y dt` on `E × ℝ`. -/
theorem continuous_fpfConjugateWeight4 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff ℝ 5 ϕ) (hψ : ContDiff ℝ 5 ψ) (dt : ℝ) :
    Continuous (fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt) := by
  obtain ⟨cϕ0, cϕg, cϕ2, cϕg1, _, cϕ3, _⟩ := contDiff5_fderiv_continuous hϕ
  obtain ⟨cψ0, cψg, _, cψg1, _, _, _⟩ := contDiff5_fderiv_continuous hψ
  have cgϕ : Continuous (fun p : E × ℝ ↦ gradient ϕ p.1) := cϕg.comp continuous_fst
  have cgψ : Continuous (fun p : E × ℝ ↦ gradient ψ p.1) := cψg.comp continuous_fst
  have cB2ϕ : Continuous (fun p : E × ℝ ↦ fderiv ℝ (fderiv ℝ ϕ) p.1 (gradient ϕ p.1)
      (gradient ϕ p.1)) :=
    (((cϕ2.comp continuous_fst).clm_apply cgϕ).clm_apply cgϕ)
  have cH1ϕ : Continuous (fun p : E × ℝ ↦ fderiv ℝ (gradient ϕ) p.1 (gradient ϕ p.1)) :=
    (cϕg1.comp continuous_fst).clm_apply cgϕ
  have cH1ψ : Continuous (fun p : E × ℝ ↦ fderiv ℝ (gradient ψ) p.1 (gradient ϕ p.1)) :=
    (cψg1.comp continuous_fst).clm_apply cgϕ
  have cB3ϕ : Continuous (fun p : E × ℝ ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) p.1
      (gradient ϕ p.1) (gradient ϕ p.1) (gradient ϕ p.1)) :=
    ((((cϕ3.comp continuous_fst).clm_apply cgϕ).clm_apply cgϕ).clm_apply cgϕ)
  simp_rw [fpfConjugateWeight4_def]
  fun_prop

/-- Integrability of `fpfConjugateWeight4` under any joint measure with finite second `x`-moment
and fifth `y`-moment when `0 ≤ dt ≤ 1`. -/
theorem integrable_fpfConjugateWeight4 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure (E × ℝ)} [IsProbabilityMeasure μ] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    {dt : ℝ} (hdt0 : 0 ≤ dt) (hdt1 : dt ≤ 1)
    (hp1_sq : Integrable (fun p : E × ℝ ↦ ‖p.1‖ ^ 2) μ)
    (hp2_5 : Integrable (fun p : E × ℝ ↦ |p.2| ^ 5) μ) :
    Integrable (fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt) μ := by
  let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
  obtain ⟨_, hrem2, _⟩ := poly4_add_odd5_remainder_bounds hϕ hψ
  have hw4_cont := continuous_fpfConjugateWeight4 hϕ.contDiff hψ.contDiff dt
  have hdom : Integrable (fun p : E × ℝ ↦
      (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + 10 * M ^ 4 * (1 + |p.2| ^ 5)) μ :=
    (hp1_sq.const_mul _).add (((integrable_const (1 : ℝ)).add hp2_5).const_mul _)
  refine hdom.mono' hw4_cont.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]
  have hbd := hrem2 p.1 p.2 dt hdt0 hdt1
  have h1 := (abs_sub_abs_le_abs_sub (fpfConjugateWeight4 ϕ ψ p.1 p.2 dt)
    ((1 / 2 : ℝ) * ‖p.1‖ ^ 2)).trans hbd
  rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖p.1‖ ^ 2)] at h1
  linarith

private lemma continuous_fpfConjugatePoly4_add_odd5 {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ϕ ψ : E → ℝ}
    (hϕ : ContDiff ℝ 5 ϕ) (hψ : ContDiff ℝ 5 ψ) (dt : ℝ) :
    Continuous (fun p : E × ℝ ↦
      fpfConjugatePoly4 ϕ ψ p.1 p.2 dt + fpfConjugateOdd5 ϕ ψ p.1 p.2 dt) := by
  obtain ⟨cϕ0, cϕg, cϕ2, cϕg1, cϕg2, cϕ3, cϕ4⟩ := contDiff5_fderiv_continuous hϕ
  obtain ⟨cψ0, cψg, cψ2, cψg1, cψg2, cψ3, cψ4⟩ := contDiff5_fderiv_continuous hψ
  have hd0ϕ : Differentiable ℝ ϕ := hϕ.differentiable (by norm_num)
  have hd0ψ : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hc1ϕ : ContDiff ℝ 4 (fderiv ℝ ϕ) := hϕ.fderiv_right (m := 4) (by norm_num)
  have hc1ψ : ContDiff ℝ 4 (fderiv ℝ ψ) := hψ.fderiv_right (m := 4) (by norm_num)
  have hcgϕ : ContDiff ℝ 4 (gradient ϕ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hc1ϕ
  have hcgψ : ContDiff ℝ 4 (gradient ψ) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hc1ψ
  have hcg1ϕ : ContDiff ℝ 3 (fderiv ℝ (gradient ϕ)) := hcgϕ.fderiv_right (m := 3) (by norm_num)
  have hcg1ψ : ContDiff ℝ 3 (fderiv ℝ (gradient ψ)) := hcgψ.fderiv_right (m := 3) (by norm_num)
  have hgrad : ∀ y, gradient (fpfPerturb ϕ ψ y dt) =
      fun z ↦ y • gradient ϕ z + dt • gradient ψ z := fun y ↦ by
    ext z; refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, fpfPerturb_eq_smul_add_smul, map_add, map_smul, map_smul]
    exact ((hd0ϕ z).hasGradientAt.hasFDerivAt.const_smul y).add
      ((hd0ψ z).hasGradientAt.hasFDerivAt.const_smul dt)
  have hfd2 : ∀ y, fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)) =
      fun z ↦ y • fderiv ℝ (fderiv ℝ ϕ) z + dt • fderiv ℝ (fderiv ℝ ψ) z := fun y ↦ by
    rw [fpfPerturb_eq_smul_add_smul, fderiv_smul_add_smul_vec hd0ϕ hd0ψ]
    exact fderiv_smul_add_smul_vec (hc1ϕ.differentiable (by norm_num))
      (hc1ψ.differentiable (by norm_num)) y dt
  have hgd1 : ∀ y, fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt)) =
      fun z ↦ y • fderiv ℝ (gradient ϕ) z + dt • fderiv ℝ (gradient ψ) z := fun y ↦ by
    rw [hgrad]; exact fderiv_smul_add_smul_vec (hcgϕ.differentiable (by norm_num))
      (hcgψ.differentiable (by norm_num)) y dt
  have hgd2 : ∀ y, fderiv ℝ (fderiv ℝ (gradient (fpfPerturb ϕ ψ y dt))) = fun z ↦
      y • fderiv ℝ (fderiv ℝ (gradient ϕ)) z + dt • fderiv ℝ (fderiv ℝ (gradient ψ)) z :=
    fun y ↦ by
      rw [hgd1]; exact fderiv_smul_add_smul_vec (hcg1ϕ.differentiable (by norm_num))
        (hcg1ψ.differentiable (by norm_num)) y dt
  have hfd3 : ∀ (y : ℝ) (z a b c : E),
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt))) z a b c =
        y * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) z a b c +
          dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) z a b c := fun y z a b c ↦ by
    rw [fpfPerturb_eq_smul_add_smul]; exact fderiv_smul_add_smul_scalar3_apply hϕ hψ y dt z a b c
  have hfd4 : ∀ (y : ℝ) (z a b c d : E),
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fpfPerturb ϕ ψ y dt)))) z a b c d =
        y * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) z a b c d +
          dt * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) z a b c d := fun y z a b c d ↦ by
    rw [fpfPerturb_eq_smul_add_smul]; exact fderiv_smul_add_smul_scalar4_apply hϕ hψ y dt z a b c d
  let gFn : E × ℝ → E := fun p ↦ p.2 • gradient ϕ p.1 + dt • gradient ψ p.1
  let B2Fn : E × ℝ → (E →L[ℝ] E →L[ℝ] ℝ) := fun p ↦
    p.2 • fderiv ℝ (fderiv ℝ ϕ) p.1 + dt • fderiv ℝ (fderiv ℝ ψ) p.1
  let H1Fn : E × ℝ → (E →L[ℝ] E) := fun p ↦
    p.2 • fderiv ℝ (gradient ϕ) p.1 + dt • fderiv ℝ (gradient ψ) p.1
  let H2Fn : E × ℝ → (E →L[ℝ] E →L[ℝ] E) := fun p ↦
    p.2 • fderiv ℝ (fderiv ℝ (gradient ϕ)) p.1 + dt • fderiv ℝ (fderiv ℝ (gradient ψ)) p.1
  let H1gFn : E × ℝ → E := fun p ↦ H1Fn p (gFn p)
  let e30Fn : E × ℝ → E := fun p ↦ -H1Fn p (H1gFn p) - (1 / 2 : ℝ) • (H2Fn p (gFn p) (gFn p))
  have cg : Continuous gFn :=
    (continuous_snd.smul (cϕg.comp continuous_fst)).add
      ((continuous_const (y := dt)).smul (cψg.comp continuous_fst))
  have cB2 : Continuous B2Fn :=
    (continuous_snd.smul (cϕ2.comp continuous_fst)).add
      ((continuous_const (y := dt)).smul (cψ2.comp continuous_fst))
  have cH1 : Continuous H1Fn :=
    (continuous_snd.smul (cϕg1.comp continuous_fst)).add
      ((continuous_const (y := dt)).smul (cψg1.comp continuous_fst))
  have cH2 : Continuous H2Fn :=
    (continuous_snd.smul (cϕg2.comp continuous_fst)).add
      ((continuous_const (y := dt)).smul (cψg2.comp continuous_fst))
  have cH1g : Continuous H1gFn := cH1.clm_apply cg
  have ce30 : Continuous e30Fn :=
    (cH1.clm_apply cH1g).neg.sub
      ((continuous_const (y := (1 / 2 : ℝ))).smul ((cH2.clm_apply cg).clm_apply cg))
  have cB3 : ∀ {u v w : E × ℝ → E}, Continuous u → Continuous v → Continuous w →
      Continuous (fun p : E × ℝ ↦ p.2 * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) p.1 (u p) (v p) (w p) +
        dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) p.1 (u p) (v p) (w p)) :=
    fun hu hv hw ↦ (continuous_snd.mul ((((cϕ3.comp continuous_fst).clm_apply hu).clm_apply
      hv).clm_apply hw)).add ((continuous_const (y := dt)).mul
        ((((cψ3.comp continuous_fst).clm_apply hu).clm_apply hv).clm_apply hw))
  have cB4 : Continuous (fun p : E × ℝ ↦
      p.2 * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) p.1
        (gFn p) (gFn p) (gFn p) (gFn p) +
      dt * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) p.1
        (gFn p) (gFn p) (gFn p) (gFn p)) :=
    (continuous_snd.mul (((((cϕ4.comp continuous_fst).clm_apply cg).clm_apply cg).clm_apply
      cg).clm_apply cg)).add ((continuous_const (y := dt)).mul
        (((((cψ4.comp continuous_fst).clm_apply cg).clm_apply cg).clm_apply cg).clm_apply cg))
  have hsimp : (fun p : E × ℝ ↦
      fpfConjugatePoly4 ϕ ψ p.1 p.2 dt + fpfConjugateOdd5 ϕ ψ p.1 p.2 dt) =
      fun p : E × ℝ ↦
        ((1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (ϕ p.1 * p.2 + ψ p.1 * dt) +
          (1 / 2 : ℝ) * ‖gFn p‖ ^ 2 - (1 / 2 : ℝ) * (B2Fn p (gFn p) (gFn p)) +
          (1 / 2 : ℝ) * ‖H1gFn p‖ ^ 2 +
          (1 / 6 : ℝ) * (p.2 * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) p.1 (gFn p) (gFn p) (gFn p) +
            dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) p.1 (gFn p) (gFn p) (gFn p))) +
        (-⟪H1gFn p, e30Fn p⟫ + B2Fn p (gFn p) (e30Fn p) -
          (1 / 2 : ℝ) * B2Fn p (H1gFn p) (H1gFn p) -
          (1 / 2 : ℝ) * (p.2 * fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ)) p.1 (gFn p) (gFn p) (H1gFn p) +
            dt * fderiv ℝ (fderiv ℝ (fderiv ℝ ψ)) p.1 (gFn p) (gFn p) (H1gFn p)) -
          (1 / 24 : ℝ) * (p.2 * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ϕ))) p.1
              (gFn p) (gFn p) (gFn p) (gFn p) +
            dt * fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ ψ))) p.1
              (gFn p) (gFn p) (gFn p) (gFn p))) := by
    ext p
    rw [fpfConjugatePoly4_def, fpfConjugateOdd5_def, fpfShiftCorrection3_def]
    simp_rw [hfd4, hfd3, hgd2, hgd1, hfd2, hgrad, fpfPerturb_apply]
    dsimp only [gFn, B2Fn, H1Fn, H2Fn, H1gFn, e30Fn]
  rw [hsimp]
  have h1 : Continuous (fun p : E × ℝ ↦ B2Fn p (gFn p) (gFn p)) :=
    (cB2.clm_apply cg).clm_apply cg
  have h2 := cB3 cg cg cg
  have h3 : Continuous (fun p : E × ℝ ↦ B2Fn p (gFn p) (e30Fn p)) :=
    (cB2.clm_apply cg).clm_apply ce30
  have h4 : Continuous (fun p : E × ℝ ↦ B2Fn p (H1gFn p) (H1gFn p)) :=
    (cB2.clm_apply cH1g).clm_apply cH1g
  have h5 := cB3 cg cg cH1g
  fun_prop

/-- Exact evaluation of `𝔼_{P_X ⊗ P_Y}[fpfPotential ϕ ψ dt(X, Y)]`. -/
theorem integral_fpfPotential_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} [IsProbabilityMeasure P_X] (hPX2 : MemLp id 2 P_X)
    {h ϕ ψ : E → ℝ} (hh : MemLp h 6 P_X)
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (σw : ℝ) {dt : ℝ} (hdt : 0 < dt) :
    let P_Y := (fpfObsJointMeasure P_X h σw dt hdt).map Prod.snd
    ∫ p : E × ℝ, fpfPotential ϕ ψ dt p.1 p.2 ∂(P_X.prod P_Y) =
      (1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂P_X +
        dt * ((∫ x, ϕ x ∂P_X) * (∫ x, h x ∂P_X) + ∫ x, ψ x ∂P_X) := by
  intro P_Y
  let ν := gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨dt, hdt.le⟩
  obtain ⟨_, hΨ⟩ := obs_aemeasurable hh σw hdt
  let Ψ : E × ℝ → ℝ := fun q ↦ h q.1 * dt + σw * q.2
  have hΨ' : AEMeasurable Ψ (P_X.prod ν) := hΨ
  obtain ⟨_, hPY_prob, hPY_eq, _, _, ⟨hpy_abs, _⟩, _⟩ :=
    obs_integrability hPX2 hh σw hdt
  have : IsProbabilityMeasure P_Y := hPY_prob
  have hPX_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) P_X := by
    simpa using hPX2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  obtain ⟨_, hh1⟩ := integrable_pow_of_memLp_six hh (by norm_num : 1 ≤ 6)
  have hh1' : Integrable h P_X := by simpa only [pow_one] using hh1
  obtain ⟨hν_int, _, hν1, _, _, _, _, _⟩ := gaussianReal_zero_moments hdt
  have hν1' : Integrable (fun w : ℝ ↦ w) ν := by simpa only [pow_one] using hν_int 1 (by norm_num)
  have hPY_mean : ∫ y : ℝ, y ∂P_Y = (∫ x, h x ∂P_X) * dt := by
    dsimp only [P_Y]
    rw [hPY_eq, integral_map (f := fun y : ℝ ↦ y) hΨ' continuous_id.aestronglyMeasurable]
    rw [MeasureTheory.integral_add ((hh1'.comp_fst ν).mul_const dt)
      ((hν1'.comp_snd P_X).const_mul σw),
      integral_prod _ ((hh1'.comp_fst ν).mul_const dt),
      integral_prod _ ((hν1'.comp_snd P_X).const_mul σw)]
    simp only [integral_const, probReal_univ, one_smul, integral_mul_const]
    rw [MeasureTheory.integral_const_mul σw (fun y : ℝ ↦ y)]
    dsimp only [ν]
    rw [hν1, mul_zero, add_zero]
  have h1 : Integrable (fun p : E × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2) (P_X.prod P_Y) :=
    (hPX_sq.const_mul _).comp_fst P_Y
  have h2 : Integrable (fun p : E × ℝ ↦ ϕ p.1 * p.2) (P_X.prod P_Y) := by
    refine ((hpy_abs.const_mul (ContDiff.contDiffBoundedNorm 5 ϕ)).comp_snd P_X).mono'
      ((hϕ.contDiff.continuous.comp continuous_fst).mul continuous_snd).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hϕp : |ϕ p.1| ≤ ContDiff.contDiffBoundedNorm 5 ϕ := by
      simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hϕ p.1
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hϕp (abs_nonneg _)
  have h3 : Integrable (fun p : E × ℝ ↦ ψ p.1 * dt) (P_X.prod P_Y) := by
    refine (integrable_const (ContDiff.contDiffBoundedNorm 5 ψ * |dt|)).mono'
      ((hψ.contDiff.continuous.comp continuous_fst).mul continuous_const).aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    have hψp : |ψ p.1| ≤ ContDiff.contDiffBoundedNorm 5 ψ := by
      simpa [Real.norm_eq_abs] using ContDiff.norm_apply_le_contDiffBoundedNorm hψ p.1
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hψp (abs_nonneg _)
  have h12 : Integrable (fun p : E × ℝ ↦ (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + ϕ p.1 * p.2) (P_X.prod P_Y) :=
    (h1.add h2).congr (.of_forall fun p ↦ by simp only [Pi.add_apply])
  simp_rw [fpfPotential_def]
  rw [MeasureTheory.integral_add h12 h3, MeasureTheory.integral_add h1 h2,
    integral_prod _ h1, integral_prod _ h2, integral_prod _ h3]
  simp_rw [integral_const, probReal_univ, one_smul, integral_const_mul,
    MeasureTheory.integral_const_mul _ (fun y : ℝ ↦ y), integral_mul_const, hPY_mean]
  ring

/-- `O(Δt³)` remainder bound between `𝔼_{P_XY}[(f^*).toReal]` and `𝔼_{P_XY}[fpfConjugateWeight4]`,
via small-`|y|` sixth-order Taylor cutoff, large-`|y|` Markov sixth-moment tail, and Gaussian
averaging of odd weight-5 monomials. -/
theorem abs_integral_conjugate_sub_weight4_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} [IsProbabilityMeasure P_X] (hPX2 : MemLp id 2 P_X)
    {h ϕ ψ : E → ℝ} (hh : MemLp h 6 P_X)
    (hϕ : ContDiff.IsContDiffBoundedVal 5 ϕ) (hψ : ContDiff.IsContDiffBoundedVal 5 ψ)
    (σw : ℝ) :
    ∃ C > 0, ∃ dt₀ > 0, dt₀ ≤ 1 ∧ ∀ {dt : ℝ} (hdt : 0 < dt), dt ≤ dt₀ →
      let P_XY := fpfObsJointMeasure P_X h σw dt hdt
      |∫ p : E × ℝ, (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal ∂P_XY -
        ∫ p : E × ℝ, fpfConjugateWeight4 ϕ ψ p.1 p.2 dt ∂P_XY| ≤ C * dt ^ 3 := by
  let M := max (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ) + 1
  have hM1 : 1 ≤ M := by
    have h0 := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    linarith
  have hϕ0 := ContDiff.contDiffBoundedNorm_nonneg 5 ϕ
  have hψ0 := ContDiff.contDiffBoundedNorm_nonneg 5 ψ
  have hϕM : ContDiff.contDiffBoundedNorm 5 ϕ ≤ M := by
    have hm := le_max_left (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  have hψM : ContDiff.contDiffBoundedNorm 5 ψ ≤ M := by
    have hm := le_max_right (ContDiff.contDiffBoundedNorm 5 ϕ) (ContDiff.contDiffBoundedNorm 5 ψ)
    dsimp [M]; linarith
  let r₀ : ℝ := min (1 / (8 * M)) (1 / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by norm_num)
  have hr₀_half : r₀ ≤ 1 / 2 := min_le_right _ _
  have hr₀_1 : r₀ ≤ 1 := hr₀_half.trans (by norm_num)
  have hr₀_8M : r₀ ≤ 1 / (8 * M) := min_le_left _ _
  obtain ⟨Ctay, hCtay_pos, htay⟩ := abs_conjugate_sub_poly4_sub_odd5_le hϕ hψ
  obtain ⟨hrem1, hrem2, hrem3⟩ := poly4_add_odd5_remainder_bounds hϕ hψ
  let Ktail : ℝ := 4 * M + 20 * M ^ 4 + 7200 * M ^ 5
  let C6 : ℝ := 64 * ((∫ x, |h x| ^ 6 ∂P_X) + 15 * |σw| ^ 6)
  let CR2 : ℝ := 3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * (1 + ∫ x, |h x| ^ 6 ∂P_X)
  let Ctot : ℝ := CR2 + 64 * Ctay * (C6 + 1) + Ktail * r₀⁻¹ ^ 6 * C6 + 1
  have hint_h6_nn : 0 ≤ ∫ x, |h x| ^ 6 ∂P_X := integral_nonneg fun x ↦ pow_nonneg (abs_nonneg _) 6
  have hC6_nn : 0 ≤ C6 := by positivity
  refine ⟨Ctot, by positivity, r₀, hr₀_pos, hr₀_1, fun {dt} hdt hdt_le ↦ ?_⟩
  intro P_XY
  have hdt_half : dt ≤ 1 / 2 := hdt_le.trans hr₀_half
  have hdt1 : dt ≤ 1 := hdt_le.trans hr₀_1
  let ν := gaussianReal 0 (⟨dt, hdt.le⟩ : ℝ≥0)
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨dt, hdt.le⟩
  obtain ⟨hΦ, _⟩ := obs_aemeasurable hh σw hdt
  let Φ : E × ℝ → E × ℝ := fun q ↦ (q.1, h q.1 * dt + σw * q.2)
  have hΦ' : AEMeasurable Φ (P_X.prod ν) := hΦ
  obtain ⟨hPXY_prob, _, _, hp1_sq, hp2_k, _, hint6_le⟩ := obs_integrability hPX2 hh σw hdt
  have : IsProbabilityMeasure P_XY := hPXY_prob
  have hPXY_eq : P_XY = (P_X.prod ν).map Φ := fpfObsJointMeasure_def P_X h σw dt hdt
  have hconj_int : Integrable (fun p : E × ℝ ↦
      (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal) P_XY :=
    (isDualIntegrable_fpfPotential hPX2 hh hϕ hψ σw hdt).2.2
  have hw4_cont := continuous_fpfConjugateWeight4 hϕ.contDiff hψ.contDiff dt
  have hp45_cont := continuous_fpfConjugatePoly4_add_odd5 hϕ.contDiff hψ.contDiff dt
  have hw4_int : Integrable (fun p : E × ℝ ↦ fpfConjugateWeight4 ϕ ψ p.1 p.2 dt) P_XY :=
    integrable_fpfConjugateWeight4 hϕ hψ hdt.le hdt1 hp1_sq (hp2_k 5 (by norm_num))
  let R₁ : E × ℝ → ℝ := fun p ↦
    (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal -
      (fpfConjugatePoly4 ϕ ψ p.1 p.2 dt + fpfConjugateOdd5 ϕ ψ p.1 p.2 dt)
  let R₂ : E × ℝ → ℝ := fun p ↦
    (fpfConjugatePoly4 ϕ ψ p.1 p.2 dt + fpfConjugateOdd5 ϕ ψ p.1 p.2 dt) -
      fpfConjugateWeight4 ϕ ψ p.1 p.2 dt
  have hR2_aesm : AEStronglyMeasurable R₂ P_XY := (hp45_cont.sub hw4_cont).aestronglyMeasurable
  have hR2_int : Integrable R₂ P_XY := by
    have hp2_5 := hp2_k 5 (by norm_num)
    have hdom : Integrable (fun p : E × ℝ ↦ 3600 * M ^ 5 * (1 + |p.2| ^ 5)) P_XY :=
      ((integrable_const (1 : ℝ)).add hp2_5).const_mul _
    refine hdom.mono' hR2_aesm (.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hrem1 p.1 p.2 dt hdt.le hdt1
  have hp45_int : Integrable (fun p : E × ℝ ↦
      fpfConjugatePoly4 ϕ ψ p.1 p.2 dt + fpfConjugateOdd5 ϕ ψ p.1 p.2 dt) P_XY :=
    (hR2_int.add hw4_int).congr (.of_forall fun p ↦ by dsimp [R₂]; ring)
  have hR1_int : Integrable R₁ P_XY := hconj_int.sub hp45_int
  have hsplit_eq : (∫ p : E × ℝ,
      (realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal ∂P_XY -
      ∫ p : E × ℝ, fpfConjugateWeight4 ϕ ψ p.1 p.2 dt ∂P_XY) =
      ∫ p, R₂ p ∂P_XY + ∫ p, R₁ p ∂P_XY := by
    rw [← MeasureTheory.integral_sub hconj_int hw4_int,
      ← MeasureTheory.integral_add hR2_int hR1_int]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    dsimp [R₁, R₂]; ring
  have hR2_aesm_map : AEStronglyMeasurable R₂ ((P_X.prod ν).map Φ) :=
    (hp45_cont.sub hw4_cont).aestronglyMeasurable
  have hR2_prod : Integrable (fun q : E × ℝ ↦ R₂ (q.1, h q.1 * dt + σw * q.2)) (P_X.prod ν) := by
    have hm := hR2_int
    rw [hPXY_eq] at hm
    exact (integrable_map_measure hR2_aesm_map hΦ').mp hm
  obtain ⟨hh6, _⟩ := integrable_pow_of_memLp_six hh le_rfl
  have hR2_bound : |∫ p, R₂ p ∂P_XY| ≤ CR2 * dt ^ 3 := by
    rw [hPXY_eq, integral_map hΦ' hR2_aesm_map]
    dsimp only [Φ]
    rw [integral_prod _ hR2_prod, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_x : Integrable (fun x : E ↦
        3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * (1 + |h x| ^ 6) * dt ^ 3) P_X := by
      have hi : Integrable (fun x : E ↦
          (3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * dt ^ 3) * (1 + |h x| ^ 6)) P_X :=
        ((integrable_const (1 : ℝ)).add hh6).const_mul _
      exact hi.congr (.of_forall fun x ↦ by ring)
    have hmono := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom_x
      (.of_forall fun x ↦ by
        dsimp only [R₂]
        rw [Real.norm_eq_abs]
        exact hrem3 h x hdt hdt1 σw)
    refine hmono.trans_eq ?_
    have heq : (fun x : E ↦ 3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * (1 + |h x| ^ 6) * dt ^ 3) =
        fun x ↦ (3600 * 960 * M ^ 5 * (1 + |σw| ^ 6) * dt ^ 3) * (1 + |h x| ^ 6) := by
      ext x; ring
    rw [heq, integral_const_mul, MeasureTheory.integral_add (integrable_const (1 : ℝ)) hh6,
      integral_const, probReal_univ, one_smul]
    dsimp [CR2]; ring
  let S : Set (E × ℝ) := {p : E × ℝ | |p.2| ≤ r₀}
  have hS_meas : MeasurableSet S :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  have hp6_dt3 : ∫ p : E × ℝ, |p.2| ^ 6 ∂P_XY ≤ C6 * dt ^ 3 := by
    refine hint6_le.trans ?_
    have hdt6 : dt ^ 6 ≤ dt ^ 3 := pow_le_pow_of_le_one hdt.le hdt1 (by norm_num)
    calc 64 * ((∫ x, |h x| ^ 6 ∂P_X) * dt ^ 6 + 15 * |σw| ^ 6 * dt ^ 3)
        ≤ 64 * ((∫ x, |h x| ^ 6 ∂P_X) * dt ^ 3 + 15 * |σw| ^ 6 * dt ^ 3) := by gcongr
      _ = C6 * dt ^ 3 := by dsimp [C6]; ring
  have hR1_S : |∫ p in S, R₁ p ∂P_XY| ≤ 64 * Ctay * (C6 + 1) * dt ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ p ∈ S, ‖R₁ p‖ ≤ 64 * Ctay * (|p.2| ^ 6 + dt ^ 3) := by
      intro p hp
      rw [Real.norm_eq_abs]
      have hp2 : |p.2| ≤ r₀ := hp
      have hsm : |p.2| * ContDiff.contDiffBoundedNorm 5 ϕ +
          |dt| * ContDiff.contDiffBoundedNorm 5 ψ ≤ 1 / 4 := by
        rw [abs_of_nonneg hdt.le]
        have hM_mul : r₀ * M ≤ 1 / 8 := by
          calc r₀ * M ≤ (1 / (8 * M)) * M := mul_le_mul_of_nonneg_right hr₀_8M (by linarith)
            _ = 1 / 8 := by field_simp [show M ≠ 0 by linarith]
        calc |p.2| * ContDiff.contDiffBoundedNorm 5 ϕ + dt * ContDiff.contDiffBoundedNorm 5 ψ
            ≤ r₀ * M + r₀ * M := by gcongr
          _ = 2 * (r₀ * M) := by ring
          _ ≤ 2 * (1 / 8) := by gcongr
          _ = 1 / 4 := by norm_num
      have h1 : |p.2| + |dt| ≤ 1 := by rw [abs_of_nonneg hdt.le]; linarith
      have hbase := htay p.1 p.2 dt hsm h1
      have hpow6 : (|p.2| + |dt|) ^ 6 ≤ 64 * (|p.2| ^ 6 + dt ^ 3) := by
        have hsum := abs_add_pow_six_le |p.2| |dt|
        simp only [abs_of_nonneg hdt.le, abs_of_nonneg (by positivity : 0 ≤ |p.2| + dt),
          abs_abs] at hsum
        have hdt6 : dt ^ 6 ≤ dt ^ 3 := pow_le_pow_of_le_one hdt.le hdt1 (by norm_num)
        calc (|p.2| + |dt|) ^ 6 = (|p.2| + dt) ^ 6 := by rw [abs_of_nonneg hdt.le]
          _ ≤ 64 * (|p.2| ^ 6 + dt ^ 6) := hsum
          _ ≤ 64 * (|p.2| ^ 6 + dt ^ 3) := by gcongr
      calc |R₁ p| ≤ Ctay * (|p.2| + |dt|) ^ 6 := hbase
        _ ≤ Ctay * (64 * (|p.2| ^ 6 + dt ^ 3)) := by gcongr
        _ = 64 * Ctay * (|p.2| ^ 6 + dt ^ 3) := by ring
    have hdom_all : Integrable (fun p : E × ℝ ↦ 64 * Ctay * (|p.2| ^ 6 + dt ^ 3)) P_XY :=
      ((hp2_k 6 le_rfl).add (integrable_const _)).const_mul _
    have h1 := setIntegral_mono_on (hR1_int.norm.integrableOn) hdom_all.integrableOn hS_meas hle
    have h2 : ∫ p in S, 64 * Ctay * (|p.2| ^ 6 + dt ^ 3) ∂P_XY ≤
        ∫ p : E × ℝ, 64 * Ctay * (|p.2| ^ 6 + dt ^ 3) ∂P_XY :=
      setIntegral_le_integral hdom_all (.of_forall fun _ ↦ by positivity)
    refine (h1.trans h2).trans ?_
    rw [integral_const_mul, MeasureTheory.integral_add (hp2_k 6 le_rfl) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    calc 64 * Ctay * (∫ p, |p.2| ^ 6 ∂P_XY + dt ^ 3)
        ≤ 64 * Ctay * (C6 * dt ^ 3 + dt ^ 3) := by gcongr
      _ = 64 * Ctay * (C6 + 1) * dt ^ 3 := by ring
  have hR1_Sc : |∫ p in Sᶜ, R₁ p ∂P_XY| ≤ Ktail * r₀⁻¹ ^ 6 * C6 * dt ^ 3 := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hle : ∀ p ∈ Sᶜ, ‖R₁ p‖ ≤ Ktail * r₀⁻¹ ^ 6 * |p.2| ^ 6 := by
      intro p hp
      rw [Real.norm_eq_abs]
      have hp2 : r₀ < |p.2| := by simpa [S] using hp
      have hy_ge1 : 1 ≤ r₀⁻¹ * |p.2| := by
        rw [← div_eq_inv_mul, one_le_div hr₀_pos]; exact hp2.le
      have hy_pow : ∀ {k : ℕ}, k ≤ 6 → |p.2| ^ k ≤ r₀⁻¹ ^ 6 * |p.2| ^ 6 := by
        intro k hk
        have hpow_ge : 1 ≤ (r₀⁻¹ * |p.2|) ^ (6 - k) := one_le_pow₀ hy_ge1
        have hr_ge : r₀⁻¹ ^ (6 - k) ≤ r₀⁻¹ ^ 6 := by
          have hr1 : 1 ≤ r₀⁻¹ := (one_le_inv₀ hr₀_pos).2 hr₀_1
          exact pow_le_pow_right₀ hr1 (by omega)
        calc |p.2| ^ k = |p.2| ^ k * 1 := (mul_one _).symm
          _ ≤ |p.2| ^ k * (r₀⁻¹ * |p.2|) ^ (6 - k) := by gcongr
          _ = r₀⁻¹ ^ (6 - k) * (|p.2| ^ k * |p.2| ^ (6 - k)) := by rw [mul_pow]; ring
          _ = r₀⁻¹ ^ (6 - k) * |p.2| ^ 6 := by rw [← pow_add]; congr 2; omega
          _ ≤ r₀⁻¹ ^ 6 * |p.2| ^ 6 := by gcongr
      have h1 : 1 ≤ r₀⁻¹ ^ 6 * |p.2| ^ 6 := by simpa using hy_pow (k := 0) (by norm_num)
      have h2 : |p.2| ≤ r₀⁻¹ ^ 6 * |p.2| ^ 6 := by simpa using hy_pow (k := 1) (by norm_num)
      have h3 : |p.2| ^ 5 ≤ r₀⁻¹ ^ 6 * |p.2| ^ 6 := hy_pow (k := 5) (by norm_num)
      have ha := abs_conjugate_fpfPotential_sub_half_sq_le hϕ hψ p.1 p.2 dt
      have hb := hrem2 p.1 p.2 dt hdt.le hdt1
      have hc := hrem1 p.1 p.2 dt hdt.le hdt1
      have ha' : |(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal -
          (1 / 2 : ℝ) * ‖p.1‖ ^ 2| ≤ 2 * M * (|p.2| + 1) := by
        refine ha.trans ?_
        have hd : |p.2| + |dt| ≤ |p.2| + 1 := by rw [abs_of_nonneg hdt.le]; linarith
        have hC : ContDiff.contDiffBoundedNorm 5 ϕ + ContDiff.contDiffBoundedNorm 5 ψ ≤ 2 * M := by
          linarith
        exact mul_le_mul hC hd (by positivity) (by positivity)
      have hd : |R₁ p| ≤ |(realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2| +
          |fpfConjugateWeight4 ϕ ψ p.1 p.2 dt - (1 / 2 : ℝ) * ‖p.1‖ ^ 2| + |R₂ p| := by
        have hid : R₁ p = ((realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2) - (fpfConjugateWeight4 ϕ ψ p.1 p.2 dt -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2) - R₂ p := by dsimp [R₁, R₂]; ring
        rw [hid]
        have t1 := abs_sub ((realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2 - (fpfConjugateWeight4 ϕ ψ p.1 p.2 dt -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2)) (R₂ p)
        have t2 := abs_sub ((realPartialFenchelConjugate (fpfPotential ϕ ψ dt) p.1 p.2).toReal -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2) (fpfConjugateWeight4 ϕ ψ p.1 p.2 dt -
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2)
        linarith
      calc |R₁ p| ≤ 2 * M * (|p.2| + 1) + 10 * M ^ 4 * (1 + |p.2| ^ 5) +
              3600 * M ^ 5 * (1 + |p.2| ^ 5) := by linarith
        _ ≤ 2 * M * (r₀⁻¹ ^ 6 * |p.2| ^ 6 + r₀⁻¹ ^ 6 * |p.2| ^ 6) +
              10 * M ^ 4 * (r₀⁻¹ ^ 6 * |p.2| ^ 6 + r₀⁻¹ ^ 6 * |p.2| ^ 6) +
              3600 * M ^ 5 * (r₀⁻¹ ^ 6 * |p.2| ^ 6 + r₀⁻¹ ^ 6 * |p.2| ^ 6) := by
            have hM0 : 0 ≤ M := by linarith
            gcongr
        _ = Ktail * r₀⁻¹ ^ 6 * |p.2| ^ 6 := by dsimp [Ktail]; ring
    have hdom_all : Integrable (fun p : E × ℝ ↦ Ktail * r₀⁻¹ ^ 6 * |p.2| ^ 6) P_XY :=
      (hp2_k 6 le_rfl).const_mul _
    have h1 := setIntegral_mono_on (hR1_int.norm.integrableOn) hdom_all.integrableOn
      hS_meas.compl hle
    have h2 : ∫ p in Sᶜ, Ktail * r₀⁻¹ ^ 6 * |p.2| ^ 6 ∂P_XY ≤
        ∫ p : E × ℝ, Ktail * r₀⁻¹ ^ 6 * |p.2| ^ 6 ∂P_XY :=
      setIntegral_le_integral hdom_all (.of_forall fun _ ↦ by positivity)
    refine (h1.trans h2).trans ?_
    rw [integral_const_mul]
    calc Ktail * r₀⁻¹ ^ 6 * ∫ p, |p.2| ^ 6 ∂P_XY
        ≤ Ktail * r₀⁻¹ ^ 6 * (C6 * dt ^ 3) := by gcongr
      _ = Ktail * r₀⁻¹ ^ 6 * C6 * dt ^ 3 := by ring
  have hR1_tot : |∫ p, R₁ p ∂P_XY| ≤
      (64 * Ctay * (C6 + 1) + Ktail * r₀⁻¹ ^ 6 * C6) * dt ^ 3 := by
    rw [← MeasureTheory.integral_add_compl hS_meas hR1_int]
    calc |∫ p in S, R₁ p ∂P_XY + ∫ p in Sᶜ, R₁ p ∂P_XY|
        ≤ |∫ p in S, R₁ p ∂P_XY| + |∫ p in Sᶜ, R₁ p ∂P_XY| := abs_add_le _ _
      _ ≤ 64 * Ctay * (C6 + 1) * dt ^ 3 + Ktail * r₀⁻¹ ^ 6 * C6 * dt ^ 3 :=
          add_le_add hR1_S hR1_Sc
      _ = (64 * Ctay * (C6 + 1) + Ktail * r₀⁻¹ ^ 6 * C6) * dt ^ 3 := by ring
  rw [hsplit_eq]
  calc |∫ p, R₂ p ∂P_XY + ∫ p, R₁ p ∂P_XY|
      ≤ |∫ p, R₂ p ∂P_XY| + |∫ p, R₁ p ∂P_XY| := abs_add_le _ _
    _ ≤ CR2 * dt ^ 3 + (64 * Ctay * (C6 + 1) + Ktail * r₀⁻¹ ^ 6 * C6) * dt ^ 3 :=
        add_le_add hR2_bound hR1_tot
    _ ≤ Ctot * dt ^ 3 := by
        have hdt3 : 0 ≤ dt ^ 3 := by positivity
        dsimp [Ctot]
        nlinarith

end TaylorCutoff

end Papers.arxiv_2203_11869
