module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guillermo Flores, Gustavo Garrigós,
   Teresa Signes, Beatriz Viviani, "Pointwise convergence of fractional powers of Hermite type
   operators", arXiv:2211.06359 (v1), https://arxiv.org/abs/2211.06359. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2211_06359.Defs
public import Papers.arxiv_2211_06359.HermiteBasic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Smoothness Class Examples, Counterexamples, and Admissibility Comparisons

Formalization of Section 6 (`\label{S_smooth}`) of Flores–Garrigós–Signes–Viviani,
illustrating `𝒟^α(x₀)` (`IsAlphaSmoothAt`), `𝒟_st^α(x₀)` (`IsStrictlyAlphaSmoothAt`),
local Lipschitz–Hölder spaces `Lip_β(x₀)`, and counterexamples separating `(-Δ)^{α/2}`
from the Hermite fractional power `L^{α/2}` at `x₀ ≠ 0`.

## Main declarations

* `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_bounded` and
  `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_nonpos`:
  equivalence `\eqref{Deq}` for bounded functions or `d + α - 3 ≤ 0`.
* `Papers.«arxiv-2211.06359».isStrictlyAlphaSmoothAt_iff_firstDiff`: Lemma 6.1 (`\label{Daa}`).
* `Papers.«arxiv-2211.06359».isAlphaSmoothAt_of_odd_about`,
  `Papers.«arxiv-2211.06359».oddRadialExample`,
  `Papers.«arxiv-2211.06359».isAlphaSmoothAt_oddRadialExample`,
  `Papers.«arxiv-2211.06359».isAlphaSmoothAt_and_not_isStrictlyAlphaSmoothAt_oddRadialExample`,
  `Papers.«arxiv-2211.06359».exists_isStrictlyAlphaSmoothAt_not_bounded`: Items (1)–(2).
* `Papers.«arxiv-2211.06359».IsLocalLipAt`,
  `Papers.«arxiv-2211.06359».IsLocalLipAt.isStrictlyAlphaSmoothAt`,
  `Papers.«arxiv-2211.06359».isLocalLipAt_norm_rpow_and_not_isAlphaSmoothAt`,
  `Papers.«arxiv-2211.06359».isLocalLipAt_and_isStrictlyAlphaSmoothAt_odd_norm_rpow`: Items (3)–(4).
* `Papers.«arxiv-2211.06359».stdHeatKernel`,
  `Papers.«arxiv-2211.06359».not_isFractionalAdmissible_stdHeatKernel_cutoffNormRpow`,
  `Papers.«arxiv-2211.06359».cutoffSingularOddExample`, and
  `Papers.«arxiv-2211.06359».hermite_singular_odd_counterexample`: Items (5)–(6).

## Source correspondence

* `main.tex` (`arXiv:2211.06359v1`, Section 6 `\label{S_smooth}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06359

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace Pointwise

/-! ### Part 1: Private geometric, measure, and integrability helpers -/

private lemma measurable_realSign : Measurable Real.sign := by
  have hfun : Real.sign = fun r : ℝ ↦ if 0 < r then (1 : ℝ) else if r < 0 then -1 else 0 := by
    ext r; split_ifs with h1 h2
    · exact Real.sign_of_pos h1
    · exact Real.sign_of_neg h2
    · have : r = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2); simp [this]
  rw [hfun]
  exact Measurable.ite measurableSet_Ioi measurable_const
    (Measurable.ite measurableSet_Iio measurable_const measurable_const)

private lemma abs_realSign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]

private lemma rpow_div_rpow {x a b : ℝ} (hx : 0 < x) : x ^ a / x ^ b = x ^ (a - b) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_add hx, sub_eq_add_neg]

private lemma rpow_mul_rpow {x a b : ℝ} (hx : 0 < x) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

private lemma integrableOn_norm_rpow_closedBall {d : ℕ} {s : ℝ} (hs : -(d : ℝ) < s) (R : ℝ) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ s) (Metric.closedBall 0 R) volume := by
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < s := by
    simpa [finrank_euclideanSpace_fin] using hs
  exact (TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d))
    (mu := volume) hfin (R := R + 1)).mono_set (Metric.closedBall_subset_ball (by linarith))

private lemma not_integrableOn_norm_rpow_closedBall {d : ℕ} (hd : 1 ≤ d) {s : ℝ}
    (hs : s ≤ -(d : ℝ)) {R : ℝ} (hR : 0 < R) :
    ¬ IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ s) (Metric.closedBall 0 R) volume := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hfin : ¬ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < s) := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact fun hint ↦ hfin ((TauCeti.integrableOn_norm_rpow_ball_iff (E := EuclideanSpace ℝ (Fin d))
    (mu := volume) hR).mp (hint.mono_set Metric.ball_subset_closedBall))

private lemma ae_ne_zero_volume {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ h : EuclideanSpace ℝ (Fin d) ∂volume, h ≠ 0 := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  rw [ae_iff]; simp

private lemma ae_inner_single_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ h : EuclideanSpace ℝ (Fin d) ∂volume,
      inner ℝ h (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) ≠ 0 := by
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (innerSL ℝ e₁).toLinearMap
  have hS : S ≠ ⊤ := fun htop ↦ by
    have he₁ : e₁ ∈ S := htop ▸ Submodule.mem_top; simp [S, e₁] at he₁
  rw [ae_iff, show {h : EuclideanSpace ℝ (Fin d) | ¬ inner ℝ h e₁ ≠ 0} = (S : Set _) by
    ext h; simp [S, e₁, real_inner_comm]]
  exact Measure.addHaar_submodule volume S hS

private lemma hasFDerivAt_zero_of_norm_rpow_le {d : ℕ} {α : ℝ} (hα : 1 < α)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : f x₀ = 0) (hbdd : ∀ h : EuclideanSpace ℝ (Fin d), |f (x₀ + h)| ≤ ‖h‖ ^ α) :
    HasFDerivAt f (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x₀ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d))
    (lt_min zero_lt_one (Real.rpow_pos_of_pos hc (α - 1)⁻¹))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  simp only [zero_apply, sub_zero, h0, Real.norm_eq_abs]
  rcases eq_or_ne h 0 with rfl | hne
  · simp [h0]
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    have h2 : ‖h‖ ^ (α - 1) ≤ c :=
      (Real.rpow_le_rpow hpos.le (hh.le.trans (min_le_right _ _)) hα1.le).trans_eq
        (by rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ hα1.ne', Real.rpow_one])
    calc |f (x₀ + h)| ≤ ‖h‖ ^ α := hbdd h
      _ = ‖h‖ ^ (α - 1) * ‖h‖ := by
          conv_lhs => rw [show α = (α - 1) + 1 by ring, ← rpow_mul_rpow hpos, Real.rpow_one]
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right h2 hpos.le

private lemma setIntegral_odd_about_eq_zero {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hodd : ∀ z, φ (-z) = -φ z) :
    ∫ z : EuclideanSpace ℝ (Fin d), φ z = 0 := by
  have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hneg := hmp.integral_comp
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding φ
  simp_rw [hodd, integral_neg] at hneg; linarith

private lemma integral_indicator_closedBall_add {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ y : EuclideanSpace ℝ (Fin d), Set.indicator (Metric.closedBall x₀ 1) 1 y * φ y) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, φ (x₀ + z) := by
  have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ Set.indicator (Metric.closedBall x₀ 1) 1 y * φ y) =
      (Metric.closedBall x₀ 1).indicator φ := by
    ext y; by_cases hy : y ∈ Metric.closedBall x₀ 1 <;> simp [hy]
  have hpre : (fun z : EuclideanSpace ℝ (Fin d) ↦ x₀ + z) ⁻¹' Metric.closedBall x₀ 1 =
      Metric.closedBall 0 1 := by ext z; simp [Metric.mem_closedBall, dist_eq_norm]
  rw [h1, integral_indicator measurableSet_closedBall]
  have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀
  have h2 := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.addLeft x₀).measurableEmbedding φ (Metric.closedBall x₀ 1)
  rw [hpre] at h2; rw [← h2]

private lemma indicator_closedBall_mul_odd {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hodd : ∀ h, f (x₀ - h) = -f (x₀ + h))
    (h : EuclideanSpace ℝ (Fin d)) :
    Set.indicator (Metric.closedBall x₀ 1) 1 (x₀ - h) * f (x₀ - h) =
      -(Set.indicator (Metric.closedBall x₀ 1) 1 (x₀ + h) * f (x₀ + h)) := by
  have hmem : x₀ - h ∈ Metric.closedBall x₀ 1 ↔ x₀ + h ∈ Metric.closedBall x₀ 1 := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  rw [hodd]; by_cases hh : x₀ + h ∈ Metric.closedBall x₀ 1
  · simp [hh, hmem.mpr hh]
  · have hh' : x₀ - h ∉ Metric.closedBall x₀ 1 := fun h' ↦ hh (hmem.mp h')
    simp [hh, hh']

private lemma not_integrableOn_Ioo_of_rpow_neg_one_le {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    {g : ℝ → ℝ} (hle : ∀ s ∈ Set.Ioo 0 R, c * s ^ (-1 : ℝ) ≤ g s) :
    ¬ IntegrableOn g (Set.Ioo 0 R) volume := by
  intro hg
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (-1 : ℝ)) (Set.Ioo 0 R) volume := by
    refine ((hg.norm).const_mul c⁻¹).mono'
      (measurable_id.pow_const (-1 : ℝ)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s (hs : s ∈ Set.Ioo (0 : ℝ) R)
    have hpos : 0 ≤ c * s ^ (-1 : ℝ) := mul_nonneg hc.le (Real.rpow_nonneg hs.1.le _)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), Real.norm_eq_abs,
      abs_of_nonneg (hpos.trans (hle s hs))]
    calc s ^ (-1 : ℝ) = c⁻¹ * (c * s ^ (-1 : ℝ)) := by field_simp [hc.ne']
      _ ≤ c⁻¹ * g s := mul_le_mul_of_nonneg_left (hle s hs) (inv_nonneg.mpr hc.le)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff hR] at hrpow_int; linarith

private lemma integrableOn_div_rpow_closedBall_of_le {d : ℕ} {q p C δ : ℝ}
    (hp : -(d : ℝ) < p) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : IntegrableOn g (Metric.closedBall 0 δ) volume) (hg0 : g 0 = 0)
    (hbound : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ, h ≠ 0 →
      |g h| / ‖h‖ ^ q ≤ C * ‖h‖ ^ p) :
    IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ g h / ‖h‖ ^ q)
      (Metric.closedBall 0 δ) volume := by
  have hdom := (integrableOn_norm_rpow_closedBall (d := d) hp δ).const_mul (max C 0)
  have hmeas : AEStronglyMeasurable (fun h : EuclideanSpace ℝ (Fin d) ↦ g h / ‖h‖ ^ q)
      (volume.restrict (Metric.closedBall 0 δ)) :=
    (hg.aestronglyMeasurable.mul ((measurable_norm.pow_const q).inv).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with h (hh : h ∈ Metric.closedBall 0 δ)
  rcases eq_or_ne h 0 with rfl | hne
  · simp only [hg0, zero_div, norm_zero]
    exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg le_rfl _)
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact (hbound h hh hne).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hpos.le _))

private lemma integrableOn_secondSymmDiff_div_sub_three {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf : IsAlphaSmoothAt α f x₀) :
    IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (Metric.closedBall 0 1) volume := by
  have hsec := (isAlphaSmoothAt_iff_forall_pos.mp hf).2 1 zero_lt_one
  have hmeas : AEStronglyMeasurable
      (fun h : EuclideanSpace ℝ (Fin d) ↦ secondSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (volume.restrict (Metric.closedBall 0 1)) :=
    ((integrableOn_secondSymmDiff_closedBall hf.locallyIntegrable x₀ 1).aestronglyMeasurable.mul
      ((measurable_norm.pow_const _).inv).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  refine hsec.norm.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with h (hh : h ∈ Metric.closedBall 0 1)
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  rcases eq_or_ne h 0 with rfl | hne
  · simp only [secondSymmDiff_def, add_zero, sub_zero, norm_zero, Real.norm_eq_abs]; ring_nf; simp
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.rpow_pos_of_pos hpos _)
      (Real.rpow_le_rpow_of_exponent_ge hpos hh (by linarith))

/-! ### Part 2: Boundedness and low-dimension equivalences (`\eqref{Deq}`) -/

section SmoothnessEquiv

/-- If `f` is bounded on `Metric.closedBall x₀ δ` (`δ > 0`) and `α < 2`, then
`IsStrictlyAlphaSmoothAt α f x₀` and `IsAlphaSmoothAt α f x₀` coincide. -/
theorem isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_bounded {d : ℕ} {α δ : ℝ}
    (hα2 : α < 2) (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hbdd : Bornology.IsBounded (f '' Metric.closedBall x₀ δ)) :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ := by
  refine ⟨IsStrictlyAlphaSmoothAt.isAlphaSmoothAt, fun hf ↦ ?_⟩
  rw [isStrictlyAlphaSmoothAt_def]
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  refine ⟨hf, δ, hδ, integrableOn_div_rpow_closedBall_of_le (C := 2 * max M 0)
    (by linarith : -(d : ℝ) < -((d : ℝ) + α - 3))
    (integrableOn_firstSymmDiff_closedBall hf.locallyIntegrable x₀ δ)
    (by simp [firstSymmDiff_def]) fun h hh hne ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
  have hxp : f (x₀ + h) ∈ f '' Metric.closedBall x₀ δ :=
    ⟨x₀ + h, by simp [Metric.mem_closedBall, hh], rfl⟩
  have hxm : f (x₀ - h) ∈ f '' Metric.closedBall x₀ δ :=
    ⟨x₀ - h, by simp [Metric.mem_closedBall, hh], rfl⟩
  have hdiff : |firstSymmDiff f x₀ h| ≤ 2 * max M 0 := by
    rw [firstSymmDiff_def]
    calc |f (x₀ + h) - f (x₀ - h)| ≤ |f (x₀ + h)| + |f (x₀ - h)| := abs_sub _ _
      _ ≤ M + M := add_le_add (by simpa using hM _ hxp) (by simpa using hM _ hxm)
      _ ≤ 2 * max M 0 := by linarith [le_max_left M 0, le_max_right M 0]
  rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
  exact mul_le_mul_of_nonneg_right hdiff (Real.rpow_nonneg hpos.le _)

/-- If `(d : ℝ) + α - 3 ≤ 0`, then `IsStrictlyAlphaSmoothAt α f x₀` and `IsAlphaSmoothAt α f x₀`
coincide (covering `d = 1` and `d = 2, α ∈ (0, 1]`). -/
theorem isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_nonpos {d : ℕ} {α : ℝ}
    (hle : (d : ℝ) + α - 3 ≤ 0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ := by
  refine ⟨IsStrictlyAlphaSmoothAt.isAlphaSmoothAt, fun hf ↦ ?_⟩
  rw [isStrictlyAlphaSmoothAt_def]
  refine ⟨hf, 1, zero_lt_one, ?_⟩
  have hbase := (integrableOn_firstSymmDiff_closedBall hf.locallyIntegrable x₀ 1).norm
  have hmeas : AEStronglyMeasurable
      (fun h : EuclideanSpace ℝ (Fin d) ↦ firstSymmDiff f x₀ h / ‖h‖ ^ ((d : ℝ) + α - 3))
      (volume.restrict (Metric.closedBall 0 1)) :=
    ((integrableOn_firstSymmDiff_closedBall hf.locallyIntegrable x₀ 1).aestronglyMeasurable.mul
      ((measurable_norm.pow_const _).inv).aestronglyMeasurable).congr
      (Filter.Eventually.of_forall fun h ↦ (div_eq_mul_inv _ _).symm)
  refine hbase.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with h (hh : h ∈ Metric.closedBall 0 1)
  rw [Metric.mem_closedBall, dist_zero_right] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  rcases eq_or_ne h 0 with rfl | hne
  · simp [firstSymmDiff_def]
  · exact div_le_self (abs_nonneg _)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hne) hh hle)

/-- In dimension `d = 1`, `IsStrictlyAlphaSmoothAt α f x₀` and `IsAlphaSmoothAt α f x₀` coincide
for all `α < 2`. -/
theorem isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_dim_one {α : ℝ} (hα2 : α < 2)
    {f : EuclideanSpace ℝ (Fin 1) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 1)} :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ :=
  isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_nonpos (by norm_num; linarith)

/-- In dimension `d = 2`, `IsStrictlyAlphaSmoothAt α f x₀` and `IsAlphaSmoothAt α f x₀` coincide
for all `α ≤ 1`. -/
theorem isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_dim_two {α : ℝ} (hα1 : α ≤ 1)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)} :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ :=
  isStrictlyAlphaSmoothAt_iff_isAlphaSmoothAt_of_nonpos (by norm_num; linarith)

end SmoothnessEquiv

/-! ### Part 3: Lemma 6.1 (`\label{Daa}`) — one-sided difference characterization -/

section FirstDiffChar

/-- Lemma 6.1 (`\label{Daa}`): `IsStrictlyAlphaSmoothAt α f x₀` holds if and only if
`IsAlphaSmoothAt α f x₀` and `h ↦ (f (x₀ + h) - f x₀) / ‖h‖^{d + α - 3}` is integrable on
`Metric.closedBall 0 δ` for some `δ > 0`. -/
theorem isStrictlyAlphaSmoothAt_iff_firstDiff {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)} :
    IsStrictlyAlphaSmoothAt α f x₀ ↔ IsAlphaSmoothAt α f x₀ ∧ ∃ δ > 0, IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (f (x₀ + h) - f x₀) / ‖h‖ ^ ((d : ℝ) + α - 3))
      (Metric.closedBall 0 δ) volume := by
  constructor
  · intro hst
    refine ⟨hst.isAlphaSmoothAt, 1, zero_lt_one, ?_⟩
    have hfirst := (isStrictlyAlphaSmoothAt_iff_forall_pos.mp hst).2 1 zero_lt_one
    have hsecond := integrableOn_secondSymmDiff_div_sub_three hst.isAlphaSmoothAt
    refine IntegrableOn.congr_fun ((hfirst.add hsecond).smul (1 / 2 : ℝ))
      (fun h _ ↦ ?_) measurableSet_closedBall
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, firstSymmDiff_def, secondSymmDiff_def]
    ring
  · rintro ⟨hf, δ, hδ, hpos⟩
    rw [isStrictlyAlphaSmoothAt_def]
    refine ⟨hf, δ, hδ, ?_⟩
    have hpre_neg : (fun h : EuclideanSpace ℝ (Fin d) ↦ -h) ⁻¹' Metric.closedBall 0 δ =
        Metric.closedBall 0 δ := by ext h; simp [Metric.mem_closedBall]
    have hneg_raw := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding).mpr hpos
    rw [hpre_neg] at hneg_raw
    have hneg : IntegrableOn
        (fun h : EuclideanSpace ℝ (Fin d) ↦ (f (x₀ - h) - f x₀) / ‖h‖ ^ ((d : ℝ) + α - 3))
        (Metric.closedBall 0 δ) volume :=
      IntegrableOn.congr_fun hneg_raw
        (fun h _ ↦ by dsimp [Function.comp_def]; rw [norm_neg, ← sub_eq_add_neg])
        measurableSet_closedBall
    refine IntegrableOn.congr_fun (hpos.sub hneg) (fun h _ ↦ ?_) measurableSet_closedBall
    simp only [Pi.sub_apply, firstSymmDiff_def]; ring

end FirstDiffChar

/-! ### Part 4: Items (1) and (2) — odd functions and unbounded strict smoothness -/

section OddAndUnbounded

/-- Item (1): any locally integrable function odd about `x₀` with `f x₀ = 0` belongs to
`IsAlphaSmoothAt α f x₀` for every `α : ℝ`. -/
theorem isAlphaSmoothAt_of_odd_about {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hloc : LocallyIntegrable f volume) (h0 : f x₀ = 0)
    (hodd : ∀ h : EuclideanSpace ℝ (Fin d), f (x₀ - h) = -f (x₀ + h)) :
    IsAlphaSmoothAt α f x₀ := by
  rw [isAlphaSmoothAt_def]
  refine ⟨hloc, 1, zero_lt_one,
    IntegrableOn.congr_fun (integrableOn_zero (μ := volume) (s := Metric.closedBall 0 1))
      (fun h _ ↦ by simp [secondSymmDiff_def, hodd h, h0]) measurableSet_closedBall⟩

/-- Model odd singular radial function (`\eqref{fx}`, `\eqref{gx}`):
`g(x) = Real.sign (⟪x - x₀, e₁⟫) / ‖x - x₀‖ ^ γ` for `x ≠ x₀`, `g(x₀) = 0` (and `0` if `d = 0`). -/
def oddRadialExample (d : ℕ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 1 ≤ d then
    if x = x₀ then 0
    else Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) / ‖x - x₀‖ ^ γ
  else 0

/-- Defining formula for `oddRadialExample`. -/
theorem oddRadialExample_def (d : ℕ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    oddRadialExample d γ x₀ x =
      if hd : 1 ≤ d then
        if x = x₀ then 0
        else Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) / ‖x - x₀‖ ^ γ
      else 0 := by rfl

@[simp]
theorem oddRadialExample_self (d : ℕ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    oddRadialExample d γ x₀ x₀ = 0 := by simp [oddRadialExample_def]

theorem oddRadialExample_odd (d : ℕ) (γ : ℝ) (x₀ h : EuclideanSpace ℝ (Fin d)) :
    oddRadialExample d γ x₀ (x₀ - h) = -oddRadialExample d γ x₀ (x₀ + h) := by
  rw [oddRadialExample_def, oddRadialExample_def]
  split_ifs with hd h1 h2 h2
  · simp
  · exfalso; apply h2
    have hsub : x₀ - h - x₀ = 0 := by rw [h1, sub_self]
    simp [sub_eq_add_neg] at hsub; simp [hsub]
  · exfalso; apply h1; have := add_eq_left.mp h2; simp [this]
  · simp [sub_sub_cancel_left, Real.sign_neg, neg_div]
  · simp

private lemma measurable_oddRadialExample (d : ℕ) (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (oddRadialExample d γ x₀) := by
  rw [show oddRadialExample d γ x₀ = fun x ↦
      if hd : 1 ≤ d then
        if x = x₀ then 0
        else Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) / ‖x - x₀‖ ^ γ
      else 0 from funext (oddRadialExample_def d γ x₀)]
  split_ifs with hd
  · refine Measurable.ite (measurableSet_singleton x₀) measurable_const ?_
    exact (measurable_realSign.comp
      ((continuous_id.sub continuous_const).inner continuous_const).measurable).div
      ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const γ)
  · exact measurable_const

private lemma abs_oddRadialExample_le (d : ℕ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    |oddRadialExample d γ x₀ x| ≤ ‖x - x₀‖ ^ (-γ) := by
  rw [oddRadialExample_def]
  split_ifs with hd hx
  · simp [Real.rpow_nonneg (norm_nonneg _)]
  · rw [abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))
      (abs_realSign_le_one _)
  · simp [Real.rpow_nonneg (norm_nonneg _)]

private lemma locallyIntegrable_oddRadialExample {d : ℕ} {γ : ℝ} (hγ : γ < (d : ℝ))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    LocallyIntegrable (oddRadialExample d γ x₀) volume := by
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < -γ := by
    rw [finrank_euclideanSpace_fin]; linarith
  refine (TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin d))
    (mu := volume) hfin x₀).mono (measurable_oddRadialExample d γ x₀).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), norm_sub_rev]
  exact abs_oddRadialExample_le d γ x₀ x

/-- Item (1a) (`\eqref{fx}`): for `1 ≤ d` and `γ < d` (in particular `γ ∈ [0, d)`),
`oddRadialExample d γ x₀` belongs to `IsAlphaSmoothAt α _ x₀` for all `α : ℝ`. -/
theorem isAlphaSmoothAt_oddRadialExample {d : ℕ} {γ α : ℝ} (hγ : γ < (d : ℝ))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsAlphaSmoothAt α (oddRadialExample d γ x₀) x₀ :=
  isAlphaSmoothAt_of_odd_about (locallyIntegrable_oddRadialExample hγ x₀)
    (oddRadialExample_self d γ x₀) (oddRadialExample_odd d γ x₀)

/-- Item (1b) (`\eqref{gx}`): whenever `0 < (d : ℝ) + α - 3` and `α < 2`, the function
`oddRadialExample d (3 - α) x₀` belongs to `IsAlphaSmoothAt α _ x₀` but fails
`IsStrictlyAlphaSmoothAt α _ x₀`, establishing the strict inclusion
`𝒟_st^α(x₀) ⊊ 𝒟^α(x₀)`. -/
theorem isAlphaSmoothAt_and_not_isStrictlyAlphaSmoothAt_oddRadialExample {d : ℕ} {α : ℝ}
    (hdα : 0 < (d : ℝ) + α - 3) (hα2 : α < 2) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsAlphaSmoothAt α (oddRadialExample d (3 - α) x₀) x₀ ∧
      ¬ IsStrictlyAlphaSmoothAt α (oddRadialExample d (3 - α) x₀) x₀ := by
  have hd1 : 1 ≤ d := by
    by_contra hlt; have hd0 : d = 0 := by omega
    subst hd0; simp at hdα; linarith
  refine ⟨isAlphaSmoothAt_oddRadialExample (by linarith) x₀, fun hst ↦ ?_⟩
  have h1' := (isStrictlyAlphaSmoothAt_iff_forall_pos.mp hst).2 1 zero_lt_one
  have hsec' := integrableOn_secondSymmDiff_div_sub_three hst.isAlphaSmoothAt
  have hfirst1 : IntegrableOn
      (fun h : EuclideanSpace ℝ (Fin d) ↦
        (oddRadialExample d (3 - α) x₀ (x₀ + h) - oddRadialExample d (3 - α) x₀ x₀) /
          ‖h‖ ^ ((d : ℝ) + α - 3))
      (Metric.closedBall 0 1) volume := by
    refine IntegrableOn.congr_fun ((h1'.add hsec').smul (1 / 2 : ℝ))
      (fun h _ ↦ ?_) measurableSet_closedBall
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, firstSymmDiff_def, secondSymmDiff_def]
    ring
  have hnorm_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ)))
      (Metric.closedBall 0 1) volume := by
    refine hfirst1.norm.congr ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hd1),
      ae_restrict_of_ae (ae_inner_single_ne_zero hd1)] with h hne hinner
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    have hx_ne : x₀ + h ≠ x₀ := by simpa using hne
    have habs_s : |Real.sign (inner ℝ h (EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)))| = 1 := by
      rcases Real.sign_apply_eq_of_ne_zero _ hinner with hs | hs <;> simp [hs]
    rw [Real.norm_eq_abs, oddRadialExample_self, sub_zero, oddRadialExample_def]
    simp only [hd1, ↓reduceDIte, hx_ne, ↓reduceIte, add_sub_cancel_left]
    rw [abs_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _),
      abs_of_pos (Real.rpow_pos_of_pos hpos _), habs_s, one_div,
      div_eq_mul_inv, ← Real.rpow_neg hpos.le, ← Real.rpow_neg hpos.le, rpow_mul_rpow hpos]
    congr 1; ring
  exact not_integrableOn_norm_rpow_closedBall hd1 le_rfl zero_lt_one hnorm_int

/-- Item (2): for every `d ≥ 1` and `x₀ : EuclideanSpace ℝ (Fin d)`, there exists a function `f`
that is strictly `α`-smooth at `x₀` for all `α ∈ (0, 2)` yet unbounded on every ball around
`x₀`. -/
theorem exists_isStrictlyAlphaSmoothAt_not_bounded {d : ℕ} (hd : 1 ≤ d)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ f : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ α ∈ Set.Ioo (0 : ℝ) 2, IsStrictlyAlphaSmoothAt α f x₀) ∧
      ∀ δ > 0, ¬ BddAbove (Set.range (fun y : Metric.ball x₀ δ ↦ |f y|)) := by
  refine ⟨oddRadialExample d (1 / 2) x₀, fun α hα ↦ ?_, fun δ hδ hbdd ↦ ?_⟩
  · have hγ : (1 / 2 : ℝ) < (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [isStrictlyAlphaSmoothAt_iff_firstDiff]
    refine ⟨isAlphaSmoothAt_oddRadialExample hγ x₀, 1, zero_lt_one,
      integrableOn_div_rpow_closedBall_of_le (C := 1)
        (by linarith [hα.2] : -(d : ℝ) < 5 / 2 - (d : ℝ) - α)
        ((integrableOn_translate_closedBall (locallyIntegrable_oddRadialExample hγ x₀) x₀ 1).1.sub
          (integrableOn_const (by simp [measure_closedBall_lt_top.ne])))
        (by simp) fun h _ hne ↦ ?_⟩
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    rw [oddRadialExample_self, sub_zero, one_mul]
    calc |oddRadialExample d (1 / 2) x₀ (x₀ + h)| / ‖h‖ ^ ((d : ℝ) + α - 3)
        ≤ ‖h‖ ^ (-(1 / 2 : ℝ)) / ‖h‖ ^ ((d : ℝ) + α - 3) := by
          gcongr; simpa using abs_oddRadialExample_le d (1 / 2) x₀ (x₀ + h)
      _ = ‖h‖ ^ (5 / 2 - (d : ℝ) - α) := by rw [rpow_div_rpow hpos]; congr 1; ring
  · obtain ⟨B, hB⟩ := hbdd
    set r : ℝ := min (δ / 2) (1 / 2)
    have hr : 0 < r := lt_min (half_pos hδ) (by norm_num)
    set n : ℕ := Nat.ceil ((max B 0 + 1) ^ 2 / r) + 1
    have hn : (0 : ℝ) < (n : ℝ) := by positivity
    set t : ℝ := r / (n : ℝ)
    have ht : 0 < t := div_pos hr hn
    have ht_lt_δ : t < δ := by
      have h1 : t ≤ r := div_le_self hr.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by omega))
      linarith [min_le_left (δ / 2) (1 / 2)]
    let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
    let y : EuclideanSpace ℝ (Fin d) := x₀ + t • e₁
    have hy_mem : y ∈ Metric.ball x₀ δ := by
      simp [y, Metric.mem_ball, dist_eq_norm, norm_smul, Real.norm_of_nonneg ht.le, he₁_norm,
        ht_lt_δ]
    have hy_ne : y ≠ x₀ := fun h ↦ by
      have : ‖y - x₀‖ = 0 := by simp [h]
      simp [y, norm_smul, Real.norm_of_nonneg ht.le, he₁_norm, ht.ne'] at this
    have hval : |oddRadialExample d (1 / 2) x₀ y| = t ^ (-(1 / 2 : ℝ)) := by
      have hny : ‖y - x₀‖ = t := by
        simp [y, norm_smul, Real.norm_of_nonneg ht.le, he₁_norm]
      have hip : 0 < inner ℝ (y - x₀) (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) := by
        simp [y, inner_smul_left, e₁, ht]
      rw [oddRadialExample_def]
      simp only [hd, ↓reduceDIte, hy_ne, ↓reduceIte]
      rw [Real.sign_of_pos hip, hny, one_div, abs_inv, abs_of_pos (Real.rpow_pos_of_pos ht _),
        ← Real.rpow_neg ht.le]
    have hle_B : t ^ (-(1 / 2 : ℝ)) ≤ B := hval ▸ hB ⟨⟨y, hy_mem⟩, rfl⟩
    have hB0 : 0 ≤ B := le_trans (Real.rpow_nonneg ht.le _) hle_B
    have hn_gt : (B + 1) ^ 2 / r < (n : ℝ) := by
      have hc : (max B 0 + 1) ^ 2 / r ≤ (Nat.ceil ((max B 0 + 1) ^ 2 / r) : ℝ) := Nat.le_ceil _
      rw [max_eq_left hB0] at hc
      have hn_eq : (n : ℝ) = (Nat.ceil ((max B 0 + 1) ^ 2 / r) : ℝ) + 1 := by
        dsimp [n]; push_cast; rfl
      rw [max_eq_left hB0] at hn_eq; linarith
    have ht_lt : t < 1 / (B + 1) ^ 2 := by
      have h1 : (B + 1) ^ 2 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn_gt
      have hr_le : r ≤ 1 := (min_le_right (δ / 2) (1 / 2)).trans (by norm_num)
      dsimp [t]; rw [div_lt_div_iff₀ hn (by positivity), one_mul]
      nlinarith [sq_nonneg (B + 1)]
    have hinv_gt : (B + 1) ^ 2 < t⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) ht]; simpa [one_div] using ht_lt
    have hsqrt_gt : B + 1 < t ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
        lt_inv_comm₀ (by linarith) (Real.sqrt_pos.mpr ht), Real.sqrt_lt' (by positivity), inv_pow]
      have hinv2 : (t⁻¹)⁻¹ < ((B + 1) ^ 2)⁻¹ := inv_strictAnti₀ (by positivity) hinv_gt
      rwa [inv_inv] at hinv2
    linarith

end OddAndUnbounded

/-! ### Part 5: Items (3) and (4) — local Lipschitz–Hölder classes `Lip_β(x₀)` -/

section LocalLip

/-- Local Lipschitz–Hölder class `Lip_β(x₀)`:
for `β ≤ 1`, `|f (x₀ + h) - f x₀| ≤ c ‖h‖ ^ β` near `0`;
for `1 < β`, `f` is differentiable at `x₀` and `|f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h| ≤ c ‖h‖ ^ β`
near `0`. -/
def IsLocalLipAt {d : ℕ} (β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  if β ≤ 1 then
    ∃ c > 0, ∃ δ > 0, ∀ h ∈ Metric.closedBall 0 δ, |f (x₀ + h) - f x₀| ≤ c * ‖h‖ ^ β
  else
    DifferentiableAt ℝ f x₀ ∧
      ∃ c > 0, ∃ δ > 0, ∀ h ∈ Metric.closedBall 0 δ,
        |f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h| ≤ c * ‖h‖ ^ β

/-- Defining equivalence for `IsLocalLipAt`. -/
theorem isLocalLipAt_def {d : ℕ} (β : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocalLipAt β f x₀ ↔
      if β ≤ 1 then
        ∃ c > 0, ∃ δ > 0, ∀ h ∈ Metric.closedBall 0 δ, |f (x₀ + h) - f x₀| ≤ c * ‖h‖ ^ β
      else
        DifferentiableAt ℝ f x₀ ∧
          ∃ c > 0, ∃ δ > 0, ∀ h ∈ Metric.closedBall 0 δ,
            |f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h| ≤ c * ‖h‖ ^ β := Iff.rfl

/-- Characterization of `IsLocalLipAt` when `β ≤ 1`. -/
theorem isLocalLipAt_iff_of_le_one {d : ℕ} {β : ℝ} (hβ : β ≤ 1)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocalLipAt β f x₀ ↔
      ∃ c > 0, ∃ δ > 0, ∀ h ∈ Metric.closedBall 0 δ, |f (x₀ + h) - f x₀| ≤ c * ‖h‖ ^ β := by
  rw [isLocalLipAt_def, ite_eq_left_iff.mpr (fun h ↦ absurd hβ h)]

/-- Characterization of `IsLocalLipAt` when `1 < β`. -/
theorem isLocalLipAt_iff_of_one_lt {d : ℕ} {β : ℝ} (hβ : 1 < β)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocalLipAt β f x₀ ↔
      DifferentiableAt ℝ f x₀ ∧
        ∃ c > 0, ∃ δ > 0, ∀ h ∈ Metric.closedBall 0 δ,
          |f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h| ≤ c * ‖h‖ ^ β := by
  rw [isLocalLipAt_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hβ))]

private lemma isAlphaSmoothAt_of_taylor_rpow {d : ℕ} {α β c δ : ℝ}
    (hαβ : α < β) (hδ : 0 < δ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hloc : LocallyIntegrable f volume) (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hbound : ∀ h ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) δ,
      |f (x₀ + h) - f x₀ - L h| ≤ c * ‖h‖ ^ β) :
    IsAlphaSmoothAt α f x₀ := by
  rw [isAlphaSmoothAt_def]
  refine ⟨hloc, δ, hδ, integrableOn_div_rpow_closedBall_of_le (C := 2 * c)
    (by linarith : -(d : ℝ) < β - (d : ℝ) - α)
    (integrableOn_secondSymmDiff_closedBall hloc x₀ δ)
    (by simp [secondSymmDiff_def]; ring) fun h hh hne ↦ ?_⟩
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
  have hneg : -h ∈ Metric.closedBall 0 δ := by simpa [Metric.mem_closedBall] using hh
  have hsec : |secondSymmDiff f x₀ h| ≤ 2 * c * ‖h‖ ^ β := by
    rw [secondSymmDiff_def, show f (x₀ + h) + f (x₀ - h) - 2 * f x₀ =
        (f (x₀ + h) - f x₀ - L h) + (f (x₀ + (-h)) - f x₀ - L (-h)) by
      rw [map_neg]; simp [sub_eq_add_neg]; ring]
    calc |(f (x₀ + h) - f x₀ - L h) + (f (x₀ + (-h)) - f x₀ - L (-h))|
        ≤ |f (x₀ + h) - f x₀ - L h| + |f (x₀ + (-h)) - f x₀ - L (-h)| := abs_add_le _ _
      _ ≤ c * ‖h‖ ^ β + c * ‖-h‖ ^ β := add_le_add (hbound h hh) (hbound (-h) hneg)
      _ = 2 * c * ‖h‖ ^ β := by rw [norm_neg]; ring
  calc |secondSymmDiff f x₀ h| / ‖h‖ ^ ((d : ℝ) + α)
      ≤ (2 * c * ‖h‖ ^ β) / ‖h‖ ^ ((d : ℝ) + α) := by gcongr
    _ = 2 * c * ‖h‖ ^ (β - (d : ℝ) - α) := by
        rw [mul_div_assoc, rpow_div_rpow hpos]; congr 2; ring

/-- Item (3): for `0 < α < β ≤ 2`, every locally integrable function in `Lip_β(x₀)` belongs to
`IsStrictlyAlphaSmoothAt α f x₀`. -/
theorem IsLocalLipAt.isStrictlyAlphaSmoothAt {d : ℕ} {α β : ℝ}
    (hαβ : α < β) (hβ2 : β ≤ 2)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hloc : LocallyIntegrable f volume) (hlip : IsLocalLipAt β f x₀) :
    IsStrictlyAlphaSmoothAt α f x₀ := by
  by_cases hβ1 : β ≤ 1
  · obtain ⟨c, _, δ, hδ, hlip'⟩ := (isLocalLipAt_iff_of_le_one hβ1 f x₀).mp hlip
    have hα_sm := isAlphaSmoothAt_of_taylor_rpow hαβ hδ hloc 0
      (fun h hh ↦ by simpa using hlip' h hh)
    rw [isStrictlyAlphaSmoothAt_iff_firstDiff]
    refine ⟨hα_sm, δ, hδ, integrableOn_div_rpow_closedBall_of_le (C := c)
      (by linarith : -(d : ℝ) < β + 3 - (d : ℝ) - α)
      ((integrableOn_translate_closedBall hloc x₀ δ).1.sub
        (integrableOn_const (by simp [measure_closedBall_lt_top.ne])))
      (by simp) fun h hh hne ↦ ?_⟩
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    calc |f (x₀ + h) - f x₀| / ‖h‖ ^ ((d : ℝ) + α - 3)
        ≤ (c * ‖h‖ ^ β) / ‖h‖ ^ ((d : ℝ) + α - 3) := by gcongr; exact hlip' h hh
      _ = c * ‖h‖ ^ (β + 3 - (d : ℝ) - α) := by
          rw [mul_div_assoc, rpow_div_rpow hpos]; congr 2; ring
  · push Not at hβ1
    obtain ⟨_, c, _, δ, hδ, hlip'⟩ := (isLocalLipAt_iff_of_one_lt hβ1 f x₀).mp hlip
    set δ' : ℝ := min δ 1
    have hδ' : 0 < δ' := lt_min hδ zero_lt_one
    have hα_sm := isAlphaSmoothAt_of_taylor_rpow hαβ hδ hloc (fderiv ℝ f x₀) hlip'
    rw [isStrictlyAlphaSmoothAt_iff_firstDiff]
    refine ⟨hα_sm, δ', hδ', integrableOn_div_rpow_closedBall_of_le (C := c + ‖fderiv ℝ f x₀‖)
      (by linarith : -(d : ℝ) < 4 - (d : ℝ) - α)
      ((integrableOn_translate_closedBall hloc x₀ δ').1.sub
        (integrableOn_const (by simp [measure_closedBall_lt_top.ne])))
      (by simp) fun h hh hne ↦ ?_⟩
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    have hhδ : h ∈ Metric.closedBall 0 δ := Metric.closedBall_subset_closedBall (min_le_left _ _) hh
    have hh1 : ‖h‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        Metric.closedBall_subset_closedBall (min_le_right δ 1) hh
    have hpow_le : ‖h‖ ^ β ≤ ‖h‖ := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hpos hh1 hβ1.le
    have hdiff_le : |f (x₀ + h) - f x₀| ≤ (c + ‖fderiv ℝ f x₀‖) * ‖h‖ := by
      calc |f (x₀ + h) - f x₀|
          = |(f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h) + fderiv ℝ f x₀ h| := by ring_nf
        _ ≤ |f (x₀ + h) - f x₀ - fderiv ℝ f x₀ h| + |fderiv ℝ f x₀ h| := abs_add_le _ _
        _ ≤ c * ‖h‖ ^ β + ‖fderiv ℝ f x₀‖ * ‖h‖ :=
            add_le_add (hlip' h hhδ) (by simpa using (fderiv ℝ f x₀).le_opNorm h)
        _ ≤ c * ‖h‖ + ‖fderiv ℝ f x₀‖ * ‖h‖ := by gcongr
        _ = (c + ‖fderiv ℝ f x₀‖) * ‖h‖ := by ring
    calc |f (x₀ + h) - f x₀| / ‖h‖ ^ ((d : ℝ) + α - 3)
        ≤ ((c + ‖fderiv ℝ f x₀‖) * ‖h‖) / ‖h‖ ^ ((d : ℝ) + α - 3) := by gcongr
      _ = (c + ‖fderiv ℝ f x₀‖) * ‖h‖ ^ (4 - (d : ℝ) - α) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hpos.le]; congr 1
          conv_lhs => arg 1; rw [← Real.rpow_one ‖h‖]
          rw [rpow_mul_rpow hpos]; congr 1; ring

private lemma isLocalLipAt_of_bound {d : ℕ} {α : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h0 : f x₀ = 0) (hbdd : ∀ h : EuclideanSpace ℝ (Fin d), |f (x₀ + h)| ≤ ‖h‖ ^ α) :
    IsLocalLipAt α f x₀ := by
  by_cases hα1 : α ≤ 1
  · rw [isLocalLipAt_iff_of_le_one hα1]
    exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h _ ↦ by simpa [h0] using hbdd h⟩
  · push Not at hα1
    rw [isLocalLipAt_iff_of_one_lt hα1]
    have hfd := hasFDerivAt_zero_of_norm_rpow_le hα1 h0 hbdd
    refine ⟨hfd.differentiableAt, 1, zero_lt_one, 1, zero_lt_one, fun h _ ↦ ?_⟩
    rw [hfd.fderiv]; simpa [h0] using hbdd h

/-- Item (4a): for `d ≥ 1` and `α ∈ (0, 2)`, `f(x) = ‖x - x₀‖ ^ α` satisfies
`IsLocalLipAt α f x₀` yet fails `IsAlphaSmoothAt α f x₀`. -/
theorem isLocalLipAt_norm_rpow_and_not_isAlphaSmoothAt {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsLocalLipAt α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖ ^ α) x₀ ∧
      ¬ IsAlphaSmoothAt α (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - x₀‖ ^ α) x₀ := by
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ‖x - x₀‖ ^ α
  have hf0 : f x₀ = 0 := by simp [f, Real.zero_rpow hα0.ne']
  refine ⟨isLocalLipAt_of_bound hf0
    (fun h ↦ by simp [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]), fun hsm ↦ ?_⟩
  have h1 := (isAlphaSmoothAt_iff_forall_pos.mp hsm).2 1 zero_lt_one
  have hnorm_int : IntegrableOn (fun h : EuclideanSpace ℝ (Fin d) ↦ ‖h‖ ^ (-(d : ℝ)))
      (Metric.closedBall 0 1) volume := by
    refine (h1.const_mul (1 / 2 : ℝ)).congr ?_
    filter_upwards [ae_restrict_of_ae (ae_ne_zero_volume hd)] with h hne
    have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
    simp only [secondSymmDiff_def, f, add_sub_cancel_left,
      sub_sub_cancel_left, norm_neg, hf0, mul_zero, sub_zero]
    rw [show (‖h‖ ^ α + ‖h‖ ^ α) / ‖h‖ ^ ((d : ℝ) + α) =
        2 * (‖h‖ ^ α / ‖h‖ ^ ((d : ℝ) + α)) by ring,
      rpow_div_rpow hpos, ← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
    congr 1; ring
  exact not_integrableOn_norm_rpow_closedBall hd le_rfl zero_lt_one hnorm_int

/-- Item (4b): for `d ≥ 1` and `α ∈ (0, 2)`,
`g(x) = Real.sign (⟪x - x₀, e₁⟫) * ‖x - x₀‖ ^ α` satisfies both `IsLocalLipAt α g x₀` and
`IsStrictlyAlphaSmoothAt α g x₀`. -/
theorem isLocalLipAt_and_isStrictlyAlphaSmoothAt_odd_norm_rpow {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (x₀ : EuclideanSpace ℝ (Fin d)) :
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
      Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) * ‖x - x₀‖ ^ α
    IsLocalLipAt α g x₀ ∧ IsStrictlyAlphaSmoothAt α g x₀ := by
  intro g
  have hg0 : g x₀ = 0 := by simp [g]
  have hgbdd : ∀ h : EuclideanSpace ℝ (Fin d), |g (x₀ + h)| ≤ ‖h‖ ^ α := fun h ↦ by
    simp only [g, add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg h) _) (abs_realSign_le_one _)
  refine ⟨isLocalLipAt_of_bound hg0 hgbdd, ?_⟩
  have hfin : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < α := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hmeas : Measurable g :=
    (measurable_realSign.comp
      ((continuous_id.sub continuous_const).inner continuous_const).measurable).mul
      ((continuous_norm.comp (continuous_id.sub continuous_const)).measurable.pow_const α)
  have hloc : LocallyIntegrable g volume := by
    refine (TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin d))
      (mu := volume) hfin x₀).mono hmeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    have := hgbdd (x - x₀); rwa [add_sub_cancel, norm_sub_rev] at this
  have hodd : ∀ h : EuclideanSpace ℝ (Fin d), g (x₀ - h) = -g (x₀ + h) := fun h ↦ by
    simp [g, sub_sub_cancel_left, Real.sign_neg]
  rw [isStrictlyAlphaSmoothAt_iff_firstDiff]
  refine ⟨isAlphaSmoothAt_of_odd_about hloc hg0 hodd, 1, zero_lt_one,
    integrableOn_div_rpow_closedBall_of_le (C := 1) (by linarith : -(d : ℝ) < 3 - (d : ℝ))
      ((integrableOn_translate_closedBall hloc x₀ 1).1.sub
        (integrableOn_const (by simp [measure_closedBall_lt_top.ne])))
      (by simp) fun h _ hne ↦ ?_⟩
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hne
  rw [hg0, sub_zero, one_mul]
  calc |g (x₀ + h)| / ‖h‖ ^ ((d : ℝ) + α - 3)
      ≤ ‖h‖ ^ α / ‖h‖ ^ ((d : ℝ) + α - 3) := by gcongr; exact hgbdd h
    _ = ‖h‖ ^ (3 - (d : ℝ)) := by rw [rpow_div_rpow hpos]; congr 1; ring

end LocalLip

/-! ### Part 6: Items (5) and (6) — fractional Laplacian vs. Hermite counterexamples -/

section FractionalPowerExamples

/-- Standard Euclidean heat kernel `W_t(x - y)` on `EuclideanSpace ℝ (Fin d)`. -/
def stdHeatKernel (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.heatKernel t (x - y)

/-- Defining formula for `stdHeatKernel`. -/
theorem stdHeatKernel_def (d : ℕ) (t : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    stdHeatKernel d t x y = TauCeti.heatKernel t (x - y) := by rfl

/-- Compactly supported radial cutoff of `‖x - x₀‖ ^ α` on `Metric.closedBall x₀ 1`. -/
def cutoffNormRpowExample (d : ℕ) (α : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator (Metric.closedBall x₀ 1) 1 x * ‖x - x₀‖ ^ α

/-- Defining formula for `cutoffNormRpowExample`. -/
theorem cutoffNormRpowExample_def (d : ℕ) (α : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    cutoffNormRpowExample d α x₀ x =
      Set.indicator (Metric.closedBall x₀ 1) 1 x * ‖x - x₀‖ ^ α := by rfl

/-- Compactly supported radial cutoff of `Real.sign (⟪x - x₀, e₁⟫) * ‖x - x₀‖ ^ α` on
`Metric.closedBall x₀ 1`. -/
def cutoffOddNormRpowExample (d : ℕ) (α : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if hd : 1 ≤ d then
    Set.indicator (Metric.closedBall x₀ 1) 1 x *
      (Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) * ‖x - x₀‖ ^ α)
  else 0

/-- Defining formula for `cutoffOddNormRpowExample`. -/
theorem cutoffOddNormRpowExample_def (d : ℕ) (α : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    cutoffOddNormRpowExample d α x₀ x =
      if hd : 1 ≤ d then
        Set.indicator (Metric.closedBall x₀ 1) 1 x *
          (Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) * ‖x - x₀‖ ^ α)
      else 0 := by rfl

/-- Compactly supported singular odd example `g_sing` (`\eqref{gx}` multiplied by the indicator of
`Metric.closedBall x₀ 1`). -/
def cutoffSingularOddExample (d : ℕ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Set.indicator (Metric.closedBall x₀ 1) 1 x * oddRadialExample d γ x₀ x

/-- Defining formula for `cutoffSingularOddExample`. -/
theorem cutoffSingularOddExample_def (d : ℕ) (γ : ℝ) (x₀ x : EuclideanSpace ℝ (Fin d)) :
    cutoffSingularOddExample d γ x₀ x =
      Set.indicator (Metric.closedBall x₀ 1) 1 x * oddRadialExample d γ x₀ x := by rfl

/-- Item (5a): for `d ≥ 1` and `α ∈ (0, 2)`, the compactly supported `Lip_α(x₀)` function
`f_cut = cutoffNormRpowExample d α x₀` fails `IsFractionalAdmissible (stdHeatKernel d) (α / 2)`
at `x₀` (corresponding to `(-Δ)^{α/2} f_cut(x₀) = -∞`). -/
theorem not_isFractionalAdmissible_stdHeatKernel_cutoffNormRpow {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα0 : 0 < α) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ¬ IsFractionalAdmissible (stdHeatKernel d) (α / 2) (cutoffNormRpowExample d α x₀) x₀ := by
  have hf0 : cutoffNormRpowExample d α x₀ x₀ = 0 := by
    simp [cutoffNormRpowExample_def, Real.zero_rpow hα0.ne']
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have hvol_pos : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨Metric.measure_ball_pos volume 0 zero_lt_one, measure_ball_lt_top⟩
  set V₀ : ℝ := (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
    ((d : ℝ) + α)
  set c₀ : ℝ := (4 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4) * V₀
  have hc₀ : 0 < c₀ := by
    have : 0 < (4 * Real.pi) ^ (-(d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have : (0 : ℝ) < d := by positivity
    positivity
  intro hadm
  refine not_integrableOn_Ioo_of_rpow_neg_one_le zero_lt_one hc₀ (fun s hs ↦ ?_)
    (((isFractionalAdmissible_def _ _ _ _).mp hadm).mono_set Set.Ioo_subset_Ioi_self)
  have hs0 : 0 < s := hs.1
  rw [hf0, sub_zero, heatSemigroup_def]
  have hshift : (∫ y : EuclideanSpace ℝ (Fin d),
        stdHeatKernel d s x₀ y * cutoffNormRpowExample d α x₀ y) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        TauCeti.heatKernel s z * ‖z‖ ^ α := by
    have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
          stdHeatKernel d s x₀ y * cutoffNormRpowExample d α x₀ y) =
        fun y ↦ Set.indicator (Metric.closedBall x₀ 1) 1 y *
          (TauCeti.heatKernel s (x₀ - y) * ‖y - x₀‖ ^ α) := by
      ext y; simp only [stdHeatKernel_def, cutoffNormRpowExample_def]; ring
    rw [hrew, integral_indicator_closedBall_add]
    exact setIntegral_congr_fun measurableSet_closedBall fun z _ ↦ by simp [TauCeti.heatKernel_neg]
  have hsub_set : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt s) ⊆
      Metric.closedBall 0 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hz.le.trans (Real.sqrt_le_one.mpr hs.2.le)
  have hint_cb : IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.heatKernel s z * ‖z‖ ^ α) (Metric.closedBall 0 1) volume := by
    have hdom := (integrableOn_norm_rpow_closedBall (d := d) (by linarith : -(d : ℝ) < α)
      1).const_mul ((4 * Real.pi * s) ^ (-(d : ℝ) / 2))
    have hcont : Continuous (TauCeti.heatKernel (E := EuclideanSpace ℝ (Fin d)) s) :=
      (TauCeti.contDiff_heatKernel (E := EuclideanSpace ℝ (Fin d)) (k := 2) s).continuous
    refine hdom.mono'
      ((hcont.measurable.mul (continuous_norm.measurable.pow_const α)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z _
    rw [Real.norm_of_nonneg (mul_nonneg (TauCeti.heatKernel_pos hs0 z).le
      (Real.rpow_nonneg (norm_nonneg z) _))]
    have hkle := TauCeti.heatKernel_le hs0 z; rw [finrank_euclideanSpace_fin] at hkle
    exact mul_le_mul_of_nonneg_right hkle (Real.rpow_nonneg (norm_nonneg z) _)
  set K_s : ℝ := (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-1 / 4)
  have hint_ball_low : K_s * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt s),
        ‖z‖ ^ α ≤
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt s),
        TauCeti.heatKernel s z * ‖z‖ ^ α := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      ((TauCeti.integrableOn_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d)) (mu := volume)
        (by rw [finrank_euclideanSpace_fin]; linarith : -(Module.finrank ℝ _ : ℝ) < α)).const_mul
        K_s)
      (hint_cb.mono_set hsub_set) measurableSet_ball fun z hz ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hz2 : ‖z‖ ^ 2 < s := by
      nlinarith [norm_nonneg z, Real.sqrt_nonneg s, Real.mul_self_sqrt hs0.le]
    have hexp_ge : Real.exp (-1 / 4) ≤ Real.exp (-‖z‖ ^ 2 / (4 * s)) :=
      Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
    have hhk : K_s ≤ TauCeti.heatKernel s z := by
      rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
      exact mul_le_mul_of_nonneg_left hexp_ge (Real.rpow_nonneg (by positivity) _)
    exact mul_le_mul_of_nonneg_right hhk (Real.rpow_nonneg (norm_nonneg z) _)
  have hball_val := TauCeti.integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin d))
    (mu := volume) (by rw [finrank_euclideanSpace_fin]; linarith : -(Module.finrank ℝ _ : ℝ) < α)
    (Real.sqrt_nonneg s)
  rw [finrank_euclideanSpace_fin] at hball_val
  have hs_combine : (4 * Real.pi * s) ^ (-(d : ℝ) / 2) * (Real.sqrt s) ^ ((d : ℝ) + α) =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (α / 2) := by
    rw [Real.mul_rpow (by positivity) hs0.le, Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le,
      mul_assoc, rpow_mul_rpow hs0]
    congr 2; ring
  have hc₀_eq : c₀ * s ^ (α / 2) =
      K_s * ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt s), ‖z‖ ^ α := by
    rw [hball_val]
    calc c₀ * s ^ (α / 2)
        = ((4 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (α / 2)) * Real.exp (-1 / 4) * V₀ := by
          simp only [c₀]; ring
      _ = ((4 * Real.pi * s) ^ (-(d : ℝ) / 2) * (Real.sqrt s) ^ ((d : ℝ) + α)) *
            Real.exp (-1 / 4) * V₀ := by rw [hs_combine]
      _ = K_s * ((d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ((Real.sqrt s) ^ ((d : ℝ) + α) / ((d : ℝ) + α))) := by
          simp only [K_s, V₀]; ring
  have hge_s : c₀ * s ^ (α / 2) ≤
      ∫ y : EuclideanSpace ℝ (Fin d),
        stdHeatKernel d s x₀ y * cutoffNormRpowExample d α x₀ y := by
    rw [hshift, hc₀_eq]
    exact hint_ball_low.trans (setIntegral_mono_set hint_cb
      (ae_restrict_of_forall_mem measurableSet_closedBall fun z _ ↦
        mul_nonneg (TauCeti.heatKernel_pos hs0 z).le (Real.rpow_nonneg (norm_nonneg z) _))
      hsub_set.eventuallySubset)
  calc c₀ * s ^ (-1 : ℝ) = (c₀ * s ^ (α / 2)) / s ^ (1 + α / 2) := by
        rw [mul_div_assoc, rpow_div_rpow hs0]; congr 2; ring
    _ ≤ (∫ y, stdHeatKernel d s x₀ y * cutoffNormRpowExample d α x₀ y) / s ^ (1 + α / 2) := by
        gcongr

private lemma isFractionalAdmissible_and_fractionalPower_eq_zero_stdHeatKernel_of_odd {d : ℕ}
    {α : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hf0 : f x₀ = 0) (hodd : ∀ h, f (x₀ - h) = -f (x₀ + h)) :
    IsFractionalAdmissible (stdHeatKernel d) (α / 2) f x₀ ∧
      fractionalPower (stdHeatKernel d) (α / 2) f x₀ = 0 := by
  have hsemi : ∀ s : ℝ, heatSemigroup (stdHeatKernel d) s f x₀ = 0 := by
    intro s; rw [heatSemigroup_def]
    have hmp := measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin d))) x₀
    have hshift : (∫ y : EuclideanSpace ℝ (Fin d), stdHeatKernel d s x₀ y * f y) =
        ∫ z : EuclideanSpace ℝ (Fin d), TauCeti.heatKernel s z * f (x₀ + z) := by
      have h := hmp.integral_comp (MeasurableEquiv.addLeft x₀).measurableEmbedding
        (fun y ↦ stdHeatKernel d s x₀ y * f y)
      rw [← h]; congr 1 with z; simp [stdHeatKernel_def, TauCeti.heatKernel_neg]
    rw [hshift]
    refine setIntegral_odd_about_eq_zero fun z ↦ ?_
    rw [TauCeti.heatKernel_neg, ← sub_eq_add_neg, hodd z]; ring
  refine ⟨?_, ?_⟩
  · rw [isFractionalAdmissible_def]
    exact IntegrableOn.congr_fun integrableOn_zero
      (fun s _ ↦ by simp [hsemi s, hf0]) measurableSet_Ioi
  · rw [fractionalPower_def]
    have hzero : ∫ s in Set.Ioi (0 : ℝ),
        (heatSemigroup (stdHeatKernel d) s f x₀ - f x₀) / s ^ (1 + α / 2) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ by simp [hsemi s, hf0]
    rw [hzero, mul_zero]

/-- Item (5b): for `d ≥ 1` and `α ∈ (0, 2)`, the compactly supported `Lip_α(x₀)` function
`g_cut = cutoffOddNormRpowExample d α x₀` satisfies
`IsFractionalAdmissible (stdHeatKernel d) (α / 2) g_cut x₀` and
`fractionalPower (stdHeatKernel d) (α / 2) g_cut x₀ = 0`. -/
theorem isFractionalAdmissible_and_fractionalPower_eq_zero_stdHeatKernel_cutoffOddNormRpow
    {d : ℕ} (hd : 1 ≤ d) {α : ℝ} (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFractionalAdmissible (stdHeatKernel d) (α / 2) (cutoffOddNormRpowExample d α x₀) x₀ ∧
      fractionalPower (stdHeatKernel d) (α / 2) (cutoffOddNormRpowExample d α x₀) x₀ = 0 := by
  have hg0 : cutoffOddNormRpowExample d α x₀ x₀ = 0 := by
    simp [cutoffOddNormRpowExample_def, hd]
  have hg_odd : ∀ h : EuclideanSpace ℝ (Fin d),
      cutoffOddNormRpowExample d α x₀ (x₀ - h) = -cutoffOddNormRpowExample d α x₀ (x₀ + h) := by
    intro h
    simp only [cutoffOddNormRpowExample_def, hd, ↓reduceDIte]
    exact indicator_closedBall_mul_odd x₀ (f := fun x ↦
      Real.sign (inner ℝ (x - x₀) (EuclideanSpace.single ⟨0, hd⟩ 1)) * ‖x - x₀‖ ^ α)
      (fun k ↦ by simp [sub_sub_cancel_left, Real.sign_neg]) h
  exact isFractionalAdmissible_and_fractionalPower_eq_zero_stdHeatKernel_of_odd hg0 hg_odd

private lemma cosh_le_two_of_Icc_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : Real.cosh t ≤ 2 := by
  have hc1 : Real.cosh 1 ≤ 2 := by
    rw [Real.cosh_eq]
    have he1 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have he2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith
  exact (Real.cosh_le_cosh.mpr (by rw [abs_of_nonneg ht0, abs_one]; exact ht1)).trans hc1

private lemma half_mul_le_tanh_of_Ioo_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t / 2 ≤ Real.tanh t := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.sinh u - u) (Real.cosh s - 1) s := fun s ↦
    (Real.hasDerivAt_sinh s).fun_sub (hasDerivAt_id s)
  have hm : MonotoneOn (fun s ↦ Real.sinh s - s) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s _ ↦ ?_
    rw [(hderiv s).deriv]; linarith [Real.one_le_cosh s]
  have hsinh_ge : t ≤ Real.sinh t := by
    have := hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0.le) ht0.le
    simp only [Real.sinh_zero, sub_zero] at this; linarith
  have hcosh_le := cosh_le_two_of_Icc_one ht0.le ht1.le
  rw [Real.tanh_eq_sinh_div_cosh, div_le_div_iff₀ (by norm_num) (Real.cosh_pos t)]; nlinarith

private lemma sinh_le_two_mul_of_Ioo_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Real.sinh t ≤ 2 * t := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u ↦ 2 * u - Real.sinh u) (2 - Real.cosh s) s := fun s ↦ by
    simpa using ((hasDerivAt_id s).const_mul 2).fun_sub (Real.hasDerivAt_sinh s)
  have hm : MonotoneOn (fun u ↦ 2 * u - Real.sinh u) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((continuous_const.mul continuous_id).sub Real.continuous_sinh).continuousOn
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc (0 : ℝ) 1 := interior_subset hs
    rw [(hderiv s).deriv]; linarith [cosh_le_two_of_Icc_one hs'.1 hs'.2]
  have h0 := hm ⟨le_rfl, zero_le_one⟩ ⟨ht0.le, ht1.le⟩ ht0.le
  simp only [mul_zero, Real.sinh_zero, sub_zero] at h0; linarith

private lemma hermiteWeight_le_on_closedBall {d : ℕ} (m : ℝ) {α : ℝ} (hα0 : 0 < α)
    {x₀ y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall x₀ 1) :
    hermiteWeight d m (α / 2) y ≤ max 1 ((2 + ‖x₀‖) ^ |((d : ℝ) + m) / 2|) := by
  rw [hermiteWeight_def]
  have hlog1 : 1 ≤ Real.log (Real.exp 1 + ‖y‖) := one_le_log_exp_add_norm y
  have hlog_pos : 0 < Real.log (Real.exp 1 + ‖y‖) := lt_of_lt_of_le zero_lt_one hlog1
  have hexp1 : Real.exp (-(‖y‖ ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
  split_ifs
  · exact ((div_le_one (Real.rpow_pos_of_pos hlog_pos _)).mpr
      (hexp1.trans (Real.one_le_rpow hlog1 (by linarith)))).trans (le_max_left _ _)
  · have h1y : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
    have h1y_ub : 1 + ‖y‖ ≤ 2 + ‖x₀‖ := by
      have hy_dist : ‖y - x₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
      linarith [norm_le_insert' y x₀]
    have hpow_ge : (2 + ‖x₀‖) ^ (-|((d : ℝ) + m) / 2|) ≤ (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) :=
      (Real.rpow_le_rpow_of_nonpos (by linarith) h1y_ub (neg_nonpos.mpr (abs_nonneg _))).trans
        (Real.rpow_le_rpow_of_exponent_le h1y (neg_abs_le _))
    have hlog_ge : 1 ≤ (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + α / 2) :=
      Real.one_le_rpow hlog1 (by linarith)
    have hden_pos : 0 < (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
        (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + α / 2) := by positivity
    rw [div_le_iff₀ hden_pos]
    calc Real.exp (-(‖y‖ ^ 2 / 2)) ≤ 1 := hexp1
      _ = (2 + ‖x₀‖) ^ |((d : ℝ) + m) / 2| * (2 + ‖x₀‖) ^ (-|((d : ℝ) + m) / 2|) := by
          rw [rpow_mul_rpow (by positivity), add_neg_cancel, Real.rpow_zero]
      _ ≤ max 1 ((2 + ‖x₀‖) ^ |((d : ℝ) + m) / 2|) * ((1 + ‖y‖) ^ (((d : ℝ) + m) / 2) *
            (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + α / 2)) := by
          have hprod_ge : (2 + ‖x₀‖) ^ (-|((d : ℝ) + m) / 2|) ≤
              (1 + ‖y‖) ^ (((d : ℝ) + m) / 2) * (Real.log (Real.exp 1 + ‖y‖)) ^ (1 + α / 2) := by
            simpa using mul_le_mul hpow_ge hlog_ge zero_le_one (Real.rpow_nonneg (by linarith) _)
          exact mul_le_mul (le_max_right _ _) hprod_ge (Real.rpow_nonneg (by positivity) _)
            (by positivity)

private lemma hermiteHeatKernel_diff_nonneg_of_inner_pos {d : ℕ} (m : ℝ) {s : ℝ} (hs0 : 0 < s)
    {x₀ z : EuclideanSpace ℝ (Fin d)} (hz : 0 < inner ℝ z x₀) :
    0 ≤ hermiteHeatKernel d m s x₀ (x₀ - z) - hermiteHeatKernel d m s x₀ (x₀ + z) := by
  rw [hermiteHeatKernel_def, hermiteHeatKernel_def]
  have hnp : ‖x₀ - (x₀ - z)‖ ^ 2 = ‖z‖ ^ 2 := by simp
  have hnm : ‖x₀ - (x₀ + z)‖ ^ 2 = ‖z‖ ^ 2 := by simp
  rw [hnp, hnm, inner_sub_right, inner_add_right, ← sub_div]
  have hsh : 0 < Real.sinh (2 * s) := hermiteSinh_pos (by linarith)
  refine div_nonneg ?_ (Real.rpow_pos_of_pos (mul_pos (by positivity) hsh) _).le
  rw [← mul_sub_left_distrib]
  refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
  have hth : 0 < Real.tanh s := hermiteTanh_pos hs0
  have hip_pos : 0 < inner ℝ x₀ z := by rw [real_inner_comm]; exact hz
  nlinarith

private lemma hermiteHeatKernel_diff_div_rpow_lower {d : ℕ} (m α : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_inner : inner ℝ x₀ x₀ = 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    {z : EuclideanSpace ℝ (Fin d)} (hz_lt : ‖z‖ < Real.sqrt s) (hz_pos_ip : 0 < inner ℝ z x₀) :
    ((Real.exp (-|m|) * Real.exp (-3 / 2) * (1 / 2) / (8 * Real.pi) ^ ((d : ℝ) / 2)) *
        s ^ (1 - (d : ℝ) / 2)) * (inner ℝ z x₀ / ‖z‖ ^ (3 - α)) ≤
      (hermiteHeatKernel d m s x₀ (x₀ - z) - hermiteHeatKernel d m s x₀ (x₀ + z)) /
        ‖z‖ ^ (3 - α) := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz_pos_ip
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have hz2 : ‖z‖ ^ 2 < s := by nlinarith [hz_pos, Real.sqrt_nonneg s, Real.mul_self_sqrt hs0.le]
  have hip_pos : 0 < inner ℝ x₀ z := by rw [real_inner_comm]; exact hz_pos_ip
  have hth_s : s / 2 ≤ Real.tanh s := half_mul_le_tanh_of_Ioo_one hs0 (by linarith)
  have hth_2s : s ≤ Real.tanh (2 * s) := by
    have := half_mul_le_tanh_of_Ioo_one (by linarith : 0 < 2 * s) (by linarith : 2 * s < 1)
    linarith
  have hsh_2s : Real.sinh (2 * s) ≤ 4 * s := by
    have := sinh_le_two_mul_of_Ioo_one (by linarith : 0 < 2 * s) (by linarith : 2 * s < 1)
    linarith
  have hsh_pos : 0 < Real.sinh (2 * s) := hermiteSinh_pos (by linarith)
  have hexp_m : Real.exp (-|m|) ≤ Real.exp (-(s * m)) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : |s * m| ≤ |m| := by
      rw [abs_mul, abs_of_pos hs0]; exact mul_le_of_le_one_left (abs_nonneg m) (by linarith)
    linarith [le_abs_self (s * m)]
  have hexp_q : Real.exp (-3 / 2) ≤
      Real.exp (-(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) - Real.tanh s * inner ℝ x₀ x₀) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : ‖z‖ ^ 2 / (2 * Real.tanh (2 * s)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    have h2 : Real.tanh s * inner ℝ x₀ x₀ ≤ 1 := by
      rw [hx₀_inner, mul_one]; exact (hermiteTanh_lt_one s).le
    linarith
  have hden_le : (2 * Real.pi * Real.sinh (2 * s)) ^ ((d : ℝ) / 2) ≤
      (8 * Real.pi) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2) :=
    (Real.rpow_le_rpow (by positivity) (by nlinarith [Real.pi_pos]) (by positivity)).trans_eq
      (Real.mul_rpow (by positivity) hs0.le)
  set u : ℝ := Real.tanh s * inner ℝ x₀ z
  have hu_ge : (1 / 2 : ℝ) * (s * inner ℝ x₀ z) ≤ u := by dsimp only [u]; nlinarith
  have hsinh_exp : u ≤ Real.exp u - Real.exp (-u) := by
    have h1 := Real.add_one_le_exp u
    have h2 : Real.exp (-u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [mul_pos (hermiteTanh_pos hs0) hip_pos])
    linarith
  set C₀ : ℝ := Real.exp (-|m|) * Real.exp (-3 / 2) * (1 / 2)
  set E_base : ℝ := Real.exp (-(s * m)) *
    Real.exp (-(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) - Real.tanh s * inner ℝ x₀ x₀)
  have hnum_ge : C₀ * (s * inner ℝ x₀ z) ≤ E_base * (Real.exp u - Real.exp (-u)) := by
    calc C₀ * (s * inner ℝ x₀ z)
        = (Real.exp (-|m|) * Real.exp (-3 / 2)) * ((1 / 2) * (s * inner ℝ x₀ z)) := by
          dsimp only [C₀]; ring
      _ ≤ E_base * (Real.exp u - Real.exp (-u)) := by
          have := hu_ge.trans hsinh_exp; dsimp only [E_base]; gcongr
  rw [hermiteHeatKernel_def, hermiteHeatKernel_def]
  have hnp : ‖x₀ - (x₀ - z)‖ ^ 2 = ‖z‖ ^ 2 := by simp
  have hnm : ‖x₀ - (x₀ + z)‖ ^ 2 = ‖z‖ ^ 2 := by simp
  rw [hnp, hnm, inner_sub_right, inner_add_right, ← sub_div]
  have hfact : Real.exp (-(s * m)) *
        Real.exp (-(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) -
          Real.tanh s * (inner ℝ x₀ x₀ - inner ℝ x₀ z)) -
      Real.exp (-(s * m)) *
        Real.exp (-(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) -
          Real.tanh s * (inner ℝ x₀ x₀ + inner ℝ x₀ z)) =
      E_base * (Real.exp u - Real.exp (-u)) := by
    have ha1 : -(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) -
          Real.tanh s * (inner ℝ x₀ x₀ - inner ℝ x₀ z) =
        (-(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) - Real.tanh s * inner ℝ x₀ x₀) + u := by
      dsimp only [u]; ring
    have ha2 : -(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) -
          Real.tanh s * (inner ℝ x₀ x₀ + inner ℝ x₀ z) =
        (-(‖z‖ ^ 2 / (2 * Real.tanh (2 * s))) - Real.tanh s * inner ℝ x₀ x₀) + (-u) := by
      dsimp only [u]; ring
    rw [ha1, ha2, Real.exp_add, Real.exp_add]; dsimp only [E_base]; ring
  rw [hfact]
  have hk_ge : (C₀ / (8 * Real.pi) ^ ((d : ℝ) / 2)) * s ^ (1 - (d : ℝ) / 2) * inner ℝ z x₀ ≤
      E_base * (Real.exp u - Real.exp (-u)) /
        (2 * Real.pi * Real.sinh (2 * s)) ^ ((d : ℝ) / 2) := by
    have hden_pos : 0 < (2 * Real.pi * Real.sinh (2 * s)) ^ ((d : ℝ) / 2) :=
      Real.rpow_pos_of_pos (mul_pos (by positivity) hsh_pos) _
    have hdiv_ge : (C₀ * (s * inner ℝ x₀ z)) / ((8 * Real.pi) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)) ≤
        (C₀ * (s * inner ℝ x₀ z)) / (2 * Real.pi * Real.sinh (2 * s)) ^ ((d : ℝ) / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by positivity) (mul_nonneg hs0.le hip_pos.le))
        hden_pos hden_le
    refine le_trans ?_ (hdiv_ge.trans (div_le_div_of_nonneg_right hnum_ge hden_pos.le))
    rw [real_inner_comm]
    have hsp : s ^ (1 - (d : ℝ) / 2) = s * (s ^ ((d : ℝ) / 2))⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hs0, Real.rpow_one, Real.rpow_neg hs0.le]
    rw [hsp, div_eq_mul_inv _ ((8 * Real.pi) ^ ((d : ℝ) / 2) * s ^ ((d : ℝ) / 2)),
      mul_inv, div_eq_mul_inv]
    ring_nf; exact le_rfl
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hk_ge (Real.rpow_nonneg hz_pos.le (3 - α))

private lemma integral_halfBall_inner_div_rpow_pos_and_scale {d : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα0 : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀_norm : ‖x₀‖ = 1) (hx₀_inner : inner ℝ x₀ x₀ = 1) :
    let E₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1 ∩ {w | 0 < inner ℝ w x₀}
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ inner ℝ w x₀ / ‖w‖ ^ (3 - α)
    IntegrableOn ψ E₁ volume ∧ 0 < ∫ w in E₁, ψ w ∧
      ∀ {s : ℝ}, 0 < s →
        ∫ z in Metric.ball 0 (Real.sqrt s) ∩ {z | 0 < inner ℝ z x₀}, ψ z =
          s ^ ((d : ℝ) / 2 + α / 2 - 1) * ∫ w in E₁, ψ w := by
  intro E₁ ψ
  have hE₁_meas : MeasurableSet E₁ := measurableSet_ball.inter
    (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
  have hψ_meas : Measurable ψ :=
    (continuous_id.inner continuous_const).measurable.div (continuous_norm.measurable.pow_const _)
  have hψ_int_ball : IntegrableOn (fun w : EuclideanSpace ℝ (Fin d) ↦ |ψ w|)
      (Metric.ball 0 1) volume := by
    have hexp : -(d : ℝ) < α - 2 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    refine ((integrableOn_norm_rpow_closedBall (d := d) hexp 1).mono_set
      Metric.ball_subset_closedBall).mono'
      (continuous_abs.measurable.comp hψ_meas).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with w _
    rcases eq_or_ne w 0 with rfl | hne
    · simp [ψ, Real.rpow_nonneg le_rfl]
    · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hne
      rw [Real.norm_eq_abs, abs_abs]; dsimp only [ψ]
      rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hpos _)]
      have hinner_le : |inner ℝ w x₀| ≤ ‖w‖ := by
        simpa [hx₀_norm] using abs_real_inner_le_norm w x₀
      calc |inner ℝ w x₀| / ‖w‖ ^ (3 - α) ≤ ‖w‖ / ‖w‖ ^ (3 - α) := by gcongr
        _ = ‖w‖ ^ (α - 2) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le]
            conv_lhs => arg 1; rw [← Real.rpow_one ‖w‖]
            rw [rpow_mul_rpow hpos]; congr 1; ring
  have hψ_int_E₁ : IntegrableOn ψ E₁ volume :=
    (hψ_int_ball.mono_set Set.inter_subset_left).mono' hψ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun w ↦ by rw [Real.norm_eq_abs])
  refine ⟨hψ_int_E₁, ?_, ?_⟩
  · rw [setIntegral_pos_iff_support_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem hE₁_meas] with w hw
          exact div_nonneg hw.2.le (Real.rpow_nonneg (norm_nonneg w) _)) hψ_int_E₁]
    have hsub : Function.support ψ ∩ E₁ = E₁ := by
      ext w; simp only [Function.mem_support, Set.mem_inter_iff, E₁, Set.mem_ofPred_eq,
        and_iff_right_iff_imp]
      rintro ⟨_, hw_pos⟩
      have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_pos
      exact (div_pos hw_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hw_ne) _)).ne'
    have hopen : IsOpen (Function.support ψ ∩ E₁) := by
      rw [hsub]
      exact Metric.isOpen_ball.inter
        (isOpen_lt continuous_const (continuous_id.inner continuous_const))
    refine hopen.measure_pos volume ⟨(1 / 2 : ℝ) • x₀, ?_⟩
    simp only [Function.mem_support, Set.mem_inter_iff, E₁, Metric.mem_ball, dist_zero_right,
      Set.mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      hx₀_norm, mul_one, inner_smul_left, hx₀_inner]
    refine ⟨?_, ⟨by norm_num, by norm_num⟩⟩
    dsimp only [ψ]
    simp only [inner_smul_left, hx₀_inner, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hx₀_norm, mul_one]
    exact (div_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  · intro s hs0
    set E_s : Set (EuclideanSpace ℝ (Fin d)) :=
      Metric.ball 0 (Real.sqrt s) ∩ {z | 0 < inner ℝ z x₀}
    have hsr : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs0
    have hsmul_set : (Real.sqrt s) • E₁ = E_s := by
      ext z; simp only [Set.mem_smul_set, E₁, E_s, Set.mem_inter_iff, Metric.mem_ball,
        dist_zero_right, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
        rw [norm_smul, Real.norm_of_nonneg hsr.le, inner_smul_left]
        exact ⟨by nlinarith, mul_pos hsr hw2⟩
      · rintro ⟨hz1, hz2⟩
        refine ⟨(Real.sqrt s)⁻¹ • z, ⟨?_, ?_⟩, smul_inv_smul₀ hsr.ne' z⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsr.le), inv_mul_lt_iff₀ hsr]
          simpa using hz1
        · rw [inner_smul_left]; exact mul_pos (inv_pos.mpr hsr) hz2
    have hcomp := Measure.setIntegral_comp_smul_of_pos (μ := volume) ψ E₁ hsr
    rw [hsmul_set, finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
    have hψ_scale : (fun w : EuclideanSpace ℝ (Fin d) ↦ ψ (Real.sqrt s • w)) =
        fun w ↦ s ^ ((α - 2) / 2) * ψ w := by
      ext w; dsimp only [ψ]
      rw [inner_smul_left, starRingEnd_apply, star_trivial, norm_smul,
        Real.norm_of_nonneg hsr.le, Real.mul_rpow hsr.le (norm_nonneg w), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hs0.le]
      have hsr1 : s ^ (1 / 2 : ℝ) / s ^ ((1 / 2 : ℝ) * (3 - α)) = s ^ ((α - 2) / 2) := by
        rw [rpow_div_rpow hs0]; congr 1; ring
      rw [← hsr1]; ring
    rw [hψ_scale, integral_const_mul] at hcomp
    have hsolve : ∫ z in E_s, ψ z = (Real.sqrt s) ^ d * (s ^ ((α - 2) / 2) * ∫ w in E₁, ψ w) := by
      have hpow_ne : (Real.sqrt s) ^ d ≠ 0 := pow_ne_zero d hsr.ne'
      calc ∫ z in E_s, ψ z = (Real.sqrt s) ^ d * (((Real.sqrt s) ^ d)⁻¹ * ∫ z in E_s, ψ z) := by
            field_simp
        _ = (Real.sqrt s) ^ d * (s ^ ((α - 2) / 2) * ∫ w in E₁, ψ w) := by rw [← hcomp]
    rw [hsolve, ← Real.rpow_natCast (Real.sqrt s) d, Real.sqrt_eq_rpow, ← Real.rpow_mul hs0.le,
      ← mul_assoc, rpow_mul_rpow hs0]
    congr 2; ring

private lemma hermiteHeatKernel_le_on_closedBall {d : ℕ} (m : ℝ) {s : ℝ} (hs0 : 0 < s)
    {x₀ z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) :
    |hermiteHeatKernel d m s x₀ (x₀ + z)| ≤
      Real.exp (-(s * m)) * Real.exp (Real.tanh s * ‖x₀‖ * (‖x₀‖ + 1)) /
        (2 * Real.pi * Real.sinh (2 * s)) ^ ((d : ℝ) / 2) := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  rw [abs_of_pos (hermiteHeatKernel_pos hs0 x₀ (x₀ + z)), hermiteHeatKernel_def]
  have hsh : 0 < Real.sinh (2 * s) := hermiteSinh_pos (by linarith)
  have hth : 0 < Real.tanh (2 * s) := hermiteTanh_pos (by linarith)
  have hexp1 : Real.exp (-(‖x₀ - (x₀ + z)‖ ^ 2 / (2 * Real.tanh (2 * s))) -
        Real.tanh s * inner ℝ x₀ (x₀ + z)) ≤
      Real.exp (Real.tanh s * ‖x₀‖ * (‖x₀‖ + 1)) := by
    refine Real.exp_le_exp.mpr ?_
    have hq_nn : 0 ≤ ‖x₀ - (x₀ + z)‖ ^ 2 / (2 * Real.tanh (2 * s)) := by positivity
    have hip : -inner ℝ x₀ (x₀ + z) ≤ ‖x₀‖ * (‖x₀‖ + 1) := by
      have h1 : |inner ℝ x₀ (x₀ + z)| ≤ ‖x₀‖ * ‖x₀ + z‖ := abs_real_inner_le_norm x₀ (x₀ + z)
      have h2 : ‖x₀ + z‖ ≤ ‖x₀‖ + 1 := (norm_add_le x₀ z).trans (by linarith)
      nlinarith [norm_nonneg x₀, neg_le_abs (inner ℝ x₀ (x₀ + z))]
    have hth_nn : 0 ≤ Real.tanh s := (hermiteTanh_pos hs0).le
    nlinarith
  gcongr

private lemma fold_odd_closedBall_integral {d : ℕ} (hd1 : 1 ≤ d) (γ : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ = EuclideanSpace.single ⟨0, hd1⟩ 1)
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK_meas : Measurable K)
    (hK_bdd : ∃ M : ℝ, ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, |K z| ≤ M)
    (hγ : γ < (d : ℝ)) :
    IntegrableOn (fun z : EuclideanSpace ℝ (Fin d) ↦ (K (-z) - K z) / ‖z‖ ^ γ)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {z | 0 < inner ℝ z x₀}) volume ∧
    -(∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        K z * oddRadialExample d γ x₀ (x₀ + z)) =
      ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 ∩ {z | 0 < inner ℝ z x₀},
        (K (-z) - K z) / ‖z‖ ^ γ := by
  let E₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1 ∩ {z | 0 < inner ℝ z x₀}
  let B_neg : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1 ∩ {z | inner ℝ z x₀ < 0}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_ball.inter
    (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
  have hB_neg_meas : MeasurableSet B_neg := measurableSet_ball.inter
    (measurableSet_lt (continuous_id.inner continuous_const).measurable measurable_const)
  have hB_zero_null : volume ((Metric.closedBall 0 1 \ Metric.ball 0 1) ∪
      (Metric.ball 0 1 ∩ {z | inner ℝ z x₀ = 0})) = 0 := by
    have hne : Nonempty (Fin d) := ⟨⟨0, hd1⟩⟩
    have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
    refine measure_union_null ?_ ?_
    · rw [Metric.closedBall_sdiff_ball]; exact Measure.addHaar_sphere volume 0 1
    · refine measure_mono_null Set.inter_subset_right ?_
      have h := ae_inner_single_ne_zero hd1; rw [ae_iff] at h; simpa [hx₀] using h
  have hcb_decomp : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 =ᵐ[volume] E₁ ∪ B_neg := by
    have h1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 = (E₁ ∪ B_neg) ∪
        ((Metric.closedBall 0 1 \ Metric.ball 0 1) ∪
          (Metric.ball 0 1 ∩ {z | inner ℝ z x₀ = 0})) := by
      ext z; simp only [E₁, B_neg, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff,
        Set.mem_ofPred_eq]
      refine ⟨fun hz ↦ ?_, ?_⟩
      · by_cases hzb : z ∈ Metric.ball 0 1
        · rcases lt_trichotomy (inner ℝ z x₀) 0 with hlt | heq | hgt
          exacts [Or.inl (Or.inr ⟨hzb, hlt⟩), Or.inr (Or.inr ⟨hzb, heq⟩),
            Or.inl (Or.inl ⟨hzb, hgt⟩)]
        · exact Or.inr (Or.inl ⟨hz, hzb⟩)
      · rintro ((⟨hzb, _⟩ | ⟨hzb, _⟩) | (⟨hz, _⟩ | ⟨hzb, _⟩))
        exacts [Metric.ball_subset_closedBall hzb, Metric.ball_subset_closedBall hzb, hz,
          Metric.ball_subset_closedBall hzb]
    rw [h1]; exact union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hB_zero_null)
  have hdisj : Disjoint E₁ B_neg := Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
    have h1 : 0 < inner ℝ z x₀ := hz1.2; have h2 : inner ℝ z x₀ < 0 := hz2.2; linarith
  let F : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ K z * oddRadialExample d γ x₀ (x₀ + z)
  obtain ⟨M, hM⟩ := hK_bdd
  have hF_int : IntegrableOn F (Metric.closedBall 0 1) volume := by
    have hdom := ((integrableOn_translate_closedBall
      (locallyIntegrable_oddRadialExample hγ x₀) x₀ 1).1.norm).const_mul (max M 0)
    refine hdom.mono' (hK_meas.mul ((measurable_oddRadialExample d γ x₀).comp
      (measurable_const.add measurable_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z
      (hz : z ∈ Metric.closedBall 0 1)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((hM z hz).trans (le_max_left _ _)) le_rfl (abs_nonneg _) (le_max_right _ _)
  have hF_union : IntegrableOn F (E₁ ∪ B_neg) volume := hF_int.congr_set_ae hcb_decomp.symm
  have hpre_neg : (fun z : EuclideanSpace ℝ (Fin d) ↦ -z) ⁻¹' B_neg = E₁ := by
    ext z; simp only [B_neg, E₁, Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball,
      dist_zero_right, norm_neg, Set.mem_ofPred_eq, inner_neg_left, Left.neg_neg_iff]
  have hmp_neg := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin d)))
  have hme_neg := (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d))).measurableEmbedding
  have hF_neg_E₁ : IntegrableOn (fun z ↦ F (-z)) E₁ volume := by
    rw [← hpre_neg]
    exact (hmp_neg.integrableOn_comp_preimage hme_neg).mpr
      (hF_union.mono_set Set.subset_union_right)
  have hfold_pt : ∀ z ∈ E₁, -(F z + F (-z)) = (K (-z) - K z) / ‖z‖ ^ γ := by
    intro z hz
    have hz_ne : z ≠ 0 := fun h ↦ by simp [E₁, h] at hz
    have hx_ne : x₀ + z ≠ x₀ := by simpa using hz_ne
    have hz_ip : 0 < inner ℝ z (EuclideanSpace.single ⟨0, hd1⟩ 1) := hx₀ ▸ hz.2
    have hsign_p : oddRadialExample d γ x₀ (x₀ + z) = (‖z‖ ^ γ)⁻¹ := by
      rw [oddRadialExample_def]
      simp only [hd1, ↓reduceDIte, hx_ne, ↓reduceIte, add_sub_cancel_left,
        Real.sign_of_pos hz_ip, one_div]
    have hsign_m : oddRadialExample d γ x₀ (x₀ + (-z)) = -(‖z‖ ^ γ)⁻¹ := by
      rw [← sub_eq_add_neg, oddRadialExample_odd, hsign_p]
    dsimp only [F]; rw [hsign_p, hsign_m, div_eq_mul_inv]; ring
  refine ⟨((hF_union.mono_set Set.subset_union_left).add hF_neg_E₁).neg.congr_fun
    hfold_pt hE₁_meas, ?_⟩
  rw [setIntegral_congr_set hcb_decomp,
    setIntegral_union hdisj hB_neg_meas (hF_union.mono_set Set.subset_union_left)
      (hF_union.mono_set Set.subset_union_right)]
  have hB_neg_eq : ∫ z in B_neg, F z = ∫ z in E₁, F (-z) := by
    have h := hmp_neg.setIntegral_preimage_emb hme_neg F B_neg; rw [hpre_neg] at h; exact h.symm
  rw [hB_neg_eq, ← integral_add (hF_union.mono_set Set.subset_union_left) hF_neg_E₁, ← integral_neg]
  exact setIntegral_congr_fun hE₁_meas hfold_pt

/-- Item (6): for `d ≥ 2`, `α ∈ (0, 2)` with `0 < (d : ℝ) + α - 3`, `m : ℝ`, and
`x₀ = EuclideanSpace.single ⟨0, ...⟩ 1`, the compactly supported singular odd function
`g_sing = cutoffSingularOddExample d (3 - α) x₀` satisfies:
1. `weightedL1 (hermiteWeight d m (α / 2)) g_sing`,
2. `IsAlphaSmoothAt α g_sing x₀`,
3. `fractionalPower (stdHeatKernel d) (α / 2) g_sing x₀ = 0`, yet
4. `¬ IsFractionalAdmissible (hermiteHeatKernel d m) (α / 2) g_sing x₀`. -/
theorem hermite_singular_odd_counterexample {d : ℕ} (hd : 2 ≤ d) (m : ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα2 : α < 2) (hdα : 0 < (d : ℝ) + α - 3) :
    let hd1 : 1 ≤ d := by omega
    let x₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd1⟩ 1
    let g_sing : EuclideanSpace ℝ (Fin d) → ℝ := cutoffSingularOddExample d (3 - α) x₀
    weightedL1 (hermiteWeight d m (α / 2)) g_sing ∧
      IsAlphaSmoothAt α g_sing x₀ ∧
      fractionalPower (stdHeatKernel d) (α / 2) g_sing x₀ = 0 ∧
      ¬ IsFractionalAdmissible (hermiteHeatKernel d m) (α / 2) g_sing x₀ := by
  classical
  intro hd1 x₀ g_sing
  have hα2_sub : 0 < 2 - α := sub_pos.mpr hα2
  have hγ : 3 - α < (d : ℝ) := by linarith
  have hodd_loc : LocallyIntegrable (oddRadialExample d (3 - α) x₀) volume :=
    locallyIntegrable_oddRadialExample hγ x₀
  have hmeas_g : Measurable g_sing :=
    (Measurable.indicator measurable_const measurableSet_closedBall).mul
      (measurable_oddRadialExample d (3 - α) x₀)
  have hloc_g : LocallyIntegrable g_sing volume := by
    refine hodd_loc.mono hmeas_g.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [g_sing]
    rw [cutoffSingularOddExample_def, abs_mul, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> simp [abs_nonneg]
  have hg0 : g_sing x₀ = 0 := by simp [g_sing, cutoffSingularOddExample_def]
  have hg_odd : ∀ h : EuclideanSpace ℝ (Fin d), g_sing (x₀ - h) = -g_sing (x₀ + h) :=
    indicator_closedBall_mul_odd x₀ (oddRadialExample_odd d (3 - α) x₀)
  have hw1 : weightedL1 (hermiteWeight d m (α / 2)) g_sing := by
    rw [weightedL1_def]
    set M_w : ℝ := max 1 ((2 + ‖x₀‖) ^ |((d : ℝ) + m) / 2|)
    have hint_cb : IntegrableOn (fun y ↦ M_w * |oddRadialExample d (3 - α) x₀ y|)
        (Metric.closedBall x₀ 1) volume :=
      (hodd_loc.integrableOn_isCompact (isCompact_closedBall x₀ 1)).norm.const_mul M_w
    have hsupp : (fun y ↦ g_sing y * hermiteWeight d m (α / 2) y) =
        (Metric.closedBall x₀ 1).indicator (fun y ↦ g_sing y * hermiteWeight d m (α / 2) y) := by
      ext y; simp only [g_sing, cutoffSingularOddExample_def]
      by_cases hy : y ∈ Metric.closedBall x₀ 1 <;> simp [hy]
    rw [← integrableOn_univ, hsupp, integrableOn_univ,
      integrable_indicator_iff measurableSet_closedBall]
    refine hint_cb.mono'
      ((hmeas_g.mul (measurable_hermiteWeight d m (α / 2))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hermiteWeight_nonneg d m (α / 2) y)]
    have hg_le : |g_sing y| ≤ |oddRadialExample d (3 - α) x₀ y| := by
      simp [g_sing, cutoffSingularOddExample_def, hy]
    calc |g_sing y| * hermiteWeight d m (α / 2) y
        ≤ |oddRadialExample d (3 - α) x₀ y| * M_w :=
          mul_le_mul hg_le (hermiteWeight_le_on_closedBall m hα0 hy)
            (hermiteWeight_nonneg d m (α / 2) y) (abs_nonneg _)
      _ = M_w * |oddRadialExample d (3 - α) x₀ y| := mul_comm _ _
  have hsm : IsAlphaSmoothAt α g_sing x₀ := isAlphaSmoothAt_of_odd_about hloc_g hg0 hg_odd
  have hstd0 : fractionalPower (stdHeatKernel d) (α / 2) g_sing x₀ = 0 :=
    (isFractionalAdmissible_and_fractionalPower_eq_zero_stdHeatKernel_of_odd hg0 hg_odd).2
  refine ⟨hw1, hsm, hstd0, fun hadm ↦ ?_⟩
  have hIoo_neg : IntegrableOn
      (fun s : ℝ ↦ -((heatSemigroup (hermiteHeatKernel d m) s g_sing x₀ - g_sing x₀) /
        s ^ (1 + α / 2)))
      (Set.Ioo 0 (1 / 2)) volume :=
    (((isFractionalAdmissible_def _ _ _ _).mp hadm).mono_set Set.Ioo_subset_Ioi_self).neg
  have hx₀_norm : ‖x₀‖ = 1 := by simp [x₀]
  have hx₀_inner : inner ℝ x₀ x₀ = 1 := by simp [x₀]
  obtain ⟨hψ_int_E₁, hI₀_pos, hscale_int⟩ :=
    integral_halfBall_inner_div_rpow_pos_and_scale hd hα0 hx₀_norm hx₀_inner
  let E₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1 ∩ {w | 0 < inner ℝ w x₀}
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun w ↦ inner ℝ w x₀ / ‖w‖ ^ (3 - α)
  set I₀ : ℝ := ∫ w in E₁, ψ w
  set c₁ : ℝ := Real.exp (-|m|) * Real.exp (-3 / 2) * (1 / 2) / (8 * Real.pi) ^ ((d : ℝ) / 2)
  have hc₁ : 0 < c₁ := by
    have : 0 < (8 * Real.pi) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    positivity
  refine not_integrableOn_Ioo_of_rpow_neg_one_le (by norm_num : (0 : ℝ) < 1 / 2)
    (mul_pos hc₁ hI₀_pos) (fun s hs ↦ ?_) hIoo_neg
  have hs0 : 0 < s := hs.1
  rw [hg0, sub_zero, ← neg_div, heatSemigroup_def]
  have hshift : (∫ y : EuclideanSpace ℝ (Fin d), hermiteHeatKernel d m s x₀ y * g_sing y) =
      ∫ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
        hermiteHeatKernel d m s x₀ (x₀ + z) * oddRadialExample d (3 - α) x₀ (x₀ + z) := by
    have h1 : (fun y : EuclideanSpace ℝ (Fin d) ↦ hermiteHeatKernel d m s x₀ y * g_sing y) =
        fun y ↦ Set.indicator (Metric.closedBall x₀ 1) 1 y *
          (hermiteHeatKernel d m s x₀ y * oddRadialExample d (3 - α) x₀ y) := by
      ext y; simp only [g_sing, cutoffSingularOddExample_def]; ring
    rw [h1, integral_indicator_closedBall_add]
  let K : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ hermiteHeatKernel d m s x₀ (x₀ + z)
  have hK_neg : ∀ z, K (-z) = hermiteHeatKernel d m s x₀ (x₀ - z) := fun z ↦ by
    simp [K, sub_eq_add_neg]
  obtain ⟨hdiff_int_E₁, hfold⟩ := fold_odd_closedBall_integral (K := K) hd1 (3 - α) rfl
    ((measurable_hermiteHeatKernel_uncurry d m x₀).comp
      (measurable_const.prodMk (measurable_const.add measurable_id)))
    ⟨_, fun _ hz ↦ hermiteHeatKernel_le_on_closedBall m hs0 hz⟩ hγ
  simp_rw [hK_neg] at hdiff_int_E₁ hfold
  have hE₁_meas : MeasurableSet E₁ := measurableSet_ball.inter
    (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
  let E_s : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball 0 (Real.sqrt s) ∩ {z | 0 < inner ℝ z x₀}
  have hE_s_meas : MeasurableSet E_s := measurableSet_ball.inter
    (measurableSet_lt measurable_const (continuous_id.inner continuous_const).measurable)
  have hE_s_sub : E_s ⊆ E₁ := fun z hz ↦ ⟨by
    have hz1 : ‖z‖ < Real.sqrt s := by simpa [E_s, Metric.mem_ball, dist_zero_right] using hz.1
    rw [Metric.mem_ball, dist_zero_right]
    exact hz1.trans_le (Real.sqrt_le_one.mpr (by linarith [hs.2])), hz.2⟩
  have hEs_low : (c₁ * s ^ (1 - (d : ℝ) / 2)) * ∫ z in E_s, ψ z ≤
      ∫ z in E_s,
        (hermiteHeatKernel d m s x₀ (x₀ - z) - hermiteHeatKernel d m s x₀ (x₀ + z)) /
          ‖z‖ ^ (3 - α) := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on ((hψ_int_E₁.mono_set hE_s_sub).const_mul _)
      (hdiff_int_E₁.mono_set hE_s_sub) hE_s_meas fun z hz ↦
        hermiteHeatKernel_diff_div_rpow_lower m α hx₀_inner hs0 hs.2
          (by simpa [E_s, Metric.mem_ball, dist_zero_right] using hz.1) hz.2
  have hge_s : (c₁ * I₀) * s ^ (α / 2) ≤
      -(∫ y : EuclideanSpace ℝ (Fin d), hermiteHeatKernel d m s x₀ y * g_sing y) := by
    rw [hshift, hfold]
    have hcI_eq : (c₁ * I₀) * s ^ (α / 2) =
        (c₁ * s ^ (1 - (d : ℝ) / 2)) * (s ^ ((d : ℝ) / 2 + α / 2 - 1) * I₀) := by
      rw [mul_assoc, mul_assoc, ← mul_assoc (s ^ (1 - (d : ℝ) / 2)), rpow_mul_rpow hs0]
      have : 1 - (d : ℝ) / 2 + ((d : ℝ) / 2 + α / 2 - 1) = α / 2 := by ring
      rw [this]; ring
    rw [hcI_eq, ← hscale_int hs0]
    exact hEs_low.trans (setIntegral_mono_set hdiff_int_E₁
      (ae_restrict_of_forall_mem hE₁_meas fun z hz ↦
        div_nonneg (hermiteHeatKernel_diff_nonneg_of_inner_pos m hs0 hz.2)
          (Real.rpow_nonneg (norm_nonneg z) _))
      hE_s_sub.eventuallySubset)
  calc (c₁ * I₀) * s ^ (-1 : ℝ)
      = ((c₁ * I₀) * s ^ (α / 2)) / s ^ (1 + α / 2) := by
        rw [mul_div_assoc, rpow_div_rpow hs0]; congr 2; ring
    _ ≤ (-(∫ y, hermiteHeatKernel d m s x₀ y * g_sing y)) / s ^ (1 + α / 2) := by gcongr

end FractionalPowerExamples

end Papers.arxiv_2211_06359

end
