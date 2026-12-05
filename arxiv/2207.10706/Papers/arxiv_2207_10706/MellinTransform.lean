module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mateusz Krukowski, "From Schwartz space to Mellin transform", arXiv:2207.10706 (v1),
https://arxiv.org/abs/2207.10706. Original paper copyright (c) 2022 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Algebra.Algebra.NonUnitalHom
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace
public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2207_10706.Basic
public import Papers.arxiv_2207_10706.MellinConvolution
public import Papers.arxiv_2207_10706.NotNormableAndDensity

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2207_10706.FrechetSpace

/-!
# Mellin Transform on $\mathcal{S}(\mathbb{R}_+)$

This module defines the Mellin transform $\mathfrak{M}_f(s) = \int_0^\infty x^{s-1} f(x)\,dx$
for $f \in \mathcal{S}(\mathbb{R}_+)$ and $s \in \mathbb{R}$, proves that $\mathfrak{M}_f$ is
continuous on $\mathbb{R}$, contrasts $\mathfrak{M}$ with the Gelfand transform by showing via
$\theta_2$ that $\mathfrak{M}_{\theta_2}(s) \to \infty$ as $s \to \infty$ (hence does not vanish
at infinity), and establishes the Mellin convolution theorem
$\mathfrak{M}_{f \star g}(s) = \mathfrak{M}_f(s)\,\mathfrak{M}_g(s)$, packaging $\mathfrak{M}$
as a non-unital $\mathbb{R}$-algebra homomorphism $\mathcal{S}(\mathbb{R}_+) \to C(\mathbb{R})$.

## Main declarations

* `Papers.arxiv_2207_10706.mellinTransformFun`,
  `Papers.arxiv_2207_10706.mellinTransformFun_zero`,
  `Papers.arxiv_2207_10706.mellinTransformFun_add`,
  `Papers.arxiv_2207_10706.mellinTransformFun_smul`: pointwise Mellin transform and linearity.
* `Papers.arxiv_2207_10706.continuous_mellinTransformFun`,
  `Papers.arxiv_2207_10706.mellinTransform`: continuity of $\mathfrak{M}_f$ and its
  continuous-function packaging in $C(\mathbb{R})$.
* `Papers.arxiv_2207_10706.nonUnitalGelfandTransform`: the non-unital Gelfand transform on the
  structure space `WeakDual.characterSpace ℝ SchwartzPos`.
* `Papers.arxiv_2207_10706.cutoffSeq_two_nonneg`,
  `Papers.arxiv_2207_10706.rpow_sub_one_div_le_mellinTransformFun_cutoffSeq_two`,
  `Papers.arxiv_2207_10706.tendsto_mellinTransformFun_cutoffSeq_two`,
  `Papers.arxiv_2207_10706.not_tendsto_zero_cocompact_mellinTransformFun_cutoffSeq_two`,
  `Papers.arxiv_2207_10706.not_tendsto_zero_cocompact_mellinTransform_cutoffSeq_two`: divergence
  of $\mathfrak{M}_{\theta_2}(s)$ as $s \to \infty$ and failure of vanishing at infinity.
* `Papers.arxiv_2207_10706.mellinTransformFun_mul`,
  `Papers.arxiv_2207_10706.mellinTransformAlgHom`: the Mellin convolution theorem and the
  non-unital $\mathbb{R}$-algebra homomorphism $\mathcal{S}(\mathbb{R}_+) \to C(\mathbb{R})$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2207.10706`, Section 5, lines 1103–1156):

* Section 5 (lines 1106–1113): `Papers.arxiv_2207_10706.nonUnitalGelfandTransform`,
  `Papers.arxiv_2207_10706.nonUnitalGelfandTransform_apply`,
  `Papers.arxiv_2207_10706.mellinTransformFun`,
  `Papers.arxiv_2207_10706.mellinTransformFun_def`.
* Section 5 (Lemma, lines 1117–1139): `Papers.arxiv_2207_10706.continuous_mellinTransformFun`,
  `Papers.arxiv_2207_10706.mellinTransform`,
  `Papers.arxiv_2207_10706.mellinTransform_apply`.
* Section 5 (lines 1141–1143):
  `Papers.arxiv_2207_10706.rpow_sub_one_div_le_mellinTransformFun_cutoffSeq_two`,
  `Papers.arxiv_2207_10706.tendsto_mellinTransformFun_cutoffSeq_two`,
  `Papers.arxiv_2207_10706.not_tendsto_zero_cocompact_mellinTransformFun_cutoffSeq_two`,
  `Papers.arxiv_2207_10706.not_tendsto_zero_cocompact_mellinTransform_cutoffSeq_two`.
* Section 5 (`\label{mellinconvolutiontheorem}`, lines 1144–1155):
  `Papers.arxiv_2207_10706.mellinTransformFun_mul`,
  `Papers.arxiv_2207_10706.mellinTransformAlgHom`,
  `Papers.arxiv_2207_10706.mellinTransformAlgHom_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_10706

open Filter Set Topology
open scoped NNReal Topology

/-! ### Definition and linearity of the Mellin transform -/

/-- Pointwise Mellin transform $\mathfrak{M}_f(s) = \int_0^\infty x^{s-1} f(x)\,dx$ for
`f : SchwartzPos` and `s : ℝ`. -/
noncomputable def mellinTransformFun (f : SchwartzPos) (s : ℝ) : ℝ :=
  ∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * f x

/-- Definitional unfolding of `Papers.arxiv_2207_10706.mellinTransformFun`. -/
theorem mellinTransformFun_def (f : SchwartzPos) (s : ℝ) :
    mellinTransformFun f s = ∫ x : ℝ in Set.Ioi 0, x ^ (s - 1) * f x := by
  rfl

/-- The Mellin transform of `0 : SchwartzPos` vanishes identically. -/
theorem mellinTransformFun_zero (s : ℝ) : mellinTransformFun 0 s = 0 := by
  simp [mellinTransformFun_def]

/-- Additivity of `mellinTransformFun` in `f : SchwartzPos`. -/
theorem mellinTransformFun_add (f g : SchwartzPos) (s : ℝ) :
    mellinTransformFun (f + g) s = mellinTransformFun f s + mellinTransformFun g s := by
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * f x) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  have hg : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (s - 1) * g x) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using g.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  rw [mellinTransformFun_def, mellinTransformFun_def, mellinTransformFun_def,
    ← MeasureTheory.integral_add hf hg]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp [mul_add]

/-- Scalar homogeneity of `mellinTransformFun` in `f : SchwartzPos`. -/
theorem mellinTransformFun_smul (c : ℝ) (f : SchwartzPos) (s : ℝ) :
    mellinTransformFun (c • f) s = c * mellinTransformFun f s := by
  rw [mellinTransformFun_def, mellinTransformFun_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [SchwartzPos.smul_apply]
  ring

/-! ### Continuity of $\mathfrak{M}_f$ -/

/-- Lemma (Section 5): for every $f \in \mathcal{S}(\mathbb{R}_+)$, the Mellin transform
$s \mapsto \mathfrak{M}_f(s)$ is continuous on $\mathbb{R}$. -/
theorem continuous_mellinTransformFun (f : SchwartzPos) :
    Continuous (mellinTransformFun f) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let bound : ℝ → ℝ := fun x : ℝ ↦
    if x ≤ 1 then x ^ (⌊s₀ - 1⌋ - 1) * |f x| else x ^ (⌈s₀ - 1⌉ + 1) * |f x|
  have hF_meas : ∀ᶠ s in 𝓝 s₀, MeasureTheory.AEStronglyMeasurable
      (fun x : ℝ ↦ x ^ (s - 1) * f x) (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun s ↦
      ((continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').mul
        f.continuousOn).aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᶠ s in 𝓝 s₀, ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      ‖x ^ (s - 1) * f x‖ ≤ bound x := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ zero_lt_one) fun s hs ↦ ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := Set.mem_Ioi.mp hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
    dsimp only [bound]
    split_ifs with hx1
    · have hexp : ((⌊s₀ - 1⌋ - 1 : ℤ) : ℝ) ≤ s - 1 := by
        have hfl : (⌊s₀ - 1⌋ : ℝ) ≤ s₀ - 1 := Int.floor_le (s₀ - 1)
        push_cast
        linarith [hs.2]
      have hpow : x ^ (s - 1) ≤ x ^ (⌊s₀ - 1⌋ - 1) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hexp
      exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    · push Not at hx1
      have hexp : s - 1 ≤ ((⌈s₀ - 1⌉ + 1 : ℤ) : ℝ) := by
        have hcl : s₀ - 1 ≤ (⌈s₀ - 1⌉ : ℝ) := Int.le_ceil (s₀ - 1)
        push_cast
        linarith [hs.1]
      have hpow : x ^ (s - 1) ≤ x ^ (⌈s₀ - 1⌉ + 1) := by
        rw [← Real.rpow_intCast]
        exact Real.rpow_le_rpow_of_exponent_le hx1.le hexp
      exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
  have bound_integrable : MeasureTheory.Integrable bound
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have hIoc : MeasureTheory.IntegrableOn bound (Set.Ioc 0 1) := by
      have h0 : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ ‖x ^ (⌊s₀ - 1⌋ - 1) * iteratedDeriv 0 f x‖) (Set.Ioi 0) :=
        (f.integrableOn_zpow_mul_iteratedDeriv (⌊s₀ - 1⌋ - 1) 0).norm
      refine (h0.mono_set Set.Ioc_subset_Ioi_self).congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
      dsimp only [bound]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h, Real.norm_eq_abs, abs_mul,
        iteratedDeriv_zero, abs_of_pos (zpow_pos hx.1 _)]
    have hIoi1 : MeasureTheory.IntegrableOn bound (Set.Ioi 1) := by
      have h0 : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ ‖x ^ (⌈s₀ - 1⌉ + 1) * iteratedDeriv 0 f x‖) (Set.Ioi 0) :=
        (f.integrableOn_zpow_mul_iteratedDeriv (⌈s₀ - 1⌉ + 1) 0).norm
      refine (h0.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans hx
      dsimp only [bound]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h), Real.norm_eq_abs, abs_mul,
        iteratedDeriv_zero, abs_of_pos (zpow_pos hx0 _)]
    have hunion : MeasureTheory.IntegrableOn bound (Set.Ioc 0 1 ∪ Set.Ioi 1) :=
      hIoc.union hIoi1
    rwa [Set.Ioc_union_Ioi_eq_Ioi zero_le_one] at hunion
  have h_lim : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      Tendsto (fun s : ℝ ↦ x ^ (s - 1) * f x) (𝓝 s₀) (nhds (x ^ (s₀ - 1) * f x)) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_ne : x ≠ 0 := (Set.mem_Ioi.mp hx).ne'
    have hcont : Continuous fun s : ℝ ↦ x ^ (s - 1) * f x :=
      ((Real.continuous_const_rpow hx_ne).comp (continuous_id.sub continuous_const)).mul
        continuous_const
    exact hcont.continuousAt
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound hF_meas h_bound
    bound_integrable h_lim

/-- The Mellin transform $\mathfrak{M}_f \in C(\mathbb{R})$ of $f \in \mathcal{S}(\mathbb{R}_+)$. -/
noncomputable def mellinTransform (f : SchwartzPos) : C(ℝ, ℝ) :=
  ⟨mellinTransformFun f, continuous_mellinTransformFun f⟩

/-- Unapplied definitional equality for `Papers.arxiv_2207_10706.mellinTransform`. -/
theorem mellinTransform_def (f : SchwartzPos) :
    mellinTransform f = ⟨mellinTransformFun f, continuous_mellinTransformFun f⟩ := by
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.mellinTransform`. -/
@[simp]
theorem mellinTransform_apply (f : SchwartzPos) (s : ℝ) :
    mellinTransform f s = mellinTransformFun f s := by
  rfl

/-! ### Comparison with the non-unital Gelfand transform -/

/-- The non-unital Gelfand transform $\gamma : \mathcal{S}(\mathbb{R}_+) \to
C(\Delta(\mathcal{S}(\mathbb{R}_+)), \mathbb{R})$ defined by $\gamma(f)(m) = m(f)$ on the
character space `WeakDual.characterSpace ℝ SchwartzPos`. -/
noncomputable def nonUnitalGelfandTransform :
    SchwartzPos →ₙₐ[ℝ] C(WeakDual.characterSpace ℝ SchwartzPos, ℝ) where
  toFun f := ⟨fun m ↦ m f, (WeakDual.eval_continuous f).comp continuous_subtype_val⟩
  map_zero' := by
    ext m
    exact map_zero m
  map_add' f g := by
    ext m
    exact map_add m f g
  map_smul' c f := by
    ext m
    exact map_smul m c f
  map_mul' f g := by
    ext m
    exact map_mul m f g

/-- Pointwise evaluation of `Papers.arxiv_2207_10706.nonUnitalGelfandTransform`. -/
@[simp]
theorem nonUnitalGelfandTransform_apply (f : SchwartzPos)
    (m : WeakDual.characterSpace ℝ SchwartzPos) :
    nonUnitalGelfandTransform f m = m f := by
  rfl

/-! ### Non-vanishing at infinity on $\theta_2$ -/

/-- The cutoff function $\theta_2 = \mathrm{cutoffSeq}\ 2$ is everywhere nonnegative on `ℝ`. -/
theorem cutoffSeq_two_nonneg (x : ℝ) : 0 ≤ cutoffSeq 2 x := by
  rw [cutoffSeq_apply_of_two_le (by decide : 2 ≤ 2)]
  split_ifs <;> exact smoothUnitStep_nonneg _

/-- Lower bound $\frac{2^s - 1}{s} \le \mathfrak{M}_{\theta_2}(s)$ for all $s > 0$. -/
theorem rpow_sub_one_div_le_mellinTransformFun_cutoffSeq_two {s : ℝ} (hs : 0 < s) :
    ((2 : ℝ) ^ s - 1) / s ≤ mellinTransformFun (cutoffSeq 2) s := by
  have hint_full : MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x ^ (s - 1) * cutoffSeq 2 x) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using (cutoffSeq 2).integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  have hnonneg : ∀ᵐ x ∂MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)),
      0 ≤ x ^ (s - 1) * cutoffSeq 2 x := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _) (cutoffSeq_two_nonneg x)
  have hsub : Set.Ioc (1 : ℝ) 2 ⊆ Set.Ioi 0 :=
    Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)
  have hmono := MeasureTheory.setIntegral_mono_set hint_full hnonneg hsub.eventuallySubset
  have heq_ioc : (∫ x : ℝ in Set.Ioc 1 2, x ^ (s - 1) * cutoffSeq 2 x) =
      ∫ x : ℝ in Set.Ioc 1 2, x ^ (s - 1) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hmem : x ∈ Set.Icc (2 / ((2 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) := by
      norm_num
      exact ⟨hx.1.le, hx.2⟩
    rw [cutoffSeq_eq_one_of_mem_Icc (by decide : 2 ≤ 2) hmem, mul_one]
  have hint_val : (∫ x : ℝ in Set.Ioc 1 2, x ^ (s - 1)) = ((2 : ℝ) ^ s - 1) / s := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      integral_rpow (Or.inl (by linarith))]
    norm_num [sub_add_cancel]
  rw [mellinTransformFun_def]
  linarith [hmono, heq_ioc, hint_val]

/-- $\mathfrak{M}_{\theta_2}(s) \to \infty$ as $s \to \infty$. -/
theorem tendsto_mellinTransformFun_cutoffSeq_two :
    Tendsto (mellinTransformFun (cutoffSeq 2)) atTop atTop := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquad : Tendsto (fun s : ℝ ↦ Real.log 2 + s * (Real.log 2) ^ 2 / 2 - 1 / s) atTop atTop := by
    have hlin : Tendsto (fun s : ℝ ↦ Real.log 2 + s * (Real.log 2) ^ 2 / 2) atTop atTop :=
      tendsto_atTop_add_const_left atTop (Real.log 2)
        ((tendsto_id.atTop_mul_const (sq_pos_of_pos hlog_pos)).atTop_div_const zero_lt_two)
    have hinv : Tendsto (fun s : ℝ ↦ (1 : ℝ) / s) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hsum : Tendsto (fun s : ℝ ↦ (Real.log 2 + s * (Real.log 2) ^ 2 / 2) + (-(1 / s)))
        atTop atTop :=
      Filter.Tendsto.atTop_add hlin hinv.neg
    simpa [sub_eq_add_neg] using hsum
  refine tendsto_atTop_mono' atTop ?_ hquad
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hy : 0 ≤ s * Real.log 2 := mul_nonneg hs.le hlog_pos.le
  have hexp : ∑ i ∈ Finset.range 3, (s * Real.log 2) ^ i / (i.factorial : ℝ) ≤
      Real.exp (s * Real.log 2) :=
    Real.sum_le_exp_of_nonneg hy 3
  have hrpow : Real.exp (s * Real.log 2) = (2 : ℝ) ^ s := by
    rw [mul_comm, Real.rpow_def_of_pos zero_lt_two]
  rw [hrpow, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  norm_num at hexp
  have hdiv : Real.log 2 + s * (Real.log 2) ^ 2 / 2 - 1 / s ≤ ((2 : ℝ) ^ s - 1) / s := by
    rw [sub_div]
    refine sub_le_sub_right ?_ (1 / s)
    rw [le_div_iff₀ hs]
    nlinarith [sq_nonneg (Real.log 2)]
  exact hdiv.trans (rpow_sub_one_div_le_mellinTransformFun_cutoffSeq_two hs)

/-- $\mathfrak{M}_{\theta_2}$ does not vanish at infinity on $\mathbb{R}$. -/
theorem not_tendsto_zero_cocompact_mellinTransformFun_cutoffSeq_two :
    ¬ Tendsto (mellinTransformFun (cutoffSeq 2)) (Filter.cocompact ℝ) (nhds 0) := by
  intro h0
  have h0' : Tendsto (mellinTransformFun (cutoffSeq 2)) atTop (nhds 0) :=
    h0.mono_left atTop_le_cocompact
  exact not_tendsto_nhds_of_tendsto_atTop tendsto_mellinTransformFun_cutoffSeq_two 0 h0'

/-- The continuous function `mellinTransform (cutoffSeq 2) : C(ℝ, ℝ)` does not vanish at
infinity on $\mathbb{R}$. -/
theorem not_tendsto_zero_cocompact_mellinTransform_cutoffSeq_two :
    ¬ Tendsto (mellinTransform (cutoffSeq 2)) (Filter.cocompact ℝ) (nhds 0) :=
  not_tendsto_zero_cocompact_mellinTransformFun_cutoffSeq_two

/-! ### Mellin convolution theorem -/

private theorem integrableOn_Ioi_comp_mul_left_iff {g : ℝ → ℝ} {y : ℝ} (hy : 0 < y) :
    MeasureTheory.IntegrableOn (fun z : ℝ ↦ g (y * z)) (Set.Ioi 0) ↔
      MeasureTheory.IntegrableOn g (Set.Ioi 0) := by
  rw [← MeasureTheory.integrable_indicator_iff measurableSet_Ioi,
    ← MeasureTheory.integrable_indicator_iff measurableSet_Ioi]
  have hind : (Set.Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ g (y * z)) =
      fun z : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator g (y * z) := by
    ext z
    simp only [Set.indicator_apply, Set.mem_Ioi, mul_pos_iff_of_pos_left hy]
  rw [hind]
  exact MeasureTheory.integrable_comp_mul_left_iff ((Set.Ioi (0 : ℝ)).indicator g) hy.ne'

private theorem integrable_mellinMulKernel (f g : SchwartzPos) (s : ℝ) :
    MeasureTheory.Integrable
      (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (y⁻¹ * f (x / y) * g y))
      ((MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))).prod
        (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ)))) := by
  set μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hcont : ContinuousOn
      (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (y⁻¹ * f (x / y) * g y))
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    have hx1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.1 ^ (s - 1))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      continuousOn_fst.rpow_const fun _ hp ↦ Or.inl (Set.mem_Ioi.mp hp.1).ne'
    have hy1 : ContinuousOn (fun p : ℝ × ℝ ↦ p.2⁻¹) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      continuousOn_snd.inv₀ fun _ hp ↦ (Set.mem_Ioi.mp hp.2).ne'
    have hf1 : ContinuousOn (fun p : ℝ × ℝ ↦ f (p.1 / p.2))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      f.continuousOn.comp
        (continuousOn_fst.div continuousOn_snd fun _ hp ↦ (Set.mem_Ioi.mp hp.2).ne')
        fun _ hp ↦ div_pos hp.1 hp.2
    have hg1 : ContinuousOn (fun p : ℝ × ℝ ↦ g p.2) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
      g.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    exact hx1.mul ((hy1.mul hf1).mul hg1)
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (Function.uncurry fun x y : ℝ ↦ x ^ (s - 1) * (y⁻¹ * f (x / y) * g y))
      (μ₀.prod μ₀) := by
    rw [MeasureTheory.Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  rw [MeasureTheory.integrable_prod_iff' hmeas]
  have hf_signed : MeasureTheory.IntegrableOn (fun z : ℝ ↦ z ^ (s - 1) * f z) (Set.Ioi 0) := by
    simpa [iteratedDeriv_zero] using f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0
  have hf_abs : MeasureTheory.Integrable (fun z : ℝ ↦ z ^ (s - 1) * |f z|) μ₀ := by
    have h0 := (f.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0).norm
    refine h0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero,
      abs_of_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hz).le _)]
  have hg_abs : MeasureTheory.Integrable (fun y : ℝ ↦ y ^ (s - 1) * |g y|) μ₀ := by
    have h0 := (g.integrableOn_rpow_mul_iteratedDeriv (s - 1) 0).norm
    refine h0.congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_mul, iteratedDeriv_zero,
      abs_of_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hy).le _)]
  refine ⟨?_, ?_⟩
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    change MeasureTheory.IntegrableOn
      (fun x : ℝ ↦ x ^ (s - 1) * (y⁻¹ * f (x / y) * g y)) (Set.Ioi 0)
    rw [← integrableOn_Ioi_comp_mul_left_iff hy0]
    refine MeasureTheory.IntegrableOn.congr_fun
      (hf_signed.mul_const (y⁻¹ * (y ^ (s - 1) * g y))) (fun z hz ↦ ?_) measurableSet_Ioi
    have hz0 : 0 < z := Set.mem_Ioi.mp hz
    rw [Real.mul_rpow hy0.le hz0.le, mul_div_cancel_left₀ z hy0.ne']
    ring
  · refine (hg_abs.const_mul (∫ z : ℝ, z ^ (s - 1) * |f z| ∂μ₀)).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ ‖x ^ (s - 1) * (y⁻¹ * f (x / y) * g y)‖) 0 hy0
    rw [mul_zero, smul_eq_mul] at hsub
    have heq : (∫ z : ℝ, ‖(y * z) ^ (s - 1) * (y⁻¹ * f ((y * z) / y) * g y)‖ ∂μ₀) =
        (∫ z : ℝ, z ^ (s - 1) * |f z| ∂μ₀) * (y⁻¹ * (y ^ (s - 1) * |g y|)) := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz0 : 0 < z := Set.mem_Ioi.mp hz
      rw [Real.mul_rpow hy0.le hz0.le, mul_div_cancel_left₀ z hy0.ne', Real.norm_eq_abs,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hy0.le _),
        abs_of_nonneg (Real.rpow_nonneg hz0.le _), abs_of_pos (inv_pos.mpr hy0)]
      ring
    have hmul := congrArg (y * ·) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul, heq] at hmul
    dsimp only [Function.uncurry, μ₀]
    rw [← hmul]
    symm
    calc
      y * ((∫ z : ℝ, z ^ (s - 1) * |f z| ∂μ₀) * (y⁻¹ * (y ^ (s - 1) * |g y|)))
          = (y * y⁻¹) * ((∫ z : ℝ, z ^ (s - 1) * |f z| ∂μ₀) * (y ^ (s - 1) * |g y|)) := by ring
      _ = (∫ z : ℝ, z ^ (s - 1) * |f z| ∂μ₀) * (y ^ (s - 1) * |g y|) := by
          rw [mul_inv_cancel₀ hy0.ne', one_mul]

/-- Mellin convolution theorem: for all
$f, g \in \mathcal{S}(\mathbb{R}_+)$ and $s \in \mathbb{R}$,
$\mathfrak{M}_{f \star g}(s) = \mathfrak{M}_f(s)\,\mathfrak{M}_g(s)$. -/
theorem mellinTransformFun_mul (f g : SchwartzPos) (s : ℝ) :
    mellinTransformFun (f * g) s = mellinTransformFun f s * mellinTransformFun g s := by
  set μ₀ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))
  have hstep1 : mellinTransformFun (f * g) s =
      ∫ x : ℝ, ∫ y : ℝ, x ^ (s - 1) * (y⁻¹ * f (x / y) * g y) ∂μ₀ ∂μ₀ := by
    rw [mellinTransformFun_def]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [mul_apply_of_pos f g (Set.mem_Ioi.mp hx), ← MeasureTheory.integral_const_mul]
  rw [hstep1, MeasureTheory.integral_integral_swap (integrable_mellinMulKernel f g s)]
  have hinner : (fun y : ℝ ↦ ∫ x : ℝ, x ^ (s - 1) * (y⁻¹ * f (x / y) * g y) ∂μ₀) =ᵐ[μ₀]
      fun y : ℝ ↦ mellinTransformFun f s * (y ^ (s - 1) * g y) := by
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := Set.mem_Ioi.mp hy
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ x ^ (s - 1) * (y⁻¹ * f (x / y) * g y)) 0 hy0
    rw [mul_zero, smul_eq_mul] at hsub
    have heq : (∫ z : ℝ, (y * z) ^ (s - 1) * (y⁻¹ * f ((y * z) / y) * g y) ∂μ₀) =
        (∫ z : ℝ, z ^ (s - 1) * f z ∂μ₀) * (y⁻¹ * (y ^ (s - 1) * g y)) := by
      rw [← MeasureTheory.integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
      have hz0 : 0 < z := Set.mem_Ioi.mp hz
      rw [Real.mul_rpow hy0.le hz0.le, mul_div_cancel_left₀ z hy0.ne']
      ring
    have hmul := congrArg (y * ·) hsub
    rw [← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul, heq] at hmul
    rw [← hmul, mellinTransformFun_def]
    calc
      y * ((∫ z : ℝ, z ^ (s - 1) * f z ∂μ₀) * (y⁻¹ * (y ^ (s - 1) * g y)))
          = (y * y⁻¹) * ((∫ z : ℝ, z ^ (s - 1) * f z ∂μ₀) * (y ^ (s - 1) * g y)) := by ring
      _ = (∫ z : ℝ, z ^ (s - 1) * f z ∂μ₀) * (y ^ (s - 1) * g y) := by
          rw [mul_inv_cancel₀ hy0.ne', one_mul]
  rw [MeasureTheory.integral_congr_ae hinner, MeasureTheory.integral_const_mul]
  dsimp only [μ₀]
  rw [← mellinTransformFun_def]

/-- The Mellin transform packaged as a non-unital $\mathbb{R}$-algebra homomorphism
$\mathfrak{M} : \mathcal{S}(\mathbb{R}_+) \to C(\mathbb{R})$. -/
noncomputable def mellinTransformAlgHom : SchwartzPos →ₙₐ[ℝ] C(ℝ, ℝ) where
  toFun := mellinTransform
  map_zero' := by
    ext s
    exact mellinTransformFun_zero s
  map_add' f g := by
    ext s
    exact mellinTransformFun_add f g s
  map_smul' c f := by
    ext s
    exact mellinTransformFun_smul c f s
  map_mul' f g := by
    ext s
    exact mellinTransformFun_mul f g s

/-- Evaluation of `Papers.arxiv_2207_10706.mellinTransformAlgHom`. -/
@[simp]
theorem mellinTransformAlgHom_apply (f : SchwartzPos) :
    mellinTransformAlgHom f = mellinTransform f := by
  rfl

end Papers.arxiv_2207_10706
