module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Functionals with extrema
   at reproducing kernels", arXiv:2203.12349, https://arxiv.org/abs/2203.12349, DOI:
   https://doi.org/10.1007/s00039-022-00608-5. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12349.BergmanExtrema
public import Papers.arxiv_2203_12349.HardyBergmanLimit

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Hardy-Space Weak-Type Estimate, Theorem 1.1, and Hardy-to-Bergman Contractivity

This module formalizes Section 3 and the Hardy-space main results of Aleksei Kulikov,
*Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`):

1. **Distribution-function Bergman identity (`main.tex:326--328`)**:
   `hypDistFun_hardyToWeightedBergman_rpow` and
   `norm_rpow_hardyToWeightedBergman_eq_integral_hypDistFun` express `‖f‖_{A^{pr}_r}^{pr}` via
   `r (r - 1) ∫_0^∞ μ(t) t^{r-1} dt`.
2. **Theorem 3.1 (`\label{hardythm}`, `\eqref{hardy bound}`, `main.tex:311--338`)**:
   `hardy_weakType_bound` proves `μ(t) ≤ max (1 / t - 1) 0` for every unit-norm `f ∈ H^p`, with
   equality for `f ≡ 1` (`hardy_weakType_eq_constOne`) and all normalized reproducing kernels
   (`hardy_weakType_eq_reproKernel`).
3. **Remark 3.2 (`main.tex:339--345`)**:
   `tendsto_mul_hypDistFun_add_one`, `tendsto_mul_hypDistFun`, and `sSup_mul_hypDistFun_add_one`
   establish `‖f‖_{H^p}^p = sup_{t : μ(t) > 0} t (μ(t) + 1) = lim_{t → 0⁺} t (μ(t) + 1) =
   lim_{t → 0⁺} t μ(t)` for all `f ∈ H^p`.
4. **Theorem 1.1 (`\label{Hardy}`, `\eqref{hardyineq}`, `\eqref{dG}`,
   `main.tex:224--230, 346--355`)**:
   - Divergence when `lim_{t → 0⁺} G(t) ≠ 0` (`hardy_lintegral_eq_top_of_tendsto_pos`,
     `hardy_lintegral_neg_eq_top_of_tendsto_neg`).
   - Stieltjes layer-cake identity `\eqref{dG}` (`monotoneStieltjes`,
     `hardy_lintegral_eq_stieltjes`).
   - Extremal inequality `hardy_functional_lintegral_le` and Bochner `hardy_functional_integral_le`,
     plus reproducing-kernel equality (`hardy_functional_lintegral_reproKernel`,
     `hardy_functional_integral_reproKernel`).
5. **Hardy-to-Bergman contractivity (`main.tex:238--242`)**:
   `norm_hardyToWeightedBergman_le` proves `‖f‖_{A^{pα}_α} ≤ ‖f‖_{H^p}` for all `0 < p`, `1 < α`,
   with equality on constants (`norm_hardyToWeightedBergman_constOne_smul`) and reproducing kernels
   (`norm_hardyToWeightedBergman_reproKernel`).

## Source correspondence

- `main.tex` (`arXiv:2203.12349`):
  - Section 1, Theorem 1.1 (`\label{Hardy}`, lines 224--230) and Section 3 proof (lines 346--355):
    `hardy_lintegral_eq_top_of_tendsto_pos`, `hardy_lintegral_neg_eq_top_of_tendsto_neg`,
    `hardy_lintegral_eq_stieltjes`, `hardy_functional_lintegral_le`, `hardy_functional_integral_le`,
    `hardy_functional_lintegral_reproKernel`, `hardy_functional_integral_reproKernel`.
  - Section 1, Corollary 1.3 (Hardy-to-Bergman inequality, lines 238--242):
    `norm_hardyToWeightedBergman_le`, `norm_hardyToWeightedBergman_constOne_smul`,
    `norm_hardyToWeightedBergman_reproKernel`.
  - Section 3, Theorem 3.1 (`\label{hardythm}`, lines 311--338):
    `hypDistFun_hardyToWeightedBergman_rpow`,
    `norm_rpow_hardyToWeightedBergman_eq_integral_hypDistFun`,
    `hardy_weakType_bound`, `hardy_weakType_eq_constOne`, `hardy_weakType_eq_reproKernel`.
  - Section 3, Remark 3.2 (lines 339--345):
    `tendsto_mul_hypDistFun_add_one`, `tendsto_mul_hypDistFun`, `sSup_mul_hypDistFun_add_one`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Papers.arxiv_2203_12349

namespace Papers.arxiv_2203_12349

/-! ### 0. Internal Helpers for `Complex.DiskHardySpace p` (`0 < p`) -/

private lemma diskHardy_zero_apply {p : ℝ} [Fact (0 < p)] (z : ℂ) :
    (0 : Complex.DiskHardySpace p) z = 0 := by
  rw [Complex.DiskHardySpace.apply_eq_toPolydisc]
  exact PolydiscHardy.zero_apply (p := p) (d := 1) (fun _ ↦ z)

private lemma hardy_norm_zero {p : ℝ} (hp : 0 < p) :
    let _ : Fact (0 < p) := ⟨hp⟩
    ‖(0 : Complex.DiskHardySpace p)‖ = 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  exact (hardy_norm_eq_zero_iff hp 0).mpr fun z _ ↦ diskHardy_zero_apply z

private lemma hardy_norm_eq_zero_iff_eq_zero {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    let _ : Fact (0 < p) := ⟨hp⟩
    ‖f‖ = 0 ↔ f = 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  rw [hardy_norm_eq_zero_iff hp f]
  exact ⟨fun h ↦ Complex.DiskHardySpace.ext fun z hz ↦ by rw [h z hz, diskHardy_zero_apply],
    fun h z _ ↦ by rw [h, diskHardy_zero_apply]⟩

private lemma diskHardy_ne_zero_of_norm_eq_one {p : ℝ} (hp : 0 < p)
    {f : Complex.DiskHardySpace p} (hf : ‖f‖ = 1) :
    let _ : Fact (0 < p) := ⟨hp⟩
    f ≠ 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  dsimp only
  intro h0
  rw [h0, hardy_norm_zero hp] at hf
  exact zero_ne_one hf

private lemma hypDistFun_diskHardy_zero {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    let _ : Fact (0 < p) := ⟨hp⟩
    hypDistFun (0 : Complex.DiskHardySpace p) p 1 t = 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  dsimp only
  rw [hypDistFun_def]
  have hempty : superlevelSet (0 : Complex.DiskHardySpace p) p 1 t = ∅ := by
    ext z
    simp only [superlevelSet_def, superlevelWeight_def, mem_ofPred_eq, mem_empty_iff_false,
      iff_false, not_and, not_lt]
    intro _
    rw [diskHardy_zero_apply, norm_zero, Real.zero_rpow hp.ne', zero_mul]
    exact ht.le
  rw [hempty, measureReal_empty]

private lemma diskHardy_unit_smul {p : ℝ} (hp : 0 < p) {f : Complex.DiskHardySpace p}
    (hnorm : 0 < ‖f‖) : ‖((‖f‖⁻¹ : ℝ) : ℂ) • f‖ = 1 := by
  rw [hardy_norm_smul hp, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm.le),
    inv_mul_cancel₀ hnorm.ne']

private lemma diskHardy_smul_inv_smul {p : ℝ} {f : Complex.DiskHardySpace p} (hnorm : 0 < ‖f‖) :
    ((‖f‖ : ℝ) : ℂ) • (((‖f‖⁻¹ : ℝ) : ℂ) • f) = f := by
  refine Complex.DiskHardySpace.ext fun z _ ↦ ?_
  rw [Complex.DiskHardySpace.smul_apply, Complex.DiskHardySpace.smul_apply, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm.ne', Complex.ofReal_one, one_mul]

private lemma superlevelWeight_decay {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    ∀ ε > 0, ∃ r < (1 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, r ≤ ‖z‖ →
      superlevelWeight f p 1 z < ε := by
  intro ε hε
  obtain ⟨r, hr1, hr⟩ := tendsto_hardy_weight_zero hp f ε hε
  refine ⟨r, hr1, fun z hz hzr ↦ ?_⟩
  rw [superlevelWeight_def, Real.rpow_one]
  exact hr z hz hzr

private lemma measurable_diskHardy {p : ℝ} (f : Complex.DiskHardySpace p) :
    Measurable (f : ℂ → ℂ) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  have heq : (f : ℂ → ℂ) ⁻¹' U =
      (ball (0 : ℂ) 1 ∩ (f : ℂ → ℂ) ⁻¹' U) ∪
        if (0 : ℂ) ∈ U then (ball (0 : ℂ) 1)ᶜ else ∅ := by
    ext z
    by_cases hz : z ∈ ball (0 : ℂ) 1
    · simp [hz]
    · simp [hz, Complex.DiskHardySpace.eq_zero_of_notMem f hz]
  rw [heq]
  refine (f.continuousOn.isOpen_inter_preimage isOpen_ball hU).measurableSet.union ?_
  split_ifs
  · exact isOpen_ball.measurableSet.compl
  · exact MeasurableSet.empty

private lemma measurable_superlevelWeight_diskHardy {p : ℝ} (f : Complex.DiskHardySpace p) :
    Measurable (superlevelWeight f p 1) := by
  have hfun : superlevelWeight f p 1 = fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (1 : ℝ) :=
    funext fun _ ↦ superlevelWeight_def ..
  rw [hfun]
  exact ((measurable_diskHardy f).norm.pow_const p).mul
    ((measurable_const.sub (continuous_norm.measurable.pow_const 2)).pow_const 1)

private lemma hardyToWeightedBergman_ne_zero {p r : ℝ} (hp : 0 < p) (hr : 1 < r)
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0) :
    hardyToWeightedBergman hp hr f ≠ 0 := by
  let _ : Fact (0 < p) := ⟨hp⟩
  intro h0
  apply hf
  refine Complex.DiskHardySpace.ext fun z hz ↦ ?_
  have hzF := hardyToWeightedBergman_apply_of_mem hp hr f hz
  rw [h0, WeightedBergman.zero_apply] at hzF
  rw [← hzF, diskHardy_zero_apply]

/-! ### 1. Distribution-Function Bergman Identity for Hardy Functions -/

private lemma superlevelWeight_hardyToWeightedBergman {p r : ℝ} (hp : 0 < p) (hr : 1 < r)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    superlevelWeight (hardyToWeightedBergman hp hr f) (p * r) r z =
      (superlevelWeight f p 1 z) ^ r := by
  have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by
    have hlt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith [_root_.norm_nonneg z]
  rw [superlevelWeight_def, superlevelWeight_def, hardyToWeightedBergman_apply_of_mem hp hr f hz,
    Real.rpow_one, Real.mul_rpow (Real.rpow_nonneg (_root_.norm_nonneg _) p) h1z,
    ← Real.rpow_mul (_root_.norm_nonneg _)]

/-- Superlevel distribution scaling between `f : Complex.DiskHardySpace p` and its Bergman
embedding `hardyToWeightedBergman hp hr f : WeightedBergman (p * r) r`. -/
theorem hypDistFun_hardyToWeightedBergman_rpow {p r t : ℝ} (hp : 0 < p) (hr : 1 < r)
    (ht : 0 < t) (f : Complex.DiskHardySpace p) :
    hypDistFun (hardyToWeightedBergman hp hr f) (p * r) r (t ^ r) = hypDistFun f p 1 t := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  rw [hypDistFun_def, hypDistFun_def]
  congr 1
  ext z
  simp only [superlevelSet_def, mem_ofPred_eq]
  refine ⟨fun ⟨hz, hgt⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, hgt⟩ ↦ ⟨hz, ?_⟩⟩
  · rw [superlevelWeight_hardyToWeightedBergman hp hr f hz] at hgt
    by_contra hle
    exact not_le.mpr hgt (Real.rpow_le_rpow (superlevelWeight_nonneg hz) (le_of_not_gt hle) hr0.le)
  · rw [superlevelWeight_hardyToWeightedBergman hp hr f hz]
    exact Real.rpow_lt_rpow ht.le hgt hr0

/-- **Distribution-function Bergman norm identity (`main.tex:327`)**: for `0 < p`, `1 < r`, and
`f : Complex.DiskHardySpace p`,
`‖hardyToWeightedBergman hp hr f‖ ^ (p * r) = r * (r - 1) * ∫ t in Ioi 0, μ(t) * t ^ (r - 1)`. -/
theorem norm_rpow_hardyToWeightedBergman_eq_integral_hypDistFun {p r : ℝ} (hp : 0 < p) (hr : 1 < r)
    (f : Complex.DiskHardySpace p) :
    ‖hardyToWeightedBergman hp hr f‖ ^ (p * r) =
      r * (r - 1) * ∫ t in Ioi (0 : ℝ), hypDistFun f p 1 t * t ^ (r - 1) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hpr : 0 < p * r := mul_pos hp hr0
  have hberg := integral_hypDistFun_weightedBergman hpr hr (hardyToWeightedBergman hp hr f)
  have hnorm : ‖hardyToWeightedBergman hp hr f‖ ^ (p * r) =
      (r - 1) * ∫ s in Ioi (0 : ℝ), hypDistFun (hardyToWeightedBergman hp hr f) (p * r) r s := by
    rw [hberg, mul_div_cancel₀ _ hr1.ne']
  have hsub := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun s : ℝ ↦ hypDistFun (hardyToWeightedBergman hp hr f) (p * r) r s) hr0
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
        (r * t ^ (r - 1)) • hypDistFun (hardyToWeightedBergman hp hr f) (p * r) r (t ^ r) =
      r * ∫ t in Ioi (0 : ℝ), hypDistFun f p 1 t * t ^ (r - 1) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [smul_eq_mul, hypDistFun_hardyToWeightedBergman_rpow hp hr ht f]
    ring
  rw [hnorm, ← hsub, hcongr]
  ring

private lemma integrableOn_hypDistFun_mul_rpow {p r : ℝ} (hp : 0 < p) (hr : 1 < r)
    (f : Complex.DiskHardySpace p) :
    IntegrableOn (fun t : ℝ ↦ hypDistFun f p 1 t * t ^ (r - 1)) (Ioi (0 : ℝ)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hpr : 0 < p * r := mul_pos hp hr0
  have hint := integrableOn_hypDistFun_weightedBergman hpr hr (hardyToWeightedBergman hp hr f)
  have hcomp : IntegrableOn
      (fun t : ℝ ↦ t ^ (r - 1) • hypDistFun (hardyToWeightedBergman hp hr f) (p * r) r (t ^ r))
      (Ioi (0 : ℝ)) :=
    (MeasureTheory.integrableOn_Ioi_comp_rpow_iff'
      (hypDistFun (hardyToWeightedBergman hp hr f) (p * r) r) hr0.ne').mpr hint
  refine hcomp.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, hypDistFun_hardyToWeightedBergman_rpow hp hr ht f, mul_comm]

/-! ### 2. Theorem 3.1: Weak-Type Superlevel Bound for Hardy Spaces -/

private lemma integral_sub_rpow_Ioo {c t₁ r : ℝ} (ht₁ : 0 < t₁) (hr : 1 < r) :
    ∫ t in Ioo (0 : ℝ) t₁, (c / t - 1) * t ^ (r - 1) =
      c * (t₁ ^ (r - 1) / (r - 1)) - t₁ ^ r / r := by
  have hcongr :
      ∫ t in Ioo (0 : ℝ) t₁, (c / t - 1) * t ^ (r - 1) =
      ∫ t in Ioc (0 : ℝ) t₁, (c * t ^ (r - 2) - t ^ (r - 1)) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one ht0.ne',
      show r - 1 - 1 = r - 2 by ring]
  rw [hcongr, ← intervalIntegral.integral_of_le ht₁.le]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ c * t ^ (r - 2)) volume 0 t₁ :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ t ^ (r - 1)) volume 0 t₁ :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), sub_zero, sub_zero]
  have he1 : r - 2 + 1 = r - 1 := by ring
  have he2 : r - 1 + 1 = r := by ring
  rw [he1, he2]

/-- **Theorem 3.1 (`\label{hardythm}`, `\eqref{hardy bound}`, `main.tex:311--338`)**:
for every `0 < p` and unit-norm `f : Complex.DiskHardySpace p`, the hyperbolic measure of the
superlevel set `{z ∈ 𝔻 | |f(z)|^p (1 - |z|^2) > t}` satisfies `μ(t) ≤ max (1 / t - 1) 0` for all
`t > 0`. -/
theorem hardy_weakType_bound {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {f : Complex.DiskHardySpace p} (hf : ‖f‖ = 1) :
    hypDistFun f p 1 t ≤ max (1 / t - 1) 0 := by
  by_contra hnot
  push Not at hnot
  have hgt_sub : 1 / t - 1 < hypDistFun f p 1 t := (le_max_left _ _).trans_lt hnot
  have hgt_zero : 0 < hypDistFun f p 1 t := (le_max_right _ _).trans_lt hnot
  let c : ℝ := t * (hypDistFun f p 1 t + 1)
  have hc_gt : 1 < c := by
    have : 1 / t < hypDistFun f p 1 t + 1 := by linarith
    have hmul := mul_lt_mul_of_pos_left this ht
    rwa [mul_one_div_cancel ht.ne'] at hmul
  have hdecay := superlevelWeight_decay hp f
  have hdiff : DifferentiableOn ℂ (fun z ↦ f z) (ball (0 : ℂ) 1) := f.differentiableOn
  have ht_lt_t0 : t < sSup (superlevelWeight f p 1 '' ball (0 : ℂ) 1) := by
    by_contra hle
    have h0 := hypDistFun_eq_zero_of_sSup_le hp.le zero_le_one hdiff hdecay (le_of_not_gt hle)
    linarith
  have hanti := antitoneOn_monotoneFunc hp.le zero_lt_one hdiff hdecay
  have hlower : ∀ s ∈ Ioo (0 : ℝ) t, c / s - 1 ≤ hypDistFun f p 1 s := by
    intro s hs
    have hmono : monotoneFunc f p 1 t ≤ monotoneFunc f p 1 s :=
      hanti ⟨hs.1, hs.2.trans ht_lt_t0⟩ ⟨ht, ht_lt_t0⟩ hs.2.le
    rw [monotoneFunc_def, monotoneFunc_def, div_one, Real.rpow_one, Real.rpow_one] at hmono
    have hdiv : c / s ≤ hypDistFun f p 1 s + 1 := (div_le_iff₀' hs.1).mpr hmono
    linarith
  have hbound : ∀ (r : ℝ) (hr : 1 < r),
      c * r * t ^ (r - 1) - (r - 1) * t ^ r ≤ ‖hardyToWeightedBergman hp hr f‖ ^ (p * r) := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hr1 : 0 < r - 1 := sub_pos.mpr hr
    rw [norm_rpow_hardyToWeightedBergman_eq_integral_hypDistFun hp hr f]
    have hint_full := integrableOn_hypDistFun_mul_rpow hp hr f
    have hint_sub : IntegrableOn (fun s : ℝ ↦ hypDistFun f p 1 s * s ^ (r - 1)) (Ioo 0 t) :=
      hint_full.mono_set Ioo_subset_Ioi_self
    have hint_low : IntegrableOn (fun s : ℝ ↦ (c / s - 1) * s ^ (r - 1)) (Ioo 0 t) := by
      refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      have h1 : IntervalIntegrable (fun s : ℝ ↦ c * s ^ (r - 2) - s ^ (r - 1)) volume 0 t :=
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c).sub
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine h1.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le ht.le] at hs
      rw [sub_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one hs.1.ne',
        show r - 1 - 1 = r - 2 by ring]
    have hstep1 :
        ∫ s in Ioo (0 : ℝ) t, (c / s - 1) * s ^ (r - 1) ≤
        ∫ s in Ioo (0 : ℝ) t, hypDistFun f p 1 s * s ^ (r - 1) := by
      refine setIntegral_mono_on hint_low hint_sub measurableSet_Ioo fun s hs ↦ ?_
      exact mul_le_mul_of_nonneg_right (hlower s hs) (Real.rpow_nonneg hs.1.le _)
    have hstep2 :
        ∫ s in Ioo (0 : ℝ) t, hypDistFun f p 1 s * s ^ (r - 1) ≤
        ∫ s in Ioi (0 : ℝ), hypDistFun f p 1 s * s ^ (r - 1) := by
      refine setIntegral_mono_set hint_full ?_ Ioo_subset_Ioi_self.eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (hypDistFun_nonneg f p 1 s) (Real.rpow_nonneg hs.le _)
    have heval := integral_sub_rpow_Ioo (c := c) ht hr
    have hmul := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (mul_pos hr0 hr1).le
    rw [heval] at hmul
    have halg : r * (r - 1) * (c * (t ^ (r - 1) / (r - 1)) - t ^ r / r) =
        c * r * t ^ (r - 1) - (r - 1) * t ^ r := by
      field_simp [hr0.ne', hr1.ne']
    linarith
  have hlim_rhs : Tendsto
      (fun r : ℝ ↦ if hr : 1 < r then ‖hardyToWeightedBergman hp hr f‖ ^ (p * r) else 0)
      (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    simpa [hf, Real.one_rpow] using tendsto_norm_rpow_hardyToWeightedBergman hp f
  have hlim_lhs : Tendsto (fun r : ℝ ↦ c * r * t ^ (r - 1) - (r - 1) * t ^ r)
      (𝓝[>] (1 : ℝ)) (𝓝 c) := by
    have h1 : ContinuousAt (fun r : ℝ ↦ c * r * t ^ (r - 1) - (r - 1) * t ^ r) 1 := by
      have hr1 : ContinuousAt (fun r : ℝ ↦ t ^ (r - 1)) 1 :=
        continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl ht.ne')
      have hr2 : ContinuousAt (fun r : ℝ ↦ t ^ r) 1 :=
        continuousAt_const.rpow continuousAt_id (Or.inl ht.ne')
      exact ((continuousAt_const.mul continuousAt_id).mul hr1).sub
        ((continuousAt_id.sub continuousAt_const).mul hr2)
    simpa using h1.tendsto.mono_left nhdsWithin_le_nhds
  have hle_lim : c ≤ 1 := by
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    split_ifs with hr'
    · exact hbound r hr'
    · exact absurd hr hr'
  linarith

/-- Equality in Theorem 3.1 (`\eqref{hardy bound}`) for the constant function `f ≡ 1`. -/
theorem hardy_weakType_eq_constOne {p t : ℝ} (hp : 0 < p) (ht : 0 < t) :
    hypDistFun (hardyConstOne p hp) p 1 t = max (1 / t - 1) 0 := by
  have hcongr : hypDistFun (hardyConstOne p hp) p 1 t = hypDistFun (fun _ ↦ (1 : ℂ)) p 1 t := by
    rw [hypDistFun_def, hypDistFun_def]
    congr 1
    ext z
    simp only [superlevelSet_def, mem_ofPred_eq, superlevelWeight_def]
    refine ⟨fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩⟩
    · rwa [hardyConstOne_apply_of_mem p hp hz] at h
    · rwa [hardyConstOne_apply_of_mem p hp hz]
  rw [hcongr, hypDistFun_const_one p zero_lt_one ht, neg_div, div_one, Real.rpow_neg_one, one_div]

/-- Equality in Theorem 3.1 (`\eqref{hardy bound}`) for every normalized reproducing kernel. -/
theorem hardy_weakType_eq_reproKernel {p t : ℝ} (hp : 0 < p) (ht : 0 < t)
    {w : ℂ} (hw : ‖w‖ < 1) :
    hypDistFun (hardyReproKernel p hp w hw) p 1 t = max (1 / t - 1) 0 := by
  rw [← hardy_weakType_eq_constOne hp ht, hypDistFun_def, hypDistFun_def]
  have h := hypMeasure_superlevel_hardyMoebiusAct hp hw (hardyConstOne p hp) t
  have hset1 :
      superlevelSet (hardyReproKernel p hp w hw) p 1 t =
      {z ∈ ball (0 : ℂ) 1 |
        t < ‖hardyMoebiusAct p hp w hw (hardyConstOne p hp) z‖ ^ p * (1 - ‖z‖ ^ 2)} := by
    ext z
    simp only [superlevelSet_def, superlevelWeight_def, Real.rpow_one, mem_ofPred_eq]
    rfl
  have hset2 :
      superlevelSet (hardyConstOne p hp) p 1 t =
      {z ∈ ball (0 : ℂ) 1 | t < ‖hardyConstOne p hp z‖ ^ p * (1 - ‖z‖ ^ 2)} := by
    ext z
    simp only [superlevelSet_def, superlevelWeight_def, Real.rpow_one, mem_ofPred_eq]
  rw [hset1, hset2, measureReal_def, measureReal_def, h]

/-! ### 3. Remark 3.2: Hyperbolic Superlevel Formula for the $H^p$ Norm -/

private lemma hypDistFun_smul_hardy {p t : ℝ} {c : ℂ} (hc : c ≠ 0)
    (f : Complex.DiskHardySpace p) :
    hypDistFun (c • f : Complex.DiskHardySpace p) p 1 t = hypDistFun f p 1 (t / ‖c‖ ^ p) := by
  have hcp : 0 < ‖c‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hc) p
  rw [hypDistFun_def, hypDistFun_def]
  congr 1
  ext z
  simp only [superlevelSet_def, superlevelWeight_def, mem_ofPred_eq, Real.rpow_one]
  refine ⟨fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩, fun ⟨hz, h⟩ ↦ ⟨hz, ?_⟩⟩
  · rw [Complex.DiskHardySpace.smul_apply, norm_mul,
      Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _), mul_assoc] at h
    exact (div_lt_iff₀' hcp).mpr h
  · rw [Complex.DiskHardySpace.smul_apply, norm_mul,
      Real.mul_rpow (_root_.norm_nonneg c) (_root_.norm_nonneg _), mul_assoc]
    exact (div_lt_iff₀' hcp).mp h

private lemma hypDistFun_eq_unit_rescaled {p : ℝ} {f : Complex.DiskHardySpace p}
    (hnorm_pos : 0 < ‖f‖) (t : ℝ) :
    hypDistFun f p 1 t = hypDistFun (((‖f‖⁻¹ : ℝ) : ℂ) • f : Complex.DiskHardySpace p) p 1
      (t / ‖f‖ ^ p) := by
  conv_lhs => rw [← diskHardy_smul_inv_smul hnorm_pos]
  rw [hypDistFun_smul_hardy (Complex.ofReal_ne_zero.mpr hnorm_pos.ne'),
    Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le]

private lemma tendsto_mul_hypDistFun_add_one_unit {p : ℝ} (hp : 0 < p)
    {f : Complex.DiskHardySpace p} (hf : ‖f‖ = 1) :
    Tendsto (fun t : ℝ ↦ t * (hypDistFun f p 1 t + 1)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  have hdecay := superlevelWeight_decay hp f
  have hdiff : DifferentiableOn ℂ (fun z ↦ f z) (ball (0 : ℂ) 1) := f.differentiableOn
  set t₀ : ℝ := sSup (superlevelWeight f p 1 '' ball (0 : ℂ) 1)
  have hf_ne : f ≠ 0 := diskHardy_ne_zero_of_norm_eq_one hp hf
  have ht₀_pos : 0 < t₀ := by
    obtain ⟨z, hz, hfz⟩ : ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf_ne (Complex.DiskHardySpace.ext fun z hz ↦ by
        rw [hall z hz, diskHardy_zero_apply])
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    have hu_pos : 0 < superlevelWeight f p 1 z := by
      rw [superlevelWeight_def, Real.rpow_one]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p) h1z
    have hbdd := bddAbove_superlevelWeight_of_decay hp.le zero_le_one hdiff hdecay
    exact hu_pos.trans_le (le_csSup hbdd ⟨z, hz, rfl⟩)
  have ht₀_le : t₀ ≤ 1 := by
    refine csSup_le ⟨superlevelWeight f p 1 0, 0, mem_ball_self zero_lt_one, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [superlevelWeight_def, Real.rpow_one]
    have hpt := hardy_point_bound hp f hz
    rwa [hf, Real.one_rpow] at hpt
  have hanti := antitoneOn_monotoneFunc hp.le zero_lt_one hdiff hdecay
  have hle_one : ∀ t ∈ Ioo (0 : ℝ) t₀, t * (hypDistFun f p 1 t + 1) ≤ 1 := by
    intro t ht
    have hwk := hardy_weakType_bound hp ht.1 hf
    have ht1 : t ≤ 1 := ht.2.le.trans ht₀_le
    have hsub : 0 ≤ 1 / t - 1 := by
      rw [sub_nonneg, one_le_div ht.1]; exact ht1
    rw [max_eq_left hsub] at hwk
    have hadd : hypDistFun f p 1 t + 1 ≤ 1 / t := by linarith
    calc t * (hypDistFun f p 1 t + 1) ≤ t * (1 / t) :=
          mul_le_mul_of_nonneg_left hadd ht.1.le
      _ = 1 := mul_one_div_cancel ht.1.ne'
  let S : Set ℝ := (fun t ↦ t * (hypDistFun f p 1 t + 1)) '' Ioo 0 t₀
  have hS_ne : S.Nonempty := ⟨_, ⟨t₀ / 2, ⟨half_pos ht₀_pos, half_lt_self ht₀_pos⟩, rfl⟩⟩
  have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact hle_one t ht⟩
  set L : ℝ := sSup S
  have hL_le : L ≤ 1 := csSup_le hS_ne (by rintro _ ⟨t, ht, rfl⟩; exact hle_one t ht)
  have hL_ge : 1 ≤ L := by
    have hupper : ∀ (r : ℝ) (hr : 1 < r),
        ‖hardyToWeightedBergman hp hr f‖ ^ (p * r) ≤ L * r * t₀ ^ (r - 1) := by
      intro r hr
      have hr0 : 0 < r := zero_lt_one.trans hr
      have hr1 : 0 < r - 1 := sub_pos.mpr hr
      rw [norm_rpow_hardyToWeightedBergman_eq_integral_hypDistFun hp hr f]
      have hsplit :
          ∫ t in Ioi (0 : ℝ), hypDistFun f p 1 t * t ^ (r - 1) =
          ∫ t in Ioo (0 : ℝ) t₀, hypDistFun f p 1 t * t ^ (r - 1) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
          Ioo_subset_Ioi_self ?_
        filter_upwards with t ht
        have ht_ge : t₀ ≤ t := le_of_not_gt fun hlt ↦ ht.2 ⟨ht.1, hlt⟩
        rw [hypDistFun_eq_zero_of_sSup_le hp.le zero_le_one hdiff hdecay ht_ge, zero_mul]
      rw [hsplit]
      have hint_sub : IntegrableOn (fun t : ℝ ↦ hypDistFun f p 1 t * t ^ (r - 1)) (Ioo 0 t₀) :=
        (integrableOn_hypDistFun_mul_rpow hp hr f).mono_set Ioo_subset_Ioi_self
      have hint_hi : IntegrableOn (fun t : ℝ ↦ L * t ^ (r - 2)) (Ioo 0 t₀) := by
        refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀_pos.le]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul L
      have hmono_int :
          ∫ t in Ioo (0 : ℝ) t₀, hypDistFun f p 1 t * t ^ (r - 1) ≤
          ∫ t in Ioo (0 : ℝ) t₀, L * t ^ (r - 2) := by
        refine setIntegral_mono_on hint_sub hint_hi measurableSet_Ioo fun t ht ↦ ?_
        have hle_L : t * (hypDistFun f p 1 t + 1) ≤ L := le_csSup hS_bdd ⟨t, ht, rfl⟩
        have hmu_le : hypDistFun f p 1 t ≤ L / t := by
          have : t * hypDistFun f p 1 t ≤ L := by nlinarith [ht.1]
          exact (le_div_iff₀' ht.1).mpr this
        calc hypDistFun f p 1 t * t ^ (r - 1)
            ≤ (L / t) * t ^ (r - 1) :=
              mul_le_mul_of_nonneg_right hmu_le (Real.rpow_nonneg ht.1.le _)
          _ = L * t ^ (r - 2) := by
              rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one ht.1.ne',
                show r - 1 - 1 = r - 2 by ring]
      have heval : ∫ t in Ioo (0 : ℝ) t₀, L * t ^ (r - 2) = L * (t₀ ^ (r - 1) / (r - 1)) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le ht₀_pos.le,
          intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          Real.zero_rpow (by linarith), sub_zero, show r - 2 + 1 = r - 1 by ring]
      have hmul := mul_le_mul_of_nonneg_left hmono_int (mul_pos hr0 hr1).le
      rw [heval] at hmul
      have halg : r * (r - 1) * (L * (t₀ ^ (r - 1) / (r - 1))) = L * r * t₀ ^ (r - 1) := by
        field_simp [hr1.ne']
      linarith
    have hlim_lhs : Tendsto
        (fun r : ℝ ↦ if hr : 1 < r then ‖hardyToWeightedBergman hp hr f‖ ^ (p * r) else 0)
        (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa [hf, Real.one_rpow] using tendsto_norm_rpow_hardyToWeightedBergman hp f
    have hlim_rhs : Tendsto (fun r : ℝ ↦ L * r * t₀ ^ (r - 1)) (𝓝[>] (1 : ℝ)) (𝓝 L) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ L * r * t₀ ^ (r - 1)) 1 :=
        (continuousAt_const.mul continuousAt_id).mul
          (continuousAt_const.rpow (continuousAt_id.sub continuousAt_const) (Or.inl ht₀_pos.ne'))
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    split_ifs with hr'
    · exact hupper r hr'
    · exact absurd hr hr'
  have hL_eq : L = 1 := le_antisymm hL_le hL_ge
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup hS_ne (show L - ε < L by linarith)
  rw [hL_eq] at hy_gt
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Iio_mem_nhds ht₁.1] with t ht_lt ht_pos
  have ht_mem : t ∈ Ioo (0 : ℝ) t₀ := ⟨ht_pos, ht_lt.trans ht₁.2⟩
  have hge : t₁ * (hypDistFun f p 1 t₁ + 1) ≤ t * (hypDistFun f p 1 t + 1) := by
    have hm := hanti ht_mem ht₁ ht_lt.le
    simpa [monotoneFunc_def] using hm
  have hle := hle_one t ht_mem
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Remark 3.2 (first limit, `main.tex:342`)**: for every `0 < p` and
`f : Complex.DiskHardySpace p`, `t * (μ(t) + 1) → ‖f‖ ^ p` as `t → 0⁺`. -/
theorem tendsto_mul_hypDistFun_add_one {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    Tendsto (fun t : ℝ ↦ t * (hypDistFun f p 1 t + 1)) (𝓝[>] (0 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  let _ : Fact (0 < p) := ⟨hp⟩
  by_cases hf0 : f = 0
  · subst hf0
    rw [hardy_norm_zero hp, Real.zero_rpow hp.ne']
    have hid : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hypDistFun_diskHardy_zero hp ht, zero_add, mul_one]
  · have hnorm_pos : 0 < ‖f‖ := lt_of_le_of_ne (hardy_norm_nonneg p f)
      (Ne.symm ((hardy_norm_eq_zero_iff_eq_zero hp f).not.mpr hf0))
    have hunit := tendsto_mul_hypDistFun_add_one_unit hp (diskHardy_unit_smul hp hnorm_pos)
    have hfp : 0 < ‖f‖ ^ p := Real.rpow_pos_of_pos hnorm_pos p
    have hscale : Tendsto (fun t : ℝ ↦ t / ‖f‖ ^ p) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ ↦ t / ‖f‖ ^ p) 0 :=
          continuousAt_id.div_const (‖f‖ ^ p)
        simpa [zero_div] using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact div_pos ht hfp
    have hcomp := (hunit.comp hscale).const_mul (‖f‖ ^ p)
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    dsimp [Function.comp_def]
    rw [hypDistFun_eq_unit_rescaled hnorm_pos t]
    field_simp [hfp.ne']

/-- **Remark 3.2 (second limit, `main.tex:342`)**: for every `0 < p` and
`f : Complex.DiskHardySpace p`, `t * μ(t) → ‖f‖ ^ p` as `t → 0⁺`. -/
theorem tendsto_mul_hypDistFun {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    Tendsto (fun t : ℝ ↦ t * hypDistFun f p 1 t) (𝓝[>] (0 : ℝ)) (𝓝 (‖f‖ ^ p)) := by
  have h1 := tendsto_mul_hypDistFun_add_one hp f
  have h2 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  simpa [mul_add, mul_one, add_sub_cancel_right] using h1.sub h2

/-- **Remark 3.2 (supremum formula, `main.tex:342`)**: for every `0 < p` and
`f : Complex.DiskHardySpace p`, `sup_{t > 0, μ(t) > 0} t * (μ(t) + 1) = ‖f‖ ^ p`. -/
theorem sSup_mul_hypDistFun_add_one {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    sSup {y : ℝ | ∃ t : ℝ, 0 < t ∧ 0 < hypDistFun f p 1 t ∧
      y = t * (hypDistFun f p 1 t + 1)} = ‖f‖ ^ p := by
  let _ : Fact (0 < p) := ⟨hp⟩
  by_cases hf0 : f = 0
  · subst hf0
    have hempty : {y : ℝ | ∃ t : ℝ, 0 < t ∧
        0 < hypDistFun (0 : Complex.DiskHardySpace p) p 1 t ∧
        y = t * (hypDistFun (0 : Complex.DiskHardySpace p) p 1 t + 1)} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro t ht hpos
      linarith [hypDistFun_diskHardy_zero hp ht]
    rw [hempty, Real.sSup_empty, hardy_norm_zero hp, Real.zero_rpow hp.ne']
  · have hnorm_pos : 0 < ‖f‖ := lt_of_le_of_ne (hardy_norm_nonneg p f)
      (Ne.symm ((hardy_norm_eq_zero_iff_eq_zero hp f).not.mpr hf0))
    have hfp : 0 < ‖f‖ ^ p := Real.rpow_pos_of_pos hnorm_pos p
    let g : Complex.DiskHardySpace p := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hg_norm : ‖g‖ = 1 := diskHardy_unit_smul hp hnorm_pos
    let S : Set ℝ := {y : ℝ | ∃ t : ℝ, 0 < t ∧ 0 < hypDistFun f p 1 t ∧
      y = t * (hypDistFun f p 1 t + 1)}
    have hS_ub : ∀ y ∈ S, y ≤ ‖f‖ ^ p := by
      rintro y ⟨t, ht, hpos, rfl⟩
      have hwk := hardy_weakType_bound hp (div_pos ht hfp) hg_norm
      rw [← hypDistFun_eq_unit_rescaled hnorm_pos t] at hwk
      have hsub_pos : 0 < 1 / (t / ‖f‖ ^ p) - 1 := by
        by_contra hle
        rw [max_eq_right (le_of_not_gt hle)] at hwk
        linarith
      rw [max_eq_left hsub_pos.le] at hwk
      have hadd : hypDistFun f p 1 t + 1 ≤ ‖f‖ ^ p / t := by
        have h1 : 1 / (t / ‖f‖ ^ p) = ‖f‖ ^ p / t := by field_simp [ht.ne', hfp.ne']
        linarith
      calc t * (hypDistFun f p 1 t + 1) ≤ t * (‖f‖ ^ p / t) :=
            mul_le_mul_of_nonneg_left hadd ht.le
        _ = ‖f‖ ^ p := mul_div_cancel₀ _ ht.ne'
    have hlim := tendsto_mul_hypDistFun_add_one hp f
    have hlim_mu := tendsto_mul_hypDistFun hp f
    have hS_ne : S.Nonempty := by
      have hev := (hlim_mu.eventually (Ioi_mem_nhds (half_lt_self hfp))).and self_mem_nhdsWithin
      obtain ⟨t, ht_gt, ht_pos⟩ := hev.exists
      have hmu_pos : 0 < hypDistFun f p 1 t := by
        by_contra hle
        have : t * hypDistFun f p 1 t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hle)
        linarith [half_pos hfp]
      exact ⟨t * (hypDistFun f p 1 t + 1), t, ht_pos, hmu_pos, rfl⟩
    apply le_antisymm
    · exact csSup_le hS_ne hS_ub
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hev1 := hlim.eventually (Ioi_mem_nhds (show ‖f‖ ^ p - ε < ‖f‖ ^ p by linarith))
      have hev2 := hlim_mu.eventually (Ioi_mem_nhds (half_lt_self hfp))
      obtain ⟨t, ⟨ht1, ht2⟩, ht_pos⟩ := (hev1.and hev2).and self_mem_nhdsWithin |>.exists
      have hmu_pos : 0 < hypDistFun f p 1 t := by
        by_contra hle
        have : t * hypDistFun f p 1 t ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos ht_pos.le (le_of_not_gt hle)
        linarith [half_pos hfp]
      have hmem : t * (hypDistFun f p 1 t + 1) ∈ S := ⟨t, ht_pos, hmu_pos, rfl⟩
      have hle_sup := le_csSup ⟨‖f‖ ^ p, hS_ub⟩ hmem
      linarith

/-! ### 4. Theorem 1.1: Monotone Functionals on Hardy Spaces -/

private lemma hypMeasure_zero_set_diskHardy {p : ℝ} (hp : 0 < p)
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0) :
    hypMeasure {z ∈ ball (0 : ℂ) 1 | f z = 0} = 0 := by
  let F := hardyToWeightedBergman hp one_lt_two f
  have hF_ne : F ≠ 0 := hardyToWeightedBergman_ne_zero hp one_lt_two hf
  have hset : {z ∈ ball (0 : ℂ) 1 | f z = 0} = {z ∈ ball (0 : ℂ) 1 | F z = 0} := by
    ext z
    simp only [mem_ofPred_eq]
    exact ⟨fun ⟨hz, hfz⟩ ↦ ⟨hz, by
        rw [hardyToWeightedBergman_apply_of_mem hp one_lt_two f hz, hfz]⟩,
      fun ⟨hz, hFz⟩ ↦ ⟨hz, by
        rwa [hardyToWeightedBergman_apply_of_mem hp one_lt_two f hz] at hFz⟩⟩
  rw [hset]
  exact hypMeasure_zero_set_weightedBergman (mul_pos hp two_pos) one_lt_two hF_ne

/-- **Theorem 1.1 divergence case (`lim_{t → 0⁺} G(t) > 0`, `main.tex:346`)**:
if `Tendsto G (𝓝[>] 0) (𝓝 L)` with `0 < L` and `f ≠ 0`, then
`∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p 1 z)) ∂hypMeasure = ⊤`. -/
theorem hardy_lintegral_eq_top_of_tendsto_pos {p L : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0) (hL : 0 < L)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 L)) :
    ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p 1 z)) ∂hypMeasure = ⊤ := by
  let F := hardyToWeightedBergman hp one_lt_two f
  have hF_ne : F ≠ 0 := hardyToWeightedBergman_ne_zero hp one_lt_two hf
  let G₂ : ℝ → ℝ := fun t ↦ G (t ^ (1 / 2 : ℝ))
  have hG₂ : Tendsto G₂ (𝓝[>] 0) (𝓝 L) := by
    refine hG.comp ?_
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (Ici 0) 0 :=
        continuousWithinAt_id.rpow_const (Or.inr (by norm_num))
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Real.rpow_pos_of_pos ht _
  have htop := bergman_lintegral_eq_top_of_tendsto_pos (mul_pos hp two_pos) one_lt_two hF_ne hL hG₂
  rw [← htop]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_ball_hypMeasure] with z hz
  dsimp [G₂, F]
  rw [superlevelWeight_hardyToWeightedBergman hp one_lt_two f hz,
    ← Real.rpow_mul (superlevelWeight_nonneg hz),
    show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]

/-- **Theorem 1.1 divergence case (`lim_{t → 0⁺} G(t) < 0`, `main.tex:346`)**:
if `Tendsto G (𝓝[>] 0) (𝓝 L)` with `L < 0` and `f ≠ 0`, then
`∫⁻ z, ENNReal.ofReal (-G (superlevelWeight f p 1 z)) ∂hypMeasure = ⊤`. -/
theorem hardy_lintegral_neg_eq_top_of_tendsto_neg {p L : ℝ} {G : ℝ → ℝ} (hp : 0 < p)
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0) (hL : L < 0)
    (hG : Tendsto G (𝓝[>] 0) (𝓝 L)) :
    ∫⁻ z, ENNReal.ofReal (-G (superlevelWeight f p 1 z)) ∂hypMeasure = ⊤ :=
  hardy_lintegral_eq_top_of_tendsto_pos hp hf (neg_pos.mpr hL) hG.neg

private lemma monotoneOn_nonneg_of_tendsto_zero {G : ℝ → ℝ} (hG : MonotoneOn G (Ici 0))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) {t : ℝ} (ht : 0 < t) : 0 ≤ G t := by
  refine le_of_tendsto hG0 ?_
  filter_upwards [Ioo_mem_nhdsGT ht] with s hs
  exact hG hs.1.le ht.le hs.2.le

private lemma monotone_clamp_nonneg {G : ℝ → ℝ} (hG : MonotoneOn G (Ici 0)) :
    Monotone (fun x : ℝ ↦ if 0 ≤ x then G x else G 0) := by
  intro x y hxy
  dsimp only
  split_ifs with hx hy hy
  · exact hG hx hy hxy
  · exact absurd (hx.trans hxy) hy
  · exact hG le_rfl hy hy
  · exact le_rfl

/-- Right-continuous Stieltjes regularization of a monotone function `G` on `[0, ∞)` satisfying
`Tendsto G (𝓝[>] 0) (𝓝 0)`, extended by `0` on `(-∞, 0]`. -/
def monotoneStieltjes (G : ℝ → ℝ) (hG : MonotoneOn G (Ici 0))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) : StieltjesFunction ℝ where
  toFun x := if 0 ≤ x then sInf (G '' Ioi x) else 0
  mono' := by
    intro x y hxy
    have hbdd : ∀ z : ℝ, 0 ≤ z → BddBelow (G '' Ioi z) := fun z hz ↦
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact monotoneOn_nonneg_of_tendsto_zero hG hG0 (hz.trans_lt hs)⟩
    have hne : ∀ z : ℝ, (G '' Ioi z).Nonempty := fun z ↦ ⟨G (z + 1), z + 1, lt_add_one z, rfl⟩
    dsimp only
    split_ifs with hx hy hy
    · exact csInf_le_csInf (hbdd x hx) (hne y) (image_mono (Ioi_subset_Ioi hxy))
    · exact absurd (hx.trans hxy) hy
    · exact le_csInf (hne y) (by
        rintro _ ⟨s, hs, rfl⟩; exact monotoneOn_nonneg_of_tendsto_zero hG hG0 (hy.trans_lt hs))
    · exact le_rfl
  right_continuous' := by
    intro x
    have hbdd : ∀ z : ℝ, 0 ≤ z → BddBelow (G '' Ioi z) := fun z hz ↦
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact monotoneOn_nonneg_of_tendsto_zero hG hG0 (hz.trans_lt hs)⟩
    have hne : ∀ z : ℝ, (G '' Ioi z).Nonempty := fun z ↦ ⟨G (z + 1), z + 1, lt_add_one z, rfl⟩
    change Tendsto (fun y : ℝ ↦ if 0 ≤ y then sInf (G '' Ioi y) else 0) (𝓝[≥] x)
      (𝓝 (if 0 ≤ x then sInf (G '' Ioi x) else 0))
    by_cases hx : 0 ≤ x
    · rw [Metric.tendsto_nhds]
      intro ε hε
      simp only [hx, ↓reduceIte]
      obtain ⟨_, ⟨t, ht, rfl⟩, ht_lt⟩ := exists_lt_of_csInf_lt (hne x)
        (show sInf (G '' Ioi x) < sInf (G '' Ioi x) + ε by linarith)
      filter_upwards [Ico_mem_nhdsGE ht] with y hy
      have hy0 : 0 ≤ y := hx.trans hy.1
      simp only [hy0, ↓reduceIte, Real.dist_eq, abs_lt]
      have hge : sInf (G '' Ioi x) ≤ sInf (G '' Ioi y) :=
        csInf_le_csInf (hbdd x hx) (hne y) (image_mono (Ioi_subset_Ioi hy.1))
      have hle : sInf (G '' Ioi y) ≤ G t := csInf_le (hbdd y hy0) ⟨t, hy.2, rfl⟩
      constructor <;> linarith
    · simp only [hx, ↓reduceIte]
      have hlt : x < 0 := lt_of_not_ge hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsGE hlt] with y hy
      simp [not_le.mpr hy.2]

/-- The Stieltjes regularization `monotoneStieltjes G hG hG0` vanishes at `0`. -/
theorem monotoneStieltjes_zero (G : ℝ → ℝ) (hG : MonotoneOn G (Ici 0))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) :
    monotoneStieltjes G hG hG0 0 = 0 := by
  change (if (0 : ℝ) ≤ 0 then sInf (G '' Ioi 0) else 0) = 0
  simp only [le_rfl, ↓reduceIte]
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨t, ht_lt, ht_pos⟩ :=
      (hG0.eventually (Iio_mem_nhds hε)).and self_mem_nhdsWithin |>.exists
    have hbdd : BddBelow (G '' Ioi (0 : ℝ)) :=
      ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact monotoneOn_nonneg_of_tendsto_zero hG hG0 hs⟩
    have hle : sInf (G '' Ioi 0) ≤ G t := csInf_le hbdd ⟨t, ht_pos, rfl⟩
    linarith
  · exact le_csInf ⟨G 1, 1, zero_lt_one, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact monotoneOn_nonneg_of_tendsto_zero hG hG0 hs)

private lemma monotoneStieltjes_eq_of_continuousAt {G : ℝ → ℝ} (hG : MonotoneOn G (Ici 0))
    (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) (hcont : ContinuousAt G x) :
    monotoneStieltjes G hG hG0 x = G x := by
  change (if 0 ≤ x then sInf (G '' Ioi x) else 0) = G x
  simp only [hx.le, ↓reduceIte]
  have hbdd : BddBelow (G '' Ioi x) :=
    ⟨G x, by rintro _ ⟨s, hs, rfl⟩; exact hG hx.le (hx.trans hs).le hs.le⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev := (hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi x))).eventually
      (Iio_mem_nhds (show G x < G x + ε by linarith))
    obtain ⟨s, hs_lt, hs_gt⟩ := hev.and (self_mem_nhdsWithin (s := Ioi x)) |>.exists
    exact (csInf_le hbdd ⟨s, hs_gt, rfl⟩).trans hs_lt.le
  · exact le_csInf ⟨G (x + 1), x + 1, lt_add_one x, rfl⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact hG hx.le (hx.trans hs).le hs.le)

private lemma countable_not_continuousAt_of_monotoneOn {G : ℝ → ℝ} (hG : MonotoneOn G (Ici 0)) :
    {x : ℝ | 0 < x ∧ ¬ContinuousAt G x}.Countable := by
  refine (monotone_clamp_nonneg hG).countable_not_continuousAt.mono ?_
  intro x ⟨hx, hnc⟩ hcont'
  apply hnc
  refine hcont'.congr ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [hy.le]

/-- **Stieltjes layer-cake identity (`\eqref{dG}`, `main.tex:348`)**: for `0 < p`, increasing
`G` on `[0, ∞)` with `lim_{t → 0⁺} G(t) = 0`, and nonzero `f : Complex.DiskHardySpace p`,
`∫⁻ z, ENNReal.ofReal (G (u z)) ∂hypMeasure = ∫⁻ t in Ioi 0, ENNReal.ofReal (μ(t)) ∂dG(t)`. -/
theorem hardy_lintegral_eq_stieltjes {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0) :
    ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p 1 z)) ∂hypMeasure =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (hypDistFun f p 1 t)
        ∂(monotoneStieltjes G hG hG0).measure := by
  let S := monotoneStieltjes G hG hG0
  let u : ℂ → ℝ := superlevelWeight f p 1
  have hdecay := superlevelWeight_decay hp f
  have hdiff : DifferentiableOn ℂ (fun z ↦ f z) (ball (0 : ℂ) 1) := f.differentiableOn
  have hae_pos : ∀ᵐ z ∂hypMeasure, z ∈ ball (0 : ℂ) 1 ∧ 0 < u z := by
    have hZ0 : hypMeasure {z ∈ ball (0 : ℂ) 1 | f z = 0} = 0 :=
      hypMeasure_zero_set_diskHardy hp hf
    filter_upwards [ae_mem_ball_hypMeasure, compl_mem_ae_iff.mpr hZ0] with z hz hnotZ
    have hfz : f z ≠ 0 := fun h0 ↦ hnotZ ⟨hz, h0⟩
    have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hz]
    exact ⟨hz, by
      dsimp [u]; rw [superlevelWeight_def, Real.rpow_one]
      exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p) h1z⟩
  have hbad_null : hypMeasure (u ⁻¹' {x : ℝ | 0 < x ∧ ¬ContinuousAt G x} ∩ ball (0 : ℂ) 1) = 0 := by
    have hcount := countable_not_continuousAt_of_monotoneOn hG
    have hsub : u ⁻¹' {x : ℝ | 0 < x ∧ ¬ContinuousAt G x} ∩ ball (0 : ℂ) 1 ⊆
        ⋃ t ∈ {x : ℝ | 0 < x ∧ ¬ContinuousAt G x}, {z ∈ ball (0 : ℂ) 1 | u z = t} := by
      intro z ⟨hzu, hzb⟩
      exact mem_biUnion hzu ⟨hzb, rfl⟩
    refine measure_mono_null hsub (measure_biUnion_null_iff hcount |>.mpr fun t ht ↦ ?_)
    exact hypMeasure_levelSet_eq_zero hp.le zero_lt_one hdiff ht.1 hdecay
  have hae_eq :
      (fun z ↦ ENNReal.ofReal (G (u z))) =ᵐ[hypMeasure] fun z ↦ ENNReal.ofReal (S (u z)) := by
    filter_upwards [hae_pos, compl_mem_ae_iff.mpr hbad_null] with z ⟨hzb, huz⟩ hgood
    have hcont : ContinuousAt G (u z) := by
      by_contra hnc
      exact hgood ⟨⟨huz, hnc⟩, hzb⟩
    rw [monotoneStieltjes_eq_of_continuousAt hG hG0 huz hcont]
  rw [lintegral_congr_ae hae_eq]
  have hu_meas : Measurable u := measurable_superlevelWeight_diskHardy f
  have hstep1 :
      ∫⁻ z, ENNReal.ofReal (S (u z)) ∂hypMeasure =
      ∫⁻ z, ∫⁻ t in Ioi (0 : ℝ),
        ({p : ℂ × ℝ | p.2 ≤ u p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t))
        ∂S.measure ∂hypMeasure := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_pos] with z ⟨_, huz⟩
    have hset : ∀ t : ℝ, t ∈ Ioi (0 : ℝ) →
        ({p : ℂ × ℝ | p.2 ≤ u p.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t)) =
        (Ioc (0 : ℝ) (u z)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t := fun t ht ↦ by
      by_cases hle : t ≤ u z
      · rw [indicator_of_mem (show (z, t) ∈ {p : ℂ × ℝ | p.2 ≤ u p.1} from hle),
          indicator_of_mem (show t ∈ Ioc (0 : ℝ) (u z) from ⟨ht, hle⟩)]
      · rw [indicator_of_notMem (show (z, t) ∉ {p : ℂ × ℝ | p.2 ≤ u p.1} from hle),
          indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (u z) from fun h ↦ hle h.2)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hset,
      lintegral_indicator measurableSet_Ioc, setLIntegral_const, one_mul,
      Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self,
      S.measure_Ioc 0 (u z), monotoneStieltjes_zero G hG hG0, sub_zero]
  rw [hstep1]
  have hmeas_prod : AEMeasurable
      (fun p : ℂ × ℝ ↦ {q : ℂ × ℝ | q.2 ≤ u q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) p)
      (hypMeasure.prod (S.measure.restrict (Ioi (0 : ℝ)))) :=
    aemeasurable_const.indicator (measurableSet_le measurable_snd (hu_meas.comp measurable_fst))
  rw [lintegral_lintegral_swap hmeas_prod]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hind : ∀ z : ℂ,
      {q : ℂ × ℝ | q.2 ≤ u q.1}.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, t) =
      {z : ℂ | t ≤ u z}.indicator (fun _ ↦ (1 : ℝ≥0∞)) z := fun _ ↦ rfl
  simp_rw [hind]
  have hnull_eq : hypMeasure {z ∈ ball (0 : ℂ) 1 | u z = t} = 0 :=
    hypMeasure_levelSet_eq_zero hp.le zero_lt_one hdiff ht hdecay
  have hae_ind :
      {z : ℂ | t ≤ u z}.indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[hypMeasure]
      (superlevelSet f p 1 t).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    filter_upwards [ae_mem_ball_hypMeasure, compl_mem_ae_iff.mpr hnull_eq] with z hzb hne
    have hne' : u z ≠ t := fun heq ↦ hne ⟨hzb, heq⟩
    by_cases hlt : t < u z
    · rw [indicator_of_mem (show z ∈ {z : ℂ | t ≤ u z} from hlt.le),
        indicator_of_mem (show z ∈ superlevelSet f p 1 t from ⟨hzb, hlt⟩)]
    · have hnotle : ¬t ≤ u z := fun hle ↦ hne' (le_antisymm (le_of_not_gt hlt) hle)
      rw [indicator_of_notMem (show z ∉ {z : ℂ | t ≤ u z} from hnotle),
        indicator_of_notMem (show z ∉ superlevelSet f p 1 t from fun h ↦ hlt h.2)]
  rw [lintegral_congr_ae hae_ind,
    lintegral_indicator (isOpen_superlevelSet hp.le zero_le_one f.differentiableOn t).measurableSet,
    setLIntegral_const, one_mul, hypDistFun_def, measureReal_def,
    ENNReal.ofReal_toReal (hypMeasure_superlevelSet_ne_top_of_decay ht hdecay)]

private lemma ae_nonneg_monotoneOn_superlevelWeight {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0) :
    ∀ᵐ z ∂hypMeasure, 0 ≤ G (superlevelWeight f p 1 z) := by
  filter_upwards [ae_mem_ball_hypMeasure,
    compl_mem_ae_iff.mpr (hypMeasure_zero_set_diskHardy hp hf)] with z hzb hnotZ
  have hfz : f z ≠ 0 := fun h0 ↦ hnotZ ⟨hzb, h0⟩
  have h1z : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [_root_.norm_nonneg z, mem_ball_zero_iff.mp hzb]
  have hu_pos : 0 < superlevelWeight f p 1 z := by
    rw [superlevelWeight_def, Real.rpow_one]
    exact mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz) p) h1z
  exact monotoneOn_nonneg_of_tendsto_zero hG hG0 hu_pos

private lemma integrable_monotoneOn_superlevelWeight {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : Complex.DiskHardySpace p} (hf : let _ : Fact (0 < p) := ⟨hp⟩; f ≠ 0)
    (htop : ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p 1 z)) ∂hypMeasure ≠ ⊤) :
    Integrable (fun z ↦ G (superlevelWeight f p 1 z)) hypMeasure := by
  have hnn := ae_nonneg_monotoneOn_superlevelWeight hp hG hG0 hf
  have hG_m : Measurable (fun x : ℝ ↦ if 0 ≤ x then G x else G 0) :=
    (monotone_clamp_nonneg hG).measurable
  have hu_m : AEMeasurable (superlevelWeight f p 1) hypMeasure :=
    (measurable_superlevelWeight_diskHardy f).aemeasurable
  refine ⟨(hG_m.comp_aemeasurable hu_m).aestronglyMeasurable.congr ?_,
    (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr htop)⟩
  filter_upwards [ae_mem_ball_hypMeasure] with z hz
  simp [superlevelWeight_nonneg hz]

/-- **Theorem 1.1 (`\label{Hardy}`, `\eqref{hardyineq}`, `lintegral` form, `main.tex:224--230`)**:
for `0 < p`, increasing `G : [0, ∞) → ℝ` with `lim_{t → 0⁺} G(t) = 0`, and unit-norm
`f : Complex.DiskHardySpace p`,
`∫⁻ z, ENNReal.ofReal (G (|f(z)|^p (1 - |z|^2))) ∂m ≤ ∫⁻ z, ENNReal.ofReal (G (1 - |z|^2)) ∂m`. -/
theorem hardy_functional_lintegral_le {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : Complex.DiskHardySpace p} (hf : ‖f‖ = 1) :
    ∫⁻ z, ENNReal.ofReal (G (superlevelWeight f p 1 z)) ∂hypMeasure ≤
      ∫⁻ z, ENNReal.ofReal (G (superlevelWeight (hardyConstOne p hp) p 1 z)) ∂hypMeasure := by
  have hf_ne := diskHardy_ne_zero_of_norm_eq_one hp hf
  have h1_ne := diskHardy_ne_zero_of_norm_eq_one hp (norm_hardyConstOne p hp)
  rw [hardy_lintegral_eq_stieltjes hp hG hG0 hf_ne,
    hardy_lintegral_eq_stieltjes hp hG hG0 h1_ne]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  rw [hardy_weakType_eq_constOne hp ht]
  exact ENNReal.ofReal_le_ofReal (hardy_weakType_bound hp ht hf)

/-- **Theorem 1.1 (`\label{Hardy}`, `\eqref{hardyineq}`, Bochner integral form)**:
when `G (1 - |z|^2)` is integrable against `hypMeasure`, `G (|f(z)|^p (1 - |z|^2))` is integrable
for every unit-norm `f ∈ H^p` and its integral is maximized at `f ≡ 1`. -/
theorem hardy_functional_integral_le {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {f : Complex.DiskHardySpace p} (hf : ‖f‖ = 1)
    (hG1_int : Integrable (fun z ↦ G (superlevelWeight (hardyConstOne p hp) p 1 z)) hypMeasure) :
    ∫ z, G (superlevelWeight f p 1 z) ∂hypMeasure ≤
      ∫ z, G (superlevelWeight (hardyConstOne p hp) p 1 z) ∂hypMeasure := by
  have hle := hardy_functional_lintegral_le hp hG hG0 hf
  have hf_ne := diskHardy_ne_zero_of_norm_eq_one hp hf
  have h1_ne := diskHardy_ne_zero_of_norm_eq_one hp (norm_hardyConstOne p hp)
  have hnn_f := ae_nonneg_monotoneOn_superlevelWeight hp hG hG0 hf_ne
  have hnn_1 := ae_nonneg_monotoneOn_superlevelWeight hp hG hG0 h1_ne
  have htop_1 : ∫⁻ z, ENNReal.ofReal (G (superlevelWeight (hardyConstOne p hp) p 1 z)) ∂hypMeasure ≠
      ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG1_int hnn_1]
    exact ENNReal.ofReal_ne_top
  have hGf_int := integrable_monotoneOn_superlevelWeight hp hG hG0 hf_ne
    (ne_top_of_le_ne_top htop_1 hle)
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn_1),
    ofReal_integral_eq_lintegral_ofReal hGf_int hnn_f,
    ofReal_integral_eq_lintegral_ofReal hG1_int hnn_1]
  exact hle

/-- Reproducing-kernel equality in Theorem 1.1 (`lintegral` form, `main.tex:249`). -/
theorem hardy_functional_lintegral_reproKernel {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {w : ℂ} (hw : ‖w‖ < 1) :
    ∫⁻ z, ENNReal.ofReal (G (superlevelWeight (hardyReproKernel p hp w hw) p 1 z)) ∂hypMeasure =
      ∫⁻ z, ENNReal.ofReal (G (superlevelWeight (hardyConstOne p hp) p 1 z)) ∂hypMeasure := by
  have hk_ne := diskHardy_ne_zero_of_norm_eq_one hp (norm_hardyReproKernel hp w hw)
  have h1_ne := diskHardy_ne_zero_of_norm_eq_one hp (norm_hardyConstOne p hp)
  rw [hardy_lintegral_eq_stieltjes hp hG hG0 hk_ne,
    hardy_lintegral_eq_stieltjes hp hG hG0 h1_ne]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [hardy_weakType_eq_reproKernel hp ht hw, hardy_weakType_eq_constOne hp ht]

/-- Reproducing-kernel equality in Theorem 1.1 (Bochner integral form, `main.tex:249`). -/
theorem hardy_functional_integral_reproKernel {p : ℝ} (hp : 0 < p) {G : ℝ → ℝ}
    (hG : MonotoneOn G (Ici 0)) (hG0 : Tendsto G (𝓝[>] 0) (𝓝 0))
    {w : ℂ} (hw : ‖w‖ < 1)
    (hG1_int : Integrable (fun z ↦ G (superlevelWeight (hardyConstOne p hp) p 1 z)) hypMeasure) :
    ∫ z, G (superlevelWeight (hardyReproKernel p hp w hw) p 1 z) ∂hypMeasure =
      ∫ z, G (superlevelWeight (hardyConstOne p hp) p 1 z) ∂hypMeasure := by
  have heq := hardy_functional_lintegral_reproKernel hp hG hG0 hw
  have hk_ne := diskHardy_ne_zero_of_norm_eq_one hp (norm_hardyReproKernel hp w hw)
  have h1_ne := diskHardy_ne_zero_of_norm_eq_one hp (norm_hardyConstOne p hp)
  have hnn_k := ae_nonneg_monotoneOn_superlevelWeight hp hG hG0 hk_ne
  have hnn_1 := ae_nonneg_monotoneOn_superlevelWeight hp hG hG0 h1_ne
  have htop_1 : ∫⁻ z, ENNReal.ofReal (G (superlevelWeight (hardyConstOne p hp) p 1 z)) ∂hypMeasure ≠
      ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hG1_int hnn_1]
    exact ENNReal.ofReal_ne_top
  have hGk_int := integrable_monotoneOn_superlevelWeight hp hG hG0 hk_ne (heq.symm ▸ htop_1)
  rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn_k) (integral_nonneg_of_ae hnn_1),
    ofReal_integral_eq_lintegral_ofReal hGk_int hnn_k,
    ofReal_integral_eq_lintegral_ofReal hG1_int hnn_1]
  exact heq

/-! ### 5. Hardy-to-Bergman Contractivity (Corollary 1.3, Hardy Side) -/

private lemma norm_hardyToWeightedBergman_le_of_unit {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {f : Complex.DiskHardySpace p} (hf : ‖f‖ = 1) :
    ‖hardyToWeightedBergman hp hα f‖ ≤ 1 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hpα : 0 < p * α := mul_pos hp hα0
  have hG_mono : MonotoneOn (fun t : ℝ ↦ t ^ α) (Ici 0) :=
    fun x hx y _ hxy ↦ Real.rpow_le_rpow hx hxy hα0.le
  have hG0 : Tendsto (fun t : ℝ ↦ t ^ α) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousWithinAt (fun t : ℝ ↦ t ^ α) (Ici 0) 0 :=
      continuousWithinAt_id.rpow_const (Or.inr hα0.le)
    simpa [Real.zero_rpow hα0.ne'] using
      hcont.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have h1_eq : hardyToWeightedBergman hp hα (hardyConstOne p hp) =
      WeightedBergman.constOne (p * α) α := by
    refine WeightedBergman.ext fun z hz ↦ ?_
    rw [hardyToWeightedBergman_apply_of_mem hp hα _ hz, hardyConstOne_apply_of_mem p hp hz,
      WeightedBergman.constOne_apply_of_mem _ _ hz]
  have hG1_int :
      Integrable (fun z ↦ (superlevelWeight (hardyConstOne p hp) p 1 z) ^ α) hypMeasure := by
    have hint := integrable_superlevelWeight hpα hα (WeightedBergman.constOne (p * α) α)
    refine hint.congr ?_
    filter_upwards [ae_mem_ball_hypMeasure] with z hz
    rw [← h1_eq, superlevelWeight_hardyToWeightedBergman hp hα (hardyConstOne p hp) hz]
  have hineq := hardy_functional_integral_le hp hG_mono hG0 hf hG1_int
  have hlhs : ∫ z, (superlevelWeight f p 1 z) ^ α ∂hypMeasure =
      ‖hardyToWeightedBergman hp hα f‖ ^ (p * α) / (α - 1) := by
    rw [← integral_superlevelWeight hpα hα (hardyToWeightedBergman hp hα f)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_hypMeasure] with z hz
    rw [superlevelWeight_hardyToWeightedBergman hp hα f hz]
  have hrhs : ∫ z, (superlevelWeight (hardyConstOne p hp) p 1 z) ^ α ∂hypMeasure =
      1 / (α - 1) := by
    have hconst := integral_superlevelWeight hpα hα (WeightedBergman.constOne (p * α) α)
    rw [WeightedBergman.norm_constOne hpα hα, Real.one_rpow] at hconst
    rw [← hconst]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_ball_hypMeasure] with z hz
    rw [← h1_eq, superlevelWeight_hardyToWeightedBergman hp hα (hardyConstOne p hp) hz]
  rw [hlhs, hrhs] at hineq
  have hpow_le : ‖hardyToWeightedBergman hp hα f‖ ^ (p * α) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hineq hα1.le
    rwa [div_mul_cancel₀ _ hα1.ne', div_mul_cancel₀ _ hα1.ne'] at hmul
  have hle_rpow := Real.rpow_le_rpow (Real.rpow_nonneg (WeightedBergman.norm_nonneg _) _)
    hpow_le (one_div_nonneg.mpr hpα.le)
  rwa [← Real.rpow_mul (WeightedBergman.norm_nonneg _), mul_one_div_cancel hpα.ne',
    Real.rpow_one, Real.one_rpow] at hle_rpow

/-- **Hardy-to-Bergman contractivity (Corollary 1.3, Hardy side, `main.tex:238--242`)**:
for all `0 < p`, `1 < α`, and `f : Complex.DiskHardySpace p`,
`‖hardyToWeightedBergman hp hα f‖ ≤ ‖f‖`. -/
theorem norm_hardyToWeightedBergman_le {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    (f : Complex.DiskHardySpace p) :
    ‖hardyToWeightedBergman hp hα f‖ ≤ ‖f‖ := by
  let _ : Fact (0 < p) := ⟨hp⟩
  let _ : Fact (0 < p * α) := ⟨mul_pos hp (zero_lt_one.trans hα)⟩
  by_cases hf0 : f = 0
  · subst hf0
    have h0 : hardyToWeightedBergman hp hα 0 = 0 := by
      refine WeightedBergman.ext fun z hz ↦ ?_
      rw [hardyToWeightedBergman_apply_of_mem hp hα 0 hz, diskHardy_zero_apply,
        WeightedBergman.zero_apply]
    rw [h0, WeightedBergman.norm_zero, hardy_norm_zero hp]
  · have hnorm_pos : 0 < ‖f‖ := lt_of_le_of_ne (hardy_norm_nonneg p f)
      (Ne.symm ((hardy_norm_eq_zero_iff_eq_zero hp f).not.mpr hf0))
    let c : ℂ := ((‖f‖⁻¹ : ℝ) : ℂ)
    let g : Complex.DiskHardySpace p := c • f
    have hunit := norm_hardyToWeightedBergman_le_of_unit hp hα (diskHardy_unit_smul hp hnorm_pos)
    have hsmul_eq : hardyToWeightedBergman hp hα g = c • hardyToWeightedBergman hp hα f := by
      refine WeightedBergman.ext fun z hz ↦ ?_
      rw [hardyToWeightedBergman_apply_of_mem hp hα g hz, WeightedBergman.smul_apply,
        hardyToWeightedBergman_apply_of_mem hp hα f hz, Complex.DiskHardySpace.smul_apply]
    rw [hsmul_eq, WeightedBergman.norm_smul] at hunit
    dsimp [c] at hunit
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le)] at hunit
    have hmul := mul_le_mul_of_nonneg_left hunit hnorm_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hnorm_pos.ne', one_mul, mul_one] at hmul

/-- Equality in Hardy-to-Bergman contractivity for every constant function `c • 1`. -/
theorem norm_hardyToWeightedBergman_constOne_smul {p α : ℝ} (hp : 0 < p) (hα : 1 < α) (c : ℂ) :
    ‖hardyToWeightedBergman hp hα (c • hardyConstOne p hp)‖ = ‖c • hardyConstOne p hp‖ := by
  have hpα : 0 < p * α := mul_pos hp (zero_lt_one.trans hα)
  let _ : Fact (0 < p * α) := ⟨hpα⟩
  have heq : hardyToWeightedBergman hp hα (c • hardyConstOne p hp) =
      c • WeightedBergman.constOne (p * α) α := by
    refine WeightedBergman.ext fun z hz ↦ ?_
    rw [hardyToWeightedBergman_apply_of_mem hp hα _ hz, WeightedBergman.smul_apply,
      WeightedBergman.constOne_apply_of_mem _ _ hz, Complex.DiskHardySpace.smul_apply,
      hardyConstOne_apply_of_mem p hp hz]
  rw [heq, WeightedBergman.norm_smul, WeightedBergman.norm_constOne hpα hα,
    hardy_norm_smul hp, norm_hardyConstOne p hp]

/-- Equality in Hardy-to-Bergman contractivity for every normalized reproducing kernel. -/
theorem norm_hardyToWeightedBergman_reproKernel {p α : ℝ} (hp : 0 < p) (hα : 1 < α)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖hardyToWeightedBergman hp hα (hardyReproKernel p hp w hw)‖ =
      ‖hardyReproKernel p hp w hw‖ := by
  have hpα : 0 < p * α := mul_pos hp (zero_lt_one.trans hα)
  have heq : hardyToWeightedBergman hp hα (hardyReproKernel p hp w hw) =
      WeightedBergman.reproKernel (p * α) α hpα w hw := by
    refine WeightedBergman.ext fun z hz ↦ ?_
    rw [hardyToWeightedBergman_apply_of_mem hp hα _ hz,
      hardyReproKernel_apply_of_mem p hp w hw hz,
      WeightedBergman.reproKernel_apply_of_mem (p * α) α hpα w hw hz]
    have hdiv : α / (p * α) = 1 / p := by
      have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
      field_simp [hp.ne', hα0]
    have hdiv2 : 2 * α / (p * α) = 2 / p := by
      have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
      field_simp [hp.ne', hα0]
    rw [hdiv, hdiv2]
  rw [heq, WeightedBergman.norm_reproKernel hpα hα w hw, norm_hardyReproKernel hp w hw]

end Papers.arxiv_2203_12349

end
