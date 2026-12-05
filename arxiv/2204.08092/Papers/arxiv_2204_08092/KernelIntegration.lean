module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith, "The
   Existence and Uniqueness of Solutions for Kernel-Based System Identification",
   arXiv:2204.08092 (v1), https://arxiv.org/abs/2204.08092. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08092.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Kernel Integration and Summation in Mercer RKHSs

Formalization of the kernel integration and summation lemmas in Section 4 and Appendices A--C
of `arXiv:2204.08092v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2204.08092».continuous_kerFun_of_isContMercerKernel`,
  `Papers.«arxiv-2204.08092».continuous_coe_of_isContMercerKernel`: continuity of kernel sections
  and RKHS elements for continuous-time Mercer kernels.
* `Papers.«arxiv-2204.08092».integrable_of_mem_rkhs_of_isContIntegrableKernel`,
  `Papers.«arxiv-2204.08092».integrable_kernelSection_of_isContIntegrableKernel`: integrability of
  every RKHS element and every kernel section when the kernel is integrable.
* `Papers.«arxiv-2204.08092».contKernelSetVec`,
  `Papers.«arxiv-2204.08092».contKernelIntervalVec`,
  `Papers.«arxiv-2204.08092».existsUnique_mem_rkhs_int_kernel_interval`: continuous-time kernel
  interval integration (Lemma 4, `\label{lem:int_kernel_I}`), together with Appendix A dyadic
  Riemann sum convergence (`tendsto_dyadicRiemannSum_contKernelIntervalVec`).
* `Papers.«arxiv-2204.08092».inner_contKernelIntervalVec_inner`,
  `Papers.«arxiv-2204.08092».inner_contKernelIntervalVec_eq_integrals`: inner product of two
  continuous-time kernel interval integrals (Corollary 5, `\label{cor:inner_int_I1_int_I2}`).
* `Papers.«arxiv-2204.08092».summable_kerFun_one_of_isDiscIntegrableKernel`,
  `Papers.«arxiv-2204.08092».summable_of_mem_rkhs_of_isDiscIntegrableKernel`,
  `Papers.«arxiv-2204.08092».discKernelSetVec`,
  `Papers.«arxiv-2204.08092».discKernelIntervalVec`,
  `Papers.«arxiv-2204.08092».existsUnique_mem_rkhs_sum_kernel_interval`: discrete-time kernel
  interval summation (Lemma 6, `\label{lem:sum_kernel_I}`).

## Source correspondence

* `sec_04_ConvolutionContinuity.tex` `\label{lem:int_kernel_I}` (lines 19--34) and
  `sec_99_Appendix.tex` `\label{apn:proof:lem:int_kernel_I}` (lines 3--272): Lemma 4,
  `contKernelIntervalVec`, `contKernelIntervalVec_apply`, `norm_contKernelIntervalVec_sq`,
  `inner_contKernelIntervalVec`, `existsUnique_mem_rkhs_int_kernel_interval`,
  `tendsto_dyadicRiemannSum_contKernelIntervalVec`.
* `sec_04_ConvolutionContinuity.tex` `\label{cor:inner_int_I1_int_I2}` (lines 37--63) and
  `sec_99_Appendix.tex` `\label{apn:proof:cor:inner_int_I1_int_I2}` (lines 276--294): Corollary 5,
  `inner_contKernelIntervalVec_inner_eq_prod`, `inner_contKernelIntervalVec_inner`,
  `inner_contKernelIntervalVec_inner_swap`, `inner_contKernelIntervalVec_eq_integrals`.
* `sec_04_ConvolutionContinuity.tex` `\label{lem:sum_kernel_I}` (lines 66--81) and
  `sec_99_Appendix.tex` `\label{apn:proof:lem:sum_kernel_I}` (lines 299--376): Lemma 6,
  `discKernelIntervalVec`, `discKernelIntervalVec_apply`, `norm_discKernelIntervalVec_sq`,
  `inner_discKernelIntervalVec`, `existsUnique_mem_rkhs_sum_kernel_interval`,
  `tendsto_discKernelIntervalVec_coe_top`.
-/

public section

namespace Papers.arxiv_2204_08092

open MeasureTheory Set Filter ContinuousLinearMap InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### Continuity and integrability in continuous-time Mercer RKHSs -/

section ContMercerContinuity

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

/-- For a continuous-time Mercer kernel `k`, the RKHS kernel feature map
`t ↦ RKHS.kerFun H t 1` is continuous on `TimeCont`. -/
theorem continuous_kerFun_of_isContMercerKernel (hH : IsRKHSWithKernel H k)
    (hk : IsContMercerKernel k) :
    Continuous (fun t : TimeCont ↦ RKHS.kerFun H t 1) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hsq : Continuous (fun t : TimeCont ↦ k t t - 2 * k t t₀ + k t₀ t₀) := by
    have hdiag : Continuous (fun t : TimeCont ↦ k t t) :=
      hk.continuous.comp (continuous_id.prodMk continuous_id)
    have hcross : Continuous (fun t : TimeCont ↦ k t t₀) :=
      hk.continuous.comp (continuous_id.prodMk continuous_const)
    exact (hdiag.sub (continuous_const.mul hcross)).add continuous_const
  have htend_sq : Tendsto (fun t : TimeCont ↦ ‖RKHS.kerFun H t 1 - RKHS.kerFun H t₀ 1‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hEq : (fun t : TimeCont ↦ ‖RKHS.kerFun H t 1 - RKHS.kerFun H t₀ 1‖ ^ 2) =
        fun t : TimeCont ↦ k t t - 2 * k t t₀ + k t₀ t₀ := by
      ext t
      rw [norm_sub_sq_real, hH.norm_kerFun_one_sq, hH.norm_kerFun_one_sq, hH.inner_kerFun_one]
    rw [hEq]
    have hlim := (hsq.continuousAt (x := t₀)).tendsto
    have h0 : k t₀ t₀ - 2 * k t₀ t₀ + k t₀ t₀ = 0 := by ring
    rwa [h0] at hlim
  have htend_norm : Tendsto (fun t : TimeCont ↦ dist (RKHS.kerFun H t 1) (RKHS.kerFun H t₀ 1))
      (𝓝 t₀) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun t ↦ ?_
    rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
  exact tendsto_iff_dist_tendsto_zero.mpr htend_norm

/-- Every element `g : H` of the RKHS of a continuous-time Mercer kernel is a continuous function
on `TimeCont`. -/
theorem continuous_coe_of_isContMercerKernel (hH : IsRKHSWithKernel H k)
    (hk : IsContMercerKernel k) (g : H) :
    Continuous (g : TimeCont → ℝ) := by
  have hEq : (g : TimeCont → ℝ) = fun t : TimeCont ↦ ⟪g, RKHS.kerFun H t 1⟫_ℝ := by
    ext t
    simp
  rw [hEq]
  exact Continuous.inner continuous_const (continuous_kerFun_of_isContMercerKernel hH hk)

end ContMercerContinuity

section ContMeasureHelpers

private theorem measure_timeCont_Iic_lt_top (R : TimeCont) :
    timeContMeasure (Set.Iic R) < ⊤ := by
  have hpre : Set.Iic R = (Subtype.val : TimeCont → ℝ) ⁻¹' Set.Icc (0 : ℝ) R.1 := by
    ext t
    exact ⟨fun h ↦ ⟨t.2, h⟩, fun h ↦ h.2⟩
  rw [hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Icc,
    map_coe_timeContMeasure]
  exact (Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top

private theorem measure_timeCont_Icc_eq {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    timeContMeasure (Set.Icc (⟨a, ha⟩ : TimeCont) ⟨b, ha.trans hab⟩) =
      ENNReal.ofReal (b - a) := by
  have hpre : Set.Icc (⟨a, ha⟩ : TimeCont) ⟨b, ha.trans hab⟩ =
      (Subtype.val : TimeCont → ℝ) ⁻¹' Set.Icc a b := by
    ext t
    exact Iff.rfl
  rw [hpre, ← Measure.map_apply measurable_subtype_coe measurableSet_Icc,
    map_coe_timeContMeasure, Measure.restrict_apply measurableSet_Icc,
    Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Icc a b) ↦ ha.trans hx.1), Real.volume_Icc]

private theorem isCompact_timeCont_Iic (R : TimeCont) :
    IsCompact (Set.Iic R) := by
  have hpre : Set.Iic R = (Subtype.val : TimeCont → ℝ) ⁻¹' Set.Icc (0 : ℝ) R.1 := by
    ext t
    exact ⟨fun h ↦ ⟨t.2, h⟩, fun h ↦ h.2⟩
  rw [hpre]
  exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc

private theorem integrableOn_kerFun_Iic {k : TimeCont → TimeCont → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]
    (hH : IsRKHSWithKernel H k) (hk : IsContMercerKernel k) (R : TimeCont) :
    IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) (Set.Iic R) timeContMeasure := by
  have hcont : Continuous (fun t : TimeCont ↦ RKHS.kerFun H t 1) :=
    continuous_kerFun_of_isContMercerKernel hH hk
  have : IsFiniteMeasure (timeContMeasure.restrict (Set.Iic R)) :=
    ⟨by simpa using measure_timeCont_Iic_lt_top R⟩
  obtain ⟨C, hC⟩ := (isCompact_timeCont_Iic R).exists_bound_of_continuousOn hcont.continuousOn
  refine Integrable.of_bound hcont.aestronglyMeasurable.restrict C ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
  exact hC t ht

private theorem integrableOn_smul_kerFun_Iic {k : TimeCont → TimeCont → ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]
    (hH : IsRKHSWithKernel H k) (hk : IsContMercerKernel k) {v : TimeCont → ℝ}
    (hv_meas : Measurable v) (hv_bdd : ∀ t : TimeCont, |v t| ≤ 1) (R : TimeCont) :
    IntegrableOn (fun t : TimeCont ↦ v t • RKHS.kerFun H t 1) (Set.Iic R) timeContMeasure := by
  have hker := integrableOn_kerFun_Iic hH hk R
  refine hker.norm.mono' ?_ ?_
  · exact (hv_meas.stronglyMeasurable.aestronglyMeasurable.smul
      (continuous_kerFun_of_isContMercerKernel hH hk).aestronglyMeasurable).restrict
  · filter_upwards with t
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hv_bdd t)

end ContMeasureHelpers

section ContIntegrability

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

/-- Quantitative $L^1(\mathbb{R}_+)$ bound for every element `g : H` of the RKHS of a
continuous-time integrable Mercer kernel, proved via test vectors
$\Phi_n = \int_{[0, n]} \mathrm{sgn}(g(s)) \mathbb{k}_s\,\mathrm{d}s \in H$. -/
theorem integral_abs_le_of_mem_rkhs_of_isContIntegrableKernel (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (g : H) :
    Integrable (g : TimeCont → ℝ) timeContMeasure ∧
      ∫ t : TimeCont, |g t| ∂timeContMeasure ≤
        ‖g‖ * Real.sqrt
          (∫ p : TimeCont × TimeCont, |k p.1 p.2| ∂(timeContMeasure.prod timeContMeasure)) := by
  obtain ⟨hk_mercer, hk_int⟩ := (isContIntegrableKernel_iff).mp hk
  have hg_cont : Continuous (g : TimeCont → ℝ) :=
    continuous_coe_of_isContMercerKernel hH hk_mercer g
  let v : TimeCont → ℝ := fun s ↦ if 0 ≤ g s then 1 else -1
  have hv_meas : Measurable v :=
    Measurable.ite (measurableSet_le measurable_const hg_cont.measurable)
      measurable_const measurable_const
  have hv_bdd : ∀ s : TimeCont, |v s| ≤ 1 := fun s ↦ by
    dsimp [v]
    split_ifs <;> norm_num
  have hv_mul : ∀ s : TimeCont, v s * g s = |g s| := fun s ↦ by
    dsimp [v]
    split_ifs with hs
    · rw [one_mul, abs_of_nonneg hs]
    · rw [neg_one_mul, abs_of_neg (not_le.mp hs)]
  let M : ℝ := ∫ p : TimeCont × TimeCont, |k p.1 p.2| ∂(timeContMeasure.prod timeContMeasure)
  let I : ℕ → Set TimeCont := fun n ↦ Set.Iic ⟨(n : ℝ), Nat.cast_nonneg n⟩
  have hI_bound : ∀ n : ℕ, ∫ s in I n, |g s| ∂timeContMeasure ≤ ‖g‖ * Real.sqrt M := by
    intro n
    let f : TimeCont → H := fun s ↦ v s • RKHS.kerFun H s 1
    have hf : IntegrableOn f (I n) timeContMeasure :=
      integrableOn_smul_kerFun_Iic hH hk_mercer hv_meas hv_bdd ⟨(n : ℝ), Nat.cast_nonneg n⟩
    let Φ : H := ∫ s in I n, f s ∂timeContMeasure
    have hΦ_inner_self : ‖Φ‖ ^ 2 =
        ∫ s in I n, ∫ r in I n, v s * v r * k s r ∂timeContMeasure ∂timeContMeasure := by
      rw [← real_inner_self_eq_norm_sq]
      change (innerSL ℝ Φ) (∫ s in I n, f s ∂timeContMeasure) = _
      rw [← ContinuousLinearMap.integral_comp_comm _ hf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [innerSL_apply_apply, real_inner_comm (f s) Φ]
      change (innerSL ℝ (f s)) (∫ r in I n, f r ∂timeContMeasure) = _
      rw [← ContinuousLinearMap.integral_comp_comm _ hf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun r ↦ ?_)
      simp only [innerSL_apply_apply, f, real_inner_smul_left, real_inner_smul_right,
        hH.inner_kerFun_one]
      ring
    have hk_prod_abs : Integrable (fun p : TimeCont × TimeCont ↦ |k p.1 p.2|)
        (timeContMeasure.prod timeContMeasure) := hk_int.abs
    have hvv_prod : IntegrableOn (fun p : TimeCont × TimeCont ↦ v p.1 * v p.2 * k p.1 p.2)
        (I n ×ˢ I n) (timeContMeasure.prod timeContMeasure) := by
      refine hk_prod_abs.integrableOn.mono' ?_ ?_
      · have hm : Measurable (fun p : TimeCont × TimeCont ↦ v p.1 * v p.2 * k p.1 p.2) :=
          ((hv_meas.comp measurable_fst).mul (hv_meas.comp measurable_snd)).mul
            (hk_mercer.continuous.measurable.comp (measurable_fst.prodMk measurable_snd))
        exact hm.aestronglyMeasurable.restrict
      · filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |v p.1| * |v p.2| * |k p.1 p.2|
            ≤ 1 * 1 * |k p.1 p.2| := by
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              exact mul_le_mul (hv_bdd p.1) (hv_bdd p.2) (abs_nonneg _) zero_le_one
          _ = |k p.1 p.2| := by ring
    have hΦ_norm_sq : ‖Φ‖ ^ 2 ≤ M := by
      rw [hΦ_inner_self, ← MeasureTheory.setIntegral_prod _ hvv_prod]
      calc ∫ p in I n ×ˢ I n, v p.1 * v p.2 * k p.1 p.2 ∂(timeContMeasure.prod timeContMeasure)
          ≤ ∫ p in I n ×ˢ I n, |k p.1 p.2| ∂(timeContMeasure.prod timeContMeasure) := by
            refine setIntegral_mono_on hvv_prod hk_prod_abs.integrableOn
              (measurableSet_Iic.prod measurableSet_Iic) fun p _ ↦ ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            calc |v p.1| * |v p.2| * |k p.1 p.2|
                ≤ 1 * 1 * |k p.1 p.2| := by
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  exact mul_le_mul (hv_bdd p.1) (hv_bdd p.2) (abs_nonneg _) zero_le_one
              _ = |k p.1 p.2| := by ring
        _ ≤ M :=
          setIntegral_le_integral hk_prod_abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    have hΦ_norm : ‖Φ‖ ≤ Real.sqrt M := by
      calc ‖Φ‖ = Real.sqrt (‖Φ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg Φ)).symm
        _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hΦ_norm_sq
    have hg_int : ∫ s in I n, |g s| ∂timeContMeasure = ⟪g, Φ⟫_ℝ := by
      change _ = (innerSL ℝ g) (∫ s in I n, f s ∂timeContMeasure)
      rw [← ContinuousLinearMap.integral_comp_comm _ hf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
      simp only [innerSL_apply_apply, f, real_inner_smul_right]
      simp [hv_mul]
    rw [hg_int]
    calc ⟪g, Φ⟫_ℝ ≤ |⟪g, Φ⟫_ℝ| := le_abs_self _
      _ ≤ ‖g‖ * ‖Φ‖ := abs_real_inner_le_norm g Φ
      _ ≤ ‖g‖ * Real.sqrt M := mul_le_mul_of_nonneg_left hΦ_norm (norm_nonneg g)
  have hlin_bound :
      ∫⁻ s : TimeCont, ‖g s‖ₑ ∂timeContMeasure ≤ ENNReal.ofReal (‖g‖ * Real.sqrt M) := by
    have hmono : Monotone (fun n : ℕ ↦ (I n).indicator (fun s : TimeCont ↦ ‖g s‖ₑ)) := by
      intro m n hmn s
      by_cases hs : s ∈ I m
      · have hs' : s ∈ I n := Set.mem_Iic.mpr ((Set.mem_Iic.mp hs).trans
          (Subtype.coe_le_coe.mpr (Nat.cast_le.mpr hmn)))
        simp [hs, hs']
      · simp [hs]
    have hsup : (fun s : TimeCont ↦ ‖g s‖ₑ) =
        fun s : TimeCont ↦ ⨆ n : ℕ, (I n).indicator (fun s : TimeCont ↦ ‖g s‖ₑ) s := by
      ext s
      refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le' (fun _ _ ↦ le_rfl)
        (fun _ _ ↦ bot_le) s)
      obtain ⟨n, hn⟩ := exists_nat_ge s.1
      have hs : s ∈ I n := Set.mem_Iic.mpr (Subtype.coe_le_coe.mpr hn)
      calc ‖g s‖ₑ = (I n).indicator (fun t ↦ ‖g t‖ₑ) s := by simp [hs]
        _ ≤ ⨆ m : ℕ, (I m).indicator (fun t ↦ ‖g t‖ₑ) s :=
          le_iSup (fun m : ℕ ↦ (I m).indicator (fun t : TimeCont ↦ ‖g t‖ₑ) s) n
    rw [hsup, lintegral_iSup
      (fun n ↦ (hg_cont.measurable.eNorm).indicator measurableSet_Iic)
      (fun m n hmn s ↦ hmono hmn s)]
    refine iSup_le fun n ↦ ?_
    rw [lintegral_indicator measurableSet_Iic]
    have hgI : IntegrableOn (g : TimeCont → ℝ) (I n) timeContMeasure := by
      have : IsFiniteMeasure (timeContMeasure.restrict (I n)) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact measure_timeCont_Iic_lt_top ⟨(n : ℝ), Nat.cast_nonneg n⟩⟩
      let Kn : Set TimeCont := Set.Iic ⟨(n : ℝ), Nat.cast_nonneg n⟩
      obtain ⟨C, hC⟩ :=
        (isCompact_timeCont_Iic ⟨(n : ℝ), Nat.cast_nonneg n⟩).exists_bound_of_continuousOn
          hg_cont.continuousOn
      refine Integrable.of_bound hg_cont.aestronglyMeasurable.restrict C ?_
      filter_upwards [ae_restrict_mem measurableSet_Iic] with t (ht : t ∈ Kn)
      exact hC t ht
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hgI]
    simp only [Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hI_bound n)
  have hg_int : Integrable (g : TimeCont → ℝ) timeContMeasure :=
    ⟨hg_cont.aestronglyMeasurable, hlin_bound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hg_int, ?_⟩
  have hofReal : ENNReal.ofReal (∫ t : TimeCont, |g t| ∂timeContMeasure) ≤
      ENNReal.ofReal (‖g‖ * Real.sqrt M) := by
    calc ENNReal.ofReal (∫ t : TimeCont, |g t| ∂timeContMeasure)
        = ∫⁻ t : TimeCont, ‖g t‖ₑ ∂timeContMeasure := by
          simpa only [Real.norm_eq_abs] using ofReal_integral_norm_eq_lintegral_eNorm hg_int
      _ ≤ ENNReal.ofReal (‖g‖ * Real.sqrt M) := hlin_bound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (norm_nonneg g) (Real.sqrt_nonneg M))).mp hofReal

/-- Every element `g : H` of the RKHS of a continuous-time integrable Mercer kernel is integrable
on `timeContMeasure`. -/
theorem integrable_of_mem_rkhs_of_isContIntegrableKernel (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (g : H) :
    Integrable (g : TimeCont → ℝ) timeContMeasure :=
  (integral_abs_le_of_mem_rkhs_of_isContIntegrableKernel hH hk g).1

end ContIntegrability

/-- Every section `kernelSection k t = fun s ↦ k t s` of a continuous-time integrable Mercer
kernel is integrable on `timeContMeasure`. -/
theorem integrable_kernelSection_of_isContIntegrableKernel {k : TimeCont → TimeCont → ℝ}
    (hk : IsContIntegrableKernel k) (t : TimeCont) :
    Integrable (kernelSection k t) timeContMeasure := by
  have hk_mercer : IsContMercerKernel k := ((isContIntegrableKernel_iff).mp hk).1
  let : RKHS ℝ (ContMercerRKHS hk_mercer) TimeCont ℝ := hk_mercer.matrixPosSemidef.rkhs
  have hH : IsRKHSWithKernel (ContMercerRKHS hk_mercer) k :=
    isRKHSWithKernel_mercerRKHS hk_mercer.matrixPosSemidef
  have hg := integrable_of_mem_rkhs_of_isContIntegrableKernel hH hk
    (RKHS.kerFun (ContMercerRKHS hk_mercer) t 1)
  rwa [hH.kerFun_one_coe t] at hg

/-! ### Continuous-time kernel integration over sets and intervals (Lemma 4 & Cor. 5) -/

section ContKernelIntegration

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

private noncomputable def contTruncSet (J : Set TimeCont) (n : ℕ) : Set TimeCont :=
  J ∩ Set.Iic ⟨(n : ℝ), Nat.cast_nonneg n⟩

private theorem measurableSet_contTruncSet {J : Set TimeCont} (hJ : MeasurableSet J) (n : ℕ) :
    MeasurableSet (contTruncSet J n) :=
  hJ.inter measurableSet_Iic

private theorem contTruncSet_mono {J : Set TimeCont} {m n : ℕ} (hmn : m ≤ n) :
    contTruncSet J m ⊆ contTruncSet J n := by
  rintro t ⟨htJ, htm⟩
  refine ⟨htJ, htm.trans ?_⟩
  exact Subtype.coe_le_coe.mpr (Nat.cast_le.mpr hmn)

private theorem integrableOn_kerFun_of_measurableSet (hH : IsRKHSWithKernel H k)
    (hk : IsContMercerKernel k) {A : Set TimeCont} (hA_bdd : ∃ R : TimeCont, A ⊆ Set.Iic R) :
    IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) A timeContMeasure := by
  obtain ⟨R, hR⟩ := hA_bdd
  exact (integrableOn_kerFun_Iic hH hk R).mono_set hR

private theorem eval_setIntegral_kerFun (hH : IsRKHSWithKernel H k) (hk : IsContMercerKernel k)
    {A : Set TimeCont}
    (hA : IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) A timeContMeasure)
    (s : TimeCont) :
    (∫ t in A, RKHS.kerFun H t 1 ∂timeContMeasure) s = ∫ t in A, k s t ∂timeContMeasure := by
  have h := ContinuousLinearMap.integral_comp_comm (RKHS.eval H s) hA
  simp only [RKHS.eval_apply, hH.kerFun_one_apply] at h
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ hk.symm t s)

private theorem inner_setIntegral_kerFun
    {A : Set TimeCont}
    (hA : IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) A timeContMeasure)
    (g : H) :
    ⟪∫ t in A, RKHS.kerFun H t 1 ∂timeContMeasure, g⟫_ℝ = ∫ t in A, g t ∂timeContMeasure := by
  rw [real_inner_comm]
  change (innerSL ℝ g) (∫ t in A, RKHS.kerFun H t 1 ∂timeContMeasure) = _
  rw [← ContinuousLinearMap.integral_comp_comm _ hA]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp

private theorem norm_sq_setIntegral_kerFun (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {A : Set TimeCont}
    (hA : IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) A timeContMeasure) :
    ‖∫ t in A, RKHS.kerFun H t 1 ∂timeContMeasure‖ ^ 2 =
      ∫ p in A ×ˢ A, k p.1 p.2 ∂(timeContMeasure.prod timeContMeasure) := by
  obtain ⟨hk_mercer, hk_int⟩ := (isContIntegrableKernel_iff).mp hk
  let v := ∫ t in A, RKHS.kerFun H t 1 ∂timeContMeasure
  rw [← real_inner_self_eq_norm_sq, inner_setIntegral_kerFun hA v]
  have h1 : (∫ t in A, v t ∂timeContMeasure) =
      ∫ s in A, ∫ t in A, k s t ∂timeContMeasure ∂timeContMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
    exact eval_setIntegral_kerFun hH hk_mercer hA s
  rw [h1]
  change (∫ s in A, ∫ t in A, Function.uncurry k (s, t) ∂timeContMeasure ∂timeContMeasure) =
    ∫ p in A ×ˢ A, Function.uncurry k p ∂(timeContMeasure.prod timeContMeasure)
  rw [MeasureTheory.setIntegral_prod _ hk_int.integrableOn]

private noncomputable def contKernelTruncVec
    (J : Set TimeCont) (n : ℕ) : H :=
  ∫ t in contTruncSet J n, RKHS.kerFun H t 1 ∂timeContMeasure

private theorem cauchySeq_contKernelTruncVec (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {J : Set TimeCont} (hJ : MeasurableSet J) :
    CauchySeq (contKernelTruncVec (H := H) J) := by
  obtain ⟨hk_mercer, hk_int⟩ := (isContIntegrableKernel_iff).mp hk
  let tail : ℕ → Set (TimeCont × TimeCont) :=
    fun m ↦ {p : TimeCont × TimeCont | (m : ℝ) ≤ p.1.1 ∧ (m : ℝ) ≤ p.2.1}
  have htail_meas : ∀ m : ℕ, MeasurableSet (tail m) := fun m ↦
    (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_fst)).inter
      (measurableSet_le measurable_const (measurable_subtype_coe.comp measurable_snd))
  have hk_abs : Integrable (fun p : TimeCont × TimeCont ↦ |k p.1 p.2|)
      (timeContMeasure.prod timeContMeasure) := hk_int.abs
  let tailInt : ℕ → ℝ := fun m ↦
    ∫ p in tail m, |k p.1 p.2| ∂(timeContMeasure.prod timeContMeasure)
  have htail_tend : Tendsto tailInt atTop (𝓝 0) := by
    have hEq : tailInt = fun m : ℕ ↦
        ∫ p : TimeCont × TimeCont, (tail m).indicator (fun p ↦ |k p.1 p.2|) p
          ∂(timeContMeasure.prod timeContMeasure) := by
      ext m
      exact (integral_indicator (htail_meas m)).symm
    have hlim : Tendsto (fun m : ℕ ↦
        ∫ p : TimeCont × TimeCont, (tail m).indicator (fun p ↦ |k p.1 p.2|) p
          ∂(timeContMeasure.prod timeContMeasure))
        atTop (𝓝 (∫ _p : TimeCont × TimeCont, (0 : ℝ)
          ∂(timeContMeasure.prod timeContMeasure))) := by
      refine tendsto_integral_of_dominated_convergence (fun p ↦ |k p.1 p.2|)
        (fun m ↦ (hk_abs.1.indicator (htail_meas m))) hk_abs
        (fun m ↦ Filter.Eventually.of_forall fun p ↦ ?_)
        (Filter.Eventually.of_forall fun p ↦ ?_)
      · rw [Real.norm_eq_abs, abs_eq_self.mpr (Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _)]
        exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _) _
      · obtain ⟨N, hN⟩ := exists_nat_gt (max p.1.1 p.2.1)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
        have hnot : p ∉ tail m := by
          intro hp
          have h1 : p.1.1 < (m : ℝ) :=
            (le_max_left _ _).trans_lt (hN.trans_le (Nat.cast_le.mpr hm))
          exact not_le_of_gt h1 hp.1
        simp [hnot]
    rw [hEq]
    simpa only [integral_zero] using hlim
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]
    exact this n hn m hm (le_of_not_ge hmn)
  let D : Set TimeCont := contTruncSet J n \ contTruncSet J m
  have hDm : MeasurableSet D :=
    (measurableSet_contTruncSet hJ n).diff (measurableSet_contTruncSet hJ m)
  have hInt_n : IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) (contTruncSet J n)
      timeContMeasure :=
    integrableOn_kerFun_of_measurableSet hH hk_mercer ⟨⟨(n : ℝ), Nat.cast_nonneg n⟩,
      Set.inter_subset_right⟩
  have hInt_m : IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) (contTruncSet J m)
      timeContMeasure :=
    hInt_n.mono_set (contTruncSet_mono hmn)
  have hInt_D : IntegrableOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) D timeContMeasure :=
    hInt_n.mono_set Set.sdiff_subset
  have hdiff : contKernelTruncVec (H := H) J n - contKernelTruncVec (H := H) J m =
      ∫ t in D, RKHS.kerFun H t 1 ∂timeContMeasure := by
    have hunion : contTruncSet J n = D ∪ contTruncSet J m :=
      (Set.sdiff_union_of_subset (contTruncSet_mono hmn)).symm
    have hsplit : contKernelTruncVec (H := H) J n =
        (∫ t in D, RKHS.kerFun H t 1 ∂timeContMeasure) + contKernelTruncVec (H := H) J m := by
      dsimp [contKernelTruncVec]
      rw [hunion]
      exact setIntegral_union disjoint_sdiff_self_left (measurableSet_contTruncSet hJ m)
        hInt_D hInt_m
    rw [hsplit, add_sub_cancel_right]
  have hD_sub : D ×ˢ D ⊆ tail m := by
    rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩
    have h1 : (m : ℝ) ≤ p1.1 := by
      by_contra hlt
      exact hp1.2 ⟨hp1.1.1, (not_le.mp hlt).le⟩
    have h2 : (m : ℝ) ≤ p2.1 := by
      by_contra hlt
      exact hp2.2 ⟨hp2.1.1, (not_le.mp hlt).le⟩
    exact ⟨h1, h2⟩
  have hnorm_sq :
      ‖contKernelTruncVec (H := H) J n - contKernelTruncVec (H := H) J m‖ ^ 2 < ε ^ 2 := by
    rw [hdiff, norm_sq_setIntegral_kerFun hH hk hInt_D]
    calc ∫ p in D ×ˢ D, k p.1 p.2 ∂(timeContMeasure.prod timeContMeasure)
        ≤ ∫ p in D ×ˢ D, |k p.1 p.2| ∂(timeContMeasure.prod timeContMeasure) :=
          setIntegral_mono_on hk_int.integrableOn hk_abs.integrableOn (hDm.prod hDm)
            fun p _ ↦ le_abs_self _
      _ ≤ tailInt m :=
          setIntegral_mono_set hk_abs.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
            (Filter.Eventually.of_forall fun _ hp ↦ hD_sub hp)
      _ < ε ^ 2 := by
          have hmN := hN m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hmN
          exact hmN
  rw [dist_eq_norm]
  calc ‖contKernelTruncVec (H := H) J m - contKernelTruncVec (H := H) J n‖
      = ‖contKernelTruncVec (H := H) J n - contKernelTruncVec (H := H) J m‖ := norm_sub_rev _ _
    _ < ε := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) hnorm_sq

end ContKernelIntegration

section ContKernelSetVecDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H TimeCont ℝ]

/-- The continuous-time kernel integral vector $\int_J \mathbb{k}(\cdot, t)\,\mathrm{d}t \in H$
over any set $J \subseteq \mathbb{R}_+$, defined as the Hilbert-space limit of Bochner integrals
over $J \cap [0, n]$. -/
noncomputable def contKernelSetVec (J : Set TimeCont) : H :=
  Filter.limUnder Filter.atTop
    (fun n : ℕ ↦ ∫ t in J ∩ Set.Iic ⟨(n : ℝ), Nat.cast_nonneg n⟩,
      RKHS.kerFun H t 1 ∂timeContMeasure)

end ContKernelSetVecDef

section ContKernelIntegration

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

theorem contKernelSetVec_def (J : Set TimeCont) :
    contKernelSetVec H J =
      Filter.limUnder Filter.atTop
        (fun n : ℕ ↦ ∫ t in J ∩ Set.Iic ⟨(n : ℝ), Nat.cast_nonneg n⟩,
          RKHS.kerFun H t 1 ∂timeContMeasure) := by
  rfl

private theorem tendsto_contKernelTruncVec (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {J : Set TimeCont} (hJ : MeasurableSet J) :
    Tendsto (contKernelTruncVec (H := H) J) atTop (𝓝 (contKernelSetVec H J)) := by
  have h := (cauchySeq_tendsto_of_complete (cauchySeq_contKernelTruncVec hH hk hJ)).choose_spec
  rw [contKernelSetVec_def]
  exact tendsto_nhds_limUnder ⟨_, h⟩

private theorem tendsto_setIntegral_contTruncSet {φ : TimeCont → ℝ}
    (hφ : Integrable φ timeContMeasure) {J : Set TimeCont} (hJ : MeasurableSet J) :
    Tendsto (fun n : ℕ ↦ ∫ t in contTruncSet J n, φ t ∂timeContMeasure) atTop
      (𝓝 (∫ t in J, φ t ∂timeContMeasure)) := by
  have hEq : (fun n : ℕ ↦ ∫ t in contTruncSet J n, φ t ∂timeContMeasure) =
      fun n : ℕ ↦ ∫ t : TimeCont, (contTruncSet J n).indicator φ t ∂timeContMeasure := by
    ext n
    exact (integral_indicator (measurableSet_contTruncSet hJ n)).symm
  rw [hEq, ← integral_indicator hJ]
  refine tendsto_integral_of_dominated_convergence (fun t ↦ |φ t|)
    (fun n ↦ hφ.1.indicator (measurableSet_contTruncSet hJ n)) hφ.abs
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ ?_)
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · rw [norm_indicator_eq_indicator_norm]
    simp only [Real.norm_eq_abs]
    exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _) _
  · by_cases htJ : t ∈ J
    · obtain ⟨N, hN⟩ := exists_nat_ge t.1
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have htn : t ∈ contTruncSet J n :=
        ⟨htJ, Set.mem_Iic.mpr (Subtype.coe_le_coe.mpr (hN.trans (Nat.cast_le.mpr hn)))⟩
      simp [htJ, htn]
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
      have htn : t ∉ contTruncSet J n := fun h ↦ htJ h.1
      simp [htJ, htn]

/-- On any bounded measurable set $J \subseteq [0, R]$, `contKernelSetVec H J` coincides with
the direct Bochner integral $\int_J \mathbb{k}_t\,\mathrm{d}t$. -/
theorem contKernelSetVec_eq_integral_of_subset_Iic (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {J : Set TimeCont} (hJ : MeasurableSet J)
    {R : TimeCont} (hJR : J ⊆ Set.Iic R) :
    contKernelSetVec H J = ∫ t in J, RKHS.kerFun H t 1 ∂timeContMeasure := by
  obtain ⟨N, hN⟩ := exists_nat_ge R.1
  have hev : ∀ n ≥ N, contKernelTruncVec (H := H) J n =
      ∫ t in J, RKHS.kerFun H t 1 ∂timeContMeasure := by
    intro n hn
    have hsub : contTruncSet J n = J := by
      refine Set.inter_eq_left.mpr fun t ht ↦ ?_
      have htR : t.1 ≤ R.1 := hJR ht
      exact Set.mem_Iic.mpr (Subtype.coe_le_coe.mpr (htR.trans (hN.trans (Nat.cast_le.mpr hn))))
    dsimp [contKernelTruncVec]
    rw [hsub]
  exact tendsto_nhds_unique (tendsto_contKernelTruncVec hH hk hJ)
    (tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ (hev n hn).symm⟩))

/-- Pointwise evaluation of `contKernelSetVec`: for every `s : TimeCont` and measurable
`J : Set TimeCont`, `(contKernelSetVec H J) s = ∫ t in J, k s t ∂timeContMeasure`. -/
theorem contKernelSetVec_apply (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    {J : Set TimeCont} (hJ : MeasurableSet J) (s : TimeCont) :
    (contKernelSetVec H J) s = ∫ t in J, k s t ∂timeContMeasure := by
  have hk_mercer : IsContMercerKernel k := ((isContIntegrableKernel_iff).mp hk).1
  have ht1 : Tendsto (fun n : ℕ ↦ (contKernelTruncVec (H := H) J n) s) atTop
      (𝓝 ((contKernelSetVec H J) s)) := by
    have hcomp := (RKHS.eval H s).continuous.continuousAt.tendsto.comp
      (tendsto_contKernelTruncVec hH hk hJ)
    simpa only [Function.comp_def, RKHS.eval_apply] using hcomp
  have hks : Integrable (fun t : TimeCont ↦ k s t) timeContMeasure := by
    simpa only [kernelSection_def] using integrable_kernelSection_of_isContIntegrableKernel hk s
  have ht2 : Tendsto (fun n : ℕ ↦ (contKernelTruncVec (H := H) J n) s) atTop
      (𝓝 (∫ t in J, k s t ∂timeContMeasure)) := by
    have hEq : (fun n : ℕ ↦ (contKernelTruncVec (H := H) J n) s) =
        fun n : ℕ ↦ ∫ t in contTruncSet J n, k s t ∂timeContMeasure := by
      ext n
      have hInt_n := integrableOn_kerFun_of_measurableSet hH hk_mercer
        (A := contTruncSet J n) ⟨⟨(n : ℝ), Nat.cast_nonneg n⟩, Set.inter_subset_right⟩
      exact eval_setIntegral_kerFun hH hk_mercer hInt_n s
    rw [hEq]
    exact tendsto_setIntegral_contTruncSet hks hJ
  exact tendsto_nhds_unique ht1 ht2

/-- Product-integral formula for the squared RKHS norm of `contKernelSetVec`. -/
theorem norm_contKernelSetVec_sq_prod (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {J : Set TimeCont} (hJ : MeasurableSet J) :
    ‖contKernelSetVec H J‖ ^ 2 =
      ∫ p in J ×ˢ J, k p.1 p.2 ∂(timeContMeasure.prod timeContMeasure) := by
  obtain ⟨hk_mercer, hk_int⟩ := (isContIntegrableKernel_iff).mp hk
  have ht1 : Tendsto (fun n : ℕ ↦ ‖contKernelTruncVec (H := H) J n‖ ^ 2) atTop
      (𝓝 (‖contKernelSetVec H J‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp (tendsto_contKernelTruncVec hH hk hJ)
  have ht2 : Tendsto (fun n : ℕ ↦ ‖contKernelTruncVec (H := H) J n‖ ^ 2) atTop
      (𝓝 (∫ p in J ×ˢ J, k p.1 p.2 ∂(timeContMeasure.prod timeContMeasure))) := by
    have hEq : (fun n : ℕ ↦ ‖contKernelTruncVec (H := H) J n‖ ^ 2) =
        fun n : ℕ ↦ ∫ p : TimeCont × TimeCont,
          (contTruncSet J n ×ˢ contTruncSet J n).indicator (Function.uncurry k) p
            ∂(timeContMeasure.prod timeContMeasure) := by
      ext n
      have hInt_n := integrableOn_kerFun_of_measurableSet hH hk_mercer
        (A := contTruncSet J n) ⟨⟨(n : ℝ), Nat.cast_nonneg n⟩, Set.inter_subset_right⟩
      rw [contKernelTruncVec, norm_sq_setIntegral_kerFun hH hk hInt_n,
        ← integral_indicator ((measurableSet_contTruncSet hJ n).prod
          (measurableSet_contTruncSet hJ n))]
      rfl
    rw [hEq, ← integral_indicator (hJ.prod hJ)]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ |k p.1 p.2|)
      (fun n ↦ hk_int.1.indicator ((measurableSet_contTruncSet hJ n).prod
        (measurableSet_contTruncSet hJ n))) hk_int.abs
      (fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    · rw [norm_indicator_eq_indicator_norm]
      simp only [Real.norm_eq_abs]
      exact Set.indicator_le' (fun _ _ ↦ le_rfl) (fun _ _ ↦ abs_nonneg _) _
    · by_cases hp : p ∈ J ×ˢ J
      · obtain ⟨N, hN⟩ := exists_nat_ge (max p.1.1 p.2.1)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
        have hp1 : p.1 ∈ contTruncSet J n := ⟨hp.1, Set.mem_Iic.mpr (Subtype.coe_le_coe.mpr
          ((le_max_left _ _).trans (hN.trans (Nat.cast_le.mpr hn))))⟩
        have hp2 : p.2 ∈ contTruncSet J n := ⟨hp.2, Set.mem_Iic.mpr (Subtype.coe_le_coe.mpr
          ((le_max_right _ _).trans (hN.trans (Nat.cast_le.mpr hn))))⟩
        have hpn : p ∈ contTruncSet J n ×ˢ contTruncSet J n := ⟨hp1, hp2⟩
        simp only [Set.indicator_of_mem hpn, Set.indicator_of_mem hp]
        rfl
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ ↦ ?_
        have hpn : p ∉ contTruncSet J n ×ˢ contTruncSet J n := fun h ↦ hp ⟨h.1.1, h.2.1⟩
        simp [hp, hpn]
  exact tendsto_nhds_unique ht1 ht2

/-- Iterated-integral formula for the squared RKHS norm of `contKernelSetVec`. -/
theorem norm_contKernelSetVec_sq (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    {J : Set TimeCont} (hJ : MeasurableSet J) :
    ‖contKernelSetVec H J‖ ^ 2 =
      ∫ s in J, ∫ t in J, k s t ∂timeContMeasure ∂timeContMeasure := by
  have hk_int := ((isContIntegrableKernel_iff).mp hk).2
  rw [norm_contKernelSetVec_sq_prod hH hk hJ]
  change ∫ p in J ×ˢ J, Function.uncurry k p ∂(timeContMeasure.prod timeContMeasure) = _
  rw [MeasureTheory.setIntegral_prod _ hk_int.integrableOn]
  rfl

/-- Reproducing integral identity for `contKernelSetVec` against any element `g : H`. -/
theorem inner_contKernelSetVec (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    {J : Set TimeCont} (hJ : MeasurableSet J) (g : H) :
    ⟪contKernelSetVec H J, g⟫_ℝ = ∫ t in J, g t ∂timeContMeasure := by
  have hk_mercer := ((isContIntegrableKernel_iff).mp hk).1
  have ht1 : Tendsto (fun n : ℕ ↦ ⟪contKernelTruncVec (H := H) J n, g⟫_ℝ) atTop
      (𝓝 ⟪contKernelSetVec H J, g⟫_ℝ) :=
    (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp
      (tendsto_contKernelTruncVec hH hk hJ)
  have hg := integrable_of_mem_rkhs_of_isContIntegrableKernel hH hk g
  have ht2 : Tendsto (fun n : ℕ ↦ ⟪contKernelTruncVec (H := H) J n, g⟫_ℝ) atTop
      (𝓝 (∫ t in J, g t ∂timeContMeasure)) := by
    have hEq : (fun n : ℕ ↦ ⟪contKernelTruncVec (H := H) J n, g⟫_ℝ) =
        fun n : ℕ ↦ ∫ t in contTruncSet J n, g t ∂timeContMeasure := by
      ext n
      have hInt_n := integrableOn_kerFun_of_measurableSet hH hk_mercer
        (A := contTruncSet J n) ⟨⟨(n : ℝ), Nat.cast_nonneg n⟩, Set.inter_subset_right⟩
      exact inner_setIntegral_kerFun hInt_n g
    rw [hEq]
    exact tendsto_setIntegral_contTruncSet hg hJ
  exact tendsto_nhds_unique ht1 ht2

/-- Inner product of two `contKernelSetVec` elements as a product integral. -/
theorem inner_contKernelSetVec_inner_eq_prod (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {J₁ J₂ : Set TimeCont}
    (hJ₁ : MeasurableSet J₁) (hJ₂ : MeasurableSet J₂) :
    ⟪contKernelSetVec H J₁, contKernelSetVec H J₂⟫_ℝ =
      ∫ p in J₁ ×ˢ J₂, k p.1 p.2 ∂(timeContMeasure.prod timeContMeasure) := by
  have hk_int := ((isContIntegrableKernel_iff).mp hk).2
  rw [inner_contKernelSetVec hH hk hJ₁]
  have hEq : ∫ t in J₁, (contKernelSetVec H J₂) t ∂timeContMeasure =
      ∫ t in J₁, ∫ s in J₂, k t s ∂timeContMeasure ∂timeContMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    exact contKernelSetVec_apply hH hk hJ₂ t
  rw [hEq]
  change (∫ t in J₁, ∫ s in J₂, Function.uncurry k (t, s) ∂timeContMeasure ∂timeContMeasure) =
    ∫ p in J₁ ×ˢ J₂, Function.uncurry k p ∂(timeContMeasure.prod timeContMeasure)
  rw [MeasureTheory.setIntegral_prod _ hk_int.integrableOn]

end ContKernelIntegration

section ContKernelIntervalVecDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H TimeCont ℝ]

/-- The continuous-time kernel interval integral vector
$\int_{[\underline{\tau}, \bar{\tau}]} \mathbb{k}(\cdot, t)\,\mathrm{d}t \in H$
for extended endpoints $\underline{\tau}, \bar{\tau} \in [-\infty, \infty]$. -/
noncomputable def contKernelIntervalVec (utau otau : EReal) : H :=
  contKernelSetVec H (contInterval utau otau)

end ContKernelIntervalVecDef

section ContKernelIntegration

variable {k : TimeCont → TimeCont → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H TimeCont ℝ]

theorem contKernelIntervalVec_def (utau otau : EReal) :
    contKernelIntervalVec H utau otau = contKernelSetVec H (contInterval utau otau) := by
  rfl

/-- Pointwise evaluation of `contKernelIntervalVec` (`lem:int_kernel_I`): for every
`s : TimeCont`, `(contKernelIntervalVec H utau otau) s` equals
`∫ t in contInterval utau otau, k s t ∂timeContMeasure`. -/
theorem contKernelIntervalVec_apply (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (utau otau : EReal) (s : TimeCont) :
    (contKernelIntervalVec H utau otau) s =
      ∫ t in contInterval utau otau, k s t ∂timeContMeasure :=
  contKernelSetVec_apply hH hk (measurableSet_contInterval utau otau) s

/-- On bounded intervals `[a, b]` with `0 ≤ a` and `0 ≤ b`, `contKernelIntervalVec` equals the
direct Bochner integral of `t ↦ RKHS.kerFun H t 1`. -/
theorem contKernelIntervalVec_coe_coe_eq_integral (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    contKernelIntervalVec H (a : EReal) (b : EReal) =
      ∫ t in contInterval (a : EReal) (b : EReal), RKHS.kerFun H t 1 ∂timeContMeasure :=
  contKernelSetVec_eq_integral_of_subset_Iic hH hk (measurableSet_contInterval _ _)
    (R := ⟨b, hb⟩) (by
      intro t ht
      rw [contInterval_coe_coe ha hb] at ht
      exact Set.mem_Iic.mpr ht.2)

/-- Product-integral formula for `‖contKernelIntervalVec H utau otau‖ ^ 2`. -/
theorem norm_contKernelIntervalVec_sq_prod (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (utau otau : EReal) :
    ‖contKernelIntervalVec H utau otau‖ ^ 2 =
      ∫ p in contInterval utau otau ×ˢ contInterval utau otau, k p.1 p.2
        ∂(timeContMeasure.prod timeContMeasure) :=
  norm_contKernelSetVec_sq_prod hH hk (measurableSet_contInterval utau otau)

/-- Squared RKHS norm identity for `contKernelIntervalVec` (`lem:int_kernel_I`). -/
theorem norm_contKernelIntervalVec_sq (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (utau otau : EReal) :
    ‖contKernelIntervalVec H utau otau‖ ^ 2 =
      ∫ s in contInterval utau otau, ∫ t in contInterval utau otau, k s t
        ∂timeContMeasure ∂timeContMeasure :=
  norm_contKernelSetVec_sq hH hk (measurableSet_contInterval utau otau)

/-- Reproducing integral identity for `contKernelIntervalVec` (`eqn:int_g` in `lem:int_kernel_I`):
for every `g : H`, `⟪contKernelIntervalVec H utau otau, g⟫_ℝ` equals
`∫ t in contInterval utau otau, g t ∂timeContMeasure`. -/
theorem inner_contKernelIntervalVec (hH : IsRKHSWithKernel H k) (hk : IsContIntegrableKernel k)
    (utau otau : EReal) (g : H) :
    ⟪contKernelIntervalVec H utau otau, g⟫_ℝ =
      ∫ t in contInterval utau otau, g t ∂timeContMeasure :=
  inner_contKernelSetVec hH hk (measurableSet_contInterval utau otau) g

/-- Convergence of truncated continuous-time kernel interval integrals on `[a, n]` to `[a, ⊤]`
as `n → ∞`. -/
theorem tendsto_contKernelIntervalVec_coe_top (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {a : ℝ} (ha : 0 ≤ a) :
    Tendsto (fun n : ℕ ↦ contKernelIntervalVec H (a : EReal) ((n : ℝ) : EReal)) atTop
      (𝓝 (contKernelIntervalVec H (a : EReal) ⊤)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge a
  have hEq : ∀ n ≥ N, contKernelIntervalVec H (a : EReal) ((n : ℝ) : EReal) =
      contKernelTruncVec (H := H) (contInterval (a : EReal) ⊤) n := by
    intro n hn
    have han : a ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    have hn0 : 0 ≤ (n : ℝ) := ha.trans han
    have hset : contInterval (a : EReal) ((n : ℝ) : EReal) =
        contTruncSet (contInterval (a : EReal) ⊤) n := by
      ext t
      simp only [mem_contInterval_iff, EReal.coe_le_coe_iff, le_top, and_true, mem_inter_iff,
        mem_Iic, contTruncSet]
      rfl
    rw [contKernelIntervalVec_def, hset,
      contKernelSetVec_eq_integral_of_subset_Iic hH hk
        (measurableSet_contTruncSet (measurableSet_contInterval _ _) n)
        (R := ⟨(n : ℝ), hn0⟩) Set.inter_subset_right]
    rfl
  exact (tendsto_contKernelTruncVec hH hk (measurableSet_contInterval (a : EReal) ⊤)).congr'
    (eventually_atTop.mpr ⟨N, fun n hn ↦ (hEq n hn).symm⟩)

/-- **Continuous-Time Kernel Interval Integration (`lem:int_kernel_I`)**:
for an integrable continuous-time Mercer kernel `k`, a complete RKHS `H` with kernel `k`, and
extended endpoints $\underline{\tau}, \bar{\tau} \in [-\infty, \infty]$, there exists a unique
element $h \in H$ representing $s \mapsto \int_{[\underline{\tau}, \bar{\tau}]}
\mathbb{k}(s, t)\,\mathrm{d}t$, and it satisfies both the squared-norm formula and the
reproducing integral identity `eqn:int_g`. -/
theorem existsUnique_mem_rkhs_int_kernel_interval (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (utau otau : EReal) :
    ∃! h : H,
      (∀ s : TimeCont, h s = ∫ t in contInterval utau otau, k s t ∂timeContMeasure) ∧
        ‖h‖ ^ 2 =
          ∫ s in contInterval utau otau, ∫ t in contInterval utau otau, k s t
            ∂timeContMeasure ∂timeContMeasure ∧
        ∀ g : H, ∫ t in contInterval utau otau, g t ∂timeContMeasure = ⟪h, g⟫_ℝ := by
  refine ⟨contKernelIntervalVec H utau otau,
    ⟨contKernelIntervalVec_apply hH hk utau otau,
      norm_contKernelIntervalVec_sq hH hk utau otau,
      fun g ↦ (inner_contKernelIntervalVec hH hk utau otau g).symm⟩,
    fun h ⟨hh, _, _⟩ ↦ ?_⟩
  refine RKHS.ext fun s ↦ ?_
  rw [hh s, contKernelIntervalVec_apply hH hk utau otau s]

/-- **Product Integral Inner Product (`cor:inner_int_I1_int_I2`)**:
the inner product of two continuous-time kernel interval integrals equals the double integral over
the product rectangle. -/
theorem inner_contKernelIntervalVec_inner_eq_prod (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (utau₁ otau₁ utau₂ otau₂ : EReal) :
    ⟪contKernelIntervalVec H utau₁ otau₁, contKernelIntervalVec H utau₂ otau₂⟫_ℝ =
      ∫ p in contInterval utau₁ otau₁ ×ˢ contInterval utau₂ otau₂, k p.1 p.2
        ∂(timeContMeasure.prod timeContMeasure) :=
  inner_contKernelSetVec_inner_eq_prod hH hk
    (measurableSet_contInterval utau₁ otau₁) (measurableSet_contInterval utau₂ otau₂)

/-- **Iterated Integral Inner Product (`cor:inner_int_I1_int_I2`)**:
the inner product of two continuous-time kernel interval integrals equals the iterated integral
in the order
$\int_{\underline{\tau}_1}^{\bar{\tau}_1} \int_{\underline{\tau}_2}^{\bar{\tau}_2}$. -/
theorem inner_contKernelIntervalVec_inner (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (utau₁ otau₁ utau₂ otau₂ : EReal) :
    ⟪contKernelIntervalVec H utau₁ otau₁, contKernelIntervalVec H utau₂ otau₂⟫_ℝ =
      ∫ t in contInterval utau₁ otau₁, ∫ s in contInterval utau₂ otau₂, k t s
        ∂timeContMeasure ∂timeContMeasure := by
  have hk_int := ((isContIntegrableKernel_iff).mp hk).2
  rw [inner_contKernelIntervalVec_inner_eq_prod hH hk]
  change ∫ p in contInterval utau₁ otau₁ ×ˢ contInterval utau₂ otau₂, Function.uncurry k p
      ∂(timeContMeasure.prod timeContMeasure) = _
  rw [MeasureTheory.setIntegral_prod _ hk_int.integrableOn]
  rfl

/-- **Swapped Iterated Integral Inner Product (`cor:inner_int_I1_int_I2`)**:
the inner product of two continuous-time kernel interval integrals equals the Fubini-swapped
iterated integral
$\int_{\underline{\tau}_2}^{\bar{\tau}_2} \int_{\underline{\tau}_1}^{\bar{\tau}_1}$. -/
theorem inner_contKernelIntervalVec_inner_swap (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (utau₁ otau₁ utau₂ otau₂ : EReal) :
    ⟪contKernelIntervalVec H utau₁ otau₁, contKernelIntervalVec H utau₂ otau₂⟫_ℝ =
      ∫ s in contInterval utau₂ otau₂, ∫ t in contInterval utau₁ otau₁, k t s
        ∂timeContMeasure ∂timeContMeasure := by
  have hk_int := ((isContIntegrableKernel_iff).mp hk).2
  rw [inner_contKernelIntervalVec_inner_eq_prod hH hk]
  change ∫ p, Function.uncurry k p ∂((timeContMeasure.prod timeContMeasure).restrict
      (contInterval utau₁ otau₁ ×ˢ contInterval utau₂ otau₂)) = _
  rw [← Measure.prod_restrict]
  have hint : Integrable (Function.uncurry k)
      ((timeContMeasure.restrict (contInterval utau₁ otau₁)).prod
        (timeContMeasure.restrict (contInterval utau₂ otau₂))) := by
    rw [Measure.prod_restrict]
    exact hk_int.integrableOn
  exact MeasureTheory.integral_prod_symm _ hint

/-- **Combined Kernel Interval Inner Product Identities (`cor:inner_int_I1_int_I2`)**:
full equation `eqn:inner_int_I1_int_I2` for any extended endpoints
$\underline{\tau}_1, \bar{\tau}_1, \underline{\tau}_2, \bar{\tau}_2 \in [-\infty, \infty]$. -/
theorem inner_contKernelIntervalVec_eq_integrals (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) (utau₁ otau₁ utau₂ otau₂ : EReal) :
    ⟪contKernelIntervalVec H utau₁ otau₁, contKernelIntervalVec H utau₂ otau₂⟫_ℝ =
        ∫ p in contInterval utau₁ otau₁ ×ˢ contInterval utau₂ otau₂, k p.1 p.2
          ∂(timeContMeasure.prod timeContMeasure) ∧
      ⟪contKernelIntervalVec H utau₁ otau₁, contKernelIntervalVec H utau₂ otau₂⟫_ℝ =
        ∫ t in contInterval utau₁ otau₁, ∫ s in contInterval utau₂ otau₂, k t s
          ∂timeContMeasure ∂timeContMeasure ∧
      ⟪contKernelIntervalVec H utau₁ otau₁, contKernelIntervalVec H utau₂ otau₂⟫_ℝ =
        ∫ s in contInterval utau₂ otau₂, ∫ t in contInterval utau₁ otau₁, k t s
          ∂timeContMeasure ∂timeContMeasure :=
  ⟨inner_contKernelIntervalVec_inner_eq_prod hH hk utau₁ otau₁ utau₂ otau₂,
   inner_contKernelIntervalVec_inner hH hk utau₁ otau₁ utau₂ otau₂,
   inner_contKernelIntervalVec_inner_swap hH hk utau₁ otau₁ utau₂ otau₂⟩

/-- **Dyadic Riemann Sum Convergence (`apn:proof:lem:int_kernel_I`)**:
on $[a, b] \subseteq \mathbb{R}_+$, the dyadic Riemann sums
$\Delta_n \sum_{i=0}^{2^n - 1} \mathbb{k}_{a + i \Delta_n}$ with step $\Delta_n = 2^{-n}(b - a)$
converge in $H$ to `contKernelIntervalVec H a b`. -/
theorem tendsto_dyadicRiemannSum_contKernelIntervalVec (hH : IsRKHSWithKernel H k)
    (hk : IsContIntegrableKernel k) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Tendsto
      (fun n : ℕ ↦
        ((b - a) / (2 ^ n : ℝ)) •
          ∑ i : Fin (2 ^ n),
            RKHS.kerFun H
              ⟨a + (i : ℝ) * ((b - a) / (2 ^ n : ℝ)),
                add_nonneg ha (mul_nonneg (Nat.cast_nonneg i)
                  (div_nonneg (sub_nonneg.mpr hab) (by positivity)))⟩
              1)
      atTop (𝓝 (contKernelIntervalVec H (a : EReal) (b : EReal))) := by
  have hk_mercer := ((isContIntegrableKernel_iff).mp hk).1
  rw [contKernelIntervalVec_coe_coe_eq_integral hH hk ha (ha.trans hab)]
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hmeas0 : timeContMeasure (contInterval (a : EReal) (a : EReal)) = 0 := by
      rw [contInterval_coe_coe ha ha, measure_timeCont_Icc_eq ha le_rfl,
        sub_self, ENNReal.ofReal_zero]
    simp [sub_self, zero_div, zero_smul, MeasureTheory.setIntegral_measure_zero _ hmeas0]
  let φ : ℝ → H := fun x ↦ RKHS.kerFun H ⟨max 0 x, le_max_left 0 x⟩ 1
  have hφ_cont : Continuous φ :=
    (continuous_kerFun_of_isContMercerKernel hH hk_mercer).comp
      (Continuous.subtype_mk (continuous_const.max continuous_id) _)
  have hint_eq :
      (∫ t in contInterval (a : EReal) (b : EReal), RKHS.kerFun H t 1 ∂timeContMeasure) =
        ∫ x in a..b, φ x := by
    rw [contInterval_coe_coe ha (ha.trans hab), intervalIntegral.integral_of_le hab]
    have hpre : Set.Icc (⟨a, ha⟩ : TimeCont) ⟨b, ha.trans hab⟩ =
        (Subtype.val : TimeCont → ℝ) ⁻¹' Set.Icc a b := by
      ext t; exact Iff.rfl
    have heq_on : Set.EqOn (fun t : TimeCont ↦ RKHS.kerFun H t 1) (φ ∘ Subtype.val)
        (Set.Icc (⟨a, ha⟩ : TimeCont) ⟨b, ha.trans hab⟩) := by
      intro t _
      have ht0 : max 0 t.1 = t.1 := max_eq_right t.2
      simp [φ, ht0]
    rw [setIntegral_congr_fun measurableSet_Icc heq_on, hpre]
    simp only [Function.comp_apply]
    rw [← MeasureTheory.setIntegral_map measurableSet_Icc hφ_cont.aestronglyMeasurable
        measurable_subtype_coe.aemeasurable, map_coe_timeContMeasure,
      Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (fun x (hx : x ∈ Set.Icc a b) ↦ ha.trans hx.1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  rw [hint_eq, Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn φ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  have hba : 0 < b - a := sub_pos.mpr hlt
  obtain ⟨δ, hδ, hδ_uc⟩ :=
    Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (b - a))) (by positivity)
  have htend_step : Tendsto (fun n : ℕ ↦ (b - a) / (2 ^ n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_step) δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  let Δ : ℝ := (b - a) / (2 ^ n : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_lt : Δ < δ := by
    have h := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos hΔ_pos] at h
  let x : ℕ → ℝ := fun i ↦ a + (i : ℝ) * Δ
  have hx_end : x (2 ^ n) = b := by
    dsimp [x, Δ]
    push_cast
    have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  have hx_mem : ∀ {i : ℕ} (hi : i ≤ 2 ^ n), x i ∈ Set.Icc a b := fun {i} hi ↦ by
    dsimp [x]
    refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le), ?_⟩
    rw [← hx_end]
    dsimp [x]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hΔ_pos.le)
  have hsplit : (∫ t in a..b, φ t) = ∑ i ∈ Finset.range (2 ^ n), ∫ t in x i..x (i + 1), φ t := by
    have h0 : x 0 = a := by simp [x]
    rw [← h0, ← hx_end]
    refine (intervalIntegral.sum_integral_adjacent_intervals (fun i _ ↦ ?_)).symm
    exact hφ_cont.intervalIntegrable _ _
  have hsum_eq : (Δ • ∑ i : Fin (2 ^ n), RKHS.kerFun H
        ⟨a + (i : ℝ) * Δ, add_nonneg ha (mul_nonneg (Nat.cast_nonneg i) hΔ_pos.le)⟩ 1) =
      ∑ i ∈ Finset.range (2 ^ n), ∫ _t in x i..x (i + 1), φ (x i) := by
    rw [Finset.smul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hxi0 : max 0 (x i) = x i := max_eq_right (ha.trans (hx_mem i.isLt.le).1)
    have hdx : x (i + 1) - x i = Δ := by
      dsimp [x]
      push_cast
      ring
    rw [intervalIntegral.integral_const, hdx]
    congr 1
    simp [φ, x, hxi0]
  rw [dist_eq_norm, hsum_eq, hsplit, ← Finset.sum_sub_distrib]
  have hterm : ∀ i ∈ Finset.range (2 ^ n),
      ‖(∫ _t in x i..x (i + 1), φ (x i)) - ∫ t in x i..x (i + 1), φ t‖ ≤
        Δ * (ε / (2 * (b - a))) := by
    intro i hi
    have hi' : i < 2 ^ n := Finset.mem_range.mp hi
    have hxi_le : x i ≤ x (i + 1) := by
      dsimp [x]
      have hle : (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by norm_cast; exact Nat.le_succ i
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hle hΔ_pos.le)
    rw [← intervalIntegral.integral_sub intervalIntegrable_const (hφ_cont.intervalIntegrable _ _)]
    calc ‖∫ t in x i..x (i + 1), (φ (x i) - φ t)‖
        ≤ ∫ t in x i..x (i + 1), ‖φ (x i) - φ t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxi_le
      _ ≤ ∫ _t in x i..x (i + 1), (ε / (2 * (b - a))) := by
          refine intervalIntegral.integral_mono_on hxi_le
            ((continuous_const.sub hφ_cont).norm.intervalIntegrable _ _)
            intervalIntegrable_const fun t ht ↦ ?_
          have ht_ab : t ∈ Set.Icc a b :=
            ⟨(hx_mem hi'.le).1.trans ht.1, ht.2.trans (hx_mem hi').2⟩
          have hdist : dist (x i) t < δ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
            have hx1 : x (i + 1) - x i = Δ := by dsimp [x]; push_cast; ring
            have hdiff_le : t - x i ≤ Δ := by linarith [ht.2]
            exact hdiff_le.trans_lt hΔ_lt
          rw [← dist_eq_norm]
          exact (hδ_uc (x i) (hx_mem hi'.le) t ht_ab hdist).le
      _ = Δ * (ε / (2 * (b - a))) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          congr 1
          dsimp [x]
          push_cast
          ring
  calc ‖∑ i ∈ Finset.range (2 ^ n),
          ((∫ _t in x i..x (i + 1), φ (x i)) - ∫ t in x i..x (i + 1), φ t)‖
      ≤ ∑ i ∈ Finset.range (2 ^ n),
          ‖(∫ _t in x i..x (i + 1), φ (x i)) - ∫ t in x i..x (i + 1), φ t‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range (2 ^ n), (Δ * (ε / (2 * (b - a)))) := Finset.sum_le_sum hterm
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [Δ]
        push_cast
        have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
        have hba0 : b - a ≠ 0 := hba.ne'
        field_simp
    _ < ε := half_lt_self hε

end ContKernelIntegration

/-! ### Discrete-time summability and kernel interval summation (Lemma 6) -/

section DiscKernelIntegration

variable {k : ℕ → ℕ → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]

/-- For a discrete-time integrable Mercer kernel `k`, the kernel section map
`t ↦ RKHS.kerFun H t 1` is unconditionally summable in `H`. -/
theorem summable_kerFun_one_of_isDiscIntegrableKernel (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) :
    Summable (fun t : ℕ ↦ RKHS.kerFun H t 1) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  have hk_abs : Summable (fun p : ℕ × ℕ ↦ |k p.1 p.2|) :=
    ((isDiscIntegrableKernel_iff).mp hk).2.abs
  obtain ⟨F₀, hF₀⟩ := (summable_iff_vanishing_norm.mp hk_abs) (ε ^ 2) (sq_pos_of_pos hε)
  let N : ℕ := F₀.sup (fun p ↦ max p.1 p.2) + 1
  refine ⟨Finset.range N, fun F hF ↦ ?_⟩
  have hdisj : Disjoint (F ×ˢ F) F₀ := by
    rw [Finset.disjoint_left]
    intro ⟨s, t⟩ hst hp0
    have hsF : s ∈ F := (Finset.mem_product.mp hst).1
    have hs_not : s ∉ Finset.range N := Finset.disjoint_left.mp hF hsF
    exact hs_not (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((le_max_left s t).trans
        (Finset.le_sup (f := fun p : ℕ × ℕ ↦ max p.1 p.2) hp0))))
  have hsum_sq : ‖∑ t ∈ F, RKHS.kerFun H t 1‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum, hH.inner_kerFun_one]
    calc ∑ s ∈ F, ∑ t ∈ F, k s t
        ≤ ∑ s ∈ F, ∑ t ∈ F, |k s t| :=
          Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun t _ ↦ le_abs_self _
      _ = ∑ p ∈ F ×ˢ F, |k p.1 p.2| := (Finset.sum_product' F F (fun s t ↦ |k s t|)).symm
      _ ≤ ‖∑ p ∈ F ×ˢ F, |k p.1 p.2|‖ := le_abs_self _
      _ < ε ^ 2 := hF₀ (F ×ˢ F) hdisj
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hε.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsum_sq

/-- Every element `g : H` of the RKHS of a discrete-time integrable Mercer kernel is summable. -/
theorem summable_of_mem_rkhs_of_isDiscIntegrableKernel (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (g : H) :
    Summable (g : ℕ → ℝ) := by
  have hsum := (innerSL ℝ g).summable (summable_kerFun_one_of_isDiscIntegrableKernel hH hk)
  refine hsum.congr fun t ↦ ?_
  simp

/-- Every element `g : H` of the RKHS of a discrete-time integrable Mercer kernel is absolutely
summable ($\sum_{t \in \mathbb{Z}_+} |g_t| < \infty$). -/
theorem summable_abs_of_mem_rkhs_of_isDiscIntegrableKernel (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (g : H) :
    Summable (fun t : ℕ ↦ |g t|) :=
  (summable_of_mem_rkhs_of_isDiscIntegrableKernel hH hk g).abs

end DiscKernelIntegration

section DiscKernelSetVecDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ℕ ℝ]

/-- The discrete-time kernel sum vector $\sum_{t \in J} \mathbb{k}(\cdot, t) \in H$ over any
subset $J \subseteq \mathbb{Z}_+$. -/
noncomputable def discKernelSetVec (J : Set ℕ) : H :=
  ∑' t : J, RKHS.kerFun H t.1 1

end DiscKernelSetVecDef

section DiscKernelIntegration

variable {k : ℕ → ℕ → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]

theorem discKernelSetVec_def (J : Set ℕ) :
    discKernelSetVec H J = ∑' t : J, RKHS.kerFun H t.1 1 := by
  rfl

/-- Pointwise evaluation of `discKernelSetVec`. -/
theorem discKernelSetVec_apply (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (J : Set ℕ) (s : ℕ) :
    (discKernelSetVec H J) s = ∑' t : J, k s t.1 := by
  have hk_symm := ((isDiscIntegrableKernel_iff).mp hk).1.symm
  have hsum : Summable (fun t : J ↦ RKHS.kerFun H t.1 1) :=
    (summable_kerFun_one_of_isDiscIntegrableKernel hH hk).subtype (fun t ↦ t ∈ J)
  have h := ((RKHS.eval H s).hasSum hsum.hasSum).tsum_eq
  simp only [RKHS.eval_apply, hH.kerFun_one_apply] at h
  rw [discKernelSetVec_def, ← h]
  refine tsum_congr fun t ↦ hk_symm t.1 s

/-- Reproducing sum identity for `discKernelSetVec` against any `g : H`. -/
theorem inner_discKernelSetVec (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (J : Set ℕ) (g : H) :
    ⟪discKernelSetVec H J, g⟫_ℝ = ∑' t : J, g t.1 := by
  have hsum : Summable (fun t : J ↦ RKHS.kerFun H t.1 1) :=
    (summable_kerFun_one_of_isDiscIntegrableKernel hH hk).subtype (fun t ↦ t ∈ J)
  rw [discKernelSetVec_def, real_inner_comm]
  change (innerSL ℝ g) (∑' t : J, RKHS.kerFun H t.1 1) = _
  rw [((innerSL ℝ g).hasSum hsum.hasSum).tsum_eq.symm]
  refine tsum_congr fun t ↦ ?_
  simp

/-- Product-sum formula for the squared RKHS norm of `discKernelSetVec`. -/
theorem norm_discKernelSetVec_sq_prod (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (J : Set ℕ) :
    ‖discKernelSetVec H J‖ ^ 2 = ∑' p : (J ×ˢ J : Set (ℕ × ℕ)), k p.1.1 p.1.2 := by
  have hk_sum := ((isDiscIntegrableKernel_iff).mp hk).2
  have hprod_sum : Summable (fun p : J × J ↦ k p.1.1 p.2.1) := by
    refine hk_sum.comp_injective (i := fun p : J × J ↦ (p.1.1, p.2.1)) ?_
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [Prod.mk.injEq, Subtype.ext_iff] at h ⊢
    exact h
  have hcol_sum : ∀ b : J, Summable (fun c : J ↦ k b.1 c.1) := fun b ↦
    hprod_sum.comp_injective (Prod.mk_right_injective b)
  rw [← real_inner_self_eq_norm_sq, inner_discKernelSetVec hH hk J]
  have h1 : (∑' s : J, (discKernelSetVec H J) s.1) = ∑' s : J, ∑' t : J, k s.1 t.1 :=
    tsum_congr fun s ↦ discKernelSetVec_apply hH hk J s.1
  rw [h1, ← Summable.tsum_prod' hprod_sum hcol_sum]
  exact ((Equiv.Set.prod J J).tsum_eq (fun p : J × J ↦ k p.1.1 p.2.1)).symm

/-- Iterated-sum formula for the squared RKHS norm of `discKernelSetVec`. -/
theorem norm_discKernelSetVec_sq (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (J : Set ℕ) :
    ‖discKernelSetVec H J‖ ^ 2 = ∑' s : J, ∑' t : J, k s.1 t.1 := by
  rw [← real_inner_self_eq_norm_sq, inner_discKernelSetVec hH hk J]
  exact tsum_congr fun s ↦ discKernelSetVec_apply hH hk J s.1

end DiscKernelIntegration

section DiscKernelIntervalVecDef

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H ℕ ℝ]

/-- The discrete-time kernel sum vector
$\sum_{\underline{\tau} \le t \le \bar{\tau}} \mathbb{k}(\cdot, t) \in H$
for $\underline{\tau}, \bar{\tau} \in \mathbb{N}_\infty$. -/
noncomputable def discKernelIntervalVec (utau otau : ℕ∞) : H :=
  discKernelSetVec H (discInterval utau otau)

end DiscKernelIntervalVecDef

section DiscKernelIntegration

variable {k : ℕ → ℕ → ℝ} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H ℕ ℝ]

theorem discKernelIntervalVec_def (utau otau : ℕ∞) :
    discKernelIntervalVec H utau otau = discKernelSetVec H (discInterval utau otau) := by
  rfl

/-- Pointwise evaluation of `discKernelIntervalVec` (`lem:sum_kernel_I`). -/
theorem discKernelIntervalVec_apply (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (utau otau : ℕ∞) (s : ℕ) :
    (discKernelIntervalVec H utau otau) s = ∑' t : discInterval utau otau, k s t.1 :=
  discKernelSetVec_apply hH hk (discInterval utau otau) s

/-- Indicator-sum form of `discKernelIntervalVec_apply`. -/
theorem discKernelIntervalVec_apply_indicator (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (utau otau : ℕ∞) (s : ℕ) :
    (discKernelIntervalVec H utau otau) s =
      ∑' t : ℕ, (discInterval utau otau).indicator (fun t ↦ k s t) t := by
  rw [discKernelIntervalVec_apply hH hk,
    tsum_subtype (discInterval utau otau) (fun t ↦ k s t)]

/-- Product-sum form of the squared RKHS norm of `discKernelIntervalVec` (`eqn:sum_kt`). -/
theorem norm_discKernelIntervalVec_sq_prod (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (utau otau : ℕ∞) :
    ‖discKernelIntervalVec H utau otau‖ ^ 2 =
      ∑' p : (discInterval utau otau ×ˢ discInterval utau otau : Set (ℕ × ℕ)), k p.1.1 p.1.2 :=
  norm_discKernelSetVec_sq_prod hH hk (discInterval utau otau)

/-- Iterated-sum form of the squared RKHS norm of `discKernelIntervalVec` (`eqn:sum_kt`). -/
theorem norm_discKernelIntervalVec_sq (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (utau otau : ℕ∞) :
    ‖discKernelIntervalVec H utau otau‖ ^ 2 =
      ∑' s : discInterval utau otau, ∑' t : discInterval utau otau, k s.1 t.1 :=
  norm_discKernelSetVec_sq hH hk (discInterval utau otau)

/-- Reproducing sum identity for `discKernelIntervalVec` (`eqn:sum_gt` in `lem:sum_kernel_I`). -/
theorem inner_discKernelIntervalVec (hH : IsRKHSWithKernel H k) (hk : IsDiscIntegrableKernel k)
    (utau otau : ℕ∞) (g : H) :
    ⟪discKernelIntervalVec H utau otau, g⟫_ℝ = ∑' t : discInterval utau otau, g t.1 :=
  inner_discKernelSetVec hH hk (discInterval utau otau) g

/-- Indicator-sum form of `inner_discKernelIntervalVec`. -/
theorem inner_discKernelIntervalVec_indicator (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (utau otau : ℕ∞) (g : H) :
    ⟪discKernelIntervalVec H utau otau, g⟫_ℝ =
      ∑' t : ℕ, (discInterval utau otau).indicator (fun t ↦ g t) t := by
  rw [inner_discKernelIntervalVec hH hk, tsum_subtype (discInterval utau otau) (fun t ↦ g t)]

/-- On a finite discrete interval `[a, b]`, `discKernelIntervalVec` equals the finite sum
$\sum_{t \in [a, b]} \mathbb{k}(\cdot, t)$. -/
theorem discKernelIntervalVec_coe_coe (utau a : ℕ) :
    discKernelIntervalVec H (utau : ℕ∞) (a : ℕ∞) =
      ∑ t ∈ Finset.Icc utau a, RKHS.kerFun H t 1 := by
  rw [discKernelIntervalVec_def, discKernelSetVec_def, discInterval_coe_coe,
    tsum_subtype (Set.Icc utau a) (fun t ↦ RKHS.kerFun H t 1)]
  rw [← Finset.coe_Icc utau a, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [Set.indicator_of_mem (Finset.mem_coe.mpr ht)]
  · intro t ht
    rw [Set.indicator_of_notMem ht]

/-- Convergence of finite partial sums $\sum_{t = a}^n \mathbb{k}(\cdot, t)$ to
`discKernelIntervalVec H a ⊤` as $n \to \infty$. -/
theorem tendsto_discKernelIntervalVec_coe_top (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (a : ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.Icc a n, RKHS.kerFun H t 1) atTop
      (𝓝 (discKernelIntervalVec H (a : ℕ∞) ⊤)) := by
  classical
  have hsum : Summable (fun t : ℕ ↦ (discInterval (a : ℕ∞) ⊤).indicator
      (fun t ↦ RKHS.kerFun H t 1) t) :=
    (summable_kerFun_one_of_isDiscIntegrableKernel hH hk).indicator _
  have ht := (tendsto_add_atTop_iff_nat 1).mpr hsum.hasSum.tendsto_sum_nat
  rw [← tsum_subtype (discInterval (a : ℕ∞) ⊤) (fun t ↦ RKHS.kerFun H t 1)] at ht
  refine ht.congr' (eventually_atTop.mpr ⟨a, fun n _ ↦ ?_⟩)
  have hsub : (Finset.range (n + 1)).filter (· ∈ discInterval (a : ℕ∞) ⊤) = Finset.Icc a n := by
    ext t
    simp [discInterval_coe_top, and_comm]
  rw [Finset.sum_indicator_eq_sum_filter, hsub]

/-- **Discrete-Time Kernel Interval Summation (`lem:sum_kernel_I`)**:
for an integrable discrete-time Mercer kernel `k`, a complete RKHS `H` with kernel `k`, and
extended bounds $\underline{\tau}, \bar{\tau} \in \mathbb{N}_\infty$, there exists a unique element
$h \in H$ representing $s \mapsto \sum_{\underline{\tau} \le t \le \bar{\tau}} \mathbb{k}(s, t)$,
and it satisfies both the squared-norm formula `eqn:sum_kt` and the reproducing sum identity
`eqn:sum_gt`. -/
theorem existsUnique_mem_rkhs_sum_kernel_interval (hH : IsRKHSWithKernel H k)
    (hk : IsDiscIntegrableKernel k) (utau otau : ℕ∞) :
    ∃! h : H,
      (∀ s : ℕ, h s = ∑' t : discInterval utau otau, k s t.1) ∧
        ‖h‖ ^ 2 =
          ∑' p : (discInterval utau otau ×ˢ discInterval utau otau : Set (ℕ × ℕ)), k p.1.1 p.1.2 ∧
        ∀ g : H, ∑' t : discInterval utau otau, g t.1 = ⟪h, g⟫_ℝ := by
  refine ⟨discKernelIntervalVec H utau otau,
    ⟨discKernelIntervalVec_apply hH hk utau otau,
      norm_discKernelIntervalVec_sq_prod hH hk utau otau,
      fun g ↦ (inner_discKernelIntervalVec hH hk utau otau g).symm⟩,
    fun h ⟨hh, _, _⟩ ↦ ?_⟩
  refine RKHS.ext fun s ↦ ?_
  rw [hh s, discKernelIntervalVec_apply hH hk utau otau s]

end DiscKernelIntegration

end Papers.arxiv_2204_08092
