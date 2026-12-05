module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.Apriori
public import Papers.arxiv_2211_12295.SolutionEquiv

import PaperLib.Analysis.Convex.IntervalJensen.Basic
import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-Time Blow-Up via Ordinary Differential Inequality for `a ≤ 0`

This module proves finite-time blow-up (`Proposition 5.1`) for continuous cone-supported solutions
of the characteristic-weighted derivative wave integral equation when `a ≤ 0` and
`∫ g(x) dx > 0`, following the integration along `t = x + R`, Jensen inequality, and Zhou-type
ordinary differential inequality comparison argument.

## Main declarations

* `Papers.arxiv_2211_12295.blowup_of_a_le_zero`: upper lifespan bound `T < C * eps^{-(p-1)/(-a)}`
  for `a < 0` and `T < exp(C * eps^{-(p-1)})` for `a = 0` when `0 < ∫ x in (-R)..R, g x`.
* `Papers.arxiv_2211_12295.blowup_of_a_le_zero_integral_univ`: corollary stated directly with
  the full-line integral hypothesis `0 < ∫ x : ℝ, g x`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 5, Proposition 5.1.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Support boundary vanishing and free-wave ray evaluation -/

section FreeWaveRay

private lemma eq_zero_of_notMem_tsupport_Icc {R z : ℝ} {h : ℝ → ℝ}
    (hh : tsupport h ⊆ Set.Icc (-R) R) (hz : R < |z|) : h z = 0 := by
  have hnot : z ∉ tsupport h := by
    intro hmem
    have hIcc := hh hmem
    rw [Set.mem_Icc, ← abs_le] at hIcc
    linarith
  exact Function.notMem_support.mp fun hsupp ↦ hnot (subset_tsupport h hsupp)

private lemma eq_zero_at_endpoints_of_tsupport_Icc {R : ℝ} {h : ℝ → ℝ}
    (hh : Continuous h) (hsupp : tsupport h ⊆ Set.Icc (-R) R) :
    h (-R) = 0 ∧ h R = 0 := by
  refine ⟨?_, ?_⟩
  · have hlim : Tendsto h (𝓝[<] (-R)) (𝓝 (h (-R))) := hh.continuousAt.continuousWithinAt
    have hev : h =ᶠ[𝓝[<] (-R)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Set.mem_Iio] at hz
      have hgt : R < |z| := lt_of_lt_of_le (by linarith) (neg_le_abs z)
      exact eq_zero_of_notMem_tsupport_Icc hsupp hgt
    exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  · have hlim : Tendsto h (𝓝[>] R) (𝓝 (h R)) := hh.continuousAt.continuousWithinAt
    have hev : h =ᶠ[𝓝[>] R] 0 := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Set.mem_Ioi] at hz
      have hgt : R < |z| := lt_of_lt_of_le hz (le_abs_self z)
      exact eq_zero_of_notMem_tsupport_Icc hsupp hgt
    exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds

private lemma freeWave_eq_half_integral_on_ray {R x : ℝ} (hR : 1 ≤ R) (hx : R ≤ x)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    freeWave f g x (x + R) = 2⁻¹ * ∫ z in (-R)..R, g z := by
  have hf_end := eq_zero_at_endpoints_of_tsupport_Icc hf hf_supp
  have hxp : x + (x + R) = 2 * x + R := by ring
  have hxm : x - (x + R) = -R := by ring
  have hf_hi : f (2 * x + R) = 0 :=
    eq_zero_of_notMem_tsupport_Icc hf_supp (lt_of_lt_of_le (by linarith) (le_abs_self _))
  have hint_split : ∫ z in (-R)..(2 * x + R), g z =
      (∫ z in (-R)..R, g z) + ∫ z in R..(2 * x + R), g z :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (-R) R) (hg.intervalIntegrable R (2 * x + R))).symm
  have hint_tail : ∫ z in R..(2 * x + R), g z = 0 := by
    refine integral_eq_zero_of_eq_zero_on_Ico (by linarith) fun z hz ↦ ?_
    rcases eq_or_lt_of_le hz.1 with rfl | hlt
    · exact (eq_zero_at_endpoints_of_tsupport_Icc hg hg_supp).2
    · exact eq_zero_of_notMem_tsupport_Icc hg_supp (lt_of_lt_of_le hlt (le_abs_self z))
  rw [freeWave_def, TauCeti.PDE.dAlembert_def, smul_eq_mul, smul_eq_mul,
    hxp, hxm, hf_hi, hf_end.1, hint_split, hint_tail]
  ring

end FreeWaveRay

/-! ### 2. Integrated solution along rays and `t = x + R` -/

section IntegratedSolution

private lemma integratedSol_eq_freeWave_add_duhamelOp {p a b eps R T : ℝ}
    (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ s in (0 : ℝ)..t, U x s) + eps * f x =
      eps * freeWave f g x t + duhamelOp a b (fun y s ↦ |U y s| ^ p) x t := by
  obtain ⟨hU_cont, _, hU_eq⟩ := (isIntegralDerivSol_iff p a b eps R T f g U).mp hU
  let v : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p
  have hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)
  have h1 : IntervalIntegrable (fun s ↦ eps * freeWaveDt f g x s) volume 0 t := by
    have hc : Continuous (fun s ↦ freeWaveDt f g x s) := by
      simp_rw [freeWaveDt_def]
      exact continuous_const.mul
        ((((hf.continuous_deriv_one.comp (continuous_const.add continuous_id)).sub
          (hf.continuous_deriv_one.comp (continuous_const.sub continuous_id))).add
          (hg.comp (continuous_const.add continuous_id))).add
          (hg.comp (continuous_const.sub continuous_id)))
    exact (hc.const_mul eps).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s ↦ duhamelDtOp a b v x s) volume 0 t :=
    ((continuousOn_duhamelDtOp_slice hT.le hv x).mono
      (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have hcongr : ∫ s in (0 : ℝ)..t, U x s =
      ∫ s in (0 : ℝ)..t, (eps * freeWaveDt f g x s + duhamelDtOp a b v x s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact hU_eq x s ⟨hs.1, hs.2.trans ht.2⟩
  rw [hcongr, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_freeWaveDt_eq_freeWave_sub hf hg x t,
    integral_duhamelDtOp_eq_duhamelOp_on hv x ht]
  ring

private lemma integratedSol_eq_zero_on_ray {p a b eps R T : ℝ}
    (hR : 1 ≤ R) (hRT : 2 * R ≤ T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_supp : tsupport f ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {y : ℝ} (hy : y ∈ Set.Icc R (T - R)) :
    (∫ s in (0 : ℝ)..(y - R), U y s) + eps * f y = 0 := by
  obtain ⟨hU_cont, hU_supp, _⟩ := (isIntegralDerivSol_iff p a b eps R T f g U).mp hU
  have hV_supp := classicalSolution_support_of_integralDerivSol (eps := eps) hf_supp hU_supp
  rcases eq_or_lt_of_le hy.1 with rfl | hlt
  · simp [(eq_zero_at_endpoints_of_tsupport_Icc hf.continuous hf_supp).2]
  · have hT : 0 < T := by linarith
    have hyR_mem : y - R ∈ Set.Icc 0 T := ⟨by linarith, by linarith [hy.2]⟩
    have hU_slice : ContinuousOn (fun s ↦ U y s) (Set.Icc 0 T) :=
      hU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hs ↦ ⟨Set.mem_univ y, hs⟩
    have hV_cont :
        ContinuousOn (fun t ↦ (∫ s in (0 : ℝ)..t, U y s) + eps * f y) (Set.Icc 0 T) := by
      have hF : ContinuousOn (Function.uncurry fun s (_ : ℝ) ↦ U y s)
          (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
        hU_slice.comp continuousOn_fst fun _ hp ↦ hp.1
      have hint_cont : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, U y s) (Set.Icc 0 T) :=
        intervalIntegral.continuousOn_integral_upper_of_continuousOn hF ⟨le_rfl, hT.le⟩
          continuousOn_id fun _ ht ↦ ht
      exact hint_cont.add continuousOn_const
    have hlim : Tendsto (fun t ↦ (∫ s in (0 : ℝ)..t, U y s) + eps * f y)
        (𝓝[<] (y - R)) (𝓝 ((∫ s in (0 : ℝ)..(y - R), U y s) + eps * f y)) :=
      (hV_cont.continuousAt (Icc_mem_nhds (by linarith) (by linarith [hy.2]))).continuousWithinAt
    have hev : (fun t ↦ (∫ s in (0 : ℝ)..t, U y s) + eps * f y) =ᶠ[𝓝[<] (y - R)] 0 := by
      have hmem : Set.Ioo (0 : ℝ) (y - R) ∈ 𝓝[<] (y - R) :=
        Ioo_mem_nhdsLT (by linarith)
      filter_upwards [hmem] with t ht
      have htT : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le.trans hyR_mem.2⟩
      have hcone : t + R < |y| := lt_of_lt_of_le (by linarith [ht.2]) (le_abs_self y)
      exact hV_supp y t htT hcone
    exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds

private lemma integratedSol_ray_eq_intervalIntegral {p a b eps R T : ℝ}
    (hR : 1 ≤ R) (hRT : 2 * R ≤ T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf_supp : tsupport f ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {y : ℝ} (hy : y ∈ Set.Icc R (T - R)) :
    (∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y = ∫ s in (y - R)..(y + R), U y s := by
  obtain ⟨hU_cont, _, _⟩ := (isIntegralDerivSol_iff p a b eps R T f g U).mp hU
  have hU_slice : ContinuousOn (fun s ↦ U y s) (Set.Icc 0 T) :=
    hU_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hs ↦ ⟨Set.mem_univ y, hs⟩
  have h1 : IntervalIntegrable (fun s ↦ U y s) volume 0 (y - R) :=
    (hU_slice.mono (Set.uIcc_subset_Icc ⟨le_rfl, by linarith⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
  have h2 : IntervalIntegrable (fun s ↦ U y s) volume (y - R) (y + R) :=
    (hU_slice.mono (Set.uIcc_subset_Icc ⟨by linarith [hy.1], by linarith [hy.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, add_right_comm,
    integratedSol_eq_zero_on_ray hR hRT hf hf_supp hU hy, zero_add]

end IntegratedSolution

/-! ### 3. Kernel lower bound, double-integral swap, and Jensen inequality -/

section RayIntegralInequality

private def blowupKernelConst (a b R : ℝ) : ℝ :=
  (2 : ℝ) ^ (-|1 + a|) * (3 : ℝ) ^ (-|1 + b|) *
    ((2 : ℝ) ^ (-|1 + a|) * (1 + R) ^ (-|1 + b|))

private lemma blowupKernelConst_pos (a b : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    0 < blowupKernelConst a b R := by
  unfold blowupKernelConst
  exact mul_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by linarith) _))

private lemma charKernel_lower_on_strip {a b R y s : ℝ}
    (hR : 1 ≤ R) (hy : R ≤ y) (hs : s ∈ Set.Icc (y - R) (y + R)) :
    blowupKernelConst a b R * (R + y) ^ (-(1 + a)) ≤ charKernel a b y s := by
  have hy_nonneg : 0 ≤ y := by linarith
  have hs_nonneg : 0 ≤ s := by linarith [hs.1]
  have hRy_pos : 0 < R + y := by linarith
  have hlow := charKernel_lower a b y s hs_nonneg
  rw [abs_of_nonneg hy_nonneg] at hlow
  have h1 : (2 : ℝ) ^ (-|1 + a|) * (R + y) ^ (-(1 + a)) ≤
      (1 + s + y) ^ (-(1 + a)) := by
    rcases le_total (-(1 + a)) 0 with hexp | hexp
    · have hbase : (2 : ℝ) ^ (-|1 + a|) ≤ (2 : ℝ) ^ (-(1 + a)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg (le_abs_self (1 + a)))
      have hle : 1 + s + y ≤ 2 * (R + y) := by linarith [hs.2]
      calc
        (2 : ℝ) ^ (-|1 + a|) * (R + y) ^ (-(1 + a))
          ≤ (2 : ℝ) ^ (-(1 + a)) * (R + y) ^ (-(1 + a)) :=
            mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hRy_pos.le _)
        _ = (2 * (R + y)) ^ (-(1 + a)) :=
            (Real.mul_rpow (by norm_num) hRy_pos.le).symm
        _ ≤ (1 + s + y) ^ (-(1 + a)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) hle hexp
    · have hbase : (2 : ℝ) ^ (-|1 + a|) ≤ (2 : ℝ) ^ (1 + a) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_abs_le (1 + a))
      have h2inv : (2 : ℝ) ^ (1 + a) = (2⁻¹ : ℝ) ^ (-(1 + a)) := by
        rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
      have hle : 2⁻¹ * (R + y) ≤ 1 + s + y := by linarith
      calc
        (2 : ℝ) ^ (-|1 + a|) * (R + y) ^ (-(1 + a))
          ≤ (2 : ℝ) ^ (1 + a) * (R + y) ^ (-(1 + a)) :=
            mul_le_mul_of_nonneg_right hbase (Real.rpow_nonneg hRy_pos.le _)
        _ = (2⁻¹ : ℝ) ^ (-(1 + a)) * (R + y) ^ (-(1 + a)) := by rw [h2inv]
        _ = (2⁻¹ * (R + y)) ^ (-(1 + a)) :=
            (Real.mul_rpow (by norm_num) hRy_pos.le).symm
        _ ≤ (1 + s + y) ^ (-(1 + a)) :=
            Real.rpow_le_rpow (by positivity) hle hexp
  have h2 : (1 + R) ^ (-|1 + b|) ≤ (1 + |s - y|) ^ (-(1 + b)) := by
    have h1R : 1 ≤ 1 + R := by linarith
    rcases le_total (-(1 + b)) 0 with hexp | hexp
    · have hbase : (1 + R) ^ (-|1 + b|) ≤ (1 + R) ^ (-(1 + b)) :=
        Real.rpow_le_rpow_of_exponent_le h1R (neg_le_neg (le_abs_self (1 + b)))
      have habs : |s - y| ≤ R := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact hbase.trans (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp)
    · have hbase : (1 + R) ^ (-|1 + b|) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h1R (neg_nonpos.mpr (abs_nonneg _))
      exact hbase.trans (Real.one_le_rpow (by linarith [abs_nonneg (s - y)]) hexp)
  calc
    blowupKernelConst a b R * (R + y) ^ (-(1 + a))
      = (2 : ℝ) ^ (-|1 + a|) * (3 : ℝ) ^ (-|1 + b|) *
          (((2 : ℝ) ^ (-|1 + a|) * (R + y) ^ (-(1 + a))) * (1 + R) ^ (-|1 + b|)) := by
        unfold blowupKernelConst
        ring
    _ ≤ (2 : ℝ) ^ (-|1 + a|) * (3 : ℝ) ^ (-|1 + b|) *
          ((1 + s + y) ^ (-(1 + a)) * (1 + |s - y|) ^ (-(1 + b))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (by linarith) _)) (by positivity)
    _ ≤ charKernel a b y s := hlow

private lemma duhamelOp_ray_ge_iterated {p a b R T x : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R)
    {U : ℝ → ℝ → ℝ} (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hx : x ∈ Set.Icc R (T - R)) :
    2⁻¹ * ∫ y in R..x, ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s ≤
      duhamelOp a b (fun y s ↦ |U y s| ^ p) x (x + R) := by
  let Φ : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p * charKernel a b y s
  have hΦ_cont : ContinuousOn (Function.uncurry Φ) (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)).mul
      (contDiff_charKernel a b (n := 0)).continuous.continuousOn
  have hΦ_nonneg : ∀ y s : ℝ, 0 ≤ Φ y s := fun y s ↦
    mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (charKernel_nonneg _ _ _ _)
  let E : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 - R < q.2 ∧ q.2 < q.1 + R}
  have hE_meas : MeasurableSet E :=
    (measurableSet_lt (measurable_fst.sub measurable_const) measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.add measurable_const))
  let H : ℝ → ℝ → ℝ := fun y s ↦ E.indicator (Function.uncurry Φ) (y, s)
  have hH_int : IntegrableOn (Function.uncurry H) (Set.uIoc R x ×ˢ Set.uIoc 0 (x + R)) := by
    have hbox : ContinuousOn (Function.uncurry Φ) (Set.Icc R x ×ˢ Set.Icc 0 (x + R)) :=
      hΦ_cont.mono fun q hq ↦ ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans (by linarith [hx.2])⟩⟩
    have hIoc : IntegrableOn (Function.uncurry Φ) (Set.uIoc R x ×ˢ Set.uIoc 0 (x + R)) := by
      rw [Set.uIoc_of_le hx.1, Set.uIoc_of_le (by linarith [hx.1])]
      exact (hbox.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    exact (hIoc.indicator hE_meas).congr_fun (fun _ _ ↦ rfl)
      (measurableSet_uIoc.prod measurableSet_uIoc)
  have hlhs : (∫ y in R..x, ∫ s in (y - R)..(y + R), Φ y s) =
      ∫ y in R..x, ∫ s in (0 : ℝ)..(x + R), H y s := by
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith : y - R ≤ y + R),
      intervalIntegral.integral_of_le (by linarith [hx.1])]
    have hind : (fun s ↦ H y s) = (Set.Ioo (y - R) (y + R)).indicator (Φ y) := by
      ext s
      by_cases hs : s ∈ Set.Ioo (y - R) (y + R)
      · rw [Set.mem_Ioo] at hs
        simp [H, E, hs]
      · rw [Set.mem_Ioo] at hs
        simp [H, E, hs]
    have hset : Set.Ioc 0 (x + R) ∩ Set.Ioo (y - R) (y + R) = Set.Ioo (y - R) (y + R) := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [hy.1, h.1], by linarith [hy.2, h.2]⟩, h⟩⟩
    rw [hind, setIntegral_indicator measurableSet_Ioo, hset,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hrhs : (∫ s in (0 : ℝ)..(x + R), ∫ y in R..x, H y s) ≤
      ∫ s in (0 : ℝ)..(x + R), ∫ y in (x - (x + R) + s)..(x + (x + R) - s), Φ y s := by
    have hinner_cont : ContinuousOn (fun s ↦ ∫ y in (x - (x + R) + s)..(x + (x + R) - s), Φ y s)
        (Set.Icc 0 (x + R)) := by
      have hbox : ContinuousOn (Function.uncurry Φ)
          (Set.Icc (-R) (2 * x + R) ×ˢ Set.Icc 0 (x + R)) :=
        hΦ_cont.mono fun q hq ↦ ⟨Set.mem_univ _, ⟨hq.2.1, hq.2.2.trans (by linarith [hx.2])⟩⟩
      exact intervalIntegral.continuousOn_integral_of_continuousOn hbox
        (by fun_prop : ContinuousOn (fun s : ℝ ↦ x - (x + R) + s) (Set.Icc 0 (x + R)))
        (by fun_prop : ContinuousOn (fun s : ℝ ↦ x + (x + R) - s) (Set.Icc 0 (x + R)))
        (fun r hr ↦ ⟨by linarith [hr.1, hx.1], by linarith [hr.2, hx.1]⟩)
        (fun r hr ↦ ⟨by linarith [hr.2, hx.1], by linarith [hr.1, hx.1]⟩)
    have hint_outer_lhs : IntervalIntegrable (fun s ↦ ∫ y in R..x, H y s) volume 0 (x + R) := by
      refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [hx.1])).mpr ?_
      have hH_prod : IntegrableOn (Function.uncurry fun s y ↦ H y s)
          (Set.uIoc 0 (x + R) ×ˢ Set.uIoc R x) :=
        hH_int.swap
      rw [Set.uIoc_of_le (by linarith [hx.1]), Set.uIoc_of_le hx.1, IntegrableOn,
        Measure.volume_eq_prod, ← Measure.prod_restrict] at hH_prod
      simp_rw [intervalIntegral.integral_of_le hx.1]
      exact hH_prod.integral_prod_left
    refine intervalIntegral.integral_mono_on (by linarith [hx.1]) hint_outer_lhs
      (hinner_cont.intervalIntegrable_of_Icc (by linarith [hx.1])) fun s hs ↦ ?_
    have hle_ray : x - (x + R) + s ≤ x + (x + R) - s := by linarith [hs.2]
    rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hle_ray]
    have hint_Hy : IntegrableOn (fun y ↦ H y s) (Set.Ioc R x) := by
      have hslice : ContinuousOn (Φ · s) (Set.Icc R x) :=
        hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans (by linarith [hx.2])⟩⟩
      exact ((hslice.intervalIntegrable_of_Icc hx.1).1.indicator
        (measurableSet_Ioo (a := s - R) (b := s + R))).congr_fun
        (fun y _ ↦ by
          by_cases hy_mem : y ∈ Set.Ioo (s - R) (s + R)
          · rw [Set.mem_Ioo] at hy_mem
            have hyE : (y, s) ∈ E := ⟨by dsimp [E]; linarith [hy_mem.2],
              by dsimp [E]; linarith [hy_mem.1]⟩
            simp [H, hy_mem, hyE]
          · rw [Set.mem_Ioo] at hy_mem
            have hnotE : (y, s) ∉ E := by
              dsimp [E]
              intro hE
              exact hy_mem ⟨by linarith [hE.2], by linarith [hE.1]⟩
            simp [H, hy_mem, hnotE]) measurableSet_Ioc
    have hint_Phi :
        IntegrableOn (fun y ↦ Φ y s) (Set.Ioc (x - (x + R) + s) (x + (x + R) - s)) := by
      have hslice : ContinuousOn (Φ · s) (Set.Icc (x - (x + R) + s) (x + (x + R) - s)) :=
        hΦ_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ _ ↦ ⟨Set.mem_univ _, ⟨hs.1, hs.2.trans (by linarith [hx.2])⟩⟩
      exact (hslice.intervalIntegrable_of_Icc hle_ray).1
    rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine integral_mono (hint_Hy.integrable_indicator measurableSet_Ioc)
      (hint_Phi.integrable_indicator measurableSet_Ioc) fun y ↦ ?_
    by_cases hcond : y ∈ Set.Ioc R x ∧ (s - R < y ∧ y < s + R)
    · rcases hcond with ⟨hyI, hy1, hy2⟩
      have hyE : (y, s) ∈ E := ⟨by dsimp [E]; linarith, by dsimp [E]; linarith⟩
      have hy_ray : y ∈ Set.Ioc (x - (x + R) + s) (x + (x + R) - s) :=
        ⟨by linarith, by linarith [hyI.2]⟩
      rw [Set.indicator_of_mem hyI, Set.indicator_of_mem hy_ray]
      simp [H, hyE]
    · have hzero : (Set.Ioc R x).indicator (fun z ↦ H z s) y = 0 := by
        by_cases hyI : y ∈ Set.Ioc R x
        · have hnotE : (y, s) ∉ E := by
            dsimp [E]
            intro hE
            exact hcond ⟨hyI, by linarith [hE.2], by linarith [hE.1]⟩
          simp [H, hyI, hnotE]
        · exact Set.indicator_of_notMem hyI _
      rw [hzero]
      exact Set.indicator_nonneg (fun z _ ↦ hΦ_nonneg z s) y
  have hiter_le : (∫ y in R..x, ∫ s in (y - R)..(y + R), Φ y s) ≤
      ∫ s in (0 : ℝ)..(x + R), ∫ y in (x - (x + R) + s)..(x + (x + R) - s), Φ y s := by
    calc
      (∫ y in R..x, ∫ s in (y - R)..(y + R), Φ y s)
        = ∫ y in R..x, ∫ s in (0 : ℝ)..(x + R), H y s := hlhs
      _ = ∫ s in (0 : ℝ)..(x + R), ∫ y in R..x, H y s :=
          MeasureTheory.intervalIntegral_intervalIntegral_swap hH_int
      _ ≤ ∫ s in (0 : ℝ)..(x + R), ∫ y in (x - (x + R) + s)..(x + (x + R) - s), Φ y s := hrhs
  rw [duhamelOp_def, TauCeti.PDE.waveDuhamel_def, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hiter_le (by norm_num)

private lemma rpow_abs_intervalIntegral_le {p R T y : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R)
    {U : ℝ → ℝ → ℝ} (hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hy : y ∈ Set.Icc R (T - R)) :
    (2 * R) ^ (1 - p) * |∫ s in (y - R)..(y + R), U y s| ^ p ≤
      ∫ s in (y - R)..(y + R), |U y s| ^ p := by
  have hp0 : 0 < p := by linarith
  have h2R_pos : 0 < 2 * R := by linarith
  have hle : y - R ≤ y + R := by linarith
  let μ : Measure ℝ := volume.restrict (Set.Ioc (y - R) (y + R))
  have hμ_real : μ.real Set.univ = 2 * R := by
    simp only [μ, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioc]
    have hsub : y + R - (y - R) = 2 * R := by ring
    rw [hsub, ENNReal.toReal_ofReal h2R_pos.le]
  have hμ_ne : μ ≠ 0 := by
    intro h0
    simp [h0] at hμ_real
    linarith
  have : NeZero μ := ⟨hμ_ne⟩
  have hU_slice : ContinuousOn (fun s ↦ U y s) (Set.Icc (y - R) (y + R)) := by
    refine hU_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ?_
    dsimp
    exact ⟨Set.mem_univ y, ⟨by linarith [hy.1, hs.1], by linarith [hy.2, hs.2]⟩⟩
  have hδ_int : Integrable (fun s ↦ |U y s|) μ :=
    (hU_slice.abs.intervalIntegrable_of_Icc hle).1
  have hgδ_int : Integrable (fun s ↦ |U y s| ^ p) μ :=
    ((hU_slice.abs.rpow_const fun _ _ ↦ Or.inr hp0.le).intervalIntegrable_of_Icc hle).1
  have hjensen := PaperLib.ConvexOn.map_average_le_real (μ := μ) (convexOn_rpow hp.le)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hδ_int hgδ_int
  simp only [average_eq, hμ_real, smul_eq_mul] at hjensen
  have havg_eq : ((2 * R)⁻¹ * ∫ s, |U y s| ∂μ) ^ p =
      (2 * R) ^ (-p) * (∫ s in (y - R)..(y + R), |U y s|) ^ p := by
    have hint_nonneg : 0 ≤ ∫ s in (y - R)..(y + R), |U y s| :=
      intervalIntegral.integral_nonneg hle fun _ _ ↦ abs_nonneg _
    rw [← intervalIntegral.integral_of_le hle,
      Real.mul_rpow (inv_nonneg.mpr h2R_pos.le) hint_nonneg,
      Real.inv_rpow h2R_pos.le, ← Real.rpow_neg h2R_pos.le]
  rw [havg_eq, ← intervalIntegral.integral_of_le hle] at hjensen
  have htri : |∫ s in (y - R)..(y + R), U y s| ^ p ≤
      (∫ s in (y - R)..(y + R), |U y s|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) (intervalIntegral.abs_integral_le_integral_abs hle) hp0.le
  calc
    (2 * R) ^ (1 - p) * |∫ s in (y - R)..(y + R), U y s| ^ p
      ≤ (2 * R) ^ (1 - p) * (∫ s in (y - R)..(y + R), |U y s|) ^ p :=
        mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg h2R_pos.le _)
    _ = (2 * R) * ((2 * R) ^ (-p) * (∫ s in (y - R)..(y + R), |U y s|) ^ p) := by
        have h1p : (2 * R) ^ (1 - p) = (2 * R) ^ (1 : ℝ) * (2 * R) ^ (-p) := by
          rw [← Real.rpow_add h2R_pos]
          ring_nf
        rw [h1p, Real.rpow_one]
        ring
    _ ≤ (2 * R) * ((2 * R)⁻¹ * ∫ s in (y - R)..(y + R), |U y s| ^ p) :=
        mul_le_mul_of_nonneg_left hjensen h2R_pos.le
    _ = ∫ s in (y - R)..(y + R), |U y s| ^ p := by
        field_simp [h2R_pos.ne']

private def blowupOdeConst (p a b R : ℝ) : ℝ :=
  2⁻¹ * blowupKernelConst a b R * (2 * R) ^ (1 - p)

private lemma blowupOdeConst_pos (p a b : ℝ) {R : ℝ} (hR : 1 ≤ R) :
    0 < blowupOdeConst p a b R := by
  unfold blowupOdeConst
  have hk := blowupKernelConst_pos a b hR
  have h2R : 0 < 2 * R := by linarith
  positivity

private lemma integratedSol_ray_integral_ineq {p a b eps R T : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hRT : 2 * R ≤ T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : Continuous g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ} (hU : IsIntegralDerivSol p a b eps R T f g U)
    {x : ℝ} (hx : x ∈ Set.Icc R (T - R)) :
    (2⁻¹ * ∫ z in (-R)..R, g z) * eps +
        blowupOdeConst p a b R *
          ∫ y in R..x, (R + y) ^ (-(1 + a)) *
            |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p ≤
      (∫ s in (0 : ℝ)..(x + R), U x s) + eps * f x := by
  obtain ⟨hU_cont, _, _⟩ := (isIntegralDerivSol_iff p a b eps R T f g U).mp hU
  have hT : 0 < T := by linarith
  have hxR_mem : x + R ∈ Set.Icc 0 T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hV_eq := integratedSol_eq_freeWave_add_duhamelOp hp hT hf hg hU x hxR_mem
  have hfree := freeWave_eq_half_integral_on_ray hR hx.1 hf.continuous hg hf_supp hg_supp
  have hduh := duhamelOp_ray_ge_iterated (a := a) (b := b) hp hR hU_cont hx
  let c_k : ℝ := blowupKernelConst a b R
  let c_j : ℝ := (2 * R) ^ (1 - p)
  have hc_k_pos : 0 < c_k := blowupKernelConst_pos a b hR
  have hc_j_pos : 0 < c_j := Real.rpow_pos_of_pos (by linarith) _
  have hint1 : IntervalIntegrable
      (fun y ↦ (c_k * c_j) * ((R + y) ^ (-(1 + a)) *
        |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p)) volume R x := by
    have hF_cont : ContinuousOn (fun y ↦ (∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)
        (Set.Icc R x) := by
      have hG : ContinuousOn (Function.uncurry fun s y ↦ U y s)
          (Set.Icc 0 T ×ˢ Set.Icc R x) :=
        hU_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
          fun _ hq ↦ ⟨Set.mem_univ _, hq.1⟩
      have hint_c : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..(y + R), U y s) (Set.Icc R x) :=
        intervalIntegral.continuousOn_integral_upper_of_continuousOn hG ⟨le_rfl, hT.le⟩
          (continuousOn_id.add continuousOn_const)
          fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
      exact hint_c.add (continuousOn_const.mul hf.continuous.continuousOn)
    have hpow_c : ContinuousOn (fun y ↦ (R + y) ^ (-(1 + a))) (Set.Icc R x) := by
      refine (continuousOn_const.add continuousOn_id).rpow_const fun y hy ↦ Or.inl ?_
      dsimp
      linarith [hy.1]
    have habs_c : ContinuousOn
        (fun y ↦ |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p) (Set.Icc R x) :=
      hF_cont.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
    exact ((continuousOn_const.mul (hpow_c.mul habs_c))).intervalIntegrable_of_Icc hx.1
  have hint2 : IntervalIntegrable
      (fun y ↦ ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s) volume R x := by
    let Φ : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p * charKernel a b y s
    have hΦ_cont : ContinuousOn (Function.uncurry fun s y ↦ Φ y s)
        (Set.Icc 0 T ×ˢ Set.Icc R x) :=
      (((continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
        hU_cont (fun _ _ ↦ Set.mem_univ _)).mul
        (contDiff_charKernel a b (n := 0)).continuous.continuousOn).comp
        (continuous_snd.prodMk continuous_fst).continuousOn
        fun _ hq ↦ ⟨Set.mem_univ _, hq.1⟩
    refine (intervalIntegral.continuousOn_integral_of_continuousOn hΦ_cont
      (continuousOn_id.sub continuousOn_const) (continuousOn_id.add continuousOn_const)
      (fun _ hy ↦ ?_) (fun _ hy ↦ ?_)).intervalIntegrable_of_Icc hx.1
    · dsimp
      exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
    · dsimp
      exact ⟨by linarith [hy.1], by linarith [hy.2, hx.2]⟩
  have hmono : (c_k * c_j) *
      ∫ y in R..x, (R + y) ^ (-(1 + a)) *
        |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p ≤
      ∫ y in R..x, ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hx.1 hint1 hint2 fun y hy ↦ ?_
    have hyT : y ∈ Set.Icc R (T - R) := ⟨hy.1, hy.2.trans hx.2⟩
    have hV_slice := integratedSol_ray_eq_intervalIntegral hR hRT hf hf_supp hU hyT
    have hjensen := rpow_abs_intervalIntegral_le hp hR hU_cont hyT
    have hU_slice_cont : ContinuousOn (fun s ↦ |U y s| ^ p) (Set.Icc (y - R) (y + R)) := by
      have hU_sl : ContinuousOn (fun s ↦ U y s) (Set.Icc (y - R) (y + R)) := by
        refine hU_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ?_
        dsimp
        exact ⟨Set.mem_univ y, ⟨by linarith [hy.1, hs.1], by linarith [hyT.2, hs.2]⟩⟩
      exact hU_sl.abs.rpow_const fun _ _ ↦ Or.inr (by linarith)
    have hinner_le : (c_k * (R + y) ^ (-(1 + a))) * ∫ s in (y - R)..(y + R), |U y s| ^ p ≤
        ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by linarith)
        ((hU_slice_cont.const_mul _).intervalIntegrable_of_Icc (by linarith))
        ((hU_slice_cont.mul ((contDiff_charKernel a b (n := 0)).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn).intervalIntegrable_of_Icc
          (by linarith))
        fun s hs ↦ ?_
      have hk := charKernel_lower_on_strip (a := a) (b := b) hR hy.1 hs
      calc
        c_k * (R + y) ^ (-(1 + a)) * |U y s| ^ p
          = |U y s| ^ p * (c_k * (R + y) ^ (-(1 + a))) := by ring
        _ ≤ |U y s| ^ p * charKernel a b y s :=
            mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg (abs_nonneg _) _)
    calc
      c_k * c_j * ((R + y) ^ (-(1 + a)) *
          |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p)
        = (c_k * (R + y) ^ (-(1 + a))) *
            (c_j * |∫ s in (y - R)..(y + R), U y s| ^ p) := by
          rw [hV_slice]
          ring
      _ ≤ (c_k * (R + y) ^ (-(1 + a))) * ∫ s in (y - R)..(y + R), |U y s| ^ p :=
          mul_le_mul_of_nonneg_left hjensen
            (mul_nonneg hc_k_pos.le (Real.rpow_nonneg (by linarith [hy.1]) _))
      _ ≤ ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s := hinner_le
  have hstep1 :
      eps * freeWave f g x (x + R) +
        2⁻¹ * ((c_k * c_j) *
          ∫ y in R..x, (R + y) ^ (-(1 + a)) *
            |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p) ≤
      eps * freeWave f g x (x + R) +
        2⁻¹ * ∫ y in R..x, ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hmono (by norm_num))
  have hstep2 :
      eps * freeWave f g x (x + R) +
        2⁻¹ * ∫ y in R..x, ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s ≤
      eps * freeWave f g x (x + R) +
        duhamelOp a b (fun y s ↦ |U y s| ^ p) x (x + R) :=
    add_le_add le_rfl hduh
  calc
    (2⁻¹ * ∫ z in (-R)..R, g z) * eps +
        blowupOdeConst p a b R *
          ∫ y in R..x, (R + y) ^ (-(1 + a)) *
            |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p
      = eps * freeWave f g x (x + R) +
          2⁻¹ * ((c_k * c_j) *
            ∫ y in R..x, (R + y) ^ (-(1 + a)) *
              |((∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y)| ^ p) := by
        rw [hfree]
        unfold blowupOdeConst
        dsimp only [c_k, c_j]
        ring
    _ ≤ eps * freeWave f g x (x + R) +
          2⁻¹ * ∫ y in R..x, ∫ s in (y - R)..(y + R), |U y s| ^ p * charKernel a b y s := hstep1
    _ ≤ eps * freeWave f g x (x + R) +
          duhamelOp a b (fun y s ↦ |U y s| ^ p) x (x + R) := hstep2
    _ = (∫ s in (0 : ℝ)..(x + R), U x s) + eps * f x := hV_eq.symm

end RayIntegralInequality

/-! ### 4. ODE comparison argument and lifespan contradiction -/

section OdeComparison

private lemma ode_comparison_integral_bound {p a R T G eps C_star : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (hRT : 2 * R ≤ T)
    (hG : 0 < G) (heps : 0 < eps) (hC : 0 < C_star)
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Icc R (T - R)))
    (hineq : ∀ x ∈ Set.Icc R (T - R),
      G * eps + C_star * ∫ y in R..x, (R + y) ^ (-(1 + a)) * |F y| ^ p ≤ F x) :
    C_star * ∫ x in R..(T - R), (R + x) ^ (-(1 + a)) ≤ (p - 1)⁻¹ * (G * eps) ^ (1 - p) := by
  have hp0 : 0 < p := by linarith
  have h1p_ne : 1 - p ≠ 0 := by linarith
  have hR_le : R ≤ T - R := by linarith
  let h : ℝ → ℝ := fun y ↦ (R + y) ^ (-(1 + a)) * |F y| ^ p
  have hpow_cont : ContinuousOn (fun y ↦ (R + y) ^ (-(1 + a))) (Set.Icc R (T - R)) := by
    refine (continuousOn_const.add continuousOn_id).rpow_const fun y hy ↦ Or.inl ?_
    dsimp
    linarith [hy.1]
  have hh_cont : ContinuousOn h (Set.Icc R (T - R)) :=
    hpow_cont.mul (hF_cont.abs.rpow_const fun _ _ ↦ Or.inr hp0.le)
  have hh_nonneg : ∀ y ∈ Set.Icc R (T - R), 0 ≤ h y := fun y hy ↦
    mul_nonneg (Real.rpow_nonneg (by linarith [hy.1]) _)
      (Real.rpow_nonneg (abs_nonneg _) _)
  let W0 : ℝ → ℝ := fun x ↦ G * eps + C_star * ∫ y in R..x, h y
  have hW0_cont : ContinuousOn W0 (Set.Icc R (T - R)) := by
    have hF2 : ContinuousOn (Function.uncurry fun y (_ : ℝ) ↦ h y)
        (Set.Icc R (T - R) ×ˢ Set.Icc R (T - R)) :=
      hh_cont.comp continuousOn_fst fun _ hq ↦ hq.1
    have hint_c : ContinuousOn (fun x ↦ ∫ y in R..x, h y) (Set.Icc R (T - R)) :=
      intervalIntegral.continuousOn_integral_upper_of_continuousOn hF2 ⟨le_rfl, hR_le⟩
        continuousOn_id fun _ hx ↦ hx
    exact continuousOn_const.add (continuousOn_const.mul hint_c)
  have hW0_ge : ∀ x ∈ Set.Icc R (T - R), G * eps ≤ W0 x := by
    intro x hx
    have hint_nonneg : 0 ≤ ∫ y in R..x, h y :=
      intervalIntegral.integral_nonneg hx.1 fun y hy ↦ hh_nonneg y ⟨hy.1, hy.2.trans hx.2⟩
    dsimp only [W0]
    linarith [mul_nonneg hC.le hint_nonneg]
  have hW0_pos : ∀ x ∈ Set.Icc R (T - R), 0 < W0 x := fun x hx ↦
    lt_of_lt_of_le (mul_pos hG heps) (hW0_ge x hx)
  have hW0_deriv : ∀ x ∈ Set.Ioo R (T - R), HasDerivAt W0 (C_star * h x) x := by
    intro x hx
    set δ : ℝ := min (x - R) ((T - R) - x)
    have hδ : 0 < δ := lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)
    have hF_box : ContinuousOn (Function.uncurry fun y (_ : ℝ) ↦ h y)
        (Set.Icc R (T - R) ×ˢ Set.Icc (x - δ) (x + δ)) :=
      hh_cont.comp continuousOn_fst fun _ hq ↦ hq.1
    have hmem_nhds : ∀ᶠ z in 𝓝 x, z ∈ Set.Icc R (T - R) := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with z hz
      exact hz
    have hd_int := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
      (F := fun y (_ : ℝ) ↦ h y) (Ft := fun _ _ ↦ (0 : ℝ)) hδ hF_box continuousOn_const
      (fun y _ z _ ↦ hasDerivAt_const z (h y)) ⟨le_rfl, hR_le⟩ hmem_nhds (hasDerivAt_id x)
    have hd_clean : HasDerivAt (fun z ↦ ∫ y in R..z, h y) (h x) x := by
      refine hd_int.congr_deriv ?_
      simp
    simpa [W0] using (hd_clean.const_mul C_star).const_add (G * eps)
  have hode_deriv : ∀ x ∈ Set.Ioo R (T - R),
      HasDerivAt (fun z ↦ (W0 z) ^ (1 - p) / (1 - p))
        ((W0 x) ^ (-p) * (C_star * h x)) x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc R (T - R) := Set.Ioo_subset_Icc_self hx
    have hd1 := ((hW0_deriv x hx).rpow_const (p := 1 - p)
      (Or.inl (hW0_pos x hx_mem).ne')).div_const (1 - p)
    refine hd1.congr_deriv ?_
    have hexp : (1 - p) - 1 = -p := by ring
    rw [hexp]
    field_simp
  have hode_cont : ContinuousOn (fun z ↦ (W0 z) ^ (1 - p) / (1 - p)) (Set.Icc R (T - R)) :=
    (hW0_cont.rpow_const fun x hx ↦ Or.inl (hW0_pos x hx).ne').div_const _
  have hode_int : IntervalIntegrable (fun x ↦ (W0 x) ^ (-p) * (C_star * h x))
      volume R (T - R) :=
    ((hW0_cont.rpow_const fun x hx ↦ Or.inl (hW0_pos x hx).ne').mul
      (continuousOn_const.mul hh_cont)).intervalIntegrable_of_Icc hR_le
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hR_le hode_cont hode_deriv hode_int
  have hW0_R : W0 R = G * eps := by simp [W0]
  have hFTC_le : ∫ x in R..(T - R), (W0 x) ^ (-p) * (C_star * h x) ≤
      (p - 1)⁻¹ * (G * eps) ^ (1 - p) := by
    rw [hFTC, hW0_R]
    have hTR_nonneg : 0 ≤ (W0 (T - R)) ^ (1 - p) :=
      Real.rpow_nonneg (hW0_pos (T - R) ⟨hR_le, le_rfl⟩).le _
    have hp1_pos : 0 < p - 1 := by linarith
    have heq : (W0 (T - R)) ^ (1 - p) / (1 - p) - (G * eps) ^ (1 - p) / (1 - p) =
        (p - 1)⁻¹ * ((G * eps) ^ (1 - p) - (W0 (T - R)) ^ (1 - p)) := by
      field_simp
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hTR_nonneg) (inv_nonneg.mpr hp1_pos.le)
  have hlhs_int : IntervalIntegrable (fun x ↦ C_star * (R + x) ^ (-(1 + a))) volume R (T - R) :=
    (continuousOn_const.mul hpow_cont).intervalIntegrable_of_Icc hR_le
  have hpoint : ∀ x ∈ Set.Icc R (T - R),
      C_star * (R + x) ^ (-(1 + a)) ≤ (W0 x) ^ (-p) * (C_star * h x) := by
    intro x hx
    have hW_pos : 0 < W0 x := hW0_pos x hx
    have hWF : W0 x ≤ F x := hineq x hx
    have hF_abs : W0 x ≤ |F x| := hWF.trans (le_abs_self _)
    have hpow : (W0 x) ^ p ≤ |F x| ^ p := Real.rpow_le_rpow hW_pos.le hF_abs hp0.le
    have hinv_le : 1 ≤ (W0 x) ^ (-p) * |F x| ^ p := by
      calc
        (1 : ℝ) = (W0 x) ^ (0 : ℝ) := (Real.rpow_zero _).symm
        _ = (W0 x) ^ (-p + p) := by ring_nf
        _ = (W0 x) ^ (-p) * (W0 x) ^ p := Real.rpow_add hW_pos _ _
        _ ≤ (W0 x) ^ (-p) * |F x| ^ p :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hW_pos.le _)
    calc
      C_star * (R + x) ^ (-(1 + a))
        = (C_star * (R + x) ^ (-(1 + a))) * 1 := (mul_one _).symm
      _ ≤ (C_star * (R + x) ^ (-(1 + a))) * ((W0 x) ^ (-p) * |F x| ^ p) :=
          mul_le_mul_of_nonneg_left hinv_le
            (mul_nonneg hC.le (Real.rpow_nonneg (by linarith [hx.1]) _))
      _ = (W0 x) ^ (-p) * (C_star * h x) := by
          dsimp only [h]
          ring
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_mono_on hR_le hlhs_int hode_int hpoint).trans hFTC_le

private lemma integral_add_rpow_of_neg {a R T : ℝ}
    (ha : a < 0) (hR : 1 ≤ R) (hRT : 2 * R ≤ T) :
    ∫ x in R..(T - R), (R + x) ^ (-(1 + a)) = (-a)⁻¹ * (T ^ (-a) - (2 * R) ^ (-a)) := by
  have ha_ne : -a ≠ 0 := by linarith
  have hR_le : R ≤ T - R := by linarith
  have hderiv : ∀ x ∈ Set.Ioo R (T - R),
      HasDerivAt (fun z ↦ (R + z) ^ (-a) / (-a)) ((R + x) ^ (-(1 + a))) x := by
    intro x hx
    have hlin : HasDerivAt (fun z ↦ R + z) 1 x := by
      simpa using (hasDerivAt_id x).const_add R
    have hpow := (hlin.rpow_const (p := -a) (Or.inl (by linarith [hx.1]))).div_const (-a)
    refine hpow.congr_deriv ?_
    have hexp : -a - 1 = -(1 + a) := by ring
    rw [hexp]
    field_simp [ha.ne]
  have hbase_cont : ContinuousOn (fun z ↦ (R + z) ^ (-a)) (Set.Icc R (T - R)) := by
    refine (continuousOn_const.add continuousOn_id).rpow_const fun z hz ↦ Or.inl ?_
    dsimp
    linarith [hz.1]
  have hcont : ContinuousOn (fun z ↦ (R + z) ^ (-a) / (-a)) (Set.Icc R (T - R)) :=
    hbase_cont.div_const _
  have hint : IntervalIntegrable (fun x ↦ (R + x) ^ (-(1 + a))) volume R (T - R) := by
    have hc : ContinuousOn (fun x ↦ (R + x) ^ (-(1 + a))) (Set.Icc R (T - R)) := by
      refine (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦ Or.inl ?_
      dsimp
      linarith [hx.1]
    exact hc.intervalIntegrable_of_Icc hR_le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_le hcont hderiv hint,
    show R + (T - R) = T by ring, show R + R = 2 * R by ring]
  field_simp [ha.ne]
  ring

private lemma integral_add_rpow_of_zero {R T : ℝ} (hR : 1 ≤ R) (hRT : 2 * R ≤ T) :
    ∫ x in R..(T - R), (R + x) ^ (-(1 + (0 : ℝ))) = Real.log T - Real.log (2 * R) := by
  have hR_le : R ≤ T - R := by linarith
  have hderiv : ∀ x ∈ Set.Ioo R (T - R),
      HasDerivAt (fun z ↦ Real.log (R + z)) ((R + x) ^ (-(1 + (0 : ℝ)))) x := by
    intro x hx
    have hlin : HasDerivAt (fun z ↦ R + z) 1 x := by
      simpa using (hasDerivAt_id x).const_add R
    refine (hlin.log (by linarith [hx.1])).congr_deriv ?_
    rw [show -(1 + (0 : ℝ)) = -(1 : ℝ) by ring, Real.rpow_neg_one]
    ring
  have hcont : ContinuousOn (fun z ↦ Real.log (R + z)) (Set.Icc R (T - R)) := by
    refine (continuousOn_const.add continuousOn_id).log fun z hz ↦ ?_
    dsimp
    linarith [hz.1]
  have hint : IntervalIntegrable (fun x ↦ (R + x) ^ (-(1 + (0 : ℝ)))) volume R (T - R) := by
    have hc : ContinuousOn (fun x ↦ (R + x) ^ (-(1 + (0 : ℝ)))) (Set.Icc R (T - R)) := by
      refine (continuousOn_const.add continuousOn_id).rpow_const fun x hx ↦ Or.inl ?_
      dsimp
      linarith [hx.1]
    exact hc.intervalIntegrable_of_Icc hR_le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR_le hcont hderiv hint,
    show R + (T - R) = T by ring, show R + R = 2 * R by ring]

/-- **Upper bound on the lifespan (`Proposition 5.1`, `a ≤ 0`)**: for `1 < p`, `1 ≤ R`, `a ≤ 0`,
and continuous initial velocity `g` supported in `[-R, R]` with `0 < ∫ x in (-R)..R, g x`, there
exist positive constants `eps1` and `C` (independent of `f`, `eps`, and `T`) such that no
continuous, cone-supported solution `U` of the derivative integral equation exists on `ℝ × [0, T]`
for any `C¹` displacement `f` supported in `[-R, R]` whenever `0 < eps ≤ eps1` and
`T ≥ C * eps^{-(p-1)/(-a)}` (for `a < 0`) or `T ≥ exp(C * eps^{-(p-1)})` (for `a = 0`). -/
theorem blowup_of_a_le_zero {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (ha : a ≤ 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x in (-R)..R, g x) :
    ∃ eps1 C : ℝ, 0 < eps1 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps1 → 0 < T →
        (if a < 0 then C * eps ^ (-(p - 1) / (-a)) ≤ T
          else Real.exp (C * eps ^ (-(p - 1))) ≤ T) →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  let G : ℝ := 2⁻¹ * ∫ z in (-R)..R, g z
  let C_star : ℝ := blowupOdeConst p a b R
  have hG : 0 < G := mul_pos (by norm_num) hg_pos
  have hC_star : 0 < C_star := blowupOdeConst_pos p a b hR
  have hp1_pos : 0 < p - 1 := by linarith
  rcases lt_or_eq_of_le ha with ha_neg | rfl
  · have hna_pos : 0 < -a := neg_pos.mpr ha_neg
    let K1 : ℝ := ((-a) / (C_star * (p - 1))) * G ^ (1 - p)
    have hK1_pos : 0 < K1 := by
      dsimp only [K1]
      exact mul_pos (div_pos hna_pos (mul_pos hC_star hp1_pos)) (Real.rpow_pos_of_pos hG _)
    let C : ℝ := ((2 * R) ^ (-a) + K1) ^ ((-a)⁻¹) + 1
    have hC_pos : 0 < C := by
      dsimp only [C]
      positivity
    refine ⟨1, C, zero_lt_one, hC_pos, ?_⟩
    intro eps T heps heps1 hT hT_ge f hf hf_supp U hU
    rw [ite_eq_left ha_neg] at hT_ge
    have hexp_neg : -(p - 1) / (-a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hna_pos.le
    have heps_pow_ge1 : 1 ≤ eps ^ (-(p - 1) / (-a)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos heps heps1 hexp_neg
    have h2R_le_C : 2 * R ≤ C := by
      have h1 : 2 * R = ((2 * R) ^ (-a)) ^ ((-a)⁻¹) := by
        rw [← Real.rpow_mul (by linarith), mul_inv_cancel₀ hna_pos.ne', Real.rpow_one]
      have h2 : ((2 * R) ^ (-a)) ^ ((-a)⁻¹) ≤ ((2 * R) ^ (-a) + K1) ^ ((-a)⁻¹) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) (by linarith)
          (inv_nonneg.mpr hna_pos.le)
      dsimp only [C]
      linarith
    have hRT : 2 * R ≤ T := by
      calc
        2 * R ≤ C * 1 := by linarith
        _ ≤ C * eps ^ (-(p - 1) / (-a)) := mul_le_mul_of_nonneg_left heps_pow_ge1 hC_pos.le
        _ ≤ T := hT_ge
    obtain ⟨hU_cont, _, _⟩ := (isIntegralDerivSol_iff p a b eps R T f g U).mp hU
    let F : ℝ → ℝ := fun y ↦ (∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y
    have hF_cont : ContinuousOn F (Set.Icc R (T - R)) := by
      have hG_map : ContinuousOn (Function.uncurry fun s y ↦ U y s)
          (Set.Icc 0 T ×ˢ Set.Icc R (T - R)) :=
        hU_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
          fun _ hq ↦ ⟨Set.mem_univ _, hq.1⟩
      have hint_c : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..(y + R), U y s) (Set.Icc R (T - R)) :=
        intervalIntegral.continuousOn_integral_upper_of_continuousOn hG_map ⟨le_rfl, hT.le⟩
          (continuousOn_id.add continuousOn_const)
          fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact hint_c.add (continuousOn_const.mul hf.continuous.continuousOn)
    have hode := ode_comparison_integral_bound hp hR hRT hG heps hC_star hF_cont
      fun x hx ↦
        integratedSol_ray_integral_ineq hp hR hRT hf hg hf_supp hg_supp hU hx
    rw [integral_add_rpow_of_neg ha_neg hR hRT] at hode
    have h1p_eq : 1 - p = -(p - 1) := by ring
    have heps_pow1 : 1 ≤ eps ^ (-(p - 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos heps heps1 (by linarith)
    have hT_pow : T ^ (-a) ≤ ((2 * R) ^ (-a) + K1) * eps ^ (-(p - 1)) := by
      have hmul : T ^ (-a) - (2 * R) ^ (-a) ≤ K1 * eps ^ (-(p - 1)) := by
        have hstep := mul_le_mul_of_nonneg_left hode (div_nonneg hna_pos.le hC_star.le)
        have hleft : (-a) / C_star * (C_star * ((-a)⁻¹ * (T ^ (-a) - (2 * R) ^ (-a)))) =
            T ^ (-a) - (2 * R) ^ (-a) := by
          field_simp [hC_star.ne', ha_neg.ne]
        have hright : (-a) / C_star * ((p - 1)⁻¹ * (G * eps) ^ (1 - p)) =
            K1 * eps ^ (-(p - 1)) := by
          rw [h1p_eq, Real.mul_rpow hG.le heps.le]
          dsimp only [K1]
          rw [h1p_eq]
          field_simp [hC_star.ne', hp1_pos.ne']
        linarith
      have h2R_term : (2 * R) ^ (-a) ≤ (2 * R) ^ (-a) * eps ^ (-(p - 1)) := by
        calc
          (2 * R) ^ (-a) = (2 * R) ^ (-a) * 1 := (mul_one _).symm
          _ ≤ (2 * R) ^ (-a) * eps ^ (-(p - 1)) :=
              mul_le_mul_of_nonneg_left heps_pow1 (Real.rpow_nonneg (by linarith) _)
      linarith
    have hT_lt : T < C * eps ^ (-(p - 1) / (-a)) := by
      have hbase_pos : 0 < (2 * R) ^ (-a) + K1 := by positivity
      have hrpow_T : T ≤ ((2 * R) ^ (-a) + K1) ^ ((-a)⁻¹) * eps ^ (-(p - 1) / (-a)) := by
        calc
          T = (T ^ (-a)) ^ ((-a)⁻¹) := by
              rw [← Real.rpow_mul hT.le, mul_inv_cancel₀ hna_pos.ne', Real.rpow_one]
          _ ≤ (((2 * R) ^ (-a) + K1) * eps ^ (-(p - 1))) ^ ((-a)⁻¹) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hT.le _) hT_pow (inv_nonneg.mpr hna_pos.le)
          _ = ((2 * R) ^ (-a) + K1) ^ ((-a)⁻¹) * (eps ^ (-(p - 1))) ^ ((-a)⁻¹) :=
              Real.mul_rpow hbase_pos.le (Real.rpow_nonneg heps.le _)
          _ = ((2 * R) ^ (-a) + K1) ^ ((-a)⁻¹) * eps ^ (-(p - 1) / (-a)) := by
              rw [← Real.rpow_mul heps.le, div_eq_mul_inv]
      have heps_rpow_pos : 0 < eps ^ (-(p - 1) / (-a)) := Real.rpow_pos_of_pos heps _
      have hstrict : ((2 * R) ^ (-a) + K1) ^ ((-a)⁻¹) < C := by
        dsimp only [C]
        linarith
      exact hrpow_T.trans_lt (mul_lt_mul_of_pos_right hstrict heps_rpow_pos)
    linarith
  · let K0 : ℝ := (C_star * (p - 1))⁻¹ * G ^ (1 - p)
    have hK0_pos : 0 < K0 := by
      dsimp only [K0]
      exact mul_pos (inv_pos.mpr (mul_pos hC_star hp1_pos)) (Real.rpow_pos_of_pos hG _)
    let C : ℝ := Real.log (2 * R) + K0 + 1
    have hlog2R_pos : 0 < Real.log (2 * R) := Real.log_pos (by linarith)
    have hC_pos : 0 < C := by
      dsimp only [C]
      linarith
    refine ⟨1, C, zero_lt_one, hC_pos, ?_⟩
    intro eps T heps heps1 hT hT_ge f hf hf_supp U hU
    simp only [lt_irrefl, ↓reduceIte] at hT_ge
    have heps_pow1 : 1 ≤ eps ^ (-(p - 1)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos heps heps1 (by linarith)
    have hRT : 2 * R ≤ T := by
      have hlog_lt : Real.log (2 * R) < C * eps ^ (-(p - 1)) := by
        have h1 : Real.log (2 * R) < C * 1 := by
          dsimp only [C]
          linarith
        exact h1.trans_le (mul_le_mul_of_nonneg_left heps_pow1 hC_pos.le)
      calc
        2 * R = Real.exp (Real.log (2 * R)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (C * eps ^ (-(p - 1))) := Real.exp_le_exp.mpr hlog_lt.le
        _ ≤ T := hT_ge
    obtain ⟨hU_cont, _, _⟩ := (isIntegralDerivSol_iff p 0 b eps R T f g U).mp hU
    let F : ℝ → ℝ := fun y ↦ (∫ s in (0 : ℝ)..(y + R), U y s) + eps * f y
    have hF_cont : ContinuousOn F (Set.Icc R (T - R)) := by
      have hG_map : ContinuousOn (Function.uncurry fun s y ↦ U y s)
          (Set.Icc 0 T ×ˢ Set.Icc R (T - R)) :=
        hU_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
          fun _ hq ↦ ⟨Set.mem_univ _, hq.1⟩
      have hint_c : ContinuousOn (fun y ↦ ∫ s in (0 : ℝ)..(y + R), U y s) (Set.Icc R (T - R)) :=
        intervalIntegral.continuousOn_integral_upper_of_continuousOn hG_map ⟨le_rfl, hT.le⟩
          (continuousOn_id.add continuousOn_const)
          fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      exact hint_c.add (continuousOn_const.mul hf.continuous.continuousOn)
    have hode := ode_comparison_integral_bound hp hR hRT hG heps hC_star hF_cont
      fun x hx ↦
        integratedSol_ray_integral_ineq hp hR hRT hf hg hf_supp hg_supp hU hx
    rw [integral_add_rpow_of_zero hR hRT] at hode
    have h1p_eq : 1 - p = -(p - 1) := by ring
    have hlogT_le : Real.log T ≤ (Real.log (2 * R) + K0) * eps ^ (-(p - 1)) := by
      have hsub : Real.log T - Real.log (2 * R) ≤ K0 * eps ^ (-(p - 1)) := by
        have hstep := mul_le_mul_of_nonneg_left hode (inv_nonneg.mpr hC_star.le)
        have hleft : C_star⁻¹ * (C_star * (Real.log T - Real.log (2 * R))) =
            Real.log T - Real.log (2 * R) := by
          field_simp [hC_star.ne']
        have hright : C_star⁻¹ * ((p - 1)⁻¹ * (G * eps) ^ (1 - p)) = K0 * eps ^ (-(p - 1)) := by
          rw [h1p_eq, Real.mul_rpow hG.le heps.le]
          dsimp only [K0]
          rw [h1p_eq]
          field_simp [hC_star.ne', hp1_pos.ne']
        linarith
      have hlog2R_term : Real.log (2 * R) ≤ Real.log (2 * R) * eps ^ (-(p - 1)) := by
        calc
          Real.log (2 * R) = Real.log (2 * R) * 1 := (mul_one _).symm
          _ ≤ Real.log (2 * R) * eps ^ (-(p - 1)) :=
              mul_le_mul_of_nonneg_left heps_pow1 hlog2R_pos.le
      linarith
    have hlogT_lt : Real.log T < C * eps ^ (-(p - 1)) := by
      have heps_rpow_pos : 0 < eps ^ (-(p - 1)) := Real.rpow_pos_of_pos heps _
      have hstrict : Real.log (2 * R) + K0 < C := by
        dsimp only [C]
        linarith
      exact hlogT_le.trans_lt (mul_lt_mul_of_pos_right hstrict heps_rpow_pos)
    have hT_lt : T < Real.exp (C * eps ^ (-(p - 1))) := by
      calc
        T = Real.exp (Real.log T) := (Real.exp_log hT).symm
        _ < Real.exp (C * eps ^ (-(p - 1))) := Real.exp_lt_exp.mpr hlogT_lt
    linarith

/-- **Upper bound on the lifespan (`Proposition 5.1`, full-line integral hypothesis)**:
corollary of `blowup_of_a_le_zero` stated directly with `0 < ∫ x : ℝ, g x` for initial velocity
`g` supported in `[-R, R]`, with constants `eps1` and `C` independent of `f`, `eps`, and `T`. -/
theorem blowup_of_a_le_zero_integral_univ {p a b R : ℝ} (hp : 1 < p) (hR : 1 ≤ R) (ha : a ≤ 0)
    {g : ℝ → ℝ} (hg : Continuous g) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    (hg_pos : 0 < ∫ x : ℝ, g x) :
    ∃ eps1 C : ℝ, 0 < eps1 ∧ 0 < C ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps1 → 0 < T →
        (if a < 0 then C * eps ^ (-(p - 1) / (-a)) ≤ T
          else Real.exp (C * eps ^ (-(p - 1))) ≤ T) →
        ∀ {f : ℝ → ℝ}, ContDiff ℝ 1 f → tsupport f ⊆ Set.Icc (-R) R →
        ∀ {U : ℝ → ℝ → ℝ}, ¬ IsIntegralDerivSol p a b eps R T f g U := by
  have hg_int : ∫ x in (-R)..R, g x = ∫ x : ℝ, g x := by
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    have hnot : x ∉ tsupport g := fun hmem ↦ hx (hg_supp hmem)
    exact Function.notMem_support.mp fun hsupp ↦ hnot (subset_tsupport g hsupp)
  exact blowup_of_a_le_zero hp hR ha hg hg_supp (hg_int ▸ hg_pos)

end OdeComparison

end Papers.arxiv_2211_12295

end
