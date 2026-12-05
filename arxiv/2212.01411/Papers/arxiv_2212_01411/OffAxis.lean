module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Asher Roberts, "The Multivariate Rate of Convergence for Selberg's Central Limit Theorem",
arXiv:2212.01411 (Ann. Appl. Probab., 2024), https://arxiv.org/abs/2212.01411
(DOI: https://doi.org/10.1214/23-aap2042). Original paper copyright (c) 2024 Asher Roberts,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/


public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2212_01411.OffAxisPrep
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Off-Axis `L¹` Bound for `log |ζ(σ + it)|`

This module proves Lemma 1 of Roberts (`arXiv:2212.01411`, after
Radziwiłł–Soundararajan Proposition 1) in `L¹`, uniform-measure, and shifted-interval forms.

## Main declarations

- `RiemannZeta.exists_offAxis_log_norm_riemannZeta_l1_bound`:
  `(1 / T) * ∫_T^{2T} |log ‖ζ(1/2 + it)‖ - log ‖ζ(σ + it)‖| dt ≤ C * (σ - 1/2) * log T`.
- `RiemannZeta.exists_offAxis_log_norm_riemannZeta_uniform_bound`: uniform-measure form.
- `RiemannZeta.exists_offAxis_log_norm_riemannZeta_shift_bound`: shifted-interval form for
  `|h| ≤ T / 2`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Topology Set
open scoped Interval

namespace Papers.arxiv_2212_01411

namespace RiemannZeta

open _root_.RiemannZeta

/-! ### Section 5: Core off-axis bound on `[1/2, 2]` and full `σ > 1/2` -/

private lemma abs_log_norm_xi_sub_le {T σ t : ℝ} (hT : 10 ≤ T) (hσlo : (1 / 2 : ℝ) ≤ σ)
    (hσhi : σ ≤ 2) (htlo : T ≤ t) (hthi : t ≤ 2 * T)
    (havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t) :
    let F : Finset Complex.ZetaZeroIdx :=
      (Complex.finite_zetaZeroIdx_im_mem_Icc (-(3 * T)) (3 * T)).toFinset
    |Real.log ‖TauCeti.LFunctions.zetaEntireCompletion ((σ : ℂ) + (t : ℂ) * I)‖ -
     Real.log ‖TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + (t : ℂ) * I)‖| ≤
      (1 / 2 : ℝ) * ∑ i ∈ F,
        |Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) /
          (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
            (t - (Complex.zetaZeroVal i).im) ^ 2))| +
      27000 * (σ - 1 / 2) * Real.log T / T := by
  intro F
  have hξ_ne (u : ℝ) : TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I) ≠ 0 := by
    intro h0
    have hdiv := (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr h0
    let ρ : Complex.ZetaZeroSupport := ⟨(u : ℂ) + (t : ℂ) * I, hdiv⟩
    exact havoid ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩ (by rw [Complex.zetaZeroVal_def]; simp [ρ])
  have hcont : ContinuousOn (fun u : ℝ ↦
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I)).re)
      (Set.Icc (1 / 2 : ℝ) σ) := by
    refine Complex.continuous_re.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    have hξ_an : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ := fun z _ ↦
      TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
    intro u _
    have hc : ContinuousAt (logDeriv TauCeti.LFunctions.zetaEntireCompletion)
        ((u : ℂ) + (t : ℂ) * I) :=
      (hξ_an _ (mem_univ _)).deriv.continuousAt.div (hξ_an _ (mem_univ _)).continuousAt (hξ_ne u)
    have hline : ContinuousAt (fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) u :=
      (continuous_ofReal.add continuous_const).continuousAt
    exact ContinuousAt.continuousWithinAt
      (ContinuousAt.comp (g := logDeriv TauCeti.LFunctions.zetaEntireCompletion)
        (f := fun x : ℝ ↦ (x : ℂ) + (t : ℂ) * I) hc hline)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_log_norm_of_holo
      (TauCeti.LFunctions.differentiable_zetaEntireCompletion _) (hξ_ne u))
    (hcont.intervalIntegrable_of_Icc hσlo)
  rw [show (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) + (t : ℂ) * I by push_cast; rfl] at hftc
  rw [← hftc]
  have hfar_y (i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ) :
      |(Complex.zetaZeroVal i.1).im| / 3 ≤ |t - (Complex.zetaZeroVal i.1).im| ∧
      2 ≤ |t - (Complex.zetaZeroVal i.1).im| := by
    have hiF : ¬((Complex.zetaZeroVal i.1).im ∈ Set.Icc (-(3 * T)) (3 * T)) := by
      have hmem : i.1 ∉ F := i.2; simpa [F, Finite.mem_toFinset] using hmem
    have hγ_gt : 3 * T < |(Complex.zetaZeroVal i.1).im| := by
      rw [Set.mem_Icc] at hiF; by_contra hle; push Not at hle; exact hiF (abs_le.mp hle)
    have h1 : |(Complex.zetaZeroVal i.1).im| - |t| ≤ |t - (Complex.zetaZeroVal i.1).im| := by
      have := abs_sub_abs_le_abs_sub (Complex.zetaZeroVal i.1).im t; rwa [abs_sub_comm] at this
    rw [abs_of_pos (by linarith : 0 < t)] at h1; exact ⟨by linarith, by linarith⟩
  obtain ⟨hfar_summ, hfar_le⟩ := tsum_far_zeros_inv_im_sq_le hT
  have hpair_bd (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) σ)
      (i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ) :
      0 ≤ zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1 ∧
      zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1 ≤
        72 * (u - 1 / 2) * ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ := by
    have hy := hfar_y i
    obtain ⟨hnn, hle⟩ := zeroPairRe_nonneg_and_le hu.1 (hu.2.trans hσhi) i.1 hy.2
    refine ⟨hnn, hle.trans ?_⟩
    have hγ2_le : ((Complex.zetaZeroVal i.1).im / 3) ^ 2 ≤
        (t - (Complex.zetaZeroVal i.1).im) ^ 2 := by
      have h1 : |(Complex.zetaZeroVal i.1).im / 3| ≤ |t - (Complex.zetaZeroVal i.1).im| := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; exact hy.1
      rcases le_abs.mp h1 with h | h <;> nlinarith [abs_nonneg ((Complex.zetaZeroVal i.1).im / 3),
        abs_le.mp (le_refl |(Complex.zetaZeroVal i.1).im / 3|)]
    have hγ_pos : 0 < ((Complex.zetaZeroVal i.1).im / 3) ^ 2 := by
      have hne0 : (Complex.zetaZeroVal i.1).im ≠ 0 :=
        (Complex.zetaZeroVal_mem_criticalStrip i.1).2.2
      positivity
    calc 8 * (u - 1 / 2) / (t - (Complex.zetaZeroVal i.1).im) ^ 2
        ≤ 8 * (u - 1 / 2) / ((Complex.zetaZeroVal i.1).im / 3) ^ 2 :=
          div_le_div_of_nonneg_left (by linarith [hu.1]) hγ_pos hγ2_le
      _ = 72 * (u - 1 / 2) * ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ := by
          have hne0 : (Complex.zetaZeroVal i.1).im ≠ 0 :=
            (Complex.zetaZeroVal_mem_criticalStrip i.1).2.2
          field_simp [hne0]; ring
  have hsplit (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) σ) :
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I)).re =
        (1 / 2 : ℝ) * (∑ i ∈ F, zeroPairRe ((u : ℂ) + (t : ℂ) * I) i) +
        (1 / 2 : ℝ) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
          zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1 := by
    rw [re_logDeriv_zetaEntireCompletion_eq_half_tsum_zeroPairRe (hξ_ne u)]
    have hsumm_tail : Summable (fun i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ ↦
        zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1) :=
      (hfar_summ.mul_left (72 * (u - 1 / 2))).of_nonneg_of_le
        (fun i ↦ (hpair_bd u hu i).1) (fun i ↦ (hpair_bd u hu i).2)
    have hsumm_all : Summable (fun i : Complex.ZetaZeroIdx ↦
        zeroPairRe ((u : ℂ) + (t : ℂ) * I) i) := by rwa [← Finset.summable_compl_iff F]
    rw [← hsumm_all.sum_add_tsum_subtype_compl F]
    change (1 / 2 : ℝ) * ((∑ x ∈ F, zeroPairRe ((u : ℂ) + (t : ℂ) * I) x) +
        ∑' (x : ↑(F : Set Complex.ZetaZeroIdx)ᶜ), zeroPairRe ((u : ℂ) + (t : ℂ) * I) x.1) = _
    ring
  have hint_near : IntervalIntegrable
      (fun u : ℝ ↦ (1 / 2 : ℝ) * ∑ i ∈ F, zeroPairRe ((u : ℂ) + (t : ℂ) * I) i)
      volume (1 / 2 : ℝ) σ := by
    refine ContinuousOn.intervalIntegrable_of_Icc hσlo ?_
    refine continuousOn_const.mul (continuousOn_finsetSum F fun i _ ↦ ?_)
    rw [show (fun u : ℝ ↦ zeroPairRe ((u : ℂ) + (t : ℂ) * I) i) = fun u : ℝ ↦
        (u - (Complex.zetaZeroVal i).re) /
          ((u - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) +
        (u - (1 - (Complex.zetaZeroVal i).re)) /
          ((u - (1 - (Complex.zetaZeroVal i).re)) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) from
      funext fun u ↦ zeroPairRe_eq_formula u t i]
    have hypos : 0 < (t - (Complex.zetaZeroVal i).im) ^ 2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid i).symm)
    have hden1 : ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ,
        (u - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2 ≠ 0 :=
      fun u _ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
    have hden2 : ∀ u ∈ Set.Icc (1 / 2 : ℝ) σ,
        (u - (1 - (Complex.zetaZeroVal i).re)) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2 ≠ 0 :=
      fun u _ ↦ ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
    exact ((continuousOn_id.sub continuousOn_const).div
      (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const) hden1).add
      ((continuousOn_id.sub continuousOn_const).div
        (((continuousOn_id.sub continuousOn_const).pow 2).add continuousOn_const) hden2)
  have hint_far : IntervalIntegrable
      (fun u : ℝ ↦ (1 / 2 : ℝ) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
        zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1)
      volume (1 / 2 : ℝ) σ :=
    ((hcont.intervalIntegrable_of_Icc hσlo).sub hint_near).congr fun u hu ↦ by
      rw [uIoc_of_le hσlo] at hu; linarith [hsplit u (Set.Ioc_subset_Icc_self hu)]
  rw [show ∫ u in (1 / 2 : ℝ)..σ,
      (logDeriv TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I)).re =
      (∫ u in (1 / 2 : ℝ)..σ, (1 / 2 : ℝ) * ∑ i ∈ F, zeroPairRe ((u : ℂ) + (t : ℂ) * I) i) +
      (∫ u in (1 / 2 : ℝ)..σ, (1 / 2 : ℝ) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
        zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1) by
    rw [← intervalIntegral.integral_add hint_near hint_far]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hσlo] at hu; exact hsplit u hu]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · have hterm_int (i : Complex.ZetaZeroIdx) :
          ∫ u in (1 / 2 : ℝ)..σ, zeroPairRe ((u : ℂ) + (t : ℂ) * I) i =
            (1 / 2 : ℝ) * Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 +
                (t - (Complex.zetaZeroVal i).im) ^ 2) /
              (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
                (t - (Complex.zetaZeroVal i).im) ^ 2)) +
            (1 / 2 : ℝ) * Real.log (((σ - (1 - (Complex.zetaZeroVal i).re)) ^ 2 +
                (t - (Complex.zetaZeroVal i).im) ^ 2) /
              (((1 / 2 : ℝ) - (1 - (Complex.zetaZeroVal i).re)) ^ 2 +
                (t - (Complex.zetaZeroVal i).im) ^ 2)) := by
        set β := (Complex.zetaZeroVal i).re; set γ := (Complex.zetaZeroVal i).im
        have hypos : 0 < (t - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid i).symm)
        have h1 (r : ℝ) : ∫ u in (1 / 2 : ℝ)..σ, (u - r) / ((u - r) ^ 2 + (t - γ) ^ 2) =
            (1 / 2 : ℝ) * Real.log (((σ - r) ^ 2 + (t - γ) ^ 2) /
              (((1 / 2 : ℝ) - r) ^ 2 + (t - γ) ^ 2)) := by
          have hd (u : ℝ) (_ : u ∈ [[(1 / 2 : ℝ), σ]]) :
              HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - r) ^ 2 + (t - γ) ^ 2))
                ((u - r) / ((u - r) ^ 2 + (t - γ) ^ 2)) u := by
            have hsq : HasDerivAt (fun x : ℝ ↦ (x - r) ^ 2 + (t - γ) ^ 2) (2 * (u - r)) u := by
              simpa using (((hasDerivAt_id u).sub_const r).pow 2).add_const ((t - γ) ^ 2)
            refine ((hsq.log (by positivity)).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
          have hden : ∀ u : ℝ, (u - r) ^ 2 + (t - γ) ^ 2 ≠ 0 := fun u ↦
            ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
          have hc : Continuous (fun u : ℝ ↦ (u - r) / ((u - r) ^ 2 + (t - γ) ^ 2)) :=
            (continuous_id.sub continuous_const).div
              (((continuous_id.sub continuous_const).pow 2).add continuous_const) hden
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _),
            ← mul_sub, ← Real.log_div (by positivity) (by positivity)]
        have h_add : (fun u : ℝ ↦ zeroPairRe ((u : ℂ) + (t : ℂ) * I) i) = fun u : ℝ ↦
            (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2) +
            (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2) :=
          funext fun u ↦ zeroPairRe_eq_formula u t i
        have hden1 : ∀ u : ℝ, (u - β) ^ 2 + (t - γ) ^ 2 ≠ 0 := fun u ↦
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
        have hden2 : ∀ u : ℝ, (u - (1 - β)) ^ 2 + (t - γ) ^ 2 ≠ 0 := fun u ↦
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
        have hc1 : Continuous (fun u : ℝ ↦ (u - β) / ((u - β) ^ 2 + (t - γ) ^ 2)) :=
          (continuous_id.sub continuous_const).div
            (((continuous_id.sub continuous_const).pow 2).add continuous_const) hden1
        have hc2 : Continuous (fun u : ℝ ↦ (u - (1 - β)) / ((u - (1 - β)) ^ 2 + (t - γ) ^ 2)) :=
          (continuous_id.sub continuous_const).div
            (((continuous_id.sub continuous_const).pow 2).add continuous_const) hden2
        rw [h_add, intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
          (hc2.intervalIntegrable _ _), h1 β, h1 (1 - β)]
      simp_rw [hterm_int]
      have hF_inv : ∀ i : Complex.ZetaZeroIdx,
          Complex.zetaZeroOneSubConj i ∈ F ↔ i ∈ F := fun i ↦ by
        simp only [F, Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_Icc,
          Complex.zetaZeroVal_zetaZeroOneSubConj, sub_im, one_im, conj_im, zero_sub, neg_neg]
      have hsum_sym :
          (∑ i ∈ F, (1 / 2 : ℝ) * Real.log (((σ - (1 - (Complex.zetaZeroVal i).re)) ^ 2 +
              (t - (Complex.zetaZeroVal i).im) ^ 2) /
            (((1 / 2 : ℝ) - (1 - (Complex.zetaZeroVal i).re)) ^ 2 +
              (t - (Complex.zetaZeroVal i).im) ^ 2))) =
          ∑ i ∈ F, (1 / 2 : ℝ) * Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 +
              (t - (Complex.zetaZeroVal i).im) ^ 2) /
            (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
              (t - (Complex.zetaZeroVal i).im) ^ 2)) :=
        Finset.sum_bij (fun i _ ↦ Complex.zetaZeroOneSubConj i)
          (fun i hi ↦ (hF_inv i).mpr hi)
          (fun _ _ _ _ h ↦ Complex.zetaZeroOneSubConj.injective h)
          (fun j hj ↦ ⟨Complex.zetaZeroOneSubConj.symm j,
            (hF_inv _).mp (by simpa using hj), by simp⟩)
          (fun i _ ↦ by
            simp only [Complex.zetaZeroVal_zetaZeroOneSubConj, sub_re, one_re, conj_re, sub_im,
              one_im, conj_im, zero_sub, neg_neg])
      rw [Finset.sum_add_distrib, hsum_sym, ← two_mul, ← mul_assoc,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, ← Finset.mul_sum, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    · intro i _
      rw [show (fun u : ℝ ↦ zeroPairRe ((u : ℂ) + (t : ℂ) * I) i) = fun u : ℝ ↦
          (u - (Complex.zetaZeroVal i).re) /
            ((u - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) +
          (u - (1 - (Complex.zetaZeroVal i).re)) /
            ((u - (1 - (Complex.zetaZeroVal i).re)) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) from
        funext fun u ↦ zeroPairRe_eq_formula u t i]
      have hypos : 0 < (t - (Complex.zetaZeroVal i).im) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr (havoid i).symm)
      have hden1 : ∀ u : ℝ, (u - (Complex.zetaZeroVal i).re) ^ 2 +
          (t - (Complex.zetaZeroVal i).im) ^ 2 ≠ 0 := fun u ↦
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
      have hden2 : ∀ u : ℝ, (u - (1 - (Complex.zetaZeroVal i).re)) ^ 2 +
          (t - (Complex.zetaZeroVal i).im) ^ 2 ≠ 0 := fun u ↦
        ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) hypos)
      exact (Continuous.add
        ((continuous_id.sub continuous_const).div
          (((continuous_id.sub continuous_const).pow 2).add continuous_const) hden1)
        ((continuous_id.sub continuous_const).div
          (((continuous_id.sub continuous_const).pow 2).add continuous_const) hden2))
        |>.intervalIntegrable _ _
  · have hpt_far (u : ℝ) (hu : u ∈ Set.Icc (1 / 2 : ℝ) σ) :
        |(1 / 2 : ℝ) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
          zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1| ≤ 27000 * Real.log T / T := by
      have hnn : 0 ≤ ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
          zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1 :=
        tsum_nonneg fun i ↦ (hpair_bd u hu i).1
      rw [abs_of_nonneg (by positivity)]
      have hsumm_u : Summable (fun i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ ↦
          zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1) :=
        (hfar_summ.mul_left (72 * (u - 1 / 2))).of_nonneg_of_le
          (fun i ↦ (hpair_bd u hu i).1) (fun i ↦ (hpair_bd u hu i).2)
      have hle1 : ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
            zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1 ≤
          72 * (u - 1 / 2) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
            ((Complex.zetaZeroVal i.1).im ^ 2)⁻¹ := by
        rw [← tsum_mul_left]
        exact hsumm_u.tsum_le_tsum (fun i ↦ (hpair_bd u hu i).2)
          (hfar_summ.mul_left (72 * (u - 1 / 2)))
      have hu32 : u - 1 / 2 ≤ 3 / 2 := by linarith [hu.2]
      have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
      have hfar_nn : 0 ≤ 500 * Real.log T / T := by positivity
      calc (1 / 2 : ℝ) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
            zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1
          ≤ (1 / 2 : ℝ) * (72 * (u - 1 / 2) * (500 * Real.log T / T)) :=
            mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left hfar_le
              (by linarith [hu.1]))) (by norm_num)
        _ ≤ (1 / 2 : ℝ) * (72 * (3 / 2) * (500 * Real.log T / T)) := by gcongr
        _ = 27000 * Real.log T / T := by ring
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 27000 * Real.log T / T) (a := (1 / 2 : ℝ)) (b := σ)
      (f := fun u : ℝ ↦ (1 / 2 : ℝ) * ∑' i : ↑(F : Set Complex.ZetaZeroIdx)ᶜ,
        zeroPairRe ((u : ℂ) + (t : ℂ) * I) i.1)
      fun u hu ↦ by
        rw [uIoc_of_le hσlo] at hu
        simpa [Real.norm_eq_abs] using hpt_far u (Set.Ioc_subset_Icc_self hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hσlo)] at hint_le
    refine hint_le.trans (le_of_eq ?_); ring

private lemma offAxis_log_norm_riemannZeta_l1_le_two {T σ : ℝ} (hT : 10 ≤ T)
    (hσlo : (1 / 2 : ℝ) < σ) (hσhi : σ ≤ 2) :
    (1 / T) * ∫ t in T..(2 * T),
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
       Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖| ≤
      3000 * (σ - 1 / 2) * Real.log T := by
  let F : Finset Complex.ZetaZeroIdx :=
    (Complex.finite_zetaZeroIdx_im_mem_Icc (-(3 * T)) (3 * T)).toFinset
  let G : ℝ → ℝ := fun t ↦
    10 * (σ - 1 / 2) * Real.log T + 27000 * (σ - 1 / 2) * Real.log T / T +
      (1 / 2 : ℝ) * ∑ i ∈ F,
        |Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) /
          (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
            (t - (Complex.zetaZeroVal i).im) ^ 2))|
  have hlogT_ge1 : 1 ≤ Real.log T := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let B : Set ℝ := {t : ℝ | t ∈ Set.Icc T (2 * T) ∧
    ∃ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im = t}
  have hbad_fin : B.Finite := by
    refine ((Complex.finite_zetaZeroIdx_im_mem_Icc T (2 * T)).image
      (fun i : Complex.ZetaZeroIdx ↦ (Complex.zetaZeroVal i).im)).subset ?_
    rintro t ⟨ht, i, rfl⟩; exact ⟨i, ht, rfl⟩
  have hae_le : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc T (2 * T))),
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
       Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖| ≤ G t := by
    have hnull : ∀ᵐ t : ℝ ∂MeasureTheory.volume, t ∉ B := by
      rw [ae_iff]
      convert hbad_fin.measure_zero (MeasureTheory.volume : Measure ℝ) using 2
      ext x; simp only [Set.mem_ofPred_eq, not_not]
    have hmem : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc T (2 * T))),
        t ∈ Set.Icc T (2 * T) := ae_restrict_mem measurableSet_Icc
    have hnot : ∀ᵐ t : ℝ ∂(MeasureTheory.volume.restrict (Set.Icc T (2 * T))),
        t ∉ B := ae_restrict_of_ae hnull
    refine hmem.mp (hnot.mono fun t hnotbad ht ↦ ?_)
    have havoid : ∀ i : Complex.ZetaZeroIdx, (Complex.zetaZeroVal i).im ≠ t := fun i him ↦
      hnotbad ⟨ht, i, him⟩
    have ht2 : 2 ≤ t := by linarith [ht.1]
    set s₁ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I; set s₂ : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hnp1 : ∀ n : ℕ, s₁ ≠ -(2 * n) := fun n hn ↦ by
      have him := congrArg Complex.im hn; simp [s₁] at him; linarith
    have hnp2 : ∀ n : ℕ, s₂ ≠ -(2 * n) := fun n hn ↦ by
      have him := congrArg Complex.im hn; simp [s₂] at him; linarith
    have hs1_ne1 : s₁ ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp [s₁] at him; linarith
    have hs2_ne1 : s₂ ≠ 1 := fun h ↦ by
      have him := congrArg Complex.im h; simp [s₂] at him; linarith
    have hξ_ne (u : ℝ) : TauCeti.LFunctions.zetaEntireCompletion ((u : ℂ) + (t : ℂ) * I) ≠ 0 := by
      intro h0
      have hdiv := (Complex.divisor_zetaEntireCompletion_ne_zero_iff _).mpr h0
      let ρ : Complex.ZetaZeroSupport := ⟨(u : ℂ) + (t : ℂ) * I, hdiv⟩
      exact havoid ⟨ρ, ⟨0, Complex.zetaZeroMult_pos ρ⟩⟩ (by rw [Complex.zetaZeroVal_def]; simp [ρ])
    have hξ1_ne : TauCeti.LFunctions.zetaEntireCompletion s₁ ≠ 0 := by
      have := hξ_ne (1 / 2 : ℝ); push_cast at this; exact this
    have hξ2_ne : TauCeti.LFunctions.zetaEntireCompletion s₂ ≠ 0 := hξ_ne σ
    have hfac1 := Complex.zetaEntireCompletion_eq_mul_riemannZeta hnp1 hs1_ne1
    have hfac2 := Complex.zetaEntireCompletion_eq_mul_riemannZeta hnp2 hs2_ne1
    have hζ1_ne : riemannZeta s₁ ≠ 0 := fun h0 ↦ hξ1_ne (by rw [hfac1, h0, mul_zero])
    have hζ2_ne : riemannZeta s₂ ≠ 0 := fun h0 ↦ hξ2_ne (by rw [hfac2, h0, mul_zero])
    have hp1_ne : s₁ * (s₁ - 1) ≠ 0 := mul_ne_zero (fun h ↦ by
      have him := congrArg Complex.im h; simp [s₁] at him; linarith) (sub_ne_zero.mpr hs1_ne1)
    have hp2_ne : s₂ * (s₂ - 1) ≠ 0 := mul_ne_zero (fun h ↦ by
      have him := congrArg Complex.im h; simp [s₂] at him; linarith) (sub_ne_zero.mpr hs2_ne1)
    have hG1_ne : Gammaℝ s₁ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₁])
    have hG2_ne : Gammaℝ s₂ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₂]; linarith)
    have hlog1 : Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₁‖ =
        Real.log ‖s₁ * (s₁ - 1)‖ + Real.log ‖Gammaℝ s₁‖ + Real.log ‖riemannZeta s₁‖ := by
      rw [hfac1, norm_mul, norm_mul,
        Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hp1_ne) (norm_ne_zero_iff.mpr hG1_ne))
          (norm_ne_zero_iff.mpr hζ1_ne),
        Real.log_mul (norm_ne_zero_iff.mpr hp1_ne) (norm_ne_zero_iff.mpr hG1_ne)]
    have hlog2 : Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₂‖ =
        Real.log ‖s₂ * (s₂ - 1)‖ + Real.log ‖Gammaℝ s₂‖ + Real.log ‖riemannZeta s₂‖ := by
      rw [hfac2, norm_mul, norm_mul,
        Real.log_mul (mul_ne_zero (norm_ne_zero_iff.mpr hp2_ne) (norm_ne_zero_iff.mpr hG2_ne))
          (norm_ne_zero_iff.mpr hζ2_ne),
        Real.log_mul (norm_ne_zero_iff.mpr hp2_ne) (norm_ne_zero_iff.mpr hG2_ne)]
    have htri : |Real.log ‖riemannZeta s₁‖ - Real.log ‖riemannZeta s₂‖| ≤
        |Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₂‖ -
          Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₁‖| +
        |Real.log ‖s₂ * (s₂ - 1)‖ - Real.log ‖s₁ * (s₁ - 1)‖| +
        |Real.log ‖Gammaℝ s₂‖ - Real.log ‖Gammaℝ s₁‖| := by
      rw [show Real.log ‖riemannZeta s₁‖ - Real.log ‖riemannZeta s₂‖ =
          -(Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₂‖ -
            Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₁‖) +
          (Real.log ‖s₂ * (s₂ - 1)‖ - Real.log ‖s₁ * (s₁ - 1)‖) +
          (Real.log ‖Gammaℝ s₂‖ - Real.log ‖Gammaℝ s₁‖) by linarith]
      have ha1 := abs_add_le
        (-(Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₂‖ -
            Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₁‖) +
          (Real.log ‖s₂ * (s₂ - 1)‖ - Real.log ‖s₁ * (s₁ - 1)‖))
        (Real.log ‖Gammaℝ s₂‖ - Real.log ‖Gammaℝ s₁‖)
      have ha2 := abs_add_le
        (-(Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₂‖ -
            Real.log ‖TauCeti.LFunctions.zetaEntireCompletion s₁‖))
        (Real.log ‖s₂ * (s₂ - 1)‖ - Real.log ‖s₁ * (s₁ - 1)‖)
      rw [abs_neg] at ha2; linarith
    have hpoly := abs_log_norm_poly_sub_le hσlo.le ht2
    have hgam := abs_log_norm_Gammaℝ_sub_le (T := T) (by linarith) hσlo.le hσhi ht2 ht.2
    have hxi := abs_log_norm_xi_sub_le hT hσlo.le hσhi ht.1 ht.2 havoid
    dsimp only [G, s₁, s₂] at htri ⊢
    nlinarith [hlogT_ge1]
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦
      |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
       Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖|) MeasureTheory.volume T (2 * T) := by
    have h1 : IntervalIntegrable
        (fun t : ℝ ↦ Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖)
        MeasureTheory.volume T (2 * T) := by
      simpa using intervalIntegrable_log_norm_riemannZeta (a := T) (b := 2 * T) (σ := 1 / 2)
        (by linarith) (by linarith) le_rfl
    have h2 := intervalIntegrable_log_norm_riemannZeta (a := T) (b := 2 * T) (σ := σ)
      (by linarith) (by linarith) hσlo.le
    exact (h1.sub h2).abs
  have hint_term (i : Complex.ZetaZeroIdx) : IntervalIntegrable (fun t : ℝ ↦
      |Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) /
        (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
          (t - (Complex.zetaZeroVal i).im) ^ 2))|) MeasureTheory.volume T (2 * T) := by
    set γ := (Complex.zetaZeroVal i).im
    have h_int_sq (r : ℝ) : IntervalIntegrable
        (fun t : ℝ ↦ Real.log (r ^ 2 + (t - γ) ^ 2)) MeasureTheory.volume T (2 * T) := by
      by_cases hr : r = 0
      · subst hr
        have h := (intervalIntegral.intervalIntegrable_log' (a := T - γ) (b := 2 * T - γ))
          |>.comp_sub_right γ
        rw [sub_add_cancel, sub_add_cancel] at h
        refine (h.const_mul 2).congr_ae (ae_restrict_of_ae
          ((by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t _ ↦ ?_))
        dsimp only; rw [zero_pow two_ne_zero, zero_add, Real.log_pow]; norm_num
      · have hpos : ∀ t : ℝ, 0 < r ^ 2 + (t - γ) ^ 2 := fun t ↦ by positivity
        exact (Continuous.log (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
          fun t ↦ (hpos t).ne').intervalIntegrable T (2 * T)
    refine (((h_int_sq (σ - (Complex.zetaZeroVal i).re)).sub
      (h_int_sq ((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re))).congr_ae (ae_restrict_of_ae
      ((by rw [ae_iff]; simp : ∀ᵐ t ∂volume, t ≠ γ).mono fun t ht ↦ ?_))).abs
    dsimp only; have hy : 0 < (t - γ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht)
    rw [Real.log_div (by positivity) (by positivity)]
  have hint_sum : IntervalIntegrable (fun t : ℝ ↦ ∑ i ∈ F,
      |Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) /
        (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
          (t - (Complex.zetaZeroVal i).im) ^ 2))|) MeasureTheory.volume T (2 * T) := by
    have h := IntervalIntegrable.sum F fun i _ ↦ hint_term i
    exact h.congr (fun _ _ ↦ Finset.sum_apply _ _ _)
  have hint_mono := intervalIntegral.integral_mono_ae_restrict (by linarith) hint_lhs
    (intervalIntegrable_const.add (hint_sum.const_mul (1 / 2 : ℝ))) hae_le
  have hG_int : ∫ t in T..(2 * T), G t ≤ 3000 * (σ - 1 / 2) * T * Real.log T := by
    dsimp only [G]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hint_sum.const_mul (1 / 2 : ℝ)),
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun i _ ↦ hint_term i]
    have hterm_le (i : Complex.ZetaZeroIdx) :
        ∫ t in T..(2 * T),
          |Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) /
            (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
              (t - (Complex.zetaZeroVal i).im) ^ 2))| ≤
          2 * Real.pi * (σ - 1 / 2) := by
      have hsq1 : ((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 =
          |(1 / 2 : ℝ) - (Complex.zetaZeroVal i).re| ^ 2 := (sq_abs _).symm
      have hsq2 : (σ - (Complex.zetaZeroVal i).re) ^ 2 =
          |σ - (Complex.zetaZeroVal i).re| ^ 2 := (sq_abs _).symm
      simp_rw [hsq1, hsq2]
      refine (integral_abs_log_ratio_sq_le (by linarith) (abs_nonneg _) (abs_nonneg _)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc |(|σ - (Complex.zetaZeroVal i).re| - |(1 / 2 : ℝ) - (Complex.zetaZeroVal i).re|)|
          ≤ |(σ - (Complex.zetaZeroVal i).re) - ((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |σ - 1 / 2| := by ring_nf
        _ = σ - 1 / 2 := abs_of_pos (by linarith)
    have hsum_le : ∑ i ∈ F, ∫ t in T..(2 * T),
        |Real.log (((σ - (Complex.zetaZeroVal i).re) ^ 2 + (t - (Complex.zetaZeroVal i).im) ^ 2) /
          (((1 / 2 : ℝ) - (Complex.zetaZeroVal i).re) ^ 2 +
            (t - (Complex.zetaZeroVal i).im) ^ 2))| ≤
        (F.card : ℝ) * (2 * Real.pi * (σ - 1 / 2)) :=
      (Finset.sum_le_sum fun i _ ↦ hterm_le i).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    have hnear_le : (1 / 2 : ℝ) * ((F.card : ℝ) * (2 * Real.pi * (σ - 1 / 2))) ≤
        240 * (σ - 1 / 2) * T * Real.log T := by
      rw [show (1 / 2 : ℝ) * ((F.card : ℝ) * (2 * Real.pi * (σ - 1 / 2))) =
          Real.pi * (F.card : ℝ) * (σ - 1 / 2) by ring]
      have h2 := mul_le_mul Real.pi_lt_four.le (card_near_zeros_le hT) (Nat.cast_nonneg _)
        (by norm_num)
      nlinarith
    have hconst_le : (2 * T - T) *
        (10 * (σ - 1 / 2) * Real.log T + 27000 * (σ - 1 / 2) * Real.log T / T) ≤
        2710 * (σ - 1 / 2) * T * Real.log T := by
      have hT_ne : T ≠ 0 := by linarith
      rw [show (2 * T - T) *
          (10 * (σ - 1 / 2) * Real.log T + 27000 * (σ - 1 / 2) * Real.log T / T) =
          10 * (σ - 1 / 2) * T * Real.log T + 27000 * (σ - 1 / 2) * Real.log T by
        field_simp [hT_ne]; ring]
      have hpos : 0 ≤ (σ - 1 / 2) * Real.log T := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have hsum_half := (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans hnear_le
    have hnn : 0 ≤ (σ - 1 / 2) * T * Real.log T := by positivity
    linarith [hconst_le, hsum_half, hnn]
  have hT_pos : 0 < T := by linarith
  calc (1 / T) * ∫ t in T..(2 * T),
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖|
      ≤ (1 / T) * ∫ t in T..(2 * T), G t := mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ ≤ (1 / T) * (3000 * (σ - 1 / 2) * T * Real.log T) :=
        mul_le_mul_of_nonneg_left hG_int (by positivity)
    _ = 3000 * (σ - 1 / 2) * Real.log T := by field_simp [hT_pos.ne']

/-! ### Section 6: Public off-axis `L¹`, uniform-measure, and shifted-interval theorems -/

/-- **Radziwiłł–Soundararajan off-axis `L¹` bound:** there exist `C > 0` and `T₀ ≥ 2` such that
for all `T ≥ T₀` and every `σ > 1 / 2`,
`(1 / T) * ∫ t in T..(2 * T), |log ‖ζ(1/2 + it)‖ - log ‖ζ(σ + it)‖| ≤ C * (σ - 1/2) * log T`. -/
theorem exists_offAxis_log_norm_riemannZeta_l1_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) < σ →
        (1 / T) * ∫ t in T..(2 * T),
          |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
           Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖| ≤
          C * (σ - 1 / 2) * Real.log T := by
  refine ⟨3010, by norm_num, 10, by norm_num, fun T hT σ hσ ↦ ?_⟩
  by_cases hσ2 : σ ≤ 2
  · refine (offAxis_log_norm_riemannZeta_l1_le_two hT hσ hσ2).trans ?_
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith); nlinarith
  · push Not at hσ2
    have hlogT_ge1 : 1 ≤ Real.log T := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hbound_two := offAxis_log_norm_riemannZeta_l1_le_two hT (σ := 2) (by norm_num) le_rfl
    have hlog_ge2 (u : ℝ) (hu : 2 ≤ u) (t : ℝ) :
        |Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * Complex.I)‖| ≤ 2 := by
      have hre : 2 ≤ ((u : ℂ) + (t : ℂ) * Complex.I).re := by simp [hu]
      have hlo := one_fourth_le_norm_riemannZeta_of_two_le_re hre
      have hhi := norm_riemannZeta_le_one_add_inv
        (by linarith : 1 < ((u : ℂ) + (t : ℂ) * Complex.I).re)
      have hhi2 : ‖riemannZeta ((u : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 2 := by
        refine hhi.trans ?_
        have h1 : 1 / (((u : ℂ) + (t : ℂ) * Complex.I).re - 1) ≤ 1 := by
          rw [div_le_one (by linarith)]; linarith
        linarith
      have hlog4 : Real.log 4 ≤ 2 := by
        have h4 : (4 : ℝ) ≤ Real.exp 2 := by
          have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
          _ = 2 := Real.log_exp 2
      rw [abs_le]
      exact ⟨by calc (-2 : ℝ) ≤ -Real.log 4 := by linarith
          _ = Real.log (1 / 4 : ℝ) := by rw [one_div, Real.log_inv]
          _ ≤ Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * Complex.I)‖ :=
              Real.log_le_log (by norm_num) hlo,
        by calc Real.log ‖riemannZeta ((u : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ Real.log 2 := Real.log_le_log (by linarith) hhi2
          _ ≤ Real.log 4 := Real.log_le_log zero_lt_two (by norm_num)
          _ ≤ 2 := hlog4⟩
    have htri (t : ℝ) :
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖| ≤
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖| + 4 := by
      have h1 := abs_sub_le
        (Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖)
        (Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖)
        (Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖)
      have h2 : |Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ -
          Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖| ≤ 4 := by
        have h2a := hlog_ge2 2 le_rfl t
        exact (abs_sub _ _).trans (by linarith [hlog_ge2 σ hσ2.le t])
      linarith
    have hint1 : IntervalIntegrable (fun t : ℝ ↦
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖|) volume T (2 * T) := by
      have h1 : IntervalIntegrable
          (fun t : ℝ ↦ Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖)
          volume T (2 * T) := by
        simpa using intervalIntegrable_log_norm_riemannZeta (a := T) (b := 2 * T) (σ := 1 / 2)
          (by linarith) (by linarith) le_rfl
      have h2 := intervalIntegrable_log_norm_riemannZeta (a := T) (b := 2 * T) (σ := σ)
        (by linarith) (by linarith) hσ.le
      exact (h1.sub h2).abs
    have hint2 : IntervalIntegrable (fun t : ℝ ↦
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖|) volume T (2 * T) := by
      have h1 : IntervalIntegrable
          (fun t : ℝ ↦ Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖)
          volume T (2 * T) := by
        simpa using intervalIntegrable_log_norm_riemannZeta (a := T) (b := 2 * T) (σ := 1 / 2)
          (by linarith) (by linarith) le_rfl
      have h2 := intervalIntegrable_log_norm_riemannZeta (a := T) (b := 2 * T) (σ := (2 : ℝ))
        (by linarith) (by linarith) (by norm_num)
      exact (h1.sub h2).abs
    have hmono := intervalIntegral.integral_mono_on (by linarith) hint1
      (hint2.add intervalIntegrable_const) (fun t _ ↦ htri t)
    rw [intervalIntegral.integral_add hint2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hT_pos : 0 < T := by linarith
    have hstep : (1 / T) * ∫ t in T..(2 * T),
          |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
           Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖| ≤
        (1 / T) * (∫ t in T..(2 * T),
          |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
           Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖|) + 4 := by
      calc (1 / T) * ∫ t in T..(2 * T),
              |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
               Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖|
          ≤ (1 / T) * ((∫ t in T..(2 * T),
              |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
               Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖|) +
                (2 * T - T) * 4) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (1 / T) * (∫ t in T..(2 * T),
              |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
               Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖|) + 4 := by
            have hmul : (1 / T) * ((2 * T - T) * 4) = 4 := by field_simp [hT_pos.ne']; ring
            rw [mul_add, hmul]
    have hbound_two' : (1 / T) * ∫ t in T..(2 * T),
        |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
         Real.log ‖riemannZeta (((2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖| ≤
        3000 * (2 - 1 / 2) * Real.log T := hbound_two
    nlinarith [hbound_two', hlogT_ge1]

/-- **Uniform-measure form of the off-axis `L¹` bound:** for `τ` distributed according to
`TauCeti.Probability.uniformMeasure T (2 * T)`,
`∫ t, |log ‖ζ(1/2 + it)‖ - log ‖ζ(σ + it)‖| ∂(uniformMeasure T (2 * T)) ≤ C * (σ - 1/2) * log T`. -/
theorem exists_offAxis_log_norm_riemannZeta_uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) < σ →
        ∫ t, |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ -
              Real.log ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖|
          ∂(TauCeti.Probability.uniformMeasure T (2 * T)) ≤
          C * (σ - 1 / 2) * Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_offAxis_log_norm_riemannZeta_l1_bound
  refine ⟨C, hC, T₀, hT₀, fun T hT σ hσ ↦ ?_⟩
  rw [TauCeti.Probability.integral_uniformMeasure (by linarith : T ≤ 2 * T), smul_eq_mul,
    show (2 * T - T)⁻¹ = 1 / T by rw [one_div]; congr 1; ring]
  exact hbd T hT σ hσ

/-- **Shifted-interval off-axis `L¹` bound:** there exist `C > 0` and `T₀ ≥ 2` such that for all
`T ≥ T₀`, `σ > 1 / 2`, and real shifts `h` with `|h| ≤ T / 2`,
`(1 / T) * ∫ t in T..(2 * T), |log ‖ζ(1/2 + i(t + h))‖ - log ‖ζ(σ + i(t + h))‖| ≤
C * (σ - 1/2) * log T`. -/
theorem exists_offAxis_log_norm_riemannZeta_shift_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ T₀ : ℝ, 2 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T → ∀ σ : ℝ, (1 / 2 : ℝ) < σ → ∀ h : ℝ, |h| ≤ T / 2 →
        (1 / T) * ∫ t in T..(2 * T),
          |Real.log ‖riemannZeta ((1 / 2 : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖ -
           Real.log ‖riemannZeta ((σ : ℂ) + ((t + h : ℝ) : ℂ) * Complex.I)‖| ≤
          C * (σ - 1 / 2) * Real.log T := by
  obtain ⟨C, hC, T₀, hT₀, hbd⟩ := exists_offAxis_log_norm_riemannZeta_l1_bound
  refine ⟨10 * C, by positivity, max (2 * T₀) 4, by linarith [le_max_right (2 * T₀) 4],
    fun T hT σ hσ h hh ↦ ?_⟩
  have hT_half : T₀ ≤ T / 2 := by linarith [le_max_left (2 * T₀) 4]
  have hT_pos : 0 < T := by linarith [le_max_right (2 * T₀) 4]
  have hh_le := abs_le.mp hh
  let f : ℝ → ℝ := fun u ↦
    |Real.log ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖ -
     Real.log ‖riemannZeta ((σ : ℂ) + (u : ℂ) * Complex.I)‖|
  have hf_int {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) : IntervalIntegrable f volume a b := by
    have h1 : IntervalIntegrable
        (fun u : ℝ ↦ Real.log ‖riemannZeta ((1 / 2 : ℂ) + (u : ℂ) * Complex.I)‖) volume a b := by
      simpa using intervalIntegrable_log_norm_riemannZeta ha hab (σ := 1 / 2) le_rfl
    have h2 := intervalIntegrable_log_norm_riemannZeta ha hab hσ.le
    exact (h1.sub h2).abs
  have hchange : (∫ t in T..(2 * T), f (t + h)) = ∫ u in (T + h)..(2 * T + h), f u :=
    intervalIntegral.integral_comp_add_right f h
  have hcover : ∫ u in (T + h)..(2 * T + h), f u ≤ ∫ u in (T / 2)..(4 * T), f u :=
    intervalIntegral.integral_mono_interval (by linarith [hh_le.1]) (by linarith)
      (by linarith [hh_le.2]) (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (hf_int (by linarith) (by linarith))
  have hsplit : ∫ u in (T / 2)..(4 * T), f u =
      (∫ u in (T / 2)..T, f u) + (∫ u in T..(2 * T), f u) + (∫ u in (2 * T)..(4 * T), f u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int (a := T / 2) (b := T) (by linarith) (by linarith))
      (hf_int (a := T) (b := 2 * T) (by linarith) (by linarith))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_int (a := T / 2) (b := 2 * T) (by linarith) (by linarith))
      (hf_int (a := 2 * T) (b := 4 * T) (by linarith) (by linarith))
    linarith
  have hb1 : ∫ u in (T / 2)..T, f u ≤ (T / 2) * (C * (σ - 1 / 2) * Real.log (T / 2)) := by
    have h := hbd (T / 2) hT_half σ hσ; rw [show 2 * (T / 2) = T by ring] at h
    have hpos : 0 < T / 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul
  have hb2 : ∫ u in T..(2 * T), f u ≤ T * (C * (σ - 1 / 2) * Real.log T) := by
    have hmul := mul_le_mul_of_nonneg_left (hbd T (by linarith) σ hσ) hT_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hT_pos.ne', one_mul] at hmul
  have hb3 : ∫ u in (2 * T)..(4 * T), f u ≤ (2 * T) * (C * (σ - 1 / 2) * Real.log (2 * T)) := by
    have h := hbd (2 * T) (by linarith) σ hσ; rw [show 2 * (2 * T) = 4 * T by ring] at h
    have hpos : 0 < 2 * T := by linarith
    have hmul := mul_le_mul_of_nonneg_left h hpos.le
    rwa [← mul_assoc, mul_one_div_cancel hpos.ne', one_mul] at hmul
  have hlog_half : Real.log (T / 2) ≤ Real.log T := Real.log_le_log (by linarith) (by linarith)
  have hlog_2T : Real.log (2 * T) ≤ 2 * Real.log T := by
    rw [Real.log_mul two_ne_zero hT_pos.ne']
    linarith [Real.log_le_log zero_lt_two (by linarith : (2 : ℝ) ≤ T)]
  have htot : ∫ u in (T / 2)..(4 * T), f u ≤ 10 * C * (σ - 1 / 2) * T * Real.log T := by
    rw [hsplit]
    have h1 : (T / 2) * (C * (σ - 1 / 2) * Real.log (T / 2)) ≤
        (T / 2) * (C * (σ - 1 / 2) * Real.log T) := by gcongr
    have h3 : (2 * T) * (C * (σ - 1 / 2) * Real.log (2 * T)) ≤
        (2 * T) * (C * (σ - 1 / 2) * (2 * Real.log T)) := by gcongr
    have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have hpos_rhs : 0 ≤ C * (σ - 1 / 2) * T * Real.log T := by positivity
    nlinarith
  change (1 / T) * ∫ t in T..(2 * T), f (t + h) ≤ 10 * C * (σ - 1 / 2) * Real.log T
  rw [hchange]
  calc (1 / T) * ∫ u in (T + h)..(2 * T + h), f u
      ≤ (1 / T) * (10 * C * (σ - 1 / 2) * T * Real.log T) :=
        mul_le_mul_of_nonneg_left (hcover.trans htot) (by positivity)
    _ = 10 * C * (σ - 1 / 2) * Real.log T := by field_simp [hT_pos.ne']

end RiemannZeta

end Papers.arxiv_2212_01411
