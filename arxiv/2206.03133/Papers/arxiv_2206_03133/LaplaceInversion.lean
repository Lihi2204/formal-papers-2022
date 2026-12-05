module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niko Sauer, "Epidemics: towards
   understanding undulation and decay", arXiv:2206.03133 (v1), https://arxiv.org/abs/2206.03133.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.CharacteristicRoots
public import Papers.arxiv_2206_03133.ContourInversion
public import Papers.arxiv_2206_03133.KernelConvolution
public import Papers.arxiv_2206_03133.LaplaceTransform
public import Papers.arxiv_2206_03133.Linearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# Mellin Inversion, Conjugate Modal Series, and Principal Undulation Period

Formalization of Section 7 (`\label{Inversion}`, modal terms `\eqref{term}` and undulation period
`\eqref{period}`) and the modal series expansion of the fundamental delay kernel `\mathfrak{K}`
from Section 9 of Niko Sauer, *"Epidemics: towards understanding undulation
and decay"*, `arXiv:2206.03133v1`, under standard Lean axioms.

## Main declarations

* Modal coefficients, amplitudes, phases, terms (`\eqref{term}`), and period (`\eqref{period}`):
  `charModeCoeff` (`_def`, `_apply`), `charModeAmp` (`_def`, `_apply`, `_nonneg`),
  `charModePhase` (`_def`, `_apply`), `charModeTerm` (`_def`, `_apply`, `_eq_polar`),
  `scaledUndulationPeriod` (`_def`, `_apply`, `_pos`),
  `undulationPeriod` (`_def`, `_apply`, `_pos`),
  `delayKernelModeCoeff` (`_def`, `_apply`), `delayKernelModeTerm` (`_def`, `_apply`, `_eq_polar`).
* Mellin-Bromwich-Residue series convergence: `hasSum_charModeTerm_linearDelaySol`,
  `summable_charModeTerm`, `tsum_charModeTerm_linearDelaySol` (for `t > 1`), and
  `hasSum_delayKernelModeTerm`, `summable_delayKernelModeTerm`, `tsum_delayKernelModeTerm`
  (for `t > 0`).

## Source correspondence

* Section 7 (`\label{Inversion}`, `\eqref{term}`, `\eqref{period}`): `charModeCoeff`,
  `charModeAmp`, `charModePhase`, `charModeTerm`, `charModeTerm_eq_polar`,
  `scaledUndulationPeriod`, `undulationPeriod`, `hasSum_charModeTerm_linearDelaySol`,
  `tsum_charModeTerm_linearDelaySol`.
* Section 9 (`\mathfrak{K}` residue series): `delayKernelModeCoeff`, `delayKernelModeTerm`,
  `delayKernelModeTerm_eq_polar`, `hasSum_delayKernelModeTerm`, `tsum_delayKernelModeTerm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Term-by-Term Differentiation of Residue Primitive Series -/

private lemma linearDelayInitNorm_nonneg {b c : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ} :
    0 ≤ linearDelayInitNorm b c φ := by
  rw [linearDelayInitNorm_def]
  have hint : 0 ≤ ∫ s in (-1 : ℝ)..0, Real.exp (b * s) * |φ s| :=
    intervalIntegral.integral_nonneg (by norm_num) fun s _ ↦
      mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  positivity

private lemma integrableOn_cexp_neg_mul_real_bound {g : ℝ → ℝ} {σ₀ C : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (_hC : 0 ≤ C)
    (hg_bd : ∀ t ≥ 0, |g t| ≤ C * Real.exp (σ₀ * t)) {s : ℝ} (hs : σ₀ < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * g t) (Ioi 0) := by
  have hα : 0 < s - σ₀ := sub_pos.mpr hs
  have hexp_int : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(s - σ₀) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-s * t) * g t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hg_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine hexp_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * t) * |g t|
      ≤ Real.exp (-s * t) * (C * Real.exp (σ₀ * t)) :=
        mul_le_mul_of_nonneg_left (hg_bd t ht0) (Real.exp_pos _).le
    _ = C * Real.exp (-(s - σ₀) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma tendsto_exp_neg_mul_real_bound {g : ℝ → ℝ} {σ₀ C : ℝ}
    (_hC : 0 ≤ C) (hg_bd : ∀ t ≥ 0, |g t| ≤ C * Real.exp (σ₀ * t)) {s : ℝ} (hs : σ₀ < s) :
    Tendsto (fun T : ℝ ↦ Real.exp (-s * T) * g T) atTop (𝓝 0) := by
  have hα : 0 < s - σ₀ := sub_pos.mpr hs
  have hexp0 : Tendsto (fun T : ℝ ↦ C * Real.exp (-(s - σ₀) * T)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))).const_mul C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-s * T) * |g T|
      ≤ Real.exp (-s * T) * (C * Real.exp (σ₀ * T)) :=
        mul_le_mul_of_nonneg_left (hg_bd T hT) (Real.exp_pos _).le
    _ = C * Real.exp (-(s - σ₀) * T) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

private lemma hasSum_of_primitive_entire {b c α : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hα : 0 ≤ α)
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    (hH_conj : ∀ s : ℂ, H (starRingEnd ℂ s) = starRingEnd ℂ (H s))
    {C_R : ℝ} (hC_R : 0 ≤ C_R) (hH_right : ∀ s : ℂ, 0 ≤ s.re → ‖H s‖ ≤ C_R)
    {C_L : ℝ} (hC_L : 0 ≤ C_L)
    (hH_left : ∀ s : ℂ, s.re ≤ 0 → ‖H s‖ ≤ C_L * Real.exp (-α * s.re))
    {f F : ℝ → ℝ} (hf_cont : ContinuousOn f (Ici 0))
    (hF_eq : ∀ t ≥ 0, F t = ∫ u in (0 : ℝ)..t, f u)
    {σ_F C_F : ℝ} (hC_F : 0 ≤ C_F) (hF_bd : ∀ t ≥ 0, |F t| ≤ C_F * Real.exp (σ_F * t))
    (hF_lap : ∀ s : ℝ, max (max (maxAbscissa b c) σ_F) 0 < s →
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * F t) =
        (H (s : ℂ) / ((s : ℂ) * charQuasiPoly b c (s : ℂ))).re)
    {t : ℝ} (ht : α < t) :
    HasSum
      (fun k : ℕ ↦
        2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
          (1 + (b : ℂ) + charRoot b c k)).re)
      (f t) := by
  have hF_cont : ContinuousOn F (Ici 0) := by
    have hprim : ContinuousOn (fun x : ℝ ↦ ∫ u in (0 : ℝ)..x, f u) (Ici 0) := by
      intro x hx
      have hx0 : (0 : ℝ) ≤ x := hx
      have hint : IntegrableOn f (uIcc 0 (x + 1)) volume := by
        rw [uIcc_of_le (by linarith)]
        exact (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc
      have hc1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
      rw [uIcc_of_le (by linarith)] at hc1
      have hmem : Ici 0 ∩ Iio (x + 1) ∈ 𝓝[Ici 0] x :=
        inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one x))
      exact (hc1 x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem fun _ hz ↦ ⟨hz.1, hz.2.le⟩)
    exact hprim.congr fun x hx ↦ hF_eq x hx
  set a := (α + t) / 2
  set B := t + 1
  have ha_gt : α < a := by dsimp only [a]; linarith
  have hat : a < t := by dsimp only [a]; linarith
  have htB : t < B := by dsimp only [B]; linarith
  have ha_pos : 0 < a := lt_of_le_of_lt hα ha_gt
  have hB_pos : 0 < B := lt_trans ha_pos (lt_trans hat htB)
  set y₀ := (t + B) / 2
  have hy₀_mem : y₀ ∈ Ioo a B := ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
  have hy₀_gt : α < y₀ := lt_trans ha_gt hy₀_mem.1
  have hsum_y₀ := hasSum_primitive_of_entire_numerator hb hc hB hα hH_diff hH_conj
    hC_R hH_right hC_L hH_left hF_cont hC_F hF_bd hF_lap hy₀_gt
  let g : ℕ → ℝ → ℝ := fun k z ↦
    2 * (Complex.exp (charRoot b c k * (z : ℂ)) * H (charRoot b c k) /
      (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re
  let g' : ℕ → ℝ → ℝ := fun k z ↦
    2 * (Complex.exp (charRoot b c k * (z : ℂ)) * H (charRoot b c k) /
      (1 + (b : ℂ) + charRoot b c k)).re
  have hg_deriv : ∀ k z, z ∈ Ioo a B → HasDerivAt (g k) (g' k z) z := by
    intro k z _
    set sk := charRoot b c k
    set wk := H sk / (1 + (b : ℂ) + sk)
    have hsk_im : 0 < sk.im := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [charRoot_im]; nlinarith [(charRootIm_mem_Ioo hb hc hB k).1, Real.pi_pos]
    have hsk_ne : sk ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hsk_im; exact lt_irrefl 0 hsk_im
    have hlin : HasDerivAt (fun x : ℝ ↦ sk * (x : ℂ)) (sk * 1) z :=
      (Complex.ofRealCLM.hasDerivAt).const_mul sk
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (sk * (x : ℂ)) * (wk / sk))
        ((Complex.exp (sk * (z : ℂ)) * (sk * 1)) * (wk / sk)) z :=
      (hlin.cexp).mul_const (wk / sk)
    have hre : HasDerivAt
        (fun x : ℝ ↦ 2 * (Complex.exp (sk * (x : ℂ)) * (wk / sk)).re)
        (2 * ((Complex.exp (sk * (z : ℂ)) * (sk * 1)) * (wk / sk)).re) z :=
      HasDerivAt.const_mul 2 (Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hexp)
    refine (HasDerivAt.congr_of_eventuallyEq hre (Eventually.of_forall fun x ↦ ?_)).congr_deriv ?_
    · dsimp only [g, wk]
      congr 2
      have hsk_c : charRoot b c k = sk := rfl
      rw [hsk_c]
      field_simp [hsk_ne]
    · dsimp only [g', wk]
      congr 2
      have hsk_c : charRoot b c k = sk := rfl
      rw [hsk_c]
      field_simp [hsk_ne]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atBot.mp (tendsto_charRootRe_atBot hb hc hB) 0)
  set M_idx := max N₀ 1
  set xMax := max (maxAbscissa b c) 0
  have hx_le_max : ∀ k : ℕ, charRootRe b c k ≤ xMax := fun k ↦
    (charRootRe_lt_maxAbscissa hb hc hB k).le.trans (le_max_left _ _)
  have hdenom_pos : ∀ k : ℕ, 0 < ‖1 + (b : ℂ) + charRoot b c k‖ := by
    intro k
    have hsk_zero := charRoot_eq_zero hb hc hB k
    have hne : 1 + (b : ℂ) + charRoot b c k ≠ 0 := by
      rw [← deriv_charQuasiPoly_eq_of_eq_zero hsk_zero]
      exact charQuasiPoly_simple_roots hB hsk_zero
    exact norm_pos_iff.mpr hne
  set M₀ : ℝ := ∑ j ∈ Finset.range M_idx,
    (2 * Real.exp (xMax * B) * ‖H (charRoot b c j)‖) / ‖1 + (b : ℂ) + charRoot b c j‖
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ by
    have := hdenom_pos j; positivity
  set p := a - α + 1
  have hp_gt : 1 < p := by dsimp only [p]; linarith
  set C₁ := (2 * C_L * (c / (2 * Real.pi)) ^ (a - α)) / (2 * Real.pi)
  have hC₁_nn : 0 ≤ C₁ := by positivity
  let u : ℕ → ℝ := fun k ↦ if k < M_idx then M₀ else C₁ * (1 / (k : ℝ) ^ p)
  have hu_sum : Summable u := by
    have hp_sum : Summable (fun k : ℕ ↦ C₁ * (1 / (k : ℝ) ^ p)) :=
      (Real.summable_one_div_nat_rpow.mpr hp_gt).mul_left C₁
    rw [← summable_nat_add_iff M_idx] at hp_sum ⊢
    refine hp_sum.congr fun k ↦ ?_
    have hlt : ¬ (k + M_idx < M_idx) := by omega
    simp [u, hlt]
  have hg'_bd : ∀ k z, z ∈ Ioo a B → ‖g' k z‖ ≤ u k := by
    intro k z hz
    rw [Real.norm_eq_abs]
    have hexp_norm : ‖Complex.exp (charRoot b c k * (z : ℂ))‖ =
        Real.exp (charRootRe b c k * z) := by
      rw [Complex.norm_exp]; simp
    have hg'_le_norm : |g' k z| ≤
        2 * (Real.exp (charRootRe b c k * z) * ‖H (charRoot b c k)‖ /
          ‖1 + (b : ℂ) + charRoot b c k‖) := by
      dsimp only [g']
      rw [abs_mul, abs_of_pos zero_lt_two]
      have hre := Complex.abs_re_le_norm
        (Complex.exp (charRoot b c k * (z : ℂ)) * H (charRoot b c k) /
          (1 + (b : ℂ) + charRoot b c k))
      rw [norm_div, norm_mul, hexp_norm] at hre
      gcongr
    by_cases hk : k < M_idx
    · simp only [u, hk, ↓reduceIte]
      have hexp_z : Real.exp (charRootRe b c k * z) ≤ Real.exp (xMax * B) := by
        refine Real.exp_le_exp.mpr ?_
        have hxMax_nn : 0 ≤ xMax := le_max_right _ _
        have hz_pos : 0 < z := lt_trans ha_pos hz.1
        nlinarith [hx_le_max k, hz.2]
      have hterm :
          2 * (Real.exp (charRootRe b c k * z) * ‖H (charRoot b c k)‖ /
            ‖1 + (b : ℂ) + charRoot b c k‖) ≤
          (2 * Real.exp (xMax * B) * ‖H (charRoot b c k)‖) / ‖1 + (b : ℂ) + charRoot b c k‖ := by
        have hd := hdenom_pos k
        rw [mul_div_assoc', mul_assoc 2]
        gcongr
      have hsingle :
          (2 * Real.exp (xMax * B) * ‖H (charRoot b c k)‖) / ‖1 + (b : ℂ) + charRoot b c k‖ ≤ M₀ :=
        Finset.single_le_sum (f := fun j ↦
            (2 * Real.exp (xMax * B) * ‖H (charRoot b c j)‖) / ‖1 + (b : ℂ) + charRoot b c j‖)
          (fun j _ ↦ by have := hdenom_pos j; positivity)
          (Finset.mem_range.mpr hk)
      exact hg'_le_norm.trans (hterm.trans hsingle)
    · simp only [u, hk, ↓reduceIte]
      have hk_ge_N₀ : N₀ ≤ k := le_trans (le_max_left N₀ 1) (not_lt.mp hk)
      have hk_ge_1 : 1 ≤ k := le_trans (le_max_right N₀ 1) (not_lt.mp hk)
      have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge_1
      have hxk_nonpos : charRootRe b c k ≤ 0 := hN₀ k hk_ge_N₀
      have hHL := hH_left (charRoot b c k) (by simpa using hxk_nonpos)
      rw [charRoot_re] at hHL
      have hy_mem := charRootIm_mem_Ioo hb hc hB k
      have hy_pos : 0 < charRootIm b c k := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [hy_mem.1, Real.pi_pos]
      have hsin_pos : 0 < Real.sin (charRootIm b c k) := by
        have hshift : charRootIm b c k - 2 * (k : ℝ) * Real.pi ∈ Ioo 0 Real.pi :=
          ⟨by linarith [hy_mem.1], by linarith [hy_mem.2]⟩
        have hsin_eq : Real.sin (charRootIm b c k) =
            Real.sin (charRootIm b c k - 2 * (k : ℝ) * Real.pi) := by
          conv_lhs => rw [show charRootIm b c k =
            (charRootIm b c k - 2 * (k : ℝ) * Real.pi) + k * (2 * Real.pi) by ring]
          exact Real.sin_add_nat_mul_two_pi _ k
        rw [hsin_eq]
        exact Real.sin_pos_of_pos_of_lt_pi hshift.1 hshift.2
      have hexp_xk_le : Real.exp (charRootRe b c k) ≤ c / (2 * (k : ℝ) * Real.pi) := by
        rw [charRootRe_apply, Real.exp_log (by positivity)]
        have hsin1 : Real.sin (charRootIm b c k) ≤ 1 := Real.sin_le_one _
        have hy_gt := hy_mem.1
        calc c * Real.sin (charRootIm b c k) / charRootIm b c k
            ≤ c * 1 / (2 * (k : ℝ) * Real.pi) := by gcongr
          _ = c / (2 * (k : ℝ) * Real.pi) := by ring
      have hexp_pow :
          Real.exp (charRootRe b c k * z) * Real.exp (-α * charRootRe b c k) ≤
            (c / (2 * Real.pi)) ^ (a - α) * (1 / (k : ℝ) ^ (a - α)) := by
        have hza : (z - α) * charRootRe b c k ≤ (a - α) * charRootRe b c k := by
          have : a ≤ z := hz.1.le
          nlinarith [hxk_nonpos]
        have hrhs_eq : (c / (2 * (k : ℝ) * Real.pi)) ^ (a - α) =
            (c / (2 * Real.pi)) ^ (a - α) * (1 / (k : ℝ) ^ (a - α)) := by
          rw [show c / (2 * (k : ℝ) * Real.pi) = (c / (2 * Real.pi)) * (1 / (k : ℝ)) by ring,
            Real.mul_rpow (by positivity) (by positivity), one_div,
            Real.inv_rpow hk_pos_r.le, one_div]
        calc Real.exp (charRootRe b c k * z) * Real.exp (-α * charRootRe b c k)
            = Real.exp ((z - α) * charRootRe b c k) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ Real.exp ((a - α) * charRootRe b c k) := Real.exp_le_exp.mpr hza
          _ = (Real.exp (charRootRe b c k)) ^ (a - α) := by
              rw [mul_comm (a - α), Real.exp_mul]
          _ ≤ (c / (2 * (k : ℝ) * Real.pi)) ^ (a - α) :=
              Real.rpow_le_rpow (Real.exp_pos _).le hexp_xk_le (by linarith)
          _ = (c / (2 * Real.pi)) ^ (a - α) * (1 / (k : ℝ) ^ (a - α)) := hrhs_eq
      have hdenom_k : 2 * (k : ℝ) * Real.pi ≤ ‖1 + (b : ℂ) + charRoot b c k‖ := by
        have him : |(1 + (b : ℂ) + charRoot b c k).im| = charRootIm b c k := by
          simp [abs_of_pos hy_pos]
        exact hy_mem.1.le.trans (him ▸ Complex.abs_im_le_norm _)
      have hk_rpow : (1 / (k : ℝ) ^ (a - α)) / (k : ℝ) = 1 / (k : ℝ) ^ p := by
        dsimp only [p]
        rw [div_div, Real.rpow_add_one hk_pos_r.ne']
      calc |g' k z|
          ≤ 2 * (Real.exp (charRootRe b c k * z) * ‖H (charRoot b c k)‖ /
              ‖1 + (b : ℂ) + charRoot b c k‖) := hg'_le_norm
        _ ≤ 2 * ((Real.exp (charRootRe b c k * z) * (C_L * Real.exp (-α * charRootRe b c k))) /
              (2 * (k : ℝ) * Real.pi)) := by
            gcongr
        _ = 2 * C_L * (Real.exp (charRootRe b c k * z) * Real.exp (-α * charRootRe b c k)) /
              (2 * (k : ℝ) * Real.pi) := by ring
        _ ≤ 2 * C_L * ((c / (2 * Real.pi)) ^ (a - α) * (1 / (k : ℝ) ^ (a - α))) /
              (2 * (k : ℝ) * Real.pi) := by
            gcongr
        _ = C₁ * ((1 / (k : ℝ) ^ (a - α)) / (k : ℝ)) := by
            dsimp only [C₁]; ring
        _ = C₁ * (1 / (k : ℝ) ^ p) := by rw [hk_rpow]
  have ht_mem : t ∈ Ioo a B := ⟨hat, htB⟩
  have hderiv_sum := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bd hy₀_mem hsum_y₀.summable ht_mem
  have hF_deriv : HasDerivAt F (f t) t := by
    have hint_f : IntervalIntegrable f volume 0 t :=
      (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
        (le_trans ha_pos.le ht_mem.1.le)
    have hmeas_f : StronglyMeasurableAtFilter f (𝓝 t) volume :=
      (hf_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t
        (lt_trans ha_pos hat)
    have hcont_f : ContinuousAt f t := hf_cont.continuousAt (Ici_mem_nhds (lt_trans ha_pos hat))
    have hprim := intervalIntegral.integral_hasDerivAt_right hint_f hmeas_f hcont_f
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (lt_trans ha_pos hat)] with z (hz : 0 < z)
    exact hF_eq z hz.le
  have hEq_on_Ioo :
      (fun z : ℝ ↦ ∑' k : ℕ, g k z) =ᶠ[𝓝 t]
        (fun z : ℝ ↦ F z - (H 0 / ((b : ℂ) + (c : ℂ))).re) := by
    filter_upwards [Ioo_mem_nhds hat htB] with z hz
    have hz_gt : α < z := lt_trans ha_gt hz.1
    exact (hasSum_primitive_of_entire_numerator hb hc hB hα hH_diff hH_conj
      hC_R hH_right hC_L hH_left hF_cont hC_F hF_bd hF_lap hz_gt).tsum_eq
  have hF_sub_deriv : HasDerivAt (fun z : ℝ ↦ F z - (H 0 / ((b : ℂ) + (c : ℂ))).re) (f t) t := by
    simpa using hF_deriv.sub_const ((H 0 / ((b : ℂ) + (c : ℂ))).re)
  have hderiv_tsum_eq : HasDerivAt (fun z : ℝ ↦ ∑' k : ℕ, g k z) (f t) t :=
    hF_sub_deriv.congr_of_eventuallyEq hEq_on_Ioo
  have hval_eq : (∑' k : ℕ, g' k t) = f t := hderiv_sum.unique hderiv_tsum_eq
  have hsum_gt : Summable (fun k : ℕ ↦ g' k t) :=
    Summable.of_norm_bounded hu_sum fun k ↦ hg'_bd k t ht_mem
  rw [← hval_eq]
  exact hsum_gt.hasSum

/-! ### Modal Definitions (`\eqref{term}`, `\eqref{period}`) and Series Expansions -/

/-- Complex modal coefficient `H(s_n) / (1 + b + s_n)` for the `n`-th characteristic root `s_n`. -/
@[expose] def charModeCoeff (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) : ℂ :=
  laplaceInitTerm b c φ (charRoot b c n) / (1 + (b : ℂ) + charRoot b c n)

/-- Definitional unfolding of `charModeCoeff`. -/
theorem charModeCoeff_def (b c : ℝ) (φ : ℝ → ℝ) :
    charModeCoeff b c φ = fun n ↦
      laplaceInitTerm b c φ (charRoot b c n) / (1 + (b : ℂ) + charRoot b c n) := rfl

/-- Pointwise evaluation of `charModeCoeff`. -/
@[simp, grind =] theorem charModeCoeff_apply (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    charModeCoeff b c φ n =
      laplaceInitTerm b c φ (charRoot b c n) / (1 + (b : ℂ) + charRoot b c n) := rfl

/-- Modal amplitude `A_n = 2 * |H(s_n)| / |1 + b + s_n|` in `\eqref{term}`. -/
@[expose] def charModeAmp (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  2 * ‖charModeCoeff b c φ n‖

/-- Definitional unfolding of `charModeAmp`. -/
theorem charModeAmp_def (b c : ℝ) (φ : ℝ → ℝ) :
    charModeAmp b c φ = fun n ↦ 2 * ‖charModeCoeff b c φ n‖ := rfl

/-- Pointwise evaluation of `charModeAmp`. -/
@[simp, grind =] theorem charModeAmp_apply (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    charModeAmp b c φ n =
      2 * (‖laplaceInitTerm b c φ (charRoot b c n)‖ / ‖1 + (b : ℂ) + charRoot b c n‖) := by
  rw [charModeAmp, charModeCoeff_apply, norm_div]

/-- Nonnegativity of the modal amplitude `charModeAmp`. -/
theorem charModeAmp_nonneg (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) : 0 ≤ charModeAmp b c φ n := by
  rw [charModeAmp]; positivity

/-- Modal phase `\sigma_n = \arg(H(s_n) / (1 + b + s_n))` in `\eqref{term}`. -/
@[expose] def charModePhase (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) : ℝ :=
  Complex.arg (charModeCoeff b c φ n)

/-- Definitional unfolding of `charModePhase`. -/
theorem charModePhase_def (b c : ℝ) (φ : ℝ → ℝ) :
    charModePhase b c φ = fun n ↦ Complex.arg (charModeCoeff b c φ n) := rfl

/-- Pointwise evaluation of `charModePhase`. -/
@[simp, grind =] theorem charModePhase_apply (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    charModePhase b c φ n = Complex.arg (charModeCoeff b c φ n) := rfl

/-- Real conjugate-pair modal term
`f_n(t) = 2 * Re((H(s_n) / (1 + b + s_n)) * exp(s_n * t))` from `\eqref{term}`. -/
@[expose] def charModeTerm (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  2 * (charModeCoeff b c φ n * Complex.exp (charRoot b c n * (t : ℂ))).re

/-- Definitional unfolding of `charModeTerm`. -/
theorem charModeTerm_def (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) :
    charModeTerm b c φ n = fun t : ℝ ↦
      2 * (charModeCoeff b c φ n * Complex.exp (charRoot b c n * (t : ℂ))).re := rfl

/-- Pointwise evaluation of `charModeTerm`. -/
@[simp, grind =] theorem charModeTerm_apply (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    charModeTerm b c φ n t =
      2 * (charModeCoeff b c φ n * Complex.exp (charRoot b c n * (t : ℂ))).re := rfl

/-- Polar representation `\eqref{term}` of the `n`-th conjugate-pair modal term:
`f_n(t) = A_n * exp(x_n * t) * cos(y_n * t + \sigma_n)`. -/
theorem charModeTerm_eq_polar (b c : ℝ) (φ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    charModeTerm b c φ n t =
      charModeAmp b c φ n * Real.exp (charRootRe b c n * t) *
        Real.cos (charRootIm b c n * t + charModePhase b c φ n) := by
  set w := charModeCoeff b c φ n
  have hw : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hexp_split :
      Complex.exp (charRoot b c n * (t : ℂ)) =
        ((Real.exp (charRootRe b c n * t) : ℝ) : ℂ) *
          Complex.exp (((charRootIm b c n * t : ℝ) : ℂ) * Complex.I) := by
    rw [charRoot_apply, add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hprod :
      w * Complex.exp (charRoot b c n * (t : ℂ)) =
        ((‖w‖ * Real.exp (charRootRe b c n * t) : ℝ) : ℂ) *
          Complex.exp (((charRootIm b c n * t + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hw, hexp_split]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    · exact (Complex.ofReal_mul _ _).symm
    · congr 1
      rw [← add_mul, add_comm (Complex.arg w : ℂ), ← Complex.ofReal_add]
  rw [charModeTerm_apply, hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    charModeAmp, charModePhase_apply]
  ring

/-- Scaled principal undulation period `T_\tau = 2\pi / y_0` in `\eqref{period}`. -/
@[expose] def scaledUndulationPeriod (b c : ℝ) : ℝ :=
  2 * Real.pi / charRootIm b c 0

/-- Definitional unfolding of `scaledUndulationPeriod`. -/
theorem scaledUndulationPeriod_def (b c : ℝ) :
    scaledUndulationPeriod b c = 2 * Real.pi / charRootIm b c 0 := rfl

/-- Pointwise evaluation of `scaledUndulationPeriod`. -/
@[simp, grind =] theorem scaledUndulationPeriod_apply (b c : ℝ) :
    scaledUndulationPeriod b c = 2 * Real.pi / charRootIm b c 0 := rfl

/-- Positivity of `scaledUndulationPeriod b c` when `b > 0`, `c > 0`, and `c * exp b > 1`. -/
theorem scaledUndulationPeriod_pos {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) : 0 < scaledUndulationPeriod b c := by
  have hy0 : 0 < charRootIm b c 0 := by
    simpa using (charRootIm_mem_Ioo hb hc hB 0).1
  exact div_pos Real.two_pi_pos hy0

/-- Unscaled principal undulation period `T = (2\pi / y_0) * \tau` from `\eqref{period}`. -/
@[expose] def undulationPeriod (b c τ : ℝ) : ℝ :=
  scaledUndulationPeriod b c * τ

/-- Definitional unfolding of `undulationPeriod`. -/
theorem undulationPeriod_def (b c τ : ℝ) :
    undulationPeriod b c τ = scaledUndulationPeriod b c * τ := rfl

/-- Pointwise evaluation of `undulationPeriod`. -/
@[simp, grind =] theorem undulationPeriod_apply (b c τ : ℝ) :
    undulationPeriod b c τ = (2 * Real.pi / charRootIm b c 0) * τ := rfl

/-- Positivity of `undulationPeriod b c τ` for positive delay `τ > 0`. -/
theorem undulationPeriod_pos {b c τ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hτ : 0 < τ) : 0 < undulationPeriod b c τ :=
  mul_pos (scaledUndulationPeriod_pos hb hc hB) hτ

/-- Complex modal coefficient `1 / (1 + b + s_n)` for the fundamental delay kernel
`\mathfrak{K}`. -/
@[expose] def delayKernelModeCoeff (b c : ℝ) (n : ℕ) : ℂ :=
  1 / (1 + (b : ℂ) + charRoot b c n)

/-- Definitional unfolding of `delayKernelModeCoeff`. -/
theorem delayKernelModeCoeff_def (b c : ℝ) :
    delayKernelModeCoeff b c = fun n ↦ 1 / (1 + (b : ℂ) + charRoot b c n) := rfl

/-- Pointwise evaluation of `delayKernelModeCoeff`. -/
@[simp, grind =] theorem delayKernelModeCoeff_apply (b c : ℝ) (n : ℕ) :
    delayKernelModeCoeff b c n = 1 / (1 + (b : ℂ) + charRoot b c n) := rfl

/-- Real conjugate-pair modal term `\mathfrak{K}_n(t) = 2 * Re(exp(s_n * t) / (1 + b + s_n))`
for the fundamental delay kernel `\mathfrak{K}`. -/
@[expose] def delayKernelModeTerm (b c : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  2 * (delayKernelModeCoeff b c n * Complex.exp (charRoot b c n * (t : ℂ))).re

/-- Definitional unfolding of `delayKernelModeTerm`. -/
theorem delayKernelModeTerm_def (b c : ℝ) (n : ℕ) :
    delayKernelModeTerm b c n = fun t : ℝ ↦
      2 * (delayKernelModeCoeff b c n * Complex.exp (charRoot b c n * (t : ℂ))).re := rfl

/-- Pointwise evaluation of `delayKernelModeTerm`. -/
@[simp, grind =] theorem delayKernelModeTerm_apply (b c : ℝ) (n : ℕ) (t : ℝ) :
    delayKernelModeTerm b c n t =
      2 * (delayKernelModeCoeff b c n * Complex.exp (charRoot b c n * (t : ℂ))).re := rfl

/-- Polar representation of the `n`-th fundamental delay kernel modal term:
`\mathfrak{K}_n(t) = (2 / |1 + b + s_n|) * exp(x_n * t) * cos(y_n * t + \arg(1 / (1 + b + s_n)))`.
-/
theorem delayKernelModeTerm_eq_polar (b c : ℝ) (n : ℕ) (t : ℝ) :
    delayKernelModeTerm b c n t =
      (2 / ‖1 + (b : ℂ) + charRoot b c n‖) * Real.exp (charRootRe b c n * t) *
        Real.cos (charRootIm b c n * t + Complex.arg (delayKernelModeCoeff b c n)) := by
  set w := delayKernelModeCoeff b c n
  have hw : (‖w‖ : ℂ) * Complex.exp ((Complex.arg w : ℂ) * Complex.I) = w :=
    Complex.norm_mul_exp_arg_mul_I w
  have hexp_split :
      Complex.exp (charRoot b c n * (t : ℂ)) =
        ((Real.exp (charRootRe b c n * t) : ℝ) : ℂ) *
          Complex.exp (((charRootIm b c n * t : ℝ) : ℂ) * Complex.I) := by
    rw [charRoot_apply, add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    congr 2
    push_cast
    ring
  have hprod :
      w * Complex.exp (charRoot b c n * (t : ℂ)) =
        ((‖w‖ * Real.exp (charRootRe b c n * t) : ℝ) : ℂ) *
          Complex.exp (((charRootIm b c n * t + Complex.arg w : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← hw, hexp_split]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 1
    · exact (Complex.ofReal_mul _ _).symm
    · congr 1
      rw [← add_mul, add_comm (Complex.arg w : ℂ), ← Complex.ofReal_add]
  have hnorm_w : ‖w‖ = 1 / ‖1 + (b : ℂ) + charRoot b c n‖ := by
    dsimp only [w]
    rw [delayKernelModeCoeff_apply, norm_div, norm_one]
  rw [delayKernelModeTerm_apply, hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    hnorm_w]
  ring

private lemma laplaceInitTerm_norm_bounds {b c : ℝ} (hc : 0 ≤ c) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-1) 0)) :
    ∃ C_H : ℝ, 0 ≤ C_H ∧
      (∀ s : ℂ, 0 ≤ s.re → ‖laplaceInitTerm b c φ s‖ ≤ C_H) ∧
      (∀ s : ℂ, s.re ≤ 0 → ‖laplaceInitTerm b c φ s‖ ≤ C_H * Real.exp (-1 * s.re)) := by
  have hint_abs : IntervalIntegrable (fun u : ℝ ↦ |φ u|) volume (-1) 0 :=
    (continuous_abs.comp_continuousOn hφ).intervalIntegrable_of_Icc (by norm_num)
  set I_abs : ℝ := ∫ u in (-1 : ℝ)..0, |φ u|
  have hI_nn : 0 ≤ I_abs :=
    intervalIntegral.integral_nonneg (by norm_num) fun u _ ↦ abs_nonneg (φ u)
  set C_H := |φ 0| + c * I_abs
  have hC_H : 0 ≤ C_H := by positivity
  refine ⟨C_H, hC_H, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [laplaceInitTerm_apply]
    have h1 : ‖(φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
          ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ ≤
        |φ 0| + c * ‖Complex.exp (-s) *
          ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, mul_assoc, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc]
    have h2 : ‖Complex.exp (-s) *
          ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ ≤ I_abs := by
      have hpull : Complex.exp (-s) *
            ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ) =
          ∫ u in (-1 : ℝ)..0, Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) * (φ u : ℂ) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun u _ ↦ ?_
        have hexp : Complex.exp (-s * ((u + 1 : ℝ) : ℂ)) =
            Complex.exp (-s) * Complex.exp (-s * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hexp, mul_assoc]
      rw [hpull]
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint_abs
      refine ae_of_all _ fun u hu ↦ ?_
      rw [mem_Ioc] at hu
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        show (-s * ((u + 1 : ℝ) : ℂ)).re = -s.re * (u + 1) by simp]
      have hexp1 : Real.exp (-s.re * (u + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by linarith [hu.1]))
      calc Real.exp (-s.re * (u + 1)) * |φ u|
          ≤ 1 * |φ u| := mul_le_mul_of_nonneg_right hexp1 (abs_nonneg _)
        _ = |φ u| := one_mul _
    dsimp only [C_H]
    calc ‖(φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
            ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖
        ≤ |φ 0| + c * ‖Complex.exp (-s) *
            ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ := h1
      _ ≤ |φ 0| + c * I_abs := by gcongr
  · rw [laplaceInitTerm_apply]
    have h1 : ‖(φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
          ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ ≤
        |φ 0| + c * Real.exp (-s.re) *
          ‖∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hc, Complex.norm_exp, Complex.neg_re]
    have h2 : ‖∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ ≤ I_abs := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ hint_abs
      refine ae_of_all _ fun u hu ↦ ?_
      rw [mem_Ioc] at hu
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        show (-s * (u : ℂ)).re = -s.re * u by simp]
      have hexp1 : Real.exp (-s.re * u) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr hs) hu.2)
      calc Real.exp (-s.re * u) * |φ u|
          ≤ 1 * |φ u| := mul_le_mul_of_nonneg_right hexp1 (abs_nonneg _)
        _ = |φ u| := one_mul _
    have hexp_ge1 : 1 ≤ Real.exp (-s.re) := Real.one_le_exp (neg_nonneg.mpr hs)
    dsimp only [C_H]
    calc ‖(φ 0 : ℂ) - (c : ℂ) * Complex.exp (-s) *
            ∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖
        ≤ |φ 0| + c * Real.exp (-s.re) *
            ‖∫ u in (-1 : ℝ)..0, Complex.exp (-s * (u : ℂ)) * (φ u : ℂ)‖ := h1
      _ ≤ |φ 0| + c * Real.exp (-s.re) * I_abs := by gcongr
      _ ≤ |φ 0| * Real.exp (-s.re) + c * Real.exp (-s.re) * I_abs := by
          gcongr
          exact le_mul_of_one_le_right (abs_nonneg _) hexp_ge1
      _ = (|φ 0| + c * I_abs) * Real.exp (-1 * s.re) := by
          rw [neg_one_mul]
          ring

private lemma primitive_exp_bound_and_laplace {f : ℝ → ℝ} {σ₀ C : ℝ}
    (hf_cont : ContinuousOn f (Ici 0)) (hC : 0 ≤ C)
    (hf_bd : ∀ t ≥ 0, |f t| ≤ C * Real.exp (σ₀ * t)) :
    let σ_F := max σ₀ 1
    let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u
    (∀ t ≥ 0, |F t| ≤ (C / σ_F) * Real.exp (σ_F * t)) ∧
      (∀ s : ℝ, σ_F < s →
        (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * F t) =
          ((1 / (s : ℂ)) * LaplaceTransform.laplaceTransform f (s : ℂ)).re) := by
  intro σ_F F
  have hσ_pos : 0 < σ_F := lt_of_lt_of_le zero_lt_one (le_max_right σ₀ 1)
  have hσ_ge : σ₀ ≤ σ_F := le_max_left σ₀ 1
  have hF_bd : ∀ t ≥ 0, |F t| ≤ (C / σ_F) * Real.exp (σ_F * t) := by
    intro t ht
    have hint_exp : IntervalIntegrable (fun u : ℝ ↦ C * Real.exp (σ_F * u)) volume 0 t :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hmono := intervalIntegral.norm_integral_le_of_norm_le ht (ae_of_all _ fun u hu ↦ by
      rw [mem_Ioc] at hu
      rw [Real.norm_eq_abs]
      calc |f u| ≤ C * Real.exp (σ₀ * u) := hf_bd u hu.1.le
        _ ≤ C * Real.exp (σ_F * u) := by gcongr; exact hu.1.le) hint_exp
    rw [Real.norm_eq_abs] at hmono
    have hint_eq :
        (∫ u in (0 : ℝ)..t, C * Real.exp (σ_F * u)) =
          (C / σ_F) * (Real.exp (σ_F * t) - 1) := by
      have hd : ∀ u ∈ uIcc (0 : ℝ) t,
          HasDerivAt (fun x : ℝ ↦ Real.exp (σ_F * x) / σ_F) (Real.exp (σ_F * u)) u := by
        intro u _
        refine ((((hasDerivAt_id' u).const_mul σ_F).exp).div_const σ_F).congr_deriv ?_
        field_simp [hσ_pos.ne']
      have hint_exp1 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (σ_F * u)) volume 0 t :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_exp1]
      simp only [mul_zero, Real.exp_zero]
      ring
    have hexp_sub : Real.exp (σ_F * t) - 1 ≤ Real.exp (σ_F * t) := by linarith
    calc |F t| ≤ ∫ u in (0 : ℝ)..t, C * Real.exp (σ_F * u) := hmono
      _ = (C / σ_F) * (Real.exp (σ_F * t) - 1) := hint_eq
      _ ≤ (C / σ_F) * Real.exp (σ_F * t) := by gcongr
  refine ⟨hF_bd, fun s hs ↦ ?_⟩
  have hs_pos : 0 < s := lt_trans hσ_pos hs
  have hs_σ₀ : σ₀ < s := lt_of_le_of_lt hσ_ge hs
  have hF_cont : ContinuousOn F (Ici 0) := by
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := hx
    have hint : IntegrableOn f (uIcc 0 (x + 1)) volume := by
      rw [uIcc_of_le (by linarith)]
      exact (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc
    have hc1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le (by linarith)] at hc1
    have hmem : Ici 0 ∩ Iio (x + 1) ∈ 𝓝[Ici 0] x :=
      inter_mem_nhdsWithin _ (Iio_mem_nhds (lt_add_one x))
    exact (hc1 x ⟨hx0, by linarith⟩).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset hmem fun _ hz ↦ ⟨hz.1, hz.2.le⟩)
  have hint_F_r : IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) * F t) (Ioi 0) :=
    integrableOn_cexp_neg_mul_real_bound hF_cont (by positivity) hF_bd hs
  have ht1 : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * F t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * F t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hint_F_r tendsto_id
  have hint_f_c : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ))
      (Ioi 0) := by
    have hint_f_r := integrableOn_cexp_neg_mul_real_bound hf_cont hC hf_bd hs_σ₀
    refine (Complex.ofRealCLM.integrableOn_comp hint_f_r).congr_fun (fun u _ ↦ ?_)
      measurableSet_Ioi
    dsimp only [Function.comp_apply, Complex.ofRealCLM_apply]
    rw [show (-(s : ℂ) * (u : ℂ)) = ((-s * u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have ht2 :
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ))
        atTop (𝓝 (LaplaceTransform.laplaceTransform f (s : ℂ))) := by
    rw [LaplaceTransform.laplaceTransform_def]
    exact intervalIntegral_tendsto_integral_Ioi 0 hint_f_c tendsto_id
  have ht3 : Tendsto (fun T : ℝ ↦ Complex.exp (-(s : ℂ) * (T : ℂ)) * (F T : ℂ)) atTop (𝓝 0) := by
    have ht3_r := tendsto_exp_neg_mul_real_bound (by positivity : 0 ≤ C / σ_F) hF_bd hs
    have h0 : Tendsto (fun T : ℝ ↦ ((Real.exp (-s * T) * F T : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp ht3_r
    rw [Complex.ofReal_zero] at h0
    refine h0.congr fun T ↦ ?_
    rw [show (-(s : ℂ) * (T : ℂ)) = ((-s * T : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
  have hev :
      ∀ᶠ T : ℝ in atTop,
        (∫ t in (0 : ℝ)..T, Real.exp (-s * t) * F t) =
          ((1 / (s : ℂ)) * ∫ t in (0 : ℝ)..T, Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)).re -
            ((1 / (s : ℂ)) * (Complex.exp (-(s : ℂ) * (T : ℂ)) * (F T : ℂ))).re := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have hu_cont : ContinuousOn (fun t : ℝ ↦ -Real.exp (-s * t) / s) (uIcc 0 T) :=
      Continuous.continuousOn (by fun_prop)
    have hv_cont : ContinuousOn F (uIcc 0 T) := by
      rw [uIcc_of_le hT]; exact hF_cont.mono Icc_subset_Ici_self
    have huu' : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T),
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-s * x) / s) (Real.exp (-s * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-s * x) / s)
          (-(Real.exp (-s * t) * (-s * 1)) / s) t :=
        ((hasDerivAt_id t).const_mul (-s)).exp.neg.div_const s
      refine h1.congr_deriv ?_
      field_simp [hs_pos.ne']
    have hvv' : ∀ t ∈ Ioo (min (0 : ℝ) T) (max (0 : ℝ) T), HasDerivAt F (f t) t := by
      intro t ht
      rw [min_eq_left hT, max_eq_right hT] at ht
      have hint_ft : IntervalIntegrable f volume 0 t :=
        (hf_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht.1.le
      have hmeas_ft : StronglyMeasurableAtFilter f (𝓝 t) volume :=
        (hf_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht.1
      have hcont_ft : ContinuousAt f t := hf_cont.continuousAt (Ici_mem_nhds ht.1)
      exact intervalIntegral.integral_hasDerivAt_right hint_ft hmeas_ft hcont_ft
    have hu'_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-s * t)) volume 0 T :=
      (Continuous.continuousOn (by fun_prop)).intervalIntegrable
    have hv'_int : IntervalIntegrable f volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      exact (hf_cont.mono Icc_subset_Ici_self).integrableOn_Icc.mono Ioc_subset_Icc_self le_rfl
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont huu' hvv' hu'_int hv'_int
    have hF0 : F 0 = 0 := by simp [F]
    have hpull_l :
        (∫ t in (0 : ℝ)..T, (-Real.exp (-s * t) / s) * f t) =
          -(1 / s) * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      ring
    rw [hpull_l, hF0, mul_zero, sub_zero] at hibp
    have hre1 :
        ((1 / (s : ℂ)) * ∫ t in (0 : ℝ)..T, Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)).re =
          (1 / s) * ∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t := by
      have hcongr_c :
          (∫ t in (0 : ℝ)..T, Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) =
            ((∫ t in (0 : ℝ)..T, Real.exp (-s * t) * f t : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [show (-(s : ℂ) * (t : ℂ)) = ((-s * t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      rw [hcongr_c]
      simp [one_div]
    have hre2 :
        ((1 / (s : ℂ)) * (Complex.exp (-(s : ℂ) * (T : ℂ)) * (F T : ℂ))).re =
          (Real.exp (-s * T) / s) * F T := by
      rw [show (-(s : ℂ) * (T : ℂ)) = ((-s * T : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    rw [hre1, hre2]
    linear_combination hibp
  have hlim_rhs :
      Tendsto
        (fun T : ℝ ↦
          ((1 / (s : ℂ)) * ∫ t in (0 : ℝ)..T, Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)).re -
            ((1 / (s : ℂ)) * (Complex.exp (-(s : ℂ) * (T : ℂ)) * (F T : ℂ))).re)
        atTop
        (𝓝 (((1 / (s : ℂ)) * LaplaceTransform.laplaceTransform f (s : ℂ)).re)) := by
    have h1 := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := (1 / (s : ℂ)))).mul ht2)
    have h2 :
        Tendsto (fun T : ℝ ↦
          ((1 / (s : ℂ)) * (Complex.exp (-(s : ℂ) * (T : ℂ)) * (F T : ℂ))).re)
          atTop (𝓝 0) := by
      have hprod := (tendsto_const_nhds (x := (1 / (s : ℂ)))).mul ht3
      rw [mul_zero] at hprod
      have hcomp := (Complex.continuous_re.tendsto 0).comp hprod
      rw [Complex.zero_re] at hcomp
      exact hcomp
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    exact hsub
  exact tendsto_nhds_unique (ht1.congr' hev) hlim_rhs

/-- **Modal series expansion of homogeneous linear delay solutions (`§7`):**
For `b > 0`, `c > 0`, `c * exp b > 1`, continuous initial history `φ` on `[-1, 0]`, and
homogeneous solution `f = linearDelaySol b c φ 0`, for every `t > 1`:
`f(t) = \sum_{n=0}^{\infty} f_n(t)`, where `f_n = charModeTerm b c φ n`. -/
theorem hasSum_charModeTerm_linearDelaySol {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    {t : ℝ} (ht : 1 < t) :
    HasSum (fun n : ℕ ↦ charModeTerm b c φ n t) (linearDelaySol b c φ (fun _ ↦ 0) t) := by
  let f := linearDelaySol b c φ (fun _ ↦ 0)
  have hf_sol := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφ
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
  have hf_cont : ContinuousOn f (Ici 0) :=
    hf_sol.continuousOn.mono (Ici_subset_Ici.mpr (by norm_num))
  obtain ⟨C_H, hC_H, hH_right, hH_left⟩ := laplaceInitTerm_norm_bounds hc.le hφ
  set C₀ := linearDelayInitNorm b c φ
  have hC₀ : 0 ≤ C₀ := linearDelayInitNorm_nonneg hc.le
  have hprim := primitive_exp_bound_and_laplace hf_cont hC₀
    (fun u hu ↦ homLinearDelay_bound hc.le hφ hf_sol hu)
  set σ_F := max (c * Real.exp b - b) 1
  set F : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, f v
  have hF_lap : ∀ s : ℝ, max (max (maxAbscissa b c) σ_F) 0 < s →
      (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * F u) =
        (laplaceInitTerm b c φ (s : ℂ) / ((s : ℂ) * charQuasiPoly b c (s : ℂ))).re := by
    intro s hs
    have hs_σF : σ_F < s := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
    have hs_exp : c * Real.exp b - b < ((s : ℂ)).re := by
      have : c * Real.exp b - b ≤ σ_F := le_max_left _ _
      simpa using lt_of_le_of_lt this hs_σF
    have hs_xM : maxAbscissa b c < s :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hh_ne : charQuasiPoly b c (s : ℂ) ≠ 0 := fun h ↦ by
      have hle := charQuasiPoly_root_re_le_maxAbscissa hc h
      rw [Complex.ofReal_re] at hle
      linarith
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hlap := charQuasiPoly_mul_laplaceTransform hc.le hφ hf_sol hs_exp
    have hdiv_eq :
        (1 / (s : ℂ)) * LaplaceTransform.laplaceTransform f (s : ℂ) =
          laplaceInitTerm b c φ (s : ℂ) / ((s : ℂ) * charQuasiPoly b c (s : ℂ)) := by
      dsimp only [f]
      rw [← hlap]
      field_simp [hs_ne, hh_ne]
    rw [hprim.2 s hs_σF, hdiv_eq]
  have hsum := hasSum_of_primitive_entire hb hc hB zero_le_one
    (differentiable_laplaceInitTerm hφ) (laplaceInitTerm_conj b c φ)
    hC_H hH_right hC_H hH_left hf_cont (fun _ _ ↦ rfl)
    (by positivity) hprim.1 hF_lap ht
  refine hsum.congr_fun fun n ↦ ?_
  rw [charModeTerm_apply, charModeCoeff_apply]
  congr 2
  ring

/-- Summability of the modal series `n ↦ charModeTerm b c φ n t` for `t > 1`. -/
theorem summable_charModeTerm {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    {t : ℝ} (ht : 1 < t) :
    Summable (fun n : ℕ ↦ charModeTerm b c φ n t) :=
  (hasSum_charModeTerm_linearDelaySol hb hc hB hφ ht).summable

/-- Series identity `linearDelaySol b c φ 0 t = ∑' n, charModeTerm b c φ n t` for `t > 1`. -/
theorem tsum_charModeTerm_linearDelaySol {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc (-1) 0))
    {t : ℝ} (ht : 1 < t) :
    linearDelaySol b c φ (fun _ ↦ 0) t = ∑' n : ℕ, charModeTerm b c φ n t :=
  (hasSum_charModeTerm_linearDelaySol hb hc hB hφ ht).tsum_eq.symm

/-- **Modal series expansion of the fundamental delay kernel `\mathfrak{K}` (`§9`):**
For `b > 0`, `c > 0`, `c * exp b > 1`, and every `t > 0`:
`\mathfrak{K}(t) = \sum_{n=0}^{\infty} 2\,\mathrm{Re}(\exp(s_n t) / (1 + b + s_n))`. -/
theorem hasSum_delayKernelModeTerm {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ delayKernelModeTerm b c n t) (delayKernel b c t) := by
  have hf_cont : ContinuousOn (delayKernel b c) (Ici 0) := delayKernel_continuousOn b c
  let φK : ℝ → ℝ := fun u ↦ Real.exp (-b * (u + 1))
  have hφK : ContinuousOn φK (Icc (-1) 0) := by fun_prop
  set C₀ := linearDelayInitNorm b c φK
  have hC₀ : 0 ≤ C₀ := linearDelayInitNorm_nonneg hc.le
  set σ₀ := max (c * Real.exp b - b) 0
  have hσ₀ : 0 ≤ σ₀ := le_max_right _ _
  have hbd : ∀ u ≥ 0, |delayKernel b c u| ≤ max C₀ 1 * Real.exp (σ₀ * u) := by
    intro u hu
    rcases le_total u 1 with hu1 | hu1
    · rw [delayKernel_of_mem_Icc b c ⟨hu, hu1⟩, abs_of_pos (Real.exp_pos _)]
      rcases le_total 0 b with hb0 | hb0
      · have hexp1 : Real.exp (-b * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hexp2 : (1 : ℝ) ≤ Real.exp (σ₀ * u) := Real.one_le_exp (mul_nonneg hσ₀ hu)
        calc Real.exp (-b * u) ≤ 1 := hexp1
          _ ≤ 1 * Real.exp (σ₀ * u) := by linarith
          _ ≤ max C₀ 1 * Real.exp (σ₀ * u) := by gcongr; exact le_max_right _ _
      · have hle : -b * u ≤ σ₀ * u := by
          have h1 : c * Real.exp b - b ≤ σ₀ := le_max_left _ _
          have h2 : 0 ≤ c * Real.exp b := mul_nonneg hc.le (Real.exp_pos b).le
          nlinarith
        calc Real.exp (-b * u) ≤ Real.exp (σ₀ * u) := Real.exp_le_exp.mpr hle
          _ = 1 * Real.exp (σ₀ * u) := (one_mul _).symm
          _ ≤ max C₀ 1 * Real.exp (σ₀ * u) := by gcongr; exact le_max_right _ _
    · rw [delayKernel_of_nonneg b c hu]
      have hsol := isNonHomLinearDelaySol_linearDelaySol (b := b) (c := c) hφK
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Ici 0))
      have hbd1 := homLinearDelay_bound hc.le hφK hsol (by linarith : 0 ≤ u - 1)
      have hle : (c * Real.exp b - b) * (u - 1) ≤ σ₀ * u := by
        have h1 : c * Real.exp b - b ≤ σ₀ := le_max_left _ _
        nlinarith
      calc |linearDelaySol b c φK (fun _ ↦ 0) (u - 1)|
          ≤ C₀ * Real.exp ((c * Real.exp b - b) * (u - 1)) := hbd1
        _ ≤ C₀ * Real.exp (σ₀ * u) := by gcongr
        _ ≤ max C₀ 1 * Real.exp (σ₀ * u) := by gcongr; exact le_max_left _ _
  have hprim := primitive_exp_bound_and_laplace hf_cont (by positivity : 0 ≤ max C₀ 1) hbd
  set σ_F := max σ₀ 1
  set F : ℝ → ℝ := fun u ↦ ∫ v in (0 : ℝ)..u, delayKernel b c v
  have hF_lap : ∀ s : ℝ, max (max (maxAbscissa b c) σ_F) 0 < s →
      (∫ u in Ioi (0 : ℝ), Real.exp (-s * u) * F u) =
        ((1 : ℂ) / ((s : ℂ) * charQuasiPoly b c (s : ℂ))).re := by
    intro s hs
    have hs_σF : σ_F < s := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hs
    have hs_exp : max (c * Real.exp b - b) 0 < ((s : ℂ)).re := by
      have : max (c * Real.exp b - b) 0 ≤ σ_F := le_max_left _ _
      simpa using lt_of_le_of_lt this hs_σF
    have hs_xM : maxAbscissa b c < s :=
      lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hs
    have hs_pos : 0 < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hh_ne : charQuasiPoly b c (s : ℂ) ≠ 0 := fun h ↦ by
      have hle := charQuasiPoly_root_re_le_maxAbscissa hc h
      rw [Complex.ofReal_re] at hle
      linarith
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hlap := charQuasiPoly_mul_laplaceTransform_delayKernel hc.le hs_exp
    have hdiv_eq :
        (1 / (s : ℂ)) * LaplaceTransform.laplaceTransform (delayKernel b c) (s : ℂ) =
          (1 : ℂ) / ((s : ℂ) * charQuasiPoly b c (s : ℂ)) := by
      have h1 : LaplaceTransform.laplaceTransform (delayKernel b c) (s : ℂ) =
          1 / charQuasiPoly b c (s : ℂ) := by
        rw [← hlap]; field_simp [hh_ne]
      rw [h1]
      ring
    rw [hprim.2 s hs_σF, hdiv_eq]
  have hsum := hasSum_of_primitive_entire hb hc hB le_rfl
    (differentiable_const (1 : ℂ)) (fun _ ↦ (map_one (starRingEnd ℂ)).symm)
    zero_le_one (fun _ _ ↦ by simp) zero_le_one (fun _ _ ↦ by simp)
    hf_cont (fun _ _ ↦ rfl) (by positivity) hprim.1 hF_lap ht
  refine hsum.congr_fun fun n ↦ ?_
  rw [delayKernelModeTerm_apply, delayKernelModeCoeff_apply]
  congr 2
  ring

/-- Summability of the fundamental delay kernel modal series for `t > 0`. -/
theorem summable_delayKernelModeTerm {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ ↦ delayKernelModeTerm b c n t) :=
  (hasSum_delayKernelModeTerm hb hc hB ht).summable

/-- Series identity `delayKernel b c t = ∑' n, delayKernelModeTerm b c n t` for `t > 0`. -/
theorem tsum_delayKernelModeTerm {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {t : ℝ} (ht : 0 < t) :
    delayKernel b c t = ∑' n : ℕ, delayKernelModeTerm b c n t :=
  (hasSum_delayKernelModeTerm hb hc hB ht).tsum_eq.symm

end Papers.arxiv_2206_03133

end
