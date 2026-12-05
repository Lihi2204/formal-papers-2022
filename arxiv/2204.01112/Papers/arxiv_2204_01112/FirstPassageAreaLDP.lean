module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Meerson, G. Oshanin, "Geometrical optics
   of large deviations of fractional Brownian motion", arXiv:2204.01112 (v1),
   https://arxiv.org/abs/2204.01112, DOI: https://doi.org/10.1103/PhysRevE.105.064137. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01112.FirstPassageArea

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Global Lower Bound and Small-Area Schilder LDP for First-Passage Area of fBM

Formalizes the global variational lower bound `fpAreaAction_le_fbmAction_of_nonneg` across all
horizons `T > 0` and the exact small-area `A → 0⁺` Schilder large-deviation principle
`tendsto_firstPassageArea_small_A` (`arXiv:2204.01112v1`, Sec. 4.3, `MO_resubmission1.tex`,
lines 427--499, Eq. (`\ref{SA}`)).

## Main declarations

- `Papers.«arxiv-2204.01112».fpAreaAction_le_fbmAction_of_nonneg`: global variational lower bound
  `fpAreaAction D H A L ≤ fbmAction D H f` over every horizon `T > 0` and nonnegative path `f`.
- `Papers.«arxiv-2204.01112».tendsto_firstPassageArea_small_A`: exact `A → 0⁺` logarithmic tail
  asymptotic `A ^ (2 * H) * log P(...) → -(fpAreaSigma H * L ^ (2 + 2 * H) / D)`.
-/

public section

namespace Papers.arxiv_2204_01112

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped ENNReal NNReal RealInnerProductSpace ProbabilityTheory.Schilder

section Helpers

private lemma fp_rpow_one_add {T : ℝ} (hT : 0 < T) (r : ℝ) : T * T ^ r = T ^ (r + 1) := by
  calc T * T ^ r = T ^ (1 : ℝ) * T ^ r := by rw [Real.rpow_one]
    _ = T ^ (1 + r) := (Real.rpow_add hT 1 r).symm
    _ = T ^ (r + 1) := by ring_nf

private lemma one_le_two_sub_mul_rpow_self {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    1 ≤ (2 - u) * u ^ u := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted hu0.le (sub_nonneg.mpr hu1)
    (inv_nonneg.mpr hu0.le) zero_le_one (by ring : u + (1 - u) = 1)
  rw [Real.one_rpow, mul_one, mul_one, mul_inv_cancel₀ hu0.ne', Real.inv_rpow hu0.le] at hgm
  have hpos : 0 < u ^ u := Real.rpow_pos_of_pos hu0 u
  have h := mul_le_mul_of_nonneg_right hgm hpos.le
  rwa [inv_mul_cancel₀ hpos.ne', show (1 : ℝ) + (1 - u) = 2 - u by ring] at h

private lemma one_le_one_sub_mul_one_add_rpow {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1 / 2) :
    1 ≤ (1 - H) * (1 + H) ^ (1 + 2 * H) := by
  have h1pH : 0 < 1 + H := by linarith
  have hden : 1 + 2 * H ≠ 0 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 1 / (1 + 2 * H)) (w₂ := 2 * H / (1 + 2 * H)) (p₁ := (1 + H) ^ (1 + 2 * H)) (p₂ := 1)
    (by positivity) (by positivity) (Real.rpow_nonneg h1pH.le _) zero_le_one (by field_simp [hden])
  rw [Real.one_rpow, mul_one, mul_one, ← Real.rpow_mul h1pH.le, mul_one_div_cancel hden,
    Real.rpow_one] at hgm
  have hmul := mul_le_mul_of_nonneg_left hgm (by linarith : 0 ≤ 1 + 2 * H)
  rw [show (1 + 2 * H) * (1 / (1 + 2 * H) * (1 + H) ^ (1 + 2 * H) + 2 * H / (1 + 2 * H)) =
      (1 + H) ^ (1 + 2 * H) + 2 * H by field_simp [hden]] at hmul
  exact (by nlinarith [sq_nonneg H] : 1 ≤ (1 - H) * (1 + (1 + 2 * H) * H)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith))

private lemma two_mul_twoH_rpow_le {H : ℝ} (hH_half : 1 / 2 ≤ H) (hH1 : H ≤ 1) :
    2 * (2 * H) ^ (2 * H) ≤ (1 + H) ^ (1 + 2 * H) := by
  have h2H : 0 < 2 * H := by linarith
  have hden : 1 + 2 * H ≠ 0 := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted
    (w₁ := 2 * H / (1 + 2 * H)) (w₂ := 1 / (1 + 2 * H)) (p₁ := 2 * H) (p₂ := 2)
    (by positivity) (by positivity) h2H.le zero_le_two (by field_simp [hden]; ring)
  have hnum : 2 * H / (1 + 2 * H) * (2 * H) + 1 / (1 + 2 * H) * 2 ≤ 1 + H := by
    rw [show 2 * H / (1 + 2 * H) * (2 * H) + 1 / (1 + 2 * H) * 2 =
        (4 * H ^ 2 + 2) / (1 + 2 * H) by ring, div_le_iff₀ (by linarith : 0 < 1 + 2 * H)]
    nlinarith [show (1 + H) * (1 + 2 * H) - (4 * H ^ 2 + 2) = -(2 * H - 1) * (H - 1) by ring]
  have hpow := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg h2H.le _) (Real.rpow_nonneg zero_le_two _))
    (hgm.trans hnum) (by linarith : 0 ≤ 1 + 2 * H)
  rwa [Real.mul_rpow (Real.rpow_nonneg h2H.le _) (Real.rpow_nonneg zero_le_two _),
    ← Real.rpow_mul h2H.le, ← Real.rpow_mul zero_le_two,
    show 2 * H / (1 + 2 * H) * (1 + 2 * H) = 2 * H by field_simp [hden],
    show 1 / (1 + 2 * H) * (1 + 2 * H) = 1 by field_simp [hden], Real.rpow_one, mul_comm] at hpow

end Helpers

/-! ### Global Variational Lower Bound Across All `T > 0` -/

section GlobalVariationalLowerBound

private lemma hasDerivAt_fpDimlessAction {H y : ℝ} (hH1 : H < 1) (hy : 0 < y) :
    HasDerivAt
      (fun s : ℝ ↦ (2 * (1 + H) - 2 * (1 + H) * s + s ^ 2) / (2 * (1 - H) * s ^ (2 + 2 * H)))
      (((2 * (1 + H) - y) * (H * y - (1 + H))) / ((1 - H) * y ^ (3 + 2 * H))) y := by
  have h1mH : 1 - H ≠ 0 := (sub_pos.mpr hH1).ne'
  have hnum : HasDerivAt (fun s : ℝ ↦ 2 * (1 + H) - 2 * (1 + H) * s + s ^ 2)
      (-(2 * (1 + H)) + 2 * y) y :=
    (((hasDerivAt_const y _).sub ((hasDerivAt_id y).const_mul _)).congr_deriv (by ring)).add
      (by simpa using hasDerivAt_pow 2 y)
  have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 - H) * s ^ (2 + 2 * H))
      (2 * (1 - H) * ((2 + 2 * H) * y ^ ((2 + 2 * H) - 1))) y :=
    (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).const_mul _
  refine (hnum.div hden (mul_ne_zero (mul_ne_zero two_ne_zero h1mH)
    (Real.rpow_pos_of_pos hy _).ne')).congr_deriv ?_
  rw [show (2 + 2 * H : ℝ) - 1 = 1 + 2 * H by ring,
    show y ^ (2 + 2 * H) = y * y ^ (1 + 2 * H) by
      rw [fp_rpow_one_add hy, show 1 + 2 * H + 1 = 2 + 2 * H by ring],
    show y ^ (3 + 2 * H) = y ^ 2 * y ^ (1 + 2 * H) by
      rw [show 3 + 2 * H = (2 : ℝ) + (1 + 2 * H) by ring, Real.rpow_add hy, Real.rpow_two]]
  field_simp [h1mH, hy.ne', (Real.rpow_pos_of_pos hy (1 + 2 * H)).ne']; ring

private lemma fpAreaSigma_le_dimlessAction {H y : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hy_lo : 2 ≤ y) (hy_hi : y ≤ (1 + H) / H) :
    fpAreaSigma H ≤
      (2 * (1 + H) - 2 * (1 + H) * y + y ^ 2) / (2 * (1 - H) * y ^ (2 + 2 * H)) := by
  let g : ℝ → ℝ := fun s ↦
    (2 * (1 + H) - 2 * (1 + H) * s + s ^ 2) / (2 * (1 - H) * s ^ (2 + 2 * H))
  have hg_cont : ContinuousOn g (Icc 2 ((1 + H) / H)) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦ mul_ne_zero
      (mul_ne_zero two_ne_zero (sub_pos.mpr hH1).ne')
      (Real.rpow_pos_of_pos (by linarith [hs.1]) _).ne'
  have hg_star : g (fpOptimalTime H 1 1) = fpAreaSigma H := by
    simpa [g, fpAreaFixedTAction_apply, fpAreaAction_apply] using
      fpAreaFixedTAction_fpOptimalTime_eq_fpAreaAction zero_lt_one hH0 hH1 zero_lt_one zero_lt_one
  rw [← hg_star]
  have h1mH : 0 < 1 - H := sub_pos.mpr hH1
  rcases le_or_gt y (fpOptimalTime H 1 1) with hle | hgt
  · refine antitoneOn_of_deriv_nonpos (convex_Icc 2 (fpOptimalTime H 1 1))
      (hg_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans (by
        rw [fpOptimalTime_apply]; split_ifs
        · rw [le_div_iff₀ hH0]; nlinarith
        · simp)⟩)
      (fun s hs ↦ (hasDerivAt_fpDimlessAction hH1
        (by rw [interior_Icc] at hs; linarith [hs.1])).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) ⟨hy_lo, hle⟩ ⟨hy_lo.trans hle, le_rfl⟩ hle
    rw [interior_Icc] at hs; rw [(hasDerivAt_fpDimlessAction hH1 (by linarith [hs.1])).deriv]
    have hlt := hs.2; rw [fpOptimalTime_apply] at hlt
    have h1 : 0 ≤ 2 * (1 + H) - s := by
      split_ifs at hlt
      · linarith
      · have : (1 + H) / H ≤ 2 * (1 + H) := by rw [div_le_iff₀ hH0]; nlinarith
        linarith [show s < (1 + H) / H by simpa using hlt]
    have h2 : H * s - (1 + H) ≤ 0 := by
      split_ifs at hlt
      · nlinarith [show s < 2 * (1 + H) by simpa using hlt]
      · rw [show (1 : ℝ) * (1 + H) / (H * 1) = (1 + H) / H by ring, lt_div_iff₀ hH0] at hlt
        linarith
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2)
      (mul_nonneg h1mH.le (Real.rpow_nonneg (by linarith [hs.1]) _))
  · have hH_le : H ≤ 1 / 2 := by
      by_contra hgt_half; push Not at hgt_half
      rw [fpOptimalTime_apply, ite_eq_right (not_le.mpr hgt_half)] at hgt
      linarith [show (1 + H) / H < y by simpa using hgt]
    have hT_eq : fpOptimalTime H 1 1 = 2 * (1 + H) := by
      rw [fpOptimalTime_apply, ite_eq_left hH_le]; ring
    rw [hT_eq] at hgt ⊢
    refine monotoneOn_of_deriv_nonneg (convex_Icc (2 * (1 + H)) ((1 + H) / H))
      (hg_cont.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩)
      (fun s hs ↦ (hasDerivAt_fpDimlessAction hH1
        (by rw [interior_Icc] at hs; linarith [hs.1])).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_) ⟨le_rfl, hgt.le.trans hy_hi⟩ ⟨hgt.le, hy_hi⟩ hgt.le
    rw [interior_Icc] at hs; rw [(hasDerivAt_fpDimlessAction hH1 (by linarith [hs.1])).deriv]
    exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hs.1])
      (by linarith [(lt_div_iff₀ hH0).mp hs.2]))
      (mul_nonneg h1mH.le (Real.rpow_nonneg (by linarith [hs.1]) _))

private lemma fpAreaFixedTAction_le_fbmAction_of_le {D H A L T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hL : 0 < L)
    (hT_lo : 2 * A / L ≤ T) {f : ScaledFbmRKHS D H} (hfT : L ≤ f T) (hfA : ∫ t in (0 : ℝ)..T, f t ≤
      A) :
    fpAreaFixedTAction D H A L T ≤ fbmAction D H f := by
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT_lo
  let u : ScaledFbmRKHS D H := scaledFbmAreaKer D H 0 T; let v : ScaledFbmRKHS D H :=
    -scaledFbmKer D H T
  have hu2 : ‖u‖ ^ 2 = D * T ^ (2 + 2 * H) / (1 + H) := by
    rw [← real_inner_self_eq_norm_sq, inner_scaledFbmAreaKer_self hH0 hT.le,
      show 2 * H + 2 = 2 + 2 * H by ring]
  have hv2 : ‖v‖ ^ 2 = 2 * D * T ^ (2 * H) := by
    rw [norm_neg, norm_scaledFbmKer_sq D hH0.ne', abs_of_pos hT]
  have huv : ⟪u, v⟫ = -(D * T ^ (1 + 2 * H)) := by
    rw [inner_neg_right, inner_scaledFbmAreaKer_scaledFbmKer hH0 hT.le, show 2 * H + 1 =
      1 + 2 * H by ring]
  have h1pH : 0 < 1 + H := by linarith
  have h1mH : 0 < 1 - H := sub_pos.mpr hH1
  have hT2H : 0 < T ^ (2 * H) := Real.rpow_pos_of_pos hT _
  have hT1 : T ^ (1 + 2 * H) = T * T ^ (2 * H) := by
    rw [fp_rpow_one_add hT, show 2 * H + 1 = 1 + 2 * H by ring]
  have hT2 : T ^ (2 + 2 * H) = T * T ^ (1 + 2 * H) := by
    rw [fp_rpow_one_add hT, show 1 + 2 * H + 1 = 2 + 2 * H by ring]
  have hT4 : T ^ (2 + 4 * H) = T ^ 2 * (T ^ (2 * H)) ^ 2 := by
    rw [show 2 + 4 * H = (2 : ℝ) + (2 * H + 2 * H) by ring, Real.rpow_add hT, Real.rpow_two,
      Real.rpow_add hT]; ring
  have hdet_eq : ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 = D ^ 2 * (1 - H) * T ^ (2 + 4 * H) / (1 + H) := by
    rw [hu2, hv2, huv, neg_sq, hT2, hT1, hT4]; field_simp [h1pH.ne']; ring
  have hdet_pos : 0 < ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [hdet_eq]; exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hD) h1mH)
      (Real.rpow_pos_of_pos hT _)) h1pH
  have hLT : 2 * A ≤ L * T := by linarith [(div_le_iff₀ hL).mp hT_lo]
  have hact1 : A * ‖v‖ ^ 2 ≤ (-L) * ⟪u, v⟫ := by
    rw [hv2, huv, hT1]; nlinarith [mul_pos hD hT2H]
  have hact2 : (-L) * ‖u‖ ^ 2 ≤ A * ⟪u, v⟫ := by
    rw [hu2, huv, hT2, hT1, show (-L) * (D * (T * (T * T ^ (2 * H))) / (1 + H)) =
        (-(L * T) * (D * (T * T ^ (2 * H)))) / (1 + H) by ring, div_le_iff₀ h1pH]
    have hdiff : 0 ≤ D * (T * T ^ (2 * H)) * (L * T - A * (1 + H)) :=
      mul_nonneg (mul_pos hD (mul_pos hT hT2H)).le (by nlinarith)
    linarith [show A * -(D * (T * T ^ (2 * H))) * (1 + H) - -(L * T) * (D * (T * T ^ (2 * H))) =
      D * (T * T ^ (2 * H)) * (L * T - A * (1 + H)) by ring]
  have hbound := RealInnerProductSpace.sq_norm_ge_of_two_inner_le
    (by rw [inner_scaledFbmAreaKer_left hH0]; exact hfA)
    (by rw [inner_neg_left, scaledFbmKer_inner]; linarith)
    hact1 hact2 hdet_pos
  rw [show fpAreaFixedTAction D H A L T = (1 / 2 : ℝ) * ((A ^ 2 * ‖v‖ ^ 2 - 2 * A * (-L) * ⟪u, v⟫ +
        (-L) ^ 2 * ‖u‖ ^ 2) / (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2)) by
      rw [hdet_eq, fpAreaFixedTAction_apply, hu2, hv2, huv, hT4, hT2, hT1]
      field_simp [hD.ne', h1pH.ne', h1mH.ne', hT.ne', hT2H.ne'], fbmAction_apply]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

private lemma fpAreaSigma_le_areaCap {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    fpAreaSigma H ≤ H ^ (2 * H) / (2 * (1 + H) ^ (1 + 2 * H)) := by
  rw [fpAreaSigma_apply]; split_ifs with hle
  · have h1pH : 0 < 1 + H := by linarith
    have hamgm := one_le_two_sub_mul_rpow_self (by positivity : 0 < 2 * H) (by linarith)
    rw [Real.mul_rpow zero_le_two hH0.le] at hamgm
    rw [div_le_div_iff₀ (mul_pos (mul_pos (Real.rpow_pos_of_pos two_pos _)
        (by nlinarith : 0 < 1 - H ^ 2)) (Real.rpow_pos_of_pos h1pH _))
        (mul_pos two_pos (Real.rpow_pos_of_pos h1pH _)), one_mul,
      show (2 : ℝ) ^ (2 + 2 * H) = 4 * (2 : ℝ) ^ (2 * H) by
        rw [Real.rpow_add two_pos, Real.rpow_two]; ring,
      show (1 + H) ^ (1 + 2 * H) = (1 + H) * (1 + H) ^ (2 * H) by
        rw [fp_rpow_one_add h1pH, show 2 * H + 1 = 1 + 2 * H by ring],
      show H ^ (2 * H) * (4 * (2 : ℝ) ^ (2 * H) * (1 - H ^ 2) * (1 + H) ^ (2 * H)) =
        2 * ((1 + H) * (1 + H) ^ (2 * H)) *
          ((2 - 2 * H) * ((2 : ℝ) ^ (2 * H) * H ^ (2 * H))) by ring]
    nlinarith [mul_pos two_pos (mul_pos h1pH (Real.rpow_pos_of_pos h1pH (2 * H)))]
  · exact le_rfl

private lemma fpAreaAction_le_fbmAction_of_area_cap {D H A L : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hL : 0 < L)
    {g : ScaledFbmRKHS D H} (hgA : A / H ≤ ∫ s in (0 : ℝ)..(A * (1 + H) / (H * L)), g s) :
    fpAreaAction D H A L ≤ fbmAction D H g := by
  set S : ℝ := A * (1 + H) / (H * L)
  have hS : 0 < S := by positivity
  have hsq := RealInnerProductSpace.sq_norm_ge_of_le_inner (v := scaledFbmAreaKer D H 0 S) (f :=
    g) (c := A / H)
    (by rwa [inner_scaledFbmAreaKer_left hH0]) (by positivity)
  rw [← real_inner_self_eq_norm_sq, inner_scaledFbmAreaKer_self hH0 hS.le,
    show 2 * H + 2 = 2 + 2 * H by ring] at hsq
  have hact1 : (1 / 2 : ℝ) * ((A / H) ^ 2 / (D * S ^ (2 + 2 * H) / (1 + H))) ≤ fbmAction D H g := by
    rw [fbmAction_apply]; exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have h1pH : 0 < 1 + H := by linarith
  have hcap : (1 / 2 : ℝ) * ((A / H) ^ 2 / (D * S ^ (2 + 2 * H) / (1 + H))) =
      (H ^ (2 * H) / (2 * (1 + H) ^ (1 + 2 * H))) * (L ^ (2 + 2 * H) / (D * A ^ (2 * H))) := by
    dsimp only [S]
    rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow hA.le h1pH.le,
      Real.mul_rpow hH0.le hL.le,
      show A ^ (2 + 2 * H) = A ^ 2 * A ^ (2 * H) by rw [Real.rpow_add hA, Real.rpow_two],
      show H ^ (2 + 2 * H) = H ^ 2 * H ^ (2 * H) by rw [Real.rpow_add hH0, Real.rpow_two],
      show (1 + H) ^ (2 + 2 * H) = (1 + H) * (1 + H) ^ (1 + 2 * H) by
        rw [fp_rpow_one_add h1pH, show 1 + 2 * H + 1 = 2 + 2 * H by ring]]
    field_simp [hD.ne', hH0.ne', h1pH.ne', hA.ne', hL.ne',
      (Real.rpow_pos_of_pos hA (2 * H)).ne', (Real.rpow_pos_of_pos hH0 (2 * H)).ne',
      (Real.rpow_pos_of_pos hL (2 + 2 * H)).ne', (Real.rpow_pos_of_pos h1pH (1 + 2 * H)).ne']
  rw [hcap] at hact1
  exact (show fpAreaAction D H A L ≤ _ from by
    rw [fpAreaAction_apply]
    exact mul_le_mul_of_nonneg_right (fpAreaSigma_le_areaCap hH0 hH1) (by positivity)).trans hact1

/-- **Global Variational Lower Bound Across All `T > 0`**: for `0 < D`, `0 < H < 1`, `0 < A`,
`0 < L`, **every** `T > 0`, and **every** `f : ScaledFbmRKHS D H` satisfying `L ≤ f T`,
`∀ t ∈ Set.Icc 0 T, 0 ≤ f t`, and `∫ t in 0..T, f t ≤ A`, we have
`fpAreaAction D H A L ≤ fbmAction D H f`. -/
theorem fpAreaAction_le_fbmAction_of_nonneg {D H A L T : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hA : 0 < A) (hL : 0 < L) (hT : 0 < T)
    {f : ScaledFbmRKHS D H} (hfT : L ≤ f T) (hf_nn : ∀ t ∈ Icc 0 T, 0 ≤ f t)
    (hfA : ∫ t in (0 : ℝ)..T, f t ≤ A) :
    fpAreaAction D H A L ≤ fbmAction D H f := by
  rcases le_total T (2 * A / L) with hshort | hge2
  · have hsq := RealInnerProductSpace.sq_norm_ge_of_le_inner (v := scaledFbmKer D H T) (f :=
    f) (c := L)
      (by simpa [scaledFbmKer_inner] using hfT) hL.le
    rw [norm_scaledFbmKer_sq D hH0.ne', abs_of_pos hT] at hsq
    have hact1 : L ^ 2 / (4 * D * T ^ (2 * H)) ≤ fbmAction D H f := by
      rw [fbmAction_apply, show L ^ 2 / (4 * D * T ^ (2 * H)) =
        (1 / 2 : ℝ) * (L ^ 2 / (2 * D * T ^ (2 * H))) by ring]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hact2 : L ^ 2 / (4 * D * (2 * A / L) ^ (2 * H)) ≤ L ^ 2 / (4 * D * T ^ (2 * H)) :=
      div_le_div_of_nonneg_left (sq_nonneg L)
        (mul_pos (mul_pos (by norm_num) hD) (Real.rpow_pos_of_pos hT _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hshort (by positivity)) (by positivity))
    have hact3 : L ^ 2 / (4 * D * (2 * A / L) ^ (2 * H)) =
        (1 / (2 : ℝ) ^ (2 + 2 * H)) * (L ^ (2 + 2 * H) / (D * A ^ (2 * H))) := by
      rw [Real.div_rpow (by positivity) hL.le, Real.mul_rpow zero_le_two hA.le,
        Real.rpow_add two_pos, Real.rpow_two, Real.rpow_add hL, Real.rpow_two]
      field_simp [hD.ne', (Real.rpow_pos_of_pos two_pos (2 * H)).ne',
        (Real.rpow_pos_of_pos hA (2 * H)).ne', (Real.rpow_pos_of_pos hL (2 * H)).ne']; ring
    have hsig_le : fpAreaSigma H ≤ 1 / (2 : ℝ) ^ (2 + 2 * H) := by
      rw [fpAreaSigma_apply]; split_ifs with hle
      · have h1p : (1 + H) ^ (1 + 2 * H) = (1 + H) * (1 + H) ^ (2 * H) := by
          rw [fp_rpow_one_add (by linarith : 0 < 1 + H), show 2 * H + 1 = 1 + 2 * H by ring]
        have hden : 1 ≤ (1 - H ^ 2) * (1 + H) ^ (2 * H) := by
          rw [show (1 - H ^ 2) * (1 + H) ^ (2 * H) = (1 - H) * (1 + H) ^ (1 + 2 * H) by
            rw [h1p]; ring]
          exact one_le_one_sub_mul_one_add_rpow hH0.le hle
        exact div_le_div_of_nonneg_left zero_le_one (Real.rpow_pos_of_pos two_pos _)
          (by rw [mul_assoc]; exact le_mul_of_one_le_right (Real.rpow_nonneg zero_le_two _) hden)
      · push Not at hle
        have h2H_le := two_mul_twoH_rpow_le hle.le hH1.le
        rw [Real.mul_rpow zero_le_two hH0.le] at h2H_le
        have h2pow : (2 : ℝ) ^ (2 + 2 * H) = 4 * (2 : ℝ) ^ (2 * H) := by
          rw [Real.rpow_add two_pos, Real.rpow_two]; ring
        rw [h2pow, div_le_div_iff₀ (mul_pos two_pos (Real.rpow_pos_of_pos (by linarith) _))
          (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)), one_mul]
        linarith
    have hact_le : fpAreaAction D H A L ≤ L ^ 2 / (4 * D * (2 * A / L) ^ (2 * H)) := by
      rw [fpAreaAction_apply, hact3]
      exact mul_le_mul_of_nonneg_right hsig_le (by positivity)
    exact (hact_le.trans hact2).trans hact1
  · rcases le_or_gt T (A * (1 + H) / (H * L)) with hmid | hlong
    · let y : ℝ := T * L / A
      have hy_lo : 2 ≤ y := by
        dsimp only [y]; rw [le_div_iff₀ hA]; linarith [(div_le_iff₀ hL).mp hge2]
      have hy_hi : y ≤ (1 + H) / H := by
        dsimp only [y]; rw [div_le_div_iff₀ hA hH0]
        linarith [(le_div_iff₀ (mul_pos hH0 hL)).mp hmid]
      have hdim : fpAreaFixedTAction D H A L (y * A / L) = (L ^ (2 + 2 * H) / (D * A ^ (2 * H))) *
          ((2 * (1 + H) - 2 * (1 + H) * y + y ^ 2) / (2 * (1 - H) * y ^ (2 + 2 * H))) := by
        rw [fpAreaFixedTAction_apply, Real.div_rpow (by positivity) hL.le,
          Real.mul_rpow (by linarith : 0 ≤ y) hA.le,
          show A ^ (2 + 2 * H) = A ^ 2 * A ^ (2 * H) by rw [Real.rpow_add hA, Real.rpow_two]]
        field_simp [hD.ne', (sub_pos.mpr hH1).ne', hA.ne', hL.ne',
          (Real.rpow_pos_of_pos (by linarith : 0 < y) (2 + 2 * H)).ne',
          (Real.rpow_pos_of_pos hA (2 * H)).ne', (Real.rpow_pos_of_pos hL (2 + 2 * H)).ne']
      refine le_trans ?_ (fpAreaFixedTAction_le_fbmAction_of_le hD hH0 hH1 hA hL hge2 hfT hfA)
      rw [show T = y * A / L by dsimp only [y]; field_simp [hA.ne', hL.ne'],
        hdim, fpAreaAction_apply, mul_comm (fpAreaSigma H)]
      exact mul_le_mul_of_nonneg_left (fpAreaSigma_le_dimlessAction hH0 hH1 hy_lo hy_hi)
        (by positivity)
    · set S : ℝ := A * (1 + H) / (H * L)
      have hS : 0 < S := by positivity
      let g : ScaledFbmRKHS D H := -(scaledFbmRevIso D H hH0.ne' T f)
      have hf_cont : Continuous f := continuous_of_mem_scaledFbmRKHS hH0 f
      have hint_sub : ∫ s in (0 : ℝ)..S, f (T - s) ≤ A := by
        rw [show ∫ s in (0 : ℝ)..S, f (T - s) = ∫ u in (T - S)..T, f u by
          rw [intervalIntegral.integral_comp_sub_left (fun u ↦ f u) T, sub_zero]]
        exact (intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦
            hf_nn u ⟨hu.1.le, hu.2⟩))
          hf_cont.continuousOn.intervalIntegrable).trans hfA
      have hg_int : A / H ≤ ∫ s in (0 : ℝ)..S, g s := by
        rw [show ∫ s in (0 : ℝ)..S, g s = ∫ s in (0 : ℝ)..S, (f T - f (T - s)) from
            intervalIntegral.integral_congr fun s _ ↦ by
              simp only [g, RKHS.coe_neg, Pi.neg_apply, scaledFbmRevIso_apply]; ring,
          intervalIntegral.integral_sub (f := fun _ : ℝ ↦ f T) (g := fun s : ℝ ↦ f (T - s))
            intervalIntegrable_const
            ((hf_cont.comp (continuous_const.sub continuous_id)).continuousOn.intervalIntegrable),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        have hSL : S * L - A = A / H := by dsimp only [S]; field_simp [hH0.ne', hL.ne']; ring
        have hSfT : S * L ≤ S * f T := mul_le_mul_of_nonneg_left hfT hS.le
        linarith
      rw [← show fbmAction D H g = fbmAction D H f by simp [g, fbmAction_apply]]
      exact fpAreaAction_le_fbmAction_of_area_cap hD hH0 hH1 hA hL hg_int

end GlobalVariationalLowerBound

/-! ### Small-Area `A → 0⁺` Schilder LDP for First-Passage Area -/

section SchilderFirstPassageArea

private lemma ge_of_forall_lt_of_continuous {h : ℝ → ℝ} (hh : Continuous h) {τ c : ℝ}
    (hτ : 0 < τ) (hge : ∀ s ∈ Ioo 0 τ, c ≤ h s) : c ≤ h τ := by
  have ht : Tendsto (fun n : ℕ ↦ τ - τ / ((n : ℝ) + 2)) atTop (𝓝 τ) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := τ)).sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  exact ge_of_tendsto (hh.continuousAt.tendsto.comp ht) (.of_forall fun n ↦ hge _
    ⟨sub_pos.mpr (div_lt_self hτ (by linarith [Nat.cast_nonneg (α := ℝ) n])),
     by linarith [div_pos hτ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]⟩)

private lemma integral_one_add_projIcc_eq {B τ : ℝ} (hB : 0 ≤ B) (hτ0 : 0 ≤ τ) (hτB : τ ≤ B)
    (y : C(Icc (0 : ℝ) B, ℝ)) (f : ℝ → ℝ) (hf : ∀ s : Icc (0 : ℝ) B, f s.1 = y s) :
    ∫ s in (0 : ℝ)..τ, (1 + f s) = ∫ s in (0 : ℝ)..τ, (1 + y (Set.projIcc 0 B hB s)) :=
  intervalIntegral.integral_congr fun s hs ↦ by
    have hmem : s ∈ Icc (0 : ℝ) B :=
      ⟨(Set.uIcc_of_le hτ0 ▸ hs).1, (Set.uIcc_of_le hτ0 ▸ hs).2.trans hτB⟩
    rw [Set.projIcc_of_mem hB hmem, hf ⟨s, hmem⟩]

private lemma continuous_fpIntegralPair {B : ℝ} (hB : 0 ≤ B) :
    Continuous (fun p : C(Icc (0 : ℝ) B, ℝ) × Icc (0 : ℝ) B ↦
      ∫ s in (0 : ℝ)..p.2.1, (1 + p.1 (Set.projIcc 0 B hB s))) := by
  rw [continuous_iff_continuousAt]; rintro ⟨y₀, τ₀⟩; rw [Metric.continuousAt_iff]; intro ε hε
  let M : ℝ := 1 + ‖y₀‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (min (ε / (2 * (B + 1))) (ε / (2 * M)))
  refine ⟨δ, lt_min zero_lt_one (lt_min (div_pos hε (by linarith)) (div_pos hε (by positivity))),
    fun ⟨y, τ⟩ hdist ↦ ?_⟩
  have hy_dist : ‖y - y₀‖ < δ := by simpa [dist_eq_norm] using (le_max_left _ _).trans_lt hdist
  have hτ_dist : |τ.1 - τ₀.1| < δ := by
    simpa [Subtype.dist_eq, Real.dist_eq] using (le_max_right _ _).trans_lt hdist
  have hi (w : C(Icc (0 : ℝ) B, ℝ)) (a b : ℝ) :
      IntervalIntegrable (fun s : ℝ ↦ 1 + w (Set.projIcc 0 B hB s)) volume a b :=
    (continuous_const.add (w.continuous.comp continuous_projIcc)).continuousOn.intervalIntegrable
  have hsplit : (∫ s in (0 : ℝ)..τ.1, (1 + y (Set.projIcc 0 B hB s))) -
        (∫ s in (0 : ℝ)..τ₀.1, (1 + y₀ (Set.projIcc 0 B hB s))) =
      (∫ s in (0 : ℝ)..τ₀.1, (y (Set.projIcc 0 B hB s) - y₀ (Set.projIcc 0 B hB s))) -
        (∫ s in τ.1..τ₀.1, (1 + y (Set.projIcc 0 B hB s))) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hi y 0 τ.1) (hi y τ.1 τ₀.1)
    have hsub := intervalIntegral.integral_sub ((hi y 0 τ.1).trans (hi y τ.1 τ₀.1)) (hi y₀ 0 τ₀.1)
    have hcongr : ∫ s in (0 : ℝ)..τ₀.1,
        ((1 + y (Set.projIcc 0 B hB s)) - (1 + y₀ (Set.projIcc 0 B hB s))) =
        ∫ s in (0 : ℝ)..τ₀.1, (y (Set.projIcc 0 B hB s) - y₀ (Set.projIcc 0 B hB s)) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring
    linarith
  have hterm1 : |∫ s in (0 : ℝ)..τ₀.1, (y (Set.projIcc 0 B hB s) - y₀ (Set.projIcc 0 B hB s))| ≤
      ‖y - y₀‖ * τ₀.1 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ₀.1)
      (f := fun s ↦ y (Set.projIcc 0 B hB s) - y₀ (Set.projIcc 0 B hB s)) (C := ‖y - y₀‖)
      fun s _ ↦ by simpa [ContinuousMap.sub_apply] using (y - y₀).norm_coe_le_norm _
    rwa [Real.norm_eq_abs, sub_zero, abs_of_nonneg τ₀.2.1] at hle
  have hy_norm : ‖y‖ ≤ ‖y₀‖ + 1 :=
    (norm_le_norm_add_norm_sub' y y₀).trans (by linarith [hy_dist.trans_le (min_le_left _ _)])
  have hterm2 : |∫ s in τ.1..τ₀.1, (1 + y (Set.projIcc 0 B hB s))| ≤ M * |τ.1 - τ₀.1| := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := τ.1) (b := τ₀.1)
      (f := fun s ↦ 1 + y (Set.projIcc 0 B hB s)) (C := M) fun s _ ↦
        (norm_add_le _ _).trans (by
          rw [norm_one]; linarith [y.norm_coe_le_norm (Set.projIcc 0 B hB s)])
    rwa [Real.norm_eq_abs, abs_sub_comm] at hle
  have h1_lt : ‖y - y₀‖ * τ₀.1 < ε / 2 :=
    (mul_le_mul_of_nonneg_left (τ₀.2.2.trans (by linarith : B ≤ B + 1)) (norm_nonneg _)).trans_lt
      (by
        calc ‖y - y₀‖ * (B + 1) < (ε / (2 * (B + 1))) * (B + 1) :=
              mul_lt_mul_of_pos_right (hy_dist.trans_le ((min_le_right _ _).trans (min_le_left _
                _)))
                (by linarith)
          _ = ε / 2 := by field_simp [(by linarith : B + 1 ≠ 0)])
  have h2_lt : M * |τ.1 - τ₀.1| < ε / 2 := by
    calc M * |τ.1 - τ₀.1| < M * (ε / (2 * M)) :=
          mul_lt_mul_of_pos_left (hτ_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [Real.dist_eq, hsplit]; exact (abs_sub _ _).trans_lt (by linarith)

private lemma isClosed_fpHitSet {S B : ℝ} (hS : 0 < S) (hSB : S ≤ B) :
    IsClosed {y : C(Icc (0 : ℝ) B, ℝ) | ∃ τ : Icc (0 : ℝ) S,
      y ⟨τ.1, τ.2.1, τ.2.2.trans hSB⟩ ≤ -1 ∧
      (∀ s : Icc (0 : ℝ) B, s.1 < τ.1 → -1 ≤ y s) ∧
      ∫ u in (0 : ℝ)..τ.1, (1 + y (Set.projIcc 0 B (hS.le.trans hSB) u)) ≤ 1} := by
  have hB : 0 ≤ B := hS.le.trans hSB
  let incl : Icc (0 : ℝ) S → Icc (0 : ℝ) B := fun τ ↦ ⟨τ.1, τ.2.1, τ.2.2.trans hSB⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  let K : Set (C(Icc (0 : ℝ) B, ℝ) × Icc (0 : ℝ) S) :=
    {p | p.1 (incl p.2) ≤ -1} ∩ (⋂ s : Icc (0 : ℝ) B, ({p | p.2.1 ≤ s.1} ∪ {p | -1 ≤ p.1 s})) ∩
      {p | ∫ u in (0 : ℝ)..p.2.1, (1 + p.1 (Set.projIcc 0 B hB u)) ≤ 1}
  have hK : IsClosed K :=
    ((isClosed_le (continuous_eval.comp (continuous_fst.prodMk (hincl.comp continuous_snd)))
        continuous_const).inter
      (isClosed_iInter fun s ↦ (isClosed_le (continuous_subtype_val.comp continuous_snd)
        continuous_const).union (isClosed_le continuous_const
          ((continuous_eval_const s).comp continuous_fst)))).inter
      (isClosed_le ((continuous_fpIntegralPair hB).comp
        (continuous_fst.prodMk (hincl.comp continuous_snd))) continuous_const)
  convert isClosedMap_fst_of_compactSpace K hK using 1; ext y
  simp only [Set.mem_ofPred_eq, mem_image, Prod.exists, exists_and_right, exists_eq_right, K,
    mem_inter_iff, mem_iInter, mem_union]
  refine exists_congr fun τ ↦ ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun s ↦ ?_⟩, h3⟩,
    fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun s hs ↦ ?_, h3⟩⟩
  · exact (le_or_gt τ.1 s.1).imp_right (h2 s)
  · exact (h2 s).elim (fun hle ↦ absurd hs (not_lt_of_ge hle)) id

private lemma isClosed_fpLongSet {S B : ℝ} (hS : 0 ≤ S) (hSB : S ≤ B) :
    IsClosed {y : C(Icc (0 : ℝ) B, ℝ) |
      ∫ u in (0 : ℝ)..S, (1 + y (Set.projIcc 0 B (hS.trans hSB) u)) ≤ 1} :=
  isClosed_le ((continuous_fpIntegralPair (hS.trans hSB)).comp
    (continuous_id.prodMk (continuous_const (y := (⟨S, hS, hSB⟩ : Icc (0 : ℝ) B)))))
    continuous_const

private lemma fp_integral_rescale {L A τ : ℝ} (hL : 0 < L) (Xω : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..((A / L) * τ), (L + Xω t) =
      A * ∫ s in (0 : ℝ)..τ, (1 + (1 / L) * Xω ((A / L) * s)) := by
  have h1 := intervalIntegral.mul_integral_comp_mul_left (f := fun t ↦ L + Xω t)
    (a := 0) (b := τ) (c := A / L)
  rw [mul_zero] at h1
  rw [← h1, show ∫ s in (0 : ℝ)..τ, (L + Xω ((A / L) * s)) =
      L * ∫ s in (0 : ℝ)..τ, (1 + (1 / L) * Xω ((A / L) * s)) by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by field_simp [hL.ne'],
    ← mul_assoc, div_mul_cancel₀ _ hL.ne']

private lemma tendsto_fp_eval_zero_limit {g : ℝ → ℝ} (hg : Continuous g) {τ : ℝ} (hτ : 0 < τ)
    (hopen : ∀ s ∈ Ioo (0 : ℝ) τ, 0 < 1 + g s) : 0 ≤ 1 + g 0 := by
  have ht : Tendsto (fun n : ℕ ↦ τ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  exact ge_of_tendsto ((continuous_const.add hg).continuousAt.tendsto.comp ht) (.of_forall fun n ↦
    (hopen _ ⟨div_pos hτ (by positivity),
      div_lt_self hτ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩).le)

private lemma prob_preimage_restrictToIcc_eq_of_isTwoSidedFBM {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {D₁ D₂ H a b : ℝ} (hab : a < b) (hD_eq : D₁ = D₂)
    {U V : ℝ → Ω → ℝ} (hU : ProbabilityTheory.IsScaledTwoSidedFBM D₁ H U P)
    (hV : ProbabilityTheory.IsScaledTwoSidedFBM D₂ H V P)
    (hU_cont : ∀ ω, Continuous (U · ω)) (hV_cont : ∀ ω, Continuous (V · ω))
    {K : Set C(Icc a b, ℝ)} (hK : MeasurableSet K) :
    P ((fun ω ↦ restrictToIcc a b (U · ω) (hU_cont ω)) ⁻¹' K) =
      P ((fun ω ↦ restrictToIcc a b (V · ω) (hV_cont ω)) ⁻¹' K) := by
  subst hD_eq
  have hmap := map_restrictToIcc_eq_of_isGaussianProcess hab
    hU.isGaussianProcess hU.integral_eval hU.covariance_eval hU_cont
    hV.isGaussianProcess hV.integral_eval hV.covariance_eval hV_cont
  have hae_meas : ∀ {W : ℝ → Ω → ℝ}, ProbabilityTheory.IsScaledTwoSidedFBM D₁ H W P →
      (hW_cont : ∀ ω, Continuous (W · ω)) →
      AEMeasurable (fun ω ↦ restrictToIcc a b (W · ω) (hW_cont ω)) P := by
    intro W hW hW_cont; classical
    let Y : ℚ → Ω → ℝ := fun q ↦ (hW.aemeasurable (q : ℝ)).mk (W (q : ℝ))
    choose Nq hNq_sub hNq_meas hNq_zero using fun q : ℚ ↦
      exists_measurable_superset_of_null (ae_iff.mp (hW.aemeasurable (q : ℝ)).ae_eq_mk)
    let N : Set Ω := ⋃ q : ℚ, Nq q
    let W' : ℝ → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else W t ω
    have hW'_cont : ∀ ω, Continuous (W' · ω) := fun ω ↦ by
      by_cases hω : ω ∈ N
      · simpa [W', hω] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
      · simpa [W', hω] using hW_cont ω
    have hW'_meas : ∀ t, Measurable (W' t) := fun t ↦ by
      choose q hq using fun n : ℕ ↦
        Rat.denseRange_cast.exists_dist_lt t (one_div_pos.mpr (Nat.cast_add_one_pos n))
      have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (g := fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) (fun _ ↦ dist_nonneg)
          (fun n ↦ by rw [dist_comm]; exact (hq n).le) ?_
        simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
      refine measurable_of_tendsto_metrizable (f := fun n ω ↦ if ω ∈ N then 0 else Y (q n) ω)
        (fun n ↦ Measurable.ite (MeasurableSet.iUnion hNq_meas) measurable_const
          (hW.aemeasurable (q n : ℝ)).measurable_mk)
        (tendsto_pi_nhds.mpr fun ω ↦ ?_)
      by_cases hω : ω ∈ N
      · simp [W', hω]
      · have heq : ∀ n : ℕ, (if ω ∈ N then 0 else Y (q n) ω) = W (q n : ℝ) ω := fun n ↦ by
          rw [ite_eq_right hω]; by_contra hne
          exact hω (Set.mem_iUnion.mpr ⟨q n, hNq_sub (q n) (Ne.symm hne)⟩)
        simp_rw [heq, W', ite_eq_right hω]; exact (hW_cont ω).continuousAt.tendsto.comp hq_lim
    refine ⟨fun ω ↦ restrictToIcc a b (W' · ω) (hW'_cont ω),
      measurable_restrictToIcc_process hW'_meas hW'_cont a b, ?_⟩
    filter_upwards [compl_mem_ae_iff.mpr (measure_iUnion_null hNq_zero)] with ω hω
    ext t; simp only [restrictToIcc_apply, W']; rw [ite_eq_right hω]
  rw [← Measure.map_apply_of_aemeasurable (hae_meas hU hU_cont) hK,
    ← Measure.map_apply_of_aemeasurable (hae_meas hV hV_cont) hK, hmap]

private lemma fp_ball_implies_first_passage {D H η B : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hη_pos : 0 < η)
    (hτ_lt_B : fpOptimalTime H (1 - η) (1 + η) < B) (hη_half : η < 1 / 2)
    {g : ℝ → ℝ} (hg_cont : Continuous g) :
    let A' := 1 - η; let L' := 1 + η; let τ_star := fpOptimalTime H A' L'
    let f₀ : ScaledFbmRKHS D H :=
      scaledFbmRevIso D H hH0.ne' τ_star (fpAreaFixedTOptimalPath D H A' L' τ_star)
    let y₀ : C(Icc (0 : ℝ) B, ℝ) := restrictToIcc 0 B f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
    restrictToIcc 0 B g hg_cont ∈ Metric.ball y₀ (η / 2) →
      ∃ τ > 0, τ ≤ τ_star ∧ (∀ s ∈ Ioo 0 τ, 0 < 1 + g s) ∧ 1 + g τ = 0 ∧
        ∫ s in (0 : ℝ)..τ, (1 + g s) ≤ 1 := by
  intro A' L' τ_star f₀ y₀ hball
  have hA'_pos : 0 < A' := by dsimp only [A']; linarith
  have hL'_pos : 0 < L' := by dsimp only [L']; linarith
  have hτ_pos : 0 < τ_star := fpOptimalTime_pos hH0 hA'_pos hL'_pos
  have hdist (s : Icc (0 : ℝ) B) : |g s.1 - f₀ s.1| < η / 2 :=
    (show |g s.1 - f₀ s.1| ≤ ‖restrictToIcc 0 B g hg_cont - y₀‖ from by
        simpa [Real.norm_eq_abs, ContinuousMap.sub_apply, restrictToIcc_apply, y₀] using
          (restrictToIcc 0 B g hg_cont - y₀).norm_coe_le_norm s).trans_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hball)
  have hf₀_apply (s : ℝ) : f₀ s = fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s) - L' := by
    dsimp only [f₀]; rw [scaledFbmRevIso_apply, fpAreaFixedTOptimalPath_T hD hH0 hH1 A' L' hτ_pos]
  have hgτ_neg : 1 + g τ_star < 0 := by
    have h := hdist ⟨τ_star, hτ_pos.le, hτ_lt_B.le⟩
    rw [hf₀_apply, sub_self, fpAreaFixedTOptimalPath_zero D hH0.ne', zero_sub] at h
    dsimp only [L'] at h; linarith [(abs_lt.mp h).2]
  let Zset : Set ℝ := {s ∈ Icc (0 : ℝ) τ_star | 1 + g s ≤ 0}
  have hZ_closed : IsClosed Zset :=
    isClosed_Icc.inter (isClosed_le (continuous_const.add hg_cont) continuous_const)
  have hZ_bdd : BddBelow Zset := ⟨0, fun _ hs ↦ hs.1.1⟩
  let τ : ℝ := sInf Zset
  have hτ_mem : τ ∈ Zset := hZ_closed.csInf_mem ⟨τ_star, ⟨hτ_pos.le, le_rfl⟩, hgτ_neg.le⟩ hZ_bdd
  have hτ_gt0 : 0 < τ := hτ_mem.1.1.lt_of_ne' fun h0 ↦ by
    have h := hdist ⟨0, le_rfl, (hτ_pos.trans hτ_lt_B).le⟩
    rw [scaledFbmRKHS_apply_zero hH0.ne' f₀, sub_zero] at h
    rw [h0] at hτ_mem; linarith [(abs_lt.mp h).1, hτ_mem.2]
  have hτ_le : τ ≤ τ_star := hτ_mem.1.2
  have hopen : ∀ s ∈ Ioo (0 : ℝ) τ, 0 < 1 + g s := fun s hs ↦ by
    by_contra hle; push Not at hle
    exact absurd (csInf_le hZ_bdd ⟨⟨hs.1.le, hs.2.le.trans hτ_le⟩, hle⟩) (not_le_of_gt hs.2)
  have hzero : 1 + g τ = 0 := le_antisymm hτ_mem.2
    (ge_of_forall_lt_of_continuous (continuous_const.add hg_cont) hτ_gt0 fun s hs ↦ (hopen s hs).le)
  have hcont_rev : Continuous fun s : ℝ ↦ fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s) :=
    (continuous_of_mem_scaledFbmRKHS hH0 _).comp (continuous_const.sub continuous_id)
  have h1 : ∫ s in (0 : ℝ)..τ, (1 + g s) ≤
      ∫ s in (0 : ℝ)..τ, fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s) :=
    intervalIntegral.integral_mono_on hτ_gt0.le
      (continuous_const.add hg_cont).continuousOn.intervalIntegrable
      hcont_rev.continuousOn.intervalIntegrable fun s hs ↦ by
        have hd := (abs_lt.mp (hdist ⟨s, hs.1, (hs.2.trans hτ_le).trans hτ_lt_B.le⟩)).2
        rw [hf₀_apply] at hd; dsimp only [L'] at hd; linarith
  have h2 : ∫ s in (0 : ℝ)..τ, fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s) ≤ A' := by
    have hfull : ∫ s in (0 : ℝ)..τ_star, fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s) =
      A' := by
      rw [intervalIntegral.integral_comp_sub_left
          (fun u ↦ fpAreaFixedTOptimalPath D H A' L' τ_star u) τ_star, sub_self, sub_zero,
        fpAreaFixedTOptimalPath_area hD hH0 hH1 A' L' hτ_pos]
    calc ∫ s in (0 : ℝ)..τ, fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s)
        ≤ ∫ s in (0 : ℝ)..τ_star, fpAreaFixedTOptimalPath D H A' L' τ_star (τ_star - s) :=
          intervalIntegral.integral_mono_interval le_rfl hτ_gt0.le hτ_le
            ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun s hs ↦
              hs.2.eq_or_lt.elim
                (fun h ↦ by simp [h, fpAreaFixedTOptimalPath_zero D hH0.ne'])
                fun hlt ↦ (fpAreaOptimalPath_pos_on_Ioo hD hH0 hH1 hA'_pos hL'_pos
                  ⟨sub_pos.mpr hlt, by linarith [hs.1]⟩).1.le))
            hcont_rev.continuousOn.intervalIntegrable
      _ = A' := hfull
  exact ⟨τ, hτ_gt0, hτ_le, hopen, hzero, h1.trans (le_trans h2 (by dsimp only [A']; linarith))⟩

private lemma fp_rev_optimalPath_mem_range {D H A' L' τ_star B : ℝ}
    [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H ≤ 1) (hτ : 0 < τ_star) (hτB : τ_star ≤ B) :
    scaledFbmRevIso D H hH0.ne' τ_star (fpAreaFixedTOptimalPath D H A' L' τ_star) ∈
      LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 B).toLinearMap := by
  let R := LinearMap.range (fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 B).toLinearMap
  have hkerT : scaledFbmKer D H τ_star ∈ R :=
    scaledFbmKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 B ⟨hτ.le, hτB⟩
  have harea_mem : scaledFbmAreaKer D H 0 τ_star ∈ R :=
    scaledFbmAreaKer_mem_range_fbmKernelRKHSOnToFbmRKHS D H hD.le hH0 hH1 0 B
      ⟨le_rfl, hτ.le.trans hτB⟩ ⟨hτ.le, hτB⟩
  have hrev_area : scaledFbmRevIso D H hH0.ne' τ_star (scaledFbmAreaKer D H 0 τ_star) =
      scaledFbmAreaKer D H 0 τ_star - τ_star • scaledFbmKer D H τ_star := by
    ext s
    rw [scaledFbmRevIso_apply, RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply,
      smul_eq_mul,
      scaledFbmAreaKer_apply hH0, scaledFbmAreaKer_apply hH0, scaledFbmAreaKer_apply hH0,
        scaledFbmKer_apply]
    have hchg : ∫ u in (0 : ℝ)..τ_star, scaledTwoSidedFbmCov D H (τ_star - s) u =
        ∫ u in (0 : ℝ)..τ_star, scaledTwoSidedFbmCov D H (τ_star - s) (τ_star - u) := by
      rw [intervalIntegral.integral_comp_sub_left
        (fun u ↦ scaledTwoSidedFbmCov D H (τ_star - s) u) τ_star, sub_self, sub_zero]
    have hcov_rev (u : ℝ) : scaledTwoSidedFbmCov D H (τ_star - s) (τ_star - u) =
        scaledTwoSidedFbmCov D H s u - scaledTwoSidedFbmCov D H s τ_star -
          scaledTwoSidedFbmCov D H u τ_star +
          scaledTwoSidedFbmCov D H τ_star τ_star := by
      simp only [scaledTwoSidedFbmCov_apply, sub_self, abs_zero,
        Real.zero_rpow (mul_ne_zero two_ne_zero hH0.ne'),
        show (τ_star - u) - (τ_star - s) = s - u by ring,
        abs_sub_comm s u, abs_sub_comm τ_star s, abs_sub_comm τ_star u]; ring
    have hi1 : IntervalIntegrable (fun u ↦ scaledTwoSidedFbmCov D H s u) volume 0 τ_star :=
      ((continuous_scaledTwoSidedFbmCov D hH0).comp
        (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
    have hi2 : IntervalIntegrable (fun u ↦ scaledTwoSidedFbmCov D H u τ_star) volume 0 τ_star :=
      ((continuous_scaledTwoSidedFbmCov D hH0).comp
        (continuous_id.prodMk continuous_const)).continuousOn.intervalIntegrable
    have hint_uT :
        ∫ u in (0 : ℝ)..τ_star, scaledTwoSidedFbmCov D H u τ_star = D * τ_star ^ (2 * H + 1) := by
      have h := inner_scaledFbmAreaKer_scaledFbmKer (D := D) (H := H) hH0 hτ.le
      rw [inner_scaledFbmAreaKer_left hH0] at h; simpa only [scaledFbmKer_apply] using h
    rw [hchg, intervalIntegral.integral_congr fun u _ ↦ scaledTwoSidedFbmCov_symm D H τ_star u]
    simp_rw [hcov_rev]
    rw [intervalIntegral.integral_add ((hi1.sub intervalIntegrable_const).sub hi2)
        intervalIntegrable_const,
      intervalIntegral.integral_sub (hi1.sub intervalIntegrable_const) hi2,
      intervalIntegral.integral_sub hi1 intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul,
      sub_zero, hint_uT, scaledTwoSidedFbmCov_self D hH0.ne', abs_of_pos hτ,
      show τ_star * (2 * D * τ_star ^ (2 * H)) = 2 * D * (τ_star * τ_star ^ (2 * H)) by ring,
      fp_rpow_one_add hτ]; ring
  have hrev_ker : scaledFbmRevIso D H hH0.ne' τ_star (scaledFbmKer D H τ_star) =
    -(scaledFbmKer D H τ_star) := by
    rw [scaledFbmRevIso_scaledFbmKer, sub_self, scaledFbmKer_zero D hH0.ne', zero_sub]
  rw [fpAreaFixedTOptimalPath_def, map_add, map_smul, map_smul, hrev_area, hrev_ker]
  exact R.add_mem (R.smul_mem _ (R.sub_mem harea_mem (R.smul_mem _ hkerT)))
    (R.smul_mem _ (R.neg_mem hkerT))

private lemma fp_closed_rate_bound {D H : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) :
    let S := (1 + H) / H; let B := S + 1; let S_star := fpAreaSigma H / D
    ∀ y ∈ ({y : C(Icc (0 : ℝ) B, ℝ) | ∃ τ : Icc (0 : ℝ) S,
        y ⟨τ.1, τ.2.1, τ.2.2.trans (by dsimp only [B]; linarith)⟩ ≤ -1 ∧
        (∀ s : Icc (0 : ℝ) B, s.1 < τ.1 → -1 ≤ y s) ∧
        ∫ u in (0 : ℝ)..τ.1, (1 + y (Set.projIcc 0 B (by dsimp only [B, S]; positivity) u)) ≤ 1} ∪
      {y : C(Icc (0 : ℝ) B, ℝ) |
        ∫ u in (0 : ℝ)..S, (1 + y (Set.projIcc 0 B (by dsimp only [B, S]; positivity) u)) ≤ 1}),
      ENNReal.ofReal S_star ≤ schilderRate (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1.le)
        (continuous_scaledTwoSidedFbmCov D hH0) 0 B y := by
  intro S B S_star y hy
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hSB : S ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := hS_pos.trans_le hSB
  refine schilderRate_ge_of_fbmAction_le D H hD.le hH0 hH1.le 0 B y S_star fun f hf ↦ ?_
  have hf_cont : Continuous f := continuous_of_mem_scaledFbmRKHS hH0 f
  rcases hy with ⟨τ, hτ_le, hτ_ge, hτ_int⟩ | hy2
  · have hf_τ : f τ.1 ≤ -1 := (hf ⟨τ.1, τ.2.1, τ.2.2.trans hSB⟩).symm ▸ hτ_le
    have hτ_pos : 0 < τ.1 := τ.2.1.lt_of_ne' fun h0 ↦ by
      rw [h0, scaledFbmRKHS_apply_zero hH0.ne' f] at hf_τ; linarith
    have hf_τ_ge : -1 ≤ f τ.1 :=
      ge_of_forall_lt_of_continuous hf_cont hτ_pos fun s hs ↦ by
        have hsB : s ∈ Icc (0 : ℝ) B := ⟨hs.1.le, hs.2.le.trans (τ.2.2.trans hSB)⟩
        exact (hf ⟨s, hsB⟩).symm ▸ hτ_ge ⟨s, hsB⟩ hs.2
    have hf_τ_eq : f τ.1 = -1 := le_antisymm hf_τ hf_τ_ge
    let g : ScaledFbmRKHS D H := scaledFbmRevIso D H hH0.ne' τ.1 f
    have hg_int : ∫ u in (0 : ℝ)..τ.1, g u ≤ 1 := by
      rw [show ∫ u in (0 : ℝ)..τ.1, g u = ∫ u in (0 : ℝ)..τ.1, (1 + f (τ.1 - u)) from
          intervalIntegral.integral_congr fun u _ ↦ by rw [scaledFbmRevIso_apply, hf_τ_eq]; ring,
        intervalIntegral.integral_comp_sub_left (fun s ↦ 1 + f s) τ.1, sub_self, sub_zero,
        integral_one_add_projIcc_eq hB_pos.le τ.2.1 (τ.2.2.trans hSB) y f hf]
      exact hτ_int
    have hact := fpAreaAction_le_fbmAction_of_nonneg hD hH0 hH1 zero_lt_one zero_lt_one hτ_pos
      (by rw [scaledFbmRevIso_apply, sub_self, scaledFbmRKHS_apply_zero hH0.ne' f,
        hf_τ_eq]; linarith)
      (fun u hu ↦ by
        rw [scaledFbmRevIso_apply, hf_τ_eq]
        rcases hu.1.eq_or_lt with rfl | hu_pos
        · simp [hf_τ_eq]
        · have hmem : τ.1 - u ∈ Icc (0 : ℝ) B :=
            ⟨by linarith [hu.2], (by linarith : τ.1 - u ≤ τ.1).trans (τ.2.2.trans hSB)⟩
          linarith [(hf ⟨τ.1 - u, hmem⟩).symm ▸ hτ_ge ⟨τ.1 - u, hmem⟩ (by linarith)]) hg_int
    simpa [S_star, g, fbmAction_fbmRevIso, div_eq_mul_inv] using hact
  · have hadd : ∫ u in (0 : ℝ)..S, (1 + f u) = S + ∫ u in (0 : ℝ)..S, f u := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
          hf_cont.continuousOn.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
    have hcongr := integral_one_add_projIcc_eq hB_pos.le hS_pos.le hSB y f hf
    have hS_sub : S - 1 = 1 / H := by dsimp only [S]; field_simp [hH0.ne']; ring
    have hle1 : S + ∫ u in (0 : ℝ)..S, f u ≤ 1 := by rw [← hadd, hcongr]; exact hy2
    have hcap : (1 : ℝ) / H ≤ ∫ u in (0 : ℝ)..S, (-f) u := by
      simp only [RKHS.coe_neg, Pi.neg_apply]
      rw [intervalIntegral.integral_neg, ← hS_sub]; linarith
    have hact := fpAreaAction_le_fbmAction_of_area_cap hD hH0 hH1 zero_lt_one zero_lt_one (g := -f)
      (by simpa only [S, div_one, one_div, one_mul, mul_one] using hcap)
    simpa [S_star, div_eq_mul_inv, fbmAction_apply] using hact

private lemma exists_fpOpenBall_witness {D H : ℝ} [Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef]
    (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) {δ : ℝ} (hδ : 0 < δ) :
    let S := (1 + H) / H; let B := S + 1; let S_star := fpAreaSigma H / D
    ∃ (G : Set C(Icc (0 : ℝ) B, ℝ)), IsOpen G ∧
      (∀ (g : ℝ → ℝ) (hg : Continuous g), restrictToIcc 0 B g hg ∈ G →
        ∃ τ > 0, τ ≤ S ∧ (∀ s ∈ Ioo 0 τ, 0 < 1 + g s) ∧ 1 + g τ = 0 ∧
          ∫ s in (0 : ℝ)..τ, (1 + g s) ≤ 1) ∧
      (∃ y ∈ G, schilderRate (scaledTwoSidedFbmCov D H)
        (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1.le)
        (continuous_scaledTwoSidedFbmCov D hH0) 0 B y ≤ ENNReal.ofReal (S_star + δ)) := by
  intro S B S_star
  have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hSB : S ≤ B := by dsimp only [B]; linarith
  have hTstar_le_S : fpOptimalTime H 1 1 ≤ S := by
    rw [fpOptimalTime_apply]; split_ifs
    · dsimp only [S]; rw [le_div_iff₀ hH0]; nlinarith
    · dsimp only [S]; simp
  have hcont_eta : ContinuousAt (fun η : ℝ ↦ fpAreaAction D H (1 - η) (1 + η)) 0 := by
    simp only [fpAreaAction_apply]
    exact continuousAt_const.mul
      (((continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))).div
        (continuousAt_const.mul
          ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))))
        (by simp [hD.ne']))
  have hval0 : fpAreaAction D H (1 - (0 : ℝ)) (1 + (0 : ℝ)) = S_star := by
    simp [fpAreaAction_apply, S_star, div_eq_mul_inv]
  have hlt0 : fpAreaAction D H (1 - (0 : ℝ)) (1 + (0 : ℝ)) < S_star + δ := by
    rw [hval0]; linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp
    (hcont_eta.tendsto.eventually (Iio_mem_nhds hlt0))
  let η : ℝ := min (r / 2) (1 / 4)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (by norm_num)
  have hη_lt_half : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hη_act : fpAreaAction D H (1 - η) (1 + η) < S_star + δ := hr_sub (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos))
  set A' : ℝ := 1 - η; set L' : ℝ := 1 + η
  have hA'_pos : 0 < A' := by dsimp only [A']; linarith
  have hL'_pos : 0 < L' := by dsimp only [L']; linarith
  set τ_star : ℝ := fpOptimalTime H A' L'
  have hτ_pos : 0 < τ_star := fpOptimalTime_pos hH0 hA'_pos hL'_pos
  have hτ_lt_S : τ_star < S := by
    have hscale : τ_star = fpOptimalTime H 1 1 * (A' / L') := by
      dsimp only [τ_star]; rw [fpOptimalTime_apply, fpOptimalTime_apply]; split_ifs <;> ring_nf
    exact (hscale ▸ mul_lt_of_lt_one_right (fpOptimalTime_pos hH0 zero_lt_one zero_lt_one)
      ((div_lt_one hL'_pos).mpr (by dsimp only [A', L']; linarith))).trans_le hTstar_le_S
  let f₀ : ScaledFbmRKHS D H :=
    scaledFbmRevIso D H hH0.ne' τ_star (fpAreaFixedTOptimalPath D H A' L' τ_star)
  let y₀ : C(Icc (0 : ℝ) B, ℝ) := restrictToIcc 0 B f₀ (continuous_of_mem_scaledFbmRKHS hH0 f₀)
  refine ⟨Metric.ball y₀ (η / 2), Metric.isOpen_ball, fun g hg hmem ↦ ?_,
    y₀, Metric.mem_ball_self (half_pos hη_pos), ?_⟩
  · obtain ⟨τ, hτ0, hτle, hopen, hzero, harea⟩ :=
      fp_ball_implies_first_passage hD hH0 hH1 hη_pos (hτ_lt_S.trans_le hSB) hη_lt_half hg hmem
    exact ⟨τ, hτ0, hτle.trans hτ_lt_S.le, hopen, hzero, harea⟩
  · rw [schilderRate_restrictToIcc_eq_of_mem_range D H hD.le hH0 hH1.le 0 B
        (fp_rev_optimalPath_mem_range hD hH0 hH1.le hτ_pos (hτ_lt_S.le.trans hSB)),
      fbmAction_fbmRevIso, fbmAction_fpAreaFixedTOptimalPath hD hH0 hH1 A' L' hτ_pos,
      fpAreaFixedTAction_fpOptimalTime_eq_fpAreaAction hD hH0 hH1 hA'_pos hL'_pos]
    exact ENNReal.ofReal_le_ofReal hη_act.le

/-- **Small-Area `A → 0⁺` Schilder Large-Deviation Principle for the First-Passage Area**
(`arXiv:2204.01112v1`, Sec. 4.3, Eq. (`\ref{SA}`)): for `0 < D`, `0 < H < 1`, `0 < L`, and any
everywhere-continuous two-sided fractional Brownian motion `X` under `P`,
`A ^ (2 * H) * log P(∃ T > 0, (∀ t ∈ (0, T), 0 < L + X t) ∧ L + X T = 0 ∧ ∫_0^T (L + X t) dt ≤ A)
  → -(fpAreaSigma H * L ^ (2 + 2 * H) / D)` as `A → 0⁺`. -/
theorem tendsto_firstPassageArea_small_A {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {D H L : ℝ} (hD : 0 < D) (hH0 : 0 < H) (hH1 : H < 1) (hL : 0 < L)
    {X : ℝ → Ω → ℝ} (hX : ProbabilityTheory.IsScaledTwoSidedFBM D H X P)
    (hX_cont : ∀ ω, Continuous (X · ω)) :
    Tendsto (fun A : ℝ ↦ A ^ (2 * H) * Real.log (P.real
        {ω | ∃ T > 0, (∀ t ∈ Ioo 0 T, 0 < L + X t ω) ∧ L + X T ω = 0 ∧
          ∫ t in (0 : ℝ)..T, (L + X t ω) ≤ A}))
      (𝓝[>] 0) (𝓝 (-(fpAreaSigma H * L ^ (2 + 2 * H) / D))) := by
  have : Fact (scaledTwoSidedFbmOpKernel D H).PosSemidef :=
    ⟨posSemidef_scaledTwoSidedFbmOpKernel hD.le hH0 hH1.le⟩
  have hP : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let S : ℝ := (1 + H) / H; let B : ℝ := S + 1; let S_star : ℝ := fpAreaSigma H / D
  have hS_pos : 0 < S := by positivity
  have hSB : S ≤ B := by dsimp only [B]; linarith
  have hB_pos : 0 < B := by linarith
  have hS_star_pos : 0 < S_star := div_pos (fpAreaSigma_pos hH0 hH1) hD
  let F₁ : Set C(Icc (0 : ℝ) B, ℝ) :=
    {y | ∃ τ : Icc (0 : ℝ) S, y ⟨τ.1, τ.2.1, τ.2.2.trans hSB⟩ ≤ -1 ∧
      (∀ s : Icc (0 : ℝ) B, s.1 < τ.1 → -1 ≤ y s) ∧
      ∫ u in (0 : ℝ)..τ.1, (1 + y (Set.projIcc 0 B hB_pos.le u)) ≤ 1}
  let F₂ : Set C(Icc (0 : ℝ) B, ℝ) :=
    {y | ∫ u in (0 : ℝ)..S, (1 + y (Set.projIcc 0 B hB_pos.le u)) ≤ 1}
  let F : Set C(Icc (0 : ℝ) B, ℝ) := F₁ ∪ F₂
  have hF_closed : IsClosed F :=
    (isClosed_fpHitSet hS_pos hSB).union (isClosed_fpLongSet hS_pos.le hSB)
  have hF_rate : ∀ y ∈ F, ENNReal.ofReal S_star ≤ schilderRate (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1.le)
      (continuous_scaledTwoSidedFbmCov D hH0) 0 B y :=
    fp_closed_rate_bound hD hH0 hH1
  choose Gn hGn_open hGn_fp hGn_rate using fun n : ℕ ↦
    exists_fpOpenBall_witness hD hH0 hH1 (one_div_pos.mpr (Nat.cast_add_one_pos n))
  let G_all : Set C(Icc (0 : ℝ) B, ℝ) := ⋃ n : ℕ, Gn n
  have hG_all_open : IsOpen G_all := isOpen_iUnion hGn_open
  have hG_all_fp : ∀ (g : ℝ → ℝ) (hg : Continuous g), restrictToIcc 0 B g hg ∈ G_all →
      ∃ τ > 0, τ ≤ S ∧ (∀ s ∈ Ioo 0 τ, 0 < 1 + g s) ∧ 1 + g τ = 0 ∧
        ∫ s in (0 : ℝ)..τ, (1 + g s) ≤ 1 := fun g hg hmem ↦ by
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem; exact hGn_fp n g hg hn
  have hG_sub_F : G_all ⊆ F := fun y hy ↦ by
    let g : ℝ → ℝ := fun s ↦ y (Set.projIcc 0 B hB_pos.le s)
    have hg_cont : Continuous g := y.continuous.comp continuous_projIcc
    have hg_eq : restrictToIcc 0 B g hg_cont = y := by
      ext s; simp [g, restrictToIcc_apply, Set.projIcc_of_mem hB_pos.le s.2]
    obtain ⟨τ, hτ0, hτS, hopen, hzero, harea⟩ := hG_all_fp g hg_cont (hg_eq.symm ▸ hy)
    refine Or.inl ⟨⟨τ, hτ0.le, hτS⟩, ?_, fun s hs ↦ ?_, harea⟩
    · have h1 : g τ = y ⟨τ, hτ0.le, hτS.trans hSB⟩ := by
        simp [g, Set.projIcc_of_mem hB_pos.le ⟨hτ0.le, hτS.trans hSB⟩]
      linarith
    · have h1 : g s.1 = y s := by simp [g, Set.projIcc_of_mem hB_pos.le s.2]
      rcases s.2.1.eq_or_lt with h0 | hs_pos
      · rw [← h1, ← h0]; linarith [tendsto_fp_eval_zero_limit hg_cont hτ0 hopen]
      · linarith [hopen s.1 ⟨hs_pos, hs⟩]
  have hG_witness : ∀ δ > 0, ∃ y ∈ G_all, schilderRate (scaledTwoSidedFbmCov D H)
      (isCovarianceKernel_scaledTwoSidedFbmCov hD.le hH0 hH1.le)
        (continuous_scaledTwoSidedFbmCov D hH0) 0 B y ≤
      ENNReal.ofReal (S_star + δ) := fun δ hδ ↦ by
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    obtain ⟨y, hy_mem, hy_rate⟩ := hGn_rate n
    exact ⟨y, Set.mem_iUnion.mpr ⟨n, hy_mem⟩,
      hy_rate.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  let Z : ℝ → Ω → C(Icc (0 : ℝ) B, ℝ) := fun ε ω ↦ √ε • restrictToIcc 0 B (X · ω) (hX_cont ω)
  let eps : ℝ → ℝ := fun A ↦ A ^ (2 * H) / L ^ (2 + 2 * H)
  have heps_lim : Tendsto eps (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [eps, Real.zero_rpow (by positivity : 2 * H ≠ 0), zero_div] using
        (((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * H)).continuousAt
            (x := (0 : ℝ)).tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).div_const
          (L ^ (2 + 2 * H)),
     by filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
        exact div_pos (Real.rpow_pos_of_pos hA _) (Real.rpow_pos_of_pos hL _)⟩
  have hLpow_pos : 0 < L ^ (2 + 2 * H) := Real.rpow_pos_of_pos hL _
  have hcomp_lim : ∀ (E_Z : Set C(Icc (0 : ℝ) B, ℝ)),
      Tendsto (fun ε : ℝ ↦ ε * Real.log (P.real (Z ε ⁻¹' E_Z))) (𝓝[>] 0) (𝓝 (-S_star)) →
      Tendsto (fun A : ℝ ↦ A ^ (2 * H) * Real.log (P.real (Z (eps A) ⁻¹' E_Z)))
        (𝓝[>] 0) (𝓝 (-(fpAreaSigma H * L ^ (2 + 2 * H) / D))) := fun E_Z hlim ↦ by
    have h1 := (hlim.comp heps_lim).const_mul (L ^ (2 + 2 * H))
    rw [show L ^ (2 + 2 * H) * (-S_star) = -(fpAreaSigma H * L ^ (2 + 2 * H) / D) by
      dsimp only [S_star]; ring] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with A _
    dsimp only [Function.comp_apply, eps]; field_simp [hLpow_pos.ne']
  have hlim_G_A := hcomp_lim G_all (tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1.le hX
    hX_cont hB_pos (fun ε ↦ Z ε ⁻¹' G_all) S_star hS_star_pos.le F hF_closed
    (Eventually.of_forall fun _ _ h ↦ hG_sub_F h) hF_rate
    fun δ hδ ↦ ⟨G_all, hG_all_open, Eventually.of_forall fun _ _ h ↦ h, hG_witness δ hδ⟩)
  have hlim_F_A := hcomp_lim F (tendsto_real_mul_log_prob_of_sandwich hD.le hH0 hH1.le hX hX_cont
    hB_pos (fun ε ↦ Z ε ⁻¹' F) S_star hS_star_pos.le F hF_closed
    (Eventually.of_forall fun _ _ h ↦ h) hF_rate
    fun δ hδ ↦ ⟨G_all, hG_all_open, Eventually.of_forall fun _ _ h ↦ hG_sub_F h, hG_witness δ hδ⟩)
  let E_A : ℝ → Set Ω := fun A ↦ {ω | ∃ T > 0, (∀ t ∈ Ioo 0 T, 0 < L + X t ω) ∧
    L + X T ω = 0 ∧ ∫ t in (0 : ℝ)..T, (L + X t ω) ≤ A}
  have hprob_sandwich : ∀ A : ℝ, 0 < A →
      P.real (Z (eps A) ⁻¹' G_all) ≤ P.real (E_A A) ∧
      P.real (E_A A) ≤ P.real (Z (eps A) ⁻¹' F) := fun A hA ↦ by
    let U : ℝ → Ω → ℝ := fun s ω ↦ (1 / L) * X ((A / L) * s) ω
    let V : ℝ → Ω → ℝ := fun s ω ↦ √(eps A) * X s ω
    have hU_cont : ∀ ω, Continuous (U · ω) := fun ω ↦
      continuous_const.mul ((hX_cont ω).comp (continuous_const.mul continuous_id))
    have hV_cont : ∀ ω, Continuous (V · ω) := fun ω ↦ continuous_const.mul (hX_cont ω)
    have hU_fbm : ProbabilityTheory.IsScaledTwoSidedFBM ((1 / L) ^ 2 * ((A / L) ^ (2 * H) * D)) H
      U P :=
      isTwoSidedFBM_scale_space (isTwoSidedFBM_scale_time hX (div_pos hA hL)) (1 / L)
    have hV_fbm : ProbabilityTheory.IsScaledTwoSidedFBM ((√(eps A)) ^ 2 * D) H V P :=
      isTwoSidedFBM_scale_space hX (√(eps A))
    have hZV_eq : ∀ ω, restrictToIcc 0 B (V · ω) (hV_cont ω) = Z (eps A) ω := fun ω ↦ by
      ext s; simp [V, Z, restrictToIcc_apply, ContinuousMap.smul_apply, smul_eq_mul]
    have hvar_eq : (1 / L) ^ 2 * ((A / L) ^ (2 * H) * D) = (√(eps A)) ^ 2 * D := by
      dsimp only [eps]
      rw [Real.sq_sqrt (by positivity), Real.div_rpow hA.le hL.le, Real.rpow_add hL, Real.rpow_two]
      field_simp [hL.ne', (Real.rpow_pos_of_pos hL (2 * H)).ne']
    have hlaw (K : Set C(Icc (0 : ℝ) B, ℝ)) (hK : MeasurableSet K) :
        P ((fun ω ↦ restrictToIcc 0 B (U · ω) (hU_cont ω)) ⁻¹' K) = P (Z (eps A) ⁻¹' K) := by
      simpa only [hZV_eq] using prob_preimage_restrictToIcc_eq_of_isTwoSidedFBM hB_pos
        hvar_eq hU_fbm hV_fbm hU_cont hV_cont hK
    have hG_sub_E : (fun ω ↦ restrictToIcc 0 B (U · ω) (hU_cont ω)) ⁻¹' G_all ⊆ E_A A := by
      intro ω hω
      obtain ⟨τ, hτ0, _, hopen, hzero, harea⟩ := hG_all_fp (U · ω) (hU_cont ω) hω
      refine ⟨(A / L) * τ, mul_pos (div_pos hA hL) hτ0, fun t ht ↦ ?_, ?_, ?_⟩
      · have hpos := hopen (t / (A / L)) ⟨div_pos ht.1 (div_pos hA hL),
          (div_lt_iff₀ (div_pos hA hL)).mpr (by linarith [ht.2])⟩
        dsimp only [U] at hpos; rw [mul_div_cancel₀ _ (div_pos hA hL).ne'] at hpos
        have hmul := mul_lt_mul_of_pos_left hpos hL
        have : L * (1 + 1 / L * X t ω) = L + X t ω := by field_simp [hL.ne']
        linarith
      · dsimp only [U] at hzero
        have : L * (1 + 1 / L * X ((A / L) * τ) ω) = L + X ((A / L) * τ) ω := by field_simp [hL.ne']
        linarith [congrArg (L * ·) hzero]
      · rw [fp_integral_rescale hL (X · ω)]; nlinarith
    have hE_sub_F : E_A A ⊆ (fun ω ↦ restrictToIcc 0 B (U · ω) (hU_cont ω)) ⁻¹' F := by
      intro ω ⟨T, hT0, hopen, hzero, harea⟩
      let τ : ℝ := T / (A / L)
      have hτ0 : 0 < τ := div_pos hT0 (div_pos hA hL)
      have hT_eq : (A / L) * τ = T := mul_div_cancel₀ T (div_pos hA hL).ne'
      have hU_open : ∀ s ∈ Ioo (0 : ℝ) τ, 0 < 1 + U s ω := fun s hs ↦ by
        have hpos := hopen _ ⟨mul_pos (div_pos hA hL) hs.1,
          by rw [← hT_eq]; exact mul_lt_mul_of_pos_left hs.2 (div_pos hA hL)⟩
        dsimp only [U]; rw [show 1 + 1 / L * X ((A / L) * s) ω =
          (L + X ((A / L) * s) ω) / L by field_simp [hL.ne']]
        exact div_pos hpos hL
      have hU_zero : 1 + U τ ω = 0 := by
        dsimp only [U]; rw [hT_eq, show 1 + 1 / L * X T ω = (L + X T ω) / L by field_simp [hL.ne'],
          hzero, zero_div]
      have hU_area : ∫ s in (0 : ℝ)..τ, (1 + U s ω) ≤ 1 := by
        have hchg := fp_integral_rescale hL (X · ω) (A := A) (τ := τ)
        rw [hT_eq] at hchg; rw [hchg] at harea; nlinarith
      change restrictToIcc 0 B (U · ω) (hU_cont ω) ∈ F₁ ∪ F₂
      rcases le_or_gt τ S with hτS | hτS
      · refine Or.inl ⟨⟨τ, hτ0.le, hτS⟩, ?_, fun s hs ↦ ?_, ?_⟩
        · rw [restrictToIcc_apply]; linarith
        · rw [restrictToIcc_apply]
          rcases s.2.1.eq_or_lt with h0 | hs_pos
          · rw [← h0]; linarith [tendsto_fp_eval_zero_limit (hU_cont ω) hτ0 hU_open]
          · linarith [hU_open s.1 ⟨hs_pos, hs⟩]
        · rw [← integral_one_add_projIcc_eq hB_pos.le hτ0.le (hτS.trans hSB)
            (restrictToIcc 0 B (U · ω) (hU_cont ω)) (U · ω) fun _ ↦ rfl]
          exact hU_area
      · right; change ∫ u in (0 : ℝ)..S,
          (1 + (restrictToIcc 0 B (U · ω) (hU_cont ω)) (Set.projIcc 0 B hB_pos.le u)) ≤ 1
        rw [← integral_one_add_projIcc_eq hB_pos.le hS_pos.le hSB
          (restrictToIcc 0 B (U · ω) (hU_cont ω)) (U · ω) fun _ ↦ rfl]
        exact (intervalIntegral.integral_mono_interval le_rfl hS_pos.le hτS.le
          ((ae_restrict_iff' measurableSet_Ioc).mpr (.of_forall fun u hu ↦
            hu.2.eq_or_lt.elim (fun h ↦ h ▸ hU_zero.ge) fun h ↦ (hU_open u ⟨hu.1, h⟩).le))
          (continuous_const.add (hU_cont ω)).continuousOn.intervalIntegrable).trans hU_area
    exact ⟨by rw [Measure.real, Measure.real, ← hlaw G_all hG_all_open.measurableSet];
              exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hG_sub_E),
           by rw [Measure.real, Measure.real, ← hlaw F hF_closed.measurableSet];
              exact ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hE_sub_F)⟩
  have hneg : -(fpAreaSigma H * L ^ (2 + 2 * H) / D) < 0 :=
    neg_lt_zero.mpr (div_pos (mul_pos (fpAreaSigma_pos hH0 hH1) hLpow_pos) hD)
  have hpos_ev : ∀ᶠ A : ℝ in 𝓝[>] 0, 0 < P.real (Z (eps A) ⁻¹' G_all) :=
    (hlim_G_A.eventually (Iio_mem_nhds hneg)).mono fun A hlt ↦
      lt_of_le_of_ne measureReal_nonneg fun h0 ↦ by
        rw [← h0, Real.log_zero, mul_zero] at hlt; exact lt_irrefl 0 hlt
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_G_A hlim_F_A
    (by filter_upwards [self_mem_nhdsWithin, hpos_ev] with A (hA : 0 < A) hpos_G
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos_G (hprob_sandwich A hA).1)
          (Real.rpow_nonneg hA.le _))
    (by filter_upwards [self_mem_nhdsWithin, hpos_ev] with A (hA : 0 < A) hpos_G
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log (hpos_G.trans_le (hprob_sandwich A hA).1) (hprob_sandwich A hA).2)
          (Real.rpow_nonneg hA.le _))

end SchilderFirstPassageArea

end Papers.arxiv_2204_01112
