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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2206_03133.CharacteristicRoots

import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.StarConvex
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Rectangular Contour Residue Expansion for Integrated Laplace Transforms

Formalization of the rectangular contour Mellin-Bromwich residue expansion for integrated Laplace
transforms of functions satisfying `s * h(s) * \hat{F}(s) = H(s)` with entire numerator `H`,
used in Sections 7 and 9 of Niko Sauer,
*"Epidemics: towards understanding undulation and decay"*, `arXiv:2206.03133v1`, in Lean with
standard Lean axioms.

## Main declarations

* `hasSum_primitive_of_entire_numerator`: rectangular contour residue series expansion for the
  primitive `F(t)` associated with an entire numerator `H : ℂ → ℂ` and characteristic
  quasipolynomial `charQuasiPoly b c`.

## Source correspondence

* Sections 7 and 9 (Mellin-Bromwich rectangular contour residue limit):
  `hasSum_primitive_of_entire_numerator`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2206_03133

/-! ### Simple-Pole Residues and Half-Plane Decay -/

private lemma residue_div_of_hasDerivAt {N D : ℂ → ℂ} {s₀ d : ℂ}
    (hN_diff : DifferentiableAt ℂ N s₀)
    (hN_mero : MeromorphicAt N s₀)
    (hD_mero : AnalyticAt ℂ D s₀)
    (hD_zero : D s₀ = 0)
    (hD_deriv : HasDerivAt D d s₀)
    (hd : d ≠ 0) :
    TauCeti.Contour.residue (fun s ↦ N s / D s) s₀ = N s₀ / d := by
  have hmero : MeromorphicAt (fun s ↦ N s / D s) s₀ := hN_mero.div hD_mero.meromorphicAt
  refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero ?_
  have hslope : Tendsto (fun s ↦ (D s - D s₀) / (s - s₀)) (𝓝[≠] s₀) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hD_deriv).congr fun s ↦ by rw [slope_def_field]
  have hinv : Tendsto (fun s ↦ ((D s - D s₀) / (s - s₀))⁻¹) (𝓝[≠] s₀) (𝓝 d⁻¹) :=
    hslope.inv₀ hd
  have hN_tend : Tendsto N (𝓝[≠] s₀) (𝓝 (N s₀)) :=
    hN_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine (hN_tend.mul hinv).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ s₀)
  have hsub : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
  rw [hD_zero, sub_zero, inv_div]
  field_simp [hsub]

private lemma meromorphicAt_div_entire {N D : ℂ → ℂ}
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) (s : ℂ) :
    MeromorphicAt (fun z ↦ N z / D z) s :=
  (hN.analyticAt s).meromorphicAt.div (hD.analyticAt s).meromorphicAt

private lemma hasHalfPlaneDecay_div_mul_charQuasiPoly {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    {C_R : ℝ} (_hC_R : 0 ≤ C_R) (hH_right : ∀ s : ℂ, 0 ≤ s.re → ‖H s‖ ≤ C_R) :
    _root_.HasHalfPlaneDecay (max (maxAbscissa b c) 0 + 1) 0
      (fun s ↦ H s / (s * charQuasiPoly b c s)) := by
  refine ⟨fun s hs ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩
  · have hs_gt : max (maxAbscissa b c) 0 + 1 < s.re := hs
    have hs_ne : s ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hs_gt
      linarith [le_max_right (maxAbscissa b c) 0]
    have hh_ne : charQuasiPoly b c s ≠ 0 := fun h ↦ by
      have hle := charQuasiPoly_root_re_le_maxAbscissa hc h
      linarith [le_max_left (maxAbscissa b c) 0]
    exact ((hH_diff s).div (differentiableAt_id.mul (differentiable_charQuasiPoly b c s))
      (mul_ne_zero hs_ne hh_ne)).differentiableWithinAt
  · have hσ₁_gt : maxAbscissa b c < σ₁ := by
      linarith [le_max_left (maxAbscissa b c) 0]
    have hσ₁_pos : 1 < σ₁ := by
      linarith [le_max_right (maxAbscissa b c) 0]
    set u_M := maxShiftParam (c * Real.exp b)
    have hB_pos : 0 < c * Real.exp b := mul_pos hc (Real.exp_pos b)
    have hu_M : (c * Real.exp b) * Real.exp (-u_M) = u_M := maxShiftParam_eq hB_pos
    have hxM_eq : c * Real.exp (-maxAbscissa b c) = maxAbscissa b c + b := by
      rw [maxAbscissa_apply]
      calc c * Real.exp (-(u_M - b))
          = (c * Real.exp b) * Real.exp (-u_M) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ = u_M := hu_M
        _ = u_M - b + b := by ring
    set δ := σ₁ + b - c * Real.exp (-σ₁)
    have hδ_pos : 0 < δ := by
      have hexp_lt : Real.exp (-σ₁) < Real.exp (-maxAbscissa b c) :=
        Real.exp_lt_exp.mpr (by linarith)
      have hmul_lt : c * Real.exp (-σ₁) < c * Real.exp (-maxAbscissa b c) :=
        mul_lt_mul_of_pos_left hexp_lt hc
      dsimp only [δ]
      linarith [hxM_eq]
    set R₀ := 2 * (|b| + c * Real.exp (-σ₁))
    have hR₀_nn : 0 ≤ R₀ := by positivity
    set κ := min (1 / 4 : ℝ) (δ / (1 + R₀))
    have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
    refine ⟨2 * C_R / κ, by positivity, fun z hz ↦ ?_⟩
    have hz_nonneg : 0 ≤ z.re := by linarith
    have hz_norm_ge : σ₁ ≤ ‖z‖ := hz.trans (Complex.re_le_norm z)
    have hz_inv : ‖z‖⁻¹ ≤ 2 / (1 + ‖z‖) := by
      have h1z : (1 : ℝ) + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) (by positivity)]
      linarith
    have hh_low : κ * (1 + ‖z‖) ≤ ‖charQuasiPoly b c z‖ := by
      have hexp_re : ‖(c : ℂ) * Complex.exp (-z)‖ ≤ c * Real.exp (-σ₁) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.norm_exp,
          Complex.neg_re]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
      rcases le_total R₀ ‖z‖ with hbig | hsmall
      · have htri : ‖z‖ - (|b| + c * Real.exp (-σ₁)) ≤ ‖charQuasiPoly b c z‖ := by
          have h1 : ‖z‖ ≤ ‖charQuasiPoly b c z‖ + ‖(b : ℂ) + (c : ℂ) * Complex.exp (-z)‖ := by
            have hdecomp :
                z = charQuasiPoly b c z + (-((b : ℂ) + (c : ℂ) * Complex.exp (-z))) := by
              rw [charQuasiPoly_apply]; ring
            calc ‖z‖
                = ‖charQuasiPoly b c z + (-((b : ℂ) + (c : ℂ) * Complex.exp (-z)))‖ := by
                  conv_lhs => rw [hdecomp]
              _ ≤ ‖charQuasiPoly b c z‖ + ‖-((b : ℂ) + (c : ℂ) * Complex.exp (-z))‖ :=
                  norm_add_le _ _
              _ = ‖charQuasiPoly b c z‖ + ‖(b : ℂ) + (c : ℂ) * Complex.exp (-z)‖ := by
                  rw [norm_neg]
          have h2 : ‖(b : ℂ) + (c : ℂ) * Complex.exp (-z)‖ ≤ |b| + c * Real.exp (-σ₁) :=
            (norm_add_le _ _).trans (by simpa [Complex.norm_real, Real.norm_eq_abs] using hexp_re)
          linarith
        have hhalf : ‖z‖ / 2 ≤ ‖z‖ - (|b| + c * Real.exp (-σ₁)) := by
          dsimp only [R₀] at hbig; linarith
        have h14 : (1 / 4 : ℝ) * (1 + ‖z‖) ≤ ‖z‖ / 2 := by linarith
        calc κ * (1 + ‖z‖) ≤ (1 / 4 : ℝ) * (1 + ‖z‖) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ ≤ ‖z‖ / 2 := h14
          _ ≤ ‖charQuasiPoly b c z‖ := hhalf.trans htri
      · have hre_ge : δ ≤ ‖charQuasiPoly b c z‖ := by
          have hcos : -1 ≤ Real.cos z.im := Real.neg_one_le_cos z.im
          have hexp_pos : 0 ≤ c * Real.exp (-z.re) := mul_nonneg hc.le (Real.exp_pos _).le
          have hre_calc : (charQuasiPoly b c z).re =
              z.re + b + c * Real.exp (-z.re) * Real.cos z.im := by
            simp [charQuasiPoly_apply, Complex.exp_re]; ring
          have hre_bound : δ ≤ (charQuasiPoly b c z).re := by
            have hcos_mul : -c * Real.exp (-z.re) ≤ c * Real.exp (-z.re) * Real.cos z.im := by
              nlinarith
            have hexp_le : c * Real.exp (-z.re) ≤ c * Real.exp (-σ₁) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hc.le
            dsimp only [δ]
            linarith
          exact hre_bound.trans (Complex.re_le_norm _)
        calc κ * (1 + ‖z‖)
            ≤ (δ / (1 + R₀)) * (1 + ‖z‖) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ ≤ (δ / (1 + R₀)) * (1 + R₀) := by gcongr
          _ = δ := div_mul_cancel₀ δ (by positivity)
          _ ≤ ‖charQuasiPoly b c z‖ := hre_ge
    have hh_inv : ‖charQuasiPoly b c z‖⁻¹ ≤ (κ * (1 + ‖z‖))⁻¹ :=
      inv_anti₀ (by positivity) hh_low
    rw [norm_div, norm_mul, div_eq_mul_inv, mul_inv]
    calc ‖H z‖ * (‖z‖⁻¹ * ‖charQuasiPoly b c z‖⁻¹)
        ≤ C_R * ((2 / (1 + ‖z‖)) * (κ * (1 + ‖z‖))⁻¹) := by
          gcongr
          exact hH_right z hz_nonneg
      _ = (2 * C_R / κ) / (1 + ‖z‖) ^ 2 := by
          have h1z : (1 + ‖z‖) ≠ 0 := by positivity
          field_simp [κ, hκ_pos.ne', h1z]

/-! ### Rectangular Contour Edge Bounds and Residue Identity -/

private lemma norm_charQuasiPoly_left_edge {b c X Y x y : ℝ} (hc : 0 < c) (hX_nn : 0 ≤ X)
    (hX1 : 2 * Real.log (8 / c) ≤ X)
    (hX2 : Real.log ((4 / c) * (|b| + Y + 1)) ≤ X)
    (hx : x ≤ -X) (hy : |y| ≤ Y) :
    (c / 2) * Real.exp (-x) ≤ ‖charQuasiPoly b c ((x : ℂ) + (y : ℂ) * Complex.I)‖ := by
  set u := -x
  have hXu : X ≤ u := by dsimp only [u]; linarith
  have hu_nn : 0 ≤ u := hX_nn.trans hXu
  have hu2 : 2 * Real.log (8 / c) ≤ u := hX1.trans hXu
  have hu3 : Real.log ((4 / c) * (|b| + Y + 1)) ≤ u := hX2.trans hXu
  have hexp_half : 8 / c ≤ Real.exp (u / 2) := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    linarith
  have hlin_half : u / 2 + 1 ≤ Real.exp (u / 2) := by
    linarith [Real.add_one_le_exp (u / 2)]
  have hq1 : u < (c / 4) * Real.exp u := by
    have hsplit : Real.exp u = Real.exp (u / 2) * Real.exp (u / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    calc u < (c / 4) * ((8 / c) * (u / 2 + 1)) := by
            have heq : (c / 4) * ((8 / c) * (u / 2 + 1)) = u + 2 := by
              field_simp [hc.ne']; ring
            linarith
      _ ≤ (c / 4) * (Real.exp (u / 2) * Real.exp (u / 2)) := by
            gcongr
  have hq2 : |b| + Y + 1 ≤ (c / 4) * Real.exp u := by
    have hpos : 0 < (4 / c) * (|b| + Y + 1) := by
      have h1 : 0 ≤ |b| := abs_nonneg b
      have h2 : 0 ≤ Y := (abs_nonneg y).trans hy
      positivity
    have hexp_u : (4 / c) * (|b| + Y + 1) ≤ Real.exp u :=
      (Real.log_le_iff_le_exp hpos).1 hu3
    calc |b| + Y + 1 = (c / 4) * ((4 / c) * (|b| + Y + 1)) := by field_simp [hc.ne']
      _ ≤ (c / 4) * Real.exp u := by gcongr
  have hsum : u + |b| + |y| < (c / 2) * Real.exp u := by linarith
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have htri : ‖(c : ℂ) * Complex.exp (-z)‖ ≤ ‖charQuasiPoly b c z‖ + ‖z + (b : ℂ)‖ := by
    have h_eq : (c : ℂ) * Complex.exp (-z) = charQuasiPoly b c z + (-(z + (b : ℂ))) := by
      rw [charQuasiPoly_apply]; ring
    rw [h_eq]
    exact (norm_add_le _ _).trans_eq (by rw [norm_neg])
  have hexp_z : ‖(c : ℂ) * Complex.exp (-z)‖ = c * Real.exp u := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.norm_exp]
    simp [z, u]
  have hzb : ‖z + (b : ℂ)‖ ≤ u + |b| + |y| := by
    have h1 : ‖z + (b : ℂ)‖ ≤ ‖((x + b : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := by
      simpa [z, add_assoc, add_comm, add_left_comm] using
        norm_add_le ((x + b : ℝ) : ℂ) ((y : ℂ) * Complex.I)
    have h2 : ‖((x + b : ℝ) : ℂ)‖ ≤ u + |b| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hxu_abs : |x| = u := abs_of_nonpos (by linarith)
      calc |x + b| ≤ |x| + |b| := abs_add_le x b
        _ = u + |b| := by rw [hxu_abs]
    have h3 : ‖(y : ℂ) * Complex.I‖ = |y| := by simp [Complex.norm_real]
    linarith
  linarith

private lemma norm_charQuasiPoly_horiz_edge (b c x : ℝ) (N : ℕ) (sgn : ℝ) (hsgn : |sgn| = 1) :
    (2 * (N : ℝ) + 1) * Real.pi ≤
      ‖charQuasiPoly b c
        ((x : ℂ) + ((sgn * ((2 * (N : ℝ) + 1) * Real.pi) : ℝ) : ℂ) * Complex.I)‖ := by
  set Y := (2 * (N : ℝ) + 1) * Real.pi
  have hY_pos : 0 < Y := by positivity
  have hsinY : Real.sin Y = 0 := by
    rw [show Y = Real.pi + (N : ℝ) * (2 * Real.pi) by dsimp only [Y]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  have hsin_s : Real.sin (sgn * Y) = 0 := by
    rcases abs_eq zero_le_one |>.1 hsgn with rfl | rfl <;> simp [hsinY]
  set z : ℂ := (x : ℂ) + ((sgn * Y : ℝ) : ℂ) * Complex.I
  have him : |(charQuasiPoly b c z).im| = Y := by
    have him_eq : (charQuasiPoly b c z).im =
        sgn * Y - c * Real.exp (-x) * Real.sin (sgn * Y) := by
      simp [z, charQuasiPoly_apply, Complex.exp_im]; ring
    rw [him_eq, hsin_s, mul_zero, sub_zero, abs_mul, hsgn, one_mul, abs_of_pos hY_pos]
  exact him ▸ Complex.abs_im_le_norm (charQuasiPoly b c z)

private lemma differentiable_charNum {t : ℝ} {H : ℂ → ℂ} (hH : Differentiable ℂ H) :
    Differentiable ℂ (fun s ↦ Complex.exp (s * (t : ℂ)) * H s) :=
  (differentiable_id.mul_const (t : ℂ)).cexp.mul hH

private lemma differentiable_charDen (b c : ℝ) :
    Differentiable ℂ (fun s ↦ s * charQuasiPoly b c s) :=
  differentiable_id.mul (differentiable_charQuasiPoly b c)

private lemma residue_at_nonzero_charQuasiPoly_root {b c t : ℝ} (hB : 1 < c * Real.exp b)
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H) {s₀ : ℂ} (hs₀_ne : s₀ ≠ 0)
    (hs₀_zero : charQuasiPoly b c s₀ = 0) :
    TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s)) s₀ =
      Complex.exp (s₀ * (t : ℂ)) * H s₀ / (s₀ * (1 + (b : ℂ) + s₀)) := by
  have hN_diff := differentiable_charNum (t := t) hH_diff
  have hD_diff := differentiable_charDen b c
  have hDs_deriv : HasDerivAt (fun s ↦ s * charQuasiPoly b c s)
      (s₀ * (1 + (b : ℂ) + s₀)) s₀ := by
    have hd : HasDerivAt (fun s ↦ s * charQuasiPoly b c s)
        (1 * charQuasiPoly b c s₀ + s₀ * (1 + (b : ℂ) + s₀)) s₀ :=
      (hasDerivAt_id s₀).mul (hasDerivAt_charQuasiPoly_of_eq_zero hs₀_zero)
    exact hd.congr_deriv (by rw [hs₀_zero]; ring)
  have hderiv_ne : 1 + (b : ℂ) + s₀ ≠ 0 := by
    rw [← deriv_charQuasiPoly_eq_of_eq_zero hs₀_zero]
    exact charQuasiPoly_simple_roots hB hs₀_zero
  exact residue_div_of_hasDerivAt (hN_diff s₀) (hN_diff.analyticAt s₀).meromorphicAt
    (hD_diff.analyticAt s₀) (by rw [hs₀_zero, mul_zero]) hDs_deriv (mul_ne_zero hs₀_ne hderiv_ne)

private lemma residue_at_zero_charQuasiPoly {b c t : ℝ} (hb : 0 < b) (hc : 0 < c)
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H) :
    TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s)) 0 =
      H 0 / ((b : ℂ) + (c : ℂ)) := by
  have hN_diff := differentiable_charNum (t := t) hH_diff
  have hD_diff := differentiable_charDen b c
  have hD0_deriv : HasDerivAt (fun s ↦ s * charQuasiPoly b c s) ((b : ℂ) + (c : ℂ)) 0 := by
    have hd : HasDerivAt (fun s ↦ s * charQuasiPoly b c s)
        (1 * charQuasiPoly b c 0 + 0 * (1 - (c : ℂ) * Complex.exp (-0))) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul (hasDerivAt_charQuasiPoly b c 0)
    exact hd.congr_deriv (by simp [charQuasiPoly_apply])
  have hbc_ne : (b : ℂ) + (c : ℂ) ≠ 0 := by exact_mod_cast (add_pos hb hc).ne'
  have hr := residue_div_of_hasDerivAt (hN_diff 0) (hN_diff.analyticAt 0).meromorphicAt
    (hD_diff.analyticAt 0) (by rw [zero_mul]) hD0_deriv hbc_ne
  simpa using hr

private lemma residue_at_charRoot_charQuasiPoly {b c t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H) (k : ℕ) :
    TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s))
        (charRoot b c k) =
      Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
        (charRoot b c k * (1 + (b : ℂ) + charRoot b c k)) := by
  set sk := charRoot b c k
  have hsk_im : 0 < sk.im := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [charRoot_im]; nlinarith [(charRootIm_mem_Ioo hb hc hB k).1, Real.pi_pos]
  have hsk_ne : sk ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hsk_im; exact lt_irrefl 0 hsk_im
  exact residue_at_nonzero_charQuasiPoly_root hB hH_diff hsk_ne (charRoot_eq_zero hb hc hB k)

private lemma residue_at_conj_charRoot_charQuasiPoly {b c t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    (hH_conj : ∀ s : ℂ, H (starRingEnd ℂ s) = starRingEnd ℂ (H s)) (k : ℕ) :
    TauCeti.Contour.residue
        (fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s))
        (starRingEnd ℂ (charRoot b c k)) =
      starRingEnd ℂ
        (TauCeti.Contour.residue
          (fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s))
          (charRoot b c k)) := by
  set sk := charRoot b c k
  set sk' := starRingEnd ℂ sk
  have hsk_im : 0 < sk.im := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [charRoot_im]; nlinarith [(charRootIm_mem_Ioo hb hc hB k).1, Real.pi_pos]
  have hsk_ne : sk ≠ 0 := fun h ↦ by rw [h, Complex.zero_im] at hsk_im; exact lt_irrefl 0 hsk_im
  have hsk'_ne : sk' ≠ 0 := fun h ↦ hsk_ne (by simpa [sk'] using congrArg (starRingEnd ℂ) h)
  rw [residue_at_nonzero_charQuasiPoly_root hB hH_diff hsk'_ne
      (charQuasiPoly_conj_root_eq_zero hb hc hB k),
    residue_at_charRoot_charQuasiPoly hb hc hB hH_diff k]
  simp only [sk', sk, map_div₀, map_mul, map_add, map_one, Complex.conj_ofReal,
    ← Complex.exp_conj, ← hH_conj]

private lemma rect_contour_identity {b c σ t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hσ : max (maxAbscissa b c) 0 < σ)
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    (hH_conj : ∀ s : ℂ, H (starRingEnd ℂ s) = starRingEnd ℂ (H s)) (N : ℕ) :
    let Y : ℝ := (2 * (N : ℝ) + 1) * Real.pi
    let X : ℝ := max 1 (max (2 * Real.log (8 / c)) (Real.log ((4 / c) * (|b| + Y + 1))))
    let G_t : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s)
    (∫ x in (-X)..σ, G_t ((x : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (-X)..σ, G_t ((x : ℂ) + (Y : ℂ) * Complex.I)) +
      Complex.I * (∫ y in (-Y)..Y, G_t ((σ : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y in (-Y)..Y, G_t ((-X : ℂ) + (y : ℂ) * Complex.I)) =
    2 * (Real.pi : ℂ) * Complex.I *
      (TauCeti.Contour.residue G_t 0 +
        ∑ k ∈ Finset.range (N + 1),
          ((2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
            (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re : ℝ) : ℂ)) := by
  intro Y X G_t
  have hN_diff := differentiable_charNum (t := t) hH_diff
  have hD_diff := differentiable_charDen b c
  have hσ_pos : 0 < σ := lt_of_le_of_lt (le_max_right _ _) hσ
  have hY_pos : 0 < Y := by dsimp only [Y]; positivity
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set zN : ℂ := (-X : ℂ) + ((-Y : ℝ) : ℂ) * Complex.I
  set wN : ℂ := (σ : ℂ) + (Y : ℂ) * Complex.I
  set ΩN : Set ℂ :=
    {s : ℂ | -(2 * (N : ℝ) + 2) * Real.pi < s.im ∧ s.im < (2 * (N : ℝ) + 2) * Real.pi}
  have hΩN_open : IsOpen ΩN :=
    (isOpen_Ioi.preimage Complex.continuous_im).inter
      (isOpen_Iio.preimage Complex.continuous_im)
  have hΩN_conv : Convex ℝ ΩN := by
    intro s₁ hs₁ s₂ hs₂ u v hu hv huv
    simp only [ΩN, mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hs₁ hs₂ ⊢
    constructor
    · rcases eq_or_lt_of_le hu with rfl | _
      · rw [zero_add] at huv; subst huv; simpa using hs₂.1
      · have h1' : -(2 * (N : ℝ) + 2) * Real.pi * u < u * s₁.im := by nlinarith
        have h2 : -(2 * (N : ℝ) + 2) * Real.pi * v ≤ v * s₂.im := by nlinarith
        nlinarith
    · rcases eq_or_lt_of_le hu with rfl | _
      · rw [zero_add] at huv; subst huv; simpa using hs₂.2
      · have h1' : u * s₁.im < u * ((2 * (N : ℝ) + 2) * Real.pi) := by nlinarith
        have h2 : v * s₂.im ≤ v * ((2 * (N : ℝ) + 2) * Real.pi) := by nlinarith
        nlinarith
  have hΩN_star : StarConvex ℝ (0 : ℂ) ΩN := by
    refine hΩN_conv.starConvex ?_
    simp only [ΩN, mem_ofPred_eq, Complex.zero_im]
    have hpi : 0 < (2 * (N : ℝ) + 2) * Real.pi := by positivity
    exact ⟨by linarith, hpi⟩
  set SN : Finset ℂ :=
    insert 0 ((Finset.range (N + 1)).image (charRoot b c) ∪
      (Finset.range (N + 1)).image (starRingEnd ℂ ∘ charRoot b c))
  have hmem_rect : ∀ s ∈ SN, s ∈ Ioo zN.re wN.re ×ℂ Ioo zN.im wN.im := by
    intro s hs
    have hz_re : zN.re = -X := by simp [zN]
    have hz_im : zN.im = -Y := by simp [zN]
    have hw_re : wN.re = σ := by simp [wN]
    have hw_im : wN.im = Y := by simp [wN]
    rw [hz_re, hz_im, hw_re, hw_im, Complex.mem_reProdIm, mem_Ioo, mem_Ioo]
    simp only [SN, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Function.comp_apply] at hs
    rcases hs with rfl | ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · simp only [Complex.zero_re, Complex.zero_im]
      exact ⟨⟨by linarith, hσ_pos⟩, ⟨by linarith, hY_pos⟩⟩
    · have hy_mem := charRootIm_mem_Ioo hb hc hB k
      have hy_pos : 0 < charRootIm b c k := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [hy_mem.1, Real.pi_pos]
      have hk_le : (k : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)
      have hy_lt : charRootIm b c k < Y := by
        dsimp only [Y]; nlinarith [hy_mem.2, Real.pi_pos, hk_le]
      have hx_lt : charRootRe b c k < σ :=
        (charRootRe_lt_maxAbscissa hb hc hB k).trans (lt_of_le_of_lt (le_max_left _ _) hσ)
      have hx_gt : -X < charRootRe b c k := by
        by_contra! hle
        have hnorm_ge := norm_charQuasiPoly_left_edge hc hX_pos.le
          ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _))
          hle (by rw [abs_of_pos hy_pos]; exact hy_lt.le)
        have h0 : charQuasiPoly b c
            ((charRootRe b c k : ℂ) + (charRootIm b c k : ℂ) * Complex.I) = 0 := by
          simpa [charRoot_apply] using charRoot_eq_zero hb hc hB k
        rw [h0, norm_zero] at hnorm_ge
        have hexp_pos : 0 < (c / 2) * Real.exp (-charRootRe b c k) := by positivity
        linarith
      simpa using ⟨⟨hx_gt, hx_lt⟩, ⟨by linarith, hy_lt⟩⟩
    · have hy_mem := charRootIm_mem_Ioo hb hc hB k
      have hy_pos : 0 < charRootIm b c k := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith [hy_mem.1, Real.pi_pos]
      have hk_le : (k : ℝ) ≤ N := Nat.cast_le.mpr (Nat.lt_succ_iff.mp hk)
      have hy_lt : charRootIm b c k < Y := by
        dsimp only [Y]; nlinarith [hy_mem.2, Real.pi_pos, hk_le]
      have hx_lt : charRootRe b c k < σ :=
        (charRootRe_lt_maxAbscissa hb hc hB k).trans (lt_of_le_of_lt (le_max_left _ _) hσ)
      have hx_gt : -X < charRootRe b c k := by
        by_contra! hle
        have hnorm_ge := norm_charQuasiPoly_left_edge hc hX_pos.le
          ((le_max_left _ _).trans (le_max_right _ _))
          ((le_max_right _ _).trans (le_max_right _ _))
          hle (by rw [abs_of_pos hy_pos]; exact hy_lt.le)
        have h0 : charQuasiPoly b c
            ((charRootRe b c k : ℂ) + (charRootIm b c k : ℂ) * Complex.I) = 0 := by
          simpa [charRoot_apply] using charRoot_eq_zero hb hc hB k
        rw [h0, norm_zero] at hnorm_ge
        have hexp_pos : 0 < (c / 2) * Real.exp (-charRootRe b c k) := by positivity
        linarith
      simpa using ⟨⟨hx_gt, hx_lt⟩, ⟨by linarith, by linarith⟩⟩
  have hG_diff : DifferentiableOn ℂ G_t (ΩN \ (↑SN : Set ℂ)) := by
    intro s ⟨hsΩ, hsSN⟩
    have hs0 : s ≠ 0 := fun h ↦ hsSN (h ▸ Finset.mem_coe.mpr (Finset.mem_insert_self 0 _))
    have hh0 : charQuasiPoly b c s ≠ 0 := by
      intro hh
      obtain ⟨k, rfl | rfl⟩ := (charQuasiPoly_eq_zero_iff_exists_charRoot hb hc hB s).mp hh
      · have hk : k < N + 1 := by
          by_contra! hge
          have hy_gt := (charRootIm_mem_Ioo hb hc hB k).1
          have hge_r : ((N + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hge
          have hlim_im : (2 * (N : ℝ) + 2) * Real.pi < (charRoot b c k).im := by
            rw [charRoot_im]; push_cast at hge_r; nlinarith [Real.pi_pos]
          linarith [hsΩ.2]
        exact hsSN (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))))
      · have hk : k < N + 1 := by
          by_contra! hge
          have hy_gt := (charRootIm_mem_Ioo hb hc hB k).1
          have hge_r : ((N + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.mpr hge
          have hlim_im : (starRingEnd ℂ (charRoot b c k)).im < -(2 * (N : ℝ) + 2) * Real.pi := by
            simp only [Complex.conj_im, charRoot_im]; push_cast at hge_r; nlinarith [Real.pi_pos]
          linarith [hsΩ.1]
        exact hsSN (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hk)))))
    exact (hN_diff s).div (hD_diff s) (mul_ne_zero hs0 hh0) |>.differentiableWithinAt
  have hrect_sub : Complex.Rectangle zN wN ⊆ ΩN := by
    intro s hs
    rw [Complex.Rectangle, Complex.mem_reProdIm] at hs
    have him_mem := hs.2
    rw [uIcc_of_le (by simp [zN, wN]; linarith)] at him_mem
    simp only [zN, wN, Complex.add_im, Complex.neg_im, Complex.neg_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_neg, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, zero_add, add_zero, neg_zero] at him_mem
    refine ⟨?_, ?_⟩ <;> dsimp only [Y] at him_mem <;> linarith [him_mem.1, him_mem.2, Real.pi_pos]
  have hhoff : ∀ u ∈ uIcc (0 : ℝ) 4, Complex.rectBoundary zN wN u ∉ (↑SN : Set ℂ) := by
    intro u _ huSN
    have hfr := Complex.rectBoundary_mem_frontier (z := zN) (w := wN) u
    have hint_rect := hmem_rect _ (Finset.mem_coe.mp huSN)
    rw [← Complex.interior_rectangle (by simp [zN, wN]; linarith) (by simp [zN, wN]; linarith)]
      at hint_rect
    exact disjoint_left.1 disjoint_interior_frontier hint_rect hfr
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_starConvex
    hΩN_star hΩN_open hG_diff (fun s _ _ ↦ meromorphicAt_div_entire hN_diff hD_diff s)
    (Complex.isPiecewiseC1On_rectBoundary zN wN)
    (fun u _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle u))
    (by simp) hhoff
  have hG_cont_fr : ContinuousOn G_t (frontier (Complex.Rectangle zN wN)) := by
    refine hG_diff.continuousOn.mono fun s hs ↦
      ⟨hrect_sub ((Complex.isClosed_rectangle zN wN).frontier_subset hs), ?_⟩
    intro hsSN
    have hint_rect := hmem_rect s (Finset.mem_coe.mp hsSN)
    rw [← Complex.interior_rectangle (by simp [zN, wN]; linarith) (by simp [zN, wN]; linarith)]
      at hint_rect
    exact disjoint_left.1 disjoint_interior_frontier hint_rect hs
  have hint_rect_eq := Complex.integral_rectBoundary hG_cont_fr
  have hsum_eq :
      (∑ s ∈ SN, TauCeti.Contour.windingNumber (Complex.rectBoundary zN wN) 0 4 s *
          TauCeti.Contour.residue G_t s) =
        TauCeti.Contour.residue G_t 0 +
          ∑ k ∈ Finset.range (N + 1),
            ((2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
              (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re : ℝ) : ℂ) := by
    have hw1 : ∀ s ∈ SN,
        TauCeti.Contour.windingNumber (Complex.rectBoundary zN wN) 0 4 s = 1 :=
      fun s hs ↦ TauCeti.Contour.windingNumber_rectBoundary_eq_one (hmem_rect s hs)
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hw1 s hs, one_mul]]
    have h0_not_mem : (0 : ℂ) ∉ (Finset.range (N + 1)).image (charRoot b c) ∪
        (Finset.range (N + 1)).image (starRingEnd ℂ ∘ charRoot b c) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Function.comp_apply,
        not_or, not_exists, not_and]
      refine ⟨fun k _ hk ↦ ?_, fun k _ hk ↦ ?_⟩
      · have him : 0 < charRootIm b c k := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith [(charRootIm_mem_Ioo hb hc hB k).1, Real.pi_pos]
        have h0im : (charRoot b c k).im = 0 := by rw [hk, Complex.zero_im]
        rw [charRoot_im] at h0im
        linarith
      · have him : 0 < charRootIm b c k := by
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          nlinarith [(charRootIm_mem_Ioo hb hc hB k).1, Real.pi_pos]
        have him' : (starRingEnd ℂ (charRoot b c k)).im < 0 := by simp [him]
        rw [hk, Complex.zero_im] at him'; exact lt_irrefl 0 him'
    have hdisj : Disjoint ((Finset.range (N + 1)).image (charRoot b c))
        ((Finset.range (N + 1)).image (starRingEnd ℂ ∘ charRoot b c)) := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rcases Finset.mem_image.mp hs₁ with ⟨k₁, _, rfl⟩
      rcases Finset.mem_image.mp hs₂ with ⟨k₂, _, hk₂⟩
      have h1 : 0 < charRootIm b c k₁ := by
        have hk0 : (0 : ℝ) ≤ k₁ := Nat.cast_nonneg k₁
        nlinarith [(charRootIm_mem_Ioo hb hc hB k₁).1, Real.pi_pos]
      have h2 : (starRingEnd ℂ (charRoot b c k₂)).im < 0 := by
        have hk0 : (0 : ℝ) ≤ k₂ := Nat.cast_nonneg k₂
        have hpos2 : 0 < charRootIm b c k₂ :=
          by nlinarith [(charRootIm_mem_Ioo hb hc hB k₂).1, Real.pi_pos]
        simp [hpos2]
      dsimp only [Function.comp_apply] at hk₂
      rw [hk₂, charRoot_im] at h2; linarith
    have hinj1 : Function.Injective (charRoot b c) := by
      intro k₁ k₂ h
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact (charRootRe_strictAnti hb hc hB hlt).ne
          (by simpa only [charRoot_re] using (congrArg Complex.re h).symm)
      · exact (charRootRe_strictAnti hb hc hB hlt).ne
          (by simpa only [charRoot_re] using congrArg Complex.re h)
    have hinj2 : Function.Injective (starRingEnd ℂ ∘ charRoot b c) :=
      (RingHom.injective (starRingEnd ℂ)).comp hinj1
    rw [Finset.sum_insert h0_not_mem, Finset.sum_union hdisj,
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj1 h),
      Finset.sum_image (fun k₁ _ k₂ _ h ↦ hinj2 h),
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Function.comp_apply, G_t]
    rw [residue_at_conj_charRoot_charQuasiPoly hb hc hB hH_diff hH_conj k,
      residue_at_charRoot_charQuasiPoly hb hc hB hH_diff k]
    exact Complex.add_conj _
  have hzre : zN.re = -X := by simp [zN]
  have hwre : wN.re = σ := by simp [wN]
  have hzim : zN.im = -Y := by simp [zN]
  have hwim : wN.im = Y := by simp [wN]
  rw [hres_thm, hsum_eq] at hint_rect_eq
  simpa only [hzre, hwre, hzim, hwim, Complex.ofReal_neg, smul_eq_mul] using hint_rect_eq.symm

private lemma rect_horiz_edge_tendsto_zero {b c α σ t : ℝ} (hc : 0 < c) (hσ : 0 < σ)
    (hα₀ : 0 ≤ α) (hα : α < t)
    {H : ℂ → ℂ} {C_R C_L : ℝ} (hC_R : 0 ≤ C_R) (hC_L : 0 ≤ C_L)
    (hH_right : ∀ s : ℂ, 0 ≤ s.re → ‖H s‖ ≤ C_R)
    (hH_left : ∀ s : ℂ, s.re ≤ 0 → ‖H s‖ ≤ C_L * Real.exp (-α * s.re))
    (sgn : ℝ) (hsgn : |sgn| = 1) :
    let Y : ℕ → ℝ := fun N ↦ (2 * (N : ℝ) + 1) * Real.pi
    let X : ℕ → ℝ :=
      fun N ↦ max 1 (max (2 * Real.log (8 / c)) (Real.log ((4 / c) * (|b| + Y N + 1))))
    let G_t : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s)
    Tendsto (fun N : ℕ ↦ ∫ x in (-X N)..σ, G_t ((x : ℂ) + ((sgn * Y N : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  intro Y X G_t
  have hY_pos : ∀ N : ℕ, 0 < Y N := fun N ↦ by dsimp only [Y]; positivity
  have hY_ge_pi : ∀ N : ℕ, Real.pi ≤ Y N := fun N ↦ by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp only [Y]; nlinarith [Real.pi_pos]
  have hY_tend : Tendsto Y atTop atTop := by
    dsimp only [Y]
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos
  have hX_pos : ∀ N : ℕ, 0 < X N := fun N ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht_pos : 0 ≤ t := le_trans hα₀ hα.le
  set M_H := max (Real.exp (σ * t) * C_R) C_L
  have hM_H_nn : 0 ≤ M_H := le_max_of_le_right hC_L
  set A := 1 + max (2 * (8 / c)) ((4 / c) * (|b| + 1)) + (4 / c)
  have hA_nn : 0 ≤ A := by positivity
  have hCX : ∀ N : ℕ, σ + X N ≤ (σ + A) * Y N := by
    intro N
    have hY1 : 1 ≤ Y N := by linarith [hY_ge_pi N, Real.pi_gt_three]
    have hlog1 : Real.log (8 / c) ≤ 8 / c :=
      (Real.log_le_sub_one_of_pos (by positivity : 0 < 8 / c)).trans (by linarith)
    have hlog2 : Real.log ((4 / c) * (|b| + Y N + 1)) ≤ (4 / c) * (|b| + Y N + 1) := by
      have hpos : 0 < (4 / c) * (|b| + Y N + 1) := by have := hY_pos N; positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hXN_le : X N ≤ A * Y N := by
      have h1 : (1 : ℝ) ≤ A * Y N := by
        have h1A : 1 ≤ A := by
          dsimp only [A]
          linarith [le_max_left (2 * (8 / c)) ((4 / c) * (|b| + 1)),
            show 0 ≤ 2 * (8 / c) by positivity, show 0 ≤ 4 / c by positivity]
        exact one_mul (1 : ℝ) ▸ mul_le_mul h1A hY1 zero_le_one (by positivity)
      have h2 : 2 * Real.log (8 / c) ≤ A * Y N := by
        have h2A : 2 * (8 / c) ≤ A := by
          dsimp only [A]
          linarith [le_max_left (2 * (8 / c)) ((4 / c) * (|b| + 1)),
            show 0 ≤ 4 / c by positivity]
        have h2_le : 2 * Real.log (8 / c) ≤ 2 * (8 / c) := by gcongr
        calc 2 * Real.log (8 / c) ≤ (2 * (8 / c)) * 1 := by linarith
          _ ≤ A * Y N := mul_le_mul h2A hY1 zero_le_one (by positivity)
      have h3 : Real.log ((4 / c) * (|b| + Y N + 1)) ≤ A * Y N := by
        have h_exp : (4 / c) * (|b| + Y N + 1) = (4 / c) * (|b| + 1) + (4 / c) * Y N := by ring
        have h3A : (4 / c) * (|b| + 1) + 4 / c ≤ A := by
          dsimp only [A]
          linarith [le_max_right (2 * (8 / c)) ((4 / c) * (|b| + 1))]
        have h3y : (4 / c) * (|b| + 1) + (4 / c) * Y N ≤
            ((4 / c) * (|b| + 1) + 4 / c) * Y N := by
          have hle1 : (4 / c) * (|b| + 1) ≤ (4 / c) * (|b| + 1) * Y N :=
            le_mul_of_one_le_right (by positivity) hY1
          linarith
        calc Real.log ((4 / c) * (|b| + Y N + 1))
            ≤ (4 / c) * (|b| + Y N + 1) := hlog2
          _ = (4 / c) * (|b| + 1) + (4 / c) * Y N := h_exp
          _ ≤ ((4 / c) * (|b| + 1) + 4 / c) * Y N := h3y
          _ ≤ A * Y N := mul_le_mul_of_nonneg_right h3A (hY_pos N).le
      exact max_le h1 (max_le h2 h3)
    have hσ_le : σ ≤ σ * Y N := le_mul_of_one_le_right hσ.le hY1
    linarith
  have htend_dom : Tendsto (fun N : ℕ ↦ M_H * (σ + A) / Y N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (Tendsto.inv_tendsto_atTop hY_tend).const_mul (M_H * (σ + A))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun N ↦ ?_) htend_dom
  have hle_ab : -X N ≤ σ := by linarith [hX_pos N, hσ]
  have hbd_integrand : ∀ x ∈ uIoc (-X N) σ,
      ‖G_t ((x : ℂ) + ((sgn * Y N : ℝ) : ℂ) * Complex.I)‖ ≤ M_H / (Y N) ^ 2 := by
    intro x hx
    rw [uIoc_of_le hle_ab, mem_Ioc] at hx
    set z : ℂ := (x : ℂ) + ((sgn * Y N : ℝ) : ℂ) * Complex.I
    have hnum : ‖Complex.exp (z * (t : ℂ)) * H z‖ ≤ M_H := by
      rw [norm_mul, Complex.norm_exp, show (z * (t : ℂ)).re = x * t by simp [z]]
      rcases le_or_gt 0 x with hx0 | hx0
      · calc Real.exp (x * t) * ‖H z‖
            ≤ Real.exp (σ * t) * C_R :=
              mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 ht_pos))
                (hH_right z (by simpa [z] using hx0)) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ M_H := le_max_left _ _
      · have hHL : ‖H z‖ ≤ C_L * Real.exp (-α * x) := by
          simpa [z] using hH_left z (by simpa [z] using hx0.le)
        have hexp_le : Real.exp (x * t) * Real.exp (-α * x) ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          have : x * t + -α * x = (t - α) * x := by ring
          rw [this]
          exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hα.le) hx0.le
        calc Real.exp (x * t) * ‖H z‖
            ≤ Real.exp (x * t) * (C_L * Real.exp (-α * x)) :=
              mul_le_mul_of_nonneg_left hHL (Real.exp_pos _).le
          _ = C_L * (Real.exp (x * t) * Real.exp (-α * x)) := by ring
          _ ≤ C_L * 1 := mul_le_mul_of_nonneg_left hexp_le hC_L
          _ = C_L := mul_one C_L
          _ ≤ M_H := le_max_right _ _
    have hz_ge : Y N ≤ ‖z‖ := by
      have him : |z.im| = Y N := by simp [z, abs_mul, hsgn, abs_of_pos (hY_pos N)]
      exact him ▸ Complex.abs_im_le_norm z
    have hh_ge : Y N ≤ ‖charQuasiPoly b c z‖ :=
      norm_charQuasiPoly_horiz_edge b c x N sgn hsgn
    rw [norm_div, norm_mul z]
    calc ‖Complex.exp (z * (t : ℂ)) * H z‖ / (‖z‖ * ‖charQuasiPoly b c z‖)
        ≤ M_H / (Y N * Y N) := by gcongr
      _ = M_H / (Y N) ^ 2 := by ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_integrand
  have hlen : σ - -X N = σ + X N := by ring
  rw [abs_of_nonneg (sub_nonneg.mpr hle_ab), hlen] at hint_norm
  calc ‖∫ x in (-X N)..σ, G_t ((x : ℂ) + ((sgn * Y N : ℝ) : ℂ) * Complex.I)‖
      ≤ (M_H / (Y N) ^ 2) * (σ + X N) := hint_norm
    _ ≤ (M_H / (Y N) ^ 2) * ((σ + A) * Y N) := by gcongr; exact hCX N
    _ = M_H * (σ + A) / Y N := by
        have hY_ne : Y N ≠ 0 := (hY_pos N).ne'
        field_simp [hY_ne]

private lemma rect_left_edge_tendsto_zero {b c α t : ℝ} (hc : 0 < c) (hα : α < t)
    {H : ℂ → ℂ} {C_L : ℝ} (hC_L : 0 ≤ C_L)
    (hH_left : ∀ s : ℂ, s.re ≤ 0 → ‖H s‖ ≤ C_L * Real.exp (-α * s.re)) :
    let Y : ℕ → ℝ := fun N ↦ (2 * (N : ℝ) + 1) * Real.pi
    let X : ℕ → ℝ :=
      fun N ↦ max 1 (max (2 * Real.log (8 / c)) (Real.log ((4 / c) * (|b| + Y N + 1))))
    let G_t : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s)
    Tendsto
      (fun N : ℕ ↦ Complex.I * ∫ y in (-Y N)..Y N, G_t ((-X N : ℂ) + (y : ℂ) * Complex.I))
      atTop (𝓝 0) := by
  intro Y X G_t
  have hY_pos : ∀ N : ℕ, 0 < Y N := fun N ↦ by dsimp only [Y]; positivity
  have hY_tend : Tendsto Y atTop atTop := by
    dsimp only [Y]
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos
  have hX_pos : ∀ N : ℕ, 0 < X N := fun N ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hX_tend : Tendsto X atTop atTop := by
    refine tendsto_atTop_mono (fun N ↦ (le_max_right _ _).trans (le_max_right _ _)) ?_
    refine Real.tendsto_log_atTop.comp ?_
    refine tendsto_atTop_mono (fun N ↦ ?_) (hY_tend.const_mul_atTop (by positivity : 0 < 4 / c))
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg b]) (by positivity)
  have htend_dom : Tendsto (fun N : ℕ ↦ C_L / X N) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (Tendsto.inv_tendsto_atTop hX_tend).const_mul C_L
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun N ↦ ?_) htend_dom
  have hle_ab : -Y N ≤ Y N := by linarith [hY_pos N]
  have hbd_integrand : ∀ y ∈ uIoc (-Y N) (Y N),
      ‖G_t ((-X N : ℂ) + (y : ℂ) * Complex.I)‖ ≤ C_L / (X N * (2 * Y N)) := by
    intro y hy
    rw [uIoc_of_le hle_ab, mem_Ioc] at hy
    set z : ℂ := (-X N : ℂ) + (y : ℂ) * Complex.I
    have hnum : ‖Complex.exp (z * (t : ℂ)) * H z‖ ≤ C_L := by
      rw [norm_mul, Complex.norm_exp, show (z * (t : ℂ)).re = -X N * t by simp [z]]
      have hHL : ‖H z‖ ≤ C_L * Real.exp (-α * -X N) := by
        have hzre : z.re = -X N := by simp [z]
        have h1 := hH_left z (by rw [hzre]; linarith [hX_pos N])
        rwa [hzre] at h1
      have hexp_le : Real.exp (-X N * t) * Real.exp (-α * -X N) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have : -X N * t + -α * -X N = -(t - α) * X N := by ring
        rw [this]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hα.le))
          (hX_pos N).le
      calc Real.exp (-X N * t) * ‖H z‖
          ≤ Real.exp (-X N * t) * (C_L * Real.exp (-α * -X N)) :=
            mul_le_mul_of_nonneg_left hHL (Real.exp_pos _).le
        _ = C_L * (Real.exp (-X N * t) * Real.exp (-α * -X N)) := by ring
        _ ≤ C_L * 1 := mul_le_mul_of_nonneg_left hexp_le hC_L
        _ = C_L := mul_one C_L
    have hz_ge : X N ≤ ‖z‖ := by
      have hre : |z.re| = X N := by simp [z, abs_of_pos (hX_pos N)]
      exact hre ▸ Complex.abs_re_le_norm z
    have hy_abs : |y| ≤ Y N := abs_le.mpr ⟨hy.1.le, hy.2⟩
    have hh_ge_exp := norm_charQuasiPoly_left_edge hc (hX_pos N).le
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
      (le_refl (-X N)) hy_abs
    have hexp_XN_ge : (4 / c) * (|b| + Y N + 1) ≤ Real.exp (X N) := by
      have hpos : 0 < (4 / c) * (|b| + Y N + 1) := by have := hY_pos N; positivity
      exact (Real.log_le_iff_le_exp hpos).1 ((le_max_right _ _).trans (le_max_right _ _))
    have hh_ge : 2 * Y N ≤ ‖charQuasiPoly b c z‖ := by
      have h1 : 2 * Y N ≤ (c / 2) * ((4 / c) * (|b| + Y N + 1)) := by
        have heq : (c / 2) * ((4 / c) * (|b| + Y N + 1)) = 2 * |b| + 2 * Y N + 2 := by
          field_simp [hc.ne']; ring
        linarith [abs_nonneg b]
      have h2 : (c / 2) * ((4 / c) * (|b| + Y N + 1)) ≤ (c / 2) * Real.exp (X N) := by gcongr
      have hh_ge_exp' : (c / 2) * Real.exp (X N) ≤ ‖charQuasiPoly b c z‖ := by
        simpa [z, neg_neg] using hh_ge_exp
      exact h1.trans (h2.trans hh_ge_exp')
    rw [norm_div, norm_mul z]
    have hden_pos : 0 < X N * (2 * Y N) := mul_pos (hX_pos N) (mul_pos zero_lt_two (hY_pos N))
    gcongr
  have hint_norm :
      ‖∫ y in (-Y N)..Y N, G_t ((-X N : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C_L / (X N * (2 * Y N))) * (2 * Y N) := by
    have hlen : |Y N - -Y N| = 2 * Y N := by
      rw [abs_of_nonneg (by linarith [hY_pos N])]
      ring
    calc ‖∫ y in (-Y N)..Y N, G_t ((-X N : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (C_L / (X N * (2 * Y N))) * |Y N - -Y N| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd_integrand
      _ = (C_L / (X N * (2 * Y N))) * (2 * Y N) := by rw [hlen]
  rw [norm_mul, Complex.norm_I, one_mul]
  calc ‖∫ y in (-Y N)..Y N, G_t ((-X N : ℂ) + (y : ℂ) * Complex.I)‖
      ≤ (C_L / (X N * (2 * Y N))) * (2 * Y N) := hint_norm
    _ = C_L / X N := by
        have hY_ne : Y N ≠ 0 := (hY_pos N).ne'
        field_simp [hY_ne, (hX_pos N).ne']

private lemma summable_norm_primitive_mode {b c α t : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (ht : α < t)
    {H : ℂ → ℂ} {C_L : ℝ} (hC_L : 0 ≤ C_L)
    (hH_left : ∀ s : ℂ, s.re ≤ 0 → ‖H s‖ ≤ C_L * Real.exp (-α * s.re)) :
    Summable (fun k : ℕ ↦
      ‖2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
        (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re‖) := by
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (tendsto_atBot.mp (tendsto_charRootRe_atBot hb hc hB) 0)
  set M_idx := max N₀ 1
  set C_sum := 2 * C_L / (2 * Real.pi) ^ 2
  have hsum_base : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hsum_maj : Summable (fun k : ℕ ↦ C_sum * (1 / (k : ℝ) ^ (2 : ℕ))) :=
    hsum_base.mul_left C_sum
  rw [← summable_nat_add_iff M_idx] at hsum_maj ⊢
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hsum_maj
  set k := m + M_idx
  have hk_ge_N₀ : N₀ ≤ k := le_trans (le_max_left N₀ 1) (Nat.le_add_left _ _)
  have hk_ge_1 : 1 ≤ k := le_trans (le_max_right N₀ 1) (Nat.le_add_left _ _)
  have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge_1
  have hxk_nonpos : charRootRe b c k ≤ 0 := hN₀ k hk_ge_N₀
  have hy_mem := charRootIm_mem_Ioo hb hc hB k
  have hy_pos : 0 < charRootIm b c k := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [hy_mem.1, Real.pi_pos]
  have hy_ge : 2 * (k : ℝ) * Real.pi ≤ charRootIm b c k := hy_mem.1.le
  have hs_ge : 2 * (k : ℝ) * Real.pi ≤ ‖charRoot b c k‖ := by
    have him : |(charRoot b c k).im| = charRootIm b c k := by simp [abs_of_pos hy_pos]
    exact hy_ge.trans (him ▸ Complex.abs_im_le_norm _)
  have hd_ge : 2 * (k : ℝ) * Real.pi ≤ ‖1 + (b : ℂ) + charRoot b c k‖ := by
    have him : |(1 + (b : ℂ) + charRoot b c k).im| = charRootIm b c k := by
      simp [abs_of_pos hy_pos]
    exact hy_ge.trans (him ▸ Complex.abs_im_le_norm _)
  have hnum_le : ‖Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k)‖ ≤ C_L := by
    rw [norm_mul, Complex.norm_exp, show (charRoot b c k * (t : ℂ)).re =
      charRootRe b c k * t by simp]
    have hHL := hH_left (charRoot b c k) (by rw [charRoot_re]; exact hxk_nonpos)
    rw [charRoot_re] at hHL
    have hexp1 : Real.exp (charRootRe b c k * t) * Real.exp (-α * charRootRe b c k) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have heq : charRootRe b c k * t + -α * charRootRe b c k =
          (t - α) * charRootRe b c k := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) hxk_nonpos
    calc Real.exp (charRootRe b c k * t) * ‖H (charRoot b c k)‖
        ≤ Real.exp (charRootRe b c k * t) * (C_L * Real.exp (-α * charRootRe b c k)) :=
          mul_le_mul_of_nonneg_left hHL (Real.exp_pos _).le
      _ = C_L * (Real.exp (charRootRe b c k * t) * Real.exp (-α * charRootRe b c k)) := by ring
      _ ≤ C_L * 1 := mul_le_mul_of_nonneg_left hexp1 hC_L
      _ = C_L := mul_one C_L
  have hre_le := Complex.abs_re_le_norm
    (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
      (charRoot b c k * (1 + (b : ℂ) + charRoot b c k)))
  rw [norm_div, norm_mul (charRoot b c k)] at hre_le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
  have hden_pos : 0 < (2 * (k : ℝ) * Real.pi) * (2 * (k : ℝ) * Real.pi) := by positivity
  calc 2 * |(Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
          (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re|
      ≤ 2 * (‖Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k)‖ /
          (‖charRoot b c k‖ * ‖1 + (b : ℂ) + charRoot b c k‖)) := by gcongr
    _ ≤ 2 * (C_L / ((2 * (k : ℝ) * Real.pi) * (2 * (k : ℝ) * Real.pi))) := by gcongr
    _ = C_sum * (1 / (k : ℝ) ^ (2 : ℕ)) := by dsimp only [C_sum]; ring

private lemma integrableOn_exp_neg_mul_of_bound {g : ℝ → ℝ} {σ C : ℝ}
    (hg_cont : ContinuousOn g (Ici 0)) (_hC : 0 ≤ C)
    (hg_bd : ∀ t ≥ 0, |g t| ≤ C * Real.exp (σ * t)) {r : ℝ} (hr : σ < r) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(r * t)) * g t) (Ioi 0) := by
  have hα : 0 < r - σ := sub_pos.mpr hr
  have hexp_int : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(r - σ) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).const_mul C
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-(r * t)) * g t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (hg_cont.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi
  refine hexp_int.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-(r * t)) * |g t|
      ≤ Real.exp (-(r * t)) * (C * Real.exp (σ * t)) :=
        mul_le_mul_of_nonneg_left (hg_bd t ht0) (Real.exp_pos _).le
    _ = C * Real.exp (-(r - σ) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-! ### Rectangular Contour Primitive Expansion -/

/-- Rectangular contour residue series expansion for the integrated Laplace transform
`F(t)` associated with an entire numerator `H : ℂ → ℂ` for `t > α`. -/
theorem hasSum_primitive_of_entire_numerator {b c α : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hB : 1 < c * Real.exp b) (hα : 0 ≤ α)
    {H : ℂ → ℂ} (hH_diff : Differentiable ℂ H)
    (hH_conj : ∀ s : ℂ, H (starRingEnd ℂ s) = starRingEnd ℂ (H s))
    {C_R : ℝ} (hC_R : 0 ≤ C_R) (hH_right : ∀ s : ℂ, 0 ≤ s.re → ‖H s‖ ≤ C_R)
    {C_L : ℝ} (hC_L : 0 ≤ C_L)
    (hH_left : ∀ s : ℂ, s.re ≤ 0 → ‖H s‖ ≤ C_L * Real.exp (-α * s.re))
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    {σ_F C_F : ℝ} (hC_F : 0 ≤ C_F) (hF_bd : ∀ t ≥ 0, |F t| ≤ C_F * Real.exp (σ_F * t))
    (hF_lap : ∀ s : ℝ, max (max (maxAbscissa b c) σ_F) 0 < s →
      (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * F t) =
        (H (s : ℂ) / ((s : ℂ) * charQuasiPoly b c (s : ℂ))).re)
    {t : ℝ} (ht : α < t) :
    HasSum
      (fun k : ℕ ↦
        2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
          (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re)
      (F t - (H 0 / ((b : ℂ) + (c : ℂ))).re) := by
  set σ₀ := max (max (maxAbscissa b c) σ_F) 0 + 1
  set σ := σ₀ + 1
  have hσ_pos : 0 < σ := by
    dsimp only [σ, σ₀]
    linarith [le_max_right (max (maxAbscissa b c) σ_F) 0]
  have hσ₀_gt_q : max (maxAbscissa b c) 0 + 1 ≤ σ₀ := by
    have hle : max (maxAbscissa b c) 0 ≤ max (max (maxAbscissa b c) σ_F) 0 :=
      max_le (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
    linarith
  have hdecay := hasHalfPlaneDecay_div_mul_charQuasiPoly hb hc hH_diff hC_R hH_right
  have hdecay' := hdecay.mono_abscissa hσ₀_gt_q
  have hσ_gt : σ₀ < σ := by linarith
  have hσ_gt_absc : max (maxAbscissa b c) 0 < σ := by
    have : max (maxAbscissa b c) 0 < max (maxAbscissa b c) 0 + 1 := lt_add_one _
    linarith
  have hF_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-(σ * u)) * F u) (Ioi 0) :=
    integrableOn_exp_neg_mul_of_bound hF_cont hC_F hF_bd
      (by linarith [le_max_right (maxAbscissa b c) σ_F,
        le_max_left (max (maxAbscissa b c) σ_F) 0])
  have hbrom_cont : ContinuousOn (_root_.bromwichHalfPlaneReal σ
      (fun s ↦ H s / (s * charQuasiPoly b c s))) (Ioi 0) :=
    (_root_.continuous_bromwichHalfPlaneReal hdecay' hσ_gt).continuousOn
  have hbrom_int : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(σ * u)) *
        _root_.bromwichHalfPlaneReal σ (fun s ↦ H s / (s * charQuasiPoly b c s)) u)
      (Ioi 0) := by
    simpa [neg_mul] using
      _root_.integrableOn_exp_neg_mul_bromwichHalfPlaneReal hdecay' hσ_gt hσ_gt
  have hlap_eq :
      ∀ r ≥ σ,
        (∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * F u) =
          ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) *
            _root_.bromwichHalfPlaneReal σ (fun s ↦ H s / (s * charQuasiPoly b c s)) u := by
    intro r hr
    have hr_gt : σ₀ < r := lt_of_lt_of_le hσ_gt hr
    have hr_gt' : max (max (maxAbscissa b c) σ_F) 0 < r := by linarith
    simp_rw [← neg_mul]
    rw [hF_lap r hr_gt']
    simpa [neg_mul] using
      (_root_.integral_Ioi_exp_neg_mul_bromwichHalfPlaneReal_eq hdecay' hσ_gt hr_gt).symm
  have hEqOn := _root_.eq_of_laplace_eq_of_continuousOn
    (hF_cont.mono Ioi_subset_Ici_self) hbrom_cont hF_int hbrom_int hlap_eq
  have ht_pos : 0 < t := lt_of_le_of_lt hα ht
  have hFt_eq_brom :
      ((F t : ℝ) : ℂ) =
        _root_.bromwichHalfPlane σ (fun s ↦ H s / (s * charQuasiPoly b c s)) t := by
    have hconj_symm : ∀ z : ℂ, σ₀ < z.re →
        (fun s ↦ H s / (s * charQuasiPoly b c s)) (star z) =
          star ((fun s ↦ H s / (s * charQuasiPoly b c s)) z) := by
      intro z _
      change H (starRingEnd ℂ z) / (starRingEnd ℂ z * charQuasiPoly b c (starRingEnd ℂ z)) =
        starRingEnd ℂ (H z / (z * charQuasiPoly b c z))
      rw [hH_conj, charQuasiPoly_conj, map_div₀, map_mul]
    rw [← _root_.ofReal_bromwichHalfPlaneReal_eq hσ_gt hconj_symm t, hEqOn ht_pos]
  let G_t : ℂ → ℂ := fun s ↦ Complex.exp (s * (t : ℂ)) * H s / (s * charQuasiPoly b c s)
  let Y : ℕ → ℝ := fun N ↦ (2 * (N : ℝ) + 1) * Real.pi
  let X : ℕ → ℝ := fun N ↦
    max 1 (max (2 * Real.log (8 / c)) (Real.log ((4 / c) * (|b| + Y N + 1))))
  have hY_tend : Tendsto Y atTop atTop := by
    dsimp only [Y]
    exact ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add
      tendsto_const_nhds).atTop_mul_const Real.pi_pos
  have h_bot : Tendsto (fun N : ℕ ↦ ∫ x in (-X N)..σ, G_t ((x : ℂ) + ((-Y N : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have h := rect_horiz_edge_tendsto_zero (b := b) hc hσ_pos hα ht hC_R hC_L hH_right hH_left (-1)
      (by norm_num)
    exact h.congr fun N ↦ by simp [Y, X, G_t]
  have h_top : Tendsto (fun N : ℕ ↦ ∫ x in (-X N)..σ, G_t ((x : ℂ) + (Y N : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    have h := rect_horiz_edge_tendsto_zero (b := b) hc hσ_pos hα ht hC_R hC_L hH_right hH_left 1
      (by norm_num)
    exact h.congr fun N ↦ by simp [Y, X, G_t]
  have h_left := rect_left_edge_tendsto_zero (b := b) (c := c) (t := t) hc ht hC_L hH_left
  have h_right :
      Tendsto
        (fun N : ℕ ↦ Complex.I * ∫ y in (-Y N)..Y N, G_t ((σ : ℂ) + (y : ℂ) * Complex.I))
        atTop
        (𝓝 (2 * (Real.pi : ℂ) * Complex.I *
          _root_.bromwichHalfPlane σ (fun s ↦ H s / (s * charQuasiPoly b c s)) t)) := by
    have hint_vert := hdecay'.verticalIntegrable_cexp_mul hσ_gt t
    have hcongr_v :
        (fun y : ℝ ↦
          Complex.exp (((σ : ℂ) + (y : ℂ) * Complex.I) * (t : ℂ)) *
            (H ((σ : ℂ) + (y : ℂ) * Complex.I) /
              (((σ : ℂ) + (y : ℂ) * Complex.I) *
                charQuasiPoly b c ((σ : ℂ) + (y : ℂ) * Complex.I)))) =
        fun y : ℝ ↦ G_t ((σ : ℂ) + (y : ℂ) * Complex.I) := by
      ext y; simp [G_t, mul_div_assoc]
    dsimp only [Complex.VerticalIntegrable] at hint_vert
    rw [hcongr_v] at hint_vert
    have hY_neg_tend : Tendsto (fun N : ℕ ↦ -Y N) atTop atBot :=
      Filter.tendsto_atBot.mpr fun M ↦
        (Filter.tendsto_atTop.mp hY_tend (-M)).mono fun N hN ↦ by linarith
    have htend_int := intervalIntegral_tendsto_integral hint_vert hY_neg_tend hY_tend
    have hbrom_eq :
        Complex.I * ∫ y : ℝ, G_t ((σ : ℂ) + (y : ℂ) * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I *
            _root_.bromwichHalfPlane σ (fun s ↦ H s / (s * charQuasiPoly b c s)) t := by
      rw [_root_.bromwichHalfPlane_def, _root_.verticalLineIntegral_def, hcongr_v]
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi_ne]
    rw [← hbrom_eq]
    exact htend_int.const_mul Complex.I
  have h_lhs_lim :
      Tendsto
        (fun N : ℕ ↦
          2 * (Real.pi : ℂ) * Complex.I *
            (TauCeti.Contour.residue G_t 0 +
              ∑ k ∈ Finset.range (N + 1),
                ((2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
                  (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re : ℝ) : ℂ)))
        atTop
        (𝓝 (2 * (Real.pi : ℂ) * Complex.I * ((F t : ℝ) : ℂ))) := by
    have hcomb := ((h_bot.sub h_top).add h_right).sub h_left
    simp only [sub_zero, zero_add] at hcomb
    rw [← hFt_eq_brom] at hcomb
    refine hcomb.congr fun N ↦ ?_
    exact rect_contour_identity hb hc hB hσ_gt_absc hH_diff hH_conj N
  have h2pii : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
  have h_sum_lim :
      Tendsto
        (fun N : ℕ ↦
          TauCeti.Contour.residue G_t 0 +
            ∑ k ∈ Finset.range (N + 1),
              ((2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
                (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re : ℝ) : ℂ))
        atTop (𝓝 ((F t : ℝ) : ℂ)) := by
    have hdiv := h_lhs_lim.const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ h2pii, one_mul] at hdiv
    exact hdiv.congr fun N ↦ by rw [← mul_assoc, inv_mul_cancel₀ h2pii, one_mul]
  have h_real_lim :
      Tendsto
        (fun N : ℕ ↦
          ∑ k ∈ Finset.range (N + 1),
            2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
              (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re)
        atTop (𝓝 (F t - (H 0 / ((b : ℂ) + (c : ℂ))).re)) := by
    have hre := (Complex.continuous_re.tendsto ((F t : ℝ) : ℂ)).comp h_sum_lim
    rw [Complex.ofReal_re] at hre
    have hsub := hre.sub (tendsto_const_nhds (x := (H 0 / ((b : ℂ) + (c : ℂ))).re))
    refine hsub.congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Complex.add_re, residue_at_zero_charQuasiPoly hb hc hH_diff]
    simp only [Complex.re_sum, Complex.ofReal_re]
    ring
  have h_range :
      Tendsto
        (fun N : ℕ ↦
          ∑ k ∈ Finset.range N,
            2 * (Complex.exp (charRoot b c k * (t : ℂ)) * H (charRoot b c k) /
              (charRoot b c k * (1 + (b : ℂ) + charRoot b c k))).re)
        atTop (𝓝 (F t - (H 0 / ((b : ℂ) + (c : ℂ))).re)) :=
    (tendsto_add_atTop_iff_nat 1).mp h_real_lim
  have hsum_tail := summable_norm_primitive_mode hb hc hB ht hC_L hH_left
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_tail).mpr h_range

end Papers.arxiv_2206_03133

end
