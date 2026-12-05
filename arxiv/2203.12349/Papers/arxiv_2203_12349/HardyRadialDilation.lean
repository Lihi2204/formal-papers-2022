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

public import Papers.arxiv_2203_12349.HardySpaces

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Conformal.Montel.Basic

/-!
# Strong Radial Dilation Convergence on Hardy Spaces (`0 < p < ∞`)

Formalizes the Blaschke zero-free majorization, halving factorization $H^p = H^{2p} \cdot H^{2p}$,
and strong radial dilation convergence $\|f - f_r\|_{H^p} \to 0$ as $r \to 1^-$ for all
$0 < p < \infty$, used in the Section 1 and Section 3 Hardy-to-Bergman norm limit of Aleksei
Kulikov, *Functionals with extrema at reproducing kernels* (`arXiv:2203.12349`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2203.12349»`:

* `instZeroDiskHardySpace`, `instAddDiskHardySpace`, `instSubDiskHardySpace` (scoped)
* `exists_zeroFree_diskHardySpaceTwo_majorant`
* `exists_diskHardySpace_mul_factorization`
* `tendsto_norm_sub_hardyRadDil`

## Source correspondence

* `main.tex` (`arXiv:2203.12349`):
  - Lines 215, 219--220, 326: strong radial dilation approximation for $H^p$ ($0 < p < \infty$).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology PolydiscHardyCore
open scoped ENNReal NNReal Real ComplexConjugate

namespace Papers.arxiv_2203_12349
section RadialDilation

/-- Scoped `Zero` on `Complex.DiskHardySpace p` for all `0 < p` (definitionally equal to
`Complex.DiskHardySpace.instZero` when `1 ≤ p`). -/
scoped instance instZeroDiskHardySpace {p : ℝ} [Fact (0 < p)] :
    Zero (Complex.DiskHardySpace p) where
  zero := ⟨0⟩

/-- Scoped `Add` on `Complex.DiskHardySpace p` for all `0 < p` (definitionally equal to
`Complex.DiskHardySpace.instAdd` when `1 ≤ p`). -/
scoped instance instAddDiskHardySpace {p : ℝ} [Fact (0 < p)] :
    Add (Complex.DiskHardySpace p) where
  add f g := ⟨f.toPolydisc + g.toPolydisc⟩

/-- Scoped `Sub` on `Complex.DiskHardySpace p` for all `0 < p` (definitionally equal to
`Complex.DiskHardySpace.instSub` when `1 ≤ p`). -/
scoped instance instSubDiskHardySpace {p : ℝ} [Fact (0 < p)] :
    Sub (Complex.DiskHardySpace p) where
  sub f g := ⟨f.toPolydisc - g.toPolydisc⟩

private lemma diskHardy_zero_apply {p : ℝ} [Fact (0 < p)] (z : ℂ) :
    (0 : Complex.DiskHardySpace p) z = 0 := by
  rw [Complex.DiskHardySpace.apply_eq_toPolydisc]
  exact PolydiscHardy.zero_apply (p := p) (d := 1) (fun _ ↦ z)

private lemma diskHardy_add_apply {p : ℝ} [Fact (0 < p)] (f g : Complex.DiskHardySpace p)
    (z : ℂ) : (f + g) z = f z + g z := by
  rw [Complex.DiskHardySpace.apply_eq_toPolydisc]
  exact PolydiscHardy.add_apply f.toPolydisc g.toPolydisc (fun _ ↦ z)

private lemma diskHardy_sub_apply {p : ℝ} [Fact (0 < p)] (f g : Complex.DiskHardySpace p)
    (z : ℂ) : (f - g) z = f z - g z := by
  rw [Complex.DiskHardySpace.apply_eq_toPolydisc]
  exact PolydiscHardy.sub_apply f.toPolydisc g.toPolydisc (fun _ ↦ z)

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]
  exact hr1

private lemma mul_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : (r : ℂ) * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_ball_zero_iff.mp hz).le).trans_lt hr1

private lemma exists_zeroFree_diskHardySpaceTwo_of_two (u₀ : Complex.DiskHardySpace 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hu₀ : u₀ z₀ ≠ 0) :
    ∃ u : Complex.DiskHardySpace 2,
      (∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖u₀ z‖ ≤ ‖u z‖) ∧ ‖u‖ ≤ ‖u₀‖ := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set ρ : ℕ → ℝ := fun n ↦ 1 - (1 - ‖z₀‖) / ((n : ℝ) + 2)
  have hρ_mem : ∀ n : ℕ, ρ n ∈ Ioo ‖z₀‖ 1 := fun n ↦ by
    have h1z : 0 < 1 - ‖z₀‖ := sub_pos.mpr (mem_ball_zero_iff.mp hz₀)
    have hd : (1 - ‖z₀‖) / ((n : ℝ) + 2) < 1 - ‖z₀‖ := div_lt_self h1z (by linarith)
    have hp' : 0 < (1 - ‖z₀‖) / ((n : ℝ) + 2) := div_pos h1z (by positivity)
    exact ⟨by dsimp [ρ]; linarith, by dsimp [ρ]; linarith⟩
  have hρ_pos : ∀ n : ℕ, 0 < ρ n := fun n ↦ lt_of_le_of_lt (_root_.norm_nonneg z₀) (hρ_mem n).1
  have hρ_tend1 : Tendsto ρ atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ (hρ_mem n).2⟩
    have hdiv0 : Tendsto (fun n : ℕ ↦ (1 - ‖z₀‖) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [ρ] using tendsto_const_nhds.sub hdiv0
  have hstep : ∀ n : ℕ, ∃ h : Complex.DiskHardySpace 2,
      (∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0) ∧ ‖h‖ ≤ ‖u₀‖ ∧
      ∀ z ∈ ball (0 : ℂ) 1, ‖u₀ ((ρ n : ℂ) * z)‖ ≤ ‖h z‖ := fun n ↦ by
    have hFn_bh : Complex.IsBoundedHolomorphicOn (ball (0 : ℂ) 1)
        (fun z : ℂ ↦ u₀ ((ρ n : ℂ) * z)) :=
      Complex.isBoundedHolomorphicOn_iff.mpr ⟨u₀.differentiableOn.comp
        ((differentiable_const _).mul differentiable_id).differentiableOn
        (fun _ hz ↦ mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz),
        (1 - ρ n ^ 2) ^ (-(1 / 2 : ℝ)) * ‖u₀‖,
        mul_nonneg (Real.rpow_nonneg (by nlinarith [hρ_pos n, (hρ_mem n).2]) _)
          (hardy_norm_nonneg 2 u₀), fun z hz ↦ by
          have hmem := mul_mem_ball (hρ_pos n).le (hρ_mem n).2 hz
          have hnm : ‖(ρ n : ℂ) * z‖ ≤ ρ n := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
            exact mul_le_of_le_one_right (hρ_pos n).le (mem_ball_zero_iff.mp hz).le
          exact (Complex.DiskHardySpace.norm_apply_le_two u₀ hmem).trans
            (mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos (by nlinarith [hρ_pos n, (hρ_mem n).2])
                (by nlinarith [_root_.norm_nonneg ((ρ n : ℂ) * z)]) (by norm_num))
              (hardy_norm_nonneg 2 u₀))⟩
    let Fn : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := Complex.toHInftyBanachAlg hFn_bh
    have hFn_ne : Fn ≠ 0 := fun h0 ↦ by
      have hw : z₀ / (ρ n : ℂ) ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hρ_pos n).le]
        exact (div_lt_one (hρ_pos n)).mpr (hρ_mem n).1
      have hev : Fn.1 ⟨z₀ / (ρ n : ℂ), hw⟩ = 0 := by rw [h0]; rfl
      rw [Complex.coe_toHInftyBanachAlg_apply,
        mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hρ_pos n).ne')] at hev
      exact hu₀ hev
    obtain ⟨Bn, Gn, hBn_bl, hFn_eq, hGn_nz, _, -⟩ :=
      Complex.exists_blaschke_mul_nonvanishing hFn_ne
    have hGn_diff := (Complex.isBoundedHolomorphicOn_bcfZeroExtend Gn).1
    have hGn_mean : ∀ r ∈ Ico (0 : ℝ) 1,
        Complex.DiskHardySpace.radialMean 2 (Complex.bcfZeroExtend Gn.1) r ≤ ‖u₀‖ ^ (2 : ℝ) :=
      fun r hr ↦ by
        have hvol_eq : (volume : Measure UnitAddCircle) = unitCircleMeasure := by
          rw [unitCircleMeasure_def, AddCircle.volume_eq_smul_haarAddCircle]; simp
        have hae_B := hBn_bl.isInnerElement.ae_tendsto_norm_radial_one
        have hae_G := Complex.fatouRadialLimitProperty_iff.mp Complex.fatouRadialLimitProperty Gn
        rw [hvol_eq] at hae_B hae_G
        let sSeq : ℕ → ℝ := fun k ↦ 1 - (1 - r) / ((k : ℝ) + 2)
        have hs_mem : ∀ k : ℕ, sSeq k ∈ Ico r 1 := fun k ↦ by
          have h1r : 0 < 1 - r := sub_pos.mpr hr.2
          have hd : (1 - r) / ((k : ℝ) + 2) ≤ 1 - r := div_le_self h1r.le (by linarith)
          have hp' : 0 < (1 - r) / ((k : ℝ) + 2) := div_pos h1r (by positivity)
          exact ⟨by dsimp [sSeq]; linarith, by dsimp [sSeq]; linarith⟩
        have hs_tend : Tendsto sSeq atTop (𝓝[<] (1 : ℝ)) := by
          refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ (hs_mem k).2⟩
          have h0 : Tendsto (fun k : ℕ ↦ (1 - r) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop)
          simpa [sSeq] using tendsto_const_nhds.sub h0
        have hae_lim : ∀ᵐ t ∂unitCircleMeasure, Tendsto (fun k ↦
            ‖Complex.bcfZeroExtend Gn.1 ((sSeq k : ℂ) * circleChar t)‖ ^ (2 : ℝ)) atTop
            (𝓝 (‖u₀ ((ρ n : ℂ) * circleChar t)‖ ^ (2 : ℝ))) := by
          filter_upwards [hae_B, hae_G] with t htB ⟨LG, htG⟩
          have htG' := (continuous_norm.tendsto LG).comp (htG.comp hs_tend)
          have hprod_lim := (htB.comp hs_tend).mul htG'; rw [one_mul] at hprod_lim
          have hFn_cont : ContinuousAt (fun z : ℂ ↦ u₀ ((ρ n : ℂ) * z))
              (AddCircle.toCircle t : ℂ) := by
            have hmb : (ρ n : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hρ_pos n).le, Circle.norm_coe, mul_one]
              exact (hρ_mem n).2
            exact (u₀.differentiableOn.analyticAt (isOpen_ball.mem_nhds hmb)).continuousAt.comp
              (continuous_const.mul continuous_id).continuousAt
          have htF := (continuous_norm.tendsto _).comp
            ((Complex.hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt hFn_bh
              hFn_cont).comp hs_tend)
          have hprod' : Tendsto (fun k ↦
              ‖Complex.bcfZeroExtend Fn.1 ((sSeq k : ℂ) * (AddCircle.toCircle t : ℂ))‖)
              atTop (𝓝 ‖LG‖) := hprod_lim.congr fun k ↦ by
            have hm : (sSeq k : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := by
              rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
                Real.norm_of_nonneg (hr.1.trans (hs_mem k).1), Circle.norm_coe, mul_one]
              exact (hs_mem k).2
            dsimp only [Function.comp_def]
            rw [← norm_mul, Complex.bcfZeroExtend_of_mem Bn.1 hm,
              Complex.bcfZeroExtend_of_mem Gn.1 hm, Complex.bcfZeroExtend_of_mem Fn.1 hm, hFn_eq]
            rfl
          have hcc : circleChar t = (AddCircle.toCircle t : ℂ) := by
            rw [circleChar_def, fourier_apply, one_zsmul]
          have hLG_eq : ‖LG‖ = ‖u₀ ((ρ n : ℂ) * circleChar t)‖ :=
            hcc ▸ tendsto_nhds_unique hprod' htF
          simpa [Function.comp_def, hcc, hLG_eq] using
            ((Real.continuous_rpow_const zero_le_two).tendsto ‖LG‖).comp htG'
        have hdct : Tendsto (fun k ↦
            Complex.DiskHardySpace.radialMean 2 (Complex.bcfZeroExtend Gn.1) (sSeq k)) atTop
            (𝓝 (Complex.DiskHardySpace.radialMean 2 u₀ (ρ n))) := by
          simp only [Complex.DiskHardySpace.radialMean_def]
          refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖Gn‖ ^ (2 : ℝ)) ?_
            (integrable_const _) ?_ hae_lim
          · intro k
            have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
                ‖Complex.bcfZeroExtend Gn.1 ((sSeq k : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
              ((hGn_diff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
                (mul_circleChar_mem_ball (hr.1.trans (hs_mem k).1) (hs_mem k).2)).norm).rpow_const
                fun _ ↦ Or.inr zero_le_two
            exact hcont.aestronglyMeasurable
          · intro k
            refine Eventually.of_forall fun t ↦ ?_
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _)]
            exact Real.rpow_le_rpow (_root_.norm_nonneg _)
              (Complex.norm_bcfZeroExtend_le_norm Gn _) zero_le_two
        exact (ge_of_tendsto hdct (Eventually.of_forall fun k ↦
          Complex.DiskHardySpace.radialMean_mono two_pos hGn_diff hr.1 (hs_mem k).1
            (hs_mem k).2)).trans
          (hardy_radialMean_le_norm_rpow two_pos u₀ ⟨(hρ_pos n).le, (hρ_mem n).2⟩)
    let hn : Complex.DiskHardySpace 2 :=
      Complex.DiskHardySpace.mkOfDifferentiableOn (Complex.bcfZeroExtend Gn.1) hGn_diff
        ((Complex.DiskHardySpace.satisfiesHardyBound_iff 2 _).mpr ⟨‖u₀‖ ^ (2 : ℝ), hGn_mean⟩)
    have hhn_val : ∀ z ∈ ball (0 : ℂ) 1, hn z = Complex.bcfZeroExtend Gn.1 z :=
      fun _ hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
    refine ⟨hn, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩
    · rw [hhn_val z hz, Complex.bcfZeroExtend_of_mem Gn.1 hz]; exact hGn_nz ⟨z, hz⟩
    · refine hardy_norm_le_of_forall_radialMean_le two_pos hn (hardy_norm_nonneg 2 u₀) fun r hr ↦ ?_
      have heq : Complex.DiskHardySpace.radialMean 2 hn r =
          Complex.DiskHardySpace.radialMean 2 (Complex.bcfZeroExtend Gn.1) r := by
        simp only [Complex.DiskHardySpace.radialMean_def]; congr 1; funext θ
        rw [hhn_val _ (mul_circleChar_mem_ball hr.1 hr.2 θ)]
      rw [heq]; exact hGn_mean r hr
    · rw [hhn_val z hz]
      have hmul : u₀ ((ρ n : ℂ) * z) =
          Complex.bcfZeroExtend Bn.1 z * Complex.bcfZeroExtend Gn.1 z := by
        rw [Complex.bcfZeroExtend_of_mem Bn.1 hz, Complex.bcfZeroExtend_of_mem Gn.1 hz]
        have h1 : (Fn.1 ⟨z, hz⟩ : ℂ) = Bn.1 ⟨z, hz⟩ * Gn.1 ⟨z, hz⟩ := by rw [hFn_eq]; rfl
        rw [← h1, Complex.coe_toHInftyBanachAlg_apply]
      rw [hmul, norm_mul]
      exact mul_le_of_le_one_left (_root_.norm_nonneg _)
        ((Complex.norm_bcfZeroExtend_le_norm Bn z).trans hBn_bl.isInnerElement.norm_le_one)
  choose H hH_nz hH_norm hH_pt using hstep
  have hlb : TauCeti.IsLocallyBoundedOn (fun n z ↦ H n z) (ball (0 : ℂ) 1) := by
    rw [TauCeti.isLocallyBoundedOn_def]; intro K hK hKc
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨0, fun _ _ h ↦ h.elim⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := hKc.exists_isMaxOn hKne continuous_norm.continuousOn
      have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hK hw₀)
      have h1w : 0 < 1 - ‖w₀‖ ^ 2 := by nlinarith [_root_.norm_nonneg w₀]
      refine ⟨(1 - ‖w₀‖ ^ 2) ^ (-(1 / 2 : ℝ)) * ‖u₀‖, fun n z hz ↦ ?_⟩
      have hzw : ‖z‖ ≤ ‖w₀‖ := hmax hz
      exact (Complex.DiskHardySpace.norm_apply_le_two (H n) (hK hz)).trans
        (mul_le_mul (Real.rpow_le_rpow_of_nonpos h1w (by nlinarith [_root_.norm_nonneg z])
          (by norm_num)) (hH_norm n) (_root_.norm_nonneg _) (Real.rpow_nonneg h1w.le _))
  obtain ⟨φ, g_lim, hφ, hg_diff, hg_lim⟩ :=
    TauCeti.montel isOpen_ball (fun n ↦ (H n).differentiableOn) hlb
  have hpt_lim : ∀ z ∈ ball (0 : ℂ) 1, ‖u₀ z‖ ≤ ‖g_lim z‖ := fun z hz ↦ by
    have hc : ContinuousAt (fun t : ℝ ↦ u₀ ((t : ℂ) * z)) 1 :=
      (u₀.analyticAt hz).continuousAt.comp_of_eq (Continuous.continuousAt (by fun_prop))
        (one_mul z)
    have hlim_z : Tendsto (fun n : ℕ ↦ ‖u₀ ((ρ (φ n) : ℂ) * z)‖) atTop (𝓝 ‖u₀ z‖) := by
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        ((continuous_norm.tendsto _).comp
          (hc.tendsto.comp (hρ_tend1.mono_right nhdsWithin_le_nhds))).comp hφ.tendsto_atTop
    exact le_of_tendsto_of_tendsto hlim_z (hg_lim.tendsto_at hz).norm
      (Eventually.of_forall fun n ↦ hH_pt (φ n) z hz)
  have hnot_zero : ¬ ∀ z ∈ ball (0 : ℂ) 1, g_lim z = 0 := fun hall ↦ by
    have h0 := hpt_lim z₀ hz₀
    rw [hall z₀ hz₀, norm_zero] at h0
    exact (norm_pos_iff.mpr hu₀).not_ge h0
  have hg_nz : ∀ z ∈ ball (0 : ℂ) 1, g_lim z ≠ 0 :=
    TauCeti.hurwitz_forall_ne isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected
      (Eventually.of_forall fun n ↦ (H (φ n)).differentiableOn) hg_lim
      (Eventually.of_forall fun n z hz ↦ hH_nz (φ n) z hz).frequently hnot_zero
  have h_rad : ∀ r ∈ Ico (0 : ℝ) 1,
      Complex.DiskHardySpace.radialMean 2 g_lim r ≤ ‖u₀‖ ^ (2 : ℝ) := fun r hr ↦ by
    let B : ℝ := ((1 - r ^ 2) ^ (-(1 / 2 : ℝ)) * ‖u₀‖) ^ 2
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    have hdct : Tendsto (fun n ↦ Complex.DiskHardySpace.radialMean 2 (H (φ n)) r) atTop
        (𝓝 (Complex.DiskHardySpace.radialMean 2 g_lim r)) := by
      simp only [Complex.DiskHardySpace.radialMean_def]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) ?_ (integrable_const B) ?_ ?_
      · intro n
        have hcont : Continuous fun θ : AddCircle (1 : ℝ) ↦
            ‖H (φ n) ((r : ℂ) * circleChar θ)‖ ^ (2 : ℝ) :=
          (((H (φ n)).continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
            (mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const fun _ ↦ Or.inr zero_le_two
        exact hcont.aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (_root_.norm_nonneg _) _), Real.rpow_two]
        have h1 := Complex.DiskHardySpace.norm_apply_le_two (H (φ n))
          (mul_circleChar_mem_ball hr.1 hr.2 θ)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, norm_circleChar, mul_one] at h1
        exact pow_le_pow_left₀ (_root_.norm_nonneg _)
          (h1.trans (mul_le_mul_of_nonneg_left (hH_norm (φ n)) (Real.rpow_nonneg h1r.le _))) 2
      · exact Eventually.of_forall fun θ ↦
          ((Real.continuous_rpow_const zero_le_two).tendsto _).comp
            (hg_lim.tendsto_at (mul_circleChar_mem_ball hr.1 hr.2 θ)).norm
    exact le_of_tendsto hdct (Eventually.of_forall fun n ↦
      (hardy_radialMean_le_norm_rpow two_pos (H (φ n)) hr).trans
        (Real.rpow_le_rpow (hardy_norm_nonneg 2 _) (hH_norm (φ n)) zero_le_two))
  let u : Complex.DiskHardySpace 2 :=
    Complex.DiskHardySpace.mkOfDifferentiableOn g_lim hg_diff
      ((Complex.DiskHardySpace.satisfiesHardyBound_iff 2 g_lim).mpr ⟨‖u₀‖ ^ (2 : ℝ), h_rad⟩)
  refine ⟨u, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]; exact hg_nz z hz
  · rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]; exact hpt_lim z hz
  · refine hardy_norm_le_of_forall_radialMean_le two_pos u (hardy_norm_nonneg 2 u₀) fun r hr ↦ ?_
    have heq : Complex.DiskHardySpace.radialMean 2 u r =
        Complex.DiskHardySpace.radialMean 2 g_lim r := by
      simp only [Complex.DiskHardySpace.radialMean_def]; congr 1; funext θ
      rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _
        (mul_circleChar_mem_ball hr.1 hr.2 θ)]
    rw [heq]; exact h_rad r hr

/-- **Zero-free $H^2$ majorant**: every nontrivial `f : Complex.DiskHardySpace p` (`0 < p`) admits
a nowhere-vanishing `u : Complex.DiskHardySpace 2` on `Metric.ball 0 1` with `‖f z‖ ^ p ≤ ‖u z‖ ^ 2`
and `‖u‖ ^ 2 ≤ ‖f‖ ^ p`. -/
theorem exists_zeroFree_diskHardySpaceTwo_majorant {p : ℝ} (hp : 0 < p)
    (f : Complex.DiskHardySpace p) (hf : ∃ z₀ ∈ ball (0 : ℂ) 1, f z₀ ≠ 0) :
    ∃ u : Complex.DiskHardySpace 2,
      (∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ ^ p ≤ ‖u z‖ ^ 2) ∧ ‖u‖ ^ 2 ≤ ‖f‖ ^ p := by
  obtain ⟨z₀, hz₀, hfz₀⟩ := hf
  obtain ⟨u₀, hu₀_pt, hu₀_norm⟩ := exists_diskHardySpaceTwo_majorant hp f
  have hu₀_nz : u₀ z₀ ≠ 0 := fun h0 ↦ by
    have hpos : 0 < ‖f z₀‖ ^ p := Real.rpow_pos_of_pos (norm_pos_iff.mpr hfz₀) p
    have hle := hu₀_pt z₀ hz₀
    rw [h0, norm_zero, sq, mul_zero] at hle
    linarith
  obtain ⟨u, hu_nz, hu_pt, hu_norm⟩ := exists_zeroFree_diskHardySpaceTwo_of_two u₀ hz₀ hu₀_nz
  refine ⟨u, hu_nz, fun z hz ↦ (hu₀_pt z hz).trans
    (pow_le_pow_left₀ (_root_.norm_nonneg _) (hu_pt z hz) 2),
    (pow_le_pow_left₀ (hardy_norm_nonneg 2 u) hu_norm 2).trans hu₀_norm⟩

/-- **Halving product factorization ($H^p = H^{2p} \cdot H^{2p}$)**: for all `0 < p` and
`f : Complex.DiskHardySpace p`, there exist `v₁ v₂ : Complex.DiskHardySpace (2 * p)` such that
`f z = v₁ z * v₂ z` on `Metric.ball 0 1` and `‖v₁‖ ^ (2 * p) ≤ ‖f‖ ^ p`,
`‖v₂‖ ^ (2 * p) ≤ ‖f‖ ^ p`. -/
theorem exists_diskHardySpace_mul_factorization {p : ℝ} (hp : 0 < p)
    (f : Complex.DiskHardySpace p) :
    ∃ v₁ v₂ : Complex.DiskHardySpace (2 * p),
      (∀ z ∈ ball (0 : ℂ) 1, f z = v₁ z * v₂ z) ∧
      ‖v₁‖ ^ (2 * p) ≤ ‖f‖ ^ p ∧ ‖v₂‖ ^ (2 * p) ≤ ‖f‖ ^ p := by
  have h2p : 0 < 2 * p := by positivity
  let _ : Fact (0 < 2 * p) := ⟨h2p⟩
  by_cases hf0 : ∀ z ∈ ball (0 : ℂ) 1, f z = 0
  · refine ⟨0, 0, fun z hz ↦ by rw [hf0 z hz, diskHardy_zero_apply, zero_mul], ?_, ?_⟩ <;>
      · rw [Complex.DiskHardySpace.norm_eq_toPolydisc,
          show (0 : Complex.DiskHardySpace (2 * p)).toPolydisc = 0 from rfl,
          PolydiscHardy.norm_zero, Real.zero_rpow h2p.ne']
        exact Real.rpow_nonneg (hardy_norm_nonneg p f) p
  · push Not at hf0
    obtain ⟨u, hu_nz, hu_pt, hu_norm⟩ := exists_zeroFree_diskHardySpaceTwo_majorant hp f hf0
    have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
      have : ContractibleSpace (ball (0 : ℂ) 1) :=
        Convex.contractibleSpace (convex_ball 0 1) (nonempty_ball.mpr zero_lt_one)
      exact SimplyConnectedSpace.ofContractible _
    obtain ⟨L, hL_diff, hL_eq⟩ := TauCeti.exists_differentiableOn_eqOn_exp_comp hsc isOpen_ball
      u.differentiableOn (fun ⟨z, hz, hz0⟩ ↦ hu_nz z hz hz0)
    let g₂ : ℂ → ℂ := fun z ↦ Complex.exp (((1 / p : ℝ) : ℂ) * L z)
    let g₁ : ℂ → ℂ := fun z ↦ f z / g₂ z
    have hg₂_diff : DifferentiableOn ℂ g₂ (ball (0 : ℂ) 1) := fun z hz ↦
      ((hL_diff z hz).const_mul ((1 / p : ℝ) : ℂ)).cexp
    have hg₁_diff : DifferentiableOn ℂ g₁ (ball (0 : ℂ) 1) :=
      f.differentiableOn.div hg₂_diff fun _ _ ↦ Complex.exp_ne_zero _
    have hg₂_pow : ∀ z ∈ ball (0 : ℂ) 1, ‖g₂ z‖ ^ (2 * p) = ‖u z‖ ^ 2 := fun z hz ↦ by
      have hu_exp : Complex.exp (L z) = u z := hL_eq hz
      have hre : (((1 / p : ℝ) : ℂ) * L z).re = (1 / p) * (L z).re := by simp
      rw [← hu_exp, Complex.norm_exp, Complex.norm_exp, hre,
        ← Real.exp_mul, ← Real.exp_nat_mul, Nat.cast_ofNat]
      congr 1; field_simp [hp.ne']
    have hg₁_pow : ∀ z ∈ ball (0 : ℂ) 1, ‖g₁ z‖ ^ (2 * p) ≤ ‖f z‖ ^ p := fun z hz ↦ by
      have hu_pos : 0 < ‖u z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hu_nz z hz))
      have hf2p : ‖f z‖ ^ (2 * p) = ‖f z‖ ^ p * ‖f z‖ ^ p := by
        rw [← Real.rpow_add' (_root_.norm_nonneg _) (by positivity)]; congr 1; ring
      dsimp only [g₁]
      rw [norm_div, Real.div_rpow (_root_.norm_nonneg _) (_root_.norm_nonneg _), hg₂_pow z hz,
        hf2p, mul_div_right_comm]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (_root_.norm_nonneg _) p)
        ((div_le_one hu_pos).mpr (hu_pt z hz))
    have hg₂_mean : ∀ r ∈ Ico (0 : ℝ) 1,
        Complex.DiskHardySpace.radialMean (2 * p) g₂ r ≤ ‖f‖ ^ p := fun r hr ↦ by
      have heq : Complex.DiskHardySpace.radialMean (2 * p) g₂ r =
          Complex.DiskHardySpace.radialMean 2 u r := by
        simp only [Complex.DiskHardySpace.radialMean_def]; congr 1; funext θ
        rw [hg₂_pow _ (mul_circleChar_mem_ball hr.1 hr.2 θ), Real.rpow_two]
      rw [heq]
      exact (hardy_radialMean_le_norm_rpow two_pos u hr).trans
        (by rwa [Real.rpow_two])
    have hg₁_mean : ∀ r ∈ Ico (0 : ℝ) 1,
        Complex.DiskHardySpace.radialMean (2 * p) g₁ r ≤ ‖f‖ ^ p := fun r hr ↦ by
      rw [Complex.DiskHardySpace.radialMean_def]
      have hi1 : Integrable (fun θ ↦ ‖g₁ ((r : ℂ) * circleChar θ)‖ ^ (2 * p))
          unitCircleMeasure :=
        (((hg₁_diff.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
          (mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const
          fun _ ↦ Or.inr h2p.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable (fun θ ↦ ‖f ((r : ℂ) * circleChar θ)‖ ^ p) unitCircleMeasure :=
        (((f.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
          (mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const
          fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      exact (integral_mono hi1 hi2 fun θ ↦
        hg₁_pow _ (mul_circleChar_mem_ball hr.1 hr.2 θ)).trans
        (hardy_radialMean_le_norm_rpow hp f hr)
    let v₁ : Complex.DiskHardySpace (2 * p) :=
      Complex.DiskHardySpace.mkOfDifferentiableOn g₁ hg₁_diff
        ((Complex.DiskHardySpace.satisfiesHardyBound_iff (2 * p) _).mpr ⟨‖f‖ ^ p, hg₁_mean⟩)
    let v₂ : Complex.DiskHardySpace (2 * p) :=
      Complex.DiskHardySpace.mkOfDifferentiableOn g₂ hg₂_diff
        ((Complex.DiskHardySpace.satisfiesHardyBound_iff (2 * p) _).mpr ⟨‖f‖ ^ p, hg₂_mean⟩)
    have hnorm_le : ∀ (v : Complex.DiskHardySpace (2 * p)) (g : ℂ → ℂ),
        (∀ z ∈ ball (0 : ℂ) 1, v z = g z) →
        (∀ r ∈ Ico (0 : ℝ) 1, Complex.DiskHardySpace.radialMean (2 * p) g r ≤ ‖f‖ ^ p) →
        ‖v‖ ^ (2 * p) ≤ ‖f‖ ^ p := fun v g hv hg ↦ by
      rw [hardy_norm_rpow_eq_iSup h2p v]
      refine ciSup_le fun r ↦ ?_
      have heq : Complex.DiskHardySpace.radialMean (2 * p) v r.1 =
          Complex.DiskHardySpace.radialMean (2 * p) g r.1 := by
        simp only [Complex.DiskHardySpace.radialMean_def]; congr 1; funext θ
        rw [hv _ (mul_circleChar_mem_ball r.2.1 r.2.2 θ)]
      rw [heq]; exact hg r.1 r.2
    refine ⟨v₁, v₂, fun z hz ↦ ?_,
      hnorm_le v₁ g₁ (fun _ hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz)
        hg₁_mean,
      hnorm_le v₂ g₂ (fun _ hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz)
        hg₂_mean⟩
    rw [Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
    exact (div_mul_cancel₀ (f z) (Complex.exp_ne_zero _)).symm

private lemma exists_diskHardySpace_mul_le {q : ℝ} (hq : 0 < q)
    (a b : Complex.DiskHardySpace (2 * q)) :
    ∃ w : Complex.DiskHardySpace q,
      (∀ z ∈ ball (0 : ℂ) 1, w z = a z * b z) ∧ ‖w‖ ≤ ‖a‖ * ‖b‖ := by
  have h2q : 0 < 2 * q := by positivity
  have hmean : ∀ r ∈ Ico (0 : ℝ) 1,
      Complex.DiskHardySpace.radialMean q (fun z ↦ a z * b z) r ≤ (‖a‖ * ‖b‖) ^ q := fun r hr ↦ by
    have hc : ∀ v : Complex.DiskHardySpace (2 * q), Continuous (fun θ : AddCircle (1 : ℝ) ↦
        ‖v ((r : ℂ) * circleChar θ)‖ₑ ^ q) := fun v ↦
      (ENNReal.continuous_rpow_const (y := q)).comp
        (v.continuousOn.comp_continuous (continuous_const.mul continuous_circleChar)
          (mul_circleChar_mem_ball hr.1 hr.2)).eNorm
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq unitCircleMeasure
      (Real.holderConjugate_iff.mpr ⟨one_lt_two, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
      (hc a).aemeasurable (hc b).aemeasurable
    have hl_eq : ∀ (s : ℝ) (hs : 0 ≤ s) (g : ℂ → ℂ), ContinuousOn g (ball (0 : ℂ) 1) →
        (∫⁻ θ, ‖g ((r : ℂ) * circleChar θ)‖ₑ ^ s ∂unitCircleMeasure) =
          ENNReal.ofReal (Complex.DiskHardySpace.radialMean s g r) := fun s hs g hg ↦ by
      have hint : Integrable (fun θ ↦ ‖g ((r : ℂ) * circleChar θ)‖ ^ s) unitCircleMeasure :=
        (((hg.comp_continuous (continuous_const.mul continuous_circleChar)
          (mul_circleChar_mem_ball hr.1 hr.2)).norm).rpow_const
          fun _ ↦ Or.inr hs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [Complex.DiskHardySpace.radialMean_def, ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (_root_.norm_nonneg _) s)]
      exact lintegral_congr fun θ ↦ by
        rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (_root_.norm_nonneg _) hs]
    have hl_eq2 : ∀ v : Complex.DiskHardySpace (2 * q),
        ∫⁻ θ, (‖v ((r : ℂ) * circleChar θ)‖ₑ ^ q) ^ (2 : ℝ) ∂unitCircleMeasure =
          ENNReal.ofReal (Complex.DiskHardySpace.radialMean (2 * q) v r) := fun v ↦ by
      rw [← hl_eq (2 * q) h2q.le v v.continuousOn]
      exact lintegral_congr fun θ ↦ by rw [← ENNReal.rpow_mul, mul_comm q 2]
    have hlhs : ∫⁻ θ, ((fun θ ↦ ‖a ((r : ℂ) * circleChar θ)‖ₑ ^ q) *
        (fun θ ↦ ‖b ((r : ℂ) * circleChar θ)‖ₑ ^ q)) θ ∂unitCircleMeasure =
        ENNReal.ofReal (Complex.DiskHardySpace.radialMean q (fun z ↦ a z * b z) r) := by
      rw [← hl_eq q hq.le (fun z ↦ a z * b z) (a.continuousOn.mul b.continuousOn)]
      exact lintegral_congr fun θ ↦ by
        rw [Pi.mul_apply, ← ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← eNorm_mul]
    have h05 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    rw [hlhs, hl_eq2 a, hl_eq2 b,
      ENNReal.ofReal_rpow_of_nonneg (Complex.DiskHardySpace.radialMean_nonneg (2 * q) a r) h05,
      ENNReal.ofReal_rpow_of_nonneg (Complex.DiskHardySpace.radialMean_nonneg (2 * q) b r) h05,
      ← ENNReal.ofReal_mul
        (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg (2 * q) a r) _)] at hcs
    have hcs_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
      (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg (2 * q) a r) _)
      (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg (2 * q) b r) _))).mp hcs
    refine hcs_real.trans ((mul_le_mul
      (Real.rpow_le_rpow (Complex.DiskHardySpace.radialMean_nonneg _ a r)
        (hardy_radialMean_le_norm_rpow h2q a hr) h05)
      (Real.rpow_le_rpow (Complex.DiskHardySpace.radialMean_nonneg _ b r)
        (hardy_radialMean_le_norm_rpow h2q b hr) h05)
      (Real.rpow_nonneg (Complex.DiskHardySpace.radialMean_nonneg _ b r) _)
      (Real.rpow_nonneg (Real.rpow_nonneg (hardy_norm_nonneg (2 * q) a) _) _)).trans_eq ?_)
    rw [← Real.rpow_mul (hardy_norm_nonneg (2 * q) a),
      ← Real.rpow_mul (hardy_norm_nonneg (2 * q) b),
      show 2 * q * (1 / 2 : ℝ) = q by ring,
      Real.mul_rpow (hardy_norm_nonneg (2 * q) a) (hardy_norm_nonneg (2 * q) b)]
  let w : Complex.DiskHardySpace q :=
    Complex.DiskHardySpace.mkOfDifferentiableOn (fun z ↦ a z * b z)
      (a.differentiableOn.mul b.differentiableOn)
      ((Complex.DiskHardySpace.satisfiesHardyBound_iff q _).mpr ⟨(‖a‖ * ‖b‖) ^ q, hmean⟩)
  have hw_val : ∀ z ∈ ball (0 : ℂ) 1, w z = a z * b z :=
    fun _ hz ↦ Complex.DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
  refine ⟨w, hw_val, hardy_norm_le_of_forall_radialMean_le hq w
    (mul_nonneg (hardy_norm_nonneg _ a) (hardy_norm_nonneg _ b)) fun r hr ↦ ?_⟩
  have heq : Complex.DiskHardySpace.radialMean q w r =
      Complex.DiskHardySpace.radialMean q (fun z ↦ a z * b z) r := by
    simp only [Complex.DiskHardySpace.radialMean_def]; congr 1; funext θ
    rw [hw_val _ (mul_circleChar_mem_ball hr.1 hr.2 θ)]
  rw [heq]; exact hmean r hr

private lemma tendsto_norm_sub_hardyRadDil_aux (k : ℕ) :
    ∀ {p : ℝ} (hp : 0 < p), 1 ≤ (2 : ℝ) ^ k * p → ∀ f : Complex.DiskHardySpace p,
      let _ : Fact (0 < p) := ⟨hp⟩
      Tendsto (fun r : ℝ ↦
        if hr : r ∈ Ico (0 : ℝ) 1 then ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0)
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  induction k with
  | zero =>
    intro p hp hk f
    have hp1 : 1 ≤ p := by simpa using hk
    let _ : Fact (1 ≤ p) := ⟨hp1⟩
    let _ : Fact (0 < p) := ⟨hp⟩
    have hlim := Metric.tendsto_nhdsWithin_nhds.mp (Complex.DiskHardySpace.tendsto_radDil p f)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := hlim ε hε
    filter_upwards [Ioo_mem_nhdsLT (by linarith : 1 - δ < 1),
      Ico_mem_nhdsLT zero_lt_one] with r hr_δ hr
    rw [dite_eq_left hr, Real.dist_eq, sub_zero,
      abs_of_nonneg (hardy_norm_nonneg p _)]
    have hdist : dist r 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hr.2])]; linarith [hr_δ.1]
    have hrad := hδ hr.2 hdist
    rw [dite_eq_left hr, dist_comm, dist_eq_norm] at hrad
    have heq : hardyRadDil p hp r hr.1 hr.2 f =
        Complex.DiskHardySpace.radDil p r hr.1 hr.2 f := by
      ext z hz
      rw [hardyRadDil_apply_of_mem p hp r hr.1 hr.2 f hz,
        Complex.DiskHardySpace.radDil_apply_of_mem r hr.1 hr.2 f hz]
    rwa [heq]
  | succ k ih =>
    intro p hp hk f
    let _ : Fact (0 < p) := ⟨hp⟩
    have h2p : 0 < 2 * p := by positivity
    let _ : Fact (0 < 2 * p) := ⟨h2p⟩
    have hk' : 1 ≤ (2 : ℝ) ^ k * (2 * p) := by
      rwa [pow_succ, mul_assoc] at hk
    obtain ⟨v₁, v₂, hfac, _, _⟩ := exists_diskHardySpace_mul_factorization hp f
    have hv₁ := ih h2p hk' v₁
    have hv₂ := ih h2p hk' v₂
    let C : ℝ := max 2 ((2 : ℝ) ^ (1 / p - 1))
    let B : ℝ → ℝ := fun r ↦
      C * ((if hr : r ∈ Ico (0 : ℝ) 1 then
          ‖v₁ - hardyRadDil (2 * p) h2p r hr.1 hr.2 v₁‖ else 0) * ‖v₂‖ +
        ‖v₁‖ * (if hr : r ∈ Ico (0 : ℝ) 1 then
          ‖v₂ - hardyRadDil (2 * p) h2p r hr.1 hr.2 v₂‖ else 0))
    have hB_lim : Tendsto B (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      simpa [B] using ((hv₁.mul_const ‖v₂‖).add (hv₂.const_mul ‖v₁‖)).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun r ↦ by
      by_cases hr : r ∈ Ico (0 : ℝ) 1
      · rw [dite_eq_left hr]; exact hardy_norm_nonneg p _
      · rw [dite_eq_right hr]) ?_ hB_lim
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
    simp only [B, dite_eq_left hr]
    obtain ⟨w₁, hw₁_val, hw₁_norm⟩ :=
      exists_diskHardySpace_mul_le hp (v₁ - hardyRadDil (2 * p) h2p r hr.1 hr.2 v₁) v₂
    obtain ⟨w₂, hw₂_val, hw₂_norm⟩ :=
      exists_diskHardySpace_mul_le hp (hardyRadDil (2 * p) h2p r hr.1 hr.2 v₁)
        (v₂ - hardyRadDil (2 * p) h2p r hr.1 hr.2 v₂)
    have hsplit : (f - hardyRadDil p hp r hr.1 hr.2 f).toPolydisc =
        w₁.toPolydisc + w₂.toPolydisc := by
      have heq_f : f - hardyRadDil p hp r hr.1 hr.2 f = w₁ + w₂ := by
        ext z hz
        rw [diskHardy_sub_apply, hardyRadDil_apply_of_mem p hp r hr.1 hr.2 f hz,
          hfac z hz, hfac _ (mul_mem_ball hr.1 hr.2 hz), diskHardy_add_apply,
          hw₁_val z hz, hw₂_val z hz, diskHardy_sub_apply, diskHardy_sub_apply,
          hardyRadDil_apply_of_mem (2 * p) h2p r hr.1 hr.2 v₁ hz,
          hardyRadDil_apply_of_mem (2 * p) h2p r hr.1 hr.2 v₂ hz]
        ring
      exact congrArg Complex.DiskHardySpace.toPolydisc heq_f
    calc ‖f - hardyRadDil p hp r hr.1 hr.2 f‖
        = ‖w₁.toPolydisc + w₂.toPolydisc‖ := by
          rw [Complex.DiskHardySpace.norm_eq_toPolydisc, hsplit]
      _ ≤ C * (‖w₁‖ + ‖w₂‖) := PolydiscHardy.norm_add_le_general w₁.toPolydisc w₂.toPolydisc
      _ ≤ C * (‖v₁ - hardyRadDil (2 * p) h2p r hr.1 hr.2 v₁‖ * ‖v₂‖ +
            ‖v₁‖ * ‖v₂ - hardyRadDil (2 * p) h2p r hr.1 hr.2 v₂‖) := by
          refine mul_le_mul_of_nonneg_left (add_le_add hw₁_norm ?_)
            (le_trans zero_le_two (le_max_left _ _))
          exact hw₂_norm.trans (mul_le_mul_of_nonneg_right
            (norm_hardyRadDil_le h2p hr.1 hr.2 v₁) (hardy_norm_nonneg _ _))

/-- **Strong radial dilation convergence for all `0 < p < ∞`**: for every `0 < p` and
`f : Complex.DiskHardySpace p`, `‖f - hardyRadDil p hp r hr.1 hr.2 f‖ → 0` as `r → 1⁻`. -/
theorem tendsto_norm_sub_hardyRadDil {p : ℝ} (hp : 0 < p) (f : Complex.DiskHardySpace p) :
    let _ : Fact (0 < p) := ⟨hp⟩
    Tendsto (fun r : ℝ ↦
      if hr : r ∈ Ico (0 : ℝ) 1 then ‖f - hardyRadDil p hp r hr.1 hr.2 f‖ else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / p) one_lt_two
  have hk' : 1 ≤ (2 : ℝ) ^ k * p := by
    have hmul := (div_lt_iff₀ hp).mp hk
    linarith
  exact tendsto_norm_sub_hardyRadDil_aux k hp hk' f

end RadialDilation

end Papers.arxiv_2203_12349

end
