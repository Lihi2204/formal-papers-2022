module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v1,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.Defs
public import Papers.arxiv_2208_03706.PrescribedZerosPotential

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Papers.arxiv_2208_03706.BasicProperties
import Papers.arxiv_2208_03706.BlaschkeFSpace
import Papers.arxiv_2208_03706.ForelliRudin
import Papers.arxiv_2208_03706.InterpolatingBlaschke
import Papers.arxiv_2208_03706.LemmaD
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# $s$-Carleson Measures via the Reciprocal of a Blaschke Product in $F(p, p-2, s)$

Formalizes the Möbius-invariant reciprocal-defect characterization of $s$-Carleson zero sequences
for Blaschke products in $F(p, p-2, s)$ under standard Lean axioms for Guanlong Bao and Fangqin
Ye, *"A Carleson type measure and a family of Möbius invariant function spaces"*
(`arXiv:2208.03706v1`).

## Main declarations
- **Guarded reciprocal-defect energy, conformal change of variables, and Nolder equivalence**:
  `blaschkeReciprocalEnergy`, `blaschkeReciprocalEnergy_def`,
  `blaschkeReciprocalEnergy_eq_iSup_diskAut`, `ae_ne_zero_of_isDiskBlaschkeProductWithZeros`,
  `lintegral_blaschkeReciprocal_eq_ofReal`, `blaschkeReciprocalEnergy_eq_iSup_ofReal`,
  `blaschkeReciprocalEnergy_eq_iSup_ofReal_of_blaschke`,
  `blaschkeReciprocalEnergy_eq_iSup_mobiusInvolution`,
  `iSup_lintegral_inv_norm_rpow_lt_top_iff_sub_one`,
  `iSup_lintegral_inv_norm_blaschke_rpow_lt_top_iff_sub_one`.
- **Necessity of $s$-Carleson zero measures from reciprocal-defect bounds**:
  `fSpaceEnergy_le_blaschkeReciprocalEnergy`, `memFSpace_of_blaschkeReciprocalEnergy_lt_top`,
  `isSCarlesonMeasure_of_blaschkeReciprocalEnergy_lt_top`,
  `isSCarlesonMeasure_radial_of_blaschkeReciprocalEnergy_lt_top`.
- **Finite-union interpolating decomposition and reciprocal-defect sufficiency**:
  `minUniformlySeparatedParts`, `minUniformlySeparatedParts_def`,
  `minUniformlySeparatedParts_le_of_partition`, `minUniformlySeparatedParts_spec`,
  `minUniformlySeparatedParts_eq_one_of_isUniformlySeparatedSeq`,
  `minUniformlySeparatedParts_eq_one_iff`, `blaschkeReciprocalEnergy_lt_top_of_partition`,
  `blaschkeReciprocalEnergy_lt_top`.
- **Main reciprocal characterization for separated Blaschke products and dyadic non-vacuity**:
  `blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_guarded`,
  `blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_ofReal`,
  `isSCarlesonMeasure_iff_blaschkeReciprocalEnergy_lt_top`,
  `isSCarlesonMeasure_iff_reciprocal_blaschke_integral_lt_top`,
  `isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_guarded_lt_top`,
  `isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_lt_top`,
  `dyadicRadialSeq_blaschkeReciprocal_benchmark`.

## Source correspondence
`main.tex` (`arXiv:2208.03706v1`), Section 3 (lines 344–510):
- Equations `\label{N condition1}` and `\label{N condition}` (lines 350–356):
  `iSup_lintegral_inv_norm_rpow_lt_top_iff_sub_one`,
  `iSup_lintegral_inv_norm_blaschke_rpow_lt_top_iff_sub_one`.
- Equation `\label{equivalent b}` (lines 437–440):
  `blaschkeReciprocalEnergy_eq_iSup_mobiusInvolution`.
- Lemma 3.1 (`\label{1  auxiliary}`, lines 369–387):
  `isSCarlesonMeasure_of_blaschkeReciprocalEnergy_lt_top` (established for all $0 < p < \infty$,
  $0 \le q < \infty$, and $0 < s < 1$, dropping the unneeded assumption $p + s > 1$).
- Lemma 3.2 (`\label{2  auxiliary}`, lines 420–489):
  `blaschkeReciprocalEnergy_lt_top_of_partition`, `blaschkeReciprocalEnergy_lt_top`.
- Theorem 3.3 (`\label{2main}`, lines 494–506):
  `isSCarlesonMeasure_iff_reciprocal_blaschke_integral_lt_top`,
  `isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_guarded_lt_top`,
  `isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_lt_top`.

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Guarded Reciprocal-Defect Integrals, Conformal CoV, and Nolder Equivalence -/

section GuardedReciprocalIntegrals

private lemma priv_diskArea_ae_mem_ball : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma priv_one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

private lemma priv_measurable_mobiusInvolution (a : ℂ) :
    Measurable (Complex.mobiusInvolution a) := by
  rw [funext (Complex.mobiusInvolution_def a)]; fun_prop

private lemma priv_rpow_add_le {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < p) :
    (x + y) ^ p ≤ 2 ^ p * (x ^ p + y ^ p) := by
  have h1 : x + y ≤ 2 * max x y := by linarith [le_max_left x y, le_max_right x y]
  have h2 : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases max_cases x y with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
    · linarith [Real.rpow_nonneg hy p]
    · linarith [Real.rpow_nonneg hx p]
  exact (Real.rpow_le_rpow (add_nonneg hx hy) h1 hp.le).trans
    ((Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))).trans_le
      (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg zero_le_two p)))

private lemma priv_diskArea_univ_le_one : Complex.diskArea Set.univ ≤ 1 := by
  rw [Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Complex.volume_ball]
  have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hpi, ENNReal.ofReal_one, one_pow, one_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le), inv_mul_cancel₀ Real.pi_pos.ne',
    ENNReal.ofReal_one]

private lemma priv_ae_comp_aut_ne_zero_of_ae_ne_zero {B φ : ℂ → ℂ}
    (hB : ∀ᵐ w ∂Complex.diskArea, B w ≠ 0) (hφ : IsDiskAutomorphism φ) :
    ∀ᵐ z ∂Complex.diskArea, B (φ z) ≠ 0 := by
  have hnull_w : volume ({w : ℂ | ¬ B w ≠ 0} ∩ ball (0 : ℂ) 1) = 0 := by
    have hae := ae_iff.mp hB
    rw [Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_ball, mul_eq_zero] at hae
    exact hae.resolve_left (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne'
  obtain ⟨E, hsub_E, hE_meas, hE_null⟩ := exists_measurable_superset_of_null hnull_w
  let E₀ : Set ℂ := E ∩ ball (0 : ℂ) 1
  have hE₀_meas : MeasurableSet E₀ := hE_meas.inter measurableSet_ball
  have hE₀_null : volume E₀ = 0 := measure_mono_null Set.inter_subset_left hE_null
  let g : ℂ → ℂ := Function.invFunOn φ (ball (0 : ℂ) 1)
  have hg : IsDiskAutomorphism g := hφ.invFunOn
  have himg_vol : volume (g '' E₀) = 0 := by
    rw [TauCeti.volume_image_eq_lintegral_enorm_deriv_sq (s := E₀)
      (fun w (hw : w ∈ E₀) ↦ hg.1.differentiableAt (isOpen_ball.mem_nhds hw.2))
      hE₀_meas.nullMeasurableSet (hg.injOn.mono Set.inter_subset_right),
      Measure.restrict_eq_zero.mpr hE₀_null, lintegral_zero_measure]
  have hsub : {z : ℂ | ¬ B (φ z) ≠ 0} ∩ ball (0 : ℂ) 1 ⊆ g '' E₀ := fun z ⟨hz0, hzb⟩ ↦
    ⟨φ z, ⟨hsub_E ⟨hz0, hφ.mapsTo hzb⟩, hφ.mapsTo hzb⟩, hφ.injOn.leftInvOn_invFunOn hzb⟩
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball, measure_mono_null hsub himg_vol, mul_zero]

/-- Every Blaschke product on $\mathbb{D}$ is nonvanishing `Complex.diskArea`-almost everywhere. -/
theorem ae_ne_zero_of_isDiskBlaschkeProductWithZeros {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    ∀ᵐ w ∂Complex.diskArea, B w ≠ 0 := by
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  have _ : Countable ι := countable_of_isBlaschkeSeq hz_bl
  have hsub : {w : ℂ | ¬ B w ≠ 0} ∩ ball (0 : ℂ) 1 ⊆ Set.range z := fun w ⟨hw0, hwb⟩ ↦ by
    have hBw0 : B w = 0 := Classical.not_not.mp hw0
    rw [hBeq w hwb, ← Complex.coe_blaschkeSeqHInfty_apply u hz_bl ⟨w, hwb⟩] at hBw0
    obtain ⟨k, hk⟩ := (Complex.coe_blaschkeSeqHInfty_eq_zero_iff u hz_bl ⟨w, hwb⟩).mp hBw0
    exact ⟨k, hk.symm⟩
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    measure_mono_null hsub ((Set.countable_range z).measure_zero volume), mul_zero]

/-- Möbius-invariant reciprocal-defect energy functional
$\sup_{\varphi \in \mathrm{Aut}(\mathbb{D})} \int_{\mathbb{D}}
\frac{(1 - \|B(\varphi(z))\|)^p}{\|B(\varphi(z))\|^q} (1 - \|z\|^2)^{s - 2}\,dm(z)$
valued in `ℝ≥0∞`, using extended division in `ℝ≥0∞` to guard zeros of $B \circ \varphi$. -/
def blaschkeReciprocalEnergy (p q s : ℝ) (B : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
    ∫⁻ z, ENNReal.ofReal ((1 - ‖B (φ z)‖) ^ p) / ENNReal.ofReal (‖B (φ z)‖ ^ q) *
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea

/-- Unfolding identity for `blaschkeReciprocalEnergy`. -/
theorem blaschkeReciprocalEnergy_def (p q s : ℝ) (B : ℂ → ℂ) :
    blaschkeReciprocalEnergy p q s B =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ z, ENNReal.ofReal ((1 - ‖B (φ z)‖) ^ p) / ENNReal.ofReal (‖B (φ z)‖ ^ q) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := rfl

/-- Equivalence of `blaschkeReciprocalEnergy` with the supremum indexed over the bundled group
`DiskAut`. -/
theorem blaschkeReciprocalEnergy_eq_iSup_diskAut (p q s : ℝ) (B : ℂ → ℂ) :
    blaschkeReciprocalEnergy p q s B =
      ⨆ φ : DiskAut,
        ∫⁻ z, ENNReal.ofReal ((1 - ‖B (φ z)‖) ^ p) / ENNReal.ofReal (‖B (φ z)‖ ^ q) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := by
  rw [blaschkeReciprocalEnergy_def]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) (iSup_le fun φ ↦
    le_iSup₂_of_le (φ : ℂ → ℂ) φ.isDiskAutomorphism le_rfl)
  let ψ : DiskAut := DiskAut.ofIsDiskAutomorphism φ hφ
  refine le_iSup_of_le ψ (le_of_eq (lintegral_congr_ae ?_))
  filter_upwards [priv_diskArea_ae_mem_ball] with z hz
  rw [DiskAut.ofIsDiskAutomorphism_apply_of_mem hφ hz]

/-- Whenever $B$ is nonvanishing `Complex.diskArea`-almost everywhere and $\varphi \in
\mathrm{Aut}(\mathbb{D})$, the guarded `ℝ≥0∞`-quotient integrand agrees almost everywhere with the
real-valued quotient integrand under `ENNReal.ofReal`. -/
theorem lintegral_blaschkeReciprocal_eq_ofReal (p q s : ℝ) {B φ : ℂ → ℂ}
    (hB : ∀ᵐ w ∂Complex.diskArea, B w ≠ 0) (hφ : IsDiskAutomorphism φ) :
    (∫⁻ z, ENNReal.ofReal ((1 - ‖B (φ z)‖) ^ p) / ENNReal.ofReal (‖B (φ z)‖ ^ q) *
        ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea) =
      ∫⁻ z, ENNReal.ofReal (((1 - ‖B (φ z)‖) ^ p / ‖B (φ z)‖ ^ q) *
        (1 - ‖z‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := by
  refine lintegral_congr_ae ?_
  filter_upwards [priv_diskArea_ae_mem_ball, priv_ae_comp_aut_ne_zero_of_ae_ne_zero hB hφ]
    with z hz hBne
  set x : ℝ := (1 - ‖B (φ z)‖) ^ p
  set y : ℝ := ‖B (φ z)‖ ^ q
  set w : ℝ := (1 - ‖z‖ ^ 2) ^ (s - 2)
  have hy : 0 < y := Real.rpow_pos_of_pos (norm_pos_iff.mpr hBne) q
  have hw : 0 < w := Real.rpow_pos_of_pos (priv_one_sub_norm_sq_pos hz) (s - 2)
  rcases le_or_gt 0 x with hx | hx
  · rw [← ENNReal.ofReal_div_of_pos hy, ← ENNReal.ofReal_mul (div_nonneg hx hy.le)]
  · rw [ENNReal.ofReal_of_nonpos hx.le, ENNReal.zero_div, zero_mul,
      ENNReal.ofReal_of_nonpos (mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hx hy) hw).le]

/-- When $B$ is nonvanishing `Complex.diskArea`-almost everywhere, `blaschkeReciprocalEnergy`
agrees with the supremum of the unguarded `ENNReal.ofReal` quotient integral. -/
theorem blaschkeReciprocalEnergy_eq_iSup_ofReal (p q s : ℝ) {B : ℂ → ℂ}
    (hB : ∀ᵐ w ∂Complex.diskArea, B w ≠ 0) :
    blaschkeReciprocalEnergy p q s B =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ z, ENNReal.ofReal (((1 - ‖B (φ z)‖) ^ p / ‖B (φ z)‖ ^ q) *
          (1 - ‖z‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := by
  rw [blaschkeReciprocalEnergy_def]
  exact iSup_congr fun φ ↦ iSup_congr fun hφ ↦ lintegral_blaschkeReciprocal_eq_ofReal p q s hB hφ

/-- Specialization of `blaschkeReciprocalEnergy_eq_iSup_ofReal` to any Blaschke product $B$ on
$\mathbb{D}$. -/
theorem blaschkeReciprocalEnergy_eq_iSup_ofReal_of_blaschke (p q s : ℝ)
    {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ} (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    blaschkeReciprocalEnergy p q s B =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal (((1 - ‖B (φ w)‖) ^ p / ‖B (φ w)‖ ^ q) *
          (1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea :=
  blaschkeReciprocalEnergy_eq_iSup_ofReal p q s (ae_ne_zero_of_isDiskBlaschkeProductWithZeros hB)

private lemma priv_lintegral_blaschkeReciprocal_aut_eq (p q s : ℝ) (B : ℂ → ℂ) {φ : ℂ → ℂ}
    (hφ : IsDiskAutomorphism φ) :
    (∫⁻ w, ENNReal.ofReal ((1 - ‖B (φ w)‖) ^ p) / ENNReal.ofReal (‖B (φ w)‖ ^ q) *
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea) =
      ∫⁻ z, ENNReal.ofReal ((1 - ‖B z‖) ^ p) / ENNReal.ofReal (‖B z‖ ^ q) *
        ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution (φ 0) z‖ ^ 2) ^ s *
          (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) ∂Complex.diskArea := by
  rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]; congr 1
  have hcov := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun w hw ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hw)) measurableSet_ball hφ.injOn
    (fun z ↦ ENNReal.ofReal ((1 - ‖B z‖) ^ p) / ENNReal.ofReal (‖B z‖ ^ q) *
      ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution (φ 0) z‖ ^ 2) ^ s *
        (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)))
  rw [hφ.bijOn.image_eq] at hcov; rw [hcov]
  refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have hw_pos := priv_one_sub_norm_sq_pos hw
  have hsp := norm_deriv_aut_mul_one_sub_sq hφ hw
  have hd_pos : 0 < ‖deriv φ w‖ :=
    pos_of_mul_pos_left (hsp.symm ▸ priv_one_sub_norm_sq_pos (hφ.mapsTo hw)) hw_pos.le
  have hiso : ‖Complex.mobiusInvolution (φ 0) (φ w)‖ = ‖w‖ := by
    rw [← pseudoHyperbolicExpr_eq_norm_mobiusInvolution,
      pseudoHyperbolicExpr_aut_eq hφ (mem_ball_self zero_lt_one) hw,
      TauCeti.pseudoHyperbolicExpr_zero_left]
  rw [mul_left_comm (‖deriv φ w‖ₑ ^ 2), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg _), hiso]
  congr 2
  rw [← hsp, Real.mul_rpow hd_pos.le hw_pos.le,
    show ‖deriv φ w‖ ^ 2 *
        ((1 - ‖w‖ ^ 2) ^ s * (‖deriv φ w‖ ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ))) =
      (‖deriv φ w‖ ^ (2 : ℝ) * ‖deriv φ w‖ ^ (-2 : ℝ)) *
        ((1 - ‖w‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)) by rw [Real.rpow_two]; ring,
    ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul,
    ← Real.rpow_add hw_pos, ← sub_eq_add_neg]

/-- Conformal change-of-variables representation of `blaschkeReciprocalEnergy` as a supremum over
Möbius involutions $\sigma_a$ ($a \in \mathbb{D}$). -/
theorem blaschkeReciprocalEnergy_eq_iSup_mobiusInvolution (p q s : ℝ) (B : ℂ → ℂ) :
    blaschkeReciprocalEnergy p q s B =
      ⨆ a ∈ ball (0 : ℂ) 1,
        ∫⁻ z, ENNReal.ofReal ((1 - ‖B z‖) ^ p) / ENNReal.ofReal (‖B z‖ ^ q) *
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s *
            (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) ∂Complex.diskArea := by
  let I (a : ℂ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal ((1 - ‖B z‖) ^ p) / ENNReal.ofReal (‖B z‖ ^ q) *
    ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s *
      (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) ∂Complex.diskArea
  rw [blaschkeReciprocalEnergy_def]
  refine le_antisymm (iSup₂_le fun φ hφ ↦ ?_) (iSup₂_le fun a ha ↦ ?_)
  · rw [priv_lintegral_blaschkeReciprocal_aut_eq p q s B hφ]
    exact le_biSup I (hφ.mapsTo (mem_ball_self zero_lt_one))
  · have hcov := priv_lintegral_blaschkeReciprocal_aut_eq p q s B
      (isDiskAutomorphism_mobiusInvolution ha)
    rw [Complex.mobiusInvolution_zero_right] at hcov
    exact hcov ▸ le_iSup₂_of_le (Complex.mobiusInvolution a)
      (isDiskAutomorphism_mobiusInvolution ha) le_rfl

/-- Equivalence of the Möbius-invariant reciprocal area-integral finiteness conditions
$\sup_{\varphi \in \mathrm{Aut}(\mathbb{D})} \int_{\mathbb{D}} \|B(\varphi(z))\|^{-p}\,dm(z) <
\infty$ and
$\sup_{\varphi \in \mathrm{Aut}(\mathbb{D})} \int_{\mathbb{D}} (\|B(\varphi(z))\|^{-1} - 1)^p\,dm(z)
< \infty$
for any $p > 0$ and any function $B$ bounded by $1$ on $\mathbb{D}$ and nonvanishing
`Complex.diskArea`-almost everywhere. -/
theorem iSup_lintegral_inv_norm_rpow_lt_top_iff_sub_one {p : ℝ} (hp : 0 < p) {B : ℂ → ℂ}
    (hB_le : ∀ w ∈ ball (0 : ℂ) 1, ‖B w‖ ≤ 1) (hB_ne : ∀ᵐ w ∂Complex.diskArea, B w ≠ 0) :
    (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ z, (ENNReal.ofReal (‖B (φ z)‖ ^ p))⁻¹ ∂Complex.diskArea) < ⊤ ↔
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ z, ENNReal.ofReal ((‖B (φ z)‖⁻¹ - 1) ^ p) ∂Complex.diskArea) < ⊤ := by
  constructor
  · refine lt_of_le_of_lt (iSup₂_mono fun φ hφ ↦ lintegral_mono_ae ?_)
    filter_upwards [priv_diskArea_ae_mem_ball, priv_ae_comp_aut_ne_zero_of_ae_ne_zero hB_ne hφ]
      with z hz hne
    have ht_pos : 0 < ‖B (φ z)‖ := norm_pos_iff.mpr hne
    have ht_le1 : ‖B (φ z)‖ ≤ 1 := hB_le _ (hφ.mapsTo hz)
    have hinv_ge1 : 1 ≤ ‖B (φ z)‖⁻¹ := (one_le_inv₀ ht_pos).mpr ht_le1
    rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht_pos p), ← Real.inv_rpow ht_pos.le]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by linarith) (by linarith) hp.le)
  · intro hlt
    set S : ℝ≥0∞ := ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
      ∫⁻ z, ENNReal.ofReal ((‖B (φ z)‖⁻¹ - 1) ^ p) ∂Complex.diskArea
    refine lt_of_le_of_lt (b := ENNReal.ofReal (2 ^ p) * (S + 1)) (iSup₂_le fun φ hφ ↦ ?_)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr ⟨hlt, ENNReal.one_lt_top⟩))
    have hpt : ∀ᵐ z ∂Complex.diskArea,
        (ENNReal.ofReal (‖B (φ z)‖ ^ p))⁻¹ ≤
          ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal ((‖B (φ z)‖⁻¹ - 1) ^ p) + 1) := by
      filter_upwards [priv_diskArea_ae_mem_ball, priv_ae_comp_aut_ne_zero_of_ae_ne_zero hB_ne hφ]
        with z hz hne
      have ht_pos : 0 < ‖B (φ z)‖ := norm_pos_iff.mpr hne
      have ht_le1 : ‖B (φ z)‖ ≤ 1 := hB_le _ (hφ.mapsTo hz)
      have hsub_nn : 0 ≤ ‖B (φ z)‖⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ ht_pos).mpr ht_le1)
      have hrp : (‖B (φ z)‖ ^ p)⁻¹ ≤ 2 ^ p * ((‖B (φ z)‖⁻¹ - 1) ^ p + 1) := by
        rw [← Real.inv_rpow ht_pos.le]
        nth_rw 1 [show ‖B (φ z)‖⁻¹ = (‖B (φ z)‖⁻¹ - 1) + 1 by ring]
        exact (priv_rpow_add_le hsub_nn zero_le_one hp).trans_eq (by rw [Real.one_rpow])
      rw [← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos ht_pos p), ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add (Real.rpow_nonneg hsub_nn p) zero_le_one,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two p)]
      exact ENNReal.ofReal_le_ofReal hrp
    calc ∫⁻ z, (ENNReal.ofReal (‖B (φ z)‖ ^ p))⁻¹ ∂Complex.diskArea
        ≤ ∫⁻ z, ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal ((‖B (φ z)‖⁻¹ - 1) ^ p) + 1) ∂Complex.diskArea :=
          lintegral_mono_ae hpt
      _ = ENNReal.ofReal (2 ^ p) *
            ((∫⁻ z, ENNReal.ofReal ((‖B (φ z)‖⁻¹ - 1) ^ p) ∂Complex.diskArea) +
              Complex.diskArea Set.univ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, lintegral_const, one_mul]
      _ ≤ ENNReal.ofReal (2 ^ p) * (S + 1) := by
          have hle_S : ∫⁻ z, ENNReal.ofReal ((‖B (φ z)‖⁻¹ - 1) ^ p) ∂Complex.diskArea ≤ S :=
            le_iSup₂ (f := fun ψ (_ : IsDiskAutomorphism ψ) ↦
              ∫⁻ z, ENNReal.ofReal ((‖B (ψ z)‖⁻¹ - 1) ^ p) ∂Complex.diskArea) φ hφ
          exact mul_le_mul_right (add_le_add hle_S priv_diskArea_univ_le_one) _

/-- Specialization of `iSup_lintegral_inv_norm_rpow_lt_top_iff_sub_one` to any Blaschke product $B$
on $\mathbb{D}$ ($p > 0$). -/
theorem iSup_lintegral_inv_norm_blaschke_rpow_lt_top_iff_sub_one {p : ℝ} (hp : 0 < p)
    {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ} (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, (ENNReal.ofReal (‖B (φ w)‖ ^ p))⁻¹ ∂Complex.diskArea) < ⊤ ↔
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal ((‖B (φ w)‖⁻¹ - 1) ^ p) ∂Complex.diskArea) < ⊤ :=
  iSup_lintegral_inv_norm_rpow_lt_top_iff_sub_one hp
    (fun _ hw ↦ hB.isDiskInnerFunction.norm_le_one hw)
    (ae_ne_zero_of_isDiskBlaschkeProductWithZeros hB)

end GuardedReciprocalIntegrals

/-! ### 2. Necessity: Reciprocal-Defect Finiteness Implies $s$-Carleson Zero Measure -/

section ReciprocalEnergyNecessity

private lemma priv_le_div_of_le_one {x y : ℝ≥0∞} (hy : y ≤ 1) : x ≤ x / y :=
  (div_one x).symm.trans_le (ENNReal.div_le_div_left hy x)

/-- Schwarz–Pick upper bound controlling `fSpaceEnergy p s g` by `blaschkeReciprocalEnergy p q s g`
for any holomorphic function $g$ on $\mathbb{D}$ with $\|g\| \le 1$, $p > 0$, and $q \ge 0$. -/
theorem fSpaceEnergy_le_blaschkeReciprocalEnergy {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (s : ℝ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    fSpaceEnergy p s g ≤ ENNReal.ofReal (2 ^ p) * blaschkeReciprocalEnergy p q s g := by
  rw [fSpaceEnergy_def, blaschkeReciprocalEnergy_eq_iSup_mobiusInvolution, ENNReal.mul_iSup]
  refine iSup₂_le fun a ha ↦ ?_
  have hle_a : (∫⁻ z, ENNReal.ofReal
        (‖deriv g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea) ≤
      ENNReal.ofReal (2 ^ p) *
        ∫⁻ z, ENNReal.ofReal ((1 - ‖g z‖) ^ p) / ENNReal.ofReal (‖g z‖ ^ q) *
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s *
            (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) ∂Complex.diskArea := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [priv_diskArea_ae_mem_ball] with z hz
    have hz_pos := priv_one_sub_norm_sq_pos hz
    have hmob_pos := priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hz)
    have hsp : ‖deriv g z‖ * (1 - ‖z‖ ^ 2) ≤ 2 * (1 - ‖g z‖) := by
      have h1 := one_sub_norm_sq_mul_norm_deriv_le_one_sub_norm_sq hg hle hz
      have hgz1 := hle z hz
      nlinarith [norm_nonneg (g z)]
    have h1mg_nn : 0 ≤ 1 - ‖g z‖ := sub_nonneg.mpr (hle z hz)
    have hrp : ‖deriv g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) ≤
        2 ^ p * (1 - ‖g z‖) ^ p * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) := by
      have hpow : (‖deriv g z‖ * (1 - ‖z‖ ^ 2)) ^ p ≤ (2 * (1 - ‖g z‖)) ^ p :=
        Real.rpow_le_rpow (mul_nonneg (norm_nonneg _) hz_pos.le) hsp hp.le
      rw [Real.mul_rpow (norm_nonneg _) hz_pos.le, Real.mul_rpow zero_le_two h1mg_nn] at hpow
      have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hz_pos.le (-2 : ℝ))
      rwa [mul_assoc (‖deriv g z‖ ^ p), ← Real.rpow_add hz_pos, ← sub_eq_add_neg] at hmul
    have hden_le1 : ENNReal.ofReal (‖g z‖ ^ q) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (Real.rpow_le_one (norm_nonneg _) (hle z hz) hq)
    calc ENNReal.ofReal (‖deriv g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)
        ≤ ENNReal.ofReal (2 ^ p * (1 - ‖g z‖) ^ p *
            ((1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ))) :=
          ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right hrp
            (Real.rpow_nonneg hmob_pos.le s)).trans_eq (by ring))
      _ = ENNReal.ofReal (2 ^ p) * (ENNReal.ofReal ((1 - ‖g z‖) ^ p) *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s *
              (1 - ‖z‖ ^ 2) ^ (-2 : ℝ))) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (2 ^ p) *
            (ENNReal.ofReal ((1 - ‖g z‖) ^ p) / ENNReal.ofReal (‖g z‖ ^ q) *
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s *
                (1 - ‖z‖ ^ 2) ^ (-2 : ℝ))) :=
          mul_le_mul_right (mul_le_mul_left (priv_le_div_of_le_one hden_le1) _) _
  refine hle_a.trans ?_
  have hsup_a := le_iSup₂ (f := fun b (_ : b ∈ ball (0 : ℂ) 1) ↦
    ∫⁻ z, ENNReal.ofReal ((1 - ‖g z‖) ^ p) / ENNReal.ofReal (‖g z‖ ^ q) *
      ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s *
        (1 - ‖z‖ ^ 2) ^ (-2 : ℝ)) ∂Complex.diskArea) a ha
  rw [← ENNReal.mul_iSup]
  exact mul_le_mul_right hsup_a _

/-- Any holomorphic function $g$ on $\mathbb{D}$ bounded by $1$ in modulus with finite
`blaschkeReciprocalEnergy p q s g` ($p > 0$, $q \ge 0$) belongs to $F(p, p-2, s)$. -/
theorem memFSpace_of_blaschkeReciprocalEnergy_lt_top {p q s : ℝ} (hp : 0 < p) (hq : 0 ≤ q)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    (hfin : blaschkeReciprocalEnergy p q s g < ⊤) :
    MemFSpace p s g :=
  ⟨hg, (fSpaceEnergy_le_blaschkeReciprocalEnergy hp hq s hg hle).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)⟩

/-- **Necessity of the $s$-Carleson condition from reciprocal-defect finiteness**: for
$0 < p < \infty$, $0 \le q < \infty$, and $0 < s < 1$, if $B$ is a Blaschke product on $\mathbb{D}$
with zero family $z : \iota \to \mathbb{C}$ satisfying `blaschkeReciprocalEnergy p q s B < ⊤`, then
$\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure on $\mathbb{D}$ (valid for all
$p > 0$, without requiring $p + s > 1$). -/
theorem isSCarlesonMeasure_of_blaschkeReciprocalEnergy_lt_top {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {p q s : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hs0 : 0 < s) (hs1 : s < 1)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hfin : blaschkeReciprocalEnergy p q s B < ⊤) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) :=
  isSCarlesonMeasure_of_blaschke_memFSpace hp hs0 hs1 hB
    (memFSpace_of_blaschkeReciprocalEnergy_lt_top hp hq hB.isDiskInnerFunction.differentiableOn
      (fun _ hw ↦ hB.isDiskInnerFunction.norm_le_one hw) hfin)

/-- Radial-weight counterpart of `isSCarlesonMeasure_of_blaschkeReciprocalEnergy_lt_top`. -/
theorem isSCarlesonMeasure_radial_of_blaschkeReciprocalEnergy_lt_top {ι : Type*} {z : ι → ℂ}
    {B : ℂ → ℂ} {p q s : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hs0 : 0 < s) (hs1 : s < 1)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hfin : blaschkeReciprocalEnergy p q s B < ⊤) :
    IsSCarlesonMeasure s (seqCarlesonMeasureRadial s z) :=
  (isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
    hB.satisfiesDiskBlaschkeCondition.mem_ball).mp
    (isSCarlesonMeasure_of_blaschkeReciprocalEnergy_lt_top hp hq hs0 hs1 hB hfin)

end ReciprocalEnergyNecessity

/-! ### 3. Sufficiency: Finite Interpolating Partitions and Reciprocal-Defect Bounds -/

section ReciprocalEnergySufficiency

private lemma priv_isSCarlesonMeasure_one_of_le {ι : Type*} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {z : ι → ℂ} (hz : ∀ n : ι, z n ∈ ball (0 : ℂ) 1)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z) := by
  rw [isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one]
  have hlt := (isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs0 _).mp hcarl
  refine lt_of_le_of_lt ?_ hlt
  rw [sCarlesonSup_seqCarlesonMeasureSq 1 hz, sCarlesonSup_seqCarlesonMeasureSq s hz]
  refine iSup₂_mono fun a ha ↦ _root_.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
  have hmob := Complex.mapsTo_mobiusInvolution_ball ha (hz n)
  exact Real.rpow_le_rpow_of_exponent_ge (priv_one_sub_norm_sq_pos hmob)
    (by nlinarith [sq_nonneg ‖Complex.mobiusInvolution a (z n)‖]) hs1

private lemma priv_isUniformlySeparatedSeq_of_separated_and_sCarleson_one {ι : Type*}
    [Countable ι] {w : ι → ℂ} (hsep : IsSeparatedSeq w)
    (hcarl : IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 w)) :
    Complex.IsUniformlySeparatedSeq w := by
  by_cases hfin : Finite ι
  · refine Complex.isUniformlySeparatedSeq_of_finite_of_injective hsep.1 fun m n hmn_eq ↦ ?_
    by_contra hne
    rcases hsep.2 with ⟨δ, hδ, hdist⟩
    have hle := hdist m n hne
    rw [hmn_eq, TauCeti.pseudoHyperbolicExpr_self] at hle
    linarith
  · obtain ⟨e⟩ : Nonempty (ι ≃ ℕ) :=
      @nonempty_equiv_of_countable ι ℕ _
        (not_finite_iff_infinite.mp hfin) inferInstance inferInstance
    let w' : ℕ → ℂ := w ∘ e.symm
    have hsep' : IsSeparatedSeq w' := by
      rcases hsep with ⟨hball, δ, hδ, hdist⟩
      exact ⟨fun n ↦ hball (e.symm n), δ, hδ, fun m n hmn ↦
        hdist (e.symm m) (e.symm n) (fun h ↦ hmn (e.symm.injective h))⟩
    have hcarl' : IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 w') := by
      rw [isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one] at hcarl ⊢
      refine lt_of_le_of_lt ?_ hcarl
      rw [sCarlesonSup_seqCarlesonMeasureSq 1 hsep'.1, sCarlesonSup_seqCarlesonMeasureSq 1 hsep.1]
      refine iSup₂_mono fun a _ ↦ le_of_eq ?_
      exact e.symm.tsum_eq
        (fun i ↦ ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (w i)‖ ^ 2) ^ (1 : ℝ)))
    have hus' : Complex.IsUniformlySeparatedSeq w' :=
      isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq.mpr ⟨hsep', hcarl'⟩
    have hweq : w' ∘ e = w := funext fun i ↦ congrArg w (e.symm_apply_apply i)
    exact hweq ▸ hus'.comp_equiv e

/-- Minimum positive integer $k$ such that the sequence $z : \mathbb{N} \to \mathbb{C}$ can be
partitioned into $k$ uniformly separated subsequences (evaluating to `0` via `Nat.sInf_empty` when
no finite partition into uniformly separated subsequences exists). -/
def minUniformlySeparatedParts (z : ℕ → ℂ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ c : ℕ → Fin k,
    ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)}

/-- Unfolding identity for `minUniformlySeparatedParts`. -/
theorem minUniformlySeparatedParts_def (z : ℕ → ℂ) :
    minUniformlySeparatedParts z =
      sInf {k : ℕ | 0 < k ∧ ∃ c : ℕ → Fin k,
        ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)} := rfl

/-- Minimality bound `minUniformlySeparatedParts z ≤ k` for any positive integer $k$ admitting a
partition of $z$ into $k$ uniformly separated subsequences. -/
theorem minUniformlySeparatedParts_le_of_partition {z : ℕ → ℂ} {k : ℕ} (hk : 0 < k)
    (hc : ∃ c : ℕ → Fin k,
      ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)) :
    minUniformlySeparatedParts z ≤ k :=
  Nat.sInf_le ⟨hk, hc⟩

/-- Specification of `minUniformlySeparatedParts`: whenever $0 < s \le 1$, $z_n \in \mathbb{D}$ for
all $n$, and $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure,
`minUniformlySeparatedParts z` is positive and $z$ admits a partition into
`minUniformlySeparatedParts z` uniformly separated subsequences. -/
theorem minUniformlySeparatedParts_spec {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    0 < minUniformlySeparatedParts z ∧
      ∃ c : ℕ → Fin (minUniformlySeparatedParts z),
        ∀ i : Fin (minUniformlySeparatedParts z),
          Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1) := by
  have hcarl1 := priv_isSCarlesonMeasure_one_of_le hs0 hs1 hz hcarl
  obtain ⟨K, c, hK0, hc_part⟩ := exists_partition_uniformlySeparated_of_isSCarlesonMeasure hz hcarl1
  have hmem : K ∈ {k : ℕ | 0 < k ∧ ∃ c : ℕ → Fin k,
      ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)} :=
    ⟨hK0, c, fun i ↦ priv_isUniformlySeparatedSeq_of_separated_and_sCarleson_one
      (hc_part i).1 (hc_part i).2⟩
  exact Nat.sInf_mem ⟨K, hmem⟩

/-- Every uniformly separated sequence $z : \mathbb{N} \to \mathbb{C}$ satisfies
`minUniformlySeparatedParts z = 1`. -/
theorem minUniformlySeparatedParts_eq_one_of_isUniformlySeparatedSeq {z : ℕ → ℂ}
    (hz : Complex.IsUniformlySeparatedSeq z) :
    minUniformlySeparatedParts z = 1 := by
  let e : {n : ℕ // (fun _ : ℕ ↦ (0 : Fin 1)) n = 0} ≃ ℕ :=
    { toFun := Subtype.val
      invFun := fun n ↦ ⟨n, rfl⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hc1 : ∃ c : ℕ → Fin 1,
      ∀ i : Fin 1, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1) :=
    ⟨fun _ ↦ 0, fun i ↦ by
      rw [Subsingleton.elim i 0]
      exact hz.comp_equiv e⟩
  have hle1 : minUniformlySeparatedParts z ≤ 1 := minUniformlySeparatedParts_le_of_partition
    Nat.one_pos hc1
  have hpos : 0 < minUniformlySeparatedParts z :=
    (Nat.sInf_mem (s := {k : ℕ | 0 < k ∧ ∃ c : ℕ → Fin k,
      ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)})
      ⟨1, Nat.one_pos, hc1⟩).1
  omega

/-- Exact characterization `minUniformlySeparatedParts z = 1 ↔ Complex.IsUniformlySeparatedSeq z`.
-/
theorem minUniformlySeparatedParts_eq_one_iff {z : ℕ → ℂ} :
    minUniformlySeparatedParts z = 1 ↔ Complex.IsUniformlySeparatedSeq z := by
  refine ⟨fun h1 ↦ ?_, minUniformlySeparatedParts_eq_one_of_isUniformlySeparatedSeq⟩
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∃ c : ℕ → Fin k,
    ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : minUniformlySeparatedParts z = 0 := by
      rw [minUniformlySeparatedParts_def]
      change sInf S = 0
      rw [hemp, Nat.sInf_empty]
    omega
  have hmem : 1 ∈ S := h1 ▸ Nat.sInf_mem hne
  obtain ⟨_, c, hc⟩ := hmem
  let e : ℕ ≃ {n : ℕ // c n = 0} :=
    { toFun := fun n ↦ ⟨n, Subsingleton.elim (c n) 0⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  exact (hc 0).comp_equiv e

private lemma priv_ennreal_finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 0 ≤ r) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.one_rpow]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ENNReal.mul_rpow_of_nonneg _ _ hr, ih]

private lemma priv_lintegral_finset_prod_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ≥0∞}
    (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    (∫⁻ x, (∏ i ∈ s, f i x) ∂μ) ≤
      ∏ i ∈ s, (∫⁻ x, (f i x) ^ (s.card : ℝ) ∂μ) ^ (1 / (s.card : ℝ)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · set m : ℕ := t.card
      have hm_pos : 0 < m := Finset.card_pos.mpr ht
      have hm_real : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hcard : ((insert a t).card : ℝ) = (m : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem ha]; push_cast; ring
      set p : ℝ := (m : ℝ) + 1
      have hp1 : 1 < p := by dsimp [p]; linarith
      let p' : ℝ := Real.conjExponent p
      have hconj : p.HolderConjugate p' := .conjExponent hp1
      have hp'_pos : 0 < p' := hconj.right_pos
      have hp'_eq : p' = ((m : ℝ) + 1) / (m : ℝ) := by
        have h1 := hconj.inv_add_inv_eq_one
        have hp0 : p ≠ 0 := by linarith
        have hp'0 : p' ≠ 0 := hp'_pos.ne'
        field_simp at h1
        dsimp [p] at h1 ⊢
        rw [eq_div_iff hm_real.ne']; linarith
      have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have hft_prod : AEMeasurable (fun x ↦ ∏ i ∈ t, f i x) μ :=
        Finset.aemeasurable_fun_prod t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hfa hft_prod
      have hlhs : (∫⁻ x, (∏ i ∈ insert a t, f i x) ∂μ) =
          ∫⁻ x, f a x * (∏ i ∈ t, f i x) ∂μ :=
        lintegral_congr fun x ↦ Finset.prod_insert ha
      have hsub_ih : (∫⁻ x, (∏ i ∈ t, f i x) ^ p' ∂μ) ≤
          ∏ i ∈ t, (∫⁻ x, (f i x) ^ p ∂μ) ^ (1 / (m : ℝ)) := by
        have hrew : (∫⁻ x, (∏ i ∈ t, f i x) ^ p' ∂μ) =
            ∫⁻ x, (∏ i ∈ t, (f i x) ^ p') ∂μ :=
          lintegral_congr fun x ↦ priv_ennreal_finset_prod_rpow t (fun i ↦ f i x) hp'_pos.le
        rw [hrew]
        refine (ih ht (fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).pow_const p')).trans_eq ?_
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.rpow_mul, hp'_eq, div_mul_cancel₀ _ hm_real.ne']
      have hrpow_t : (∫⁻ x, (∏ i ∈ t, f i x) ^ p' ∂μ) ^ (1 / p') ≤
          ∏ i ∈ t, (∫⁻ x, (f i x) ^ p ∂μ) ^ (1 / p) := by
        refine (ENNReal.rpow_le_rpow hsub_ih (div_nonneg zero_le_one hp'_pos.le)).trans_eq ?_
        rw [priv_ennreal_finset_prod_rpow t _ (div_nonneg zero_le_one hp'_pos.le)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul]
        congr 1
        rw [hp'_eq]; dsimp [p]
        field_simp [hm_real.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
      rw [hlhs, hcard, Finset.prod_insert ha]
      exact hhold.trans (mul_le_mul_right hrpow_t _)
    · have ht_eq : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht_eq
      simp [ENNReal.rpow_one]

private lemma priv_blaschke_norm_eq_prod_partition {k : ℕ} {z : ℕ → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) (c : ℕ → Fin k) :
    ∀ w ∈ ball (0 : ℂ) 1,
      ‖B w‖ = ∏ i : Fin k,
        ‖Complex.blaschkeSeqMap 1 (fun n : {n : ℕ // c n = i} ↦ z n.1) w‖ := by
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  let A : Fin k → Set ℕ := fun i ↦ {n : ℕ | c n = i}
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).Pairwise (Disjoint on A) :=
    fun i _ j _ hij ↦ Set.disjoint_left.mpr fun n hni hnj ↦ hij (hni.symm.trans hnj)
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin k)), A i) = Set.univ := by
    ext n; simp [A]
  have hfac := Complex.blaschkeSubProd_finset_biUnion u hz_bl Finset.univ A hdisj
  rw [hunion, Complex.blaschkeSubProd_univ] at hfac
  have hcoe_prod : ∀ (s : Finset (Fin k))
      (F : Fin k → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (pt : ball (0 : ℂ) 1),
      (∏ i ∈ s, F i).1 pt = ∏ i ∈ s, (F i).1 pt := fun s F pt ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact congrArg ((F i).1 pt * ·) ih
  intro w hw
  have happ := congrArg (fun G : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ G.1 ⟨w, hw⟩) hfac
  change (Complex.blaschkeSeqHInfty u hz_bl).1 ⟨w, hw⟩ =
    ((algebraMap ℂ (Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)).1 ⟨w, hw⟩) *
      (∏ i ∈ Finset.univ, Complex.blaschkeSubProd 1 hz_bl (A i)).1 ⟨w, hw⟩ at happ
  rw [Complex.coe_blaschkeSeqHInfty_apply, Algebra.algebraMap_eq_smul_one,
    hcoe_prod Finset.univ _ ⟨w, hw⟩] at happ
  change Complex.blaschkeSeqMap u z w = ((u : ℂ) * 1) *
    ∏ i : Fin k, Complex.blaschkeSeqMap 1 (fun n : {n : ℕ // c n = i} ↦ z n.1) w at happ
  rw [hBeq w hw, happ, mul_one, norm_mul, Circle.norm_coe, one_mul, Complex.norm_prod]

private lemma priv_setLIntegral_pseudoHyperbolicDisk_rpow_le {r₀ r : ℝ}
    (hr₀_pos : 0 < r₀) (hr₀1 : r₀ < 1) (hr2 : r < 2) {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    (∫⁻ w in pseudoHyperbolicDisk b r₀,
        ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r)) ∂Complex.diskArea) ≤
      ENNReal.ofReal ((2 * r₀ ^ (2 - r) / ((2 - r) * (1 - r₀) ^ 4)) * (1 - ‖b‖ ^ 2) ^ 2) := by
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hinj : InjOn (Complex.mobiusInvolution b) (ball (0 : ℂ) r₀) :=
    (isDiskAutomorphism_mobiusInvolution hb).injOn.mono (ball_subset_ball hr₀1.le)
  have hdiff : ∀ u ∈ ball (0 : ℂ) r₀, DifferentiableAt ℂ (Complex.mobiusInvolution b) u :=
    fun u hu ↦ (Complex.differentiableOn_mobiusInvolution hb1).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr₀1.le hu))
  have hm_disk : MeasurableSet (pseudoHyperbolicDisk b r₀) := by
    simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    exact measurableSet_ball.inter (measurableSet_lt (priv_measurable_mobiusInvolution b).norm
      measurable_const)
  have hcov : (∫⁻ w in pseudoHyperbolicDisk b r₀,
        ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r)) ∂Complex.diskArea) =
      ∫⁻ u in ball (0 : ℂ) r₀,
        ‖deriv (Complex.mobiusInvolution b) u‖ₑ ^ 2 *
          ENNReal.ofReal (‖u‖ ^ (-r)) ∂Complex.diskArea := by
    have hm_r₀ : MeasurableSet (ball (0 : ℂ) r₀) := measurableSet_ball
    have hcov_img := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul (s := ball (0 : ℂ) r₀)
      hdiff hm_r₀ hinj (fun w ↦ ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r)))
    rw [Complex.diskArea_def, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hm_disk,
      Set.inter_eq_left.mpr (pseudoHyperbolicDisk_subset_ball b r₀),
      Measure.restrict_restrict hm_r₀,
      Set.inter_eq_left.mpr (ball_subset_ball hr₀1.le),
      lintegral_smul_measure, lintegral_smul_measure,
      ← image_mobiusInvolution_ball_eq_pseudoHyperbolicDisk hb hr₀1.le, hcov_img]
    congr 1
    refine setLIntegral_congr_fun hm_r₀ fun u hu ↦ ?_
    have hu1 : ‖u‖ ≤ 1 := (mem_ball_zero_iff.mp hu).le.trans hr₀1.le
    rw [TauCeti.pseudoHyperbolicExpr_comm, pseudoHyperbolicExpr_eq_norm_mobiusInvolution,
      Complex.mobiusInvolution_involutive hb1 hu1]
  have hjac_le : (∫⁻ u in ball (0 : ℂ) r₀,
        ‖deriv (Complex.mobiusInvolution b) u‖ₑ ^ 2 *
          ENNReal.ofReal (‖u‖ ^ (-r)) ∂Complex.diskArea) ≤
      ENNReal.ofReal ((1 - ‖b‖ ^ 2) ^ 2 / (1 - r₀) ^ 4) *
        ∫⁻ u in ball (0 : ℂ) r₀, ENNReal.ofReal (‖u‖ ^ (-r)) ∂Complex.diskArea := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun u hu ↦ mul_le_mul_left ?_ _
    have hu1 : u ∈ ball (0 : ℂ) 1 := ball_subset_ball hr₀1.le hu
    have hden_ge : 1 - r₀ ≤ ‖1 - star b * u‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (star b * u)
      rw [norm_one, norm_mul, norm_star] at h1
      nlinarith [norm_nonneg b, norm_nonneg u, mem_ball_zero_iff.mp hu]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_deriv_mobiusInvolution hb hu1,
      div_pow, ← pow_mul, show 2 * 2 = 4 by rfl]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
      (pow_pos (sub_pos.mpr hr₀1) 4) (pow_le_pow_left₀ (sub_pos.mpr hr₀1).le hden_ge 4))
  have hpol_val : (∫⁻ u in ball (0 : ℂ) r₀, ENNReal.ofReal (‖u‖ ^ (-r)) ∂Complex.diskArea) =
      ENNReal.ofReal (2 * r₀ ^ (2 - r) / (2 - r)) := by
    have hg_meas : Measurable (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ (-r))) :=
      (measurable_norm.pow_const (-r)).ennreal_ofReal
    rw [Complex.diskArea_def, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr (ball_subset_ball hr₀1.le),
      lintegral_ball_polar hr₀_pos hg_meas,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hrad_congr : (∫⁻ ρ in Set.Ioo (0 : ℝ) r₀,
          ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal ρ *
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              ENNReal.ofReal (‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-r)))) =
        ∫⁻ ρ in Set.Ioo (0 : ℝ) r₀, ENNReal.ofReal (2 * ρ ^ (1 - r)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
      have hθ_congr : (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-r))) =
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (ρ ^ (-r)) := by
        have hc : ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (‖(ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (-r)) =
              ENNReal.ofReal (ρ ^ (-r)) := fun θ _ ↦ by
          rw [norm_mul, Complex.norm_of_nonneg hρ.1.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        rw [setLIntegral_congr_fun measurableSet_Ioc hc, setLIntegral_const, Real.volume_Ioc,
            sub_zero, mul_comm]
      rw [hθ_congr, ← ENNReal.ofReal_mul Real.two_pi_pos.le, ← ENNReal.ofReal_mul hρ.1.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
      congr 1
      have hpow : ρ * ρ ^ (-r) = ρ ^ (1 - r) := by
        nth_rw 1 [← Real.rpow_one ρ]
        rw [← Real.rpow_add hρ.1, sub_eq_add_neg]
      calc Real.pi⁻¹ * (ρ * (2 * Real.pi * ρ ^ (-r)))
          = (Real.pi⁻¹ * Real.pi) * 2 * (ρ * ρ ^ (-r)) := by ring
        _ = 2 * ρ ^ (1 - r) := by rw [inv_mul_cancel₀ Real.pi_pos.ne', one_mul, hpow]
    have hexp : -1 < 1 - r := by linarith
    have hint_on : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ ^ (1 - r)) (Set.Ioo 0 r₀) volume := by
      have hi : IntervalIntegrable (fun ρ : ℝ ↦ 2 * ρ ^ (1 - r)) volume 0 r₀ :=
        (intervalIntegral.intervalIntegrable_rpow' hexp).const_mul 2
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hr₀_pos.le).mp hi |>.mono_set
        Set.Ioo_subset_Ioc_self
    rw [hrad_congr, ← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦
        mul_nonneg zero_le_two (Real.rpow_nonneg hρ.1.le _)),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hr₀_pos.le,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl hexp),
      show 1 - r + 1 = 2 - r by ring, Real.zero_rpow (by linarith : 2 - r ≠ 0), sub_zero,
      mul_div_assoc']
  rw [hcov]
  refine hjac_le.trans_eq ?_
  rw [hpol_val, ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (by positivity))]
  congr 1
  field_simp [(sub_pos.mpr hr₀1).ne', (by linarith : 2 - r ≠ 0)]

private lemma priv_ae_ne_of_restrict_diskArea (S : Set ℂ) (z₀ : ℂ) :
    ∀ᵐ w ∂(Complex.diskArea.restrict S), w ≠ z₀ := by
  rw [ae_iff, show {w : ℂ | ¬ w ≠ z₀} = {z₀} by ext w; simp]
  refine nonpos_iff_eq_zero.mp ?_
  calc (Complex.diskArea.restrict S) {z₀}
      ≤ Complex.diskArea {z₀} := Measure.restrict_le_self _
    _ = 0 := by
      rw [Complex.diskArea_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply (measurableSet_singleton z₀),
        nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans_eq (measure_singleton _)),
        mul_zero]

private lemma priv_subprod_factor_integral_bound {p r s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) (hr0 : 0 ≤ r) (hr2 : r < 2)
    {z : ℕ → ℂ} {B : ℂ → ℂ} (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    {ι : Type*} {f_idx : ι → ℕ} (hf_inj : Function.Injective f_idx)
    (hus : Complex.IsUniformlySeparatedSeq (z ∘ f_idx))
    {B_sub : ℂ → ℂ} (hB_sub : Complex.IsDiskBlaschkeProductWithZeros B_sub (z ∘ f_idx)) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ a ∈ ball (0 : ℂ) 1,
      (∫⁻ w, (ENNReal.ofReal (‖B_sub w‖ ^ r))⁻¹ *
          ENNReal.ofReal ((1 - ‖B w‖) ^ p *
            ((1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)))
          ∂Complex.diskArea) ≤ M := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hz_ball : ∀ n : ℕ, z n ∈ ball (0 : ℂ) 1 := hB.satisfiesDiskBlaschkeCondition.mem_ball
  have _ : Countable ι := hf_inj.countable
  have hB_fs : MemFSpace p s B :=
    blaschke_memFSpace_of_isSCarlesonMeasure hs0 hs1 (max_lt hs1 (by linarith) |>.trans_le hp)
      hB hcarl
  obtain ⟨C_D, _, hLemD⟩ := innerDefectIntegral_le_mul_innerDerivIntegral_zero
    (p := p) (q := p - 2) (s := s) hp (by linarith) hs0.le (by linarith) (by linarith)
  have hcarl_sup : sCarlesonSup s (seqCarlesonMeasureSq s z) < ⊤ :=
    (isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs0 _).mp hcarl
  obtain ⟨_, δ_raw, hδ_raw_pos, hsep_raw⟩ := hus
  set γ : ℝ := min δ_raw (1 / 2)
  have hγ_pos : 0 < γ := lt_min hδ_raw_pos (by norm_num)
  have hγ_le_half : γ ≤ 1 / 2 := min_le_right _ _
  have hsep_γ : ∀ m : ι,
      γ ≤ ∏' n : {n : ι // n ≠ m},
        TauCeti.pseudoHyperbolicExpr ((z ∘ f_idx) m) ((z ∘ f_idx) n.1) :=
    fun m ↦ by
      have heq : (∏' n : {n : ι // n ≠ m},
            TauCeti.pseudoHyperbolicExpr ((z ∘ f_idx) m) ((z ∘ f_idx) n.1)) =
          ∏' n : {n : ι // n ≠ m},
            TauCeti.pseudoHyperbolicExpr ((z ∘ f_idx) n.1) ((z ∘ f_idx) m) :=
        tprod_congr fun n ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
      rw [heq]; exact (min_le_left _ _).trans (hsep_raw m).2
  set r₀ : ℝ := γ / 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
  have hr₀_half : r₀ ≤ 1 / 8 := by dsimp [r₀]; linarith
  obtain ⟨α₀, hα₀_pos, hfar_lb⟩ :=
    exists_norm_blaschke_ge_of_pseudoHyperbolicDist_ge hγ_pos hr₀_pos
  obtain ⟨C_B, hCB_pos, hnear_lb⟩ := exists_norm_blaschke_ge_mul_pseudoHyperbolicDist hγ_pos
  let W (a w : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((1 - ‖B w‖) ^ p *
    ((1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)))
  let D_disk (n : ι) : Set ℂ := pseudoHyperbolicDisk ((z ∘ f_idx) n) r₀
  have hm_D : ∀ n : ι, MeasurableSet (D_disk n) := fun n ↦ by
    simp_rw [D_disk, pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    exact measurableSet_ball.inter
      (measurableSet_lt (priv_measurable_mobiusInvolution ((z ∘ f_idx) n)).norm measurable_const)
  let U : Set ℂ := ⋃ n : ι, D_disk n
  let Ω : Set ℂ := ball (0 : ℂ) 1 \ U
  have hm_Ω : MeasurableSet Ω := measurableSet_ball.diff (MeasurableSet.iUnion hm_D)
  set C_rad : ℝ := 2 * r₀ ^ (2 - r) / ((2 - r) * (1 - r₀) ^ 4)
  have hC_rad_nn : 0 ≤ C_rad := by dsimp [C_rad]; positivity
  set C_loc : ℝ := C_B ^ (-r) * 9 * (27 : ℝ) ^ s * C_rad
  let M_tot : ℝ≥0∞ :=
    ENNReal.ofReal ((α₀ ^ r)⁻¹) * (ENNReal.ofReal C_D * fSpaceEnergy p s B) +
      ENNReal.ofReal C_loc * sCarlesonSup s (seqCarlesonMeasureSq s z)
  have hM_lt_top : M_tot < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_fs.2),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcarl_sup⟩
  refine ⟨M_tot, hM_lt_top, fun a ha ↦ ?_⟩
  let G (w : ℂ) : ℝ≥0∞ := (ENNReal.ofReal (‖B_sub w‖ ^ r))⁻¹ * W a w
  have hwhole : (∫⁻ w, G w ∂Complex.diskArea) ≤
      (∫⁻ w in Ω, G w ∂Complex.diskArea) +
        ∑' n : ι, ∫⁻ w in D_disk n, G w ∂Complex.diskArea := by
    have hrest : (∫⁻ w, G w ∂Complex.diskArea) = ∫⁻ w in ball (0 : ℂ) 1, G w ∂Complex.diskArea := by
      rw [Measure.restrict_eq_self_of_ae_mem priv_diskArea_ae_mem_ball]
    have hsub : ball (0 : ℂ) 1 ⊆ Ω ∪ U := fun w hw ↦ by
      classical exact if hwU : w ∈ U then Or.inr hwU else Or.inl ⟨hw, hwU⟩
    exact hrest.trans_le ((lintegral_mono_set hsub).trans
      ((lintegral_union_le G Ω U).trans (add_le_add le_rfl (lintegral_iUnion_le D_disk G))))
  have hW_int_le : (∫⁻ w, W a w ∂Complex.diskArea) ≤
      ENNReal.ofReal C_D * fSpaceEnergy p s B := by
    have hle_def : (∫⁻ w, W a w ∂Complex.diskArea) ≤
        innerDefectIntegral p (p - 2) s 0 1 B a := by
      rw [innerDefectIntegral_def]
      refine lintegral_mono_ae ?_
      filter_upwards [priv_diskArea_ae_mem_ball] with w hw
      have hBw1 : ‖B w‖ ≤ 1 := hB.isDiskInnerFunction.norm_le_one hw
      have h1mBw : (1 - ‖B w‖) ^ p ≤ (1 - ‖B w‖ ^ 2) ^ p :=
        Real.rpow_le_rpow (by linarith) (by nlinarith [norm_nonneg (B w)]) hp_pos.le
      have hw_pos := priv_one_sub_norm_sq_pos hw
      have hmob_pos := priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hw)
      dsimp only [W]
      rw [Pi.one_apply, norm_one, Real.one_rpow, one_mul, show p - 2 - p = (-2 : ℝ) by ring]
      exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right h1mBw
        (mul_nonneg (Real.rpow_nonneg hmob_pos.le s)
          (Real.rpow_nonneg hw_pos.le (-2 : ℝ)))).trans_eq (by ring))
    have hd := hLemD 1 hB.isDiskInnerFunction ha
    have hder_le : innerDerivIntegral p (p - 2) s 0 1 B a ≤ fSpaceEnergy p s B := by
      rw [innerDerivIntegral_def, fSpaceEnergy_def]
      refine (le_of_eq ?_).trans (le_biSup (fun b ↦ ∫⁻ w, ENNReal.ofReal
        (‖deriv B w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution b w‖ ^ 2) ^ s) ∂Complex.diskArea) ha)
      refine lintegral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      simp
    exact hle_def.trans (hd.trans (mul_le_mul_right hder_le _))
  have hΩ_le : (∫⁻ w in Ω, G w ∂Complex.diskArea) ≤
      ENNReal.ofReal ((α₀ ^ r)⁻¹) * (ENNReal.ofReal C_D * fSpaceEnergy p s B) := by
    have hpt_Ω : ∀ w ∈ Ω, G w ≤ ENNReal.ofReal ((α₀ ^ r)⁻¹) * W a w := fun w hw ↦ by
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hw.1
      have hfar : ∀ n : ι, r₀ ≤ TauCeti.pseudoHyperbolicExpr w ((z ∘ f_idx) n) := fun n ↦ by
        rw [TauCeti.pseudoHyperbolicExpr_comm]
        exact not_lt.mp fun hlt ↦ hw.2 (Set.mem_iUnion.mpr ⟨n, hw_ball, hlt⟩)
      have hB_ge : α₀ ≤ ‖B_sub w‖ := hfar_lb hB_sub hsep_γ w hw_ball hfar
      have hrp : α₀ ^ r ≤ ‖B_sub w‖ ^ r := Real.rpow_le_rpow hα₀_pos.le hB_ge hr0
      have hinv : (ENNReal.ofReal (‖B_sub w‖ ^ r))⁻¹ ≤ ENNReal.ofReal ((α₀ ^ r)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hα₀_pos r)]
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hrp)
      exact mul_le_mul_left hinv (W a w)
    calc ∫⁻ w in Ω, G w ∂Complex.diskArea
        ≤ ∫⁻ w in Ω, ENNReal.ofReal ((α₀ ^ r)⁻¹) * W a w ∂Complex.diskArea :=
          setLIntegral_mono' hm_Ω hpt_Ω
      _ ≤ ∫⁻ w, ENNReal.ofReal ((α₀ ^ r)⁻¹) * W a w ∂Complex.diskArea :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal ((α₀ ^ r)⁻¹) * ∫⁻ w, W a w ∂Complex.diskArea :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((α₀ ^ r)⁻¹) * (ENNReal.ofReal C_D * fSpaceEnergy p s B) :=
          mul_le_mul_right hW_int_le _
  have hDn_le : ∀ n : ι,
      (∫⁻ w in D_disk n, G w ∂Complex.diskArea) ≤
        ENNReal.ofReal C_loc *
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a ((z ∘ f_idx) n)‖ ^ 2) ^ s) := fun n ↦ by
    set b : ℂ := (z ∘ f_idx) n
    have hb : b ∈ ball (0 : ℂ) 1 := hz_ball (f_idx n)
    have hb_pos : 0 < 1 - ‖b‖ ^ 2 := priv_one_sub_norm_sq_pos hb
    have hmob_b_pos : 0 < 1 - ‖Complex.mobiusInvolution a b‖ ^ 2 :=
      priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hb)
    set K_n : ℝ := C_B ^ (-r) * 9 * (27 : ℝ) ^ s * (1 - ‖b‖ ^ 2) ^ (-2 : ℝ) *
      (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ^ s
    have hKn_nn : 0 ≤ K_n := by dsimp [K_n]; positivity
    have hae_pt : ∀ᵐ w ∂(Complex.diskArea.restrict (D_disk n)),
        G w ≤
          ENNReal.ofReal K_n * ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r)) := by
      filter_upwards [ae_restrict_mem (hm_D n),
        priv_ae_ne_of_restrict_diskArea (D_disk n) b] with w hw hwb
      have hw_half : w ∈ pseudoHyperbolicDisk b (1 / 2) :=
        ⟨hw.1, hw.2.trans (by linarith [hr₀_half])⟩
      have hd_pos : 0 < TauCeti.pseudoHyperbolicExpr w b :=
        lt_of_le_of_ne (TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (Ne.symm ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hw.1 hb).not.mpr hwb))
      have hB_ge : C_B * TauCeti.pseudoHyperbolicExpr w b ≤ ‖B_sub w‖ :=
        hnear_lb hB_sub hsep_γ n w hw
      have hinv_le : (ENNReal.ofReal (‖B_sub w‖ ^ r))⁻¹ ≤
          ENNReal.ofReal (C_B ^ (-r) * TauCeti.pseudoHyperbolicExpr w b ^ (-r)) := by
        have hpos_prod : 0 < (C_B * TauCeti.pseudoHyperbolicExpr w b) ^ r :=
          Real.rpow_pos_of_pos (mul_pos hCB_pos hd_pos) r
        have hrp : (C_B * TauCeti.pseudoHyperbolicExpr w b) ^ r ≤ ‖B_sub w‖ ^ r :=
          Real.rpow_le_rpow (mul_nonneg hCB_pos.le hd_pos.le) hB_ge hr0
        have heq_inv : ((C_B * TauCeti.pseudoHyperbolicExpr w b) ^ r)⁻¹ =
            C_B ^ (-r) * TauCeti.pseudoHyperbolicExpr w b ^ (-r) := by
          rw [← Real.rpow_neg (mul_nonneg hCB_pos.le hd_pos.le),
            Real.mul_rpow hCB_pos.le hd_pos.le]
        rw [← heq_inv, ENNReal.ofReal_inv_of_pos hpos_prod]
        exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hrp)
      have h1mBw_le1 : (1 - ‖B w‖) ^ p ≤ 1 :=
        Real.rpow_le_one (sub_nonneg.mpr (hB.isDiskInnerFunction.norm_le_one hw.1))
          (by linarith [norm_nonneg (B w)]) hp_pos.le
      obtain ⟨hlo, _, _, _⟩ := pseudoHyperbolicDisk_radial_bounds hb (by norm_num) hw_half
      rw [show (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) = 1 / 3 by norm_num] at hlo
      have hw_pos := priv_one_sub_norm_sq_pos hw.1
      have hrad_le : (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) ≤ 9 * (1 - ‖b‖ ^ 2) ^ (-2 : ℝ) := by
        have h1 := Real.rpow_le_rpow_of_nonpos
          (mul_pos (by norm_num : (0 : ℝ) < 1 / 3) hb_pos) hlo (by norm_num : (-2 : ℝ) ≤ 0)
        refine h1.trans_eq ?_
        rw [Real.mul_rpow (by norm_num) hb_pos.le]
        congr 1; norm_num
      obtain ⟨_, _, _, hker_hi⟩ := pseudoHyperbolicDisk_kernel_bounds ha hb (by norm_num) hw_half
      rw [show ((1 + (1 / 2 : ℝ)) / (1 - 1 / 2)) ^ 3 = (27 : ℝ) by norm_num] at hker_hi
      have hmob_w_pos := priv_one_sub_norm_sq_pos (Complex.mapsTo_mobiusInvolution_ball ha hw.1)
      have hker_le : (1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s ≤
          (27 : ℝ) ^ s * (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ^ s :=
        (Real.rpow_le_rpow hmob_w_pos.le hker_hi hs0.le).trans_eq
          (Real.mul_rpow (by norm_num) hmob_b_pos.le)
      have hW_le : W a w ≤ ENNReal.ofReal (9 * (27 : ℝ) ^ s * (1 - ‖b‖ ^ 2) ^ (-2 : ℝ) *
          (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ^ s) := by
        dsimp only [W]
        refine ENNReal.ofReal_le_ofReal ?_
        have hprod1 := mul_le_mul hker_le hrad_le (Real.rpow_nonneg hw_pos.le _) (by positivity)
        have hprod2 := mul_le_mul h1mBw_le1 hprod1
          (mul_nonneg (Real.rpow_nonneg hmob_w_pos.le s) (Real.rpow_nonneg hw_pos.le _)) zero_le_one
        exact hprod2.trans_eq (by ring)
      calc G w ≤ ENNReal.ofReal (C_B ^ (-r) * TauCeti.pseudoHyperbolicExpr w b ^ (-r)) *
            ENNReal.ofReal (9 * (27 : ℝ) ^ s * (1 - ‖b‖ ^ 2) ^ (-2 : ℝ) *
              (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ^ s) := mul_le_mul hinv_le hW_le zero_le
              zero_le
        _ = ENNReal.ofReal K_n * ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hKn_nn]
            congr 1; dsimp [K_n]; ring
    calc ∫⁻ w in D_disk n, G w ∂Complex.diskArea
        ≤ ∫⁻ w in D_disk n,
            ENNReal.ofReal K_n * ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r))
              ∂Complex.diskArea := lintegral_mono_ae hae_pt
      _ = ENNReal.ofReal K_n *
            ∫⁻ w in D_disk n, ENNReal.ofReal (TauCeti.pseudoHyperbolicExpr w b ^ (-r))
              ∂Complex.diskArea := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K_n * ENNReal.ofReal (C_rad * (1 - ‖b‖ ^ 2) ^ 2) :=
          mul_le_mul_right (priv_setLIntegral_pseudoHyperbolicDisk_rpow_le hr₀_pos
            (by linarith [hr₀_half]) hr2 hb) _
      _ = ENNReal.ofReal C_loc *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ^ s) := by
          rw [← ENNReal.ofReal_mul hKn_nn,
            ← ENNReal.ofReal_mul (by dsimp [C_loc]; positivity)]
          congr 1
          have hcancel : (1 - ‖b‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖b‖ ^ 2) ^ 2 = 1 := by
            rw [← Real.rpow_natCast (1 - ‖b‖ ^ 2) 2, Nat.cast_ofNat,
              ← Real.rpow_add hb_pos, neg_add_cancel, Real.rpow_zero]
          dsimp [K_n, C_loc]
          linear_combination
            C_B ^ (-r) * 9 * (27 : ℝ) ^ s * C_rad *
              (1 - ‖Complex.mobiusInvolution a b‖ ^ 2) ^ s * hcancel
  have hsum_le : (∑' n : ι, ∫⁻ w in D_disk n, G w ∂Complex.diskArea) ≤
      ENNReal.ofReal C_loc * sCarlesonSup s (seqCarlesonMeasureSq s z) := by
    calc (∑' n : ι, ∫⁻ w in D_disk n, G w ∂Complex.diskArea)
        ≤ ∑' n : ι, ENNReal.ofReal C_loc *
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a ((z ∘ f_idx) n)‖ ^ 2) ^ s) :=
          _root_.tsum_le_tsum hDn_le
      _ = ENNReal.ofReal C_loc *
            ∑' n : ι,
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a ((z ∘ f_idx) n)‖ ^ 2) ^ s) :=
          ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C_loc *
            ∑' m : ℕ, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z m)‖ ^ 2) ^ s) :=
          mul_le_mul_right (tsum_comp_le_tsum_of_injective hf_inj
            (fun m ↦ ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z m)‖ ^ 2) ^ s))) _
      _ ≤ ENNReal.ofReal C_loc * sCarlesonSup s (seqCarlesonMeasureSq s z) := by
          rw [sCarlesonSup_seqCarlesonMeasureSq s hz_ball]
          exact mul_le_mul_right (le_biSup (fun b ↦ ∑' m : ℕ,
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b (z m)‖ ^ 2) ^ s)) ha) _
  exact hwhole.trans (add_le_add hΩ_le hsum_le)

/-- **Reciprocal-defect energy finiteness for $k$-interpolating partitions**: let $0 < s < 1$,
$1 \le p < \infty$, $k > 0$, and $0 \le q < 2 / k$. If $B$ is a Blaschke product on $\mathbb{D}$
associated with $z : \mathbb{N} \to \mathbb{C}$ such that $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$
is an $s$-Carleson measure and $z$ partitions into $k$ uniformly separated subsequences, then
`blaschkeReciprocalEnergy p q s B < ⊤`. -/
theorem blaschkeReciprocalEnergy_lt_top_of_partition {p q s : ℝ} {k : ℕ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) (hk : 0 < k) (hq0 : 0 ≤ q) (hqk : q < 2 / (k : ℝ))
    {z : ℕ → ℂ} {B : ℂ → ℂ} (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    (hc : ∃ c : ℕ → Fin k,
      ∀ i : Fin k, Complex.IsUniformlySeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1)) :
    blaschkeReciprocalEnergy p q s B < ⊤ := by
  obtain ⟨c, hc_us⟩ := hc
  have hk_real : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hqk_lt2 : q * (k : ℝ) < 2 := (lt_div_iff₀ hk_real).mp hqk
  have hqk_nn : 0 ≤ q * (k : ℝ) := mul_nonneg hq0 hk_real.le
  obtain ⟨_, hz_bl, _, _⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  let B_sub : Fin k → ℂ → ℂ := fun i ↦
    Complex.blaschkeSeqMap 1 (fun n : {n : ℕ // c n = i} ↦ z n.1)
  have hB_sub_bl : ∀ i : Fin k,
      Complex.IsDiskBlaschkeProductWithZeros (B_sub i) (fun n : {n : ℕ // c n = i} ↦ z n.1) :=
    fun i ↦ isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 (hz_bl.subtype {n : ℕ | c n = i})
  have hbound_i : ∀ i : Fin k, ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ a ∈ ball (0 : ℂ) 1,
      (∫⁻ w, (ENNReal.ofReal (‖B_sub i w‖ ^ (q * (k : ℝ))))⁻¹ *
          ENNReal.ofReal ((1 - ‖B w‖) ^ p *
            ((1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)))
          ∂Complex.diskArea) ≤ M :=
    fun i ↦ priv_subprod_factor_integral_bound hs0 hs1 hp hqk_nn hqk_lt2 hB hcarl
      (f_idx := (Subtype.val : {n : ℕ // c n = i} → ℕ)) Subtype.val_injective (hc_us i)
      (hB_sub_bl i)
  choose M hM_lt hM_le using hbound_i
  have hprod_M_lt : (∏ i : Fin k, (M i) ^ (1 / (k : ℝ))) < ⊤ :=
    ENNReal.prod_lt_top fun i _ ↦ ENNReal.rpow_lt_top_of_nonneg (by positivity) (hM_lt i).ne
  refine lt_of_le_of_lt ?_ hprod_M_lt
  rw [blaschkeReciprocalEnergy_eq_iSup_mobiusInvolution]
  refine iSup₂_le fun a ha ↦ ?_
  let W (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal ((1 - ‖B w‖) ^ p *
    ((1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)))
  have hB_ae : AEMeasurable B Complex.diskArea :=
    (hB.isDiskInnerFunction.differentiableOn.continuousOn.aemeasurable
      measurableSet_ball).smul_measure _
  have hW_ae : AEMeasurable W Complex.diskArea :=
    (((aemeasurable_const.sub hB_ae.norm).pow_const p).mul
      ((((measurable_const.sub
        ((priv_measurable_mobiusInvolution a).norm.pow_const 2)).pow_const s).mul
        ((measurable_const.sub (measurable_norm.pow_const 2)).pow_const
          (-2 : ℝ))).aemeasurable)).ennreal_ofReal
  let F_fac : Fin k → ℂ → ℝ≥0∞ := fun i w ↦
    (ENNReal.ofReal (‖B_sub i w‖ ^ q))⁻¹ * (W w) ^ (1 / (k : ℝ))
  have hF_ae : ∀ i ∈ (Finset.univ : Finset (Fin k)), AEMeasurable (F_fac i) Complex.diskArea :=
    fun i _ ↦ by
      have hBi_ae : AEMeasurable (B_sub i) Complex.diskArea :=
        ((hB_sub_bl i).isDiskInnerFunction.differentiableOn.continuousOn.aemeasurable
          measurableSet_ball).smul_measure _
      exact ((hBi_ae.norm.pow_const q).ennreal_ofReal.inv).mul (hW_ae.pow_const (1 / (k : ℝ)))
  have hae_all_ne : ∀ᵐ w ∂Complex.diskArea, ∀ i : Fin k, B_sub i w ≠ 0 :=
    ae_all_iff.mpr fun i ↦ ae_ne_zero_of_isDiskBlaschkeProductWithZeros (hB_sub_bl i)
  have hprod_eq : (∫⁻ w, ENNReal.ofReal ((1 - ‖B w‖) ^ p) / ENNReal.ofReal (‖B w‖ ^ q) *
        ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s *
          (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)) ∂Complex.diskArea) =
      ∫⁻ w, (∏ i ∈ (Finset.univ : Finset (Fin k)), F_fac i w) ∂Complex.diskArea := by
    refine lintegral_congr_ae ?_
    filter_upwards [priv_diskArea_ae_mem_ball, hae_all_ne] with w hw hne
    have hnorm_fac := priv_blaschke_norm_eq_prod_partition hB c w hw
    have hrpow_prod : ‖B w‖ ^ q = ∏ i : Fin k, ‖B_sub i w‖ ^ q := by
      rw [hnorm_fac]
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp [Real.one_rpow]
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi,
          Real.mul_rpow (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _), ih]
    have hofReal_prod : ENNReal.ofReal (‖B w‖ ^ q) =
        ∏ i : Fin k, ENNReal.ofReal (‖B_sub i w‖ ^ q) := by
      rw [hrpow_prod]
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi,
          ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) q), ih]
    have hinv_prod : (ENNReal.ofReal (‖B w‖ ^ q))⁻¹ =
        ∏ i : Fin k, (ENNReal.ofReal (‖B_sub i w‖ ^ q))⁻¹ := by
      rw [hofReal_prod]
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        have hi0 : ENNReal.ofReal (‖B_sub i w‖ ^ q) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne i)) q)).ne'
        rw [Finset.prod_insert hi, Finset.prod_insert hi,
          ENNReal.mul_inv (Or.inl hi0) (Or.inl ENNReal.ofReal_ne_top), ih]
    have hW_prod : ∏ _i : Fin k, (W w) ^ (1 / (k : ℝ)) = W w := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
        ← ENNReal.rpow_mul, one_div_mul_cancel hk_real.ne', ENNReal.rpow_one]
    have hBw1 : 0 ≤ (1 - ‖B w‖) ^ p :=
      Real.rpow_nonneg (sub_nonneg.mpr (hB.isDiskInnerFunction.norm_le_one hw)) p
    have hlhs : ENNReal.ofReal ((1 - ‖B w‖) ^ p) / ENNReal.ofReal (‖B w‖ ^ q) *
        ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a w‖ ^ 2) ^ s *
          (1 - ‖w‖ ^ 2) ^ (-2 : ℝ)) =
        (ENNReal.ofReal (‖B w‖ ^ q))⁻¹ * W w := by
      dsimp only [W]
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hBw1]
      ring
    rw [hlhs, hinv_prod, ← hW_prod, ← Finset.prod_mul_distrib]
  have huniv_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  have hhold := priv_lintegral_finset_prod_le Complex.diskArea huniv_ne hF_ae
  rw [Finset.card_univ, Fintype.card_fin] at hhold
  rw [hprod_eq]
  refine hhold.trans ?_
  gcongr with i
  refine (le_of_eq ?_).trans (hM_le i a ha)
  refine lintegral_congr_ae ?_
  filter_upwards [hae_all_ne] with w hne
  dsimp only [F_fac]
  have hpos_i : 0 < ‖B_sub i w‖ ^ q := Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne i)) q
  rw [ENNReal.mul_rpow_of_nonneg _ _ hk_real.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hk_real.ne', ENNReal.rpow_one,
    ← ENNReal.ofReal_inv_of_pos hpos_i,
    ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos_i),
    Real.inv_rpow hpos_i.le, ← Real.rpow_mul (norm_nonneg _),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne i)) _)]

/-- **Sufficiency of the $s$-Carleson condition for reciprocal-defect energy finiteness**: let
$0 < s < 1$ and $1 \le p < \infty$. If $z : \mathbb{N} \to \mathbb{C}$ is a sequence in
$\mathbb{D}$ such that $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure, $B$ is a
Blaschke product associated with $z$, and $0 \le q < 2 / k$ where $k =
\mathrm{minUniformlySeparatedParts}(z)$, then `blaschkeReciprocalEnergy p q s B < ⊤`. -/
theorem blaschkeReciprocalEnergy_lt_top {p q s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : 1 ≤ p) {z : ℕ → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    (hq0 : 0 ≤ q) (hq : q < 2 / (minUniformlySeparatedParts z : ℝ)) :
    blaschkeReciprocalEnergy p q s B < ⊤ := by
  obtain ⟨hk, hc⟩ := minUniformlySeparatedParts_spec hs0 hs1.le
    hB.satisfiesDiskBlaschkeCondition.mem_ball hcarl
  exact blaschkeReciprocalEnergy_lt_top_of_partition hs0 hs1 hp hk hq0 hq hB hcarl hc

end ReciprocalEnergySufficiency

/-! ### 4. Main Reciprocal Blaschke Characterization and Dyadic Non-Vacuity -/

section ReciprocalBlaschkeCharacterization

/-- Exact identity between the diagonal energy `blaschkeReciprocalEnergy p p s B` and the
explicitly zero-guarded reciprocal-defect integral
$\sup_{\varphi \in \mathrm{Aut}(\mathbb{D})} \int_{\mathbb{D}} (\|B(\varphi(w))\|^{-1} - 1)^p
(1 - \|w\|^2)^{s - 2}\,dm(w)$
whenever $\|B\| \le 1$ on $\mathbb{D}$ and $B \ne 0$ `Complex.diskArea`-almost everywhere. -/
theorem blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_guarded (p s : ℝ)
    {B : ℂ → ℂ} (hB_le : ∀ w ∈ ball (0 : ℂ) 1, ‖B w‖ ≤ 1)
    (hB_ne : ∀ᵐ w ∂Complex.diskArea, B w ≠ 0) :
    blaschkeReciprocalEnergy p p s B =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, (if B (φ w) = 0 then ⊤
          else ENNReal.ofReal ((‖B (φ w)‖⁻¹ - 1) ^ p * (1 - ‖w‖ ^ 2) ^ (s - 2)))
          ∂Complex.diskArea := by
  rw [blaschkeReciprocalEnergy_eq_iSup_ofReal p p s hB_ne]
  refine iSup_congr fun φ ↦ iSup_congr fun hφ ↦ lintegral_congr_ae ?_
  filter_upwards [priv_diskArea_ae_mem_ball, priv_ae_comp_aut_ne_zero_of_ae_ne_zero hB_ne hφ]
    with w hw hne
  rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne]
  have ht_pos : 0 < ‖B (φ w)‖ := norm_pos_iff.mpr hne
  have ht_le1 : ‖B (φ w)‖ ≤ 1 := hB_le _ (hφ.mapsTo hw)
  have hdiv : (1 - ‖B (φ w)‖) ^ p / ‖B (φ w)‖ ^ p = (‖B (φ w)‖⁻¹ - 1) ^ p := by
    rw [← Real.div_rpow (sub_nonneg.mpr ht_le1) ht_pos.le]
    congr 1
    field_simp [ht_pos.ne']
  rw [hdiv]

/-- Exact identity between the diagonal energy `blaschkeReciprocalEnergy p p s B` and the
unguarded `ENNReal.ofReal` reciprocal-defect integral whenever $\|B\| \le 1$ on $\mathbb{D}$ and
$B \ne 0$ `Complex.diskArea`-almost everywhere. -/
theorem blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_ofReal (p s : ℝ)
    {B : ℂ → ℂ} (hB_le : ∀ w ∈ ball (0 : ℂ) 1, ‖B w‖ ≤ 1)
    (hB_ne : ∀ᵐ w ∂Complex.diskArea, B w ≠ 0) :
    blaschkeReciprocalEnergy p p s B =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal ((‖B (φ w)‖⁻¹ - 1) ^ p * (1 - ‖w‖ ^ 2) ^ (s - 2))
          ∂Complex.diskArea := by
  rw [blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_guarded p s hB_le hB_ne]
  refine iSup_congr fun φ ↦ iSup_congr fun hφ ↦ lintegral_congr_ae ?_
  filter_upwards [priv_ae_comp_aut_ne_zero_of_ae_ne_zero hB_ne hφ] with w hne
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

/-- **Characterization of $s$-Carleson zero sequences via `blaschkeReciprocalEnergy`**: for
$0 < s < 1$, $1 \le p < 2$, a separated sequence $z : \mathbb{N} \to \mathbb{C}$ in $\mathbb{D}$,
and a Blaschke product $B$ associated with $z$, $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an
$s$-Carleson measure if and only if `blaschkeReciprocalEnergy p p s B < ⊤`. -/
theorem isSCarlesonMeasure_iff_blaschkeReciprocalEnergy_lt_top {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 ≤ p) (hp2 : p < 2)
    {z : ℕ → ℂ} {B : ℂ → ℂ} (hsep : IsSeparatedSeq z)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
      blaschkeReciprocalEnergy p p s B < ⊤ := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  constructor
  · intro hcarl
    have hus : Complex.IsUniformlySeparatedSeq z :=
      isUniformlySeparatedSeq_of_isSeparatedSeq_of_isSCarlesonMeasure hs0 hs1.le hsep hcarl
    have hk1 : minUniformlySeparatedParts z = 1 :=
      minUniformlySeparatedParts_eq_one_of_isUniformlySeparatedSeq hus
    refine blaschkeReciprocalEnergy_lt_top hs0 hs1 hp1 hB hcarl hp_pos.le ?_
    rw [hk1, Nat.cast_one, div_one]; exact hp2
  · exact isSCarlesonMeasure_of_blaschkeReciprocalEnergy_lt_top hp_pos hp_pos.le hs0 hs1 hB

/-- **Reciprocal-quotient characterization of $s$-Carleson Blaschke zero sequences**: for
$0 < s < 1$, $1 \le p < 2$, a separated sequence $z : \mathbb{N} \to \mathbb{C}$ in $\mathbb{D}$,
and a Blaschke product $B$ associated with $z$, $\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an
$s$-Carleson measure if and only if
$\sup_{\varphi \in \mathrm{Aut}(\mathbb{D})} \int_{\mathbb{D}}
\frac{(1 - \|B(\varphi(w))\|)^p}{\|B(\varphi(w))\|^p} (1 - \|w\|^2)^{s - 2}\,dm(w) < \infty$. -/
theorem isSCarlesonMeasure_iff_reciprocal_blaschke_integral_lt_top {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 ≤ p) (hp2 : p < 2)
    {z : ℕ → ℂ} {B : ℂ → ℂ} (hsep : IsSeparatedSeq z)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal (1 - ‖B (φ w)‖) ^ p / ENNReal.ofReal (‖B (φ w)‖ ^ p) *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea) < ⊤ := by
  rw [isSCarlesonMeasure_iff_blaschkeReciprocalEnergy_lt_top hs0 hs1 hp1 hp2 hsep hB,
    blaschkeReciprocalEnergy_def]
  have hp_nn : 0 ≤ p := zero_le_one.trans hp1
  have heq : (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal ((1 - ‖B (φ w)‖) ^ p) / ENNReal.ofReal (‖B (φ w)‖ ^ p) *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea) =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal (1 - ‖B (φ w)‖) ^ p / ENNReal.ofReal (‖B (φ w)‖ ^ p) *
          ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := by
    refine iSup_congr fun φ ↦ iSup_congr fun hφ ↦ lintegral_congr_ae ?_
    filter_upwards [priv_diskArea_ae_mem_ball] with w hw
    rw [ENNReal.ofReal_rpow_of_nonneg
      (sub_nonneg.mpr (hB.isDiskInnerFunction.norm_le_one (hφ.mapsTo hw))) hp_nn]
  rw [heq]

/-- **Guarded $(\|B(\varphi(w))\|^{-1} - 1)^p$ characterization of $s$-Carleson Blaschke zero
sequences**: for $0 < s < 1$, $1 \le p < 2$, a separated sequence $z : \mathbb{N} \to \mathbb{C}$
in $\mathbb{D}$, and a Blaschke product $B$ associated with $z$,
$\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure if and only if the explicitly
zero-guarded supremum
$\sup_{\varphi \in \mathrm{Aut}(\mathbb{D})} \int_{\mathbb{D}} (\|B(\varphi(w))\|^{-1} - 1)^p
(1 - \|w\|^2)^{s - 2}\,dm(w)$ is finite. -/
theorem isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_guarded_lt_top {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 ≤ p) (hp2 : p < 2)
    {z : ℕ → ℂ} {B : ℂ → ℂ} (hsep : IsSeparatedSeq z)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, (if B (φ w) = 0 then ⊤
          else ENNReal.ofReal ((‖B (φ w)‖⁻¹ - 1) ^ p * (1 - ‖w‖ ^ 2) ^ (s - 2)))
          ∂Complex.diskArea) < ⊤ := by
  rw [isSCarlesonMeasure_iff_blaschkeReciprocalEnergy_lt_top hs0 hs1 hp1 hp2 hsep hB,
    blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_guarded p s
      (fun _ hw ↦ hB.isDiskInnerFunction.norm_le_one hw)
      (ae_ne_zero_of_isDiskBlaschkeProductWithZeros hB)]

/-- **Unguarded `ENNReal.ofReal` $(\|B(\varphi(w))\|^{-1} - 1)^p$ characterization of $s$-Carleson
Blaschke zero sequences**: since every Blaschke product $B$ vanishes only on a `Complex.diskArea`
null set, the zero-guarded condition in
`isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_guarded_lt_top` is equivalent to the unguarded
`ENNReal.ofReal` area integral condition. -/
theorem isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_lt_top {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 ≤ p) (hp2 : p < 2)
    {z : ℕ → ℂ} {B : ℂ → ℂ} (hsep : IsSeparatedSeq z)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, ENNReal.ofReal ((‖B (φ w)‖⁻¹ - 1) ^ p * (1 - ‖w‖ ^ 2) ^ (s - 2))
          ∂Complex.diskArea) < ⊤ := by
  rw [isSCarlesonMeasure_iff_blaschkeReciprocalEnergy_lt_top hs0 hs1 hp1 hp2 hsep hB,
    blaschkeReciprocalEnergy_diag_eq_iSup_inv_sub_one_ofReal p s
      (fun _ hw ↦ hB.isDiskInnerFunction.norm_le_one hw)
      (ae_ne_zero_of_isDiskBlaschkeProductWithZeros hB)]

/-- **Concrete intended-domain non-vacuity benchmark on `dyadicRadialSeq`**: for every $0 < s < 1$
and $1 \le p < 2$, the infinite radial sequence $z_n = 1 - 2^{-(n+1)}$ and its associated
infinite Blaschke product $B = \mathrm{blaschkeSeqMap}\,1\,\mathrm{dyadicRadialSeq}$ jointly
inhabit every hypothesis and both equivalent conditions of the reciprocal Blaschke
characterization while being genuinely non-constant on $\mathbb{D}$. -/
theorem dyadicRadialSeq_blaschkeReciprocal_benchmark {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp1 : 1 ≤ p) (hp2 : p < 2) :
    IsSeparatedSeq dyadicRadialSeq ∧
      Complex.IsBlaschkeSeq dyadicRadialSeq ∧
      Complex.IsDiskBlaschkeProductWithZeros
        (Complex.blaschkeSeqMap 1 dyadicRadialSeq) dyadicRadialSeq ∧
      (¬ ∃ c : ℂ, ∀ w ∈ ball (0 : ℂ) 1,
        Complex.blaschkeSeqMap 1 dyadicRadialSeq w = c) ∧
      IsSCarlesonMeasure s (seqCarlesonMeasureSq s dyadicRadialSeq) ∧
      blaschkeReciprocalEnergy p p s (Complex.blaschkeSeqMap 1 dyadicRadialSeq) < ⊤ ∧
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∫⁻ w, (if Complex.blaschkeSeqMap 1 dyadicRadialSeq (φ w) = 0 then ⊤
          else ENNReal.ofReal ((‖Complex.blaschkeSeqMap 1 dyadicRadialSeq (φ w)‖⁻¹ - 1) ^ p *
            (1 - ‖w‖ ^ 2) ^ (s - 2))) ∂Complex.diskArea) < ⊤ := by
  have hz_bl : Complex.IsBlaschkeSeq dyadicRadialSeq :=
    isUniformlySeparatedSeq_dyadicRadialSeq.isBlaschkeSeq
  have hB : Complex.IsDiskBlaschkeProductWithZeros
      (Complex.blaschkeSeqMap 1 dyadicRadialSeq) dyadicRadialSeq :=
    isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hz_bl
  have hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s dyadicRadialSeq) :=
    isSCarlesonMeasure_seqCarlesonMeasureSq_dyadicRadialSeq hs0
  have hnonconst : ¬ ∃ c : ℂ, ∀ w ∈ ball (0 : ℂ) 1,
      Complex.blaschkeSeqMap 1 dyadicRadialSeq w = c := by
    rintro ⟨c, hc⟩
    have hz0 : Complex.blaschkeSeqMap 1 dyadicRadialSeq (dyadicRadialSeq 0) = 0 := by
      rw [← Complex.coe_blaschkeSeqHInfty_apply 1 hz_bl ⟨dyadicRadialSeq 0,
        dyadicRadialSeq_mem_ball 0⟩]
      exact (Complex.coe_blaschkeSeqHInfty_eq_zero_iff 1 hz_bl ⟨_, _⟩).mpr ⟨0, rfl⟩
    have h0_ne : Complex.blaschkeSeqMap 1 dyadicRadialSeq 0 ≠ 0 := by
      rw [← Complex.coe_blaschkeSeqHInfty_apply 1 hz_bl ⟨0, mem_ball_self zero_lt_one⟩]
      intro h0
      obtain ⟨k, hk⟩ := (Complex.coe_blaschkeSeqHInfty_eq_zero_iff 1 hz_bl ⟨0, _⟩).mp h0
      have hnorm0 : ‖dyadicRadialSeq k‖ = 0 := by rw [← hk, norm_zero]
      have h1 : 1 - ‖dyadicRadialSeq k‖ = (2 : ℝ) ^ (-(k + 1 : ℝ)) :=
        one_sub_norm_dyadicRadialSeq k
      have hle : (2 : ℝ) ^ (-(k + 1 : ℝ)) ≤ 1 / 2 := by
        rw [show -(k + 1 : ℝ) = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]
        calc (2⁻¹ : ℝ) ^ (k + 1)
            ≤ (2⁻¹ : ℝ) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos k)
          _ = 1 / 2 := by norm_num
      linarith
    exact h0_ne ((hc 0 (mem_ball_self zero_lt_one)).trans
      ((hc (dyadicRadialSeq 0) (dyadicRadialSeq_mem_ball 0)).symm.trans hz0))
  exact ⟨isSeparatedSeq_dyadicRadialSeq, hz_bl, hB, hnonconst, hcarl,
    (isSCarlesonMeasure_iff_blaschkeReciprocalEnergy_lt_top hs0 hs1 hp1 hp2
      isSeparatedSeq_dyadicRadialSeq hB).mp hcarl,
    (isSCarlesonMeasure_iff_inv_norm_blaschke_sub_one_guarded_lt_top hs0 hs1 hp1 hp2
      isSeparatedSeq_dyadicRadialSeq hB).mp hcarl⟩

end ReciprocalBlaschkeCharacterization

end Papers.arxiv_2208_03706
