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

import PaperLib.Analysis.Complex.BlochCarleson.CarlesonSeparation
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import PaperLib.Analysis.CoronaCauchyBeltrami.CarlesonBlaschke
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Interpolating Sequences, Blaschke Bounds, and Perturbation Stability

Quantitative Blaschke-product estimates, growth-space local vanishing bounds, finite-union
partitions of $s$-Carleson sequences, and pseudo-hyperbolic perturbation stability in Lean with
standard axioms for Guanlong Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius
invariant function spaces"* (`arXiv:2208.03706v1`).

## Main declarations
- **Interpolating sequence characterizations**:
  `isInterpolatingFor_memDiskHInfty_iff_isUniformlySeparatedSeq`,
  `isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq`,
  `isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure`,
  `isUniformlySeparatedSeq_of_isSeparatedSeq_of_isSCarlesonMeasure`.
- **Blaschke modulus and derivative bounds**:
  `exists_norm_blaschke_ge_of_pseudoHyperbolicDist_ge`,
  `exists_norm_blaschke_ge_mul_pseudoHyperbolicDist`,
  `norm_deriv_blaschke_ge_on_pseudoHyperbolicDisk`,
  `norm_deriv_blaschke_at_zero_eq`.
- **Growth-space vanishing bound**: `norm_le_mul_pseudoHyperbolicDist_of_memDiskGrowthSpace`.
- **Finite-union partition and perturbation stability**:
  `exists_partition_uniformlySeparated_of_sCarlesonSup`,
  `exists_partition_uniformlySeparated_of_isSCarlesonMeasure`,
  `exists_prod_interpolatingBlaschke_of_isSCarlesonMeasure`,
  `isCarlesonNewmanBlaschkeProduct_iff_exists_isSCarlesonMeasure`,
  `sCarleson_of_pseudoHyperbolicDist_le`, `sCarleson_iff_of_pseudoHyperbolicDist_le`,
  `isSeparatedSeq_of_pseudoHyperbolicDist_le`,
  `isUniformlySeparatedSeq_of_pseudoHyperbolicDist_le`.

## Source correspondence
`main.tex`, Section 1 (lines 123–139), Section 2 (lines 188–192,
258–263), Section 3 (lines 391–406, 417, 504), and Section 4 (lines 536–542, 560–610, 715).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. $s$-Carleson Supremum Helper and $H^\infty(\mathbb{D})$ Interpolating Sequences -/

section InterpolatingSequenceBridge

private lemma priv_levelSet_subset_carlesonBox {w : ℂ} {h : ℝ} (hw_half : 1 / 2 ≤ ‖w‖)
    (hw1 : ‖w‖ < 1) (hh0 : 0 < h) (hh_half : h ≤ 1 / 2) :
    {z ∈ ball (0 : ℂ) 1 | ‖1 - star w * z‖ < h} ⊆
      carlesonBox (Complex.arg w) (2 * Real.pi * h) := by
  intro z ⟨hz_ball, hdist⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
  have hrev : 1 - ‖w‖ * ‖z‖ ≤ ‖1 - star w * z‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (star w * z)
    rwa [norm_one, norm_mul, norm_star] at h1
  have hz_rad : 1 - h < ‖z‖ := by
    have : 1 - ‖z‖ ≤ 1 - ‖w‖ * ‖z‖ := by nlinarith [norm_nonneg z]
    linarith
  have hz_half : 1 / 2 < ‖z‖ := by linarith
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_half; linarith
  have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw_half; linarith
  set θ₀ : ℝ := Complex.arg w
  set ζ_w : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I)
  set ζ_z : ℂ := z / (‖z‖ : ℂ)
  have hζ_w_norm : ‖ζ_w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ₀
  have hζ_z_norm : ‖ζ_z‖ = 1 := by
    dsimp [ζ_z]
    rw [norm_div, Complex.norm_of_nonneg (norm_nonneg z), div_self (norm_ne_zero_iff.mpr hz_ne)]
  have hw_eq : w = (‖w‖ : ℂ) * ζ_w := (Complex.norm_mul_exp_arg_mul_I w).symm
  have hz_eq : z = (‖z‖ : ℂ) * ζ_z := by
    dsimp [ζ_z]; exact (mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr hz_ne))).symm
  set u : ℂ := ζ_z * star ζ_w
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_mul, Complex.norm_conj, hζ_z_norm, hζ_w_norm, mul_one]
  set φ : ℝ := Complex.arg u
  have hexp_φ : Complex.exp ((φ : ℂ) * Complex.I) = u := by
    have h1 := Complex.norm_mul_exp_arg_mul_I u
    rwa [hu_norm, Complex.ofReal_one, one_mul] at h1
  set θ : ℝ := θ₀ + φ
  have hexp_θ : Complex.exp ((θ : ℂ) * Complex.I) = ζ_z := by
    have hww : ζ_w * star ζ_w = 1 := by
      rw [Complex.star_def, Complex.mul_conj', hζ_w_norm, Complex.ofReal_one, one_pow]
    calc Complex.exp ((θ : ℂ) * Complex.I)
        = Complex.exp ((θ₀ : ℂ) * Complex.I + (φ : ℂ) * Complex.I) := by
            congr 1; dsimp [θ]; push_cast; ring
      _ = ζ_w * Complex.exp ((φ : ℂ) * Complex.I) := Complex.exp_add _ _
      _ = ζ_w * (ζ_z * star ζ_w) := by rw [hexp_φ]
      _ = ζ_z * (ζ_w * star ζ_w) := by ring
      _ = ζ_z := by rw [hww, mul_one]
  set rp : ℝ := ‖w‖ * ‖z‖
  have hrp_ge : 1 / 4 ≤ rp := by dsimp [rp]; nlinarith
  have hprod_eq : star w * z = (rp : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    conv_lhs => rw [hw_eq, hz_eq]
    rw [hexp_φ]
    change (starRingEnd ℂ ((‖w‖ : ℂ) * ζ_w)) * ((‖z‖ : ℂ) * ζ_z) = _
    rw [map_mul, Complex.conj_ofReal]
    dsimp [u, rp]; push_cast; ring
  have hnorm_sq : ‖1 - star w * z‖ ^ 2 = (1 - rp) ^ 2 + 4 * rp * Real.sin (φ / 2) ^ 2 := by
    rw [hprod_eq, ← Complex.normSq_eq_norm_sq, Complex.exp_ofReal_mul_I,
      show (1 : ℂ) - (rp : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) =
        ((1 - rp * Real.cos φ : ℝ) : ℂ) + ((-rp * Real.sin φ : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.normSq_add_mul_I]
    have hc2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
      rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring_nf
    linear_combination rp ^ 2 * Real.cos_sq_add_sin_sq φ + (-2 * rp) * hc2
  have hφ_abs_le : |φ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : -Real.pi < φ := Complex.neg_pi_lt_arg u
    have h2 : φ ≤ Real.pi := Complex.arg_le_pi u
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨h1.le, h2⟩) zero_le_two
  have hjordan : |φ| / Real.pi ≤ |Real.sin (φ / 2)| := by
    have h1 := Real.mul_abs_le_abs_sin hφ_abs_le
    rwa [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      show 2 / Real.pi * (|φ| / 2) = |φ| / Real.pi by field_simp [Real.pi_pos.ne']] at h1
  have hφ_lt : |φ| < Real.pi * h := by
    have hsq1 : (|φ| / Real.pi) ^ 2 ≤ Real.sin (φ / 2) ^ 2 := by
      have h := sq_le_sq₀ (by positivity) (abs_nonneg _) |>.mpr hjordan
      rwa [sq_abs] at h
    have hsq2 : (|φ| / Real.pi) ^ 2 < h ^ 2 := by
      have : (|φ| / Real.pi) ^ 2 ≤ ‖1 - star w * z‖ ^ 2 := by
        rw [hnorm_sq]; nlinarith [sq_nonneg (1 - rp), sq_nonneg (Real.sin (φ / 2))]
      exact this.trans_lt (pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero)
    have hdiv_lt : |φ| / Real.pi < h :=
      (sq_lt_sq₀ (by positivity) hh0.le).mp hsq2
    rw [mul_comm]
    exact (div_lt_iff₀ Real.pi_pos).mp hdiv_lt
  rw [mem_carlesonBox_iff]
  refine ⟨hz_ball, ‖z‖, ?_, hz1, ζ_z, ?_, hz_eq⟩
  · rw [mul_div_cancel_left₀ h (mul_ne_zero two_ne_zero Real.pi_pos.ne')]; exact hz_rad
  · rw [mem_unitCircleArc_iff]
    refine ⟨θ, ⟨?_, ?_⟩, hexp_θ⟩ <;> dsimp [θ]
    · linarith [(abs_lt.mp hφ_lt).1, show 2 * Real.pi * h / 2 = Real.pi * h by ring]
    · linarith [(abs_lt.mp hφ_lt).2, show 2 * Real.pi * h / 2 = Real.pi * h by ring]

private lemma priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top {s : ℝ} (hs : 0 < s)
    {μ : Measure ℂ} : IsSCarlesonMeasure s μ ↔ sCarlesonSup s μ < ⊤ := by
  constructor
  · rintro ⟨hfin, C, hC, hbox⟩
    set M_ball : ℝ := (μ (ball (0 : ℂ) 1)).toReal
    have hM_ball_nn : 0 ≤ M_ball := ENNReal.toReal_nonneg
    have hμ_ball : μ (ball (0 : ℂ) 1) = ENNReal.ofReal M_ball :=
      (ENNReal.ofReal_toReal hfin.ne).symm
    set q : ℝ := (2 : ℝ) ^ (-s)
    have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two (-s)
    have hq_lt : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
    set C₁ : ℝ := max (C * (4 * Real.pi) ^ s) (M_ball * 4 ^ s)
    set B_sup : ℝ := max (4 ^ s * M_ball) (2 ^ s * C₁ * (1 - q)⁻¹)
    suffices hle : sCarlesonSup s μ ≤ ENNReal.ofReal B_sup from hle.trans_lt ENNReal.ofReal_lt_top
    rw [sCarlesonSup_def]; refine iSup₂_le fun w hw ↦ ?_
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    by_cases hw_half : ‖w‖ < 1 / 2
    · have hpt : ∀ z ∈ ball (0 : ℂ) 1,
          ENNReal.ofReal (((1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2) ^ s) ≤
            ENNReal.ofReal (4 ^ s) := fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hden : 1 / 2 ≤ ‖1 - star w * z‖ := by
          have h1 := norm_sub_norm_le (1 : ℂ) (star w * z)
          rw [norm_one, norm_mul, norm_star] at h1; nlinarith [norm_nonneg w, norm_nonneg z]
        have hquot : (1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (pow_pos (by linarith) 2)]
          nlinarith [sq_nonneg ‖w‖, sq_nonneg (‖1 - star w * z‖ - 1 / 2)]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (div_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1).le (sq_nonneg _))
          hquot hs.le)
      calc ∫⁻ z in ball (0 : ℂ) 1,
              ENNReal.ofReal (((1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2) ^ s) ∂μ
          ≤ ∫⁻ _ in ball (0 : ℂ) 1, ENNReal.ofReal (4 ^ s) ∂μ :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ENNReal.ofReal (4 ^ s * M_ball) := by
            rw [setLIntegral_const, hμ_ball, ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal B_sup := ENNReal.ofReal_le_ofReal (le_max_left _ _)
    · push Not at hw_half; set δ : ℝ := 1 - ‖w‖; have hδ0 : 0 < δ := sub_pos.mpr hw1
      let E : ℕ → Set ℂ := fun k ↦
        {z ∈ ball (0 : ℂ) 1 | ‖1 - star w * z‖ < (2 : ℝ) ^ (k + 1) * δ}
      have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦ measurableSet_ball.inter
        (isOpen_lt (continuous_norm.comp (continuous_const.sub (continuous_const.mul
          continuous_id))) continuous_const).measurableSet
      have hE_sub : ∀ k, E k ⊆ ball (0 : ℂ) 1 := fun _ _ hz ↦ hz.1
      have hμ_E : ∀ k : ℕ,
          μ (E k) ≤ ENNReal.ofReal (C₁ * ((2 : ℝ) ^ k * δ) ^ s) := fun k ↦ by
        set h : ℝ := (2 : ℝ) ^ (k + 1) * δ; have hh0 : 0 < h := by dsimp [h]; positivity
        by_cases hh_half : h ≤ 1 / 2
        · have hsub := priv_levelSet_subset_carlesonBox hw_half hw1 hh0 hh_half
          have hℓ_mem : 2 * Real.pi * h ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) :=
            ⟨by positivity, by nlinarith [Real.pi_pos]⟩
          refine (measure_mono hsub).trans ((hbox (Complex.arg w) _ hℓ_mem).trans
            (ENNReal.ofReal_le_ofReal ?_))
          have hrw : (2 * Real.pi * h) ^ s = (4 * Real.pi) ^ s * ((2 : ℝ) ^ k * δ) ^ s := by
            dsimp [h]; rw [show 2 * Real.pi * ((2 : ℝ) ^ (k + 1) * δ) =
              (4 * Real.pi) * ((2 : ℝ) ^ k * δ) by rw [pow_succ']; ring,
              Real.mul_rpow (by positivity) (by positivity)]
          rw [hrw, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · push Not at hh_half
          refine (measure_mono (hE_sub k)).trans ?_
          rw [hμ_ball]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1_le : 1 ≤ 4 ^ s * ((2 : ℝ) ^ k * δ) ^ s := by
            have hbase : 1 ≤ 4 * ((2 : ℝ) ^ k * δ) := by
              dsimp [h] at hh_half; rw [pow_succ'] at hh_half; linarith
            calc (1 : ℝ) = 1 ^ s := (Real.one_rpow s).symm
              _ ≤ (4 * ((2 : ℝ) ^ k * δ)) ^ s := Real.rpow_le_rpow zero_le_one hbase hs.le
              _ = 4 ^ s * ((2 : ℝ) ^ k * δ) ^ s := Real.mul_rpow (by positivity) (by positivity)
          calc M_ball ≤ M_ball * (4 ^ s * ((2 : ℝ) ^ k * δ) ^ s) :=
                le_mul_of_one_le_right hM_ball_nn h1_le
            _ = (M_ball * 4 ^ s) * ((2 : ℝ) ^ k * δ) ^ s := by ring
            _ ≤ C₁ * ((2 : ℝ) ^ k * δ) ^ s :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      let coeff : ℕ → ℝ := fun k ↦ (2 / ((2 : ℝ) ^ (2 * k) * δ)) ^ s
      have hpt : ∀ z ∈ ball (0 : ℂ) 1,
          ENNReal.ofReal (((1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2) ^ s) ≤
            ∑' k : ℕ, ENNReal.ofReal (coeff k) * (E k).indicator 1 z := fun z hz ↦ by
        have hex : ∃ k : ℕ, z ∈ E k := by
          obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ0 (by norm_num : (0 : ℝ) < 2))
            (by norm_num : (2⁻¹ : ℝ) < 1)
          have hgt : 2 < (2 : ℝ) ^ (k + 1) * δ := by
            have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hm := mul_lt_mul_of_pos_left hk hp
            rw [inv_pow, mul_inv_cancel₀ hp.ne'] at hm; rw [pow_succ']; linarith
          refine ⟨k, hz, ?_⟩
          have hle2 : ‖1 - star w * z‖ ≤ 2 := (norm_sub_le 1 _).trans (by
            rw [norm_one, norm_mul, norm_star]
            linarith [mul_le_mul hw1.le (mem_ball_zero_iff.mp hz).le (norm_nonneg z) zero_le_one])
          exact hle2.trans_lt hgt
        classical
        let k₀ : ℕ := Nat.find hex
        have hden_ge : (2 : ℝ) ^ k₀ * δ ≤ ‖1 - star w * z‖ := by
          rcases eq_or_ne k₀ 0 with hk0 | hkpos
          · rw [hk0, pow_zero, one_mul]
            have h1 := norm_sub_norm_le (1 : ℂ) (star w * z)
            rw [norm_one, norm_mul, norm_star] at h1
            have h2 := mul_le_of_le_one_right (norm_nonneg w) (mem_ball_zero_iff.mp hz).le
            exact (show δ ≤ 1 - ‖w‖ * ‖z‖ by dsimp [δ]; linarith).trans h1
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
            have hnot : z ∉ E m := Nat.find_min hex (by omega)
            rw [hm]; exact not_lt.mp fun hlt ↦ hnot ⟨hz, hlt⟩
        refine le_trans ?_ (_root_.le_tsum _ k₀)
        rw [Set.indicator_of_mem (Nat.find_spec hex), Pi.one_apply, mul_one]
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow
          (div_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1).le (sq_nonneg _)) ?_ hs.le)
        have hden_pos : 0 < (2 : ℝ) ^ k₀ * δ := by positivity
        have hden_sq := pow_le_pow_left₀ hden_pos.le hden_ge 2
        have hnum_le : 1 - ‖w‖ ^ 2 ≤ 2 * δ := by dsimp [δ]; nlinarith
        refine (div_le_div₀ (by positivity) hnum_le (pow_pos hden_pos 2) hden_sq).trans_eq ?_
        have hp2 : ((2 : ℝ) ^ k₀) ^ 2 = (2 : ℝ) ^ (2 * k₀) := by rw [mul_comm, pow_mul]
        change (2 * δ) / ((2 : ℝ) ^ k₀ * δ) ^ 2 = (2 / ((2 : ℝ) ^ (2 * k₀) * δ))
        rw [mul_pow, hp2]; field_simp [hδ0.ne']
      have hmeas_term : ∀ k : ℕ,
          Measurable (fun z : ℂ ↦ ENNReal.ofReal (coeff k) * (E k).indicator 1 z) :=
        fun k ↦ measurable_const.mul (measurable_const.indicator (hE_meas k))
      calc ∫⁻ z in ball (0 : ℂ) 1,
              ENNReal.ofReal (((1 - ‖w‖ ^ 2) / ‖1 - star w * z‖ ^ 2) ^ s) ∂μ
          ≤ ∫⁻ z in ball (0 : ℂ) 1,
              (∑' k : ℕ, ENNReal.ofReal (coeff k) * (E k).indicator 1 z) ∂μ :=
            setLIntegral_mono' measurableSet_ball hpt
        _ = ∑' k : ℕ, ∫⁻ z in ball (0 : ℂ) 1,
              ENNReal.ofReal (coeff k) * (E k).indicator 1 z ∂μ :=
            lintegral_tsum fun k ↦ (hmeas_term k).aemeasurable
        _ = ∑' k : ℕ, ENNReal.ofReal (coeff k) * μ (E k) := by
            refine tsum_congr fun k ↦ ?_
            have hind_int : ∫⁻ z in ball (0 : ℂ) 1, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ =
                μ (E k) := by
              rw [lintegral_indicator (hE_meas k), setLIntegral_const,
                Measure.restrict_apply (hE_meas k), Set.inter_eq_left.mpr (hE_sub k), one_mul]
            calc ∫⁻ z in ball (0 : ℂ) 1,
                    ENNReal.ofReal (coeff k) * (E k).indicator 1 z ∂μ
                = ENNReal.ofReal (coeff k) *
                    ∫⁻ z in ball (0 : ℂ) 1, (E k).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂μ :=
                  lintegral_const_mul (ENNReal.ofReal (coeff k))
                    (measurable_const.indicator (hE_meas k))
              _ = ENNReal.ofReal (coeff k) * μ (E k) := by rw [hind_int]
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 ^ s * C₁ * q ^ k) := by
            refine _root_.tsum_le_tsum fun k ↦ (mul_le_mul_right (hμ_E k) _).trans_eq ?_
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [coeff, q]
            have halg : (2 / ((2 : ℝ) ^ (2 * k) * δ)) * ((2 : ℝ) ^ k * δ) =
                2 * ((2 : ℝ) ^ k)⁻¹ := by
              rw [show (2 : ℝ) ^ (2 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [two_mul, pow_add]]
              field_simp [hδ0.ne']
            have hinv_pow : (((2 : ℝ) ^ k)⁻¹) ^ s = ((2 : ℝ) ^ (-s)) ^ k := by
              rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 k,
                ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k,
                ← Real.rpow_mul zero_le_two, ← Real.rpow_neg zero_le_two]
              congr 1; ring
            calc (2 / ((2 : ℝ) ^ (2 * k) * δ)) ^ s * (C₁ * ((2 : ℝ) ^ k * δ) ^ s)
                = C₁ * ((2 / ((2 : ℝ) ^ (2 * k) * δ)) ^ s * ((2 : ℝ) ^ k * δ) ^ s) := by ring
              _ = C₁ * ((2 / ((2 : ℝ) ^ (2 * k) * δ)) * ((2 : ℝ) ^ k * δ)) ^ s := by
                    rw [← Real.mul_rpow (by positivity) (by positivity)]
              _ = 2 ^ s * C₁ * ((2 : ℝ) ^ (-s)) ^ k := by
                    rw [halg, Real.mul_rpow zero_le_two (by positivity), hinv_pow]; ring
        _ = ENNReal.ofReal (2 ^ s * C₁ * (1 - q)⁻¹) := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              ((summable_geometric_of_lt_one hq_pos.le hq_lt).mul_left (2 ^ s * C₁)),
              tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt]
        _ ≤ ENNReal.ofReal B_sup := ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · intro hlt
    set M : ℝ := (sCarlesonSup s μ).toReal; have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
    have hsup_le : ∀ a ∈ ball (0 : ℂ) 1,
        (∫⁻ z in ball (0 : ℂ) 1,
          ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) ∂μ) ≤
          ENNReal.ofReal M := fun a ha ↦
      (le_biSup (fun b ↦ ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (((1 - ‖b‖ ^ 2) / ‖1 - star b * z‖ ^ 2) ^ s) ∂μ) ha).trans_eq
        (ENNReal.ofReal_toReal hlt.ne).symm
    have hball_le : μ (ball (0 : ℂ) 1) ≤ ENNReal.ofReal M := by
      have h0 := hsup_le 0 (mem_ball_self zero_lt_one)
      have heq : (∫⁻ z in ball (0 : ℂ) 1,
          ENNReal.ofReal (((1 - ‖(0 : ℂ)‖ ^ 2) / ‖1 - star (0 : ℂ) * z‖ ^ 2) ^ s) ∂μ) =
          μ (ball (0 : ℂ) 1) := by simp [Real.one_rpow]
      rwa [heq] at h0
    refine ⟨hball_le.trans_lt ENNReal.ofReal_lt_top,
      max (M / Real.pi ^ s) (M * (2 * Real.pi) ^ s),
      le_trans (by positivity) (le_max_left _ _), fun θ₀ ℓ hℓ ↦ ?_⟩
    by_cases hℓ_pi : Real.pi ≤ ℓ
    · refine (measure_mono (carlesonBox_subset_ball θ₀ ℓ)).trans (hball_le.trans
        (ENNReal.ofReal_le_ofReal ?_))
      have h1 : 1 ≤ (ℓ / Real.pi) ^ s := (Real.one_rpow s).symm.trans_le
        (Real.rpow_le_rpow zero_le_one ((one_le_div Real.pi_pos).mpr hℓ_pi) hs.le)
      rw [Real.div_rpow (by linarith [Real.pi_pos]) Real.pi_pos.le] at h1
      calc M ≤ M * (ℓ ^ s / Real.pi ^ s) := le_mul_of_one_le_right hM_nn h1
        _ = (M / Real.pi ^ s) * ℓ ^ s := by ring
        _ ≤ max (M / Real.pi ^ s) (M * (2 * Real.pi) ^ s) * ℓ ^ s :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hℓ.1.le s)
    · push Not at hℓ_pi; have hℓ0 : 0 < ℓ := hℓ.1
      set ra : ℝ := 1 - ℓ / (2 * Real.pi)
      have hra_pos : 1 / 2 < ra := by
        dsimp [ra]; have : ℓ / (2 * Real.pi) < 1 / 2 := by
          rw [div_lt_div_iff₀ Real.two_pi_pos zero_lt_two]; linarith
        linarith
      have hra_lt : ra < 1 := by dsimp [ra]; linarith [div_pos hℓ0 Real.two_pi_pos]
      set ζ₀ : ℂ := Complex.exp ((θ₀ : ℂ) * Complex.I); set a : ℂ := (ra : ℂ) * ζ₀
      have ha_norm : ‖a‖ = ra := by
        dsimp [a]; rw [norm_mul, Complex.norm_of_nonneg (by linarith),
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have ha_ball : a ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, ha_norm]; exact hra_lt
      let f : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s)
      have hf_meas : Measurable f := by fun_prop
      set c₀ : ℝ := (1 / (2 * Real.pi * ℓ)) ^ s
      have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
      let U : Set ℂ := {z ∈ ball (0 : ℂ) 1 | ENNReal.ofReal c₀ ≤ f z}
      have hU_meas : MeasurableSet U :=
        measurableSet_ball.inter (measurableSet_le measurable_const hf_meas)
      have hbox_sub : carlesonBox θ₀ ℓ ⊆ U := by
        rintro z ⟨hz_ball, r, hr_gt, hr_lt, ζ, ⟨θ, hθ_mem, rfl⟩, rfl⟩
        refine ⟨hz_ball, ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hs.le)⟩
        have hr_pos : 0 < r := by linarith
        have hdecomp : 1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
            ((1 - ra * r : ℝ) : ℂ) - ((ra * r : ℝ) : ℂ) *
              (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1) := by
          dsimp [a, ζ₀]
          change 1 - (starRingEnd ℂ ((ra : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I))) *
              ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
          rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
            map_mul, Complex.conj_ofReal, Complex.conj_I]
          have hexp : Complex.exp ((θ₀ : ℂ) * -Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) =
              Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc 1 - (ra : ℂ) * Complex.exp ((θ₀ : ℂ) * -Complex.I) *
                  ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
              = 1 - (ra : ℂ) * (r : ℂ) *
                  (Complex.exp ((θ₀ : ℂ) * -Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by
                  ring
            _ = ((1 - ra * r : ℝ) : ℂ) - ((ra * r : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1) := by
                  rw [hexp]; push_cast; ring
        have h1_nn : 0 ≤ 1 - ra * r := by nlinarith
        have h1_le : 1 - ra * r ≤ ℓ / Real.pi := by
          have hra_sub : 1 - ra = ℓ / (2 * Real.pi) := by dsimp [ra]; ring
          have hr_sub : 1 - r < ℓ / (2 * Real.pi) := by
            change 1 - ℓ / (2 * Real.pi) < r at hr_gt; linarith
          have hmul := mul_le_mul hra_lt.le hr_sub.le (by linarith) zero_le_one
          have htwo : ℓ / (2 * Real.pi) + ℓ / (2 * Real.pi) = ℓ / Real.pi := by
            field_simp [Real.pi_pos.ne']; ring
          nlinarith
        have hexp_le : ‖Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1‖ ≤ ℓ / 2 := by
          have h1 : ‖Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1‖ ≤ |θ - θ₀| := by
            simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ - θ₀)
          exact h1.trans (abs_le.mpr ⟨by linarith [hθ_mem.1], by linarith [hθ_mem.2]⟩)
        have hden_le : ‖1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ≤ ℓ := by
          rw [hdecomp]
          calc ‖((1 - ra * r : ℝ) : ℂ) - ((ra * r : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1)‖
              ≤ ‖((1 - ra * r : ℝ) : ℂ)‖ +
                  ‖((ra * r : ℝ) : ℂ) * (Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1)‖ :=
                norm_sub_le _ _
            _ = (1 - ra * r) + (ra * r) *
                  ‖Complex.exp (Complex.I * ((θ - θ₀ : ℝ) : ℂ)) - 1‖ := by
                rw [Complex.norm_of_nonneg h1_nn, norm_mul, Complex.norm_of_nonneg (by positivity)]
            _ ≤ ℓ / Real.pi + 1 * (ℓ / 2) := add_le_add h1_le
                (mul_le_mul (by nlinarith) hexp_le (norm_nonneg _) zero_le_one)
            _ ≤ ℓ := by
                have := div_le_div_of_nonneg_left hℓ0.le zero_lt_three Real.pi_gt_three.le
                linarith
        have hden_pos : 0 < ‖1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ :=
          norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha_ball)
            (mem_ball_zero_iff.mp hz_ball).le)
        have hnum_ge : ℓ / (2 * Real.pi) ≤ 1 - ‖a‖ ^ 2 := by
          rw [ha_norm]; have : 1 - ra = ℓ / (2 * Real.pi) := by dsimp [ra]; ring
          nlinarith
        have ha_sq_nn : 0 ≤ 1 - ‖a‖ ^ 2 :=
          (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp ha_ball)).le
        calc 1 / (2 * Real.pi * ℓ)
            = (ℓ / (2 * Real.pi)) / ℓ ^ 2 := by field_simp [hℓ0.ne', Real.pi_pos.ne']
          _ ≤ (1 - ‖a‖ ^ 2) /
                ‖1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 :=
              div_le_div₀ ha_sq_nn hnum_ge (pow_pos hden_pos 2)
                (pow_le_pow_left₀ hden_pos.le hden_le 2)
      have hmul_le : ENNReal.ofReal c₀ * μ (carlesonBox θ₀ ℓ) ≤ ENNReal.ofReal M := by
        have hU_sub : U ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ hw.1
        calc ENNReal.ofReal c₀ * μ (carlesonBox θ₀ ℓ)
            ≤ ENNReal.ofReal c₀ * μ U := mul_le_mul_right (measure_mono hbox_sub) _
          _ = ∫⁻ _ in U, ENNReal.ofReal c₀ ∂μ := (setLIntegral_const U _).symm
          _ ≤ ∫⁻ w in U, f w ∂μ := setLIntegral_mono' hU_meas (fun w hw ↦ hw.2)
          _ ≤ ∫⁻ w in ball (0 : ℂ) 1, f w ∂μ :=
              lintegral_mono' (Measure.restrict_mono hU_sub le_rfl) le_rfl
          _ ≤ ENNReal.ofReal M := hsup_le a ha_ball
      have hc₀_inv : ENNReal.ofReal c₀ * ENNReal.ofReal ((2 * Real.pi * ℓ) ^ s) = 1 := by
        rw [← ENNReal.ofReal_mul hc₀_pos.le]; dsimp [c₀]
        rw [← Real.mul_rpow (by positivity) (by positivity),
          one_div_mul_cancel (by positivity), Real.one_rpow, ENNReal.ofReal_one]
      calc μ (carlesonBox θ₀ ℓ)
          = (ENNReal.ofReal ((2 * Real.pi * ℓ) ^ s) * ENNReal.ofReal c₀) *
              μ (carlesonBox θ₀ ℓ) := by rw [mul_comm (ENNReal.ofReal _), hc₀_inv, one_mul]
        _ ≤ ENNReal.ofReal ((2 * Real.pi * ℓ) ^ s) * ENNReal.ofReal M := by
            rw [mul_assoc]; exact mul_le_mul_right hmul_le _
        _ = ENNReal.ofReal ((M * (2 * Real.pi) ^ s) * ℓ ^ s) := by
            rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow Real.two_pi_pos.le hℓ0.le]
            congr 1; ring
        _ ≤ ENNReal.ofReal (max (M / Real.pi ^ s) (M * (2 * Real.pi) ^ s) * ℓ ^ s) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private lemma priv_isCarlesonSeq_iff_isSCarlesonMeasure_one {z : ℕ → ℂ} :
    Complex.IsCarlesonSeq z ↔
      (∀ n : ℕ, z n ∈ ball (0 : ℂ) 1) ∧ IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z) := by
  constructor
  · rintro ⟨M, hM0, hzb, hts⟩
    refine ⟨hzb, (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mpr ?_⟩
    rw [sCarlesonSup_seqCarlesonMeasureSq 1 hzb]
    have hsup : (⨆ a ∈ ball (0 : ℂ) 1,
        ∑' n : ℕ, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ (1 : ℝ))) ≤
        ENNReal.ofReal M := by
      refine iSup₂_le fun a ha ↦ ?_
      simpa [Real.rpow_one, ← pseudoHyperbolicExpr_eq_norm_mobiusInvolution] using hts a ha
    exact hsup.trans_lt ENNReal.ofReal_lt_top
  · rintro ⟨hzb, hcarl⟩
    have hlt := (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mp hcarl
    rw [sCarlesonSup_seqCarlesonMeasureSq 1 hzb] at hlt
    set S := ⨆ a ∈ ball (0 : ℂ) 1,
      ∑' n : ℕ, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ (1 : ℝ))
    refine ⟨S.toReal, ENNReal.toReal_nonneg, hzb, fun w hw ↦ ?_⟩
    have hle : (∑' n : ℕ,
        ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution w (z n)‖ ^ 2) ^ (1 : ℝ))) ≤
        ENNReal.ofReal S.toReal :=
      (le_biSup (fun a ↦ ∑' n : ℕ,
        ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ (1 : ℝ))) hw).trans_eq
        (ENNReal.ofReal_toReal hlt.ne).symm
    simpa [Real.rpow_one, ← pseudoHyperbolicExpr_eq_norm_mobiusInvolution] using hle

/-- Carleson's characterization of $H^\infty(\mathbb{D})$ interpolating sequences: a sequence
`z : ℕ → ℂ` is interpolating for $H^\infty(\mathbb{D})$ if and only if it is uniformly separated in
the pseudo-hyperbolic metric. -/
theorem isInterpolatingFor_memDiskHInfty_iff_isUniformlySeparatedSeq {z : ℕ → ℂ} :
    IsInterpolatingFor {f | MemDiskHInfty f} z ↔ Complex.IsUniformlySeparatedSeq z := by
  rw [← Complex.isHInftyInterpolatingSeq_iff_isUniformlySeparatedSeq,
    isInterpolatingFor_iff, Complex.isHInftyInterpolatingSeq_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ⟨B, hB⟩ ↦ ?_, fun h ζ ⟨M, _, hM⟩ ↦ ?_⟩
  · obtain ⟨f, hf, hfeq⟩ := h w ⟨max B 0, le_max_right _ _, fun n ↦ (hB n).trans (le_max_left _ _)⟩
    exact ⟨f, Complex.isBoundedHolomorphicOn_iff.mpr (memDiskHInfty_iff_exists_bound.mp hf), hfeq⟩
  · obtain ⟨φ, hφ, hφeq⟩ := h ζ ⟨M, hM⟩
    exact ⟨φ, memDiskHInfty_iff_exists_bound.mpr (Complex.isBoundedHolomorphicOn_iff.mp hφ), hφeq⟩

/-- A sequence `z : ℕ → ℂ` is uniformly separated if and only if it is separated and the discrete
measure $\sum_n (1 - \|z_n\|^2) \delta_{z_n}$ is a $1$-Carleson measure. -/
theorem isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq {z : ℕ → ℂ} :
    Complex.IsUniformlySeparatedSeq z ↔
      IsSeparatedSeq z ∧ IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z) := by
  rw [Complex.isUniformlySeparatedSeq_iff_isWeaklySeparatedSeq_and_isCarlesonSeq,
    priv_isCarlesonSeq_iff_isSCarlesonMeasure_one]
  have hw_iff : Complex.IsWeaklySeparatedSeq z ↔ IsSeparatedSeq z := by
    simp only [Complex.isWeaklySeparatedSeq_iff, isSeparatedSeq_iff]
  rw [hw_iff]
  exact ⟨fun ⟨hs, _, hc⟩ ↦ ⟨hs, hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hs.1, hc⟩⟩

/-- A sequence `z : ℕ → ℂ` is uniformly separated if and only if it is separated and the discrete
measure $\sum_n (1 - \|z_n\|) \delta_{z_n}$ is a $1$-Carleson measure. -/
theorem isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure {z : ℕ → ℂ} :
    Complex.IsUniformlySeparatedSeq z ↔
      IsSeparatedSeq z ∧ IsSCarlesonMeasure 1 (seqCarlesonMeasureRadial 1 z) := by
  rw [isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq]
  exact and_congr_right fun hs ↦ isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial zero_le_one hs.1

/-- For $0 < s \le 1$, any separated sequence `z : ℕ → ℂ` whose associated discrete measure
$\sum_n (1 - \|z_n\|^2)^s \delta_{z_n}$ is an $s$-Carleson measure is uniformly separated. -/
theorem isUniformlySeparatedSeq_of_isSeparatedSeq_of_isSCarlesonMeasure {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) {z : ℕ → ℂ} (hsep : IsSeparatedSeq z)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    Complex.IsUniformlySeparatedSeq z := by
  rw [isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq]
  refine ⟨hsep, (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mpr ?_⟩
  have hlt := (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs0).mp hcarl
  refine lt_of_le_of_lt ?_ hlt
  rw [sCarlesonSup_seqCarlesonMeasureSq 1 hsep.1, sCarlesonSup_seqCarlesonMeasureSq s hsep.1]
  refine iSup₂_mono fun a ha ↦ _root_.tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal ?_
  set t : ℝ := 1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2
  have ht_pos : 0 < t := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
    (Complex.norm_mobiusInvolution_lt_one
      (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp (hsep.1 n)))
  have ht_le : t ≤ 1 := by dsimp [t]; nlinarith [sq_nonneg ‖Complex.mobiusInvolution a (z n)‖]
  exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le hs1
end InterpolatingSequenceBridge

/-! ### 2. Quantitative Modulus and Derivative Lower Bounds for Blaschke Products -/
section BlaschkeLowerAndDerivativeBounds
private lemma priv_multipliable_punctured_of_blaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : Complex.IsBlaschkeSeq z) (m : ι) :
    Multipliable (fun n : {n : ι // n ≠ m} ↦ TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) :=
  Complex.multipliable_pseudoHyperbolicExpr (hz.subtype {n : ι | n ≠ m}) (hz.1 m)
private lemma priv_multipliable_punctured_rev_of_blaschkeSeq {ι : Type*} {z : ι → ℂ}
    (hz : Complex.IsBlaschkeSeq z) (m : ι) :
    Multipliable (fun n : {n : ι // n ≠ m} ↦ TauCeti.pseudoHyperbolicExpr (z n.1) (z m)) :=
  (priv_multipliable_punctured_of_blaschkeSeq hz m).congr fun n ↦
    TauCeti.pseudoHyperbolicExpr_comm (z m) (z n.1)
private lemma priv_hyperbolic_deriv_le_one_sub_sq {g : ℂ → ℂ}
    (hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) * ‖deriv g w‖ ≤ 1 - ‖g w‖ ^ 2 := by
  by_cases hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  · have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg_hol hmaps hw
    have hw_pos : 0 < 1 - ‖w‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)
    have hgw_pos : 0 < 1 - ‖g w‖ ^ 2 :=
      TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hmaps hw))
    rw [div_le_div_iff₀ hgw_pos hw_pos, one_mul] at hsp; linarith
  · have hex : ∃ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ = 1 := by
      by_contra! hlt
      exact hmaps fun ζ hζ ↦ mem_ball_zero_iff.mpr (lt_of_le_of_ne (hg_le ζ hζ) (hlt ζ hζ))
    obtain ⟨ζ₀, hζ₀, hnorm₁⟩ := hex
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_hol hζ₀
      (fun u hu ↦ (hg_le u hu).trans_eq hnorm₁.symm)
    have hgw_norm : ‖g w‖ = 1 := by
      have := congrArg norm (hconst hw); simpa only [Function.const_apply, hnorm₁] using this
    have hder0 : deriv g w = 0 := by
      have hev : g =ᶠ[𝓝 w] Function.const ℂ (g ζ₀) :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hconst
      rw [hev.deriv_eq]; exact deriv_const w (g ζ₀)
    rw [hder0, norm_zero, mul_zero, hgw_norm, one_pow, sub_self]
private lemma priv_norm_sub_le_pseudoHyperbolicDist_of_norm_le_one {g : ℂ → ℂ}
    (hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1) {w a : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (ha : a ∈ ball (0 : ℂ) 1) :
    ‖g a‖ - ‖g w‖ ≤ TauCeti.pseudoHyperbolicExpr w a := by
  by_cases hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)
  · have hsp := TauCeti.pseudoHyperbolicExpr_map_le hg_hol hmaps hw ha
    have h1 := TauCeti.abs_sub_div_one_sub_mul_le_pseudoHyperbolicExpr_of_norm_lt_one
      (mem_ball_zero_iff.mp (hmaps hw)) (mem_ball_zero_iff.mp (hmaps ha))
    have hden_pos : 0 < 1 - ‖g w‖ * ‖g a‖ := by
      have := mul_lt_mul'' (mem_ball_zero_iff.mp (hmaps hw))
        (mem_ball_zero_iff.mp (hmaps ha)) (norm_nonneg _) (norm_nonneg _)
      linarith
    have hden_le : 1 - ‖g w‖ * ‖g a‖ ≤ 1 := by nlinarith [norm_nonneg (g w), norm_nonneg (g a)]
    have h2 : |‖g w‖ - ‖g a‖| ≤
        TauCeti.pseudoHyperbolicExpr (g w) (g a) * (1 - ‖g w‖ * ‖g a‖) :=
      (div_le_iff₀ hden_pos).mp h1
    have h3 : ‖g a‖ - ‖g w‖ ≤ |‖g w‖ - ‖g a‖| := by rw [abs_sub_comm]; exact le_abs_self _
    nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (g w) (g a)]
  · have hex : ∃ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ = 1 := by
      by_contra! hlt
      exact hmaps fun ζ hζ ↦ mem_ball_zero_iff.mpr (lt_of_le_of_ne (hg_le ζ hζ) (hlt ζ hζ))
    obtain ⟨ζ₀, hζ₀, hnorm₁⟩ := hex
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hg_hol hζ₀
      (fun u hu ↦ (hg_le u hu).trans_eq hnorm₁.symm)
    rw [hconst hw, hconst ha]; simp [TauCeti.pseudoHyperbolicExpr_nonneg w a]

private lemma priv_norm_deriv_normalizedBlaschkeFactor {a w : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hw : w ∈ ball (0 : ℂ) 1) :
    (1 - ‖w‖ ^ 2) * ‖deriv (Complex.normalizedBlaschkeFactor a) w‖ =
      1 - TauCeti.pseudoHyperbolicExpr w a ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show Complex.normalizedBlaschkeFactor 0 = id from
        funext Complex.normalizedBlaschkeFactor_zero,
      deriv_id, norm_one, mul_one, TauCeti.pseudoHyperbolicExpr_zero_right]
  · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have hunit : ‖starRingEnd ℂ a / (‖a‖ : ℂ)‖ = 1 := by
      rw [norm_div, norm_conj, Complex.norm_of_nonneg hapos.le, div_self hapos.ne']
    have hfun : Complex.normalizedBlaschkeFactor a =
        fun z ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * Complex.mobiusInvolution a z :=
      funext fun z ↦ by
        rw [Complex.normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0,
          Complex.mobiusInvolution_def, Complex.star_def]
    have hdiff_mob := (Complex.differentiableOn_mobiusInvolution
      (mem_ball_zero_iff.mp ha)).differentiableAt (isOpen_ball.mem_nhds hw)
    rw [hfun, deriv_const_mul _ hdiff_mob, norm_mul, hunit, one_mul,
      norm_deriv_mobiusInvolution ha hw, ← mul_div_assoc, mul_comm (1 - ‖w‖ ^ 2),
      ← one_sub_norm_mobiusInvolution_sq ha hw, TauCeti.pseudoHyperbolicExpr_comm,
      pseudoHyperbolicExpr_eq_norm_mobiusInvolution]

/-- Off-zero modulus lower bound for interpolating Blaschke products. -/
theorem exists_norm_blaschke_ge_of_pseudoHyperbolicDist_ge {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ},
      Complex.IsDiskBlaschkeProductWithZeros B z →
      (∀ m : ι, γ ≤ ∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) →
      ∀ w ∈ ball (0 : ℂ) 1, (∀ n : ι, ε ≤ TauCeti.pseudoHyperbolicExpr w (z n)) → γ₀ ≤ ‖B w‖ := by
  set δ : ℝ := min γ 1
  have hδ0 : 0 < δ := lt_min hγ zero_lt_one
  have hδ1 : δ ≤ 1 := min_le_right _ _
  refine ⟨Real.exp (-((8 + 232 * Real.log (1 / δ)) / ε)), Real.exp_pos _,
    fun {ι z B} hB hsep w hw hfar ↦ ?_⟩
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  have hsep' : ∀ k : ι,
      (Multipliable fun j : {j : ι // j ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) ∧
        δ ≤ ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k) := fun k ↦ by
    refine ⟨priv_multipliable_punctured_rev_of_blaschkeSeq hz_bl k, ?_⟩
    have heq : (∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z j.1) (z k)) =
        ∏' j : {j : ι // j ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z j.1) :=
      tprod_congr fun j ↦ TauCeti.pseudoHyperbolicExpr_comm _ _
    rw [heq]; exact (min_le_left _ _).trans (hsep k)
  have hlb := Complex.exp_le_norm_blaschkeSeqHInfty_of_sep u hδ0 hδ1 hε hz_bl.1 hsep'
    (w := ⟨w, hw⟩) fun k ↦ hfar k
  rwa [Complex.coe_blaschkeSeqHInfty_apply, ← hBeq w hw] at hlb

/-- Local linear modulus lower bound near zeros of an interpolating Blaschke product. -/
theorem exists_norm_blaschke_ge_mul_pseudoHyperbolicDist {γ : ℝ} (hγ : 0 < γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ},
      Complex.IsDiskBlaschkeProductWithZeros B z →
      (∀ m : ι, γ ≤ ∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1)) →
      ∀ (k : ι), ∀ w ∈ pseudoHyperbolicDisk (z k) (γ / 4),
        C * TauCeti.pseudoHyperbolicExpr w (z k) ≤ ‖B w‖ := by
  set C : ℝ := 3 * min γ 1 / 4
  refine ⟨C, by dsimp [C]; positivity, fun {ι z B} hB hsep k w hw ↦ ?_⟩
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  have hw_ball : w ∈ ball (0 : ℂ) 1 := hw.1
  have hfactor : ‖B w‖ = TauCeti.pseudoHyperbolicExpr w (z k) *
      ‖(Complex.blaschkeSubProd u hz_bl ({k}ᶜ : Set ι)).1 ⟨w, hw_ball⟩‖ := by
    have hsplit := Complex.blaschkeSubProd_singleton_mul_sdiff u hz_bl
      (S := Set.univ) (Set.mem_univ k) ⟨w, hw_ball⟩
    rw [Complex.blaschkeSubProd_univ, show (Set.univ \ {k} : Set ι) = {k}ᶜ by ext; simp] at hsplit
    rw [hBeq w hw_ball, ← Complex.coe_blaschkeSeqHInfty_apply u hz_bl ⟨w, hw_ball⟩, hsplit,
      norm_mul, Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
  rw [hfactor, mul_comm C]
  refine mul_le_mul_of_nonneg_left ?_ (TauCeti.pseudoHyperbolicExpr_nonneg w (z k))
  let bk := Complex.blaschkeSubProd u hz_bl ({k}ᶜ : Set ι)
  by_cases hne : Nonempty {n : ι // n ≠ k}
  · obtain ⟨⟨j, hjk⟩⟩ := hne
    have hγ_lt : γ < 1 := by
      have hm := priv_multipliable_punctured_of_blaschkeSeq hz_bl k
      have hle_j : (∏' n : {n : ι // n ≠ k}, TauCeti.pseudoHyperbolicExpr (z k) (z n.1)) ≤
          TauCeti.pseudoHyperbolicExpr (z k) (z j) := by
        refine (le_of_tendsto hm.hasProd ?_).trans_eq (Finset.prod_singleton
          (fun n : {n : ι // n ≠ k} ↦ TauCeti.pseudoHyperbolicExpr (z k) (z n.1)) ⟨j, hjk⟩)
        filter_upwards [Filter.eventually_ge_atTop ({⟨j, hjk⟩} : Finset {n : ι // n ≠ k})]
          with s hs
        exact Finset.prod_le_prod_of_subset_of_le_one₀ hs
          (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
          (fun n _ _ ↦
            (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz_bl.1 k) (hz_bl.1 n.1)).le)
      exact ((hsep k).trans hle_j).trans_lt
        (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hz_bl.1 k) (hz_bl.1 j))
    have hmin_eq : min γ 1 = γ := min_eq_left hγ_lt.le
    let g : ℂ → ℂ := Complex.bcfZeroExtend bk.1
    have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
      (Complex.isBoundedHolomorphicOn_bcfZeroExtend bk).1
    have hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
      dsimp [g]; rw [Complex.bcfZeroExtend_of_mem bk.1 hζ]
      exact (BoundedContinuousFunction.norm_coe_le_norm bk.1 ⟨ζ, hζ⟩).trans
        (Complex.norm_blaschkeSeqHInfty_le_one u (hz_bl.subtype _))
    have hgzk_ge : γ ≤ ‖g (z k)‖ := by
      dsimp [g, bk]
      rw [Complex.bcfZeroExtend_of_mem _ (hz_bl.1 k), Complex.norm_blaschkeSubProd_apply]
      exact hsep k
    have hdiff := priv_norm_sub_le_pseudoHyperbolicDist_of_norm_le_one hg_hol hg_le
      hw_ball (hz_bl.1 k)
    have hr_lt : TauCeti.pseudoHyperbolicExpr w (z k) < γ / 4 := by
      rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hw.2
    have hgw : g w = bk.1 ⟨w, hw_ball⟩ := Complex.bcfZeroExtend_of_mem bk.1 hw_ball
    rw [← hgw]; dsimp [C]; rw [hmin_eq]; linarith
  · have : IsEmpty ({k}ᶜ : Set ι) := ⟨fun x ↦ hne ⟨⟨x.1, x.2⟩⟩⟩
    have h1 : ‖bk.1 ⟨w, hw_ball⟩‖ = 1 := by
      dsimp [bk]; rw [Complex.norm_blaschkeSubProd_apply]; simp
    rw [h1]; dsimp [C]; linarith [min_le_right γ 1]

/-- Hyperbolic derivative lower bound on $\Delta(z_k, \gamma / 4)$ for an interpolating Blaschke
product. -/
theorem norm_deriv_blaschke_ge_on_pseudoHyperbolicDisk {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hsep : ∀ m : ι, γ ≤ ∏' n : {n : ι // n ≠ m}, TauCeti.pseudoHyperbolicExpr (z m) (z n.1))
    (k : ι) {w : ℂ} (hw : w ∈ pseudoHyperbolicDisk (z k) (γ / 4)) :
    γ * (1 - γ) / 8 ≤ (1 - ‖w‖) * ‖deriv B w‖ := by
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  have hw_ball : w ∈ ball (0 : ℂ) 1 := hw.1
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw_ball
  let bk := Complex.blaschkeSubProd u hz_bl ({k}ᶜ : Set ι)
  let α : ℂ → ℂ := Complex.normalizedBlaschkeFactor (z k)
  let g : ℂ → ℂ := Complex.bcfZeroExtend bk.1
  have hev : B =ᶠ[𝓝 w] fun ζ ↦ α ζ * g ζ := by
    filter_upwards [isOpen_ball.mem_nhds hw_ball] with ζ hζ
    dsimp [g]; rw [hBeq ζ hζ, ← Complex.coe_blaschkeSeqHInfty_apply u hz_bl ⟨ζ, hζ⟩,
      Complex.bcfZeroExtend_of_mem bk.1 hζ]
    have hsplit := Complex.blaschkeSubProd_singleton_mul_sdiff u hz_bl
      (S := Set.univ) (Set.mem_univ k) ⟨ζ, hζ⟩
    rw [Complex.blaschkeSubProd_univ, show (Set.univ \ {k} : Set ι) = {k}ᶜ by ext; simp] at hsplit
    exact hsplit
  have hα_d : DifferentiableAt ℂ α w := by
    by_cases hk0 : z k = 0
    · rw [show α = id from funext fun ζ ↦ by simp [α, hk0]]; exact differentiableAt_id
    · have hfun : α = fun ζ ↦ (starRingEnd ℂ (z k) / (‖z k‖ : ℂ)) *
          Complex.mobiusInvolution (z k) ζ :=
        funext fun ζ ↦ by
          rw [show α ζ = Complex.normalizedBlaschkeFactor (z k) ζ from rfl,
            Complex.normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
            Complex.mobiusInvolution_def, Complex.star_def]
      rw [hfun]; exact ((Complex.differentiableOn_mobiusInvolution
        (mem_ball_zero_iff.mp (hz_bl.1 k))).differentiableAt
        (isOpen_ball.mem_nhds hw_ball)).const_mul _
  have hg_hol : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend bk).1
  have hg_d : DifferentiableAt ℂ g w := hg_hol.differentiableAt (isOpen_ball.mem_nhds hw_ball)
  have hg_le : ∀ ζ ∈ ball (0 : ℂ) 1, ‖g ζ‖ ≤ 1 := fun ζ hζ ↦ by
    dsimp [g]; rw [Complex.bcfZeroExtend_of_mem bk.1 hζ]
    exact (BoundedContinuousFunction.norm_coe_le_norm bk.1 ⟨ζ, hζ⟩).trans
      (Complex.norm_blaschkeSeqHInfty_le_one u (hz_bl.subtype _))
  have hgzk_ge : γ ≤ ‖g (z k)‖ := by
    dsimp [g, bk]
    rw [Complex.bcfZeroExtend_of_mem _ (hz_bl.1 k), Complex.norm_blaschkeSubProd_apply]
    exact hsep k
  set r : ℝ := TauCeti.pseudoHyperbolicExpr w (z k)
  have hr_nn : 0 ≤ r := TauCeti.pseudoHyperbolicExpr_nonneg w (z k)
  have hr_lt : r < γ / 4 := by dsimp [r]; rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hw.2
  set x : ℝ := ‖g w‖
  have hx_ge : γ - r ≤ x := by
    have hdiff := priv_norm_sub_le_pseudoHyperbolicDist_of_norm_le_one hg_hol hg_le
      hw_ball (hz_bl.1 k)
    dsimp [x, r] at *; linarith
  have hd_eq : deriv B w = deriv α w * g w + α w * deriv g w := by
    rw [hev.deriv_eq]; exact (hα_d.hasDerivAt.mul hg_d.hasDerivAt).deriv
  have hdα_eq : (1 - ‖w‖ ^ 2) * ‖deriv α w‖ = 1 - r ^ 2 :=
    priv_norm_deriv_normalizedBlaschkeFactor (hz_bl.1 k) hw_ball
  have hdg_le : (1 - ‖w‖ ^ 2) * ‖deriv g w‖ ≤ 1 - x ^ 2 :=
    priv_hyperbolic_deriv_le_one_sub_sq hg_hol hg_le hw_ball
  have hα_eq : ‖α w‖ = r := by
    dsimp [α, r]; rw [Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr]
  have htri := norm_sub_norm_le (deriv α w * g w) (-(α w * deriv g w))
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_mul] at htri
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw1
  have hsq_bound : γ / 2 ≤ (1 - ‖w‖ ^ 2) * ‖deriv B w‖ := by
    have hmul_tri := mul_le_mul_of_nonneg_left htri h1w_pos.le
    rw [← hd_eq] at hmul_tri
    have hterm1 : (1 - ‖w‖ ^ 2) * (‖deriv α w‖ * ‖g w‖) = (1 - r ^ 2) * x := by
      calc (1 - ‖w‖ ^ 2) * (‖deriv α w‖ * ‖g w‖) = ((1 - ‖w‖ ^ 2) * ‖deriv α w‖) * x := by
            dsimp [x]; ring
        _ = (1 - r ^ 2) * x := by rw [hdα_eq]
    have hterm2 : (1 - ‖w‖ ^ 2) * (‖α w‖ * ‖deriv g w‖) ≤ r * (1 - x ^ 2) := by
      calc (1 - ‖w‖ ^ 2) * (‖α w‖ * ‖deriv g w‖) = r * ((1 - ‖w‖ ^ 2) * ‖deriv g w‖) := by
            rw [hα_eq]; ring
        _ ≤ r * (1 - x ^ 2) := mul_le_mul_of_nonneg_left hdg_le hr_nn
    have halg : (1 - r ^ 2) * x - r * (1 - x ^ 2) = (x - r) * (1 + r * x) := by ring
    have hxr_ge : γ / 2 ≤ x - r := by linarith
    have h1rx : 1 ≤ 1 + r * x := by nlinarith [norm_nonneg (g w)]
    have hprod_ge : γ / 2 ≤ (x - r) * (1 + r * x) := by nlinarith
    linarith
  have h1w_le : 1 - ‖w‖ ^ 2 ≤ 2 * (1 - ‖w‖) := by nlinarith [norm_nonneg w]
  have hlin_ge : γ / 4 ≤ (1 - ‖w‖) * ‖deriv B w‖ := by
    have : (1 - ‖w‖ ^ 2) * ‖deriv B w‖ ≤ 2 * ((1 - ‖w‖) * ‖deriv B w‖) := by
      calc (1 - ‖w‖ ^ 2) * ‖deriv B w‖
          ≤ (2 * (1 - ‖w‖)) * ‖deriv B w‖ := mul_le_mul_of_nonneg_right h1w_le (norm_nonneg _)
        _ = 2 * ((1 - ‖w‖) * ‖deriv B w‖) := by ring
    linarith
  exact (show γ * (1 - γ) / 8 ≤ γ / 4 by nlinarith).trans hlin_ge

/-- Exact hyperbolic derivative modulus at a zero of a Blaschke product:
$(1 - \|z_n\|^2) \|B'(z_n)\| = \prod_{m \ne n} \rho(z_m, z_n)$. -/
theorem norm_deriv_blaschke_at_zero_eq {ι : Type*} {z : ι → ℂ} {B : ℂ → ℂ}
    (hB : Complex.IsDiskBlaschkeProductWithZeros B z) (n : ι) :
    (1 - ‖z n‖ ^ 2) * ‖deriv B (z n)‖ =
      ∏' m : {m : ι // m ≠ n}, TauCeti.pseudoHyperbolicExpr (z m.1) (z n) := by
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  let bk := Complex.blaschkeSubProd u hz_bl ({n}ᶜ : Set ι)
  let α : ℂ → ℂ := Complex.normalizedBlaschkeFactor (z n)
  let g : ℂ → ℂ := Complex.bcfZeroExtend bk.1
  have hzn : z n ∈ ball (0 : ℂ) 1 := hz_bl.1 n
  have hev : B =ᶠ[𝓝 (z n)] fun ζ ↦ α ζ * g ζ := by
    filter_upwards [isOpen_ball.mem_nhds hzn] with ζ hζ
    dsimp [g]; rw [hBeq ζ hζ, ← Complex.coe_blaschkeSeqHInfty_apply u hz_bl ⟨ζ, hζ⟩,
      Complex.bcfZeroExtend_of_mem bk.1 hζ]
    have hsplit := Complex.blaschkeSubProd_singleton_mul_sdiff u hz_bl
      (S := Set.univ) (Set.mem_univ n) ⟨ζ, hζ⟩
    rw [Complex.blaschkeSubProd_univ, show (Set.univ \ {n} : Set ι) = {n}ᶜ by ext; simp] at hsplit
    exact hsplit
  have hα_d : DifferentiableAt ℂ α (z n) := by
    by_cases hn0 : z n = 0
    · rw [show α = id from funext fun ζ ↦ by simp [α, hn0]]; exact differentiableAt_id
    · have hfun : α = fun ζ ↦ (starRingEnd ℂ (z n) / (‖z n‖ : ℂ)) *
          Complex.mobiusInvolution (z n) ζ :=
        funext fun ζ ↦ by
          rw [show α ζ = Complex.normalizedBlaschkeFactor (z n) ζ from rfl,
            Complex.normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn0,
            Complex.mobiusInvolution_def, Complex.star_def]
      rw [hfun]; exact ((Complex.differentiableOn_mobiusInvolution
        (mem_ball_zero_iff.mp hzn)).differentiableAt (isOpen_ball.mem_nhds hzn)).const_mul _
  have hg_d : DifferentiableAt ℂ g (z n) :=
    (Complex.isBoundedHolomorphicOn_bcfZeroExtend bk).1.differentiableAt (isOpen_ball.mem_nhds hzn)
  have hα0 : α (z n) = 0 := by
    rw [← norm_eq_zero]; dsimp [α]
    rw [Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
      TauCeti.pseudoHyperbolicExpr_self]
  have hd_eq : deriv B (z n) = deriv α (z n) * g (z n) := by
    rw [hev.deriv_eq]; have hmul := (hα_d.hasDerivAt.mul hg_d.hasDerivAt).deriv
    rw [hα0, zero_mul, add_zero] at hmul; exact hmul
  have hdα : (1 - ‖z n‖ ^ 2) * ‖deriv α (z n)‖ = 1 := by
    simpa [TauCeti.pseudoHyperbolicExpr_self] using priv_norm_deriv_normalizedBlaschkeFactor hzn hzn
  rw [hd_eq, norm_mul, ← mul_assoc, hdα, one_mul]; dsimp [g, bk]
  rw [Complex.bcfZeroExtend_of_mem _ hzn, Complex.norm_blaschkeSubProd_apply]
  exact tprod_congr fun m ↦ TauCeti.pseudoHyperbolicExpr_comm _ _

end BlaschkeLowerAndDerivativeBounds

/-! ### 3. Local Vanishing Estimate on Growth Spaces $H^\infty_\alpha$ -/

section GrowthSpaceZeroEstimate

/-- Local vanishing estimate for growth spaces $H^\infty_\alpha$: for every $\alpha \ge 0$ and
$0 < \gamma < 1$, there exists $C > 0$ depending only on $\alpha$ and $\gamma$ such that if
$g \in H^\infty_\alpha$ vanishes at $z_0 \in \mathbb{D}$, then
$\|g(z)\| \le \frac{C \|g\|_{H^\infty_\alpha} \rho(z, z_0)}{(1 - \|z_0\|^2)^\alpha}$ for all
$z \in \Delta(z_0, \gamma)$. -/
theorem norm_le_mul_pseudoHyperbolicDist_of_memDiskGrowthSpace {α γ : ℝ} (hα : 0 ≤ α)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {g : ℂ → ℂ}, MemDiskGrowthSpace α g →
      ∀ {z₀ : ℂ}, z₀ ∈ ball (0 : ℂ) 1 → g z₀ = 0 →
      ∀ z ∈ pseudoHyperbolicDisk z₀ γ,
        ‖g z‖ ≤ C * diskGrowthNorm α g *
          TauCeti.pseudoHyperbolicExpr z z₀ / (1 - ‖z₀‖ ^ 2) ^ α := by
  set r₁ : ℝ := (1 + γ) / 2
  have hr₁_gt : γ < r₁ := by dsimp [r₁]; linarith
  have hr₁_pos : 0 < r₁ := hγ0.trans hr₁_gt
  have hr₁_lt : r₁ < 1 := by dsimp [r₁]; linarith
  set C : ℝ := ((1 + r₁) / (1 - r₁)) ^ α / r₁
  have hC_pos : 0 < C := by
    dsimp [C]; exact div_pos (Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) α) hr₁_pos
  refine ⟨C, hC_pos, fun {g} hg {z₀} hz₀ hgz₀ z hz ↦ ?_⟩
  let G : ℂ → ℂ := g ∘ Complex.mobiusInvolution z₀
  have hmob_aut : IsDiskAutomorphism (Complex.mobiusInvolution z₀) :=
    isDiskAutomorphism_mobiusInvolution hz₀
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) r₁) :=
    (hg.1.comp hmob_aut.1 hmob_aut.mapsTo).mono (ball_subset_ball hr₁_lt.le)
  have hG0 : G 0 = 0 := by dsimp [G]; rw [Complex.mobiusInvolution_zero_right, hgz₀]
  have hz₀_pos : 0 < (1 - ‖z₀‖ ^ 2) ^ α :=
    Real.rpow_pos_of_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀)) α
  set R₂ : ℝ := ((1 + r₁) / (1 - r₁)) ^ α * diskGrowthNorm α g / (1 - ‖z₀‖ ^ 2) ^ α
  have hG_maps : MapsTo G (ball (0 : ℂ) r₁) (closedBall (G 0) R₂) := fun w hw ↦ by
    rw [hG0, mem_closedBall_zero_iff]
    have hw_img : Complex.mobiusInvolution z₀ w ∈ pseudoHyperbolicDisk z₀ r₁ := by
      rw [← image_mobiusInvolution_ball_eq_pseudoHyperbolicDisk hz₀ hr₁_lt.le]; exact ⟨w, hw, rfl⟩
    obtain ⟨hrad_lo, _, _, _⟩ := pseudoHyperbolicDisk_radial_bounds hz₀ hr₁_lt hw_img
    have hpow_lo : (((1 - r₁) / (1 + r₁)) * (1 - ‖z₀‖ ^ 2)) ^ α ≤
        (1 - ‖Complex.mobiusInvolution z₀ w‖ ^ 2) ^ α :=
      Real.rpow_le_rpow (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀)).le) hrad_lo hα
    rw [Real.mul_rpow (div_nonneg (by linarith) (by linarith))
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz₀)).le] at hpow_lo
    have hprod_le : ((1 - r₁) / (1 + r₁)) ^ α * (1 - ‖z₀‖ ^ 2) ^ α * ‖G w‖ ≤
        diskGrowthNorm α g :=
      (mul_le_mul_of_nonneg_right hpow_lo (norm_nonneg _)).trans (hg.weighted_norm_le hw_img.1)
    have hratio_pos : 0 < ((1 - r₁) / (1 + r₁)) ^ α :=
      Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) α
    have hinv_eq : (((1 - r₁) / (1 + r₁)) ^ α)⁻¹ = ((1 + r₁) / (1 - r₁)) ^ α := by
      rw [← Real.inv_rpow (div_nonneg (by linarith) (by linarith)), inv_div]
    dsimp [R₂]; rw [le_div_iff₀ hz₀_pos, ← hinv_eq, inv_mul_eq_div, le_div_iff₀ hratio_pos]
    linarith
  set w : ℂ := Complex.mobiusInvolution z₀ z
  have hw_mem : w ∈ ball (0 : ℂ) r₁ :=
    mem_ball_zero_iff.mpr ((pseudoHyperbolicExpr_eq_norm_mobiusInvolution z₀ z ▸ hz.2).trans hr₁_gt)
  have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hG_diff hG_maps hw_mem
  have hGw : G w = g z := by
    dsimp [G, w]; rw [Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp hz₀)
      (mem_ball_zero_iff.mp hz.1).le]
  have hnorm_w : ‖w‖ = TauCeti.pseudoHyperbolicExpr z z₀ := by
    rw [TauCeti.pseudoHyperbolicExpr_comm, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
  rw [hGw, hG0, dist_zero_right, dist_zero_right, hnorm_w] at hschwarz
  refine hschwarz.trans_eq ?_; dsimp [R₂, C]; field_simp [hr₁_pos.ne', hz₀_pos.ne']

end GrowthSpaceZeroEstimate

/-! ### 4. Finite-Union Partition of $s$-Carleson Sequences, Carleson–Newman Products, and
Perturbation Stability -/

section PartitionAndPerturbation

private lemma priv_one_sub_sq_bounds_of_pseudoHyperbolicDist_le {z w : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) {γ : ℝ}
    (hγ : TauCeti.pseudoHyperbolicExpr z w ≤ γ) (hγ1 : γ < 1) :
    (1 - γ) / (1 + γ) * (1 - ‖z‖ ^ 2) ≤ 1 - ‖w‖ ^ 2 ∧
      (1 - γ) / (1 + γ) * (1 - ‖w‖ ^ 2) ≤ 1 - ‖z‖ ^ 2 := by
  set r : ℝ := (γ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hγr : γ < r := by dsimp [r]; linarith
  have hγ_nn : 0 ≤ γ := (TauCeti.pseudoHyperbolicExpr_nonneg z w).trans hγ
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hw_pos : 0 < 1 - ‖w‖ ^ 2 :=
    TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)
  set p : ℝ := TauCeti.pseudoHyperbolicExpr z w
  have hp_lt : p < 1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball hz hw
  have hp_nn : 0 ≤ p := TauCeti.pseudoHyperbolicExpr_nonneg z w
  have hbound : ∀ {a b : ℂ}, a ∈ ball (0 : ℂ) 1 → b ∈ ball (0 : ℂ) 1 →
      TauCeti.pseudoHyperbolicExpr a b ≤ γ →
        (1 - γ) / (1 + γ) * (1 - ‖a‖ ^ 2) ≤ 1 - ‖b‖ ^ 2 := by
    intro a b ha hb hab
    let φ : ℝ → ℝ := fun ε ↦ (1 - (γ + ε)) / (1 + (γ + ε)) * (1 - ‖a‖ ^ 2)
    have hle_eps : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 - γ), φ ε ≤ 1 - ‖b‖ ^ 2 := fun ε ⟨hε0, hε1⟩ ↦ by
      have hbd : b ∈ pseudoHyperbolicDisk a (γ + ε) := ⟨hb, hab.trans_lt (by linarith)⟩
      exact (pseudoHyperbolicDisk_radial_bounds ha (by linarith) hbd).1
    have hcont : ContinuousAt φ 0 := by
      have hne : 1 + (γ + (0 : ℝ)) ≠ 0 := by linarith
      dsimp [φ]; fun_prop (disch := assumption)
    have hlim : Filter.Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 (φ 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hmem : Set.Ioo (0 : ℝ) (1 - γ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hγ1)
    simpa [φ] using le_of_tendsto hlim (Filter.eventually_of_mem hmem hle_eps)
  refine ⟨hbound hz hw hγ, hbound hw hz ?_⟩
  rwa [TauCeti.pseudoHyperbolicExpr_comm]

private lemma priv_one_sub_star_mul_bounds_of_pseudoHyperbolicDist_le {a z w : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    {γ : ℝ} (hγ : TauCeti.pseudoHyperbolicExpr z w ≤ γ) (hγ1 : γ < 1) :
    (1 - γ) / (1 + γ) * ‖1 - star a * z‖ ≤ ‖1 - star a * w‖ ∧
      ‖1 - star a * w‖ ≤ (1 + γ) / (1 - γ) * ‖1 - star a * z‖ := by
  have hγ_nn : 0 ≤ γ := (TauCeti.pseudoHyperbolicExpr_nonneg z w).trans hγ
  let φ₁ : ℝ → ℝ := fun ε ↦ (1 - (γ + ε)) / (1 + (γ + ε)) * ‖1 - star a * z‖
  let φ₂ : ℝ → ℝ := fun ε ↦ (1 + (γ + ε)) / (1 - (γ + ε)) * ‖1 - star a * z‖
  have hmem : Set.Ioo (0 : ℝ) (1 - γ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hγ1)
  have hc1 : ContinuousAt φ₁ 0 := by
    have hne : 1 + (γ + (0 : ℝ)) ≠ 0 := by linarith
    dsimp [φ₁]; fun_prop (disch := assumption)
  have hc2 : ContinuousAt φ₂ 0 := by
    have hne : 1 - (γ + (0 : ℝ)) ≠ 0 := by linarith
    dsimp [φ₂]; fun_prop (disch := assumption)
  have h1 : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 - γ), φ₁ ε ≤ ‖1 - star a * w‖ := fun ε ⟨hε0, hε1⟩ ↦
    (pseudoHyperbolicDisk_kernel_bounds ha hz (by linarith)
      ⟨hw, hγ.trans_lt (by linarith)⟩).1
  have h2 : ∀ ε ∈ Set.Ioo (0 : ℝ) (1 - γ), ‖1 - star a * w‖ ≤ φ₂ ε := fun ε ⟨hε0, hε1⟩ ↦
    (pseudoHyperbolicDisk_kernel_bounds ha hz (by linarith)
      ⟨hw, hγ.trans_lt (by linarith)⟩).2.1
  refine ⟨?_, ?_⟩
  · simpa [φ₁] using le_of_tendsto (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hmem h1)
  · simpa [φ₂] using ge_of_tendsto (hc2.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem hmem h2)

/-- Perturbation stability for $s$-Carleson bounds: if $(z_n)$ and $(\eta_n)$ satisfy
$\rho(z_n, \eta_n) \le \gamma < 1$ for all $n$, then `seqCarlesonMeasureSq s η` is an
$s$-Carleson measure whenever `seqCarlesonMeasureSq s z` is. -/
theorem sCarleson_of_pseudoHyperbolicDist_le {s γ : ℝ} (hs : 0 ≤ s) (hγ1 : γ < 1)
    {ι : Type*} {z η : ι → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hη : ∀ n, η n ∈ ball (0 : ℂ) 1)
    (hdist : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ)
    (hcarl : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s η) := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [isSCarlesonMeasure_iff] at hcarl ⊢
    obtain ⟨hfin, _, _, _⟩ := hcarl
    rw [seqCarlesonMeasureSq_def, Measure.sum_apply _ measurableSet_ball] at hfin
    have hsum_z : (∑' _ : ι, (1 : ℝ≥0∞)) < ⊤ :=
      hfin.trans_eq' (tsum_congr fun n ↦ by simp [hz n])
    set S_tot : ℝ := (∑' _ : ι, (1 : ℝ≥0∞)).toReal
    refine ⟨?_, S_tot, ENNReal.toReal_nonneg, fun θ₀ ℓ hℓ ↦ ?_⟩
    · rw [seqCarlesonMeasureSq_def, Measure.sum_apply _ measurableSet_ball]
      exact hsum_z.trans_eq' (tsum_congr fun n ↦ by simp [hη n])
    · have hle : seqCarlesonMeasureSq 0 η (carlesonBox θ₀ ℓ) ≤
          seqCarlesonMeasureSq 0 η (ball (0 : ℂ) 1) :=
        measure_mono (carlesonBox_subset_ball θ₀ ℓ)
      have hball_eq : seqCarlesonMeasureSq 0 η (ball (0 : ℂ) 1) = ∑' _ : ι, (1 : ℝ≥0∞) := by
        rw [seqCarlesonMeasureSq_def, Measure.sum_apply _ measurableSet_ball]
        exact tsum_congr fun n ↦ by simp [hη n]
      have hrhs : ENNReal.ofReal (S_tot * ℓ ^ (0 : ℝ)) = ∑' _ : ι, (1 : ℝ≥0∞) := by
        rw [Real.rpow_zero, mul_one, ENNReal.ofReal_toReal hsum_z.ne]
      rw [hrhs, ← hball_eq]; exact hle
  · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
    have hlt := (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top hspos).mp hcarl
    refine (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top hspos).mpr ?_
    rw [sCarlesonSup_seqCarlesonMeasureSq s hη]
    rw [sCarlesonSup_seqCarlesonMeasureSq s hz] at hlt
    rcases isEmpty_or_nonempty ι with he | ⟨⟨n₀⟩⟩
    · simp
    · have hγ_nn : 0 ≤ γ := (TauCeti.pseudoHyperbolicExpr_nonneg _ _).trans (hdist n₀)
      set K : ℝ := ((1 + γ) / (1 - γ)) ^ (3 * s)
      have hK_nn : 0 ≤ K := by dsimp [K]; positivity
      have hsup_le : (⨆ a ∈ ball (0 : ℂ) 1, ∑' n : ι,
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (η n)‖ ^ 2) ^ s)) ≤
          ENNReal.ofReal K * (⨆ a ∈ ball (0 : ℂ) 1, ∑' n : ι,
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s)) := by
        refine iSup₂_le fun a ha ↦ ?_
        have hle_a : (∑' n : ι,
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (η n)‖ ^ 2) ^ s)) ≤
            ENNReal.ofReal K * (∑' n : ι,
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s)) := by
          rw [← ENNReal.tsum_mul_left]
          refine _root_.tsum_le_tsum fun n ↦ ?_
          have h1 := priv_one_sub_sq_bounds_of_pseudoHyperbolicDist_le (hz n) (hη n) (hdist n) hγ1
          have h2 := priv_one_sub_star_mul_bounds_of_pseudoHyperbolicDist_le ha (hz n) (hη n)
            (hdist n) hγ1
          have hden_z : 0 < ‖1 - star a * z n‖ := norm_pos_iff.mpr
            (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha)
              (mem_ball_zero_iff.mp (hz n)).le)
          have hr : 1 - ‖Complex.mobiusInvolution a (η n)‖ ^ 2 ≤
              ((1 + γ) / (1 - γ)) ^ 3 * (1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) := by
            rw [one_sub_norm_mobiusInvolution_sq ha (hη n),
              one_sub_norm_mobiusInvolution_sq ha (hz n)]
            have h1m : 1 - ‖η n‖ ^ 2 ≤ ((1 + γ) / (1 - γ)) * (1 - ‖z n‖ ^ 2) := by
              have hdiv_pos : 0 < (1 + γ) / (1 - γ) := div_pos (by linarith) (by linarith)
              calc 1 - ‖η n‖ ^ 2
                  = ((1 + γ) / (1 - γ)) * (((1 - γ) / (1 + γ)) * (1 - ‖η n‖ ^ 2)) := by
                      field_simp [show 1 - γ ≠ 0 by linarith, show 1 + γ ≠ 0 by linarith]
                _ ≤ ((1 + γ) / (1 - γ)) * (1 - ‖z n‖ ^ 2) :=
                      mul_le_mul_of_nonneg_left h1.2 hdiv_pos.le
            have hden_sq : ((1 - γ) / (1 + γ)) ^ 2 * ‖1 - star a * z n‖ ^ 2 ≤
                ‖1 - star a * η n‖ ^ 2 := by
              have := pow_le_pow_left₀ (mul_nonneg (div_nonneg (by linarith) (by linarith))
                hden_z.le) h2.1 2
              rwa [mul_pow] at this
            have hprod_pos : 0 < ((1 - γ) / (1 + γ)) ^ 2 * ‖1 - star a * z n‖ ^ 2 :=
              mul_pos (pow_pos (div_pos (by linarith) (by linarith)) 2) (pow_pos hden_z 2)
            have hnum_nn : 0 ≤ (1 - ‖a‖ ^ 2) * (((1 + γ) / (1 - γ)) * (1 - ‖z n‖ ^ 2)) :=
              mul_nonneg (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp ha)).le
                (mul_nonneg (div_nonneg (by linarith) (by linarith))
                  (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (hz n))).le)
            calc (1 - ‖a‖ ^ 2) * (1 - ‖η n‖ ^ 2) / ‖1 - star a * η n‖ ^ 2
                ≤ (1 - ‖a‖ ^ 2) * (((1 + γ) / (1 - γ)) * (1 - ‖z n‖ ^ 2)) /
                    (((1 - γ) / (1 + γ)) ^ 2 * ‖1 - star a * z n‖ ^ 2) :=
                  div_le_div₀ hnum_nn
                    (mul_le_mul_of_nonneg_left h1m (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
                      (mem_ball_zero_iff.mp ha)).le) hprod_pos hden_sq
              _ = ((1 + γ) / (1 - γ)) ^ 3 *
                    ((1 - ‖a‖ ^ 2) * (1 - ‖z n‖ ^ 2) / ‖1 - star a * z n‖ ^ 2) := by
                  field_simp [show 1 - γ ≠ 0 by linarith, show 1 + γ ≠ 0 by linarith,
                    hden_z.ne']
          have hpow : (1 - ‖Complex.mobiusInvolution a (η n)‖ ^ 2) ^ s ≤
              K * (1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ s := by
            have h1_nn : 0 ≤ 1 - ‖Complex.mobiusInvolution a (η n)‖ ^ 2 :=
              (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
                (Complex.norm_mobiusInvolution_lt_one
                  (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp (hη n)))).le
            have hbase_le : (1 - ‖Complex.mobiusInvolution a (η n)‖ ^ 2) ^ s ≤
                (((1 + γ) / (1 - γ)) ^ 3 * (1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2)) ^ s :=
              Real.rpow_le_rpow h1_nn hr hspos.le
            rw [Real.mul_rpow (pow_nonneg (div_nonneg (by linarith) (by linarith)) 3)
              (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
                (Complex.norm_mobiusInvolution_lt_one
                  (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp (hz n)))).le] at hbase_le
            refine hbase_le.trans_eq ?_; dsimp [K]
            rw [← Real.rpow_natCast ((1 + γ) / (1 - γ)) 3,
              ← Real.rpow_mul (div_nonneg (by linarith) (by linarith))]
            simp
          rw [← ENNReal.ofReal_mul hK_nn]; exact ENNReal.ofReal_le_ofReal hpow
        exact hle_a.trans (mul_le_mul_right (le_biSup (fun b ↦ ∑' n : ι,
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b (z n)‖ ^ 2) ^ s)) ha) _)
      exact hsup_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hlt)

/-- Symmetric perturbation stability for $s$-Carleson measures of sequences. -/
theorem sCarleson_iff_of_pseudoHyperbolicDist_le {s γ : ℝ} (hs : 0 ≤ s) (hγ1 : γ < 1)
    {ι : Type*} {z η : ι → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hη : ∀ n, η n ∈ ball (0 : ℂ) 1)
    (hdist : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
      IsSCarlesonMeasure s (seqCarlesonMeasureSq s η) :=
  ⟨sCarleson_of_pseudoHyperbolicDist_le hs hγ1 hz hη hdist,
    sCarleson_of_pseudoHyperbolicDist_le hs hγ1 hη hz
      (fun n ↦ by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hdist n)⟩

/-- Perturbation stability for separated sequences when $2\gamma < \delta$. -/
theorem isSeparatedSeq_of_pseudoHyperbolicDist_le {δ γ : ℝ} (_hδ : 0 < δ) (h2γ : 2 * γ < δ)
    {ι : Type*} {z η : ι → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hη : ∀ n, η n ∈ ball (0 : ℂ) 1)
    (hsep : ∀ m n, m ≠ n → δ ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n))
    (hdist : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ) :
    IsSeparatedSeq η := by
  refine ⟨hη, δ - 2 * γ, sub_pos.mpr h2γ, fun m n hmn ↦ ?_⟩
  have htri1 := TauCeti.pseudoHyperbolicExpr_triangle
    (mem_ball_zero_iff.mp (hz m)) (mem_ball_zero_iff.mp (hz n)) (mem_ball_zero_iff.mp (hη m))
  have htri2 := TauCeti.pseudoHyperbolicExpr_triangle
    (mem_ball_zero_iff.mp (hη m)) (mem_ball_zero_iff.mp (hz n)) (mem_ball_zero_iff.mp (hη n))
  have hm := hsep m n hmn; have hdm := hdist m; have hdn := hdist n
  rw [TauCeti.pseudoHyperbolicExpr_comm (η n) (z n)] at htri2; linarith

/-- Perturbation stability for uniformly separated sequences. -/
theorem isUniformlySeparatedSeq_of_pseudoHyperbolicDist_le {γ : ℝ} (hγ1 : γ < 1)
    {z η : ℕ → ℂ} (hz : Complex.IsUniformlySeparatedSeq z) (hη_sep : IsSeparatedSeq η)
    (hdist : ∀ n, TauCeti.pseudoHyperbolicExpr (z n) (η n) ≤ γ) :
    Complex.IsUniformlySeparatedSeq η := by
  rw [isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq] at hz ⊢
  exact ⟨hη_sep, sCarleson_of_pseudoHyperbolicDist_le zero_le_one hγ1 hz.1.1 hη_sep.1 hdist hz.2⟩

private lemma priv_count_in_pseudoHyperbolicDisk_le {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) {M : ℝ} (hM : sCarlesonSup 1 (seqCarlesonMeasureSq 1 z) ≤
      ENNReal.ofReal M) {r : ℝ} (_hr0 : 0 < r) (_hr1 : r < 1) (n : ℕ) :
    {m : ℕ | z m ∈ pseudoHyperbolicDisk (z n) r}.Finite ∧
      Nat.card {m : ℕ // z m ∈ pseudoHyperbolicDisk (z n) r} ≤
        Nat.floor (M / (1 - r ^ 2)) + 1 := by
  classical
  have hsum_le : (∑' m : ℕ, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (z n) (z m)‖ ^ 2)) ≤
      ENNReal.ofReal M := by
    rw [sCarlesonSup_seqCarlesonMeasureSq 1 hz] at hM
    have h1 := le_biSup (fun a ↦ ∑' m : ℕ,
      ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z m)‖ ^ 2) ^ (1 : ℝ))) (hz n)
    simpa only [Real.rpow_one] using h1.trans hM
  let S : Set ℕ := {m : ℕ | z m ∈ pseudoHyperbolicDisk (z n) r}
  have hS_lb : ∀ m ∈ S, 1 - r ^ 2 ≤ 1 - ‖Complex.mobiusInvolution (z n) (z m)‖ ^ 2 := fun m hm ↦ by
    have hlt : ‖Complex.mobiusInvolution (z n) (z m)‖ < r :=
      pseudoHyperbolicExpr_eq_norm_mobiusInvolution (z n) (z m) ▸ hm.2
    nlinarith [norm_nonneg (Complex.mobiusInvolution (z n) (z m))]
  have hc_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hM_nn : 0 ≤ M := by
    by_contra hMneg; push Not at hMneg
    have h0 := hsum_le; rw [ENNReal.ofReal_of_nonpos hMneg.le, nonpos_iff_eq_zero] at h0
    have hterm := (tsum_eq_zero_iff.mp h0) n; rw [ENNReal.ofReal_eq_zero] at hterm
    have hp := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (Complex.norm_mobiusInvolution_lt_one
        (mem_ball_zero_iff.mp (hz n)) (mem_ball_zero_iff.mp (hz n)))
    linarith
  have hfin_S : S.Finite := by
    by_contra hinf
    have hK_le : ∀ N : ℕ, ENNReal.ofReal ((N : ℝ) * (1 - r ^ 2)) ≤ ENNReal.ofReal M := fun N ↦ by
      obtain ⟨F, hFS, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
      calc ENNReal.ofReal ((N : ℝ) * (1 - r ^ 2))
          = ∑ _ ∈ F, ENNReal.ofReal (1 - r ^ 2) := by
              rw [Finset.sum_const, hFcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        _ ≤ ∑ m ∈ F, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (z n) (z m)‖ ^ 2) :=
              Finset.sum_le_sum fun m hm ↦ ENNReal.ofReal_le_ofReal (hS_lb m (hFS hm))
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (z n) (z m)‖ ^ 2) :=
              sum_le_tsum F
        _ ≤ ENNReal.ofReal M := hsum_le
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (1 - r ^ 2))
    have hlt1 : M < (N : ℝ) * (1 - r ^ 2) := (div_lt_iff₀ hc_pos).mp hN
    have hle1 : (N : ℝ) * (1 - r ^ 2) ≤ M := (ENNReal.ofReal_le_ofReal_iff hM_nn).mp (hK_le N)
    linarith
  refine ⟨hfin_S, ?_⟩
  let F : Finset ℕ := hfin_S.toFinset
  have hF_le : (F.card : ℝ) * (1 - r ^ 2) ≤ M := by
    have hsum_F : ENNReal.ofReal ((F.card : ℝ) * (1 - r ^ 2)) ≤ ENNReal.ofReal M := by
      calc ENNReal.ofReal ((F.card : ℝ) * (1 - r ^ 2))
          = ∑ _ ∈ F, ENNReal.ofReal (1 - r ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
                ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ∑ m ∈ F, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (z n) (z m)‖ ^ 2) :=
              Finset.sum_le_sum fun m hm ↦
                ENNReal.ofReal_le_ofReal (hS_lb m (hfin_S.mem_toFinset.mp hm))
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (1 - ‖Complex.mobiusInvolution (z n) (z m)‖ ^ 2) :=
              sum_le_tsum F
        _ ≤ ENNReal.ofReal M := hsum_le
    exact (ENNReal.ofReal_le_ofReal_iff hM_nn).mp hsum_F
  have _ : Fintype S := hfin_S.fintype
  have hcard_eq : Nat.card {m : ℕ // z m ∈ pseudoHyperbolicDisk (z n) r} = F.card := by
    rw [show {m : ℕ // z m ∈ pseudoHyperbolicDisk (z n) r} = ↥S from rfl,
      Nat.card_eq_fintype_card, ← Set.toFinset_card S]
    congr 1; ext x; simp [F]
  rw [hcard_eq]
  have hfloor : F.card ≤ Nat.floor (M / (1 - r ^ 2)) :=
    Nat.le_floor ((le_div_iff₀ hc_pos).mpr hF_le)
  omega

private noncomputable def privGreedyColor {K : ℕ} (hK : 0 < K) (adj : ℕ → ℕ → Prop)
    [DecidableRel adj] (hdeg : ∀ n : ℕ, ((Finset.range n).filter (fun m ↦ adj m n)).card < K) :
    (n : ℕ) → {f : (m : ℕ) → m < n → Fin K //
      ∀ a (ha : a < n) b (hb : b < n), a < b → adj a b → f a ha ≠ f b hb}
  | 0 => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 =>
    let prev := privGreedyColor hK adj hdeg n
    let used : Finset (Fin K) := ((Finset.range n).filter (fun m ↦ adj m n)).attach.image
      (fun m ↦ prev.1 m.1 (Finset.mem_range.mp (Finset.mem_filter.mp m.2).1))
    have hcard : used.card < (Finset.univ : Finset (Fin K)).card := by
      calc used.card
          ≤ ((Finset.range n).filter (fun m ↦ adj m n)).attach.card := Finset.card_image_le
        _ = ((Finset.range n).filter (fun m ↦ adj m n)).card := Finset.card_attach
        _ < K := hdeg n
        _ = (Finset.univ : Finset (Fin K)).card := (Finset.card_fin K).symm
    have hex : (Finset.univ \ used).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_sdiff, Finset.inter_univ]; omega)
    let col : Fin K := Classical.choose hex
    have hcol : col ∉ used := (Finset.mem_sdiff.mp (Classical.choose_spec hex)).2
    ⟨fun m hm ↦ if hlt : m < n then prev.1 m hlt else col, fun a ha b hb hab hadj ↦ by
      by_cases hbn : b < n
      · have han : a < n := hab.trans hbn
        simp only [han, hbn, ↓reduceDIte]; exact prev.2 a han b hbn hab hadj
      · have hbeq : b = n := by omega
        subst b; simp only [hab, lt_irrefl, ↓reduceDIte]
        intro heq; apply hcol; rw [← heq]
        exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hab, hadj⟩⟩,
          Finset.mem_attach _ _, rfl⟩⟩

private lemma priv_exists_coloring_separated {z : ℕ → ℂ} (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    {M : ℝ} (hM : sCarlesonSup 1 (seqCarlesonMeasureSq 1 z) ≤ ENNReal.ofReal M) :
    ∃ K : ℕ, 0 < K ∧ ∃ c : ℕ → Fin K,
      ∀ m n : ℕ, m ≠ n → c m = c n →
        (1 / 2 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) := by
  classical
  set K : ℕ := Nat.floor (M / (1 - (1 / 2 : ℝ) ^ 2)) + 2
  have hK_pos : 0 < K := by dsimp [K]; omega
  let adj : ℕ → ℕ → Prop := fun m n ↦ TauCeti.pseudoHyperbolicExpr (z m) (z n) < 1 / 2
  have hdeg : ∀ n : ℕ, ((Finset.range n).filter (fun m ↦ adj m n)).card < K := fun n ↦ by
    obtain ⟨hfin, hcard⟩ := priv_count_in_pseudoHyperbolicDisk_le hz hM
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) n
    let S := (Finset.range n).filter (fun m ↦ adj m n)
    have hS_sub : S ⊆ hfin.toFinset := fun m hm ↦ by
      rw [Finset.mem_filter] at hm; rw [Set.Finite.mem_toFinset]
      exact ⟨hz m, by rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hm.2⟩
    have hcard_lt : hfin.toFinset.card < K := by
      let S₀ := {m : ℕ | z m ∈ pseudoHyperbolicDisk (z n) (1 / 2)}
      have heq_f : hfin.toFinset.card = Nat.card S₀ := by
        have _ : Fintype S₀ := hfin.fintype
        calc hfin.toFinset.card = S₀.toFinset.card := by congr 1; ext x; simp [S₀]
          _ = Fintype.card S₀ := Set.toFinset_card S₀
          _ = Nat.card S₀ := Nat.card_eq_fintype_card.symm
      rw [heq_f]; exact lt_of_le_of_lt hcard (by dsimp [K]; omega)
    exact (Finset.card_le_card hS_sub).trans_lt hcard_lt
  let build := privGreedyColor hK_pos adj hdeg
  have hagree : ∀ n₁ n₂ m (h1 : m < n₁) (h2 : m < n₂), (build n₁).1 m h1 = (build n₂).1 m h2 := by
    suffices ∀ d n m (h1 : m < n) (h2 : m < n + d), (build n).1 m h1 = (build (n + d)).1 m h2 by
      intro n₁ n₂ m h1 h2; rcases le_total n₁ n₂ with hle | hle
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact this d n₁ m h1 h2
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle; exact (this d n₂ m h2 h1).symm
    intro d; induction d with
    | zero => intro n m h1 h2; rfl
    | succ d ih =>
      intro n m h1 h2; have hlt : m < n + d := lt_of_lt_of_le h1 (Nat.le_add_right n d)
      rw [ih n m h1 hlt]
      change (privGreedyColor hK_pos adj hdeg (n + d)).1 m hlt =
        (privGreedyColor hK_pos adj hdeg ((n + d) + 1)).1 m h2
      simp only [privGreedyColor, hlt, ↓reduceDIte]
  refine ⟨K, hK_pos, fun n ↦ (build (n + 1)).1 n (Nat.lt_succ_self n), fun m n hmn hceq ↦ ?_⟩
  suffices hord : ∀ m n : ℕ, m < n →
      (build (m + 1)).1 m (Nat.lt_succ_self m) = (build (n + 1)).1 n (Nat.lt_succ_self n) →
      (1 / 2 : ℝ) ≤ TauCeti.pseudoHyperbolicExpr (z m) (z n) by
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hord m n hlt hceq
    · rw [TauCeti.pseudoHyperbolicExpr_comm]; exact hord n m hgt hceq.symm
  intro a b hab heq; by_contra! hclose
  have hneq := (build (b + 1)).2 a (hab.trans (Nat.lt_succ_self b)) b
    (Nat.lt_succ_self b) hab hclose
  rw [hagree (b + 1) (a + 1) a (hab.trans (Nat.lt_succ_self b)) (Nat.lt_succ_self a)] at hneq
  exact hneq heq

/-- Finite-union partition of sequences whose $1$-Carleson supremum is bounded. -/
theorem exists_partition_uniformlySeparated_of_sCarlesonSup {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1)
    (hsup : sCarlesonSup 1 (seqCarlesonMeasureSq 1 z) < ⊤) :
    ∃ (K : ℕ) (c : ℕ → Fin K), 0 < K ∧
      ∀ i : Fin K, IsSeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1) ∧
        IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 (fun n : {n : ℕ // c n = i} ↦ z n.1)) := by
  have hM : sCarlesonSup 1 (seqCarlesonMeasureSq 1 z) ≤
      ENNReal.ofReal (sCarlesonSup 1 (seqCarlesonMeasureSq 1 z)).toReal :=
    (ENNReal.ofReal_toReal hsup.ne).ge
  obtain ⟨K, hK0, c, hc_sep⟩ := priv_exists_coloring_separated hz hM
  refine ⟨K, c, hK0, fun i ↦ ⟨⟨fun n ↦ hz n.1, 1 / 2, by norm_num, fun m n hmn ↦
    hc_sep m.1 n.1 (fun h ↦ hmn (Subtype.ext h)) (m.2.trans n.2.symm)⟩,
    (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mpr (lt_of_le_of_lt ?_ hsup)⟩⟩
  rw [sCarlesonSup_seqCarlesonMeasureSq 1 (fun n : {n : ℕ // c n = i} ↦ hz n.1),
    sCarlesonSup_seqCarlesonMeasureSq 1 hz]
  refine iSup₂_mono fun a _ ↦ tsum_comp_le_tsum_of_injective Subtype.val_injective
    (fun n ↦ ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z n)‖ ^ 2) ^ (1 : ℝ)))

/-- Finite-union partition of sequences whose $1$-Carleson measure is Carleson. -/
theorem exists_partition_uniformlySeparated_of_isSCarlesonMeasure {z : ℕ → ℂ}
    (hz : ∀ n, z n ∈ ball (0 : ℂ) 1) (hcarl : IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z)) :
    ∃ (K : ℕ) (c : ℕ → Fin K), 0 < K ∧
      ∀ i : Fin K, IsSeparatedSeq (fun n : {n : ℕ // c n = i} ↦ z n.1) ∧
        IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 (fun n : {n : ℕ // c n = i} ↦ z n.1)) :=
  exists_partition_uniformlySeparated_of_sCarlesonSup hz
    ((priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mp hcarl)

/-- Factorization of a Blaschke product with $1$-Carleson zero sequence into a finite product of
interpolating Blaschke products. -/
theorem exists_prod_interpolatingBlaschke_of_isSCarlesonMeasure {ι : Type*} {z : ι → ℂ}
    {B : ℂ → ℂ} (hB : Complex.IsDiskBlaschkeProductWithZeros B z)
    (hcarl : IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z)) :
    IsCarlesonNewmanBlaschkeProduct B := by
  obtain ⟨_, hz_bl, u, hBeq⟩ := isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp hB
  have _ : Countable ι := countable_of_isBlaschkeSeq hz_bl
  have hsup : sCarlesonSup 1 (seqCarlesonMeasureSq 1 z) < ⊤ :=
    (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mp hcarl
  set M : ℝ := (sCarlesonSup 1 (seqCarlesonMeasureSq 1 z)).toReal
  have hcarl_M : ∀ w ∈ ball (0 : ℂ) 1,
      (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2)) ≤ M := fun w hw ↦ by
    have hsup_le : (∑' k : ι,
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution w (z k)‖ ^ 2) ^ (1 : ℝ))) ≤
        ENNReal.ofReal M := by
      have h1 : (∑' k : ι,
            ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution w (z k)‖ ^ 2) ^ (1 : ℝ))) ≤
          sCarlesonSup 1 (seqCarlesonMeasureSq 1 z) := by
        rw [sCarlesonSup_seqCarlesonMeasureSq 1 hz_bl.1]
        exact le_biSup (fun a ↦ ∑' k : ι,
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z k)‖ ^ 2) ^ (1 : ℝ))) hw
      exact h1.trans_eq (ENNReal.ofReal_toReal hsup.ne).symm
    have hsum := Complex.summable_one_sub_pseudoHyperbolicExpr_sq hz_bl hw
    have hnn : ∀ k : ι, 0 ≤ 1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2 := fun k ↦ by
      have hlt := TauCeti.pseudoHyperbolicExpr_lt_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw) (mem_ball_zero_iff.mp (hz_bl.1 k))
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg w (z k)]
    have heq : (∑' k : ι,
          ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution w (z k)‖ ^ 2) ^ (1 : ℝ))) =
        ENNReal.ofReal (∑' k : ι, (1 - TauCeti.pseudoHyperbolicExpr w (z k) ^ 2)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg hnn hsum]
      exact tsum_congr fun k ↦ by
        rw [Real.rpow_one, ← pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    rw [heq] at hsup_le; exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hsup_le
  obtain ⟨L, hf_int, hprod⟩ := Complex.isCarlesonNewmanBlaschke_of_carleson_bound u hz_bl hcarl_M
  let k : ℕ := L.length
  let f : Fin k → Complex.HInftyBanachAlg (ball (0 : ℂ) 1) := fun i ↦ L[i.1]
  have hf_mem : ∀ i : Fin k, Complex.IsInterpolatingBlaschkeElement (f i) :=
    fun i ↦ hf_int (f i) (List.getElem_mem i.2)
  let g : Fin k → ℂ → ℂ := fun i ↦ Complex.bcfZeroExtend (f i).1
  have hg_int : ∀ i : Fin k, IsInterpolatingBlaschkeProduct (g i) := fun i ↦ by
    rcases hf_mem i with ⟨v, s, hs, hfi⟩ | ⟨v, w, hw, hfi⟩
    · refine ⟨{a : ℂ // a ∈ s}, inferInstance, Subtype.val, ?_,
        Complex.isUniformlySeparatedSeq_of_finite_of_injective
          (fun a ↦ mem_ball_zero_iff.mpr (hs a.1 a.2)) Subtype.val_injective⟩
      have hsep : Complex.IsUniformlySeparatedSeq (Subtype.val : {a : ℂ // a ∈ s} → ℂ) :=
        Complex.isUniformlySeparatedSeq_of_finite_of_injective
          (fun a ↦ mem_ball_zero_iff.mpr (hs a.1 a.2)) Subtype.val_injective
      obtain ⟨u', _, heq'⟩ :=
        Complex.blaschkeSeqHInfty_eq_finiteBlaschkeHInfty (1 : Circle) hsep.isBlaschkeSeq
      have hmap_fin : (Finset.univ : Finset {a : ℂ // a ∈ s}).map
          ⟨Subtype.val, Subtype.val_injective⟩ = s := by ext a; simp
      have hmap_val : Finset.univ.val.map (Subtype.val : {a : ℂ // a ∈ s} → ℂ) = s.val := by
        simpa [Finset.map_val] using congrArg Finset.val hmap_fin
      let u₀ : Circle := v * u'⁻¹
      have hbd_eq : f i = Complex.blaschkeSeqHInfty u₀ hsep.isBlaschkeSeq := by
        apply Subtype.ext; ext w'
        have happ := congrArg (fun x : Complex.HInftyBanachAlg (ball (0 : ℂ) 1) ↦ x.1 w') heq'
        simp only [Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def,
          Circle.coe_one, one_mul, Complex.coe_finiteBlaschkeHInfty_apply,
          Complex.blaschkeProduct_def, hmap_val] at happ
        rw [hfi]
        simp only [Complex.coe_finiteBlaschkeHInfty_apply, Complex.blaschkeProduct_def,
          Complex.coe_blaschkeSeqHInfty_apply, Complex.blaschkeSeqMap_def, u₀,
          Circle.coe_mul, Circle.coe_inv]
        rw [happ]; field_simp [Circle.coe_ne_zero u']
      rw [isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap]
      refine ⟨(Complex.isBoundedHolomorphicOn_bcfZeroExtend (f i)).1, hsep.isBlaschkeSeq,
        u₀, fun w' hw' ↦ ?_⟩
      dsimp [g]; rw [Complex.bcfZeroExtend_of_mem (f i).1 hw', hbd_eq,
        Complex.coe_blaschkeSeqHInfty_apply]
    · refine ⟨ℕ, inferInstance, w, ?_, hw⟩
      rw [isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap]
      refine ⟨(Complex.isBoundedHolomorphicOn_bcfZeroExtend (f i)).1, hw.isBlaschkeSeq,
        v, fun w' hw' ↦ ?_⟩
      dsimp [g]
      rw [Complex.bcfZeroExtend_of_mem (f i).1 hw', hfi, Complex.coe_blaschkeSeqHInfty_apply]
  refine ⟨k, g, hg_int, fun w hw ↦ ?_⟩
  have hprod_fin : L.prod = ∏ i : Fin k, f i := by
    have hL : List.ofFn f = L := List.ofFn_getElem (xs := L); rw [← hL, Fin.prod_ofFn]
  rw [hBeq w hw, ← Complex.coe_blaschkeSeqHInfty_apply u hz_bl ⟨w, hw⟩, hprod, hprod_fin]
  have hcoe_finset : ∀ (s : Finset (Fin k))
      (h : Fin k → Complex.HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1),
      (∏ i ∈ s, h i).1 z = ∏ i ∈ s, (h i).1 z := fun s h z ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact congrArg ((h a).1 z * ·) ih
  rw [show (∏ i : Fin k, f i).1 ⟨w, hw⟩ = ∏ i : Fin k, (f i).1 ⟨w, hw⟩ from
    hcoe_finset Finset.univ f ⟨w, hw⟩]
  exact Finset.prod_congr rfl fun i _ ↦ (Complex.bcfZeroExtend_of_mem (f i).1 hw).symm

/-- Characterization of Carleson–Newman Blaschke products via $1$-Carleson measures. -/
theorem isCarlesonNewmanBlaschkeProduct_iff_exists_isSCarlesonMeasure {B : ℂ → ℂ}
    (hB_hol : DifferentiableOn ℂ B (ball (0 : ℂ) 1)) :
    IsCarlesonNewmanBlaschkeProduct B ↔ ∃ (ι : Type) (_ : Countable ι) (z : ι → ℂ),
      Complex.IsDiskBlaschkeProductWithZeros B z ∧
        IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 z) := by
  constructor
  · rintro ⟨k, B_i, hBi, hprod⟩
    choose ι hcnt z hBz hBsep using hBi
    have hBi_map : ∀ i : Fin k, ∃ u : Circle, Complex.IsBlaschkeSeq (z i) ∧
        ∀ w ∈ ball (0 : ℂ) 1, B_i i w = Complex.blaschkeSeqMap u (z i) w := fun i ↦ by
      obtain ⟨_, hz_bl, u, heq⟩ :=
        isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap.mp (hBz i)
      exact ⟨u, hz_bl, heq⟩
    choose u_i hz_bl hBeq_i using hBi_map
    let Z : (Σ i : Fin k, ι i) → ℂ := fun p ↦ z p.1 p.2
    have hZ_bl : Complex.IsBlaschkeSeq Z := by
      refine ⟨fun p ↦ (hz_bl p.1).1 p.2, ?_⟩
      refine (summable_sigma_of_nonneg (fun p ↦ ?_)).mpr ⟨fun i ↦ (hz_bl i).2, ?_⟩
      · exact sub_nonneg.mpr (mem_ball_zero_iff.mp ((hz_bl p.1).1 p.2)).le
      · exact (hasSum_fintype _).summable
    let u₀ : Circle := ∏ i : Fin k, u_i i
    refine ⟨Σ i : Fin k, ι i, inferInstance, Z, ?_, ?_⟩
    · rw [isDiskBlaschkeProductWithZeros_iff_exists_blaschkeSeqMap]
      refine ⟨hB_hol, hZ_bl, u₀, fun w hw ↦ ?_⟩
      rw [hprod w hw, Complex.blaschkeSeqMap_def]
      have hu₀ : (u₀ : ℂ) = ∏ i : Fin k, (u_i i : ℂ) :=
        map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ)) u_i Finset.univ
      have hfactor : ∀ i : Fin k, B_i i w =
          (u_i i : ℂ) * ∏' j : ι i, Complex.normalizedBlaschkeFactor (z i j) w :=
        fun i ↦ by rw [hBeq_i i w hw, Complex.blaschkeSeqMap_def]
      simp_rw [hfactor]; rw [Finset.prod_mul_distrib, ← hu₀]; congr 1
      have hmul_σ := Complex.multipliable_normalizedBlaschkeFactor hZ_bl hw
      have hmul_f : ∀ i : Fin k,
          Multipliable (fun j : ι i ↦ Complex.normalizedBlaschkeFactor (z i j) w) :=
        fun i ↦ Complex.multipliable_normalizedBlaschkeFactor (hz_bl i) hw
      rw [hmul_σ.tprod_sigma' hmul_f, tprod_fintype]
    · have hsup_i : ∀ i : Fin k, sCarlesonSup 1 (seqCarlesonMeasureSq 1 (z i)) < ⊤ := fun i ↦ by
        have _ : Countable (ι i) := hcnt i
        have hball_i : ∀ j : ι i, z i j ∈ ball (0 : ℂ) 1 := (hBsep i).1
        by_cases hfin : Finite (ι i)
        · cases nonempty_fintype (ι i)
          refine lt_of_le_of_lt ?_ (ENNReal.natCast_lt_top (Fintype.card (ι i)))
          rw [sCarlesonSup_seqCarlesonMeasureSq 1 hball_i]; refine iSup₂_le fun a _ ↦ ?_
          rw [tsum_fintype]
          calc ∑ j : ι i, ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z i j)‖ ^ 2) ^
                  (1 : ℝ))
              ≤ ∑ _j : ι i, (1 : ℝ≥0∞) := Finset.sum_le_sum fun j _ ↦ by
                  rw [Real.rpow_one, ENNReal.ofReal_le_one]
                  linarith [sq_nonneg ‖Complex.mobiusInvolution a (z i j)‖]
            _ = (Fintype.card (ι i) : ℝ≥0∞) := by simp
        · obtain ⟨e⟩ : Nonempty (ι i ≃ ℕ) :=
            @nonempty_equiv_of_countable (ι i) ℕ _
              (not_finite_iff_infinite.mp hfin) inferInstance inferInstance
          have hsep_nat : Complex.IsUniformlySeparatedSeq (z i ∘ e.symm) :=
            (hBsep i).comp_equiv e.symm
          have hcarl_nat : IsSCarlesonMeasure 1 (seqCarlesonMeasureSq 1 (z i ∘ e.symm)) :=
            (isUniformlySeparatedSeq_iff_isSeparatedSeq_and_isSCarlesonMeasure_sq.mp hsep_nat).2
          have hlt_nat := (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mp hcarl_nat
          refine lt_of_le_of_lt ?_ hlt_nat
          rw [sCarlesonSup_seqCarlesonMeasureSq 1 hball_i]
          have hball_nat : ∀ n, (z i ∘ e.symm) n ∈ ball (0 : ℂ) 1 := fun n ↦ hball_i (e.symm n)
          rw [sCarlesonSup_seqCarlesonMeasureSq 1 hball_nat]
          refine iSup₂_mono fun a _ ↦ le_of_eq (e.symm.tsum_eq (fun j ↦ ENNReal.ofReal
            ((1 - ‖Complex.mobiusInvolution a (z i j)‖ ^ 2) ^ (1 : ℝ)))).symm
      refine (priv_isSCarlesonMeasure_iff_sCarlesonSup_lt_top zero_lt_one).mpr ?_
      rw [sCarlesonSup_seqCarlesonMeasureSq 1 hZ_bl.1]
      set S : ℝ≥0∞ := ∑ i : Fin k, sCarlesonSup 1 (seqCarlesonMeasureSq 1 (z i))
      have hS_lt : S < ⊤ := ENNReal.sum_lt_top.mpr fun i _ ↦ hsup_i i
      refine lt_of_le_of_lt ?_ hS_lt; refine iSup₂_le fun a ha ↦ ?_
      let term : (Σ i : Fin k, ι i) → ℝ≥0∞ :=
        fun p ↦ ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (Z p)‖ ^ 2) ^ (1 : ℝ))
      change ∑' p : (Σ i : Fin k, ι i), term p ≤ S; rw [tsum_sigma' term]
      calc ∑' i : Fin k, ∑' j : ι i,
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z i j)‖ ^ 2) ^ (1 : ℝ))
          = ∑ i : Fin k, ∑' j : ι i,
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution a (z i j)‖ ^ 2) ^ (1 : ℝ)) :=
            tsum_fintype _
        _ ≤ ∑ i : Fin k, sCarlesonSup 1 (seqCarlesonMeasureSq 1 (z i)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [sCarlesonSup_seqCarlesonMeasureSq 1 (hz_bl i).1]
            exact le_biSup (fun b ↦ ∑' j : ι i,
              ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b (z i j)‖ ^ 2) ^ (1 : ℝ))) ha
  · rintro ⟨ι, _, z, hBz, hcarl⟩
    exact exists_prod_interpolatingBlaschke_of_isSCarlesonMeasure hBz hcarl
end PartitionAndPerturbation
end Papers.arxiv_2208_03706
