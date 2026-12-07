module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v2,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2208_03706.Defs

import PaperLib.Analysis.Complex.DiskSpace.Basic
import PaperLib.Analysis.Complex.DiskSpace.Bergman
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Carleson Characterizations and Shared Growth API for $F(p, p-2, s)$ and $N_{p, s}$

Measurability and Möbius Poisson-type characterizations of $s$-Carleson measures on $\mathbb{D}$,
radial/subharmonic mean inequalities on concentric and pseudo-hyperbolic discs, and shared growth
space $H^\infty_\alpha$ machinery under standard Lean axioms for Guanlong Bao and Fangqin Ye,
*"A Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v2`).

## Main declarations
- **$s$-Carleson measures**: `measurableSet_carlesonBox`, `carlesonBox_two_pi`,
  `isSCarlesonMeasure_iff_sCarlesonSup_lt_top`, `sCarlesonSup_seqCarlesonMeasureSq_eq_iSup_aut`,
  `isSCarlesonMeasure_seqCarlesonMeasureSq_iff_iSup_aut`,
  `IsSCarlesonMeasure.seqCarlesonMeasureSq_comp_aut`,
  `isSCarlesonMeasure_seqCarlesonMeasureSq_comp_aut_iff`,
  `isBlaschkeSeq_of_isSCarlesonMeasure_seqCarlesonMeasureSq`.
- **Subharmonic mean bounds & growth-space infrastructure**:
  `setLIntegral_ball_diskArea_eq_lintegral_circleAverage`,
  `norm_rpow_le_setLIntegral_ball_of_differentiableOn`,
  `norm_rpow_le_setLIntegral_pseudoHyperbolicDisk`, `memDiskGrowthSpace_iff_deriv`,
  `memBlochSpace_iff_memDiskGrowthSpace_iteratedDeriv`,
  `memBlochSpace_iff_memDiskGrowthSpace_two_iteratedDeriv`,
  `diskGrowthNorm_two_deriv_deriv_le_blochSeminorm`, `memDiskGrowthSpace_two_iff_memBlochTypeThree`,
  `MemBlochSpace.one_sub_norm_sq_mul_norm_deriv_le`.

## Source correspondence
`main.tex`, Sections 1–4 (lines 95–122, 216–238, 360–366, 525–533,
670–680).
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. $s$-Carleson Measure Characterizations and Sequence Invariance -/

section SCarlesonCharacterizations

private lemma one_sub_norm_sq_pos' {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

private lemma exists_angle_mem_Icc (θ₀ : ℝ) (z : ℂ) :
    ∃ θ ∈ Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi),
      z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  let u : ℂ := z * Complex.exp (-(θ₀ : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = ‖z‖ := by
    dsimp [u]
    rw [norm_mul, show -(θ₀ : ℂ) * Complex.I = ((-θ₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine ⟨θ₀ + Complex.arg u, ?_, ?_⟩
  · have harg := abs_le.mp (Complex.abs_arg_le_pi u); exact ⟨by linarith, by linarith⟩
  · have hu_eq := hu_norm ▸ Complex.norm_mul_exp_arg_mul_I u
    calc z = u * Complex.exp ((θ₀ : ℂ) * Complex.I) := by
          dsimp [u]; rw [mul_assoc, ← Complex.exp_add]; simp
      _ = (‖z‖ : ℂ) * Complex.exp (((θ₀ + Complex.arg u : ℝ) : ℂ) * Complex.I) := by
          nth_rw 1 [← hu_eq]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Every Carleson box `carlesonBox θ₀ ℓ` is a Borel measurable subset of `ℂ`. -/
theorem measurableSet_carlesonBox (θ₀ ℓ : ℝ) : MeasurableSet (carlesonBox θ₀ ℓ) := by
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)
  have hΦ : Continuous Φ := by fun_prop
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦
    Set.Icc (1 - ℓ / (2 * Real.pi) + ((n : ℝ) + 1)⁻¹) (1 - ((n : ℝ) + 1)⁻¹) ×ˢ
      Set.Icc (θ₀ - ℓ / 2) (θ₀ + ℓ / 2)
  have heq : carlesonBox θ₀ ℓ = ball (0 : ℂ) 1 ∩ ⋃ n : ℕ, Φ '' K n := by
    ext z; constructor
    · rintro ⟨hzb, r, hr1, hr2, _, ⟨θ, hθ, rfl⟩, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hr1) (sub_pos.mpr hr2))
      rw [one_div] at hn
      exact ⟨hzb, Set.mem_iUnion.mpr ⟨n, (r, θ),
        ⟨⟨by linarith [hn.trans_le (min_le_left _ _)],
          by linarith [hn.trans_le (min_le_right _ _)]⟩, hθ⟩, rfl⟩⟩
    · rintro ⟨hzb, hU⟩
      obtain ⟨n, ⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩ := Set.mem_iUnion.mp hU
      have hinv : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      exact ⟨hzb, r, by linarith, by linarith, _, ⟨θ, hθ, rfl⟩, rfl⟩
  rw [heq]
  exact measurableSet_ball.inter (MeasurableSet.iUnion fun _ ↦
    ((isCompact_Icc.prod isCompact_Icc).image hΦ).isClosed.measurableSet)

/-- At full arclength `ℓ = 2 * π`, `carlesonBox θ₀ (2 * π)` is the punctured open unit disc. -/
theorem carlesonBox_two_pi (θ₀ : ℝ) :
    carlesonBox θ₀ (2 * Real.pi) = ball (0 : ℂ) 1 \ {0} := by
  ext z; constructor
  · rintro ⟨hzb, r, hr1, _, _, ⟨θ, _, rfl⟩, rfl⟩
    rw [div_self Real.two_pi_pos.ne', sub_self] at hr1
    exact ⟨hzb, Set.mem_singleton_iff.not.mpr
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr1.ne') (Complex.exp_ne_zero _))⟩
  · rintro ⟨hzb, hz0⟩
    rw [Set.mem_singleton_iff] at hz0
    obtain ⟨θ, hθ, hz_eq⟩ := exists_angle_mem_Icc θ₀ z
    refine ⟨hzb, ‖z‖, ?_, mem_ball_zero_iff.mp hzb, _,
      ⟨θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, rfl⟩, hz_eq⟩
    rw [div_self Real.two_pi_pos.ne', sub_self]; exact norm_pos_iff.mpr hz0

private lemma norm_sq_one_sub_real_mul_exp (t φ : ℝ) :
    ‖1 - (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - t) ^ 2 + 4 * t * Real.sin (φ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.exp_ofReal_mul_I,
    show 1 - (t : ℂ) * (Real.cos φ + Real.sin φ * Complex.I) =
      ((1 - t * Real.cos φ : ℝ) : ℂ) + ((-t * Real.sin φ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.normSq_add_mul_I]
  have hc2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
    have h1 := Real.cos_two_mul' (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at h1
    linarith [Real.cos_sq_add_sin_sq (φ / 2)]
  linear_combination t ^ 2 * Real.cos_sq_add_sin_sq φ - 2 * t * hc2

private lemma norm_one_sub_exp_le_abs (φ : ℝ) :
    ‖1 - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ |φ| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg φ)]
  have hsq := norm_sq_one_sub_real_mul_exp 1 φ
  simp only [Complex.ofReal_one, one_mul, sub_self, zero_pow two_ne_zero, zero_add] at hsq
  have hsin : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
  nlinarith [hsq, sq_abs (Real.sin (φ / 2)), sq_abs (φ / 2), sq_abs φ,
    abs_nonneg (Real.sin (φ / 2))]

private lemma norm_one_sub_star_mul_le_of_mem_carlesonBox {θ₀ ℓ : ℝ} (hℓ0 : 0 < ℓ)
    (hℓπ : ℓ < Real.pi) {z : ℂ} (hz : z ∈ carlesonBox θ₀ ℓ) :
    let a : ℂ := ((1 - ℓ / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)
    ‖1 - star a * z‖ ≤ ℓ := by
  intro a; rcases hz with ⟨_, r, hr1, hr2, _, ⟨θ, hθ, rfl⟩, rfl⟩
  have ha_pos : 0 < 1 - ℓ / (2 * Real.pi) := by
    have : ℓ / (2 * Real.pi) < 1 / 2 := by
      rw [div_lt_div_iff₀ Real.two_pi_pos zero_lt_two]; linarith
    linarith
  have hr_pos : 0 < r := ha_pos.trans hr1
  set t : ℝ := (1 - ℓ / (2 * Real.pi)) * r
  have hdecomp : 1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((1 - t : ℝ) : ℂ) + (t : ℂ) * (1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)) := by
    dsimp [a, t]
    change 1 - (starRingEnd ℂ (((1 - ℓ / (2 * Real.pi) : ℝ) : ℂ) *
        Complex.exp ((θ₀ : ℂ) * Complex.I))) * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = _
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I,
      show ((1 - ℓ / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * -Complex.I) *
          ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        ((1 - ℓ / (2 * Real.pi) : ℝ) : ℂ) * (r : ℂ) *
          (Complex.exp ((θ₀ : ℂ) * -Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add]
    push_cast; ring_nf
  have ht_pos : 0 < t := mul_pos ha_pos hr_pos
  have ht_lt : t < 1 := by dsimp [t]; nlinarith
  have h1mt : 1 - t ≤ ℓ / Real.pi := by
    dsimp [t]
    have hsplit : 1 - (1 - ℓ / (2 * Real.pi)) * r = (1 - r) + r * (ℓ / (2 * Real.pi)) := by ring
    have htwo : 2 * (ℓ / (2 * Real.pi)) = ℓ / Real.pi := by ring
    linarith [mul_le_of_le_one_left (div_nonneg hℓ0.le Real.two_pi_pos.le) hr2.le]
  have habs_θ : |θ - θ₀| ≤ ℓ / 2 := abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hpi2 : ℓ / Real.pi ≤ ℓ / 2 := div_le_div_of_nonneg_left hℓ0.le zero_lt_two Real.two_le_pi
  calc ‖1 - star a * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖
      ≤ (1 - t) + t * ‖1 - Complex.exp (((θ - θ₀ : ℝ) : ℂ) * Complex.I)‖ := by
        rw [hdecomp]; refine (norm_add_le _ _).trans_eq ?_
        rw [Complex.norm_of_nonneg (by linarith), norm_mul, Complex.norm_of_nonneg ht_pos.le]
    _ ≤ ℓ / Real.pi + 1 * |θ - θ₀| := add_le_add h1mt
        (mul_le_mul ht_lt.le (norm_one_sub_exp_le_abs _) (norm_nonneg _) zero_le_one)
    _ ≤ ℓ := by linarith

private lemma norm_one_sub_star_mul_ge_of_notMem_carlesonBox {a z : ℂ} {L : ℝ}
    (ha_half : 1 / 2 ≤ ‖a‖) (ha_lt : ‖a‖ < 1) (hzb : z ∈ ball (0 : ℂ) 1)
    (hL0 : 0 < L) (hL2π : L < 2 * Real.pi) (hnot : z ∉ carlesonBox (Complex.arg a) L) :
    L / (4 * Real.pi) ≤ ‖1 - star a * z‖ := by
  have hrev : 1 - ‖a‖ * ‖z‖ ≤ ‖1 - star a * z‖ := by
    simpa [norm_mul, norm_star] using norm_sub_norm_le (1 : ℂ) (star a * z)
  by_cases hrad : ‖z‖ ≤ 1 - L / (2 * Real.pi)
  · have h3 : L / (4 * Real.pi) ≤ L / (2 * Real.pi) :=
      div_le_div_of_nonneg_left hL0.le Real.two_pi_pos (by linarith [Real.pi_pos])
    nlinarith [norm_nonneg z]
  push Not at hrad
  by_cases hz_half : ‖z‖ < 1 / 2
  · have h2 : L / (4 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    nlinarith [norm_nonneg a, norm_nonneg z]
  push Not at hz_half
  obtain ⟨θ, hθ_Icc, hz_eq⟩ := exists_angle_mem_Icc (Complex.arg a) z
  have hθ_pi : |θ - Complex.arg a| ≤ Real.pi :=
    abs_le.mpr ⟨by linarith [hθ_Icc.1], by linarith [hθ_Icc.2]⟩
  have hθ_gt : L / 2 < |θ - Complex.arg a| := by
    by_contra hle; obtain ⟨hl, hr⟩ := abs_le.mp (not_lt.mp hle)
    exact hnot ⟨hzb, ‖z‖, hrad, mem_ball_zero_iff.mp hzb, _,
      ⟨θ, ⟨by linarith, by linarith⟩, rfl⟩, hz_eq⟩
  set t : ℝ := ‖a‖ * ‖z‖
  have hprod : star a * z = (t : ℂ) * Complex.exp (((θ - Complex.arg a : ℝ) : ℂ) * Complex.I) := by
    nth_rw 1 [(Complex.norm_mul_exp_arg_mul_I a).symm, hz_eq]
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
      Complex.conj_ofReal, Complex.conj_I,
      show (‖a‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * -Complex.I) *
          ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
        (‖a‖ : ℂ) * (‖z‖ : ℂ) *
          (Complex.exp ((Complex.arg a : ℂ) * -Complex.I) *
            Complex.exp ((θ : ℂ) * Complex.I)) by ring,
      ← Complex.exp_add]
    dsimp [t]; push_cast; ring_nf
  rw [hprod, ← sq_le_sq₀ (by positivity) (norm_nonneg _), norm_sq_one_sub_real_mul_exp]
  set φ : ℝ := θ - Complex.arg a
  have hφ_b := abs_le.mp hθ_pi
  have hjordan : |φ| / Real.pi ≤ |Real.sin (φ / 2)| := by
    have h1 := Real.mul_le_sin (x := |φ| / 2) (by positivity) (by linarith)
    have h2 : |Real.sin (φ / 2)| = Real.sin (|φ| / 2) := by
      rcases le_total 0 φ with hφ | hφ
      · rw [abs_of_nonneg hφ]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos, hφ_b.2]))
      · rw [abs_of_nonpos hφ, show φ / 2 = -(-φ / 2) by ring, Real.sin_neg, abs_neg]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
          (by linarith [Real.pi_pos, hφ_b.1]))
    rw [h2]; exact (by field_simp [Real.pi_ne_zero] : |φ| / Real.pi = 2 / Real.pi * (|φ| / 2)) ▸ h1
  have hsin_sq : (L / (2 * Real.pi)) ^ 2 ≤ Real.sin (φ / 2) ^ 2 := by
    have hlt : L / (2 * Real.pi) ≤ |φ| / Real.pi := by
      rw [show L / (2 * Real.pi) = (L / 2) / Real.pi by ring]
      exact div_le_div_of_nonneg_right hθ_gt.le Real.pi_pos.le
    have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr (hlt.trans hjordan)
    rwa [sq_abs] at hsq
  have hquarter : (L / (4 * Real.pi)) ^ 2 ≤ (L / (2 * Real.pi)) ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr
      (div_le_div_of_nonneg_left hL0.le Real.two_pi_pos (by linarith [Real.pi_pos]))
  have ht_q : 1 / 4 ≤ t := by dsimp [t]; nlinarith
  nlinarith [sq_nonneg (1 - t)]

/-- Möbius Poisson-type characterization of $s$-Carleson measures (`0 < s`): a Borel measure `μ` on
`ℂ` satisfies `IsSCarlesonMeasure s μ` if and only if `sCarlesonSup s μ < ⊤`. -/
theorem isSCarlesonMeasure_iff_sCarlesonSup_lt_top {s : ℝ} (hs : 0 < s) (μ : Measure ℂ) :
    IsSCarlesonMeasure s μ ↔ sCarlesonSup s μ < ⊤ := by
  constructor
  · rintro ⟨hfin, C, hC, hbox⟩
    set M₀ : ℝ := (μ (ball (0 : ℂ) 1)).toReal
    have hM₀_eq : ENNReal.ofReal M₀ = μ (ball (0 : ℂ) 1) := ENNReal.ofReal_toReal hfin.ne
    have hq_lt : (2 : ℝ) ^ (-s) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hs)
    have hq_nn : 0 ≤ (2 : ℝ) ^ (-s) := Real.rpow_nonneg zero_le_two _
    set S_geom : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ (-s)) ^ k
    set B : ℝ := max (4 ^ s * M₀) (M₀ + C * (64 * Real.pi) ^ s * S_geom)
    refine lt_of_le_of_lt (b := ENNReal.ofReal B) ?_ ENNReal.ofReal_lt_top
    rw [sCarlesonSup_def]; refine iSup₂_le fun a ha ↦ ?_
    have ha_lt : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    by_cases ha_half : ‖a‖ < 1 / 2
    · have hle : ∫⁻ z in ball (0 : ℂ) 1,
            ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) ∂μ ≤
          ENNReal.ofReal (4 ^ s) * μ (ball (0 : ℂ) 1) := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
        have hden : 1 / 2 ≤ ‖1 - star a * z‖ := by
          have h := norm_sub_norm_le (1 : ℂ) (star a * z)
          rw [norm_one, norm_mul, norm_star] at h
          nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.mp hz]
        have hrat : (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2 ≤ 4 := by
          rw [div_le_iff₀ (by nlinarith)]; nlinarith [sq_nonneg ‖a‖]
        exact Real.rpow_le_rpow (div_nonneg (one_sub_norm_sq_pos' ha).le (sq_nonneg _)) hrat hs.le
      exact (hM₀_eq ▸ hle).trans ((ENNReal.ofReal_mul (by positivity)).symm.trans_le
        (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    · push Not at ha_half
      set h : ℝ := 1 - ‖a‖; have hh0 : 0 < h := sub_pos.mpr ha_lt
      let ℓ : ℕ → ℝ := fun k ↦ min (2 * Real.pi) ((2 : ℝ) ^ k * (2 * Real.pi * h))
      let S : ℕ → Set ℂ := fun k ↦ carlesonBox (Complex.arg a) (ℓ k)
      have hℓ_mem : ∀ k, ℓ k ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := fun k ↦
        ⟨lt_min Real.two_pi_pos (by positivity), min_le_left _ _⟩
      let w : ℕ → ℝ := fun k ↦ 32 ^ s / (((2 : ℝ) ^ s) ^ (2 * k) * h ^ s)
      have hpt : ∀ z ∈ ball (0 : ℂ) 1,
          ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) ≤
            ({0} : Set ℂ).indicator 1 z +
              ∑' k : ℕ, ENNReal.ofReal (w k) * (S k).indicator 1 z := fun z hzb ↦ by
        by_cases hz0 : z = 0
        · subst hz0; simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
            mul_zero, sub_zero, norm_one, one_pow, div_one]
          exact (ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (Real.rpow_le_one
            (one_sub_norm_sq_pos' ha).le (by nlinarith [sq_nonneg ‖a‖]) hs.le)).trans le_self_add
        · have hex : ∃ k : ℕ, z ∈ S k := by
            obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hh0 (by norm_num : (2⁻¹ : ℝ) < 1)
            have hp2 : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hgt : 1 < (2 : ℝ) ^ k * h := by
              simpa [inv_pow, mul_inv_cancel₀ hp2.ne'] using mul_lt_mul_of_pos_left hk hp2
            exact ⟨k, by dsimp [S, ℓ]; rw [min_eq_left (by nlinarith [Real.two_pi_pos]),
              carlesonBox_two_pi]; exact ⟨hzb, hz0⟩⟩
          classical
          let k₀ : ℕ := Nat.find hex; have hzk₀ : z ∈ S k₀ := Nat.find_spec hex
          have hden_ge : (2 : ℝ) ^ k₀ * h / 4 ≤ ‖1 - star a * z‖ := by
            rcases eq_or_ne k₀ 0 with hk0 | hkpos
            · rw [hk0, pow_zero, one_mul]
              have hrev := norm_sub_norm_le (1 : ℂ) (star a * z)
              rw [norm_one, norm_mul, norm_star] at hrev
              have hle_nz : 1 - ‖a‖ ≤ 1 - ‖a‖ * ‖z‖ :=
                sub_le_sub_left (mul_le_of_le_one_right (norm_nonneg a)
                  (mem_ball_zero_iff.mp hzb).le) 1
              change h / 4 ≤ ‖1 - star a * z‖
              have hle_h : h / 4 ≤ 1 - ‖a‖ := by dsimp [h]; linarith [hh0]
              exact hle_h.trans (hle_nz.trans hrev)
            · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos
              have hnot_m : z ∉ S m := Nat.find_min hex (by omega)
              have hℓm_lt : ℓ m < 2 * Real.pi := by
                by_contra hge
                exact hnot_m (by
                  dsimp [S]; rw [le_antisymm (hℓ_mem m).2 (not_lt.mp hge), carlesonBox_two_pi]
                  exact ⟨hzb, hz0⟩)
              have hℓm_eq : ℓ m = (2 : ℝ) ^ m * (2 * Real.pi * h) :=
                min_eq_right_iff.mpr (le_of_lt (min_lt_iff.mp hℓm_lt |>.resolve_left (lt_irrefl _)))
              refine le_trans ?_ (norm_one_sub_star_mul_ge_of_notMem_carlesonBox ha_half ha_lt hzb
                (hℓ_mem m).1 hℓm_lt hnot_m)
              rw [hℓm_eq, hm, pow_succ]; field_simp [Real.pi_ne_zero]; ring_nf; rfl
          have hbound_k₀ : ((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s ≤ w k₀ := by
            have hpos_d : 0 < (2 : ℝ) ^ k₀ * h / 4 := by positivity
            have hrat : (1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2 ≤ 32 / ((2 : ℝ) ^ (2 * k₀) * h) :=
              (div_le_div₀ (by positivity) (show 1 - ‖a‖ ^ 2 ≤ 2 * h by dsimp [h]; nlinarith)
                (sq_pos_of_pos hpos_d) ((sq_le_sq₀ hpos_d.le (norm_nonneg _)).mpr hden_ge)).trans_eq
                (by rw [mul_comm 2 k₀, pow_mul]
                    field_simp [hh0.ne', (show (2 : ℝ) ^ k₀ ≠ 0 by positivity)]; ring)
            refine (Real.rpow_le_rpow (div_nonneg (one_sub_norm_sq_pos' ha).le (sq_nonneg _)) hrat
              hs.le).trans_eq ?_
            dsimp [w]
            rw [Real.div_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) hh0.le, ← Real.rpow_natCast 2 (2 * k₀),
              ← Real.rpow_mul zero_le_two, mul_comm ((2 * k₀ : ℕ) : ℝ) s,
              Real.rpow_mul zero_le_two, Real.rpow_natCast]
          let termF : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (w k) * (S k).indicator 1 z
          calc ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s)
              ≤ termF k₀ := by
                dsimp [termF]; rw [Set.indicator_of_mem hzk₀, Pi.one_apply, mul_one]
                exact ENNReal.ofReal_le_ofReal hbound_k₀
            _ ≤ ∑' k : ℕ, termF k := CompleteLattice.summable.le_tsum k₀ fun _ _ ↦ bot_le
            _ ≤ ({0} : Set ℂ).indicator 1 z + ∑' k : ℕ, termF k := le_add_self
      have hm_sing : Measurable (({0} : Set ℂ).indicator (1 : ℂ → ℝ≥0∞)) :=
        measurable_const.indicator (measurableSet_singleton 0)
      have hm_term : ∀ k : ℕ,
          Measurable (fun z : ℂ ↦ ENNReal.ofReal (w k) * (S k).indicator 1 z) := fun k ↦
        measurable_const.mul (measurable_const.indicator (measurableSet_carlesonBox _ _))
      have hint_le := setLIntegral_mono' (μ := μ) measurableSet_ball hpt
      rw [lintegral_add_left hm_sing, lintegral_tsum fun k ↦ (hm_term k).aemeasurable] at hint_le
      have h0_le : ∫⁻ z in ball (0 : ℂ) 1, ({0} : Set ℂ).indicator 1 z ∂μ ≤ ENNReal.ofReal M₀ := by
        rw [lintegral_indicator (measurableSet_singleton 0), Pi.one_def, setLIntegral_const,
          one_mul, Measure.restrict_apply (measurableSet_singleton 0), hM₀_eq]
        exact measure_mono Set.inter_subset_right
      have hSk_le : ∀ k : ℕ,
          ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w k) * (S k).indicator 1 z ∂μ ≤
            ENNReal.ofReal (C * (64 * Real.pi) ^ s * ((2 : ℝ) ^ (-s)) ^ k) := fun k ↦ by
        have hm1 : Measurable (fun z : ℂ ↦ (S k).indicator (1 : ℂ → ℝ≥0∞) z) :=
          measurable_const.indicator (measurableSet_carlesonBox _ _)
        rw [show (∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w k) * (S k).indicator 1 z ∂μ) =
          ENNReal.ofReal (w k) * ∫⁻ z in ball (0 : ℂ) 1, (S k).indicator (1 : ℂ → ℝ≥0∞) z ∂μ
          from lintegral_const_mul _ hm1,
          lintegral_indicator (measurableSet_carlesonBox _ _), Pi.one_def, setLIntegral_const,
          one_mul, Measure.restrict_apply (measurableSet_carlesonBox _ _),
          Set.inter_eq_left.mpr (carlesonBox_subset_ball _ _)]
        change ENNReal.ofReal (w k) * μ (S k) ≤ _
        rw [mul_comm (ENNReal.ofReal (w k))]
        have hℓk_le : (ℓ k) ^ s ≤ ((2 : ℝ) ^ s) ^ k * (2 * Real.pi) ^ s * h ^ s := by
          refine (Real.rpow_le_rpow (hℓ_mem k).1.le (min_le_right _ _) hs.le).trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow Real.two_pi_pos.le hh0.le, ← Real.rpow_natCast 2 k,
            ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) s, Real.rpow_mul zero_le_two,
            Real.rpow_natCast]; ring
        refine (mul_le_mul_left (hbox _ _ (hℓ_mem k)) _).trans
          ((mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hℓk_le hC)) _).trans_eq ?_)
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [w]
        have hpow2 : ((2 : ℝ) ^ s) ^ (2 * k) = ((2 : ℝ) ^ s) ^ k * ((2 : ℝ) ^ s) ^ k := by
          rw [two_mul, pow_add]
        have hinv2 : (((2 : ℝ) ^ s) ^ k)⁻¹ = ((2 : ℝ) ^ (-s)) ^ k := by
          rw [← inv_pow, Real.rpow_neg zero_le_two]
        have h64 : (32 : ℝ) ^ s * (2 * Real.pi) ^ s = (64 * Real.pi) ^ s := by
          rw [← Real.mul_rpow (by positivity) Real.two_pi_pos.le]; congr 1; ring
        rw [hpow2, ← hinv2, ← h64]
        field_simp [(Real.rpow_pos_of_pos hh0 s).ne', (pow_ne_zero k (by positivity :
          (2 : ℝ) ^ s ≠ 0))]
      have hsum_geom : Summable (fun k : ℕ ↦ C * (64 * Real.pi) ^ s * ((2 : ℝ) ^ (-s)) ^ k) :=
        (summable_geometric_of_lt_one hq_nn hq_lt).mul_left _
      refine (hint_le.trans (add_le_add h0_le (tsum_le_tsum hSk_le))).trans ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_geom, tsum_mul_left,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  · intro hsup
    set M : ℝ := (sCarlesonSup s μ).toReal
    have hM_eq : ENNReal.ofReal M = sCarlesonSup s μ := ENNReal.ofReal_toReal hsup.ne
    have hball_le : μ (ball (0 : ℂ) 1) ≤ sCarlesonSup s μ := by
      have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
      refine (by simp [Real.one_rpow] : μ (ball (0 : ℂ) 1) = ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (((1 - ‖(0 : ℂ)‖ ^ 2) / ‖1 - star (0 : ℂ) * z‖ ^ 2) ^ s) ∂μ).trans_le ?_
      rw [sCarlesonSup_def]
      exact le_biSup (fun a ↦ ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) ∂μ) h0
    refine ⟨hball_le.trans_lt hsup, M * (2 * Real.pi) ^ s, by positivity, fun θ₀ ℓ ⟨hℓ0, _⟩ ↦ ?_⟩
    by_cases hℓπ : Real.pi ≤ ℓ
    · have h1 : 1 ≤ (2 * Real.pi) ^ s * ℓ ^ s := by
        rw [← Real.mul_rpow Real.two_pi_pos.le hℓ0.le]
        exact Real.one_le_rpow (by nlinarith [Real.two_le_pi]) hs.le
      refine (measure_mono (carlesonBox_subset_ball _ _)).trans
        ((hM_eq ▸ hball_le).trans (ENNReal.ofReal_le_ofReal ?_))
      calc M = M * 1 := (mul_one M).symm
        _ ≤ M * ((2 * Real.pi) ^ s * ℓ ^ s) := mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg
        _ = M * (2 * Real.pi) ^ s * ℓ ^ s := by ring
    · push Not at hℓπ
      let a : ℂ := ((1 - ℓ / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp ((θ₀ : ℂ) * Complex.I)
      have ha_pos : 0 < 1 - ℓ / (2 * Real.pi) := by
        have : ℓ / (2 * Real.pi) < 1 / 2 := by
          rw [div_lt_div_iff₀ Real.two_pi_pos zero_lt_two]; linarith
        linarith
      have ha_norm : ‖a‖ = 1 - ℓ / (2 * Real.pi) := by
        dsimp [a]; rw [norm_mul, Complex.norm_of_nonneg ha_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have ha_ball : a ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, ha_norm]; linarith [div_pos hℓ0 Real.two_pi_pos]
      have hlow : ∀ z ∈ carlesonBox θ₀ ℓ,
          ENNReal.ofReal (((2 * Real.pi * ℓ)⁻¹) ^ s) ≤
            ENNReal.ofReal (((1 - ‖a‖ ^ 2) / ‖1 - star a * z‖ ^ 2) ^ s) := fun z hz ↦ by
        refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hs.le)
        have hden_pos : 0 < ‖1 - star a * z‖ :=
          norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero (mem_ball_zero_iff.mp ha_ball)
            (mem_ball_zero_iff.mp hz.1).le)
        refine (by field_simp [Real.pi_ne_zero, hℓ0.ne'] :
          (2 * Real.pi * ℓ)⁻¹ = (ℓ / (2 * Real.pi)) / ℓ ^ 2).trans_le
          (div_le_div₀ (one_sub_norm_sq_pos' ha_ball).le
            (by rw [ha_norm]; nlinarith [div_pos hℓ0 Real.two_pi_pos])
            (sq_pos_of_pos hden_pos)
            ((sq_le_sq₀ hden_pos.le hℓ0.le).mpr
              (norm_one_sub_star_mul_le_of_mem_carlesonBox hℓ0 hℓπ hz)))
      have hprod_le : ENNReal.ofReal (((2 * Real.pi * ℓ)⁻¹) ^ s) * μ (carlesonBox θ₀ ℓ) ≤
          ENNReal.ofReal M := by
        rw [← setLIntegral_const]
        refine (setLIntegral_mono' (measurableSet_carlesonBox θ₀ ℓ) hlow).trans
          ((lintegral_mono_set (carlesonBox_subset_ball θ₀ ℓ)).trans (hM_eq ▸ ?_))
        rw [sCarlesonSup_def]
        exact le_biSup (fun b ↦ ∫⁻ z in ball (0 : ℂ) 1,
          ENNReal.ofReal (((1 - ‖b‖ ^ 2) / ‖1 - star b * z‖ ^ 2) ^ s) ∂μ) ha_ball
      have hmul := mul_le_mul_right hprod_le (ENNReal.ofReal ((2 * Real.pi * ℓ) ^ s))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.mul_rpow (by positivity) (by positivity),
        mul_inv_cancel₀ (mul_pos Real.two_pi_pos hℓ0).ne', Real.one_rpow, ENNReal.ofReal_one,
        one_mul, ← ENNReal.ofReal_mul (by positivity),
        Real.mul_rpow Real.two_pi_pos.le hℓ0.le] at hmul
      exact hmul.trans_eq (by congr 1; ring)

/-- Exact identity between `sCarlesonSup` of `seqCarlesonMeasureSq s z` and the supremum over all
disc automorphisms `φ ∈ Aut(𝔻)`. -/
theorem sCarlesonSup_seqCarlesonMeasureSq_eq_iSup_aut {ι : Type*} (s : ℝ) {z : ι → ℂ}
    (hz : ∀ n : ι, z n ∈ ball (0 : ℂ) 1) :
    sCarlesonSup s (seqCarlesonMeasureSq s z) =
      ⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∑' n : ι, ENNReal.ofReal ((1 - ‖φ (z n)‖ ^ 2) ^ s) := by
  rw [sCarlesonSup_seqCarlesonMeasureSq s hz]
  refine le_antisymm (iSup₂_le fun a ha ↦
    le_iSup₂_of_le (Complex.mobiusInvolution a) (isDiskAutomorphism_mobiusInvolution ha) le_rfl)
    (iSup₂_le fun φ hφ ↦ ?_)
  obtain ⟨θ, a, ha, heq⟩ := isDiskAutomorphism_iff_exists_mobiusInvolution.mp hφ
  rw [tsum_congr fun n ↦ by rw [heq (z n) (hz n), norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]]
  exact le_biSup (fun b ↦ ∑' n : ι,
    ENNReal.ofReal ((1 - ‖Complex.mobiusInvolution b (z n)‖ ^ 2) ^ s)) ha

/-- Characterization of `IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)` via the supremum over
`Aut(𝔻)` (`0 < s`). -/
theorem isSCarlesonMeasure_seqCarlesonMeasureSq_iff_iSup_aut {ι : Type*} {s : ℝ} (hs : 0 < s)
    {z : ι → ℂ} (hz : ∀ n : ι, z n ∈ ball (0 : ℂ) 1) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) ↔
      (⨆ (φ : ℂ → ℂ) (_ : IsDiskAutomorphism φ),
        ∑' n : ι, ENNReal.ofReal ((1 - ‖φ (z n)‖ ^ 2) ^ s)) < ⊤ := by
  rw [isSCarlesonMeasure_iff_sCarlesonSup_lt_top hs,
    sCarlesonSup_seqCarlesonMeasureSq_eq_iSup_aut s hz]

/-- Möbius invariance of `IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)` under composition with
any disc automorphism `φ ∈ Aut(𝔻)`. -/
theorem IsSCarlesonMeasure.seqCarlesonMeasureSq_comp_aut {ι : Type*} {s : ℝ} (hs : 0 < s)
    {z : ι → ℂ} (hz : ∀ n : ι, z n ∈ ball (0 : ℂ) 1)
    (hcar : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z))
    {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s (φ ∘ z)) := by
  rw [isSCarlesonMeasure_seqCarlesonMeasureSq_iff_iSup_aut hs (z := φ ∘ z)
    (fun n ↦ hφ.mapsTo (hz n))]
  rw [isSCarlesonMeasure_seqCarlesonMeasureSq_iff_iSup_aut hs hz] at hcar
  exact lt_of_le_of_lt (iSup₂_le fun ψ hψ ↦
    le_iSup₂_of_le (ψ ∘ φ) (hψ.comp hφ) le_rfl) hcar

/-- Exact equivalence of `IsSCarlesonMeasure s (seqCarlesonMeasureSq s ·)` under `φ ∈ Aut(𝔻)`. -/
theorem isSCarlesonMeasure_seqCarlesonMeasureSq_comp_aut_iff {ι : Type*} {s : ℝ} (hs : 0 < s)
    {z : ι → ℂ} (hz : ∀ n : ι, z n ∈ ball (0 : ℂ) 1) {φ : ℂ → ℂ} (hφ : IsDiskAutomorphism φ) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s (φ ∘ z)) ↔
      IsSCarlesonMeasure s (seqCarlesonMeasureSq s z) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.seqCarlesonMeasureSq_comp_aut hs hz hφ⟩
  have hinv := h.seqCarlesonMeasureSq_comp_aut hs (fun n ↦ hφ.mapsTo (hz n)) hφ.invFunOn
  have heq : Function.invFunOn φ (ball (0 : ℂ) 1) ∘ (φ ∘ z) = z :=
    funext fun n ↦ hφ.injOn.leftInvOn_invFunOn (hz n)
  exact (congrArg (fun u ↦ IsSCarlesonMeasure s (seqCarlesonMeasureSq s u)) heq).mp hinv

/-- For `s ≤ 1`, if `seqCarlesonMeasureSq s z` is an $s$-Carleson measure (`z n ∈ 𝔻`), then `z` is
a Blaschke sequence. -/
theorem isBlaschkeSeq_of_isSCarlesonMeasure_seqCarlesonMeasureSq {ι : Type*} {s : ℝ}
    (hs1 : s ≤ 1) {z : ι → ℂ} (hz : ∀ n : ι, z n ∈ ball (0 : ℂ) 1)
    (hcar : IsSCarlesonMeasure s (seqCarlesonMeasureSq s z)) :
    Complex.IsBlaschkeSeq z := by
  have hfin := hcar.1
  rw [seqCarlesonMeasureSq_def, Measure.sum_apply _ measurableSet_ball] at hfin
  have hterm : ∀ n : ι,
      (ENNReal.ofReal ((1 - ‖z n‖ ^ 2) ^ s) • Measure.dirac (z n)) (ball (0 : ℂ) 1) =
        ENNReal.ofReal ((1 - ‖z n‖ ^ 2) ^ s) := fun n ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_ball,
      Set.indicator_of_mem (hz n), Pi.one_apply, mul_one]
  simp_rw [hterm] at hfin
  set M : ℝ := (∑' n : ι, ENNReal.ofReal ((1 - ‖z n‖ ^ 2) ^ s)).toReal
  have hsum_s : Summable (fun n : ι ↦ (1 - ‖z n‖ ^ 2) ^ s) := by
    refine summable_of_sum_le (fun n ↦ Real.rpow_nonneg (one_sub_norm_sq_pos' (hz n)).le s)
      (c := M) fun F ↦ (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp ?_
    rw [ENNReal.ofReal_toReal hfin.ne, ENNReal.ofReal_sum_of_nonneg fun n _ ↦
      Real.rpow_nonneg (one_sub_norm_sq_pos' (hz n)).le s]
    exact CompleteLattice.summable.sum_le_tsum F fun _ _ ↦ bot_le
  refine ⟨hz, Summable.of_nonneg_of_le (fun n ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp (hz n)).le)
    (fun n ↦ ?_) hsum_s⟩
  calc 1 - ‖z n‖ ≤ (1 - ‖z n‖ ^ 2) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; nlinarith [norm_nonneg (z n), mem_ball_zero_iff.mp (hz n)]
    _ ≤ (1 - ‖z n‖ ^ 2) ^ s := Real.rpow_le_rpow_of_exponent_ge (one_sub_norm_sq_pos' (hz n))
        (by nlinarith [sq_nonneg ‖z n‖]) hs1

end SCarlesonCharacterizations

/-! ### 2. Subharmonic Mean Bounds and Shared Growth-Space Infrastructure -/

section SubharmonicAndGrowth

private lemma diskArea_eq_diskAreaMeasure : Complex.diskArea = Complex.diskAreaMeasure := rfl

private lemma diskArea_ae_mem_ball' : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 :=
  diskArea_eq_diskAreaMeasure ▸ Complex.ae_mem_ball_diskAreaMeasure

private lemma measurable_indicator_ball {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [Zero E] {R : ℝ} {g : ℂ → E} (hg : ContinuousOn g (ball (0 : ℂ) R)) :
    Measurable ((ball (0 : ℂ) R).indicator g) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  rw [Set.indicator_preimage]
  have h1 : MeasurableSet (g ⁻¹' V ∩ ball (0 : ℂ) R) := by
    rw [Set.inter_comm]
    exact (hg.isOpen_inter_preimage isOpen_ball hV).measurableSet
  by_cases h0 : (0 : E) ∈ V
  · rw [Set.ite, show ((0 : ℂ → E) ⁻¹' V) = Set.univ from
      Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ h0⟩, Set.sdiff_eq, Set.univ_inter]
    exact h1.union (measurableSet_ball (x := (0 : ℂ)) (ε := R)).compl
  · rw [Set.ite, show ((0 : ℂ → E) ⁻¹' V) = ∅ from
      Set.ext fun _ ↦ ⟨fun h ↦ h0 h, False.elim⟩, Set.empty_sdiff, Set.union_empty]
    exact h1

private lemma radialMean_eq_circleAverage (p : ℝ) (g : ℂ → ℂ) (r : ℝ) :
    Complex.DiskHardySpace.radialMean p g r = Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := by
  rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
  congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap, mul_comm Complex.I]

private lemma norm_rpow_zero_le_circleAverage {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖g 0‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ := by
  have hmono := Complex.DiskHardySpace.radialMean_mono hp hg le_rfl hρ0 hρ1
  rw [radialMean_eq_circleAverage, radialMean_eq_circleAverage,
    show Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 0 = ‖g 0‖ ^ p by simp] at hmono
  exact hmono

/-- Polar decomposition of the normalized disc area integral over `ball 0 r` (`r ≤ 1`) in terms
of radial circle averages. -/
theorem setLIntegral_ball_diskArea_eq_lintegral_circleAverage {r : ℝ} (hr1 : r ≤ 1)
    {F : ℂ → ℝ} (hF_cont : ContinuousOn F (ball (0 : ℂ) 1))
    (hF_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ F z) :
    ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (F z) ∂Complex.diskArea =
      ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal (2 * ρ * Real.circleAverage F 0 ρ) := by
  let G : ℂ → ℝ≥0∞ := (ball (0 : ℂ) r).indicator (fun z ↦ ENNReal.ofReal (F z))
  have hG_meas : Measurable G :=
    measurable_indicator_ball
      (ENNReal.continuous_ofReal.comp_continuousOn (hF_cont.mono (ball_subset_ball hr1)))
  rw [diskArea_eq_diskAreaMeasure, ← lintegral_indicator measurableSet_ball,
    Complex.lintegral_diskAreaMeasure_eq_polar G hG_meas,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hIoo_sub : Ioo (0 : ℝ) r ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hr1
  have hcongr : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal Real.pi⁻¹ *
        (ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-Real.pi) Real.pi, G (circleMap 0 ρ θ)) =
      (Ioo (0 : ℝ) r).indicator
        (fun ρ ↦ ENNReal.ofReal (2 * ρ * Real.circleAverage F 0 ρ)) ρ := by
    intro ρ hρ
    by_cases hρr : ρ < r
    · rw [Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hρ.1, hρr⟩)]
      have hmem_c : ∀ θ : ℝ, circleMap 0 ρ θ ∈ ball (0 : ℂ) r := fun θ ↦ by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ.1]; exact hρr
      simp_rw [show ∀ θ : ℝ, G (circleMap 0 ρ θ) = ENNReal.ofReal (F (circleMap 0 ρ θ)) from
        fun θ ↦ Set.indicator_of_mem (hmem_c θ) _]
      have hcont_θ : Continuous (fun θ : ℝ ↦ F (circleMap 0 ρ θ)) :=
        hF_cont.comp_continuous (continuous_circleMap 0 ρ) fun θ ↦ ball_subset_ball hr1 (hmem_c θ)
      rw [← ofReal_integral_eq_lintegral_ofReal
        (hcont_θ.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun θ _ ↦
          hF_nn _ (ball_subset_ball hr1 (hmem_c θ)))]
      have hIoo_eq : ∫ θ in Ioo (-Real.pi) Real.pi, F (circleMap 0 ρ θ) =
          (2 * Real.pi) * Real.circleAverage F 0 ρ := by
        have hper : Function.Periodic (fun θ : ℝ ↦ F (circleMap 0 ρ θ)) (2 * Real.pi) :=
          fun θ ↦ congrArg F (periodic_circleMap 0 ρ θ)
        have hsh := hper.intervalIntegral_add_eq (-Real.pi) 0
        rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hsh
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), hsh,
          Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
      rw [hIoo_eq, ← ENNReal.ofReal_mul hρ.1.le,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
      congr 1; field_simp [Real.pi_ne_zero]
    · rw [Set.indicator_of_notMem (fun h : ρ ∈ Ioo 0 r ↦ hρr h.2)]
      have hg0 : ∀ θ : ℝ, G (circleMap 0 ρ θ) = 0 := fun θ ↦
        Set.indicator_of_notMem (fun hm : circleMap 0 ρ θ ∈ ball (0 : ℂ) r ↦ hρr <| by
          have hn : ‖circleMap 0 ρ θ‖ < r := by simpa only [mem_ball_zero_iff] using hm
          rwa [norm_circleMap_zero, abs_of_pos hρ.1] at hn) _
      rw [lintegral_congr_ae (Eventually.of_forall fun θ ↦ hg0 θ)]; simp
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hIoo_sub]

/-- **Subharmonic power disc-mean inequality on concentric balls**: for `0 < p`, `0 < r ≤ 1`, and
`g` holomorphic on `Metric.ball (0 : ℂ) 1`,
`ENNReal.ofReal (‖g 0‖ ^ p) ≤ ENNReal.ofReal (1 / r ^ 2) * ∫⁻ z in ball 0 r, ‖g z‖^p dm(z)`. -/
theorem norm_rpow_le_setLIntegral_ball_of_differentiableOn {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r)
    (hr1 : r ≤ 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ENNReal.ofReal (‖g 0‖ ^ p) ≤
      ENNReal.ofReal (1 / r ^ 2) *
        ∫⁻ z in ball (0 : ℂ) r, ENNReal.ofReal (‖g z‖ ^ p) ∂Complex.diskArea := by
  rw [setLIntegral_ball_diskArea_eq_lintegral_circleAverage hr1
    (hg.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le)
    (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
  have hlow : ∀ ρ ∈ Ioo (0 : ℝ) r,
      ENNReal.ofReal (2 * ρ * ‖g 0‖ ^ p) ≤
        ENNReal.ofReal (2 * ρ * Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ) := fun ρ hρ ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (norm_rpow_zero_le_circleAverage hp hg hρ.1.le (hρ.2.trans_le hr1)) (by linarith [hρ.1]))
  have hint_const : ∫⁻ ρ in Ioo (0 : ℝ) r, ENNReal.ofReal (2 * ρ * ‖g 0‖ ^ p) =
      ENNReal.ofReal (r ^ 2 * ‖g 0‖ ^ p) := by
    have hi : IntegrableOn (fun ρ : ℝ ↦ 2 * ρ * ‖g 0‖ ^ p) (Ioo (0 : ℝ) r) volume :=
      (by fun_prop : Continuous fun ρ : ℝ ↦ 2 * ρ * ‖g 0‖ ^ p).continuousOn.integrableOn_Icc
        |>.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hρ ↦
        mul_nonneg (by linarith [hρ.1]) (Real.rpow_nonneg (norm_nonneg _) _)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr0.le,
      show (fun ρ : ℝ ↦ 2 * ρ * ‖g 0‖ ^ p) = fun ρ : ℝ ↦ (2 * ‖g 0‖ ^ p) * ρ from
        funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul, integral_id]
    congr 1; ring
  have hmul := mul_le_mul_right (hint_const ▸ setLIntegral_mono' measurableSet_Ioo hlow)
    (ENNReal.ofReal (1 / r ^ 2))
  rwa [← ENNReal.ofReal_mul (by positivity),
    show 1 / r ^ 2 * (r ^ 2 * ‖g 0‖ ^ p) = ‖g 0‖ ^ p by field_simp [hr0.ne']] at hmul

/-- **Subharmonic power mean inequality on pseudo-hyperbolic disks**: for `0 < p`, `0 < r < 1`,
`b ∈ Metric.ball (0 : ℂ) 1`, and `g` holomorphic on `Metric.ball (0 : ℂ) 1`,
`ENNReal.ofReal (‖g b‖ ^ p) ≤`
`ENNReal.ofReal (((1 + r)^4 / r^2) / (1 - ‖b‖^2)^2) * ∫⁻ z in Δ(b, r), ‖g z‖^p dm(z)`. -/
theorem norm_rpow_le_setLIntegral_pseudoHyperbolicDisk {p r : ℝ} (hp : 0 < p) (hr0 : 0 < r)
    (hr1 : r < 1) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (‖g b‖ ^ p) ≤
      ENNReal.ofReal (((1 + r) ^ 4 / r ^ 2) / (1 - ‖b‖ ^ 2) ^ 2) *
        ∫⁻ z in pseudoHyperbolicDisk b r, ENNReal.ofReal (‖g z‖ ^ p) ∂Complex.diskArea := by
  have hb1 : ‖b‖ < 1 := mem_ball_zero_iff.mp hb
  have hb_pos : 0 < 1 - ‖b‖ ^ 2 := one_sub_norm_sq_pos' hb
  let G : ℂ → ℂ := fun w ↦ g (Complex.mobiusInvolution b w)
  have hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    hg.comp (Complex.differentiableOn_mobiusInvolution hb1)
      (Complex.mapsTo_mobiusInvolution_ball hb)
  have hball := norm_rpow_le_setLIntegral_ball_of_differentiableOn hp hr0 hr1.le hG
  simp only [G, Complex.mobiusInvolution_zero_right] at hball
  have hinj : InjOn (Complex.mobiusInvolution b) (ball (0 : ℂ) r) :=
    (isDiskAutomorphism_mobiusInvolution hb).injOn.mono (ball_subset_ball hr1.le)
  have hdiff : ∀ w ∈ ball (0 : ℂ) r, DifferentiableAt ℂ (Complex.mobiusInvolution b) w :=
    fun w hw ↦ (Complex.differentiableOn_mobiusInvolution hb1).differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball hr1.le hw))
  have hcov : ∫⁻ z in pseudoHyperbolicDisk b r, ENNReal.ofReal (‖g z‖ ^ p) ∂Complex.diskArea =
      ∫⁻ w in ball (0 : ℂ) r,
        ‖deriv (Complex.mobiusInvolution b) w‖ₑ ^ 2 * ENNReal.ofReal (‖G w‖ ^ p)
          ∂Complex.diskArea := by
    have hm_disk : MeasurableSet (pseudoHyperbolicDisk b r) := by
      have hm_mob : Measurable (fun z : ℂ ↦ ‖Complex.mobiusInvolution b z‖) := by
        rw [show (fun z : ℂ ↦ ‖Complex.mobiusInvolution b z‖) =
          fun z ↦ ‖(b - z) / (1 - star b * z)‖ from funext fun _ ↦ by
            rw [Complex.mobiusInvolution_def]]; fun_prop
      simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
      exact measurableSet_ball.inter (measurableSet_lt hm_mob measurable_const)
    rw [Complex.diskArea_def, Measure.restrict_smul, Measure.restrict_smul,
      Measure.restrict_restrict hm_disk,
      Set.inter_eq_left.mpr (pseudoHyperbolicDisk_subset_ball b r),
      Measure.restrict_restrict measurableSet_ball,
      Set.inter_eq_left.mpr (ball_subset_ball hr1.le),
      lintegral_smul_measure, lintegral_smul_measure,
      ← image_mobiusInvolution_ball_eq_pseudoHyperbolicDisk hb hr1.le,
      TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul hdiff measurableSet_ball hinj]
  have hint_cmp : ENNReal.ofReal ((1 - ‖b‖ ^ 2) ^ 2 / (1 + r) ^ 4) *
        ∫⁻ w in ball (0 : ℂ) r, ENNReal.ofReal (‖G w‖ ^ p) ∂Complex.diskArea ≤
      ∫⁻ z in pseudoHyperbolicDisk b r, ENNReal.ofReal (‖g z‖ ^ p) ∂Complex.diskArea := by
    rw [hcov, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw ↦ mul_le_mul_left ?_ _
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hw
    have hden_pos : 0 < ‖1 - star b * w‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero hb1 (mem_ball_zero_iff.mp hw1).le)
    have hden_le : ‖1 - star b * w‖ ≤ 1 + r := by
      have h := norm_sub_le (1 : ℂ) (star b * w); rw [norm_one, norm_mul, norm_star] at h
      nlinarith [norm_nonneg b, norm_nonneg w, mem_ball_zero_iff.mp hw]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_deriv_mobiusInvolution hb hw1,
      div_pow, ← pow_mul]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _)
      (pow_pos hden_pos 4) (pow_le_pow_left₀ hden_pos.le hden_le 4))
  set c : ℝ := (1 - ‖b‖ ^ 2) ^ 2 / (1 + r) ^ 4
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hstep := mul_le_mul_right hint_cmp (ENNReal.ofReal (1 / (r ^ 2 * c)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show 1 / (r ^ 2 * c) * c = 1 / r ^ 2 by field_simp [hr0.ne', hc_pos.ne']] at hstep
  refine hball.trans (hstep.trans_eq ?_)
  congr 2; dsimp [c]; field_simp [hr0.ne', hb_pos.ne', (show 1 + r ≠ 0 by positivity)]

/-- Unified Möbius-weighted energy functional unifying `fSpaceEnergy` (`α = 1`, `g = deriv f`) and
`nSpaceEnergy` (`α = 2`, `g = A`). -/
def weightedMobiusEnergy (α p s : ℝ) (g : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ w ∈ ball (0 : ℂ) 1, ∫⁻ z, ENNReal.ofReal
    (‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α * p - 2) *
      (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) ∂Complex.diskArea

theorem weightedMobiusEnergy_one_deriv (p s : ℝ) (f : ℂ → ℂ) :
    weightedMobiusEnergy 1 p s (deriv f) = fSpaceEnergy p s f := by
  simp [weightedMobiusEnergy, fSpaceEnergy_def]

theorem weightedMobiusEnergy_two (p s : ℝ) (A : ℂ → ℂ) :
    weightedMobiusEnergy 2 p s A = nSpaceEnergy p s A := rfl

theorem rpow_ratio_three_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlo : (1 / 3 : ℝ) * x ≤ y) (hhi : y ≤ 3 * x) (β : ℝ) :
    x ^ β ≤ (3 : ℝ) ^ |β| * y ^ β := by
  rcases le_total 0 β with hβ | hβ
  · have h1 : x ≤ 3 * y := by linarith
    calc x ^ β ≤ (3 * y) ^ β := Real.rpow_le_rpow hx.le h1 hβ
      _ = (3 : ℝ) ^ |β| * y ^ β := by rw [Real.mul_rpow (by norm_num) hy.le, abs_of_nonneg hβ]
  · have h1 : (y / 3) ^ β ≤ (3 : ℝ) ^ |β| * y ^ β := by
      rw [div_eq_mul_inv, Real.mul_rpow hy.le (by norm_num), Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), abs_of_nonpos hβ, mul_comm]
    exact (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hβ).trans h1

private lemma diskGrowthENorm_rpow_le_weightedMobiusEnergy (α : ℝ) {p s : ℝ} (hp : 0 < p)
    (hs : 0 < s) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ENNReal.ofReal (((1 - ‖w‖ ^ 2) ^ α * ‖g w‖) ^ p) ≤
      ENNReal.ofReal (((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) *
        (3 : ℝ) ^ |α * p - 2| * (4 / 3 : ℝ) ^ s) *
        weightedMobiusEnergy α p s g := by
  have hw_pos := one_sub_norm_sq_pos' hw
  have hmean := norm_rpow_le_setLIntegral_pseudoHyperbolicDisk hp (r := 1 / 2)
    (by norm_num) (by norm_num) hg hw
  set C₁ : ℝ := (1 + 1 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2
  set C₂ : ℝ := (3 : ℝ) ^ |α * p - 2| * (4 / 3 : ℝ) ^ s
  have hmul_w : ENNReal.ofReal (((1 - ‖w‖ ^ 2) ^ α * ‖g w‖) ^ p) ≤
      ENNReal.ofReal (C₁ * (1 - ‖w‖ ^ 2) ^ (α * p - 2)) *
        ∫⁻ z in pseudoHyperbolicDisk w (1 / 2), ENNReal.ofReal (‖g z‖ ^ p) ∂Complex.diskArea := by
    have h1 := mul_le_mul_left hmean (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α * p)))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) p), mul_comm (‖g w‖ ^ p),
      Real.rpow_mul hw_pos.le, ← Real.mul_rpow (Real.rpow_nonneg hw_pos.le α) (norm_nonneg _),
      mul_comm (ENNReal.ofReal (C₁ / (1 - ‖w‖ ^ 2) ^ 2)), mul_assoc] at h1
    rw [mul_comm (ENNReal.ofReal (C₁ / (1 - ‖w‖ ^ 2) ^ 2)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hw_pos.le α) p),
      show ((1 - ‖w‖ ^ 2) ^ α) ^ p * (C₁ / (1 - ‖w‖ ^ 2) ^ 2) =
        C₁ * (1 - ‖w‖ ^ 2) ^ (α * p - 2) by
        rw [← Real.rpow_mul hw_pos.le, mul_div_assoc', div_eq_mul_inv,
          ← Real.rpow_natCast (1 - ‖w‖ ^ 2) 2, ← Real.rpow_neg hw_pos.le,
          mul_right_comm ((1 - ‖w‖ ^ 2) ^ (α * p)) C₁, mul_comm _ C₁,
          ← Real.rpow_add hw_pos]
        congr 2] at h1
    exact h1.trans_eq (mul_comm _ _)
  rw [ENNReal.ofReal_mul (by dsimp [C₁]; positivity), mul_assoc,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hmul_w
  refine hmul_w.trans ?_
  have hpt : ∀ z ∈ pseudoHyperbolicDisk w (1 / 2),
      ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α * p - 2)) * ENNReal.ofReal (‖g z‖ ^ p) ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal
          (‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α * p - 2) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) := fun z hz ↦ by
    obtain ⟨hlo, hhi, _, _⟩ := pseudoHyperbolicDisk_radial_bounds hw (by norm_num) hz
    rw [show (1 - (1 / 2 : ℝ)) / (1 + 1 / 2) = 1 / 3 by norm_num] at hlo
    rw [show (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 by norm_num] at hhi
    have hrad := rpow_ratio_three_bound hw_pos (one_sub_norm_sq_pos' hz.1) hlo hhi (α * p - 2)
    have hmob_lt : ‖Complex.mobiusInvolution w z‖ < 1 / 2 :=
      pseudoHyperbolicExpr_eq_norm_mobiusInvolution w z ▸ hz.2
    have hmob_ge : (3 / 4 : ℝ) ^ s ≤ (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s :=
      Real.rpow_le_rpow (by norm_num)
        (by nlinarith [norm_nonneg (Complex.mobiusInvolution w z)]) hs.le
    have h1 : 1 ≤ (4 / 3 : ℝ) ^ s * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s := by
      have hinv : (4 / 3 : ℝ) ^ s * (3 / 4 : ℝ) ^ s = 1 := by
        rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
      nlinarith [show (0 : ℝ) < (4 / 3) ^ s by positivity]
    have hgnn : 0 ≤ ‖g z‖ ^ p := Real.rpow_nonneg (norm_nonneg _) p
    have hznn : 0 ≤ (1 - ‖z‖ ^ 2) ^ (α * p - 2) :=
      Real.rpow_nonneg (one_sub_norm_sq_pos' hz.1).le _
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hw_pos.le _),
      ← ENNReal.ofReal_mul (by dsimp [C₂]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 - ‖w‖ ^ 2) ^ (α * p - 2) * ‖g z‖ ^ p
        = (1 - ‖w‖ ^ 2) ^ (α * p - 2) * ‖g z‖ ^ p * 1 := (mul_one _).symm
      _ ≤ ((3 : ℝ) ^ |α * p - 2| * (1 - ‖z‖ ^ 2) ^ (α * p - 2)) * ‖g z‖ ^ p *
            ((4 / 3 : ℝ) ^ s * (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hrad hgnn) h1 zero_le_one
            (mul_nonneg (mul_nonneg (by positivity) hznn) hgnn)
      _ = C₂ * (‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α * p - 2) *
            (1 - ‖Complex.mobiusInvolution w z‖ ^ 2) ^ s) := by dsimp [C₂]; ring
  have hm_disk : MeasurableSet (pseudoHyperbolicDisk w (1 / 2)) := by
    have hm_mob : Measurable (fun z : ℂ ↦ ‖Complex.mobiusInvolution w z‖) := by
      rw [show (fun z : ℂ ↦ ‖Complex.mobiusInvolution w z‖) =
        fun z ↦ ‖(w - z) / (1 - star w * z)‖ from funext fun _ ↦ by
          rw [Complex.mobiusInvolution_def]]; fun_prop
    simp_rw [pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    exact measurableSet_ball.inter (measurableSet_lt hm_mob measurable_const)
  have hint : ∫⁻ z in pseudoHyperbolicDisk w (1 / 2),
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α * p - 2)) * ENNReal.ofReal (‖g z‖ ^ p)
          ∂Complex.diskArea ≤
      ENNReal.ofReal C₂ * weightedMobiusEnergy α p s g := by
    refine (setLIntegral_mono' hm_disk hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right (setLIntegral_le_lintegral _ _ |>.trans ?_) _
    exact le_biSup (fun b ↦ ∫⁻ z, ENNReal.ofReal
      (‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α * p - 2) *
        (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s) ∂Complex.diskArea) hw
  calc ENNReal.ofReal C₁ * _
      ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * weightedMobiusEnergy α p s g) :=
        mul_le_mul_right hint _
    _ = ENNReal.ofReal (((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) *
          (3 : ℝ) ^ |α * p - 2| * (4 / 3 : ℝ) ^ s) * weightedMobiusEnergy α p s g := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by dsimp [C₁]; positivity)]
        congr 2; dsimp [C₁, C₂]; ring

theorem memDiskGrowthSpace_of_weightedMobiusEnergy_lt_top (α : ℝ) {p s : ℝ} (hp : 0 < p)
    (hs : 0 < s) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hfin : weightedMobiusEnergy α p s g < ⊤) :
    MemDiskGrowthSpace α g ∧
      diskGrowthNorm α g ≤ (((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) *
        (3 : ℝ) ^ |α * p - 2| * (4 / 3 : ℝ) ^ s) ^ (1 / p) *
        (weightedMobiusEnergy α p s g).toReal ^ (1 / p) := by
  set C₀ : ℝ := ((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) * (3 : ℝ) ^ |α * p - 2| * (4 / 3 : ℝ) ^ s
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  set B : ℝ := (C₀ * (weightedMobiusEnergy α p s g).toReal) ^ (1 / p)
  have hpt : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ α * ‖g w‖ ≤ B := fun w hw ↦ by
    have hnn : 0 ≤ (1 - ‖w‖ ^ 2) ^ α * ‖g w‖ :=
      mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos' hw).le α) (norm_nonneg _)
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)
      (diskGrowthENorm_rpow_le_weightedMobiusEnergy α hp hs hg hw)
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn p), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hC₀.le] at hreal
    calc (1 - ‖w‖ ^ 2) ^ α * ‖g w‖
        = (((1 - ‖w‖ ^ 2) ^ α * ‖g w‖) ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul hnn, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ B := Real.rpow_le_rpow (Real.rpow_nonneg hnn p) hreal (by positivity)
  have henorm : diskGrowthENorm α g ≤ ENNReal.ofReal B :=
    iSup₂_le fun w hw ↦ ENNReal.ofReal_le_ofReal (hpt w hw)
  refine ⟨⟨hg, henorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [diskGrowthNorm_def, ← Real.mul_rpow hC₀.le ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq
    (ENNReal.toReal_ofReal (by dsimp [B]; positivity))

theorem weightedMobiusEnergy_mono_le (α : ℝ) {p₁ p₂ s₁ s₂ : ℝ} (hp₁ : 0 < p₁)
    (hp₁₂ : p₁ ≤ p₂) (hs₁₂ : s₁ ≤ s₂) {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖g z‖ ≤ M) :
    weightedMobiusEnergy α p₂ s₂ g ≤
      ENNReal.ofReal (M ^ (p₂ - p₁)) * weightedMobiusEnergy α p₁ s₁ g := by
  have hp₂ : 0 < p₂ := hp₁.trans_le hp₁₂
  rw [weightedMobiusEnergy]; refine iSup₂_le fun a ha ↦ ?_
  calc ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ p₂ * (1 - ‖z‖ ^ 2) ^ (α * p₂ - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s₂) ∂Complex.diskArea
      ≤ ∫⁻ z, ENNReal.ofReal (M ^ (p₂ - p₁)) * ENNReal.ofReal (‖g z‖ ^ p₁ *
          (1 - ‖z‖ ^ 2) ^ (α * p₁ - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s₁)
            ∂Complex.diskArea := by
        refine lintegral_mono_ae (diskArea_ae_mem_ball'.mono fun z hz ↦ ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hz_pos := one_sub_norm_sq_pos' hz
        have hmob_pos := one_sub_norm_sq_pos' (Complex.mapsTo_mobiusInvolution_ball ha hz)
        have hs_cmp : (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s₂ ≤
            (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s₁ :=
          Real.rpow_le_rpow_of_exponent_ge hmob_pos
            (by nlinarith [sq_nonneg ‖Complex.mobiusInvolution a z‖]) hs₁₂
        have hM_pt : ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖) ^ (p₂ - p₁) ≤ M ^ (p₂ - p₁) :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hz_pos.le α) (norm_nonneg _))
            (hbd z hz) (by linarith)
        have hsplit : ‖g z‖ ^ p₂ * (1 - ‖z‖ ^ 2) ^ (α * p₂ - 2) =
            ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖) ^ (p₂ - p₁) *
              (‖g z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (α * p₁ - 2)) := by
          by_cases hg0 : g z = 0
          · simp [hg0, Real.zero_rpow hp₁.ne', Real.zero_rpow hp₂.ne']
          · have hg_pos : 0 < ‖g z‖ := norm_pos_iff.mpr hg0
            rw [Real.mul_rpow (Real.rpow_nonneg hz_pos.le α) hg_pos.le,
              ← Real.rpow_mul hz_pos.le,
              show (1 - ‖z‖ ^ 2) ^ (α * (p₂ - p₁)) * ‖g z‖ ^ (p₂ - p₁) *
                  (‖g z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (α * p₁ - 2)) =
                (‖g z‖ ^ (p₂ - p₁) * ‖g z‖ ^ p₁) *
                  ((1 - ‖z‖ ^ 2) ^ (α * (p₂ - p₁)) * (1 - ‖z‖ ^ 2) ^ (α * p₁ - 2)) by ring,
              ← Real.rpow_add hg_pos, sub_add_cancel, ← Real.rpow_add hz_pos]
            congr 2; ring
        rw [hsplit]
        exact (mul_le_mul (mul_le_mul_of_nonneg_right hM_pt (by positivity)) hs_cmp
          (by positivity) (by positivity)).trans_eq (by ring)
    _ ≤ ENNReal.ofReal (M ^ (p₂ - p₁)) * weightedMobiusEnergy α p₁ s₁ g := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (le_biSup (fun b ↦ ∫⁻ z, ENNReal.ofReal
          (‖g z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (α * p₁ - 2) *
            (1 - ‖Complex.mobiusInvolution b z‖ ^ 2) ^ s₁) ∂Complex.diskArea) ha) _

private lemma lintegral_one_sub_mobiusInvolution_sq_le {s : ℝ} (hs : 1 < s) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea ≤
      ENNReal.ofReal ((s - 1)⁻¹) := by
  have hcov : ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea =
      ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (s - 2)) ∂Complex.diskArea := by
    have hφ := isDiskAutomorphism_mobiusInvolution ha
    rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]; congr 1
    have hc := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun w hw ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hw)) measurableSet_ball hφ.injOn
      (fun z ↦ ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s))
    rw [hφ.bijOn.image_eq] at hc; rw [hc]
    refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    have hw_pos := one_sub_norm_sq_pos' hw
    have hsp := norm_deriv_aut_mul_one_sub_sq hφ hw
    have hd_pos : 0 < ‖deriv (Complex.mobiusInvolution a) w‖ :=
      pos_of_mul_pos_left (hsp.symm ▸ one_sub_norm_sq_pos' (hφ.mapsTo hw)) hw_pos.le
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha) (mem_ball_zero_iff.mp hw).le]
    congr 1; rw [← hsp, Real.mul_rpow hd_pos.le hw_pos.le,
      show ‖deriv (Complex.mobiusInvolution a) w‖ ^ 2 *
          (‖deriv (Complex.mobiusInvolution a) w‖ ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2) ^ (-2 : ℝ) *
            (1 - ‖w‖ ^ 2) ^ s) =
        (‖deriv (Complex.mobiusInvolution a) w‖ ^ (2 : ℝ) *
          ‖deriv (Complex.mobiusInvolution a) w‖ ^ (-2 : ℝ)) *
          ((1 - ‖w‖ ^ 2) ^ (-2 : ℝ) * (1 - ‖w‖ ^ 2) ^ s) by rw [Real.rpow_two]; ring,
      ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, one_mul, ← Real.rpow_add hw_pos]
    congr 1; ring
  rw [hcov]
  have h1 := setLIntegral_ball_diskArea_eq_lintegral_circleAverage le_rfl
    (F := fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (s - 2))
    ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).rpow_const
      fun w hw ↦ Or.inl (one_sub_norm_sq_pos' hw).ne')
    fun w hw ↦ Real.rpow_nonneg (one_sub_norm_sq_pos' hw).le _
  rw [Measure.restrict_eq_self_of_ae_mem diskArea_ae_mem_ball'] at h1
  have hca_simp : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (2 * ρ * Real.circleAverage (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ (s - 2)) 0 ρ) =
        ENNReal.ofReal (2 * ρ * (1 - ρ ^ 2) ^ (s - 2)) := fun ρ hρ ↦ by
    congr 2; rw [Real.circleAverage_def]
    rw [intervalIntegral.integral_congr (μ := volume)
        (f := fun θ ↦ (1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ (s - 2))
        (g := fun _ ↦ (1 - ρ ^ 2) ^ (s - 2)) fun θ _ ↦ by
        dsimp only; rw [norm_circleMap_zero, abs_of_pos hρ.1],
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  rw [h1, setLIntegral_congr_fun measurableSet_Ioo hca_simp]
  let Rseq : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hR_pos : ∀ k, 0 < Rseq k := fun k ↦ by
    dsimp [Rseq]; linarith [show ((k : ℝ) + 2)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by linarith)]
  have hR_lt1 : ∀ k, Rseq k < 1 := fun k ↦ by
    dsimp [Rseq]; linarith [show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
  let hfun : ℝ → ℝ≥0∞ := fun ρ ↦ ENNReal.ofReal (2 * ρ * (1 - ρ ^ 2) ^ (s - 2))
  have hh_meas : Measurable hfun := by fun_prop
  have hiSup_fun : (⨆ k : ℕ, fun ρ ↦ (Ioo (0 : ℝ) (Rseq k)).indicator hfun ρ) =
      (Ioo (0 : ℝ) 1).indicator hfun := by
    ext ρ; rw [iSup_apply]; by_cases hρ : ρ ∈ Ioo (0 : ℝ) 1
    · obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hρ.2)
      have hmem₀ : ρ ∈ Ioo (0 : ℝ) (Rseq k₀) := ⟨hρ.1, by
        dsimp [Rseq]; rw [one_div] at hk₀
        have hk12 : ((k₀ : ℝ) + 2)⁻¹ ≤ ((k₀ : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity : (0 : ℝ) < k₀ + 1) (by linarith)
        linarith⟩
      rw [Set.indicator_of_mem hρ]
      refine le_antisymm (iSup_le fun k ↦ ?_) (le_iSup_of_le k₀ (by simp [hmem₀]))
      by_cases hk : ρ ∈ Ioo (0 : ℝ) (Rseq k) <;> simp [hk]
    · rw [Set.indicator_of_notMem hρ]
      have hall : ∀ k, ρ ∉ Ioo (0 : ℝ) (Rseq k) := fun k hk ↦
        hρ ⟨hk.1, hk.2.trans (hR_lt1 k)⟩
      simp [hall]
  rw [← lintegral_indicator measurableSet_Ioo, ← hiSup_fun]
  have hmono_ind : Monotone (fun k : ℕ ↦ (Ioo (0 : ℝ) (Rseq k)).indicator hfun) :=
    fun j k hjk ρ ↦ Set.indicator_le_indicator_of_subset
      (Ioo_subset_Ioo_right (by dsimp [Rseq]; have : (j : ℝ) ≤ k := Nat.cast_le.mpr hjk; gcongr))
      (fun _ ↦ bot_le) ρ
  have hsup_eq := lintegral_iSup (μ := volume)
    (fun k ↦ hh_meas.indicator measurableSet_Ioo) hmono_ind
  rw [show (∫⁻ a, (⨆ k : ℕ, (Ioo (0 : ℝ) (Rseq k)).indicator hfun) a) =
    ∫⁻ a, ⨆ k : ℕ, (Ioo (0 : ℝ) (Rseq k)).indicator hfun a from
    lintegral_congr fun a ↦ by rw [iSup_apply], hsup_eq]
  refine iSup_le fun k ↦ ?_
  rw [lintegral_indicator measurableSet_Ioo]
  have hcont_R : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ (s - 2))
      (Icc (0 : ℝ) (Rseq k)) :=
    (continuous_const.mul continuous_id).continuousOn.mul
      ((continuousOn_const.sub (continuous_pow 2).continuousOn).rpow_const fun ρ hρ ↦
        Or.inl (by
          change 1 - ρ ^ 2 ≠ 0
          have h0 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1 k]
          exact h0.ne'))
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_R.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
        have : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1 k]
        exact mul_nonneg (by linarith [hρ.1]) (Real.rpow_nonneg this.le _)),
    ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (hR_pos k).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : ∀ ρ ∈ uIcc (0 : ℝ) (Rseq k),
      HasDerivAt (fun x : ℝ ↦ -(s - 1)⁻¹ * (1 - x ^ 2) ^ (s - 1))
        (2 * ρ * (1 - ρ ^ 2) ^ (s - 2)) ρ := fun ρ hρ ↦ by
    rw [uIcc_of_le (hR_pos k).le] at hρ
    have h1x : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1 k]
    have hp2 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * ρ)) ρ := by
      simpa using (hasDerivAt_pow 2 ρ).const_sub 1
    refine ((hp2.rpow_const (Or.inl h1x.ne')).const_mul (-(s - 1)⁻¹)).congr_deriv ?_
    rw [show s - 1 - 1 = s - 2 by ring]; field_simp [(sub_pos.mpr hs).ne']
  have hc2 : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ * (1 - ρ ^ 2) ^ (s - 2))
      (uIcc (0 : ℝ) (Rseq k)) := by rwa [uIcc_of_le (hR_pos k).le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable]
  simp only [sq, zero_mul, sub_zero, Real.one_rpow, mul_one]
  have h1R2_pos : 0 < 1 - Rseq k * Rseq k := by nlinarith [hR_pos k, hR_lt1 k]
  have hrp_pos := Real.rpow_pos_of_pos h1R2_pos (s - 1)
  calc -(s - 1)⁻¹ * (1 - Rseq k * Rseq k) ^ (s - 1) - -(s - 1)⁻¹
      = (s - 1)⁻¹ * (1 - (1 - Rseq k * Rseq k) ^ (s - 1)) := by ring
    _ ≤ (s - 1)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr (sub_pos.mpr hs).le)
    _ = (s - 1)⁻¹ := mul_one _

theorem weightedMobiusEnergy_le_of_one_lt (α : ℝ) {p s : ℝ} (hp : 0 < p) (hs : 1 < s)
    {g : ℂ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖g z‖ ≤ M) :
    weightedMobiusEnergy α p s g ≤ ENNReal.ofReal (M ^ p * (s - 1)⁻¹) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hM p), weightedMobiusEnergy]
  refine iSup₂_le fun a ha ↦ ?_
  calc ∫⁻ z, ENNReal.ofReal (‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α * p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea
      ≤ ENNReal.ofReal (M ^ p) * ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ (-2 : ℝ) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae (diskArea_ae_mem_ball'.mono fun z hz ↦ ?_)
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hM p)]; refine ENNReal.ofReal_le_ofReal ?_
        have hz_pos := one_sub_norm_sq_pos' hz
        have hmob_pos := one_sub_norm_sq_pos' (Complex.mapsTo_mobiusInvolution_ball ha hz)
        have hM_pt : ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖) ^ p ≤ M ^ p :=
          Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hz_pos.le α) (norm_nonneg _))
            (hbd z hz) hp.le
        have hrew : ‖g z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (α * p - 2) =
            ((1 - ‖z‖ ^ 2) ^ α * ‖g z‖) ^ p * (1 - ‖z‖ ^ 2) ^ (-2 : ℝ) := by
          by_cases hg0 : g z = 0
          · simp [hg0, Real.zero_rpow hp.ne']
          · have hg_pos : 0 < ‖g z‖ := norm_pos_iff.mpr hg0
            rw [Real.mul_rpow (Real.rpow_nonneg hz_pos.le α) hg_pos.le,
              ← Real.rpow_mul hz_pos.le, mul_comm ((1 - ‖z‖ ^ 2) ^ (α * p)), mul_assoc,
              ← Real.rpow_add hz_pos, show α * p + -2 = α * p - 2 by ring]
        rw [hrew, mul_assoc]
        exact mul_le_mul_of_nonneg_right hM_pt
          (mul_nonneg (Real.rpow_nonneg hz_pos.le (-2 : ℝ)) (Real.rpow_nonneg hmob_pos.le s))
    _ ≤ ENNReal.ofReal (M ^ p) * ENNReal.ofReal ((s - 1)⁻¹) :=
        mul_le_mul_right (lintegral_one_sub_mobiusInvolution_sq_le hs ha) _

theorem blochSeminorm_eq_diskGrowthNorm_one_deriv (f : ℂ → ℂ) :
    blochSeminorm f = diskGrowthNorm 1 (deriv f) := by
  simp [blochSeminorm_def, diskGrowthNorm_def, diskGrowthENorm_def]

theorem memBlochSpace_iff_memDiskGrowthSpace_one_deriv {f : ℂ → ℂ} :
    MemBlochSpace f ↔ DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 1 (deriv f) := by
  rw [memBlochSpace_iff, memDiskGrowthSpace_iff]
  refine and_congr_right fun hf ↦ ?_
  have hd : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    (hf.analyticOnNhd isOpen_ball).deriv.differentiableOn
  rw [and_iff_right hd, Complex.satisfiesBlochBound_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun hlt ↦ ⟨diskGrowthNorm 1 (deriv f), fun z hz ↦ ?_⟩⟩
  · refine lt_of_le_of_lt (iSup₂_le fun z hz ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    simpa [Real.rpow_one] using ENNReal.ofReal_le_ofReal (hC z hz)
  · simpa [Real.rpow_one] using (MemDiskGrowthSpace.weighted_norm_le ⟨hd, hlt⟩ hz)

/-- Pointwise Bloch derivative bound `(1 - ‖z‖^2) * ‖deriv f z‖ ≤ blochSeminorm f` on `𝔻`. -/
theorem MemBlochSpace.one_sub_norm_sq_mul_norm_deriv_le {f : ℂ → ℂ} (hf : MemBlochSpace f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ blochSeminorm f := by
  rw [blochSeminorm_eq_diskGrowthNorm_one_deriv]
  have hg := (memBlochSpace_iff_memDiskGrowthSpace_one_deriv.mp hf).2
  simpa [Real.rpow_one] using hg.weighted_norm_le hz

theorem eq_zero_of_lintegral_norm_rpow_mul_one_sub_sq_lt_top {α p : ℝ} (hα : α ≤ -1)
    (hp : 0 < p) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball (0 : ℂ) 1))
    (hfin : ∫⁻ w, ENNReal.ofReal (‖G w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) ∂Complex.diskArea < ⊤) :
    G 0 = 0 := by
  by_contra hne
  set c : ℝ := ‖G 0‖ ^ p
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p
  set M : ℝ := (∫⁻ w, ENNReal.ofReal (‖G w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) ∂Complex.diskArea).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  set δ : ℝ := Real.exp (-(M / c + 1))
  have hδ_pos : 0 < δ := Real.exp_pos _
  have hδ_lt1 : δ < 1 := Real.exp_lt_one_iff.mpr (by linarith [div_nonneg hM_nn hc_pos.le])
  set R : ℝ := √(1 - δ)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by linarith)
  have hR_lt1 : R < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have h1R2 : 1 - R ^ 2 = δ := by dsimp [R]; rw [Real.sq_sqrt (by linarith)]; ring
  have hpolar := setLIntegral_ball_diskArea_eq_lintegral_circleAverage hR_lt1.le
    ((hG.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
      ((continuousOn_const.sub (continuous_norm.pow 2).continuousOn).rpow_const
        fun z hz ↦ Or.inl (one_sub_norm_sq_pos' hz).ne'))
    (fun w hw ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
      (Real.rpow_nonneg (one_sub_norm_sq_pos' hw).le α))
  have hpt : ∀ ρ ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal (c * (2 * ρ / (1 - ρ ^ 2))) ≤
        ENNReal.ofReal (2 * ρ * Real.circleAverage
          (fun w ↦ ‖G w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) 0 ρ) := fun ρ hρ ↦ by
    have hρ1 : ρ < 1 := hρ.2.trans hR_lt1
    have h1ρ2_pos : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1]
    have hca_eq : Real.circleAverage (fun w ↦ ‖G w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α) 0 ρ =
        (1 - ρ ^ 2) ^ α * Real.circleAverage (fun w ↦ ‖G w‖ ^ p) 0 ρ := by
      rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      change (2 * Real.pi)⁻¹ * (‖G (circleMap 0 ρ θ)‖ ^ p * (1 - ‖circleMap 0 ρ θ‖ ^ 2) ^ α) =
        (1 - ρ ^ 2) ^ α * ((2 * Real.pi)⁻¹ * ‖G (circleMap 0 ρ θ)‖ ^ p)
      rw [norm_circleMap_zero, abs_of_pos hρ.1]; ring
    have hrpow_ge : (1 - ρ ^ 2)⁻¹ ≤ (1 - ρ ^ 2) ^ α := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge h1ρ2_pos (by nlinarith [sq_nonneg ρ]) hα
    refine ENNReal.ofReal_le_ofReal ?_; rw [hca_eq, div_eq_mul_inv]
    exact (by ring : c * (2 * ρ * (1 - ρ ^ 2)⁻¹) = 2 * ρ * ((1 - ρ ^ 2)⁻¹ * c)).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul hrpow_ge
        (norm_rpow_zero_le_circleAverage hp hG hρ.1.le hρ1) hc_pos.le
        (Real.rpow_nonneg h1ρ2_pos.le α)) (by linarith [hρ.1]))
  have hint_log : ∫⁻ ρ in Ioo (0 : ℝ) R, ENNReal.ofReal (c * (2 * ρ / (1 - ρ ^ 2))) =
      ENNReal.ofReal (M + c) := by
    have hc_l : ContinuousOn (fun ρ : ℝ ↦ c * (2 * ρ / (1 - ρ ^ 2))) (Icc (0 : ℝ) R) :=
      continuousOn_const.mul ((continuous_const.mul continuous_id).continuousOn.div
        (continuousOn_const.sub (continuous_pow 2).continuousOn) fun ρ hρ ↦ by
          nlinarith [hρ.1, hρ.2, hR_lt1])
    rw [← ofReal_integral_eq_lintegral_ofReal (hc_l.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ ↦ by
          have : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1]
          exact mul_nonneg hc_pos.le (div_nonneg (by linarith [hρ.1]) this.le)),
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR_pos.le,
      intervalIntegral.integral_const_mul]
    have hd : ∀ ρ ∈ uIcc (0 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x ^ 2)) (2 * ρ / (1 - ρ ^ 2)) ρ := fun ρ hρ ↦ by
      rw [uIcc_of_le hR_pos.le] at hρ
      have h1x : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hR_lt1]
      exact (((hasDerivAt_pow 2 ρ).const_sub 1).log h1x.ne').neg.congr_deriv (by ring)
    have hc2 : ContinuousOn (fun ρ : ℝ ↦ 2 * ρ / (1 - ρ ^ 2)) (uIcc (0 : ℝ) R) := by
      rw [uIcc_of_le hR_pos.le]
      exact (continuous_const.mul continuous_id).continuousOn.div
        (continuousOn_const.sub (continuous_pow 2).continuousOn) fun ρ hρ ↦ by
          nlinarith [hρ.1, hρ.2, hR_lt1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc2.intervalIntegrable]
    simp only [zero_pow two_ne_zero, sub_zero, Real.log_one, neg_zero]
    rw [h1R2]; dsimp [δ]; rw [Real.log_exp, neg_neg]; congr 1; field_simp [hc_pos.ne']
  have hle_M : ENNReal.ofReal (M + c) ≤ ENNReal.ofReal M :=
    (hint_log.symm.trans_le (hpolar ▸ setLIntegral_mono' measurableSet_Ioo hpt)).trans
      ((setLIntegral_le_lintegral _ _).trans_eq (ENNReal.ofReal_toReal hfin.ne).symm)
  linarith [(ENNReal.ofReal_le_ofReal_iff hM_nn).mp hle_M]

theorem memDiskGrowthSpace_deriv_of_nonneg {α : ℝ} (hα : 0 ≤ α) {g : ℂ → ℂ}
    (hg : MemDiskGrowthSpace α g) :
    MemDiskGrowthSpace (α + 1) (deriv g) ∧
      diskGrowthNorm (α + 1) (deriv g) ≤ (4 : ℝ) ^ (α + 1) * diskGrowthNorm α g := by
  have hd : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    (hg.1.analyticOnNhd isOpen_ball).deriv.differentiableOn
  set M : ℝ := diskGrowthNorm α g
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hpt : ∀ z ∈ ball (0 : ℂ) 1,
      (1 - ‖z‖ ^ 2) ^ (α + 1) * ‖deriv g z‖ ≤ (4 : ℝ) ^ (α + 1) * M := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    set R : ℝ := (1 - ‖z‖) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith
    have hsub : closedBall z R ⊆ ball (0 : ℂ) 1 := fun w hw ↦ by
      rw [mem_ball_zero_iff]
      have hd_wz : ‖w - z‖ ≤ R := by simpa [dist_eq_norm] using mem_closedBall.mp hw
      have htri := norm_add_le (w - z) z; rw [sub_add_cancel] at htri
      dsimp [R] at hd_wz; linarith
    have hsphere : ∀ w ∈ sphere z R, ‖g w‖ ≤ M / R ^ α := fun w hw ↦ by
      have hw_ball : w ∈ ball (0 : ℂ) 1 := hsub (sphere_subset_closedBall hw)
      have hw_norm : ‖w‖ ≤ ‖z‖ + R := by
        have hd_wz : ‖w - z‖ = R := by simpa [dist_eq_norm] using mem_sphere.mp hw
        have htri := norm_add_le (w - z) z; rw [sub_add_cancel, hd_wz] at htri; linarith
      have hR_le : R ≤ 1 - ‖w‖ ^ 2 := by
        have h1w : R ≤ 1 - ‖w‖ := by dsimp [R] at hw_norm ⊢; linarith
        nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw_ball]
      rw [le_div_iff₀' (Real.rpow_pos_of_pos hR0 α)]
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hR0.le hR_le hα)
        (norm_nonneg _)).trans (hg.weighted_norm_le hw_ball)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0
      ((hg.1.mono hsub).diffContOnCl_ball subset_rfl) hsphere
    have h1z_le : 1 - ‖z‖ ^ 2 ≤ 4 * R := by dsimp [R]; nlinarith [norm_nonneg z]
    calc (1 - ‖z‖ ^ 2) ^ (α + 1) * ‖deriv g z‖
        ≤ (4 * R) ^ (α + 1) * ((M / R ^ α) / R) :=
          mul_le_mul (Real.rpow_le_rpow (one_sub_norm_sq_pos' hz).le h1z_le (by linarith))
            hcauchy (norm_nonneg _) (by positivity)
      _ = (4 : ℝ) ^ (α + 1) * M := by
          rw [Real.mul_rpow (by norm_num) hR0.le, Real.rpow_add_one hR0.ne']
          field_simp [hR0.ne', (Real.rpow_pos_of_pos hR0 α).ne']
  have henorm : diskGrowthENorm (α + 1) (deriv g) ≤ ENNReal.ofReal ((4 : ℝ) ^ (α + 1) * M) :=
    iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt z hz)
  refine ⟨⟨hd, henorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [diskGrowthNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private lemma memDiskGrowthSpace_of_deriv {α : ℝ} (hα : 0 < α) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hd : MemDiskGrowthSpace (α + 1) (deriv g)) :
    MemDiskGrowthSpace α g ∧
      diskGrowthNorm α g ≤ ‖g 0‖ + (2 : ℝ) ^ α / α * diskGrowthNorm (α + 1) (deriv g) := by
  set K : ℝ := diskGrowthNorm (α + 1) (deriv g)
  have hK : 0 ≤ K := ENNReal.toReal_nonneg
  set B : ℝ := ‖g 0‖ + (2 : ℝ) ^ α / α * K
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hpt : ∀ z ∈ ball (0 : ℂ) 1, (1 - ‖z‖ ^ 2) ^ α * ‖g z‖ ≤ B := fun z hz ↦ by
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    by_cases hz0 : z = 0
    · subst hz0; simp only [norm_zero, zero_pow two_ne_zero, sub_zero, Real.one_rpow, one_mul]
      dsimp [B]; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ α / α * K by positivity]
    · set r : ℝ := ‖z‖
      have hr0 : 0 < r := norm_pos_iff.mpr hz0
      have hpath : ∀ t ∈ uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
        rw [uIcc_of_le zero_le_one] at ht
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left hr0.le ht.2).trans_lt hz1
      have hcont_t : ContinuousOn (fun t : ℝ ↦ deriv g ((t : ℂ) * z) * z) (uIcc (0 : ℝ) 1) :=
        (hd.1.continuousOn.comp (Complex.continuous_ofReal.mul continuous_const).continuousOn
          hpath).mul continuousOn_const
      have hftc : ∫ t in (0 : ℝ)..1, deriv g ((t : ℂ) * z) * z = g z - g 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦
          (show HasDerivAt (fun w : ℂ ↦ g (w * z)) (deriv g ((t : ℂ) * z) * z) (t : ℂ) by
            simpa [Function.comp_def] using
              (hg.differentiableAt (isOpen_ball.mem_nhds (hpath t ht))).hasDerivAt.comp (t : ℂ)
                ((hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal)
          hcont_t.intervalIntegrable]; simp
      have h1tr_pos_all : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - t * r := fun t ht ↦
        sub_pos.mpr (by nlinarith [ht.1, ht.2, hz1, hr0])
      have hpow_cont : ContinuousOn (fun t : ℝ ↦ K * (r * (1 - t * r) ^ (-(α + 1))))
          (uIcc (0 : ℝ) 1) := by
        rw [uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (continuousOn_const.mul
          ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
            fun t ht ↦ Or.inl (h1tr_pos_all t ht).ne'))
      have hnorm_sub : ‖g z - g 0‖ ≤ K * (α⁻¹ * (1 - r) ^ (-α)) := by
        calc ‖g z - g 0‖ = ‖∫ t in (0 : ℝ)..1, deriv g ((t : ℂ) * z) * z‖ := by rw [hftc]
          _ ≤ ∫ t in (0 : ℝ)..1, ‖deriv g ((t : ℂ) * z) * z‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
          _ ≤ ∫ t in (0 : ℝ)..1, K * (r * (1 - t * r) ^ (-(α + 1))) := by
              refine intervalIntegral.integral_mono_on zero_le_one hcont_t.norm.intervalIntegrable
                hpow_cont.intervalIntegrable fun t ht ↦ ?_
              have hmem_t : (t : ℂ) * z ∈ ball (0 : ℂ) 1 :=
                hpath t (by rw [uIcc_of_le zero_le_one]; exact ht)
              have hbd_t := hd.weighted_norm_le hmem_t
              rw [norm_mul, Complex.norm_of_nonneg ht.1] at hbd_t
              have h1tr_pos : 0 < 1 - t * r := h1tr_pos_all t ht
              have htr_nn : 0 ≤ t * r := mul_nonneg ht.1 hr0.le
              have htr_lt : t * r < 1 := sub_pos.mp h1tr_pos
              have h1tr_le : 1 - t * r ≤ 1 - (t * r) ^ 2 := by nlinarith
              have hrp_le : (1 - t * r) ^ (α + 1) ≤ (1 - (t * r) ^ 2) ^ (α + 1) :=
                Real.rpow_le_rpow h1tr_pos.le h1tr_le (by linarith)
              rw [norm_mul, show ‖z‖ = r from rfl, Real.rpow_neg h1tr_pos.le]
              have hder : ‖deriv g ((t : ℂ) * z)‖ ≤ K * ((1 - t * r) ^ (α + 1))⁻¹ := by
                rw [mul_comm K, mul_comm (((1 - t * r) ^ (α + 1))⁻¹) K,
                  ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos h1tr_pos (α + 1))]
                have hbd_t' : ‖deriv g ((t : ℂ) * z)‖ * (1 - (t * r) ^ 2) ^ (α + 1) ≤ K := by
                  simpa only [mul_comm] using hbd_t
                exact (mul_le_mul_of_nonneg_left hrp_le (norm_nonneg _)).trans hbd_t'
              exact (mul_le_mul_of_nonneg_right hder hr0.le).trans_eq (by ring)
          _ = K * ∫ t in (0 : ℝ)..1, r * (1 - t * r) ^ (-(α + 1)) :=
              intervalIntegral.integral_const_mul _ _
          _ ≤ K * (α⁻¹ * (1 - r) ^ (-α)) := by
              refine mul_le_mul_of_nonneg_left ?_ hK
              have hd_r : ∀ t ∈ uIcc (0 : ℝ) 1,
                  HasDerivAt (fun x : ℝ ↦ α⁻¹ * (1 - x * r) ^ (-α))
                    (r * (1 - t * r) ^ (-(α + 1))) t := fun t ht ↦ by
                rw [uIcc_of_le zero_le_one] at ht
                have h1tr := h1tr_pos_all t ht
                have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x * r) (-r) t := by
                  simpa using ((hasDerivAt_id t).mul_const r).const_sub 1
                refine ((hlin.rpow_const (Or.inl h1tr.ne')).const_mul α⁻¹).congr_deriv ?_
                rw [show -α - 1 = -(α + 1) by ring]; field_simp [hα.ne']
              have hc_r : ContinuousOn (fun t : ℝ ↦ r * (1 - t * r) ^ (-(α + 1)))
                  (uIcc (0 : ℝ) 1) := by
                rw [uIcc_of_le zero_le_one]
                exact continuousOn_const.mul
                  ((continuousOn_const.sub (continuousOn_id.mul continuousOn_const)).rpow_const
                    fun t ht ↦ Or.inl (h1tr_pos_all t ht).ne')
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_r hc_r.intervalIntegrable]
              simp only [one_mul, zero_mul, sub_zero, Real.one_rpow, mul_one]
              linarith [inv_nonneg.mpr hα.le]
      have h1r2_le1 : (1 - r ^ 2) ^ α ≤ 1 :=
        Real.rpow_le_one (one_sub_norm_sq_pos' hz).le (by nlinarith [sq_nonneg r]) hα.le
      have h1r2_2 : (1 - r ^ 2) ^ α ≤ (2 : ℝ) ^ α * (1 - r) ^ α := by
        rw [← Real.mul_rpow zero_le_two (by linarith)]
        exact Real.rpow_le_rpow (one_sub_norm_sq_pos' hz).le (by nlinarith) hα.le
      have htri : ‖g z‖ ≤ ‖g 0‖ + ‖g z - g 0‖ := by simpa using norm_add_le (g 0) (g z - g 0)
      calc (1 - ‖z‖ ^ 2) ^ α * ‖g z‖
          ≤ (1 - r ^ 2) ^ α * ‖g 0‖ + (1 - r ^ 2) ^ α * (K * (α⁻¹ * (1 - r) ^ (-α))) := by
            have := mul_le_mul_of_nonneg_left (htri.trans (add_le_add_right hnorm_sub ‖g 0‖))
              (Real.rpow_nonneg (one_sub_norm_sq_pos' hz).le α)
            simpa only [r, mul_add] using this
        _ ≤ 1 * ‖g 0‖ + ((2 : ℝ) ^ α * (1 - r) ^ α) * (K * (α⁻¹ * (1 - r) ^ (-α))) :=
            add_le_add (mul_le_mul_of_nonneg_right h1r2_le1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h1r2_2 (by positivity))
        _ = B := by
            have h1r_pos : 0 < 1 - r := sub_pos.mpr hz1
            have hcancel : (1 - r) ^ α * (1 - r) ^ (-α) = 1 := by
              rw [← Real.rpow_add h1r_pos, add_neg_cancel, Real.rpow_zero]
            dsimp [B]; rw [one_mul, div_eq_mul_inv]
            linear_combination (2 : ℝ) ^ α * K * α⁻¹ * hcancel
  have henorm : diskGrowthENorm α g ≤ ENNReal.ofReal B :=
    iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal (hpt z hz)
  refine ⟨⟨hg, henorm.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [diskGrowthNorm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henorm).trans_eq (ENNReal.toReal_ofReal hB)

/-- Derivative shift characterization of growth spaces $H^\infty_\alpha$ (`0 < α`). -/
theorem memDiskGrowthSpace_iff_deriv {α : ℝ} (hα : 0 < α) {g : ℂ → ℂ} :
    MemDiskGrowthSpace α g ↔
      DifferentiableOn ℂ g (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace (α + 1) (deriv g) :=
  ⟨fun hg ↦ ⟨hg.1, (memDiskGrowthSpace_deriv_of_nonneg hα.le hg).1⟩,
    fun ⟨hg, hd⟩ ↦ (memDiskGrowthSpace_of_deriv hα hg hd).1⟩

private lemma differentiableOn_iteratedDeriv_ball {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) :
    ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1)
  | 0 => by simpa [iteratedDeriv_zero] using hf
  | m + 1 => by
      rw [iteratedDeriv_succ]
      exact ((differentiableOn_iteratedDeriv_ball hf m).analyticOnNhd isOpen_ball).deriv
        |>.differentiableOn

/-- Higher-derivative characterization of the Bloch space $\mathcal{B}$ for every positive integer
$n \ge 1$: `MemBlochSpace f` iff `f` is holomorphic on $\mathbb{D}$ and `iteratedDeriv n f` belongs
to $H^\infty_n$. -/
theorem memBlochSpace_iff_memDiskGrowthSpace_iteratedDeriv {n : ℕ} (hn : 0 < n) {f : ℂ → ℂ} :
    MemBlochSpace f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace (n : ℝ) (iteratedDeriv n f) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero =>
    simpa [iteratedDeriv_one] using (memBlochSpace_iff_memDiskGrowthSpace_one_deriv (f := f))
  | succ k ih =>
    rw [ih (Nat.succ_pos k)]
    refine and_congr_right fun hf ↦ ?_
    rw [memDiskGrowthSpace_iff_deriv (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)),
      and_iff_right (differentiableOn_iteratedDeriv_ball hf (k + 1)), ← iteratedDeriv_succ]
    exact Iff.of_eq (by congr 1; push_cast; ring)

/-- Second-derivative characterization of the Bloch space $\mathcal{B}$: `MemBlochSpace f` iff
`f` is holomorphic on $\mathbb{D}$ and `deriv (deriv f)` belongs to $H^\infty_2$. -/
theorem memBlochSpace_iff_memDiskGrowthSpace_two_iteratedDeriv {f : ℂ → ℂ} :
    MemBlochSpace f ↔
      DifferentiableOn ℂ f (ball (0 : ℂ) 1) ∧ MemDiskGrowthSpace 2 (deriv (deriv f)) := by
  simpa [iteratedDeriv_succ, iteratedDeriv_one] using
    (memBlochSpace_iff_memDiskGrowthSpace_iteratedDeriv (n := 2) zero_lt_two (f := f))

/-- Quantitative second-derivative bound `diskGrowthNorm 2 (deriv (deriv f)) ≤ 16 * blochSeminorm f`
for every `f` in the Bloch space $\mathcal{B}$. -/
theorem diskGrowthNorm_two_deriv_deriv_le_blochSeminorm {f : ℂ → ℂ} (hf : MemBlochSpace f) :
    diskGrowthNorm 2 (deriv (deriv f)) ≤ 16 * blochSeminorm f := by
  have hg := (memBlochSpace_iff_memDiskGrowthSpace_one_deriv.mp hf).2
  have hbd := (memDiskGrowthSpace_deriv_of_nonneg zero_le_one hg).2
  rwa [show (1 : ℝ) + 1 = 2 by norm_num, show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num,
    ← blochSeminorm_eq_diskGrowthNorm_one_deriv] at hbd

/-- Equivalence $H^\infty_2 = \mathcal{B}^3$ on $\mathbb{D}$. -/
theorem memDiskGrowthSpace_two_iff_memBlochTypeThree {A : ℂ → ℂ} :
    MemDiskGrowthSpace 2 A ↔ MemBlochTypeThree A := by
  rw [memDiskGrowthSpace_iff_deriv zero_lt_two, show (2 : ℝ) + 1 = 3 by norm_num,
    memBlochTypeThree_iff]
  refine and_congr_right fun hA ↦ ?_
  rw [memDiskGrowthSpace_iff,
    and_iff_right (hA.analyticOnNhd isOpen_ball).deriv.differentiableOn, diskGrowthENorm_def]
  exact Iff.of_eq (congrArg (· < ⊤) (iSup_congr fun z ↦ iSup_congr fun hz ↦ by
    rw [← Real.rpow_natCast ((1 - ‖z‖ ^ 2) : ℝ) 3, Nat.cast_ofNat]))

end SubharmonicAndGrowth

end Papers.arxiv_2208_03706
