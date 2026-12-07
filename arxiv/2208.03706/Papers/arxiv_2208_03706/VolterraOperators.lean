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

public import PaperLib.Analysis.CoronaCauchyBeltrami.FrostmanBlaschke.Dyadic
public import Papers.arxiv_2208_03706.Defs

import PaperLib.Analysis.Complex.AnalyticBesov.SmallBlochBlaschke
import PaperLib.Analysis.Complex.DiskSpace.BMOA
import PaperLib.Analysis.Complex.DiskSpace.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2208_03706.BasicProperties
import Papers.arxiv_2208_03706.BlaschkeFSpace
import Papers.arxiv_2208_03706.InterpolatingBlaschke
import Papers.arxiv_2208_03706.SpaceEmbeddings
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# Volterra-Type and Multiplier Operators from $H^\infty(\mathbb{D})$ to $F(p, p-2, s)$

Boundedness characterizations for the Volterra-type operators $I_g$ and $J_g$ and the multiplier
operator $M_g$ from $H^\infty(\mathbb{D})$ into non-trivial Möbius-invariant spaces
$F(p, p-2, s)$, together with the $s$-Carleson zero-sequence characterization of boundedness of
$J_B$ for Blaschke products $B$, under standard Lean axioms for Guanlong Bao and Fangqin Ye, *"A
Carleson type measure and a family of Möbius invariant function spaces"* (`arXiv:2208.03706v2`).

## Main declarations
- **Seminorm boundedness helpers**: `isBoundedHInftyToFSpace_volterraI_iff_seminorm`,
  `isBoundedHInftyToFSpace_volterraJ_iff_seminorm`, `isBoundedHInftyToFSpace_multOp_iff_seminorm`.
- **Volterra and multiplier characterizations**:
  `isBoundedHInftyToFSpace_volterraI_iff_memDiskHInfty`,
  `isBoundedHInftyToFSpace_volterraI_iff_eqOn_zero`,
  `isBoundedHInftyToFSpace_volterraJ_iff_memFSpace`,
  `isBoundedHInftyToFSpace_multOp_iff_memDiskHInfty`,
  `isBoundedHInftyToFSpace_multOp_iff_eqOn_zero`.
- **Blaschke-symbol Volterra characterization**:
  `isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ`,
  `isSCarlesonMeasure_radial_iff_isBoundedHInftyToFSpace_volterraJ`,
  `isBoundedHInftyToFSpace_volterraJ_dyadicBlaschkeSeq`.

## Source correspondence
`main.tex` (`arXiv:2208.03706v2`), Section 2:
- Theorem 2.1 (`\label{intergral operat}`, lines 205–303):
  `isBoundedHInftyToFSpace_volterraI_iff_memDiskHInfty`,
  `isBoundedHInftyToFSpace_volterraI_iff_eqOn_zero`,
  `isBoundedHInftyToFSpace_volterraJ_iff_memFSpace`,
  `isBoundedHInftyToFSpace_multOp_iff_memDiskHInfty`,
  `isBoundedHInftyToFSpace_multOp_iff_eqOn_zero`.
- Theorem 2.2 (`\label{1main}`, lines 307–316):
  `isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ`,
  `isSCarlesonMeasure_radial_iff_isBoundedHInftyToFSpace_volterraJ`.

## Formalization notes
None.
-/

@[expose] public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2208_03706

/-! ### 1. Seminorm Characterizations and Energy Bounds -/

section SeminormAndHelpers

private lemma diskArea_ae_mem_ball_vo : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma one_sub_norm_sq_pos_vo {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

private lemma memDiskHInfty_const (c : ℂ) : MemDiskHInfty (fun _ ↦ c) :=
  memDiskHInfty_iff_exists_bound.mpr
    ⟨differentiableOn_const c, ‖c‖, norm_nonneg c, fun _ _ ↦ le_rfl⟩

private lemma memDiskHInfty_mobiusInvolution {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    MemDiskHInfty (Complex.mobiusInvolution b) :=
  memDiskHInfty_iff_exists_bound.mpr
    ⟨Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp hb), 1, zero_le_one,
      fun _ hz ↦ (mem_ball_zero_iff.mp (Complex.mapsTo_mobiusInvolution_ball hb hz)).le⟩

private lemma diskHInftyNorm_mobiusInvolution_le_one {b : ℂ} (hb : b ∈ ball (0 : ℂ) 1) :
    diskHInftyNorm (Complex.mobiusInvolution b) ≤ 1 :=
  diskHInftyNorm_le_of_forall zero_le_one fun _ hz ↦
    (mem_ball_zero_iff.mp (Complex.mapsTo_mobiusInvolution_ball hb hz)).le

private lemma fSpaceSeminorm_rpow_eq_toReal {p s : ℝ} (hp : 0 < p) (f : ℂ → ℂ) :
    fSpaceSeminorm p s f ^ p = (fSpaceEnergy p s f).toReal := by
  rw [fSpaceSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one]

private lemma fSpaceEnergy_le_of_seminorm_le {p s C : ℝ} (hp : 0 < p) {f : ℂ → ℂ}
    (hf : fSpaceEnergy p s f < ⊤) (hle : fSpaceSeminorm p s f ≤ C) :
    fSpaceEnergy p s f ≤ ENNReal.ofReal (C ^ p) := by
  rw [← ENNReal.ofReal_toReal hf.ne, ← fSpaceSeminorm_rpow_eq_toReal hp]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (fSpaceSeminorm_nonneg p s f) hle hp.le)

private lemma fSpaceSeminorm_le_of_fSpaceEnergy_le {p s B : ℝ} (hp : 0 < p) (hB : 0 ≤ B)
    {f : ℂ → ℂ} (hle : fSpaceEnergy p s f ≤ ENNReal.ofReal (B ^ p)) :
    fSpaceEnergy p s f < ⊤ ∧ fSpaceSeminorm p s f ≤ B := by
  refine ⟨hle.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have hreal : (fSpaceEnergy p s f).toReal ≤ B ^ p :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (Real.rpow_nonneg hB p))
  calc fSpaceSeminorm p s f
      = (fSpaceEnergy p s f).toReal ^ (1 / p) := fSpaceSeminorm_def p s f
    _ ≤ (B ^ p) ^ (1 / p) := Real.rpow_le_rpow ENNReal.toReal_nonneg hreal (by positivity)
    _ = B := by rw [← Real.rpow_mul hB, mul_one_div_cancel hp.ne', Real.rpow_one]

private lemma fSpaceSeminorm_add_le {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ}
    (hf : MemFSpace p s f) (hg : MemFSpace p s g) :
    fSpaceSeminorm p s (fun z ↦ f z + g z) ≤
      2 * (2 ^ (1 / p)) * (fSpaceSeminorm p s f + fSpaceSeminorm p s g) := by
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hf.2.ne, hg.2.ne⟩))
    (fSpaceEnergy_add_le (s := s) hp hf.1 hg.1)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hf.2.ne hg.2.ne, ← fSpaceSeminorm_rpow_eq_toReal hp f,
    ← fSpaceSeminorm_rpow_eq_toReal hp g] at hreal
  set a := fSpaceSeminorm p s f; set b := fSpaceSeminorm p s g
  have ha := fSpaceSeminorm_nonneg p s f; have hb := fSpaceSeminorm_nonneg p s g
  have hsum : a ^ p + b ^ p ≤ 2 * (a + b) ^ p := by
    linarith [Real.rpow_le_rpow ha (show a ≤ a + b by linarith) hp.le,
      Real.rpow_le_rpow hb (show b ≤ a + b by linarith) hp.le]
  calc fSpaceSeminorm p s (fun z ↦ f z + g z)
      = (fSpaceEnergy p s (fun z ↦ f z + g z)).toReal ^ (1 / p) := fSpaceSeminorm_def p s _
    _ ≤ (2 ^ p * (2 * (a + b) ^ p)) ^ (1 / p) :=
        Real.rpow_le_rpow ENNReal.toReal_nonneg
          (hreal.trans (mul_le_mul_of_nonneg_left hsum (by positivity))) (by positivity)
    _ = 2 * (2 ^ (1 / p)) * (a + b) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow zero_le_two (by positivity),
          ← Real.rpow_mul zero_le_two, mul_one_div_cancel hp.ne', Real.rpow_one,
          ← Real.rpow_mul (add_nonneg ha hb), mul_one_div_cancel hp.ne', Real.rpow_one, mul_assoc]

private lemma fSpaceSeminorm_sub_le {p s : ℝ} (hp : 0 < p) {f g : ℂ → ℂ}
    (hf : MemFSpace p s f) (hg : MemFSpace p s g) :
    fSpaceSeminorm p s (fun z ↦ f z - g z) ≤
      2 * (2 ^ (1 / p)) * (fSpaceSeminorm p s f + fSpaceSeminorm p s g) := by
  have hneg : fSpaceSeminorm p s (fun z ↦ (-1 : ℂ) * g z) = fSpaceSeminorm p s g := by
    rw [fSpaceSeminorm_def, fSpaceEnergy_const_mul hp, norm_neg, norm_one, Real.one_rpow,
      ENNReal.ofReal_one, one_mul, fSpaceSeminorm_def]
  have h := fSpaceSeminorm_add_le hp hf (hg.const_mul hp (-1))
  rw [hneg] at h; simpa [sub_eq_add_neg] using h

/-- Pure seminorm characterization of `IsBoundedHInftyToFSpace p s (volterraI g)`. -/
theorem isBoundedHInftyToFSpace_volterraI_iff_seminorm {p s : ℝ} {g : ℂ → ℂ} :
    IsBoundedHInftyToFSpace p s (volterraI g) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemDiskHInfty f →
        MemFSpace p s (volterraI g f) ∧
          fSpaceSeminorm p s (volterraI g f) ≤ C * diskHInftyNorm f := by
  simp [volterraI_zero]

/-- Pure seminorm characterization of `IsBoundedHInftyToFSpace p s (volterraJ g)`. -/
theorem isBoundedHInftyToFSpace_volterraJ_iff_seminorm {p s : ℝ} {g : ℂ → ℂ} :
    IsBoundedHInftyToFSpace p s (volterraJ g) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemDiskHInfty f →
        MemFSpace p s (volterraJ g f) ∧
          fSpaceSeminorm p s (volterraJ g f) ≤ C * diskHInftyNorm f := by
  simp [volterraJ_zero]

/-- Pure seminorm characterization of `IsBoundedHInftyToFSpace p s (multOp g)`. -/
theorem isBoundedHInftyToFSpace_multOp_iff_seminorm {p s : ℝ} {g : ℂ → ℂ} :
    IsBoundedHInftyToFSpace p s (multOp g) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : ℂ → ℂ, MemDiskHInfty f →
        MemFSpace p s (multOp g f) ∧ fSpaceSeminorm p s (multOp g f) ≤ C * diskHInftyNorm f := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun f hf ↦ ?_⟩
    exact ⟨(h f hf).1, le_trans (le_add_of_nonneg_left (norm_nonneg _)) (h f hf).2⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨‖g 0‖ + C, add_nonneg (norm_nonneg _) hC, fun f hf ↦ ⟨(h f hf).1, ?_⟩⟩
    have h0 : ‖multOp g f 0‖ ≤ ‖g 0‖ * diskHInftyNorm f := by
      rw [multOp_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left (hf.norm_le (mem_ball_self zero_lt_one)) (norm_nonneg _)
    linarith [(h f hf).2]

private lemma fSpaceEnergy_mul_deriv_le {p s : ℝ} (hp : 0 < p) {h u v : ℂ → ℂ}
    (hu : MemDiskHInfty u) (hder : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv h z‖ = ‖u z‖ * ‖deriv v z‖) :
    fSpaceEnergy p s h ≤ ENNReal.ofReal (diskHInftyNorm u ^ p) * fSpaceEnergy p s v := by
  rw [fSpaceEnergy_def, fSpaceEnergy_def, ENNReal.mul_iSup]
  refine iSup_mono fun a ↦ ?_
  rw [ENNReal.mul_iSup]; refine iSup_mono fun ha ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (diskArea_ae_mem_ball_vo.mono fun z hz ↦ ?_)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (diskHInftyNorm_nonneg u) p),
    hder z hz, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw : 0 ≤ (1 - ‖z‖ ^ 2) ^ (p - 2) * (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s :=
    mul_nonneg (Real.rpow_nonneg (one_sub_norm_sq_pos_vo hz).le _)
      (Real.rpow_nonneg (one_sub_norm_sq_pos_vo (Complex.mapsTo_mobiusInvolution_ball ha hz)).le _)
  have hup := Real.rpow_le_rpow (norm_nonneg _) (hu.norm_le hz) hp.le
  calc ‖u z‖ ^ p * ‖deriv v z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s
      = ‖u z‖ ^ p * (‖deriv v z‖ ^ p * ((1 - ‖z‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)) := by ring
    _ ≤ diskHInftyNorm u ^ p * (‖deriv v z‖ ^ p * ((1 - ‖z‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s)) :=
        mul_le_mul_of_nonneg_right hup (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) hw)
    _ = diskHInftyNorm u ^ p * (‖deriv v z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) := by ring

private lemma memDiskHInfty_of_isBoundedHInftyToFSpace_volterraI {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : IsBoundedHInftyToFSpace p s (volterraI g)) :
    MemDiskHInfty g := by
  obtain ⟨C, hC, hCbd⟩ := isBoundedHInftyToFSpace_volterraI_iff_seminorm.mp hbd
  set K : ℝ := (((3 / 2 : ℝ) ^ 4 / (1 / 2 : ℝ) ^ 2) * (3 : ℝ) ^ |p - 2| * (4 / 3 : ℝ) ^ s) ^ (1 / p)
  have hK : 0 < K := by dsimp [K]; positivity
  refine memDiskHInfty_iff_exists_bound.mpr ⟨hg, K * C, mul_nonneg hK.le hC, fun b hb ↦ ?_⟩
  have hmob_H := memDiskHInfty_mobiusInvolution hb
  obtain ⟨hmem, hsem⟩ := hCbd (Complex.mobiusInvolution b) hmob_H
  have hsemC := hsem.trans (mul_le_of_le_one_right hC (diskHInftyNorm_mobiusInvolution_le_one hb))
  have hpt := (memBlochSpace_of_memFSpace hp hs hmem).one_sub_norm_sq_mul_norm_deriv_le hb
  have hbl := blochSeminorm_le_const_mul_fSpaceSeminorm hp hs hmem
  have hsp := norm_deriv_aut_mul_one_sub_sq (isDiskAutomorphism_mobiusInvolution hb) hb
  rw [Complex.mobiusInvolution_self b, norm_zero, zero_pow two_ne_zero, sub_zero] at hsp
  have hgb : (1 - ‖b‖ ^ 2) * ‖deriv (volterraI g (Complex.mobiusInvolution b)) b‖ = ‖g b‖ := by
    rw [deriv_volterraI hg hmob_H.1 hb, norm_mul, ← mul_assoc, mul_comm (1 - ‖b‖ ^ 2), hsp, one_mul]
  rw [hgb] at hpt; exact hpt.trans (hbl.trans (mul_le_mul_of_nonneg_left hsemC hK.le))

end SeminormAndHelpers

/-! ### 2. Rotation Averaging, Pullback by $\sigma_{z_0}$, and Vanishing for $I_g$ -/

section VolterraIVanishing

private lemma isBoundedHInftyToFSpace_volterraI_comp_mobius {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ ball (0 : ℂ) 1)
    (hbd : IsBoundedHInftyToFSpace p s (volterraI g)) :
    IsBoundedHInftyToFSpace p s (volterraI (g ∘ Complex.mobiusInvolution z₀)) := by
  obtain ⟨C, hC, hCbd⟩ := isBoundedHInftyToFSpace_volterraI_iff_seminorm.mp hbd
  refine isBoundedHInftyToFSpace_volterraI_iff_seminorm.mpr ⟨C, hC, fun f hf ↦ ?_⟩
  have hσ_aut := isDiskAutomorphism_mobiusInvolution hz₀
  let f₁ : ℂ → ℂ := f ∘ Complex.mobiusInvolution z₀
  have hf₁ : MemDiskHInfty f₁ := memDiskHInfty_iff_exists_bound.mpr
    ⟨hf.1.comp hσ_aut.1 hσ_aut.mapsTo, diskHInftyNorm f, diskHInftyNorm_nonneg f,
      fun _ hw ↦ hf.norm_le (hσ_aut.mapsTo hw)⟩
  have hf₁_norm : diskHInftyNorm f₁ ≤ diskHInftyNorm f :=
    diskHInftyNorm_le_of_forall (diskHInftyNorm_nonneg f) fun _ hw ↦ hf.norm_le (hσ_aut.mapsTo hw)
  obtain ⟨hmem₁, hsem₁⟩ := hCbd f₁ hf₁
  have hg₁ : DifferentiableOn ℂ (g ∘ Complex.mobiusInvolution z₀) (ball (0 : ℂ) 1) :=
    hg.comp hσ_aut.1 hσ_aut.mapsTo
  have hcomp_eq : ∀ w ∈ ball (0 : ℂ) 1,
      deriv (volterraI (g ∘ Complex.mobiusInvolution z₀) f) w =
        deriv (volterraI g f₁ ∘ Complex.mobiusInvolution z₀) w := fun w hw ↦ by
    have hσw := hσ_aut.mapsTo hw
    have hchain1 := deriv_comp w (hmem₁.1.differentiableAt (isOpen_ball.mem_nhds hσw))
      (hσ_aut.1.differentiableAt (isOpen_ball.mem_nhds hw))
    have hchain2 : deriv f₁ (Complex.mobiusInvolution z₀ w) *
        deriv (Complex.mobiusInvolution z₀) w = deriv f w := by
      have hev : f₁ ∘ Complex.mobiusInvolution z₀ =ᶠ[𝓝 w] f :=
        Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) fun u hu ↦ by
          change f (Complex.mobiusInvolution z₀ (Complex.mobiusInvolution z₀ u)) = f u
          rw [Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp hz₀)
            (mem_ball_zero_iff.mp hu).le]
      rw [← hev.deriv_eq]
      exact (deriv_comp w (hf₁.1.differentiableAt (isOpen_ball.mem_nhds hσw))
        (hσ_aut.1.differentiableAt (isOpen_ball.mem_nhds hw))).symm
    rw [hchain1, deriv_volterraI hg hf₁.1 hσw, deriv_volterraI hg₁ hf.1 hw, Function.comp_apply]
    linear_combination -g (Complex.mobiusInvolution z₀ w) * hchain2
  have hE_eq : fSpaceEnergy p s (volterraI (g ∘ Complex.mobiusInvolution z₀) f) =
      fSpaceEnergy p s (volterraI g f₁) := by
    rw [← fSpaceEnergy_comp_aut hmem₁.1 hσ_aut, fSpaceEnergy_def, fSpaceEnergy_def]
    refine iSup_congr fun a ↦ iSup_congr fun _ ↦ lintegral_congr_ae ?_
    filter_upwards [diskArea_ae_mem_ball_vo] with w hw; rw [hcomp_eq w hw]
  refine ⟨⟨differentiableOn_volterraI hg₁ hf.1, hE_eq ▸ hmem₁.2⟩, ?_⟩
  rw [fSpaceSeminorm_def, hE_eq, ← fSpaceSeminorm_def]
  exact hsem₁.trans (mul_le_mul_of_nonneg_left hf₁_norm hC)

private lemma norm_rpow_zero_le_circleAverage_vo {p : ℝ} (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ‖g 0‖ ^ p ≤ Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 ρ := by
  have hmono := Complex.DiskHardySpace.radialMean_mono hp hg le_rfl hρ0 hρ1
  have hrad : ∀ r : ℝ, Complex.DiskHardySpace.radialMean p g r =
      Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 r := fun r ↦ by
    rw [Complex.DiskHardySpace.radialMean_eq_intervalIntegral, Real.circleAverage_def, smul_eq_mul]
    congr 1; exact intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap, mul_comm Complex.I]
  rw [hrad, hrad, show Real.circleAverage (fun z ↦ ‖g z‖ ^ p) 0 0 = ‖g 0‖ ^ p by simp] at hmono
  exact hmono

private lemma circleAverage_norm_sq_eq_radialL2MeanSq_vo (h : ℂ → ℂ) (ρ : ℝ) :
    Real.circleAverage (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 ρ = Complex.radialL2MeanSq h ρ := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  rw [← AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (fun w : ℂ ↦ ‖h w‖ ^ 2) 0 ρ,
    Complex.radialL2MeanSq_def]
  exact integral_congr_ae (Eventually.of_forall fun θ ↦ by simp [fourier_apply])

private lemma rotation_averaging_lower_bound {p s C : ℝ} (hp : 0 < p) (hC : 0 ≤ C)
    {g B : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hB : MemDiskHInfty B) (hB1 : diskHInftyNorm B ≤ 1)
    (hbd : ∀ f : ℂ → ℂ, MemDiskHInfty f →
      MemFSpace p s (volterraI g f) ∧ fSpaceSeminorm p s (volterraI g f) ≤ C * diskHInftyNorm f) :
    ENNReal.ofReal (‖g 0‖ ^ p) *
        ∫⁻ w, ENNReal.ofReal (‖deriv B w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea ≤
      ENNReal.ofReal (C ^ p) := by
  let rot : ℝ → ℂ → ℂ := fun θ z ↦ B (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z)
  have hrot_norm : ∀ θ : ℝ, ‖Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)‖ = 1 := fun θ ↦
    Complex.norm_exp_ofReal_mul_I (-θ)
  have hrot_ball : ∀ (θ : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z ∈ ball (0 : ℂ) 1 := fun θ _ hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hrot_norm, one_mul]; exact mem_ball_zero_iff.mp hz
  have hrot_mem : ∀ θ : ℝ, MemDiskHInfty (rot θ) := fun θ ↦
    memDiskHInfty_iff_exists_bound.mpr
      ⟨hB.1.comp (differentiableOn_const _ |>.mul differentiableOn_id) fun _ hz ↦ hrot_ball θ hz,
        diskHInftyNorm B, diskHInftyNorm_nonneg B, fun _ hz ↦ hB.norm_le (hrot_ball θ hz)⟩
  have hrot_le1 : ∀ θ : ℝ, diskHInftyNorm (rot θ) ≤ 1 := fun θ ↦
    (diskHInftyNorm_le_of_forall (diskHInftyNorm_nonneg B)
      fun _ hz ↦ hB.norm_le (hrot_ball θ hz)).trans hB1
  have hrot_deriv : ∀ (θ : ℝ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      ‖deriv (rot θ) z‖ = ‖deriv B (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z)‖ :=
    fun θ z hz ↦ by
      have hd : HasDerivAt (rot θ) (deriv B (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) z := by
        change HasDerivAt (B ∘ fun u : ℂ ↦ Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * u) _ z
        exact ((hB.1.differentiableAt (isOpen_ball.mem_nhds (hrot_ball θ hz))).hasDerivAt.comp z
          ((hasDerivAt_id z).const_mul _)).congr_deriv (by ring)
      rw [hd.deriv, norm_mul, hrot_norm, mul_one]
  let gInd : ℂ → ℂ := (ball (0 : ℂ) 1).indicator g
  have hgInd_meas : Measurable gInd := by
    refine measurable_of_isOpen fun V hV ↦ ?_; rw [Set.indicator_preimage]
    have h1 : MeasurableSet (g ⁻¹' V ∩ ball (0 : ℂ) 1) :=
      Set.inter_comm _ _ ▸ (hg.continuousOn.isOpen_inter_preimage isOpen_ball hV).measurableSet
    by_cases h0 : (0 : ℂ) ∈ V
    · rw [Set.ite, show ((0 : ℂ → ℂ) ⁻¹' V) = Set.univ from Set.ext fun _ ↦ ⟨fun _ ↦ trivial,
        fun _ ↦ h0⟩, Set.sdiff_eq, Set.univ_inter]
      exact h1.union (measurableSet_ball (x := (0 : ℂ)) (ε := 1)).compl
    · rw [Set.ite, show ((0 : ℂ → ℂ) ⁻¹' V) = ∅ from Set.ext fun _ ↦ ⟨fun h ↦ h0 h, False.elim⟩,
        Set.empty_sdiff, Set.union_empty]; exact h1
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hbound_θ : ∀ θ : ℝ,
      ∫⁻ w, ENNReal.ofReal
          (‖deriv B w‖ ^ p * ‖gInd (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ ^ p *
            (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea ≤
        ENNReal.ofReal (C ^ p) := fun θ ↦ by
    obtain ⟨hmem, hsem⟩ := hbd (rot θ) (hrot_mem θ)
    have hEn := fSpaceEnergy_le_of_seminorm_le hp hmem.2
      (hsem.trans (mul_le_of_le_one_right hC (hrot_le1 θ)))
    have hcov_le : ∫⁻ z, ENNReal.ofReal
          (‖deriv B (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z)‖ ^ p * ‖g z‖ ^ p *
            (1 - ‖z‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea ≤
        ENNReal.ofReal (C ^ p) := by
      refine le_trans ?_ ((le_biSup (fun a ↦ ∫⁻ z, ENNReal.ofReal
        (‖deriv (volterraI g (rot θ)) z‖ ^ p * (1 - ‖z‖ ^ 2) ^ (p - 2) *
          (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea) h0).trans hEn)
      refine lintegral_mono_ae (diskArea_ae_mem_ball_vo.mono fun z hz ↦ ?_)
      rw [deriv_volterraI hg (hrot_mem θ).1 hz, norm_mul, hrot_deriv θ hz,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.mobiusInvolution_zero_left, norm_neg,
        Real.rpow_add (one_sub_norm_sq_pos_vo hz) (p - 2) s, ← mul_assoc]
    have hφ := isDiskAutomorphism_id.const_mul (Complex.norm_exp_ofReal_mul_I θ)
    have hcov_eq : ∫⁻ w, ENNReal.ofReal
          (‖deriv B w‖ ^ p * ‖gInd (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ ^ p *
            (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea =
        ∫⁻ z, ENNReal.ofReal
          (‖deriv B (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z)‖ ^ p * ‖g z‖ ^ p *
            (1 - ‖z‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea := by
      rw [Complex.diskArea_def, lintegral_smul_measure, lintegral_smul_measure]; congr 1
      have hc := TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
        (fun w hw ↦ hφ.1.differentiableAt (isOpen_ball.mem_nhds hw)) measurableSet_ball hφ.injOn
        (fun z ↦ ENNReal.ofReal
          (‖deriv B (Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) * z)‖ ^ p * ‖g z‖ ^ p *
            (1 - ‖z‖ ^ 2) ^ (p - 2 + s)))
      rw [hφ.bijOn.image_eq] at hc; rw [hc]
      refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
      have hdφ : deriv (fun z : ℂ ↦ Complex.exp ((θ : ℂ) * Complex.I) * id z) w =
          Complex.exp ((θ : ℂ) * Complex.I) := by simp
      have hexp_cancel : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          (Complex.exp ((θ : ℂ) * Complex.I) * w) = w := by
        rw [← mul_assoc, ← Complex.exp_add,
          show ((-θ : ℝ) : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 0 by push_cast; ring,
          Complex.exp_zero, one_mul]
      have hmem_rot : Complex.exp ((θ : ℂ) * Complex.I) * w ∈ ball (0 : ℂ) 1 := by
        simpa using hφ.mapsTo hw
      rw [hdφ, id_eq, ← ofReal_norm, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one, one_pow,
        one_mul, hexp_cancel, show gInd (Complex.exp ((θ : ℂ) * Complex.I) * w) =
          g (Complex.exp ((θ : ℂ) * Complex.I) * w) from Set.indicator_of_mem hmem_rot g,
        norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hcov_eq.trans_le hcov_le
  let Φ : ℝ → ℂ → ℝ≥0∞ := fun θ w ↦ ENNReal.ofReal
    (‖deriv B w‖ ^ p * ‖gInd (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ ^ p *
      (1 - ‖w‖ ^ 2) ^ (p - 2 + s))
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hm1 : Measurable (fun q : ℝ × ℂ ↦ ‖deriv B q.2‖ ^ p) :=
      ((measurable_deriv B).comp measurable_snd).norm.pow_const p
    have hm2 : Measurable (fun q : ℝ × ℂ ↦
        ‖gInd (Complex.exp ((q.1 : ℂ) * Complex.I) * q.2)‖ ^ p) :=
      (hgInd_meas.comp ((Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul measurable_const)).mul
        measurable_snd)).norm.pow_const p
    have hm3 : Measurable (fun q : ℝ × ℂ ↦ (1 - ‖q.2‖ ^ 2) ^ (p - 2 + s)) :=
      (measurable_const.sub (measurable_snd.norm.pow_const 2)).pow_const (p - 2 + s)
    exact ((hm1.mul hm2).mul hm3).ennreal_ofReal
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))
    (ν := Complex.diskArea) hΦ_meas.aemeasurable
  have hθ_low : ∀ w ∈ ball (0 : ℂ) 1,
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖g 0‖ ^ p) *
          ENNReal.ofReal (‖deriv B w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ≤
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Φ θ w := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    set r₀ : ℝ := (1 + ‖w‖) / 2
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith [norm_nonneg w]
    have hr₀_lt1 : r₀ < 1 := by dsimp [r₀]; linarith
    let c : ℂ := w / (r₀ : ℂ)
    have hc_norm : ‖c‖ < 1 := by
      dsimp [c]; rw [norm_div, Complex.norm_of_nonneg hr₀_pos.le, div_lt_one hr₀_pos]
      dsimp [r₀]; linarith
    let hw_fun : ℂ → ℂ := fun u ↦ g (c * u)
    have hhw_diff : DifferentiableOn ℂ hw_fun (ball (0 : ℂ) 1) :=
      hg.comp (differentiableOn_const c |>.mul differentiableOn_id) fun u hu ↦ by
        rw [mem_ball_zero_iff, norm_mul]
        exact (mul_lt_mul'' hc_norm (mem_ball_zero_iff.mp hu) (norm_nonneg _)
          (norm_nonneg _)).trans_le (by norm_num)
    have hmean := norm_rpow_zero_le_circleAverage_vo hp hhw_diff hr₀_pos.le hr₀_lt1
    have hhw_circ : ∀ θ : ℝ, hw_fun (circleMap 0 r₀ θ) =
        g (Complex.exp ((θ : ℂ) * Complex.I) * w) := fun θ ↦ by
      dsimp [hw_fun, c, circleMap]; congr 1
      field_simp [Complex.ofReal_ne_zero.mpr hr₀_pos.ne']; ring
    have hcont_θ : Continuous (fun θ : ℝ ↦ ‖g (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ ^ p) :=
      (hg.continuousOn.comp_continuous (Continuous.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
        continuous_const) fun θ ↦ by
          change Complex.exp ((θ : ℂ) * Complex.I) * w ∈ ball (0 : ℂ) 1
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hw1)
        |>.norm.rpow_const fun _ ↦ Or.inr hp.le
    have hint_g : ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖g 0‖ ^ p) ≤
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (‖g (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ ^ p) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hcont_θ.integrableOn_Ioc
        (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p),
        ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
        ← ENNReal.ofReal_mul Real.two_pi_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show hw_fun 0 = g 0 by simp [hw_fun], Real.circleAverage_def, smul_eq_mul] at hmean
      have hmul := mul_le_mul_of_nonneg_left hmean Real.two_pi_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hmul
      exact hmul.trans_eq (intervalIntegral.integral_congr fun θ _ ↦ by rw [hhw_circ])
    have hpull : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), Φ θ w =
        ENNReal.ofReal (‖deriv B w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) *
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
            ENNReal.ofReal (‖g (Complex.exp ((θ : ℂ) * Complex.I) * w)‖ ^ p) := by
      rw [← lintegral_const_mul _ hcont_θ.measurable.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
      have hmem_θ : Complex.exp ((θ : ℂ) * Complex.I) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]; exact hw1
      dsimp only [Φ]
      rw [show gInd (Complex.exp ((θ : ℂ) * Complex.I) * w) =
          g (Complex.exp ((θ : ℂ) * Complex.I) * w) from Set.indicator_of_mem hmem_θ g,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
          (Real.rpow_nonneg (one_sub_norm_sq_pos_vo hw).le _))]
      congr 1; ring
    rw [hpull, mul_comm (ENNReal.ofReal (‖deriv B w‖ ^ p * _))]
    exact mul_le_mul_left hint_g _
  have hprod_le : ENNReal.ofReal (2 * Real.pi) *
        (ENNReal.ofReal (‖g 0‖ ^ p) *
          ∫⁻ w, ENNReal.ofReal (‖deriv B w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s))
            ∂Complex.diskArea) ≤
      ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (C ^ p) := by
    rw [← mul_assoc, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top)]
    refine (lintegral_mono_ae (diskArea_ae_mem_ball_vo.mono hθ_low)).trans (hswap.symm.trans_le ?_)
    calc ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ w, Φ θ w ∂Complex.diskArea
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (C ^ p) :=
          setLIntegral_mono' measurableSet_Ioc fun θ _ ↦ hbound_θ θ
      _ = ENNReal.ofReal (C ^ p) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (C ^ p) := by
          rw [Real.volume_Ioc, sub_zero, mul_comm]
  have hmul_inv := mul_le_mul_right hprod_le (ENNReal.ofReal (2 * Real.pi)⁻¹)
  have hcancel : ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal (2 * Real.pi) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr Real.two_pi_pos.le),
      inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]
  rw [← mul_assoc, hcancel, one_mul, ← mul_assoc, hcancel, one_mul] at hmul_inv
  exact hmul_inv

private lemma lintegral_inner_zero_at_origin_ge_half {B : ℂ → ℂ}
    (hB : Complex.IsDiskInnerFunction B) (hB0 : B 0 = 0) :
    ENNReal.ofReal (1 / 2) ≤
      ∫⁻ w, ENNReal.ofReal (‖deriv B w‖ ^ 2 * (1 - ‖w‖ ^ 2)) ∂Complex.diskArea := by
  have hrad_le : ∀ r ∈ Set.Ico (0 : ℝ) 1, Complex.radialL2MeanSq B r ≤ 1 := fun r hr ↦ by
    rw [← circleAverage_norm_sq_eq_radialL2MeanSq_vo, Real.circleAverage_def, smul_eq_mul]
    have hcont : Continuous (fun θ : ℝ ↦ ‖B (circleMap 0 r θ)‖ ^ 2) :=
      (hB.1.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]; exact hr.2).norm.pow 2
    have hint := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      (hcont.intervalIntegrable 0 (2 * Real.pi)) intervalIntegrable_const (g := fun _ ↦ (1 : ℝ))
      fun θ _ ↦ by
        have hm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]; exact hr.2
        nlinarith [hB.norm_le_one hm, norm_nonneg (B (circleMap 0 r θ))]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint
    exact (mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr Real.two_pi_pos.le)).trans_eq
      (inv_mul_cancel₀ Real.two_pi_pos.ne')
  have hbdd : BddAbove (Set.range fun r : Set.Ico (0 : ℝ) 1 ↦ Complex.radialL2MeanSq B r.1) :=
    ⟨1, by rintro _ ⟨⟨r, hr⟩, rfl⟩; exact hrad_le r hr⟩
  have hsum := (Complex.bddAbove_radialL2MeanSq_iff_summable_taylor hB.1).mp hbdd
  have hsum_shift : Summable (fun n : ℕ ↦
      ‖iteratedDeriv (n + 1) B 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
    (summable_nat_add_iff 1).mpr hsum
  let rSeq : ℕ → ℝ := fun k ↦ 1 - ((k : ℝ) + 2)⁻¹
  have hr_pos : ∀ k : ℕ, 0 < rSeq k := fun k ↦ by
    dsimp [rSeq]; linarith [show ((k : ℝ) + 2)⁻¹ < 1 from inv_lt_one_of_one_lt₀ (by linarith)]
  have hr_lt1 : ∀ k : ℕ, rSeq k < 1 := fun k ↦ by
    dsimp [rSeq]; linarith [show (0 : ℝ) < ((k : ℝ) + 2)⁻¹ by positivity]
  have hr_tend : Tendsto rSeq atTop (𝓝[<] (1 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hr_lt1⟩
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [rSeq] using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  let μI : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  let _ : IsFiniteMeasure μI := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  have hlim_int : Tendsto (fun k : ℕ ↦
      ∫ θ : ℝ, ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ∂μI)
      atTop (𝓝 (2 * Real.pi)) := by
    have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
        (fun θ : ℝ ↦ ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) μI := fun k ↦
      ((hB.1.continuousOn.comp_continuous (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))) fun θ ↦ by
          change (rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos k).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_lt1 k).norm.pow 2)
          |>.aestronglyMeasurable
    have hbd_k : ∀ k : ℕ, ∀ᵐ θ : ℝ ∂μI,
        ‖‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2‖ ≤ (1 : ℝ) := fun k ↦
      Eventually.of_forall fun (θ : ℝ) ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hm : (rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg (hr_pos k).le,
            Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr_lt1 k
        nlinarith [hB.norm_le_one hm,
          norm_nonneg (B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)))]
    have hae_lim : ∀ᵐ θ : ℝ ∂μI, Tendsto
        (fun k : ℕ ↦ ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) atTop (𝓝 1) :=
      hB.ae_tendsto_norm_one.mono fun θ hθ ↦ by simpa using (hθ.comp hr_tend).pow 2
    have hdom := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      hmeas_k (integrable_const 1) hbd_k hae_lim
    simpa [μI, Real.volume_Ioc, max_eq_left Real.two_pi_pos.le] using hdom
  have htsum_ge : 1 ≤ ∑' n : ℕ,
      ‖iteratedDeriv (n + 1) B 0 / ((n + 1).factorial : ℂ)‖ ^ 2 := by
    set S : ℝ := ∑' n : ℕ, ‖iteratedDeriv (n + 1) B 0 / ((n + 1).factorial : ℂ)‖ ^ 2
    have hle_S : ∀ k : ℕ,
        (2 * Real.pi)⁻¹ *
            ∫ θ : ℝ, ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ∂μI ≤ S :=
      fun k ↦ by
        have hca : (2 * Real.pi)⁻¹ *
            ∫ θ : ℝ, ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ∂μI =
            Complex.radialL2MeanSq B (rSeq k) := by
          rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le,
            show (∫ θ in (0 : ℝ)..(2 * Real.pi),
              ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) =
              ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖B (circleMap 0 (rSeq k) θ)‖ ^ 2 from
              intervalIntegral.integral_congr fun θ _ ↦ by simp [circleMap],
            ← circleAverage_norm_sq_eq_radialL2MeanSq_vo, Real.circleAverage_def, smul_eq_mul]
        have hsum_r : Summable (fun n : ℕ ↦
            ‖iteratedDeriv n B 0 / (n.factorial : ℂ)‖ ^ 2 * rSeq k ^ (2 * n)) :=
          hsum.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (hr_pos k).le _))
            fun m ↦ mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (hr_pos k).le (hr_lt1 k).le)
        rw [hca, Complex.radialL2MeanSq_eq_tsum_taylor hB.1 (hr_pos k).le (hr_lt1 k),
          hsum_r.tsum_eq_zero_add]
        simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, hB0, norm_zero,
          zero_pow two_ne_zero, mul_zero, zero_mul, zero_add]
        exact Summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right (sq_nonneg _)
          (pow_le_one₀ (hr_pos k).le (hr_lt1 k).le)) ((summable_nat_add_iff 1).mpr hsum_r)
          hsum_shift
    have hlim1 : Tendsto (fun k : ℕ ↦
        (2 * Real.pi)⁻¹ *
          ∫ θ : ℝ, ‖B ((rSeq k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ∂μI) atTop (𝓝 1) := by
      have h := hlim_int.const_mul (2 * Real.pi)⁻¹; rwa [inv_mul_cancel₀ Real.two_pi_pos.ne'] at h
    exact le_of_tendsto hlim1 (Eventually.of_forall hle_S)
  rw [lintegral_norm_deriv_sq_mul_one_sub_sq_eq_tsum hB.1]
  calc ENNReal.ofReal (1 / 2)
      ≤ ENNReal.ofReal ((1 / 2 : ℝ) *
          ∑' n : ℕ, ‖iteratedDeriv (n + 1) B 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) *
          ‖iteratedDeriv (n + 1) B 0 / ((n + 1).factorial : ℂ)‖ ^ 2) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          (hsum_shift.mul_left _)]
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (((n + 1 : ℝ) / (n + 2 : ℝ)) *
          ‖iteratedDeriv (n + 1) B 0 / ((n + 1).factorial : ℂ)‖ ^ 2) :=
        tsum_le_tsum fun n ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (by rw [div_le_div_iff₀ zero_lt_two (by positivity)]; linarith) (sq_nonneg _))

private lemma eq_zero_at_origin_of_volterraI_bounded_one {p C : ℝ} (hp0 : 0 < p) (hp2 : p < 2)
    (hC : 0 ≤ C) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∀ f : ℂ → ℂ, MemDiskHInfty f →
      MemFSpace p 1 (volterraI g f) ∧ fSpaceSeminorm p 1 (volterraI g f) ≤ C * diskHInftyNorm f) :
    g 0 = 0 := by
  by_contra hne
  set c₀ : ℝ := ‖g 0‖ ^ p
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  set ε : ℝ := (c₀ / (4 * (C ^ p + 1))) ^ (1 / (2 - p))
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨σ, hσ, _, _, hsem⟩ := Complex.exists_infinite_blaschke_seminorm_le hε_pos
  let B₀ : ℂ → ℂ := Complex.blaschkeSeqMap 1 σ
  have hB₀_prod := isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hσ
  set a₀ : ℂ := σ 0; have ha₀ : a₀ ∈ ball (0 : ℂ) 1 := hσ.1 0
  have ha₀_aut := isDiskAutomorphism_mobiusInvolution ha₀
  let B₁ : ℂ → ℂ := B₀ ∘ Complex.mobiusInvolution a₀
  have hB₁_diff : DifferentiableOn ℂ B₁ (ball (0 : ℂ) 1) :=
    hB₀_prod.isDiskInnerFunction.1.comp ha₀_aut.1 ha₀_aut.mapsTo
  have hB₁_0 : B₁ 0 = 0 := by
    change B₀ (Complex.mobiusInvolution a₀ 0) = 0; rw [Complex.mobiusInvolution_zero_right]
    change (Complex.blaschkeSeqHInfty 1 hσ).1 ⟨a₀, ha₀⟩ = 0
    exact (Complex.coe_blaschkeSeqHInfty_eq_zero_iff 1 hσ ⟨a₀, ha₀⟩).mpr ⟨0, rfl⟩
  have hB₁_bloch : ∀ w ∈ ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) * ‖deriv B₁ w‖ ≤ ε := fun w hw ↦ by
    have hchain := deriv_comp w (hB₀_prod.isDiskInnerFunction.1.differentiableAt
      (isOpen_ball.mem_nhds (ha₀_aut.mapsTo hw)))
      (ha₀_aut.1.differentiableAt (isOpen_ball.mem_nhds hw))
    have hsp := norm_deriv_aut_mul_one_sub_sq ha₀_aut hw
    calc (1 - ‖w‖ ^ 2) * ‖deriv B₁ w‖
        = (‖deriv (Complex.mobiusInvolution a₀) w‖ * (1 - ‖w‖ ^ 2)) *
            ‖deriv B₀ (Complex.mobiusInvolution a₀ w)‖ := by rw [hchain, norm_mul]; ring
      _ = (1 - ‖Complex.mobiusInvolution a₀ w‖ ^ 2) *
            ‖deriv B₀ (Complex.mobiusInvolution a₀ w)‖ := by rw [hsp]
      _ ≤ ε := hsem _ (ha₀_aut.mapsTo hw)
  let τ : ℕ → ℂ := Complex.mobiusInvolution a₀ ∘ σ
  have hτ_bl : Complex.IsBlaschkeSeq τ := by
    have ha1 : ‖a₀‖ < 1 := mem_ball_zero_iff.mp ha₀; have h1a : 0 < 1 - ‖a₀‖ := sub_pos.mpr ha1
    refine ⟨fun k ↦ ha₀_aut.mapsTo (hσ.1 k),
      Summable.of_nonneg_of_le (fun k ↦ sub_nonneg.mpr
        (mem_ball_zero_iff.mp (ha₀_aut.mapsTo (hσ.1 k))).le) (fun k ↦ ?_)
        (hσ.2.mul_left (2 / (1 - ‖a₀‖) ^ 2))⟩
    have hden : 1 - ‖a₀‖ ≤ ‖1 - star a₀ * σ k‖ := by
      have h1 := norm_sub_norm_le (1 : ℂ) (star a₀ * σ k); rw [norm_one, norm_mul, norm_star] at h1
      nlinarith [norm_nonneg a₀, norm_nonneg (σ k), mem_ball_zero_iff.mp (hσ.1 k)]
    have hτk1 : ‖τ k‖ < 1 := mem_ball_zero_iff.mp (ha₀_aut.mapsTo (hσ.1 k))
    calc 1 - ‖τ k‖ ≤ 1 - ‖τ k‖ ^ 2 := by nlinarith [norm_nonneg (τ k)]
      _ = (1 - ‖a₀‖ ^ 2) * (1 - ‖σ k‖ ^ 2) / ‖1 - star a₀ * σ k‖ ^ 2 :=
          one_sub_norm_mobiusInvolution_sq ha₀ (hσ.1 k)
      _ ≤ (1 * (2 * (1 - ‖σ k‖))) / (1 - ‖a₀‖) ^ 2 :=
          div_le_div₀ (by nlinarith [mem_ball_zero_iff.mp (hσ.1 k)])
            (mul_le_mul (by nlinarith [sq_nonneg ‖a₀‖])
              (by nlinarith [norm_nonneg (σ k), mem_ball_zero_iff.mp (hσ.1 k)])
              (one_sub_norm_sq_pos_vo (hσ.1 k)).le zero_le_one)
            (sq_pos_of_pos h1a) (pow_le_pow_left₀ h1a.le hden 2)
      _ = 2 / (1 - ‖a₀‖) ^ 2 * (1 - ‖σ k‖) := by ring
  have hnorm_eq : ∀ w ∈ ball (0 : ℂ) 1, ‖B₁ w‖ = ‖Complex.blaschkeSeqMap 1 τ w‖ := fun w hw ↦ by
    have hn1 : Tendsto (fun s : Finset ℕ ↦ ∏ k ∈ s,
        ‖Complex.normalizedBlaschkeFactor (σ k) (Complex.mobiusInvolution a₀ w)‖) atTop
        (𝓝 ‖B₁ w‖) := by
      have h := (continuous_norm.tendsto _).comp
        (Complex.multipliable_normalizedBlaschkeFactor hσ (ha₀_aut.mapsTo hw)).hasProd
      simpa [B₁, B₀, Complex.blaschkeSeqMap_def, Function.comp_def] using h
    have hn2 : Tendsto (fun s : Finset ℕ ↦ ∏ k ∈ s, ‖Complex.normalizedBlaschkeFactor (τ k) w‖)
        atTop (𝓝 ‖Complex.blaschkeSeqMap 1 τ w‖) := by
      have h := (continuous_norm.tendsto _).comp
        (Complex.multipliable_normalizedBlaschkeFactor hτ_bl hw).hasProd
      simpa [Complex.blaschkeSeqMap_def, Function.comp_def] using h
    have hterm : ∀ k : ℕ,
        ‖Complex.normalizedBlaschkeFactor (σ k) (Complex.mobiusInvolution a₀ w)‖ =
          ‖Complex.normalizedBlaschkeFactor (τ k) w‖ := fun k ↦ by
      rw [Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
        Complex.norm_normalizedBlaschkeFactor_eq_pseudoHyperbolicExpr,
        ← pseudoHyperbolicExpr_aut_eq ha₀_aut (ha₀_aut.mapsTo hw) (hσ.1 k),
        Complex.mobiusInvolution_involutive (mem_ball_zero_iff.mp ha₀)
          (mem_ball_zero_iff.mp hw).le]; rfl
    simp_rw [hterm] at hn1; exact tendsto_nhds_unique hn1 hn2
  have hBτ_in := (isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hτ_bl).isDiskInnerFunction
  have hB₁_inner : Complex.IsDiskInnerFunction B₁ := by
    refine ⟨hB₁_diff, fun w hw ↦ (hnorm_eq w hw).trans_le (hBτ_in.norm_le_one hw), ?_⟩
    refine hBτ_in.ae_tendsto_norm_one.mono fun θ hθ ↦ hθ.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hm : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]; exact hr.2
    exact (hnorm_eq _ hm).symm
  have hp_int : ENNReal.ofReal (1 / 2) ≤
      ENNReal.ofReal (ε ^ (2 - p)) *
        ∫⁻ w, ENNReal.ofReal (‖deriv B₁ w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 1)) ∂Complex.diskArea := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_inner_zero_at_origin_ge_half hB₁_inner hB₁_0).trans
      (lintegral_mono_ae (diskArea_ae_mem_ball_vo.mono fun w hw ↦ ?_))
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hd0 : deriv B₁ w = 0
    · simp [hd0, Real.zero_rpow hp0.ne']
    · have hd_pos : 0 < ‖deriv B₁ w‖ := norm_pos_iff.mpr hd0
      have hw_pos := one_sub_norm_sq_pos_vo hw
      have hbl_p : ((1 - ‖w‖ ^ 2) * ‖deriv B₁ w‖) ^ (2 - p) ≤ ε ^ (2 - p) :=
        Real.rpow_le_rpow (by positivity) (hB₁_bloch w hw) h2p.le
      calc ‖deriv B₁ w‖ ^ 2 * (1 - ‖w‖ ^ 2)
          = ((1 - ‖w‖ ^ 2) * ‖deriv B₁ w‖) ^ (2 - p) *
              (‖deriv B₁ w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 1)) := by
            rw [Real.mul_rpow hw_pos.le hd_pos.le, mul_mul_mul_comm,
              mul_comm ((1 - ‖w‖ ^ 2) ^ (2 - p)), mul_mul_mul_comm, ← Real.rpow_add hd_pos,
              ← Real.rpow_add hw_pos, show p + (2 - p) = (2 : ℝ) by ring,
              show 2 - p + (p - 1) = (1 : ℝ) by ring, Real.rpow_two, Real.rpow_one]
        _ ≤ ε ^ (2 - p) * (‖deriv B₁ w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 1)) :=
            mul_le_mul_of_nonneg_right hbl_p (by positivity)
  have hB₁_H : MemDiskHInfty B₁ := memDiskHInfty_iff_exists_bound.mpr
    ⟨hB₁_diff, 1, zero_le_one, fun _ hw ↦ hB₁_inner.norm_le_one hw⟩
  have hB₁_n1 : diskHInftyNorm B₁ ≤ 1 :=
    diskHInftyNorm_le_of_forall zero_le_one fun _ hw ↦ hB₁_inner.norm_le_one hw
  have hrot := rotation_averaging_lower_bound (s := 1) hp0 hC hg hB₁_H hB₁_n1 hbd
  rw [show p - 2 + 1 = p - 1 by ring] at hrot
  have hcomb : ENNReal.ofReal (c₀ * (1 / 2)) ≤ ENNReal.ofReal (ε ^ (2 - p) * C ^ p) := by
    rw [ENNReal.ofReal_mul hc₀_pos.le, ENNReal.ofReal_mul (Real.rpow_nonneg hε_pos.le _)]
    calc ENNReal.ofReal c₀ * ENNReal.ofReal (1 / 2)
        ≤ ENNReal.ofReal c₀ * (ENNReal.ofReal (ε ^ (2 - p)) *
            ∫⁻ w, ENNReal.ofReal (‖deriv B₁ w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 1))
              ∂Complex.diskArea) := mul_le_mul_right hp_int _
      _ = ENNReal.ofReal (ε ^ (2 - p)) * (ENNReal.ofReal c₀ *
            ∫⁻ w, ENNReal.ofReal (‖deriv B₁ w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 1))
              ∂Complex.diskArea) := by ring
      _ ≤ ENNReal.ofReal (ε ^ (2 - p)) * ENNReal.ofReal (C ^ p) := mul_le_mul_right hrot _
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hε_pow : ε ^ (2 - p) = c₀ / (4 * (C ^ p + 1)) := by
    dsimp [ε]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2p.ne', Real.rpow_one]
  rw [hε_pow] at hreal
  have hCp_nn : 0 ≤ C ^ p := Real.rpow_nonneg hC p
  have hlt : c₀ / (4 * (C ^ p + 1)) * C ^ p ≤ c₀ / 4 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  linarith

private lemma exp_neg_two_mul_le_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    Real.exp (-2 * t) ≤ 1 - t := by
  have h1t : 0 < 1 - t := by linarith
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  exact (show 1 ≤ (1 - t) * (2 * t + 1) by nlinarith).trans
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 * t)) h1t.le)

private lemma sum_inv_sq_Ico_le_two (N : ℕ) :
    ∑ n ∈ Finset.Ico 1 N, (1 / (n : ℝ) ^ 2) ≤ 2 := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Ico 1 (m + 1), (1 / (n : ℝ) ^ 2) ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp; norm_num
    | succ j hj ihj =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
      have hstep : 1 / ((j + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, div_sub_div _ _ hj_pos.ne' (by positivity),
          show 1 * ((j : ℝ) + 1) - (j : ℝ) * 1 = 1 by ring,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases N with _ | k
  · simp
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
      linarith [hstrong k (Nat.pos_of_ne_zero hk0)]

private lemma dyadic_arc_blaschke_sep (m : ℕ) :
    let h : ℝ := (2 : ℝ)⁻¹ ^ m / 64
    let b : Fin (2 ^ m) → ℂ := fun j ↦
      ((1 - h : ℝ) : ℂ) * Complex.exp ((((j.1 : ℝ) * (32 * h)) : ℂ) * Complex.I)
    ∀ k : Fin (2 ^ m),
      Real.exp (-(1 / 2 : ℝ)) ≤
        ∏' j : {j : Fin (2 ^ m) // j ≠ k}, TauCeti.pseudoHyperbolicExpr (b k) (b j.1) := by
  intro h b k
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 / 64 := by
    dsimp [h]; linarith [show (2 : ℝ)⁻¹ ^ m ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  set rad : ℝ := 1 - h
  have hrad_half : 1 / 2 ≤ rad := by dsimp [rad]; linarith
  have hrad_lt1 : rad < 1 := by dsimp [rad]; linarith
  have hb_norm : ∀ j : Fin (2 ^ m), ‖b j‖ = rad := fun j ↦ by
    dsimp [b, rad]; rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
    have hexp := Complex.norm_exp_ofReal_mul_I ((j.1 : ℝ) * (32 * h))
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hexp
    rw [hexp, mul_one]
  have hb_ball : ∀ j : Fin (2 ^ m), b j ∈ ball (0 : ℂ) 1 := fun j ↦ by
    rw [mem_ball_zero_iff, hb_norm]; exact hrad_lt1
  rw [tprod_fintype]
  let dNat : Fin (2 ^ m) → ℕ := fun x ↦ if x.1 < k.1 then k.1 - x.1 else x.1 - k.1
  have hfac_ge : ∀ j : {j : Fin (2 ^ m) // j ≠ k},
      Real.exp (-(1 / (8 * (dNat j.1 : ℝ) ^ 2))) ≤
        TauCeti.pseudoHyperbolicExpr (b k) (b j.1) := fun j ↦ by
    have hne_val : j.1.1 ≠ k.1 := fun heq ↦ j.2 (Fin.ext heq)
    have hd_pos : 1 ≤ dNat j.1 ∧ dNat j.1 < 2 ^ m := by dsimp [dNat]; split_ifs <;> omega
    set θk : ℝ := (k.1 : ℝ) * (32 * h); set θj : ℝ := (j.1.1 : ℝ) * (32 * h)
    set φ : ℝ := θj - θk
    have hφ_abs : |φ| = (dNat j.1 : ℝ) * (32 * h) := by
      dsimp [φ, θk, θj, dNat]
      split_ifs with hlt
      · have : (j.1.1 : ℝ) ≤ k.1 := Nat.cast_le.mpr hlt.le
        rw [show (j.1.1 : ℝ) * (32 * h) - (k.1 : ℝ) * (32 * h) =
            -((k.1 : ℝ) - (j.1.1 : ℝ)) * (32 * h) by ring,
          abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_pos (by positivity),
          Nat.cast_sub hlt.le]
      · have hgt : k.1 < j.1.1 := by omega
        have : (k.1 : ℝ) ≤ j.1.1 := Nat.cast_le.mpr hgt.le
        rw [show (j.1.1 : ℝ) * (32 * h) - (k.1 : ℝ) * (32 * h) =
            ((j.1.1 : ℝ) - (k.1 : ℝ)) * (32 * h) by ring,
          abs_mul, abs_of_nonneg (by linarith), abs_of_pos (by positivity),
          Nat.cast_sub hgt.le]
    have hφ_le_half : |φ| ≤ 1 / 2 := by
      rw [hφ_abs]
      have hd_le : (dNat j.1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hd_pos.2.le
      calc (dNat j.1 : ℝ) * (32 * h) ≤ (2 : ℝ) ^ m * (32 * ((2 : ℝ)⁻¹ ^ m / 64)) :=
            mul_le_mul_of_nonneg_right hd_le (by positivity)
        _ = ((2 : ℝ) ^ m * (2 : ℝ)⁻¹ ^ m) * (32 / 64) := by ring
        _ = 1 / 2 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]; norm_num
    have hprod_b : star (b k) * b j.1 =
        ((rad ^ 2 : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      have hbk : b k = (rad : ℂ) * Complex.exp ((θk : ℂ) * Complex.I) := by
        dsimp [b, rad, θk]; push_cast; rfl
      have hbj : b j.1 = (rad : ℂ) * Complex.exp ((θj : ℂ) * Complex.I) := by
        dsimp [b, rad, θj]; push_cast; rfl
      rw [hbk, hbj]
      change (starRingEnd ℂ ((rad : ℂ) * Complex.exp ((θk : ℂ) * Complex.I))) *
        ((rad : ℂ) * Complex.exp ((θj : ℂ) * Complex.I)) = _
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I,
        show (rad : ℂ) * Complex.exp ((θk : ℂ) * -Complex.I) *
            ((rad : ℂ) * Complex.exp ((θj : ℂ) * Complex.I)) =
          (rad : ℂ) * (rad : ℂ) *
            (Complex.exp ((θk : ℂ) * -Complex.I) * Complex.exp ((θj : ℂ) * Complex.I)) by ring,
        ← Complex.exp_add]
      dsimp [φ]; push_cast; ring_nf
    have hnorm_sq : ‖1 - star (b k) * b j.1‖ ^ 2 =
        (1 - rad ^ 2) ^ 2 + 4 * rad ^ 2 * Real.sin (φ / 2) ^ 2 := by
      rw [hprod_b, ← Complex.normSq_eq_norm_sq, Complex.exp_ofReal_mul_I,
        show (1 : ℂ) - ((rad ^ 2 : ℝ) : ℂ) * ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) =
          ((1 - rad ^ 2 * Real.cos φ : ℝ) : ℂ) +
            ((-rad ^ 2 * Real.sin φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.normSq_add_mul_I]
      have hc2 : Real.cos φ = 1 - 2 * Real.sin (φ / 2) ^ 2 := by
        rw [show φ = 2 * (φ / 2) by ring, Real.cos_two_mul', Real.cos_sq']; ring_nf
      linear_combination (rad ^ 2) ^ 2 * Real.cos_sq_add_sin_sq φ + (-2 * rad ^ 2) * hc2
    have hsin_ge : 8 * (dNat j.1 : ℝ) * h ≤ |Real.sin (φ / 2)| := by
      have habs2 : |φ / 2| = |φ| / 2 := by rw [abs_div, abs_of_pos (a := (2 : ℝ)) zero_lt_two]
      have h1 := Real.mul_abs_le_abs_sin (x := φ / 2) (by rw [habs2]; linarith [Real.pi_gt_three])
      have h2 : |φ| / 4 ≤ 2 / Real.pi * |φ / 2| := by
        rw [habs2, show 2 / Real.pi * (|φ| / 2) = |φ| / Real.pi by field_simp [Real.pi_ne_zero]]
        exact div_le_div_of_nonneg_left (abs_nonneg φ) Real.pi_pos Real.pi_lt_four.le
      have h3 : |φ| / 4 = 8 * (dNat j.1 : ℝ) * h := by rw [hφ_abs]; ring
      linarith
    have hden_sq_ge : 64 * (dNat j.1 : ℝ) ^ 2 * h ^ 2 ≤ ‖1 - star (b k) * b j.1‖ ^ 2 := by
      have hsq_sin : (8 * (dNat j.1 : ℝ) * h) ^ 2 ≤ Real.sin (φ / 2) ^ 2 := by
        have h := sq_le_sq₀ (by positivity) (abs_nonneg _) |>.mpr hsin_ge; rwa [sq_abs] at h
      have h4rad : 1 ≤ 4 * rad ^ 2 := by nlinarith
      rw [hnorm_sq]; nlinarith [sq_nonneg (1 - rad ^ 2), sq_nonneg (Real.sin (φ / 2))]
    have hd_cast_pos : (0 : ℝ) < dNat j.1 := Nat.cast_pos.mpr (by linarith [hd_pos.1])
    have h1_rho_sq : 1 - TauCeti.pseudoHyperbolicExpr (b k) (b j.1) ^ 2 ≤
        1 / (16 * (dNat j.1 : ℝ) ^ 2) := by
      rw [pseudoHyperbolicExpr_eq_norm_mobiusInvolution,
        one_sub_norm_mobiusInvolution_sq (hb_ball k) (hb_ball j.1), hb_norm, hb_norm]
      have h1r : 1 - rad ^ 2 ≤ 2 * h := by dsimp [rad]; nlinarith
      calc (1 - rad ^ 2) * (1 - rad ^ 2) / ‖1 - star (b k) * b j.1‖ ^ 2
          ≤ (2 * h * (2 * h)) / (64 * (dNat j.1 : ℝ) ^ 2 * h ^ 2) :=
            div_le_div₀ (by positivity) (mul_le_mul h1r h1r (by nlinarith) (by positivity))
              (by positivity) hden_sq_ge
        _ = 1 / (16 * (dNat j.1 : ℝ) ^ 2) := by field_simp [hh_pos.ne', hd_cast_pos.ne']; ring
    set t : ℝ := 1 - TauCeti.pseudoHyperbolicExpr (b k) (b j.1)
    have ht0 : 0 ≤ t := sub_nonneg.mpr
      (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hb_ball k) (hb_ball j.1)).le
    have ht_le : t ≤ 1 / (16 * (dNat j.1 : ℝ) ^ 2) :=
      (show t ≤ 1 - TauCeti.pseudoHyperbolicExpr (b k) (b j.1) ^ 2 by
        dsimp [t]; nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg (b k) (b j.1)]).trans h1_rho_sq
    have ht_half : t ≤ 1 / 2 := by
      have hd1 : (1 : ℝ) ≤ (dNat j.1 : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ dNat j.1 := Nat.one_le_cast.mpr hd_pos.1; nlinarith
      linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 16)
        (by linarith : (16 : ℝ) ≤ 16 * (dNat j.1 : ℝ) ^ 2)]
    have hexp_arg : -(1 / (8 * (dNat j.1 : ℝ) ^ 2)) ≤ -2 * t := by
      have heq : 2 * (1 / (16 * (dNat j.1 : ℝ) ^ 2)) = 1 / (8 * (dNat j.1 : ℝ) ^ 2) := by ring
      linarith
    calc Real.exp (-(1 / (8 * (dNat j.1 : ℝ) ^ 2)))
        ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr hexp_arg
      _ ≤ 1 - t := exp_neg_two_mul_le_one_sub ht0 ht_half
      _ = TauCeti.pseudoHyperbolicExpr (b k) (b j.1) := by dsimp [t]; ring
  have hsum_le : ∑ j : {j : Fin (2 ^ m) // j ≠ k}, (1 / (8 * (dNat j.1 : ℝ) ^ 2)) ≤ 1 / 2 := by
    let gTerm : ℕ → ℝ := fun n ↦ 1 / (8 * (n : ℝ) ^ 2)
    let S_lt : Finset (Fin (2 ^ m)) := Finset.univ.filter fun x ↦ x.1 < k.1
    let S_gt : Finset (Fin (2 ^ m)) := Finset.univ.filter fun x ↦ k.1 < x.1
    have hdisj : Disjoint S_lt S_gt := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [S_lt, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hsplit : ∑ j : {j : Fin (2 ^ m) // j ≠ k}, gTerm (dNat j.1) =
        ∑ x ∈ S_lt ∪ S_gt, gTerm (dNat x) := by
      refine Finset.sum_bij (fun j _ ↦ j.1) (fun j _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        have : j.1.1 ≠ k.1 := fun heq ↦ j.2 (Fin.ext heq); omega
      · simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        exact ⟨⟨x, fun heq ↦ by subst heq; omega⟩, Finset.mem_univ _, rfl⟩
    have hlt_le : ∑ x ∈ S_lt, gTerm (dNat x) ≤ ∑ n ∈ Finset.Ico 1 (2 ^ m), gTerm n := by
      have hinj : Set.InjOn dNat (S_lt : Set (Fin (2 ^ m))) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        simp only [Finset.mem_coe, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        dsimp [dNat] at heq; split_ifs at heq; exact Fin.ext (by omega)
      rw [← Finset.sum_image (f := gTerm) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
        rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        dsimp [dNat]; split_ifs
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) fun _ _ _ ↦ by dsimp [gTerm]; positivity
    have hgt_le : ∑ x ∈ S_gt, gTerm (dNat x) ≤ ∑ n ∈ Finset.Ico 1 (2 ^ m), gTerm n := by
      have hinj : Set.InjOn dNat (S_gt : Set (Fin (2 ^ m))) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        simp only [Finset.mem_coe, S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
        dsimp [dNat] at heq; split_ifs at heq <;> exact Fin.ext (by omega)
      rw [← Finset.sum_image (f := gTerm) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
        rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
        simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        dsimp [dNat]; split_ifs
        · omega
        · exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩) fun _ _ _ ↦ by dsimp [gTerm]; positivity
    have hIco : ∑ n ∈ Finset.Ico 1 (2 ^ m), gTerm n ≤ 1 / 4 := by
      simp_rw [show ∀ n : ℕ, gTerm n = (1 / 8 : ℝ) * (1 / (n : ℝ) ^ 2) from fun _ ↦ by
        dsimp [gTerm]; ring, ← Finset.mul_sum]
      linarith [sum_inv_sq_Ico_le_two (2 ^ m)]
    change ∑ j : {j : Fin (2 ^ m) // j ≠ k}, gTerm (dNat j.1) ≤ 1 / 2
    rw [hsplit, Finset.sum_union hdisj]; linarith
  calc Real.exp (-(1 / 2 : ℝ))
      ≤ Real.exp (-∑ j : {j : Fin (2 ^ m) // j ≠ k}, (1 / (8 * (dNat j.1 : ℝ) ^ 2))) :=
        Real.exp_le_exp.mpr (neg_le_neg hsum_le)
    _ = ∏ j : {j : Fin (2 ^ m) // j ≠ k}, Real.exp (-(1 / (8 * (dNat j.1 : ℝ) ^ 2))) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ ∏ j : {j : Fin (2 ^ m) // j ≠ k}, TauCeti.pseudoHyperbolicExpr (b k) (b j.1) := by
        exact Finset.prod_le_prod₀ (fun j _ ↦ (Real.exp_pos _).le) (fun j _ ↦ hfac_ge j)

private lemma eq_zero_at_origin_of_volterraI_bounded_lt_one {p s C : ℝ} (hp : 0 < p)
    (hs0 : 0 < s) (hs1 : s < 1) (hC : 0 ≤ C) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hbd : ∀ f : ℂ → ℂ, MemDiskHInfty f →
      MemFSpace p s (volterraI g f) ∧ fSpaceSeminorm p s (volterraI g f) ≤ C * diskHInftyNorm f) :
    g 0 = 0 := by
  by_contra hne
  set c₀ : ℝ := ‖g 0‖ ^ p
  have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (norm_pos_iff.mpr hne) p
  set γ : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hγ0 : 0 < γ := Real.exp_pos _
  have hγ1 : γ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set r₀ : ℝ := γ / 4; have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hr₀_quarter : r₀ < 1 / 4 := by dsimp [r₀]; linarith
  set c₁ : ℝ := γ * (1 - γ) / 8; have hc₁_pos : 0 < c₁ := by dsimp [c₁]; nlinarith
  set K_disk : ℝ :=
    c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (r₀ ^ 2 / (1 + r₀) ^ 4) * ((1 / 64 : ℝ) ^ s)
  have hK_disk : 0 < K_disk := by dsimp [K_disk]; positivity
  have hbase_gt : 1 < (2 : ℝ) ^ (1 - s) := Real.one_lt_rpow one_lt_two (sub_pos.mpr hs1)
  obtain ⟨m, hm_gt⟩ : ∃ m : ℕ, (C ^ p + 1) / (c₀ * K_disk) < ((2 : ℝ) ^ (1 - s)) ^ m :=
    ((tendsto_pow_atTop_atTop_of_one_lt hbase_gt).eventually
      (eventually_gt_atTop ((C ^ p + 1) / (c₀ * K_disk)))).exists
  set h : ℝ := (2 : ℝ)⁻¹ ^ m / 64; have hh_pos : 0 < h := by dsimp [h]; positivity
  have hh_le : h ≤ 1 / 64 := by
    dsimp [h]; linarith [show (2 : ℝ)⁻¹ ^ m ≤ 1 from pow_le_one₀ (by norm_num) (by norm_num)]
  let b : Fin (2 ^ m) → ℂ := fun j ↦
    ((1 - h : ℝ) : ℂ) * Complex.exp ((((j.1 : ℝ) * (32 * h)) : ℂ) * Complex.I)
  have hb_norm : ∀ j : Fin (2 ^ m), ‖b j‖ = 1 - h := fun j ↦ by
    dsimp [b]; rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
    have hexp := Complex.norm_exp_ofReal_mul_I ((j.1 : ℝ) * (32 * h))
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast] at hexp
    rw [hexp, mul_one]
  have hb_ball : ∀ j : Fin (2 ^ m), b j ∈ ball (0 : ℂ) 1 := fun j ↦ by
    rw [mem_ball_zero_iff, hb_norm]; linarith
  have hb_bl : Complex.IsBlaschkeSeq b := ⟨hb_ball, hasSum_fintype _ |>.summable⟩
  let Bm : ℂ → ℂ := Complex.blaschkeSeqMap 1 b
  have hBm_prod := isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hb_bl
  have hb_sep : ∀ k : Fin (2 ^ m),
      γ ≤ ∏' j : {j : Fin (2 ^ m) // j ≠ k}, TauCeti.pseudoHyperbolicExpr (b k) (b j.1) :=
    dyadic_arc_blaschke_sep m
  let Δ : Fin (2 ^ m) → Set ℂ := fun k ↦ pseudoHyperbolicDisk (b k) r₀
  have hΔ_meas : ∀ k : Fin (2 ^ m), MeasurableSet (Δ k) := fun k ↦ by
    have hm_mob : Measurable (fun z : ℂ ↦ ‖Complex.mobiusInvolution (b k) z‖) := by
      rw [show (fun z : ℂ ↦ ‖Complex.mobiusInvolution (b k) z‖) =
        fun z ↦ ‖(b k - z) / (1 - star (b k) * z)‖ from funext fun _ ↦ by
          rw [Complex.mobiusInvolution_def]]; fun_prop
    simp_rw [Δ, pseudoHyperbolicDisk_def, pseudoHyperbolicExpr_eq_norm_mobiusInvolution]
    exact measurableSet_ball.inter (measurableSet_lt hm_mob measurable_const)
  have hΔ_disj : Pairwise (fun k₁ k₂ : Fin (2 ^ m) ↦ Disjoint (Δ k₁) (Δ k₂)) := by
    intro k₁ k₂ hk₁₂
    refine disjoint_pseudoHyperbolicDisk_of_two_mul_le (hb_ball k₁) (hb_ball k₂) ?_
    have hprod := hb_sep k₁; rw [tprod_fintype] at hprod
    have hsingle : ∏ j : {j : Fin (2 ^ m) // j ≠ k₁},
        TauCeti.pseudoHyperbolicExpr (b k₁) (b j.1) ≤
          TauCeti.pseudoHyperbolicExpr (b k₁) (b k₂) :=
      (Finset.prod_le_prod_of_subset_of_le_one₀
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ (⟨k₂, hk₁₂.symm⟩ : {j // j ≠ k₁})))
        (fun _ _ ↦ TauCeti.pseudoHyperbolicExpr_nonneg _ _)
        (fun j _ _ ↦
          (TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hb_ball k₁) (hb_ball j.1)).le)).trans_eq
        (Finset.prod_singleton _ (⟨k₂, hk₁₂.symm⟩ : {j // j ≠ k₁}))
    dsimp [r₀]; linarith
  have hΔ_low : ∀ k : Fin (2 ^ m),
      ENNReal.ofReal (K_disk * ((2 : ℝ)⁻¹ ^ m) ^ s) ≤
        ∫⁻ w in Δ k, ENNReal.ofReal
          (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea := fun k ↦ by
    have hbk_pos := one_sub_norm_sq_pos_vo (hb_ball k)
    have hpt : ∀ w ∈ Δ k,
        ENNReal.ofReal (c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2)) ≤
          ENNReal.ofReal (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) := fun w hw ↦ by
      have hw_pos := one_sub_norm_sq_pos_vo hw.1
      have hder_sq : c₁ ≤ (1 - ‖w‖ ^ 2) * ‖deriv Bm w‖ :=
        (norm_deriv_blaschke_ge_on_pseudoHyperbolicDisk hγ0 hγ1 hBm_prod hb_sep k hw).trans
          (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg w, mem_ball_zero_iff.mp hw.1])
            (norm_nonneg _))
      have hd_pos : 0 < ‖deriv Bm w‖ :=
        pos_of_mul_pos_right (hc₁_pos.trans_le hder_sq) hw_pos.le
      have hp_ge : c₁ ^ p ≤ (1 - ‖w‖ ^ 2) ^ p * ‖deriv Bm w‖ ^ p :=
        (Real.rpow_le_rpow hc₁_pos.le hder_sq hp.le).trans_eq (Real.mul_rpow hw_pos.le hd_pos.le)
      obtain ⟨hlo, hhi, _, _⟩ := pseudoHyperbolicDisk_radial_bounds (hb_ball k) (by linarith) hw
      have hlo3 : (1 / 3 : ℝ) * (1 - ‖b k‖ ^ 2) ≤ 1 - ‖w‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (by rw [div_le_div_iff₀ zero_lt_three (by linarith)]; linarith)
          hbk_pos.le).trans hlo
      have hhi3 : 1 - ‖w‖ ^ 2 ≤ 3 * (1 - ‖b k‖ ^ 2) :=
        hhi.trans (mul_le_mul_of_nonneg_right
          (by rw [div_le_iff₀ (by linarith)]; linarith) hbk_pos.le)
      have hrad' : ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2) ≤ (1 - ‖w‖ ^ 2) ^ (s - 2) :=
        (inv_mul_le_iff₀ (by positivity)).mpr
          (rpow_ratio_three_bound hbk_pos hw_pos hlo3 hhi3 (s - 2))
      refine ENNReal.ofReal_le_ofReal ?_
      refine (by ring : c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2) =
        c₁ ^ p * (((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2))).trans_le
        ((mul_le_mul hp_ge hrad' (by positivity) (by positivity)).trans_eq ?_)
      calc ((1 - ‖w‖ ^ 2) ^ p * ‖deriv Bm w‖ ^ p) * (1 - ‖w‖ ^ 2) ^ (s - 2)
          = ‖deriv Bm w‖ ^ p * ((1 - ‖w‖ ^ 2) ^ p * (1 - ‖w‖ ^ 2) ^ (s - 2)) := by ring
        _ = ‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s) := by
            rw [← Real.rpow_add hw_pos]; congr 2; ring
    have harea := (diskArea_pseudoHyperbolicDisk_bounds (hb_ball k) hr₀_pos.le (by linarith)).1
    have hhs : ((1 / 64 : ℝ) ^ s) * ((2 : ℝ)⁻¹ ^ m) ^ s ≤ (1 - ‖b k‖ ^ 2) ^ s := by
      have h1 : h ^ s ≤ (1 - ‖b k‖ ^ 2) ^ s :=
        Real.rpow_le_rpow hh_pos.le (by rw [hb_norm]; nlinarith) hs0.le
      rwa [show h = (1 / 64 : ℝ) * (2 : ℝ)⁻¹ ^ m by dsimp [h]; ring,
        Real.mul_rpow (by norm_num) (by positivity)] at h1
    calc ENNReal.ofReal (K_disk * ((2 : ℝ)⁻¹ ^ m) ^ s)
        ≤ ENNReal.ofReal (c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2)) *
            ENNReal.ofReal (r₀ ^ 2 * (1 - ‖b k‖ ^ 2) ^ 2 / (1 + r₀) ^ 4) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
          have hcancel : (1 - ‖b k‖ ^ 2) ^ (s - 2) * (1 - ‖b k‖ ^ 2) ^ 2 = (1 - ‖b k‖ ^ 2) ^ s := by
            rw [← Real.rpow_natCast (1 - ‖b k‖ ^ 2) 2, ← Real.rpow_add hbk_pos]
            congr 1; push_cast; ring
          have hexp_eq : c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2) *
              (r₀ ^ 2 * (1 - ‖b k‖ ^ 2) ^ 2 / (1 + r₀) ^ 4) =
              (c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (r₀ ^ 2 / (1 + r₀) ^ 4)) *
                ((1 - ‖b k‖ ^ 2) ^ (s - 2) * (1 - ‖b k‖ ^ 2) ^ 2) := by ring
          rw [hexp_eq, hcancel]; dsimp [K_disk]; rw [mul_assoc (_ * _ * _)]
          exact mul_le_mul_of_nonneg_left hhs (by positivity)
      _ ≤ ENNReal.ofReal (c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2)) *
            Complex.diskArea (Δ k) := mul_le_mul_right harea _
      _ = ∫⁻ _ in Δ k,
            ENNReal.ofReal (c₁ ^ p * ((3 : ℝ) ^ |s - 2|)⁻¹ * (1 - ‖b k‖ ^ 2) ^ (s - 2))
              ∂Complex.diskArea := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ w in Δ k, ENNReal.ofReal
            (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea :=
          setLIntegral_mono' (hΔ_meas k) hpt
  have hsum_low : ENNReal.ofReal (K_disk * ((2 : ℝ) ^ (1 - s)) ^ m) ≤
      ∫⁻ w, ENNReal.ofReal (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s))
        ∂Complex.diskArea := by
    have hunion := lintegral_biUnion_finset (μ := Complex.diskArea) (s := Finset.univ) (t := Δ)
      (fun k₁ _ k₂ _ hk₁₂ ↦ hΔ_disj hk₁₂) (fun k _ ↦ hΔ_meas k)
      (f := fun w ↦ ENNReal.ofReal (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)))
    have hpow_id : (2 : ℝ) ^ m * ((2 : ℝ)⁻¹ ^ m) ^ s = ((2 : ℝ) ^ (1 - s)) ^ m := by
      rw [inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast 2 m,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_neg (by positivity), ← Real.rpow_add two_pos,
        ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) m, ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc ENNReal.ofReal (K_disk * ((2 : ℝ) ^ (1 - s)) ^ m)
        = ∑ _k : Fin (2 ^ m), ENNReal.ofReal (K_disk * ((2 : ℝ)⁻¹ ^ m) ^ s) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
            Nat.cast_ofNat, ← hpow_id]; ring_nf
      _ ≤ ∑ k ∈ Finset.univ, ∫⁻ w in Δ k,
            ENNReal.ofReal (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea :=
          Finset.sum_le_sum fun k _ ↦ hΔ_low k
      _ = ∫⁻ w in ⋃ k ∈ Finset.univ, Δ k,
            ENNReal.ofReal (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s)) ∂Complex.diskArea :=
          hunion.symm
      _ ≤ ∫⁻ w, ENNReal.ofReal (‖deriv Bm w‖ ^ p * (1 - ‖w‖ ^ 2) ^ (p - 2 + s))
            ∂Complex.diskArea := setLIntegral_le_lintegral _ _
  have hBm_H : MemDiskHInfty Bm := memDiskHInfty_iff_exists_bound.mpr
    ⟨hBm_prod.isDiskInnerFunction.1, 1, zero_le_one,
      fun _ hw ↦ hBm_prod.isDiskInnerFunction.norm_le_one hw⟩
  have hBm_n1 : diskHInftyNorm Bm ≤ 1 :=
    diskHInftyNorm_le_of_forall zero_le_one fun _ hw ↦ hBm_prod.isDiskInnerFunction.norm_le_one hw
  have hrot := rotation_averaging_lower_bound hp hC hg hBm_H hBm_n1 hbd
  have hcomb : ENNReal.ofReal (c₀ * (K_disk * ((2 : ℝ) ^ (1 - s)) ^ m)) ≤
      ENNReal.ofReal (C ^ p) := by
    rw [ENNReal.ofReal_mul hc₀_pos.le]; exact (mul_le_mul_right hsum_low _).trans hrot
  have hreal : c₀ * K_disk * ((2 : ℝ) ^ (1 - s)) ^ m ≤ C ^ p := by
    linarith [(ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hC p)).mp hcomb]
  linarith [(div_lt_iff₀' (mul_pos hc₀_pos hK_disk)).mp hm_gt]

end VolterraIVanishing

/-! ### 3. Main Volterra and Multiplier Characterizations -/

section MainVolterraCharacterizations

/-- For $g \in H(\mathbb{D})$, $p > 0$, and either $s > 1$ or $s = 1$ and $p \ge 2$, the companion
Volterra operator $I_g$ is bounded from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$ if and only if
$g \in H^\infty(\mathbb{D})$. -/
theorem isBoundedHInftyToFSpace_volterraI_iff_memDiskHInfty {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hp : 0 < p)
    (h : 1 < s ∨ (s = 1 ∧ 2 ≤ p)) :
    IsBoundedHInftyToFSpace p s (volterraI g) ↔ MemDiskHInfty g := by
  have hs : 0 < s := by rcases h with hs1 | ⟨rfl, _⟩ <;> linarith
  constructor
  · exact memDiskHInfty_of_isBoundedHInftyToFSpace_volterraI hp hs hg
  · intro hg_inf
    obtain ⟨C, hC0, hC⟩ := memFSpace_of_memDiskHInfty hp h
    refine isBoundedHInftyToFSpace_volterraI_iff_seminorm.mpr
      ⟨diskHInftyNorm g * C, mul_nonneg (diskHInftyNorm_nonneg g) hC0.le, fun f hf ↦ ?_⟩
    obtain ⟨hf_mem, hf_sem⟩ := hC f hf
    have hE_f := fSpaceEnergy_le_of_seminorm_le hp hf_mem.2 hf_sem
    have hE_I : fSpaceEnergy p s (volterraI g f) ≤
        ENNReal.ofReal (((diskHInftyNorm g * C) * diskHInftyNorm f) ^ p) := by
      refine (fSpaceEnergy_mul_deriv_le hp hg_inf fun z hz ↦ by
        rw [deriv_volterraI hg hf.1 hz, norm_mul, mul_comm]).trans
        ((mul_le_mul_right hE_f _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (diskHInftyNorm_nonneg g) p),
        ← Real.mul_rpow (diskHInftyNorm_nonneg g)
          (mul_nonneg hC0.le (diskHInftyNorm_nonneg f)), mul_assoc]
    obtain ⟨hfin, hsem⟩ := fSpaceSeminorm_le_of_fSpaceEnergy_le hp
      (mul_nonneg (mul_nonneg (diskHInftyNorm_nonneg g) hC0.le) (diskHInftyNorm_nonneg f)) hE_I
    exact ⟨⟨differentiableOn_volterraI hg hf.1, hfin⟩, hsem⟩

/-- For $g \in H(\mathbb{D})$, $p > 0$, and either $0 < s < 1$ or $s = 1$ and $0 < p < 2$, the
companion Volterra operator $I_g$ is bounded from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$ if
and only if $g$ vanishes identically on $\mathbb{D}$. -/
theorem isBoundedHInftyToFSpace_volterraI_iff_eqOn_zero {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hp : 0 < p)
    (h : (0 < s ∧ s < 1) ∨ (s = 1 ∧ 0 < p ∧ p < 2)) :
    IsBoundedHInftyToFSpace p s (volterraI g) ↔ Set.EqOn g 0 (ball (0 : ℂ) 1) := by
  constructor
  · intro hbd z₀ hz₀
    obtain ⟨C, hC, hCbd⟩ := isBoundedHInftyToFSpace_volterraI_iff_seminorm.mp
      (isBoundedHInftyToFSpace_volterraI_comp_mobius hg hz₀ hbd)
    have hg₀_diff : DifferentiableOn ℂ (g ∘ Complex.mobiusInvolution z₀) (ball (0 : ℂ) 1) :=
      hg.comp (Complex.differentiableOn_mobiusInvolution (mem_ball_zero_iff.mp hz₀))
        (Complex.mapsTo_mobiusInvolution_ball hz₀)
    have h0_eq : (g ∘ Complex.mobiusInvolution z₀) 0 = 0 := by
      rcases h with ⟨hs0, hs1⟩ | ⟨rfl, _, hp2⟩
      · exact eq_zero_at_origin_of_volterraI_bounded_lt_one hp hs0 hs1 hC hg₀_diff hCbd
      · exact eq_zero_at_origin_of_volterraI_bounded_one hp hp2 hC hg₀_diff hCbd
    simpa [Function.comp_apply] using h0_eq
  · intro hg0
    refine isBoundedHInftyToFSpace_volterraI_iff_seminorm.mpr ⟨0, le_rfl, fun f _ ↦ ?_⟩
    have hI0 : Set.EqOn (fun _ : ℂ ↦ (0 : ℂ)) (volterraI g f) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [volterraI_def]
      refine (intervalIntegral.integral_congr (g := fun _ : ℝ ↦ (0 : ℂ)) fun t ht ↦ ?_).trans
        intervalIntegral.integral_zero |>.symm
      rw [uIcc_of_le zero_le_one] at ht
      have hm : (t : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz)
      have hgt : g ((t : ℂ) * z) = 0 := hg0 hm
      simp [hgt]
    exact ⟨(memFSpace_const hp s 0).congr_ball hI0, by
      rw [← fSpaceSeminorm_congr_ball hI0, fSpaceSeminorm_const hp, zero_mul]⟩

/-- For $g \in H(\mathbb{D})$ and $p > 0$, the Volterra operator $J_g$ is bounded from
$H^\infty(\mathbb{D})$ into $F(p, p-2, s)$ if and only if $g \in F(p, p-2, s)$. -/
theorem isBoundedHInftyToFSpace_volterraJ_iff_memFSpace {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hp : 0 < p) :
    IsBoundedHInftyToFSpace p s (volterraJ g) ↔ MemFSpace p s g := by
  constructor
  · intro hbd
    obtain ⟨_, _, hCbd⟩ := isBoundedHInftyToFSpace_volterraJ_iff_seminorm.mp hbd
    have hsub : MemFSpace p s (fun z ↦ g z - g 0) :=
      (hCbd (fun _ ↦ 1) (memDiskHInfty_const 1)).1.congr_ball fun z hz ↦ volterraJ_const_one hg hz
    exact ⟨hg, (fSpaceEnergy_sub_const p s g (g 0)) ▸ hsub.2⟩
  · intro hg_F
    refine isBoundedHInftyToFSpace_volterraJ_iff_seminorm.mpr
      ⟨fSpaceSeminorm p s g, fSpaceSeminorm_nonneg p s g, fun f hf ↦ ?_⟩
    have hE_g := fSpaceEnergy_le_of_seminorm_le hp hg_F.2 le_rfl
    have hE_J : fSpaceEnergy p s (volterraJ g f) ≤
        ENNReal.ofReal ((fSpaceSeminorm p s g * diskHInftyNorm f) ^ p) := by
      refine (fSpaceEnergy_mul_deriv_le hp hf fun z hz ↦ by
        rw [deriv_volterraJ hg hf.1 hz, norm_mul]).trans
        ((mul_le_mul_right hE_g _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (diskHInftyNorm_nonneg f) p),
        ← Real.mul_rpow (diskHInftyNorm_nonneg f) (fSpaceSeminorm_nonneg p s g), mul_comm]
    obtain ⟨hfin, hsem⟩ := fSpaceSeminorm_le_of_fSpaceEnergy_le hp
      (mul_nonneg (fSpaceSeminorm_nonneg p s g) (diskHInftyNorm_nonneg f)) hE_J
    exact ⟨⟨differentiableOn_volterraJ hg hf.1, hfin⟩, hsem⟩

private lemma isBoundedHInftyToFSpace_volterraI_of_multOp {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hp : 0 < p)
    (hM : IsBoundedHInftyToFSpace p s (multOp g)) :
    IsBoundedHInftyToFSpace p s (volterraI g) := by
  obtain ⟨CM, hCM, hCM_bd⟩ := isBoundedHInftyToFSpace_multOp_iff_seminorm.mp hM
  have hg_F : MemFSpace p s g :=
    (hCM_bd (fun _ ↦ 1) (memDiskHInfty_const 1)).1.congr_ball fun z _ ↦ by simp [multOp_apply]
  obtain ⟨CJ, hCJ, hCJ_bd⟩ := isBoundedHInftyToFSpace_volterraJ_iff_seminorm.mp
    ((isBoundedHInftyToFSpace_volterraJ_iff_memFSpace hg hp).mpr hg_F)
  refine isBoundedHInftyToFSpace_volterraI_iff_seminorm.mpr
    ⟨2 * (2 ^ (1 / p)) * (CM + CJ), by positivity, fun f hf ↦ ?_⟩
  obtain ⟨hMf, hMf_sem⟩ := hCM_bd f hf; obtain ⟨hJf, hJf_sem⟩ := hCJ_bd f hf
  have heq : Set.EqOn (fun z ↦ (multOp g f z - volterraJ g f z) - f 0 * g 0) (volterraI g f)
      (ball (0 : ℂ) 1) := fun z hz ↦ by linear_combination multOp_eq_add_volterra hg hf.1 hz
  have h1 := hMf.sub hp hJf
  have hdiff_mem : MemFSpace p s (fun z ↦ (multOp g f z - volterraJ g f z) - f 0 * g 0) :=
    ⟨h1.1.sub (differentiableOn_const _), by rw [fSpaceEnergy_sub_const]; exact h1.2⟩
  refine ⟨hdiff_mem.congr_ball heq, ?_⟩
  rw [← fSpaceSeminorm_congr_ball heq, fSpaceSeminorm_def, fSpaceEnergy_sub_const,
    ← fSpaceSeminorm_def]
  calc fSpaceSeminorm p s (fun z ↦ multOp g f z - volterraJ g f z)
      ≤ 2 * (2 ^ (1 / p)) *
          (fSpaceSeminorm p s (multOp g f) + fSpaceSeminorm p s (volterraJ g f)) :=
        fSpaceSeminorm_sub_le hp hMf hJf
    _ ≤ 2 * (2 ^ (1 / p)) * (CM * diskHInftyNorm f + CJ * diskHInftyNorm f) :=
        mul_le_mul_of_nonneg_left (add_le_add hMf_sem hJf_sem) (by positivity)
    _ = 2 * (2 ^ (1 / p)) * (CM + CJ) * diskHInftyNorm f := by ring

/-- For $g \in H(\mathbb{D})$, $p > 0$, and either $s > 1$ or $s = 1$ and $p \ge 2$, the multiplier
operator $M_g$ is bounded from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$ if and only if
$g \in H^\infty(\mathbb{D})$. -/
theorem isBoundedHInftyToFSpace_multOp_iff_memDiskHInfty {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hp : 0 < p)
    (h : 1 < s ∨ (s = 1 ∧ 2 ≤ p)) :
    IsBoundedHInftyToFSpace p s (multOp g) ↔ MemDiskHInfty g := by
  constructor
  · intro hM
    exact (isBoundedHInftyToFSpace_volterraI_iff_memDiskHInfty hg hp h).mp
      (isBoundedHInftyToFSpace_volterraI_of_multOp hg hp hM)
  · intro hg_inf
    obtain ⟨_, _, hC_emb⟩ := memFSpace_of_memDiskHInfty hp h
    obtain ⟨CI, hCI, hCI_bd⟩ := isBoundedHInftyToFSpace_volterraI_iff_seminorm.mp
      ((isBoundedHInftyToFSpace_volterraI_iff_memDiskHInfty hg hp h).mpr hg_inf)
    obtain ⟨CJ, hCJ, hCJ_bd⟩ := isBoundedHInftyToFSpace_volterraJ_iff_seminorm.mp
      ((isBoundedHInftyToFSpace_volterraJ_iff_memFSpace hg hp).mpr (hC_emb g hg_inf).1)
    refine isBoundedHInftyToFSpace_multOp_iff_seminorm.mpr
      ⟨2 * (2 ^ (1 / p)) * (CJ + CI), by positivity, fun f hf ↦ ?_⟩
    obtain ⟨hIf, hIf_sem⟩ := hCI_bd f hf; obtain ⟨hJf, hJf_sem⟩ := hCJ_bd f hf
    have heq : Set.EqOn (fun z ↦ (volterraJ g f z + volterraI g f z) + f 0 * g 0) (multOp g f)
        (ball (0 : ℂ) 1) := fun z hz ↦ by linear_combination -(multOp_eq_add_volterra hg hf.1 hz)
    have h1 := hJf.add hp hIf
    have hsum_mem : MemFSpace p s (fun z ↦ (volterraJ g f z + volterraI g f z) + f 0 * g 0) :=
      ⟨h1.1.add (differentiableOn_const _), by rw [fSpaceEnergy_add_const]; exact h1.2⟩
    refine ⟨hsum_mem.congr_ball heq, ?_⟩
    rw [← fSpaceSeminorm_congr_ball heq, fSpaceSeminorm_def, fSpaceEnergy_add_const,
      ← fSpaceSeminorm_def]
    calc fSpaceSeminorm p s (fun z ↦ volterraJ g f z + volterraI g f z)
        ≤ 2 * (2 ^ (1 / p)) *
            (fSpaceSeminorm p s (volterraJ g f) + fSpaceSeminorm p s (volterraI g f)) :=
          fSpaceSeminorm_add_le hp hJf hIf
      _ ≤ 2 * (2 ^ (1 / p)) * (CJ * diskHInftyNorm f + CI * diskHInftyNorm f) :=
          mul_le_mul_of_nonneg_left (add_le_add hJf_sem hIf_sem) (by positivity)
      _ = 2 * (2 ^ (1 / p)) * (CJ + CI) * diskHInftyNorm f := by ring

/-- For $g \in H(\mathbb{D})$, $p > 0$, and either $0 < s < 1$ or $s = 1$ and $0 < p < 2$, the
multiplier operator $M_g$ is bounded from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$ if and only if
$g$ vanishes identically on $\mathbb{D}$. -/
theorem isBoundedHInftyToFSpace_multOp_iff_eqOn_zero {p s : ℝ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hp : 0 < p)
    (h : (0 < s ∧ s < 1) ∨ (s = 1 ∧ 0 < p ∧ p < 2)) :
    IsBoundedHInftyToFSpace p s (multOp g) ↔ Set.EqOn g 0 (ball (0 : ℂ) 1) := by
  constructor
  · intro hM
    exact (isBoundedHInftyToFSpace_volterraI_iff_eqOn_zero hg hp h).mp
      (isBoundedHInftyToFSpace_volterraI_of_multOp hg hp hM)
  · intro hg0
    refine isBoundedHInftyToFSpace_multOp_iff_seminorm.mpr ⟨0, le_rfl, fun f _ ↦ ?_⟩
    have heq : Set.EqOn (fun _ : ℂ ↦ (0 : ℂ)) (multOp g f) (ball (0 : ℂ) 1) := fun z hz ↦ by
      simp [multOp_apply, hg0 hz]
    exact ⟨(memFSpace_const hp s 0).congr_ball heq, by
      rw [← fSpaceSeminorm_congr_ball heq, fSpaceSeminorm_const hp, zero_mul]⟩

/-- **Characterization of boundedness of $J_B$ from $H^\infty(\mathbb{D})$ to $F(p, p-2, s)$**
(squared-weight $s$-Carleson zero measure): for $0 < s < 1$, $p > \max\{s, 1 - s\}$, and any
Blaschke product $B$ on $\mathbb{D}$ associated with a zero family $(a_k)$, the discrete measure
$\sum_k (1 - \|a_k\|^2)^s \delta_{a_k}$ is an $s$-Carleson measure if and only if the Volterra
operator $J_B$ is bounded from $H^\infty(\mathbb{D})$ into $F(p, p-2, s)$. -/
theorem isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ {ι : Type*} {a : ι → ℂ}
    {B : ℂ → ℂ} {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B a) :
    IsSCarlesonMeasure s (seqCarlesonMeasureSq s a) ↔
      IsBoundedHInftyToFSpace p s (volterraJ B) := by
  have hp_pos : 0 < p := hs0.trans ((le_max_left s (1 - s)).trans_lt hp)
  rw [isBoundedHInftyToFSpace_volterraJ_iff_memFSpace hB.isDiskInnerFunction.differentiableOn
      hp_pos,
    blaschke_memFSpace_iff_isSCarlesonMeasure hs0 hs1 hp hB]

/-- Radial-weight counterpart of `isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ`. -/
theorem isSCarlesonMeasure_radial_iff_isBoundedHInftyToFSpace_volterraJ {ι : Type*} {a : ι → ℂ}
    {B : ℂ → ℂ} {p s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p)
    (hB : Complex.IsDiskBlaschkeProductWithZeros B a) :
    IsSCarlesonMeasure s (seqCarlesonMeasureRadial s a) ↔
      IsBoundedHInftyToFSpace p s (volterraJ B) := by
  rw [← isSCarlesonMeasure_seqCarlesonMeasureSq_iff_radial hs0.le
      hB.satisfiesDiskBlaschkeCondition.mem_ball,
    isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ hs0 hs1 hp hB]

/-- **Intended-domain non-vacuity benchmark**: for every $0 < s < 1$ and $p > \max\{s, 1 - s\}$,
the non-constant infinite Blaschke product `Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq`
satisfies both equivalent conditions of `isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ`.
-/
theorem isBoundedHInftyToFSpace_volterraJ_dyadicBlaschkeSeq {p s : ℝ}
    (hs0 : 0 < s) (hs1 : s < 1) (hp : max s (1 - s) < p) :
    Complex.IsDiskBlaschkeProductWithZeros
        (Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq) Complex.dyadicBlaschkeSeq ∧
      (¬ ∃ c : ℂ, ∀ w ∈ ball (0 : ℂ) 1,
        Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq w = c) ∧
      IsSCarlesonMeasure s (seqCarlesonMeasureSq s Complex.dyadicBlaschkeSeq) ∧
      IsBoundedHInftyToFSpace p s
        (volterraJ (Complex.blaschkeSeqMap 1 Complex.dyadicBlaschkeSeq)) := by
  have hz_bl := Complex.isUniformlySeparatedSeq_dyadicBlaschkeSeq.isBlaschkeSeq
  have hB := isDiskBlaschkeProductWithZeros_blaschkeSeqMap 1 hz_bl
  have hcarl := isSCarlesonMeasure_dyadicBlaschkeSeq hs0
  obtain ⟨_, hnonconst, _⟩ := memFSpace_blaschkeSeqMap_dyadicBlaschkeSeq hs0 hs1 hp
  exact ⟨hB, hnonconst, hcarl,
    (isSCarlesonMeasure_iff_isBoundedHInftyToFSpace_volterraJ hs0 hs1 hp hB).mp hcarl⟩

end MainVolterraCharacterizations

end Papers.arxiv_2208_03706
