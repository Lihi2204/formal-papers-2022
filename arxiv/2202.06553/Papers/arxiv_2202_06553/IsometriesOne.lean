module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. Estaremi, A. Ebadian, S. Esmaeili,
   "Composition operators on Harmonic Bloch-type spaces", arXiv:2202.06553,
   https://arxiv.org/abs/2202.06553. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BoundarySchwarz.Interior
public import PaperLib.Analysis.Complex.HarmonicBloch.Basic
public import PaperLib.Analysis.Complex.HarmonicBloch.Defs
public import Papers.arxiv_2202_06553.Defs

import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.OpenMapping

/-!
# Isometric Composition Operators on the Harmonic Bloch Space ($\alpha = 1$)

Formalizes Section 2, Theorem 2.1 of `arXiv:2202.06553`, characterizing
isometric holomorphic composition operators `C_φ` on `HarmonicBlochSpace 1` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2202_06553.isometry_comp_map_zero_of_one`: every isometric composition
  operator `C_φ` on `HarmonicBlochSpace 1` fixes the origin (`φ 0 = 0`).
* `Papers.arxiv_2202_06553.theorem2_1`: necessary and sufficient characterization of isometric
  composition operators on `HarmonicBlochSpace 1` (Theorem 2.1).
* `Papers.arxiv_2202_06553.theorem2_1_of_bounded_deriv`: when `φ'` is bounded on the open unit
  disc, `C_φ` is an isometry on `HarmonicBlochSpace 1` iff `φ` is a disc rotation.
* `Papers.arxiv_2202_06553.theorem2_1_of_injOn`: when `φ` is univalent on the open unit disc,
  `C_φ` is an isometry on `HarmonicBlochSpace 1` iff `φ` is a disc rotation.

## Source correspondence

Corresponds to `main.tex`, Section 2, lines 320–413.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_06553

open Complex Filter Metric PaperLib.Complex Set Topology
open scoped ComplexConjugate

section PrivateHelpers

private lemma one_sub_norm_sq_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 := by
  nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]

private lemma continuousOn_harmonicBlochWeight_one (f : HarmonicBlochSpace 1) :
    ContinuousOn (harmonicBlochWeight 1 f) (ball (0 : ℂ) 1) := by
  have h1 : ContinuousOn (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) (ball (0 : ℂ) 1) :=
    (continuous_const.sub (continuous_norm.pow 2)).continuousOn
  have h2 : ContinuousOn (planarWirtingerDeriv f) (ball (0 : ℂ) 1) :=
    f.analyticOnNhd_planarWirtingerDeriv.continuousOn
  have h3 : ContinuousOn (fun z ↦ conj (planarWirtingerDerivBar f z)) (ball (0 : ℂ) 1) :=
    f.analyticOnNhd_conj_planarWirtingerDerivBar.continuousOn
  have hfun : harmonicBlochWeight 1 f =
      fun z ↦ (1 - ‖z‖ ^ 2) *
        (‖planarWirtingerDeriv f z‖ + ‖conj (planarWirtingerDerivBar f z)‖) := by
    ext z
    rw [harmonicBlochWeight_apply, Real.rpow_one, Complex.norm_conj]
  rw [hfun]
  exact h1.mul (h2.norm.add h3.norm)

private lemma continuousOn_tauWeight_one {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ContinuousOn (tauWeight 1 φ) (ball (0 : ℂ) 1) := by
  have hnum : ContinuousOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) * ‖deriv φ z‖) (ball (0 : ℂ) 1) := by
    have hd : ContinuousOn (deriv φ) (ball (0 : ℂ) 1) :=
      (hφ_diff.analyticOnNhd isOpen_ball).deriv.continuousOn
    exact ((continuous_const.sub (continuous_norm.pow 2)).continuousOn).mul hd.norm
  have hden : ContinuousOn (fun z : ℂ ↦ 1 - ‖φ z‖ ^ 2) (ball (0 : ℂ) 1) :=
    continuousOn_const.sub ((hφ_diff.continuousOn.norm).pow 2)
  have hfun : tauWeight 1 φ =
      fun z ↦ (1 - ‖z‖ ^ 2) * ‖deriv φ z‖ / (1 - ‖φ z‖ ^ 2) := by
    ext z
    rw [tauWeight_apply, Real.rpow_one, Real.rpow_one]
  rw [hfun]
  exact hnum.div hden fun z hz ↦ (one_sub_norm_sq_pos (hφ_maps hz)).ne'

private lemma exists_tauWeight_mul_one_sub_discMoebius_gt {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : Isometry (HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps))
    (h0 : φ 0 = 0) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ ball (0 : ℂ) 1, 1 - ε < tauWeight 1 φ z * (1 - ‖discMoebius a (φ z)‖ ^ 2) := by
  let Cφ := HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps
  have hnorm_eq : ∀ f : HarmonicBlochSpace 1, ‖Cφ f‖ = ‖f‖ :=
    (AddMonoidHomClass.isometry_iff_norm Cφ).mp hiso
  by_cases ha0 : a = 0
  · subst ha0
    let idFn : HarmonicBlochSpace 1 := HarmonicBlochSpace.monomial zero_le_one 1
    have hid0 : idFn 0 = 0 := by
      rw [HarmonicBlochSpace.monomial_apply_of_mem zero_le_one 1 (mem_ball_self one_pos),
        pow_one]
    have hC0 : Cφ idFn 0 = 0 := by
      rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps idFn
        (mem_ball_self one_pos), h0, hid0]
    have hsem : (Cφ idFn).seminorm = 1 := by
      have h1 := hnorm_eq idFn
      rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, hC0, norm_zero, zero_add,
        HarmonicBlochSpace.norm_monomial_one zero_le_one] at h1
      exact h1
    by_contra! hle
    have hwt : ∀ z ∈ ball (0 : ℂ) 1, harmonicBlochWeight 1 (Cφ idFn) z ≤ 1 - ε := by
      intro z hz
      have heq : EqOn (Cφ idFn) φ (ball (0 : ℂ) 1) := fun w hw ↦ by
        rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps idFn hw,
          HarmonicBlochSpace.monomial_apply_of_mem zero_le_one 1 (hφ_maps hw), pow_one]
      have hd_at : DifferentiableAt ℂ φ z :=
        hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)
      have hdm : ‖discMoebius 0 (φ z)‖ = ‖φ z‖ := by
        simp [discMoebius_apply]
      have hden : 1 - ‖φ z‖ ^ 2 ≠ 0 := (one_sub_norm_sq_pos (hφ_maps hz)).ne'
      rw [harmonicBlochWeight_congr 1 heq hz, harmonicBlochWeight_apply, Real.rpow_one,
        planarWirtingerDeriv_of_differentiableAt hd_at,
        planarWirtingerDerivBar_of_differentiableAt hd_at, norm_zero, add_zero]
      have hmul : (1 - ‖z‖ ^ 2) * ‖deriv φ z‖ =
          tauWeight 1 φ z * (1 - ‖discMoebius 0 (φ z)‖ ^ 2) := by
        rw [hdm, tauWeight_apply, Real.rpow_one, Real.rpow_one, div_mul_cancel₀ _ hden]
      rw [hmul]
      exact hle z hz
    have hle_sem := (Cφ idFn).seminorm_le_iff.mpr hwt
    linarith
  · have ha_pos : 0 < 2 * ‖a‖ := mul_pos two_pos (norm_pos_iff.mpr ha0)
    let f : HarmonicBlochSpace 1 := moebiusSymmTest ha
    have hC0 : Cφ f 0 = f 0 := by
      rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps f
        (mem_ball_self one_pos), h0]
    have hf0_norm : ‖f 0‖ = 2 * ‖a‖ ^ 2 := by
      rw [moebiusSymmTest_apply_zero ha, Complex.norm_of_nonneg (by positivity)]
    have hsem : (Cφ f).seminorm = 2 * ‖a‖ := by
      have h1 := hnorm_eq f
      rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, hC0, hf0_norm,
        norm_moebiusSymmTest ha] at h1
      linarith
    by_contra! hle
    have hwt : ∀ z ∈ ball (0 : ℂ) 1,
        harmonicBlochWeight 1 (Cφ f) z ≤ (2 * ‖a‖) * (1 - ε) := by
      intro z hz
      have heq : EqOn (Cφ f) (f ∘ φ) (ball (0 : ℂ) 1) := fun w hw ↦
        HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps f hw
      have hφz : φ z ∈ ball (0 : ℂ) 1 := hφ_maps hz
      rw [harmonicBlochWeight_congr 1 heq hz,
        harmonicBlochWeight_comp_eq_div_mul 1 (f.differentiableAt_real hφz)
          (hφ_diff.differentiableAt (isOpen_ball.mem_nhds hz)) hφz,
        ← tauWeight_eq_div_mul 1 φ z, harmonicBlochWeight_moebiusSymmTest_of_mem ha hφz]
      have hrew : tauWeight 1 φ z * (2 * ‖a‖ * (1 - ‖discMoebius a (φ z)‖ ^ 2)) =
          (2 * ‖a‖) * (tauWeight 1 φ z * (1 - ‖discMoebius a (φ z)‖ ^ 2)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left (hle z hz) ha_pos.le
    have hle_sem := (Cφ f).seminorm_le_iff.mpr hwt
    nlinarith

private lemma exists_seq_of_isometry_of_not_isDiscRotation {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : Isometry (HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps))
    (h0 : φ 0 = 0) (hnot_rot : ¬ IsDiscRotation φ) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∃ z : ℕ → ℂ,
      (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ φ (z n)) atTop (𝓝 a) ∧
      Tendsto (fun n ↦ tauWeight 1 φ (z n)) atTop (𝓝 1) := by
  have hnot_aut : ¬ IsDiscAutomorphism φ := fun haut ↦
    hnot_rot (isDiscRotation_of_isDiscAutomorphism_of_map_zero haut h0)
  have hstep : ∀ n : ℕ, ∃ z ∈ ball (0 : ℂ) 1,
      1 - 1 / ((n : ℝ) + 1) < tauWeight 1 φ z * (1 - ‖discMoebius a (φ z)‖ ^ 2) :=
    fun n ↦ exists_tauWeight_mul_one_sub_discMoebius_gt hφ_diff hφ_maps hiso h0 ha
      (by positivity)
  choose z hz_mem hz_gt using hstep
  have hmaps_moeb : MapsTo (discMoebius a) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    (differentiableOn_and_mapsTo_discMoebius ha).2
  have htau_bd : ∀ n : ℕ, 0 ≤ tauWeight 1 φ (z n) ∧ tauWeight 1 φ (z n) ≤ 1 := fun n ↦
    ⟨tauWeight_nonneg 1 (hz_mem n) (hφ_maps (hz_mem n)),
      tauWeight_one_le_one hφ_diff hφ_maps (hz_mem n)⟩
  have hmoeb_bd : ∀ n : ℕ,
      0 ≤ 1 - ‖discMoebius a (φ (z n))‖ ^ 2 ∧ 1 - ‖discMoebius a (φ (z n))‖ ^ 2 ≤ 1 := fun n ↦
    ⟨(one_sub_norm_sq_pos (hmaps_moeb (hφ_maps (hz_mem n)))).le,
      by nlinarith [sq_nonneg ‖discMoebius a (φ (z n))‖]⟩
  have hlower_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero] using h1.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have htau_tend : Tendsto (fun n ↦ tauWeight 1 φ (z n)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_tend tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ (htau_bd n).2)
    have hmul : tauWeight 1 φ (z n) * (1 - ‖discMoebius a (φ (z n))‖ ^ 2) ≤
        tauWeight 1 φ (z n) := by
      simpa using mul_le_mul_of_nonneg_left (hmoeb_bd n).2 (htau_bd n).1
    exact (hz_gt n).le.trans hmul
  have hmoeb_sq_tend :
      Tendsto (fun n ↦ 1 - ‖discMoebius a (φ (z n))‖ ^ 2) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlower_tend tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ (hmoeb_bd n).2)
    have hmul : tauWeight 1 φ (z n) * (1 - ‖discMoebius a (φ (z n))‖ ^ 2) ≤
        1 - ‖discMoebius a (φ (z n))‖ ^ 2 := by
      simpa using mul_le_mul_of_nonneg_right (htau_bd n).2 (hmoeb_bd n).1
    exact (hz_gt n).le.trans hmul
  have hmoeb_norm_sq : Tendsto (fun n ↦ ‖discMoebius a (φ (z n))‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 1 - (1 - ‖discMoebius a (φ (z n))‖ ^ 2)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hmoeb_sq_tend
    simpa using h1
  have hmoeb_norm : Tendsto (fun n ↦ ‖discMoebius a (φ (z n))‖) atTop (𝓝 0) := by
    have hsqrt :
        Tendsto (fun n ↦ √(‖discMoebius a (φ (z n))‖ ^ 2)) atTop (𝓝 (√0)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hmoeb_norm_sq
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hφ_tend : Tendsto (fun n ↦ φ (z n)) atTop (𝓝 a) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h2_tend : Tendsto (fun n ↦ 2 * ‖discMoebius a (φ (z n))‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using hmoeb_norm.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2_tend
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hφzn : φ (z n) ∈ ball (0 : ℂ) 1 := hφ_maps (hz_mem n)
    have hden_ne : (1 : ℂ) - star a * φ (z n) ≠ 0 := by
      have hlt : ‖star a * φ (z n)‖ < 1 := by
        rw [norm_mul, norm_star]
        nlinarith [mem_ball_zero_iff.mp ha, mem_ball_zero_iff.mp hφzn, norm_nonneg a,
          norm_nonneg (φ (z n))]
      intro heq
      have h1 : (1 : ℂ) = star a * φ (z n) := sub_eq_zero.mp heq
      rw [← h1, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hsub_eq : a - φ (z n) = discMoebius a (φ (z n)) * (1 - star a * φ (z n)) := by
      rw [discMoebius_apply, div_mul_cancel₀ _ hden_ne]
    have hden_le : ‖(1 : ℂ) - star a * φ (z n)‖ ≤ 2 := by
      calc ‖(1 : ℂ) - star a * φ (z n)‖
          ≤ ‖(1 : ℂ)‖ + ‖star a * φ (z n)‖ := norm_sub_le _ _
        _ = 1 + ‖a‖ * ‖φ (z n)‖ := by rw [norm_one, norm_mul, norm_star]
        _ ≤ 1 + 1 * 1 := by
          gcongr
          · exact (mem_ball_zero_iff.mp ha).le
          · exact (mem_ball_zero_iff.mp hφzn).le
        _ = 2 := by norm_num
    rw [norm_sub_rev, hsub_eq, norm_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hden_le (norm_nonneg _)
  have hnorm_tend : Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) := by
    refine tendsto_order.mpr ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · by_contra hnot
      rw [Filter.not_eventually] at hnot
      let r₀ : ℝ := max r 0
      have hr₀_lt1 : r₀ < 1 := max_lt hr one_pos
      have hfreq : ∃ᶠ n in atTop, z n ∈ closedBall (0 : ℂ) r₀ :=
        hnot.mono fun n hn ↦ mem_closedBall_zero_iff.mpr ((not_lt.mp hn).trans (le_max_left _ _))
      obtain ⟨w₀, hw₀_mem, ψ, hψ_mono, hψ_tend⟩ :=
        (isCompact_closedBall (0 : ℂ) r₀).tendsto_subseq' hfreq
      have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₀_lt1 hw₀_mem
      have hcont := (continuousOn_tauWeight_one hφ_diff hφ_maps).continuousAt
        (isOpen_ball.mem_nhds hw₀_ball)
      have hlim1 : Tendsto (fun n ↦ tauWeight 1 φ (z (ψ n))) atTop (𝓝 (tauWeight 1 φ w₀)) :=
        hcont.tendsto.comp hψ_tend
      have hlim2 : Tendsto (fun n ↦ tauWeight 1 φ (z (ψ n))) atTop (𝓝 1) :=
        htau_tend.comp hψ_mono.tendsto_atTop
      have hτ_eq : tauWeight 1 φ w₀ = 1 := tendsto_nhds_unique hlim1 hlim2
      exact hnot_aut ((tauWeight_one_eq_one_iff_isDiscAutomorphism hφ_diff hφ_maps hw₀_ball).mp
        hτ_eq)
    · exact Eventually.of_forall fun n ↦ (mem_ball_zero_iff.mp (hz_mem n)).trans hr
  exact ⟨z, hz_mem, hnorm_tend, hφ_tend, htau_tend⟩

end PrivateHelpers

/-! ### Main Theorems (Section 2, Theorem 2.1) -/

/-- If `C_φ` is an isometry on `HarmonicBlochSpace 1`, then `φ 0 = 0`. -/
theorem isometry_comp_map_zero_of_one {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hiso : Isometry (HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps)) :
    φ 0 = 0 := by
  let Cφ := HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps
  have hpt : ∀ f : HarmonicBlochSpace 1, ‖f 0‖ ≤ ‖f (φ 0)‖ := fun f ↦ by
    have hnorm := (AddMonoidHomClass.isometry_iff_norm Cφ).mp hiso f
    have hsem := HarmonicBlochSpace.seminorm_compCLMOfOneLe_le le_rfl hφ_diff hφ_maps f
    rw [sub_self, Real.rpow_zero, one_mul] at hsem
    have h0 : Cφ f 0 = f (φ 0) :=
      HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps f
        (mem_ball_self one_pos)
    rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm,
      HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, h0] at hnorm
    linarith
  have ha : φ 0 ∈ ball (0 : ℂ) 1 := hφ_maps (mem_ball_self one_pos)
  have hle := hpt (moebiusSymmTest ha)
  rw [moebiusSymmTest_apply_zero ha, moebiusSymmTest_apply_self ha, norm_zero,
    Complex.norm_of_nonneg (by positivity)] at hle
  have hna : ‖φ 0‖ = 0 := by nlinarith [norm_nonneg (φ 0)]
  exact norm_eq_zero.mp hna

/-- Characterization of isometric composition operators `C_φ` on `HarmonicBlochSpace 1`
for holomorphic self-maps `φ` of the open unit disc. -/
theorem theorem2_1 {φ : ℂ → ℂ} (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    Isometry (HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps) ↔
      φ 0 = 0 ∧
        (IsDiscRotation φ ∨
          ∀ a ∈ ball (0 : ℂ) 1, ∃ z : ℕ → ℂ,
            (∀ n, z n ∈ ball (0 : ℂ) 1) ∧
            Tendsto (fun n ↦ ‖z n‖) atTop (𝓝 1) ∧
            Tendsto (fun n ↦ φ (z n)) atTop (𝓝 a) ∧
            Tendsto (fun n ↦ tauWeight 1 φ (z n)) atTop (𝓝 1)) := by
  constructor
  · intro hiso
    have h0 : φ 0 = 0 := isometry_comp_map_zero_of_one hφ_diff hφ_maps hiso
    refine ⟨h0, ?_⟩
    by_cases hrot : IsDiscRotation φ
    · exact Or.inl hrot
    · exact Or.inr fun a ha ↦
        exists_seq_of_isometry_of_not_isDiscRotation hφ_diff hφ_maps hiso h0 hrot ha
  · rintro ⟨h0, hrot | hseq⟩
    · exact (isCompositionIsometry_iff_isometry_compCLMOfOneLe le_rfl hφ_diff hφ_maps).mp
        (isCompositionIsometry_of_isDiscRotation 1 hrot)
    · let Cφ := HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps
      rw [AddMonoidHomClass.isometry_iff_norm]
      intro f
      have hC0 : Cφ f 0 = f 0 := by
        rw [HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps f
          (mem_ball_self one_pos), h0]
      have hle : ‖Cφ f‖ ≤ ‖f‖ := by
        have hsem := HarmonicBlochSpace.seminorm_compCLMOfOneLe_le le_rfl hφ_diff hφ_maps f
        rw [sub_self, Real.rpow_zero, one_mul] at hsem
        rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm,
          HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, hC0]
        linarith
      have hge : f.seminorm ≤ (Cφ f).seminorm := by
        refine f.seminorm_le_iff.mpr fun a ha ↦ ?_
        obtain ⟨z, hz_mem, _, hφ_tend, htau_tend⟩ := hseq a ha
        have heq : EqOn (Cφ f) (f ∘ φ) (ball (0 : ℂ) 1) := fun w hw ↦
          HarmonicBlochSpace.compCLMOfOneLe_apply_of_mem le_rfl hφ_diff hφ_maps f hw
        have hprod_le : ∀ n : ℕ,
            tauWeight 1 φ (z n) * harmonicBlochWeight 1 f (φ (z n)) ≤ (Cφ f).seminorm := by
          intro n
          have hφzn : φ (z n) ∈ ball (0 : ℂ) 1 := hφ_maps (hz_mem n)
          have hwt := (Cφ f).harmonicBlochWeight_le_seminorm (hz_mem n)
          rw [harmonicBlochWeight_congr 1 heq (hz_mem n),
            harmonicBlochWeight_comp_eq_div_mul 1 (f.differentiableAt_real hφzn)
              (hφ_diff.differentiableAt (isOpen_ball.mem_nhds (hz_mem n))) hφzn,
            ← tauWeight_eq_div_mul 1 φ (z n)] at hwt
          exact hwt
        have hwt_cont : ContinuousAt (harmonicBlochWeight 1 f) a :=
          (continuousOn_harmonicBlochWeight_one f).continuousAt (isOpen_ball.mem_nhds ha)
        have hprod_tend :
            Tendsto (fun n ↦ tauWeight 1 φ (z n) * harmonicBlochWeight 1 f (φ (z n)))
              atTop (𝓝 (1 * harmonicBlochWeight 1 f a)) :=
          htau_tend.mul (hwt_cont.tendsto.comp hφ_tend)
        rw [one_mul] at hprod_tend
        exact le_of_tendsto hprod_tend (Eventually.of_forall hprod_le)
      have hge_norm : ‖f‖ ≤ ‖Cφ f‖ := by
        rw [HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm,
          HarmonicBlochSpace.norm_eq_norm_zero_add_seminorm, hC0]
        linarith
      exact le_antisymm hle hge_norm

/-- When `deriv φ` is bounded on `ball (0 : ℂ) 1`, `C_φ` is an isometry on
`HarmonicBlochSpace 1` if and only if `φ` is a disc rotation. -/
theorem theorem2_1_of_bounded_deriv {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hbd : ∃ M : ℝ, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv φ z‖ ≤ M) :
    Isometry (HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps) ↔ IsDiscRotation φ := by
  constructor
  · intro hiso
    rcases (theorem2_1 hφ_diff hφ_maps).mp hiso with ⟨_, hrot | hseq⟩
    · exact hrot
    · exfalso
      obtain ⟨M, hM⟩ := hbd
      obtain ⟨z, hz_mem, hnorm_tend, hφ_tend, htau_tend⟩ := hseq 0 (mem_ball_self one_pos)
      have hup_tend :
          Tendsto (fun n ↦ (1 - ‖z n‖ ^ 2) * M / (1 - ‖φ (z n)‖ ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ 1 - ‖z n‖ ^ 2) atTop (𝓝 (1 - 1 ^ 2)) :=
          tendsto_const_nhds.sub (hnorm_tend.pow 2)
        have h2 : Tendsto (fun n ↦ 1 - ‖φ (z n)‖ ^ 2) atTop (𝓝 (1 - ‖(0 : ℂ)‖ ^ 2)) :=
          tendsto_const_nhds.sub (hφ_tend.norm.pow 2)
        have hlim : (1 - (1 : ℝ) ^ 2) * M / (1 - ‖(0 : ℂ)‖ ^ 2) = 0 := by norm_num
        exact hlim ▸ (h1.mul_const M).div h2 (by norm_num)
      have htau_zero : Tendsto (fun n ↦ tauWeight 1 φ (z n)) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_tend
          (fun n ↦ tauWeight_nonneg 1 (hz_mem n) (hφ_maps (hz_mem n))) (fun n ↦ ?_)
        rw [tauWeight_apply, Real.rpow_one, Real.rpow_one]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hM (z n) (hz_mem n)) (one_sub_norm_sq_pos (hz_mem n)).le)
          (one_sub_norm_sq_pos (hφ_maps (hz_mem n))).le
      exact zero_ne_one (tendsto_nhds_unique htau_zero htau_tend)
  · intro hrot
    exact (isCompositionIsometry_iff_isometry_compCLMOfOneLe le_rfl hφ_diff hφ_maps).mp
      (isCompositionIsometry_of_isDiscRotation 1 hrot)

/-- When `φ` is injective on `ball (0 : ℂ) 1`, `C_φ` is an isometry on `HarmonicBlochSpace 1`
if and only if `φ` is a disc rotation. -/
theorem theorem2_1_of_injOn {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_maps : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hinj : Set.InjOn φ (ball (0 : ℂ) 1)) :
    Isometry (HarmonicBlochSpace.compCLMOfOneLe le_rfl hφ_diff hφ_maps) ↔ IsDiscRotation φ := by
  constructor
  · intro hiso
    rcases (theorem2_1 hφ_diff hφ_maps).mp hiso with ⟨h0, hrot | hseq⟩
    · exact hrot
    · exfalso
      obtain ⟨z, hz_mem, hnorm_tend, hφ_tend, _⟩ := hseq 0 (mem_ball_self one_pos)
      have hφ_an : AnalyticOnNhd ℂ φ (ball (0 : ℂ) 1) := hφ_diff.analyticOnNhd isOpen_ball
      have hopen : ∀ s ⊆ ball (0 : ℂ) 1, IsOpen s → IsOpen (φ '' s) := by
        have hconn : IsPreconnected (ball (0 : ℂ) 1) := (convex_ball (0 : ℂ) 1).isPreconnected
        refine (hφ_an.is_constant_or_isOpen hconn).resolve_left ?_
        rintro ⟨w, hw⟩
        have hhalf_mem : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by norm_num)]
          norm_num
        have heq := (hw 0 (mem_ball_self one_pos)).trans (hw ((1 / 2 : ℝ) : ℂ) hhalf_mem).symm
        have hzero : (0 : ℂ) = ((1 / 2 : ℝ) : ℂ) :=
          hinj (mem_ball_self one_pos) hhalf_mem heq
        norm_num at hzero
      have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 := ball_subset_ball (by norm_num)
      have hU_open : IsOpen (φ '' ball (0 : ℂ) (1 / 2)) := hopen _ hsub isOpen_ball
      have h0_mem : (0 : ℂ) ∈ φ '' ball (0 : ℂ) (1 / 2) :=
        ⟨0, mem_ball_self (by norm_num), h0⟩
      obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_mem
      have hev1 : ∀ᶠ n in atTop, 1 / 2 ≤ ‖z n‖ :=
        hnorm_tend (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      have hev2 : ∀ᶠ n in atTop, φ (z n) ∈ ball (0 : ℂ) ε :=
        hφ_tend (ball_mem_nhds 0 hε)
      obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
      obtain ⟨w, hw_mem, hw_eq⟩ := hball_sub hN2
      have hw_eq_z : w = z N := hinj (hsub hw_mem) (hz_mem N) hw_eq
      rw [hw_eq_z] at hw_mem
      linarith [mem_ball_zero_iff.mp hw_mem]
  · intro hrot
    exact (isCompositionIsometry_iff_isometry_compCLMOfOneLe le_rfl hφ_diff hφ_maps).mp
      (isCompositionIsometry_of_isDiscRotation 1 hrot)

end Papers.arxiv_2202_06553
