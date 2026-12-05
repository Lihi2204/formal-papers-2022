/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calin Iuliu Lazaroiu, "On the slow roll
   expansion of one-field cosmological models", arXiv:2211.10610 (v1),
   https://arxiv.org/abs/2211.10610, DOI: https://doi.org/10.1016/j.nuclphysb.2024.116466.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2211_10610.ModelDefs
public import Papers.arxiv_2211_10610.VariationalAndDissipation

import Papers.arxiv_2211_10610.PhaseSpaceManifold

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Hamilton–Jacobi Formalism for Single-Field Cosmological Models

This file formalizes Subsections 3.1–3.3 (`sec:HJ`, `sec:HJfunctions`, `subsec:HJpot`) of
Calin Iuliu Lazaroiu, *On the slow roll expansion of one-field cosmological models*
(`arXiv:2211.10610v1`), proved under standard Lean axioms.

## Main declarations

* `hjSignedInv`, `hjUpperInv`, `hjLowerInv`, `hjMap_fiber_eq`, `interior_hjRegion_eq`,
  `frontier_hjRegion_eq`: ramified double-cover geometry of the Hamilton–Jacobi transformation
  `h(x, v) = (x, H(x, v))` and smooth sheet inverses between `T^±` and `Int U`.
* `phiHMap`, `phiHInv`, `phiHDomain`, `phiHStrip`, `isSignedHJFunction_phi_coords`: local
  `(Φ, H)` coordinates (`rem:hphi`) on noncritical phase-space sheets.
* `hjThreshold_le_of_isHJFunction`, `isRegularHJFunction_iff_gt_threshold`,
  `erratum_hjRegular_not_gt_two_phi`, `erratum_gt_two_phi_not_hjRegular`,
  `erratum_hjSing_ne_half_threshold`: sharp lower bound `H ≥ H₀`, regularity characterization
  `H > H₀`, and Erratum #1 counterexamples to `H > 2Φ` and `H₀ / 2`.
* `isHJFunction_contDiffOn_infty_of_derivWithin_ne_zero`, `isRegularHJFunction_contDiffOn_infty`,
  `isRegularHJFunction_iff_exists_isSignedHJFunction`: `C^∞` bootstrap and signed equivalence.
* `prop_regflow_forward`, `prop_regflow_backward`, `prop_varphirec`, `rem_speedHsol`,
  `isCosmoCurve_iff_gradientFlow_hjPotential`, `isHJFunction_hjThreshold_iff_subset_critSet`,
  `exists_regularHJFunction_and_isCosmoCurve`: bijection between regular flow orbits and regular
  HJ functions, curve reconstruction, integral formula, gradient flow, and joint witness.

## Source correspondence

* `single.tex` (`sec:HJ`, lines 1420–1919; Remarks `rem:hphi`,
  `rem:hatHJ`, `rem:speedHsol`, Propositions `prop:regflow`, `prop:varphirec`, Subsection
  `subsec:HJpot`).
-/

public section

namespace Papers.arxiv_2211_10610

open Filter MeasureTheory Set
open scoped ContDiff Interval

private theorem zeta_sq {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) : ζ ^ 2 = 1 := by
  rcases hζ with rfl | rfl <;> norm_num

private theorem zeta_mul_self {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) : ζ * ζ = 1 := by
  rcases hζ with rfl | rfl <;> norm_num

private theorem zeta_neg_mem {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) : -ζ = 1 ∨ -ζ = -1 := by
  rcases hζ with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl (by norm_num)

private theorem two_phi_lt_sq_of_lt {M₀ y h : ℝ} (hM₀ : 0 < M₀) (hy : 0 ≤ y)
    (hlt : Real.sqrt (2 * y) / M₀ < h) : 2 * y < M₀ ^ 2 * h ^ 2 := by
  have h1 : Real.sqrt (2 * y) < M₀ * h := by linarith [(div_lt_iff₀ hM₀).mp hlt]
  have h2 := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
  rw [Real.sq_sqrt (by linarith), mul_pow] at h2
  exact h2

private theorem two_phi_le_sq_of_le {M₀ y h : ℝ} (hM₀ : 0 < M₀) (hy : 0 ≤ y)
    (hle : Real.sqrt (2 * y) / M₀ ≤ h) : 2 * y ≤ M₀ ^ 2 * h ^ 2 := by
  have h1 : Real.sqrt (2 * y) ≤ M₀ * h := by linarith [(div_le_iff₀ hM₀).mp hle]
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by linarith), mul_pow] at h2
  exact h2

/-! ### 1. The Hamilton–Jacobi transformation and ramified double cover -/

/-- The signed sheet inverse `(x, h) ↦ (x, ζ √(M₀² h² - 2 Φ(x)))` of `hjMap`. -/
noncomputable def hjSignedInv (M₀ : ℝ) (Φ : ℝ → ℝ) (ζ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, ζ * Real.sqrt (M₀ ^ 2 * p.2 ^ 2 - 2 * Φ p.1))

theorem hjSignedInv_def (M₀ : ℝ) (Φ : ℝ → ℝ) (ζ : ℝ) :
    hjSignedInv M₀ Φ ζ = fun p ↦ (p.1, ζ * Real.sqrt (M₀ ^ 2 * p.2 ^ 2 - 2 * Φ p.1)) := by rfl

@[simp]
theorem hjSignedInv_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (ζ x h : ℝ) :
    hjSignedInv M₀ Φ ζ (x, h) = (x, ζ * Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)) := by rfl

/-- The positive-sheet inverse `(x, h) ↦ (x, √(M₀² h² - 2 Φ(x)))` of `hjMap`. -/
noncomputable def hjUpperInv (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := hjSignedInv M₀ Φ 1 p

theorem hjUpperInv_def (M₀ : ℝ) (Φ : ℝ → ℝ) : hjUpperInv M₀ Φ = hjSignedInv M₀ Φ 1 := by rfl

@[simp]
theorem hjUpperInv_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (x h : ℝ) :
    hjUpperInv M₀ Φ (x, h) = (x, Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)) := by simp [hjUpperInv_def]

/-- The negative-sheet inverse `(x, h) ↦ (x, -√(M₀² h² - 2 Φ(x)))` of `hjMap`. -/
noncomputable def hjLowerInv (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := hjSignedInv M₀ Φ (-1) p

theorem hjLowerInv_def (M₀ : ℝ) (Φ : ℝ → ℝ) :
    hjLowerInv M₀ Φ = hjSignedInv M₀ Φ (-1) := by rfl

@[simp]
theorem hjLowerInv_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (x h : ℝ) :
    hjLowerInv M₀ Φ (x, h) = (x, -Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)) := by
  simp [hjLowerInv_def]

theorem hjMap_zeroSection (M₀ : ℝ) (Φ : ℝ → ℝ) (x : ℝ) :
    hjMap M₀ Φ (x, 0) = (x, hjThreshold M₀ Φ x) := by
  rw [hjMap_apply, rescaledHubble_apply, hjThreshold_def]; norm_num

theorem hjMap_image_zeroSection (M₀ : ℝ) (Φ : ℝ → ℝ) :
    hjMap M₀ Φ '' zeroSection = hjLocus M₀ Φ := by
  ext ⟨x, h⟩; simp only [mem_image, mem_zeroSection_iff, mem_hjLocus_iff]
  constructor
  · rintro ⟨⟨x', v'⟩, hv', hmap⟩; dsimp only at hv'; subst hv'
    rw [hjMap_zeroSection, Prod.ext_iff] at hmap; obtain ⟨rfl, rfl⟩ := hmap; rfl
  · intro hh; exact ⟨(x, 0), rfl, by rw [hjMap_zeroSection, hh]⟩

theorem hjMap_preimage_hjLocus_eq_zeroSection {M₀ : ℝ} (hM₀ : M₀ ≠ 0) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x) : hjMap M₀ Φ ⁻¹' hjLocus M₀ Φ = zeroSection := by
  ext ⟨x, v⟩
  simp only [mem_preimage, mem_hjLocus_iff, mem_zeroSection_iff, hjMap_apply,
    rescaledHubble_apply, hjThreshold_def]
  constructor
  · intro h
    have hsq : Real.sqrt (v ^ 2 + 2 * Φ x) = Real.sqrt (2 * Φ x) := by
      have h' := congr_arg (· * M₀) h; simpa [div_mul_cancel₀ _ hM₀] using h'
    have hsq2 := congr_arg (· ^ 2) hsq
    rw [Real.sq_sqrt (by linarith [sq_nonneg v, hΦ x]), Real.sq_sqrt (by linarith [hΦ x])] at hsq2
    exact sq_eq_zero_iff.mp (by linarith)
  · intro hv; change v = 0 at hv; rw [hv]; norm_num

theorem hjMap_mem_hjRegion {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 < Φ x)
    (p : ℝ × ℝ) : hjMap M₀ Φ p ∈ hjRegion M₀ Φ := by
  rw [mem_hjRegion_iff, hjMap_def]; refine ⟨rescaledHubble_pos hM₀ hΦ p, ?_⟩
  rw [hjThreshold_def, rescaledHubble_def]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])) hM₀.le

theorem hjMap_symm (M₀ : ℝ) (Φ : ℝ → ℝ) (x v : ℝ) :
    hjMap M₀ Φ (x, -v) = hjMap M₀ Φ (x, v) := by simp [hjMap_apply, rescaledHubble_apply]

theorem hjMap_fiber_eq {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 ≤ Φ x)
    {x h : ℝ} (hh : (x, h) ∈ hjRegion M₀ Φ) :
    hjMap M₀ Φ ⁻¹' {(x, h)} =
      {(x, -Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)),
       (x, Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x))} := by
  rw [mem_hjRegion_iff, hjThreshold_def] at hh; dsimp only at hh
  have hrad : 0 ≤ M₀ ^ 2 * h ^ 2 - 2 * Φ x := by linarith [two_phi_le_sq_of_le hM₀ (hΦ x) hh.2]
  ext ⟨x', v'⟩
  simp only [mem_preimage, mem_singleton_iff, mem_insert_iff, hjMap_apply, rescaledHubble_apply,
    Prod.ext_iff]
  constructor
  · rintro ⟨rfl, hv⟩
    have hsq : Real.sqrt (v' ^ 2 + 2 * Φ x') = M₀ * h := by
      have h' := congr_arg (· * M₀) hv; simpa [div_mul_cancel₀ _ hM₀.ne', mul_comm h M₀] using h'
    have hsq2 := congr_arg (· ^ 2) hsq
    rw [Real.sq_sqrt (by linarith [sq_nonneg v', hΦ x']), mul_pow] at hsq2
    have hvsq : v' ^ 2 = (Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x')) ^ 2 := by
      rw [Real.sq_sqrt hrad]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hvsq with hpos | hneg
    · exact Or.inr ⟨rfl, hpos⟩
    · exact Or.inl ⟨rfl, hneg⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨rfl, ?_⟩
    · rw [neg_sq, Real.sq_sqrt hrad, sub_add_cancel, ← mul_pow,
        Real.sqrt_sq (mul_pos hM₀ hh.1).le, mul_div_cancel_left₀ _ hM₀.ne']
    · rw [Real.sq_sqrt hrad, sub_add_cancel, ← mul_pow,
        Real.sqrt_sq (mul_pos hM₀ hh.1).le, mul_div_cancel_left₀ _ hM₀.ne']

theorem hjMap_surjective_hjRegion {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 ≤ Φ x) :
    ∀ q ∈ hjRegion M₀ Φ, ∃ p, hjMap M₀ Φ p = q := by
  rintro ⟨x, h⟩ hh
  have hmem : (x, Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)) ∈ hjMap M₀ Φ ⁻¹' {(x, h)} := by
    rw [hjMap_fiber_eq hM₀ hΦ hh]; exact Or.inr rfl
  exact ⟨_, mem_singleton_iff.mp hmem⟩

theorem hjMap_image_univ_eq_hjRegion {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 < Φ x) :
    hjMap M₀ Φ '' univ = hjRegion M₀ Φ := by
  ext q; simp only [mem_image, mem_univ, true_and]
  exact ⟨fun ⟨p, hp⟩ ↦ hp ▸ hjMap_mem_hjRegion hM₀ hΦ p,
    hjMap_surjective_hjRegion hM₀ (fun x ↦ (hΦ x).le) q⟩

private theorem continuous_hjThreshold {M₀ : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) : Continuous (hjThreshold M₀ Φ) := by
  rw [show hjThreshold M₀ Φ = fun x ↦ Real.sqrt (2 * Φ x) / M₀ from funext (hjThreshold_def M₀ Φ)]
  exact (continuous_const.mul hΦ.contDiff.continuous).sqrt.div_const M₀

theorem isClosed_hjRegion {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    IsClosed (hjRegion M₀ Φ) := by
  have heq : hjRegion M₀ Φ = { p : ℝ × ℝ | hjThreshold M₀ Φ p.1 ≤ p.2 } := by
    ext ⟨x, h⟩; rw [mem_hjRegion_iff]
    exact ⟨fun hh ↦ hh.2, fun hh ↦ ⟨(hjThreshold_pos hM₀ hΦ.pos x).trans_le hh, hh⟩⟩
  rw [heq]; exact isClosed_le ((continuous_hjThreshold hΦ).comp continuous_fst) continuous_snd

theorem interior_hjRegion_eq {M₀ : ℝ} {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    interior (hjRegion M₀ Φ) = { p : ℝ × ℝ | 0 < p.2 ∧ hjThreshold M₀ Φ p.1 < p.2 } := by
  let V : Set (ℝ × ℝ) := { p : ℝ × ℝ | 0 < p.2 ∧ hjThreshold M₀ Φ p.1 < p.2 }
  have hV_open : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt ((continuous_hjThreshold hΦ).comp continuous_fst) continuous_snd)
  have hV_sub : V ⊆ hjRegion M₀ Φ := fun _ hp ↦ (mem_hjRegion_iff _ _ _).mpr ⟨hp.1, hp.2.le⟩
  refine Subset.antisymm (fun p hp ↦ ?_) (interior_maximal hV_sub hV_open)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have hp' : (p.1, p.2 - r / 2) ∈ hjRegion M₀ Φ := by
    apply hball; rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg,
      Real.dist_eq, show p.2 - r / 2 - p.2 = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  rw [mem_hjRegion_iff] at hp'; exact ⟨by linarith [hp'.1], by linarith [hp'.2]⟩

theorem frontier_hjRegion_eq {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    frontier (hjRegion M₀ Φ) = hjLocus M₀ Φ := by
  rw [frontier, (isClosed_hjRegion hM₀ hΦ).closure_eq, interior_hjRegion_eq hΦ]
  ext ⟨x, h⟩; simp only [Set.mem_sdiff, mem_hjRegion_iff, mem_ofPred_eq, mem_hjLocus_iff]
  constructor
  · rintro ⟨⟨hpos, hle⟩, hnot⟩; by_contra hne
    exact hnot ⟨hpos, lt_of_le_of_ne hle (Ne.symm hne)⟩
  · rintro rfl; exact ⟨⟨hjThreshold_pos hM₀ hΦ.pos x, le_rfl⟩, fun hlt ↦ lt_irrefl _ hlt.2⟩

theorem contDiff_hjMap {M₀ : ℝ} {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    ContDiff ℝ ∞ (hjMap M₀ Φ) := by
  have hfn : hjMap M₀ Φ = fun p : ℝ × ℝ ↦ (p.1, Real.sqrt (p.2 ^ 2 + 2 * Φ p.1) / M₀) :=
    funext fun p ↦ by rw [hjMap_def, rescaledHubble_def]
  rw [hfn]
  have harg := (contDiff_snd.pow 2).add
    ((contDiff_const (c := (2 : ℝ))).mul (hΦ.contDiff.comp contDiff_fst))
  refine contDiff_fst.prodMk ((harg.sqrt fun p ↦ ne_of_gt ?_).div_const M₀)
  dsimp only [Function.comp_apply]; linarith [sq_nonneg p.2, hΦ.pos p.1]

theorem contDiffOn_hjSignedInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) (ζ : ℝ) :
    ContDiffOn ℝ ∞ (hjSignedInv M₀ Φ ζ) (interior (hjRegion M₀ Φ)) := by
  rw [hjSignedInv_def]
  have harg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ M₀ ^ 2 * p.2 ^ 2 - 2 * Φ p.1)
      (interior (hjRegion M₀ Φ)) :=
    ((contDiff_const.mul (contDiff_snd.pow 2)).sub
      (contDiff_const.mul (hΦ.contDiff.comp contDiff_fst))).contDiffOn
  have hpos : ∀ p ∈ interior (hjRegion M₀ Φ), M₀ ^ 2 * p.2 ^ 2 - 2 * Φ p.1 ≠ 0 := fun p hp ↦ by
    rw [interior_hjRegion_eq hΦ] at hp
    have hlt := hp.2; rw [hjThreshold_def] at hlt
    linarith [two_phi_lt_sq_of_lt hM₀ (hΦ.pos p.1).le hlt]
  exact contDiff_fst.contDiffOn.prodMk (contDiffOn_const.mul (harg.sqrt hpos))

theorem contDiffOn_hjUpperInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    ContDiffOn ℝ ∞ (hjUpperInv M₀ Φ) (interior (hjRegion M₀ Φ)) := by
  rw [hjUpperInv_def]; exact contDiffOn_hjSignedInv hM₀ hΦ 1

theorem contDiffOn_hjLowerInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    ContDiffOn ℝ ∞ (hjLowerInv M₀ Φ) (interior (hjRegion M₀ Φ)) := by
  rw [hjLowerInv_def]; exact contDiffOn_hjSignedInv hM₀ hΦ (-1)

theorem mapsTo_hjMap_signedSheet {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {ζ : ℝ} :
    MapsTo (hjMap M₀ Φ) (signedSheet ζ) (interior (hjRegion M₀ Φ)) := by
  rintro ⟨x, v⟩ hv; rw [mem_signedSheet_iff] at hv
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  rw [interior_hjRegion_eq hΦ, hjMap_apply]
  refine ⟨rescaledHubble_pos hM₀ hΦ.pos (x, v), ?_⟩
  rw [hjThreshold_def, rescaledHubble_apply]
  exact div_lt_div_of_pos_right
    (Real.sqrt_lt_sqrt (by linarith [hΦ.pos x]) (by linarith [sq_pos_of_ne_zero hv_ne])) hM₀

theorem mapsTo_hjSignedInv_interior {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) :
    MapsTo (hjSignedInv M₀ Φ ζ) (interior (hjRegion M₀ Φ)) (signedSheet ζ) := by
  rintro ⟨x, h⟩ hh; rw [interior_hjRegion_eq hΦ] at hh
  have hlt : Real.sqrt (2 * Φ x) / M₀ < h := by simpa [hjThreshold_def] using hh.2
  rw [mem_signedSheet_iff, hjSignedInv_apply,
    show ζ * (ζ * Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)) =
      (ζ * ζ) * Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x) by ring, zeta_mul_self hζ, one_mul]
  exact Real.sqrt_pos.mpr (by linarith [two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hlt])

theorem leftInvOn_hjSignedInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) :
    LeftInvOn (hjSignedInv M₀ Φ ζ) (hjMap M₀ Φ) (signedSheet ζ) := by
  rintro ⟨x, v⟩ hv; rw [mem_signedSheet_iff] at hv
  rw [hjMap_apply, hjSignedInv_apply, rescaledHubble_apply]
  have hrad : M₀ ^ 2 * (Real.sqrt (v ^ 2 + 2 * Φ x) / M₀) ^ 2 - 2 * Φ x = v ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith [sq_nonneg v, hΦ.pos x])]; field_simp [hM₀.ne']; ring
  rw [hrad, Real.sqrt_sq_eq_abs]; ext
  · rfl
  · rcases hζ with rfl | rfl
    · simp [abs_of_pos (by linarith : 0 < v)]
    · simp [abs_of_neg (by linarith : v < 0)]

theorem rightInvOn_hjSignedInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) :
    RightInvOn (hjSignedInv M₀ Φ ζ) (hjMap M₀ Φ) (interior (hjRegion M₀ Φ)) := by
  rintro ⟨x, h⟩ hh
  have hh_reg := (mem_hjRegion_iff M₀ Φ (x, h)).mp (interior_subset hh)
  rw [hjThreshold_def] at hh_reg; dsimp only at hh_reg
  have hrad : 0 ≤ M₀ ^ 2 * h ^ 2 - 2 * Φ x := by
    linarith [two_phi_le_sq_of_le hM₀ (hΦ.pos x).le hh_reg.2]
  rw [hjSignedInv_apply, hjMap_apply, rescaledHubble_apply, mul_pow, zeta_sq hζ, one_mul,
    Real.sq_sqrt hrad, sub_add_cancel, ← mul_pow, Real.sqrt_sq (mul_pos hM₀ hh_reg.1).le,
    mul_div_cancel_left₀ _ hM₀.ne']

theorem mapsTo_hjMap_upperSheet {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) :
    MapsTo (hjMap M₀ Φ) upperSheet (interior (hjRegion M₀ Φ)) := fun p hp ↦
  mapsTo_hjMap_signedSheet hM₀ hΦ
    ((mem_signedSheet_iff 1 p).mpr (by rw [one_mul]; exact (mem_upperSheet_iff p).mp hp))

theorem mapsTo_hjUpperInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    MapsTo (hjUpperInv M₀ Φ) (interior (hjRegion M₀ Φ)) upperSheet := fun p hp ↦ by
  have h := (mem_signedSheet_iff 1 _).mp (mapsTo_hjSignedInv_interior hM₀ hΦ (Or.inl rfl) hp)
  rw [one_mul] at h; rw [hjUpperInv_def]; exact (mem_upperSheet_iff _).mpr h

theorem leftInvOn_hjUpperInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    LeftInvOn (hjUpperInv M₀ Φ) (hjMap M₀ Φ) upperSheet := fun p hp ↦ by
  rw [hjUpperInv_def]; exact leftInvOn_hjSignedInv hM₀ hΦ (Or.inl rfl)
    ((mem_signedSheet_iff 1 p).mpr (by rw [one_mul]; exact (mem_upperSheet_iff p).mp hp))

theorem rightInvOn_hjUpperInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    RightInvOn (hjUpperInv M₀ Φ) (hjMap M₀ Φ) (interior (hjRegion M₀ Φ)) := by
  rw [hjUpperInv_def]; exact rightInvOn_hjSignedInv hM₀ hΦ (Or.inl rfl)

theorem mapsTo_hjMap_lowerSheet {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) :
    MapsTo (hjMap M₀ Φ) lowerSheet (interior (hjRegion M₀ Φ)) := fun p hp ↦
  mapsTo_hjMap_signedSheet hM₀ hΦ
    ((mem_signedSheet_iff (-1) p).mpr (by linarith [(mem_lowerSheet_iff p).mp hp]))

theorem mapsTo_hjLowerInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    MapsTo (hjLowerInv M₀ Φ) (interior (hjRegion M₀ Φ)) lowerSheet := fun p hp ↦ by
  have h := (mem_signedSheet_iff (-1) _).mp (mapsTo_hjSignedInv_interior hM₀ hΦ (Or.inr rfl) hp)
  rw [hjLowerInv_def]; exact (mem_lowerSheet_iff _).mpr (by linarith)

theorem leftInvOn_hjLowerInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    LeftInvOn (hjLowerInv M₀ Φ) (hjMap M₀ Φ) lowerSheet := fun p hp ↦ by
  rw [hjLowerInv_def]; exact leftInvOn_hjSignedInv hM₀ hΦ (Or.inr rfl)
    ((mem_signedSheet_iff (-1) p).mpr (by linarith [(mem_lowerSheet_iff p).mp hp]))

theorem rightInvOn_hjLowerInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) :
    RightInvOn (hjLowerInv M₀ Φ) (hjMap M₀ Φ) (interior (hjRegion M₀ Φ)) := by
  rw [hjLowerInv_def]; exact rightInvOn_hjSignedInv hM₀ hΦ (Or.inr rfl)

theorem hjMap_image_inter_hjLocus {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x) (O : Set (ℝ × ℝ)) :
    hjMap M₀ Φ '' O ∩ hjLocus M₀ Φ = hjMap M₀ Φ '' (O ∩ zeroSection) := by
  ext q; simp only [mem_inter_iff, mem_image, mem_hjLocus_iff]
  constructor
  · rintro ⟨⟨p, hpO, rfl⟩, hloc⟩
    have hp_pre : p ∈ hjMap M₀ Φ ⁻¹' hjLocus M₀ Φ := (mem_hjLocus_iff _ _ _).mpr hloc
    rw [hjMap_preimage_hjLocus_eq_zeroSection hM₀.ne' hΦ] at hp_pre
    exact ⟨p, ⟨hpO, hp_pre⟩, rfl⟩
  · rintro ⟨⟨x, v⟩, ⟨hpO, hv⟩, rfl⟩; rw [mem_zeroSection_iff] at hv; change v = 0 at hv; subst hv
    exact ⟨⟨(x, 0), hpO, rfl⟩, by rw [hjMap_zeroSection]⟩

theorem hjMap_image_disjoint_hjLocus_of_disjoint_zeroSection {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 ≤ Φ x) {O : Set (ℝ × ℝ)} (hO : Disjoint O zeroSection) :
    hjMap M₀ Φ '' O ∩ hjLocus M₀ Φ = ∅ := by
  rw [hjMap_image_inter_hjLocus hM₀ hΦ O, hO.inter_eq, image_empty]

theorem hjMap_image_disjoint_hjLocus_of_isRegularSubmanifold {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 ≤ Φ x) {O : Set (ℝ × ℝ)} (hO : IsRegularSubmanifold O) :
    hjMap M₀ Φ '' O ∩ hjLocus M₀ Φ = ∅ :=
  hjMap_image_disjoint_hjLocus_of_disjoint_zeroSection hM₀ hΦ
    ((isRegularSubmanifold_def O).mp hO).2.2

/-! ### 2. Local `(Φ, H)` coordinates on noncritical phase-space sheets (`rem:hphi`) -/

/-- The coordinate map `(x, v) ↦ (Φ(x), H(x, v))` on phase space (`rem:hphi`). -/
noncomputable def phiHMap (M₀ : ℝ) (Φ : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Φ p.1, rescaledHubble M₀ Φ p)

theorem phiHMap_def (M₀ : ℝ) (Φ : ℝ → ℝ) :
    phiHMap M₀ Φ = fun p ↦ (Φ p.1, rescaledHubble M₀ Φ p) := by rfl

@[simp]
theorem phiHMap_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (x v : ℝ) :
    phiHMap M₀ Φ (x, v) = (Φ x, rescaledHubble M₀ Φ (x, v)) := by rfl

/-- The local inverse `(φ, h) ↦ ((Φ|_K)⁻¹(φ), ζ √(M₀² h² - 2 φ))` of `phiHMap` (`rem:hphi`). -/
noncomputable def phiHInv (M₀ : ℝ) (Φ : ℝ → ℝ) (K : Set ℝ) (ζ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (Function.invFunOn Φ K q.1, ζ * Real.sqrt (M₀ ^ 2 * q.2 ^ 2 - 2 * q.1))

theorem phiHInv_def (M₀ : ℝ) (Φ : ℝ → ℝ) (K : Set ℝ) (ζ : ℝ) :
    phiHInv M₀ Φ K ζ = fun q ↦
      (Function.invFunOn Φ K q.1, ζ * Real.sqrt (M₀ ^ 2 * q.2 ^ 2 - 2 * q.1)) := by rfl

@[simp]
theorem phiHInv_apply (M₀ : ℝ) (Φ : ℝ → ℝ) (K : Set ℝ) (ζ φ h : ℝ) :
    phiHInv M₀ Φ K ζ (φ, h) =
      (Function.invFunOn Φ K φ, ζ * Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * φ)) := by rfl

/-- The signed sheet `K × ℝ_ζ = {(x, v) | x ∈ K ∧ 0 < ζ v}` inside `(Noncrit Φ) × ℝ^×`. -/
def phiHDomain (K : Set ℝ) (ζ : ℝ) : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ K ∧ 0 < ζ * p.2 }

theorem phiHDomain_def (K : Set ℝ) (ζ : ℝ) :
    phiHDomain K ζ = { p : ℝ × ℝ | p.1 ∈ K ∧ 0 < ζ * p.2 } := by rfl

@[simp]
theorem mem_phiHDomain_iff (K : Set ℝ) (ζ : ℝ) (p : ℝ × ℝ) :
    p ∈ phiHDomain K ζ ↔ p.1 ∈ K ∧ 0 < ζ * p.2 := Iff.rfl

/-- The image strip `{(φ, h) ∈ Φ(K) × ℝ_{>0} | √(2φ) / M₀ < h}` in the `(φ, h)` plane. -/
def phiHStrip (M₀ : ℝ) (Φ : ℝ → ℝ) (K : Set ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | q.1 ∈ Φ '' K ∧ 0 < q.2 ∧ Real.sqrt (2 * q.1) / M₀ < q.2 }

theorem phiHStrip_def (M₀ : ℝ) (Φ : ℝ → ℝ) (K : Set ℝ) :
    phiHStrip M₀ Φ K =
      { q : ℝ × ℝ | q.1 ∈ Φ '' K ∧ 0 < q.2 ∧ Real.sqrt (2 * q.1) / M₀ < q.2 } := by rfl

@[simp]
theorem mem_phiHStrip_iff (M₀ : ℝ) (Φ : ℝ → ℝ) (K : Set ℝ) (q : ℝ × ℝ) :
    q ∈ phiHStrip M₀ Φ K ↔
      q.1 ∈ Φ '' K ∧ 0 < q.2 ∧ Real.sqrt (2 * q.1) / M₀ < q.2 := Iff.rfl

theorem isRegularCurve_of_noncrit {K : Set ℝ} (hK : IsNondegInterval K) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) (hKnc : K ⊆ noncritSet Φ) : IsRegularCurve K Φ := by
  refine (isRegularCurve_def K Φ).mpr ⟨hK, hΦ.contDiff.contDiffOn, fun x hx ↦ ?_⟩
  rw [(hΦ.contDiff.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt.derivWithin
    (hK.uniqueDiffOn x hx)]
  exact (mem_noncritSet_iff Φ x).mp (hKnc hx)

theorem contDiff_phiHMap {M₀ : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) : ContDiff ℝ ∞ (phiHMap M₀ Φ) := by
  have hfn : phiHMap M₀ Φ = fun p : ℝ × ℝ ↦ (Φ p.1, Real.sqrt (p.2 ^ 2 + 2 * Φ p.1) / M₀) := by
    rw [phiHMap_def]; funext p; rw [rescaledHubble_def]
  rw [hfn]
  have harg := (contDiff_snd.pow 2).add
    ((contDiff_const (c := (2 : ℝ))).mul (hΦ.contDiff.comp contDiff_fst))
  refine (hΦ.contDiff.comp contDiff_fst).prodMk ((harg.sqrt fun p ↦ ne_of_gt ?_).div_const M₀)
  dsimp only [Function.comp_apply]; linarith [sq_nonneg p.2, hΦ.pos p.1]

theorem contDiffOn_phiHInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {K : Set ℝ} (hK : IsNondegInterval K) (hKnc : K ⊆ noncritSet Φ) (ζ : ℝ) :
    ContDiffOn ℝ ∞ (phiHInv M₀ Φ K ζ) (phiHStrip M₀ Φ K) := by
  have hreg := isRegularCurve_of_noncrit hK hΦ hKnc
  have hinv_cd : ContDiffOn ℝ ∞ (Function.invFunOn Φ K) (Φ '' K) :=
    (contDiffOn_timeParamFn hreg).congr fun φ _ ↦ (timeParamFn_apply K Φ φ).symm
  have hfst : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ Function.invFunOn Φ K q.1)
      (phiHStrip M₀ Φ K) := hinv_cd.comp contDiff_fst.contDiffOn fun _ hq ↦ hq.1
  have harg : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ ↦ M₀ ^ 2 * q.2 ^ 2 - 2 * q.1)
      (phiHStrip M₀ Φ K) :=
    ((contDiff_const.mul (contDiff_snd.pow 2)).sub (contDiff_const.mul contDiff_fst)).contDiffOn
  have hpos : ∀ q ∈ phiHStrip M₀ Φ K, M₀ ^ 2 * q.2 ^ 2 - 2 * q.1 ≠ 0 := by
    rintro ⟨φ, h⟩ ⟨⟨x, _, rfl⟩, _, hgt⟩; dsimp only at hgt ⊢
    linarith [two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hgt]
  rw [phiHInv_def]; exact hfst.prodMk (contDiffOn_const.mul (harg.sqrt hpos))

theorem mapsTo_phiHMap {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    (K : Set ℝ) {ζ : ℝ} :
    MapsTo (phiHMap M₀ Φ) (phiHDomain K ζ) (phiHStrip M₀ Φ K) := by
  rintro ⟨x, v⟩ ⟨hx, hv⟩; have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv
  rw [mem_phiHStrip_iff, phiHMap_apply]
  refine ⟨⟨x, hx, rfl⟩, rescaledHubble_pos hM₀ hΦ.pos (x, v), ?_⟩
  rw [rescaledHubble_apply]
  exact div_lt_div_of_pos_right
    (Real.sqrt_lt_sqrt (by linarith [hΦ.pos x]) (by linarith [sq_pos_of_ne_zero hv_ne])) hM₀

theorem mapsTo_phiHInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {K : Set ℝ} (hK : IsNondegInterval K) (hKnc : K ⊆ noncritSet Φ) {ζ : ℝ}
    (hζ : ζ = 1 ∨ ζ = -1) :
    MapsTo (phiHInv M₀ Φ K ζ) (phiHStrip M₀ Φ K) (phiHDomain K ζ) := by
  have hreg := isRegularCurve_of_noncrit hK hΦ hKnc
  rintro ⟨φ, h⟩ ⟨⟨x, hx, rfl⟩, _, hgt⟩; dsimp only at hgt
  rw [mem_phiHDomain_iff, phiHInv_apply]; refine ⟨?_, ?_⟩
  · simpa only [← timeParamFn_apply] using mapsTo_timeParamFn hreg ⟨x, hx, rfl⟩
  · rw [show ζ * (ζ * Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x)) =
      (ζ * ζ) * Real.sqrt (M₀ ^ 2 * h ^ 2 - 2 * Φ x) by ring, zeta_mul_self hζ, one_mul]
    exact Real.sqrt_pos.mpr (by linarith [two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hgt])

theorem leftInvOn_phiHInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {K : Set ℝ} (hK : IsNondegInterval K) (hKnc : K ⊆ noncritSet Φ) {ζ : ℝ}
    (hζ : ζ = 1 ∨ ζ = -1) :
    LeftInvOn (phiHInv M₀ Φ K ζ) (phiHMap M₀ Φ) (phiHDomain K ζ) := by
  have hreg := isRegularCurve_of_noncrit hK hΦ hKnc
  rintro ⟨x, v⟩ ⟨hx, hv⟩
  rw [phiHMap_apply, phiHInv_apply, ← timeParamFn_apply K Φ (Φ x),
    timeParamFn_leftInvOn hreg hx, rescaledHubble_apply]
  have hrad : M₀ ^ 2 * (Real.sqrt (v ^ 2 + 2 * Φ x) / M₀) ^ 2 - 2 * Φ x = v ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith [sq_nonneg v, hΦ.pos x])]; field_simp [hM₀.ne']; ring
  rw [hrad, Real.sqrt_sq_eq_abs]; ext
  · rfl
  · rcases hζ with rfl | rfl
    · simp [abs_of_pos (by linarith : 0 < v)]
    · simp [abs_of_neg (by linarith : v < 0)]

theorem rightInvOn_phiHInv {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {K : Set ℝ} (hK : IsNondegInterval K) (hKnc : K ⊆ noncritSet Φ) {ζ : ℝ}
    (hζ : ζ = 1 ∨ ζ = -1) :
    RightInvOn (phiHInv M₀ Φ K ζ) (phiHMap M₀ Φ) (phiHStrip M₀ Φ K) := by
  have hreg := isRegularCurve_of_noncrit hK hΦ hKnc
  rintro ⟨φ, h⟩ ⟨⟨x, hx, rfl⟩, hh_pos, hgt⟩; dsimp only at hgt hh_pos
  have hrad : 0 ≤ M₀ ^ 2 * h ^ 2 - 2 * Φ x := by
    linarith [two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hgt]
  have hinv : Function.invFunOn Φ K (Φ x) = x := by
    rw [← timeParamFn_apply]; exact timeParamFn_leftInvOn hreg hx
  rw [phiHInv_apply, hinv, phiHMap_apply, rescaledHubble_apply, mul_pow, zeta_sq hζ, one_mul,
    Real.sq_sqrt hrad, sub_add_cancel, ← mul_pow, Real.sqrt_sq (mul_pos hM₀ hh_pos).le,
    mul_div_cancel_left₀ _ hM₀.ne']

theorem derivWithin_invFunOn_eq_inv_deriv {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {K : Set ℝ} (hK : IsNondegInterval K) (hKnc : K ⊆ noncritSet Φ)
    {φ : ℝ} (hφ : φ ∈ Φ '' K) :
    derivWithin (Function.invFunOn Φ K) (Φ '' K) φ =
      (deriv Φ (Function.invFunOn Φ K φ))⁻¹ := by
  have hreg := isRegularCurve_of_noncrit hK hΦ hKnc
  have hcongr : derivWithin (Function.invFunOn Φ K) (Φ '' K) φ =
      derivWithin (timeParamFn K Φ) (Φ '' K) φ :=
    derivWithin_congr (fun _ _ ↦ (timeParamFn_apply K Φ _).symm) (timeParamFn_apply K Φ φ).symm
  rw [hcongr, derivWithin_timeParamFn hreg hφ, speedFn_apply, timeParamFn_apply]
  have hxK : Function.invFunOn Φ K φ ∈ K := by
    rw [← timeParamFn_apply]; exact mapsTo_timeParamFn hreg hφ
  rw [(hΦ.contDiff.differentiable (by simp) _).hasDerivAt.hasDerivWithinAt.derivWithin
    (hK.uniqueDiffOn _ hxK)]

/-- The signed Hamilton–Jacobi equation in local `(φ, h)` coordinates (`single.tex:1748`). -/
theorem isSignedHJFunction_phi_coords {M₀ : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {K J : Set ℝ} (hK : IsNondegInterval K)
    (hKnc : K ⊆ noncritSet Φ) (hJ : IsNondegInterval J) (hJK : J ⊆ K)
    {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) (H : ℝ → ℝ) :
    IsSignedHJFunction M₀ Φ (-ζ) J H ↔
      ContDiffOn ℝ 1 (fun φ ↦ H (Function.invFunOn Φ K φ)) (Φ '' J) ∧
      (∀ φ ∈ Φ '' J, 0 < H (Function.invFunOn Φ K φ)) ∧
      ∀ φ ∈ Φ '' J,
        derivWithin (fun ψ ↦ H (Function.invFunOn Φ K ψ)) (Φ '' J) φ =
          -(ζ / M₀) * Real.sqrt (H (Function.invFunOn Φ K φ) ^ 2 - 2 * φ / M₀ ^ 2) /
            deriv Φ (Function.invFunOn Φ K φ) := by
  have hregK := isRegularCurve_of_noncrit hK hΦ hKnc
  have hJimg := isNondegInterval_image_of_isRegularCurve
    (isRegularCurve_of_noncrit hJ hΦ (hJK.trans hKnc))
  have hinv_eq : ∀ x ∈ J, Function.invFunOn Φ K (Φ x) = x := fun x hx ↦ by
    rw [← timeParamFn_apply]; exact timeParamFn_leftInvOn hregK (hJK hx)
  have hinv_cd : ContDiffOn ℝ ∞ (Function.invFunOn Φ K) (Φ '' J) :=
    ((contDiffOn_timeParamFn hregK).mono (image_mono hJK)).congr
      fun φ _ ↦ (timeParamFn_apply K Φ φ).symm
  have hmaps_inv : MapsTo (Function.invFunOn Φ K) (Φ '' J) J := by
    rintro _ ⟨x, hx, rfl⟩; rwa [hinv_eq x hx]
  have hd_inv : ∀ x ∈ J,
      HasDerivWithinAt (Function.invFunOn Φ K) (deriv Φ x)⁻¹ (Φ '' J) (Φ x) := by
    intro x hx
    have hΦhas : HasDerivWithinAt (Function.invFunOn Φ K)
        (derivWithin (Function.invFunOn Φ K) (Φ '' K) (Φ x)) (Φ '' K) (Φ x) :=
      (((contDiffOn_timeParamFn hregK).congr
        (fun φ _ ↦ (timeParamFn_apply K Φ φ).symm)).differentiableOn
        (by simp) (Φ x) ⟨x, hJK hx, rfl⟩).hasDerivWithinAt
    have hmono := hΦhas.mono (image_mono hJK)
    rwa [derivWithin_invFunOn_eq_inv_deriv hΦ hK hKnc ⟨x, hJK hx, rfl⟩, hinv_eq x hx] at hmono
  rw [isSignedHJFunction_def]; constructor
  · rintro ⟨_, _, hH_cd, hH_pos, hH_eq⟩
    refine ⟨hH_cd.comp (hinv_cd.of_le (by simp)) hmaps_inv,
      fun φ hφ ↦ by rcases hφ with ⟨x, hx, rfl⟩; rw [hinv_eq x hx]; exact hH_pos x hx, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hdH := (hH_cd.differentiableOn one_ne_zero x hx).hasDerivWithinAt
    rw [← hinv_eq x hx] at hdH
    have hcomp := hdH.comp (Φ x) (hd_inv x hx) hmaps_inv
    rw [Function.comp_def] at hcomp
    rw [hcomp.derivWithin (hJimg.uniqueDiffOn (Φ x) ⟨x, hx, rfl⟩), hinv_eq x hx, hH_eq x hx,
      neg_div]
    ring
  · rintro ⟨hh_cd, hh_pos, hh_eq⟩
    refine ⟨zeta_neg_mem hζ, hJ, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · exact (hh_cd.comp ((hΦ.contDiff.of_le (by simp)).contDiffOn) (mapsTo_image Φ J)).congr
        fun y hy ↦ by dsimp only [Function.comp_apply]; rw [hinv_eq y hy]
    · have h := hh_pos (Φ x) ⟨x, hx, rfl⟩; rwa [hinv_eq x hx] at h
    · have hh_d := (hh_cd.differentiableOn one_ne_zero (Φ x) ⟨x, hx, rfl⟩).hasDerivWithinAt
      have hΦ_d := (hΦ.contDiff.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt (s := J)
      have hcomp : HasDerivWithinAt H
          (derivWithin (fun ψ ↦ H (Function.invFunOn Φ K ψ)) (Φ '' J) (Φ x) * deriv Φ x)
          J x :=
        (hh_d.comp x hΦ_d (mapsTo_image Φ J)).congr
          (fun y hy ↦ (congrArg H (hinv_eq y hy)).symm) (congrArg H (hinv_eq x hx)).symm
      have hd_eq : derivWithin H J x =
          derivWithin (fun ψ ↦ H (Function.invFunOn Φ K ψ)) (Φ '' J) (Φ x) * deriv Φ x :=
        hcomp.derivWithin (hJ.uniqueDiffOn x hx)
      have heq := hh_eq (Φ x) ⟨x, hx, rfl⟩; rw [hinv_eq x hx] at heq
      rw [hd_eq, heq, div_mul_cancel₀ _ ((mem_noncritSet_iff Φ x).mp (hKnc (hJK hx))), neg_div]

/-! ### 3. Hamilton–Jacobi equation, sharp threshold, Erratum #1, and `C^∞` bootstrap -/

/-- Sharp threshold bound (`single.tex:1615`, corrected from `√(2Φ)/(2 M₀)` to `√(2Φ)/M₀`). -/
theorem hjThreshold_le_of_isHJFunction {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x) {J : Set ℝ} {H : ℝ → ℝ} (hH : IsHJFunction M₀ Φ J H) :
    ∀ x ∈ J, hjThreshold M₀ Φ x ≤ H x := by
  rcases (isHJFunction_def M₀ Φ J H).mp hH with ⟨_, _, _, heq⟩; intro x hx
  have hT : hjThreshold M₀ Φ x = Real.sqrt (2 * Φ x / M₀ ^ 2) := by
    rw [hjThreshold_def, Real.sqrt_div (by linarith [hΦ x]), Real.sqrt_sq hM₀.le]
  rw [heq x hx, hT]
  exact Real.sqrt_le_sqrt
    (by linarith [mul_nonneg (sq_nonneg M₀) (sq_nonneg (derivWithin H J x))])

theorem hjMap_graph_subset_hjRegion_of_isHJFunction {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ} (hH : IsHJFunction M₀ Φ J H) :
    ∀ x ∈ J, (x, H x) ∈ hjRegion M₀ Φ := fun x hx ↦
  (mem_hjRegion_iff _ _ _).mpr ⟨((isHJFunction_def M₀ Φ J H).mp hH).2.2.1 x hx,
    hjThreshold_le_of_isHJFunction hM₀ (fun y ↦ (hΦ.pos y).le) hH x hx⟩

theorem derivWithin_eq_zero_iff_eq_hjThreshold {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x) {J : Set ℝ} {H : ℝ → ℝ} (hH : IsHJFunction M₀ Φ J H)
    {x : ℝ} (hx : x ∈ J) :
    derivWithin H J x = 0 ↔ H x = hjThreshold M₀ Φ x := by
  rcases (isHJFunction_def M₀ Φ J H).mp hH with ⟨_, _, hpos, heq⟩; have hΦx := hΦ x
  have hrad : 0 ≤ M₀ ^ 2 * derivWithin H J x ^ 2 + 2 * Φ x / M₀ ^ 2 := by positivity
  have hsq : H x ^ 2 = M₀ ^ 2 * derivWithin H J x ^ 2 + 2 * Φ x / M₀ ^ 2 := by
    rw [heq x hx, Real.sq_sqrt hrad]
  have htsq : hjThreshold M₀ Φ x ^ 2 = 2 * Φ x / M₀ ^ 2 := by
    rw [hjThreshold_def, div_pow, Real.sq_sqrt (by linarith)]
  constructor
  · intro hd; have heq2 : H x ^ 2 = hjThreshold M₀ Φ x ^ 2 := by rw [hsq, htsq, hd]; ring
    rw [hjThreshold_def] at heq2 ⊢
    exact (sq_eq_sq₀ (hpos x hx).le (div_nonneg (Real.sqrt_nonneg _) hM₀.le)).mp heq2
  · intro hval; have heq2 : H x ^ 2 = hjThreshold M₀ Φ x ^ 2 := by rw [hval]
    rw [hsq, htsq] at heq2
    rcases mul_eq_zero.mp (show M₀ ^ 2 * derivWithin H J x ^ 2 = 0 by linarith) with hM | hd
    · exact absurd (sq_eq_zero_iff.mp hM) hM₀.ne'
    · exact sq_eq_zero_iff.mp hd

theorem derivWithin_ne_zero_iff_gt_hjThreshold {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : ∀ x, 0 ≤ Φ x) {J : Set ℝ} {H : ℝ → ℝ} (hH : IsHJFunction M₀ Φ J H)
    {x : ℝ} (hx : x ∈ J) :
    derivWithin H J x ≠ 0 ↔ hjThreshold M₀ Φ x < H x := by
  rw [ne_eq, derivWithin_eq_zero_iff_eq_hjThreshold hM₀ hΦ hH hx]
  have hle := hjThreshold_le_of_isHJFunction hM₀ hΦ hH x hx
  exact ⟨fun hne ↦ lt_of_le_of_ne hle (Ne.symm hne), fun hlt ↦ hlt.ne'⟩

/-- Characterization of regular Hamilton–Jacobi functions (`H > √(2Φ)/M₀`, correcting `H > 2Φ`
at `single.tex:1655`). -/
theorem isRegularHJFunction_iff_gt_threshold {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ} (hH : IsHJFunction M₀ Φ J H) :
    IsRegularHJFunction M₀ Φ J H ↔ ∀ x ∈ J, hjThreshold M₀ Φ x < H x := by
  rw [isRegularHJFunction_def]
  exact ⟨fun ⟨_, hne⟩ x hx ↦ (derivWithin_ne_zero_iff_gt_hjThreshold hM₀
      (fun y ↦ (hΦ.pos y).le) hH hx).mp (hne x hx),
    fun hgt ↦ ⟨hH, fun x hx ↦ (derivWithin_ne_zero_iff_gt_hjThreshold hM₀
      (fun y ↦ (hΦ.pos y).le) hH hx).mpr (hgt x hx)⟩⟩

theorem isRegularHJFunction_iff_graph_disjoint_hjLocus {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ}
    (hH : IsHJFunction M₀ Φ J H) :
    IsRegularHJFunction M₀ Φ J H ↔ (fun x ↦ (x, H x)) '' J ∩ hjLocus M₀ Φ = ∅ := by
  rw [isRegularHJFunction_def]; constructor
  · rintro ⟨_, hne⟩; ext ⟨x, y⟩
    simp only [mem_inter_iff, mem_image, mem_hjLocus_iff, mem_empty_iff_false, iff_false]
    rintro ⟨⟨x', hx', hxy⟩, hloc⟩; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hxy
    exact hne x' hx'
      ((derivWithin_eq_zero_iff_eq_hjThreshold hM₀ (fun y ↦ (hΦ.pos y).le) hH hx').mpr hloc)
  · intro hdisj; refine ⟨hH, fun x hx hd ↦ ?_⟩
    have hmem : (x, H x) ∈ (fun t ↦ (t, H t)) '' J ∩ hjLocus M₀ Φ :=
      ⟨⟨x, hx, rfl⟩, (mem_hjLocus_iff _ _ _).mpr
        ((derivWithin_eq_zero_iff_eq_hjThreshold hM₀ (fun y ↦ (hΦ.pos y).le) hH hx).mp hd)⟩
    rw [hdisj] at hmem; exact hmem

theorem isRegularHJFunction_iff_graph_subset_interior_hjRegion {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ}
    (hH : IsHJFunction M₀ Φ J H) :
    IsRegularHJFunction M₀ Φ J H ↔ ∀ x ∈ J, (x, H x) ∈ interior (hjRegion M₀ Φ) := by
  rw [isRegularHJFunction_iff_gt_threshold hM₀ hΦ hH]
  have hpos := ((isHJFunction_def M₀ Φ J H).mp hH).2.2.1; constructor
  · intro hgt x hx; rw [interior_hjRegion_eq hΦ]; exact ⟨hpos x hx, hgt x hx⟩
  · intro hint x hx; have h := hint x hx; rw [interior_hjRegion_eq hΦ] at h; exact h.2

/-- Equivalence with the rescaled Hamilton–Jacobi equation for `Ĥ = M₀ H` (`rem:hatHJ`). -/
theorem isHJFunction_iff_hatHJ {M₀ : ℝ} (hM₀ : 0 < M₀) (Φ : ℝ → ℝ) (J : Set ℝ) (H : ℝ → ℝ) :
    IsHJFunction M₀ Φ J H ↔
      IsNondegInterval J ∧ ContDiffOn ℝ 1 (fun x ↦ M₀ * H x) J ∧
      (∀ x ∈ J, 0 < M₀ * H x) ∧
      ∀ x ∈ J,
        M₀ * H x = Real.sqrt (M₀ ^ 2 * derivWithin (fun y ↦ M₀ * H y) J x ^ 2 + 2 * Φ x) := by
  rw [isHJFunction_def]; constructor
  · rintro ⟨hJ, hcd, hpos, heq⟩
    refine ⟨hJ, contDiffOn_const.mul hcd, fun x hx ↦ mul_pos hM₀ (hpos x hx), fun x hx ↦ ?_⟩
    rw [derivWithin_const_mul_field]
    have hrad : M₀ ^ 2 * (M₀ * derivWithin H J x) ^ 2 + 2 * Φ x =
        M₀ ^ 2 * (M₀ ^ 2 * derivWithin H J x ^ 2 + 2 * Φ x / M₀ ^ 2) := by field_simp [hM₀.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg M₀), Real.sqrt_sq hM₀.le, ← heq x hx]
  · rintro ⟨hJ, hcd, hpos, heq⟩
    have hcdH : ContDiffOn ℝ 1 H J := ((contDiffOn_const (c := M₀⁻¹)).mul hcd).congr
      fun x _ ↦ by field_simp [hM₀.ne']
    refine ⟨hJ, hcdH, fun x hx ↦ (mul_pos_iff_of_pos_left hM₀).mp (hpos x hx), fun x hx ↦ ?_⟩
    have h := heq x hx; rw [derivWithin_const_mul_field] at h
    have hrad : M₀ ^ 2 * (M₀ * derivWithin H J x) ^ 2 + 2 * Φ x =
        M₀ ^ 2 * (M₀ ^ 2 * derivWithin H J x ^ 2 + 2 * Φ x / M₀ ^ 2) := by field_simp [hM₀.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg M₀), Real.sqrt_sq hM₀.le] at h
    exact mul_left_cancel₀ hM₀.ne' h

/-- Erratum #1a (`single.tex:1655`): `H(x) = √2 cosh(x)` is a regular HJ function for `M₀ = 1`,
`Φ = 1` on `(0, 1)`, yet `H(1/10) ≤ 2 Φ(1/10)`. -/
theorem erratum_hjRegular_not_gt_two_phi :
    let Φ : ℝ → ℝ := fun _ ↦ 1
    let H : ℝ → ℝ := fun x ↦ Real.sqrt 2 * Real.cosh x
    IsRegularHJFunction 1 Φ (Ioo 0 1) H ∧ ¬ (H (1 / 10) > 2 * Φ (1 / 10)) := by
  intro Φ H
  have hI : IsNondegInterval (Ioo (0 : ℝ) 1) := (isNondegInterval_def _).mpr
    ⟨ordConnected_Ioo, ⟨1 / 4, ⟨by norm_num, by norm_num⟩, 1 / 2, ⟨by norm_num, by norm_num⟩,
      by norm_num⟩⟩
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, derivWithin H (Ioo 0 1) x = Real.sqrt 2 * Real.sinh x :=
    fun x hx ↦ ((Real.hasDerivAt_cosh x).const_mul (Real.sqrt 2)).hasDerivWithinAt.derivWithin
      (hI.uniqueDiffOn x hx)
  refine ⟨(isRegularHJFunction_def _ _ _ _).mpr ⟨(isHJFunction_def _ _ _ _).mpr
      ⟨hI, contDiffOn_const.mul (contDiff_id.contDiffOn.cosh),
        fun x _ ↦ mul_pos (Real.sqrt_pos.mpr two_pos) (Real.cosh_pos x), fun x hx ↦ ?_⟩,
      fun x hx ↦ ?_⟩, ?_⟩
  · rw [hderiv x hx]; dsimp only [Φ]
    have hrad : (1 : ℝ) ^ 2 * (Real.sqrt 2 * Real.sinh x) ^ 2 + 2 * 1 / 1 ^ 2 =
        (Real.sqrt 2 * Real.cosh x) ^ 2 := by
      have hc := Real.cosh_sq' x
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    rw [hrad, Real.sqrt_sq (mul_pos (Real.sqrt_pos.mpr two_pos) (Real.cosh_pos x)).le]
  · rw [hderiv x hx]; exact mul_ne_zero (Real.sqrt_pos.mpr two_pos).ne'
      (Real.sinh_pos_iff.mpr hx.1).ne'
  · have hexp_pow : Real.exp (1 / 10 : ℝ) ^ 10 < (6 / 5 : ℝ) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    have hexp_lt : Real.exp (1 / 10 : ℝ) < 6 / 5 := by
      by_contra! hle
      exact absurd (pow_le_pow_left₀ (by positivity) hle 10) (not_le_of_gt hexp_pow)
    have hexp_neg_lt : Real.exp (-(1 / 10 : ℝ)) < 1 := by
      rw [Real.exp_neg, inv_lt_one_iff₀]; exact Or.inr (Real.one_lt_exp_iff.mpr (by norm_num))
    have hcosh_lt : Real.cosh (1 / 10 : ℝ) < 11 / 10 := by rw [Real.cosh_eq]; linarith
    have h11_lt : (11 / 10 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hH_lt : H (1 / 10) < 2 := calc
      Real.sqrt 2 * Real.cosh (1 / 10) < Real.sqrt 2 * (11 / 10) :=
        mul_lt_mul_of_pos_left hcosh_lt (Real.sqrt_pos.mpr two_pos)
      _ < Real.sqrt 2 * Real.sqrt 2 := mul_lt_mul_of_pos_left h11_lt (Real.sqrt_pos.mpr two_pos)
      _ = 2 := Real.mul_self_sqrt (by norm_num)
    dsimp only [Φ]; linarith

/-- Erratum #1b (`single.tex:1655`): `H = √(1/2)` satisfies the HJ equation and `H > 2Φ` for
`M₀ = 1`, `Φ = 1/4` on `ℝ`, yet `H` is not a regular HJ function (`H' = 0`). -/
theorem erratum_gt_two_phi_not_hjRegular :
    let Φ : ℝ → ℝ := fun _ ↦ 1 / 4
    let H : ℝ → ℝ := fun _ ↦ Real.sqrt (1 / 2)
    IsHJFunction 1 Φ univ H ∧ (∀ x, 2 * Φ x < H x) ∧ ¬ IsRegularHJFunction 1 Φ univ H := by
  intro Φ H
  have hI : IsNondegInterval (univ : Set ℝ) :=
    (isNondegInterval_def _).mpr ⟨ordConnected_univ, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩⟩
  have hd : ∀ x : ℝ, derivWithin H univ x = 0 := fun x ↦ by
    rw [derivWithin_univ]; exact deriv_const x (Real.sqrt (1 / 2))
  refine ⟨(isHJFunction_def _ _ _ _).mpr ⟨hI, contDiffOn_const,
      fun _ _ ↦ Real.sqrt_pos.mpr (by norm_num), fun x _ ↦ ?_⟩, fun x ↦ ?_, fun hreg ↦ ?_⟩
  · rw [hd x]; dsimp only [Φ, H]; norm_num
  · dsimp only [Φ, H]; rw [Real.lt_sqrt (by norm_num)]; norm_num
  · exact ((isRegularHJFunction_def _ _ _ _).mp hreg).2 0 (mem_univ _) (hd 0)

/-- Erratum #1c (`single.tex:1622`): `H = √2` satisfies the HJ equation for `M₀ = 1`, `Φ = 1` on
`ℝ` and `H'(0) = 0`, yet `H(0) ≠ √(2 Φ(0)) / (2 M₀)`. -/
theorem erratum_hjSing_ne_half_threshold :
    let Φ : ℝ → ℝ := fun _ ↦ 1
    let H : ℝ → ℝ := fun _ ↦ Real.sqrt 2
    IsHJFunction 1 Φ univ H ∧ derivWithin H univ 0 = 0 ∧
      H 0 ≠ Real.sqrt (2 * Φ 0) / (2 * 1) := by
  intro Φ H
  have hI : IsNondegInterval (univ : Set ℝ) :=
    (isNondegInterval_def _).mpr ⟨ordConnected_univ, ⟨0, mem_univ _, 1, mem_univ _, zero_ne_one⟩⟩
  have hd : ∀ x : ℝ, derivWithin H univ x = 0 := fun x ↦ by
    rw [derivWithin_univ]; exact deriv_const x (Real.sqrt 2)
  refine ⟨(isHJFunction_def _ _ _ _).mpr ⟨hI, contDiffOn_const,
      fun _ _ ↦ Real.sqrt_pos.mpr two_pos, fun x _ ↦ ?_⟩, hd 0, ?_⟩
  · rw [hd x]; dsimp only [Φ, H]; norm_num
  · dsimp only [Φ, H]; have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    linarith [show Real.sqrt (2 * 1) / (2 * 1) = Real.sqrt 2 / 2 by norm_num]

private theorem exists_sign_mul_pos_of_continuousOn_ne_zero {K : Set ℝ}
    (hK : IsNondegInterval K) {f : ℝ → ℝ} (hf : ContinuousOn f K)
    (hne : ∀ x ∈ K, f x ≠ 0) :
    ∃ ξ : ℝ, (ξ = 1 ∨ ξ = -1) ∧ ∀ x ∈ K, 0 < ξ * f x := by
  obtain ⟨x₀, hx₀⟩ := hK.nonempty
  have hord := (hK.isPreconnected.image f hf).ordConnected
  have hsame : ∀ x ∈ K, 0 < f x₀ ↔ 0 < f x := fun x hx ↦ by
    constructor <;> intro hpos <;> by_contra! hle
    · obtain ⟨y, hyK, hy0⟩ := hord.out ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
        ⟨(lt_of_le_of_ne hle (hne x hx)).le, hpos.le⟩
      exact hne y hyK hy0
    · obtain ⟨y, hyK, hy0⟩ := hord.out ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩
        ⟨(lt_of_le_of_ne hle (hne x₀ hx₀)).le, hpos.le⟩
      exact hne y hyK hy0
  by_cases h0 : 0 < f x₀
  · exact ⟨1, Or.inl rfl, fun x hx ↦ by simpa only [one_mul] using (hsame x hx).mp h0⟩
  · refine ⟨-1, Or.inr rfl, fun x hx ↦ ?_⟩
    have hneg := lt_of_le_of_ne (not_lt.mp (mt (hsame x hx).mpr h0)) (hne x hx)
    linarith

theorem isSignedHJFunction_of_isHJFunction_of_derivWithin_ne_zero {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : ∀ x, 0 ≤ Φ x) {J K : Set ℝ} {H : ℝ → ℝ}
    (hH : IsHJFunction M₀ Φ J H) (hK : IsNondegInterval K) (hKJ : K ⊆ J)
    (hne : ∀ x ∈ K, derivWithin H J x ≠ 0) :
    ∃ ξ : ℝ, IsSignedHJFunction M₀ Φ ξ K H ∧ ∀ x ∈ K, derivWithin H K x ≠ 0 := by
  rcases (isHJFunction_def M₀ Φ J H).mp hH with ⟨_, hcd, hpos, heq⟩
  have hcdK : ContDiffOn ℝ 1 H K := hcd.mono hKJ
  have hd_eq : ∀ x ∈ K, derivWithin H K x = derivWithin H J x := fun x hx ↦
    ((hcd.differentiableOn one_ne_zero x (hKJ hx)).hasDerivWithinAt.mono hKJ).derivWithin
      (hK.uniqueDiffOn x hx)
  have hneK : ∀ x ∈ K, derivWithin H K x ≠ 0 := fun x hx ↦ (hd_eq x hx).symm ▸ hne x hx
  obtain ⟨ξ, hξ, hsign⟩ := exists_sign_mul_pos_of_continuousOn_ne_zero hK
    (hcdK.continuousOn_derivWithin hK.uniqueDiffOn le_rfl) hneK
  refine ⟨ξ, (isSignedHJFunction_def M₀ Φ ξ K H).mpr
    ⟨hξ, hK, hcdK, fun x hx ↦ hpos x (hKJ hx), fun x hx ↦ ?_⟩, hneK⟩
  have heqx := heq x (hKJ hx); rw [← hd_eq x hx] at heqx
  have hrad : 0 ≤ M₀ ^ 2 * derivWithin H K x ^ 2 + 2 * Φ x / M₀ ^ 2 := by
    have := hΦ x; positivity
  have hsq : H x ^ 2 - 2 * Φ x / M₀ ^ 2 = M₀ ^ 2 * derivWithin H K x ^ 2 := by
    have h2 := congr_arg (· ^ 2) heqx; rw [Real.sq_sqrt hrad] at h2; linarith
  have hprod : M₀ ^ 2 * derivWithin H K x ^ 2 = (M₀ * (ξ * derivWithin H K x)) ^ 2 := by
    rw [mul_pow, mul_pow, zeta_sq hξ, one_mul]
  have hsqrt : Real.sqrt (H x ^ 2 - 2 * Φ x / M₀ ^ 2) = ξ * M₀ * derivWithin H K x := by
    rw [hsq, hprod]; exact (Real.sqrt_sq (mul_pos hM₀ (hsign x hx)).le).trans (by ring)
  rw [hsqrt, show (ξ / M₀) * (ξ * M₀ * derivWithin H K x) = (ξ ^ 2) * derivWithin H K x by
    field_simp [hM₀.ne'], zeta_sq hξ, one_mul]

theorem isSignedHJFunction_contDiffOn_infty_of_gt_threshold {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {ξ : ℝ} {K : Set ℝ} {H : ℝ → ℝ}
    (hS : IsSignedHJFunction M₀ Φ ξ K H) (hgt : ∀ x ∈ K, hjThreshold M₀ Φ x < H x) :
    ContDiffOn ℝ ∞ H K := by
  rcases (isSignedHJFunction_def M₀ Φ ξ K H).mp hS with ⟨_, hK, hcd, _, heq⟩
  rw [contDiffOn_infty]; intro n
  induction n with
  | zero => exact hcd.of_le (by simp)
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℕ∞ω) = (n : ℕ∞ω) + 1 by rfl,
      contDiffOn_succ_iff_derivWithin hK.uniqueDiffOn]
    refine ⟨hcd.differentiableOn one_ne_zero, fun h ↦ by simp at h, ?_⟩
    have hΦn : ContDiffOn ℝ n Φ K := (hΦ.contDiff.of_le (by simp)).contDiffOn
    have harg := (ih.pow 2).sub (((contDiffOn_const (c := (2 : ℝ))).mul hΦn).div_const (M₀ ^ 2))
    have hpos : ∀ x ∈ K, H x ^ 2 - 2 * Φ x / M₀ ^ 2 ≠ 0 := fun x hx ↦ by
      have hlt := hgt x hx; rw [hjThreshold_def] at hlt
      have h2 := two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hlt
      have : 2 * Φ x / M₀ ^ 2 < H x ^ 2 := by rw [div_lt_iff₀ (sq_pos_of_pos hM₀)]; linarith
      linarith
    exact (contDiffOn_const.mul (harg.sqrt hpos)).congr fun x hx ↦ heq x hx

theorem isHJFunction_contDiffOn_infty_of_derivWithin_ne_zero {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {J K : Set ℝ} {H : ℝ → ℝ}
    (hH : IsHJFunction M₀ Φ J H) (hK : IsNondegInterval K) (hKJ : K ⊆ J)
    (hne : ∀ x ∈ K, derivWithin H J x ≠ 0) : ContDiffOn ℝ ∞ H K := by
  obtain ⟨ξ, hS, _⟩ := isSignedHJFunction_of_isHJFunction_of_derivWithin_ne_zero
    hM₀ (fun x ↦ (hΦ.pos x).le) hH hK hKJ hne
  exact isSignedHJFunction_contDiffOn_infty_of_gt_threshold hM₀ hΦ hS fun x hx ↦
    (derivWithin_ne_zero_iff_gt_hjThreshold hM₀ (fun y ↦ (hΦ.pos y).le) hH (hKJ hx)).mp (hne x hx)

theorem isRegularHJFunction_contDiffOn_infty {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ}
    (hreg : IsRegularHJFunction M₀ Φ J H) : ContDiffOn ℝ ∞ H J := by
  rcases (isRegularHJFunction_def M₀ Φ J H).mp hreg with ⟨hH, hne⟩
  exact isHJFunction_contDiffOn_infty_of_derivWithin_ne_zero hM₀ hΦ hH
    ((isHJFunction_def M₀ Φ J H).mp hH).1 Subset.rfl hne

theorem isRegularHJFunction_of_isSignedHJFunction_of_gt_threshold {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {ξ : ℝ} {J : Set ℝ} {H : ℝ → ℝ}
    (hS : IsSignedHJFunction M₀ Φ ξ J H) (hgt : ∀ x ∈ J, hjThreshold M₀ Φ x < H x) :
    IsRegularHJFunction M₀ Φ J H := by
  rcases (isSignedHJFunction_def M₀ Φ ξ J H).mp hS with ⟨hξ, hJ, hcd, hpos, heq⟩
  have hrad_pos : ∀ x ∈ J, 0 < H x ^ 2 - 2 * Φ x / M₀ ^ 2 := fun x hx ↦ by
    have hlt := hgt x hx; rw [hjThreshold_def] at hlt
    have h2 := two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hlt
    rw [← div_lt_iff₀' (sq_pos_of_pos hM₀)] at h2; linarith
  refine (isRegularHJFunction_def M₀ Φ J H).mpr ⟨(isHJFunction_def M₀ Φ J H).mpr
      ⟨hJ, hcd, hpos, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [heq x hx, mul_pow, div_pow, zeta_sq hξ, one_div, Real.sq_sqrt (hrad_pos x hx).le]
    have hrad2 : M₀ ^ 2 * ((M₀ ^ 2)⁻¹ * (H x ^ 2 - 2 * Φ x / M₀ ^ 2)) + 2 * Φ x / M₀ ^ 2 =
        H x ^ 2 := by field_simp [hM₀.ne']; ring
    rw [hrad2, Real.sqrt_sq (hpos x hx).le]
  · rw [heq x hx]
    have hξ_ne : ξ ≠ 0 := by rcases hξ with rfl | rfl <;> norm_num
    exact mul_ne_zero (div_ne_zero hξ_ne hM₀.ne') (Real.sqrt_pos.mpr (hrad_pos x hx)).ne'

theorem isRegularHJFunction_of_isSignedHJFunction_of_derivWithin_ne_zero {M₀ : ℝ}
    (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {ξ : ℝ} {J : Set ℝ} {H : ℝ → ℝ}
    (hS : IsSignedHJFunction M₀ Φ ξ J H) (hne : ∀ x ∈ J, derivWithin H J x ≠ 0) :
    IsRegularHJFunction M₀ Φ J H := by
  refine isRegularHJFunction_of_isSignedHJFunction_of_gt_threshold hM₀ hΦ hS fun x hx ↦ ?_
  rcases (isSignedHJFunction_def M₀ Φ ξ J H).mp hS with ⟨_, _, _, hpos, heq⟩
  have hsq_ne : Real.sqrt (H x ^ 2 - 2 * Φ x / M₀ ^ 2) ≠ 0 :=
    fun hz ↦ hne x hx (by rw [heq x hx, hz, mul_zero])
  have hrad_pos : 0 < H x ^ 2 - 2 * Φ x / M₀ ^ 2 := Real.sqrt_ne_zero'.mp hsq_ne
  have h2 : (Real.sqrt (2 * Φ x) / M₀) ^ 2 < H x ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by linarith [hΦ.pos x])]; linarith
  rw [hjThreshold_def]
  exact (sq_lt_sq₀ (div_nonneg (Real.sqrt_nonneg _) hM₀.le) (hpos x hx).le).mp h2

theorem isSignedHJFunction_of_isRegularHJFunction {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ}
    (hreg : IsRegularHJFunction M₀ Φ J H) : ∃ ξ : ℝ, IsSignedHJFunction M₀ Φ ξ J H := by
  rcases (isRegularHJFunction_def M₀ Φ J H).mp hreg with ⟨hH, hne⟩
  obtain ⟨ξ, hS, _⟩ := isSignedHJFunction_of_isHJFunction_of_derivWithin_ne_zero
    hM₀ (fun x ↦ (hΦ.pos x).le) hH ((isHJFunction_def M₀ Φ J H).mp hH).1 Subset.rfl hne
  exact ⟨ξ, hS⟩

theorem isRegularHJFunction_iff_exists_isSignedHJFunction {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) (J : Set ℝ) (H : ℝ → ℝ) :
    IsRegularHJFunction M₀ Φ J H ↔
      (∃ ξ : ℝ, IsSignedHJFunction M₀ Φ ξ J H) ∧ ∀ x ∈ J, derivWithin H J x ≠ 0 :=
  ⟨fun hreg ↦ ⟨isSignedHJFunction_of_isRegularHJFunction hM₀ hΦ hreg,
      ((isRegularHJFunction_def M₀ Φ J H).mp hreg).2⟩,
    fun ⟨⟨_, hS⟩, hne⟩ ↦ isRegularHJFunction_of_isSignedHJFunction_of_derivWithin_ne_zero
      hM₀ hΦ hS hne⟩

theorem isRegularHJFunction_iff_exists_isSignedHJFunction_gt_threshold {M₀ : ℝ}
    (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) (J : Set ℝ) (H : ℝ → ℝ) :
    IsRegularHJFunction M₀ Φ J H ↔
      (∃ ξ : ℝ, IsSignedHJFunction M₀ Φ ξ J H) ∧ ∀ x ∈ J, hjThreshold M₀ Φ x < H x :=
  ⟨fun hreg ↦ ⟨isSignedHJFunction_of_isRegularHJFunction hM₀ hΦ hreg,
      (isRegularHJFunction_iff_gt_threshold hM₀ hΦ
        ((isRegularHJFunction_def M₀ Φ J H).mp hreg).1).mp hreg⟩,
    fun ⟨⟨_, hS⟩, hgt⟩ ↦ isRegularHJFunction_of_isSignedHJFunction_of_gt_threshold hM₀ hΦ hS hgt⟩

theorem isSignedHJFunction_unique_sign {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    {ξ₁ ξ₂ : ℝ} {J : Set ℝ} {H : ℝ → ℝ} (h₁ : IsSignedHJFunction M₀ Φ ξ₁ J H)
    (h₂ : IsSignedHJFunction M₀ Φ ξ₂ J H) {x : ℝ} (hx : x ∈ J)
    (hd : derivWithin H J x ≠ 0) : ξ₁ = ξ₂ := by
  have h1 := ((isSignedHJFunction_def M₀ Φ ξ₁ J H).mp h₁).2.2.2.2 x hx
  have h2 := ((isSignedHJFunction_def M₀ Φ ξ₂ J H).mp h₂).2.2.2.2 x hx
  have hsq_ne : Real.sqrt (H x ^ 2 - 2 * Φ x / M₀ ^ 2) ≠ 0 :=
    fun hz ↦ hd (by rw [h1, hz, mul_zero])
  exact (div_left_inj₀ hM₀.ne').mp (mul_right_cancel₀ hsq_ne (h1.symm.trans h2))

/-! ### 4. Bijection with regular flow orbits (`prop:regflow`) and curve reconstruction -/

theorem hjMap_image_graph_eq (M₀ : ℝ) (Φ v : ℝ → ℝ) (J : Set ℝ) :
    hjMap M₀ Φ '' { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 } =
      (fun x ↦ (x, hjFnOfSpeed M₀ Φ v x)) '' J := by
  ext ⟨x, h⟩; simp only [mem_image, mem_ofPred_eq, hjFnOfSpeed_apply, Prod.ext_iff]
  constructor
  · rintro ⟨⟨x', v'⟩, ⟨hx', hv'⟩, hmap⟩; dsimp only at hx' hv'
    rw [hv', hjMap_apply] at hmap; exact ⟨x', hx', hmap⟩
  · rintro ⟨x', hx', rfl, rfl⟩
    refine ⟨(x', v x'), ⟨hx', rfl⟩, ?_⟩; rw [hjMap_apply]; exact ⟨rfl, rfl⟩

private theorem hasDerivWithinAt_hjFnOfSpeed {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {v : ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v J) {x : ℝ} (hx : x ∈ J) :
    HasDerivWithinAt (hjFnOfSpeed M₀ Φ v)
      ((v x * derivWithin v J x + deriv Φ x) / (M₀ ^ 2 * hjFnOfSpeed M₀ Φ v x)) J x := by
  have hv_d := (hv_cd.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hΦ_d := (hΦ.contDiff.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt (s := J)
  have harg_pos : 0 < v x ^ 2 + 2 * Φ x := by linarith [sq_nonneg (v x), hΦ.pos x]
  have harg_d : HasDerivWithinAt (fun y ↦ v y ^ 2 + 2 * Φ y)
      (2 * v x * derivWithin v J x + 2 * deriv Φ x) J x := by
    convert (hv_d.pow 2).add (hΦ_d.const_mul 2) using 1; ring
  have hfn : hjFnOfSpeed M₀ Φ v = fun y ↦ Real.sqrt (v y ^ 2 + 2 * Φ y) / M₀ :=
    funext fun y ↦ by rw [hjFnOfSpeed_apply, rescaledHubble_apply]
  rw [hfn]
  convert (harg_d.sqrt harg_pos.ne').div_const M₀ using 1
  dsimp only; field_simp [hM₀.ne', (Real.sqrt_pos.mpr harg_pos).ne']

private theorem contDiffOn_hjFnOfSpeed {M₀ : ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {v : ℝ → ℝ} (hv_cd : ContDiffOn ℝ ∞ v J) :
    ContDiffOn ℝ ∞ (hjFnOfSpeed M₀ Φ v) J := by
  have hfn : hjFnOfSpeed M₀ Φ v = fun x ↦ Real.sqrt (v x ^ 2 + 2 * Φ x) / M₀ :=
    funext fun x ↦ by rw [hjFnOfSpeed_apply, rescaledHubble_apply]
  rw [hfn]
  exact (((hv_cd.pow 2).add (contDiffOn_const.mul hΦ.contDiff.contDiffOn)).sqrt
    fun x _ ↦ ne_of_gt (by linarith [sq_nonneg (v x), hΦ.pos x])).div_const M₀

private theorem sqrt_hjFnOfSpeed_sq {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {v : ℝ → ℝ} {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1)
    {x : ℝ} (hsign : 0 < ζ * v x) :
    Real.sqrt (hjFnOfSpeed M₀ Φ v x ^ 2 - 2 * Φ x / M₀ ^ 2) = ζ * v x / M₀ := by
  rw [hjFnOfSpeed_apply, rescaledHubble_apply, div_pow,
    Real.sq_sqrt (by linarith [sq_nonneg (v x), hΦ.pos x])]
  have hrad : (v x ^ 2 + 2 * Φ x) / M₀ ^ 2 - 2 * Φ x / M₀ ^ 2 = (ζ * v x / M₀) ^ 2 := by
    rw [div_pow, mul_pow, zeta_sq hζ, one_mul]; field_simp [hM₀.ne']; ring
  rw [hrad, Real.sqrt_sq (div_nonneg hsign.le hM₀.le)]

/-- **Proposition (`prop:regflow`, forward equivalence, `single.tex:1677–1690`)**:
A regular phase-space submanifold `O = graph(v)` over `J` of signature `ζ ∈ {-1, 1}` solves the
regular flow orbit equation on `J` iff its `H`-function `hjFnOfSpeed M₀ Φ v` satisfies the
`(-ζ)`-signed Hamilton–Jacobi equation. -/
theorem prop_regflow_forward {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} (hJ : IsNondegInterval J) {v : ℝ → ℝ}
    (hv_cd : ContDiffOn ℝ ∞ v J) (hv_ne : ∀ x ∈ J, v x ≠ 0) {ζ : ℝ}
    (hζ : ζ = 1 ∨ ζ = -1) (hsign : ∀ x ∈ J, 0 < ζ * v x) :
    (∀ x ∈ J, derivWithin v J x = -rescaledHubble M₀ Φ (x, v x) - deriv Φ x / v x) ↔
      IsSignedHJFunction M₀ Φ (-ζ) J (hjFnOfSpeed M₀ Φ v) := by
  have hH_pos : ∀ x ∈ J, 0 < hjFnOfSpeed M₀ Φ v x := fun x _ ↦ by
    rw [hjFnOfSpeed_apply]; exact rescaledHubble_pos hM₀ hΦ.pos (x, v x)
  have hd_H : ∀ x ∈ J, derivWithin (hjFnOfSpeed M₀ Φ v) J x =
      (v x * derivWithin v J x + deriv Φ x) / (M₀ ^ 2 * hjFnOfSpeed M₀ Φ v x) :=
    fun x hx ↦ (hasDerivWithinAt_hjFnOfSpeed hM₀ hΦ hv_cd hx).derivWithin (hJ.uniqueDiffOn x hx)
  rw [isSignedHJFunction_def]; constructor
  · intro horb
    refine ⟨zeta_neg_mem hζ, hJ, (contDiffOn_hjFnOfSpeed hΦ hv_cd).of_le (by simp), hH_pos,
      fun x hx ↦ ?_⟩
    have hHne : hjFnOfSpeed M₀ Φ v x ≠ 0 := (hH_pos x hx).ne'
    have hvne : v x ≠ 0 := hv_ne x hx
    rw [hd_H x hx, horb x hx, ← hjFnOfSpeed_apply M₀ Φ v x,
      sqrt_hjFnOfSpeed_sq hM₀ hΦ hζ (hsign x hx)]
    have hcalc : v x * (-hjFnOfSpeed M₀ Φ v x - deriv Φ x / v x) + deriv Φ x =
        -(v x * hjFnOfSpeed M₀ Φ v x) := by field_simp; ring
    rw [hcalc, show (-ζ / M₀) * (ζ * v x / M₀) = -(ζ ^ 2) * v x / M₀ ^ 2 by ring, zeta_sq hζ]
    field_simp
  · rintro ⟨_, _, _, _, hsigned⟩ x hx
    have hHne : hjFnOfSpeed M₀ Φ v x ≠ 0 := (hH_pos x hx).ne'
    have hvne : v x ≠ 0 := hv_ne x hx
    have hdx := hsigned x hx
    rw [hd_H x hx, sqrt_hjFnOfSpeed_sq hM₀ hΦ hζ (hsign x hx),
      show (-ζ / M₀) * (ζ * v x / M₀) = -(ζ ^ 2) * v x / M₀ ^ 2 by ring, zeta_sq hζ] at hdx
    rw [show -(1 : ℝ) * v x / M₀ ^ 2 = -v x / M₀ ^ 2 by ring] at hdx
    rw [← hjFnOfSpeed_apply M₀ Φ v x]
    field_simp at hdx ⊢; linarith

theorem prop_regflow_forward_regular {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {v : ℝ → ℝ}
    (hv_ne : ∀ x ∈ J, v x ≠ 0) {ζ : ℝ} (hζ : ζ = 1 ∨ ζ = -1) (hsign : ∀ x ∈ J, 0 < ζ * v x)
    (hS : IsSignedHJFunction M₀ Φ (-ζ) J (hjFnOfSpeed M₀ Φ v)) :
    IsRegularHJFunction M₀ Φ J (hjFnOfSpeed M₀ Φ v) ∧
      ∀ x ∈ J, v x = -M₀ ^ 2 * derivWithin (hjFnOfSpeed M₀ Φ v) J x := by
  have hgt : ∀ x ∈ J, hjThreshold M₀ Φ x < hjFnOfSpeed M₀ Φ v x := fun x hx ↦ by
    rw [hjThreshold_def, hjFnOfSpeed_apply, rescaledHubble_apply]
    exact div_lt_div_of_pos_right
      (Real.sqrt_lt_sqrt (by linarith [hΦ.pos x]) (by linarith [sq_pos_of_ne_zero (hv_ne x hx)]))
      hM₀
  refine ⟨isRegularHJFunction_of_isSignedHJFunction_of_gt_threshold hM₀ hΦ hS hgt, ?_⟩
  have heq := ((isSignedHJFunction_def M₀ Φ (-ζ) J (hjFnOfSpeed M₀ Φ v)).mp hS).2.2.2.2
  intro x hx
  rw [heq x hx, sqrt_hjFnOfSpeed_sq hM₀ hΦ hζ (hsign x hx),
    show -M₀ ^ 2 * (-ζ / M₀ * (ζ * v x / M₀)) = ζ ^ 2 * v x by field_simp [hM₀.ne'],
    zeta_sq hζ, one_mul]

/-- **Proposition (`prop:regflow`, backward reconstruction, `single.tex:1691–1702`)**:
Every regular signed Hamilton–Jacobi function `H` of signature `ξ` on `J` defines a regular
cosmological flow orbit `O` of signature `-ξ` with speed `v(x) = -M₀² H'(x)` whose `H`-function
agrees with `H` on `J` and whose `h`-image is `graph(H)`. -/
theorem prop_regflow_backward {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {ξ : ℝ} {J : Set ℝ} {H : ℝ → ℝ}
    (hreg : IsRegularHJFunction M₀ Φ J H) (hS : IsSignedHJFunction M₀ Φ ξ J H) :
    let v : ℝ → ℝ := fun x ↦ -M₀ ^ 2 * derivWithin H J x
    let O : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ J ∧ p.2 = v p.1 }
    IsRegularSubmanifold O ∧ O ⊆ signedSheet (-ξ) ∧
      (∀ x ∈ J, v x = -ξ * Real.sqrt (M₀ ^ 2 * H x ^ 2 - 2 * Φ x)) ∧
      (∀ x ∈ J, derivWithin v J x = -rescaledHubble M₀ Φ (x, v x) - deriv Φ x / v x) ∧
      EqOn (hjFnOfSpeed M₀ Φ v) H J ∧
      hjMap M₀ Φ '' O = (fun x ↦ (x, H x)) '' J := by
  intro v O
  have hH_cd := isRegularHJFunction_contDiffOn_infty hM₀ hΦ hreg
  have hHJ := ((isRegularHJFunction_def M₀ Φ J H).mp hreg).1
  have hne := ((isRegularHJFunction_def M₀ Φ J H).mp hreg).2
  rcases (isSignedHJFunction_def M₀ Φ ξ J H).mp hS with ⟨hξ, hJ, _, hpos, heq⟩
  have hv_cd : ContDiffOn ℝ ∞ v J :=
    contDiffOn_const.mul (hH_cd.derivWithin hJ.uniqueDiffOn le_rfl)
  have hv_ne : ∀ x ∈ J, v x ≠ 0 :=
    fun x hx ↦ mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hM₀.ne')) (hne x hx)
  have hgt := (isRegularHJFunction_iff_gt_threshold hM₀ hΦ hHJ).mp hreg
  have hrad_pos : ∀ x ∈ J, 0 < M₀ ^ 2 * H x ^ 2 - 2 * Φ x := fun x hx ↦ by
    have hlt := hgt x hx; rw [hjThreshold_def] at hlt
    linarith [two_phi_lt_sq_of_lt hM₀ (hΦ.pos x).le hlt]
  have hv_sqrt : ∀ x ∈ J, v x = -ξ * Real.sqrt (M₀ ^ 2 * H x ^ 2 - 2 * Φ x) := fun x hx ↦ by
    dsimp only [v]; rw [heq x hx]
    rw [show H x ^ 2 - 2 * Φ x / M₀ ^ 2 = (M₀ ^ 2 * H x ^ 2 - 2 * Φ x) / M₀ ^ 2 by
      field_simp [hM₀.ne'], Real.sqrt_div (hrad_pos x hx).le, Real.sqrt_sq hM₀.le]
    field_simp [hM₀.ne']
  have hsign : ∀ x ∈ J, 0 < (-ξ) * v x := fun x hx ↦ by
    rw [hv_sqrt x hx, show (-ξ) * (-ξ * Real.sqrt (M₀ ^ 2 * H x ^ 2 - 2 * Φ x)) =
      ((-ξ) * (-ξ)) * Real.sqrt (M₀ ^ 2 * H x ^ 2 - 2 * Φ x) by ring,
      zeta_mul_self (zeta_neg_mem hξ), one_mul]
    exact Real.sqrt_pos.mpr (hrad_pos x hx)
  have hEq : EqOn (hjFnOfSpeed M₀ Φ v) H J := fun x hx ↦ by
    rw [hjFnOfSpeed_apply, rescaledHubble_apply, hv_sqrt x hx, mul_pow,
      zeta_sq (zeta_neg_mem hξ), one_mul, Real.sq_sqrt (hrad_pos x hx).le, sub_add_cancel,
      ← mul_pow, Real.sqrt_sq (mul_pos hM₀ (hpos x hx)).le, mul_div_cancel_left₀ _ hM₀.ne']
  have hS_v : IsSignedHJFunction M₀ Φ (-(-ξ)) J (hjFnOfSpeed M₀ Φ v) := by
    rw [neg_neg]
    have hcd_v : ContDiffOn ℝ 1 (hjFnOfSpeed M₀ Φ v) J :=
      ((isHJFunction_def M₀ Φ J H).mp hHJ).2.1.congr fun x hx ↦ hEq hx
    refine (isSignedHJFunction_def M₀ Φ ξ J (hjFnOfSpeed M₀ Φ v)).mpr
      ⟨hξ, hJ, hcd_v, fun x hx ↦ (hEq hx).symm ▸ hpos x hx, fun x hx ↦ ?_⟩
    rw [derivWithin_congr hEq (hEq hx), hEq hx, heq x hx]
  have horb := (prop_regflow_forward hM₀ hΦ hJ hv_cd hv_ne (zeta_neg_mem hξ) hsign).mpr hS_v
  have himg : hjMap M₀ Φ '' O = (fun x ↦ (x, H x)) '' J := by
    rw [hjMap_image_graph_eq]; ext ⟨x, h⟩; simp only [mem_image, Prod.ext_iff]
    exact ⟨fun ⟨x', hx', hx1, hx2⟩ ↦ ⟨x', hx', hx1, (hEq hx').symm.trans hx2⟩,
      fun ⟨x', hx', hx1, hx2⟩ ↦ ⟨x', hx', hx1, (hEq hx').trans hx2⟩⟩
  refine ⟨isRegularSubmanifold_graph hJ hv_cd hv_ne, ?_, hv_sqrt, horb,
    hEq, himg⟩
  rintro ⟨x, y⟩ ⟨hx, hy⟩; rw [mem_signedSheet_iff]; dsimp only at hx hy; rw [hy]; exact hsign x hx

/-- **Proposition (`prop:varphirec`, `single.tex:1765–1789`)**: A regular curve `φ : I → ℝ` of
signature `ζ` and image `J = φ(I)` is cosmological iff its `H`-function `H_φ` satisfies the
`(-ζ)`-signed Hamilton–Jacobi equation, iff `v_φ = -M₀² H_φ'`. -/
theorem prop_varphirec {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    (IsCosmoCurve M₀ Φ I φ ↔
      IsSignedHJFunction M₀ Φ (-curveSignature I φ) (φ '' I) (hjFnOfCurve M₀ Φ I φ)) ∧
      (IsSignedHJFunction M₀ Φ (-curveSignature I φ) (φ '' I) (hjFnOfCurve M₀ Φ I φ) ↔
        ∀ x ∈ φ '' I,
          speedFn I φ x = -M₀ ^ 2 * derivWithin (hjFnOfCurve M₀ Φ I φ) (φ '' I) x) := by
  let J := φ '' I; let ζ := curveSignature I φ; let v := speedFn I φ
  let H := hjFnOfCurve M₀ Φ I φ
  have hJ := isNondegInterval_image_of_isRegularCurve hφ
  have hv_cd := contDiffOn_speedFn hφ
  have hv_ne : ∀ x ∈ J, v x ≠ 0 := fun x hx ↦ speedFn_ne_zero hφ hx
  have hζ := curveSignature_eq_one_or_neg_one I φ
  have hsign : ∀ x ∈ J, 0 < ζ * v x := fun x hx ↦ curveSignature_mul_speedFn_pos hφ hx
  have hH_eq : H = hjFnOfSpeed M₀ Φ v := hjFnOfCurve_def M₀ Φ I φ
  have h1 : IsCosmoCurve M₀ Φ I φ ↔ IsSignedHJFunction M₀ Φ (-ζ) J H := by
    rw [prop_floworbiteq hM₀ hΦ hφ, hH_eq]
    exact prop_regflow_forward hM₀ hΦ hJ hv_cd hv_ne hζ hsign
  have h2 : IsSignedHJFunction M₀ Φ (-ζ) J H ↔ ∀ x ∈ J, v x = -M₀ ^ 2 * derivWithin H J x := by
    constructor
    · intro hS; rw [hH_eq] at hS ⊢
      exact (prop_regflow_forward_regular hM₀ hΦ hv_ne hζ hsign hS).2
    · intro hsp
      have hH_pos : ∀ x ∈ J, 0 < H x := fun x _ ↦ by
        dsimp only [H]; rw [hjFnOfCurve_apply, hjFnOfSpeed_apply]
        exact rescaledHubble_pos hM₀ hΦ.pos (x, v x)
      refine (isSignedHJFunction_def M₀ Φ (-ζ) J H).mpr
        ⟨zeta_neg_mem hζ, hJ, (hH_eq ▸ contDiffOn_hjFnOfSpeed hΦ hv_cd).of_le (by simp),
          hH_pos, fun x hx ↦ ?_⟩
      have hrad : H x ^ 2 - 2 * Φ x / M₀ ^ 2 = (ζ * v x / M₀) ^ 2 := by
        dsimp only [H]
        rw [hjFnOfCurve_apply, hjFnOfSpeed_apply, rescaledHubble_apply, div_pow,
          Real.sq_sqrt (by linarith [sq_nonneg (v x), hΦ.pos x]), div_pow, mul_pow,
          zeta_sq hζ, one_mul]
        field_simp [hM₀.ne']; ring
      have hdv : derivWithin H J x = -v x / M₀ ^ 2 := by rw [hsp x hx]; field_simp [hM₀.ne']
      rw [hrad, Real.sqrt_sq (div_nonneg (hsign x hx).le hM₀.le), hdv,
        show (-ζ / M₀) * (ζ * v x / M₀) = -(ζ ^ 2) * v x / M₀ ^ 2 by ring, zeta_sq hζ]
      ring
  exact ⟨h1, h2⟩

theorem isRegularHJFunction_hjFnOfCurve_of_isCosmoCurve {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsRegularCurve I φ) (hc : IsCosmoCurve M₀ Φ I φ) :
    IsRegularHJFunction M₀ Φ (φ '' I) (hjFnOfCurve M₀ Φ I φ) := by
  have hS := (prop_varphirec hM₀ hΦ hφ).1.mp hc; rw [hjFnOfCurve_def] at hS ⊢
  exact (prop_regflow_forward_regular hM₀ hΦ (fun x hx ↦ speedFn_ne_zero hφ hx)
    (curveSignature_eq_one_or_neg_one I φ) (fun x hx ↦ curveSignature_mul_speedFn_pos hφ hx) hS).1

/-- Integral formula for the inverse time parameterization `t_φ` in terms of `H_φ`
(`rem:speedHsol`, eq. `tHJ`, `single.tex:1791–1802`). -/
theorem rem_speedHsol {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) (hc : IsCosmoCurve M₀ Φ I φ) :
    (∀ x ∈ φ '' I, derivWithin (timeParamFn I φ) (φ '' I) x =
      -(1 / (M₀ ^ 2 * derivWithin (hjFnOfCurve M₀ Φ I φ) (φ '' I) x))) ∧
    (∀ x₀ ∈ φ '' I, ∀ x ∈ φ '' I,
      timeParamFn I φ x = timeParamFn I φ x₀ -
        (1 / M₀ ^ 2) * ∫ y in x₀..x, (derivWithin (hjFnOfCurve M₀ Φ I φ) (φ '' I) y)⁻¹) ∧
    (∀ x₀ ∈ φ '' I, ∀ x ∈ φ '' I,
      timeParamFn I φ x = timeParamFn I φ x₀ +
        curveSignature I φ *
          ∫ y in x₀..x, (Real.sqrt (M₀ ^ 2 * hjFnOfCurve M₀ Φ I φ y ^ 2 - 2 * Φ y))⁻¹) := by
  let J := φ '' I; let H := hjFnOfCurve M₀ Φ I φ; let ζ := curveSignature I φ
  have hJ := isNondegInterval_image_of_isRegularCurve hφ
  have hS := (prop_varphirec hM₀ hΦ hφ).1.mp hc
  have hsp := (prop_varphirec hM₀ hΦ hφ).2.mp hS
  have hreg := isRegularHJFunction_hjFnOfCurve_of_isCosmoCurve hM₀ hΦ hφ hc
  have hH'_ne := ((isRegularHJFunction_def M₀ Φ J H).mp hreg).2
  have hderiv : ∀ x ∈ J, derivWithin (timeParamFn I φ) J x =
      -(1 / (M₀ ^ 2 * derivWithin H J x)) :=
    fun x hx ↦ by rw [derivWithin_timeParamFn hφ hx, hsp x hx]; ring
  have hspeed_sqrt : ∀ y ∈ J, speedFn I φ y = ζ * Real.sqrt (M₀ ^ 2 * H y ^ 2 - 2 * Φ y) := by
    intro y hy
    have hdeq := ((isSignedHJFunction_def M₀ Φ (-ζ) J H).mp hS).2.2.2.2 y hy
    have hgt := (isRegularHJFunction_iff_gt_threshold hM₀ hΦ
      ((isRegularHJFunction_def M₀ Φ J H).mp hreg).1).mp hreg y hy
    rw [hjThreshold_def] at hgt
    have h2 := two_phi_lt_sq_of_lt hM₀ (hΦ.pos y).le hgt
    rw [hsp y hy, hdeq, show H y ^ 2 - 2 * Φ y / M₀ ^ 2 = (M₀ ^ 2 * H y ^ 2 - 2 * Φ y) / M₀ ^ 2
      by field_simp [hM₀.ne'], Real.sqrt_div (by linarith), Real.sqrt_sq hM₀.le]
    field_simp [hM₀.ne']
  have hftc_speed : ∀ x₀ ∈ J, ∀ x ∈ J,
      timeParamFn I φ x = timeParamFn I φ x₀ + ∫ y in x₀..x, (speedFn I φ y)⁻¹ := by
    intro x₀ hx₀ x hx; have hsub := hJ.ordConnected.uIcc_subset hx₀ hx
    have hint : IntervalIntegrable (fun y ↦ (speedFn I φ y)⁻¹) volume x₀ x :=
      ((contDiffOn_speedFn hφ).continuousOn.mono hsub).inv₀
        (fun y hy ↦ speedFn_ne_zero hφ (hsub hy)) |>.intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((contDiffOn_timeParamFn hφ).continuousOn.mono hsub)
      (fun y hy ↦ ((hasDerivWithinAt_timeParamFn hφ (hsub (Ioo_subset_Icc_self hy))).hasDerivAt
        (Filter.mem_of_superset (Ioo_mem_nhds hy.1 hy.2)
          (Ioo_subset_Icc_self.trans hsub))).hasDerivWithinAt) hint
    linarith
  refine ⟨hderiv, fun x₀ hx₀ x hx ↦ ?_, fun x₀ hx₀ x hx ↦ ?_⟩
  · have hsub := hJ.ordConnected.uIcc_subset hx₀ hx
    have hcongr : ∫ y in x₀..x, (speedFn I φ y)⁻¹ =
        -(1 / M₀ ^ 2) * ∫ y in x₀..x, (derivWithin H J y)⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [hsp y (hsub hy)]; dsimp only [H, J]; field_simp [hM₀.ne', hH'_ne y (hsub hy)]
    rw [hftc_speed x₀ hx₀ x hx, hcongr]; ring
  · have hsub := hJ.ordConnected.uIcc_subset hx₀ hx
    have hζinv : ζ⁻¹ = ζ := by
      rcases curveSignature_eq_one_or_neg_one I φ with h | h <;> simp [ζ, h]
    have hcongr : ∫ y in x₀..x, (speedFn I φ y)⁻¹ =
        ζ * ∫ y in x₀..x, (Real.sqrt (M₀ ^ 2 * H y ^ 2 - 2 * Φ y))⁻¹ := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [hspeed_sqrt y (hsub hy), mul_inv, hζinv, mul_comm]
    rw [hftc_speed x₀ hx₀ x hx, hcongr]

theorem rem_speedHsol_scale {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ)
    {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) (hc : IsCosmoCurve M₀ Φ I φ) :
    let Iψ : Set ℝ := (fun s ↦ M₀ * s) '' I
    let ψ : ℝ → ℝ := fun t ↦ φ (t / M₀)
    IsRegularCurve Iψ ψ ∧ ψ '' Iψ = φ '' I ∧
      (∀ x ∈ φ '' I, speedFn Iψ ψ x = (1 / M₀) * speedFn I φ x ∧
        speedFn Iψ ψ x = -M₀ * derivWithin (hjFnOfCurve M₀ Φ I φ) (φ '' I) x ∧
        timeParamFn Iψ ψ x = M₀ * timeParamFn I φ x) := by
  intro Iψ ψ; rcases (isRegularCurve_def I φ).mp hφ with ⟨hI, hcd, hne⟩
  have hmap : MapsTo (fun t ↦ t / M₀) Iψ I := by
    rintro _ ⟨s, hs, rfl⟩; simpa [mul_div_cancel_left₀ _ hM₀.ne'] using hs
  have hd_ψ : ∀ t ∈ Iψ, derivWithin ψ Iψ t = (1 / M₀) * derivWithin φ I (t / M₀) := fun t ht ↦ by
    have hcomp := ((hcd.differentiableOn (by simp) (t / M₀) (hmap ht)).hasDerivWithinAt).comp t
      (by simpa [div_eq_mul_inv] using (hasDerivWithinAt_id t Iψ).div_const M₀) hmap
    simpa [Function.comp_def, mul_comm] using hcomp.derivWithin ((hI.smul hM₀).uniqueDiffOn t ht)
  have hψ_reg : IsRegularCurve Iψ ψ := (isRegularCurve_def Iψ ψ).mpr ⟨hI.smul hM₀,
    hcd.comp (contDiff_id.div_const M₀).contDiffOn hmap,
    fun t ht ↦ by rw [hd_ψ t ht]; exact mul_ne_zero (one_div_ne_zero hM₀.ne') (hne _ (hmap ht))⟩
  have himg : ψ '' Iψ = φ '' I := by
    ext x; simp only [mem_image]; constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨s, hs, by simp [ψ, mul_div_cancel_left₀ _ hM₀.ne']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨M₀ * s, ⟨s, hs, rfl⟩, by simp [ψ, mul_div_cancel_left₀ _ hM₀.ne']⟩
  have ht_eq : ∀ x ∈ φ '' I, timeParamFn Iψ ψ x = M₀ * timeParamFn I φ x := by
    rintro _ ⟨s, hs, rfl⟩
    have hψs : ψ (M₀ * s) = φ s := by simp [ψ, mul_div_cancel_left₀ _ hM₀.ne']
    rw [← hψs, timeParamFn_leftInvOn hψ_reg ⟨s, hs, rfl⟩, hψs, timeParamFn_leftInvOn hφ hs]
  have hsp := (prop_varphirec hM₀ hΦ hφ).2.mp ((prop_varphirec hM₀ hΦ hφ).1.mp hc)
  refine ⟨hψ_reg, himg, fun x hx ↦ ?_⟩
  have hv_eq : speedFn Iψ ψ x = (1 / M₀) * speedFn I φ x := by
    rw [speedFn_apply, hd_ψ _ (mapsTo_timeParamFn hψ_reg (himg ▸ hx)), ht_eq x hx,
      mul_div_cancel_left₀ _ hM₀.ne', speedFn_apply]
  exact ⟨hv_eq, by rw [hv_eq, hsp x hx]; field_simp [hM₀.ne'], ht_eq x hx⟩

theorem derivWithin_hjPotential_eq (M₀ : ℝ) (H : ℝ → ℝ) (J : Set ℝ) {x : ℝ} :
    derivWithin (hjPotential M₀ H) J x = M₀ ^ 2 * derivWithin H J x := by
  rw [hjPotential_def, derivWithin_const_mul_field]

/-- **Gradient flow equation (`subsec:HJpot`, `eq:gf`, `single.tex:1864–1874`)**:
A regular curve `φ : I → ℝ` is cosmological iff it satisfies the gradient flow equation
`φ'(t) = -V_O'(φ(t))` of the Hamilton–Jacobi potential `V_O(x) = M₀² H_φ(x)`. -/
theorem isCosmoCurve_iff_gradientFlow_hjPotential {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ) :
    IsCosmoCurve M₀ Φ I φ ↔
      ∀ t ∈ I, derivWithin φ I t =
        -derivWithin (hjPotential M₀ (hjFnOfCurve M₀ Φ I φ)) (φ '' I) (φ t) := by
  rw [(prop_varphirec hM₀ hΦ hφ).1, (prop_varphirec hM₀ hΦ hφ).2]; constructor
  · intro hsp t ht; rw [derivWithin_hjPotential_eq, ← speedFn_comp_eq_derivWithin hφ ht,
      hsp (φ t) ⟨t, ht, rfl⟩]; ring
  · rintro hgf _ ⟨t, ht, rfl⟩; have h := hgf t ht
    rw [derivWithin_hjPotential_eq, ← speedFn_comp_eq_derivWithin hφ ht] at h; linarith

theorem timeParamFn_eq_sub_integral_hjPotential {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {I : Set ℝ} {φ : ℝ → ℝ} (hφ : IsRegularCurve I φ)
    (hc : IsCosmoCurve M₀ Φ I φ) {x₀ x : ℝ} (hx₀ : x₀ ∈ φ '' I) (hx : x ∈ φ '' I) :
    timeParamFn I φ x = timeParamFn I φ x₀ -
      ∫ y in x₀..x, (derivWithin (hjPotential M₀ (hjFnOfCurve M₀ Φ I φ)) (φ '' I) y)⁻¹ := by
  rw [(rem_speedHsol hM₀ hΦ hφ hc).2.1 x₀ hx₀ x hx]
  have hcongr : ∫ y in x₀..x,
        (derivWithin (hjPotential M₀ (hjFnOfCurve M₀ Φ I φ)) (φ '' I) y)⁻¹ =
      (1 / M₀ ^ 2) * ∫ y in x₀..x, (derivWithin (hjFnOfCurve M₀ Φ I φ) (φ '' I) y)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [derivWithin_hjPotential_eq, mul_inv]; ring
  rw [hcongr]

/-- Step 2 curve reconstruction (`single.tex:1882–1885`): any smooth solution `φ : I → J` to the
gradient flow equation `φ'(t) = -V_O'(φ(t))` for a regular HJ function `H` is a regular
cosmological curve whose `H`-function agrees with `H` on `φ(I)`. -/
theorem isCosmoCurve_of_gradientFlow_hjPotential {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} {H : ℝ → ℝ}
    (hreg : IsRegularHJFunction M₀ Φ J H) {I : Set ℝ} (hI : IsNondegInterval I)
    {φ : ℝ → ℝ} (hφ_cd : ContDiffOn ℝ ∞ φ I) (hmap : MapsTo φ I J)
    (hgf : ∀ t ∈ I, derivWithin φ I t = -derivWithin (hjPotential M₀ H) J (φ t)) :
    IsRegularCurve I φ ∧ IsCosmoCurve M₀ Φ I φ ∧
      EqOn (hjFnOfCurve M₀ Φ I φ) H (φ '' I) := by
  have hH_cd := isRegularHJFunction_contDiffOn_infty hM₀ hΦ hreg
  rcases (isRegularHJFunction_def M₀ Φ J H).mp hreg with ⟨hHJ, hH'_ne⟩
  rcases (isHJFunction_def M₀ Φ J H).mp hHJ with ⟨_, _, _, hH_eq⟩
  have hφ_reg : IsRegularCurve I φ := (isRegularCurve_def I φ).mpr ⟨hI, hφ_cd, fun t ht ↦ by
    rw [hgf t ht, derivWithin_hjPotential_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hM₀.ne') (hH'_ne (φ t) (hmap ht)))⟩
  have hEq : EqOn (hjFnOfCurve M₀ Φ I φ) H (φ '' I) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hjFnOfCurve_apply, hjFnOfSpeed_apply, rescaledHubble_apply,
      speedFn_comp_eq_derivWithin hφ_reg ht, hgf t ht, derivWithin_hjPotential_eq]
    have hrad : (-(M₀ ^ 2 * derivWithin H J (φ t))) ^ 2 + 2 * Φ (φ t) =
        M₀ ^ 2 * (M₀ ^ 2 * derivWithin H J (φ t) ^ 2 + 2 * Φ (φ t) / M₀ ^ 2) := by
      field_simp [hM₀.ne']
    rw [hrad, Real.sqrt_mul (sq_nonneg M₀), Real.sqrt_sq hM₀.le, mul_div_cancel_left₀ _ hM₀.ne',
      ← hH_eq (φ t) (hmap ht)]
  have hJimg := isNondegInterval_image_of_isRegularCurve hφ_reg
  have himg_sub : φ '' I ⊆ J := fun _ ⟨s, hs, hsx⟩ ↦ hsx ▸ hmap hs
  have hgf_img : ∀ t ∈ I, derivWithin φ I t =
      -derivWithin (hjPotential M₀ (hjFnOfCurve M₀ Φ I φ)) (φ '' I) (φ t) := fun t ht ↦ by
    rw [hgf t ht, derivWithin_hjPotential_eq, derivWithin_hjPotential_eq]
    have hd1 :=
      ((hH_cd.differentiableOn (by simp) (φ t) (hmap ht)).hasDerivWithinAt).mono himg_sub
    have hd2 := (hd1.congr hEq (hEq ⟨t, ht, rfl⟩)).derivWithin
      (hJimg.uniqueDiffOn (φ t) ⟨t, ht, rfl⟩)
    rw [hd2]
  exact ⟨hφ_reg, (isCosmoCurve_iff_gradientFlow_hjPotential hM₀ hΦ hφ_reg).mpr hgf_img, hEq⟩

/-! ### 5. `hjThreshold` on critical loci and joint non-vacuity witness -/

/-- `hjThreshold` solves the HJ equation on a non-degenerate interval `J` iff `J ⊆ critSet Φ`
(`single.tex:1912–1916`). -/
theorem isHJFunction_hjThreshold_iff_subset_critSet {M₀ : ℝ} (hM₀ : 0 < M₀) {Φ : ℝ → ℝ}
    (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} (hJ : IsNondegInterval J) :
    IsHJFunction M₀ Φ J (hjThreshold M₀ Φ) ↔ J ⊆ critSet Φ := by
  have hT_cd : ContDiff ℝ ∞ (hjThreshold M₀ Φ) := by
    rw [show hjThreshold M₀ Φ = fun x ↦ Real.sqrt (2 * Φ x) / M₀ from
      funext (hjThreshold_def M₀ Φ)]
    exact ((contDiff_const.mul hΦ.contDiff).sqrt
      fun x ↦ ne_of_gt (by linarith [hΦ.pos x])).div_const M₀
  have hT_deriv : ∀ x ∈ J,
      derivWithin (hjThreshold M₀ Φ) J x = deriv Φ x / (M₀ * Real.sqrt (2 * Φ x)) := by
    intro x hx; have h2pos : 0 < 2 * Φ x := by linarith [hΦ.pos x]
    have hTd : HasDerivAt (hjThreshold M₀ Φ) (deriv Φ x / (M₀ * Real.sqrt (2 * Φ x))) x := by
      rw [show hjThreshold M₀ Φ = fun y ↦ Real.sqrt (2 * Φ y) / M₀ from
        funext (hjThreshold_def M₀ Φ)]
      convert (((hΦ.contDiff.differentiable (by simp) x).hasDerivAt.const_mul 2).sqrt
        h2pos.ne').div_const M₀ using 1
      field_simp [hM₀.ne', (Real.sqrt_pos.mpr h2pos).ne']
    exact hTd.hasDerivWithinAt.derivWithin (hJ.uniqueDiffOn x hx)
  rw [isHJFunction_def]; constructor
  · rintro ⟨_, _, _, heq⟩ x hx
    have hΦx := hΦ.pos x; have hsq := congr_arg (· ^ 2) (heq x hx)
    have hrad : 0 ≤ M₀ ^ 2 * derivWithin (hjThreshold M₀ Φ) J x ^ 2 + 2 * Φ x / M₀ ^ 2 := by
      have := hΦx; positivity
    rw [Real.sq_sqrt hrad, hjThreshold_def, div_pow, Real.sq_sqrt (by linarith)] at hsq
    rcases mul_eq_zero.mp (show M₀ ^ 2 * derivWithin (hjThreshold M₀ Φ) J x ^ 2 = 0 by linarith)
      with hM | hd
    · exact absurd (sq_eq_zero_iff.mp hM) hM₀.ne'
    · have hdz : deriv Φ x / (M₀ * Real.sqrt (2 * Φ x)) = 0 :=
        (hT_deriv x hx).symm.trans (sq_eq_zero_iff.mp hd)
      rw [div_eq_zero_iff] at hdz
      rcases hdz with h0 | hden
      · exact (mem_critSet_iff Φ x).mpr h0
      · exact absurd hden (mul_ne_zero hM₀.ne' (Real.sqrt_pos.mpr (by linarith)).ne')
  · intro hsub
    refine ⟨hJ, (hT_cd.of_le (by simp)).contDiffOn, fun x _ ↦ hjThreshold_pos hM₀ hΦ.pos x,
      fun x hx ↦ ?_⟩
    rw [hT_deriv x hx, (mem_critSet_iff Φ x).mp (hsub hx), zero_div, hjThreshold_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [Real.sqrt_div (by linarith [hΦ.pos x]), Real.sqrt_sq hM₀.le]

theorem isHJFunction_hjThreshold_of_subset_interior_critSet {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} (hJ : IsNondegInterval J)
    (hsub : J ⊆ interior (critSet Φ)) :
    IsHJFunction M₀ Φ J (hjThreshold M₀ Φ) ∧
      ¬ IsRegularHJFunction M₀ Φ J (hjThreshold M₀ Φ) := by
  have hHJ := (isHJFunction_hjThreshold_iff_subset_critSet hM₀ hΦ hJ).mpr
    (hsub.trans interior_subset)
  refine ⟨hHJ, fun hreg ↦ ?_⟩; obtain ⟨x, hx⟩ := hJ.nonempty
  exact lt_irrefl _ ((isRegularHJFunction_iff_gt_threshold hM₀ hΦ hHJ).mp hreg x hx)

theorem subset_interior_critSet_of_isOpen_of_isHJFunction_hjThreshold {M₀ : ℝ} (hM₀ : 0 < M₀)
    {Φ : ℝ → ℝ} (hΦ : IsSmoothPosPotential Φ) {J : Set ℝ} (hJ : IsNondegInterval J)
    (hJ_open : IsOpen J) (hHJ : IsHJFunction M₀ Φ J (hjThreshold M₀ Φ)) :
    J ⊆ interior (critSet Φ) :=
  interior_maximal ((isHJFunction_hjThreshold_iff_subset_critSet hM₀ hΦ hJ).mp hHJ) hJ_open

/-- Genuine joint non-vacuity witness: the exact power-law inflation model with exponential
potential `Φ(x) = 6 exp(-x)`, `M₀ = 1`, cosmological curve `φ(t) = 2 log t` on `(0, ∞)`, and
regular signed Hamilton–Jacobi function `H(x) = 4 exp(-x / 2)` on `ℝ`. -/
theorem exists_regularHJFunction_and_isCosmoCurve :
    ∃ (M₀ : ℝ) (Φ : ℝ → ℝ) (I : Set ℝ) (φ : ℝ → ℝ) (J : Set ℝ) (H : ℝ → ℝ),
      0 < M₀ ∧ IsSmoothPosPotential Φ ∧ ¬ (∃ c, ∀ x, Φ x = c) ∧
      IsRegularCurve I φ ∧ IsCosmoCurve M₀ Φ I φ ∧ φ '' I = J ∧
      IsRegularHJFunction M₀ Φ J H ∧ IsSignedHJFunction M₀ Φ (-1) J H ∧
      EqOn (hjFnOfCurve M₀ Φ I φ) H J := by
  let Φ : ℝ → ℝ := fun x ↦ 6 * Real.exp (-x); let I : Set ℝ := Ioi 0
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.log t; let J : Set ℝ := univ
  let H : ℝ → ℝ := fun x ↦ 4 * Real.exp (-x / 2)
  have hΦ : IsSmoothPosPotential Φ := (isSmoothPosPotential_def Φ).mpr
    ⟨contDiff_const.mul contDiff_neg.exp, fun x ↦ mul_pos (by norm_num) (Real.exp_pos _)⟩
  have hΦ_nc : ¬ (∃ c, ∀ x, Φ x = c) := by
    rintro ⟨c, hc⟩
    have h0 : Φ 0 = Φ 1 := (hc 0).trans (hc 1).symm
    dsimp only [Φ] at h0; rw [neg_zero] at h0
    have h1 : (0 : ℝ) = -1 := Real.exp_injective (by linarith)
    norm_num at h1
  have hI : IsNondegInterval I :=
    (isNondegInterval_def I).mpr ⟨ordConnected_Ioi, ⟨1, by simp [I], 2, by simp [I], by norm_num⟩⟩
  have hφ_cd : ContDiffOn ℝ ∞ φ I :=
    contDiffOn_const.mul (contDiffOn_id.log fun _ ht ↦ ne_of_gt ht)
  have hφ_deriv : ∀ t ∈ I, derivWithin φ I t = 2 / t := fun t ht ↦ by
    have hd : HasDerivAt φ (2 * t⁻¹) t := (Real.hasDerivAt_log (ne_of_gt ht)).const_mul 2
    simpa [div_eq_mul_inv] using hd.hasDerivWithinAt.derivWithin (hI.uniqueDiffOn t ht)
  have hφ_reg : IsRegularCurve I φ := (isRegularCurve_def I φ).mpr
    ⟨hI, hφ_cd, fun t ht ↦ by rw [hφ_deriv t ht]; exact div_ne_zero two_ne_zero (ne_of_gt ht)⟩
  have hΦ_deriv : ∀ x : ℝ, deriv Φ x = -6 * Real.exp (-x) := fun x ↦ by
    have hd : HasDerivAt Φ (6 * (Real.exp (-x) * (-1))) x := ((hasDerivAt_neg x).exp).const_mul 6
    simpa [mul_comm, mul_assoc] using hd.deriv
  have hφ_dderiv : ∀ t ∈ I, derivWithin (derivWithin φ I) I t = -(2 / t ^ 2) := fun t ht ↦ by
    have hd_eq : EqOn (derivWithin φ I) (fun s ↦ 2 * s⁻¹) I :=
      fun s hs ↦ by rw [hφ_deriv s hs, div_eq_mul_inv]
    rw [derivWithin_congr hd_eq (hd_eq ht)]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s⁻¹) (2 * (-(t ^ 2)⁻¹)) t :=
      (hasDerivAt_inv (ne_of_gt ht)).const_mul 2
    simpa [div_eq_mul_inv, neg_div] using hd.hasDerivWithinAt.derivWithin (hI.uniqueDiffOn t ht)
  have hφ_cosmo : IsCosmoCurve 1 Φ I φ := by
    refine (isCosmoCurve_def 1 Φ I φ).mpr ⟨hI, hφ_cd, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht
    have hexp : Real.exp (-(2 * Real.log t)) = (t ^ 2)⁻¹ := by
      rw [show -(2 * Real.log t) = Real.log ((t ^ 2)⁻¹) by rw [Real.log_inv, Real.log_pow]; ring,
        Real.exp_log (by positivity)]
    have hH_val : rescaledHubble 1 Φ (φ t, derivWithin φ I t) = 4 / t := by
      rw [rescaledHubble_apply, hφ_deriv t ht]; dsimp only [Φ, φ]
      rw [hexp, div_one, show (2 / t) ^ 2 + 2 * (6 * (t ^ 2)⁻¹) = (4 / t) ^ 2 by
        field_simp [ht_pos.ne']; norm_num, Real.sqrt_sq (by positivity)]
    rw [hφ_dderiv t ht, hH_val, hφ_deriv t ht, hΦ_deriv (φ t)]; dsimp only [φ]; rw [hexp]
    field_simp [ht_pos.ne']; ring
  have himg : φ '' I = J := by
    ext x; simp only [J, mem_univ, iff_true, mem_image]
    exact ⟨Real.exp (x / 2), Real.exp_pos _, by dsimp only [φ]; rw [Real.log_exp]; ring⟩
  have hζ : curveSignature I φ = 1 := by
    rcases curveSignature_eq_one_or_neg_one I φ with h | h
    · exact h
    · have hpos := curveSignature_mul_derivWithin_pos hφ_reg 1 (by simp [I])
      rw [h, hφ_deriv 1 (by simp [I])] at hpos; linarith
  have hEq : EqOn (hjFnOfCurve 1 Φ I φ) H J := fun x _ ↦ by
    have ht_eq : timeParamFn I φ x = Real.exp (x / 2) := by
      have hφx : φ (Real.exp (x / 2)) = x := by dsimp only [φ]; rw [Real.log_exp]; ring
      conv_lhs => rw [← hφx]
      exact timeParamFn_leftInvOn hφ_reg (Real.exp_pos _)
    rw [hjFnOfCurve_apply, hjFnOfSpeed_apply, rescaledHubble_apply, speedFn_apply, ht_eq,
      hφ_deriv _ (Real.exp_pos _)]
    dsimp only [Φ, H]
    have hexp2 : (Real.exp (x / 2)) ^ 2 = Real.exp x := by rw [← Real.exp_nat_mul]; congr 1; ring
    have harg : (2 / Real.exp (x / 2)) ^ 2 + 2 * (6 * Real.exp (-x)) =
        (4 * Real.exp (-x / 2)) ^ 2 := by
      rw [div_pow, hexp2, Real.exp_neg, mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (-x / 2) = -x by ring, Real.exp_neg]; ring
    rw [harg, div_one, Real.sqrt_sq (by positivity)]
  have hreg_img := isRegularHJFunction_hjFnOfCurve_of_isCosmoCurve one_pos hΦ hφ_reg hφ_cosmo
  have hS_img := (prop_varphirec one_pos hΦ hφ_reg).1.mp hφ_cosmo
  rw [himg] at hreg_img hS_img; rw [hζ] at hS_img
  have hH_cd : ContDiffOn ℝ 1 H J :=
    contDiffOn_const.mul (contDiff_neg.div_const 2).exp.contDiffOn
  have hH_pos : ∀ x ∈ J, 0 < H x := fun _ _ ↦ mul_pos (by norm_num) (Real.exp_pos _)
  have hd_eq : ∀ x ∈ J, derivWithin H J x = derivWithin (hjFnOfCurve 1 Φ I φ) J x := fun x _ ↦
    derivWithin_congr (fun y hy ↦ (hEq hy).symm) (hEq (mem_univ x)).symm
  have hH_reg : IsRegularHJFunction 1 Φ J H := by
    rcases (isRegularHJFunction_def 1 Φ J _).mp hreg_img with ⟨hHJ, hne⟩
    rcases (isHJFunction_def 1 Φ J _).mp hHJ with ⟨hJ', _, _, heq⟩
    refine (isRegularHJFunction_def 1 Φ J H).mpr ⟨(isHJFunction_def 1 Φ J H).mpr
        ⟨hJ', hH_cd, hH_pos, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
    · rw [hd_eq x hx, ← hEq hx]; exact heq x hx
    · rw [hd_eq x hx]; exact hne x hx
  have hH_signed : IsSignedHJFunction 1 Φ (-1) J H := by
    rcases (isSignedHJFunction_def 1 Φ (-1) J _).mp hS_img with ⟨hξ', hJ', _, _, heq⟩
    refine (isSignedHJFunction_def 1 Φ (-1) J H).mpr ⟨hξ', hJ', hH_cd, hH_pos, fun x hx ↦ ?_⟩
    rw [hd_eq x hx, ← hEq hx]; exact heq x hx
  exact ⟨1, Φ, I, φ, J, H, one_pos, hΦ, hΦ_nc, hφ_reg, hφ_cosmo, himg, hH_reg, hH_signed, hEq⟩

end Papers.arxiv_2211_10610
