/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlu Li, Min Li, Weipeng Zhu,
   "Ill-posedness for the two component Degasperis-Procesi equation in critical Besov space",
   arXiv:2204.14151, https://arxiv.org/abs/2204.14151, DOI:
   https://doi.org/10.1007/s00605-023-01882-7. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.Analysis.FunctionalSpaces.BesovSpace.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.FourierMultiplier
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Inhomogeneous Littlewood–Paley Cutoffs and Dyadic Blocks

This module defines the 1D inhomogeneous Littlewood–Paley frequency ball `ℬ = {ξ : |ξ| ≤ 4 / 3}`,
dyadic annulus `𝒞 = {ξ : 3 / 4 ≤ |ξ| ≤ 8 / 3}`, radial smooth cutoff `χ`, dyadic annulus
cutoff `φ(ξ) = χ(ξ / 2) - χ(ξ)`, partition of unity `χ(ξ) + ∑_{j ≥ 0} φ(2^{-j} ξ) = 1`, and
integer-indexed dyadic block operators `Δ_j` (`j : ℤ`) used in `arXiv:2204.14151` (Section 2).

## Main declarations

* `Papers.arxiv_2204_14151.paperBall`: low-frequency closed ball `{ξ ∈ ℝ : |ξ| ≤ 4 / 3}`.
* `Papers.arxiv_2204_14151.paperAnnulus`: dyadic frequency annulus
  `{ξ ∈ ℝ : 3 / 4 ≤ |ξ| ≤ 8 / 3}`.
* `Papers.arxiv_2204_14151.paperChi`: radial smooth bump `ContDiffBump (0 : ℝ)` with radii `3 / 4`
  and `4 / 3`.
* `Papers.arxiv_2204_14151.paperPhi`: dyadic annulus cutoff `φ(ξ) = χ(ξ / 2) - χ(ξ)`.
* `Papers.arxiv_2204_14151.paperBlock`: integer-indexed inhomogeneous Littlewood–Paley operator
  `Δ_j : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ)`.
* `Papers.arxiv_2204_14151.hasSum_paperPhi`,
  `Papers.arxiv_2204_14151.paperChi_add_tsum_paperPhi`,
  `Papers.arxiv_2204_14151.tendsto_sum_paperBlock_Icc`: partition-of-unity and dyadic synthesis
  identities.

## Source correspondence

* `arXiv:2204.14151` (`main.tex`, Section 2 `\label{sec2}`):
  `paperBall`, `paperAnnulus`, `paperChi`, `paperPhi`, `paperBlock`, `hasSum_paperPhi`,
  `paperChi_add_tsum_paperPhi`, `tendsto_sum_paperBlock_Icc`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_14151

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal SchwartzMap

/-! ### Littlewood–Paley Cutoffs and Integer-Indexed Dyadic Blocks -/

/-- Closed low-frequency ball `ℬ = {ξ ∈ ℝ : |ξ| ≤ 4 / 3}`. -/
def paperBall : Set ℝ := {ξ : ℝ | |ξ| ≤ 4 / 3}

/-- Dyadic frequency annulus `𝒞 = {ξ ∈ ℝ : 3 / 4 ≤ |ξ| ∧ |ξ| ≤ 8 / 3}`. -/
def paperAnnulus : Set ℝ := {ξ : ℝ | 3 / 4 ≤ |ξ| ∧ |ξ| ≤ 8 / 3}

theorem paperBall_def : paperBall = {ξ : ℝ | |ξ| ≤ 4 / 3} := (rfl)

theorem paperAnnulus_def : paperAnnulus = {ξ : ℝ | 3 / 4 ≤ |ξ| ∧ |ξ| ≤ 8 / 3} := (rfl)

@[simp, grind =] theorem mem_paperBall {ξ : ℝ} : ξ ∈ paperBall ↔ |ξ| ≤ 4 / 3 := Iff.rfl

@[simp, grind =] theorem mem_paperAnnulus {ξ : ℝ} :
    ξ ∈ paperAnnulus ↔ 3 / 4 ≤ |ξ| ∧ |ξ| ≤ 8 / 3 := Iff.rfl

/-- Smooth radial low-frequency cutoff `χ` equal to `1` on `|ξ| ≤ 3 / 4` and supported in
`|ξ| < 4 / 3`. -/
def paperChi : ContDiffBump (0 : ℝ) := ⟨3 / 4, 4 / 3, by positivity, by norm_num⟩

@[simp] theorem paperChi_rIn : paperChi.rIn = 3 / 4 := (rfl)

@[simp] theorem paperChi_rOut : paperChi.rOut = 4 / 3 := (rfl)

theorem contDiff_paperChi {n : ℕ∞} : ContDiff ℝ n paperChi := paperChi.contDiff

@[simp] theorem paperChi_even (ξ : ℝ) : paperChi (-ξ) = paperChi ξ := paperChi.neg ξ

theorem paperChi_mem_Icc (ξ : ℝ) : paperChi ξ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨paperChi.nonneg, paperChi.le_one⟩

theorem paperChi_eq_one_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 3 / 4) : paperChi ξ = 1 :=
  paperChi.one_of_mem_closedBall (by simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hξ)

theorem paperChi_eq_zero_of_le_abs {ξ : ℝ} (hξ : 4 / 3 ≤ |ξ|) : paperChi ξ = 0 :=
  paperChi.zero_of_le_dist (by simpa [dist_zero_right, Real.norm_eq_abs] using hξ)

/-- Support inclusion `supp(χ) ⊆ paperBall`. -/
theorem support_paperChi_subset : Function.support paperChi ⊆ paperBall := fun _ hξ ↦ by
  rw [mem_paperBall]; by_contra h; exact hξ (paperChi_eq_zero_of_le_abs (not_le.1 h).le)

/-- Dyadic annulus cutoff `φ(ξ) = χ(ξ / 2) - χ(ξ)`. -/
def paperPhi (ξ : ℝ) : ℝ := paperChi (ξ / 2) - paperChi ξ

theorem paperPhi_def (ξ : ℝ) : paperPhi ξ = paperChi (ξ / 2) - paperChi ξ := (rfl)

theorem contDiff_paperPhi {n : ℕ∞} : ContDiff ℝ n paperPhi :=
  (paperChi.contDiff.comp (contDiff_id.div_const 2)).sub paperChi.contDiff

@[simp] theorem paperPhi_even (ξ : ℝ) : paperPhi (-ξ) = paperPhi ξ := by
  rw [paperPhi_def, neg_div, paperChi_even, paperChi_even, ← paperPhi_def]

theorem paperPhi_mem_Icc (ξ : ℝ) : paperPhi ξ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [paperPhi_def]
  by_cases h : |ξ / 2| ≤ 3 / 4
  · rw [paperChi_eq_one_of_abs_le h]
    exact ⟨sub_nonneg.2 paperChi.le_one, sub_le_self 1 paperChi.nonneg⟩
  · have hge : 4 / 3 ≤ |ξ| := by
      have : |ξ| / 2 = |ξ / 2| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith
    rw [paperChi_eq_zero_of_le_abs hge, sub_zero]; exact paperChi_mem_Icc (ξ / 2)

theorem paperPhi_eq_zero_of_abs_le {ξ : ℝ} (hξ : |ξ| ≤ 3 / 4) : paperPhi ξ = 0 := by
  have h2 : |ξ / 2| ≤ 3 / 4 := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; linarith
  rw [paperPhi_def, paperChi_eq_one_of_abs_le h2, paperChi_eq_one_of_abs_le hξ, sub_self]

theorem paperPhi_eq_zero_of_le_abs {ξ : ℝ} (hξ : 8 / 3 ≤ |ξ|) : paperPhi ξ = 0 := by
  have h2 : 4 / 3 ≤ |ξ / 2| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; linarith
  rw [paperPhi_def, paperChi_eq_zero_of_le_abs h2, paperChi_eq_zero_of_le_abs (by linarith),
    sub_self]

/-- Support inclusion `supp(φ) ⊆ paperAnnulus`. -/
theorem support_paperPhi_subset : Function.support paperPhi ⊆ paperAnnulus := fun _ hξ ↦ by
  rw [mem_paperAnnulus]
  exact ⟨by by_contra h; exact hξ (paperPhi_eq_zero_of_abs_le (not_le.1 h).le),
    by by_contra h; exact hξ (paperPhi_eq_zero_of_le_abs (not_le.1 h).le)⟩

/-- Compact support of the dyadic annulus cutoff `paperPhi`. -/
theorem hasCompactSupport_paperPhi : HasCompactSupport paperPhi :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (8 / 3)) fun _ hξ ↦
    paperPhi_eq_zero_of_le_abs (not_le.1 (by simpa [mem_closedBall_zero_iff] using hξ)).le

/-- Unit plateau `φ(ξ) = 1` on `4 / 3 ≤ |ξ| ≤ 3 / 2`. -/
theorem paperPhi_eq_one_of_abs_bounds {ξ : ℝ} (hlo : 4 / 3 ≤ |ξ|) (hhi : |ξ| ≤ 3 / 2) :
    paperPhi ξ = 1 := by
  have h2 : |ξ / 2| ≤ 3 / 4 := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; linarith
  rw [paperPhi_def, paperChi_eq_one_of_abs_le h2, paperChi_eq_zero_of_le_abs hlo, sub_zero]

theorem paperChi_inhomogeneousLittlewoodPaley_succ (j : ℕ) (ξ : ℝ) :
    paperChi.inhomogeneousLittlewoodPaley (j + 1) ξ = paperPhi (((2 : ℝ) ^ j)⁻¹ * ξ) := by
  rw [paperChi.inhomogeneousLittlewoodPaley_succ_apply_eq_one_apply j ξ,
    paperChi.inhomogeneousLittlewoodPaley_succ_apply 0, pow_one, pow_zero, inv_one, one_smul,
    smul_eq_mul, smul_eq_mul, paperPhi_def]; ring_nf

/-- Summability `∑_{j ≥ 0} φ(2^{-j} ξ) = 1 - χ(ξ)` at every `ξ ∈ ℝ`. -/
theorem hasSum_paperPhi (ξ : ℝ) :
    HasSum (fun j : ℕ ↦ paperPhi ((2 : ℝ) ^ (-(j : ℤ)) * ξ)) (1 - paperChi ξ) := by
  have h0 := (hasSum_nat_add_iff' 1).2 (paperChi.hasSum_inhomogeneousLittlewoodPaley ξ)
  simp only [Finset.sum_range_one, ContDiffBump.inhomogeneousLittlewoodPaley_zero] at h0
  exact h0.congr_fun fun j ↦ by
    rw [paperChi_inhomogeneousLittlewoodPaley_succ, zpow_neg, zpow_natCast]

/-- Littlewood–Paley partition of unity `χ(ξ) + ∑'_{j : ℕ} φ(2^{-j} ξ) = 1`. -/
theorem paperChi_add_tsum_paperPhi (ξ : ℝ) :
    paperChi ξ + ∑' j : ℕ, paperPhi ((2 : ℝ) ^ (-(j : ℤ)) * ξ) = 1 := by
  rw [(hasSum_paperPhi ξ).tsum_eq]; ring

/-- Integer-indexed inhomogeneous Littlewood–Paley dyadic block operator `Δ_j` (`j : ℤ`). -/
def paperBlock (j : ℤ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  if j ≤ -2 then 0
  else if j = -1 then TemperedDistribution.littlewoodPaleyBlock ℂ paperChi 0
  else TemperedDistribution.littlewoodPaleyBlock ℂ paperChi (j.toNat + 1)

theorem paperBlock_def (j : ℤ) :
    paperBlock j = if j ≤ -2 then 0
      else if j = -1 then TemperedDistribution.littlewoodPaleyBlock ℂ paperChi 0
      else TemperedDistribution.littlewoodPaleyBlock ℂ paperChi (j.toNat + 1) := (rfl)

@[simp] theorem paperBlock_of_le_neg_two {j : ℤ} (hj : j ≤ -2) : paperBlock j = 0 := by
  rw [paperBlock_def, ite_eq_left hj]

@[simp] theorem paperBlock_neg_one :
    paperBlock (-1) = TemperedDistribution.littlewoodPaleyBlock ℂ paperChi 0 := by
  rw [paperBlock_def, ite_eq_right (by omega), ite_eq_left rfl]

@[simp] theorem paperBlock_of_nonneg {j : ℤ} (hj : 0 ≤ j) :
    paperBlock j = TemperedDistribution.littlewoodPaleyBlock ℂ paperChi (j.toNat + 1) := by
  rw [paperBlock_def, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem paperBlock_natCast (j : ℕ) :
    paperBlock (j : ℤ) = TemperedDistribution.littlewoodPaleyBlock ℂ paperChi (j + 1) := by
  rw [paperBlock_of_nonneg (Int.natCast_nonneg j), Int.toNat_natCast]

/-- Re-indexing `∑ j ∈ Icc (-1) N, paperBlock j u` into `TauCeti`'s `littlewoodPaleyBlock`. -/
theorem sum_paperBlock_Icc_eq (N : ℕ) (u : 𝓢'(ℝ, ℂ)) :
    ∑ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), paperBlock j u =
      ∑ k ∈ Finset.range (N + 2), TemperedDistribution.littlewoodPaleyBlock ℂ paperChi k u := by
  symm; refine Finset.sum_bij (fun (k : ℕ) _ ↦ (k : ℤ) - 1)
    (fun k hk ↦ Finset.mem_Icc.2 ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨(j + 1).toNat, Finset.mem_range.2 (by rw [Finset.mem_Icc] at hj; omega),
      by rw [Finset.mem_Icc] at hj; omega⟩) fun k _ ↦ ?_
  rcases k with _ | m
  · simp
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, paperBlock_natCast]

/-- Dyadic synthesis in `𝓢'(ℝ, ℂ)`: `∑_{j=-1}^N paperBlock j u → u` as `N → ∞`. -/
theorem tendsto_sum_paperBlock_Icc (u : 𝓢'(ℝ, ℂ)) :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), paperBlock j u) atTop (𝓝 u) := by
  simp_rw [sum_paperBlock_Icc_eq]
  exact (TemperedDistribution.tendsto_sum_littlewoodPaleyBlock paperChi u).comp
    (tendsto_add_atTop_nat 2)

end Papers.arxiv_2204_14151
