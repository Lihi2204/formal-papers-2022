module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_12034.BowtieConstruction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Bowtie Rank-1 Characterizations, Umbral Index of `B_8`, and Conjecture

Proves the spectral rank-1 characterizations for `bowtie t` and `∂* (bowtie t)`, establishes
that `(bowtie 8).umbralIndex 3 = 1` and
`(bowtie 8).IsOpaque 3`, and states the generalized bowtie umbral conjecture
`BowtieUmbralConjecture` for `8 ≤ t` from Section 4 of Clark, Thomaz, and Stephen, *"On the
Effect of Data Dimensionality on Eigenvector Centrality"* (`arXiv:2201.12034v1`), under standard
Lean axioms.

## Main declarations

- `bowtieRankOne_eq_rightHubs_iff`: exact spectral rank-1 characterization
  `spectralRankSet y 1 = {.rightHub 0, .rightHub 1}` for `B_t` (`1 ≤ t`).
- `shadowRankOne_bowtie_iff`: exact rational and radical spectral rank-1 characterizations
  `spectralRankSet x 1 = {.center}` for `∂* B_t` (`1 ≤ t`).
- `bowtieEight_shadowSpectralRadius_lower`, `bowtieEight_shadowRankOne_eq`: clique-shadow spectral
  radius lower bound and unique rank-1 vertex at `t = 8`.
- `umbralIndex_bowtie_eight`, `isOpaque_bowtie_eight`: proof that `(bowtie 8).umbralIndex 3 = 1`
  and `(bowtie 8).IsOpaque 3`.
- `BowtieUmbralConjecture`, `bowtieUmbralConjecture_def`: the generalized bowtie umbral conjecture
  for `8 ≤ t`.

## Source correspondence

Corresponds to Section  of `main.tex`
(`arXiv:2201.12034v1`):
- : `bowtieRankOne_eq_rightHubs_iff`.
- : `shadowRankOne_bowtie_iff`.
- : `umbralIndex_bowtie_eight`, `isOpaque_bowtie_eight`.
- Unnumbered conjecture at the end of : `BowtieUmbralConjecture`.

## Formalization Notes

See `Papers.arxiv-2201.12034.BowtieErrata` (`erratum_literalBowtie_eight` and
`erratum_shadowBound_wrong_expr`) for the two statement discrepancies in Section
of `arXiv:2201.12034v1`.
-/

@[expose] public section

open scoped Finset Matrix Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 4.1: Spectral rank-1 characterizations (`L:Bound` and `L:ShadowBound`) -/

section BowtieRankOne

/-- Spectral rank-1 characterization for the generalized bowtie `bowtie t` (`1 ≤ t`):
`{.rightHub 0, .rightHub 1}` is the rank-1 vertex set of `(bowtie t).principalEigenvec 3`
if and only if `(t : ℝ) < ρ * Real.sqrt (ρ - 1) - 1`, where `ρ = (bowtie t).spectralRadius 3`. -/
theorem bowtieRankOne_eq_rightHubs_iff {t : ℕ} (ht : 1 ≤ t) :
    Hypergraph.spectralRankSet ((bowtie t).principalEigenvec 3) 1 = {.rightHub 0, .rightHub 1} ↔
      (t : ℝ) < (bowtie t).spectralRadius 3 * Real.sqrt ((bowtie t).spectralRadius 3 - 1) - 1 := by
  have hU := bowtie_isUniform t; have hConn := bowtie_isConnected t
  set y := (bowtie t).principalEigenvec 3; set ρ := (bowtie t).spectralRadius 3
  set α := y .center; set β := y (.rightHub 0); set γ := y (.rightPleat ⟨0, ht⟩)
  set δ := y .leftHub; set ε := y (.leftPleat ⟨0, Nat.succ_pos t⟩)
  obtain ⟨h1, _, h3, h4, h5⟩ := bowtie_hypergraph_eigenequations ht
  change ρ * α ^ 2 = β ^ 2 + (t + 1 : ℝ) * δ * ε at h1; change ρ * γ ^ 2 = β ^ 2 at h3
  change ρ * δ ^ 2 = (t + 1 : ℝ) * α * ε at h4; change ρ * ε ^ 2 = α * δ at h5
  have ⟨hα, hβ, hγ, hδ, hε, hρ⟩ :
      0 < α ∧ 0 < β ∧ 0 < γ ∧ 0 < δ ∧ 0 < ε ∧ 0 < ρ :=
    ⟨(bowtie t).principalEigenvec_pos (by omega) rfl hU hConn _,
      (bowtie t).principalEigenvec_pos (by omega) rfl hU hConn _,
      (bowtie t).principalEigenvec_pos (by omega) rfl hU hConn _,
      (bowtie t).principalEigenvec_pos (by omega) rfl hU hConn _,
      (bowtie t).principalEigenvec_pos (by omega) rfl hU hConn _,
      (bowtie t).spectralRadius_pos_of_isConnected (by omega) rfl hU hConn⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hde : ρ ^ 2 * (δ * ε) = (t + 1 : ℝ) * α ^ 2 := by
    have hprod : (ρ * δ ^ 2) * (ρ * ε ^ 2) = ((t + 1 : ℝ) * α * ε) * (α * δ) := by rw [h4, h5]
    exact mul_right_cancel₀ (mul_pos hδ hε).ne' (by linarith)
  have hab : (ρ ^ 3 - (t + 1 : ℝ) ^ 2) * α ^ 2 = ρ ^ 2 * β ^ 2 := by
    calc (ρ ^ 3 - (t + 1 : ℝ) ^ 2) * α ^ 2
        = ρ ^ 2 * (ρ * α ^ 2) - (t + 1 : ℝ) * ((t + 1 : ℝ) * α ^ 2) := by ring
      _ = ρ ^ 2 * (β ^ 2 + (t + 1 : ℝ) * δ * ε) - (t + 1 : ℝ) * (ρ ^ 2 * (δ * ε)) := by
          rw [h1, hde]
      _ = ρ ^ 2 * β ^ 2 := by ring
  have hρ_cube : (t + 1 : ℝ) ^ 2 < ρ ^ 3 := by
    have hpos : 0 < (ρ ^ 3 - (t + 1 : ℝ) ^ 2) * α ^ 2 :=
      hab ▸ mul_pos (sq_pos_of_pos hρ) (sq_pos_of_pos hβ)
    linarith [pos_of_mul_pos_left hpos (sq_nonneg α)]
  have hγα : γ < α := by
    have hpos : 0 < ρ * (α ^ 2 - γ ^ 2) := by
      rw [show ρ * (α ^ 2 - γ ^ 2) = (t + 1 : ℝ) * δ * ε by linarith]; positivity
    have hsq : γ ^ 2 < α ^ 2 := by linarith [pos_of_mul_pos_right hpos hρ.le]
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hα.le hle 2]
  have hd3 : δ ^ 3 = (t + 1 : ℝ) * ε ^ 3 :=
    mul_left_cancel₀ hρ.ne' <| by
      calc ρ * δ ^ 3 = (ρ * δ ^ 2) * δ := by ring
        _ = ((t + 1 : ℝ) * α * ε) * δ := by rw [h4]
        _ = (t + 1 : ℝ) * (α * δ) * ε := by ring
        _ = (t + 1 : ℝ) * (ρ * ε ^ 2) * ε := by rw [← h5]
        _ = ρ * ((t + 1 : ℝ) * ε ^ 3) := by ring
  have hεδ : ε < δ := by
    have hcube : ε ^ 3 < δ ^ 3 := by have hε3 : 0 < ε ^ 3 := pow_pos hε 3; nlinarith
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hδ.le hle 3]
  have hδα : δ < α := by
    have h4cube : ρ ^ 3 * δ ^ 6 = (t + 1 : ℝ) ^ 2 * α ^ 3 * δ ^ 3 := by
      calc ρ ^ 3 * δ ^ 6 = (ρ * δ ^ 2) ^ 3 := by ring
        _ = ((t + 1 : ℝ) * α * ε) ^ 3 := by rw [h4]
        _ = (t + 1 : ℝ) ^ 2 * α ^ 3 * ((t + 1 : ℝ) * ε ^ 3) := by ring
        _ = (t + 1 : ℝ) ^ 2 * α ^ 3 * δ ^ 3 := by rw [← hd3]
    have hrel : ρ ^ 3 * δ ^ 3 = (t + 1 : ℝ) ^ 2 * α ^ 3 :=
      mul_right_cancel₀ (pow_pos hδ 3).ne' (by rw [← h4cube]; ring)
    have hcube : δ ^ 3 < α ^ 3 :=
      lt_of_mul_lt_mul_left (hrel ▸ mul_lt_mul_of_pos_right hρ_cube (pow_pos hδ 3))
        (sq_nonneg (t + 1 : ℝ))
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hα.le hle 3]
  have hrank_iff : Hypergraph.spectralRankSet y 1 = {.rightHub 0, .rightHub 1} ↔ α < β := by
    refine spectralRankSet_eq_pair_iff y
      (by simp) (by simp) (principalEigenvec_bowtie_rightHub t) fun v hv0 hv1 hvc ↦ ?_
    cases v with
    | center => exact (hvc rfl).elim
    | rightHub k => fin_cases k <;> [exact (hv0 rfl).elim; exact (hv1 rfl).elim]
    | rightPleat i =>
      dsimp only [y]; rw [principalEigenvec_bowtie_rightPleat t i ⟨0, ht⟩]; exact hγα
    | leftHub => exact hδα
    | leftPleat j =>
      dsimp only [y]; rw [principalEigenvec_bowtie_leftPleat t j ⟨0, Nat.succ_pos t⟩]
      exact hεδ.trans hδα
  rw [hrank_iff]
  have hsq_iff : α < β ↔ (t + 1 : ℝ) ^ 2 < ρ ^ 2 * (ρ - 1) := by
    have h12 : α < β ↔ α ^ 2 < β ^ 2 :=
      ⟨fun h ↦ pow_lt_pow_left₀ h hα.le (by omega),
        fun h ↦ by by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hβ.le hle 2]⟩
    rw [h12]
    have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ; have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα
    refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
    · have hmul := mul_lt_mul_of_pos_left hlt hρ2
      rw [← hab] at hmul; linarith [lt_of_mul_lt_mul_right hmul hα2.le]
    · have hmul := mul_lt_mul_of_pos_right (by linarith : ρ ^ 2 < ρ ^ 3 - (t + 1 : ℝ) ^ 2) hα2
      rw [hab] at hmul; exact lt_of_mul_lt_mul_left hmul hρ2.le
  rw [hsq_iff]
  have hρ_gt_one : 1 < ρ := by
    have ht4 : (4 : ℝ) ≤ (t + 1 : ℝ) ^ 2 := by nlinarith
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hρ.le hle 3]
  have hrhs_pos : 0 < ρ * Real.sqrt (ρ - 1) := mul_pos hρ (Real.sqrt_pos.mpr (by linarith))
  have hsqrt_sq : (ρ * Real.sqrt (ρ - 1)) ^ 2 = ρ ^ 2 * (ρ - 1) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  refine ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hlt2 : (t + 1 : ℝ) ^ 2 < (ρ * Real.sqrt (ρ - 1)) ^ 2 := by linarith
    have hlt1 : (t + 1 : ℝ) < ρ * Real.sqrt (ρ - 1) := by
      by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hrhs_pos.le hle 2]
    linarith
  · have hlt2 : (t + 1 : ℝ) ^ 2 < (ρ * Real.sqrt (ρ - 1)) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
    linarith

/-- Spectral rank-1 characterization for the clique-shadow `∂* (bowtie t)` (`1 ≤ t`):
`{.center}` is the unique rank-1 vertex of `(bowtie t).shadowPrincipalVec` if and only if
`(t : ℝ) < (lam ^ 2 - 2 * lam) / (lam + 2)`, and equivalently
`((t : ℝ) + 2 + Real.sqrt ((t : ℝ) ^ 2 + 12 * (t : ℝ) + 4)) / 2 < lam`, where
`lam = (bowtie t).shadowSpectralRadius`. -/
theorem shadowRankOne_bowtie_iff {t : ℕ} (ht : 1 ≤ t) :
    (Hypergraph.spectralRankSet (bowtie t).shadowPrincipalVec 1 = {.center} ↔
      (t : ℝ) < ((bowtie t).shadowSpectralRadius ^ 2 -
        2 * (bowtie t).shadowSpectralRadius) / ((bowtie t).shadowSpectralRadius + 2)) ∧
    (Hypergraph.spectralRankSet (bowtie t).shadowPrincipalVec 1 = {.center} ↔
      ((t : ℝ) + 2 + Real.sqrt ((t : ℝ) ^ 2 + 12 * (t : ℝ) + 4)) / 2 <
        (bowtie t).shadowSpectralRadius) := by
  have hConn := bowtie_isConnected t
  set x := (bowtie t).shadowPrincipalVec; set lam := (bowtie t).shadowSpectralRadius
  set a := x .center; set b := x (.rightHub 0); set c := x (.rightPleat ⟨0, ht⟩)
  set d := x .leftHub; set e := x (.leftPleat ⟨0, Nat.succ_pos t⟩)
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := bowtie_shadow_eigenequations ht
  change lam * a = 2 * b + (t + 1 : ℝ) * (d + e) at hs1
  change lam * b = a + (t + 1 : ℝ) * b + (t : ℝ) * c at hs2
  change lam * c = 2 * b at hs3
  change lam * d = (t + 1 : ℝ) * (a + e) at hs4; change lam * e = a + d at hs5
  have ⟨ha, hb, hc, hd, he, hlam⟩ :
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < lam :=
    ⟨(bowtie t).shadowPrincipalVec_pos rfl hConn _,
      (bowtie t).shadowPrincipalVec_pos rfl hConn _,
      (bowtie t).shadowPrincipalVec_pos rfl hConn _,
      (bowtie t).shadowPrincipalVec_pos rfl hConn _,
      (bowtie t).shadowPrincipalVec_pos rfl hConn _,
      (bowtie t).shadowSpectralRadius_pos rfl hConn⟩
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hlam_gt : (t : ℝ) + 1 < lam := by
    have hpos : 0 < a + (t : ℝ) * c := by positivity
    exact lt_of_mul_lt_mul_right (by linarith : (t + 1 : ℝ) * b < lam * b) hb.le
  have hca : c < a := by
    have hpos : 0 < lam * (a - c) := by
      rw [show lam * (a - c) = (t + 1 : ℝ) * (d + e) by linarith]; positivity
    linarith [pos_of_mul_pos_right hpos hlam.le]
  have hda : d < a := by
    have hpos : 0 < (lam + (t + 1 : ℝ)) * (a - d) := by
      rw [show (lam + (t + 1 : ℝ)) * (a - d) = 2 * b by linarith]; positivity
    linarith [pos_of_mul_pos_right hpos (by positivity : 0 ≤ lam + (t + 1 : ℝ))]
  have hed : e < d := by
    have hde_eq : (lam + (t + 1 : ℝ)) * d = (t + 1 : ℝ) * (lam + 1) * e := by
      calc (lam + (t + 1 : ℝ)) * d = lam * d + (t + 1 : ℝ) * d := by ring
        _ = (t + 1 : ℝ) * (a + d) + (t + 1 : ℝ) * e := by rw [hs4]; ring
        _ = (t + 1 : ℝ) * (lam * e) + (t + 1 : ℝ) * e := by rw [← hs5]
        _ = (t + 1 : ℝ) * (lam + 1) * e := by ring
    have hcoef : lam + (t + 1 : ℝ) < (t + 1 : ℝ) * (lam + 1) := by
      have htl : 0 < (t : ℝ) * lam := by positivity
      linarith
    exact lt_of_mul_lt_mul_left (hde_eq ▸ mul_lt_mul_of_pos_right hcoef he)
      (by positivity : 0 ≤ lam + (t + 1 : ℝ))
  have hrank_iff : Hypergraph.spectralRankSet x 1 = {.center} ↔ b < a := by
    refine spectralRankSet_eq_singleton_of_pair_iff x
      (by simp) (shadowPrincipalVec_bowtie_rightHub t) fun v hvc hv0 hv1 ↦ ?_
    cases v with
    | center => exact (hvc rfl).elim
    | rightHub k => fin_cases k <;> [exact (hv0 rfl).elim; exact (hv1 rfl).elim]
    | rightPleat i =>
      dsimp only [x]; rw [shadowPrincipalVec_bowtie_rightPleat t i ⟨0, ht⟩]; exact hca
    | leftHub => exact hda
    | leftPleat j =>
      dsimp only [x]; rw [shadowPrincipalVec_bowtie_leftPleat t j ⟨0, Nat.succ_pos t⟩]
      exact hed.trans hda
  have hquad_iff : b < a ↔ 0 < lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ) := by
    have hrel : lam * (a - b) = (lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ)) * b := by
      calc lam * (a - b)
          = (lam * a + (t + 1 : ℝ) * lam * b + (t : ℝ) * (lam * c)) -
              (t + 2 : ℝ) * lam * b - 2 * (t : ℝ) * b := by rw [hs3]; ring
        _ = lam * (lam * b) - (t + 2 : ℝ) * lam * b - 2 * (t : ℝ) * b := by rw [hs2]; ring
        _ = (lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ)) * b := by ring
    exact ⟨fun hba ↦ pos_of_mul_pos_left (hrel ▸ mul_pos hlam (sub_pos.mpr hba)) hb.le,
      fun hq ↦ by linarith [pos_of_mul_pos_right (hrel ▸ mul_pos hq hb) hlam.le]⟩
  have hrat_iff : 0 < lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ) ↔
      (t : ℝ) < (lam ^ 2 - 2 * lam) / (lam + 2) := by
    rw [lt_div_iff₀ (by positivity : 0 < lam + 2)]; constructor <;> intro h <;> linarith
  have hsqrt_iff : 0 < lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ) ↔
      ((t : ℝ) + 2 + Real.sqrt ((t : ℝ) ^ 2 + 12 * (t : ℝ) + 4)) / 2 < lam := by
    set D : ℝ := (t : ℝ) ^ 2 + 12 * (t : ℝ) + 4
    have hD_pos : 0 < D := by positivity
    have hlin_pos : 0 < 2 * lam - ((t : ℝ) + 2) := by linarith
    have hcomp : 4 * (lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ)) =
        (2 * lam - ((t : ℝ) + 2)) ^ 2 - D := by simp only [D]; ring
    have hsq_lt : (Real.sqrt D) ^ 2 < (2 * lam - ((t : ℝ) + 2)) ^ 2 ↔
        0 < lam ^ 2 - ((t : ℝ) + 2) * lam - 2 * (t : ℝ) := by
      rw [Real.sq_sqrt hD_pos.le, ← sub_pos, ← hcomp]; constructor <;> intro h <;> linarith
    rw [← hsq_lt]
    have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
    have h12 : Real.sqrt D < 2 * lam - ((t : ℝ) + 2) ↔
        (Real.sqrt D) ^ 2 < (2 * lam - ((t : ℝ) + 2)) ^ 2 :=
      ⟨fun h ↦ pow_lt_pow_left₀ h hsqrt_pos.le (by omega),
        fun h ↦ by by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hlin_pos.le hle 2]⟩
    rw [← h12]; constructor <;> intro h <;> linarith
  exact ⟨hrank_iff.trans (hquad_iff.trans hrat_iff), hrank_iff.trans (hquad_iff.trans hsqrt_iff)⟩

end BowtieRankOne

/-! ### Section 4.2: Proof that `B_8` has umbral index `1` (`T:B8`) and conjecture -/

section BowtieEight

private def bowtieEightHyperTest : BowtieVert 8 → ℝ
  | .center => 95 | .rightHub _ => 94 | .rightPleat _ => 43 | .leftHub => 86 | .leftPleat _ => 41

private lemma bowtieEight_spectralRadius_lower :
    (20681202 / 4410944 : ℝ) ≤ (bowtie 8).spectralRadius 3 := by
  have hnn : ∀ u : BowtieVert 8, 0 ≤ bowtieEightHyperTest u :=
    fun u ↦ by cases u <;> norm_num [bowtieEightHyperTest]
  have hsum : ∑ u : BowtieVert 8, bowtieEightHyperTest u ^ 3 = 4410944 := by
    rw [bowtie_sum_vertices]
    simp only [bowtieEightHyperTest, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hedge : 3 * ∑ e ∈ (bowtie 8).edgeFinset, ∏ v ∈ e, bowtieEightHyperTest v = 20681202 := by
    rw [bowtie_sum_edgeFinset]
    have hc : ∏ v ∈ bowtieCenterEdge 8, bowtieEightHyperTest v = 95 * 94 * 94 := by
      rw [bowtieCenterEdge_def, prod_triple _ (by simp) (by simp)
        (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h))]; rfl
    have hR : ∀ i : Fin 8, ∏ v ∈ bowtieRightEdge 8 i, bowtieEightHyperTest v = 94 * 94 * 43 :=
      fun i ↦ by rw [bowtieRightEdge_def, prod_triple _
        (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h)) (by simp) (by simp)]; rfl
    have hL : ∀ j : Fin 9, ∏ v ∈ bowtieLeftEdge 8 j, bowtieEightHyperTest v = 95 * 86 * 41 :=
      fun j ↦ by rw [bowtieLeftEdge_def, prod_triple _ (by simp) (by simp) (by simp)]; rfl
    rw [hc]; simp_rw [hR, hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hle := le_spectralRadius_three_of_nonneg (bowtie_isUniform 8) bowtieEightHyperTest hnn
    4410944 (by norm_num) hsum
  rwa [hedge] at hle

private def bowtieEightShadowTest : BowtieVert 8 → ℝ
  | .center => 6 | .rightHub _ => 5 | .rightPleat _ => 1 | .leftHub => 5 | .leftPleat _ => 1

/-- Variational Rayleigh-quotient lower bound `(367 / 32 : ℝ) ≤ (bowtie 8).shadowSpectralRadius`. -/
theorem bowtieEight_shadowSpectralRadius_lower :
    (367 / 32 : ℝ) ≤ (bowtie 8).shadowSpectralRadius := by
  set M := (bowtie 8).cooccurrenceMatrix; set lam := (bowtie 8).shadowSpectralRadius
  have hdot : bowtieEightShadowTest ⬝ᵥ bowtieEightShadowTest = 128 := by
    change (∑ v : BowtieVert 8, bowtieEightShadowTest v * bowtieEightShadowTest v) = 128
    rw [bowtie_sum_vertices]
    simp only [bowtieEightShadowTest, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hquad : bowtieEightShadowTest ⬝ᵥ (M *ᵥ bowtieEightShadowTest) = 1468 := by
    rw [(bowtie 8).dotProduct_mulVec_cooccurrenceMatrix, bowtie_sum_edgeFinset]
    have hc : (∑ v ∈ bowtieCenterEdge 8, bowtieEightShadowTest v) ^ 2 -
        ∑ v ∈ bowtieCenterEdge 8, bowtieEightShadowTest v ^ 2 = 170 := by
      rw [bowtieCenterEdge_def,
        sum_triple bowtieEightShadowTest (by simp) (by simp)
          (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h)),
        sum_triple (fun v ↦ bowtieEightShadowTest v ^ 2) (by simp) (by simp)
          (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h))]
      norm_num [bowtieEightShadowTest]
    have hR : ∀ i : Fin 8, (∑ v ∈ bowtieRightEdge 8 i, bowtieEightShadowTest v) ^ 2 -
        ∑ v ∈ bowtieRightEdge 8 i, bowtieEightShadowTest v ^ 2 = 70 := fun i ↦ by
      rw [bowtieRightEdge_def,
        sum_triple bowtieEightShadowTest
          (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h)) (by simp) (by simp),
        sum_triple (fun v ↦ bowtieEightShadowTest v ^ 2)
          (fun h ↦ Fin.zero_ne_one (BowtieVert.rightHub.inj h)) (by simp) (by simp)]
      norm_num [bowtieEightShadowTest]
    have hL : ∀ j : Fin 9, (∑ v ∈ bowtieLeftEdge 8 j, bowtieEightShadowTest v) ^ 2 -
        ∑ v ∈ bowtieLeftEdge 8 j, bowtieEightShadowTest v ^ 2 = 82 := fun j ↦ by
      rw [bowtieLeftEdge_def, sum_triple bowtieEightShadowTest (by simp) (by simp) (by simp),
        sum_triple (fun v ↦ bowtieEightShadowTest v ^ 2) (by simp) (by simp) (by simp)]
      norm_num [bowtieEightShadowTest]
    rw [hc]; simp_rw [hR, hL, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; norm_num
  have hray :=
    (bowtie 8).cooccurrenceMatrix_isHermitian.dotProduct_mulVec_le_perronRoot_mul_dotProduct
      bowtieEightShadowTest
  change bowtieEightShadowTest ⬝ᵥ (M *ᵥ bowtieEightShadowTest) ≤
    lam * (bowtieEightShadowTest ⬝ᵥ bowtieEightShadowTest) at hray
  rw [hquad, hdot] at hray; linarith

/-- The unique clique-shadow rank-1 vertex of `∂* (bowtie 8)` is `.center`. -/
theorem bowtieEight_shadowRankOne_eq :
    Hypergraph.spectralRankSet (bowtie 8).shadowPrincipalVec 1 = {.center} := by
  have hlam := bowtieEight_shadowSpectralRadius_lower
  have hsqrt : Real.sqrt ((8 : ℝ) ^ 2 + 12 * (8 : ℝ) + 4) < 207 / 16 := by
    rw [show (8 : ℝ) ^ 2 + 12 * (8 : ℝ) + 4 = 164 by norm_num, Real.sqrt_lt' (by norm_num)]
    norm_num
  exact (shadowRankOne_bowtie_iff (by omega : 1 ≤ 8)).2.mpr (by linarith)

/-- The `8`-pleated generalized bowtie `bowtie 8` has umbral index `1`: its hypergraph rank-1
vertices are `{.rightHub 0, .rightHub 1}`, whereas its clique-shadow rank-1 vertex is
`{.center}`. -/
theorem umbralIndex_bowtie_eight : (bowtie 8).umbralIndex 3 = 1 := by
  set ρ := (bowtie 8).spectralRadius 3
  have hρ_ge : (20681202 / 4410944 : ℝ) ≤ ρ := bowtieEight_spectralRadius_lower
  have hρ_gt1 : 1 < ρ := by linarith
  have hpoly : (81 : ℝ) < ρ ^ 2 * (ρ - 1) := by
    have hprod := mul_le_mul (pow_le_pow_left₀ (by norm_num) hρ_ge 2)
      (by linarith : (20681202 / 4410944 : ℝ) - 1 ≤ ρ - 1) (by norm_num) (sq_nonneg ρ)
    have hnum : (81 : ℝ) < (20681202 / 4410944 : ℝ) ^ 2 * ((20681202 / 4410944 : ℝ) - 1) := by
      norm_num
    linarith
  have hrhs_pos : 0 < ρ * Real.sqrt (ρ - 1) :=
    mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  have hsqrt_sq : (ρ * Real.sqrt (ρ - 1)) ^ 2 = ρ ^ 2 * (ρ - 1) := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]
  have hlt9 : (9 : ℝ) < ρ * Real.sqrt (ρ - 1) := by
    by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ hrhs_pos.le hle 2]
  have hhyp : (8 : ℝ) < ρ * Real.sqrt (ρ - 1) - 1 := by linarith
  have hrankH : Hypergraph.spectralRankSet ((bowtie 8).principalEigenvec 3) 1 =
      {.rightHub 0, .rightHub 1} :=
    (bowtieRankOne_eq_rightHubs_iff (by omega : 1 ≤ 8)).mpr hhyp
  rw [(bowtie 8).umbralIndex_eq_one_iff 3, hrankH, bowtieEight_shadowRankOne_eq]
  intro heq
  have hmem : (BowtieVert.center : BowtieVert 8) ∈
      ({.rightHub 0, .rightHub 1} : Finset (BowtieVert 8)) :=
    heq ▸ Finset.mem_singleton_self (BowtieVert.center : BowtieVert 8)
  simp at hmem

/-- The `8`-pleated generalized bowtie `bowtie 8` is opaque (`(bowtie 8).IsOpaque 3`). -/
theorem isOpaque_bowtie_eight : (bowtie 8).IsOpaque 3 := by
  rw [(bowtie 8).isOpaque_iff_umbralIndex_pos 3, umbralIndex_bowtie_eight]
  norm_num

/-- Conjecture of Clark, Thomaz, and Stephen (`arXiv:2201.12034v1`): every `t`-pleated generalized
bowtie `bowtie t` with `8 ≤ t` has umbral index `1`. -/
def BowtieUmbralConjecture : Prop :=
  ∀ t : ℕ, 8 ≤ t → (bowtie t).umbralIndex 3 = 1

lemma bowtieUmbralConjecture_def :
    BowtieUmbralConjecture ↔ ∀ t : ℕ, 8 ≤ t → (bowtie t).umbralIndex 3 = 1 :=
  Iff.rfl

end BowtieEight

end Papers.arxiv_2201_12034
