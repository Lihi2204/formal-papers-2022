module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrè van Renssen, Yuan Sha, Yucheng Sun,
   Sampson Wong, "The Tight Spanning Ratio of the Rectangle Delaunay Triangulation",
   arXiv:2211.11987, https://arxiv.org/abs/2211.11987. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11987.CrossingSequence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Potential and Maximal-Path Lemmas (Section 3, Lemmas 4, 5, 7)

This module proves the first three structural lemmas for a crossing sequence `S` when `R(u, v)` is
empty and `(u, v)` is not an edge of `rectDelaunayGraph L P`:

* **Lemma 4** (`\label{lem:potential}`, `main.tex:144-198`): `hasPotential_one`,
  `hasPotential_succ`, `hasPotential_of_forall_not_inductive`.
* **Lemma 5** (`\label{lem:inductiveEast}`, `main.tex:202-208`):
  `dist_le_of_hasPotential_sideE`, `dist_le_of_hasPotential_inductivePoint_sideE`.
* **Lemma 7** (`\label{lem:maximalPath}`, `main.tex:228-234`):
  `maximalHighPath_bound`, `maximalLowPath_bound`.
-/

public section

namespace Papers.arxiv_2211_11987

namespace CrossingSequence

variable {L : ℝ} {P : Finset Point2D} {u v : P}

/-! ### Side-Placement Geometry for Steep Steps and Lemma 4 -/

private theorem not_sideW_sideN_of_left {R : Homothet L} {h l w : P}
    (hL : 0 < L) (hgp : InGeneralPosition L P)
    (hxl : l.1 0 < h.1 0) (hyl : l.1 1 < h.1 1)
    (hhc : h.1 ∈ R.closedSet) (hlc : l.1 ∈ R.closedSet)
    (hwB : w.1 ∈ R.boundarySet) (hw_ne_h : w ≠ h) (hw_ne_l : w ≠ l)
    (hcr : 0 < cross2D (h.1 - l.1) (w.1 - l.1)) :
    ¬ (R.xW = l.1 0 ∧ R.yN = h.1 1) := by
  rintro ⟨hxW, hyN⟩
  simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
  rcases (R.mem_boundarySet_iff hL w.1).mp hwB with hW | hE | hS | hN
  · exact hgp.distinct_x w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l) (hW.1.trans hxW)
  · have hxge : h.1 0 ≤ w.1 0 := by linarith only [hhc.2.1, hE.1]
    have hyle : w.1 1 ≤ h.1 1 := by linarith only [hyN, hE.2.2]
    nlinarith only [hcr, hxl, hyl, hxge, hyle]
  · have hyle : w.1 1 ≤ l.1 1 := by linarith only [hlc.2.2.1, hS.2.2]
    have hxge : l.1 0 ≤ w.1 0 := by linarith only [hxW, hS.1]
    nlinarith only [hcr, hxl, hyl, hxge, hyle]
  · exact hgp.distinct_y w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h) (hN.2.2.trans hyN)

private theorem not_sideE_sideS_of_right {R : Homothet L} {h l w : P}
    (hL : 0 < L) (hgp : InGeneralPosition L P)
    (hxl : l.1 0 < h.1 0) (hyl : l.1 1 < h.1 1)
    (hhc : h.1 ∈ R.closedSet) (hlc : l.1 ∈ R.closedSet)
    (hwB : w.1 ∈ R.boundarySet) (hw_ne_h : w ≠ h) (hw_ne_l : w ≠ l)
    (hcr : cross2D (h.1 - l.1) (w.1 - l.1) < 0) :
    ¬ (R.xE = h.1 0 ∧ R.yS = l.1 1) := by
  rintro ⟨hxE, hyS⟩
  simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
  rcases (R.mem_boundarySet_iff hL w.1).mp hwB with hW | hE | hS | hN
  · have hxle : w.1 0 ≤ l.1 0 := by linarith only [hlc.1, hW.1]
    have hyge : l.1 1 ≤ w.1 1 := by linarith only [hyS, hW.2.1]
    nlinarith only [hcr, hxl, hyl, hxle, hyge]
  · exact hgp.distinct_x w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h) (hE.1.trans hxE)
  · exact hgp.distinct_y w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l) (hS.2.2.trans hyS)
  · have hyge : h.1 1 ≤ w.1 1 := by linarith only [hhc.2.2.2, hN.2.2]
    have hxle : w.1 0 ≤ h.1 0 := by linarith only [hxE, hN.2.1]
    nlinarith only [hcr, hxl, hyl, hxle, hyge]

private theorem not_sideW_sideS_of_left_gt {R : Homothet L} {h l w : P}
    (hL : 0 < L) (hgp : InGeneralPosition L P)
    (hxl : h.1 0 < l.1 0) (hyl : l.1 1 < h.1 1)
    (hhc : h.1 ∈ R.closedSet) (hlc : l.1 ∈ R.closedSet)
    (hwB : w.1 ∈ R.boundarySet) (hw_ne_h : w ≠ h) (hw_ne_l : w ≠ l)
    (hcr : 0 < cross2D (h.1 - l.1) (w.1 - l.1)) :
    ¬ (R.xW = h.1 0 ∧ R.yS = l.1 1) := by
  rintro ⟨hxW, hyS⟩
  simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
  rcases (R.mem_boundarySet_iff hL w.1).mp hwB with hW | hE | hS | hN
  · exact hgp.distinct_x w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h) (hW.1.trans hxW)
  · have hxge : l.1 0 ≤ w.1 0 := by linarith only [hlc.2.1, hE.1]
    have hyge : l.1 1 ≤ w.1 1 := by linarith only [hyS, hE.2.1]
    nlinarith only [hcr, hxl, hyl, hxge, hyge]
  · exact hgp.distinct_y w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l) (hS.2.2.trans hyS)
  · have hyge : h.1 1 ≤ w.1 1 := by linarith only [hhc.2.2.2, hN.2.2]
    have hxge : h.1 0 ≤ w.1 0 := by linarith only [hxW, hN.1]
    nlinarith only [hcr, hxl, hyl, hxge, hyge]

private theorem not_sideE_sideN_of_right_gt {R : Homothet L} {h l w : P}
    (hL : 0 < L) (hgp : InGeneralPosition L P)
    (hxl : h.1 0 < l.1 0) (hyl : l.1 1 < h.1 1)
    (hhc : h.1 ∈ R.closedSet) (hlc : l.1 ∈ R.closedSet)
    (hwB : w.1 ∈ R.boundarySet) (hw_ne_h : w ≠ h) (hw_ne_l : w ≠ l)
    (hcr : cross2D (h.1 - l.1) (w.1 - l.1) < 0) :
    ¬ (R.xE = l.1 0 ∧ R.yN = h.1 1) := by
  rintro ⟨hxE, hyN⟩
  simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
  rcases (R.mem_boundarySet_iff hL w.1).mp hwB with hW | hE | hS | hN
  · have hxle : w.1 0 ≤ h.1 0 := by linarith only [hhc.1, hW.1]
    have hyle : w.1 1 ≤ h.1 1 := by linarith only [hyN, hW.2.2]
    nlinarith only [hcr, hxl, hyl, hxle, hyle]
  · exact hgp.distinct_x w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l) (hE.1.trans hxE)
  · have hyle : w.1 1 ≤ l.1 1 := by linarith only [hlc.2.2.1, hS.2.2]
    have hxle : w.1 0 ≤ l.1 0 := by linarith only [hxE, hS.2.1]
    nlinarith only [hcr, hxl, hyl, hxle, hyle]
  · exact hgp.distinct_y w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h) (hN.2.2.trans hyN)

/-- Steep transition bound when `l_i 0 < h_i 0` (`main.tex:153-184`, Eqs. (1)-(2)). -/
private theorem steep_cwDist_diff_lt (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < S.k)
    (hsteep : ¬ S.IsInductive i) (hxl : (S.l i).1 0 < (S.h i).1 0) :
    (S.rect (i + 1)).cwDist (S.h i).1 (S.l i).1 - (S.rect i).cwDist (S.h i).1 (S.l i).1 ≤
      (2 + 2 * L) * ((S.rect (i + 1)).xE - (S.rect i).xE) ∧
    (S.h i).1 ∈ (S.rect (i + 1)).sideN ∧
    ((S.l i).1 ∈ (S.rect (i + 1)).sideS ∨ (S.l i).1 ∈ (S.rect (i + 1)).sideW) := by
  let R₁ := S.rect i
  let R₂ := S.rect (i + 1)
  let h := S.h i
  let l := S.l i
  have hhBnd := S.h_bounds i hi1 hik
  have hlBnd := S.l_bounds i hi1 hik
  have hyl : l.1 1 < h.1 1 := by linarith [hhBnd.2.2, hlBnd.2.2]
  have hxl' : l.1 0 < h.1 0 := hxl
  have hst : L * (h.1 0 - l.1 0) < h.1 1 - l.1 1 := by
    have hs := (isSteep_iff L l.1 h.1).mp hsteep
    simp only [dx_eq_abs_sub, dy_eq_abs_sub, abs_of_neg (sub_neg.mpr hxl'),
      abs_of_neg (sub_neg.mpr hyl)] at hs
    linarith
  have hhB₁ := S.h_on_bdry i hi1 hik.le
  have hlB₁ := S.l_on_bdry i hi1 hik.le
  have hhB₂ : h.1 ∈ R₂.boundarySet := S.prev_h_on_bdry (i + 1) (by omega) hik
  have hlB₂ : l.1 ∈ R₂.boundarySet := S.prev_l_on_bdry (i + 1) (by omega) hik
  have hR₁_emp := S.rect_empty i hi1 hik.le
  obtain ⟨wL, hwL_h, hwL_l, hwLB, hcrL⟩ := S.exists_prev_left hi1 hik hu0 hvy
  have hwR_ex : ∃ wR : P, wR ≠ h ∧ wR ≠ l ∧ wR.1 ∈ R₂.boundarySet ∧
      cross2D (h.1 - l.1) (wR.1 - l.1) < 0 := by
    rcases S.step_right i hi1 hik with ⟨hne, hleq, hcrR⟩ | ⟨hheq, hne, hcrR⟩
    · refine ⟨S.h (i + 1), hne, ?_, S.h_on_bdry (i + 1) (by omega) hik, hcrR⟩
      change S.h (i + 1) ≠ S.l i
      rw [← hleq]; exact S.h_ne_l (by omega) hik hvy
    · refine ⟨S.l (i + 1), ?_, hne, S.l_on_bdry (i + 1) (by omega) hik, hcrR⟩
      change S.l (i + 1) ≠ S.h i
      rw [← hheq]; exact (S.h_ne_l (by omega) hik hvy).symm
  obtain ⟨wR, hwR_h, hwR_l, hwRB, hcrR⟩ := hwR_ex
  -- Side placement on R₁: l on S (l 0 ≠ xW), h on N or E.
  have hR₁_lS : l.1 ∈ R₁.sideS := by
    rcases (R₁.mem_boundarySet_iff hL l.1).mp hlB₁ with hW | hE | hS | hN
    · exfalso
      rcases (R₁.mem_boundarySet_iff hL h.1).mp hhB₁ with hhW | hhE | hhS | hhN
      · linarith only [hhW.1, hW.1, hxl]
      · have hw_eq : R₁.width = h.1 0 - l.1 0 := by
          have : h.1 0 = R₁.xW + R₁.width := hhE.1; linarith only [this, hW.1]
        have hht : h.1 1 - l.1 1 ≤ L * R₁.width := by
          have : h.1 1 ≤ R₁.yS + L * R₁.width := hhB₁.1.2.2.2; linarith only [this, hlB₁.1.2.2.1]
        rw [hw_eq] at hht; linarith only [hst, hht]
      · linarith only [hhS.2.2, hlB₁.1.2.2.1, hyl]
      · exact not_sideW_sideN_of_left hL hgp hxl hyl hhB₁.1 hlB₁.1 hwLB hwL_h hwL_l hcrL
          ⟨hW.1.symm, hhN.2.2.symm⟩
    · exfalso; linarith only [hE.1, hhB₁.1.2.1, hxl]
    · exact hS
    · exfalso; linarith only [hN.2.2, hhB₁.1.2.2.2, hyl]
  have hR₁_hNE : h.1 ∈ R₁.sideN ∨ h.1 ∈ R₁.sideE := by
    rcases (R₁.mem_boundarySet_iff hL h.1).mp hhB₁ with hhW | hhE | hhS | hhN
    · exfalso; linarith only [hhW.1, hlB₁.1.1, hxl]
    · exact Or.inr hhE
    · exfalso; linarith only [hhS.2.2, hlB₁.1.2.2.1, hyl]
    · exact Or.inl hhN
  -- Side placement on R₂: h on N, l on S or W.
  have hR₂_hN : h.1 ∈ R₂.sideN := by
    rcases (R₂.mem_boundarySet_iff hL h.1).mp hhB₂ with hhW | hhE | hhS | hhN
    · exfalso; linarith only [hhW.1, hlB₂.1.1, hxl]
    · exfalso
      rcases (R₂.mem_boundarySet_iff hL l.1).mp hlB₂ with hlW | hlE | hlS | hlN
      · have hw_eq : R₂.width = h.1 0 - l.1 0 := by
          have : h.1 0 = R₂.xW + R₂.width := hhE.1; linarith only [this, hlW.1]
        have hht : h.1 1 - l.1 1 ≤ L * R₂.width := by
          have : h.1 1 ≤ R₂.yS + L * R₂.width := hhB₂.1.2.2.2; linarith only [this, hlB₂.1.2.2.1]
        rw [hw_eq] at hht; linarith only [hst, hht]
      · linarith only [hlE.1, hhB₂.1.2.1, hxl]
      · exact not_sideE_sideS_of_right hL hgp hxl hyl hhB₂.1 hlB₂.1 hwRB hwR_h hwR_l hcrR
          ⟨hhE.1.symm, hlS.2.2.symm⟩
      · linarith only [hlN.2.2, hhB₂.1.2.2.2, hyl]
    · exfalso; linarith only [hhS.2.2, hlB₂.1.2.2.1, hyl]
    · exact hhN
  have hR₂_lSW : l.1 ∈ R₂.sideS ∨ l.1 ∈ R₂.sideW := by
    rcases (R₂.mem_boundarySet_iff hL l.1).mp hlB₂ with hlW | hlE | hlS | hlN
    · exact Or.inr hlW
    · exfalso; linarith only [hlE.1, hhB₂.1.2.1, hxl]
    · exact Or.inl hlS
    · exfalso; linarith only [hlN.2.2, hhB₂.1.2.2.2, hyl]
  -- Also l 0 ≠ R₁.xW whenever h ∈ R₁.sideN (and when h ∈ R₁.sideE, steepness forces l 0 ≠ R₁.xW!).
  have hl_ne_xW₁ : l.1 0 ≠ R₁.xW := by
    intro heq
    rcases hR₁_hNE with hhN | hhE
    · exact not_sideW_sideN_of_left hL hgp hxl hyl hhB₁.1 hlB₁.1 hwLB hwL_h hwL_l hcrL
        ⟨heq.symm, hhN.2.2.symm⟩
    · have hw_eq : R₁.width = h.1 0 - l.1 0 := by
        have : h.1 0 = R₁.xW + R₁.width := hhE.1; linarith only [this, heq]
      have hht : h.1 1 - l.1 1 ≤ L * R₁.width := by
        have : h.1 1 ≤ R₁.yS + L * R₁.width := hhB₁.1.2.2.2; linarith only [this, hlB₁.1.2.2.1]
      rw [hw_eq] at hht; linarith only [hst, hht]
  -- Show R₁.xE ≤ R₂.xE in all cases.
  have hxE_le : R₁.xE ≤ R₂.xE := by
    rcases hR₁_hNE with hhN | hhE
    · have hw₁ : L * R₁.width = h.1 1 - l.1 1 := by
        have : h.1 1 = R₁.yS + L * R₁.width := hhN.2.2; linarith only [this, hR₁_lS.2.2]
      rcases hR₂_lSW with hlS₂ | hlW₂
      · have hw₂ : L * R₂.width = h.1 1 - l.1 1 := by
          have : h.1 1 = R₂.yS + L * R₂.width := hR₂_hN.2.2; linarith only [this, hlS₂.2.2]
        have hweq : R₁.width = R₂.width := by nlinarith only [hL, hw₁, hw₂]
        by_contra hgt; push Not at hgt
        have hxW_lt : R₂.xW < R₁.xW := by
          have e1 : R₁.xE = R₁.xW + R₁.width := rfl
          have e2 : R₂.xE = R₂.xW + R₂.width := rfl
          linarith only [e1, e2, hweq, hgt]
        -- Since wR ∈ ∂R₂ has cross2D < 0 and h on N, l on S, wR must be on E of R₂!
        have hwR_E : wR.1 ∈ R₂.sideE := by
          rcases (R₂.mem_boundarySet_iff hL wR.1).mp hwRB with wW | wE | wS | wN
          · exfalso
            simp only [cross2D_eq_det, PiLp.sub_apply] at hcrR
            have hxle : wR.1 0 ≤ l.1 0 := by linarith only [hlB₂.1.1, wW.1]
            have hyge : l.1 1 ≤ wR.1 1 := by linarith only [hlS₂.2.2, wW.2.1]
            nlinarith only [hcrR, hxl, hyl, hxle, hyge]
          · exact wE
          · exact absurd (wS.2.2.trans hlS₂.2.2.symm)
              (hgp.distinct_y wR.2 l.2 (Subtype.coe_ne_coe.mpr hwR_l))
          · exact absurd (wN.2.2.trans hR₂_hN.2.2.symm)
              (hgp.distinct_y wR.2 h.2 (Subtype.coe_ne_coe.mpr hwR_h))
        have hwR_y : l.1 1 < wR.1 1 ∧ wR.1 1 < h.1 1 :=
          ⟨lt_of_le_of_ne (by linarith only [hlS₂.2.2, hwR_E.2.1])
              (hgp.distinct_y wR.2 l.2 (Subtype.coe_ne_coe.mpr hwR_l)).symm,
           lt_of_le_of_ne (by linarith only [hR₂_hN.2.2, hwR_E.2.2])
              (hgp.distinct_y wR.2 h.2 (Subtype.coe_ne_coe.mpr hwR_h))⟩
        have hwR_x_gt : R₁.xW < wR.1 0 := by
          have : h.1 0 ≤ wR.1 0 := by linarith only [hhB₂.1.2.1, hwR_E.1]
          linarith only [this, hlB₁.1.1, hxl]
        exact hR₁_emp wR.1 wR.2 ⟨hwR_x_gt, by linarith only [hwR_E.1, hgt],
          by linarith only [hR₁_lS.2.2, hwR_y.1], by linarith only [hhN.2.2, hwR_y.2]⟩
      · have hw₂_ge : h.1 1 - l.1 1 ≤ L * R₂.width := by
          have : h.1 1 = R₂.yS + L * R₂.width := hR₂_hN.2.2; linarith only [this, hlB₂.1.2.2.1]
        have hw_le : R₁.width ≤ R₂.width := by nlinarith only [hL, hw₁, hw₂_ge]
        have e1 : R₁.xE = R₁.xW + R₁.width := rfl
        have e2 : R₂.xE = R₂.xW + R₂.width := rfl
        linarith only [e1, e2, hw_le, hlB₁.1.1, hlW₂.1]
    · linarith only [hhE.1, hhB₂.1.2.1]
  -- Compute cwDist difference in all 4 combinations!
  refine ⟨?_, hR₂_hN, hR₂_lSW⟩
  have hcw₁ : R₁.cwDist h.1 l.1 = (R₁.xE - h.1 0) + (h.1 1 - l.1 1) + (R₁.xE - l.1 0) := by
    rcases hR₁_hNE with hhN | hhE
    · rw [R₁.cwDist_sideN_sideS hL hhN hR₁_lS hl_ne_xW₁]
      have hht : R₁.height = h.1 1 - l.1 1 := by
        simp only [Homothet.height_eq_mul_width]
        have : h.1 1 = R₁.yS + L * R₁.width := hhN.2.2; linarith only [this, hR₁_lS.2.2]
      rw [hht]
    · rw [R₁.cwDist_sideE_sideS hL hhE hR₁_lS hl_ne_xW₁, ← hR₁_lS.2.2, ← hhE.1]
      ring
  rcases hR₂_lSW with hlS₂ | hlW₂
  · by_cases hlW : l.1 0 = R₂.xW
    · -- Corner case: l on both W and S of R₂! Same formula as W side!
      have hlW' : l.1 ∈ R₂.sideW := ⟨hlW, hlS₂.2.2.ge, by linarith only [hlS₂.2.2, hR₂_hN.2.2, hyl]⟩
      rw [R₂.cwDist_sideN_sideW hR₂_hN hlW' (by linarith only [hR₂_hN.2.2, hyl]), hcw₁]
      have hht : R₂.height = h.1 1 - l.1 1 := by
        simp only [Homothet.height_eq_mul_width]
        have : h.1 1 = R₂.yS + L * R₂.width := hR₂_hN.2.2; linarith only [this, hlS₂.2.2]
      have hw : R₂.width = R₂.xE - l.1 0 := by
        have : R₂.xE = R₂.xW + R₂.width := rfl; linarith only [this, hlW]
      rw [hht, hw, hlS₂.2.2]
      nlinarith only [hL, hxE_le]
    · rw [R₂.cwDist_sideN_sideS hL hR₂_hN hlS₂ hlW, hcw₁]
      have hht : R₂.height = h.1 1 - l.1 1 := by
        simp only [Homothet.height_eq_mul_width]
        have : h.1 1 = R₂.yS + L * R₂.width := hR₂_hN.2.2; linarith only [this, hlS₂.2.2]
      rw [hht]
      nlinarith only [hL, hxE_le]
  · rw [R₂.cwDist_sideN_sideW hR₂_hN hlW₂ (by linarith only [hR₂_hN.2.2, hyl]), hcw₁]
    have hw₂ : R₂.width = R₂.xE - l.1 0 := by
      have : R₂.xE = R₂.xW + R₂.width := rfl; linarith only [this, hlW₂.1]
    have hyS₂ : R₂.yS = h.1 1 - L * R₂.width := by
      have : h.1 1 = R₂.yS + L * R₂.width := hR₂_hN.2.2; linarith only [this]
    have hht₂ : R₂.height = L * R₂.width := rfl
    have hbase : L * (R₁.xE - l.1 0) ≤ h.1 1 - l.1 1 := by
      rcases hR₁_hNE with hhN | hhE
      · have : R₁.xE - l.1 0 ≤ R₁.width := by
          have : R₁.xE = R₁.xW + R₁.width := rfl; linarith only [this, hlB₁.1.1]
        have hht : L * R₁.width = h.1 1 - l.1 1 := by
          have : h.1 1 = R₁.yS + L * R₁.width := hhN.2.2; linarith only [this, hR₁_lS.2.2]
        nlinarith only [hL, this, hht]
      · rw [← hhE.1]; exact hst.le
    rw [hht₂, hyS₂, hw₂]
    nlinarith only [hL, hbase, hxE_le]

/-- Steep transition bound when `h_i 0 < l_i 0` (vertical symmetric counterpart). -/
private theorem steep_cwDist_diff_gt (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < S.k)
    (hsteep : ¬ S.IsInductive i) (hxl : (S.h i).1 0 < (S.l i).1 0) :
    (S.rect (i + 1)).cwDist (S.h i).1 (S.l i).1 - (S.rect i).cwDist (S.h i).1 (S.l i).1 ≤
      (2 + 2 * L) * ((S.rect (i + 1)).xE - (S.rect i).xE) ∧
    (S.l i).1 ∈ (S.rect (i + 1)).sideS ∧
    ((S.h i).1 ∈ (S.rect (i + 1)).sideN ∨ (S.h i).1 ∈ (S.rect (i + 1)).sideW) := by
  let R₁ := S.rect i
  let R₂ := S.rect (i + 1)
  let h := S.h i
  let l := S.l i
  have hhBnd := S.h_bounds i hi1 hik
  have hlBnd := S.l_bounds i hi1 hik
  have hyl : l.1 1 < h.1 1 := by linarith [hhBnd.2.2, hlBnd.2.2]
  have hxl' : h.1 0 < l.1 0 := hxl
  have hst : L * (l.1 0 - h.1 0) < h.1 1 - l.1 1 := by
    have hs := (isSteep_iff L l.1 h.1).mp hsteep
    simp only [dx_eq_abs_sub, dy_eq_abs_sub, abs_of_pos (sub_pos.mpr hxl'),
      abs_of_neg (sub_neg.mpr hyl)] at hs
    linarith
  have hhB₁ := S.h_on_bdry i hi1 hik.le
  have hlB₁ := S.l_on_bdry i hi1 hik.le
  have hhB₂ : h.1 ∈ R₂.boundarySet := S.prev_h_on_bdry (i + 1) (by omega) hik
  have hlB₂ : l.1 ∈ R₂.boundarySet := S.prev_l_on_bdry (i + 1) (by omega) hik
  have hR₁_emp := S.rect_empty i hi1 hik.le
  obtain ⟨wL, hwL_h, hwL_l, hwLB, hcrL⟩ := S.exists_prev_left hi1 hik hu0 hvy
  have hwR_ex : ∃ wR : P, wR ≠ h ∧ wR ≠ l ∧ wR.1 ∈ R₂.boundarySet ∧
      cross2D (h.1 - l.1) (wR.1 - l.1) < 0 := by
    rcases S.step_right i hi1 hik with ⟨hne, hleq, hcrR⟩ | ⟨hheq, hne, hcrR⟩
    · refine ⟨S.h (i + 1), hne, ?_, S.h_on_bdry (i + 1) (by omega) hik, hcrR⟩
      change S.h (i + 1) ≠ S.l i
      rw [← hleq]; exact S.h_ne_l (by omega) hik hvy
    · refine ⟨S.l (i + 1), ?_, hne, S.l_on_bdry (i + 1) (by omega) hik, hcrR⟩
      change S.l (i + 1) ≠ S.h i
      rw [← hheq]; exact (S.h_ne_l (by omega) hik hvy).symm
  obtain ⟨wR, hwR_h, hwR_l, hwRB, hcrR⟩ := hwR_ex
  have hR₁_hN : h.1 ∈ R₁.sideN := by
    rcases (R₁.mem_boundarySet_iff hL h.1).mp hhB₁ with hW | hE | hS | hN
    · exfalso
      rcases (R₁.mem_boundarySet_iff hL l.1).mp hlB₁ with hlW | hlE | hlS | hlN
      · linarith only [hlW.1, hW.1, hxl]
      · have hw_eq : R₁.width = l.1 0 - h.1 0 := by
          have : l.1 0 = R₁.xW + R₁.width := hlE.1; linarith only [this, hW.1]
        have hht : h.1 1 - l.1 1 ≤ L * R₁.width := by
          have : h.1 1 ≤ R₁.yS + L * R₁.width := hhB₁.1.2.2.2; linarith only [this, hlB₁.1.2.2.1]
        rw [hw_eq] at hht; linarith only [hst, hht]
      · exact not_sideW_sideS_of_left_gt hL hgp hxl hyl hhB₁.1 hlB₁.1 hwLB hwL_h hwL_l hcrL
          ⟨hW.1.symm, hlS.2.2.symm⟩
      · linarith only [hlN.2.2, hhB₁.1.2.2.2, hyl]
    · exfalso; linarith only [hE.1, hlB₁.1.2.1, hxl]
    · exfalso; linarith only [hS.2.2, hlB₁.1.2.2.1, hyl]
    · exact hN
  have hR₁_lSE : l.1 ∈ R₁.sideS ∨ l.1 ∈ R₁.sideE := by
    rcases (R₁.mem_boundarySet_iff hL l.1).mp hlB₁ with hlW | hlE | hlS | hlN
    · exfalso; linarith only [hlW.1, hhB₁.1.1, hxl]
    · exact Or.inr hlE
    · exact Or.inl hlS
    · exfalso; linarith only [hlN.2.2, hhB₁.1.2.2.2, hyl]
  have hR₂_lS : l.1 ∈ R₂.sideS := by
    rcases (R₂.mem_boundarySet_iff hL l.1).mp hlB₂ with hlW | hlE | hlS | hlN
    · exfalso; linarith only [hlW.1, hhB₂.1.1, hxl]
    · exfalso
      rcases (R₂.mem_boundarySet_iff hL h.1).mp hhB₂ with hhW | hhE | hhS | hhN
      · have hw_eq : R₂.width = l.1 0 - h.1 0 := by
          have : l.1 0 = R₂.xW + R₂.width := hlE.1; linarith only [this, hhW.1]
        have hht : h.1 1 - l.1 1 ≤ L * R₂.width := by
          have : h.1 1 ≤ R₂.yS + L * R₂.width := hhB₂.1.2.2.2; linarith only [this, hlB₂.1.2.2.1]
        rw [hw_eq] at hht; linarith only [hst, hht]
      · linarith only [hhE.1, hlB₂.1.2.1, hxl]
      · linarith only [hhS.2.2, hlB₂.1.2.2.1, hyl]
      · exact not_sideE_sideN_of_right_gt hL hgp hxl hyl hhB₂.1 hlB₂.1 hwRB hwR_h hwR_l hcrR
          ⟨hlE.1.symm, hhN.2.2.symm⟩
    · exact hlS
    · exfalso; linarith only [hlN.2.2, hhB₂.1.2.2.2, hyl]
  have hR₂_hNW : h.1 ∈ R₂.sideN ∨ h.1 ∈ R₂.sideW := by
    rcases (R₂.mem_boundarySet_iff hL h.1).mp hhB₂ with hhW | hhE | hhS | hhN
    · exact Or.inr hhW
    · exfalso; linarith only [hhE.1, hlB₂.1.2.1, hxl]
    · exfalso; linarith only [hhS.2.2, hlB₂.1.2.2.1, hyl]
    · exact Or.inl hhN
  have hl_ne_xW₁ : l.1 0 ≠ R₁.xW := fun eq ↦ by linarith only [eq, hhB₁.1.1, hxl]
  have hl_ne_xW₂ : l.1 0 ≠ R₂.xW := fun eq ↦ by linarith only [eq, hhB₂.1.1, hxl]
  have hxE_le : R₁.xE ≤ R₂.xE := by
    rcases hR₁_lSE with hlS | hlE
    · have hw₁ : L * R₁.width = h.1 1 - l.1 1 := by
        have : h.1 1 = R₁.yS + L * R₁.width := hR₁_hN.2.2; linarith only [this, hlS.2.2]
      rcases hR₂_hNW with hhN₂ | hhW₂
      · have hw₂ : L * R₂.width = h.1 1 - l.1 1 := by
          have : h.1 1 = R₂.yS + L * R₂.width := hhN₂.2.2; linarith only [this, hR₂_lS.2.2]
        have hweq : R₁.width = R₂.width := by nlinarith only [hL, hw₁, hw₂]
        by_contra hgt; push Not at hgt
        have hwR_E : wR.1 ∈ R₂.sideE := by
          rcases (R₂.mem_boundarySet_iff hL wR.1).mp hwRB with wW | wE | wS | wN
          · exfalso
            simp only [cross2D_eq_det, PiLp.sub_apply] at hcrR
            have hxle : wR.1 0 ≤ h.1 0 := by linarith only [hhB₂.1.1, wW.1]
            have hyle : wR.1 1 ≤ h.1 1 := by linarith only [hhN₂.2.2, wW.2.2]
            nlinarith only [hcrR, hxl, hyl, hxle, hyle]
          · exact wE
          · exact absurd (wS.2.2.trans hR₂_lS.2.2.symm)
              (hgp.distinct_y wR.2 l.2 (Subtype.coe_ne_coe.mpr hwR_l))
          · exact absurd (wN.2.2.trans hhN₂.2.2.symm)
              (hgp.distinct_y wR.2 h.2 (Subtype.coe_ne_coe.mpr hwR_h))
        have hwR_y : l.1 1 < wR.1 1 ∧ wR.1 1 < h.1 1 :=
          ⟨lt_of_le_of_ne (by linarith only [hR₂_lS.2.2, hwR_E.2.1])
              (hgp.distinct_y wR.2 l.2 (Subtype.coe_ne_coe.mpr hwR_l)).symm,
           lt_of_le_of_ne (by linarith only [hhN₂.2.2, hwR_E.2.2])
              (hgp.distinct_y wR.2 h.2 (Subtype.coe_ne_coe.mpr hwR_h))⟩
        have hwR_x_gt : R₁.xW < wR.1 0 := by
          have : l.1 0 ≤ wR.1 0 := by linarith only [hlB₂.1.2.1, hwR_E.1]
          linarith only [this, hhB₁.1.1, hxl]
        exact hR₁_emp wR.1 wR.2 ⟨hwR_x_gt, by linarith only [hwR_E.1, hgt],
          by linarith only [hlS.2.2, hwR_y.1], by linarith only [hR₁_hN.2.2, hwR_y.2]⟩
      · have hw₂_ge : h.1 1 - l.1 1 ≤ L * R₂.width := by
          have : h.1 1 ≤ R₂.yS + L * R₂.width := hhB₂.1.2.2.2; linarith only [this, hR₂_lS.2.2]
        have hw_le : R₁.width ≤ R₂.width := by nlinarith only [hL, hw₁, hw₂_ge]
        have e1 : R₁.xE = R₁.xW + R₁.width := rfl
        have e2 : R₂.xE = R₂.xW + R₂.width := rfl
        linarith only [e1, e2, hw_le, hhB₁.1.1, hhW₂.1]
    · linarith only [hlE.1, hlB₂.1.2.1]
  refine ⟨?_, hR₂_lS, hR₂_hNW⟩
  have hcw₁ : R₁.cwDist h.1 l.1 = (R₁.xE - h.1 0) + (h.1 1 - l.1 1) + (R₁.xE - l.1 0) := by
    rcases hR₁_lSE with hlS | hlE
    · rw [R₁.cwDist_sideN_sideS hL hR₁_hN hlS hl_ne_xW₁]
      have hht : R₁.height = h.1 1 - l.1 1 := by
        simp only [Homothet.height_eq_mul_width]
        have : h.1 1 = R₁.yS + L * R₁.width := hR₁_hN.2.2; linarith only [this, hlS.2.2]
      rw [hht]
    · rw [R₁.cwDist_sideN_sideE hR₁_hN hlE, ← hR₁_hN.2.2, ← hlE.1]
      ring
  rcases hR₂_hNW with hhN₂ | hhW₂
  · rw [R₂.cwDist_sideN_sideS hL hhN₂ hR₂_lS hl_ne_xW₂, hcw₁]
    have hht : R₂.height = h.1 1 - l.1 1 := by
      simp only [Homothet.height_eq_mul_width]
      have : h.1 1 = R₂.yS + L * R₂.width := hhN₂.2.2; linarith only [this, hR₂_lS.2.2]
    rw [hht]
    nlinarith only [hL, hxE_le]
  · rw [R₂.cwDist_sideW_sideS hL hhW₂ hR₂_lS hl_ne_xW₂, hcw₁]
    have hw₂ : R₂.width = R₂.xE - h.1 0 := by
      have : R₂.xE = R₂.xW + R₂.width := rfl; linarith only [this, hhW₂.1]
    have hyN₂ : R₂.yN = l.1 1 + L * R₂.width := by
      simp only [Homothet.yN_eq_add_mul_width, hR₂_lS.2.2]
    have hht₂ : R₂.height = L * R₂.width := rfl
    have hbase : L * (R₁.xE - h.1 0) ≤ h.1 1 - l.1 1 := by
      rcases hR₁_lSE with hlS | hlE
      · have : R₁.xE - h.1 0 ≤ R₁.width := by
          have : R₁.xE = R₁.xW + R₁.width := rfl; linarith only [this, hhB₁.1.1]
        have hht : L * R₁.width = h.1 1 - l.1 1 := by
          have : h.1 1 = R₁.yS + L * R₁.width := hR₁_hN.2.2; linarith only [this, hlS.2.2]
        nlinarith only [hL, this, hht]
      · rw [← hlE.1]; exact hst.le
    rw [hht₂, hyN₂, hw₂]
    nlinarith only [hL, hbase, hxE_le]

/-- Clockwise additivity along the boundary of `R_{i+1}` when replacing `h_i` or `l_i` by `w`. -/
private theorem cwDist_split_on_next {R : Homothet L} {h l w : P}
    (hL : 0 < L) (hgp : InGeneralPosition L P)
    (hyl : l.1 1 < h.1 1)
    (hw_ne_h : w ≠ h) (hw_ne_l : w ≠ l)
    (hwB : w.1 ∈ R.boundarySet)
    (hcr : cross2D (h.1 - l.1) (w.1 - l.1) < 0)
    (hcase : (h.1 ∈ R.sideN ∧ (l.1 ∈ R.sideS ∨ l.1 ∈ R.sideW)) ∨
             (l.1 ∈ R.sideS ∧ (h.1 ∈ R.sideN ∨ h.1 ∈ R.sideW))) :
    R.cwDist h.1 w.1 + R.cwDist w.1 l.1 = R.cwDist h.1 l.1 := by
  have hne_hl : h ≠ l := fun eq ↦ by rw [eq] at hyl; exact lt_irrefl _ hyl
  have hw_pos := R.width_pos
  have hh_pos : 0 < R.height := mul_pos hL hw_pos
  -- Reduce to 3 cases: (N, S), (N, W), (W, S).
  have h3 : (h.1 ∈ R.sideN ∧ l.1 ∈ R.sideS) ∨ (h.1 ∈ R.sideN ∧ l.1 ∈ R.sideW) ∨
      (h.1 ∈ R.sideW ∧ l.1 ∈ R.sideS) := by
    rcases hcase with ⟨hN, lS | lW⟩ | ⟨lS, hN | hW⟩
    · exact Or.inl ⟨hN, lS⟩
    · exact Or.inr (Or.inl ⟨hN, lW⟩)
    · exact Or.inl ⟨hN, lS⟩
    · exact Or.inr (Or.inr ⟨hW, lS⟩)
  rcases h3 with ⟨hN, lS⟩ | ⟨hN, lW⟩ | ⟨hW, lS⟩
  · -- h on N, l on S ⇒ w must be on E!
    have hwE : w.1 ∈ R.sideE := by
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · exfalso
        simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
        have hx1 : w.1 0 ≤ h.1 0 := by linarith only [wW.1, hN.1]
        have hx2 : w.1 0 ≤ l.1 0 := by linarith only [wW.1, lS.1]
        have hy1 : l.1 1 ≤ w.1 1 := by linarith only [lS.2.2, wW.2.1]
        have hy2 : w.1 1 ≤ h.1 1 := by linarith only [hN.2.2, wW.2.2]
        rcases le_total (l.1 0) (h.1 0) with hle | hle
        · nlinarith only [hcr, hle, hyl, hx2, hy1]
        · nlinarith only [hcr, hle, hyl, hx1, hy2]
      · exact wE
      · exact absurd (wS.2.2.trans lS.2.2.symm)
          (hgp.distinct_y w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l))
      · exact absurd (wN.2.2.trans hN.2.2.symm)
          (hgp.distinct_y w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h))
    have hc1 : R.cwPos h.1 ≤ R.cwPos w.1 := by
      rw [R.cwPos_of_sideN hN, R.cwPos_of_sideE hwE]
      have : R.xE = R.xW + R.width := rfl
      linarith only [this, hN.2.1, hwE.2.2]
    by_cases hlW : l.1 0 = R.xW
    · have hlW' : l.1 ∈ R.sideW := ⟨hlW, lS.2.2.ge, by linarith only [lS.2.2, hN.2.2, hyl]⟩
      have hcl : R.cwPos l.1 < R.cwPos h.1 := by
        rw [R.cwPos_of_sideW hlW', R.cwPos_of_sideN hN, lS.2.2]
        linarith only [hh_pos, hN.1]
      exact R.cwDist_add_of_wrap_right hc1 hcl
    · have hc2 : R.cwPos w.1 ≤ R.cwPos l.1 := by
        rw [R.cwPos_of_sideE hwE, R.cwPos_of_sideS hL lS hlW]
        have : R.yN = R.yS + R.height := rfl
        linarith only [this, hwE.2.1, lS.2.1]
      exact R.cwDist_add_of_cwPos_le hc1 hc2
  · -- h on N, l on W ⇒ w on E or S (with w 0 ≠ R.xW)!
    have hcl : R.cwPos l.1 < R.cwPos h.1 := by
      rw [R.cwPos_of_sideW lW, R.cwPos_of_sideN hN]
      have : R.yN = R.yS + R.height := rfl
      linarith only [this, hN.1, hN.2.2, hyl]
    have hc1 : R.cwPos h.1 ≤ R.cwPos w.1 := by
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · exact absurd (wW.1.trans lW.1.symm)
          (hgp.distinct_x w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l))
      · rw [R.cwPos_of_sideN hN, R.cwPos_of_sideE wE]
        have : R.xE = R.xW + R.width := rfl
        linarith only [this, hN.2.1, wE.2.2]
      · have hw_ne_xW : w.1 0 ≠ R.xW := fun eq ↦
          hgp.distinct_x w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l) (eq.trans lW.1.symm)
        rw [R.cwPos_of_sideN hN, R.cwPos_of_sideS hL wS hw_ne_xW]
        have : R.xE = R.xW + R.width := rfl
        linarith only [this, hN.2.1, wS.2.1, hh_pos]
      · exact absurd (wN.2.2.trans hN.2.2.symm)
          (hgp.distinct_y w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h))
    exact R.cwDist_add_of_wrap_right hc1 hcl
  · -- h on W, l on S (with l 0 ≠ R.xW by distinct_x with h) ⇒ w on N or E!
    have hl_ne_xW : l.1 0 ≠ R.xW := fun eq ↦
      hgp.distinct_x l.2 h.2 (Subtype.coe_ne_coe.mpr hne_hl.symm) (eq.trans hW.1.symm)
    have h12 : R.cwPos h.1 ≤ R.cwPos w.1 ∧ R.cwPos w.1 ≤ R.cwPos l.1 := by
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · exact absurd (wW.1.trans hW.1.symm)
          (hgp.distinct_x w.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h))
      · rw [R.cwPos_of_sideW hW, R.cwPos_of_sideE wE, R.cwPos_of_sideS hL lS hl_ne_xW]
        have hyn : R.yN = R.yS + R.height := rfl
        exact ⟨by linarith only [hyn, hW.2.2, wE.2.2, hw_pos],
               by linarith only [hyn, wE.2.1, lS.2.1]⟩
      · exact absurd (wS.2.2.trans lS.2.2.symm)
          (hgp.distinct_y w.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l))
      · rw [R.cwPos_of_sideW hW, R.cwPos_of_sideN wN, R.cwPos_of_sideS hL lS hl_ne_xW]
        have hyn : R.yN = R.yS + R.height := rfl
        have hxe : R.xE = R.xW + R.width := rfl
        exact ⟨by linarith only [hyn, hW.2.2, wN.1],
               by linarith only [hxe, wN.2.1, lS.2.1, hh_pos]⟩
    exact R.cwDist_add_of_cwPos_le h12.1 h12.2

/-- **Lemma 4, part 1 (`\label{lem:potential}`, `main.tex:144-150`)**: the first rectangle `R_1`
has potential. -/
public theorem hasPotential_one (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1) :
    S.HasPotential 1 := by
  have hk1 : 1 < S.k := by have := S.hk; omega
  have huW := S.u_on_sideW_one hL hu0 hvy
  have hxW : (S.rect 1).xW = 0 := by rw [← huW.1, hu0]; rfl
  have hperim : (S.rect 1).perimeter = (2 + 2 * L) * (S.rect 1).xE := by
    simp only [Homothet.perimeter_eq_mul_width, Homothet.xE_eq_add_width, hxW, zero_add]
  have hhBnd := S.h_bounds 1 le_rfl hk1
  have hlBnd := S.l_bounds 1 le_rfl hk1
  have hhB := S.h_on_bdry 1 le_rfl (by omega)
  have hlB := S.l_on_bdry 1 le_rfl (by omega)
  have huB : u.1 ∈ (S.rect 1).boundarySet :=
    ((S.rect 1).mem_boundarySet_iff hL u.1).mpr (Or.inl huW)
  have hh_side : (S.h 1).1 ∈ (S.rect 1).sideN ∨ (S.h 1).1 ∈ (S.rect 1).sideE := by
    rcases ((S.rect 1).mem_boundarySet_iff hL (S.h 1).1).mp hhB with hW | hE | hS | hN
    · exfalso; linarith only [hW.1, hxW, hhBnd.1]
    · exact Or.inr hE
    · exfalso; linarith only [hS.2.2, hlB.1.2.2.1, hlBnd.2.2, hhBnd.2.2, hvy]
    · exact Or.inl hN
  have hl_side : (S.l 1).1 ∈ (S.rect 1).sideE ∨ (S.l 1).1 ∈ (S.rect 1).sideS := by
    rcases ((S.rect 1).mem_boundarySet_iff hL (S.l 1).1).mp hlB with hW | hE | hS | hN
    · exfalso; linarith only [hW.1, hxW, hlBnd.1]
    · exact Or.inl hE
    · exact Or.inr hS
    · exfalso; linarith only [hN.2.2, hhB.1.2.2.2, hlBnd.2.2, hhBnd.2.2, hvy]
  have hw_pos := (S.rect 1).width_pos
  have hh_pos : 0 < (S.rect 1).height := mul_pos hL hw_pos
  have h1 : (S.rect 1).cwPos u.1 ≤ (S.rect 1).cwPos (S.h 1).1 := by
    rw [(S.rect 1).cwPos_of_sideW huW]
    have hyn : (S.rect 1).yN = (S.rect 1).yS + (S.rect 1).height := rfl
    rcases hh_side with hN | hE
    · rw [(S.rect 1).cwPos_of_sideN hN]; linarith only [hyn, huW.2.2, hN.1]
    · rw [(S.rect 1).cwPos_of_sideE hE]; linarith only [hyn, huW.2.2, hE.2.2, hw_pos]
  have h2 : (S.rect 1).cwPos (S.h 1).1 ≤ (S.rect 1).cwPos (S.l 1).1 := by
    have hne : S.h 1 ≠ S.l 1 := S.h_ne_l le_rfl (by omega) hvy
    have hl_ne_xW : (S.l 1).1 0 ≠ (S.rect 1).xW := by linarith only [hxW, hlBnd.1]
    have hxe : (S.rect 1).xE = (S.rect 1).xW + (S.rect 1).width := rfl
    have hyn : (S.rect 1).yN = (S.rect 1).yS + (S.rect 1).height := rfl
    rcases hh_side with hN | hE <;> rcases hl_side with lE | lS
    · rw [(S.rect 1).cwPos_of_sideN hN, (S.rect 1).cwPos_of_sideE lE]
      linarith only [hxe, hN.2.1, lE.2.2]
    · rw [(S.rect 1).cwPos_of_sideN hN, (S.rect 1).cwPos_of_sideS hL lS hl_ne_xW]
      linarith only [hxe, hN.2.1, lS.2.1, hh_pos]
    · exact absurd (hE.1.trans lE.1.symm)
        (hgp.distinct_x (S.h 1).2 (S.l 1).2 (Subtype.coe_ne_coe.mpr hne))
    · rw [(S.rect 1).cwPos_of_sideE hE, (S.rect 1).cwPos_of_sideS hL lS hl_ne_xW]
      linarith only [hyn, hE.2.1, lS.2.1]
  have h3 : (S.rect 1).cwPos u.1 < (S.rect 1).cwPos (S.l 1).1 := by
    rw [(S.rect 1).cwPos_of_sideW huW]
    have hyn : (S.rect 1).yN = (S.rect 1).yS + (S.rect 1).height := rfl
    have hl_ne_xW : (S.l 1).1 0 ≠ (S.rect 1).xW := by linarith only [hxW, hlBnd.1]
    rcases hl_side with lE | lS
    · rw [(S.rect 1).cwPos_of_sideE lE]; linarith only [hyn, huW.2.2, lE.2.2, hw_pos]
    · rw [(S.rect 1).cwPos_of_sideS hL lS hl_ne_xW]
      linarith only [hyn, huW.2.2, lS.2.1, hw_pos, hh_pos]
  have hsum := (S.rect 1).cwDist_three_sum_eq_perimeter h1 h2 h3
  have hu_ne_h1 : u ≠ S.h 1 := fun eq ↦ by rw [← eq, hu0] at hhBnd; simp at hhBnd
  have hu_ne_l1 : u ≠ S.l 1 := fun eq ↦ by rw [← eq, hu0] at hlBnd; simp at hlBnd
  have hadj_uh : (rectDelaunayGraph L P).Adj u (S.h 1) := by
    have := S.adj_prev_h le_rfl (by omega) (by rw [S.h_zero]; exact hu_ne_h1)
    simpa [S.h_zero] using this
  have hadj_ul : (rectDelaunayGraph L P).Adj u (S.l 1) := by
    have := S.adj_prev_l le_rfl (by omega) (by rw [S.l_zero]; exact hu_ne_l1)
    simpa [S.l_zero] using this
  have hd1 : rectDelaunayDist L P u (S.h 1) ≤ (S.rect 1).cwDist u.1 (S.h 1).1 :=
    (rectDelaunayDist_le_dist_of_adj hadj_uh).trans ((S.rect 1).dist_le_cwDist hL huB hhB)
  have hd2 : rectDelaunayDist L P u (S.l 1) ≤ (S.rect 1).cwDist (S.l 1).1 u.1 :=
    (rectDelaunayDist_le_dist_of_adj hadj_ul).trans
      ((dist_comm u.1 (S.l 1).1).le.trans ((S.rect 1).dist_le_cwDist hL hlB huB))
  rw [hasPotential_iff]
  linarith only [hd1, hd2, hsum, hperim]

/-- **Lemma 4, part 2 (`\label{lem:potential}`, `main.tex:144-198`)**: if `R_i` (`1 ≤ i < k`)
has potential and is not inductive, then `R_{i+1}` has potential. -/
public theorem hasPotential_succ (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i : ℕ} (hi1 : 1 ≤ i) (hik : i < S.k)
    (hpot : S.HasPotential i) (hsteep : ¬ S.IsInductive i) :
    S.HasPotential (i + 1) := by
  have hhBnd := S.h_bounds i hi1 hik
  have hlBnd := S.l_bounds i hi1 hik
  have hyl : (S.l i).1 1 < (S.h i).1 1 := by linarith [hhBnd.2.2, hlBnd.2.2]
  have hne_hl := S.h_ne_l hi1 hik.le hvy
  have hdiff_and_sides :
      (S.rect (i + 1)).cwDist (S.h i).1 (S.l i).1 - (S.rect i).cwDist (S.h i).1 (S.l i).1 ≤
        (2 + 2 * L) * ((S.rect (i + 1)).xE - (S.rect i).xE) ∧
      (((S.h i).1 ∈ (S.rect (i + 1)).sideN ∧
          ((S.l i).1 ∈ (S.rect (i + 1)).sideS ∨ (S.l i).1 ∈ (S.rect (i + 1)).sideW)) ∨
       ((S.l i).1 ∈ (S.rect (i + 1)).sideS ∧
          ((S.h i).1 ∈ (S.rect (i + 1)).sideN ∨ (S.h i).1 ∈ (S.rect (i + 1)).sideW))) := by
    rcases lt_or_gt_of_ne (hgp.distinct_x (S.l i).2 (S.h i).2 (Subtype.coe_ne_coe.mpr hne_hl.symm))
      with hxl | hxl
    · obtain ⟨hd, hs1, hs2⟩ := S.steep_cwDist_diff_lt hL hgp hu0 hvy hi1 hik hsteep hxl
      exact ⟨hd, Or.inl ⟨hs1, hs2⟩⟩
    · obtain ⟨hd, hs1, hs2⟩ := S.steep_cwDist_diff_gt hL hgp hu0 hvy hi1 hik hsteep hxl
      exact ⟨hd, Or.inr ⟨hs1, hs2⟩⟩
  have hmid : rectDelaunayDist L P u (S.h i) + rectDelaunayDist L P u (S.l i) +
      (S.rect (i + 1)).cwDist (S.h i).1 (S.l i).1 ≤ (2 + 2 * L) * (S.rect (i + 1)).xE := by
    rw [hasPotential_iff] at hpot
    linarith only [hpot, hdiff_and_sides.1]
  have ⟨hrh, hrl⟩ := S.reachable_h_and_l i hik.le
  have hhB₂ : (S.h i).1 ∈ (S.rect (i + 1)).boundarySet := S.prev_h_on_bdry (i + 1) (by omega) hik
  have hlB₂ : (S.l i).1 ∈ (S.rect (i + 1)).boundarySet := S.prev_l_on_bdry (i + 1) (by omega) hik
  rcases S.step_right i hi1 hik with ⟨hne, hleq, hcr⟩ | ⟨hheq, hne, hcr⟩
  · have hw_ne_l : S.h (i + 1) ≠ S.l i := by
      rw [← hleq]; exact S.h_ne_l (by omega) hik hvy
    have hsplit := cwDist_split_on_next hL hgp hyl hne hw_ne_l
      (S.h_on_bdry (i + 1) (by omega) hik) hcr hdiff_and_sides.2
    have hadj : (rectDelaunayGraph L P).Adj (S.h i) (S.h (i + 1)) :=
      S.adj_prev_h (by omega) hik hne.symm
    have htri := rectDelaunayDist_triangle hrh hadj.reachable
    have hedge : rectDelaunayDist L P (S.h i) (S.h (i + 1)) ≤
        (S.rect (i + 1)).cwDist (S.h i).1 (S.h (i + 1)).1 :=
      (rectDelaunayDist_le_dist_of_adj hadj).trans
        ((S.rect (i + 1)).dist_le_cwDist hL hhB₂ (S.h_on_bdry (i + 1) (by omega) hik))
    rw [hasPotential_iff, hleq]
    linarith only [hmid, hsplit, htri, hedge]
  · have hw_ne_h : S.l (i + 1) ≠ S.h i := by
      rw [← hheq]; exact (S.h_ne_l (by omega) hik hvy).symm
    have hsplit := cwDist_split_on_next hL hgp hyl hw_ne_h hne
      (S.l_on_bdry (i + 1) (by omega) hik) hcr hdiff_and_sides.2
    have hadj : (rectDelaunayGraph L P).Adj (S.l i) (S.l (i + 1)) :=
      S.adj_prev_l (by omega) hik hne.symm
    have htri := rectDelaunayDist_triangle hrl hadj.reachable
    have hedge : rectDelaunayDist L P (S.l i) (S.l (i + 1)) ≤
        (S.rect (i + 1)).cwDist (S.l (i + 1)).1 (S.l i).1 :=
      (rectDelaunayDist_le_dist_of_adj hadj).trans
        ((dist_comm (S.l i).1 (S.l (i + 1)).1).le.trans
          ((S.rect (i + 1)).dist_le_cwDist hL (S.l_on_bdry (i + 1) (by omega) hik) hlB₂))
    rw [hasPotential_iff, hheq]
    linarith only [hmid, hsplit, htri, hedge]

/-- Corollary of Lemma 4: if no rectangle strictly before `R_j` (`1 ≤ j ≤ k`) is inductive,
then `R_j` has potential. -/
public theorem hasPotential_of_forall_not_inductive (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ S.k)
    (hno : ∀ m, 1 ≤ m → m < j → ¬ S.IsInductive m) :
    S.HasPotential j := by
  induction j with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; exact S.hasPotential_one hL hgp hu0 hvy
    · have hm1 : 1 ≤ m := by omega
      have hpot_m := ih hm1 (by omega) (fun r hr1 hr2 ↦ hno r hr1 (by omega))
      exact S.hasPotential_succ hL hgp hu0 hvy hm1 (by omega) hpot_m (hno m hm1 (by omega))

/-! ### Lemma 5 (`\label{lem:inductiveEast}`, `main.tex:202-208`) -/

/-- **Lemma 5 (`\label{lem:inductiveEast}`, `main.tex:202-208`)**: if `R_i` (`1 ≤ i ≤ k`) has
potential and `c ∈ {h_i, l_i}` lies on the E side of `R_i`, then `d_t(u, c) ≤ (1 + L) * x_c`. -/
public theorem dist_le_of_hasPotential_sideE (S : CrossingSequence L P u v) (hL : 0 < L)
    (hvy : 0 < v.1 1) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k)
    (hpot : S.HasPotential i) {c : P} (hc : c = S.h i ∨ c = S.l i)
    (hcE : c.1 ∈ (S.rect i).sideE) :
    rectDelaunayDist L P u c ≤ (1 + L) * c.1 0 := by
  have ⟨hrh, hrl⟩ := S.reachable_h_and_l i hik
  have hadj := S.adj_h_l hi1 hik hvy
  have hhB := S.h_on_bdry i hi1 hik
  have hlB := S.l_on_bdry i hi1 hik
  have hcw : dist (S.h i).1 (S.l i).1 ≤ (S.rect i).cwDist (S.h i).1 (S.l i).1 :=
    (S.rect i).dist_le_cwDist hL hhB hlB
  rw [hasPotential_iff] at hpot
  rcases hc with rfl | rfl
  · have htri := rectDelaunayDist_triangle hrl hadj.symm.reachable
    have hedge : rectDelaunayDist L P (S.l i) (S.h i) ≤ dist (S.h i).1 (S.l i).1 := by
      rw [dist_comm]; exact rectDelaunayDist_le_dist_of_adj hadj.symm
    rw [hcE.1]
    linarith only [hpot, htri, hedge, hcw]
  · have htri := rectDelaunayDist_triangle hrh hadj.reachable
    have hedge : rectDelaunayDist L P (S.h i) (S.l i) ≤ dist (S.h i).1 (S.l i).1 :=
      rectDelaunayDist_le_dist_of_adj hadj
    rw [hcE.1]
    linarith only [hpot, htri, hedge, hcw]

/-- Exact statement of Lemma 5 for `c = S.inductivePoint i`. -/
public theorem dist_le_of_hasPotential_inductivePoint_sideE (S : CrossingSequence L P u v)
    (hL : 0 < L) (hvy : 0 < v.1 1) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ S.k)
    (hpot : S.HasPotential i) (hcE : (S.inductivePoint i).1 ∈ (S.rect i).sideE) :
    rectDelaunayDist L P u (S.inductivePoint i) ≤ (1 + L) * (S.inductivePoint i).1 0 :=
  S.dist_le_of_hasPotential_sideE hL hvy hi1 hik hpot (S.inductivePoint_mem_pair i) hcE

/-! ### Lemma 7 (`\label{lem:maximalPath}`, `main.tex:228-234`) -/

/-- Any non-degenerate step `(h_m, h_{m+1})` whose target `h_{m+1}` is not on the E side of
`R_{m+1}` is a WN edge in `R_{m+1}` (`main.tex:233`). -/
private theorem step_isWNEdge_of_not_sideE (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {m : ℕ} (hm : m < S.k)
    (hne : S.h (m + 1) ≠ S.h m) (hnotE : (S.h (m + 1)).1 ∉ (S.rect (m + 1)).sideE) :
    IsWNEdge (S.rect (m + 1)) (S.h m).1 (S.h (m + 1)).1 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk1 : 1 < S.k := by have := S.hk; omega
    have huW := S.u_on_sideW_one hL hu0 hvy
    have hxW : (S.rect 1).xW = 0 := by rw [← huW.1, hu0]; rfl
    have hhB := S.h_on_bdry 1 le_rfl (by omega)
    have hlB := S.l_on_bdry 1 le_rfl (by omega)
    have hhBnd := S.h_bounds 1 le_rfl hk1
    have hlBnd := S.l_bounds 1 le_rfl hk1
    refine ⟨by simpa [S.h_zero] using huW, ?_⟩
    rcases ((S.rect 1).mem_boundarySet_iff hL (S.h 1).1).mp hhB with hW | hE | hS | hN
    · exfalso; linarith only [hW.1, hxW, hhBnd.1]
    · exact absurd hE hnotE
    · exfalso; linarith only [hS.2.2, hlB.1.2.2.1, hlBnd.2.2, hhBnd.2.2, hvy]
    · exact hN
  · have hm1 : 1 ≤ m := by omega
    have hstep := S.step_right m hm1 hm
    have hcr : cross2D ((S.h m).1 - (S.l m).1) ((S.h (m + 1)).1 - (S.l m).1) < 0 := by
      rcases hstep with ⟨_, _, hc⟩ | ⟨heq, _, _⟩
      · exact hc
      · exact absurd heq hne
    have hlt_k : m + 1 < S.k := by
      by_contra hge
      have heqk : m + 1 = S.k := by omega
      rw [heqk, S.h_last] at hnotE
      exact hnotE (S.v_on_sideE_last hL hvy)
    let R := S.rect (m + 1)
    let hm_pt := S.h m
    let lm_pt := S.l m
    let w := S.h (m + 1)
    have hhB : hm_pt.1 ∈ R.boundarySet := S.prev_h_on_bdry (m + 1) (by omega) hm
    have hlB : lm_pt.1 ∈ R.boundarySet := S.prev_l_on_bdry (m + 1) (by omega) hm
    have hwB : w.1 ∈ R.boundarySet := S.h_on_bdry (m + 1) (by omega) hm
    have hhBnd := S.h_bounds m hm1 hm
    have hlBnd := S.l_bounds m hm1 hm
    have hwBnd := S.h_bounds (m + 1) (by omega) hlt_k
    have hyl : lm_pt.1 1 < hm_pt.1 1 := by linarith only [hhBnd.2.2, hlBnd.2.2, hvy]
    have hw_y_gt : lm_pt.1 1 < w.1 1 := by linarith only [hwBnd.2.2, hlBnd.2.2, hvy]
    have hw_ne_l : w ≠ lm_pt := fun eq ↦ by rw [eq] at hw_y_gt; exact lt_irrefl _ hw_y_gt
    -- Show w ∈ R.sideN.
    have hwN : w.1 ∈ R.sideN := by
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · exfalso
        simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
        have hx_le_h : w.1 0 < hm_pt.1 0 :=
          lt_of_le_of_ne (by linarith only [wW.1, hhB.1.1])
            (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))
        have hx_le_l : w.1 0 < lm_pt.1 0 :=
          lt_of_le_of_ne (by linarith only [wW.1, hlB.1.1])
            (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hw_ne_l))
        rcases lt_or_gt_of_ne (hgp.distinct_x lm_pt.2 hm_pt.2
            (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hm.le hvy).symm)) with hxl | hxl
        · nlinarith only [hcr, hxl, hyl, hx_le_l, hw_y_gt]
        · have hy_lt : w.1 1 < hm_pt.1 1 := by
            by_contra hge; push Not at hge
            have hgt : hm_pt.1 1 < w.1 1 :=
              lt_of_le_of_ne hge (hgp.distinct_y hm_pt.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm))
            -- Then hm_pt lies strictly inside R!
            exact hhB.2 ⟨by linarith only [wW.1, hx_le_h], by linarith only [hlB.1.2.1, hxl],
              by linarith only [hlB.1.2.2.1, hyl], by linarith only [wW.2.2, hgt]⟩
          nlinarith only [hcr, hxl, hyl, hx_le_h, hw_y_gt, hy_lt]
      · exact absurd wE hnotE
      · exfalso; linarith only [wS.2.2, hlB.1.2.2.1, hw_y_gt]
      · exact wN
    -- Now show hm_pt ∈ R.sideW.
    refine ⟨?_, hwN⟩
    rcases (R.mem_boundarySet_iff hL hm_pt.1).mp hhB with hW | hE | hS | hN
    · exact hW
    · exfalso
      simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
      have hx_w : w.1 0 < hm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [hE.1, hwB.1.2.1])
          (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      have hx_l : lm_pt.1 0 < hm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [hE.1, hlB.1.2.1])
          (hgp.distinct_x lm_pt.2 hm_pt.2 (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hm.le hvy).symm))
      have hy_w : hm_pt.1 1 < w.1 1 :=
        lt_of_le_of_ne (by linarith only [hwN.2.2, hhB.1.2.2.2])
          (hgp.distinct_y hm_pt.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm))
      nlinarith only [hcr, hx_w, hx_l, hyl, hy_w]
    · exfalso; linarith only [hS.2.2, hlB.1.2.2.1, hyl]
    · exact absurd (hN.2.2.trans hwN.2.2.symm)
        (hgp.distinct_y hm_pt.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm))

/-- Any non-degenerate step `(l_m, l_{m+1})` whose target `l_{m+1}` is not on the E side of
`R_{m+1}` is a WS edge in `R_{m+1}` (`main.tex:233`). -/
private theorem step_isWSEdge_of_not_sideE (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {m : ℕ} (hm : m < S.k)
    (hne : S.l (m + 1) ≠ S.l m) (hnotE : (S.l (m + 1)).1 ∉ (S.rect (m + 1)).sideE) :
    IsWSEdge (S.rect (m + 1)) (S.l m).1 (S.l (m + 1)).1 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hk1 : 1 < S.k := by have := S.hk; omega
    have huW := S.u_on_sideW_one hL hu0 hvy
    have hxW : (S.rect 1).xW = 0 := by rw [← huW.1, hu0]; rfl
    have hhB := S.h_on_bdry 1 le_rfl (by omega)
    have hlB := S.l_on_bdry 1 le_rfl (by omega)
    have hhBnd := S.h_bounds 1 le_rfl hk1
    have hlBnd := S.l_bounds 1 le_rfl hk1
    refine ⟨by simpa [S.l_zero] using huW, ?_⟩
    rcases ((S.rect 1).mem_boundarySet_iff hL (S.l 1).1).mp hlB with hW | hE | hS | hN
    · exfalso; linarith only [hW.1, hxW, hlBnd.1]
    · exact absurd hE hnotE
    · exact hS
    · exfalso; linarith only [hN.2.2, hhB.1.2.2.2, hlBnd.2.2, hhBnd.2.2, hvy]
  · have hm1 : 1 ≤ m := by omega
    have hstep := S.step_right m hm1 hm
    have hcr : cross2D ((S.h m).1 - (S.l m).1) ((S.l (m + 1)).1 - (S.l m).1) < 0 := by
      rcases hstep with ⟨_, heq, _⟩ | ⟨_, _, hc⟩
      · exact absurd heq hne
      · exact hc
    have hlt_k : m + 1 < S.k := by
      by_contra hge
      have heqk : m + 1 = S.k := by omega
      have hle : S.l (m + 1) = S.l m := by
        rw [heqk, S.l_last]; congr 1; omega
      exact hne hle
    let R := S.rect (m + 1)
    let hm_pt := S.h m
    let lm_pt := S.l m
    let w := S.l (m + 1)
    have hhB : hm_pt.1 ∈ R.boundarySet := S.prev_h_on_bdry (m + 1) (by omega) hm
    have hlB : lm_pt.1 ∈ R.boundarySet := S.prev_l_on_bdry (m + 1) (by omega) hm
    have hwB : w.1 ∈ R.boundarySet := S.l_on_bdry (m + 1) (by omega) hm
    have hhBnd := S.h_bounds m hm1 hm
    have hlBnd := S.l_bounds m hm1 hm
    have hwBnd := S.l_bounds (m + 1) (by omega) hlt_k
    have hyl : lm_pt.1 1 < hm_pt.1 1 := by linarith only [hhBnd.2.2, hlBnd.2.2, hvy]
    have hw_y_lt : w.1 1 < hm_pt.1 1 := by linarith only [hwBnd.2.2, hhBnd.2.2, hvy]
    have hw_ne_h : w ≠ hm_pt := fun eq ↦ by rw [eq] at hw_y_lt; exact lt_irrefl _ hw_y_lt
    have hwS : w.1 ∈ R.sideS := by
      rcases (R.mem_boundarySet_iff hL w.1).mp hwB with wW | wE | wS | wN
      · exfalso
        simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
        have hx_le_l : w.1 0 < lm_pt.1 0 :=
          lt_of_le_of_ne (by linarith only [wW.1, hlB.1.1])
            (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
        have hx_le_h : w.1 0 < hm_pt.1 0 :=
          lt_of_le_of_ne (by linarith only [wW.1, hhB.1.1])
            (hgp.distinct_x w.2 hm_pt.2 (Subtype.coe_ne_coe.mpr hw_ne_h))
        rcases lt_or_gt_of_ne (hgp.distinct_x lm_pt.2 hm_pt.2
            (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hm.le hvy).symm)) with hxl | hxl
        · have hy_gt : lm_pt.1 1 < w.1 1 := by
            by_contra hle; push Not at hle
            have hlt : w.1 1 < lm_pt.1 1 :=
              lt_of_le_of_ne hle (hgp.distinct_y w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
            exact hlB.2 ⟨by linarith only [wW.1, hx_le_l], by linarith only [hhB.1.2.1, hxl],
              by linarith only [wW.2.1, hlt], by linarith only [hhB.1.2.2.2, hyl]⟩
          nlinarith only [hcr, hxl, hyl, hx_le_l, hy_gt]
        · nlinarith only [hcr, hxl, hyl, hx_le_h, hw_y_lt]
      · exact absurd wE hnotE
      · exact wS
      · exfalso; linarith only [wN.2.2, hhB.1.2.2.2, hw_y_lt]
    refine ⟨?_, hwS⟩
    rcases (R.mem_boundarySet_iff hL lm_pt.1).mp hlB with lW | lE | lS | lN
    · exact lW
    · exfalso
      simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
      have hx_w : w.1 0 < lm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [lE.1, hwB.1.2.1])
          (hgp.distinct_x w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      have hx_h : hm_pt.1 0 < lm_pt.1 0 :=
        lt_of_le_of_ne (by linarith only [lE.1, hhB.1.2.1])
          (hgp.distinct_x hm_pt.2 lm_pt.2 (Subtype.coe_ne_coe.mpr (S.h_ne_l hm1 hm.le hvy)))
      have hy_w : w.1 1 < lm_pt.1 1 :=
        lt_of_le_of_ne (by linarith only [hwS.2.2, hlB.1.2.2.1])
          (hgp.distinct_y w.2 lm_pt.2 (Subtype.coe_ne_coe.mpr hne))
      nlinarith only [hcr, hx_w, hx_h, hyl, hy_w]
    · exact absurd (lS.2.2.trans hwS.2.2.symm)
        (hgp.distinct_y lm_pt.2 w.2 (Subtype.coe_ne_coe.mpr hne.symm))
    · exfalso; linarith only [lN.2.2, hhB.1.2.2.2, hyl]

/-- **Lemma 7, part 1 (`\label{lem:maximalPath}`, `main.tex:228-234`)**: along a maximal high
path `h_i, …, h_j`, coordinates increase monotonically and
`d_t(h_i, h_j) ≤ (x_{h_j} - x_{h_i}) + (y_{h_j} - y_{h_i})`. -/
public theorem maximalHighPath_bound (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i j : ℕ} (hpath : S.IsMaximalHighPath i j) :
    (S.h i).1 0 ≤ (S.h j).1 0 ∧ (S.h i).1 1 ≤ (S.h j).1 1 ∧
      rectDelaunayDist L P (S.h i) (S.h j) ≤
        ((S.h j).1 0 - (S.h i).1 0) + ((S.h j).1 1 - (S.h i).1 1) := by
  obtain ⟨hij, hjk, hiE, hnotE⟩ := hpath
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; simp
    · have ih_res := ih (by omega) (by omega) (fun r hr1 hr2 ↦ hnotE r hr1 (by omega))
      have hm_notE : (S.h (m + 1)).1 ∉ (S.rect (m + 1)).sideE := hnotE (m + 1) (by omega) le_rfl
      by_cases hstep : S.h (m + 1) = S.h m
      · rw [hstep]; exact ih_res
      · have hWN := S.step_isWNEdge_of_not_sideE hL hgp hu0 hvy (by omega) hstep hm_notE
        have hx_le : (S.h m).1 0 ≤ (S.h (m + 1)).1 0 := by
          rw [hWN.1.1]; exact hWN.2.1
        have hy_le : (S.h m).1 1 ≤ (S.h (m + 1)).1 1 := by
          rw [hWN.2.2.2]; exact hWN.1.2.2
        have hadj : (rectDelaunayGraph L P).Adj (S.h m) (S.h (m + 1)) :=
          S.adj_prev_h (Nat.succ_pos m) hjk (Ne.symm hstep)
        have hd_step : rectDelaunayDist L P (S.h m) (S.h (m + 1)) ≤
            ((S.h (m + 1)).1 0 - (S.h m).1 0) + ((S.h (m + 1)).1 1 - (S.h m).1 1) := by
          have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans
            (dist_le_dx_add_dy (S.h m).1 (S.h (m + 1)).1)
          simp only [dx_eq_abs_sub, dy_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr hx_le),
            abs_of_nonpos (sub_nonpos.mpr hy_le)] at h1
          linarith only [h1]
        have hr_im : (rectDelaunayGraph L P).Reachable (S.h i) (S.h m) :=
          ((S.reachable_h_and_l i (by omega)).1.symm).trans (S.reachable_h_and_l m (by omega)).1
        have htri := rectDelaunayDist_triangle hr_im hadj.reachable
        exact ⟨by linarith only [ih_res.1, hx_le], by linarith only [ih_res.2.1, hy_le],
          by linarith only [ih_res.2.2, hd_step, htri]⟩

/-- **Lemma 7, part 2 (`\label{lem:maximalPath}`, `main.tex:228-234`)**: along a maximal low
path `l_i, …, l_j`, `x` increases, `y` decreases, and
`d_t(l_i, l_j) ≤ (x_{l_j} - x_{l_i}) + (y_{l_i} - y_{l_j})`. -/
public theorem maximalLowPath_bound (S : CrossingSequence L P u v) (hL : 0 < L)
    (hgp : InGeneralPosition L P) (hu0 : u.1 = 0) (hvy : 0 < v.1 1)
    {i j : ℕ} (hpath : S.IsMaximalLowPath i j) :
    (S.l i).1 0 ≤ (S.l j).1 0 ∧ (S.l j).1 1 ≤ (S.l i).1 1 ∧
      rectDelaunayDist L P (S.l i) (S.l j) ≤
        ((S.l j).1 0 - (S.l i).1 0) + ((S.l i).1 1 - (S.l j).1 1) := by
  obtain ⟨hij, hjk, hiE, hnotE⟩ := hpath
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ m ih =>
    by_cases him : i = m + 1
    · subst him; simp
    · have ih_res := ih (by omega) (by omega) (fun r hr1 hr2 ↦ hnotE r hr1 (by omega))
      have hm_notE : (S.l (m + 1)).1 ∉ (S.rect (m + 1)).sideE := hnotE (m + 1) (by omega) le_rfl
      by_cases hstep : S.l (m + 1) = S.l m
      · rw [hstep]; exact ih_res
      · have hWS := S.step_isWSEdge_of_not_sideE hL hgp hu0 hvy (by omega) hstep hm_notE
        have hx_le : (S.l m).1 0 ≤ (S.l (m + 1)).1 0 := by
          rw [hWS.1.1]; exact hWS.2.1
        have hy_le : (S.l (m + 1)).1 1 ≤ (S.l m).1 1 := by
          rw [hWS.2.2.2]; exact hWS.1.2.1
        have hadj : (rectDelaunayGraph L P).Adj (S.l m) (S.l (m + 1)) :=
          S.adj_prev_l (Nat.succ_pos m) hjk (Ne.symm hstep)
        have hd_step : rectDelaunayDist L P (S.l m) (S.l (m + 1)) ≤
            ((S.l (m + 1)).1 0 - (S.l m).1 0) + ((S.l m).1 1 - (S.l (m + 1)).1 1) := by
          have h1 := (rectDelaunayDist_le_dist_of_adj hadj).trans
            (dist_le_dx_add_dy (S.l m).1 (S.l (m + 1)).1)
          simp only [dx_eq_abs_sub, dy_eq_abs_sub, abs_of_nonpos (sub_nonpos.mpr hx_le),
            abs_of_nonneg (sub_nonneg.mpr hy_le)] at h1
          linarith only [h1]
        have hr_im : (rectDelaunayGraph L P).Reachable (S.l i) (S.l m) :=
          ((S.reachable_h_and_l i (by omega)).2.symm).trans (S.reachable_h_and_l m (by omega)).2
        have htri := rectDelaunayDist_triangle hr_im hadj.reachable
        exact ⟨by linarith only [ih_res.1, hx_le], by linarith only [ih_res.2.1, hy_le],
          by linarith only [ih_res.2.2, hd_step, htri]⟩

end CrossingSequence

end Papers.arxiv_2211_11987
