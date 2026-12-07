module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Better bounds for the
   union-closed sets conjecture using the entropy approach", arXiv:2212.12500v2,
   https://arxiv.org/abs/2212.12500. Copyright © 2022 Stijn Cambie, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/


public import Papers.arxiv_2212_12500.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2212_12500.BoxCert
import Papers.arxiv_2212_12500.Family1
import Papers.arxiv_2212_12500.QInterval
import Papers.arxiv_2212_12500.Verification

/-!
# Certified Range Verification of Three-Point Families 2–3 (`arxiv-2212.12500`)

Uniform rational box-certificate verification of Families 2 and 3 over the optimal box
`[0.0356068, 0.0356072] × [0.3823455, 0.38234554]` covering `(alphaOpt b₂, cOfRoot b₂)`.

## Main declarations

* `family2_nonneg_of_range`, `family3_nonneg_of_range`: uniform nonnegativity on Families 2–3.
* `threePointSawinBound_of_zero_slope`: certified `ThreePointSawinBound α c` for zero-slope
  pairs `(α, c)` in the optimal box (used at `(alphaOpt b₂, cOfRoot b₂)`).
* `strict_const_sawin_bound_of_range`: strict Sawin entropy inequality for constant random
  variables taking `c ∈ (0, cTarget]` in the optimal box.

## Source correspondence

* `main.tex:590-605`: `family2_nonneg_of_range`, `family3_nonneg_of_range`,
  `threePointSawinBound_of_zero_slope`.
* `main.tex:674`: `strict_const_sawin_bound_of_range`.
-/

public section

namespace Papers.arxiv_2212_12500

section RangeVerification

private def qαLoOpt : QVal := qf 356068 10000000
private def qαHiOpt : QVal := qf 356072 10000000
private def qcLoOpt : QVal := qf 3823455 10000000
private def qcHiOpt : QVal := qf 38234554 100000000

private lemma qαLoOpt_real : qαLoOpt.toReal = 356068 / 10000000 := by
  norm_num [qαLoOpt, qf_toReal]

private lemma qαHiOpt_real : qαHiOpt.toReal = 356072 / 10000000 := by
  norm_num [qαHiOpt, qf_toReal]

private lemma qcLoOpt_real : qcLoOpt.toReal = 3823455 / 10000000 := by
  norm_num [qcLoOpt, qf_toReal]

private lemma qcHiOpt_real : qcHiOpt.toReal = 38234554 / 100000000 := by
  norm_num [qcHiOpt, qf_toReal]

private def f2Cert : BoxCert :=
  (.splitY (qf 383 1000) (.splitX (qf 1 8) (.leaf 4) (.leaf 4)) (.splitX (qf 1 8) (.splitY
  (qf 2 5) (.splitX (qf 1 10) (.splitX (qf 1 16) (.leaf 5) (.leaf 5)) (.leaf 5)) (.splitY
  (qf 7 16) (.splitX (qf 1 10) (.splitX (qf 1 16) (.splitX (qf 1 20) (.leaf 5) (.leaf 4))
  (.leaf 3)) (.leaf 4)) (.splitX (qf 1 10) (.splitX (qf 1 16) (.splitX (qf 1 20) (.splitX
  (qf 1 25) (.leaf 4) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 5)))) (.splitX (qf 1 5) (.splitY
  (qf 2 5) (.splitX (qf 3 16) (.splitX (qf 3 20) (.leaf 5) (.leaf 5)) (.leaf 5)) (.splitY
  (qf 7 16) (.splitX (qf 3 16) (.splitX (qf 3 20) (.leaf 5) (.leaf 4)) (.leaf 5)) (.splitX
  (qf 3 16) (.leaf 4) (.leaf 3)))) (.splitY (qf 2 5) (.splitX (qf 6 25) (.splitX (qf 9 40)
  (.leaf 5) (.leaf 5)) (.leaf 5)) (.splitY (qf 7 16) (.splitX (qf 6 25) (.splitX (qf 9 40)
  (.leaf 4) (.leaf 4)) (.leaf 4)) (.splitX (qf 6 25) (.leaf 4) (.leaf 3)))))))

private def f2LeafOkRange (x0 x1 y0 y1 : QVal) (n : ℕ) : Bool :=
  sawinBiQuadOkRangeSlack qαLoOpt qαHiOpt (qf 1 5000000) true 1
    (qSub y0 qc₀) (qSub y1 qc₀) (qSub qc₀ x0) (qSub qc₀ x1) x0 x1 y0 y1 n

private lemma f2CertRange_ok :
    checkBoxCert f2LeafOkRange (fun _ _ _ _ ↦ false) qZero qQuarter qc₀ qHalf f2Cert =
      true := by
  decide

private lemma family2_endpoint_range_nonneg {α c a₁ a₂ : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (ha₁0 : 0 ≤ a₁) (ha₁4 : a₁ ≤ 1 / 4) (hca₂ : c ≤ a₂) (ha₂ : a₂ ≤ 1 / 2) :
    let p₁ := (a₂ - c) / (a₂ - a₁)
    0 ≤ threePointSawinGap α a₁ a₂ p₁ (1 - p₁) 0 := by
  intro p₁
  have hc₀_le : (c₀ : ℝ) ≤ c := by rw [c₀_eq]; exact hc_mem.1
  have hc₀a₂ : (c₀ : ℝ) ≤ a₂ := hc₀_le.trans hca₂
  have hc₀_gt : (1 / 4 : ℝ) < (c₀ : ℝ) := by rw [c₀_eq]; norm_num
  have hΔ : 0 < a₂ - a₁ := by linarith
  have hp₂_eq : 1 - p₁ = (c - a₁) / (a₂ - a₁) := by dsimp [p₁]; field_simp [hΔ.ne']; ring
  have hp₁_le1 : p₁ ≤ 1 := by
    rw [div_le_one hΔ]; linarith [hc₀_gt, hc₀_le]
  obtain ⟨x0, x1, y0, y1, hx0_ge, hx1_le, hxlt, hy0_ge, hy1_le, hylt, hxl, hxr, hyl, hyr, hbox⟩ :=
    checkBoxCert_sound f2Cert f2CertRange_ok (by simpa [qZero_real] using ha₁0)
      (by simpa [qQuarter_real] using ha₁4) (by simpa [qc₀_real] using hc₀a₂)
      (by simpa [qHalf_real] using ha₂)
  rcases hbox with htriv | ⟨n, hn⟩
  · simp at htriv
  · have hx0_nn : 0 ≤ x0.toReal := le_trans (by simp [qZero_real]) hx0_ge
    have hx1_q : x1.toReal ≤ 1 / 4 := hx1_le.trans (by simp [qQuarter_real])
    have hy0_nn : 0 ≤ y0.toReal := le_trans c₀_pos.le (le_trans (by simp [qc₀_real]) hy0_ge)
    have hy1_h : y1.toReal ≤ 1 / 2 := hy1_le.trans (by simp [qHalf_real])
    have hu_eq : (1 - (a₂ - y0.toReal) / (y1.toReal - y0.toReal)) * (qSub y0 qc₀).toReal +
        ((a₂ - y0.toReal) / (y1.toReal - y0.toReal)) * (qSub y1 qc₀).toReal = a₂ - (c₀ : ℝ) := by
      rw [qSub_toReal, qSub_toReal, qc₀_real]; field_simp [(sub_pos.2 hylt).ne']; ring
    have hv_eq : (1 - (a₁ - x0.toReal) / (x1.toReal - x0.toReal)) * (qSub qc₀ x0).toReal +
        ((a₁ - x0.toReal) / (x1.toReal - x0.toReal)) * (qSub qc₀ x1).toReal = (c₀ : ℝ) - a₁ := by
      rw [qSub_toReal, qSub_toReal, qc₀_real]; field_simp [(sub_pos.2 hxlt).ne']; ring
    have hbi := sawinBiQuadOkRangeSlack_sound (α := α) hn hx0_nn hxlt hx1_q hy0_nn hylt hy1_h
      hxl hxr hyl hyr (by rw [hu_eq]; linarith only [hc₀a₂])
      (by rw [hv_eq]; linarith only [ha₁4, hc₀_gt])
      (by rw [qαLoOpt_real]; norm_num) (by rw [qαHiOpt_real]; norm_num)
      (by rw [qαLoOpt_real]; exact hα.1) (by rw [qαHiOpt_real]; exact hα.2)
    dsimp only at hbi
    rw [hu_eq, hv_eq, show a₂ - (c₀ : ℝ) + ((1 : ℕ) : ℝ) * ((c₀ : ℝ) - a₁) = a₂ - a₁ by
      norm_num, show (qf 1 5000000).toReal = 1 / 5000000 by norm_num [qf_toReal]] at hbi
    simp only [↓reduceIte] at hbi
    set p1₀ := a₂ - (c₀ : ℝ); set p2₀ := (c₀ : ℝ) - a₁
    set p1 := a₂ - c; set p2 := c - a₁; set δ := c - (c₀ : ℝ)
    have hδ_nn : 0 ≤ δ := sub_nonneg.2 hc₀_le
    have hδ_hi : δ ≤ 4 / 100000000 := by dsimp [δ]; rw [c₀_eq]; linarith only [hc_mem.2]
    have hp1_nn : 0 ≤ p1 := sub_nonneg.2 hca₂
    have hp1₀_nn : 0 ≤ p1₀ := sub_nonneg.2 hc₀a₂
    have hp1₀_le : p1 + p1₀ ≤ 1 := by
      dsimp [p1, p1₀]; rw [c₀_eq]; linarith only [hc_mem.1, ha₂]
    have hp2₀_le : 2 * p2₀ ≤ 1 := by dsimp [p2₀]; rw [c₀_eq]; linarith only [ha₁0]
    have ha₁_mem : a₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₁0, ha₁4.trans (by norm_num)⟩
    have ha₂_mem : a₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith only [ha₁0, hΔ], ha₂.trans (by norm_num)⟩
    have hh11_nn : 0 ≤ binEntropy₂ (sawinIndepArg a₁ a₁) :=
      binEntropy₂_nonneg (sawinIndepArg_mem_Icc ha₁_mem ha₁_mem).1
        (sawinIndepArg_mem_Icc ha₁_mem ha₁_mem).2
    have hh11_le : binEntropy₂ (sawinIndepArg a₁ a₁) ≤ 1 := binEntropy₂_le_one _
    have hh12_nn : 0 ≤ binEntropy₂ (sawinIndepArg a₁ a₂) :=
      binEntropy₂_nonneg (sawinIndepArg_mem_Icc ha₁_mem ha₂_mem).1
        (sawinIndepArg_mem_Icc ha₁_mem ha₂_mem).2
    have hh12_le : binEntropy₂ (sawinIndepArg a₁ a₂) ≤ 1 := binEntropy₂_le_one _
    have hh22_nn : 0 ≤ binEntropy₂ (sawinIndepArg a₂ a₂) :=
      binEntropy₂_nonneg (sawinIndepArg_mem_Icc ha₂_mem ha₂_mem).1
        (sawinIndepArg_mem_Icc ha₂_mem ha₂_mem).2
    have hhd1_nn : 0 ≤ binEntropy₂ (min (2 * a₁) (1 / 2)) :=
      binEntropy₂_nonneg (le_min (by linarith only [ha₁0]) (by norm_num))
        ((min_le_right _ _).trans (by norm_num))
    have hhd1_le : binEntropy₂ (min (2 * a₁) (1 / 2)) ≤ 1 := binEntropy₂_le_one _
    have hhd2_nn : 0 ≤ binEntropy₂ (min (2 * a₂) (1 / 2)) :=
      binEntropy₂_nonneg (le_min (by linarith only [ha₂_mem.1]) (by norm_num))
        ((min_le_right _ _).trans (by norm_num))
    have hhd2_le : binEntropy₂ (min (2 * a₂) (1 / 2)) ≤ 1 := binEntropy₂_le_one _
    have hha1_nn : 0 ≤ binEntropy₂ a₁ := binEntropy₂_nonneg ha₁_mem.1 ha₁_mem.2
    have hha2_le : binEntropy₂ a₂ ≤ 1 := binEntropy₂_le_one _
    have h1mα_nn : 0 ≤ 1 - α := by linarith only [hα.2]
    have h1mα_le : 1 - α ≤ 1 := by linarith only [hα.1]
    have hα_nn : 0 ≤ α := by linarith only [hα.1]
    have hα_le : α ≤ 1 := by linarith only [hα.2]
    have hD_le : a₂ - a₁ ≤ 1 := by linarith only [ha₁0, ha₂]
    have ht1 : -δ ≤ (1 - α) * (p1 ^ 2 - p1₀ ^ 2) * binEntropy₂ (sawinIndepArg a₁ a₁) := by
      have hb : (1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁) ≤ 1 :=
        (mul_le_mul h1mα_le hh11_le hh11_nn (by norm_num)).trans_eq (mul_one 1)
      have h1 : (p1 + p1₀) * ((1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁)) ≤ 1 :=
        (mul_le_mul hp1₀_le hb (mul_nonneg h1mα_nn hh11_nn) (by norm_num)).trans_eq (mul_one 1)
      have h2 : (p1 + p1₀) * ((1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁)) * δ ≤ δ :=
        (mul_le_mul_of_nonneg_right h1 hδ_nn).trans_eq (one_mul δ)
      have hrew : (1 - α) * (p1 ^ 2 - p1₀ ^ 2) * binEntropy₂ (sawinIndepArg a₁ a₁) =
          -((p1 + p1₀) * ((1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁)) * δ) := by
        dsimp [p1, p1₀, δ]; ring
      rw [hrew]; linarith only [h2]
    have ht2 : -δ ≤ (1 - α) * (2 * p1 * p2 - 2 * p1₀ * p2₀) *
        binEntropy₂ (sawinIndepArg a₁ a₂) := by
      have hp_eq : 2 * p1 * p2 - 2 * p1₀ * p2₀ = 2 * δ * (p1 - p2₀) := by
        dsimp [p1, p1₀, p2, p2₀, δ]; ring
      rw [hp_eq]
      have hsub : -δ ≤ 2 * δ * (p1 - p2₀) := by nlinarith only [hδ_nn, hp1_nn, hp2₀_le]
      have hb : (1 - α) * binEntropy₂ (sawinIndepArg a₁ a₂) ≤ 1 :=
        (mul_le_mul h1mα_le hh12_le hh12_nn (by norm_num)).trans_eq (mul_one 1)
      nlinarith only [hsub, hb, mul_nonneg h1mα_nn hh12_nn, hδ_nn]
    have ht3 : 0 ≤ (1 - α) * (p2 ^ 2 - p2₀ ^ 2) * binEntropy₂ (sawinIndepArg a₂ a₂) := by
      have hp_eq : p2 ^ 2 - p2₀ ^ 2 = δ * (p2 + p2₀) := by dsimp [p2, p2₀, δ]; ring
      rw [hp_eq]
      have hp2_nn : 0 ≤ p2 + p2₀ := by
        dsimp [p2, p2₀]; rw [c₀_eq]; linarith only [hc_mem.1, ha₁4, hc₀_gt]
      exact mul_nonneg (mul_nonneg h1mα_nn (mul_nonneg hδ_nn hp2_nn)) hh22_nn
    have htd : -δ ≤ α * (a₂ - a₁) * ((p1 - p1₀) * binEntropy₂ (min (2 * a₁) (1 / 2)) +
        (p2 - p2₀) * binEntropy₂ (min (2 * a₂) (1 / 2))) := by
      have hαD_nn : 0 ≤ α * (a₂ - a₁) := mul_nonneg hα_nn hΔ.le
      have hαD_le : α * (a₂ - a₁) ≤ 1 := by nlinarith only [hα_nn, hα_le, hΔ.le, hD_le]
      have h1 : α * (a₂ - a₁) *
            (binEntropy₂ (min (2 * a₁) (1 / 2)) - binEntropy₂ (min (2 * a₂) (1 / 2))) ≤ 1 := by
        nlinarith only [hαD_nn, hαD_le, hhd2_nn, hhd1_le]
      have h2 : α * (a₂ - a₁) *
            (binEntropy₂ (min (2 * a₁) (1 / 2)) - binEntropy₂ (min (2 * a₂) (1 / 2))) * δ ≤ δ :=
        (mul_le_mul_of_nonneg_right h1 hδ_nn).trans_eq (one_mul δ)
      have hrew : α * (a₂ - a₁) * ((p1 - p1₀) * binEntropy₂ (min (2 * a₁) (1 / 2)) +
            (p2 - p2₀) * binEntropy₂ (min (2 * a₂) (1 / 2))) =
          -(α * (a₂ - a₁) *
            (binEntropy₂ (min (2 * a₁) (1 / 2)) - binEntropy₂ (min (2 * a₂) (1 / 2))) * δ) := by
        dsimp [p1, p1₀, p2, p2₀, δ]; ring
      rw [hrew]; linarith only [h2]
    have hta : -δ ≤ -(a₂ - a₁) * ((p1 - p1₀) * binEntropy₂ a₁ +
        (p2 - p2₀) * binEntropy₂ a₂) := by
      have h1 : (a₂ - a₁) * (binEntropy₂ a₂ - binEntropy₂ a₁) ≤ 1 := by
        nlinarith only [hΔ.le, hD_le, hha1_nn, hha2_le]
      have h2 : (a₂ - a₁) * (binEntropy₂ a₂ - binEntropy₂ a₁) * δ ≤ δ :=
        (mul_le_mul_of_nonneg_right h1 hδ_nn).trans_eq (one_mul δ)
      have hrew : -(a₂ - a₁) * ((p1 - p1₀) * binEntropy₂ a₁ + (p2 - p2₀) * binEntropy₂ a₂) =
          -((a₂ - a₁) * (binEntropy₂ a₂ - binEntropy₂ a₁) * δ) := by
        dsimp [p1, p1₀, p2, p2₀, δ]; ring
      rw [hrew]; linarith only [h2]
    have hdiff_id :
        ((1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
            2 * p1 * p2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
            p2 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
          α * (a₂ - a₁) * (p1 * binEntropy₂ (min (2 * a₁) (1 / 2)) +
            p2 * binEntropy₂ (min (2 * a₂) (1 / 2))) -
          (a₂ - a₁) * (p1 * binEntropy₂ a₁ + p2 * binEntropy₂ a₂)) -
        ((1 - α) * (p1₀ ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
            2 * p1₀ * p2₀ * binEntropy₂ (sawinIndepArg a₁ a₂) +
            p2₀ ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
          α * (a₂ - a₁) * (p1₀ * binEntropy₂ (min (2 * a₁) (1 / 2)) +
            p2₀ * binEntropy₂ (min (2 * a₂) (1 / 2))) -
          (a₂ - a₁) * (p1₀ * binEntropy₂ a₁ + p2₀ * binEntropy₂ a₂)) =
        (1 - α) * (p1 ^ 2 - p1₀ ^ 2) * binEntropy₂ (sawinIndepArg a₁ a₁) +
        (1 - α) * (2 * p1 * p2 - 2 * p1₀ * p2₀) * binEntropy₂ (sawinIndepArg a₁ a₂) +
        (1 - α) * (p2 ^ 2 - p2₀ ^ 2) * binEntropy₂ (sawinIndepArg a₂ a₂) +
        α * (a₂ - a₁) * ((p1 - p1₀) * binEntropy₂ (min (2 * a₁) (1 / 2)) +
          (p2 - p2₀) * binEntropy₂ (min (2 * a₂) (1 / 2))) -
        (a₂ - a₁) * ((p1 - p1₀) * binEntropy₂ a₁ + (p2 - p2₀) * binEntropy₂ a₂) := by ring
    have hEc_nn : 0 ≤ (1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
          2 * p1 * p2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
          p2 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
        α * (a₂ - a₁) * (p1 * binEntropy₂ (min (2 * a₁) (1 / 2)) +
          p2 * binEntropy₂ (min (2 * a₂) (1 / 2))) -
        (a₂ - a₁) * (p1 * binEntropy₂ a₁ + p2 * binEntropy₂ a₂) := by
      linarith only [hbi, hdiff_id, ht1, ht2, ht3, htd, hta, hδ_hi]
    have hgap_sc : (a₂ - a₁) ^ 2 * threePointSawinGap α a₁ a₂ p₁ (1 - p₁) 0 =
        (1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
          2 * p1 * p2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
          p2 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
        α * (a₂ - a₁) * (p1 * binEntropy₂ (min (2 * a₁) (1 / 2)) +
          p2 * binEntropy₂ (min (2 * a₂) (1 / 2))) -
        (a₂ - a₁) * (p1 * binEntropy₂ a₁ + p2 * binEntropy₂ a₂) := by
      rw [threePointSawinGap_def]; dsimp only
      rw [mul_zero, sub_zero, min_eq_left hp₁_le1, max_eq_right (sub_nonneg.2 hp₁_le1), hp₂_eq]
      dsimp [p₁, p1, p2]; field_simp [hΔ.ne']
    rw [← hgap_sc] at hEc_nn
    exact nonneg_of_mul_nonneg_right hEc_nn (sq_pos_of_pos hΔ)

/-- Uniform **Family 2** (`p₃ = 0`) verification for any `(α, c)` in the certified box
`[0.0356068, 0.0356072] × [0.3823455, 0.38234554]` with a zero-value/zero-slope point
`u₀ ∈ [0.617, 0.75]`. -/
theorem family2_nonneg_of_range {α c u0 : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (hu0_mem : u0 ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4))
    (hk0 : (1 - α) * (1 - c) ^ 2 * binEntropy₂ (u0 ^ 2) + α * (u0 * (2 - 2 * c - u0)) -
      (1 - c) * (u0 * binEntropy₂ u0) = 0)
    (hk1 : (1 - α) * (1 - c) ^ 2 *
        (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        α * (2 - 2 * c - 2 * u0) -
        (1 - c) * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2)) = 0) :
    ∀ a₁ a₂ p₁ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₁ → p₁ ≤ 1 → p₁ * a₁ + (1 - p₁) * a₂ ≤ c →
      0 ≤ threePointSawinGap α a₁ a₂ p₁ (1 - p₁) 0 := by
  intro a₁ a₂ p₁ ha₁0 ha₁4 ha₁₂ ha₂ hp₁0 hp₁1 hexp
  have hf1_0 : ∀ {b : ℝ}, 0 ≤ b → b ≤ 1 / 2 → b ≤ c →
      0 ≤ (1 - α) * binEntropy₂ (sawinIndepArg b b) +
        α * binEntropy₂ (min (2 * b) (1 / 2)) - binEntropy₂ b := by
    intro b hb0 hb2 hbc
    have h := family1_nonneg_of_zero_slope hα hc_mem hu0_mem hk0 hk1
      b 0 hb0 hb2 le_rfl (by norm_num) (by linarith)
    rw [sawinIndepArg_def, show b + b - b * b = 2 * b - b ^ 2 by ring]
    linarith [show (1 - α) * (1 - (0 : ℝ)) ^ 2 * binEntropy₂ (2 * b - b ^ 2) +
        α * (1 - 2 * 0) * binEntropy₂ (min (2 * b) (1 / 2)) - (1 - 0) * binEntropy₂ b =
      (1 - α) * binEntropy₂ (2 * b - b ^ 2) +
        α * binEntropy₂ (min (2 * b) (1 / 2)) - binEntropy₂ b by ring]
  have hg1 : 0 ≤ threePointSawinGap α a₁ a₂ 1 0 0 := by
    rw [threePointSawinGap_def]; dsimp only
    rw [mul_zero, min_eq_left (by norm_num : (1 : ℝ) ≤ 1 - 2 * 0),
      max_eq_left (by norm_num : (1 : ℝ) - 2 * 0 - 1 ≤ 0)]
    simpa using hf1_0 ha₁0 (ha₁4.trans (by norm_num)) (ha₁4.trans (by linarith [hc_mem.1]))
  rcases eq_or_lt_of_le ha₁₂ with rfl | hlt
  · have h := hf1_0 ha₁0 ha₂ (by nlinarith)
    rw [threePointSawinGap_def]; dsimp only
    rw [mul_zero, sub_zero, min_eq_left hp₁1, max_eq_right (sub_nonneg.2 hp₁1)]
    have hid : (1 - α) * (p₁ ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
          2 * p₁ * (1 - p₁) * binEntropy₂ (sawinIndepArg a₁ a₁) +
          (1 - p₁) ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁)) +
        α * (p₁ * binEntropy₂ (min (2 * a₁) (1 / 2)) +
          (1 - p₁) * binEntropy₂ (min (2 * a₁) (1 / 2))) -
        (p₁ * binEntropy₂ a₁ + (1 - p₁) * binEntropy₂ a₁) =
        (1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁) +
          α * binEntropy₂ (min (2 * a₁) (1 / 2)) - binEntropy₂ a₁ := by ring
    linarith [hid, h]
  set Δ := a₂ - a₁
  have hΔ : 0 < Δ := sub_pos.2 hlt
  set L := max (0 : ℝ) ((a₂ - c) / Δ)
  have hp₁_L : L ≤ p₁ := max_le hp₁0 (by rw [div_le_iff₀ hΔ]; dsimp [Δ]; nlinarith)
  have hGL : 0 ≤ threePointSawinGap α a₁ a₂ L (1 - L) 0 := by
    rcases le_or_gt a₂ c with ha₂c | hca₂
    · have hL0 : L = 0 := max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ha₂c) hΔ.le)
      rw [hL0, sub_zero, threePointSawinGap_def]; dsimp only
      rw [mul_zero, min_eq_left (by norm_num : (0 : ℝ) ≤ 1 - 0),
        max_eq_right (by norm_num : (0 : ℝ) ≤ 1 - 0 - 0)]
      simpa using hf1_0 (ha₁0.trans hlt.le) ha₂ ha₂c
    · have hL_eq : L = (a₂ - c) / Δ :=
        max_eq_right (div_nonneg (sub_nonneg.2 hca₂.le) hΔ.le)
      rw [hL_eq]; exact family2_endpoint_range_nonneg hα hc_mem ha₁0 ha₁4 hca₂.le ha₂
  set H₁₁ := binEntropy₂ (sawinIndepArg a₁ a₁)
  set H₁₂ := binEntropy₂ (sawinIndepArg a₁ a₂)
  set H₂₂ := binEntropy₂ (sawinIndepArg a₂ a₂)
  set HD₁ := binEntropy₂ (min (2 * a₁) (1 / 2))
  set HD₂ := binEntropy₂ (min (2 * a₂) (1 / 2))
  set HA₁ := binEntropy₂ a₁; set HA₂ := binEntropy₂ a₂
  set A := (1 - α) * (H₁₁ - 2 * H₁₂ + H₂₂)
  set B := (1 - α) * (2 * (H₁₂ - H₂₂)) + α * (HD₁ - HD₂) - (HA₁ - HA₂)
  set C := (1 - α) * H₂₂ + α * HD₂ - HA₂
  have hA : A ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hα.2])
    (phiExp_midpoint_nonpos_local ha₁0 hlt.le ha₂)
  have hgap_eq : ∀ q : ℝ, q ≤ 1 →
      threePointSawinGap α a₁ a₂ q (1 - q) 0 = A * q ^ 2 + B * q + C := fun q hq ↦ by
    rw [threePointSawinGap_def]; dsimp only
    rw [mul_zero, sub_zero, min_eq_left hq, max_eq_right (sub_nonneg.2 hq)]
    dsimp [A, B, C, H₁₁, H₁₂, H₂₂, HD₁, HD₂, HA₁, HA₂]; ring
  have hmin := concave_quad_ge_min_local hA hp₁_L hp₁1 (B := B) (C := C)
  rw [← hgap_eq p₁ hp₁1, ← hgap_eq L (hp₁_L.trans hp₁1), ← hgap_eq 1 le_rfl] at hmin
  exact (le_min hGL (by simpa using hg1)).trans hmin

private lemma f3_small_a2_range_nonneg {α c a₁ a₂ p₃ : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂_sm : a₂ ≤ 1 / 100) (hp₃0 : 0 ≤ p₃)
    (hp₃2 : p₃ ≤ 1 / 2) (hexp : (1 - 2 * p₃) * a₁ + p₃ * a₂ + p₃ ≤ c) :
    0 ≤ threePointSawinGap α a₁ a₂ (1 - 2 * p₃) p₃ p₃ := by
  have hp₁ : 0 ≤ 1 - 2 * p₃ := by linarith
  have h12 := binEntropy₂_indep_ge_86_100 ha₁0 ha₁₂ ha₂_sm
  have h11 := binEntropy₂_self_indep_ge_172_100 ha₁0 (ha₁₂.trans ha₂_sm)
  have h22 := binEntropy₂_self_indep_ge_172_100 (ha₁0.trans ha₁₂) ha₂_sm
  have hd1 := binEntropy₂_double_ge_172_100 ha₁0 (ha₁₂.trans ha₂_sm)
  have ha1_nn := binEntropy₂_nonneg ha₁0 (ha₁₂.trans (ha₂_sm.trans (by norm_num)))
  have ha2_nn := binEntropy₂_nonneg (ha₁0.trans ha₁₂) (ha₂_sm.trans (by norm_num))
  have hd1_eq : min (2 * a₁) (1 / 2 : ℝ) = 2 * a₁ := min_eq_left (by linarith)
  have hind11 : sawinIndepArg a₁ a₁ = 2 * a₁ - a₁ ^ 2 := by rw [sawinIndepArg_def]; ring
  have hind22 : sawinIndepArg a₂ a₂ = 2 * a₂ - a₂ ^ 2 := by rw [sawinIndepArg_def]; ring
  have hp₃_c : p₃ ≤ c := by
    have : 0 ≤ (1 - 2 * p₃) * a₁ := mul_nonneg hp₁ ha₁0
    have : 0 ≤ p₃ * a₂ := mul_nonneg hp₃0 (ha₁0.trans ha₁₂)
    linarith
  have h1mp3 : (172 / 100 : ℝ) * (1 - α) * (1 - p₃) + (172 / 100 : ℝ) * α ≥ 1 := by
    nlinarith [hα.1, hα.2, hc_mem.2, hp₃_c]
  have h1mp3_2 : (172 / 100 : ℝ) * (1 - α) * (1 - p₃) ≥ 1 := by
    nlinarith [hα.1, hα.2, hc_mem.2, hp₃_c]
  rw [threePointSawinGap_def]; dsimp only
  rw [min_self, sub_self, max_self, zero_mul, add_zero, hind11, hind22, sawinIndepArg_def,
    hd1_eq]
  have h1mα : 0 ≤ 1 - α := by linarith [hα.2]
  have hq1 : (172 / 100 : ℝ) * ((1 - 2 * p₃) * (1 - p₃) * binEntropy₂ a₁ +
        p₃ * (1 - p₃) * binEntropy₂ a₂) ≤
      (1 - 2 * p₃) ^ 2 * binEntropy₂ (2 * a₁ - a₁ ^ 2) +
        2 * (1 - 2 * p₃) * p₃ * binEntropy₂ (a₁ + a₂ - a₁ * a₂) +
        p₃ ^ 2 * binEntropy₂ (2 * a₂ - a₂ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left h11 (sq_nonneg (1 - 2 * p₃))
    have h2 := mul_le_mul_of_nonneg_left h12
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hp₁ hp₃0))
    have h3 := mul_le_mul_of_nonneg_left h22 (sq_nonneg p₃)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hq1 h1mα,
    mul_le_mul_of_nonneg_left hd1 (mul_nonneg (by linarith [hα.1]) hp₁),
    mul_le_mul_of_nonneg_right h1mp3 (mul_nonneg hp₁ ha1_nn),
    mul_le_mul_of_nonneg_right h1mp3_2 (mul_nonneg hp₃0 ha2_nn)]

private def f3SlopeEvalRange (x0 x1 y0 y1 h11_0 h11_1 hd1_0 hd1_1 ha2_0 ua0 ua1
    h12_lo h22_hi c12_err u : QVal) : QVal :=
  let u1 := qSub qOne u
  let oneMLo := qSub qOne qαLoOpt; let oneMHi := qSub qOne qαHiOpt
  let x := qAdd (qMul u1 x0) (qMul u x1); let h11 := qAdd (qMul u1 h11_0) (qMul u h11_1)
  let hd1 := qAdd (qMul u1 hd1_0) (qMul u hd1_1); let ha1 := qAdd (qMul u1 ua0) (qMul u ua1)
  let t1 := qMul (qNeg oneMHi) (qMul (qAdd (qSub (qInt 4) (qMul (qInt 8) qcHiOpt))
    (qMul (qInt 4) y0)) h11)
  let t2 := qAdd (qMul oneMHi (qMul (qAdd (qSub qTwo (qMul (qInt 8) qcLoOpt))
    (qAdd (qMul (qInt 4) x) (qMul qTwo y1))) h12_lo)) c12_err
  let t3 := qMul (qMul qTwo oneMLo) (qMul (qSub qcHiOpt x) h22_hi)
  let t4 := qSub (qMul (qSub (qAdd qOne y1) (qMul qTwo x)) (qMul qTwo ha1))
    (qMul (qSub (qAdd qOne y0) (qMul qTwo x)) (qAdd (qMul (qMul qTwo qαLoOpt) hd1) ha2_0))
  qAdd (qAdd t1 t2) (qAdd t3 t4)

private def f3SlopeOkOptRange (x0 x1 y0 y1 : QVal) (n : ℕ) : Option Bool := do
  let s12_0 := qSub (qAdd x0 y0) (qMul x0 y0); let s12_1 := qSub (qAdd x1 y1) (qMul x1 y1)
  let s22_0 := qSub (qMul qTwo y0) (qPow y0 2); let s22_1 := qSub (qMul qTwo y1) (qPow y1 2)
  let h12_lo ← qEntIvLo s12_0 s12_1 n; let h12_hi ← qEntIvHi s12_0 s12_1 n
  let h11_0 ← qEntLo (qSub (qMul qTwo x0) (qPow x0 2)) n
  let h11_1 ← qEntLo (qSub (qMul qTwo x1) (qPow x1 2)) n
  let hd1_0 ← qEntLo (qMul qTwo x0) n; let hd1_1 ← qEntLo (qMul qTwo x1) n
  let ha2_0 ← qEntLo y0 n
  let tx ← qTanUpper x0 x1 n
  let ua0 := tx.1; let ua1 := tx.2
  let h22_hi ← qEntIvHi s22_0 s22_1 n
  let c12_m := qMax qZero (qAdd (qSub qTwo (qMul (qInt 8) qcLoOpt))
    (qAdd (qMul (qInt 4) x1) (qMul qTwo y1)))
  let c12_err := qMul c12_m (qAdd (qMul (qSub qOne qαLoOpt) (qSub h12_hi h12_lo))
    (qMul (qSub qαHiOpt qαLoOpt) h12_lo))
  let ev := f3SlopeEvalRange x0 x1 y0 y1 h11_0 h11_1 hd1_0 hd1_1 ha2_0 ua0 ua1 h12_lo h22_hi
    c12_err
  let br := biQuadRow (ev qZero) (ev qHalf) (ev qOne)
  some (qLe br.1 qZero && qLe br.2.1 qZero && qLe br.2.2 qZero)

private def f3SlopeOkRange (x0 x1 y0 y1 : QVal) (n : ℕ) : Bool :=
  (f3SlopeOkOptRange x0 x1 y0 y1 n).getD false

private lemma f3SlopeOkRange_sound {x0 x1 y0 y1 : QVal} {n : ℕ}
    (hc : f3SlopeOkRange x0 x1 y0 y1 n = true)
    (hx0_nn : 0 ≤ x0.toReal) (hxlt : x0.toReal < x1.toReal) (hx1_le : x1.toReal ≤ 1 / 4)
    (hy0_nn : 0 ≤ y0.toReal) (hylt : y0.toReal < y1.toReal) (hy1_le : y1.toReal ≤ 1 / 2)
    {x y : ℝ} (hxl : x0.toReal ≤ x) (hxr : x ≤ x1.toReal)
    (hyl : y0.toReal ≤ y) (hyr : y ≤ y1.toReal)
    {α c : ℝ} (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000)) :
    let H₁₁ := binEntropy₂ (sawinIndepArg x x)
    let H₁₂ := binEntropy₂ (sawinIndepArg x y)
    let H₂₂ := binEntropy₂ (sawinIndepArg y y)
    let HD₁ := binEntropy₂ (min (2 * x) (1 / 2))
    let A := (1 - α) * (4 * H₁₁ - 4 * H₁₂ + H₂₂)
    let B := (1 - α) * (-4 * H₁₁ + 2 * H₁₂) - 2 * α * HD₁ + 2 * binEntropy₂ x - binEntropy₂ y
    let T := (c - x) / (1 + y - 2 * x)
    2 * A * T + B ≤ 0 := by
  unfold f3SlopeOkRange at hc
  cases hopt : f3SlopeOkOptRange x0 x1 y0 y1 n with
  | none => rw [hopt] at hc; simp at hc
  | some b =>
    rw [hopt] at hc; obtain rfl : b = true := by simpa using hc
    unfold f3SlopeOkOptRange at hopt
    dsimp only [Bind.bind] at hopt
    obtain ⟨h12_lo, e12l, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨h12_hi, e12h, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨h11_0, e11_0, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨h11_1, e11_1, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨hd1_0, ed1_0, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨hd1_1, ed1_1, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨ha2_0, ea2, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨tx, etx, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain ⟨h22_hi, e22h, hopt⟩ := Option.bind_eq_some_iff.mp hopt
    obtain hbq := Option.some.inj hopt
    simp only [Bool.and_eq_true] at hbq
    rcases hbq with ⟨⟨hb0, hb1⟩, hb2⟩
    have hdx : 0 < x1.toReal - x0.toReal := sub_pos.2 hxlt
    set u := (x - x0.toReal) / (x1.toReal - x0.toReal)
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.2 hxl) hdx.le
    have hu1 : 0 ≤ 1 - u := sub_nonneg.2 ((div_le_one hdx).2 (by linarith))
    have hx_eq : (1 - u) * x0.toReal + u * x1.toReal = x := by dsimp [u]; field_simp [hdx.ne']; ring
    have hs12_0 : 0 ≤ (qSub (qAdd x0 y0) (qMul x0 y0)).toReal := by
      rw [qSub_toReal, qAdd_toReal, qMul_toReal]; nlinarith
    have hs12_1 : (qSub (qAdd x1 y1) (qMul x1 y1)).toReal ≤ 1 := by
      rw [qSub_toReal, qAdd_toReal, qMul_toReal]; nlinarith
    have hs12_lo : (qSub (qAdd x0 y0) (qMul x0 y0)).toReal ≤ sawinIndepArg x y := by
      rw [qSub_toReal, qAdd_toReal, qMul_toReal, sawinIndepArg_def]
      nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hyl) (sub_nonneg.2 hxr),
        mul_le_mul_of_nonneg_left (sub_nonneg.2 hyr) (sub_nonneg.2 hxl)]
    have hs12_hi : sawinIndepArg x y ≤ (qSub (qAdd x1 y1) (qMul x1 y1)).toReal := by
      rw [qSub_toReal, qAdd_toReal, qMul_toReal, sawinIndepArg_def]
      nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.2 hyr) (sub_nonneg.2 (hx0_nn.trans hxl)),
        mul_le_mul_of_nonneg_left (sub_nonneg.2 hxr) (sub_nonneg.2 hyr)]
    obtain ⟨hh12_lo_nn, hh12_lo⟩ := qEntIvLo_sound e12l hs12_0 hs12_1 hs12_lo hs12_hi
    have hh12_hi := qEntIvHi_sound e12h hs12_0 hs12_1 hs12_lo hs12_hi
    have hs22_0 : 0 ≤ (qSub (qMul qTwo y0) (qPow y0 2)).toReal := by
      rw [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real]; nlinarith
    have hs22_1 : (qSub (qMul qTwo y1) (qPow y1 2)).toReal ≤ 1 := by
      rw [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real]; nlinarith [sq_nonneg (1 - y1.toReal)]
    have hs22_lo : (qSub (qMul qTwo y0) (qPow y0 2)).toReal ≤ sawinIndepArg y y := by
      rw [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real, sawinIndepArg_def]
      nlinarith [sub_nonneg.2 hyl]
    have hs22_hi : sawinIndepArg y y ≤ (qSub (qMul qTwo y1) (qPow y1 2)).toReal := by
      rw [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real, sawinIndepArg_def]
      nlinarith [sub_nonneg.2 hyr]
    have hh22_hi := qEntIvHi_sound e22h hs22_0 hs22_1 hs22_lo hs22_hi
    have hh11_0 := (qEntLo_sound e11_0).2; have hh11_1 := (qEntLo_sound e11_1).2
    have hhd1_0 := (qEntLo_sound ed1_0).2; have hhd1_1 := (qEntLo_sound ed1_1).2
    have hha2_0 := (qEntLo_sound ea2).2
    simp only [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real] at hh11_0 hh11_1 hhd1_0 hhd1_1
    have h11_sec : (1 - u) * h11_0.toReal + u * h11_1.toReal ≤ binEntropy₂ (sawinIndepArg x x) := by
      rw [sawinIndepArg_def, show x + x - x * x = 2 * x - x ^ 2 by ring]
      exact (add_le_add (mul_le_mul_of_nonneg_left hh11_0 hu1)
        (mul_le_mul_of_nonneg_left hh11_1 hu0)).trans
        (secant_hSelfIndep_half hx0_nn (hx1_le.trans (by norm_num)) hxl hxr hxlt)
    have hd1_sec : (1 - u) * hd1_0.toReal + u * hd1_1.toReal ≤
        binEntropy₂ (min (2 * x) (1 / 2)) := by
      have hsec := secant_hDep_half hx0_nn (hx1_le.trans (by norm_num)) hxl hxr hxlt
      rw [min_eq_left (by linarith : 2 * x0.toReal ≤ 1 / 2),
        min_eq_left (by linarith : 2 * x1.toReal ≤ 1 / 2)] at hsec
      exact (add_le_add (mul_le_mul_of_nonneg_left hhd1_0 hu1)
        (mul_le_mul_of_nonneg_left hhd1_1 hu0)).trans hsec
    have ha1_tan : binEntropy₂ x ≤ (1 - u) * tx.1.toReal + u * tx.2.toReal := by
      simpa [hx_eq] using
        qTanUpper_sound etx hx0_nn hxlt (hx1_le.trans (by norm_num)) hu0 (by linarith)
    have ha2_mono : ha2_0.toReal ≤ binEntropy₂ y :=
      hha2_0.trans (binEntropy₂_monoOn ⟨hy0_nn, (hylt.le.trans hy1_le).trans (by norm_num)⟩
        ⟨hy0_nn.trans hyl, hyr.trans (hy1_le.trans (by norm_num))⟩ hyl)
    set c12_m := qMax qZero (qAdd (qSub qTwo (qMul (qInt 8) qcLoOpt))
      (qAdd (qMul (qInt 4) x1) (qMul qTwo y1)))
    set c12_err := qMul c12_m (qAdd (qMul (qSub qOne qαLoOpt) (qSub h12_hi h12_lo))
      (qMul (qSub qαHiOpt qαLoOpt) h12_lo))
    let ev := f3SlopeEvalRange x0 x1 y0 y1 h11_0 h11_1 hd1_0 hd1_1 ha2_0 tx.1 tx.2 h12_lo h22_hi
      c12_err
    let αLo : ℝ := 356068 / 10000000; let αHi : ℝ := 356072 / 10000000
    let cLo : ℝ := 3823455 / 10000000; let cHi : ℝ := 38234554 / 100000000
    have hαLo_le : αLo ≤ α := hα.1
    have hα_le_Hi : α ≤ αHi := hα.2
    have hcLo_le : cLo ≤ c := hc_mem.1
    have hc_le_Hi : c ≤ cHi := hc_mem.2
    let P : ℝ → ℝ := fun ur ↦
      let xr := (1 - ur) * x0.toReal + ur * x1.toReal;
      let h11 := (1 - ur) * h11_0.toReal + ur * h11_1.toReal;
      let hd1 := (1 - ur) * hd1_0.toReal + ur * hd1_1.toReal;
      let ha1r := (1 - ur) * tx.1.toReal + ur * tx.2.toReal;
      -(1 - αHi) * (4 - 8 * cHi + 4 * y0.toReal) * h11 +
        ((1 - αHi) * ((2 - 8 * cLo + 4 * xr + 2 * y1.toReal) * h12_lo.toReal) +
          c12_err.toReal) +
        2 * (1 - αLo) * (cHi - xr) * h22_hi.toReal +
        ((1 + y1.toReal - 2 * xr) * (2 * ha1r) -
          (1 + y0.toReal - 2 * xr) * (2 * αLo * hd1 + ha2_0.toReal))
    have hev : ∀ uq : QVal, (ev uq).toReal = P uq.toReal := fun uq ↦ by
      dsimp [ev, f3SlopeEvalRange, P]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qNeg_toReal, qOne_real, qTwo_real,
        qαLoOpt_real, qαHiOpt_real, qcLoOpt_real, qcHiOpt_real, qInt_toReal]
      dsimp only [αLo, αHi, cLo, cHi]
      norm_num; ring
    have hP_bern : P u = (1 - u) ^ 2 * (ev qZero).toReal +
        2 * u * (1 - u) * (2 * (ev qHalf).toReal - ((ev qZero).toReal + (ev qOne).toReal) / 2) +
        u ^ 2 * (ev qOne).toReal := by
      rw [hev qZero, hev qHalf, hev qOne, qZero_real, qHalf_real, qOne_real]; dsimp [P]; ring
    have hle0 : ∀ {q : QVal}, qLe q qZero = true → q.toReal ≤ 0 := fun hq ↦
      by simpa only [qZero_real] using qLe_sound hq
    let r := biQuadRow (ev qZero) (ev qHalf) (ev qOne)
    change qLe r.1 qZero = true at hb0
    change qLe r.2.1 qZero = true at hb1
    change qLe r.2.2 qZero = true at hb2
    have hb0r : (ev qZero).toReal ≤ 0 := hle0 hb0
    have hb1r : 2 * (ev qHalf).toReal - ((ev qZero).toReal + (ev qOne).toReal) / 2 ≤ 0 := by
      have hr := hle0 hb1; linarith only [hr, (biQuadRow_real (ev qZero) (ev qHalf) (ev qOne)).2.1]
    have hb2r : (ev qOne).toReal ≤ 0 := hle0 hb2
    have hbm : 0 ≤ 2 * (-(ev qHalf).toReal) - (-(ev qZero).toReal + -(ev qOne).toReal) / 2 := by
      linarith only [hb1r]
    have hP_nonpos : P u ≤ 0 := by
      have h0n : 0 ≤ -(ev qZero).toReal := neg_nonneg.2 hb0r
      have h2n : 0 ≤ -(ev qOne).toReal := neg_nonneg.2 hb2r
      have hbn : 0 ≤ (1 - u) ^ 2 * (-(ev qZero).toReal) +
          2 * u * (1 - u) *
            (2 * (-(ev qHalf).toReal) - (-(ev qZero).toReal + -(ev qOne).toReal) / 2) +
          u ^ 2 * (-(ev qOne).toReal) := by
        positivity
      linarith only [hP_bern, hbn]
    have hD_pos : 0 < 1 + y - 2 * x := by linarith [hx1_le.trans' hxr, hy0_nn.trans hyl]
    have hD_lo : 0 ≤ 1 + y0.toReal - 2 * x := by linarith [hx1_le.trans' hxr]
    have hc12_m : max 0 (2 - 8 * cLo + 4 * x1.toReal + 2 * y1.toReal) = c12_m.toReal := by
      dsimp [c12_m]; rw [qMax_toReal, qZero_real]
      simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qTwo_real, qcLoOpt_real, qInt_toReal,
        Int.cast_ofNat]
      dsimp only [cLo]; ring_nf
    have hc12_err_eq : c12_err.toReal = c12_m.toReal *
        ((1 - αLo) * (h12_hi.toReal - h12_lo.toReal) + (αHi - αLo) * h12_lo.toReal) := by
      dsimp [c12_err]
      simp only [qAdd_toReal, qMul_toReal, qSub_toReal, qOne_real, qαLoOpt_real, qαHiOpt_real]
      dsimp only [αLo, αHi]
    have h1mα_nn : 0 ≤ 1 - α := by dsimp [αHi] at hα_le_Hi; linarith only [hα_le_Hi]
    have h1mα_le : 1 - α ≤ 1 - αLo := by linarith only [hαLo_le]
    have h1mα_ge : 1 - αHi ≤ 1 - α := by linarith only [hα_le_Hi]
    have h1mαHi_nn : 0 ≤ 1 - αHi := by dsimp [αHi]; norm_num
    have h1mαLo_nn : 0 ≤ 1 - αLo := by dsimp [αLo]; norm_num
    have hc12_bnd : (1 - α) * (2 - 8 * c + 4 * x + 2 * y) *
          binEntropy₂ (sawinIndepArg x y) ≤
        (1 - αHi) * ((2 - 8 * cLo + 4 * x + 2 * y1.toReal) * h12_lo.toReal) + c12_err.toReal := by
      have h12_diff_nn : 0 ≤ binEntropy₂ (sawinIndepArg x y) - h12_lo.toReal := sub_nonneg.2 hh12_lo
      have h12_le_cm : 2 - 8 * c + 4 * x + 2 * y ≤ c12_m.toReal := by
        rw [← hc12_m]
        exact le_trans (by linarith only [hcLo_le, hxr, hyr]) (le_max_right _ _)
      have hcm_nn : 0 ≤ c12_m.toReal := by rw [← hc12_m]; exact le_max_left _ _
      have hh12_diff_le : binEntropy₂ (sawinIndepArg x y) - h12_lo.toReal ≤
          h12_hi.toReal - h12_lo.toReal := by linarith only [hh12_hi]
      have hmul1 : (1 - α) * (2 - 8 * c + 4 * x + 2 * y) *
            (binEntropy₂ (sawinIndepArg x y) - h12_lo.toReal) ≤
          c12_m.toReal * ((1 - αLo) * (h12_hi.toReal - h12_lo.toReal)) := by
        have hm := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right h12_le_cm h12_diff_nn).trans
            (mul_le_mul_of_nonneg_left hh12_diff_le hcm_nn)) h1mα_nn
        have hm' := mul_le_mul_of_nonneg_right h1mα_le
          (mul_nonneg hcm_nn (sub_nonneg.2 (hh12_lo.trans hh12_hi)))
        linarith only [hm, hm']
      have hmul2 : (1 - αHi) * (2 - 8 * c + 4 * x + 2 * y) * h12_lo.toReal ≤
          (1 - αHi) * ((2 - 8 * cLo + 4 * x + 2 * y1.toReal) * h12_lo.toReal) := by
        have h1 : 2 - 8 * c + 4 * x + 2 * y ≤ 2 - 8 * cLo + 4 * x + 2 * y1.toReal := by
          linarith only [hcLo_le, hyr]
        have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hh12_lo_nn) h1mαHi_nn
        linarith only [hm]
      have hmul3 : (αHi - α) * (2 - 8 * c + 4 * x + 2 * y) * h12_lo.toReal ≤
          c12_m.toReal * ((αHi - αLo) * h12_lo.toReal) := by
        have hα_diff_nn : 0 ≤ αHi - α := by linarith only [hα_le_Hi]
        have hα_diff_le : αHi - α ≤ αHi - αLo := by linarith only [hαLo_le]
        have hm := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h12_le_cm hh12_lo_nn) hα_diff_nn
        have hm' := mul_le_mul_of_nonneg_right hα_diff_le (mul_nonneg hcm_nn hh12_lo_nn)
        linarith only [hm, hm']
      have hsplit : (1 - α) * (2 - 8 * c + 4 * x + 2 * y) * binEntropy₂ (sawinIndepArg x y) =
          (1 - α) * (2 - 8 * c + 4 * x + 2 * y) *
            (binEntropy₂ (sawinIndepArg x y) - h12_lo.toReal) +
          (1 - αHi) * (2 - 8 * c + 4 * x + 2 * y) * h12_lo.toReal +
          (αHi - α) * (2 - 8 * c + 4 * x + 2 * y) * h12_lo.toReal := by ring
      rw [hsplit, hc12_err_eq]; linarith only [hmul1, hmul2, hmul3]
    have h48_pos : 0 ≤ 4 - 8 * cHi + 4 * y0.toReal := by
      dsimp [cHi]; norm_num; linarith only [hy0_nn]
    have hcx_nn : 0 ≤ c - x := by
      dsimp [cLo] at hcLo_le; linarith only [hcLo_le, hxr, hx1_le]
    have hh11_nn : 0 ≤ (1 - u) * h11_0.toReal + u * h11_1.toReal :=
      add_nonneg (mul_nonneg hu1 (qEntLo_sound e11_0).1) (mul_nonneg hu0 (qEntLo_sound e11_1).1)
    have hha1_nn : 0 ≤ binEntropy₂ x :=
      binEntropy₂_nonneg (hx0_nn.trans hxl) (hxr.trans (hx1_le.trans (by norm_num)))
    have hhd1_nn : 0 ≤ (1 - u) * hd1_0.toReal + u * hd1_1.toReal :=
      add_nonneg (mul_nonneg hu1 (qEntLo_sound ed1_0).1) (mul_nonneg hu0 (qEntLo_sound ed1_1).1)
    have hha2_nn : 0 ≤ ha2_0.toReal := (qEntLo_sound ea2).1
    have hid : (1 + y - 2 * x) * (2 * ((1 - α) *
          (4 * binEntropy₂ (sawinIndepArg x x) - 4 * binEntropy₂ (sawinIndepArg x y) +
            binEntropy₂ (sawinIndepArg y y))) * ((c - x) / (1 + y - 2 * x)) +
        ((1 - α) * (-4 * binEntropy₂ (sawinIndepArg x x) +
          2 * binEntropy₂ (sawinIndepArg x y)) -
          2 * α * binEntropy₂ (min (2 * x) (1 / 2)) +
          2 * binEntropy₂ x - binEntropy₂ y)) =
        -(1 - α) * (4 - 8 * c + 4 * y) * binEntropy₂ (sawinIndepArg x x) +
        (1 - α) * (2 - 8 * c + 4 * x + 2 * y) * binEntropy₂ (sawinIndepArg x y) +
        2 * (1 - α) * (c - x) * binEntropy₂ (sawinIndepArg y y) +
        (1 + y - 2 * x) * (2 * binEntropy₂ x -
          2 * α * binEntropy₂ (min (2 * x) (1 / 2)) - binEntropy₂ y) := by
      field_simp [hD_pos.ne']; ring
    have t1 : -(1 - α) * (4 - 8 * c + 4 * y) * binEntropy₂ (sawinIndepArg x x) ≤
        -(1 - αHi) * (4 - 8 * cHi + 4 * y0.toReal) *
          ((1 - u) * h11_0.toReal + u * h11_1.toReal) := by
      have hm1 := mul_le_mul_of_nonneg_left h11_sec (mul_nonneg h1mαHi_nn h48_pos)
      have hcoef : (1 - αHi) * (4 - 8 * cHi + 4 * y0.toReal) ≤ (1 - α) * (4 - 8 * c + 4 * y) :=
        mul_le_mul h1mα_ge (by linarith only [hc_le_Hi, hyl]) h48_pos h1mα_nn
      have hm2 := mul_le_mul_of_nonneg_right hcoef (hh11_nn.trans h11_sec)
      linarith only [hm1, hm2]
    have t3 : 2 * (1 - α) * (c - x) * binEntropy₂ (sawinIndepArg y y) ≤
        2 * (1 - αLo) * (cHi - x) * h22_hi.toReal := by
      have h22_nn : 0 ≤ binEntropy₂ (sawinIndepArg y y) :=
        binEntropy₂_nonneg (hs22_0.trans hs22_lo) (hs22_hi.trans hs22_1)
      have hcHi_sub_nn : 0 ≤ cHi - x := by linarith only [hc_le_Hi, hcx_nn]
      have hm1 := mul_le_mul_of_nonneg_left hh22_hi
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1mα_nn) hcx_nn)
      have hcoef : (1 - α) * (c - x) ≤ (1 - αLo) * (cHi - x) :=
        mul_le_mul h1mα_le (by linarith only [hc_le_Hi]) hcx_nn h1mαLo_nn
      have hm2 := mul_le_mul_of_nonneg_right (by linarith only [hcoef]) h22_nn
      have hm1' : 2 * (1 - α) * (c - x) * binEntropy₂ (sawinIndepArg y y) ≤
          2 * (1 - α) * (c - x) * h22_hi.toReal := by
        simpa only [mul_assoc] using hm1
      have hm2' : 2 * (1 - α) * (c - x) * h22_hi.toReal ≤
          2 * (1 - αLo) * (cHi - x) * h22_hi.toReal := by
        have hhh := mul_le_mul_of_nonneg_right (by linarith only [hcoef] :
          2 * (1 - α) * (c - x) ≤ 2 * (1 - αLo) * (cHi - x)) (h22_nn.trans hh22_hi)
        exact hhh
      linarith only [hm1', hm2', hcHi_sub_nn]
    have t4a : (1 + y - 2 * x) * (2 * binEntropy₂ x) ≤
        (1 + y1.toReal - 2 * x) * (2 * ((1 - u) * tx.1.toReal + u * tx.2.toReal)) := by
      have hm1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ha1_tan (by norm_num : (0 : ℝ) ≤ 2)) hD_pos.le
      have hm2 := mul_le_mul_of_nonneg_right
        (by linarith only [hyr] : 1 + y - 2 * x ≤ 1 + y1.toReal - 2 * x)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hha1_nn.trans ha1_tan))
      linarith only [hm1, hm2]
    have t4b : (1 + y0.toReal - 2 * x) * (2 * αLo *
          ((1 - u) * hd1_0.toReal + u * hd1_1.toReal) + ha2_0.toReal) ≤
        (1 + y - 2 * x) * (2 * α * binEntropy₂ (min (2 * x) (1 / 2)) + binEntropy₂ y) := by
      have hαLo_nn : 0 ≤ αLo := by dsimp [αLo]; norm_num
      have hterm_nn :
          0 ≤ 2 * αLo * ((1 - u) * hd1_0.toReal + u * hd1_1.toReal) + ha2_0.toReal :=
        add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hαLo_nn) hhd1_nn) hha2_nn
      have hm1 := mul_le_mul_of_nonneg_right
        (by linarith only [hyl] : 1 + y0.toReal - 2 * x ≤ 1 + y - 2 * x) hterm_nn
      have hhd1_term : αLo * ((1 - u) * hd1_0.toReal + u * hd1_1.toReal) ≤
          α * binEntropy₂ (min (2 * x) (1 / 2)) :=
        mul_le_mul hαLo_le hd1_sec hhd1_nn (hαLo_nn.trans hαLo_le)
      have hm2 : (1 + y - 2 * x) * (2 * αLo * ((1 - u) * hd1_0.toReal + u * hd1_1.toReal) +
            ha2_0.toReal) ≤
          (1 + y - 2 * x) * (2 * α * binEntropy₂ (min (2 * x) (1 / 2)) + binEntropy₂ y) :=
        mul_le_mul_of_nonneg_left (by linarith only [hhd1_term, ha2_mono]) hD_pos.le
      exact hm1.trans hm2
    have hP_exp : P u = -(1 - αHi) * (4 - 8 * cHi + 4 * y0.toReal) *
          ((1 - u) * h11_0.toReal + u * h11_1.toReal) +
        ((1 - αHi) * ((2 - 8 * cLo + 4 * x + 2 * y1.toReal) * h12_lo.toReal) + c12_err.toReal) +
        2 * (1 - αLo) * (cHi - x) * h22_hi.toReal +
        ((1 + y1.toReal - 2 * x) * (2 * ((1 - u) * tx.1.toReal + u * tx.2.toReal)) -
          (1 + y0.toReal - 2 * x) * (2 * αLo *
            ((1 - u) * hd1_0.toReal + u * hd1_1.toReal) + ha2_0.toReal)) := by
      dsimp [P]; rw [hx_eq]
    have ht4_id : (1 + y - 2 * x) * (2 * binEntropy₂ x -
          2 * α * binEntropy₂ (min (2 * x) (1 / 2)) - binEntropy₂ y) =
        (1 + y - 2 * x) * (2 * binEntropy₂ x) -
          (1 + y - 2 * x) * (2 * α * binEntropy₂ (min (2 * x) (1 / 2)) + binEntropy₂ y) := by
      ring
    have hmul_le : (1 + y - 2 * x) * (2 * ((1 - α) *
          (4 * binEntropy₂ (sawinIndepArg x x) - 4 * binEntropy₂ (sawinIndepArg x y) +
            binEntropy₂ (sawinIndepArg y y))) * ((c - x) / (1 + y - 2 * x)) +
        ((1 - α) * (-4 * binEntropy₂ (sawinIndepArg x x) +
          2 * binEntropy₂ (sawinIndepArg x y)) -
          2 * α * binEntropy₂ (min (2 * x) (1 / 2)) +
          2 * binEntropy₂ x - binEntropy₂ y)) ≤ P u := by
      rw [hid, ht4_id, hP_exp]
      exact add_le_add (add_le_add (add_le_add t1 hc12_bnd) t3) (sub_le_sub t4a t4b)
    exact nonpos_of_mul_nonpos_right (hmul_le.trans hP_nonpos) hD_pos

private def f3CertL : BoxCert :=
  (.splitX (qf 1 16) (.splitX (qf 1 32) (.splitX (qf 1 64) (.splitX (qf 1 128) (.splitX (qf 1 256)
  (.splitX (qf 1 512) (.splitY (qf 51 200) (.splitY (qf 53 400) (.splitY (qf 57 800) (.splitY
  (qf 13 320) (.splitY (qf 81 3200) (.splitY (qf 113 6400) (.splitY (qf 177 12800) (.leaf 3)
  (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.splitY (qf 51 200)
  (.splitY (qf 53 400) (.splitY (qf 57 800) (.splitY (qf 13 320) (.splitY (qf 81 3200) (.splitY
  (qf 113 6400) (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)))
  (.splitY (qf 51 200) (.splitY (qf 53 400) (.splitY (qf 57 800) (.splitY (qf 13 320) (.splitY
  (qf 81 3200) (.splitY (qf 113 6400) (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))
  (.leaf 3)) (.leaf 3))) (.splitY (qf 51 200) (.splitY (qf 53 400) (.splitY (qf 57 800) (.splitY
  (qf 13 320) (.splitY (qf 81 3200) (.splitY (qf 113 6400) (.leaf 3) (.leaf 3)) (.leaf 3))
  (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))) (.splitY (qf 51 200) (.splitY (qf 53 400) (.splitY
  (qf 57 800) (.splitY (qf 13 320) (.splitY (qf 81 3200) (.splitX (qf 3 128)
  (.splitY (qf 113 6400) (.leaf 3) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3)) (.leaf 3))
  (.leaf 3))) (.splitY
  (qf 51 200) (.splitY (qf 53 400) (.splitY (qf 57 800) (.splitY (qf 13 320) (.splitX (qf 3 64)
  (.splitY (qf 81 3200) .triv (.leaf 3)) .triv) (.leaf 3)) (.leaf 3)) (.splitY (qf 31 160)
  (.leaf 3) (.leaf 3))) (.splitY (qf 151 400) (.leaf 3) (.leaf 3)))) (.splitY (qf 51 200)
  (.splitY (qf 53 400) (.splitY (qf 57 800) (.splitX (qf 3 32) (.splitY (qf 13 320) .triv
  (.leaf 3)) .triv) (.splitX (qf 3 32) (.leaf 3) (.leaf 3))) (.splitY (qf 31 160) (.splitX
  (qf 3 32) (.leaf 3) (.leaf 3)) (.leaf 3))) (.splitY (qf 151 400) (.splitY (qf 253 800)
  (.leaf 3) (.leaf 3)) (.leaf 3))))

private def f3CertR : BoxCert :=
  (.splitY (qf 51 200) (.splitY (qf 53 400) (.splitX (qf 3 16) (.splitY (qf 57 800) .triv
  (.leaf 5)) .triv) (.splitX (qf 3 16) (.splitY (qf 31 160) (.splitX (qf 5 32) (.leaf 3)
  (.leaf 3)) (.splitX (qf 5 32) (.leaf 3) (.leaf 3))) (.splitY (qf 31 160) (.splitX (qf 7 32)
  (.leaf 3) .triv) (.splitX (qf 7 32) (.leaf 3) (.leaf 3))))) (.splitY (qf 151 400) (.splitX
  (qf 3 16) (.splitY (qf 253 800) (.splitX (qf 5 32) (.leaf 3) (.leaf 3)) (.leaf 3)) (.splitY
  (qf 253 800) (.splitX (qf 7 32) (.leaf 3) (.leaf 3)) (.splitX (qf 7 32) (.leaf 3) (.leaf 3))))
  (.splitX (qf 3 16) (.leaf 3) (.splitY (qf 351 800) (.splitX (qf 7 32) (.leaf 3) (.leaf 3))
  (.leaf 3)))))

private def f3LeafOkRange (x0 x1 y0 y1 : QVal) (n : ℕ) : Bool :=
  f3SlopeOkRange x0 x1 y0 y1 n &&
  sawinBiQuadOkRangeSlack qαLoOpt qαHiOpt (qf 1 1000000) false 2
    (qSub qOne (qMul qTwo qc₀) |> fun b ↦ qAdd b y0)
    (qSub qOne (qMul qTwo qc₀) |> fun b ↦ qAdd b y1) (qSub qc₀ x0) (qSub qc₀ x1) x0 x1 y0 y1 n

private lemma f3CertLRange_triv_ok :
    checkBoxCert f3LeafOkRange (fun x0 _ _ y1 ↦ qLe y1 x0)
      qZero (qf 1 8) qCent qHalf f3CertL = true := by
  decide

private lemma f3CertRRange_ok :
    checkBoxCert f3LeafOkRange (fun x0 _ _ y1 ↦ qLe y1 x0)
      (qf 1 8) qQuarter qCent qHalf f3CertR = true := by
  decide

private lemma quad_ge_min_of_slope_nonpos_range {A B C R x : ℝ}
    (h : 2 * A * R + B ≤ 0) (hx0 : 0 ≤ x) (hxR : x ≤ R) :
    min C (A * R ^ 2 + B * R + C) ≤ A * x ^ 2 + B * x + C := by
  rcases le_or_gt A 0 with hA | hA
  · simpa using concave_quad_ge_min_local hA hx0 hxR (B := B) (C := C)
  · have hid : (A * x ^ 2 + B * x + C) - (A * R ^ 2 + B * R + C) =
        (R - x) * (-(A * (x + R) + B)) := by ring
    have h1 : A * (x + R) + B ≤ 2 * A * R + B := by nlinarith
    exact (min_le_right _ _).trans (by nlinarith [sub_nonneg.2 hxR])

/-- Uniform **Family 3** (`p₁ = 1 - 2 * p₃, p₂ = p₃`) verification for any `(α, c)` in the
certified box `[0.0356068, 0.0356072] × [0.3823455, 0.38234554]` with a zero-value/zero-slope
point `u₀ ∈ [0.617, 0.75]`. -/
theorem family3_nonneg_of_range {α c u0 : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (hu0_mem : u0 ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4))
    (hk0 : (1 - α) * (1 - c) ^ 2 * binEntropy₂ (u0 ^ 2) + α * (u0 * (2 - 2 * c - u0)) -
      (1 - c) * (u0 * binEntropy₂ u0) = 0)
    (hk1 : (1 - α) * (1 - c) ^ 2 *
        (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        α * (2 - 2 * c - 2 * u0) -
        (1 - c) * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2)) = 0) :
    ∀ a₁ a₂ p₃ : ℝ, 0 ≤ a₁ → a₁ ≤ 1 / 4 → a₁ ≤ a₂ → a₂ ≤ 1 / 2 →
      0 ≤ p₃ → p₃ ≤ 1 / 2 → (1 - 2 * p₃) * a₁ + p₃ * a₂ + p₃ ≤ c →
      0 ≤ threePointSawinGap α a₁ a₂ (1 - 2 * p₃) p₃ p₃ := by
  intro a₁ a₂ p₃ ha₁0 ha₁4 ha₁₂ ha₂ hp₃0 hp₃2 hexp
  rcases le_or_gt a₂ (1 / 100) with ha₂_sm | ha₂_ge
  · exact f3_small_a2_range_nonneg hα hc_mem ha₁0 ha₁₂ ha₂_sm hp₃0 hp₃2 hexp
  rcases eq_or_lt_of_le ha₁₂ with rfl | ha₁_lt_a₂
  · have hp₁_nn : 0 ≤ 1 - 2 * p₃ := by linarith
    have hf1 := family1_nonneg_of_zero_slope hα hc_mem hu0_mem hk0 hk1
      a₁ p₃ ha₁0 (ha₁4.trans (by norm_num)) hp₃0 hp₃2 (by linarith)
    rw [threePointSawinGap_def]; dsimp only
    rw [min_self, sub_self, max_self, zero_mul, add_zero, sawinIndepArg_def,
      show a₁ + a₁ - a₁ * a₁ = 2 * a₁ - a₁ ^ 2 by ring]
    linarith [show (1 - α) * ((1 - 2 * p₃) ^ 2 * binEntropy₂ (2 * a₁ - a₁ ^ 2) +
          2 * (1 - 2 * p₃) * p₃ * binEntropy₂ (2 * a₁ - a₁ ^ 2) +
          p₃ ^ 2 * binEntropy₂ (2 * a₁ - a₁ ^ 2)) +
        α * ((1 - 2 * p₃) * binEntropy₂ (min (2 * a₁) (1 / 2))) -
        ((1 - 2 * p₃) * binEntropy₂ a₁ + p₃ * binEntropy₂ a₁) =
        (1 - α) * (1 - p₃) ^ 2 * binEntropy₂ (2 * a₁ - a₁ ^ 2) +
          α * (1 - 2 * p₃) * binEntropy₂ (min (2 * a₁) (1 / 2)) -
          (1 - p₃) * binEntropy₂ a₁ by ring]
  have hD_pos : 0 < 1 + a₂ - 2 * a₁ := by linarith
  set T := (c - a₁) / (1 + a₂ - 2 * a₁)
  have hp₃_T : p₃ ≤ T := by rw [le_div_iff₀ hD_pos]; linarith
  have hQ0 : 0 ≤ threePointSawinGap α a₁ a₂ 1 0 0 := by
    have h := family1_nonneg_of_zero_slope hα hc_mem hu0_mem hk0 hk1
      a₁ 0 ha₁0 (ha₁4.trans (by norm_num)) le_rfl (by norm_num) (by linarith [hc_mem.1])
    rw [threePointSawinGap_def]; dsimp only
    rw [mul_zero, min_eq_left (by norm_num : (1 : ℝ) ≤ 1 - 2 * 0),
      max_eq_left (by norm_num : (1 : ℝ) - 2 * 0 - 1 ≤ 0),
      sawinIndepArg_def, show a₁ + a₁ - a₁ * a₁ = 2 * a₁ - a₁ ^ 2 by ring]
    linarith [show (1 - α) * (1 ^ 2 * binEntropy₂ (2 * a₁ - a₁ ^ 2) +
          2 * 1 * 0 * binEntropy₂ (sawinIndepArg a₁ a₂) +
          0 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
        α * (1 * binEntropy₂ (min (2 * a₁) (1 / 2)) +
          0 * binEntropy₂ (min (2 * a₂) (1 / 2))) -
        (1 * binEntropy₂ a₁ + 0 * binEntropy₂ a₂) =
        (1 - α) * (1 - (0 : ℝ)) ^ 2 * binEntropy₂ (2 * a₁ - a₁ ^ 2) +
          α * (1 - 2 * 0) * binEntropy₂ (min (2 * a₁) (1 / 2)) -
          (1 - 0) * binEntropy₂ a₁ by ring]
  obtain ⟨x0, x1, y0, y1, n, hx0_nn, hx1_q, hxlt, hy0_nn, hy1_h, hylt, hxl, hxr, hyl, hyr, hn⟩ :
      ∃ x0 x1 y0 y1 : QVal, ∃ n : ℕ,
      0 ≤ x0.toReal ∧ x1.toReal ≤ 1 / 4 ∧ x0.toReal < x1.toReal ∧
      0 ≤ y0.toReal ∧ y1.toReal ≤ 1 / 2 ∧ y0.toReal < y1.toReal ∧
      x0.toReal ≤ a₁ ∧ a₁ ≤ x1.toReal ∧ y0.toReal ≤ a₂ ∧ a₂ ≤ y1.toReal ∧
      f3LeafOkRange x0 x1 y0 y1 n = true := by
    rcases le_total a₁ (1 / 8) with ha₁8 | ha₁8
    · obtain ⟨x0, x1, y0, y1, hx0_ge, hx1_le, hxlt, hy0_ge, hy1_le, hylt, hxl, hxr, hyl, hyr,
          hres⟩ :=
        checkBoxCert_sound f3CertL f3CertLRange_triv_ok (by simpa [qZero_real] using ha₁0)
          (by simpa [qf_toReal] using ha₁8) (by simpa [qCent_real] using ha₂_ge.le)
          (by simpa [qHalf_real] using ha₂)
      rcases hres with htriv | ⟨n, hn⟩
      · exact absurd (qLe_sound htriv) (by linarith)
      · exact ⟨x0, x1, y0, y1, n, le_trans (by simp [qZero_real]) hx0_ge,
          hx1_le.trans (by norm_num [qf_toReal]), hxlt,
          le_trans (by norm_num [qCent_real]) hy0_ge, hy1_le.trans (by simp [qHalf_real]), hylt,
          hxl, hxr, hyl, hyr, hn⟩
    · obtain ⟨x0, x1, y0, y1, hx0_ge, hx1_le, hxlt, hy0_ge, hy1_le, hylt, hxl, hxr, hyl, hyr,
          hres⟩ :=
        checkBoxCert_sound f3CertR f3CertRRange_ok (by simpa [qf_toReal] using ha₁8)
          (by simpa [qQuarter_real] using ha₁4) (by simpa [qCent_real] using ha₂_ge.le)
          (by simpa [qHalf_real] using ha₂)
      rcases hres with htriv | ⟨n, hn⟩
      · exact absurd (qLe_sound htriv) (by linarith)
      · exact ⟨x0, x1, y0, y1, n, le_trans (by norm_num [qf_toReal]) hx0_ge,
          hx1_le.trans (by simp [qQuarter_real]), hxlt,
          le_trans (by norm_num [qCent_real]) hy0_ge, hy1_le.trans (by simp [qHalf_real]), hylt,
          hxl, hxr, hyl, hyr, hn⟩
  dsimp [f3LeafOkRange] at hn; rw [Bool.and_eq_true] at hn
  rcases hn with ⟨hslope, hbi⟩
  have hsl := f3SlopeOkRange_sound hslope hx0_nn hxlt hx1_q hy0_nn hylt hy1_h hxl hxr hyl hyr
    hα hc_mem
  dsimp only at hsl
  have hp1_eq : 1 - 2 * T = (1 - 2 * c + a₂) / (1 + a₂ - 2 * a₁) := by
    dsimp [T]; field_simp [hD_pos.ne']; ring
  have hp1_nn_top : 0 ≤ 1 - 2 * (c₀ : ℝ) + a₂ := by
    rw [c₀_eq]; norm_num; linarith [ha₁0.trans ha₁₂]
  have hu_eq : (1 - (a₂ - y0.toReal) / (y1.toReal - y0.toReal)) *
        (qAdd (qSub qOne (qMul qTwo qc₀)) y0).toReal +
      ((a₂ - y0.toReal) / (y1.toReal - y0.toReal)) *
        (qAdd (qSub qOne (qMul qTwo qc₀)) y1).toReal = 1 - 2 * (c₀ : ℝ) + a₂ := by
    simp only [qAdd_toReal, qSub_toReal, qMul_toReal, qOne_real, qTwo_real, qc₀_real]
    field_simp [(sub_pos.2 hylt).ne']; ring
  have hv_eq : (1 - (a₁ - x0.toReal) / (x1.toReal - x0.toReal)) * (qSub qc₀ x0).toReal +
      ((a₁ - x0.toReal) / (x1.toReal - x0.toReal)) * (qSub qc₀ x1).toReal = (c₀ : ℝ) - a₁ := by
    simp only [qSub_toReal, qc₀_real]; field_simp [(sub_pos.2 hxlt).ne']; ring
  have hbi_r := sawinBiQuadOkRangeSlack_sound (α := α) hbi hx0_nn hxlt hx1_q hy0_nn hylt hy1_h
    hxl hxr hyl hyr (by rw [hu_eq]; exact hp1_nn_top)
    (by rw [hv_eq]; rw [c₀_eq]; norm_num; linarith only [ha₁0, ha₁4])
    (by rw [qαLoOpt_real]; norm_num) (by rw [qαHiOpt_real]; norm_num)
    (by rw [qαLoOpt_real]; exact hα.1) (by rw [qαHiOpt_real]; exact hα.2)
  dsimp only at hbi_r
  rw [hu_eq, hv_eq, show (1 - 2 * (c₀ : ℝ) + a₂) + ((2 : ℕ) : ℝ) * ((c₀ : ℝ) - a₁) =
      1 + a₂ - 2 * a₁ by norm_num; ring,
    show (qf 1 1000000).toReal = 1 / 1000000 by norm_num [qf_toReal]] at hbi_r
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero] at hbi_r
  have hQT : 0 ≤ threePointSawinGap α a₁ a₂ (1 - 2 * T) T T := by
    set p1₀ := 1 - 2 * (c₀ : ℝ) + a₂; set p2₀ := (c₀ : ℝ) - a₁
    set p1 := 1 - 2 * c + a₂; set p2 := c - a₁; set δ := c - (c₀ : ℝ)
    have hδ_nn : 0 ≤ δ := by dsimp [δ]; rw [c₀_eq]; linarith only [hc_mem.1]
    have hδ_hi : δ ≤ 4 / 100000000 := by dsimp [δ]; rw [c₀_eq]; linarith only [hc_mem.2]
    have hp1_nn : 0 ≤ p1 := by dsimp [p1]; linarith only [hc_mem.2, ha₂_ge]
    have hp1_le : p1 + p1₀ ≤ 2 := by dsimp [p1, p1₀]; rw [c₀_eq]; linarith only [hc_mem.1, ha₂]
    have hp2₀_le : 2 * p2₀ ≤ 1 := by dsimp [p2₀]; rw [c₀_eq]; linarith only [ha₁0]
    have ha₁_mem : a₁ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₁0, ha₁4.trans (by norm_num)⟩
    have ha₂_mem : a₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨ha₁0.trans ha₁_lt_a₂.le, ha₂.trans (by norm_num)⟩
    have hh11_nn : 0 ≤ binEntropy₂ (sawinIndepArg a₁ a₁) :=
      binEntropy₂_nonneg (sawinIndepArg_mem_Icc ha₁_mem ha₁_mem).1
        (sawinIndepArg_mem_Icc ha₁_mem ha₁_mem).2
    have hh11_le : binEntropy₂ (sawinIndepArg a₁ a₁) ≤ 1 := binEntropy₂_le_one _
    have hh12_nn : 0 ≤ binEntropy₂ (sawinIndepArg a₁ a₂) :=
      binEntropy₂_nonneg (sawinIndepArg_mem_Icc ha₁_mem ha₂_mem).1
        (sawinIndepArg_mem_Icc ha₁_mem ha₂_mem).2
    have hh12_le : binEntropy₂ (sawinIndepArg a₁ a₂) ≤ 1 := binEntropy₂_le_one _
    have hh22_nn : 0 ≤ binEntropy₂ (sawinIndepArg a₂ a₂) :=
      binEntropy₂_nonneg (sawinIndepArg_mem_Icc ha₂_mem ha₂_mem).1
        (sawinIndepArg_mem_Icc ha₂_mem ha₂_mem).2
    have hhd1_nn : 0 ≤ binEntropy₂ (min (2 * a₁) (1 / 2)) :=
      binEntropy₂_nonneg (le_min (by linarith only [ha₁0]) (by norm_num))
        ((min_le_right _ _).trans (by norm_num))
    have hhd1_le : binEntropy₂ (min (2 * a₁) (1 / 2)) ≤ 1 := binEntropy₂_le_one _
    have hha1_nn : 0 ≤ binEntropy₂ a₁ := binEntropy₂_nonneg ha₁_mem.1 ha₁_mem.2
    have hha2_le : binEntropy₂ a₂ ≤ 1 := binEntropy₂_le_one _
    have h1mα_nn : 0 ≤ 1 - α := by linarith only [hα.2]
    have h1mα_le : 1 - α ≤ 1 := by linarith only [hα.1]
    have hα_nn : 0 ≤ α := by linarith only [hα.1]
    have hα_le : α ≤ 1 := by linarith only [hα.2]
    have hD_le : 1 + a₂ - 2 * a₁ ≤ 3 / 2 := by linarith only [ha₁0, ha₂]
    have ht1 : -4 * δ ≤ (1 - α) * (p1 ^ 2 - p1₀ ^ 2) * binEntropy₂ (sawinIndepArg a₁ a₁) := by
      have hb : (1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁) ≤ 1 :=
        (mul_le_mul h1mα_le hh11_le hh11_nn (by norm_num)).trans_eq (mul_one 1)
      have h1 : (p1 + p1₀) * ((1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁)) ≤ 2 :=
        (mul_le_mul hp1_le hb (mul_nonneg h1mα_nn hh11_nn) (by norm_num)).trans_eq (mul_one 2)
      have h2 : 2 * ((p1 + p1₀) * ((1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁))) * δ ≤ 4 * δ := by
        nlinarith only [h1, hδ_nn]
      have hrew : (1 - α) * (p1 ^ 2 - p1₀ ^ 2) * binEntropy₂ (sawinIndepArg a₁ a₁) =
          -(2 * ((p1 + p1₀) * ((1 - α) * binEntropy₂ (sawinIndepArg a₁ a₁))) * δ) := by
        dsimp [p1, p1₀, δ]; ring
      rw [hrew]; linarith only [h2]
    have ht2 : -2 * δ ≤ (1 - α) * (2 * p1 * p2 - 2 * p1₀ * p2₀) *
        binEntropy₂ (sawinIndepArg a₁ a₂) := by
      have hp_eq : 2 * p1 * p2 - 2 * p1₀ * p2₀ = 2 * δ * (p1 - 2 * p2₀) := by
        dsimp [p1, p1₀, p2, p2₀, δ]; ring
      rw [hp_eq]
      have hsub : -2 * δ ≤ 2 * δ * (p1 - 2 * p2₀) := by nlinarith only [hδ_nn, hp1_nn, hp2₀_le]
      have hb : (1 - α) * binEntropy₂ (sawinIndepArg a₁ a₂) ≤ 1 :=
        (mul_le_mul h1mα_le hh12_le hh12_nn (by norm_num)).trans_eq (mul_one 1)
      nlinarith only [hsub, hb, mul_nonneg h1mα_nn hh12_nn, hδ_nn]
    have ht3 : 0 ≤ (1 - α) * (p2 ^ 2 - p2₀ ^ 2) * binEntropy₂ (sawinIndepArg a₂ a₂) := by
      have hp_eq : p2 ^ 2 - p2₀ ^ 2 = δ * (p2 + p2₀) := by dsimp [p2, p2₀, δ]; ring
      rw [hp_eq]
      have hp2_nn : 0 ≤ p2 + p2₀ := by
        dsimp [p2, p2₀]; rw [c₀_eq]; linarith only [hc_mem.1, ha₁4]
      exact mul_nonneg (mul_nonneg h1mα_nn (mul_nonneg hδ_nn hp2_nn)) hh22_nn
    have htd : -3 * δ ≤ α * (1 + a₂ - 2 * a₁) *
        ((p1 - p1₀) * binEntropy₂ (min (2 * a₁) (1 / 2))) := by
      have hp_eq : p1 - p1₀ = -2 * δ := by dsimp [p1, p1₀, δ]; ring
      rw [hp_eq]
      have hαD_nn : 0 ≤ α * (1 + a₂ - 2 * a₁) := mul_nonneg hα_nn hD_pos.le
      have hαD_le : α * (1 + a₂ - 2 * a₁) ≤ 3 / 2 := by
        nlinarith only [hα_nn, hα_le, hD_pos.le, hD_le]
      have hb : α * (1 + a₂ - 2 * a₁) * binEntropy₂ (min (2 * a₁) (1 / 2)) ≤ 3 / 2 := by
        nlinarith only [hαD_nn, hαD_le, hhd1_nn, hhd1_le]
      nlinarith only [hδ_nn, hb, hαD_nn, hhd1_nn]
    have hta : -2 * δ ≤ -(1 + a₂ - 2 * a₁) * ((p1 - p1₀) * binEntropy₂ a₁ +
        (p2 - p2₀) * binEntropy₂ a₂) := by
      have h1 : (1 + a₂ - 2 * a₁) * (binEntropy₂ a₂ - 2 * binEntropy₂ a₁) ≤ 3 / 2 := by
        nlinarith only [hD_pos.le, hD_le, hha1_nn, hha2_le]
      have h2 : (1 + a₂ - 2 * a₁) * (binEntropy₂ a₂ - 2 * binEntropy₂ a₁) * δ ≤ 2 * δ := by
        nlinarith only [h1, hδ_nn]
      have hrew : -(1 + a₂ - 2 * a₁) * ((p1 - p1₀) * binEntropy₂ a₁ +
            (p2 - p2₀) * binEntropy₂ a₂) =
          -((1 + a₂ - 2 * a₁) * (binEntropy₂ a₂ - 2 * binEntropy₂ a₁) * δ) := by
        dsimp [p1, p1₀, p2, p2₀, δ]; ring
      rw [hrew]; linarith only [h2]
    have hdiff_id :
        ((1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
            2 * p1 * p2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
            p2 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
          α * (1 + a₂ - 2 * a₁) * (p1 * binEntropy₂ (min (2 * a₁) (1 / 2))) -
          (1 + a₂ - 2 * a₁) * (p1 * binEntropy₂ a₁ + p2 * binEntropy₂ a₂)) -
        ((1 - α) * (p1₀ ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
            2 * p1₀ * p2₀ * binEntropy₂ (sawinIndepArg a₁ a₂) +
            p2₀ ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
          α * (1 + a₂ - 2 * a₁) * (p1₀ * binEntropy₂ (min (2 * a₁) (1 / 2))) -
          (1 + a₂ - 2 * a₁) * (p1₀ * binEntropy₂ a₁ + p2₀ * binEntropy₂ a₂)) =
        (1 - α) * (p1 ^ 2 - p1₀ ^ 2) * binEntropy₂ (sawinIndepArg a₁ a₁) +
        (1 - α) * (2 * p1 * p2 - 2 * p1₀ * p2₀) * binEntropy₂ (sawinIndepArg a₁ a₂) +
        (1 - α) * (p2 ^ 2 - p2₀ ^ 2) * binEntropy₂ (sawinIndepArg a₂ a₂) +
        α * (1 + a₂ - 2 * a₁) * ((p1 - p1₀) * binEntropy₂ (min (2 * a₁) (1 / 2))) -
        (1 + a₂ - 2 * a₁) * ((p1 - p1₀) * binEntropy₂ a₁ + (p2 - p2₀) * binEntropy₂ a₂) := by
      ring
    have hEc_nn : 0 ≤ (1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
          2 * p1 * p2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
          p2 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
        α * (1 + a₂ - 2 * a₁) * (p1 * binEntropy₂ (min (2 * a₁) (1 / 2))) -
        (1 + a₂ - 2 * a₁) * (p1 * binEntropy₂ a₁ + p2 * binEntropy₂ a₂) := by
      linarith only [hbi_r, hdiff_id, ht1, ht2, ht3, htd, hta, hδ_hi]
    have hgap_sc : (1 + a₂ - 2 * a₁) ^ 2 * threePointSawinGap α a₁ a₂ (1 - 2 * T) T T =
        (1 - α) * (p1 ^ 2 * binEntropy₂ (sawinIndepArg a₁ a₁) +
          2 * p1 * p2 * binEntropy₂ (sawinIndepArg a₁ a₂) +
          p2 ^ 2 * binEntropy₂ (sawinIndepArg a₂ a₂)) +
        α * (1 + a₂ - 2 * a₁) * (p1 * binEntropy₂ (min (2 * a₁) (1 / 2))) -
        (1 + a₂ - 2 * a₁) * (p1 * binEntropy₂ a₁ + p2 * binEntropy₂ a₂) := by
      rw [threePointSawinGap_def]; dsimp only
      rw [min_self, sub_self, max_self, zero_mul, add_zero, hp1_eq]
      dsimp [T, p1, p2]; field_simp [hD_pos.ne']
    rw [← hgap_sc] at hEc_nn
    exact nonneg_of_mul_nonneg_right hEc_nn (sq_pos_of_pos hD_pos)
  set H₁₁ := binEntropy₂ (sawinIndepArg a₁ a₁)
  set H₁₂ := binEntropy₂ (sawinIndepArg a₁ a₂)
  set H₂₂ := binEntropy₂ (sawinIndepArg a₂ a₂)
  set HD₁ := binEntropy₂ (min (2 * a₁) (1 / 2))
  set HA₁ := binEntropy₂ a₁; set HA₂ := binEntropy₂ a₂
  set A := (1 - α) * (4 * H₁₁ - 4 * H₁₂ + H₂₂)
  set B := (1 - α) * (-4 * H₁₁ + 2 * H₁₂) - 2 * α * HD₁ + 2 * HA₁ - HA₂
  set C := (1 - α) * H₁₁ + α * HD₁ - HA₁
  have hQ_eq : ∀ q : ℝ, threePointSawinGap α a₁ a₂ (1 - 2 * q) q q =
      A * q ^ 2 + B * q + C := fun q ↦ by
    rw [threePointSawinGap_def]; dsimp only
    rw [min_self, sub_self, max_self, zero_mul, add_zero]
    dsimp [A, B, C, H₁₁, H₁₂, H₂₂, HD₁, HA₁, HA₂]; ring
  have hmin := quad_ge_min_of_slope_nonpos_range hsl hp₃0 hp₃_T (C := C)
  rw [← hQ_eq p₃, ← hQ_eq T, ← show threePointSawinGap α a₁ a₂ 1 0 0 = C by
    simpa using hQ_eq 0] at hmin
  exact (le_min hQ0 hQT).trans hmin

/-- Certified `ThreePointSawinBound α c` for any `(α, c)` in the optimal box
`[0.0356068, 0.0356072] × [0.3823455, 0.38234554]` possessing a zero-value/zero-slope point
`u₀ ∈ [0.617, 0.75]` (`subsec:ver_support3`, applied at `(alphaOpt b₂, cOfRoot b₂)`). -/
theorem threePointSawinBound_of_zero_slope {α c u0 : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hc_mem : c ∈ Set.Icc (3823455 / 10000000 : ℝ) (38234554 / 100000000))
    (hu0_mem : u0 ∈ Set.Icc (617 / 1000 : ℝ) (3 / 4))
    (hk0 : (1 - α) * (1 - c) ^ 2 * binEntropy₂ (u0 ^ 2) + α * (u0 * (2 - 2 * c - u0)) -
      (1 - c) * (u0 * binEntropy₂ u0) = 0)
    (hk1 : (1 - α) * (1 - c) ^ 2 *
        (2 * u0 * ((Real.log (1 - u0 ^ 2) - Real.log (u0 ^ 2)) / Real.log 2)) +
        α * (2 - 2 * c - 2 * u0) -
        (1 - c) * (binEntropy₂ u0 + u0 * ((Real.log (1 - u0) - Real.log u0) / Real.log 2)) = 0) :
    ThreePointSawinBound α c := by
  intro a₁ a₂ p₁ p₂ p₃ ha₁ ha₁4 ha₁₂ ha₂ hp₁ hp₂ hp₃ hsum hexp
  exact threePointSawinGap_nonneg_of_families_gen (by linarith [hα.2]) (by linarith [hc_mem.2])
    (family1_nonneg_of_zero_slope hα hc_mem hu0_mem hk0 hk1)
    (family2_nonneg_of_range hα hc_mem hu0_mem hk0 hk1)
    (family3_nonneg_of_range hα hc_mem hu0_mem hk0 hk1)
    ha₁ ha₁4 ha₁₂ ha₂ hp₁ hp₂ hp₃ hsum hexp

private lemma strict_cOpt_check :
    let h2c := (qEntBounds (qSub (qMul qTwo qcHiOpt) (qPow qcHiOpt 2)) 5).map Prod.fst
    let hc := (qEntBounds qcHiOpt 5).map Prod.snd
    (match h2c, hc with
     | some a, some b => qLt qZero (qSub (qAdd (qMul (qSub qOne qαHiOpt) a) qαLoOpt) b)
     | _, _ => false) = true := by decide

/-- Strict Sawin entropy inequality for constant random variables taking `c ∈ (0, cTarget]` for
any `α ∈ [0.0356068, 0.0356072]` and `cTarget ≤ 0.38234554`. -/
theorem strict_const_sawin_bound_of_range {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {α cTarget c : ℝ}
    (hα : α ∈ Set.Icc (356068 / 10000000 : ℝ) (356072 / 10000000))
    (hcTarget : cTarget ≤ 38234554 / 100000000)
    (hc₀ : 0 < c) (hc₁ : c ≤ cTarget)
    {p q r : Ω → ℝ} (hp : ∀ ω, p ω = c) (hq : ∀ ω, q ω = c) (hr : ∀ ω, r ω = c) :
    0 < sawinGap α P p q r := by
  have hc_hi : c ≤ 38234554 / 100000000 := hc₁.trans hcTarget
  have hc2 : c ≤ 1 / 2 := hc_hi.trans (by norm_num)
  have hc2' : c ≤ 2⁻¹ := by linarith
  have h1c : 0 ≤ 1 - c := by linarith
  have hgap_eq : sawinGap α P p q r =
      (1 - α) * binEntropy₂ (2 * c - c ^ 2) +
        α * binEntropy₂ (min (2 * c) (1 / 2)) - binEntropy₂ c := by
    rw [sawinGap_def]
    simp_rw [hp, hq, hr, sawinIndepArg_def, show c + c - c * c = 2 * c - c ^ 2 by ring,
      sawinDepArg_eq_min_of_le_half hc₀.le hc2 hc₀.le hc2, two_mul,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  rw [hgap_eq]
  have hα_pos : 0 < α := by linarith [hα.1]
  have h1mα : 0 < 1 - α := by linarith [hα.2]
  rcases le_or_gt c (1 / 4) with hc4 | hc4
  · have hlt1 : binEntropy₂ c < binEntropy₂ (2 * c - c ^ 2) :=
      binEntropy₂_strictMonoOn ⟨hc₀.le, hc2'⟩ ⟨by nlinarith, by nlinarith⟩ (by nlinarith)
    have hlt2 : binEntropy₂ c < binEntropy₂ (min (2 * c) (1 / 2)) :=
      binEntropy₂_strictMonoOn ⟨hc₀.le, hc2'⟩ ⟨le_min (by linarith) (by norm_num),
        (min_le_right _ _).trans (by norm_num)⟩ (lt_min (by linarith) (by linarith))
    nlinarith [mul_lt_mul_of_pos_left hlt1 h1mα, mul_lt_mul_of_pos_left hlt2 hα_pos]
  rcases le_or_gt c (38 / 100) with hc38 | hc38
  · have hmin : min (2 * c) (1 / 2 : ℝ) = 1 / 2 := min_eq_right (by linarith)
    have hlt2 : binEntropy₂ c < binEntropy₂ (min (2 * c) (1 / 2)) := by
      rw [hmin, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv, binEntropy₂_lt_one]
      linarith
    have hle1 : binEntropy₂ c ≤ binEntropy₂ (2 * c - c ^ 2) := by
      rcases le_or_gt (2 * c - c ^ 2) (2⁻¹ : ℝ) with hu2 | hu2
      · exact binEntropy₂_monoOn ⟨hc₀.le, hc2'⟩ ⟨by nlinarith, hu2⟩ (by nlinarith)
      · rw [← binEntropy₂_one_sub c]
        exact binEntropy₂_antiOn ⟨hu2.le, by nlinarith [sq_nonneg (1 - c)]⟩
          ⟨by linarith, by linarith⟩ (by nlinarith)
    nlinarith [mul_le_mul_of_nonneg_left hle1 h1mα.le, mul_lt_mul_of_pos_left hlt2 hα_pos]
  · have hmin : min (2 * c) (1 / 2 : ℝ) = 1 / 2 := min_eq_right (by linarith)
    rw [hmin, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, binEntropy₂_two_inv, mul_one]
    have hdec := strict_cOpt_check; dsimp only at hdec
    match h1 : qEntBounds (qSub (qMul qTwo qcHiOpt) (qPow qcHiOpt 2)) 5,
        h2 : qEntBounds qcHiOpt 5 with
    | some (a, _), some (_, b) =>
      rw [h1, h2] at hdec
      have ha := (qEntBounds_sound h1).2.1; have hb := (qEntBounds_sound h2).2.2
      simp only [qSub_toReal, qMul_toReal, qPow_toReal, qTwo_real, qcHiOpt_real] at ha hb
      have hqr := qLt_sound hdec
      rw [qZero_real, qSub_toReal, qAdd_toReal, qMul_toReal, qSub_toReal, qOne_real,
        qαHiOpt_real, qαLoOpt_real] at hqr
      dsimp only at hqr
      have ha_nn : 0 ≤ binEntropy₂ (2 * (38234554 / 100000000 : ℝ) -
          (38234554 / 100000000 : ℝ) ^ 2) :=
        binEntropy₂_nonneg (by norm_num) (by norm_num)
      have hα_term1 : (1 - (356072 / 10000000 : ℝ)) *
            binEntropy₂ (2 * (38234554 / 100000000 : ℝ) - (38234554 / 100000000 : ℝ) ^ 2) ≤
          (1 - α) * binEntropy₂ (2 * (38234554 / 100000000 : ℝ) -
            (38234554 / 100000000 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith [hα.2]) ha_nn
      have h_inc : binEntropy₂ c ≤ binEntropy₂ (38234554 / 100000000 : ℝ) :=
        binEntropy₂_monoOn ⟨hc₀.le, hc2'⟩ ⟨by norm_num, by norm_num⟩ hc_hi
      have h_dec : binEntropy₂ (2 * (38234554 / 100000000 : ℝ) -
            (38234554 / 100000000 : ℝ) ^ 2) ≤ binEntropy₂ (2 * c - c ^ 2) :=
        binEntropy₂_antiOn ⟨by nlinarith [show 0 ≤ (c - 1 / 2) ^ 2 by positivity],
            by nlinarith [sq_nonneg (1 - c)]⟩
          ⟨by norm_num, by norm_num⟩ (by nlinarith)
      linarith only [hqr, ha, hb, hα_term1, h_inc,
        mul_le_mul_of_nonneg_left h_dec h1mα.le, hα.1]
    | some _, none => rw [h1, h2] at hdec; simp at hdec
    | none, _ => rw [h1] at hdec; simp at hdec

end RangeVerification

end Papers.arxiv_2212_12500
