module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Eduardo Osorio Acevedo, Henry Mauricio
   Sánchez Sanabria, "Pointed Gromov-Hausdorff Topological Stability for non-compact metric
   spaces", arXiv:2204.06649, https://arxiv.org/abs/2204.06649. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_06649.CherryAndCircleExamples
public import Papers.arxiv_2204_06649.PointedC0GH

/-!
# Pinched-Circle Deformations and Non-Convergence of Conjugate Doubling Maps

This module formalizes the pinched-circle metric deformations `PinchedCircle n` converging to the
two-loop-plus-segment space `LimitPinchedCircle`, together with the proof that the conjugate circle
doubling maps `f_n = i_n ∘ g ∘ i_n⁻¹` fail to converge to any continuous self-map in either
compact `c0GHDist` or pointed `pointedC0GHEDist` from Section 4 (Example 3) of `arXiv:2204.06649v1`
(*Pointed Gromov-Hausdorff Topological Stability for non-compact metric spaces* by Henry Mauricio
Sánchez Sanabria and Luis Eduardo Osorio Acevedo) on canonical `Mathlib` and `PaperLib` carriers
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2204.06649».PinchedCircle`,
  `Papers.«arxiv-2204.06649».LimitPinchedCircle`,
  `Papers.«arxiv-2204.06649».pinchedCircleHomeomorph`,
  `Papers.«arxiv-2204.06649».pinchedDoublingMap`,
  `Papers.«arxiv-2204.06649».isPositivelyExpansive_pinchedDoublingMap`,
  `Papers.«arxiv-2204.06649».isUniformPositivelyExpansive_pinchedDoublingMap`,
  `Papers.«arxiv-2204.06649».hasShadowingProperty_pinchedDoublingMap`: pinched-circle embeddings of
  `UnitAddCircle` and their conjugate doubling dynamics.
- `Papers.«arxiv-2204.06649».tendsto_ghApproxDist_pinchedCircle`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_pinchedUpperPt`,
  `Papers.«arxiv-2204.06649».tendstoPointedGHApprox_pinchedLowerPt`: Gromov–Hausdorff convergence
  to `LimitPinchedCircle` and pointed convergence of both neck points to `limitBridgePt`.
- `Papers.«arxiv-2204.06649».not_tendsto_c0GHDist_pinchedDoublingMap`,
  `Papers.«arxiv-2204.06649».not_tendsto_c0GHDist_limitPinchedCircle`,
  `Papers.«arxiv-2204.06649».not_tendsto_pointedC0GHEDist_pinchedDoublingMap`: non-convergence of
  `pinchedDoublingMap n` in `c0GHDist` and `pointedC0GHEDist`.

## Source correspondence

- `pGHstable1.tex` (`arXiv:2204.06649v1`), Section 4:
  Example 3 (L1366–1376).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_06649

open Set Filter Function Metric Dynamics
open scoped Topology ENNReal

/-! ### Pinched circles and non-convergence of conjugate doubling maps -/

/-- Unit clamped linear ramp `max 0 (min 1 s)` on `ℝ`. -/
def barbellRamp (s : ℝ) : ℝ := max 0 (min 1 s)

private lemma continuous_barbellRamp : Continuous barbellRamp :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma barbellRamp_of_le_zero {s : ℝ} (h : s ≤ 0) : barbellRamp s = 0 := by
  simp [barbellRamp, min_eq_right (h.trans zero_le_one), h]
private lemma barbellRamp_of_one_le {s : ℝ} (h : 1 ≤ s) : barbellRamp s = 1 := by
  simp [barbellRamp, min_eq_left h]
private lemma barbellRamp_of_mem_Icc {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : barbellRamp s = s := by
  simp [barbellRamp, min_eq_right h1, max_eq_right h0]
private lemma barbellRamp_nonneg (s : ℝ) : 0 ≤ barbellRamp s := le_max_left _ _
private lemma barbellRamp_le_one (s : ℝ) : barbellRamp s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)
private lemma barbellRamp_mono : Monotone barbellRamp :=
  fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)
private lemma barbellRamp_lt_of_mem {a b k : ℝ} (hka : k ≤ a) (ha1 : a < k + 1) (hab : a < b) :
    barbellRamp (a - k) < barbellRamp (b - k) := by
  rw [barbellRamp_of_mem_Icc (by linarith) (by linarith)]
  rcases le_or_gt (b - k) 1 with hb1 | hb1
  · rw [barbellRamp_of_mem_Icc (by linarith) hb1]; linarith
  · rw [barbellRamp_of_one_le hb1.le]; linarith

/-- Horizontal coordinate profile of the 9-segment pinched-circle barbell on `[0, 9]`. -/
def barbellX (u : ℝ) : ℝ :=
  -barbellRamp u - 2 * barbellRamp (u - 1) + 2 * barbellRamp (u - 3) + 2 * barbellRamp (u - 4) +
    2 * barbellRamp (u - 5) - 2 * barbellRamp (u - 7) - barbellRamp (u - 8)

/-- Base vertical coordinate profile (`ε = 0`) of the barbell on `[0, 9]`. -/
def barbellY0 (u : ℝ) : ℝ :=
  barbellRamp (u - 1) - 2 * barbellRamp (u - 2) + barbellRamp (u - 3) - barbellRamp (u - 5) +
    2 * barbellRamp (u - 6) - barbellRamp (u - 7)

/-- Vertical neck-opening profile (`±1` along the central bridge, `0` on the outer loops). -/
def barbellW (u : ℝ) : ℝ :=
  1 - barbellRamp (u - 1) - barbellRamp (u - 3) + barbellRamp (u - 5) + barbellRamp (u - 7)

/-- Vertical coordinate profile `barbellY0 u + ε * barbellW u` at neck half-width `ε`. -/
def barbellY (ε u : ℝ) : ℝ := barbellY0 u + ε * barbellW u

/-- Planar curve `t ↦ (barbellX (9t), barbellY ε (9t))` on `[0, 1]`. -/
def barbellRaw (ε t : ℝ) : ℝ × ℝ := (barbellX (9 * t), barbellY ε (9 * t))

private lemma continuous_barbellRaw (ε : ℝ) : Continuous (barbellRaw ε) := by
  have hc (k : ℝ) : Continuous (fun t : ℝ ↦ barbellRamp (9 * t - k)) :=
    continuous_barbellRamp.comp ((continuous_const.mul continuous_id).sub continuous_const)
  have hx : Continuous (fun t : ℝ ↦ barbellX (9 * t)) :=
    (((((((continuous_barbellRamp.comp (continuous_const.mul continuous_id)).neg.sub
      (continuous_const.mul (hc 1))).add (continuous_const.mul (hc 3))).add
      (continuous_const.mul (hc 4))).add (continuous_const.mul (hc 5))).sub
      (continuous_const.mul (hc 7))).sub (hc 8))
  have hy0 : Continuous (fun t : ℝ ↦ barbellY0 (9 * t)) :=
    ((((((hc 1).sub (continuous_const.mul (hc 2))).add (hc 3)).sub (hc 5)).add
      (continuous_const.mul (hc 6))).sub (hc 7))
  have hw : Continuous (fun t : ℝ ↦ barbellW (9 * t)) :=
    ((((continuous_const.sub (hc 1)).sub (hc 3)).add (hc 5)).add (hc 7))
  exact hx.prodMk (hy0.add (continuous_const.mul hw))

/-- Parameterization of the width-`2ε` pinched circle (`ε > 0`) and two-loop-plus-segment limit
(`ε = 0`) in `ℝ × ℝ` from `UnitAddCircle`. -/
def barbellCircleMap (ε : ℝ) : UnitAddCircle → ℝ × ℝ :=
  AddCircle.liftIco (1 : ℝ) 0 (barbellRaw ε)

private lemma barbellCircleMap_coe {ε t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    barbellCircleMap ε (t : UnitAddCircle) = barbellRaw ε t :=
  AddCircle.liftIco_zero_coe_apply ht

/-- Continuity of `barbellCircleMap ε` for every parameter `ε : ℝ`. -/
theorem continuous_barbellCircleMap (ε : ℝ) : Continuous (barbellCircleMap ε) :=
  AddCircle.liftIco_zero_continuous
    (by norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp])
    (continuous_barbellRaw ε).continuousOn

private lemma abs_barbellW_le_one (u : ℝ) : |barbellW u| ≤ 1 := by
  rcases le_total u 4 with hu | hu
  · rw [abs_le]; dsimp [barbellW]
    rw [barbellRamp_of_le_zero (by linarith : u - 5 ≤ 0),
      barbellRamp_of_le_zero (by linarith : u - 7 ≤ 0)]
    exact ⟨by linarith [barbellRamp_le_one (u - 1), barbellRamp_le_one (u - 3)],
      by linarith [barbellRamp_nonneg (u - 1), barbellRamp_nonneg (u - 3)]⟩
  · rw [abs_le]; dsimp [barbellW]
    rw [barbellRamp_of_one_le (by linarith : 1 ≤ u - 1),
      barbellRamp_of_one_le (by linarith : 1 ≤ u - 3)]
    exact ⟨by linarith [barbellRamp_nonneg (u - 5), barbellRamp_nonneg (u - 7)],
      by linarith [barbellRamp_le_one (u - 5), barbellRamp_le_one (u - 7)]⟩
private lemma barbell_on_0_2 {ε u : ℝ} (hu2 : u ≤ 2) :
    barbellX u = -barbellRamp u - 2 * barbellRamp (u - 1) ∧
      barbellY ε u = ε + (1 - ε) * barbellRamp (u - 1) := by
  have h0 (k : ℝ) (hk : 2 ≤ k) : barbellRamp (u - k) = 0 := barbellRamp_of_le_zero (by linarith)
  dsimp [barbellX, barbellY, barbellY0, barbellW]
  rw [h0 2 (by norm_num), h0 3 (by norm_num), h0 4 (by norm_num), h0 5 (by norm_num),
    h0 6 (by norm_num), h0 7 (by norm_num), h0 8 (by norm_num)]; exact ⟨by ring, by ring⟩
private lemma barbell_on_2_3 {ε u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    barbellX u = -3 ∧ barbellY ε u = 1 - 2 * (u - 2) := by
  have h0 (k : ℝ) (hk : 3 ≤ k) : barbellRamp (u - k) = 0 := barbellRamp_of_le_zero (by linarith)
  dsimp [barbellX, barbellY, barbellY0, barbellW]
  rw [barbellRamp_of_one_le (by linarith : 1 ≤ u),
    barbellRamp_of_one_le (by linarith : 1 ≤ u - 1),
    barbellRamp_of_mem_Icc (by linarith : 0 ≤ u - 2) (by linarith : u - 2 ≤ 1),
    h0 3 (by norm_num), h0 4 (by norm_num), h0 5 (by norm_num), h0 6 (by norm_num),
    h0 7 (by norm_num), h0 8 (by norm_num)]; exact ⟨by ring, by ring⟩
private lemma barbell_on_3_6 {ε u : ℝ} (hu3 : 3 ≤ u) (hu6 : u ≤ 6) :
    barbellX u = -3 + 2 * barbellRamp (u - 3) + 2 * barbellRamp (u - 4) +
        2 * barbellRamp (u - 5) ∧
      barbellY ε u = -1 + (1 - ε) * (barbellRamp (u - 3) - barbellRamp (u - 5)) := by
  have h0 (k : ℝ) (hk : 6 ≤ k) : barbellRamp (u - k) = 0 := barbellRamp_of_le_zero (by linarith)
  dsimp [barbellX, barbellY, barbellY0, barbellW]
  rw [barbellRamp_of_one_le (by linarith : 1 ≤ u),
    barbellRamp_of_one_le (by linarith : 1 ≤ u - 1),
    barbellRamp_of_one_le (by linarith : 1 ≤ u - 2),
    h0 6 (by norm_num), h0 7 (by norm_num), h0 8 (by norm_num)]; exact ⟨by ring, by ring⟩
private lemma barbell_on_6_7 {ε u : ℝ} (hu6 : 6 ≤ u) (hu7 : u ≤ 7) :
    barbellX u = 3 ∧ barbellY ε u = -1 + 2 * (u - 6) := by
  have h1 (k : ℝ) (hk : k ≤ 5) : barbellRamp (u - k) = 1 := barbellRamp_of_one_le (by linarith)
  dsimp [barbellX, barbellY, barbellY0, barbellW]
  rw [barbellRamp_of_one_le (by linarith : 1 ≤ u), h1 1 (by norm_num), h1 2 (by norm_num),
    h1 3 (by norm_num), h1 4 (by norm_num), h1 5 (by norm_num),
    barbellRamp_of_mem_Icc (by linarith : 0 ≤ u - 6) (by linarith : u - 6 ≤ 1),
    barbellRamp_of_le_zero (by linarith : u - 7 ≤ 0),
    barbellRamp_of_le_zero (by linarith : u - 8 ≤ 0)]; exact ⟨by ring, by ring⟩
private lemma barbell_on_7_9 {ε u : ℝ} (hu7 : 7 ≤ u) :
    barbellX u = 3 - 2 * barbellRamp (u - 7) - barbellRamp (u - 8) ∧
      barbellY ε u = 1 - (1 - ε) * barbellRamp (u - 7) := by
  have h1 (k : ℝ) (hk : k ≤ 6) : barbellRamp (u - k) = 1 := barbellRamp_of_one_le (by linarith)
  dsimp [barbellX, barbellY, barbellY0, barbellW]
  rw [barbellRamp_of_one_le (by linarith : 1 ≤ u), h1 1 (by norm_num), h1 2 (by norm_num),
    h1 3 (by norm_num), h1 4 (by norm_num), h1 5 (by norm_num), h1 6 (by norm_num)]
  exact ⟨by ring, by ring⟩
private lemma barbellX_strictAnti_0_2 {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2) :
    barbellX b < barbellX a := by
  rw [(barbell_on_0_2 (ε := 0) (hab.le.trans hb)).1, (barbell_on_0_2 (ε := 0) hb).1]
  rcases lt_or_ge a 1 with ha1 | ha1
  · have h0 := barbellRamp_lt_of_mem (k := 0) ha (by linarith) hab
    rw [sub_zero, sub_zero] at h0; linarith [h0, barbellRamp_mono (by linarith : a - 1 ≤ b - 1)]
  · linarith [barbellRamp_lt_of_mem (k := 1) ha1 (by linarith) hab, barbellRamp_mono hab.le]
private lemma barbellX_strictMono_3_6 {a b : ℝ} (ha : 3 ≤ a) (hab : a < b) (hb : b ≤ 6) :
    barbellX a < barbellX b := by
  rw [(barbell_on_3_6 (ε := 0) ha (hab.le.trans hb)).1,
    (barbell_on_3_6 (ε := 0) (ha.trans hab.le) hb).1]
  rcases lt_or_ge a 4 with ha4 | ha4
  · linarith [barbellRamp_lt_of_mem (k := 3) ha (by linarith) hab,
      barbellRamp_mono (by linarith : a - 4 ≤ b - 4),
      barbellRamp_mono (by linarith : a - 5 ≤ b - 5)]
  · rcases lt_or_ge a 5 with ha5 | ha5
    · linarith [barbellRamp_mono (by linarith : a - 3 ≤ b - 3),
        barbellRamp_lt_of_mem (k := 4) ha4 (by linarith) hab,
        barbellRamp_mono (by linarith : a - 5 ≤ b - 5)]
    · linarith [barbellRamp_mono (by linarith : a - 3 ≤ b - 3),
        barbellRamp_mono (by linarith : a - 4 ≤ b - 4),
        barbellRamp_lt_of_mem (k := 5) ha5 (by linarith) hab]
private lemma barbellX_strictAnti_7_9 {a b : ℝ} (ha : 7 ≤ a) (hab : a < b) (hb : b ≤ 9) :
    barbellX b < barbellX a := by
  rw [(barbell_on_7_9 (ε := 0) ha).1, (barbell_on_7_9 (ε := 0) (ha.trans hab.le)).1]
  rcases lt_or_ge a 8 with ha8 | ha8
  · linarith [barbellRamp_lt_of_mem (k := 7) ha (by linarith) hab,
      barbellRamp_mono (by linarith : a - 8 ≤ b - 8)]
  · linarith [barbellRamp_mono (by linarith : a - 7 ≤ b - 7),
      barbellRamp_lt_of_mem (k := 8) ha8 (by linarith) hab]
private lemma eq_of_barbell_le {ε u₁ u₂ : ℝ} (h0 : 0 < ε) (h1 : ε < 1)
    (hu₁ : 0 ≤ u₁) (hle : u₁ ≤ u₂) (hu₂ : u₂ < 9)
    (hx : barbellX u₁ = barbellX u₂) (hy : barbellY ε u₁ = barbellY ε u₂) : u₁ = u₂ := by
  by_contra hne; have hlt : u₁ < u₂ := lt_of_le_of_ne hle hne
  have hx9 : barbellX 9 = 0 := by norm_num [barbellX, barbellRamp]
  rcases le_or_gt u₁ 2 with hu₁2 | hu₁2
  · rcases barbell_on_0_2 (ε := ε) hu₁2 with ⟨hx₁, hy₁⟩
    have hx₁_le : barbellX u₁ ≤ 0 := by
      rw [hx₁]; linarith [barbellRamp_nonneg u₁, barbellRamp_nonneg (u₁ - 1)]
    have hy₁_ge : ε ≤ barbellY ε u₁ := by rw [hy₁]; nlinarith [barbellRamp_nonneg (u₁ - 1)]
    rcases le_or_gt u₂ 2 with hu₂2 | hu₂2
    · linarith [barbellX_strictAnti_0_2 hu₁ hlt hu₂2]
    · rcases lt_or_ge u₂ 3 with hu₂3 | hu₂3
      · rcases barbell_on_2_3 (ε := ε) hu₂2.le hu₂3.le with ⟨hx₂, hy₂⟩
        rcases eq_or_lt_of_le hu₁2 with rfl | hlt2
        · have h2 : barbellY ε 2 = 1 := by norm_num [barbellY, barbellY0, barbellW, barbellRamp]
          linarith
        · have hx2 : barbellX 2 = -3 := by norm_num [barbellX, barbellRamp]
          linarith [barbellX_strictAnti_0_2 hu₁ hlt2 le_rfl]
      · rcases le_or_gt u₂ 6 with hu₂6 | hu₂6
        · have hy₂ := (barbell_on_3_6 (ε := ε) hu₂3 hu₂6).2
          have hy₂_le : barbellY ε u₂ ≤ -ε := by
            rw [hy₂]; nlinarith [barbellRamp_le_one (u₂ - 3), barbellRamp_nonneg (u₂ - 5)]
          linarith
        · rcases le_or_gt u₂ 7 with hu₂7 | hu₂7
          · linarith [(barbell_on_6_7 (ε := ε) hu₂6.le hu₂7).1]
          · linarith [barbellX_strictAnti_7_9 hu₂7.le hu₂ le_rfl]
  · rcases lt_or_ge u₁ 3 with hu₁3 | hu₁3
    · rcases barbell_on_2_3 (ε := ε) hu₁2.le hu₁3.le with ⟨hx₁, hy₁⟩
      rcases lt_or_ge u₂ 3 with hu₂3 | hu₂3
      · rw [hy₁, (barbell_on_2_3 (ε := ε) (hu₁2.le.trans hlt.le) hu₂3.le).2] at hy; linarith
      · rcases le_or_gt u₂ 6 with hu₂6 | hu₂6
        · rcases eq_or_lt_of_le hu₂3 with rfl | hgt3
          · have h3 : barbellY ε 3 = -1 := by norm_num [barbellY, barbellY0, barbellW, barbellRamp]
            linarith
          · have hx3 : barbellX 3 = -3 := by norm_num [barbellX, barbellRamp]
            linarith [barbellX_strictMono_3_6 le_rfl hgt3 hu₂6]
        · rcases le_or_gt u₂ 7 with hu₂7 | hu₂7
          · linarith [(barbell_on_6_7 (ε := ε) hu₂6.le hu₂7).1]
          · linarith [barbellX_strictAnti_7_9 hu₂7.le hu₂ le_rfl]
    · rcases le_or_gt u₁ 6 with hu₁6 | hu₁6
      · have hy₁ := (barbell_on_3_6 (ε := ε) hu₁3 hu₁6).2
        have hy₁_le : barbellY ε u₁ ≤ -ε := by
          rw [hy₁]; nlinarith [barbellRamp_le_one (u₁ - 3), barbellRamp_nonneg (u₁ - 5)]
        rcases le_or_gt u₂ 6 with hu₂6 | hu₂6
        · linarith [barbellX_strictMono_3_6 hu₁3 hlt hu₂6]
        · rcases lt_or_ge u₂ 7 with hu₂7 | hu₂7
          · rcases barbell_on_6_7 (ε := ε) hu₂6.le hu₂7.le with ⟨hx₂, hy₂⟩
            rcases eq_or_lt_of_le hu₁6 with rfl | hlt6
            · have h6 : barbellY ε 6 = -1 := by
                norm_num [barbellY, barbellY0, barbellW, barbellRamp]
              linarith
            · have hx6 : barbellX 6 = 3 := by norm_num [barbellX, barbellRamp]
              linarith [barbellX_strictMono_3_6 hu₁3 hlt6 le_rfl]
          · have hy₂ := (barbell_on_7_9 (ε := ε) hu₂7).2
            have hy₂_ge : ε ≤ barbellY ε u₂ := by rw [hy₂]; nlinarith [barbellRamp_le_one (u₂ - 7)]
            linarith
      · rcases lt_or_ge u₁ 7 with hu₁7 | hu₁7
        · rcases barbell_on_6_7 (ε := ε) hu₁6.le hu₁7.le with ⟨hx₁, hy₁⟩
          rcases lt_or_ge u₂ 7 with hu₂7 | hu₂7
          · rw [hy₁, (barbell_on_6_7 (ε := ε) (hu₁6.le.trans hlt.le) hu₂7.le).2] at hy; linarith
          · rcases eq_or_lt_of_le hu₂7 with rfl | hgt7
            · have h7 : barbellY ε 7 = 1 := by norm_num [barbellY, barbellY0, barbellW, barbellRamp]
              linarith
            · have hx7 : barbellX 7 = 3 := by norm_num [barbellX, barbellRamp]
              linarith [barbellX_strictAnti_7_9 le_rfl hgt7 hu₂.le]
        · linarith [barbellX_strictAnti_7_9 hu₁7 hlt hu₂.le]

/-- For `0 < ε < 1`, `barbellCircleMap ε` is injective on `UnitAddCircle`. -/
theorem injective_barbellCircleMap {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    Injective (barbellCircleMap ε) := fun θ₁ θ₂ h ↦ by
  let t₁ : ℝ := AddCircle.equivIco (1 : ℝ) 0 θ₁; let t₂ : ℝ := AddCircle.equivIco (1 : ℝ) 0 θ₂
  have ht₁ := (AddCircle.equivIco (1 : ℝ) 0 θ₁).2; have ht₂ := (AddCircle.equivIco (1 : ℝ) 0 θ₂).2
  have hc₁ : (t₁ : UnitAddCircle) = θ₁ := AddCircle.coe_equivIco
  have hc₂ : (t₂ : UnitAddCircle) = θ₂ := AddCircle.coe_equivIco
  rw [← hc₁, ← hc₂, barbellCircleMap_coe (by simpa using ht₁),
    barbellCircleMap_coe (by simpa using ht₂)] at h
  have hx := congr_arg Prod.fst h; have hy := congr_arg Prod.snd h; dsimp [barbellRaw] at hx hy
  have hu : 9 * t₁ = 9 * t₂ := by
    rcases le_total (9 * t₁) (9 * t₂) with hle | hle
    · exact eq_of_barbell_le h0 h1 (by linarith [ht₁.1]) hle (by linarith [ht₂.2]) hx hy
    · exact (eq_of_barbell_le h0 h1 (by linarith [ht₂.1]) hle
        (by linarith [ht₁.2]) hx.symm hy.symm).symm
  rw [← hc₁, ← hc₂, (by linarith : t₁ = t₂)]

/-- Neck half-width `ε_n = 1 / (8 * (n + 1))` of the `n`-th pinched circle `PinchedCircle n`. -/
def pinchedNeckWidth (n : ℕ) : ℝ := 1 / (8 * ((n : ℝ) + 1))

/-- Positivity of `pinchedNeckWidth n`. -/
theorem pinchedNeckWidth_pos (n : ℕ) : 0 < pinchedNeckWidth n := by
  dsimp [pinchedNeckWidth]; positivity

/-- Uniform upper bound `pinchedNeckWidth n ≤ 1 / 8`. -/
theorem pinchedNeckWidth_le_inv_eight (n : ℕ) : pinchedNeckWidth n ≤ 1 / 8 := by
  dsimp [pinchedNeckWidth]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])

private lemma tendsto_two_mul_pinchedNeckWidth :
    Tendsto (fun n : ℕ ↦ 2 * pinchedNeckWidth n) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa [pinchedNeckWidth, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hinv.const_mul (2 * (8 : ℝ)⁻¹)

/-- Concrete pinched-circle metric subspace `Y_n ⊆ ℝ × ℝ` with neck width `2 * pinchedNeckWidth n`.
-/
abbrev PinchedCircle (n : ℕ) : Type := range (barbellCircleMap (pinchedNeckWidth n))

/-- Concrete limit metric subspace `Y ⊆ ℝ × ℝ` consisting of two loops joined by the horizontal
segment `[-1, 1] × {0}`. -/
abbrev LimitPinchedCircle : Type := range (barbellCircleMap 0)

/-- Canonical homeomorphism `i_n : UnitAddCircle ≃ₜ PinchedCircle n`. -/
def pinchedCircleHomeomorph (n : ℕ) : UnitAddCircle ≃ₜ PinchedCircle n :=
  ((continuous_barbellCircleMap _).isClosedEmbedding
    (injective_barbellCircleMap (pinchedNeckWidth_pos n)
      ((pinchedNeckWidth_le_inv_eight n).trans_lt (by norm_num)))).isEmbedding.toHomeomorph

/-- Conjugate doubling map `f_n = i_n ∘ circleMulMap 2 ∘ i_n⁻¹` on `PinchedCircle n`. -/
def pinchedDoublingMap (n : ℕ) : PinchedCircle n → PinchedCircle n :=
  pinchedCircleHomeomorph n ∘ Dynamics.circleMulMap 2 ∘ (pinchedCircleHomeomorph n).symm

/-- Every `pinchedDoublingMap n` is positively expansive. -/
theorem isPositivelyExpansive_pinchedDoublingMap (n : ℕ) :
    Dynamics.IsPositivelyExpansive (pinchedDoublingMap n) :=
  isPositivelyExpansive_conj_circleMulMap_two (pinchedCircleHomeomorph n)

/-- Every `pinchedDoublingMap n` is uniformly positively expansive. -/
theorem isUniformPositivelyExpansive_pinchedDoublingMap (n : ℕ) :
    Dynamics.IsUniformPositivelyExpansive (pinchedDoublingMap n) :=
  isUniformPositivelyExpansive_conj_circleMulMap_two (pinchedCircleHomeomorph n)

/-- Every `pinchedDoublingMap n` has the pseudo-orbit shadowing property. -/
theorem hasShadowingProperty_pinchedDoublingMap (n : ℕ) :
    Dynamics.HasShadowingProperty (pinchedDoublingMap n) :=
  hasShadowingProperty_conj_circleMulMap_two (pinchedCircleHomeomorph n)

/-- Upper-neck sample point `p_n = i_n(17 / 18) = (1 / 2, ε_n)` in `PinchedCircle n`. -/
def pinchedUpperPt (n : ℕ) : PinchedCircle n :=
  pinchedCircleHomeomorph n ((17 / 18 : ℝ) : UnitAddCircle)

/-- Lower-neck sample point `q_n = i_n(19 / 36) = (1 / 2, -ε_n)` in `PinchedCircle n`. -/
def pinchedLowerPt (n : ℕ) : PinchedCircle n :=
  pinchedCircleHomeomorph n ((19 / 36 : ℝ) : UnitAddCircle)

/-- Interior bridge basepoint `x = (1 / 2, 0)` on the connecting segment of `LimitPinchedCircle`. -/
def limitBridgePt : LimitPinchedCircle :=
  ⟨barbellCircleMap 0 ((17 / 18 : ℝ) : UnitAddCircle), mem_range_self _⟩

private lemma dist_barbellCircleMap_zero_le {ε : ℝ} (hε : 0 ≤ ε) (θ : UnitAddCircle) :
    dist (barbellCircleMap ε θ) (barbellCircleMap 0 θ) ≤ ε := by
  let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 θ; have ht := (AddCircle.equivIco (1 : ℝ) 0 θ).2
  have hc : (t : UnitAddCircle) = θ := AddCircle.coe_equivIco
  rw [← hc, barbellCircleMap_coe (by simpa using ht), barbellCircleMap_coe (by simpa using ht)]
  simp only [barbellRaw, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, barbellY, zero_mul,
    add_zero, add_sub_cancel_left, abs_mul, abs_of_nonneg hε]
  exact max_le hε (mul_le_of_le_one_right hε (abs_barbellW_le_one (9 * t)))
private def pinchedToLimit (n : ℕ) (y : PinchedCircle n) : LimitPinchedCircle :=
  ⟨barbellCircleMap 0 ((pinchedCircleHomeomorph n).symm y), mem_range_self _⟩
private def limitToPinched (n : ℕ) (z : LimitPinchedCircle) : PinchedCircle n :=
  pinchedCircleHomeomorph n z.2.choose
private lemma dist_pinchedToLimit_le (n : ℕ) (y : PinchedCircle n) :
    dist (pinchedToLimit n y).1 y.1 ≤ pinchedNeckWidth n := by
  let θ := (pinchedCircleHomeomorph n).symm y
  have hy : y.1 = barbellCircleMap (pinchedNeckWidth n) θ :=
    (congr_arg Subtype.val ((pinchedCircleHomeomorph n).apply_symm_apply y)).symm
  rw [hy, dist_comm]; exact dist_barbellCircleMap_zero_le (pinchedNeckWidth_pos n).le θ
private lemma dist_limitToPinched_le (n : ℕ) (z : LimitPinchedCircle) :
    dist (limitToPinched n z).1 z.1 ≤ pinchedNeckWidth n := by
  let θ := z.2.choose; have hθ : barbellCircleMap 0 θ = z.1 := z.2.choose_spec
  change dist (barbellCircleMap (pinchedNeckWidth n) θ) z.1 ≤ pinchedNeckWidth n
  rw [← hθ]; exact dist_barbellCircleMap_zero_le (pinchedNeckWidth_pos n).le θ
private lemma abs_dist_sub_le_two_of_le {p₁ p₂ q₁ q₂ : ℝ × ℝ} {c : ℝ}
    (h₁ : dist p₁ q₁ ≤ c) (h₂ : dist p₂ q₂ ≤ c) :
    |dist p₁ p₂ - dist q₁ q₂| ≤ 2 * c :=
  abs_le.mpr ⟨by linarith [dist_triangle q₁ p₁ q₂, dist_triangle p₁ p₂ q₂, dist_comm p₁ q₁],
    by linarith [dist_triangle p₁ q₁ p₂, dist_triangle q₁ q₂ p₂, dist_comm q₂ p₂]⟩
private lemma ghApproxDist_pinchedCircle_le (n : ℕ) :
    ghApproxDist (PinchedCircle n) LimitPinchedCircle ≤ 2 * pinchedNeckWidth n := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let η := 2 * pinchedNeckWidth n + δ / 2; have hε_pos := pinchedNeckWidth_pos n
  have hη_pos : 0 < η := by positivity
  have h2ε_lt : 2 * pinchedNeckWidth n < η := by dsimp [η]; linarith
  suffices ghApproxDist (PinchedCircle n) LimitPinchedCircle ≤ η by dsimp [η] at *; linarith
  rw [ghApproxDist_def]
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hη_pos, ⟨pinchedToLimit n, ?_⟩, ⟨limitToPinched n, ?_⟩⟩
  · rw [isGHApprox_iff]
    refine ⟨hη_pos, lt_of_le_of_lt (b := ENNReal.ofReal (2 * pinchedNeckWidth n))
        (edistortionOn_le_of_forall fun y₁ _ y₂ _ ↦
          abs_dist_sub_le_two_of_le (dist_pinchedToLimit_le n y₁)
            (dist_pinchedToLimit_le n y₂))
        ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr h2ε_lt),
      eq_univ_iff_forall.mpr fun z ↦ ?_⟩
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
    refine ⟨pinchedToLimit n (limitToPinched n z), mem_range_self _, ?_⟩
    rw [Metric.mem_ball]; change dist z.1 _ < η
    linarith [dist_triangle z.1 (limitToPinched n z).1 (pinchedToLimit n (limitToPinched n z)).1,
      dist_comm (limitToPinched n z).1 z.1,
      dist_comm (pinchedToLimit n (limitToPinched n z)).1 (limitToPinched n z).1,
      dist_limitToPinched_le n z, dist_pinchedToLimit_le n (limitToPinched n z)]
  · rw [isGHApprox_iff]
    refine ⟨hη_pos, lt_of_le_of_lt (b := ENNReal.ofReal (2 * pinchedNeckWidth n))
        (edistortionOn_le_of_forall fun z₁ _ z₂ _ ↦
          abs_dist_sub_le_two_of_le (dist_limitToPinched_le n z₁)
            (dist_limitToPinched_le n z₂))
        ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr h2ε_lt),
      eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
    refine ⟨limitToPinched n (pinchedToLimit n y), mem_range_self _, ?_⟩
    rw [Metric.mem_ball]; change dist y.1 _ < η
    linarith [dist_triangle y.1 (pinchedToLimit n y).1 (limitToPinched n (pinchedToLimit n y)).1,
      dist_comm (pinchedToLimit n y).1 y.1,
      dist_comm (limitToPinched n (pinchedToLimit n y)).1 (pinchedToLimit n y).1,
      dist_pinchedToLimit_le n y, dist_limitToPinched_le n (pinchedToLimit n y)]

/-- `PinchedCircle n` converges in `ghApproxDist` to `LimitPinchedCircle` as `n → ∞`. -/
theorem tendsto_ghApproxDist_pinchedCircle :
    Tendsto (fun n ↦ ghApproxDist (PinchedCircle n) LimitPinchedCircle) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ by rw [ghApproxDist_def]; exact Real.sInf_nonneg fun _ h ↦ h.1.le)
    ghApproxDist_pinchedCircle_le tendsto_two_mul_pinchedNeckWidth

private lemma pointedGHApproxDist_le_of_pinchedToLimit {n : ℕ} (p : PinchedCircle n)
    (z₀ : LimitPinchedCircle) (hp : pinchedToLimit n p = z₀) :
    pointedGHApproxDist p z₀ ≤ 2 * pinchedNeckWidth n := by
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let η := 2 * pinchedNeckWidth n + δ / 2; have hε_pos := pinchedNeckWidth_pos n
  have hη_pos : 0 < η := by positivity
  have h2ε_lt : 2 * pinchedNeckWidth n < η := by dsimp [η]; linarith
  let j : LimitPinchedCircle → PinchedCircle n := fun z ↦
    if z = z₀ then p else limitToPinched n z
  have hj_dist : ∀ z : LimitPinchedCircle, dist (j z).1 z.1 ≤ pinchedNeckWidth n := fun z ↦ by
    dsimp [j]; split_ifs with hz
    · subst hz; rw [← hp, dist_comm]; exact dist_pinchedToLimit_le n p
    · exact dist_limitToPinched_le n z
  suffices pointedGHApproxDist p z₀ ≤ η by dsimp [η] at *; linarith
  rw [pointedGHApproxDist_def]
  refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hη_pos, ⟨pinchedToLimit n, ?_⟩, ⟨j, ?_⟩⟩
  · rw [isPointedGHApprox_iff]
    refine ⟨hη_pos, hp, lt_of_le_of_lt (b := ENNReal.ofReal (2 * pinchedNeckWidth n))
        (edistortionOn_le_of_forall fun y₁ _ y₂ _ ↦
          abs_dist_sub_le_two_of_le (dist_pinchedToLimit_le n y₁)
            (dist_pinchedToLimit_le n y₂))
        ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr h2ε_lt), fun z hz ↦ ?_⟩
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
    have hjb : j z ∈ Metric.ball p (1 / η) := by
      rw [Metric.mem_ball] at hz ⊢; change dist (j z).1 p.1 < 1 / η
      have hzp : dist z₀.1 p.1 ≤ pinchedNeckWidth n := by
        rw [← hp]; exact dist_pinchedToLimit_le n p
      linarith [dist_triangle (j z).1 z.1 p.1, dist_triangle z.1 z₀.1 p.1, hj_dist z,
        show dist z.1 z₀.1 < 1 / η - η from hz]
    refine ⟨pinchedToLimit n (j z), ⟨j z, hjb, rfl⟩, ?_⟩
    rw [Metric.mem_ball]; change dist z.1 (pinchedToLimit n (j z)).1 < η
    linarith [dist_triangle z.1 (j z).1 (pinchedToLimit n (j z)).1, dist_comm (j z).1 z.1,
      dist_comm (pinchedToLimit n (j z)).1 (j z).1, hj_dist z, dist_pinchedToLimit_le n (j z)]
  · rw [isPointedGHApprox_iff]
    refine ⟨hη_pos, by simp [j], lt_of_le_of_lt (b := ENNReal.ofReal (2 * pinchedNeckWidth n))
        (edistortionOn_le_of_forall fun z₁ _ z₂ _ ↦
          abs_dist_sub_le_two_of_le (hj_dist z₁) (hj_dist z₂))
        ((ENNReal.ofReal_lt_ofReal_iff hη_pos).mpr h2ε_lt), fun y hy ↦ ?_⟩
    rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
    have hib : pinchedToLimit n y ∈ Metric.ball z₀ (1 / η) := by
      rw [Metric.mem_ball] at hy ⊢; change dist (pinchedToLimit n y).1 z₀.1 < 1 / η
      have hpz : dist p.1 z₀.1 ≤ pinchedNeckWidth n := by
        rw [← hp, dist_comm]; exact dist_pinchedToLimit_le n p
      linarith [dist_triangle (pinchedToLimit n y).1 y.1 z₀.1, dist_triangle y.1 p.1 z₀.1,
        dist_pinchedToLimit_le n y, show dist y.1 p.1 < 1 / η - η from hy]
    refine ⟨j (pinchedToLimit n y), ⟨pinchedToLimit n y, hib, rfl⟩, ?_⟩
    rw [Metric.mem_ball]; change dist y.1 (j (pinchedToLimit n y)).1 < η
    linarith [dist_triangle y.1 (pinchedToLimit n y).1 (j (pinchedToLimit n y)).1,
      dist_comm (pinchedToLimit n y).1 y.1,
      dist_comm (j (pinchedToLimit n y)).1 (pinchedToLimit n y).1,
      dist_pinchedToLimit_le n y, hj_dist (pinchedToLimit n y)]
private lemma pinchedUpperPt_val (n : ℕ) :
    (pinchedUpperPt n).1 = (1 / 2, pinchedNeckWidth n) := by
  change barbellCircleMap (pinchedNeckWidth n) ((17 / 18 : ℝ) : UnitAddCircle) = _
  rw [barbellCircleMap_coe ⟨by norm_num, by norm_num⟩]
  norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp]
private lemma pinchedLowerPt_val (n : ℕ) :
    (pinchedLowerPt n).1 = (1 / 2, -pinchedNeckWidth n) := by
  change barbellCircleMap (pinchedNeckWidth n) ((19 / 36 : ℝ) : UnitAddCircle) = _
  rw [barbellCircleMap_coe ⟨by norm_num, by norm_num⟩]
  norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp]
private lemma limitBridgePt_val : limitBridgePt.1 = (1 / 2, 0) := by
  change barbellCircleMap 0 ((17 / 18 : ℝ) : UnitAddCircle) = _
  rw [barbellCircleMap_coe ⟨by norm_num, by norm_num⟩]
  norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp]

/-- Pointed Gromov–Hausdorff convergence `(PinchedCircle n, p_n) → (LimitPinchedCircle, x)`. -/
theorem tendstoPointedGHApprox_pinchedUpperPt :
    TendstoPointedGHApprox pinchedUpperPt limitBridgePt := by
  rw [tendstoPointedGHApprox_iff]
  refine squeeze_zero (fun _ ↦ ?_) (fun n ↦ pointedGHApproxDist_le_of_pinchedToLimit _ _ ?_)
    tendsto_two_mul_pinchedNeckWidth
  · rw [pointedGHApproxDist_def]; exact Real.sInf_nonneg fun _ h ↦ h.1.le
  · apply Subtype.ext; dsimp [pinchedToLimit, pinchedUpperPt]
    rw [(pinchedCircleHomeomorph n).symm_apply_apply]; rfl

/-- Pointed Gromov–Hausdorff convergence `(PinchedCircle n, q_n) → (LimitPinchedCircle, x)` to the
same interior bridge point `limitBridgePt`. -/
theorem tendstoPointedGHApprox_pinchedLowerPt :
    TendstoPointedGHApprox pinchedLowerPt limitBridgePt := by
  rw [tendstoPointedGHApprox_iff]
  refine squeeze_zero (fun _ ↦ ?_) (fun n ↦ pointedGHApproxDist_le_of_pinchedToLimit _ _ ?_)
    tendsto_two_mul_pinchedNeckWidth
  · rw [pointedGHApproxDist_def]; exact Real.sInf_nonneg fun _ h ↦ h.1.le
  · apply Subtype.ext; dsimp [pinchedToLimit, pinchedLowerPt]
    rw [(pinchedCircleHomeomorph n).symm_apply_apply, limitBridgePt_val,
      barbellCircleMap_coe ⟨by norm_num, by norm_num⟩]
    norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp]

private lemma dist_pinchedUpperPt_pinchedLowerPt (n : ℕ) :
    dist (pinchedUpperPt n) (pinchedLowerPt n) = 2 * pinchedNeckWidth n := by
  change dist (pinchedUpperPt n).1 (pinchedLowerPt n).1 = _
  rw [pinchedUpperPt_val, pinchedLowerPt_val, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  have hpos := pinchedNeckWidth_pos n
  rw [sub_self, abs_zero, sub_neg_eq_add, show pinchedNeckWidth n + pinchedNeckWidth n =
    2 * pinchedNeckWidth n by ring, abs_of_pos (by positivity)]
  exact max_eq_right (by positivity)
private lemma three_halves_le_dist_pinchedDoublingMap (n : ℕ) :
    (3 / 2 : ℝ) ≤ dist (pinchedDoublingMap n (pinchedUpperPt n))
      (pinchedDoublingMap n (pinchedLowerPt n)) := by
  have hup : (pinchedDoublingMap n (pinchedUpperPt n)).1 = (1, pinchedNeckWidth n) := by
    dsimp only [pinchedDoublingMap, pinchedUpperPt, Function.comp_apply]
    rw [(pinchedCircleHomeomorph n).symm_apply_apply, Dynamics.circleMulMap_coe,
      show ((2 : ℕ) : ℝ) * (17 / 18) = 8 / 9 + (1 : ℤ) by push_cast; ring,
      UnitAddCircle.coe_add_int]
    change barbellCircleMap (pinchedNeckWidth n) ((8 / 9 : ℝ) : UnitAddCircle) = _
    rw [barbellCircleMap_coe ⟨by norm_num, by norm_num⟩]
    norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp]
  have hlow : (pinchedDoublingMap n (pinchedLowerPt n)).1 = (-1 / 2, pinchedNeckWidth n) := by
    dsimp only [pinchedDoublingMap, pinchedLowerPt, Function.comp_apply]
    rw [(pinchedCircleHomeomorph n).symm_apply_apply, Dynamics.circleMulMap_coe,
      show ((2 : ℕ) : ℝ) * (19 / 36) = 1 / 18 + (1 : ℤ) by push_cast; ring,
      UnitAddCircle.coe_add_int]
    change barbellCircleMap (pinchedNeckWidth n) ((1 / 18 : ℝ) : UnitAddCircle) = _
    rw [barbellCircleMap_coe ⟨by norm_num, by norm_num⟩]
    norm_num [barbellRaw, barbellX, barbellY, barbellY0, barbellW, barbellRamp]
  change (3 / 2 : ℝ) ≤ dist (pinchedDoublingMap n (pinchedUpperPt n)).1
    (pinchedDoublingMap n (pinchedLowerPt n)).1
  rw [hup, hlow, Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num
private lemma coords_pinchedCircle_le (n : ℕ) (w : PinchedCircle n) :
    |w.1.1| ≤ 3 ∧ |w.1.2| ≤ 1 := by
  rcases w with ⟨p, θ, hp⟩; dsimp only; rw [← hp]
  let t : ℝ := AddCircle.equivIco (1 : ℝ) 0 θ; have ht := (AddCircle.equivIco (1 : ℝ) 0 θ).2
  have hc : (t : UnitAddCircle) = θ := AddCircle.coe_equivIco
  rw [← hc, barbellCircleMap_coe (by simpa using ht)]; dsimp [barbellRaw]
  let u := 9 * t; have hu0 : 0 ≤ u := by dsimp [u]; linarith [ht.1]
  have hu9 : u ≤ 9 := by dsimp [u]; linarith [ht.2]
  have hε0 := (pinchedNeckWidth_pos n).le
  have hε1 : pinchedNeckWidth n ≤ 1 := (pinchedNeckWidth_le_inv_eight n).trans (by norm_num)
  refine ⟨abs_le.mpr ?_, abs_le.mpr ?_⟩
  · rcases le_total u 3 with h3 | h3
    · rcases le_total u 2 with h2 | h2
      · rw [(barbell_on_0_2 (ε := 0) h2).1]
        exact ⟨by linarith [barbellRamp_le_one u, barbellRamp_le_one (u - 1)],
          by linarith [barbellRamp_nonneg u, barbellRamp_nonneg (u - 1)]⟩
      · rw [(barbell_on_2_3 (ε := 0) h2 h3).1]; norm_num
    · rcases le_total u 6 with h6 | h6
      · rw [(barbell_on_3_6 (ε := 0) h3 h6).1]
        exact ⟨by linarith [barbellRamp_nonneg (u - 3), barbellRamp_nonneg (u - 4),
            barbellRamp_nonneg (u - 5)],
          by linarith [barbellRamp_le_one (u - 3), barbellRamp_le_one (u - 4),
            barbellRamp_le_one (u - 5)]⟩
      · rcases le_total u 7 with h7 | h7
        · rw [(barbell_on_6_7 (ε := 0) h6 h7).1]; norm_num
        · rw [(barbell_on_7_9 (ε := 0) h7).1]
          exact ⟨by linarith [barbellRamp_le_one (u - 7), barbellRamp_le_one (u - 8)],
            by linarith [barbellRamp_nonneg (u - 7), barbellRamp_nonneg (u - 8)]⟩
  · rcases le_total u 3 with h3 | h3
    · rcases le_total u 2 with h2 | h2
      · rw [(barbell_on_0_2 (ε := pinchedNeckWidth n) h2).2]
        exact ⟨by nlinarith [barbellRamp_nonneg (u - 1)],
          by nlinarith [barbellRamp_le_one (u - 1)]⟩
      · rw [(barbell_on_2_3 (ε := pinchedNeckWidth n) h2 h3).2]; exact ⟨by linarith, by linarith⟩
    · rcases le_total u 6 with h6 | h6
      · rw [(barbell_on_3_6 (ε := pinchedNeckWidth n) h3 h6).2]
        have hd0 : 0 ≤ barbellRamp (u - 3) - barbellRamp (u - 5) :=
          sub_nonneg.mpr (barbellRamp_mono (by linarith))
        have hd1 : barbellRamp (u - 3) - barbellRamp (u - 5) ≤ 1 := by
          linarith [barbellRamp_le_one (u - 3), barbellRamp_nonneg (u - 5)]
        exact ⟨by nlinarith, by nlinarith⟩
      · rcases le_total u 7 with h7 | h7
        · rw [(barbell_on_6_7 (ε := pinchedNeckWidth n) h6 h7).2]; exact ⟨by linarith, by linarith⟩
        · rw [(barbell_on_7_9 (ε := pinchedNeckWidth n) h7).2]
          exact ⟨by nlinarith [barbellRamp_le_one (u - 7)],
            by nlinarith [barbellRamp_nonneg (u - 7)]⟩
private lemma dist_pinchedCircle_le_six (n : ℕ) (w₁ w₂ : PinchedCircle n) :
    dist w₁ w₂ ≤ 6 := by
  rcases coords_pinchedCircle_le n w₁ with ⟨hx₁, hy₁⟩
  rcases coords_pinchedCircle_le n w₂ with ⟨hx₂, hy₂⟩
  change dist w₁.1 w₂.1 ≤ 6; rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (abs_le.mpr ⟨by linarith [(abs_le.mp hx₁).1, (abs_le.mp hx₂).2],
      by linarith [(abs_le.mp hx₁).2, (abs_le.mp hx₂).1]⟩)
    (abs_le.mpr ⟨by linarith [(abs_le.mp hy₁).1, (abs_le.mp hy₂).2],
      by linarith [(abs_le.mp hy₁).2, (abs_le.mp hy₂).1]⟩)

/-- For every nonempty compact metric space `X` and continuous map `f : X → X`, the conjugate
doubling maps `pinchedDoublingMap n` do not converge to `f` in `c0GHDist`. -/
theorem not_tendsto_c0GHDist_pinchedDoublingMap {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] (f : X → X) (hf : Continuous f) :
    ¬ Tendsto (fun n ↦ c0GHDist (pinchedDoublingMap n) f) atTop (𝓝 0) := by
  intro htend
  rcases Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hf)
    (1 / 4) (by norm_num) with ⟨δ, hδ, huc⟩
  let η₀ := min (1 / 5) (δ / 3); have hη₀_pos : 0 < η₀ := by positivity
  have hne (n : ℕ) : {ε : ℝ | 0 < ε ∧ ∃ (i : PinchedCircle n → X) (j : X → PinchedCircle n),
      IsGHApprox ε i ∧ IsGHApprox ε j ∧
      ec0Dist (f ∘ i) (i ∘ pinchedDoublingMap n) < ENNReal.ofReal ε ∧
      ec0Dist (j ∘ f) (pinchedDoublingMap n ∘ j) < ENNReal.ofReal ε}.Nonempty := by
    let x₀ : X := Classical.arbitrary X; let D := Metric.diam (univ : Set X)
    have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
    have hD (z₁ z₂ : X) : dist z₁ z₂ ≤ D :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z₁) (mem_univ z₂)
    let M := D + 10; have hM_pos : 0 < M := by positivity
    refine ⟨M, hM_pos, fun _ ↦ x₀, fun _ ↦ pinchedUpperPt n, ?_, ?_, ?_, ?_⟩
    · rw [isGHApprox_iff]
      refine ⟨hM_pos, (edistortionOn_le_of_forall (c := 6) fun y₁ _ y₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by dsimp [M]; linarith)),
        eq_univ_iff_forall.mpr fun z ↦ ?_⟩
      · simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
        exact dist_pinchedCircle_le_six n y₁ y₂
      · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
        exact ⟨x₀, ⟨pinchedUpperPt n, rfl⟩, Metric.mem_ball.mpr (by dsimp [M]; linarith [hD z x₀])⟩
    · rw [isGHApprox_iff]
      refine ⟨hM_pos, (edistortionOn_le_of_forall (c := D) fun z₁ _ z₂ _ ↦ ?_).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by dsimp [M]; linarith)),
        eq_univ_iff_forall.mpr fun y ↦ ?_⟩
      · simp only [dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]; exact hD z₁ z₂
      · rw [epsTube_eq_biUnion_ball, mem_iUnion₂]
        have hyd := dist_pinchedCircle_le_six n y (pinchedUpperPt n)
        exact ⟨pinchedUpperPt n, ⟨x₀, rfl⟩, Metric.mem_ball.mpr (by dsimp [M]; linarith)⟩
    · exact (ec0Dist_le_of_forall (c := D) fun _ ↦ hD (f x₀) x₀).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by dsimp [M]; linarith))
    · exact (ec0Dist_le_of_forall (c := 6) fun _ ↦ dist_pinchedCircle_le_six n _ _).trans_lt
        (ENNReal.ofReal_lt_ofReal_iff hM_pos |>.mpr (by dsimp [M]; linarith))
  rcases ((htend.eventually (Iio_mem_nhds hη₀_pos)).and
    (tendsto_two_mul_pinchedNeckWidth.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3)))).exists
    with ⟨n, hc0_lt, hw_lt⟩
  rw [c0GHDist_def] at hc0_lt
  have hbdd : BddBelow {ε : ℝ | 0 < ε ∧ ∃ (i : PinchedCircle n → X) (j : X → PinchedCircle n),
      IsGHApprox ε i ∧ IsGHApprox ε j ∧
      ec0Dist (f ∘ i) (i ∘ pinchedDoublingMap n) < ENNReal.ofReal ε ∧
      ec0Dist (j ∘ f) (pinchedDoublingMap n ∘ j) < ENNReal.ofReal ε} := ⟨0, fun _ h ↦ h.1.le⟩
  rcases (csInf_lt_iff hbdd (hne n)).mp hc0_lt
    with ⟨η, ⟨hη_pos, i, _, hi, _, hec0, _⟩, hη_lt⟩
  rcases isGHApprox_iff.mp hi with ⟨-, hdis, -⟩
  let p := pinchedUpperPt n; let q := pinchedLowerPt n
  have hipq : dist (i p) (i q) < δ := by
    have hd := (abs_le.mp (abs_dist_sub_le_of_edistortion_le hη_pos.le hdis.le p q)).2
    linarith [min_le_right (1 / 5) (δ / 3), dist_pinchedUpperPt_pinchedLowerPt n]
  have hf_pq : dist (f (i p)) (f (i q)) < 1 / 4 := huc hipq
  have hp_eq := dist_le_of_ec0Dist_le hη_pos.le hec0.le p
  have hq_eq := dist_le_of_ec0Dist_le hη_pos.le hec0.le q
  dsimp only [Function.comp_apply] at hp_eq hq_eq
  have hifn_lt :
      dist (i (pinchedDoublingMap n p)) (i (pinchedDoublingMap n q)) < 1 / 4 + 2 * η := by
    linarith [dist_triangle (i (pinchedDoublingMap n p)) (f (i p)) (i (pinchedDoublingMap n q)),
      dist_triangle (f (i p)) (f (i q)) (i (pinchedDoublingMap n q)),
      dist_comm (i (pinchedDoublingMap n p)) (f (i p))]
  have hifn_ge : 3 / 2 - η ≤ dist (i (pinchedDoublingMap n p)) (i (pinchedDoublingMap n q)) := by
    have hd := (abs_le.mp (abs_dist_sub_le_of_edistortion_le hη_pos.le hdis.le
      (pinchedDoublingMap n p) (pinchedDoublingMap n q))).1
    linarith [three_halves_le_dist_pinchedDoublingMap n]
  linarith [min_le_left (1 / 5) (δ / 3)]

/-- No continuous self-map `f : LimitPinchedCircle → LimitPinchedCircle` is a `c0GHDist`-limit of
`pinchedDoublingMap n`. -/
theorem not_tendsto_c0GHDist_limitPinchedCircle (f : LimitPinchedCircle → LimitPinchedCircle)
    (hf : Continuous f) :
    ¬ Tendsto (fun n ↦ c0GHDist (pinchedDoublingMap n) f) atTop (𝓝 0) := by
  have : CompactSpace LimitPinchedCircle :=
    isCompact_iff_compactSpace.mp (isCompact_range (continuous_barbellCircleMap 0))
  have : Nonempty LimitPinchedCircle := ⟨limitBridgePt⟩
  exact not_tendsto_c0GHDist_pinchedDoublingMap f hf

/-- For every pointed metric space `(X, x)` and map `f : X → X` continuous at `x`, the pointed
systems `(PinchedCircle n, pinchedUpperPt n, pinchedDoublingMap n)` do not converge to `(X, x, f)`
in `pointedC0GHEDist`. -/
theorem not_tendsto_pointedC0GHEDist_pinchedDoublingMap {X : Type*} [MetricSpace X] (x : X)
    (f : X → X) (hf : ContinuousAt f x) :
    ¬ Tendsto
      (fun n ↦ pointedC0GHEDist (pinchedUpperPt n) (pinchedDoublingMap n) x f) atTop (𝓝 0) := by
  intro htend
  rcases Metric.continuousAt_iff.mp hf (1 / 4) (by norm_num) with ⟨δ, hδ, hcont⟩
  let η₀ := min (1 / 7) (δ / 3); have hη₀_pos : 0 < η₀ := by positivity
  have hnhds : Iio (ENNReal.ofReal η₀) ∈ 𝓝 (0 : ℝ≥0∞) :=
    Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη₀_pos)
  rcases ((htend.eventually hnhds).and
    (tendsto_two_mul_pinchedNeckWidth.eventually (Iio_mem_nhds (by positivity : 0 < δ / 3)))).exists
    with ⟨n, hed_lt, hw_lt⟩
  change (⨅ (ε : ℝ) (_ : IsPointedC0GHAdmissible ε (pinchedUpperPt n) (pinchedDoublingMap n) x f),
      ENNReal.ofReal ε) < ENNReal.ofReal η₀ at hed_lt
  rcases iInf_lt_iff.mp hed_lt with ⟨η, hη'⟩
  rcases iInf_lt_iff.mp hη' with ⟨hadm, hη_lt'⟩
  rcases isPointedC0GHAdmissible_iff.mp hadm with ⟨hη_pos, i, _, hi₂, _, hec0, _⟩
  have hη_lt : η < η₀ := (ENNReal.ofReal_lt_ofReal_iff hη₀_pos).mp hη_lt'
  have hη_le7 : η < 1 / 7 := hη_lt.trans_le (min_le_left _ _)
  have hball_all (w : PinchedCircle n) : w ∈ Metric.ball (pinchedUpperPt n) (1 / η) := by
    rw [Metric.mem_ball]
    have hgt : 7 < 1 / η := (lt_one_div (by norm_num) hη_pos).mpr hη_le7
    linarith [dist_pinchedCircle_le_six n w (pinchedUpperPt n)]
  rcases isPointedGHApprox_iff.mp (isTwoPointedGHApprox_iff.mp hi₂).1 with ⟨-, hip, hdis, -⟩
  let p := pinchedUpperPt n; let q := pinchedLowerPt n
  have hiq_x : dist (i q) x < δ := by
    rw [← hip]
    have hd := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hη_pos.le hdis.le
      (hball_all q) (hball_all p))).2
    linarith [min_le_right (1 / 7) (δ / 3), dist_comm q p, dist_pinchedUpperPt_pinchedLowerPt n]
  have hfq : dist (f (i q)) (f x) < 1 / 4 := hcont hiq_x
  have hp_eq := dist_le_of_elocalC0Dist_le hη_pos.le hec0.le (hball_all p)
  have hq_eq := dist_le_of_elocalC0Dist_le hη_pos.le hec0.le (hball_all q)
  dsimp only [Function.comp_apply] at hp_eq hq_eq
  have hip' : i p = x := hip
  rw [hip'] at hp_eq
  have hifn_lt :
      dist (i (pinchedDoublingMap n p)) (i (pinchedDoublingMap n q)) < 1 / 4 + 2 * η := by
    linarith [dist_triangle (i (pinchedDoublingMap n p)) (f x) (i (pinchedDoublingMap n q)),
      dist_triangle (f x) (f (i q)) (i (pinchedDoublingMap n q)),
      dist_comm (f x) (f (i q)), dist_comm (f (i q)) (i (pinchedDoublingMap n q))]
  have hifn_ge : 3 / 2 - η ≤ dist (i (pinchedDoublingMap n p)) (i (pinchedDoublingMap n q)) := by
    have hd := (abs_le.mp (abs_dist_sub_le_of_edistortionOn_le hη_pos.le hdis.le
      (hball_all (pinchedDoublingMap n p)) (hball_all (pinchedDoublingMap n q)))).1
    linarith [three_halves_le_dist_pinchedDoublingMap n]
  linarith

end Papers.arxiv_2204_06649
