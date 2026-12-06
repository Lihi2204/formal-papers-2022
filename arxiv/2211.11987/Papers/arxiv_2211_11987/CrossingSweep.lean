module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrè van Renssen, Yuan Sha, Yucheng Sun,
   Sampson Wong, "The Tight Spanning Ratio of the Rectangle Delaunay Triangulation",
   arXiv:2211.11987v1, https://arxiv.org/abs/2211.11987. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11987.CrossingSequence

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructive Homothet Sweep for Crossing Sequences

This module constructs `CrossingSequence L P u v` unconditionally (`exists_crossingSequence`)
whenever `P` is in general position, `u = 0`, `v = (x, y)` satisfies `0 < x`, `0 < y < L * x`,
`R(u, v)` is empty of `P`, and `(u, v)` is not an edge of `rectDelaunayGraph L P`.

The construction uses purely finite `Finset.exists_min_image` sweeps (no planar-topology
black boxes) and terminates by strict monotonicity of the intersection parameter `t(h, l)`
along `uv`.

## Main results

* `exists_crossingSequence`: constructs a `CrossingSequence L P u v` (`main.tex:111-120`).
-/

public section

namespace Papers.arxiv_2211_11987

section SweepConstruction

variable {L : ℝ} {P : Finset Point2D}

/-- Crossing parameter `t(h, l) ∈ (0, 1)` where segment `l h` intersects `0 — v`. -/
private noncomputable def crossingParam (v h l : Point2D) : ℝ :=
  (l 0 * h 1 - h 0 * l 1) / (v 0 * (h 1 - l 1) - v 1 * (h 0 - l 0))

private theorem crossingParam_denom_pos {v h l : Point2D}
    (hvx : 0 < v 0) (hvy : 0 < v 1)
    (hhxv : h 0 < v 0) (hhy : v 1 < h 1)
    (hlx : 0 < l 0) (hly : l 1 < 0) :
    0 < v 0 * (h 1 - l 1) - v 1 * (h 0 - l 0) := by
  have h1 : v 1 * h 0 < v 0 * h 1 := by nlinarith
  have h2 : v 0 * l 1 < v 1 * l 0 := by nlinarith
  linarith

private theorem crossingParam_lt_of_replace_h {v h l w : Point2D}
    (hvx : 0 < v 0) (hvy : 0 < v 1)
    (hhxv : h 0 < v 0) (hhy : v 1 < h 1)
    (hlx : 0 < l 0) (hly : l 1 < 0)
    (hwxv : w 0 < v 0) (hwy : v 1 < w 1)
    (hcr : cross2D (h - l) (w - l) < 0) :
    crossingParam v h l < crossingParam v w l := by
  unfold crossingParam
  have hd1 := crossingParam_denom_pos hvx hvy hhxv hhy hlx hly
  have hd2 := crossingParam_denom_pos hvx hvy hwxv hwy hlx hly
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdet_vl : v 0 * l 1 - v 1 * l 0 < 0 := by nlinarith
  have hcr' : (h 0 - l 0) * (w 1 - l 1) - (h 1 - l 1) * (w 0 - l 0) < 0 := by
    simpa [cross2D_eq_det, PiLp.sub_apply] using hcr
  have hid : (l 0 * w 1 - w 0 * l 1) * (v 0 * (h 1 - l 1) - v 1 * (h 0 - l 0)) -
      (l 0 * h 1 - h 0 * l 1) * (v 0 * (w 1 - l 1) - v 1 * (w 0 - l 0)) =
      (v 0 * l 1 - v 1 * l 0) * ((h 0 - l 0) * (w 1 - l 1) - (h 1 - l 1) * (w 0 - l 0)) := by
    ring
  nlinarith

private theorem crossingParam_lt_of_replace_l {v h l w : Point2D}
    (hvx : 0 < v 0) (hvy : 0 < v 1)
    (hhxv : h 0 < v 0) (hhy : v 1 < h 1)
    (hlx : 0 < l 0) (hly : l 1 < 0)
    (hwx : 0 < w 0) (hwy : w 1 < 0)
    (hcr : cross2D (h - l) (w - l) < 0) :
    crossingParam v h l < crossingParam v h w := by
  unfold crossingParam
  have hd1 := crossingParam_denom_pos hvx hvy hhxv hhy hlx hly
  have hd2 := crossingParam_denom_pos hvx hvy hhxv hhy hwx hwy
  rw [div_lt_div_iff₀ hd1 hd2]
  have hdet_vh : 0 < v 0 * h 1 - v 1 * h 0 := by nlinarith
  have hcr' : (h 0 - l 0) * (w 1 - l 1) - (h 1 - l 1) * (w 0 - l 0) < 0 := by
    simpa [cross2D_eq_det, PiLp.sub_apply] using hcr
  have hid : (w 0 * h 1 - h 0 * w 1) * (v 0 * (h 1 - l 1) - v 1 * (h 0 - l 0)) -
      (l 0 * h 1 - h 0 * l 1) * (v 0 * (h 1 - w 1) - v 1 * (h 0 - w 0)) =
      -(v 0 * h 1 - v 1 * h 0) * ((h 0 - l 0) * (w 1 - l 1) - (h 1 - l 1) * (w 0 - l 0)) := by
    ring
  nlinarith

/-- Any point `p ∈ P` with `0 < p 0 < v 0` lies either below `y = 0` or above `y = v 1` when
`R(0, v)` is empty and `P` is in general position. -/
private theorem classify_between_x (hgp : InGeneralPosition L P)
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hempty : IsEmptyRectBetween P u.1 v.1) {p : Point2D} (hp : p ∈ P)
    (hx1 : 0 < p 0) (hx2 : p 0 < v.1 0) :
    p 1 < 0 ∨ v.1 1 < p 1 := by
  have hpu : p ≠ u.1 := fun h ↦ by rw [h, hu0] at hx1; simp at hx1
  have hpv : p ≠ v.1 := fun h ↦ by rw [h] at hx2; exact lt_irrefl _ hx2
  have hpyu : p 1 ≠ 0 := by
    have := hgp.distinct_y hp u.2 hpu; rwa [hu0, PiLp.zero_apply] at this
  have hpyv : p 1 ≠ v.1 1 := hgp.distinct_y hp v.2 hpv
  have hnot := hempty p hp
  simp only [mem_rectBetweenInterior_iff, hu0, PiLp.zero_apply,
    min_eq_left hvx.le, max_eq_right hvx.le, min_eq_left hvy.le, max_eq_right hvy.le] at hnot
  rcases lt_or_gt_of_ne hpyu with h1 | h1
  · exact Or.inl h1
  · rcases lt_or_gt_of_ne hpyv with h2 | h2
    · exact absurd ⟨hx1, hx2, h1, h2⟩ hnot
    · exact Or.inr h2

/-- Step 1 of the sweep: construct the initial empty homothet `R₁` with `u = 0` on its W side and
boundary vertices `h₁ ∈ (0, x_v) × (y_v, ∞)`, `l₁ ∈ (0, x_v) × (-∞, 0)`. -/
private theorem exists_firstHomothet (hL : 0 < L) (hgp : InGeneralPosition L P)
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hslope : v.1 1 < L * v.1 0) (hempty : IsEmptyRectBetween P u.1 v.1)
    (hnoedge : ¬(rectDelaunayGraph L P).Adj u v) :
    ∃ (R₁ : Homothet L) (h₁ l₁ : P),
      R₁.IsEmpty P ∧ u.1 ∈ R₁.boundarySet ∧ h₁.1 ∈ R₁.boundarySet ∧ l₁.1 ∈ R₁.boundarySet ∧
      0 < h₁.1 0 ∧ h₁.1 0 < v.1 0 ∧ v.1 1 < h₁.1 1 ∧
      0 < l₁.1 0 ∧ l₁.1 0 < v.1 0 ∧ l₁.1 1 < 0 := by
  classical
  let x := v.1 0
  let y := v.1 1
  let Plo := P.filter fun p ↦ 0 < p 0 ∧ p 0 < x ∧ p 1 < 0
  let Phi := P.filter fun p ↦ 0 < p 0 ∧ p 0 < x ∧ y < p 1
  let score : Point2D × Point2D → ℝ := fun pq ↦ max (max (pq.1 0) (pq.2 0)) ((pq.2 1 - pq.1 1) / L)
  have hne_pairs : (Plo ×ˢ Phi).Nonempty ∧ ∃ pq ∈ Plo ×ˢ Phi, score pq < x := by
    by_contra hno
    have hall : ∀ p ∈ Plo, ∀ q ∈ Phi, x ≤ (q 1 - p 1) / L := by
      intro p hp q hq
      have hmem : (p, q) ∈ Plo ×ˢ Phi := Finset.mem_product.mpr ⟨hp, hq⟩
      have hge : x ≤ score (p, q) := by
        by_contra hlt; push Not at hlt
        exact hno ⟨⟨(p, q), hmem⟩, (p, q), hmem, hlt⟩
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      simp only [score, le_max_iff] at hge
      rcases hge with (h1 | h2) | h3
      · linarith [hp'.2.1]
      · linarith [hq'.2.1]
      · exact h3
    let yS : ℝ :=
      if h : Plo.Nonempty then max (y - L * x) (Plo.sup' h (fun p ↦ p 1)) else y - L * x
    have hyS_ge_base : y - L * x ≤ yS := by
      simp only [yS]
      split_ifs with h
      · exact le_max_left _ _
      · exact le_rfl
    have hyS_le_0 : yS ≤ 0 := by
      simp only [yS]
      split_ifs with h
      · refine max_le (by linarith) ?_
        rw [Finset.sup'_le_iff]
        intro p hp; exact (Finset.mem_filter.mp hp).2.2.2.le
      · linarith
    have hyS_ge_lo : ∀ p ∈ Plo, p 1 ≤ yS := by
      intro p hp
      have hne : Plo.Nonempty := ⟨p, hp⟩
      simp only [yS, hne, ↓reduceDIte]
      exact le_trans (Finset.le_sup' (fun r : Point2D ↦ r 1) hp) (le_max_right _ _)
    have hyS_le_hi : ∀ q ∈ Phi, yS + L * x ≤ q 1 := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      simp only [yS]
      split_ifs with h
      · have hmax : max (y - L * x) (Plo.sup' h (fun p ↦ p 1)) ≤ q 1 - L * x := by
          refine max_le (by linarith [hq'.2.2]) ?_
          rw [Finset.sup'_le_iff]
          intro p hp
          have := (le_div_iff₀ hL).mp (hall p hp q hq)
          linarith
        linarith
      · linarith [hq'.2.2]
    let H : Homothet L := ⟨0, yS, x, hvx⟩
    have huv_ne : u ≠ v := fun h ↦ by
      have hx0 : u.1 0 = v.1 0 := congrArg (fun q : P ↦ q.1 0) h
      rw [hu0] at hx0; simp at hx0; linarith
    apply hnoedge
    refine rectDelaunayGraph_adj.mpr ⟨huv_ne, H, ?_, ?_, ?_⟩
    · intro p hp hint
      rcases hint with ⟨hx1, hx2, hy1, hy2⟩
      simp only [H, Homothet.xE_eq_add_width, Homothet.yN_eq_add_mul_width,
        zero_add] at hx1 hx2 hy1 hy2
      rcases classify_between_x hgp hu0 hvx hvy hempty hp hx1 hx2 with hlo | hhi
      · have hp' : p ∈ Plo := Finset.mem_filter.mpr ⟨hp, hx1, hx2, hlo⟩
        linarith [hyS_ge_lo p hp']
      · have hq' : p ∈ Phi := Finset.mem_filter.mpr ⟨hp, hx1, hx2, hhi⟩
        linarith [hyS_le_hi p hq']
    · refine (H.mem_boundarySet_iff hL u.1).mpr (Or.inl ?_)
      exact ⟨by rw [hu0]; rfl, by rw [hu0]; simpa [H] using hyS_le_0,
        by rw [hu0]; simp only [PiLp.zero_apply, H, Homothet.yN_eq_add_mul_width]; linarith⟩
    · refine (H.mem_boundarySet_iff hL v.1).mpr (Or.inr (Or.inl ?_))
      exact ⟨by simp [H, Homothet.xE_eq_add_width, x], by simp only [H]; linarith,
        by simp only [H, Homothet.yN_eq_add_mul_width]; linarith⟩
  obtain ⟨pq₀, hpq₀_mem, hpq₀_min⟩ := Finset.exists_min_image (Plo ×ˢ Phi) score hne_pairs.1
  let s₁ := score pq₀
  obtain ⟨pq_lt, hpq_lt_mem, hpq_lt⟩ := hne_pairs.2
  have hs₁_lt_x : s₁ < x := lt_of_le_of_lt (hpq₀_min pq_lt hpq_lt_mem) hpq_lt
  have hl₀_mem := (Finset.mem_product.mp hpq₀_mem).1
  have hh₀_mem := (Finset.mem_product.mp hpq₀_mem).2
  have hl₀' := Finset.mem_filter.mp hl₀_mem
  have hh₀' := Finset.mem_filter.mp hh₀_mem
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le hl₀'.2.1 (le_trans (le_max_left _ _) (le_max_left _ _))
  let Slo := Plo.filter fun p ↦ p 0 < s₁
  let Shi := Phi.filter fun q ↦ q 0 < s₁
  have hcompat : ∀ p ∈ Slo, ∀ q ∈ Shi, p 1 ≤ q 1 - L * s₁ := by
    intro p hp q hq
    have hp1 := Finset.mem_filter.mp hp
    have hq1 := Finset.mem_filter.mp hq
    have hle := hpq₀_min (p, q) (Finset.mem_product.mpr ⟨hp1.1, hq1.1⟩)
    simp only [score, le_max_iff] at hle
    rcases hle with (h1 | h2) | h3
    · linarith [hp1.2]
    · linarith [hq1.2]
    · have := (le_div_iff₀ hL).mp h3
      linarith
  have hempty_of : ∀ yS : ℝ, (∀ p ∈ Slo, p 1 ≤ yS) → (∀ q ∈ Shi, yS + L * s₁ ≤ q 1) →
      (⟨0, yS, s₁, hs₁_pos⟩ : Homothet L).IsEmpty P := by
    intro yS hlo hhi p hp hint
    rcases hint with ⟨hx1, hx2, hy1, hy2⟩
    simp only [Homothet.xE_eq_add_width, Homothet.yN_eq_add_mul_width, zero_add] at hx1 hx2 hy1 hy2
    rcases classify_between_x hgp hu0 hvx hvy hempty hp hx1 (hx2.trans hs₁_lt_x) with hpl | hph
    · exact not_lt.mpr (hlo p (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hp, hx1, hx2.trans hs₁_lt_x, hpl⟩, hx2⟩)) hy1
    · exact not_lt.mpr (hhi p (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hp, hx1, hx2.trans hs₁_lt_x, hph⟩, hx2⟩)) hy2
  have hl₀_le : pq₀.1 0 ≤ s₁ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hh₀_le : pq₀.2 0 ≤ s₁ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hdiff_le : (pq₀.2 1 - pq₀.1 1) / L ≤ s₁ := le_max_right _ _
  have hdiff_le' : pq₀.2 1 - pq₀.1 1 ≤ L * s₁ := by
    have := (div_le_iff₀ hL).mp hdiff_le; linarith
  by_cases hheq : pq₀.2 0 = s₁
  · have hl_lt : pq₀.1 0 < s₁ := by
      refine lt_of_le_of_ne hl₀_le fun heq ↦ ?_
      have hne : pq₀.1 ≠ pq₀.2 := fun h ↦ by
        have h1 : pq₀.1 1 = pq₀.2 1 := congrArg (fun p : Point2D ↦ p 1) h
        linarith [hl₀'.2.2.2, hh₀'.2.2.2]
      exact hgp.distinct_x hl₀'.1 hh₀'.1 hne (heq.trans hheq.symm)
    have hSlo_ne : Slo.Nonempty := ⟨pq₀.1, Finset.mem_filter.mpr ⟨hl₀_mem, hl_lt⟩⟩
    obtain ⟨l₁, hl₁_mem, hl₁_max⟩ := Finset.exists_max_image Slo (fun p ↦ p 1) hSlo_ne
    have hl₁_f := Finset.mem_filter.mp hl₁_mem
    have hl₁_p := Finset.mem_filter.mp hl₁_f.1
    let R₁ : Homothet L := ⟨0, l₁ 1, s₁, hs₁_pos⟩
    have hl₀_le_l₁ : pq₀.1 1 ≤ l₁ 1 := hl₁_max pq₀.1 (Finset.mem_filter.mpr ⟨hl₀_mem, hl_lt⟩)
    refine ⟨R₁, ⟨pq₀.2, hh₀'.1⟩, ⟨l₁, hl₁_p.1⟩, ?_, ?_, ?_, ?_,
      hh₀'.2.1, hh₀'.2.2.1, hh₀'.2.2.2, hl₁_p.2.1, hl₁_p.2.2.1, hl₁_p.2.2.2⟩
    · exact hempty_of (l₁ 1) (fun p hp ↦ hl₁_max p hp)
        (fun q hq ↦ by linarith [hcompat l₁ hl₁_mem q hq])
    · refine (R₁.mem_boundarySet_iff hL u.1).mpr (Or.inl ?_)
      exact ⟨by rw [hu0]; rfl, by rw [hu0]; simpa using hl₁_p.2.2.2.le,
        by rw [hu0]; simp only [PiLp.zero_apply, R₁,
          Homothet.yN_eq_add_mul_width]; linarith [hh₀'.2.2.2]⟩
    · refine (R₁.mem_boundarySet_iff hL pq₀.2).mpr (Or.inr (Or.inl ?_))
      exact ⟨by simpa [R₁, Homothet.xE_eq_add_width] using hheq,
        by simp only [R₁]; linarith [hl₁_p.2.2.2, hh₀'.2.2.2],
        by simp only [R₁, Homothet.yN_eq_add_mul_width]; linarith⟩
    · refine (R₁.mem_boundarySet_iff hL l₁).mpr (Or.inr (Or.inr (Or.inl ?_)))
      exact ⟨hl₁_p.2.1.le, by simpa [R₁, Homothet.xE_eq_add_width] using hl₁_f.2.le, rfl⟩
  · by_cases hleq : pq₀.1 0 = s₁
    · have hh_lt : pq₀.2 0 < s₁ := lt_of_le_of_ne hh₀_le hheq
      have hShi_ne : Shi.Nonempty := ⟨pq₀.2, Finset.mem_filter.mpr ⟨hh₀_mem, hh_lt⟩⟩
      obtain ⟨h₁, hh₁_mem, hh₁_min⟩ := Finset.exists_min_image Shi (fun q ↦ q 1) hShi_ne
      have hh₁_f := Finset.mem_filter.mp hh₁_mem
      have hh₁_p := Finset.mem_filter.mp hh₁_f.1
      let R₁ : Homothet L := ⟨0, h₁ 1 - L * s₁, s₁, hs₁_pos⟩
      have hh₁_le_h₀ : h₁ 1 ≤ pq₀.2 1 := hh₁_min pq₀.2 (Finset.mem_filter.mpr ⟨hh₀_mem, hh_lt⟩)
      refine ⟨R₁, ⟨h₁, hh₁_p.1⟩, ⟨pq₀.1, hl₀'.1⟩, ?_, ?_, ?_, ?_,
        hh₁_p.2.1, hh₁_p.2.2.1, hh₁_p.2.2.2, hl₀'.2.1, hl₀'.2.2.1, hl₀'.2.2.2⟩
      · exact hempty_of (h₁ 1 - L * s₁)
          (fun p hp ↦ hcompat p hp h₁ hh₁_mem)
          (fun q hq ↦ by linarith [hh₁_min q hq])
      · refine (R₁.mem_boundarySet_iff hL u.1).mpr (Or.inl ?_)
        exact ⟨by rw [hu0]; rfl,
          by rw [hu0]; simp only [PiLp.zero_apply, R₁]; linarith [hl₀'.2.2.2],
          by rw [hu0]; simp only [PiLp.zero_apply, R₁,
            Homothet.yN_eq_add_mul_width]; linarith [hh₁_p.2.2.2]⟩
      · refine (R₁.mem_boundarySet_iff hL h₁).mpr (Or.inr (Or.inr (Or.inr ?_)))
        exact ⟨hh₁_p.2.1.le, by simpa [R₁, Homothet.xE_eq_add_width] using hh₁_f.2.le,
          by simp only [R₁, Homothet.yN_eq_add_mul_width]; ring⟩
      · refine (R₁.mem_boundarySet_iff hL pq₀.1).mpr (Or.inr (Or.inl ?_))
        exact ⟨by simpa [R₁, Homothet.xE_eq_add_width] using hleq,
          by simp only [R₁]; linarith,
          by simp only [R₁, Homothet.yN_eq_add_mul_width]; linarith [hl₀'.2.2.2, hh₁_p.2.2.2]⟩
    · have hl_lt : pq₀.1 0 < s₁ := lt_of_le_of_ne hl₀_le hleq
      have hh_lt : pq₀.2 0 < s₁ := lt_of_le_of_ne hh₀_le hheq
      have hdiff_eq : pq₀.2 1 - pq₀.1 1 = L * s₁ := by
        have h1 : s₁ = (pq₀.2 1 - pq₀.1 1) / L := by
          rcases max_choice (max (pq₀.1 0) (pq₀.2 0)) ((pq₀.2 1 - pq₀.1 1) / L) with hm | hm
          · exfalso
            rcases max_choice (pq₀.1 0) (pq₀.2 0) with hm' | hm'
            · exact hleq (hm'.symm.trans hm.symm)
            · exact hheq (hm'.symm.trans hm.symm)
          · exact hm
        rw [h1, mul_div_cancel₀ _ hL.ne']
      let R₁ : Homothet L := ⟨0, pq₀.1 1, s₁, hs₁_pos⟩
      have hl₀_Slo : pq₀.1 ∈ Slo := Finset.mem_filter.mpr ⟨hl₀_mem, hl_lt⟩
      have hh₀_Shi : pq₀.2 ∈ Shi := Finset.mem_filter.mpr ⟨hh₀_mem, hh_lt⟩
      refine ⟨R₁, ⟨pq₀.2, hh₀'.1⟩, ⟨pq₀.1, hl₀'.1⟩, ?_, ?_, ?_, ?_,
        hh₀'.2.1, hh₀'.2.2.1, hh₀'.2.2.2, hl₀'.2.1, hl₀'.2.2.1, hl₀'.2.2.2⟩
      · exact hempty_of (pq₀.1 1)
          (fun p hp ↦ by linarith [hcompat p hp pq₀.2 hh₀_Shi])
          (fun q hq ↦ by linarith [hcompat pq₀.1 hl₀_Slo q hq])
      · refine (R₁.mem_boundarySet_iff hL u.1).mpr (Or.inl ?_)
        exact ⟨by rw [hu0]; rfl,
          by rw [hu0]; simpa using hl₀'.2.2.2.le,
          by rw [hu0]; simp only [PiLp.zero_apply, R₁,
            Homothet.yN_eq_add_mul_width]; linarith [hh₀'.2.2.2]⟩
      · refine (R₁.mem_boundarySet_iff hL pq₀.2).mpr (Or.inr (Or.inr (Or.inr ?_)))
        exact ⟨hh₀'.2.1.le, by simpa [R₁, Homothet.xE_eq_add_width] using hh_lt.le,
          by simp only [R₁, Homothet.yN_eq_add_mul_width]; linarith⟩
      · refine (R₁.mem_boundarySet_iff hL pq₀.1).mpr (Or.inr (Or.inr (Or.inl ?_)))
        exact ⟨hl₀'.2.1.le, by simpa [R₁, Homothet.xE_eq_add_width] using hl_lt.le, rfl⟩

/-- In any homothet `R` containing `h, l, wL ∈ ∂R` with `l 0 < h 0`, `l 1 < h 1`, and
`cross2D (h - l) (wL - l) > 0`, we cannot have `R.xW = l 0` and `R.yN = h 1` simultaneously. -/
private theorem not_sideW_and_sideN_of_left (hL : 0 < L) (hgp : InGeneralPosition L P)
    {R : Homothet L} {h l wL : P}
    (hxl : l.1 0 < h.1 0) (hyl : l.1 1 < h.1 1)
    (hhc : h.1 ∈ R.closedSet) (hlc : l.1 ∈ R.closedSet)
    (hw_ne_h : wL ≠ h) (hw_ne_l : wL ≠ l)
    (hwB : wL.1 ∈ R.boundarySet)
    (hcr : 0 < cross2D (h.1 - l.1) (wL.1 - l.1)) :
    ¬ (R.xW = l.1 0 ∧ R.yN = h.1 1) := by
  rintro ⟨hxW, hyN⟩
  simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
  rcases (R.mem_boundarySet_iff hL wL.1).mp hwB with hW | hE | hS | hN
  · exact hgp.distinct_x wL.2 l.2 (Subtype.coe_ne_coe.mpr hw_ne_l) (hW.1.trans hxW)
  · have hxge : h.1 0 ≤ wL.1 0 := by linarith [hhc.2.1, hE.1]
    nlinarith [hE.2.2]
  · have hyle : wL.1 1 ≤ l.1 1 := by linarith [hlc.2.2.1, hS.2.2]
    have hxge : l.1 0 ≤ wL.1 0 := by linarith [hS.1]
    nlinarith
  · exact hgp.distinct_y wL.2 h.2 (Subtype.coe_ne_coe.mpr hw_ne_h) (hN.2.2.trans hyN)

/-- Steep forward sweep step when `l.1 0 < h.1 0`. -/
private theorem nextHomothet_steep_lt (hL : 0 < L) (hgp : InGeneralPosition L P)
    {R : Homothet L} {h l wL v : P}
    (hxl : l.1 0 < h.1 0) (hyl : l.1 1 < h.1 1)
    (hsteep : L * (h.1 0 - l.1 0) < h.1 1 - l.1 1)
    (hR_emp : R.IsEmpty P)
    (hhB : h.1 ∈ R.boundarySet) (hlB : l.1 ∈ R.boundarySet) (hwB : wL.1 ∈ R.boundarySet)
    (hw_ne_h : wL ≠ h) (hw_ne_l : wL ≠ l)
    (hcr : 0 < cross2D (h.1 - l.1) (wL.1 - l.1))
    (hvx : h.1 0 < v.1 0) (hvyl : l.1 1 < v.1 1) (hvyh : v.1 1 < h.1 1) :
    ∃ (R' : Homothet L) (w : P),
      R'.IsEmpty P ∧ h.1 ∈ R'.boundarySet ∧ l.1 ∈ R'.boundarySet ∧ w.1 ∈ R'.boundarySet ∧
      w ≠ h ∧ w ≠ l ∧ l.1 0 < w.1 0 ∧ w.1 0 ≤ v.1 0 ∧
      cross2D (h.1 - l.1) (w.1 - l.1) < 0 := by
  classical
  have hhc := hhB.1
  have hlc := hlB.1
  have h_ne_l : h ≠ l := fun heq ↦ by rw [heq] at hxl; exact lt_irrefl _ hxl
  have hw₀_pos : 0 < (h.1 1 - l.1 1) / L := div_pos (by linarith) hL
  let w₀ := (h.1 1 - l.1 1) / L
  have hdx_lt_w₀ : h.1 0 - l.1 0 < w₀ := (lt_div_iff₀ hL).mpr (by linarith)
  have hR_yS : R.yS = l.1 1 := by
    rcases (R.mem_boundarySet_iff hL l.1).mp hlB with hW | hE | hS | hN
    · exfalso
      rcases (R.mem_boundarySet_iff hL h.1).mp hhB with hhW | hhE | hhS | hhN
      · linarith [hhW.1, hW.1]
      · have hwidth : R.width = h.1 0 - l.1 0 := by
          have : h.1 0 = R.xW + R.width := hhE.1; linarith [hW.1]
        have hht : h.1 1 - l.1 1 ≤ L * R.width := by
          have : h.1 1 ≤ R.yS + L * R.width := hhc.2.2.2; linarith [hlc.2.2.1]
        rw [hwidth] at hht; linarith
      · linarith [hhS.2.2, hlc.2.2.1]
      · exact not_sideW_and_sideN_of_left hL hgp hxl hyl hhc hlc hw_ne_h hw_ne_l hwB hcr
          ⟨hW.1.symm, hhN.2.2.symm⟩
    · exfalso; linarith [hE.1, hhc.2.1]
    · exact hS.2.2.symm
    · exfalso; linarith [hN.2.2, hhc.2.2.2]
  have hR_xE_le : R.xE ≤ l.1 0 + w₀ := by
    rcases (R.mem_boundarySet_iff hL h.1).mp hhB with hhW | hhE | hhS | hhN
    · exfalso; linarith [hhW.1, hlc.1]
    · linarith [hhE.1, hdx_lt_w₀]
    · exfalso; linarith [hhS.2.2, hlc.2.2.1]
    · have hwidth : R.width = w₀ := by
        have h1 : L * R.width = h.1 1 - l.1 1 := by
          have : h.1 1 = R.yS + L * R.width := hhN.2.2; linarith [hR_yS]
        exact eq_div_of_mul_eq hL.ne' (by linarith)
      have hxE : R.xE = R.xW + R.width := rfl
      linarith [hlc.1, hwidth]
  have hR_xE_lt_v : R.xE < v.1 0 := by
    by_contra hge; push Not at hge
    rcases lt_or_eq_of_le hge with hlt | heq
    · exact hR_emp v.1 v.2
        ⟨by linarith [hlc.1], hlt, by linarith [hlc.2.2.1], by linarith [hhc.2.2.2]⟩
    · have hvB : v.1 ∈ R.boundarySet := (R.mem_boundarySet_iff hL v.1).mpr
        (Or.inr (Or.inl ⟨heq, by linarith [hlc.2.2.1], by linarith [hhc.2.2.2]⟩))
      have hv_ne_h : v.1 ≠ h.1 := fun eq ↦ by rw [eq] at hvx; exact lt_irrefl _ hvx
      have hv_ne_l : v.1 ≠ l.1 := fun eq ↦ by rw [eq] at hvx; linarith
      have hcr_v : cross2D (h.1 - l.1) (v.1 - l.1) < 0 := by
        simp only [cross2D_eq_det, PiLp.sub_apply]; nlinarith
      have hw_ne_v : wL.1 ≠ v.1 := fun eq ↦ by rw [eq] at hcr; linarith
      rcases hgp.no_four_on_boundary R h.2 l.2 wL.2 v.2 hhB hlB hwB hvB with
        e | e | e | e | e | e
      · exact h_ne_l (Subtype.ext e)
      · exact hw_ne_h (Subtype.ext e.symm)
      · exact hv_ne_h e.symm
      · exact hw_ne_l (Subtype.ext e.symm)
      · exact hv_ne_l e.symm
      · exact hw_ne_v e
  let Q := P.filter fun p ↦ p ≠ h.1 ∧ p ≠ l.1 ∧ l.1 0 < p 0 ∧ p 1 < h.1 1 ∧
    (R.xE < p 0 ∨ p 1 < l.1 1)
  have hvQ : v.1 ∈ Q := Finset.mem_filter.mpr
    ⟨v.2, fun eq ↦ by linarith [congrArg (fun p : Point2D ↦ p 0) eq],
      fun eq ↦ by linarith [congrArg (fun p : Point2D ↦ p 0) eq],
      by linarith, hvyh, Or.inl hR_xE_lt_v⟩
  let tStar : Point2D → ℝ := fun p ↦
    if l.1 1 ≤ p 1 then p 0 else max (p 0) (l.1 0 + (h.1 1 - p 1) / L)
  obtain ⟨w, hwQ, hw_min⟩ := Finset.exists_min_image Q tStar ⟨v.1, hvQ⟩
  have hw_f := Finset.mem_filter.mp hwQ
  let t₁ := tStar w
  have htStar_gt : ∀ p ∈ Q, R.xE < tStar p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [tStar]
    split_ifs with hy
    · rcases hp'.2.2.2.2 with h1 | h2
      · exact h1
      · linarith
    · push Not at hy
      have h1 : w₀ < (h.1 1 - p 1) / L := (div_lt_div_iff_of_pos_right hL).mpr (by linarith)
      exact lt_of_le_of_lt hR_xE_le (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have ht₁_gt : R.xE < t₁ := htStar_gt w hwQ
  have ht₁_le_v : t₁ ≤ v.1 0 := by
    have hle := hw_min v.1 hvQ
    have htv : tStar v.1 = v.1 0 := by simp [tStar, hvyl.le]
    linarith
  have hw_x_le : w 0 ≤ t₁ := by
    simp only [t₁, tStar]
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  have hw_le_v : w 0 ≤ v.1 0 := hw_x_le.trans ht₁_le_v
  have ht₁_gt_l : l.1 0 < t₁ := lt_of_lt_of_le hw_f.2.2.2.1 hw_x_le
  let R' : Homothet L :=
    if hle : t₁ ≤ l.1 0 + w₀ then ⟨t₁ - w₀, l.1 1, w₀, hw₀_pos⟩
    else ⟨l.1 0, h.1 1 - L * (t₁ - l.1 0), t₁ - l.1 0, sub_pos.mpr ht₁_gt_l⟩
  have hR'_xE : R'.xE = t₁ := by
    simp only [R']; split_ifs <;> simp [Homothet.xE_eq_add_width]
  have hR'_yN : R'.yN = h.1 1 := by
    simp only [R']; split_ifs
    · simp only [Homothet.yN_eq_add_mul_width, w₀, mul_div_cancel₀ _ hL.ne']; ring
    · simp only [Homothet.yN_eq_add_mul_width]; ring
  have hR'_xW_le : R'.xW ≤ l.1 0 := by
    simp only [R']
    split_ifs with hle
    · linarith
    · exact le_rfl
  have hR'_yS_le : R'.yS ≤ l.1 1 := by
    simp only [R']; split_ifs with hle
    · exact le_rfl
    · push Not at hle
      have : h.1 1 - l.1 1 < L * (t₁ - l.1 0) := by
        have := (div_lt_iff₀ hL).mp (by linarith : w₀ < t₁ - l.1 0); linarith
      linarith
  have hR'_xW_ge : R.xW ≤ R'.xW := by
    simp only [R']; split_ifs with hle
    · have : R.xW ≤ R.xE - w₀ := by
        have h1 : h.1 1 - l.1 1 ≤ R.yN - R.yS := by linarith [hhc.2.2.2, hlc.2.2.1]
        have h2 : L * R.width = R.yN - R.yS := by simp [Homothet.yN_eq_add_mul_width]
        have h3 : w₀ ≤ R.width := (div_le_iff₀ hL).mpr (by linarith)
        have hxE : R.xE = R.xW + R.width := rfl
        linarith
      linarith
    · exact hlc.1
  have hhB' : h.1 ∈ R'.boundarySet := by
    refine (R'.mem_boundarySet_iff hL h.1).mpr (Or.inr (Or.inr (Or.inr ?_)))
    exact ⟨by linarith, by rw [hR'_xE]; linarith [hhc.2.1], hR'_yN.symm⟩
  have hlB' : l.1 ∈ R'.boundarySet := by
    simp only [R']
    split_ifs with hle
    · refine ((Homothet.mk (t₁ - w₀) (l.1 1) w₀ hw₀_pos).mem_boundarySet_iff hL l.1).mpr
        (Or.inr (Or.inr (Or.inl ⟨by linarith,
          by simp [Homothet.xE_eq_add_width]; linarith [hhc.2.1], rfl⟩)))
    · push Not at hle
      have hyS : h.1 1 - L * (t₁ - l.1 0) ≤ l.1 1 := by
        have := (div_lt_iff₀ hL).mp (by linarith : w₀ < t₁ - l.1 0); linarith
      refine ((Homothet.mk (l.1 0) (h.1 1 - L * (t₁ - l.1 0)) (t₁ - l.1 0)
        (sub_pos.mpr ht₁_gt_l)).mem_boundarySet_iff hL l.1).mpr
        (Or.inl ⟨rfl, hyS, by simp [Homothet.yN_eq_add_mul_width]; linarith⟩)
  have hwB' : w ∈ R'.boundarySet := by
    have hmem_c : w ∈ R'.closedSet := by
      refine ⟨by linarith [hw_f.2.2.2.1], by rw [hR'_xE]; exact hw_x_le, ?_,
        by rw [hR'_yN]; exact hw_f.2.2.2.2.1.le⟩
      by_cases hy : l.1 1 ≤ w 1
      · exact hR'_yS_le.trans hy
      · push Not at hy
        have h1 : t₁ = max (w 0) (l.1 0 + (h.1 1 - w 1) / L) := by simp [t₁, tStar, not_le.mpr hy]
        have h2 : w₀ < (h.1 1 - w 1) / L := (div_lt_div_iff_of_pos_right hL).mpr (by linarith)
        have h3 : l.1 0 + (h.1 1 - w 1) / L ≤ t₁ := by rw [h1]; exact le_max_right _ _
        have hnotle : ¬ t₁ ≤ l.1 0 + w₀ := by linarith
        simp only [R', hnotle, ↓reduceDIte]
        have h4 := (div_le_iff₀ hL).mp (by linarith : (h.1 1 - w 1) / L ≤ t₁ - l.1 0)
        linarith
    refine ⟨hmem_c, fun hint ↦ ?_⟩
    rcases hint with ⟨_, hx2, hy1, _⟩
    rw [hR'_xE] at hx2
    by_cases hy : l.1 1 ≤ w 1
    · have : t₁ = w 0 := by simp [t₁, tStar, hy]
      linarith
    · push Not at hy
      have h1 : t₁ = max (w 0) (l.1 0 + (h.1 1 - w 1) / L) := by simp [t₁, tStar, not_le.mpr hy]
      have hnotle : ¬ t₁ ≤ l.1 0 + w₀ := by
        have h2 : w₀ < (h.1 1 - w 1) / L := (div_lt_div_iff_of_pos_right hL).mpr (by linarith)
        have h3 : l.1 0 + (h.1 1 - w 1) / L ≤ t₁ := by rw [h1]; exact le_max_right _ _
        linarith
      simp only [R', hnotle, ↓reduceDIte] at hy1
      rcases max_choice (w 0) (l.1 0 + (h.1 1 - w 1) / L) with hm | hm
      · linarith
      · have h3 : L * (t₁ - l.1 0) = h.1 1 - w 1 := by
          have : t₁ - l.1 0 = (h.1 1 - w 1) / L := by linarith
          rw [this, mul_div_cancel₀ _ hL.ne']
        linarith
  have hR'_emp : R'.IsEmpty P := by
    intro p hp hint
    rcases hint with ⟨hx1, hx2, hy1, hy2⟩
    rw [hR'_xE] at hx2; rw [hR'_yN] at hy2
    by_cases hpx : p 0 ≤ l.1 0
    · have hle : t₁ ≤ l.1 0 + w₀ := by
        by_contra hgt; simp only [R', hgt, ↓reduceDIte] at hx1; linarith
      have hyS' : R'.yS = l.1 1 := by simp [R', hle]
      exact hR_emp p hp ⟨lt_of_le_of_lt hR'_xW_ge hx1,
        by linarith [hhc.2.1], by linarith [hlc.2.2.1], by linarith [hhc.2.2.2]⟩
    · push Not at hpx
      by_cases hpQ : p ∈ Q
      · have hmin : t₁ ≤ tStar p := hw_min p hpQ
        by_cases hy : l.1 1 ≤ p 1
        · have : tStar p = p 0 := by simp [tStar, hy]
          linarith
        · push Not at hy
          have hts : tStar p = max (p 0) (l.1 0 + (h.1 1 - p 1) / L) := by
            simp [tStar, not_le.mpr hy]
          have hnotle : ¬ t₁ ≤ l.1 0 + w₀ := by
            by_contra hle; simp only [R', hle, ↓reduceDIte] at hy1; linarith
          simp only [R', hnotle, ↓reduceDIte] at hy1
          have hlt2 : l.1 0 + (h.1 1 - p 1) / L < t₁ := by
            have := (div_lt_iff₀ hL).mpr (by linarith : h.1 1 - p 1 < (t₁ - l.1 0) * L)
            linarith
          have : max (p 0) (l.1 0 + (h.1 1 - p 1) / L) < t₁ := max_lt hx2 hlt2
          linarith
      · have hp_ne_h : p ≠ h.1 := fun eq ↦ by rw [eq] at hy2; exact lt_irrefl _ hy2
        have hp_ne_l : p ≠ l.1 := fun eq ↦ by rw [eq] at hpx; exact lt_irrefl _ hpx
        have hnot_or : ¬ (R.xE < p 0 ∨ p 1 < l.1 1) := fun hor ↦
          hpQ (Finset.mem_filter.mpr ⟨hp, hp_ne_h, hp_ne_l, hpx, hy2, hor⟩)
        push Not at hnot_or
        have hpy_gt : l.1 1 < p 1 :=
          lt_of_le_of_ne hnot_or.2 (hgp.distinct_y hp l.2 hp_ne_l).symm
        have hpx_lt : p 0 < R.xE := by
          refine lt_of_le_of_ne hnot_or.1 fun heq ↦ ?_
          have hpB : p ∈ R.boundarySet := (R.mem_boundarySet_iff hL p).mpr
            (Or.inr (Or.inl ⟨heq, by linarith [hlc.2.2.1], by linarith [hhc.2.2.2]⟩))
          have hw_ne_p : wL.1 ≠ p := fun eq ↦ by
            rw [eq] at hcr; simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
            have : h.1 0 ≤ p 0 := by linarith [hhc.2.1]
            nlinarith
          rcases hgp.no_four_on_boundary R h.2 l.2 wL.2 hp hhB hlB hwB hpB with
            e | e | e | e | e | e
          · exact h_ne_l (Subtype.ext e)
          · exact hw_ne_h (Subtype.ext e.symm)
          · exact hp_ne_h e.symm
          · exact hw_ne_l (Subtype.ext e.symm)
          · exact hp_ne_l e.symm
          · exact hw_ne_p e
        exact hR_emp p hp ⟨by linarith [hlc.1], hpx_lt,
          by linarith [hlc.2.2.1], by linarith [hhc.2.2.2]⟩
  have hcr_w : cross2D (h.1 - l.1) (w - l.1) < 0 := by
    simp only [cross2D_eq_det, PiLp.sub_apply]
    rcases hw_f.2.2.2.2.2 with h1 | h2
    · have : h.1 0 < w 0 := lt_of_le_of_lt hhc.2.1 h1
      nlinarith [hw_f.2.2.2.2.1]
    · nlinarith [hw_f.2.2.2.1]
  exact ⟨R', ⟨w, hw_f.1⟩, hR'_emp, hhB', hlB', hwB',
    fun eq ↦ hw_f.2.1 (congrArg Subtype.val eq),
    fun eq ↦ hw_f.2.2.1 (congrArg Subtype.val eq),
    hw_f.2.2.2.1, hw_le_v, hcr_w⟩

/-- Phase invariant for a gentle edge `(l, h)` with `l 0 < h 0` and a third left vertex `wL`. -/
private theorem gentle_phase_lt (hL : 0 < L) (hgp : InGeneralPosition L P)
    {R : Homothet L} {h l wL : P}
    (hxl : l.1 0 < h.1 0) (hyl : l.1 1 < h.1 1)
    (hgentle : h.1 1 - l.1 1 ≤ L * (h.1 0 - l.1 0))
    (hhB : h.1 ∈ R.boundarySet) (hlB : l.1 ∈ R.boundarySet) (hwB : wL.1 ∈ R.boundarySet)
    (hw_ne_h : wL ≠ h) (hw_ne_l : wL ≠ l)
    (hcr : 0 < cross2D (h.1 - l.1) (wL.1 - l.1)) :
    R.xE = h.1 0 ∧ l.1 1 - R.yS ≤ L * (h.1 0 - l.1 0) - (h.1 1 - l.1 1) ∧
      R.yS + L * (h.1 0 - l.1 0) ≤ R.yN := by
  have hhc := hhB.1
  have hlc := hlB.1
  have hR_xE : R.xE = h.1 0 := by
    rcases (R.mem_boundarySet_iff hL h.1).mp hhB with hhW | hhE | hhS | hhN
    · exfalso; linarith [hhW.1, hlc.1]
    · exact hhE.1.symm
    · exfalso; linarith [hhS.2.2, hlc.2.2.1]
    · exfalso
      rcases (R.mem_boundarySet_iff hL l.1).mp hlB with hlW | hlE | hlS | hlN
      · exact not_sideW_and_sideN_of_left hL hgp hxl hyl hhc hlc hw_ne_h hw_ne_l hwB hcr
          ⟨hlW.1.symm, hhN.2.2.symm⟩
      · linarith [hlE.1, hhc.2.1]
      · have hwidth_ge : h.1 0 - l.1 0 ≤ R.width := by
          have : h.1 0 ≤ R.xW + R.width := hhc.2.1; linarith [hlc.1]
        have hht : L * R.width = h.1 1 - l.1 1 := by
          have : h.1 1 = R.yS + L * R.width := hhN.2.2; linarith [hlS.2.2]
        have hwidth_eq : R.width = h.1 0 - l.1 0 := by nlinarith
        have hxW_eq : R.xW = l.1 0 := by
          have : h.1 0 ≤ R.xW + R.width := hhc.2.1; linarith [hlc.1, hwidth_eq]
        exact not_sideW_and_sideN_of_left hL hgp hxl hyl hhc hlc hw_ne_h hw_ne_l hwB hcr
          ⟨hxW_eq, hhN.2.2.symm⟩
      · linarith [hlN.2.2, hhc.2.2.2]
  have hs₀_le : l.1 1 - R.yS ≤ L * (h.1 0 - l.1 0) - (h.1 1 - l.1 1) := by
    rcases (R.mem_boundarySet_iff hL l.1).mp hlB with hlW | hlE | hlS | hlN
    · have hwidth : R.width = h.1 0 - l.1 0 := by
        have : R.xW + R.width = h.1 0 := hR_xE; linarith [hlW.1]
      have hyN : R.yS + L * (h.1 0 - l.1 0) = R.yN := by
        simp only [Homothet.yN_eq_add_mul_width, hwidth]
      linarith [hhc.2.2.2]
    · exfalso; linarith [hlE.1, hhc.2.1]
    · linarith [hlS.2.2]
    · exfalso; linarith [hlN.2.2, hhc.2.2.2]
  have hR_yN_ge : R.yS + L * (h.1 0 - l.1 0) ≤ R.yN := by
    have hwidth : h.1 0 - l.1 0 ≤ R.width := by
      have : R.xW + R.width = h.1 0 := hR_xE; linarith [hlc.1]
    have : L * (h.1 0 - l.1 0) ≤ L * R.width := by nlinarith
    simp only [Homothet.yN_eq_add_mul_width]; linarith
  exact ⟨hR_xE, hs₀_le, hR_yN_ge⟩

/-- Gentle forward sweep step when `l.1 0 < h.1 0`. -/
private theorem nextHomothet_gentle_lt (hL : 0 < L) (hgp : InGeneralPosition L P)
    {R : Homothet L} {h l wL v : P}
    (hxl : l.1 0 < h.1 0) (hyl : l.1 1 < h.1 1)
    (hgentle : h.1 1 - l.1 1 ≤ L * (h.1 0 - l.1 0))
    (hR_emp : R.IsEmpty P)
    (hhB : h.1 ∈ R.boundarySet) (hlB : l.1 ∈ R.boundarySet) (hwB : wL.1 ∈ R.boundarySet)
    (hw_ne_h : wL ≠ h) (hw_ne_l : wL ≠ l)
    (hcr : 0 < cross2D (h.1 - l.1) (wL.1 - l.1))
    (hvx : h.1 0 < v.1 0) (hvyl : l.1 1 < v.1 1) (hvyh : v.1 1 < h.1 1) :
    ∃ (R' : Homothet L) (w : P),
      R'.IsEmpty P ∧ h.1 ∈ R'.boundarySet ∧ l.1 ∈ R'.boundarySet ∧ w.1 ∈ R'.boundarySet ∧
      w ≠ h ∧ w ≠ l ∧ l.1 0 < w.1 0 ∧ w.1 0 ≤ v.1 0 ∧
      cross2D (h.1 - l.1) (w.1 - l.1) < 0 := by
  classical
  have hhc := hhB.1
  have hlc := hlB.1
  have h_ne_l : h ≠ l := fun heq ↦ by rw [heq] at hxl; exact lt_irrefl _ hxl
  obtain ⟨hR_xE, hs₀_le, hR_yN_ge⟩ :=
    gentle_phase_lt hL hgp hxl hyl hgentle hhB hlB hwB hw_ne_h hw_ne_l hcr
  have hdx_pos : 0 < h.1 0 - l.1 0 := sub_pos.mpr hxl
  set h₀ : ℝ := L * (h.1 0 - l.1 0)
  set s₀ : ℝ := l.1 1 - R.yS
  have hs₀_nonneg : 0 ≤ s₀ := sub_nonneg.mpr hlc.2.2.1
  set Q := P.filter fun p ↦ p ≠ h.1 ∧ p ≠ l.1 ∧ l.1 0 < p 0 ∧ p 1 < h.1 1 ∧
    (h.1 0 < p 0 ∨ p 1 < R.yS)
  have hvQ : v.1 ∈ Q := Finset.mem_filter.mpr
    ⟨v.2, fun eq ↦ by linarith [congrArg (fun p : Point2D ↦ p 0) eq],
      fun eq ↦ by linarith [congrArg (fun p : Point2D ↦ p 0) eq],
      by linarith, hvyh, Or.inl hvx⟩
  let sStar : Point2D → ℝ := fun p ↦
    if p 0 ≤ h.1 0 then l.1 1 - p 1 else max (l.1 1 - p 1) (L * (p 0 - l.1 0) - (h.1 1 - l.1 1))
  obtain ⟨w, hwQ, hw_min⟩ := Finset.exists_min_image Q sStar ⟨v.1, hvQ⟩
  have hw_f := Finset.mem_filter.mp hwQ
  obtain ⟨s₁, hs₁_def⟩ : ∃ s, s = sStar w := ⟨sStar w, rfl⟩
  have hsStar_gt : ∀ p ∈ Q, s₀ < sStar p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [sStar]
    split_ifs with hx
    · rcases hp'.2.2.2.2 with h1 | h2
      · linarith
      · linarith
    · push Not at hx
      have : h₀ < L * (p 0 - l.1 0) := by nlinarith
      exact lt_of_le_of_lt hs₀_le (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hs₁_gt : s₀ < s₁ := hs₁_def ▸ hsStar_gt w hwQ
  have hs₁_pos : 0 < s₁ := lt_of_le_of_lt hs₀_nonneg hs₁_gt
  have hs_v : sStar v.1 = L * (v.1 0 - l.1 0) - (h.1 1 - l.1 1) := by
    simp only [sStar, not_le.mpr hvx, ↓reduceIte]
    apply max_eq_right
    have : h₀ < L * (v.1 0 - l.1 0) := by nlinarith
    linarith
  have hs₁_le_v : s₁ ≤ L * (v.1 0 - l.1 0) - (h.1 1 - l.1 1) := by
    have := hw_min v.1 hvQ; linarith
  have hw_y_ge : l.1 1 - s₁ ≤ w 1 := by
    rw [hs₁_def]; simp only [sStar]
    split_ifs
    · linarith
    · linarith [le_max_left (l.1 1 - w 1) (L * (w 0 - l.1 0) - (h.1 1 - l.1 1))]
  have hwidth3_pos : 0 < (h.1 1 - l.1 1 + s₁) / L := div_pos (by linarith) hL
  obtain ⟨R', hR'_def⟩ : ∃ R' : Homothet L, R' =
      if hle : s₁ ≤ h₀ - (h.1 1 - l.1 1) then ⟨l.1 0, l.1 1 - s₁, h.1 0 - l.1 0, hdx_pos⟩
      else ⟨l.1 0, l.1 1 - s₁, (h.1 1 - l.1 1 + s₁) / L, hwidth3_pos⟩ := ⟨_, rfl⟩
  have hR'_xW : R'.xW = l.1 0 := by rw [hR'_def]; split_ifs <;> rfl
  have hR'_yS : R'.yS = l.1 1 - s₁ := by rw [hR'_def]; split_ifs <;> rfl
  have hR'_xE_case1 : s₁ ≤ h₀ - (h.1 1 - l.1 1) → R'.xE = h.1 0 := fun hle ↦ by
    simp only [hR'_def, hle, ↓reduceDIte, Homothet.xE_eq_add_width]; ring
  have hR'_yN_case1 : s₁ ≤ h₀ - (h.1 1 - l.1 1) → R'.yN = l.1 1 - s₁ + h₀ := fun hle ↦ by
    simp only [hR'_def, hle, ↓reduceDIte, Homothet.yN_eq_add_mul_width, h₀]
  have hR'_xE_case2 : ¬ s₁ ≤ h₀ - (h.1 1 - l.1 1) →
      R'.xE = l.1 0 + (h.1 1 - l.1 1 + s₁) / L := fun hgt ↦ by
    simp only [hR'_def, hgt, ↓reduceDIte, Homothet.xE_eq_add_width]
  have hR'_yN_case2 : ¬ s₁ ≤ h₀ - (h.1 1 - l.1 1) → R'.yN = h.1 1 := fun hgt ↦ by
    simp only [hR'_def, hgt, ↓reduceDIte, Homothet.yN_eq_add_mul_width,
      mul_div_cancel₀ _ hL.ne']; ring
  have hR'_xE_ge : h.1 0 ≤ R'.xE := by
    by_cases hle : s₁ ≤ h₀ - (h.1 1 - l.1 1)
    · rw [hR'_xE_case1 hle]
    · rw [hR'_xE_case2 hle]
      have : h.1 0 - l.1 0 < (h.1 1 - l.1 1 + s₁) / L := (lt_div_iff₀ hL).mpr (by linarith)
      linarith
  have hR'_xE_le_v : R'.xE ≤ v.1 0 := by
    by_cases hle : s₁ ≤ h₀ - (h.1 1 - l.1 1)
    · rw [hR'_xE_case1 hle]; exact hvx.le
    · rw [hR'_xE_case2 hle]
      have : (h.1 1 - l.1 1 + s₁) / L ≤ v.1 0 - l.1 0 := (div_le_iff₀ hL).mpr (by linarith)
      linarith
  have hR'_yN_ge : h.1 1 ≤ R'.yN := by
    by_cases hle : s₁ ≤ h₀ - (h.1 1 - l.1 1)
    · rw [hR'_yN_case1 hle]; linarith
    · rw [hR'_yN_case2 hle]
  have hw_x_le : w 0 ≤ R'.xE := by
    by_cases hwx : w 0 ≤ h.1 0
    · exact hwx.trans hR'_xE_ge
    · push Not at hwx
      have h1 : s₁ = max (l.1 1 - w 1) (L * (w 0 - l.1 0) - (h.1 1 - l.1 1)) := by
        rw [hs₁_def]; simp [sStar, not_le.mpr hwx]
      have h2 : L * (w 0 - l.1 0) - (h.1 1 - l.1 1) ≤ s₁ := by rw [h1]; exact le_max_right _ _
      have hnotle : ¬ s₁ ≤ h₀ - (h.1 1 - l.1 1) := by
        have : h₀ < L * (w 0 - l.1 0) := by nlinarith
        linarith
      rw [hR'_xE_case2 hnotle]
      have := (le_div_iff₀ hL).mpr (by linarith : (w 0 - l.1 0) * L ≤ h.1 1 - l.1 1 + s₁)
      linarith
  have hw_le_v : w 0 ≤ v.1 0 := hw_x_le.trans hR'_xE_le_v
  have hlB' : l.1 ∈ R'.boundarySet := by
    refine (R'.mem_boundarySet_iff hL l.1).mpr (Or.inl ?_)
    exact ⟨hR'_xW.symm, by rw [hR'_yS]; linarith, by linarith⟩
  have hhB' : h.1 ∈ R'.boundarySet := by
    by_cases hle : s₁ ≤ h₀ - (h.1 1 - l.1 1)
    · refine (R'.mem_boundarySet_iff hL h.1).mpr (Or.inr (Or.inl ?_))
      exact ⟨(hR'_xE_case1 hle).symm, by rw [hR'_yS]; linarith, hR'_yN_ge⟩
    · refine (R'.mem_boundarySet_iff hL h.1).mpr (Or.inr (Or.inr (Or.inr ?_)))
      exact ⟨by rw [hR'_xW]; exact hxl.le, hR'_xE_ge, (hR'_yN_case2 hle).symm⟩
  have hwB' : w ∈ R'.boundarySet := by
    refine ⟨⟨by rw [hR'_xW]; exact hw_f.2.2.2.1.le, hw_x_le,
      by rw [hR'_yS]; exact hw_y_ge, by linarith [hw_f.2.2.2.2.1]⟩, fun hint ↦ ?_⟩
    rcases hint with ⟨_, hx2, hy1, _⟩
    rw [hR'_yS] at hy1
    by_cases hwx : w 0 ≤ h.1 0
    · have : s₁ = l.1 1 - w 1 := by rw [hs₁_def]; simp [sStar, hwx]
      linarith
    · push Not at hwx
      have h1 : s₁ = max (l.1 1 - w 1) (L * (w 0 - l.1 0) - (h.1 1 - l.1 1)) := by
        rw [hs₁_def]; simp [sStar, not_le.mpr hwx]
      have hnotle : ¬ s₁ ≤ h₀ - (h.1 1 - l.1 1) := by
        have : h₀ < L * (w 0 - l.1 0) := by nlinarith
        have h2 : L * (w 0 - l.1 0) - (h.1 1 - l.1 1) ≤ s₁ := by rw [h1]; exact le_max_right _ _
        linarith
      rw [hR'_xE_case2 hnotle] at hx2
      rcases max_choice (l.1 1 - w 1) (L * (w 0 - l.1 0) - (h.1 1 - l.1 1)) with hm | hm
      · linarith
      · have h3 : (h.1 1 - l.1 1 + s₁) / L = w 0 - l.1 0 := by
          have : h.1 1 - l.1 1 + s₁ = L * (w 0 - l.1 0) := by linarith
          rw [this, mul_div_cancel_left₀ _ hL.ne']
        linarith
  have hR'_emp : R'.IsEmpty P := by
    intro p hp hint
    rcases hint with ⟨hx1, hx2, hy1, hy2⟩
    rw [hR'_xW] at hx1; rw [hR'_yS] at hy1
    by_cases hpy : h.1 1 ≤ p 1
    · have hle : s₁ ≤ h₀ - (h.1 1 - l.1 1) := by
        by_contra hgt; rw [hR'_yN_case2 hgt] at hy2; linarith
      rw [hR'_xE_case1 hle] at hx2; rw [hR'_yN_case1 hle] at hy2
      exact hR_emp p hp ⟨by linarith [hlc.1], by linarith [hR_xE],
        by linarith [hlc.2.2.1], by linarith⟩
    · push Not at hpy
      by_cases hpQ : p ∈ Q
      · have hmin : s₁ ≤ sStar p := hs₁_def ▸ hw_min p hpQ
        by_cases hx : p 0 ≤ h.1 0
        · have hsp : sStar p = l.1 1 - p 1 := by simp [sStar, hx]
          linarith
        · push Not at hx
          have hsp : sStar p = max (l.1 1 - p 1) (L * (p 0 - l.1 0) - (h.1 1 - l.1 1)) := by
            simp [sStar, not_le.mpr hx]
          have hnotle : ¬ s₁ ≤ h₀ - (h.1 1 - l.1 1) := by
            by_contra hle; rw [hR'_xE_case1 hle] at hx2; linarith
          rw [hR'_xE_case2 hnotle] at hx2
          have hlt2 : L * (p 0 - l.1 0) - (h.1 1 - l.1 1) < s₁ := by
            have := (lt_div_iff₀ hL).mp (by linarith : p 0 - l.1 0 < (h.1 1 - l.1 1 + s₁) / L)
            linarith
          have hmax_lt : max (l.1 1 - p 1) (L * (p 0 - l.1 0) - (h.1 1 - l.1 1)) < s₁ :=
            max_lt (by linarith) hlt2
          exact not_lt.mpr (hmin.trans_eq hsp) hmax_lt
      · have hp_ne_h : p ≠ h.1 := fun eq ↦ by rw [eq] at hpy; exact lt_irrefl _ hpy
        have hp_ne_l : p ≠ l.1 := fun eq ↦ by rw [eq] at hx1; exact lt_irrefl _ hx1
        have hnot_or : ¬ (h.1 0 < p 0 ∨ p 1 < R.yS) := fun hor ↦
          hpQ (Finset.mem_filter.mpr ⟨hp, hp_ne_h, hp_ne_l, hx1, hpy, hor⟩)
        push Not at hnot_or
        have hpx_lt : p 0 < R.xE :=
          lt_of_le_of_ne (by linarith [hR_xE]) (by rw [hR_xE]; exact hgp.distinct_x hp h.2 hp_ne_h)
        have hpy_gt : R.yS < p 1 := by
          refine lt_of_le_of_ne hnot_or.2 fun heq ↦ ?_
          have hpB : p ∈ R.boundarySet := (R.mem_boundarySet_iff hL p).mpr
            (Or.inr (Or.inr (Or.inl ⟨by linarith [hlc.1], hpx_lt.le, heq.symm⟩)))
          have hw_ne_p : wL.1 ≠ p := fun eq ↦ by
            rw [eq] at hcr; simp only [cross2D_eq_det, PiLp.sub_apply] at hcr
            have hp1 : p 1 ≤ l.1 1 := by linarith only [heq, hlc.2.2.1]
            nlinarith only [hcr, hxl, hyl, hx1, hp1]
          rcases hgp.no_four_on_boundary R h.2 l.2 wL.2 hp hhB hlB hwB hpB with
            e | e | e | e | e | e
          · exact h_ne_l (Subtype.ext e)
          · exact hw_ne_h (Subtype.ext e.symm)
          · exact hp_ne_h e.symm
          · exact hw_ne_l (Subtype.ext e.symm)
          · exact hp_ne_l e.symm
          · exact hw_ne_p e
        exact hR_emp p hp ⟨by linarith only [hlc.1, hx1], hpx_lt, hpy_gt,
          by linarith only [hhc.2.2.2, hpy]⟩
  have hcr_w : cross2D (h.1 - l.1) (w - l.1) < 0 := by
    simp only [cross2D_eq_det, PiLp.sub_apply]
    rcases hw_f.2.2.2.2.2 with h1 | h2
    · nlinarith only [hxl, hyl, h1, hw_f.2.2.2.2.1]
    · have hw1 : w 1 < l.1 1 := lt_of_lt_of_le h2 hlc.2.2.1
      nlinarith only [hxl, hyl, hw_f.2.2.2.1, hw1]
  exact ⟨R', ⟨w, hw_f.1⟩, hR'_emp, hhB', hlB', hwB',
    fun eq ↦ hw_f.2.1 (congrArg Subtype.val eq),
    fun eq ↦ hw_f.2.2.1 (congrArg Subtype.val eq),
    hw_f.2.2.2.1, hw_le_v, hcr_w⟩

/-- Combined forward sweep step for both `l 0 < h 0` and `h 0 < l 0`, reducing `h 0 < l 0` via
the vertical reflection `reflectYTransform L`. -/
private theorem nextHomothet (hL : 0 < L) (hgp : InGeneralPosition L P)
    {R : Homothet L} {h l wL v : P}
    (hyl : l.1 1 < h.1 1)
    (hR_emp : R.IsEmpty P)
    (hhB : h.1 ∈ R.boundarySet) (hlB : l.1 ∈ R.boundarySet) (hwB : wL.1 ∈ R.boundarySet)
    (hw_ne_h : wL ≠ h) (hw_ne_l : wL ≠ l)
    (hcr : 0 < cross2D (h.1 - l.1) (wL.1 - l.1))
    (hhx_pos : 0 < h.1 0) (hlx_pos : 0 < l.1 0)
    (hhxv : h.1 0 < v.1 0) (hlxv : l.1 0 < v.1 0)
    (hvyl : l.1 1 < v.1 1) (hvyh : v.1 1 < h.1 1) :
    ∃ (R' : Homothet L) (w : P),
      R'.IsEmpty P ∧ h.1 ∈ R'.boundarySet ∧ l.1 ∈ R'.boundarySet ∧ w.1 ∈ R'.boundarySet ∧
      w ≠ h ∧ w ≠ l ∧ 0 < w.1 0 ∧ w.1 0 ≤ v.1 0 ∧
      cross2D (h.1 - l.1) (w.1 - l.1) < 0 := by
  have hne_hl : h.1 ≠ l.1 := fun eq ↦ by rw [eq] at hyl; exact lt_irrefl _ hyl
  rcases lt_or_gt_of_ne (hgp.distinct_x l.2 h.2 hne_hl.symm) with hxl | hxl
  · by_cases hst : L * (h.1 0 - l.1 0) < h.1 1 - l.1 1
    · obtain ⟨R', w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        nextHomothet_steep_lt hL hgp hxl hyl hst hR_emp hhB hlB hwB hw_ne_h hw_ne_l hcr
          hhxv hvyl hvyh
      exact ⟨R', w, h1, h2, h3, h4, h5, h6, hlx_pos.trans h7, h8, h9⟩
    · obtain ⟨R', w, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
        nextHomothet_gentle_lt hL hgp hxl hyl (not_lt.mp hst) hR_emp hhB hlB hwB hw_ne_h hw_ne_l
          hcr hhxv hvyl hvyh
      exact ⟨R', w, h1, h2, h3, h4, h5, h6, hlx_pos.trans h7, h8, h9⟩
  · let T := reflectYTransform L
    let P' := T.mapFinset P
    have hgp' := T.inGeneralPosition hgp
    let e := T.vertexEquiv P
    let h' := e l
    let l' := e h
    let wL' := e wL
    let v' := e v
    let R_ref := T.homothetEquiv R
    have h0 : ∀ q : P, (e q).1 0 = q.1 0 := fun q ↦ reflectYTransform_apply_zero L q.1
    have h1 : ∀ q : P, (e q).1 1 = -q.1 1 := fun q ↦ reflectYTransform_apply_one L q.1
    have hxl' : l'.1 0 < h'.1 0 := by rw [h0, h0]; exact hxl
    have hyl' : l'.1 1 < h'.1 1 := by rw [h1, h1]; linarith
    have hR_emp' : R_ref.IsEmpty P' := (T.isEmpty_iff R P).mpr hR_emp
    have hhB' : h'.1 ∈ R_ref.boundarySet := (T.mem_boundary_iff R l.1).mpr hlB
    have hlB' : l'.1 ∈ R_ref.boundarySet := (T.mem_boundary_iff R h.1).mpr hhB
    have hwB' : wL'.1 ∈ R_ref.boundarySet := (T.mem_boundary_iff R wL.1).mpr hwB
    have hw_ne_h' : wL' ≠ h' := fun eq ↦ hw_ne_l (e.injective eq)
    have hw_ne_l' : wL' ≠ l' := fun eq ↦ hw_ne_h (e.injective eq)
    have hcr' : 0 < cross2D (h'.1 - l'.1) (wL'.1 - l'.1) := by
      simp only [cross2D_eq_det, PiLp.sub_apply, h', l', wL', h0, h1] at hcr ⊢
      linarith
    have hvx' : h'.1 0 < v'.1 0 := by rw [h0, h0]; exact hlxv
    have hvyl' : l'.1 1 < v'.1 1 := by rw [h1, h1]; linarith
    have hvyh' : v'.1 1 < h'.1 1 := by rw [h1, h1]; linarith
    have hstep : ∃ (R'' : Homothet L) (w' : P'),
        R''.IsEmpty P' ∧ h'.1 ∈ R''.boundarySet ∧ l'.1 ∈ R''.boundarySet ∧ w'.1 ∈ R''.boundarySet ∧
        w' ≠ h' ∧ w' ≠ l' ∧ l'.1 0 < w'.1 0 ∧ w'.1 0 ≤ v'.1 0 ∧
        cross2D (h'.1 - l'.1) (w'.1 - l'.1) < 0 := by
      by_cases hst : L * (h'.1 0 - l'.1 0) < h'.1 1 - l'.1 1
      · exact nextHomothet_steep_lt hL hgp' hxl' hyl' hst hR_emp' hhB' hlB' hwB'
          hw_ne_h' hw_ne_l' hcr' hvx' hvyl' hvyh'
      · exact nextHomothet_gentle_lt hL hgp' hxl' hyl' (not_lt.mp hst) hR_emp' hhB' hlB' hwB'
          hw_ne_h' hw_ne_l' hcr' hvx' hvyl' hvyh'
    obtain ⟨R'', w', hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := hstep
    let R' := T.homothetEquiv.symm R''
    let w := e.symm w'
    have hR'_eq : T.homothetEquiv R' = R'' := Equiv.apply_symm_apply _ _
    have hw_eq : e w = w' := e.apply_symm_apply w'
    have hwt_eq : T.toEquiv w.1 = w'.1 := congrArg Subtype.val hw_eq
    have hw0 : w'.1 0 = w.1 0 := by rw [← hw_eq, h0]
    have hw1 : w'.1 1 = -w.1 1 := by rw [← hw_eq, h1]
    refine ⟨R', w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (T.isEmpty_iff R' P).mp (hR'_eq.symm ▸ hp1)
    · exact (T.mem_boundary_iff R' h.1).mp (hR'_eq.symm ▸ hp3)
    · exact (T.mem_boundary_iff R' l.1).mp (hR'_eq.symm ▸ hp2)
    · exact (T.mem_boundary_iff R' w.1).mp (by rw [hR'_eq, hwt_eq]; exact hp4)
    · exact fun eq ↦ hp6 (by rw [← hw_eq, eq])
    · exact fun eq ↦ hp5 (by rw [← hw_eq, eq])
    · rw [h0, hw0] at hp7; linarith
    · rw [h0, hw0] at hp8; exact hp8
    · simp only [cross2D_eq_det, PiLp.sub_apply, h', l', h0, h1, hw0, hw1] at hp9 ⊢
      linarith

/-- Auxiliary tail sequence starting at `(R₀, h₀, l₀)` (index 0) and terminating at `h m = v`,
`l m = l (m - 1)` (`m ≥ 1`). -/
private structure TailSeq (L : ℝ) (P : Finset Point2D) (v h₀ l₀ : P) (R₀ : Homothet L) where
  m : ℕ
  hm : 1 ≤ m
  rect : ℕ → Homothet L
  h : ℕ → P
  l : ℕ → P
  rect_zero : rect 0 = R₀
  h_zero : h 0 = h₀
  l_zero : l 0 = l₀
  h_last : h m = v
  l_last : l m = l (m - 1)
  rect_empty : ∀ i, 1 ≤ i → i ≤ m → (rect i).IsEmpty P
  h_on_bdry : ∀ i, 1 ≤ i → i ≤ m → (h i).1 ∈ (rect i).boundarySet
  l_on_bdry : ∀ i, 1 ≤ i → i ≤ m → (l i).1 ∈ (rect i).boundarySet
  prev_h_on_bdry : ∀ i, 1 ≤ i → i ≤ m → (h (i - 1)).1 ∈ (rect i).boundarySet
  prev_l_on_bdry : ∀ i, 1 ≤ i → i ≤ m → (l (i - 1)).1 ∈ (rect i).boundarySet
  h_bounds : ∀ i, i < m → 0 < (h i).1 0 ∧ (h i).1 0 < v.1 0 ∧ v.1 1 < (h i).1 1
  l_bounds : ∀ i, i < m → 0 < (l i).1 0 ∧ (l i).1 0 < v.1 0 ∧ (l i).1 1 < 0
  step_right : ∀ i, i < m →
    (h (i + 1) ≠ h i ∧ l (i + 1) = l i ∧
      cross2D ((h i).1 - (l i).1) ((h (i + 1)).1 - (l i).1) < 0) ∨
    (h (i + 1) = h i ∧ l (i + 1) ≠ l i ∧
      cross2D ((h i).1 - (l i).1) ((l (i + 1)).1 - (l i).1) < 0)

/-- Single-step `TailSeq` when the next hit vertex equals `v`. -/
private def tailSeqSingle {v h₀ l₀ : P} {R₀ R₁ : Homothet L}
    (hR₁ : R₁.IsEmpty P) (hhB₁ : h₀.1 ∈ R₁.boundarySet) (hlB₁ : l₀.1 ∈ R₁.boundarySet)
    (hvB₁ : v.1 ∈ R₁.boundarySet) (hv_ne : v ≠ h₀)
    (hcr : cross2D (h₀.1 - l₀.1) (v.1 - l₀.1) < 0)
    (hhBnd : 0 < h₀.1 0 ∧ h₀.1 0 < v.1 0 ∧ v.1 1 < h₀.1 1)
    (hlBnd : 0 < l₀.1 0 ∧ l₀.1 0 < v.1 0 ∧ l₀.1 1 < 0) :
    TailSeq L P v h₀ l₀ R₀ where
  m := 1
  hm := le_rfl
  rect := fun i ↦ if i = 0 then R₀ else R₁
  h := fun i ↦ if i = 0 then h₀ else v
  l := fun _ ↦ l₀
  rect_zero := rfl
  h_zero := rfl
  l_zero := rfl
  h_last := rfl
  l_last := rfl
  rect_empty := fun i hi1 hi2 ↦ by
    have hi : i = 1 := by omega
    rw [hi]; exact hR₁
  h_on_bdry := fun i hi1 hi2 ↦ by
    have hi : i = 1 := by omega
    rw [hi]; exact hvB₁
  l_on_bdry := fun i hi1 hi2 ↦ by
    have hi : i = 1 := by omega
    rw [hi]; exact hlB₁
  prev_h_on_bdry := fun i hi1 hi2 ↦ by
    have hi : i = 1 := by omega
    rw [hi]; exact hhB₁
  prev_l_on_bdry := fun i hi1 hi2 ↦ by
    have hi : i = 1 := by omega
    rw [hi]; exact hlB₁
  h_bounds := fun i hi ↦ by
    have hi0 : i = 0 := by omega
    rw [hi0]; exact hhBnd
  l_bounds := fun _ _ ↦ hlBnd
  step_right := fun i hi ↦ by
    have hi0 : i = 0 := by omega
    rw [hi0]; exact Or.inl ⟨hv_ne, rfl, hcr⟩

/-- Build a `TailSeq` by strong induction on the number of pairs in `P ×ˢ P` with strictly larger
crossing parameter `crossingParam v`. -/
private theorem exists_tailSeq (hL : 0 < L) (hgp : InGeneralPosition L P)
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hempty : IsEmptyRectBetween P u.1 v.1) :
    ∀ (n : ℕ) (h₀ l₀ wL : P) (R₀ : Homothet L),
      (by classical exact ((P ×ˢ P).filter fun pq ↦
        crossingParam v.1 h₀.1 l₀.1 < crossingParam v.1 pq.1 pq.2).card) ≤ n →
      R₀.IsEmpty P →
      h₀.1 ∈ R₀.boundarySet → l₀.1 ∈ R₀.boundarySet → wL.1 ∈ R₀.boundarySet →
      wL ≠ h₀ → wL ≠ l₀ →
      0 < cross2D (h₀.1 - l₀.1) (wL.1 - l₀.1) →
      (0 < h₀.1 0 ∧ h₀.1 0 < v.1 0 ∧ v.1 1 < h₀.1 1) →
      (0 < l₀.1 0 ∧ l₀.1 0 < v.1 0 ∧ l₀.1 1 < 0) →
      Nonempty (TailSeq L P v h₀ l₀ R₀) := by
  classical
  intro n
  induction n with
  | zero =>
    intro h₀ l₀ wL R₀ hcard hR₀ hhB hlB hwB hw_ne_h hw_ne_l hcr hhBnd hlBnd
    obtain ⟨R₁, w, hR₁, hhB₁, hlB₁, hwB₁, hw_ne_h₁, _, hwx_pos, hwx_le_v, hcr_w⟩ :=
      nextHomothet hL hgp (by linarith : l₀.1 1 < h₀.1 1) hR₀ hhB hlB hwB hw_ne_h hw_ne_l hcr
        hhBnd.1 hlBnd.1 hhBnd.2.1 hlBnd.2.1 (by linarith) hhBnd.2.2
    have hw_eq_v : w = v := by
      by_contra hne
      have hwx_lt : w.1 0 < v.1 0 :=
        lt_of_le_of_ne hwx_le_v (hgp.distinct_x w.2 v.2 (Subtype.coe_ne_coe.mpr hne))
      have hsplit := classify_between_x hgp hu0 hvx hvy hempty w.2 hwx_pos hwx_lt
      have hpos_card : 0 < ((P ×ˢ P).filter fun pq ↦
          crossingParam v.1 h₀.1 l₀.1 < crossingParam v.1 pq.1 pq.2).card := by
        rw [Finset.card_pos]
        rcases hsplit with hwy | hwy
        · exact ⟨(h₀.1, w.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₀.2, w.2⟩,
            crossingParam_lt_of_replace_l hvx hvy hhBnd.2.1 hhBnd.2.2
              hlBnd.1 hlBnd.2.2 hwx_pos hwy hcr_w⟩⟩
        · exact ⟨(w.1, l₀.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨w.2, l₀.2⟩,
            crossingParam_lt_of_replace_h hvx hvy hhBnd.2.1 hhBnd.2.2
              hlBnd.1 hlBnd.2.2 hwx_lt hwy hcr_w⟩⟩
      omega
    rw [hw_eq_v] at hwB₁ hw_ne_h₁ hcr_w
    exact ⟨tailSeqSingle hR₁ hhB₁ hlB₁ hwB₁ hw_ne_h₁ hcr_w hhBnd hlBnd⟩
  | succ n ih =>
    intro h₀ l₀ wL R₀ hcard hR₀ hhB hlB hwB hw_ne_h hw_ne_l hcr hhBnd hlBnd
    obtain ⟨R₁, w, hR₁, hhB₁, hlB₁, hwB₁, hw_ne_h₁, hw_ne_l₁, hwx_pos, hwx_le_v, hcr_w⟩ :=
      nextHomothet hL hgp (by linarith : l₀.1 1 < h₀.1 1) hR₀ hhB hlB hwB hw_ne_h hw_ne_l hcr
        hhBnd.1 hlBnd.1 hhBnd.2.1 hlBnd.2.1 (by linarith) hhBnd.2.2
    by_cases hwv : w = v
    · rw [hwv] at hwB₁ hw_ne_h₁ hcr_w
      exact ⟨tailSeqSingle hR₁ hhB₁ hlB₁ hwB₁ hw_ne_h₁ hcr_w hhBnd hlBnd⟩
    · have hwx_lt : w.1 0 < v.1 0 :=
        lt_of_le_of_ne hwx_le_v (hgp.distinct_x w.2 v.2 (Subtype.coe_ne_coe.mpr hwv))
      have hsplit := classify_between_x hgp hu0 hvx hvy hempty w.2 hwx_pos hwx_lt
      have hne_h₀l₀ : h₀ ≠ l₀ := fun eq ↦ by rw [eq] at hhBnd; linarith [hlBnd.2.2]
      have hprepend : ∀ (h₁ l₁ : P),
          ((h₁ = w ∧ l₁ = l₀) ∨ (h₁ = h₀ ∧ l₁ = w)) →
          Nonempty (TailSeq L P v h₁ l₁ R₁) → Nonempty (TailSeq L P v h₀ l₀ R₀) := by
        intro h₁ l₁ hcase ⟨T⟩
        refine ⟨{
          m := T.m + 1
          hm := by have := T.hm; omega
          rect := fun i ↦ if i = 0 then R₀ else T.rect (i - 1)
          h := fun i ↦ if i = 0 then h₀ else T.h (i - 1)
          l := fun i ↦ if i = 0 then l₀ else T.l (i - 1)
          rect_zero := rfl
          h_zero := rfl
          l_zero := rfl
          h_last := by simp [T.h_last]
          l_last := by
            have hm1 : T.m ≠ 0 := by have := T.hm; omega
            simp [hm1, T.l_last]
          rect_empty := fun i hi1 hi2 ↦ by
            by_cases hi : i = 1
            · subst hi; simp [T.rect_zero, hR₁]
            · have hi0 : i ≠ 0 := by omega
              simp only [hi0, ↓reduceIte]
              exact T.rect_empty (i - 1) (by omega) (by omega)
          h_on_bdry := fun i hi1 hi2 ↦ by
            by_cases hi : i = 1
            · subst hi; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, T.h_zero, T.rect_zero]
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hwB₁
              · exact hhB₁
            · have hi0 : i ≠ 0 := by omega
              simp only [hi0, ↓reduceIte]
              exact T.h_on_bdry (i - 1) (by omega) (by omega)
          l_on_bdry := fun i hi1 hi2 ↦ by
            by_cases hi : i = 1
            · subst hi; simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, T.l_zero, T.rect_zero]
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hlB₁
              · exact hwB₁
            · have hi0 : i ≠ 0 := by omega
              simp only [hi0, ↓reduceIte]
              exact T.l_on_bdry (i - 1) (by omega) (by omega)
          prev_h_on_bdry := fun i hi1 hi2 ↦ by
            by_cases hi : i = 1
            · subst hi; simp [T.rect_zero, hhB₁]
            · have hi0 : i ≠ 0 := by omega
              have hi1' : i - 1 ≠ 0 := by omega
              simp only [hi0, hi1', ↓reduceIte]
              exact T.prev_h_on_bdry (i - 1) (by omega) (by omega)
          prev_l_on_bdry := fun i hi1 hi2 ↦ by
            by_cases hi : i = 1
            · subst hi; simp [T.rect_zero, hlB₁]
            · have hi0 : i ≠ 0 := by omega
              have hi1' : i - 1 ≠ 0 := by omega
              simp only [hi0, hi1', ↓reduceIte]
              exact T.prev_l_on_bdry (i - 1) (by omega) (by omega)
          h_bounds := fun i hi ↦ by
            by_cases hi0 : i = 0
            · subst hi0; exact hhBnd
            · simp only [hi0, ↓reduceIte]; exact T.h_bounds (i - 1) (by omega)
          l_bounds := fun i hi ↦ by
            by_cases hi0 : i = 0
            · subst hi0; exact hlBnd
            · simp only [hi0, ↓reduceIte]; exact T.l_bounds (i - 1) (by omega)
          step_right := fun i hi ↦ by
            by_cases hi0 : i = 0
            · subst hi0
              simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                Nat.add_sub_cancel, T.h_zero, T.l_zero]
              rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hw_ne_h₁, rfl, hcr_w⟩
              · exact Or.inr ⟨rfl, hw_ne_l₁, hcr_w⟩
            · have hi1 : i + 1 ≠ 0 := Nat.succ_ne_zero i
              simp only [hi0, hi1, ↓reduceIte, Nat.add_sub_cancel]
              have hstep := T.step_right (i - 1) (by omega)
              have hsub : i - 1 + 1 = i := by omega
              rwa [hsub] at hstep
        }⟩
      rcases hsplit with hwy | hwy
      · have hlt_param := crossingParam_lt_of_replace_l hvx hvy hhBnd.2.1 hhBnd.2.2
          hlBnd.1 hlBnd.2.2 hwx_pos hwy hcr_w
        have hsub : ((P ×ˢ P).filter fun pq ↦
            crossingParam v.1 h₀.1 w.1 < crossingParam v.1 pq.1 pq.2) ⊂
            ((P ×ˢ P).filter fun pq ↦
            crossingParam v.1 h₀.1 l₀.1 < crossingParam v.1 pq.1 pq.2) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun pq hpq ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter] at hpq ⊢
            exact ⟨hpq.1, hlt_param.trans hpq.2⟩
          · have hmem : (h₀.1, w.1) ∈ (P ×ˢ P).filter fun pq ↦
                crossingParam v.1 h₀.1 l₀.1 < crossingParam v.1 pq.1 pq.2 :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₀.2, w.2⟩, hlt_param⟩
            rw [← heq] at hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        have hcard' : ((P ×ˢ P).filter fun pq ↦
            crossingParam v.1 h₀.1 w.1 < crossingParam v.1 pq.1 pq.2).card ≤ n := by
          have := Finset.card_lt_card hsub; omega
        have hcr1 : 0 < cross2D (h₀.1 - w.1) (l₀.1 - w.1) := by
          simp only [cross2D_eq_det, PiLp.sub_apply] at hcr_w ⊢; linarith
        exact hprepend h₀ w (Or.inr ⟨rfl, rfl⟩)
          (ih h₀ w l₀ R₁ hcard' hR₁ hhB₁ hwB₁ hlB₁ hne_h₀l₀.symm hw_ne_l₁.symm hcr1
            hhBnd ⟨hwx_pos, hwx_lt, hwy⟩)
      · have hlt_param := crossingParam_lt_of_replace_h hvx hvy hhBnd.2.1 hhBnd.2.2
          hlBnd.1 hlBnd.2.2 hwx_lt hwy hcr_w
        have hsub : ((P ×ˢ P).filter fun pq ↦
            crossingParam v.1 w.1 l₀.1 < crossingParam v.1 pq.1 pq.2) ⊂
            ((P ×ˢ P).filter fun pq ↦
            crossingParam v.1 h₀.1 l₀.1 < crossingParam v.1 pq.1 pq.2) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun pq hpq ↦ ?_, fun heq ↦ ?_⟩
          · simp only [Finset.mem_filter] at hpq ⊢
            exact ⟨hpq.1, hlt_param.trans hpq.2⟩
          · have hmem : (w.1, l₀.1) ∈ (P ×ˢ P).filter fun pq ↦
                crossingParam v.1 h₀.1 l₀.1 < crossingParam v.1 pq.1 pq.2 :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨w.2, l₀.2⟩, hlt_param⟩
            rw [← heq] at hmem
            exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
        have hcard' : ((P ×ˢ P).filter fun pq ↦
            crossingParam v.1 w.1 l₀.1 < crossingParam v.1 pq.1 pq.2).card ≤ n := by
          have := Finset.card_lt_card hsub; omega
        have hcr1 : 0 < cross2D (w.1 - l₀.1) (h₀.1 - l₀.1) := by
          simp only [cross2D_eq_det, PiLp.sub_apply] at hcr_w ⊢; linarith
        exact hprepend w l₀ (Or.inl ⟨rfl, rfl⟩)
          (ih w l₀ h₀ R₁ hcard' hR₁ hwB₁ hlB₁ hhB₁ hw_ne_h₁.symm hne_h₀l₀ hcr1
            ⟨hwx_pos, hwx_lt, hwy⟩ hlBnd)

/-- Unconditional constructive existence of `CrossingSequence L P u v` whenever `R(u, v)` is
empty and `(u, v)` is not an edge of `rectDelaunayGraph L P` (`main.tex:111-120`). -/
public theorem exists_crossingSequence (hL : 0 < L) (hgp : InGeneralPosition L P)
    {u v : P} (hu0 : u.1 = 0) (hvx : 0 < v.1 0) (hvy : 0 < v.1 1)
    (hslope : v.1 1 < L * v.1 0) (hempty : IsEmptyRectBetween P u.1 v.1)
    (hnoedge : ¬(rectDelaunayGraph L P).Adj u v) :
    Nonempty (CrossingSequence L P u v) := by
  classical
  obtain ⟨R₁, h₁, l₁, hR₁, huB, hh₁B, hl₁B, hh1, hh2, hh3, hl1, hl2, hl3⟩ :=
    exists_firstHomothet hL hgp hu0 hvx hvy hslope hempty hnoedge
  have hu_ne_h₁ : u ≠ h₁ := fun eq ↦ by rw [← eq, hu0] at hh1; simp at hh1
  have hu_ne_l₁ : u ≠ l₁ := fun eq ↦ by rw [← eq, hu0] at hl1; simp at hl1
  have hcr₁ : 0 < cross2D (h₁.1 - l₁.1) (u.1 - l₁.1) := by
    simp only [cross2D_eq_det, hu0, PiLp.sub_apply, PiLp.zero_apply]; nlinarith
  obtain ⟨T⟩ := exists_tailSeq hL hgp hu0 hvx hvy hempty
    (((P ×ˢ P).filter fun pq ↦
      crossingParam v.1 h₁.1 l₁.1 < crossingParam v.1 pq.1 pq.2).card)
    h₁ l₁ u R₁ le_rfl hR₁ hh₁B hl₁B huB hu_ne_h₁ hu_ne_l₁ hcr₁
    ⟨hh1, hh2, hh3⟩ ⟨hl1, hl2, hl3⟩
  refine ⟨{
    k := T.m + 1
    hk := by have := T.hm; omega
    rect := fun i ↦ if i = 0 then R₁ else T.rect (i - 1)
    h := fun i ↦ if i = 0 then u else T.h (i - 1)
    l := fun i ↦ if i = 0 then u else T.l (i - 1)
    h_zero := rfl
    l_zero := rfl
    h_last := by simp [T.h_last]
    l_last := by
      have hm1 : T.m ≠ 0 := by have := T.hm; omega
      simp [hm1, T.l_last]
    rect_empty := fun i hi1 hi2 ↦ by
      by_cases hi : i = 1
      · subst hi; simp [T.rect_zero, hR₁]
      · have hi0 : i ≠ 0 := by omega
        simp only [hi0, ↓reduceIte]
        exact T.rect_empty (i - 1) (by omega) (by omega)
    h_on_bdry := fun i hi1 hi2 ↦ by
      by_cases hi : i = 1
      · subst hi; simp [T.h_zero, T.rect_zero, hh₁B]
      · have hi0 : i ≠ 0 := by omega
        simp only [hi0, ↓reduceIte]
        exact T.h_on_bdry (i - 1) (by omega) (by omega)
    l_on_bdry := fun i hi1 hi2 ↦ by
      by_cases hi : i = 1
      · subst hi; simp [T.l_zero, T.rect_zero, hl₁B]
      · have hi0 : i ≠ 0 := by omega
        simp only [hi0, ↓reduceIte]
        exact T.l_on_bdry (i - 1) (by omega) (by omega)
    prev_h_on_bdry := fun i hi1 hi2 ↦ by
      by_cases hi : i = 1
      · subst hi; simp [T.rect_zero, huB]
      · have hi0 : i ≠ 0 := by omega
        have hi1' : i - 1 ≠ 0 := by omega
        simp only [hi0, hi1', ↓reduceIte]
        exact T.prev_h_on_bdry (i - 1) (by omega) (by omega)
    prev_l_on_bdry := fun i hi1 hi2 ↦ by
      by_cases hi : i = 1
      · subst hi; simp [T.rect_zero, huB]
      · have hi0 : i ≠ 0 := by omega
        have hi1' : i - 1 ≠ 0 := by omega
        simp only [hi0, hi1', ↓reduceIte]
        exact T.prev_l_on_bdry (i - 1) (by omega) (by omega)
    h_bounds := fun i hi1 hi2 ↦ by
      have hi0 : i ≠ 0 := by omega
      simp only [hi0, ↓reduceIte]
      exact T.h_bounds (i - 1) (by omega)
    l_bounds := fun i hi1 hi2 ↦ by
      have hi0 : i ≠ 0 := by omega
      simp only [hi0, ↓reduceIte]
      exact T.l_bounds (i - 1) (by omega)
    step_right := fun i hi1 hi2 ↦ by
      have hi0 : i ≠ 0 := by omega
      have hi1' : i + 1 ≠ 0 := Nat.succ_ne_zero i
      simp only [hi0, hi1', ↓reduceIte, Nat.add_sub_cancel]
      have hstep := T.step_right (i - 1) (by omega)
      have hsub : i - 1 + 1 = i := by omega
      rwa [hsub] at hstep
  }⟩

end SweepConstruction

end Papers.arxiv_2211_11987
