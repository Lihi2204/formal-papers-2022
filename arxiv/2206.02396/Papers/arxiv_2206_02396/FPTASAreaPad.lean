module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahideh Keikha, "Large $k$-gons in a 1.5D
   Terrain", arXiv:2206.02396, https://arxiv.org/abs/2206.02396. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02396.FPTASAreaPoly

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Minkowski Box-Padding Bound for Convex Polygon Area

This module proves the vertex-count-independent Minkowski box-padding inequality for the area of
strictly CCW convex polygons: if every vertex of `vs` lies within `[-δx, δx] × [-δy, δy]` of a
vertex of `ws`, then `polyArea vs ≤ polyArea ws + 2 * δx * H + 2 * δy * W`.

## Main results

* `Papers.arxiv_2206_02396.polyArea_le_add_box_pad`: exact Minkowski box-padding area bound
  independent of vertex count `k`.
-/

public section

namespace Papers.arxiv_2206_02396

open MeasureTheory Set

/-- Concave functions are nondecreasing to the left of a global maximum. -/
private theorem concaveOn_monotone_left {f : ℝ → ℝ} {a b xStar : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hxStar : xStar ∈ Icc a b)
    (hmax : ∀ x ∈ Icc a b, f x ≤ f xStar)
    {x₁ x₂ : ℝ} (hx₁ : a ≤ x₁) (h12 : x₁ ≤ x₂) (hx₂ : x₂ ≤ xStar) :
    f x₁ ≤ f x₂ := by
  by_cases heq : x₁ = xStar
  · have : x₁ = x₂ := by linarith
    rw [this]
  · have hlt : x₁ < xStar := lt_of_le_of_ne (h12.trans hx₂) heq
    set t := (x₂ - x₁) / (xStar - x₁)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h12) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hx₂ _)
    have hcomb : (1 - t) * x₁ + t * xStar = x₂ := by
      dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hc := hf.2 ⟨hx₁, (h12.trans hx₂).trans hxStar.2⟩ hxStar
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hle := hmax x₁ ⟨hx₁, (h12.trans hx₂).trans hxStar.2⟩
    nlinarith

/-- Concave functions are nonincreasing to the right of a global maximum. -/
private theorem concaveOn_antitone_right {f : ℝ → ℝ} {a b xStar : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (hxStar : xStar ∈ Icc a b)
    (hmax : ∀ x ∈ Icc a b, f x ≤ f xStar)
    {x₁ x₂ : ℝ} (hx₁ : xStar ≤ x₁) (h12 : x₁ ≤ x₂) (hx₂ : x₂ ≤ b) :
    f x₂ ≤ f x₁ := by
  by_cases heq : xStar = x₂
  · have : x₁ = x₂ := by linarith
    rw [this]
  · have hlt : xStar < x₂ := lt_of_le_of_ne (hx₁.trans h12) heq
    set t := (x₂ - x₁) / (x₂ - xStar)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr h12) (sub_pos.mpr hlt).le
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_left hx₁ _)
    have hcomb : t * xStar + (1 - t) * x₂ = x₁ := by
      dsimp only [t]; field_simp [(sub_pos.mpr hlt).ne']; ring
    have hc := hf.2 hxStar ⟨hxStar.1.trans (hx₁.trans h12), hx₂⟩
      ht0 (sub_nonneg.mpr ht1) (by ring)
    simp only [smul_eq_mul] at hc
    rw [hcomb] at hc
    have hle := hmax x₂ ⟨hxStar.1.trans (hx₁.trans h12), hx₂⟩
    nlinarith

/-- Helper for `polyArea_le_add_box_pad` when `ws` has at most 2 vertices (a point or segment). -/
private theorem polyArea_le_add_box_pad_le2 {vs ws : List Point}
    (hvs : IsCCWConvex vs) (hv3 : 3 ≤ vs.length)
    (hpos_w : 0 < ws.length) (hle2 : ws.length ≤ 2)
    {δx δy W H : ℝ} (hδx : 0 ≤ δx) (hδy : 0 ≤ δy) (hH : 0 ≤ H)
    (hspanX : ∀ p ∈ vs, ∀ q ∈ vs, p 0 - q 0 ≤ W)
    (hspanY : ∀ p ∈ ws, ∀ q ∈ ws, p 1 - q 1 ≤ H)
    (hclose_hull : ∀ p ∈ convexHull ℝ {r | r ∈ vs},
      ∃ q ∈ convexHull ℝ {r | r ∈ ws}, |p 0 - q 0| ≤ δx ∧ |p 1 - q 1| ≤ δy) :
    polyArea vs ≤ polyArea ws + 2 * δx * H + 2 * δy * W := by
  have hpos_v : 0 < vs.length := by omega
  set Kv := convexHull ℝ {p | p ∈ vs}
  set Kw := convexHull ℝ {q | q ∈ ws}
  set aV := Finset.univ.inf' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ (vs.get i) 0)
  set bV := Finset.univ.sup' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
    (fun i : Fin vs.length ↦ (vs.get i) 0)
  set aW := Finset.univ.inf' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
    (fun i : Fin ws.length ↦ (ws.get i) 0)
  set bW := Finset.univ.sup' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
    (fun i : Fin ws.length ↦ (ws.get i) 0)
  set yMinW := Finset.univ.inf' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
    (fun i : Fin ws.length ↦ (ws.get i) 1)
  set yMaxW := Finset.univ.sup' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
    (fun i : Fin ws.length ↦ (ws.get i) 1)
  obtain ⟨huV, hlV, hAV⟩ := polyArea_eq_integral_slice hvs hv3
  have habV : aV ≤ bV :=
    (Finset.inf'_le (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos_v⟩)).trans
      (Finset.le_sup' (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos_v⟩))
  have habW : aW ≤ bW :=
    (Finset.inf'_le (fun i : Fin ws.length ↦ (ws.get i) 0) (Finset.mem_univ ⟨0, hpos_w⟩)).trans
      (Finset.le_sup' (fun i : Fin ws.length ↦ (ws.get i) 0) (Finset.mem_univ ⟨0, hpos_w⟩))
  have hW_bd : bV - aV ≤ W := by
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
    have h1 : (vs.get iMin) 0 = aV := le_antisymm
      (Finset.le_inf' _ _ fun j _ ↦ hiMin j (Finset.mem_univ _))
      (Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iMin))
    have h2 : (vs.get iMax) 0 = bV := le_antisymm
      (Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iMax))
      (Finset.sup'_le _ _ fun j _ ↦ hiMax j (Finset.mem_univ _))
    rw [← h1, ← h2]
    exact hspanX _ (List.get_mem vs iMax) _ (List.get_mem vs iMin)
  have hH_bd : yMaxW - yMinW ≤ H := by
    obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
      (fun i : Fin ws.length ↦ (ws.get i) 1) ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
    obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ
      (fun i : Fin ws.length ↦ (ws.get i) 1) ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
    have h1 : (ws.get iMin) 1 = yMinW := le_antisymm
      (Finset.le_inf' _ _ fun j _ ↦ hiMin j (Finset.mem_univ _))
      (Finset.inf'_le (fun j : Fin ws.length ↦ (ws.get j) 1) (Finset.mem_univ iMin))
    have h2 : (ws.get iMax) 1 = yMaxW := le_antisymm
      (Finset.le_sup' (fun j : Fin ws.length ↦ (ws.get j) 1) (Finset.mem_univ iMax))
      (Finset.sup'_le _ _ fun j _ ↦ hiMax j (Finset.mem_univ _))
    rw [← h1, ← h2]
    exact hspanY _ (List.get_mem ws iMax) _ (List.get_mem ws iMin)
  have ha_pad : aW - δx ≤ aV := by
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    obtain ⟨q, hq, hx, _⟩ := hclose_hull (vs.get i) (subset_convexHull ℝ _ (List.get_mem vs i))
    have hqW := (mem_convexHull_coord_bounds hpos_w hq).1
    linarith [(abs_le.mp hx).1]
  have hb_pad : bV ≤ bW + δx := by
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    obtain ⟨q, hq, hx, _⟩ := hclose_hull (vs.get i) (subset_convexHull ℝ _ (List.get_mem vs i))
    have hqW := (mem_convexHull_coord_bounds hpos_w hq).2.1
    linarith [(abs_le.mp hx).2]
  have hseg_line : ∃ a b : Point, a ∈ ws ∧ b ∈ ws ∧ a 0 ≤ b 0 ∧ Kw = segment ℝ a b := by
    rcases Nat.lt_or_eq_of_le hle2 with hlt | h2
    · have hw1 : ws.length = 1 := by omega
      rcases List.length_eq_one_iff.mp hw1 with ⟨a, rfl⟩
      refine ⟨a, a, by simp, by simp, le_refl _, ?_⟩
      have hset : ({q | q ∈ ([a] : List Point)} : Set Point) = {a} := by ext q; simp
      rw [show Kw = convexHull ℝ {q | q ∈ ([a] : List Point)} from rfl, hset,
        convexHull_singleton, segment_same]
    · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩
      have hset : ({q | q ∈ ([a, b] : List Point)} : Set Point) = {a, b} := by
        ext q; simp [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases le_total (a 0) (b 0) with hab | hba
      · refine ⟨a, b, by simp, by simp, hab, ?_⟩
        rw [show Kw = convexHull ℝ {q | q ∈ ([a, b] : List Point)} from rfl,
          hset, convexHull_pair]
      · refine ⟨b, a, by simp, by simp, hba, ?_⟩
        rw [show Kw = convexHull ℝ {q | q ∈ ([a, b] : List Point)} from rfl,
          hset, convexHull_pair, segment_symm]
  obtain ⟨a, b, ha_mem, hb_mem, hab_le, hKw_seg⟩ := hseg_line
  obtain ⟨ja, hja⟩ := List.mem_iff_get.mp ha_mem
  obtain ⟨jb, hjb⟩ := List.mem_iff_get.mp hb_mem
  rcases eq_or_lt_of_le hab_le with hab_eq | hab_lt
  · have hdxV : bV - aV ≤ 2 * δx := by
      have ha_eq : aW = a 0 := le_antisymm
        (hja ▸ Finset.inf'_le (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ ja))
        (Finset.le_inf' _ _ fun j _ ↦ by
          have hmem : ws.get j ∈ segment ℝ a b :=
            hKw_seg ▸ subset_convexHull ℝ _ (List.get_mem ws j)
          obtain ⟨t, _, hx, _⟩ := mem_segment_iff_exists_t.mp hmem
          rw [hx, ← hab_eq]; ring_nf; exact le_refl _)
      have hb_eq : bW = a 0 := le_antisymm
        (Finset.sup'_le _ _ fun j _ ↦ by
          have hmem : ws.get j ∈ segment ℝ a b :=
            hKw_seg ▸ subset_convexHull ℝ _ (List.get_mem ws j)
          obtain ⟨t, _, hx, _⟩ := mem_segment_iff_exists_t.mp hmem
          rw [hx, ← hab_eq]; ring_nf; exact le_refl _)
        (hja ▸ Finset.le_sup' (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ ja))
      linarith [ha_pad, hb_pad, ha_eq, hb_eq]
    have hslice_le : ∀ x ∈ Icc aV bV, upperY Kv x - lowerY Kv x ≤ H + 2 * δy := by
      intro x hx
      have hneV := slice_nonempty_of_mem_Icc hpos_v hx.1 hx.2
      have hup : upperY Kv x ≤ yMaxW + δy := csSup_le hneV fun y hy ↦ by
        obtain ⟨q, hq, _, hqy⟩ := hclose_hull (mkPt x y) hy
        have hq_bd := (mem_convexHull_coord_bounds hpos_w hq).2.2.2
        simp only [mkPt_one] at hqy; linarith [(abs_le.mp hqy).2]
      have hlo : yMinW - δy ≤ lowerY Kv x := le_csInf hneV fun y hy ↦ by
        obtain ⟨q, hq, _, hqy⟩ := hclose_hull (mkPt x y) hy
        have hq_bd := (mem_convexHull_coord_bounds hpos_w hq).2.2.1
        simp only [mkPt_one] at hqy; linarith [(abs_le.mp hqy).1]
      linarith [hH_bd]
    have hint := intervalIntegral.integral_mono_on (a := aV) (b := bV) (μ := volume)
      habV (huV.sub hlV) (continuous_const.intervalIntegrable _ _) hslice_le
    rw [intervalIntegral.integral_const, smul_eq_mul, ← hAV] at hint
    have hnn_w := polyArea_nonneg ws
    nlinarith [hdxV, hW_bd, hH, hδy]
  · set m := (b 1 - a 1) / (b 0 - a 0)
    have hdx : 0 < b 0 - a 0 := sub_pos.mpr hab_lt
    have hline_pt : ∀ q ∈ Kw, q 1 = a 1 + m * (q 0 - a 0) ∧ a 0 ≤ q 0 ∧ q 0 ≤ b 0 := by
      intro q hq
      rw [hKw_seg] at hq
      obtain ⟨t, ⟨ht0, ht1⟩, hqx, hqy⟩ := mem_segment_iff_exists_t.mp hq
      refine ⟨?_, by nlinarith, by nlinarith⟩
      rw [hqx, hqy]; dsimp only [m]; field_simp [hdx.ne']; ring
    have hmax_a : a 0 = aW := le_antisymm
      (Finset.le_inf' _ _ fun j _ ↦
        (hline_pt _ (subset_convexHull ℝ _ (List.get_mem ws j))).2.1)
      (hja ▸ Finset.inf'_le (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ ja))
    have hmax_b : b 0 = bW := le_antisymm
      (hjb ▸ Finset.le_sup' (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ jb))
      (Finset.sup'_le _ _ fun j _ ↦
        (hline_pt _ (subset_convexHull ℝ _ (List.get_mem ws j))).2.2)
    let fHi : ℝ → ℝ := fun x ↦
      if 0 ≤ m then a 1 + m * (min bW (x + δx) - a 0)
      else a 1 + m * (max aW (x - δx) - a 0)
    let fLo : ℝ → ℝ := fun x ↦
      if 0 ≤ m then a 1 + m * (max aW (x - δx) - a 0)
      else a 1 + m * (min bW (x + δx) - a 0)
    have hdiff_eq : ∀ x ∈ Icc (aW - δx) (bW + δx),
        fHi x - fLo x = |m| * (min bW (x + δx) - max aW (x - δx)) := by
      intro x _
      dsimp only [fHi, fLo]
      split_ifs with hm
      · rw [abs_of_nonneg hm]; ring
      · push Not at hm; rw [abs_of_neg hm]; ring
    have hdom_seg : ∀ x ∈ Icc aV bV,
        upperY Kv x - lowerY Kv x ≤ (fHi x - fLo x) + 2 * δy := by
      intro x hx
      have hneV := slice_nonempty_of_mem_Icc hpos_v hx.1 hx.2
      have hup : upperY Kv x ≤ fHi x + δy := csSup_le hneV fun y hy ↦ by
        obtain ⟨q, hq, hqx, hqy⟩ := hclose_hull (mkPt x y) hy
        obtain ⟨hq_eq, hqa, hqb⟩ := hline_pt q hq
        simp only [mkPt_zero, mkPt_one] at hqx hqy
        have hq_lo : max aW (x - δx) ≤ q 0 :=
          max_le (hmax_a ▸ hqa) (by linarith [(abs_le.mp hqx).2])
        have hq_hi : q 0 ≤ min bW (x + δx) :=
          le_min (hmax_b ▸ hqb) (by linarith [(abs_le.mp hqx).1])
        have hy_le : y ≤ q 1 + δy := by linarith [(abs_le.mp hqy).2]
        dsimp only [fHi]
        split_ifs with hm
        · have hmul : m * (q 0 - a 0) ≤ m * (min bW (x + δx) - a 0) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hq_hi _) hm
          linarith
        · push Not at hm
          have hmul : m * (q 0 - a 0) ≤ m * (max aW (x - δx) - a 0) :=
            mul_le_mul_of_nonpos_left (sub_le_sub_right hq_lo _) hm.le
          linarith
      have hlo : fLo x - δy ≤ lowerY Kv x := le_csInf hneV fun y hy ↦ by
        obtain ⟨q, hq, hqx, hqy⟩ := hclose_hull (mkPt x y) hy
        obtain ⟨hq_eq, hqa, hqb⟩ := hline_pt q hq
        simp only [mkPt_zero, mkPt_one] at hqx hqy
        have hq_lo : max aW (x - δx) ≤ q 0 :=
          max_le (hmax_a ▸ hqa) (by linarith [(abs_le.mp hqx).2])
        have hq_hi : q 0 ≤ min bW (x + δx) :=
          le_min (hmax_b ▸ hqb) (by linarith [(abs_le.mp hqx).1])
        have hy_ge : q 1 - δy ≤ y := by linarith [(abs_le.mp hqy).1]
        dsimp only [fLo]
        split_ifs with hm
        · have hmul : m * (max aW (x - δx) - a 0) ≤ m * (q 0 - a 0) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hq_lo _) hm
          linarith
        · push Not at hm
          have hmul : m * (min bW (x + δx) - a 0) ≤ m * (q 0 - a 0) :=
            mul_le_mul_of_nonpos_left (sub_le_sub_right hq_hi _) hm.le
          linarith
      linarith
    have hcont_hi : Continuous (fun x ↦ fHi x - fLo x) := by
      dsimp only [fHi, fLo]; split_ifs <;> fun_prop
    have hf_nn : ∀ x ∈ Icc (aW - δx) (bW + δx), 0 ≤ fHi x - fLo x := by
      intro x hx
      rw [hdiff_eq x hx]
      refine mul_nonneg (abs_nonneg m) (sub_nonneg.mpr ?_)
      exact max_le (le_min habW (by linarith [hx.1]))
        (le_min (by linarith [hx.2]) (by linarith))
    have hint_min : (∫ x in (aW - δx)..(bW + δx), min bW (x + δx)) =
        (bW - aW) * (aW + bW) / 2 + 2 * δx * bW := by
      have h1 : (∫ x in (aW - δx)..(bW - δx), min bW (x + δx)) = ∫ t in aW..bW, t := by
        have hc : (∫ x in (aW - δx)..(bW - δx), min bW (x + δx)) =
            ∫ x in (aW - δx)..(bW - δx), (x + δx) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by linarith)] at hx; exact min_eq_right (by linarith [hx.2])
        rw [hc, intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t) δx]
        simp [sub_add_cancel]
      have h2 : (∫ x in (bW - δx)..(bW + δx), min bW (x + δx)) = 2 * δx * bW := by
        have hc : (∫ x in (bW - δx)..(bW + δx), min bW (x + δx)) =
            ∫ _ in (bW - δx)..(bW + δx), bW :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by linarith)] at hx; exact min_eq_left (by linarith [hx.1])
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
      have hc_min : Continuous (fun x : ℝ ↦ min bW (x + δx)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc_min.intervalIntegrable _ _) (hc_min.intervalIntegrable _ _),
        h1, h2, integral_id]; ring
    have hint_max : (∫ x in (aW - δx)..(bW + δx), max aW (x - δx)) =
        (bW - aW) * (aW + bW) / 2 + 2 * δx * aW := by
      have h1 : (∫ x in (aW - δx)..(aW + δx), max aW (x - δx)) = 2 * δx * aW := by
        have hc : (∫ x in (aW - δx)..(aW + δx), max aW (x - δx)) =
            ∫ _ in (aW - δx)..(aW + δx), aW :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by linarith)] at hx; exact max_eq_left (by linarith [hx.2])
        rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
      have h2 : (∫ x in (aW + δx)..(bW + δx), max aW (x - δx)) = ∫ t in aW..bW, t := by
        have hc : (∫ x in (aW + δx)..(bW + δx), max aW (x - δx)) =
            ∫ x in (aW + δx)..(bW + δx), (x + (-δx)) :=
          intervalIntegral.integral_congr fun x hx ↦ by
            rw [uIcc_of_le (by linarith)] at hx
            rw [max_eq_right (by linarith [hx.1]), sub_eq_add_neg]
        rw [hc, intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ t) (-δx)]
        simp [add_neg_cancel_right]
      have hc_max : Continuous (fun x : ℝ ↦ max aW (x - δx)) := by fun_prop
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hc_max.intervalIntegrable _ _) (hc_max.intervalIntegrable _ _),
        h1, h2, integral_id]; ring
    have hint_tot : (∫ x in (aW - δx)..(bW + δx), (fHi x - fLo x)) =
        2 * δx * |b 1 - a 1| := by
      have hc : (∫ x in (aW - δx)..(bW + δx), (fHi x - fLo x)) =
          ∫ x in (aW - δx)..(bW + δx), |m| * (min bW (x + δx) - max aW (x - δx)) :=
        intervalIntegral.integral_congr fun x hx ↦ by
          rw [uIcc_of_le (by linarith)] at hx; exact hdiff_eq x hx
      have hc_min : Continuous (fun x : ℝ ↦ min bW (x + δx)) := by fun_prop
      have hc_max : Continuous (fun x : ℝ ↦ max aW (x - δx)) := by fun_prop
      rw [hc, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hc_min.intervalIntegrable _ _)
          (hc_max.intervalIntegrable _ _),
        hint_min, hint_max]
      have hmb : |m| * (bW - aW) = |b 1 - a 1| := by
        rw [← hmax_a, ← hmax_b]; dsimp only [m]
        rw [abs_div, abs_of_pos hdx]; field_simp [hdx.ne']
      calc |m| * ((bW - aW) * (aW + bW) / 2 + 2 * δx * bW -
            ((bW - aW) * (aW + bW) / 2 + 2 * δx * aW))
          = 2 * δx * (|m| * (bW - aW)) := by ring
        _ = 2 * δx * |b 1 - a 1| := by rw [hmb]
    have hab_abs : |b 1 - a 1| ≤ H := by
      rw [abs_le]
      exact ⟨by linarith [hspanY a ha_mem b hb_mem], hspanY b hb_mem a ha_mem⟩
    have hI1 := intervalIntegral.integral_nonneg (μ := volume) ha_pad fun x hx ↦
      hf_nn x ⟨hx.1, hx.2.trans (habV.trans hb_pad)⟩
    have hI3 := intervalIntegral.integral_nonneg (μ := volume) hb_pad fun x hx ↦
      hf_nn x ⟨(ha_pad.trans habV).trans hx.1, hx.2⟩
    have hI2 := intervalIntegral.integral_mono_on (a := aV) (b := bV) (μ := volume)
      habV (huV.sub hlV)
      ((hcont_hi.intervalIntegrable _ _).add (continuous_const.intervalIntegrable _ _))
      hdom_seg
    rw [intervalIntegral.integral_add (hcont_hi.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul] at hI2
    have hsp1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_hi.intervalIntegrable (aW - δx) aV) (hcont_hi.intervalIntegrable aV bV)
    have hsp2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_hi.intervalIntegrable (aW - δx) bV)
      (hcont_hi.intervalIntegrable bV (bW + δx))
    have hnn_w := polyArea_nonneg ws
    rw [hAV]
    nlinarith [hint_tot, hab_abs, hW_bd]

/-- **Minkowski Box-Padding Bound for Polygon Area**: if `vs, ws` are `IsCCWConvex`, `vs` has
horizontal span `≤ W`, `ws` has vertical span `≤ H`, and every vertex `p ∈ vs` is within
`[-δx, δx] × [-δy, δy]` of some point `q ∈ convexHull ℝ {r | r ∈ ws}`, then
`polyArea vs ≤ polyArea ws + 2 * δx * H + 2 * δy * W` (independent of vertex count `k`). -/
theorem polyArea_le_add_box_pad {vs ws : List Point}
    (hvs : IsCCWConvex vs) (hws : IsCCWConvex ws)
    {δx δy W H : ℝ} (hδx : 0 ≤ δx) (hδy : 0 ≤ δy) (hW : 0 ≤ W) (hH : 0 ≤ H)
    (hspanX : ∀ p ∈ vs, ∀ q ∈ vs, p 0 - q 0 ≤ W)
    (hspanY : ∀ p ∈ ws, ∀ q ∈ ws, p 1 - q 1 ≤ H)
    (hclose : ∀ p ∈ vs, ∃ q ∈ convexHull ℝ {r | r ∈ ws},
      |p 0 - q 0| ≤ δx ∧ |p 1 - q 1| ≤ δy) :
    polyArea vs ≤ polyArea ws + 2 * δx * H + 2 * δy * W := by
  by_cases hv3 : 3 ≤ vs.length
  · have hpos_v : 0 < vs.length := by omega
    have hpos_w : 0 < ws.length := by
      obtain ⟨q, hq, _⟩ := hclose (vs.get ⟨0, hpos_v⟩) (List.get_mem vs ⟨0, hpos_v⟩)
      by_contra h0
      have hw0 : ws = [] := List.eq_nil_of_length_eq_zero (by omega)
      rw [hw0] at hq; simp at hq
    set Kv := convexHull ℝ {p | p ∈ vs}
    set Kw := convexHull ℝ {q | q ∈ ws}
    set aV := Finset.univ.inf' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    set bV := Finset.univ.sup' ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
      (fun i : Fin vs.length ↦ (vs.get i) 0)
    set aW := Finset.univ.inf' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      (fun i : Fin ws.length ↦ (ws.get i) 0)
    set bW := Finset.univ.sup' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      (fun i : Fin ws.length ↦ (ws.get i) 0)
    set yMinW := Finset.univ.inf' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      (fun i : Fin ws.length ↦ (ws.get i) 1)
    set yMaxW := Finset.univ.sup' ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      (fun i : Fin ws.length ↦ (ws.get i) 1)
    obtain ⟨huV, hlV, hAV⟩ := polyArea_eq_integral_slice hvs hv3
    have habV : aV ≤ bV :=
      (Finset.inf'_le (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos_v⟩)).trans
        (Finset.le_sup' (fun i : Fin vs.length ↦ (vs.get i) 0) (Finset.mem_univ ⟨0, hpos_v⟩))
    have habW : aW ≤ bW :=
      (Finset.inf'_le (fun i : Fin ws.length ↦ (ws.get i) 0) (Finset.mem_univ ⟨0, hpos_w⟩)).trans
        (Finset.le_sup' (fun i : Fin ws.length ↦ (ws.get i) 0) (Finset.mem_univ ⟨0, hpos_w⟩))
    have hW_bd : bV - aV ≤ W := by
      obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
      obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin vs.length ↦ (vs.get i) 0) ⟨⟨0, hpos_v⟩, Finset.mem_univ _⟩
      have h1 : (vs.get iMin) 0 = aV := le_antisymm
        (Finset.le_inf' _ _ fun j _ ↦ hiMin j (Finset.mem_univ _))
        (Finset.inf'_le (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iMin))
      have h2 : (vs.get iMax) 0 = bV := le_antisymm
        (Finset.le_sup' (fun j : Fin vs.length ↦ (vs.get j) 0) (Finset.mem_univ iMax))
        (Finset.sup'_le _ _ fun j _ ↦ hiMax j (Finset.mem_univ _))
      rw [← h1, ← h2]
      exact hspanX _ (List.get_mem vs iMax) _ (List.get_mem vs iMin)
    have hH_bd : yMaxW - yMinW ≤ H := by
      obtain ⟨iMin, _, hiMin⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin ws.length ↦ (ws.get i) 1) ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      obtain ⟨iMax, _, hiMax⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin ws.length ↦ (ws.get i) 1) ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      have h1 : (ws.get iMin) 1 = yMinW := le_antisymm
        (Finset.le_inf' _ _ fun j _ ↦ hiMin j (Finset.mem_univ _))
        (Finset.inf'_le (fun j : Fin ws.length ↦ (ws.get j) 1) (Finset.mem_univ iMin))
      have h2 : (ws.get iMax) 1 = yMaxW := le_antisymm
        (Finset.le_sup' (fun j : Fin ws.length ↦ (ws.get j) 1) (Finset.mem_univ iMax))
        (Finset.sup'_le _ _ fun j _ ↦ hiMax j (Finset.mem_univ _))
      rw [← h1, ← h2]
      exact hspanY _ (List.get_mem ws iMax) _ (List.get_mem ws iMin)
    -- Every point `p ∈ Kv` is within `[-δx, δx] × [-δy, δy]` of some point `q ∈ Kw`:
    have hclose_hull : ∀ p ∈ Kv, ∃ q ∈ Kw, |p 0 - q 0| ≤ δx ∧ |p 1 - q 1| ≤ δy := by
      have hconv_pad : Convex ℝ {p : Point | ∃ q ∈ Kw, |p 0 - q 0| ≤ δx ∧ |p 1 - q 1| ≤ δy} := by
        rintro p1 ⟨q1, hq1, hx1, hy1⟩ p2 ⟨q2, hq2, hx2, hy2⟩ u v hu hv huv
        refine ⟨u • q1 + v • q2, convex_convexHull ℝ _ hq1 hq2 hu hv huv, ?_, ?_⟩
        · have hdiff : (u • p1 + v • p2) 0 - (u • q1 + v • q2) 0 =
              u * (p1 0 - q1 0) + v * (p2 0 - q2 0) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hdiff]
          calc |u * (p1 0 - q1 0) + v * (p2 0 - q2 0)|
              ≤ |u * (p1 0 - q1 0)| + |v * (p2 0 - q2 0)| := abs_add_le _ _
            _ = u * |p1 0 - q1 0| + v * |p2 0 - q2 0| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
            _ ≤ u * δx + v * δx := by nlinarith
            _ = δx := by rw [← add_mul, huv, one_mul]
        · have hdiff : (u • p1 + v • p2) 1 - (u • q1 + v • q2) 1 =
              u * (p1 1 - q1 1) + v * (p2 1 - q2 1) := by
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
          rw [hdiff]
          calc |u * (p1 1 - q1 1) + v * (p2 1 - q2 1)|
              ≤ |u * (p1 1 - q1 1)| + |v * (p2 1 - q2 1)| := abs_add_le _ _
            _ = u * |p1 1 - q1 1| + v * |p2 1 - q2 1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
            _ ≤ u * δy + v * δy := by nlinarith
            _ = δy := by rw [← add_mul, huv, one_mul]
      exact convexHull_min (fun p hp ↦ hclose p hp) hconv_pad
    have ha_pad : aW - δx ≤ aV := by
      refine Finset.le_inf' _ _ fun i _ ↦ ?_
      obtain ⟨q, hq, hx, _⟩ := hclose (vs.get i) (List.get_mem vs i)
      have hqW := (mem_convexHull_coord_bounds hpos_w hq).1
      linarith [(abs_le.mp hx).1]
    have hb_pad : bV ≤ bW + δx := by
      refine Finset.sup'_le _ _ fun i _ ↦ ?_
      obtain ⟨q, hq, hx, _⟩ := hclose (vs.get i) (List.get_mem vs i)
      have hqW := (mem_convexHull_coord_bounds hpos_w hq).2.1
      linarith [(abs_le.mp hx).2]
    -- Case split: `3 ≤ ws.length` vs `ws.length ≤ 2`:
    by_cases hw3 : 3 ≤ ws.length
    · obtain ⟨huW, hlW, hAW⟩ := polyArea_eq_integral_slice hws hw3
      obtain ⟨iTop, _, hiTop⟩ := Finset.exists_max_image Finset.univ
        (fun i : Fin ws.length ↦ (ws.get i) 1) ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      obtain ⟨iBot, _, hiBot⟩ := Finset.exists_min_image Finset.univ
        (fun i : Fin ws.length ↦ (ws.get i) 1) ⟨⟨0, hpos_w⟩, Finset.mem_univ _⟩
      set xTop := (ws.get iTop) 0
      set xBot := (ws.get iBot) 0
      have hxTop_mem : xTop ∈ Icc aW bW :=
        ⟨Finset.inf'_le (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ iTop),
          Finset.le_sup' (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ iTop)⟩
      have hxBot_mem : xBot ∈ Icc aW bW :=
        ⟨Finset.inf'_le (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ iBot),
          Finset.le_sup' (fun j : Fin ws.length ↦ (ws.get j) 0) (Finset.mem_univ iBot)⟩
      have hu_top : upperY Kw xTop = yMaxW := by
        refine le_antisymm
          (csSup_le (slice_nonempty_of_mem_Icc hpos_w hxTop_mem.1 hxTop_mem.2)
            fun y hy ↦ (mem_convexHull_coord_bounds hpos_w hy).2.2.2) ?_
        have h1 : yMaxW ≤ (ws.get iTop) 1 :=
          Finset.sup'_le _ _ fun j _ ↦ hiTop j (Finset.mem_univ _)
        have hpt : mkPt xTop ((ws.get iTop) 1) = ws.get iTop := point_ext rfl rfl
        exact h1.trans (le_csSup (slice_bddAbove hpos_w xTop)
          (show mkPt xTop ((ws.get iTop) 1) ∈ Kw by
            rw [hpt]; exact subset_convexHull ℝ _ (List.get_mem ws iTop)))
      have hl_bot : lowerY Kw xBot = yMinW := by
        refine le_antisymm ?_
          (le_csInf (slice_nonempty_of_mem_Icc hpos_w hxBot_mem.1 hxBot_mem.2)
            fun y hy ↦ (mem_convexHull_coord_bounds hpos_w hy).2.2.1)
        have h1 : (ws.get iBot) 1 ≤ yMinW :=
          Finset.le_inf' _ _ fun j _ ↦ hiBot j (Finset.mem_univ _)
        have hpt : mkPt xBot ((ws.get iBot) 1) = ws.get iBot := point_ext rfl rfl
        exact (csInf_le (slice_bddBelow hpos_w xBot)
          (show mkPt xBot ((ws.get iBot) 1) ∈ Kw by
            rw [hpt]; exact subset_convexHull ℝ _ (List.get_mem ws iBot))).trans h1
      -- 3-piece horizontal dilations `uTil` and `lTil` on `[aW - δx, bW + δx]`:
      let uTil : ℝ → ℝ := fun x ↦
        if x < xTop - δx then upperY Kw (x + δx)
        else if x ≤ xTop + δx then yMaxW
        else upperY Kw (x - δx)
      let lTil : ℝ → ℝ := fun x ↦
        if x < xBot - δx then lowerY Kw (x + δx)
        else if x ≤ xBot + δx then yMinW
        else lowerY Kw (x - δx)
      have hu_conc := concaveOn_upperY hpos_w
      have hl_conv := convexOn_lowerY hpos_w
      have hu_max : ∀ t ∈ Icc aW bW, upperY Kw t ≤ upperY Kw xTop := fun t ht ↦ by
        rw [hu_top]
        exact csSup_le (slice_nonempty_of_mem_Icc hpos_w ht.1 ht.2) fun y hy ↦
          (mem_convexHull_coord_bounds hpos_w hy).2.2.2
      have hl_min : ∀ t ∈ Icc aW bW, lowerY Kw xBot ≤ lowerY Kw t := fun t ht ↦ by
        rw [hl_bot]
        exact le_csInf (slice_nonempty_of_mem_Icc hpos_w ht.1 ht.2) fun y hy ↦
          (mem_convexHull_coord_bounds hpos_w hy).2.2.1
      have hu_le_uTil : ∀ x t : ℝ, t ∈ Icc aW bW → |x - t| ≤ δx →
          upperY Kw t ≤ uTil x := by
        intro x t ht hxt
        dsimp only [uTil]
        split_ifs with h1 h2
        · exact concaveOn_monotone_left hu_conc hxTop_mem hu_max ht.1
            (by linarith [(abs_le.mp hxt).1]) (by linarith)
        · rw [← hu_top]; exact hu_max t ht
        · exact concaveOn_antitone_right hu_conc hxTop_mem hu_max (by linarith)
            (by linarith [(abs_le.mp hxt).2]) ht.2
      have hl_neg_conc : ConcaveOn ℝ (Icc aW bW) (fun t ↦ -lowerY Kw t) := hl_conv.neg
      have hlTil_le_l : ∀ x t : ℝ, t ∈ Icc aW bW → |x - t| ≤ δx →
          lTil x ≤ lowerY Kw t := by
        intro x t ht hxt
        dsimp only [lTil]
        split_ifs with h1 h2
        · have := concaveOn_monotone_left hl_neg_conc hxBot_mem
            (fun r hr ↦ neg_le_neg (hl_min r hr)) (x₁ := t) (x₂ := x + δx)
            ht.1 (by linarith [(abs_le.mp hxt).1]) (by linarith)
          linarith
        · rw [← hl_bot]; exact hl_min t ht
        · have := concaveOn_antitone_right hl_neg_conc hxBot_mem
            (fun r hr ↦ neg_le_neg (hl_min r hr)) (x₁ := x - δx) (x₂ := t)
            (by linarith) (by linarith [(abs_le.mp hxt).2]) ht.2
          linarith
      have htil_nn : ∀ x ∈ Icc (aW - δx) (bW + δx), 0 ≤ uTil x - lTil x := by
        intro x hx
        let t := max aW (min bW x)
        have ht_mem : t ∈ Icc aW bW := ⟨le_max_left _ _, max_le habW (min_le_left _ _)⟩
        have hxt : |x - t| ≤ δx := by
          rw [abs_le]; dsimp only [t]
          rcases le_total x bW with hxb | hbx
          · rw [min_eq_right hxb]
            rcases le_total aW x with hax | hxa
            · rw [max_eq_right hax]; constructor <;> linarith
            · rw [max_eq_left hxa]; constructor <;> linarith [hx.1]
          · rw [min_eq_left hbx, max_eq_right habW]; constructor <;> linarith [hx.2]
        obtain ⟨y0, hy0⟩ := slice_nonempty_of_mem_Icc hpos_w ht_mem.1 ht_mem.2
        have h1 : lTil x ≤ lowerY Kw t := hlTil_le_l x t ht_mem hxt
        have h2 : lowerY Kw t ≤ y0 := csInf_le (slice_bddBelow hpos_w t) hy0
        have h3 : y0 ≤ upperY Kw t := le_csSup (slice_bddAbove hpos_w t) hy0
        have h4 : upperY Kw t ≤ uTil x := hu_le_uTil x t ht_mem hxt
        linarith
      have hdom : ∀ x ∈ Icc aV bV,
          upperY Kv x - lowerY Kv x ≤ (uTil x - lTil x) + 2 * δy := by
        intro x hx
        have hneV := slice_nonempty_of_mem_Icc hpos_v hx.1 hx.2
        have hup : upperY Kv x ≤ uTil x + δy := by
          refine csSup_le hneV fun y hy ↦ ?_
          obtain ⟨q, hq, hqx, hqy⟩ := hclose_hull (mkPt x y) hy
          have hqt : q 0 ∈ Icc aW bW :=
            ⟨(mem_convexHull_coord_bounds hpos_w hq).1,
              (mem_convexHull_coord_bounds hpos_w hq).2.1⟩
          have hq_pt : mkPt (q 0) (q 1) = q := point_ext rfl rfl
          have hq1_le : q 1 ≤ upperY Kw (q 0) :=
            le_csSup (slice_bddAbove hpos_w (q 0)) (hq_pt.symm ▸ hq)
          have h1 := hu_le_uTil x (q 0) hqt (by simpa using hqx)
          simp only [mkPt_one] at hqy
          linarith [(abs_le.mp hqy).2]
        have hlo : lTil x - δy ≤ lowerY Kv x := by
          refine le_csInf hneV fun y hy ↦ ?_
          obtain ⟨q, hq, hqx, hqy⟩ := hclose_hull (mkPt x y) hy
          have hqt : q 0 ∈ Icc aW bW :=
            ⟨(mem_convexHull_coord_bounds hpos_w hq).1,
              (mem_convexHull_coord_bounds hpos_w hq).2.1⟩
          have hq_pt : mkPt (q 0) (q 1) = q := point_ext rfl rfl
          have hq1_ge : lowerY Kw (q 0) ≤ q 1 :=
            csInf_le (slice_bddBelow hpos_w (q 0)) (hq_pt.symm ▸ hq)
          have h1 := hlTil_le_l x (q 0) hqt (by simpa using hqx)
          simp only [mkPt_one] at hqy
          linarith [(abs_le.mp hqy).1]
        linarith
      have huTil_int : IntervalIntegrable uTil volume (aW - δx) (bW + δx) ∧
          (∫ x in (aW - δx)..(bW + δx), uTil x) =
            (∫ x in aW..bW, upperY Kw x) + 2 * δx * yMaxW := by
        have h1_i : IntervalIntegrable (fun x ↦ upperY Kw (x + δx)) volume
            (aW - δx) (xTop - δx) := by
          have h := (huW.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxTop_mem)))).comp_add_right δx
          change IntervalIntegrable (fun x ↦ upperY Kw (x + δx)) volume
            (aW - δx) (xTop - δx) at h
          exact h
        have h3_i : IntervalIntegrable (fun x ↦ upperY Kw (x - δx)) volume
            (xTop + δx) (bW + δx) := by
          have h := (huW.mono_set (uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxTop_mem)) right_mem_uIcc)).comp_add_right (-δx)
          have hsub : (fun x ↦ upperY Kw (x + -δx)) = fun x ↦ upperY Kw (x - δx) := by
            ext x; rw [sub_eq_add_neg]
          rw [hsub, sub_neg_eq_add, sub_neg_eq_add] at h
          exact h
        have hp1 : IntervalIntegrable uTil volume (aW - δx) (xTop - δx) ∧
            (∫ x in (aW - δx)..(xTop - δx), uTil x) = ∫ t in aW..xTop, upperY Kw t := by
          have hne : ∀ᵐ x ∂volume, x ≠ xTop - δx := by rw [ae_iff]; simp
          have hae : (fun x ↦ upperY Kw (x + δx)) =ᵐ[volume.restrict
              (uIoc (aW - δx) (xTop - δx))] uTil := by
            filter_upwards [ae_restrict_of_ae hne,
              ae_restrict_mem measurableSet_uIoc] with x hxne hx
            rw [uIoc_of_le (by linarith [hxTop_mem.1])] at hx
            have hlt : x < xTop - δx := lt_of_le_of_ne hx.2 hxne
            simp [uTil, hlt]
          refine ⟨h1_i.congr_ae hae, ?_⟩
          have hc : (∫ x in (aW - δx)..(xTop - δx), uTil x) =
              ∫ x in (aW - δx)..(xTop - δx), upperY Kw (x + δx) :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards [hne] with x hxne hx
              rw [uIoc_of_le (by linarith [hxTop_mem.1])] at hx
              have hlt : x < xTop - δx := lt_of_le_of_ne hx.2 hxne
              simp [uTil, hlt])
          rw [hc, intervalIntegral.integral_comp_add_right (fun t ↦ upperY Kw t) δx]
          simp [sub_add_cancel]
        have hp2 : IntervalIntegrable uTil volume (xTop - δx) (xTop + δx) ∧
            (∫ x in (xTop - δx)..(xTop + δx), uTil x) = 2 * δx * yMaxW := by
          have hae : (fun _ : ℝ ↦ yMaxW) =ᵐ[volume.restrict
              (uIoc (xTop - δx) (xTop + δx))] uTil := by
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
            rw [uIoc_of_le (by linarith)] at hx
            have h1 : ¬ x < xTop - δx := not_lt.mpr hx.1.le
            simp [uTil, h1, hx.2]
          refine ⟨(continuous_const.intervalIntegrable _ _).congr_ae hae, ?_⟩
          have hc : (∫ x in (xTop - δx)..(xTop + δx), uTil x) =
              ∫ _ in (xTop - δx)..(xTop + δx), yMaxW :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards with x hx
              rw [uIoc_of_le (by linarith)] at hx
              have h1 : ¬ x < xTop - δx := not_lt.mpr hx.1.le
              simp [uTil, h1, hx.2])
          rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
        have hp3 : IntervalIntegrable uTil volume (xTop + δx) (bW + δx) ∧
            (∫ x in (xTop + δx)..(bW + δx), uTil x) = ∫ t in xTop..bW, upperY Kw t := by
          have hae : (fun x ↦ upperY Kw (x - δx)) =ᵐ[volume.restrict
              (uIoc (xTop + δx) (bW + δx))] uTil := by
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
            rw [uIoc_of_le (by linarith [hxTop_mem.2])] at hx
            have h1 : ¬ x < xTop - δx := by linarith [hx.1]
            have h2 : ¬ x ≤ xTop + δx := not_le.mpr hx.1
            simp [uTil, h1, h2]
          refine ⟨h3_i.congr_ae hae, ?_⟩
          have hc : (∫ x in (xTop + δx)..(bW + δx), uTil x) =
              ∫ x in (xTop + δx)..(bW + δx), upperY Kw (x - δx) :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards with x hx
              rw [uIoc_of_le (by linarith [hxTop_mem.2])] at hx
              have h1 : ¬ x < xTop - δx := by linarith [hx.1]
              have h2 : ¬ x ≤ xTop + δx := not_le.mpr hx.1
              simp [uTil, h1, h2])
          rw [hc]
          have hsub : (∫ x in (xTop + δx)..(bW + δx), upperY Kw (x - δx)) =
              ∫ x in (xTop + δx)..(bW + δx), upperY Kw (x + (-δx)) :=
            intervalIntegral.integral_congr fun x _ ↦ by rw [sub_eq_add_neg]
          rw [hsub, intervalIntegral.integral_comp_add_right (fun t ↦ upperY Kw t) (-δx)]
          simp [add_neg_cancel_right]
        refine ⟨(hp1.1.trans hp2.1).trans hp3.1, ?_⟩
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hp1.1 hp2.1
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals
          (hp1.1.trans hp2.1) hp3.1
        have haddW := intervalIntegral.integral_add_adjacent_intervals
          (huW.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxTop_mem))))
          (huW.mono_set (uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxTop_mem)) right_mem_uIcc))
        linarith [hp1.2, hp2.2, hp3.2]
      have hlTil_int : IntervalIntegrable lTil volume (aW - δx) (bW + δx) ∧
          (∫ x in (aW - δx)..(bW + δx), lTil x) =
            (∫ x in aW..bW, lowerY Kw x) + 2 * δx * yMinW := by
        have h1_i : IntervalIntegrable (fun x ↦ lowerY Kw (x + δx)) volume
            (aW - δx) (xBot - δx) := by
          have h := (hlW.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxBot_mem)))).comp_add_right δx
          change IntervalIntegrable (fun x ↦ lowerY Kw (x + δx)) volume
            (aW - δx) (xBot - δx) at h
          exact h
        have h3_i : IntervalIntegrable (fun x ↦ lowerY Kw (x - δx)) volume
            (xBot + δx) (bW + δx) := by
          have h := (hlW.mono_set (uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxBot_mem)) right_mem_uIcc)).comp_add_right (-δx)
          have hsub : (fun x ↦ lowerY Kw (x + -δx)) = fun x ↦ lowerY Kw (x - δx) := by
            ext x; rw [sub_eq_add_neg]
          rw [hsub, sub_neg_eq_add, sub_neg_eq_add] at h
          exact h
        have hp1 : IntervalIntegrable lTil volume (aW - δx) (xBot - δx) ∧
            (∫ x in (aW - δx)..(xBot - δx), lTil x) = ∫ t in aW..xBot, lowerY Kw t := by
          have hne : ∀ᵐ x ∂volume, x ≠ xBot - δx := by rw [ae_iff]; simp
          have hae : (fun x ↦ lowerY Kw (x + δx)) =ᵐ[volume.restrict
              (uIoc (aW - δx) (xBot - δx))] lTil := by
            filter_upwards [ae_restrict_of_ae hne,
              ae_restrict_mem measurableSet_uIoc] with x hxne hx
            rw [uIoc_of_le (by linarith [hxBot_mem.1])] at hx
            have hlt : x < xBot - δx := lt_of_le_of_ne hx.2 hxne
            simp [lTil, hlt]
          refine ⟨h1_i.congr_ae hae, ?_⟩
          have hc : (∫ x in (aW - δx)..(xBot - δx), lTil x) =
              ∫ x in (aW - δx)..(xBot - δx), lowerY Kw (x + δx) :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards [hne] with x hxne hx
              rw [uIoc_of_le (by linarith [hxBot_mem.1])] at hx
              have hlt : x < xBot - δx := lt_of_le_of_ne hx.2 hxne
              simp [lTil, hlt])
          rw [hc, intervalIntegral.integral_comp_add_right (fun t ↦ lowerY Kw t) δx]
          simp [sub_add_cancel]
        have hp2 : IntervalIntegrable lTil volume (xBot - δx) (xBot + δx) ∧
            (∫ x in (xBot - δx)..(xBot + δx), lTil x) = 2 * δx * yMinW := by
          have hae : (fun _ : ℝ ↦ yMinW) =ᵐ[volume.restrict
              (uIoc (xBot - δx) (xBot + δx))] lTil := by
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
            rw [uIoc_of_le (by linarith)] at hx
            have h1 : ¬ x < xBot - δx := not_lt.mpr hx.1.le
            simp [lTil, h1, hx.2]
          refine ⟨(continuous_const.intervalIntegrable _ _).congr_ae hae, ?_⟩
          have hc : (∫ x in (xBot - δx)..(xBot + δx), lTil x) =
              ∫ _ in (xBot - δx)..(xBot + δx), yMinW :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards with x hx
              rw [uIoc_of_le (by linarith)] at hx
              have h1 : ¬ x < xBot - δx := not_lt.mpr hx.1.le
              simp [lTil, h1, hx.2])
          rw [hc, intervalIntegral.integral_const, smul_eq_mul]; ring
        have hp3 : IntervalIntegrable lTil volume (xBot + δx) (bW + δx) ∧
            (∫ x in (xBot + δx)..(bW + δx), lTil x) = ∫ t in xBot..bW, lowerY Kw t := by
          have hae : (fun x ↦ lowerY Kw (x - δx)) =ᵐ[volume.restrict
              (uIoc (xBot + δx) (bW + δx))] lTil := by
            filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
            rw [uIoc_of_le (by linarith [hxBot_mem.2])] at hx
            have h1 : ¬ x < xBot - δx := by linarith [hx.1]
            have h2 : ¬ x ≤ xBot + δx := not_le.mpr hx.1
            simp [lTil, h1, h2]
          refine ⟨h3_i.congr_ae hae, ?_⟩
          have hc : (∫ x in (xBot + δx)..(bW + δx), lTil x) =
              ∫ x in (xBot + δx)..(bW + δx), lowerY Kw (x - δx) :=
            intervalIntegral.integral_congr_ae (by
              filter_upwards with x hx
              rw [uIoc_of_le (by linarith [hxBot_mem.2])] at hx
              have h1 : ¬ x < xBot - δx := by linarith [hx.1]
              have h2 : ¬ x ≤ xBot + δx := not_le.mpr hx.1
              simp [lTil, h1, h2])
          rw [hc]
          have hsub : (∫ x in (xBot + δx)..(bW + δx), lowerY Kw (x - δx)) =
              ∫ x in (xBot + δx)..(bW + δx), lowerY Kw (x + (-δx)) :=
            intervalIntegral.integral_congr fun x _ ↦ by rw [sub_eq_add_neg]
          rw [hsub, intervalIntegral.integral_comp_add_right (fun t ↦ lowerY Kw t) (-δx)]
          simp [add_neg_cancel_right]
        refine ⟨(hp1.1.trans hp2.1).trans hp3.1, ?_⟩
        have hadd1 := intervalIntegral.integral_add_adjacent_intervals hp1.1 hp2.1
        have hadd2 := intervalIntegral.integral_add_adjacent_intervals
          (hp1.1.trans hp2.1) hp3.1
        have haddW := intervalIntegral.integral_add_adjacent_intervals
          (hlW.mono_set (uIcc_subset_uIcc left_mem_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxBot_mem))))
          (hlW.mono_set (uIcc_subset_uIcc
            (Set.mem_uIcc.mpr (Or.inl hxBot_mem)) right_mem_uIcc))
        linarith [hp1.2, hp2.2, hp3.2]
      have hdiff_i := huTil_int.1.sub hlTil_int.1
      have hsub1 : IntervalIntegrable (fun x ↦ uTil x - lTil x) volume (aW - δx) aV :=
        hdiff_i.mono_set (uIcc_subset_uIcc left_mem_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_pad, habV.trans hb_pad⟩)))
      have hsub2 : IntervalIntegrable (fun x ↦ uTil x - lTil x) volume aV bV :=
        hdiff_i.mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_pad, habV.trans hb_pad⟩))
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_pad.trans habV, hb_pad⟩)))
      have hsub3 : IntervalIntegrable (fun x ↦ uTil x - lTil x) volume bV (bW + δx) :=
        hdiff_i.mono_set (uIcc_subset_uIcc
          (Set.mem_uIcc.mpr (Or.inl ⟨ha_pad.trans habV, hb_pad⟩)) right_mem_uIcc)
      have hI1 := intervalIntegral.integral_nonneg (μ := volume) ha_pad fun x hx ↦
        htil_nn x ⟨hx.1, hx.2.trans (habV.trans hb_pad)⟩
      have hI3 := intervalIntegral.integral_nonneg (μ := volume) hb_pad fun x hx ↦
        htil_nn x ⟨(ha_pad.trans habV).trans hx.1, hx.2⟩
      have hI2 := intervalIntegral.integral_mono_on (a := aV) (b := bV) (μ := volume)
        habV (huV.sub hlV) (hsub2.add (continuous_const.intervalIntegrable _ _)) hdom
      rw [intervalIntegral.integral_add hsub2 (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const, smul_eq_mul] at hI2
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hsub1.trans hsub2) hsub3
      have htot := intervalIntegral.integral_sub huTil_int.1 hlTil_int.1
      have htotW := intervalIntegral.integral_sub huW hlW
      rw [hAV, hAW]
      nlinarith [huTil_int.2, hlTil_int.2, hW_bd, hH_bd]
    · exact polyArea_le_add_box_pad_le2 hvs hv3 hpos_w (by omega) hδx hδy hH
        hspanX hspanY hclose_hull
  · have h0 : polyArea vs = 0 := by
      have hle2 : vs.length ≤ 2 := by omega
      rcases Nat.lt_or_eq_of_le hle2 with hlt | h2
      · exact polyArea_of_length_lt_two hlt
      · rcases List.length_eq_two.mp h2 with ⟨a, b, rfl⟩
        exact polyArea_two a b
    rw [h0]
    have hnn_w := polyArea_nonneg ws
    nlinarith

end Papers.arxiv_2206_02396
