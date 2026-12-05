module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Munro Krull, Christoph Börgers, "Why
   strengthening gap junctions may hinder action potential propagation", arXiv:2205.12185,
   https://arxiv.org/abs/2205.12185. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2205_12185.SingleCellFiring

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Set.Prod
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Continuity and Jump Discontinuity Locus of `vInfty`

This module formalizes Section 2.7 of Erin Munro Krull and Christoph Börgers, *Why strengthening gap
junctions may hinder action potential propagation* (`arXiv:2205.12185`), characterizing the exact
continuity and jump-discontinuity locus of $(g, k) \mapsto v_\infty(g, k)$ on $(0, \infty) \times
[0, \infty)$, under standard Lean axioms.

## Main declarations

- `tendsto_vInfty_right_on_solidCurve`: right-hand continuity of $k' \mapsto v_\infty(g, k')$ as
  $k' \to k_{\max}(g)^+$ along the solid tangency curve $g_{\min} \le g < g_\ast$.
- `not_continuousWithinAt_vInfty_on_solidCurve`: failure of joint continuity at every nonnegative
  point $(g, k)$ on the solid tangency curve $g_{\min} \le g < g_\ast$, $k = k_{\max}(g)$.
- `continuousWithinAt_vInfty_iff`, `continuousWithinAt_vInfty_iff_one`: full characterization of
  continuity of $(g, k) \mapsto v_\infty(g, k)$ on $(0, \infty) \times [0, \infty)$ for all
  $0 < v_T < 1/2$ and $v_T < V_u$, showing discontinuities occur precisely at the nonnegative points
  of the solid curve $g_{\min} \le g < g_\ast$, $k = k_{\max}(g)$ and not at $(g_\ast, k_\ast)$ or
  on the dashed boundary $g_\ast < g < g_{\max}$.

## Source correspondence

- Section 2.7: `tendsto_vInfty_right_on_solidCurve`,
  `not_continuousWithinAt_vInfty_on_solidCurve`, `continuousWithinAt_vInfty_iff`,
  `continuousWithinAt_vInfty_iff_one`.

## Formalization Notes

- Section 2.7 assumes the solid curve $g_{\min} \le g < g_\ast$, $k = k_{\max}(g)$ lies inside
  the nonnegative quadrant across $[g_{\min}, g_\ast)$, which requires $g_\ast \le g_{\max}$
  (equivalently $V_u \ge v_i - F(v_i) / F'(v_i)$, automatic for $V_u = 1$). When
  $v_T < V_u < v_i - F(v_i) / F'(v_i)$, $k_{\max}(g)$ vanishes strictly before $g_{\max}$ and turns
  negative, so only the portion where $k_{\max}(g) \ge 0$ lies in $(0, \infty) \times [0, \infty)$;
  see `exists_erratum_small_Vu_not_admissible` in `SingleCellFiring` and the unconditional
  characterization `continuousWithinAt_vInfty_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2205_12185

open Filter Set
open scoped Topology

private theorem firingCurrent_sub_tangent (vT w v : ℝ) :
    firingCurrent vT v - (firingCurrent vT w + firingCurrentDeriv vT w * (v - w)) =
      (v - w) ^ 2 * (3 * inflectionPoint vT - 2 * w - v) := by
  rw [firingCurrent_def, firingCurrent_def, firingCurrentDeriv_def, inflectionPoint_def]; ring

private theorem firingCurrent_lt_of_tangent {vT w v : ℝ}
    (hw : w < inflectionPoint vT) (hv : v ≤ inflectionPoint vT) (hvw : v ≠ w) :
    firingCurrent vT w + firingCurrentDeriv vT w * (v - w) < firingCurrent vT v := by
  linarith [firingCurrent_sub_tangent vT w v, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hvw))
    (by linarith : 0 < 3 * inflectionPoint vT - 2 * w - v)]

private theorem strictAntiOn_zeroTangencyResidual {vT Vu : ℝ} (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    StrictAntiOn (fun w ↦ firingCurrentDeriv vT w * (w - Vu) - firingCurrent vT w)
      (Set.Icc (localMinPoint vT) vT) := by
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun x ↦ firingCurrentDeriv vT x * (x - Vu) - firingCurrent vT x)
      (firingCurrentSecondDeriv vT w * (w - Vu)) w := fun w ↦
    ((hasDerivAt_firingCurrentDeriv vT w).mul ((hasDerivAt_id w).sub_const Vu) |>.sub
      (hasDerivAt_firingCurrent vT w)).congr_deriv (by simp only [id]; ring)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hderiv x).deriv, firingCurrentSecondDeriv_eq]
  exact mul_neg_of_pos_of_neg
    (by linarith [hx.2.trans (threshold_lt_inflectionPoint hvT2)]) (by linarith [hx.2])

private theorem strictMonoOn_tangentIntercept {vT : ℝ} (hvT0 : 0 < vT) :
    StrictMonoOn (fun w ↦ firingCurrentDeriv vT w * w - firingCurrent vT w)
      (criticalSegment vT) := by
  have hderiv : ∀ w : ℝ, HasDerivAt
      (fun x ↦ firingCurrentDeriv vT x * x - firingCurrent vT x)
      (firingCurrentSecondDeriv vT w * w) w := fun w ↦
    ((hasDerivAt_firingCurrentDeriv vT w).mul (hasDerivAt_id w) |>.sub
      (hasDerivAt_firingCurrent vT w)).congr_deriv (by simp only [id]; ring)
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hderiv x).deriv, firingCurrentSecondDeriv_eq]
  exact mul_pos (by linarith [hx.2]) ((localMinPoint_pos hvT0).trans hx.1)

private theorem cellRhs_deriv_vInfty_nonpos {vT g k vu : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1)
    (hg : 0 < g) (hk : 0 ≤ k) (hvu : 0 < vu) :
    firingCurrentDeriv vT (vInfty vT g k vu) - g * (k + 1) ≤ 0 := by
  by_contra hnot; have hpos := not_le.mp hnot; set vstar : ℝ := vInfty vT g k vu
  have hvstar_pos := vInfty_pos_of_vu_pos hvT0 hvT1 hg hk hvu
  have htend : Tendsto (fun t ↦ t⁻¹ * (cellRhs vT g k vu (vstar + t) - cellRhs vT g k vu vstar))
      (𝓝[<] 0) (𝓝 (firingCurrentDeriv vT vstar - g * (k + 1))) := by
    simpa [smul_eq_mul] using (hasDerivAt_cellRhs vT g k vu vstar).tendsto_slope_zero_left
  obtain ⟨δ, hδ, hmem⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Ioi_mem_nhds hpos))
  set t : ℝ := -min (δ / 2) (vstar / 2)
  have ht_neg : t < 0 := by linarith [lt_min (half_pos hδ) (half_pos hvstar_pos)]
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_neg ht_neg]; linarith [min_le_left (δ / 2) (vstar / 2)]
  have hval := hmem ⟨ht_dist, ht_neg⟩
  rw [Set.mem_preimage, Set.mem_Ioi, cellRhs_vInfty hvT0 hvT1 hg hk hvu.le, sub_zero] at hval
  have hcr_neg : cellRhs vT g k vu (vstar + t) < 0 := by
    by_contra hge
    linarith [mul_nonpos_of_nonpos_of_nonneg (inv_lt_zero.mpr ht_neg).le (not_lt.mp hge)]
  have hcr_pos := cellRhs_pos_of_Ico_vInfty hvT0 hg hk hvu (v := vstar + t)
    ⟨by linarith [min_le_right (δ / 2) (vstar / 2)], by linarith⟩
  linarith

private theorem vInfty_mem_Ioo_of_brackets {vT Vu g k v_lo v_hi c : ℝ}
    (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : 0 < Vu) (hc : 0 < c)
    (hv_lo : 0 ≤ v_lo) (hlo_lt_hi : v_lo < v_hi)
    (hpos : ∀ v ∈ Set.Icc 0 v_lo, c ≤ cellRhs vT g k Vu v) (hneg : cellRhs vT g k Vu v_hi ≤ -c) :
    ∃ δ > 0, ∀ ⦃p : ℝ × ℝ⦄, p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ) →
      dist p (g, k) < δ → vInfty vT p.1 p.2 Vu ∈ Set.Ioo v_lo v_hi := by
  set M : ℝ := (|k| + 2 + |g|) * |v_hi| + Vu + 1; have hM : 0 < M := by positivity
  set δ : ℝ := min 1 (c / (2 * M))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  have hδM : δ * M ≤ c / 2 :=
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq (by field_simp [hM.ne'])
  have hpert : ∀ v ∈ Set.Icc 0 v_hi, |cellRhs vT p.1 p.2 Vu v - cellRhs vT g k Vu v| ≤ c / 2 :=
    fun v hv ↦ by
      have hk' : |p.2 + 1| ≤ |k| + 2 := by
        have h1 : |p.2 + 1| = |(p.2 - k) + (k + 1)| := by ring_nf
        have h2 := (abs_add_le (p.2 - k) (k + 1)).trans (add_le_add hdist.2.le (abs_add_le k 1))
        rw [abs_one] at h2; linarith [min_le_left (1 : ℝ) (c / (2 * M))]
      have hslope : |(p.1 - g) * (p.2 + 1) + g * (p.2 - k)| ≤ δ * (|k| + 2 + |g|) := by
        have h1 := mul_le_mul hdist.1.le hk' (abs_nonneg _) hδ.le
        have h2 := mul_le_mul_of_nonneg_left hdist.2.le (abs_nonneg g)
        rw [← abs_mul] at h1 h2; linarith [abs_add_le ((p.1 - g) * (p.2 + 1)) (g * (p.2 - k))]
      have ht1 : |-((p.1 - g) * (p.2 + 1) + g * (p.2 - k)) * v| ≤
          δ * ((|k| + 2 + |g|) * |v_hi|) := by
        rw [abs_mul, abs_neg, abs_of_nonneg hv.1, abs_of_nonneg (hv_lo.trans hlo_lt_hi.le)]
        exact (mul_le_mul hslope hv.2 hv.1 (by positivity)).trans_eq (by ring)
      have ht2 : |(p.1 - g) * Vu| ≤ δ * Vu := by
        rw [abs_mul, abs_of_pos hVu]; exact mul_le_mul_of_nonneg_right hdist.1.le hVu.le
      have hdiff : cellRhs vT p.1 p.2 Vu v - cellRhs vT g k Vu v =
          -((p.1 - g) * (p.2 + 1) + g * (p.2 - k)) * v + (p.1 - g) * Vu := by
        simp only [cellRhs_def, gapCurrent_def]; ring
      rw [hdiff]; have := (abs_add_le _ _).trans (add_le_add ht1 ht2)
      have : δ * ((|k| + 2 + |g|) * |v_hi|) + δ * Vu ≤ δ * M := by dsimp only [M]; linarith
      linarith
  have hp_pos : ∀ v ∈ Set.Icc 0 v_lo, 0 < cellRhs vT p.1 p.2 Vu v := fun v hv ↦ by
    linarith [hpos v hv, (abs_le.mp (hpert v ⟨hv.1, hv.2.trans hlo_lt_hi.le⟩)).1]
  have hp_neg : cellRhs vT p.1 p.2 Vu v_hi < 0 := by
    linarith [(abs_le.mp (hpert v_hi ⟨hv_lo.trans hlo_lt_hi.le, le_rfl⟩)).2]
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' hlo_lt_hi.le
    (continuous_cellRhs vT p.1 p.2 Vu).continuousOn ⟨hp_neg.le, (hp_pos v_lo ⟨hv_lo, le_rfl⟩).le⟩
  have hv_eq := cellRhs_vInfty hvT0 (by linarith) hp.1 hp.2 hVu.le
  refine ⟨?_, lt_of_le_of_ne (((isSmallestEquilibrium_vInfty hvT0 (by linarith) hp.1 hp.2
    hVu.le).2 w hw_eq).trans hw_mem.2) fun h ↦ by rw [h] at hv_eq; linarith⟩
  by_contra hnot; linarith [hp_pos (vInfty vT p.1 p.2 Vu)
    ⟨(vInfty_mem_Icc hvT0 (by linarith) hp.1 hp.2 hVu.le).1, not_lt.mp hnot⟩]

private theorem continuousWithinAt_vInfty_of_deriv_neg {vT Vu g k : ℝ}
    (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : 0 < Vu) (hg : 0 < g) (hk : 0 ≤ k)
    (hderiv : firingCurrentDeriv vT (vInfty vT g k Vu) - g * (k + 1) < 0) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ vInfty vT p.1 p.2 Vu) (Set.Ioi 0 ×ˢ Set.Ici 0) (g, k) := by
  rw [Metric.continuousWithinAt_iff]; intro ε hε; set vstar : ℝ := vInfty vT g k Vu
  have htend : Tendsto (fun t ↦ t⁻¹ * (cellRhs vT g k Vu (vstar + t) - cellRhs vT g k Vu vstar))
      (𝓝[>] 0) (𝓝 (firingCurrentDeriv vT vstar - g * (k + 1))) := by
    simpa [smul_eq_mul] using (hasDerivAt_cellRhs vT g k Vu vstar).tendsto_slope_zero_right
  obtain ⟨η, hη, hmem⟩ := Metric.mem_nhdsWithin_iff.mp (htend (Iio_mem_nhds hderiv))
  set t : ℝ := min (η / 2) (ε / 2); have ht_pos : 0 < t := lt_min (half_pos hη) (half_pos hε)
  have hval := hmem ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hη), ht_pos⟩
  rw [Set.mem_preimage, Set.mem_Iio, cellRhs_vInfty hvT0 (by linarith) hg hk hVu.le,
    sub_zero] at hval
  have hv_hi_neg : cellRhs vT g k Vu (vstar + t) < 0 := by
    by_contra hle; linarith [mul_nonneg (inv_pos.mpr ht_pos).le (not_lt.mp hle)]
  have hv_lo_lt : max 0 (vstar - ε / 2) < vstar :=
    max_lt (vInfty_pos_of_vu_pos hvT0 (by linarith) hg hk hVu) (sub_lt_self vstar (half_pos hε))
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, le_max_left _ _⟩
    (continuous_cellRhs vT g k Vu).continuousOn
  have hm_pos := cellRhs_pos_of_Ico_vInfty hvT0 hg hk hVu ⟨hm_mem.1, hm_mem.2.trans_lt hv_lo_lt⟩
  obtain ⟨δ, hδ, hball⟩ := vInfty_mem_Ioo_of_brackets (v_hi := vstar + t) hvT0 hvT2 hVu
    (lt_min hm_pos (neg_pos.mpr hv_hi_neg)) (le_max_left _ _) (hv_lo_lt.trans (by linarith))
    (fun v hv ↦ (min_le_left _ _).trans (hm_min hv))
    (by linarith [min_le_right (cellRhs vT g k Vu m) (-cellRhs vT g k Vu (vstar + t))])
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩; have hp_mem := hball hp hdist; rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hp_mem.1, le_max_right (0 : ℝ) (vstar - ε / 2)],
    by linarith [hp_mem.2, min_le_right (η / 2) (ε / 2)]⟩

private theorem cellRhs_at_gStar_kStar {vT Vu : ℝ} (hvT0 : 0 < vT) (hVu : 0 < Vu) (v : ℝ) :
    cellRhs vT (gStar vT Vu) (kStar vT Vu) Vu v = -(v - inflectionPoint vT) ^ 3 := by
  have hgs : gStar vT Vu ≠ 0 := (gStar_pos hvT0 hVu).ne'
  rw [cellRhs_def, firingCurrent_def, gapCurrent_def, kStar_def, gMax_eq, gStar_eq_cube,
    inflectionPoint_def]; field_simp [hVu.ne', hgs]; ring

private theorem continuousWithinAt_vInfty_at_gStar {vT Vu : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu) (hle : gStar vT Vu ≤ gMax vT) :
    ContinuousWithinAt (fun p : ℝ × ℝ ↦ vInfty vT p.1 p.2 Vu)
      (Set.Ioi 0 ×ˢ Set.Ici 0) (gStar vT Vu, kStar vT Vu) := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu; have hg_pos := gStar_pos hvT0 hVu_pos
  have hk_nn : 0 ≤ kStar vT Vu := by
    rw [kStar_def, sub_nonneg, le_div_iff₀ hg_pos, one_mul]; exact hle
  have hvi_pos : 0 < inflectionPoint vT := by rw [inflectionPoint_def]; linarith
  have hvstar_eq : vInfty vT (gStar vT Vu) (kStar vT Vu) Vu = inflectionPoint vT := by
    refine le_antisymm ((isSmallestEquilibrium_vInfty hvT0 (by linarith) hg_pos hk_nn
      hVu_pos.le).2 _ (by rw [cellRhs_at_gStar_kStar hvT0 hVu_pos]; ring)) ?_
    by_contra hnot; have hv_eq := cellRhs_vInfty hvT0 (by linarith) hg_pos hk_nn hVu_pos.le
    rw [cellRhs_at_gStar_kStar hvT0 hVu_pos] at hv_eq
    linarith [pow_pos (neg_pos.mpr (sub_neg.mpr (not_le.mp hnot))) 3]
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  set r : ℝ := min (ε / 2) (inflectionPoint vT / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hvi_pos)
  obtain ⟨δ, hδ, hball⟩ := vInfty_mem_Ioo_of_brackets (v_lo := inflectionPoint vT - r)
    (v_hi := inflectionPoint vT + r) hvT0 hvT2 hVu_pos (pow_pos hr 3)
    (by linarith [min_le_right (ε / 2) (inflectionPoint vT / 2)]) (by linarith)
    (fun v hv ↦ by
      rw [cellRhs_at_gStar_kStar hvT0 hVu_pos]
      have hpow : r ^ 3 ≤ (inflectionPoint vT - v) ^ 3 := by gcongr; linarith [hv.2]
      linarith [show -(v - inflectionPoint vT) ^ 3 = (inflectionPoint vT - v) ^ 3 by ring])
    (by rw [cellRhs_at_gStar_kStar hvT0 hVu_pos]; ring_nf; exact le_rfl)
  refine ⟨δ, hδ, fun p hp hdist ↦ ?_⟩; have hp_mem := hball hp hdist; rw [hvstar_eq, Real.dist_eq]
  rw [abs_lt]; exact ⟨by linarith [hp_mem.1, min_le_left (ε / 2) (inflectionPoint vT / 2)],
    by linarith [hp_mem.2, min_le_left (ε / 2) (inflectionPoint vT / 2)]⟩

private theorem vInfty_tangent_eq_tangentPoint {vT Vu g k : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu) (hg1 : gMin vT Vu ≤ g) (hg2 : g < gStar vT Vu)
    (hk : 0 ≤ k) (hk_eq : k = kMax vT Vu g) : vInfty vT g k Vu = tangentPoint vT Vu g := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu; have hg_pos := (gMin_pos hvT0 hvT2 hVu).trans_le hg1
  have hg_mem : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hg1, hg2.le⟩
  set w : ℝ := tangentPoint vT Vu g
  have hw_lt_vi : w < inflectionPoint vT := tangentPoint_gStar hvT0 hvT2 hVu ▸
    strictMonoOn_tangentPoint hvT0 hvT2 hVu hg_mem ⟨(gMin_lt_gStar hvT0 hvT2 hVu).le, le_rfl⟩ hg2
  have hder : firingCurrentDeriv vT w = g * (k + 1) := by
    rw [hk_eq, kMax_of_lt_gStar hg2]; field_simp [hg_pos.ne']; ring
  have heq : cellRhs vT g k Vu w = 0 := by
    rw [cellRhs_def, gapCurrent_def, ← hder]; linarith [tangentPoint_eq hvT0 hvT2 hVu hg_mem]
  refine le_antisymm
    ((isSmallestEquilibrium_vInfty hvT0 (by linarith) hg_pos hk hVu_pos.le).2 w heq) ?_
  by_contra hnot; have hlt := not_le.mp hnot
  have htan_lt := firingCurrent_lt_of_tangent hw_lt_vi (hlt.le.trans hw_lt_vi.le) hlt.ne
  have htan := tangentPoint_eq hvT0 hvT2 hVu hg_mem
  have hv_eq := cellRhs_vInfty hvT0 (by linarith) hg_pos hk hVu_pos.le
  rw [cellRhs_def, gapCurrent_def, sub_eq_zero] at hv_eq
  dsimp only [w] at hder htan_lt; rw [hder] at htan_lt htan; linarith

private theorem deriv_vInfty_eq_zero_cases {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : 0 < g) (hk : 0 ≤ k)
    (hderiv : firingCurrentDeriv vT (vInfty vT g k Vu) - g * (k + 1) = 0) :
    gMin vT Vu ≤ g ∧ g ≤ gStar vT Vu ∧ k = kMax vT Vu g := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu; set vstar : ℝ := vInfty vT g k Vu
  have hm_eq : firingCurrentDeriv vT vstar = g * (k + 1) := sub_eq_zero.mp hderiv
  have hm_pos : 0 < firingCurrentDeriv vT vstar := hm_eq ▸ mul_pos hg (by linarith)
  have hv_mem : vstar ∈ Set.Ioo (localMinPoint vT) (localMaxPoint vT) := by
    rw [firingCurrentDeriv_eq_factor] at hm_pos
    have := (localMinPoint_lt_inflectionPoint vT).trans (inflectionPoint_lt_localMaxPoint vT)
    exact ⟨by by_contra h; nlinarith [not_lt.mp h], by by_contra h; nlinarith [not_lt.mp h]⟩
  have hv_le_vi : vstar ≤ inflectionPoint vT := by
    by_contra hnot; have hvi_lt := not_le.mp hnot
    have hmono : StrictMonoOn (cellRhs vT g k Vu) (Set.Icc (inflectionPoint vT) vstar) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_cellRhs vT g k Vu).continuousOn
        fun x hx ↦ by
          rw [interior_Icc] at hx; rw [(hasDerivAt_cellRhs vT g k Vu x).deriv, sub_pos, ← hm_eq]
          exact strictAntiOn_firingCurrentDeriv vT hx.1.le hvi_lt.le hx.2
    have hvi_neg : cellRhs vT g k Vu (inflectionPoint vT) ≤ 0 := by
      rw [← cellRhs_vInfty hvT0 (by linarith) hg hk hVu_pos.le]
      exact (hmono ⟨le_rfl, hvi_lt.le⟩ ⟨hvi_lt.le, le_rfl⟩ hvi_lt).le
    obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc'
      (by rw [inflectionPoint_def]; linarith : 0 ≤ inflectionPoint vT)
      (continuous_cellRhs vT g k Vu).continuousOn
      ⟨hvi_neg, by rw [cellRhs_zero]; exact (mul_pos hg hVu_pos).le⟩
    exact cellRhs_ne_zero_of_lt_vInfty hvT0 hg hk hVu_pos.le (hw_mem.2.trans_lt hvi_lt) hw_eq
  have htan_eq : firingCurrentDeriv vT vstar * vstar - firingCurrent vT vstar = g * Vu := by
    have hv_eq := cellRhs_vInfty hvT0 (by linarith) hg hk hVu_pos.le
    rw [cellRhs_def, gapCurrent_def, sub_eq_zero] at hv_eq; rw [hm_eq]; linarith
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  have hw₀_le : tangentPointZero vT Vu ≤ vstar := by
    by_contra hnot; have hv_lt := not_le.mp hnot
    have h0 := strictAntiOn_zeroTangencyResidual hvT2 hVu
      ⟨hv_mem.1.le, hv_lt.le.trans hw₀.2.le⟩ ⟨hw₀.1.le, hw₀.2.le⟩ hv_lt
    dsimp only at h0
    rw [tangentPointZero_eq hvT0 hvT2 hVu, sub_self] at h0
    have := mul_le_mul_of_nonneg_right
      (hm_eq ▸ le_mul_of_one_le_right hg.le (by linarith) : g ≤ firingCurrentDeriv vT vstar)
      hVu_pos.le
    linarith [htan_eq]
  have hg_bd : gMin vT Vu ≤ g ∧ g ≤ gStar vT Vu := by
    have h1 := (strictMonoOn_tangentIntercept hvT0).monotoneOn
      ⟨hw₀.1.le, hw₀.2.le.trans (threshold_lt_inflectionPoint hvT2).le⟩ ⟨hv_mem.1.le, hv_le_vi⟩
      hw₀_le
    have h2 := (strictMonoOn_tangentIntercept hvT0).monotoneOn ⟨hv_mem.1.le, hv_le_vi⟩
      (inflectionPoint_mem_criticalSegment vT) hv_le_vi
    have htan_w0 : firingCurrentDeriv vT (tangentPointZero vT Vu) * tangentPointZero vT Vu -
        firingCurrent vT (tangentPointZero vT Vu) = gMin vT Vu * Vu := by
      rw [gMin_def]; linarith [tangentPointZero_eq hvT0 hvT2 hVu]
    have htan_vi : firingCurrentDeriv vT (inflectionPoint vT) * inflectionPoint vT -
        firingCurrent vT (inflectionPoint vT) = gStar vT Vu * Vu := by
      rw [gStar_def]; field_simp [hVu_pos.ne']
    rw [htan_w0, htan_eq] at h1; rw [htan_eq, htan_vi] at h2
    exact ⟨le_of_mul_le_mul_right h1 hVu_pos, le_of_mul_le_mul_right h2 hVu_pos⟩
  refine ⟨hg_bd.1, hg_bd.2, ?_⟩
  rw [kMax_eq_of_mem_Icc hvT0 hvT2 hVu hg_bd, ← eq_tangentPoint_of_mem hvT0 hvT2 hVu hg_bd
    ⟨hv_mem.1.le, hv_le_vi⟩ htan_eq, hm_eq]; field_simp [hg.ne']; ring

/-- Right-hand limit along increasing $k$ on the solid discontinuity curve. -/
theorem tendsto_vInfty_right_on_solidCurve {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg1 : gMin vT Vu ≤ g) (hg2 : g < gStar vT Vu) (hk : 0 ≤ k)
    (hk_eq : k = kMax vT Vu g) :
    Tendsto (fun k' ↦ vInfty vT g k' Vu) (𝓝[>] k) (𝓝 (vInfty vT g k Vu)) := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu; have hg_pos := (gMin_pos hvT0 hvT2 hVu).trans_le hg1
  have hvstar_eq := vInfty_tangent_eq_tangentPoint hvT0 hvT2 hVu hg1 hg2 hk hk_eq
  set w : ℝ := tangentPoint vT Vu g
  have hw_pos : 0 < w := (localMinPoint_pos hvT0).trans ((tangentPointZero_mem_Ioo hvT0 hvT2
    hVu).1.trans_le (tangentPoint_mem_Icc hvT0 hvT2 hVu ⟨hg1, hg2.le⟩).1)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε; set v_lo : ℝ := max 0 (w - ε / 2)
  have hv_lo_lt : v_lo < w := max_lt hw_pos (sub_lt_self w (half_pos hε))
  obtain ⟨m, hm_mem, hm_min⟩ := isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), le_rfl, le_max_left _ _⟩
    (continuous_cellRhs vT g k Vu).continuousOn
  have hm_pos := cellRhs_pos_of_Ico_vInfty hvT0 hg_pos hk hVu_pos
    ⟨hm_mem.1, hvstar_eq ▸ hm_mem.2.trans_lt hv_lo_lt⟩
  set c : ℝ := cellRhs vT g k Vu m
  refine ⟨c / (g * w + 1), div_pos hm_pos (by positivity), fun k' hk'_gt hk'_dist ↦ ?_⟩
  rw [Set.mem_Ioi] at hk'_gt; have hk'_nn : 0 ≤ k' := hk.trans hk'_gt.le
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk'_gt)] at hk'_dist
  have hmul_lt : g * (k' - k) * w < c := by
    have := mul_lt_mul_of_pos_left (lt_add_one (g * w)) (sub_pos.mpr hk'_gt)
    have := (lt_div_iff₀ (by positivity : 0 < g * w + 1)).mp hk'_dist; linarith
  have hdiff : ∀ v, cellRhs vT g k' Vu v = cellRhs vT g k Vu v - g * (k' - k) * v := fun v ↦ by
    simp only [cellRhs_def, gapCurrent_def]; ring
  have hpos_lo : ∀ v ∈ Set.Icc 0 v_lo, 0 < cellRhs vT g k' Vu v := fun v hv ↦ by
    have := mul_le_mul_of_nonneg_left (hv.2.trans hv_lo_lt.le)
      (mul_nonneg hg_pos.le (sub_nonneg.mpr hk'_gt.le))
    have := hm_min hv; change c ≤ cellRhs vT g k Vu v at this; rw [hdiff v]; linarith
  have hw_neg : cellRhs vT g k' Vu w < 0 := by
    have hw0 := hvstar_eq ▸ cellRhs_vInfty hvT0 (by linarith) hg_pos hk hVu_pos.le
    rw [hdiff w, hw0, zero_sub]; linarith [mul_pos (mul_pos hg_pos (sub_pos.mpr hk'_gt)) hw_pos]
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hv_lo_lt.le
    (continuous_cellRhs vT g k' Vu).continuousOn ⟨hw_neg.le, (hpos_lo v_lo ⟨le_max_left _ _,
      le_rfl⟩).le⟩
  have hv'_le := ((isSmallestEquilibrium_vInfty hvT0 (by linarith) hg_pos hk'_nn hVu_pos.le).2 r
    hr_eq).trans hr_mem.2
  have hv'_gt : v_lo < vInfty vT g k' Vu := by
    by_contra hnot
    linarith [hpos_lo (vInfty vT g k' Vu) ⟨(vInfty_mem_Icc hvT0 (by linarith) hg_pos hk'_nn
      hVu_pos.le).1, not_lt.mp hnot⟩, cellRhs_vInfty hvT0 (by linarith) hg_pos hk'_nn hVu_pos.le]
  rw [hvstar_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith [le_max_right (0 : ℝ) (w - ε / 2)], by linarith⟩

/-- Jump discontinuity at every nonnegative point $(g, k)$ on the solid curve
$g_{\min} \le g < g_\ast$, $k = k_{\max}(g)$. -/
theorem not_continuousWithinAt_vInfty_on_solidCurve {vT Vu g k : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu) (hg1 : gMin vT Vu ≤ g) (hg2 : g < gStar vT Vu)
    (hk : 0 ≤ k) (hk_eq : k = kMax vT Vu g) :
    ¬ ContinuousWithinAt (fun p : ℝ × ℝ ↦ vInfty vT p.1 p.2 Vu)
        (Set.Ioi 0 ×ˢ Set.Ici 0) (g, k) := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu
  have hg_pos : 0 < g := (gMin_pos hvT0 hvT2 hVu).trans_le hg1
  have hvstar_eq := vInfty_tangent_eq_tangentPoint hvT0 hvT2 hVu hg1 hg2 hk hk_eq
  set w : ℝ := tangentPoint vT Vu g
  have hw_lt_vi : w < inflectionPoint vT := tangentPoint_gStar hvT0 hvT2 hVu ▸
    strictMonoOn_tangentPoint hvT0 hvT2 hVu ⟨hg1, hg2.le⟩
      ⟨(gMin_lt_gStar hvT0 hvT2 hVu).le, le_rfl⟩ hg2
  have hg_lt_max : g < gMax vT := by
    have hk_eq' : k = firingCurrentDeriv vT w / g - 1 := by rwa [← kMax_of_lt_gStar hg2]
    have hmul_le : g ≤ firingCurrentDeriv vT w := by
      have : 1 ≤ firingCurrentDeriv vT w / g := by linarith
      exact (one_mul g).symm.trans_le ((le_div_iff₀ hg_pos).mp this)
    exact hmul_le.trans_lt
      (strictMonoOn_firingCurrentDeriv vT (tangentPoint_mem_Icc hvT0 hvT2 hVu ⟨hg1, hg2.le⟩).2
        le_rfl hw_lt_vi)
  rw [Metric.continuousWithinAt_iff]; intro hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (inflectionPoint vT - w) (sub_pos.mpr hw_lt_vi)
  have hjump : ∃ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ),
      dist p (g, k) < δ ∧ inflectionPoint vT < vInfty vT p.1 p.2 Vu := by
    rcases eq_or_lt_of_le hk with hk0 | hk_pos
    · have hk0' : k = 0 := hk0.symm
      subst hk0'
      rcases eq_or_lt_of_le hg1 with rfl | hg_gt
      · set g' : ℝ := min (gPeak vT Vu) (gMin vT Vu + δ / 2)
        have hmin_pk := gMin_lt_gPeak hvT0 hvT2 hVu
        have hg'_gt : gMin vT Vu < g' := lt_min hmin_pk (by linarith)
        have hg'_le : g' ≤ gPeak vT Vu := min_le_left _ _
        have hg'_lt : g' < gMax vT := hg'_le.trans_lt (gPeak_lt_gMax hvT0 hvT2 hVu)
        have hg'_pos : 0 < g' := (gMin_pos hvT0 hvT2 hVu).trans hg'_gt
        have hk'_pos : 0 < kMax vT Vu g' := by
          rw [← kMax_gMin_eq hvT0 hvT2 hVu]
          exact kMax_strictMonoOn_left hvT0 hvT2 hVu
            ⟨le_rfl, hmin_pk.le⟩ ⟨hg'_gt.le, hg'_le⟩ hg'_gt
        refine ⟨(g', 0), ⟨hg'_pos, le_rfl⟩, ?_, vInfty_gt_inflectionPoint_of_isAdmissible hvT0 hvT2
          hVu_pos hg'_pos le_rfl ((isAdmissible_iff hvT0 hvT2 hVu hg'_pos le_rfl).mpr ⟨hg'_gt,
            hg'_lt, hk'_pos⟩)⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          abs_of_pos (sub_pos.mpr hg'_gt), max_eq_left (sub_nonneg.mpr hg'_gt.le)]
        linarith [min_le_right (gPeak vT Vu) (gMin vT Vu + δ / 2)]
      · have hpk_lt : gPeak vT Vu < g := by
          by_contra hle
          have hk_pos' : 0 < kMax vT Vu g := by
            rw [← kMax_gMin_eq hvT0 hvT2 hVu]
            exact kMax_strictMonoOn_left hvT0 hvT2 hVu
              ⟨le_rfl, (gMin_lt_gPeak hvT0 hvT2 hVu).le⟩ ⟨hg_gt.le, not_lt.mp hle⟩ hg_gt
          linarith
        set g' : ℝ := max (gPeak vT Vu) (g - δ / 2)
        have hg'_lt_g : g' < g := max_lt hpk_lt (by linarith)
        have hg'_gt : gMin vT Vu < g' := (gMin_lt_gPeak hvT0 hvT2 hVu).trans_le (le_max_left _ _)
        have hg'_lt : g' < gMax vT := hg'_lt_g.trans hg_lt_max
        have hg'_pos : 0 < g' := (gMin_pos hvT0 hvT2 hVu).trans hg'_gt
        have hk'_pos : 0 < kMax vT Vu g' := by
          rw [hk_eq]
          exact kMax_strictAntiOn_right hvT0 hvT2 hVu (le_max_left _ _) hpk_lt.le hg'_lt_g
        refine ⟨(g', 0), ⟨hg'_pos, le_rfl⟩, ?_, vInfty_gt_inflectionPoint_of_isAdmissible hvT0 hvT2
          hVu_pos hg'_pos le_rfl ((isAdmissible_iff hvT0 hvT2 hVu hg'_pos le_rfl).mpr ⟨hg'_gt,
            hg'_lt, hk'_pos⟩)⟩
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
          abs_of_neg (sub_neg.mpr hg'_lt_g), max_eq_left (neg_nonneg.mpr (sub_nonpos.mpr
            hg'_lt_g.le))]
        linarith [le_max_right (gPeak vT Vu) (g - δ / 2)]
    · have hg_gt : gMin vT Vu < g := by
        refine lt_of_le_of_ne hg1 fun h_eq ↦ ?_
        rw [hk_eq, ← h_eq, kMax_gMin_eq hvT0 hvT2 hVu] at hk_pos
        exact lt_irrefl 0 hk_pos
      set k' : ℝ := max 0 (k - δ / 2); have hk'_lt : k' < k := max_lt hk_pos (by linarith)
      refine ⟨(g, k'), ⟨hg_pos, le_max_left _ _⟩, ?_, vInfty_gt_inflectionPoint_of_isAdmissible
        hvT0 hvT2 hVu_pos hg_pos (le_max_left _ _) ((isAdmissible_iff hvT0 hvT2 hVu hg_pos
          (le_max_left 0 _)).mpr ⟨hg_gt, hg_lt_max, hk_eq ▸ hk'_lt⟩)⟩
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero,
        abs_of_neg (sub_neg.mpr hk'_lt), max_eq_right (neg_nonneg.mpr (sub_nonpos.mpr hk'_lt.le))]
      linarith [le_max_right (0 : ℝ) (k - δ / 2)]
  obtain ⟨p, hp_mem, hp_dist, hp_gt⟩ := hjump; have hlt := hball hp_mem hp_dist
  rw [hvstar_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr (hw_lt_vi.trans hp_gt))] at hlt; linarith

/-- Full discontinuity characterization of $v_\infty$ on $(0, \infty) \times [0, \infty)$ for all
$0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem continuousWithinAt_vInfty_iff {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :
    ContinuousWithinAt (fun q : ℝ × ℝ ↦ vInfty vT q.1 q.2 Vu) (Set.Ioi 0 ×ˢ Set.Ici 0) p ↔
        ¬ (gMin vT Vu ≤ p.1 ∧ p.1 < gStar vT Vu ∧ p.2 = kMax vT Vu p.1) := by
  rcases p with ⟨g, k⟩; have hg : 0 < g := hp.1; have hk : 0 ≤ k := hp.2
  have hVu_pos : 0 < Vu := hvT0.trans hVu; constructor
  · exact fun hcont ⟨hg1, hg2, hk_eq⟩ ↦
      not_continuousWithinAt_vInfty_on_solidCurve hvT0 hvT2 hVu hg1 hg2 hk hk_eq hcont
  · intro hnot
    rcases lt_or_eq_of_le (cellRhs_deriv_vInfty_nonpos hvT0 (by linarith) hg hk hVu_pos) with
        hlt | heq
    · exact continuousWithinAt_vInfty_of_deriv_neg hvT0 hvT2 hVu_pos hg hk hlt
    · obtain ⟨hg1, hg2_le, hk_eq⟩ := deriv_vInfty_eq_zero_cases hvT0 hvT2 hVu hg hk heq
      rcases eq_or_lt_of_le hg2_le with rfl | hg2_lt
      · have hle : gStar vT Vu ≤ gMax vT := by
          have hk0 : 0 ≤ kStar vT Vu := by rwa [hk_eq, kMax_gStar_eq] at hk
          rw [kStar_def, sub_nonneg, le_div_iff₀ (gStar_pos hvT0 hVu_pos), one_mul] at hk0
          exact hk0
        rw [hk_eq, kMax_gStar_eq]; exact continuousWithinAt_vInfty_at_gStar hvT0 hvT2 hVu hle
      · exact absurd ⟨hg1, hg2_lt, hk_eq⟩ hnot

/-- Specialization of `continuousWithinAt_vInfty_iff` to $V_u = 1$. -/
theorem continuousWithinAt_vInfty_iff_one {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    {p : ℝ × ℝ} (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)) :
    ContinuousWithinAt (fun q : ℝ × ℝ ↦ vInfty vT q.1 q.2 1) (Set.Ioi 0 ×ˢ Set.Ici 0) p ↔
        ¬ (gMin vT 1 ≤ p.1 ∧ p.1 < gStar vT 1 ∧ p.2 = kMax vT 1 p.1) :=
  continuousWithinAt_vInfty_iff hvT0 hvT2 (by linarith) hp

end Papers.arxiv_2205_12185
