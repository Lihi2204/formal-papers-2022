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

public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2205_12185.CubicModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Cell Firing Response, Non-Monotonicity, and Propagation Regimes

This module formalizes Sections 2.4–2.6 of Erin Munro Krull and Christoph Börgers, *Why
strengthening gap junctions may hinder action potential propagation* (`arXiv:2205.12185`), under
standard Lean axioms.

## Main declarations

- `HasFiringResponse`, `IsAdmissible`, `hasFiringResponse_iff_isAdmissible`: dynamical definition
  of firing via threshold-rest saddle-node collision as $v_u$ rises from $0$ to $V_u$, and its
  exact equivalence with geometric admissibility of the load line $L_{g,k}$ relative to the
  critical segment $[v_{\min}, v_i]$.
- `gMax`, `gStar`, `gMin`, `gPeak`, `kPeak`, `kStar`, `tangentPointZero`, `tangentPoint`, `kMax`:
  critical gap-junction conductances and maximal downstream connectivity boundary, with closed
  forms for $V_u = 1$, strict unimodality on $[g_{\min}, g_{\max}]$, continuity on
  $[g_{\min}, \infty)$, and exact firing characterization `isAdmissible_iff`.
- `exists_erratum_small_Vu_not_admissible`: explicit counterexample demonstrating that when
  $V_u < v_i - F(v_i) / F'(v_i)$, pairs $(g, 0)$ with $g_{\min} < g < g_{\max}$ can fail to be
  admissible.
- `IsActivePropagation`, `IsSemiActivePropagation`, `IsPassivePropagation`: classification of the
  three propagation regimes via $k_{\max}$ and $k_{\mathrm{exc}}$, with concrete rational
  witnesses illustrating non-monotonicity in $g$.

## Source correspondence

- Section 2.4:
  `HasFiringResponse`, `IsAdmissible`, `hasFiringResponse_iff_isAdmissible`.
- Section 2.5:
  `not_isAdmissible_of_le_threshold`, `gMax`, `gStar`, `gMax_le_gStar_iff`, `gMin`, `gPeak`,
  `kPeak`, `kStar`, `kMax`, `isAdmissible_iff`.
- Section 2.6: `IsActivePropagation`, `IsSemiActivePropagation`, `IsPassivePropagation`,
  `exists_active_semiActive_passive_witnesses`.

## Formalization Notes

- Section 2.5 (lines 229–232, 274–277, 307) claims that $L_{g,0}$ is admissible for all
  $g \in (g_{\min}, g_{\max})$ whenever $V_u > v_T$. When $v_T < V_u < v_i - F(v_i) / F'(v_i)$,
  we have $g_{\max} < g_\ast$ and $k_{\max}(g)$ turns negative before $g_{\max}$, so $(g, 0)$ fails
  admissibility on a non-empty subinterval $[g_2, g_{\max}) \subset (g_{\min}, g_{\max})$. See
  `exists_erratum_small_Vu_not_admissible`.
-/

@[expose] public section

namespace Papers.arxiv_2205_12185

open Filter Set

/-! ### 1. Firing Response and Admissibility -/

/-- Geometric admissibility of the gap-junctional load line $L_{g,k}$: it lies strictly below
`firingCurrent` on the critical segment $[v_{\min}, v_i]$ and has slope strictly less than
$F'(v_i)$. -/
def IsAdmissible (vT Vu g k : ℝ) : Prop :=
  (∀ v ∈ criticalSegment vT, gapCurrent g k Vu v < firingCurrent vT v) ∧
    g * (k + 1) < firingCurrentDeriv vT (inflectionPoint vT)

/-- Unfolding lemma for `IsAdmissible`. -/
theorem isAdmissible_def (vT Vu g k : ℝ) : IsAdmissible vT Vu g k ↔
    (∀ v ∈ criticalSegment vT, gapCurrent g k Vu v < firingCurrent vT v) ∧
      g * (k + 1) < firingCurrentDeriv vT (inflectionPoint vT) := Iff.rfl

/-- Reformulation of `IsAdmissible` in terms of positivity of `cellRhs` on the critical
segment. -/
theorem isAdmissible_iff_cellRhs_pos (vT Vu g k : ℝ) : IsAdmissible vT Vu g k ↔
    (∀ v ∈ criticalSegment vT, 0 < cellRhs vT g k Vu v) ∧
      g * (k + 1) < firingCurrentDeriv vT (inflectionPoint vT) := by
  simp only [isAdmissible_def, cellRhs_def, sub_pos]

/-- When $V_u \le v_T$, no parameter pair $(g, k)$ with $g > 0$ and $k \ge 0$ is admissible. -/
theorem not_isAdmissible_of_le_threshold {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) (hVu : Vu ≤ vT) : ¬ IsAdmissible vT Vu g k := by
  rintro ⟨hbelow, _⟩; have hlt := hbelow vT (threshold_mem_criticalSegment hvT0 hvT2)
  rw [firingCurrent_self, gapCurrent_def] at hlt
  linarith [mul_nonneg (mul_nonneg hg.le hk) hvT0.le, mul_nonneg hg.le (sub_nonneg.mpr hVu)]

/-- Lowering downstream coupling $k$ preserves admissibility. -/
theorem isAdmissible_mono_k {vT Vu g k k' : ℝ} (hvT0 : 0 < vT) (hg : 0 < g)
    (hk' : k' ≤ k) (hadm : IsAdmissible vT Vu g k) : IsAdmissible vT Vu g k' := by
  rcases hadm with ⟨hbelow, hslope⟩; refine ⟨fun v hv ↦ ?_, by nlinarith⟩
  have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk' hg.le)
    ((localMinPoint_pos hvT0).trans_le hv.1).le
  exact (show gapCurrent g k' Vu v ≤ gapCurrent g k Vu v by
    rw [gapCurrent_def, gapCurrent_def]; linarith).trans_lt (hbelow v hv)

/-- Dynamical definition of firing: as the upstream voltage $v_u$ rises from $0$ to $V_u$, there
is a critical value $v_{u,c} \in (0, V_u)$ at which a stable resting equilibrium and an unstable
threshold equilibrium collide at a degenerate equilibrium $v_c \ge 0$, and for $v_u \in
(v_{u,c}, V_u]$ no equilibrium remains at or below $v_i$. -/
def HasFiringResponse (vT Vu g k : ℝ) : Prop := ∃ vuc ∈ Set.Ioo 0 Vu, ∃ vc : ℝ,
  0 ≤ vc ∧ cellRhs vT g k vuc vc = 0 ∧ firingCurrentDeriv vT vc = g * (k + 1) ∧
  (∃ v₀ ∈ Set.Ico 0 vuc, ∀ vu ∈ Set.Ioo v₀ vuc, ∃ vRest vThresh : ℝ, 0 ≤ vRest ∧ vRest < vThresh ∧
    cellRhs vT g k vu vRest = 0 ∧ cellRhs vT g k vu vThresh = 0 ∧
    firingCurrentDeriv vT vRest < g * (k + 1) ∧ g * (k + 1) < firingCurrentDeriv vT vThresh) ∧
  (∀ vu ∈ Set.Ioc vuc Vu, ∀ v ≤ inflectionPoint vT, 0 < cellRhs vT g k vu v)

/-- Unfolding lemma for `HasFiringResponse`. -/
theorem hasFiringResponse_def (vT Vu g k : ℝ) : HasFiringResponse vT Vu g k ↔
    ∃ vuc ∈ Set.Ioo 0 Vu, ∃ vc : ℝ,
      0 ≤ vc ∧ cellRhs vT g k vuc vc = 0 ∧ firingCurrentDeriv vT vc = g * (k + 1) ∧
      (∃ v₀ ∈ Set.Ico 0 vuc, ∀ vu ∈ Set.Ioo v₀ vuc,
        ∃ vRest vThresh : ℝ, 0 ≤ vRest ∧ vRest < vThresh ∧
          cellRhs vT g k vu vRest = 0 ∧ cellRhs vT g k vu vThresh = 0 ∧
          firingCurrentDeriv vT vRest < g * (k + 1) ∧
          g * (k + 1) < firingCurrentDeriv vT vThresh) ∧
      (∀ vu ∈ Set.Ioc vuc Vu, ∀ v ≤ inflectionPoint vT, 0 < cellRhs vT g k vu v) := Iff.rfl

private theorem continuous_firingCurrentDeriv (vT : ℝ) : Continuous (firingCurrentDeriv vT) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_firingCurrentDeriv vT x).continuousAt

private theorem firingCurrentDeriv_le_inflectionPoint (vT v : ℝ) :
    firingCurrentDeriv vT v ≤ firingCurrentDeriv vT (inflectionPoint vT) := by
  have h : firingCurrentDeriv vT (inflectionPoint vT) - firingCurrentDeriv vT v =
      3 * (v - inflectionPoint vT) ^ 2 := by
    rw [firingCurrentDeriv_def, firingCurrentDeriv_def, inflectionPoint_def]; ring
  nlinarith [sq_nonneg (v - inflectionPoint vT)]

private theorem firingCurrent_sub_tangent (vT w v : ℝ) :
    firingCurrent vT v - (firingCurrent vT w + firingCurrentDeriv vT w * (v - w)) =
      (v - w) ^ 2 * (3 * inflectionPoint vT - 2 * w - v) := by
  rw [firingCurrent_def, firingCurrent_def, firingCurrentDeriv_def, inflectionPoint_def]; ring

private theorem firingCurrent_lt_of_tangent {vT w v : ℝ}
    (hw : w < inflectionPoint vT) (hv : v ≤ inflectionPoint vT) (hvw : v ≠ w) :
    firingCurrent vT w + firingCurrentDeriv vT w * (v - w) < firingCurrent vT v := by
  linarith [firingCurrent_sub_tangent vT w v, mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hvw))
    (by linarith : 0 < 3 * inflectionPoint vT - 2 * w - v)]

private theorem cellRhs_shift_vu (vT g k vu₁ vu₂ v : ℝ) :
    cellRhs vT g k vu₁ v = cellRhs vT g k vu₂ v + g * (vu₁ - vu₂) := by
  simp only [cellRhs_def, gapCurrent_def]; ring

private theorem existsUnique_firingCurrentDeriv_eq_left {vT m : ℝ}
    (hm0 : 0 < m) (hm_lt : m < firingCurrentDeriv vT (inflectionPoint vT)) :
    ∃! w ∈ Set.Ioo (localMinPoint vT) (inflectionPoint vT), firingCurrentDeriv vT w = m := by
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (localMinPoint_lt_inflectionPoint vT).le
    (continuous_firingCurrentDeriv vT).continuousOn
    ⟨by rw [firingCurrentDeriv_localMinPoint]; exact hm0.le, hm_lt.le⟩
  have hw_gt : localMinPoint vT < w := lt_of_le_of_ne hw_mem.1 fun h ↦ by
    rw [← h, firingCurrentDeriv_localMinPoint] at hw_eq; linarith
  have hw_lt : w < inflectionPoint vT :=
    lt_of_le_of_ne hw_mem.2 fun h ↦ by rw [h] at hw_eq; linarith
  exact ⟨w, ⟨⟨hw_gt, hw_lt⟩, hw_eq⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦
    (strictMonoOn_firingCurrentDeriv vT).injOn hw'_mem.2.le hw_lt.le (hw'_eq.trans hw_eq.symm)⟩

private theorem existsUnique_firingCurrentDeriv_eq_right {vT m : ℝ}
    (hm0 : 0 < m) (hm_lt : m < firingCurrentDeriv vT (inflectionPoint vT)) :
    ∃! w ∈ Set.Ioo (inflectionPoint vT) (localMaxPoint vT), firingCurrentDeriv vT w = m := by
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' (inflectionPoint_lt_localMaxPoint vT).le
    (continuous_firingCurrentDeriv vT).continuousOn
    ⟨by rw [firingCurrentDeriv_localMaxPoint]; exact hm0.le, hm_lt.le⟩
  have hw_gt : inflectionPoint vT < w :=
    lt_of_le_of_ne hw_mem.1 fun h ↦ by rw [← h] at hw_eq; linarith
  have hw_lt : w < localMaxPoint vT := lt_of_le_of_ne hw_mem.2 fun h ↦ by
    rw [h, firingCurrentDeriv_localMaxPoint] at hw_eq; linarith
  exact ⟨w, ⟨⟨hw_gt, hw_lt⟩, hw_eq⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦
    (strictAntiOn_firingCurrentDeriv vT).injOn hw'_mem.1.le hw_gt.le (hw'_eq.trans hw_eq.symm)⟩

private theorem cellRhs_vuc_pos_of_le_inflection {vT g k w v : ℝ} (hg : 0 < g)
    (hw : w < inflectionPoint vT) (hm : firingCurrentDeriv vT w = g * (k + 1))
    (hv : v ≤ inflectionPoint vT) (hvw : v ≠ w) :
    0 < cellRhs vT g k ((g * (k + 1) * w - firingCurrent vT w) / g) v := by
  have hlt := firingCurrent_lt_of_tangent hw hv hvw
  have hEq : cellRhs vT g k ((g * (k + 1) * w - firingCurrent vT w) / g) v =
      firingCurrent vT v - (firingCurrent vT w + firingCurrentDeriv vT w * (v - w)) := by
    rw [cellRhs_def, gapCurrent_def, hm]; field_simp [hg.ne']; ring
  linarith

/-- As $v_u \to v_{u,c}^-$, the stable resting equilibrium and unstable threshold equilibrium
coexist in $(0, v_c)$ and $(v_c, v_i)$ respectively and converge to the collision voltage $v_c$. -/
theorem exists_rest_thresh_colliding_near_vuc {vT g k vc : ℝ}
    (hvT0 : 0 < vT) (hg : 0 < g) (hvc : vc ∈ Set.Ioo (localMinPoint vT) (inflectionPoint vT))
    (hder : firingCurrentDeriv vT vc = g * (k + 1)) :
    let vuc := (g * (k + 1) * vc - firingCurrent vT vc) / g
    ∀ ε > 0, ∃ δ > 0, ∀ vu ∈ Set.Ioo (vuc - δ) vuc,
      0 < vu ∧ ∃ vRest ∈ Set.Ioo 0 vc, ∃ vThresh ∈ Set.Ioo vc (inflectionPoint vT),
        cellRhs vT g k vu vRest = 0 ∧ cellRhs vT g k vu vThresh = 0 ∧
        firingCurrentDeriv vT vRest < g * (k + 1) ∧ g * (k + 1) < firingCurrentDeriv vT vThresh ∧
        vc - vRest < ε ∧ vThresh - vc < ε := by
  dsimp only; set vuc : ℝ := (g * (k + 1) * vc - firingCurrent vT vc) / g; intro ε hε
  have hvc_pos : 0 < vc := (localMinPoint_pos hvT0).trans hvc.1; have hvuc_pos : 0 < vuc := by
    have h0 := cellRhs_vuc_pos_of_le_inflection (k := k) hg hvc.2 hder
      ((localMinPoint_pos hvT0).trans (localMinPoint_lt_inflectionPoint vT)).le hvc_pos.ne
    rw [cellRhs_zero] at h0; exact pos_of_mul_pos_right h0 hg.le
  set r : ℝ := min (ε / 2) (min (vc / 2) ((inflectionPoint vT - vc) / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (by linarith) (by linarith [hvc.2]))
  have hrm := min_le_right (ε / 2) (min (vc / 2) ((inflectionPoint vT - vc) / 2))
  have hc_lo := cellRhs_vuc_pos_of_le_inflection hg hvc.2 hder
    ((sub_lt_self vc hr).le.trans hvc.2.le) (sub_lt_self vc hr).ne
  have hc_hi : 0 < cellRhs vT g k vuc (vc + r) :=
    cellRhs_vuc_pos_of_le_inflection hg hvc.2 hder
      (by linarith [hrm.trans (min_le_right (vc / 2) _)]) (by linarith)
  set c : ℝ := min (cellRhs vT g k vuc (vc - r)) (cellRhs vT g k vuc (vc + r))
  refine ⟨min vuc (c / g), lt_min hvuc_pos (div_pos (lt_min hc_lo hc_hi) hg), fun vu hvu ↦ ?_⟩
  have hsub : vuc - vu < c / g := by linarith [min_le_right vuc (c / g), hvu.1]
  have hgap : g * (vuc - vu) < c := by rwa [lt_div_iff₀ hg, mul_comm] at hsub
  have hvuc_col : cellRhs vT g k vuc vc = 0 := by
    rw [cellRhs_def, gapCurrent_def]; dsimp only [vuc]; field_simp [hg.ne']; ring
  have hlo_pos : 0 < cellRhs vT g k vu (vc - r) := by
    rw [cellRhs_shift_vu vT g k vu vuc]
    linarith [min_le_left (cellRhs vT g k vuc (vc - r)) (cellRhs vT g k vuc (vc + r))]
  have hvc_neg : cellRhs vT g k vu vc < 0 := by
    rw [cellRhs_shift_vu vT g k vu vuc, hvuc_col, zero_add]
    linarith [mul_neg_of_pos_of_neg hg (sub_neg.mpr hvu.2)]
  have hhi_pos : 0 < cellRhs vT g k vu (vc + r) := by
    rw [cellRhs_shift_vu vT g k vu vuc]
    linarith [min_le_right (cellRhs vT g k vuc (vc - r)) (cellRhs vT g k vuc (vc + r))]
  obtain ⟨vRest, hvR_mem, hvR_eq⟩ := intermediate_value_Icc' (sub_lt_self vc hr).le
    (continuous_cellRhs vT g k vu).continuousOn ⟨hvc_neg.le, hlo_pos.le⟩
  obtain ⟨vThresh, hvT_mem, hvT_eq⟩ := intermediate_value_Icc (lt_add_of_pos_right vc hr).le
    (continuous_cellRhs vT g k vu).continuousOn ⟨hvc_neg.le, hhi_pos.le⟩
  have hvR_lt : vRest < vc := lt_of_le_of_ne hvR_mem.2 fun h ↦ by rw [h] at hvR_eq; linarith
  have hvc_lt : vc < vThresh := lt_of_le_of_ne hvT_mem.1 fun h ↦ by rw [← h] at hvT_eq; linarith
  have hvTh_lt : vThresh < inflectionPoint vT := by
    linarith [hvT_mem.2, hrm.trans (min_le_right (vc / 2) _)]
  refine ⟨by linarith [min_le_left vuc (c / g), hvu.1], vRest,
    ⟨by linarith [hvR_mem.1, hrm.trans (min_le_left (vc / 2) _)], hvR_lt⟩,
    vThresh, ⟨hvc_lt, hvTh_lt⟩, hvR_eq, hvT_eq,
    hder ▸ strictMonoOn_firingCurrentDeriv vT (hvR_lt.le.trans hvc.2.le) hvc.2.le hvR_lt,
    hder ▸ strictMonoOn_firingCurrentDeriv vT hvc.2.le hvTh_lt.le hvc_lt,
    by linarith [hvR_mem.1, min_le_left (ε / 2) (min (vc / 2) ((inflectionPoint vT - vc) / 2))],
    by linarith [hvT_mem.2, min_le_left (ε / 2) (min (vc / 2) ((inflectionPoint vT - vc) / 2))]⟩

/-- Equivalence between the dynamical firing-response definition and geometric admissibility
of $L_{g,k}$. -/
theorem hasFiringResponse_iff_isAdmissible {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hg : 0 < g) (hk : 0 ≤ k) : HasFiringResponse vT Vu g k ↔ IsAdmissible vT Vu g k := by
  constructor
  · rintro ⟨vuc, hvuc, _, _, _, _, ⟨v₀, hv₀, hnear⟩, hpost⟩
    obtain ⟨_, vThresh, _, _, _, _, _, hTh_gt⟩ := hnear ((v₀ + vuc) / 2)
      ⟨by linarith [hv₀.2], by linarith [hv₀.2]⟩
    exact ⟨fun v hv ↦ by
      have hpos := hpost Vu ⟨hvuc.2, le_rfl⟩ v hv.2; rwa [cellRhs_def, sub_pos] at hpos,
      hTh_gt.trans_le (firingCurrentDeriv_le_inflectionPoint vT vThresh)⟩
  · rintro ⟨hbelow, hslope⟩; set m : ℝ := g * (k + 1)
    obtain ⟨w, ⟨hw_mem, hw_deriv⟩, _⟩ :=
      existsUnique_firingCurrentDeriv_eq_left (mul_pos hg (by linarith)) hslope
    have hw0 : 0 < w := (localMinPoint_pos hvT0).trans hw_mem.1
    set vuc : ℝ := (m * w - firingCurrent vT w) / g
    have hvuc_pos : 0 < vuc := by
      have h0 := cellRhs_vuc_pos_of_le_inflection (k := k) hg hw_mem.2 hw_deriv
        ((localMinPoint_pos hvT0).trans (localMinPoint_lt_inflectionPoint vT)).le hw0.ne
      rw [cellRhs_zero] at h0; exact pos_of_mul_pos_right h0 hg.le
    have hvuc_lt : vuc < Vu := by
      have hlt := hbelow w ⟨hw_mem.1.le, hw_mem.2.le⟩
      rw [gapCurrent_def] at hlt; dsimp only [vuc, m]; rw [div_lt_iff₀ hg]; linarith
    have hcol : cellRhs vT g k vuc w = 0 := by
      rw [cellRhs_def, gapCurrent_def]; dsimp only [vuc, m]; field_simp [hg.ne']; ring
    have hpost : ∀ vu ∈ Set.Ioc vuc Vu, ∀ v ≤ inflectionPoint vT, 0 < cellRhs vT g k vu v := by
      intro vu hvu v hv
      have hnn : 0 ≤ cellRhs vT g k vuc v := (eq_or_ne v w).elim (fun h ↦ h ▸ hcol.ge)
        (fun h ↦ (cellRhs_vuc_pos_of_le_inflection hg hw_mem.2 hw_deriv hv h).le)
      rw [cellRhs_shift_vu vT g k vu vuc v]; linarith [mul_pos hg (sub_pos.mpr hvu.1)]
    obtain ⟨δ, hδ, hnear⟩ :=
      exists_rest_thresh_colliding_near_vuc hvT0 hg hw_mem hw_deriv 1 zero_lt_one
    refine ⟨vuc, ⟨hvuc_pos, hvuc_lt⟩, w, hw0.le, hcol, hw_deriv,
      ⟨max 0 (vuc - δ), ⟨le_max_left _ _, max_lt hvuc_pos (sub_lt_self vuc hδ)⟩, fun vu hvu ↦ ?_⟩,
      hpost⟩
    obtain ⟨_, vR, hvR, vTh, hvTh, hR0, hTh0, hdR, hdTh, _⟩ :=
      hnear vu ⟨(le_max_right _ _).trans_lt hvu.1, hvu.2⟩
    exact ⟨vR, vTh, hvR.1.le, hvR.2.trans hvTh.1, hR0, hTh0, hdR, hdTh⟩

/-- Any collision equilibrium witnessing `HasFiringResponse` must lie strictly in the interior
of the critical segment $(v_{\min}, v_i)$, with collision upstream voltage
$v_{u,c} = (g(k+1)v_c - F(v_c)) / g$. -/
theorem thresholdRestCollision_mem_criticalSegment {vT Vu g k vuc vc : ℝ}
    (hg : 0 < g) (hk : 0 ≤ k) (hvuc : vuc ∈ Set.Ioo 0 Vu)
    (hcol : cellRhs vT g k vuc vc = 0) (hder : firingCurrentDeriv vT vc = g * (k + 1))
    (hnear : ∃ v₀ ∈ Set.Ico 0 vuc, ∀ vu ∈ Set.Ioo v₀ vuc,
      ∃ vRest vThresh : ℝ, 0 ≤ vRest ∧ vRest < vThresh ∧
        cellRhs vT g k vu vRest = 0 ∧ cellRhs vT g k vu vThresh = 0 ∧
        firingCurrentDeriv vT vRest < g * (k + 1) ∧ g * (k + 1) < firingCurrentDeriv vT vThresh)
    (hpost : ∀ vu ∈ Set.Ioc vuc Vu, ∀ v ≤ inflectionPoint vT, 0 < cellRhs vT g k vu v) :
    vc ∈ Set.Ioo (localMinPoint vT) (inflectionPoint vT) ∧
      vuc = (g * (k + 1) * vc - firingCurrent vT vc) / g := by
  rcases hnear with ⟨v₀, hv₀, hnear⟩
  obtain ⟨_, vThresh, _, _, _, _, _, hTh_gt⟩ := hnear ((v₀ + vuc) / 2)
    ⟨by linarith [hv₀.2], by linarith [hv₀.2]⟩
  have hm_lt := hTh_gt.trans_le (firingCurrentDeriv_le_inflectionPoint vT vThresh)
  obtain ⟨w₁, ⟨hw₁_mem, hw₁_der⟩, _⟩ :=
    existsUnique_firingCurrentDeriv_eq_left (mul_pos hg (by linarith)) hm_lt
  obtain ⟨w₂, ⟨hw₂_mem, hw₂_der⟩, _⟩ :=
    existsUnique_firingCurrentDeriv_eq_right (mul_pos hg (by linarith)) hm_lt
  have hvc_cases : vc = w₁ ∨ vc = w₂ := (le_or_gt vc (inflectionPoint vT)).elim
    (fun h ↦ Or.inl ((strictMonoOn_firingCurrentDeriv vT).injOn h hw₁_mem.2.le
      (hder.trans hw₁_der.symm)))
    (fun h ↦ Or.inr ((strictAntiOn_firingCurrentDeriv vT).injOn h.le hw₂_mem.1.le
      (hder.trans hw₂_der.symm)))
  have hvc_eq : vc = w₁ := by
    rcases hvc_cases with rfl | hvc_w2
    · rfl
    · exfalso
      have hmono : StrictMonoOn (cellRhs vT g k vuc) (Set.Icc w₁ w₂) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc w₁ w₂)
          (continuous_cellRhs vT g k vuc).continuousOn fun x hx ↦ ?_
        rw [interior_Icc] at hx; rw [(hasDerivAt_cellRhs vT g k vuc x).deriv, sub_pos]
        exact (le_or_gt x (inflectionPoint vT)).elim
          (fun h ↦ hw₁_der ▸ strictMonoOn_firingCurrentDeriv vT hw₁_mem.2.le h hx.1)
          (fun h ↦ hw₂_der ▸ strictAntiOn_firingCurrentDeriv vT h.le hw₂_mem.1.le hx.2)
      have hneg : cellRhs vT g k vuc w₁ < 0 := by
        rw [← hcol, hvc_w2]
        exact hmono ⟨le_rfl, (hw₁_mem.2.trans hw₂_mem.1).le⟩
          ⟨(hw₁_mem.2.trans hw₂_mem.1).le, le_rfl⟩ (hw₁_mem.2.trans hw₂_mem.1)
      set c : ℝ := -cellRhs vT g k vuc w₁; set vu : ℝ := min Vu (vuc + c / (2 * g))
      have hpos := hpost vu ⟨lt_min hvuc.2 (lt_add_of_pos_right vuc (div_pos (neg_pos.mpr hneg)
        (by linarith))), min_le_left _ _⟩ w₁ hw₁_mem.2.le
      rw [cellRhs_shift_vu vT g k vu vuc w₁] at hpos
      have hle_vu : vu - vuc ≤ c / (2 * g) := by linarith [min_le_right Vu (vuc + c / (2 * g))]
      have hle : g * (vu - vuc) ≤ c / 2 :=
        (mul_le_mul_of_nonneg_left hle_vu hg.le).trans_eq (by field_simp [hg.ne'])
      linarith
  refine ⟨hvc_eq ▸ hw₁_mem, ?_⟩
  rw [cellRhs_def, gapCurrent_def, sub_eq_zero] at hcol; field_simp [hg.ne']; linarith

/-- Whenever `IsAdmissible vT Vu g k` holds, $v_\infty(g, k)$ lies strictly above $v_i$. -/
theorem vInfty_gt_inflectionPoint_of_isAdmissible {vT Vu g k : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : 0 < Vu) (hg : 0 < g) (hk : 0 ≤ k)
    (hadm : IsAdmissible vT Vu g k) : inflectionPoint vT < vInfty vT g k Vu := by
  obtain ⟨vuc, hvuc, _, _, _, _, _, hpost⟩ :=
    (hasFiringResponse_iff_isAdmissible hvT0 hvT2 hg hk).mpr hadm
  by_contra hle; linarith [hpost Vu ⟨hvuc.2, le_rfl⟩ (vInfty vT g k Vu) (not_lt.mp hle),
    cellRhs_vInfty hvT0 (by linarith) hg hk hVu.le]

/-! ### 2. Non-Monotonicity, Critical Conductances, and `kMax` -/

/-- Upper conductance threshold $g_{\max} = F'(v_i)$ above which the load-line slope always exceeds
$F'(v_i)$. -/
noncomputable def gMax (vT : ℝ) : ℝ := firingCurrentDeriv vT (inflectionPoint vT)

/-- Unfolding lemma for `gMax`. -/
theorem gMax_def (vT : ℝ) : gMax vT = firingCurrentDeriv vT (inflectionPoint vT) := rfl

/-- Closed-form expression $g_{\max} = (v_T^2 - v_T + 1) / 3$. -/
theorem gMax_eq (vT : ℝ) : gMax vT = (vT ^ 2 - vT + 1) / 3 :=
  firingCurrentDeriv_inflectionPoint_eq vT

/-- Positivity of $g_{\max}$ for every threshold $v_T$. -/
theorem gMax_pos (vT : ℝ) : 0 < gMax vT := firingCurrentDeriv_inflectionPoint_pos vT

/-- Transitional conductance $g_\ast = (F'(v_i) v_i - F(v_i)) / V_u$ where the tangent at the
inflection point passes through $(0, -g_\ast V_u)$. -/
noncomputable def gStar (vT Vu : ℝ) : ℝ :=
  (firingCurrentDeriv vT (inflectionPoint vT) * inflectionPoint vT -
    firingCurrent vT (inflectionPoint vT)) / Vu

/-- Unfolding lemma for `gStar`. -/
theorem gStar_def (vT Vu : ℝ) : gStar vT Vu = (firingCurrentDeriv vT (inflectionPoint vT) *
    inflectionPoint vT - firingCurrent vT (inflectionPoint vT)) / Vu := rfl

/-- Exact cubic formula $g_\ast = v_i^3 / V_u$. -/
theorem gStar_eq_cube (vT Vu : ℝ) : gStar vT Vu = inflectionPoint vT ^ 3 / Vu := by
  rw [gStar_def, firingCurrentDeriv_inflectionPoint_eq, firingCurrent_def, inflectionPoint_def]
  ring

/-- Positivity of $g_\ast$ when $0 < v_T$ and $0 < V_u$. -/
theorem gStar_pos {vT Vu : ℝ} (hvT0 : 0 < vT) (hVu : 0 < Vu) : 0 < gStar vT Vu := by
  rw [gStar_eq_cube]; exact div_pos (pow_pos (by rw [inflectionPoint_def]; linarith) 3) hVu

/-- Characterization of $g_{\max} \le g_\ast$ via the $v$-intercept of the tangent line at
$(v_i, F(v_i))$. -/
theorem gMax_le_gStar_iff {vT Vu : ℝ} (hVu : 0 < Vu) :
    gMax vT ≤ gStar vT Vu ↔ Vu ≤ inflectionPoint vT -
      firingCurrent vT (inflectionPoint vT) / firingCurrentDeriv vT (inflectionPoint vT) := by
  have hgmax := firingCurrentDeriv_inflectionPoint_pos vT
  rw [gMax_def, gStar_def, le_div_iff₀ hVu]
  have hrhs : inflectionPoint vT -
      firingCurrent vT (inflectionPoint vT) / firingCurrentDeriv vT (inflectionPoint vT) =
      (firingCurrentDeriv vT (inflectionPoint vT) * inflectionPoint vT -
        firingCurrent vT (inflectionPoint vT)) / firingCurrentDeriv vT (inflectionPoint vT) := by
    field_simp [hgmax.ne']
  rw [hrhs, le_div_iff₀ hgmax, mul_comm]

/-- Dual characterization of $g_\ast < g_{\max}$. -/
theorem gStar_lt_gMax_iff {vT Vu : ℝ} (hVu : 0 < Vu) : gStar vT Vu < gMax vT ↔ inflectionPoint vT -
    firingCurrent vT (inflectionPoint vT) / firingCurrentDeriv vT (inflectionPoint vT) < Vu :=
  not_le.symm.trans ((gMax_le_gStar_iff hVu).not.trans not_le)

/-- For $0 < v_T < 1 / 2$, the $v$-intercept of the inflection-point tangent lies strictly above
$v_T$. -/
theorem threshold_lt_inflectionTangentIntercept {vT : ℝ} (hvT2 : vT < 1 / 2) :
    vT < inflectionPoint vT -
      firingCurrent vT (inflectionPoint vT) / firingCurrentDeriv vT (inflectionPoint vT) := by
  have hgmax := firingCurrentDeriv_inflectionPoint_pos vT
  have hdiff : firingCurrentDeriv vT (inflectionPoint vT) * (inflectionPoint vT - vT) -
      firingCurrent vT (inflectionPoint vT) = (1 - 2 * vT) ^ 3 / 27 := by
    rw [firingCurrentDeriv_inflectionPoint_eq, firingCurrent_def, inflectionPoint_def]; ring
  have hpos : 0 < (1 - 2 * vT) ^ 3 / 27 := div_pos (pow_pos (by linarith) 3) (by norm_num)
  rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hgmax]; linarith

/-- For $V_u = 1$ and $0 < v_T < 1 / 2$, we always have $g_\ast < g_{\max}$. -/
theorem gStar_lt_gMax_one {vT : ℝ} (hvT2 : vT < 1 / 2) : gStar vT 1 < gMax vT := by
  have hdiff : gMax vT - gStar vT 1 = (2 - vT) ^ 3 / 27 := by
    rw [gMax_eq, gStar_eq_cube, inflectionPoint_def]; ring
  linarith [div_pos (pow_pos (by linarith : 0 < 2 - vT) 3) (by norm_num : (0 : ℝ) < 27)]

/-- Peak downstream connectivity ratio $k_{\mathrm{peak}} = V_u / v_T - 1$. -/
noncomputable def kPeak (vT Vu : ℝ) : ℝ := Vu / vT - 1

/-- Unfolding lemma for `kPeak`. -/
theorem kPeak_def (vT Vu : ℝ) : kPeak vT Vu = Vu / vT - 1 := rfl

/-- Conductance $g_{\mathrm{peak}} = F'(v_T) v_T / V_u$ maximizing $k_{\max}(g)$. -/
noncomputable def gPeak (vT Vu : ℝ) : ℝ := firingCurrentDeriv vT vT * vT / Vu

/-- Unfolding lemma for `gPeak`. -/
theorem gPeak_def (vT Vu : ℝ) : gPeak vT Vu = firingCurrentDeriv vT vT * vT / Vu := rfl

/-- Connectivity value $k_\ast = g_{\max} / g_\ast - 1$ at the transition conductance $g_\ast$. -/
noncomputable def kStar (vT Vu : ℝ) : ℝ := gMax vT / gStar vT Vu - 1

/-- Unfolding lemma for `kStar`. -/
theorem kStar_def (vT Vu : ℝ) : kStar vT Vu = gMax vT / gStar vT Vu - 1 := rfl

/-- Positivity of `kPeak` when $0 < v_T < V_u$. -/
theorem kPeak_pos {vT Vu : ℝ} (hvT0 : 0 < vT) (hVu : vT < Vu) : 0 < kPeak vT Vu := by
  rw [kPeak_def, sub_pos, lt_div_iff₀ hvT0]; linarith

/-- Positivity of `gPeak` when $0 < v_T < 1$ and $0 < V_u$. -/
theorem gPeak_pos {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT1 : vT < 1) (hVu : 0 < Vu) : 0 < gPeak vT Vu :=
  div_pos (mul_pos (firingCurrentDeriv_self_pos hvT0 hvT1) hvT0) hVu

/-- Fundamental identity $g_{\mathrm{peak}} (k_{\mathrm{peak}} + 1) = F'(v_T)$. -/
theorem gPeak_mul_kPeak_add_one {vT Vu : ℝ} (hvT0 : 0 < vT) (hVu : 0 < Vu) :
    gPeak vT Vu * (kPeak vT Vu + 1) = firingCurrentDeriv vT vT := by
  rw [gPeak_def, kPeak_def]; field_simp [hvT0.ne', hVu.ne']; ring

private def zeroTangencyResidual (vT Vu w : ℝ) : ℝ :=
  firingCurrentDeriv vT w * (w - Vu) - firingCurrent vT w

private def tangentIntercept (vT w : ℝ) : ℝ := firingCurrentDeriv vT w * w - firingCurrent vT w

private theorem hasDerivAt_zeroTangencyResidual (vT Vu w : ℝ) :
    HasDerivAt (zeroTangencyResidual vT Vu) (firingCurrentSecondDeriv vT w * (w - Vu)) w :=
  ((hasDerivAt_firingCurrentDeriv vT w).mul ((hasDerivAt_id w).sub_const Vu) |>.sub
    (hasDerivAt_firingCurrent vT w)).congr_deriv (by simp only [id]; ring)

private theorem strictAntiOn_zeroTangencyResidual {vT Vu : ℝ} (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    StrictAntiOn (zeroTangencyResidual vT Vu) (Set.Icc (localMinPoint vT) vT) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_zeroTangencyResidual vT Vu x).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_zeroTangencyResidual vT Vu x).deriv,
    firingCurrentSecondDeriv_eq]
  exact mul_neg_of_pos_of_neg
    (by linarith [hx.2.trans (threshold_lt_inflectionPoint hvT2)]) (by linarith [hx.2])

/-- Existence and uniqueness of the zero-tangency abscissa $w_0 \in [v_{\min}, v_T]$ where
$F'(w)(w - V_u) = F(w)$. -/
theorem existsUnique_tangentPointZero {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : ∃! w ∈ Set.Icc (localMinPoint vT) vT,
      firingCurrentDeriv vT w * (w - Vu) - firingCurrent vT w = 0 := by
  have hpos : 0 < zeroTangencyResidual vT Vu (localMinPoint vT) := by
    rw [zeroTangencyResidual, firingCurrentDeriv_localMinPoint, zero_mul, zero_sub, neg_pos]
    exact firingCurrent_localMinPoint_neg hvT0 (by linarith)
  have hneg : zeroTangencyResidual vT Vu vT < 0 := by
    rw [zeroTangencyResidual, firingCurrent_self, sub_zero]
    exact mul_neg_of_pos_of_neg (firingCurrentDeriv_self_pos hvT0 (by linarith)) (sub_neg.mpr hVu)
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' (localMinPoint_lt_threshold hvT0).le
    (fun x _ ↦ (hasDerivAt_zeroTangencyResidual vT Vu x).continuousAt.continuousWithinAt)
    ⟨hneg.le, hpos.le⟩
  exact ⟨w, ⟨hw_mem, hw_eq⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦
    (strictAntiOn_zeroTangencyResidual hvT2 hVu).injOn hw'_mem hw_mem (hw'_eq.trans hw_eq.symm)⟩

private theorem hasDerivAt_tangentIntercept (vT w : ℝ) :
    HasDerivAt (tangentIntercept vT) (firingCurrentSecondDeriv vT w * w) w :=
  ((hasDerivAt_firingCurrentDeriv vT w).mul (hasDerivAt_id w) |>.sub
    (hasDerivAt_firingCurrent vT w)).congr_deriv (by simp only [id]; ring)

private theorem strictMonoOn_tangentIntercept {vT : ℝ} (hvT0 : 0 < vT) :
    StrictMonoOn (tangentIntercept vT) (criticalSegment vT) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x _ ↦ (hasDerivAt_tangentIntercept vT x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_tangentIntercept vT x).deriv, firingCurrentSecondDeriv_eq]
  exact mul_pos (by linarith [hx.2]) ((localMinPoint_pos hvT0).trans hx.1)

/-- The unique tangency abscissa $w_0 \in (v_{\min}, v_T)$ at which the line through $(V_u, 0)$
is tangent to the graph of $F$ on the critical segment. -/
noncomputable def tangentPointZero (vT Vu : ℝ) : ℝ := if h : 0 < vT ∧ vT < 1 / 2 ∧ vT < Vu then
  Classical.choose (existsUnique_tangentPointZero h.1 h.2.1 h.2.2).exists else 0

/-- Membership $w_0 \in (v_{\min}, v_T)$ of `tangentPointZero`. -/
theorem tangentPointZero_mem_Ioo {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : tangentPointZero vT Vu ∈ Set.Ioo (localMinPoint vT) vT := by
  simp only [tangentPointZero, hvT0, hvT2, hVu, and_self, ↓reduceDIte]
  have hspec := Classical.choose_spec (existsUnique_tangentPointZero hvT0 hvT2 hVu).exists
  refine ⟨lt_of_le_of_ne hspec.1.1 fun h0 ↦ ?_, lt_of_le_of_ne hspec.1.2 fun h1 ↦ ?_⟩
  · have heq := hspec.2; rw [← h0, firingCurrentDeriv_localMinPoint, zero_mul, zero_sub] at heq
    linarith [firingCurrent_localMinPoint_neg hvT0 (by linarith)]
  · have heq := hspec.2; rw [h1, firingCurrent_self, sub_zero] at heq
    linarith [mul_neg_of_pos_of_neg (firingCurrentDeriv_self_pos hvT0 (by linarith))
      (sub_neg.mpr hVu)]

/-- Tangency equation $F'(w_0)(w_0 - V_u) = F(w_0)$ satisfied by `tangentPointZero`. -/
theorem tangentPointZero_eq {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    firingCurrentDeriv vT (tangentPointZero vT Vu) * (tangentPointZero vT Vu - Vu) =
      firingCurrent vT (tangentPointZero vT Vu) := by
  simp only [tangentPointZero, hvT0, hvT2, hVu, and_self, ↓reduceDIte]
  exact sub_eq_zero.mp
    (Classical.choose_spec (existsUnique_tangentPointZero hvT0 hvT2 hVu).exists).2

/-- Uniqueness of `tangentPointZero` in $[v_{\min}, v_T]$. -/
theorem eq_tangentPointZero_of_mem {vT Vu w : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hw_mem : w ∈ Set.Icc (localMinPoint vT) vT)
    (hw_eq : firingCurrentDeriv vT w * (w - Vu) = firingCurrent vT w) :
    w = tangentPointZero vT Vu :=
  let hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  (existsUnique_tangentPointZero hvT0 hvT2 hVu).unique ⟨hw_mem, sub_eq_zero.mpr hw_eq⟩
    ⟨⟨hw₀.1.le, hw₀.2.le⟩, sub_eq_zero.mpr (tangentPointZero_eq hvT0 hvT2 hVu)⟩

/-- Exact closed form $w_0 = v_T / 2$ when $V_u = 1$. -/
theorem tangentPointZero_one_eq {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) :
    tangentPointZero vT 1 = vT / 2 := by
  symm; refine eq_tangentPointZero_of_mem hvT0 hvT2 (by linarith) ⟨?_, by linarith⟩
    (by rw [firingCurrentDeriv_def, firingCurrent_def]; ring)
  rw [localMinPoint_def]
  have hdisc := Real.sq_sqrt (by nlinarith [sq_nonneg (vT - 1 / 2)] : 0 ≤ vT ^ 2 - vT + 1)
  have hsq : (2 - vT) ^ 2 < (2 * Real.sqrt (vT ^ 2 - vT + 1)) ^ 2 := by
    nlinarith [sq_pos_of_pos hvT0]
  nlinarith [Real.sqrt_nonneg (vT ^ 2 - vT + 1)]

/-- Minimal conductance $g_{\min} = F'(w_0)$ below which firing cannot occur. -/
noncomputable def gMin (vT Vu : ℝ) : ℝ := firingCurrentDeriv vT (tangentPointZero vT Vu)

/-- Unfolding lemma for `gMin`. -/
theorem gMin_def (vT Vu : ℝ) : gMin vT Vu = firingCurrentDeriv vT (tangentPointZero vT Vu) := rfl

private theorem tangentIntercept_tangentPointZero {vT Vu : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    tangentIntercept vT (tangentPointZero vT Vu) = gMin vT Vu * Vu := by
  rw [tangentIntercept, gMin_def]; linarith [tangentPointZero_eq hvT0 hvT2 hVu]

private theorem tangentIntercept_threshold {vT Vu : ℝ} (hVu : 0 < Vu) :
    tangentIntercept vT vT = gPeak vT Vu * Vu := by
  rw [tangentIntercept, firingCurrent_self, sub_zero, gPeak_def]; field_simp [hVu.ne']

private theorem tangentIntercept_inflectionPoint {vT Vu : ℝ} (hVu : 0 < Vu) :
    tangentIntercept vT (inflectionPoint vT) = gStar vT Vu * Vu := by
  rw [tangentIntercept, gStar_def]; field_simp [hVu.ne']

/-- Positivity of $g_{\min}$ for $0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem gMin_pos {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    0 < gMin vT Vu := by
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  rw [gMin_def, ← firingCurrentDeriv_localMinPoint vT]
  exact strictMonoOn_firingCurrentDeriv vT (localMinPoint_lt_inflectionPoint vT).le
    (hw₀.2.le.trans (threshold_lt_inflectionPoint hvT2).le) hw₀.1

/-- Ordering $g_{\min} < g_{\mathrm{peak}}$ for $0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem gMin_lt_gPeak {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    gMin vT Vu < gPeak vT Vu := by
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu; have hVu_pos : 0 < Vu := hvT0.trans hVu
  have hlt := strictMonoOn_tangentIntercept hvT0 ⟨hw₀.1.le, hw₀.2.le.trans
    (threshold_lt_inflectionPoint hvT2).le⟩ (threshold_mem_criticalSegment hvT0 hvT2) hw₀.2
  rw [tangentIntercept_tangentPointZero hvT0 hvT2 hVu, tangentIntercept_threshold hVu_pos] at hlt
  exact lt_of_mul_lt_mul_right hlt hVu_pos.le

/-- Ordering $g_{\mathrm{peak}} < g_\ast$ for $0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem gPeak_lt_gStar {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    gPeak vT Vu < gStar vT Vu := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu
  have hlt := strictMonoOn_tangentIntercept hvT0 (threshold_mem_criticalSegment hvT0 hvT2)
    (inflectionPoint_mem_criticalSegment vT) (threshold_lt_inflectionPoint hvT2)
  rw [tangentIntercept_threshold hVu_pos, tangentIntercept_inflectionPoint hVu_pos] at hlt
  exact lt_of_mul_lt_mul_right hlt hVu_pos.le

/-- Ordering $g_{\mathrm{peak}} < g_{\max}$ for $0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem gPeak_lt_gMax {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    gPeak vT Vu < gMax vT :=
  (show gPeak vT Vu < firingCurrentDeriv vT vT by
    rw [gPeak_def, div_lt_iff₀ (hvT0.trans hVu)]
    exact mul_lt_mul_of_pos_left hVu (firingCurrentDeriv_self_pos hvT0 (by linarith))).trans
    (strictMonoOn_firingCurrentDeriv vT (threshold_lt_inflectionPoint hvT2).le
      le_rfl (threshold_lt_inflectionPoint hvT2))

/-- Ordering $g_{\min} < g_\ast$ for $0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem gMin_lt_gStar {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    gMin vT Vu < gStar vT Vu := (gMin_lt_gPeak hvT0 hvT2 hVu).trans (gPeak_lt_gStar hvT0 hvT2 hVu)

/-- Ordering $g_{\min} < g_{\max}$ for $0 < v_T < 1 / 2$ and $v_T < V_u$. -/
theorem gMin_lt_gMax {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    gMin vT Vu < gMax vT := (gMin_lt_gPeak hvT0 hvT2 hVu).trans (gPeak_lt_gMax hvT0 hvT2 hVu)

/-- Exact closed form $g_{\min} = v_T^2 / 4$ when $V_u = 1$. -/
theorem gMin_one_eq {vT : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) : gMin vT 1 = vT ^ 2 / 4 := by
  rw [gMin_def, tangentPointZero_one_eq hvT0 hvT2, firingCurrentDeriv_def]; ring

/-- Existence and uniqueness of the tangency abscissa $w \in [w_0, v_i]$ satisfying
$F'(w) w - F(w) = g V_u$ for $g \in [g_{\min}, g_\ast]$. -/
theorem existsUnique_tangentPoint {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu)) :
    ∃! w ∈ Set.Icc (tangentPointZero vT Vu) (inflectionPoint vT),
      firingCurrentDeriv vT w * w - firingCurrent vT w = g * Vu := by
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu; have hVu_pos : 0 < Vu := hvT0.trans hVu
  have hmem : g * Vu ∈ Set.Icc (tangentIntercept vT (tangentPointZero vT Vu))
      (tangentIntercept vT (inflectionPoint vT)) := by
    rw [tangentIntercept_tangentPointZero hvT0 hvT2 hVu, tangentIntercept_inflectionPoint hVu_pos]
    exact ⟨mul_le_mul_of_nonneg_right hg.1 hVu_pos.le, mul_le_mul_of_nonneg_right hg.2 hVu_pos.le⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc
    (hw₀.2.trans (threshold_lt_inflectionPoint hvT2)).le
    (fun x _ ↦ (hasDerivAt_tangentIntercept vT x).continuousAt.continuousWithinAt) hmem
  exact ⟨w, ⟨hw_mem, hw_eq⟩, fun w' ⟨hw'_mem, hw'_eq⟩ ↦
    (strictMonoOn_tangentIntercept hvT0).injOn ⟨hw₀.1.le.trans hw'_mem.1, hw'_mem.2⟩
      ⟨hw₀.1.le.trans hw_mem.1, hw_mem.2⟩ (hw'_eq.trans hw_eq.symm)⟩

/-- For $g \in [g_{\min}, g_\ast]$, the unique abscissa $w \in [w_0, v_i]$ where the tangent to
the graph of $F$ at $w$ passes through $(0, -g V_u)$. -/
noncomputable def tangentPoint (vT Vu g : ℝ) : ℝ :=
  if h : 0 < vT ∧ vT < 1 / 2 ∧ vT < Vu ∧ g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) then
    Classical.choose (existsUnique_tangentPoint h.1 h.2.1 h.2.2.1 h.2.2.2).exists
  else inflectionPoint vT

/-- Membership of `tangentPoint` in $[w_0, v_i]$. -/
theorem tangentPoint_mem_Icc {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hg : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu)) :
    tangentPoint vT Vu g ∈ Set.Icc (tangentPointZero vT Vu) (inflectionPoint vT) := by
  simp only [tangentPoint, hvT0, hvT2, hVu, hg, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_tangentPoint hvT0 hvT2 hVu hg).exists).1

/-- Tangency intercept identity $F'(w) w - F(w) = g V_u$ for `tangentPoint`. -/
theorem tangentPoint_eq {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hg : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu)) :
    firingCurrentDeriv vT (tangentPoint vT Vu g) * tangentPoint vT Vu g -
      firingCurrent vT (tangentPoint vT Vu g) = g * Vu := by
  simp only [tangentPoint, hvT0, hvT2, hVu, hg, and_self, ↓reduceDIte]
  exact (Classical.choose_spec (existsUnique_tangentPoint hvT0 hvT2 hVu hg).exists).2

/-- Uniqueness of `tangentPoint` on the critical segment. -/
theorem eq_tangentPoint_of_mem {vT Vu g w : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu))
    (hw_mem : w ∈ criticalSegment vT)
    (hw_eq : firingCurrentDeriv vT w * w - firingCurrent vT w = g * Vu) :
    w = tangentPoint vT Vu g := (strictMonoOn_tangentIntercept hvT0).injOn hw_mem
    ⟨(tangentPointZero_mem_Ioo hvT0 hvT2 hVu).1.le.trans
      (tangentPoint_mem_Icc hvT0 hvT2 hVu hg).1, (tangentPoint_mem_Icc hvT0 hvT2 hVu hg).2⟩
    (hw_eq.trans (tangentPoint_eq hvT0 hvT2 hVu hg).symm)

/-- Value `tangentPoint vT Vu (gMin vT Vu) = tangentPointZero vT Vu`. -/
theorem tangentPoint_gMin {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    tangentPoint vT Vu (gMin vT Vu) = tangentPointZero vT Vu := by
  symm; have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  exact eq_tangentPoint_of_mem hvT0 hvT2 hVu ⟨le_rfl, (gMin_lt_gStar hvT0 hvT2 hVu).le⟩
    ⟨hw₀.1.le, hw₀.2.le.trans (threshold_lt_inflectionPoint hvT2).le⟩
    (tangentIntercept_tangentPointZero hvT0 hvT2 hVu)

/-- Value `tangentPoint vT Vu (gPeak vT Vu) = vT`. -/
theorem tangentPoint_gPeak {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    tangentPoint vT Vu (gPeak vT Vu) = vT :=
  (eq_tangentPoint_of_mem hvT0 hvT2 hVu
    ⟨(gMin_lt_gPeak hvT0 hvT2 hVu).le, (gPeak_lt_gStar hvT0 hvT2 hVu).le⟩
    (threshold_mem_criticalSegment hvT0 hvT2) (tangentIntercept_threshold (hvT0.trans hVu))).symm

/-- Value `tangentPoint vT Vu (gStar vT Vu) = inflectionPoint vT`. -/
theorem tangentPoint_gStar {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    tangentPoint vT Vu (gStar vT Vu) = inflectionPoint vT :=
  (eq_tangentPoint_of_mem hvT0 hvT2 hVu ⟨(gMin_lt_gStar hvT0 hvT2 hVu).le, le_rfl⟩
    (inflectionPoint_mem_criticalSegment vT)
    (tangentIntercept_inflectionPoint (hvT0.trans hVu))).symm

/-- Strict monotonicity of `tangentPoint` on $[g_{\min}, g_\ast]$. -/
theorem strictMonoOn_tangentPoint {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : StrictMonoOn (tangentPoint vT Vu) (Set.Icc (gMin vT Vu) (gStar vT Vu)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  have hm₁ := tangentPoint_mem_Icc hvT0 hvT2 hVu hg₁
  have hm₂ := tangentPoint_mem_Icc hvT0 hvT2 hVu hg₂
  have htan : tangentIntercept vT (tangentPoint vT Vu g₁) <
      tangentIntercept vT (tangentPoint vT Vu g₂) := by
    change firingCurrentDeriv vT _ * _ - firingCurrent vT _ <
      firingCurrentDeriv vT _ * _ - firingCurrent vT _
    rw [tangentPoint_eq hvT0 hvT2 hVu hg₁, tangentPoint_eq hvT0 hvT2 hVu hg₂]
    exact mul_lt_mul_of_pos_right hlt (hvT0.trans hVu)
  exact ((strictMonoOn_tangentIntercept hvT0).lt_iff_lt ⟨hw₀.1.le.trans hm₁.1, hm₁.2⟩
    ⟨hw₀.1.le.trans hm₂.1, hm₂.2⟩).mp htan

/-- Continuity of `tangentPoint` on $[g_{\min}, g_\ast]$. -/
theorem continuousOn_tangentPoint {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : ContinuousOn (tangentPoint vT Vu) (Set.Icc (gMin vT Vu) (gStar vT Vu)) := by
  rw [Metric.continuousOn_iff]; intro g hg ε hε
  have hVu_pos : 0 < Vu := hvT0.trans hVu; have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  set w : ℝ := tangentPoint vT Vu g; have hw_mem := tangentPoint_mem_Icc hvT0 hvT2 hVu hg
  have hw_crit : w ∈ criticalSegment vT := ⟨hw₀.1.le.trans hw_mem.1, hw_mem.2⟩
  set w_lo : ℝ := max (localMinPoint vT) (w - ε / 2)
  have hw_lo_lt : w_lo < w := max_lt (hw₀.1.trans_le hw_mem.1) (by linarith)
  have hw_lo_crit : w_lo ∈ criticalSegment vT := ⟨le_max_left _ _, hw_lo_lt.le.trans hw_mem.2⟩
  set δ₁ : ℝ := (tangentIntercept vT w - tangentIntercept vT w_lo) / Vu
  have hδ₁ : 0 < δ₁ := div_pos (sub_pos.mpr (strictMonoOn_tangentIntercept hvT0
    hw_lo_crit hw_crit hw_lo_lt)) hVu_pos
  have htan_eq : ∀ ⦃x⦄, x ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) →
      tangentIntercept vT (tangentPoint vT Vu x) = x * Vu := fun _ hx ↦
    tangentPoint_eq hvT0 hvT2 hVu hx
  have h_lo : ∀ ⦃g'⦄, g' ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) → |g' - g| < δ₁ →
      w - ε / 2 < tangentPoint vT Vu g' := fun g' hg' hd ↦ by
    have hw'_mem := tangentPoint_mem_Icc hvT0 hvT2 hVu hg'
    have hmul := mul_lt_mul_of_pos_right (by linarith [(abs_lt.mp hd).1] : g - δ₁ < g') hVu_pos
    have h3 : δ₁ * Vu = tangentIntercept vT w - tangentIntercept vT w_lo := by
      dsimp only [δ₁]; field_simp [hVu_pos.ne']
    rw [sub_mul, ← htan_eq hg', ← htan_eq hg] at hmul
    exact (le_max_right _ _).trans_lt (((strictMonoOn_tangentIntercept hvT0).lt_iff_lt
      hw_lo_crit ⟨hw₀.1.le.trans hw'_mem.1, hw'_mem.2⟩).mp (by linarith))
  by_cases hvi : w = inflectionPoint vT
  · exact ⟨δ₁, hδ₁, fun g' hg' hd ↦ by
      rw [Real.dist_eq] at hd ⊢; rw [abs_lt]
      exact ⟨by linarith [h_lo hg' hd],
        by linarith [hvi ▸ (tangentPoint_mem_Icc hvT0 hvT2 hVu hg').2]⟩⟩
  · set w_hi : ℝ := min (inflectionPoint vT) (w + ε / 2)
    have hw_lt_hi : w < w_hi := lt_min (lt_of_le_of_ne hw_mem.2 hvi) (by linarith)
    have hw_hi_crit : w_hi ∈ criticalSegment vT := ⟨hw_crit.1.trans hw_lt_hi.le, min_le_left _ _⟩
    set δ₂ : ℝ := (tangentIntercept vT w_hi - tangentIntercept vT w) / Vu
    have hδ₂ : 0 < δ₂ := div_pos (sub_pos.mpr (strictMonoOn_tangentIntercept hvT0
      hw_crit hw_hi_crit hw_lt_hi)) hVu_pos
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g' hg' hd ↦ ?_⟩; rw [Real.dist_eq] at hd ⊢
    have hw'_mem := tangentPoint_mem_Icc hvT0 hvT2 hVu hg'; have hmul := mul_lt_mul_of_pos_right
      (by linarith [(abs_lt.mp (hd.trans_le (min_le_right _ _))).2] : g' < g + δ₂) hVu_pos
    have h3 : δ₂ * Vu = tangentIntercept vT w_hi - tangentIntercept vT w := by
      dsimp only [δ₂]; field_simp [hVu_pos.ne']
    rw [add_mul, ← htan_eq hg', ← htan_eq hg] at hmul
    have hw'_lt := ((strictMonoOn_tangentIntercept hvT0).lt_iff_lt
      ⟨hw₀.1.le.trans hw'_mem.1, hw'_mem.2⟩ hw_hi_crit).mp (by linarith)
    rw [abs_lt]; exact ⟨by linarith [h_lo hg' (hd.trans_le (min_le_left _ _))],
      by linarith [hw'_lt.trans_le (min_le_right _ _)]⟩

/-- Maximal downstream connectivity ratio $k_{\max}(g)$ permitting a firing response at upstream
conductance $g$. -/
noncomputable def kMax (vT Vu g : ℝ) : ℝ :=
  if g < gStar vT Vu then firingCurrentDeriv vT (tangentPoint vT Vu g) / g - 1
  else gMax vT / g - 1

/-- Unfolding lemma for `kMax` on $g < g_\ast$. -/
theorem kMax_of_lt_gStar {vT Vu g : ℝ} (hg : g < gStar vT Vu) :
    kMax vT Vu g = firingCurrentDeriv vT (tangentPoint vT Vu g) / g - 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hg h

/-- Unfolding lemma for `kMax` on $g_\ast \le g$. -/
theorem kMax_of_gStar_le {vT Vu g : ℝ} (hg : gStar vT Vu ≤ g) :
    kMax vT Vu g = gMax vT / g - 1 := ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hg)

/-- Unified formula $k_{\max}(g) = F'(\mathrm{tangentPoint}(g)) / g - 1$ across all
$g \in [g_{\min}, g_\ast]$. -/
theorem kMax_eq_of_mem_Icc {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hg : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu)) :
    kMax vT Vu g = firingCurrentDeriv vT (tangentPoint vT Vu g) / g - 1 :=
  (eq_or_lt_of_le hg.2).elim
    (fun h ↦ by rw [h, kMax_of_gStar_le le_rfl, tangentPoint_gStar hvT0 hvT2 hVu, gMax_def])
    kMax_of_lt_gStar

/-- Boundary value $k_{\max}(g_{\min}) = 0$. -/
theorem kMax_gMin_eq {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    kMax vT Vu (gMin vT Vu) = 0 := by
  rw [kMax_of_lt_gStar (gMin_lt_gStar hvT0 hvT2 hVu), tangentPoint_gMin hvT0 hvT2 hVu,
    ← gMin_def, div_self (gMin_pos hvT0 hvT2 hVu).ne', sub_self]

/-- Peak value $k_{\max}(g_{\mathrm{peak}}) = k_{\mathrm{peak}}$. -/
theorem kMax_gPeak_eq {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    kMax vT Vu (gPeak vT Vu) = kPeak vT Vu := by
  rw [kMax_of_lt_gStar (gPeak_lt_gStar hvT0 hvT2 hVu), tangentPoint_gPeak hvT0 hvT2 hVu]
  have heq := gPeak_mul_kPeak_add_one hvT0 (hvT0.trans hVu)
  have hg : gPeak vT Vu ≠ 0 := (gPeak_pos hvT0 (by linarith) (hvT0.trans hVu)).ne'
  field_simp [hg]; linarith

/-- Transitional value $k_{\max}(g_\ast) = k_\ast$. -/
@[simp] theorem kMax_gStar_eq (vT Vu : ℝ) : kMax vT Vu (gStar vT Vu) = kStar vT Vu := by
  rw [kMax_of_gStar_le le_rfl, kStar_def]

/-- Boundary value $k_{\max}(g_{\max}) = 0$ when $g_\ast \le g_{\max}$. -/
theorem kMax_gMax_eq_of_le {vT Vu : ℝ} (hle : gStar vT Vu ≤ gMax vT) :
    kMax vT Vu (gMax vT) = 0 := by rw [kMax_of_gStar_le hle, div_self (gMax_pos vT).ne', sub_self]

/-- Continuity of `kMax` on $[g_{\min}, \infty)$. -/
theorem continuousOn_kMax {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    ContinuousOn (kMax vT Vu) (Set.Ici (gMin vT Vu)) := by
  have h1 : ContinuousOn (fun g ↦ firingCurrentDeriv vT (tangentPoint vT Vu g) / g - 1)
      (Set.Icc (gMin vT Vu) (gStar vT Vu)) :=
    (((continuous_firingCurrentDeriv vT).comp_continuousOn
      (continuousOn_tangentPoint hvT0 hvT2 hVu)).div continuousOn_id fun g hg ↦
      ((gMin_pos hvT0 hvT2 hVu).trans_le hg.1).ne').sub continuousOn_const
  have h2 : ContinuousOn (fun g ↦ gMax vT / g - 1) (Set.Ici (gStar vT Vu)) :=
    (continuousOn_const.div continuousOn_id fun g hg ↦
      ((gStar_pos hvT0 (hvT0.trans hVu)).trans_le hg).ne').sub continuousOn_const
  have hunion : Set.Icc (gMin vT Vu) (gStar vT Vu) ∪ Set.Ici (gStar vT Vu) =
      Set.Ici (gMin vT Vu) := by
    ext g; simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
    exact ⟨by rintro (⟨hlo, _⟩ | hhi); exacts [hlo, (gMin_lt_gStar hvT0 hvT2 hVu).le.trans hhi],
      fun hg ↦ (le_or_gt g (gStar vT Vu)).elim (fun h ↦ Or.inl ⟨hg, h⟩) (fun h ↦ Or.inr h.le)⟩
  rw [← hunion]
  exact (h1.congr fun g hg ↦ kMax_eq_of_mem_Icc hvT0 hvT2 hVu hg).union_of_isClosed
    (h2.congr fun g hg ↦ kMax_of_gStar_le hg) isClosed_Icc isClosed_Ici

private noncomputable def tangentXIntercept (vT w : ℝ) : ℝ :=
  w - firingCurrent vT w / firingCurrentDeriv vT w

private theorem hasDerivAt_tangentXIntercept {vT w : ℝ} (hF' : firingCurrentDeriv vT w ≠ 0) :
    HasDerivAt (tangentXIntercept vT)
      (firingCurrent vT w * firingCurrentSecondDeriv vT w / firingCurrentDeriv vT w ^ 2) w :=
  ((hasDerivAt_id w).sub
    ((hasDerivAt_firingCurrent vT w).div (hasDerivAt_firingCurrentDeriv vT w) hF')).congr_deriv
    (by field_simp [hF']; ring)

private theorem firingCurrentDeriv_pos_of_mem_Icc {vT Vu w : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hw : w ∈ Set.Icc (tangentPointZero vT Vu) (inflectionPoint vT)) :
    0 < firingCurrentDeriv vT w := by
  rw [← firingCurrentDeriv_localMinPoint vT]
  exact strictMonoOn_firingCurrentDeriv vT (localMinPoint_lt_inflectionPoint vT).le hw.2
    ((tangentPointZero_mem_Ioo hvT0 hvT2 hVu).1.trans_le hw.1)

private theorem strictAntiOn_tangentXIntercept {vT Vu : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    StrictAntiOn (tangentXIntercept vT) (Set.Icc (tangentPointZero vT Vu) vT) := by
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  have hsub : ∀ x ∈ Set.Icc (tangentPointZero vT Vu) vT, 0 < firingCurrentDeriv vT x := fun x hx ↦
    firingCurrentDeriv_pos_of_mem_Icc hvT0 hvT2 hVu
      ⟨hx.1, hx.2.trans (threshold_lt_inflectionPoint hvT2).le⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_tangentXIntercept (hsub x hx).ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_tangentXIntercept
    (hsub x ⟨hx.1.le, hx.2.le⟩).ne').deriv, firingCurrentSecondDeriv_eq]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (firingCurrent_neg_of_Ioo_zero (by linarith)
      ((localMinPoint_pos hvT0).trans (hw₀.1.trans hx.1)) hx.2)
      (by linarith [hx.2.trans (threshold_lt_inflectionPoint hvT2)]))
    (sq_pos_of_pos (hsub x ⟨hx.1.le, hx.2.le⟩))

private theorem strictMonoOn_tangentXIntercept {vT Vu : ℝ} (hvT0 : 0 < vT)
    (hvT2 : vT < 1 / 2) (hVu : vT < Vu) :
    StrictMonoOn (tangentXIntercept vT) (Set.Icc vT (inflectionPoint vT)) := by
  have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  have hsub : ∀ x ∈ Set.Icc vT (inflectionPoint vT), 0 < firingCurrentDeriv vT x := fun x hx ↦
    firingCurrentDeriv_pos_of_mem_Icc hvT0 hvT2 hVu ⟨hw₀.2.le.trans hx.1, hx.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_tangentXIntercept (hsub x hx).ne').continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Icc] at hx; rw [(hasDerivAt_tangentXIntercept
    (hsub x ⟨hx.1.le, hx.2.le⟩).ne').deriv, firingCurrentSecondDeriv_eq]
  exact div_pos (mul_pos (firingCurrent_pos_of_Ioo_one hvT0.le hx.1
    (hx.2.trans (by rw [inflectionPoint_def]; linarith))) (by linarith [hx.2]))
    (sq_pos_of_pos (hsub x ⟨hx.1.le, hx.2.le⟩))

private theorem kMax_eq_div_tangentXIntercept {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu)) :
    0 < tangentXIntercept vT (tangentPoint vT Vu g) ∧
      kMax vT Vu g = Vu / tangentXIntercept vT (tangentPoint vT Vu g) - 1 := by
  have hg_pos : 0 < g := (gMin_pos hvT0 hvT2 hVu).trans_le hg.1
  have hVu_pos : 0 < Vu := hvT0.trans hVu
  have hF' :=
    firingCurrentDeriv_pos_of_mem_Icc hvT0 hvT2 hVu (tangentPoint_mem_Icc hvT0 hvT2 hVu hg)
  have hx : tangentXIntercept vT (tangentPoint vT Vu g) =
      g * Vu / firingCurrentDeriv vT (tangentPoint vT Vu g) := by
    have heq := tangentPoint_eq hvT0 hvT2 hVu hg
    rw [tangentXIntercept]; field_simp [hF'.ne']; linarith
  refine ⟨hx ▸ div_pos (mul_pos hg_pos hVu_pos) hF', ?_⟩
  rw [kMax_eq_of_mem_Icc hvT0 hvT2 hVu hg, hx]; field_simp [hg_pos.ne', hVu_pos.ne', hF'.ne']

/-- Strict increase of `kMax` on $[g_{\min}, g_{\mathrm{peak}}]$. -/
theorem kMax_strictMonoOn_left {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : StrictMonoOn (kMax vT Vu) (Set.Icc (gMin vT Vu) (gPeak vT Vu)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  have hPk : gPeak vT Vu ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) :=
    ⟨(gMin_lt_gPeak hvT0 hvT2 hVu).le, (gPeak_lt_gStar hvT0 hvT2 hVu).le⟩
  have hm₁ : g₁ ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hg₁.1, hg₁.2.trans hPk.2⟩
  have hm₂ : g₂ ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hg₂.1, hg₂.2.trans hPk.2⟩
  have hbd : ∀ g ∈ Set.Icc (gMin vT Vu) (gPeak vT Vu),
      tangentPoint vT Vu g ∈ Set.Icc (tangentPointZero vT Vu) vT := fun g hg ↦
    ⟨(tangentPoint_mem_Icc hvT0 hvT2 hVu ⟨hg.1, hg.2.trans hPk.2⟩).1, by
      have hm := (strictMonoOn_tangentPoint hvT0 hvT2 hVu).monotoneOn
        ⟨hg.1, hg.2.trans hPk.2⟩ hPk hg.2; rwa [tangentPoint_gPeak hvT0 hvT2 hVu] at hm⟩
  obtain ⟨_, hL⟩ := kMax_eq_div_tangentXIntercept hvT0 hvT2 hVu hm₁
  obtain ⟨hx₂, hR⟩ := kMax_eq_div_tangentXIntercept hvT0 hvT2 hVu hm₂
  linarith [div_lt_div_of_pos_left (hvT0.trans hVu) hx₂ (strictAntiOn_tangentXIntercept hvT0 hvT2
    hVu (hbd g₁ hg₁) (hbd g₂ hg₂) (strictMonoOn_tangentPoint hvT0 hvT2 hVu hm₁ hm₂ hlt))]

private theorem kMax_strictAntiOn_mid {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : StrictAntiOn (kMax vT Vu) (Set.Icc (gPeak vT Vu) (gStar vT Vu)) := by
  intro g₁ hg₁ g₂ hg₂ hlt
  have hPk : gPeak vT Vu ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) :=
    ⟨(gMin_lt_gPeak hvT0 hvT2 hVu).le, (gPeak_lt_gStar hvT0 hvT2 hVu).le⟩
  have hm₁ : g₁ ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hPk.1.trans hg₁.1, hg₁.2⟩
  have hm₂ : g₂ ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hPk.1.trans hg₂.1, hg₂.2⟩
  have hbd : ∀ g ∈ Set.Icc (gPeak vT Vu) (gStar vT Vu),
      tangentPoint vT Vu g ∈ Set.Icc vT (inflectionPoint vT) := fun g hg ↦
    ⟨by have hm := (strictMonoOn_tangentPoint hvT0 hvT2 hVu).monotoneOn
          hPk ⟨hPk.1.trans hg.1, hg.2⟩ hg.1; rwa [tangentPoint_gPeak hvT0 hvT2 hVu] at hm,
      (tangentPoint_mem_Icc hvT0 hvT2 hVu ⟨hPk.1.trans hg.1, hg.2⟩).2⟩
  obtain ⟨hx₁, hL⟩ := kMax_eq_div_tangentXIntercept hvT0 hvT2 hVu hm₁
  obtain ⟨_, hR⟩ := kMax_eq_div_tangentXIntercept hvT0 hvT2 hVu hm₂
  linarith [div_lt_div_of_pos_left (hvT0.trans hVu) hx₁ (strictMonoOn_tangentXIntercept hvT0 hvT2
    hVu (hbd g₁ hg₁) (hbd g₂ hg₂) (strictMonoOn_tangentPoint hvT0 hvT2 hVu hm₁ hm₂ hlt))]

/-- Strict decrease of `kMax` on $[g_{\mathrm{peak}}, \infty)$. -/
theorem kMax_strictAntiOn_right {vT Vu : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) : StrictAntiOn (kMax vT Vu) (Set.Ici (gPeak vT Vu)) := by
  have hmid := kMax_strictAntiOn_mid hvT0 hvT2 hVu
  have hright : StrictAntiOn (kMax vT Vu) (Set.Ici (gStar vT Vu)) := fun g₁ hg₁ g₂ hg₂ hlt ↦ by
    rw [kMax_of_gStar_le hg₁, kMax_of_gStar_le hg₂]
    exact sub_lt_sub_right
      (div_lt_div_of_pos_left (gMax_pos vT) ((gStar_pos hvT0 (hvT0.trans hVu)).trans_le hg₁) hlt) 1
  intro g₁ hg₁ g₂ hg₂ hlt
  rcases le_or_gt g₂ (gStar vT Vu) with h2 | h2
  · exact hmid ⟨hg₁, hlt.le.trans h2⟩ ⟨hg₂, h2⟩ hlt
  · rcases le_or_gt (gStar vT Vu) g₁ with h1 | h1
    · exact hright h1 (h1.trans hlt.le) hlt
    · exact (hright le_rfl h2.le h2).trans
        (hmid ⟨hg₁, h1.le⟩ ⟨(gPeak_lt_gStar hvT0 hvT2 hVu).le, le_rfl⟩ h1)

/-- Global upper bound $k_{\max}(g) \le k_{\mathrm{peak}}$ on $[g_{\min}, \infty)$. -/
theorem kMax_le_kPeak {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hg : gMin vT Vu ≤ g) : kMax vT Vu g ≤ kPeak vT Vu := by
  rw [← kMax_gPeak_eq hvT0 hvT2 hVu]
  exact (le_or_gt g (gPeak vT Vu)).elim (fun h ↦ (kMax_strictMonoOn_left hvT0 hvT2 hVu).monotoneOn
    ⟨hg, h⟩ ⟨(gMin_lt_gPeak hvT0 hvT2 hVu).le, le_rfl⟩ h)
    (fun h ↦ (kMax_strictAntiOn_right hvT0 hvT2 hVu).antitoneOn le_rfl h.le h.le)

/-- Positivity of `kMax` on $(g_{\min}, g_{\max})$ when $g_\ast \le g_{\max}$. -/
theorem kMax_pos_of_Ioo {vT Vu g : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hle : gStar vT Vu ≤ gMax vT) (hg : g ∈ Set.Ioo (gMin vT Vu) (gMax vT)) : 0 < kMax vT Vu g :=
  (le_or_gt g (gPeak vT Vu)).elim
    (fun h ↦ kMax_gMin_eq hvT0 hvT2 hVu ▸ kMax_strictMonoOn_left hvT0 hvT2 hVu
      ⟨le_rfl, (gMin_lt_gPeak hvT0 hvT2 hVu).le⟩ ⟨hg.1.le, h⟩ hg.1)
    (fun h ↦ kMax_gMax_eq_of_le hle ▸ kMax_strictAntiOn_right hvT0 hvT2 hVu
      h.le (gPeak_lt_gMax hvT0 hvT2 hVu).le hg.2)

/-- Exact parameter characterization of admissibility for $0 < v_T < 1/2$, $v_T < V_u$, $g > 0$,
and $k \ge 0$. -/
theorem isAdmissible_iff {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2) (hVu : vT < Vu)
    (hg : 0 < g) (hk : 0 ≤ k) :
    IsAdmissible vT Vu g k ↔ gMin vT Vu < g ∧ g < gMax vT ∧ k < kMax vT Vu g := by
  have hVu_pos : 0 < Vu := hvT0.trans hVu; have hw₀ := tangentPointZero_mem_Ioo hvT0 hvT2 hVu
  have hw₀_crit : tangentPointZero vT Vu ∈ criticalSegment vT :=
    ⟨hw₀.1.le, hw₀.2.le.trans (threshold_lt_inflectionPoint hvT2).le⟩
  constructor
  · rintro ⟨hbelow, hslope⟩
    have hg_lt_max : g < gMax vT := (le_mul_of_one_le_right hg.le (by linarith)).trans_lt hslope
    obtain ⟨w, ⟨hw_mem, hw_der⟩, _⟩ :=
      existsUnique_firingCurrentDeriv_eq_left (mul_pos hg (by linarith)) hslope
    have hw_tan_lt : tangentIntercept vT w < g * Vu := by
      have hlt := hbelow w ⟨hw_mem.1.le, hw_mem.2.le⟩
      rw [gapCurrent_def] at hlt; rw [tangentIntercept, hw_der]; linarith
    have hg_gt_min : gMin vT Vu < g := by
      by_contra hnot
      have hw_lt := ((strictMonoOn_tangentIntercept hvT0).lt_iff_lt ⟨hw_mem.1.le, hw_mem.2.le⟩
        hw₀_crit).mp (by
          rw [tangentIntercept_tangentPointZero hvT0 hvT2 hVu]
          exact hw_tan_lt.trans_le (mul_le_mul_of_nonneg_right (not_lt.mp hnot) hVu_pos.le))
      have h0 := strictAntiOn_zeroTangencyResidual hvT2 hVu
        ⟨hw_mem.1.le, hw_lt.le.trans hw₀.2.le⟩ ⟨hw₀.1.le, hw₀.2.le⟩ hw_lt
      rw [zeroTangencyResidual, tangentPointZero_eq hvT0 hvT2 hVu, sub_self,
        zeroTangencyResidual] at h0
      have htan := hw_tan_lt.trans_le (mul_le_mul_of_nonneg_right
        (hw_der ▸ le_mul_of_one_le_right hg.le (by linarith)) hVu_pos.le)
      rw [tangentIntercept] at htan; linarith
    refine ⟨hg_gt_min, hg_lt_max, ?_⟩
    rcases lt_or_ge g (gStar vT Vu) with hg_star | hg_star
    · rw [kMax_of_lt_gStar hg_star, lt_sub_iff_add_lt, lt_div_iff₀ hg, mul_comm, ← hw_der]
      have hg_mem : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hg_gt_min.le, hg_star.le⟩
      have htan_mem := tangentPoint_mem_Icc hvT0 hvT2 hVu hg_mem
      have hlt_tan : tangentIntercept vT w < tangentIntercept vT (tangentPoint vT Vu g) := by
        change tangentIntercept vT w < firingCurrentDeriv vT _ * _ - firingCurrent vT _
        rw [tangentPoint_eq hvT0 hvT2 hVu hg_mem]; exact hw_tan_lt
      exact strictMonoOn_firingCurrentDeriv vT hw_mem.2.le htan_mem.2
        (((strictMonoOn_tangentIntercept hvT0).lt_iff_lt ⟨hw_mem.1.le, hw_mem.2.le⟩
          ⟨hw₀.1.le.trans htan_mem.1, htan_mem.2⟩).mp hlt_tan)
    · rw [kMax_of_gStar_le hg_star, lt_sub_iff_add_lt, lt_div_iff₀ hg, mul_comm]; exact hslope
  · rintro ⟨hg_min, _, hk_max⟩
    have hslope : g * (k + 1) < firingCurrentDeriv vT (inflectionPoint vT) := by
      rcases lt_or_ge g (gStar vT Vu) with hg_star | hg_star
      · rw [kMax_of_lt_gStar hg_star, lt_sub_iff_add_lt, lt_div_iff₀ hg, mul_comm] at hk_max
        have hg_mem : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hg_min.le, hg_star.le⟩
        have hst := strictMonoOn_tangentPoint hvT0 hvT2 hVu hg_mem
          ⟨(gMin_lt_gStar hvT0 hvT2 hVu).le, le_rfl⟩ hg_star
        rw [tangentPoint_gStar hvT0 hvT2 hVu] at hst
        exact hk_max.trans (strictMonoOn_firingCurrentDeriv vT
          (tangentPoint_mem_Icc hvT0 hvT2 hVu hg_mem).2 le_rfl hst)
      · rwa [kMax_of_gStar_le hg_star, lt_sub_iff_add_lt, lt_div_iff₀ hg, mul_comm] at hk_max
    obtain ⟨w, ⟨hw_mem, hw_der⟩, _⟩ :=
      existsUnique_firingCurrentDeriv_eq_left (mul_pos hg (by linarith)) hslope
    have htan_lt : tangentIntercept vT w < g * Vu := by
      rcases lt_or_ge g (gStar vT Vu) with hg_star | hg_star
      · rw [kMax_of_lt_gStar hg_star, lt_sub_iff_add_lt, lt_div_iff₀ hg, mul_comm,
          ← hw_der] at hk_max
        have hg_mem : g ∈ Set.Icc (gMin vT Vu) (gStar vT Vu) := ⟨hg_min.le, hg_star.le⟩
        have htan_mem := tangentPoint_mem_Icc hvT0 hvT2 hVu hg_mem
        have hlt := strictMonoOn_tangentIntercept hvT0 ⟨hw_mem.1.le, hw_mem.2.le⟩
          ⟨hw₀.1.le.trans htan_mem.1, htan_mem.2⟩
          (((strictMonoOn_firingCurrentDeriv vT).lt_iff_lt hw_mem.2.le htan_mem.2).mp hk_max)
        change tangentIntercept vT w < firingCurrentDeriv vT _ * _ - firingCurrent vT _ at hlt
        rwa [tangentPoint_eq hvT0 hvT2 hVu hg_mem] at hlt
      · have hlt := strictMonoOn_tangentIntercept hvT0 ⟨hw_mem.1.le, hw_mem.2.le⟩
          (inflectionPoint_mem_criticalSegment vT) hw_mem.2
        rw [tangentIntercept_inflectionPoint hVu_pos] at hlt
        exact hlt.trans_le (mul_le_mul_of_nonneg_right hg_star hVu_pos.le)
    refine ⟨fun v hv ↦ ?_, hslope⟩
    have htan_le : firingCurrent vT w + firingCurrentDeriv vT w * (v - w) ≤ firingCurrent vT v := by
      have := firingCurrent_sub_tangent vT w v
      have : 0 ≤ 3 * inflectionPoint vT - 2 * w - v := by linarith [hw_mem.2, hv.2]
      nlinarith [sq_nonneg (v - w)]
    rw [tangentIntercept, hw_der] at htan_lt; rw [hw_der] at htan_le; rw [gapCurrent_def]; linarith

/-- Exact firing-response characterization in terms of `gMin`, `gMax`, and `kMax`. -/
theorem hasFiringResponse_iff_kMax {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : 0 < g) (hk : 0 ≤ k) :
    HasFiringResponse vT Vu g k ↔ gMin vT Vu < g ∧ g < gMax vT ∧ k < kMax vT Vu g :=
  (hasFiringResponse_iff_isAdmissible hvT0 hvT2 hg hk).trans (isAdmissible_iff hvT0 hvT2 hVu hg hk)

/-- Explicit counterexample when $v_T < V_u < v_i - F(v_i)/F'(v_i)$: for $v_T = 1/5$,
$V_u = 11/50$, and $g = 27/100$, we have $g_{\min} < g < g_{\max} < g_\ast$ yet
$k_{\max}(g) < 0$ and $(g, 0)$ is neither admissible nor exhibits a firing response. -/
theorem exists_erratum_small_Vu_not_admissible :
    ∃ vT Vu g : ℝ, 0 < vT ∧ vT < 1 / 2 ∧ vT < Vu ∧ gMax vT < gStar vT Vu ∧
      gMin vT Vu < g ∧ g < gMax vT ∧ kMax vT Vu g < 0 ∧
      ¬ IsAdmissible vT Vu g 0 ∧ ¬ HasFiringResponse vT Vu g 0 := by
  have hnot : ¬ IsAdmissible (1 / 5) (11 / 50) (27 / 100) 0 := fun hadm ↦ by
    have hlt := hadm.1 (7 / 20) ⟨(localMinPoint_lt_threshold (by norm_num)).le.trans (by norm_num),
      by rw [inflectionPoint_def]; norm_num⟩
    rw [gapCurrent_def, firingCurrent_def] at hlt; norm_num at hlt
  have hmin_lt : localMinPoint (1 / 5) < 3 / 20 := by
    rw [localMinPoint_def]
    have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (1 / 5) ^ 2 - 1 / 5 + 1)
    nlinarith [Real.sqrt_nonneg ((1 / 5 : ℝ) ^ 2 - 1 / 5 + 1)]
  have hres : zeroTangencyResidual (1 / 5) (11 / 50) (3 / 20) < 0 := by
    rw [zeroTangencyResidual, firingCurrentDeriv_def, firingCurrent_def]; norm_num
  have hw₀ := tangentPointZero_mem_Ioo (vT := 1 / 5) (Vu := 11 / 50)
    (by norm_num) (by norm_num) (by norm_num)
  have hw₀_lt : tangentPointZero (1 / 5) (11 / 50) < 3 / 20 := by
    by_contra hnot'
    have hanti := (strictAntiOn_zeroTangencyResidual (vT := 1 / 5) (Vu := 11 / 50)
      (by norm_num) (by norm_num)).antitoneOn ⟨hmin_lt.le, by norm_num⟩ ⟨hw₀.1.le, hw₀.2.le⟩
      (not_lt.mp hnot')
    have h0 : zeroTangencyResidual (1 / 5) (11 / 50) (tangentPointZero (1 / 5) (11 / 50)) = 0 :=
      sub_eq_zero.mpr (tangentPointZero_eq (by norm_num) (by norm_num) (by norm_num))
    linarith
  have hgMin : gMin (1 / 5) (11 / 50) < 27 / 100 :=
    (strictMonoOn_firingCurrentDeriv (1 / 5)
      (hw₀.2.le.trans (threshold_lt_inflectionPoint (by norm_num)).le)
      (by rw [inflectionPoint_def]; norm_num) hw₀_lt).trans
      (by rw [firingCurrentDeriv_def]; norm_num)
  have hgMax : (27 / 100 : ℝ) < gMax (1 / 5) := by rw [gMax_eq]; norm_num
  have hg_lt_gs : (27 / 100 : ℝ) < gStar (1 / 5) (11 / 50) :=
    hgMax.trans (by rw [gMax_eq, gStar_eq_cube, inflectionPoint_def]; norm_num)
  have hg_mem : (27 / 100 : ℝ) ∈ Set.Icc (gMin (1 / 5) (11 / 50)) (gStar (1 / 5) (11 / 50)) :=
    ⟨hgMin.le, hg_lt_gs.le⟩
  have hw_lt : tangentPoint (1 / 5) (11 / 50) (27 / 100) < 17 / 50 := by
    have hmem_w := tangentPoint_mem_Icc (by norm_num) (by norm_num)
      (by norm_num : (1 / 5 : ℝ) < 11 / 50) hg_mem
    have htan_w : tangentIntercept (1 / 5) (tangentPoint (1 / 5) (11 / 50) (27 / 100)) <
        tangentIntercept (1 / 5) (17 / 50) := by
      change firingCurrentDeriv (1 / 5) _ * _ - firingCurrent (1 / 5) _ <
        tangentIntercept (1 / 5) (17 / 50)
      rw [tangentPoint_eq (by norm_num) (by norm_num) (by norm_num) hg_mem, tangentIntercept,
        firingCurrentDeriv_def, firingCurrent_def]
      norm_num
    exact ((strictMonoOn_tangentIntercept (by norm_num)).lt_iff_lt
      ⟨hw₀.1.le.trans hmem_w.1, hmem_w.2⟩
      ⟨(localMinPoint_lt_threshold (by norm_num)).le.trans (by norm_num),
        by rw [inflectionPoint_def]; norm_num⟩).mp htan_w
  have hk_neg : kMax (1 / 5) (11 / 50) (27 / 100) < 0 := by
    have hmem_w := tangentPoint_mem_Icc (by norm_num) (by norm_num)
      (by norm_num : (1 / 5 : ℝ) < 11 / 50) hg_mem
    have hF' : firingCurrentDeriv (1 / 5) (tangentPoint (1 / 5) (11 / 50) (27 / 100)) <
        firingCurrentDeriv (1 / 5) (17 / 50) :=
      strictMonoOn_firingCurrentDeriv (1 / 5) hmem_w.2
        (by rw [inflectionPoint_def]; norm_num) hw_lt
    have hval : firingCurrentDeriv (1 / 5) (17 / 50) = 673 / 2500 := by
      rw [firingCurrentDeriv_def]; norm_num
    rw [kMax_of_lt_gStar hg_lt_gs]; linarith
  exact ⟨1 / 5, 11 / 50, 27 / 100, by norm_num, by norm_num, by norm_num,
    by rw [gMax_eq, gStar_eq_cube, inflectionPoint_def]; norm_num, hgMin, hgMax, hk_neg, hnot,
    fun h ↦ hnot
      ((hasFiringResponse_iff_isAdmissible (by norm_num) (by norm_num) (by norm_num) le_rfl).mp h)⟩

/-! ### 3. Active, Semi-Active, and Passive Propagation Regimes -/

/-- Active propagation regime: central cell fires at $V_u$ and is excitable at rest ($v_u=0$). -/
def IsActivePropagation (vT Vu g k : ℝ) : Prop :=
  HasFiringResponse vT Vu g k ∧ IsExcitableAtRest vT g k

/-- Unfolding lemma for `IsActivePropagation`. -/
theorem isActivePropagation_def (vT Vu g k : ℝ) : IsActivePropagation vT Vu g k ↔
    HasFiringResponse vT Vu g k ∧ IsExcitableAtRest vT g k := Iff.rfl

/-- Semi-active regime: central cell fires at $V_u$ even though not excitable at rest. -/
def IsSemiActivePropagation (vT Vu g k : ℝ) : Prop :=
  HasFiringResponse vT Vu g k ∧ ¬ IsExcitableAtRest vT g k

/-- Unfolding lemma for `IsSemiActivePropagation`. -/
theorem isSemiActivePropagation_def (vT Vu g k : ℝ) : IsSemiActivePropagation vT Vu g k ↔
    HasFiringResponse vT Vu g k ∧ ¬ IsExcitableAtRest vT g k := Iff.rfl

/-- Passive propagation regime: raising $v_u$ from $0$ to $V_u$ fails to trigger firing. -/
def IsPassivePropagation (vT Vu g k : ℝ) : Prop := ¬ HasFiringResponse vT Vu g k

/-- Unfolding lemma for `IsPassivePropagation`. -/
theorem isPassivePropagation_def (vT Vu g k : ℝ) :
    IsPassivePropagation vT Vu g k ↔ ¬ HasFiringResponse vT Vu g k := Iff.rfl

/-- Characterization of active propagation via `gMin`, `gMax`, `kMax`, and `kExc`. -/
theorem isActivePropagation_iff {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : 0 < g) (hk : 0 ≤ k) : IsActivePropagation vT Vu g k ↔
      gMin vT Vu < g ∧ g < gMax vT ∧ k < kMax vT Vu g ∧ k < kExc vT g := by
  simp only [isActivePropagation_def, hasFiringResponse_iff_kMax hvT0 hvT2 hVu hg hk,
    isExcitableAtRest_iff_lt_kExc hvT0 hvT2 hg hk, and_assoc]

/-- Characterization of semi-active propagation via `gMin`, `gMax`, `kMax`, and `kExc`. -/
theorem isSemiActivePropagation_iff {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : 0 < g) (hk : 0 ≤ k) : IsSemiActivePropagation vT Vu g k ↔
      gMin vT Vu < g ∧ g < gMax vT ∧ k < kMax vT Vu g ∧ kExc vT g ≤ k := by
  simp only [isSemiActivePropagation_def, hasFiringResponse_iff_kMax hvT0 hvT2 hVu hg hk,
    isExcitableAtRest_iff_lt_kExc hvT0 hvT2 hg hk, not_lt, and_assoc]

/-- Characterization of passive propagation via `gMin`, `gMax`, and `kMax`. -/
theorem isPassivePropagation_iff {vT Vu g k : ℝ} (hvT0 : 0 < vT) (hvT2 : vT < 1 / 2)
    (hVu : vT < Vu) (hg : 0 < g) (hk : 0 ≤ k) :
    IsPassivePropagation vT Vu g k ↔ g ≤ gMin vT Vu ∨ gMax vT ≤ g ∨ kMax vT Vu g ≤ k := by
  rw [isPassivePropagation_def, hasFiringResponse_iff_kMax hvT0 hvT2 hVu hg hk]
  exact ⟨fun h ↦ by by_contra hnot; simp only [not_or, not_le] at hnot; exact h ⟨hnot.1, hnot.2.1,
    hnot.2.2⟩, by rintro (h | h | h) ⟨h1, h2, h3⟩ <;> linarith⟩

/-- Explicit rational witnesses for $v_T = 3/20$, $V_u = 1$, $k = 2$ illustrating all three
propagation regimes and non-monotonicity in $g$: passive at $g = 1/200$, active at $g = 3/100$,
semi-active at $g = 7/100$, and passive again at $g = 1/10$. -/
theorem exists_active_semiActive_passive_witnesses :
    IsPassivePropagation (3 / 20) 1 (1 / 200) 2 ∧ IsActivePropagation (3 / 20) 1 (3 / 100) 2 ∧
    IsSemiActivePropagation (3 / 20) 1 (7 / 100) 2 ∧
    IsPassivePropagation (3 / 20) 1 (1 / 10) 2 := by
  have hadm : ∀ w g : ℝ, w ≤ 23 / 60 →
      (∀ v ∈ criticalSegment (3 / 20), gapCurrent g 2 1 v <
        firingCurrent (3 / 20) w + firingCurrentDeriv (3 / 20) w * (v - w)) →
      g * (2 + 1) < firingCurrentDeriv (3 / 20) (inflectionPoint (3 / 20)) →
      IsAdmissible (3 / 20) 1 g 2 := fun w g hw hgap hslope ↦ ⟨fun v hv ↦ by
    have hsub := firingCurrent_sub_tangent (3 / 20) w v
    have hvi : inflectionPoint (3 / 20) = 23 / 60 := by rw [inflectionPoint_def]; norm_num
    exact (hgap v hv).trans_le (by nlinarith [sq_nonneg (v - w), (by linarith [hv.2] :
      0 ≤ 3 * inflectionPoint (3 / 20) - 2 * w - v)]), hslope⟩
  have hadm3 := hadm (1 / 8) (3 / 100) (by norm_num) (fun v hv ↦ by
    have hv_pos := (localMinPoint_pos (by norm_num : (0 : ℝ) < 3 / 20)).trans_le hv.1
    rw [gapCurrent_def, firingCurrent_def, firingCurrentDeriv_def]; linarith)
    (by rw [firingCurrentDeriv_def, inflectionPoint_def]; norm_num)
  have hadm7 := hadm (9 / 40) (7 / 100) (by norm_num) (fun v hv ↦ by
    have hv_pos := (localMinPoint_pos (by norm_num : (0 : ℝ) < 3 / 20)).trans_le hv.1
    rw [gapCurrent_def, firingCurrent_def, firingCurrentDeriv_def]; linarith)
    (by rw [firingCurrentDeriv_def, inflectionPoint_def]; norm_num)
  refine ⟨?_, ⟨(hasFiringResponse_iff_isAdmissible (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)).mpr hadm3, ?_⟩, ⟨(hasFiringResponse_iff_isAdmissible (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)).mpr hadm7, ?_⟩, ?_⟩
  · rw [isPassivePropagation_def, hasFiringResponse_iff_isAdmissible (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    intro h; have hmem : (1 / 10 : ℝ) ∈ criticalSegment (3 / 20) := by
      refine ⟨?_, by rw [inflectionPoint_def]; norm_num⟩; rw [localMinPoint_def]
      have := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ (3 / 20) ^ 2 - 3 / 20 + 1)
      nlinarith [Real.sqrt_nonneg ((3 / 20 : ℝ) ^ 2 - 3 / 20 + 1)]
    have hlt := h.1 (1 / 10) hmem; rw [gapCurrent_def, firingCurrent_def] at hlt; norm_num at hlt
  · rw [isExcitableAtRest_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      restCollapsePoint_deriv_eq]; norm_num
  · rw [isExcitableAtRest_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      restCollapsePoint_deriv_eq]; norm_num
  · rw [isPassivePropagation_def, hasFiringResponse_iff_isAdmissible (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
    intro h; have hs := h.2; rw [firingCurrentDeriv_def, inflectionPoint_def] at hs; norm_num at hs

end Papers.arxiv_2205_12185
