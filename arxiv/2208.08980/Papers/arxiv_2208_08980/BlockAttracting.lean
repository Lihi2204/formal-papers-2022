module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2208_08980.BlockEndpoints

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Attracting Intervals, Two-Cycle Dichotomy, and Critical Threshold $\beta_1$ on a Block

This module establishes forward invariance of the attracting intervals $[d_k(\beta), c_k(\beta)]$
and $[\hat{d}(\beta), \hat{c}(\beta)]$, the finite-stopping stabilization vs. genuine period-two
cycle dichotomy, parameter monotonicity, and the sharp characterization of the threshold
$\beta_1 \in [\beta_0, 1)$ on a single circulation block from Appendix 6.3.2 of Elena Braverman
and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy prediction-based
control* (`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`),
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».blockDCSeq_monotone_and_tendsto`,
  `Papers.«arxiv-2208.08980».mapsTo_blockDCSeq_and_lim`: monotonicity, convergence, and forward
  invariance of $[d_{k+1}(\beta), c_k(\beta)]$, $[d_k(\beta), c_k(\beta)]$, and
  $[\hat{d}(\beta), \hat{c}(\beta)]$.
* `Papers.«arxiv-2208.08980».blockDCSeq_eq_lim_of_blockKZero_eq_coe`,
  `Papers.«arxiv-2208.08980».isPeriodicPt_two_of_blockKZero_eq_top`: finite-stopping stabilization
  for $k_0(\beta) < \top$ and genuine period-two cycle $\{\hat{d}(\beta), \hat{c}(\beta)\}$ for
  $k_0(\beta) = \top$.
* `Papers.«arxiv-2208.08980».blockDCSeq_strict_param_of_kZero_eq_top`,
  `Papers.«arxiv-2208.08980».blockStop_implies_all_gt_kZero_lt_top`: parameter monotonicity and
  upward persistence of finite stopping.
* `Papers.«arxiv-2208.08980».blockBetaOne_bounds`,
  `Papers.«arxiv-2208.08980».blockBetaZero_eq_blockBetaOne_iff`,
  `Papers.«arxiv-2208.08980».blockBetaZero_lt_blockBetaOne_iff`: bounds $\beta_0 \le \beta_1 < 1$,
  $k_0(\beta) < \top$ on $(\beta_1, 1)$, and two-cycle sharpness of $\beta_1$.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * Lines 1387--1391 (block counterparts of `\label{lem:propseqcd}`):
    `blockDCSeq_monotone_and_tendsto`, `mapsTo_blockDCSeq_and_lim`,
    `blockDCSeq_eq_lim_of_blockKZero_eq_coe`, `isPeriodicPt_two_of_blockKZero_eq_top`,
    `blockDCSeq_strict_param_of_kZero_eq_top`.
  * `\eqref{def:beta1mr}`, `\label{rem:2cycle}` (lines 1393--1400, 1411--1415):
    `blockBetaOne_bounds`, `blockBetaZero_eq_blockBetaOne_iff`,
    `blockBetaZero_lt_blockBetaOne_iff`.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Parameter Comparison Helpers and Core Sequence Invariants -/

private lemma pbcMap_le_of_le_param {g : ℝ → ℝ} {β₁ β₂ y c : ℝ}
    (hβ : β₂ ≤ β₁) (hβ₁ : β₁ < 1) (hy : y < c) (h2 : pbcMap g β₂ y ≤ c) :
    pbcMap g β₁ y ≤ c := by
  rcases le_or_gt (g y) y with hgy | hgy
  · have hstep : pbcMap g β₁ y ≤ y := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hβ₁).le (sub_nonpos.mpr hgy),
        pbcMap_sub_self g β₁ y]
    exact le_trans hstep hy.le
  · have hid : pbcMap g β₁ y - pbcMap g β₂ y = (β₁ - β₂) * (y - g y) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ) (sub_nonpos.mpr hgy.le), hid]

private lemma pbcMap_lt_of_lt_param {g : ℝ → ℝ} {β₁ β₂ y c : ℝ}
    (hβ : β₂ < β₁) (hβ₁ : β₁ < 1) (hy : y < c) (h2 : pbcMap g β₂ y ≤ c) :
    pbcMap g β₁ y < c := by
  rcases le_or_gt (g y) y with hgy | hgy
  · have hstep : pbcMap g β₁ y ≤ y := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hβ₁).le (sub_nonpos.mpr hgy),
        pbcMap_sub_self g β₁ y]
    exact lt_of_le_of_lt hstep hy
  · have hid : pbcMap g β₁ y - pbcMap g β₂ y = (β₁ - β₂) * (y - g y) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hβ) (sub_neg.mpr hgy), hid]

private lemma le_pbcMap_of_le_param {g : ℝ → ℝ} {β₁ β₂ y d : ℝ}
    (hβ : β₂ ≤ β₁) (hβ₁ : β₁ < 1) (hy : d < y) (h2 : d ≤ pbcMap g β₂ y) :
    d ≤ pbcMap g β₁ y := by
  rcases le_or_gt y (g y) with hgy | hgy
  · have hstep : y ≤ pbcMap g β₁ y := by
      linarith [mul_nonneg (sub_pos.mpr hβ₁).le (sub_nonneg.mpr hgy),
        pbcMap_sub_self g β₁ y]
    exact le_trans hy.le hstep
  · have hid : pbcMap g β₁ y - pbcMap g β₂ y = (β₁ - β₂) * (y - g y) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hgy.le), hid]

private lemma lt_pbcMap_of_lt_param {g : ℝ → ℝ} {β₁ β₂ y d : ℝ}
    (hβ : β₂ < β₁) (hβ₁ : β₁ < 1) (hy : d < y) (h2 : d ≤ pbcMap g β₂ y) :
    d < pbcMap g β₁ y := by
  rcases le_or_gt y (g y) with hgy | hgy
  · have hstep : y ≤ pbcMap g β₁ y := by
      linarith [mul_nonneg (sub_pos.mpr hβ₁).le (sub_nonneg.mpr hgy),
        pbcMap_sub_self g β₁ y]
    exact lt_of_lt_of_le hy hstep
  · have hid : pbcMap g β₁ y - pbcMap g β₂ y = (β₁ - β₂) * (y - g y) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    linarith [mul_pos (sub_pos.mpr hβ) (sub_pos.mpr hgy), hid]

/-- Core step-by-step bounds and interval inequalities for `(blockDSeq, blockCSeq)`. -/
theorem blockDCSeq_core {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (β : ℝ) :
    ∀ k : ℕ,
      let d := blockDSeq g m K Ktop β
      let c := blockCSeq g m K Ktop β
      let u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
      K 0 < d k ∧ d k ≤ K (2 * m + 1) ∧ d (k + 1) ≤ d k ∧
      K (2 * m + 3) ≤ c k ∧ c k ≤ u ∧ c k ≤ c (k + 1) ∧
      pbcMap g β (d k) ≤ c k ∧ d k ≤ pbcMap g β (c k) ∧
      (∀ y ∈ Set.Icc (d (k + 1)) (K (2 * m + 1)), pbcMap g β y ≤ c k) ∧
      (∀ y ∈ Set.Icc (K (2 * m + 3)) (c k), d k ≤ pbcMap g β y) ∧
      (d k = K (2 * m + 1) ∨ d k < pbcMap g β (d k)) ∧
      ((c k : WithTop ℝ) < Ktop ∧ (c k = K (2 * m + 3) ∨ pbcMap g β (c k) < c k)) := by
  dsimp only
  have hmap := h.toArbEquilibriaMap
  have hlt3 := h.two_m_add_three_lt
  have hK01 : K 0 < K (2 * m + 1) := hmap.lt_of_lt (by omega) (by omega)
  have hK13 : K (2 * m + 1) < K (2 * m + 3) := hmap.lt_of_lt (by omega) (by omega)
  set u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
  have hu_le_Ktop : (blockUpperCapReal g m K Ktop : WithTop ℝ) ≤ Ktop := by
    rw [coe_blockUpperCapReal, blockUpperCap_apply]; exact min_le_right _ _
  intro k
  induction k with
  | zero =>
    have hd0 : blockDSeq g m K Ktop β 0 = K (2 * m + 1) := blockDSeq_zero g m K Ktop β
    have hc0 : blockCSeq g m K Ktop β 0 = K (2 * m + 3) := blockCSeq_zero g m K Ktop β
    have hgd0 : pbcMap g β (blockDSeq g m K Ktop β 0) = K (2 * m + 1) := by
      rw [hd0]; exact pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega)) β
    have hgc0 : pbcMap g β (blockCSeq g m K Ktop β 0) = K (2 * m + 3) := by
      rw [hc0]; exact pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega)) β
    have hK0c0 : pbcMap g β (K 0) < blockCSeq g m K Ktop β 0 := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega)), hc0]
      exact lt_trans hK01 hK13
    have hd1_spec := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := 0) (hd0.symm ▸ hK01) hK0c0 (by linarith)
    have hc1_spec := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := 0) (by linarith [hd1_spec.2.1])
    refine ⟨hd0.symm ▸ hK01, hd0.le, hd1_spec.2.1, hc0.symm.le, hc0.symm ▸ le_max_left _ _,
      hc1_spec.1, by linarith, by linarith, ?_, ?_, Or.inl hd0,
      ⟨hc0.symm ▸ hmap.coe_lt_Ktop hlt3, Or.inl hc0⟩⟩
    · intro y hy; exact hd1_spec.2.2.1 y ⟨hy.1, hd0.symm ▸ hy.2⟩
    · intro y hy
      have hyc : y = blockCSeq g m K Ktop β 0 := le_antisymm hy.2 (hc0.symm ▸ hy.1)
      rw [hyc]; linarith
  | succ k ih =>
    obtain ⟨hd_pos, hd_ub, hd_step, hc_lb, hc_ub, hc_step, hgdk, hgck, hd_Icc, hc_Icc,
      _, hc_Ktop, _⟩ := ih
    have hK0ck : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
      exact lt_of_lt_of_le (lt_trans hK01 hK13) hc_lb
    have hd1_spec := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k) hd_pos hK0ck hgdk
    have hc1_spec := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k) (le_trans hd1_spec.2.1 hgck)
    have hgdk1_le : pbcMap g β (blockDSeq g m K Ktop β (k + 1)) ≤
        blockCSeq g m K Ktop β (k + 1) :=
      le_trans (hd1_spec.2.2.1 (blockDSeq g m K Ktop β (k + 1)) ⟨le_rfl, hd1_spec.2.1⟩) hc_step
    have hgck1_ge : blockDSeq g m K Ktop β (k + 1) ≤
        pbcMap g β (blockCSeq g m K Ktop β (k + 1)) :=
      hc1_spec.2.1 (blockCSeq g m K Ktop β (k + 1)) ⟨hc_step, le_rfl⟩
    have hK0ck1 : pbcMap g β (K 0) < blockCSeq g m K Ktop β (k + 1) :=
      lt_of_lt_of_le hK0ck hc_step
    have hd2_spec := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k + 1) hd1_spec.1 hK0ck1 hgdk1_le
    have hc2_spec := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k + 1) (le_trans hd2_spec.2.1 hgck1_ge)
    have hc1_ub : blockCSeq g m K Ktop β (k + 1) ≤ u := by
      rcases hc1_spec.2.2 with ⟨_, heq⟩ | ⟨_, hlt_u, _⟩
      · exact heq.symm ▸ hc_ub
      · exact le_trans hlt_u.le (le_max_right _ _)
    have hc1_Ktop : (blockCSeq g m K Ktop β (k + 1) : WithTop ℝ) < Ktop := by
      rcases hc1_spec.2.2 with ⟨_, heq⟩ | ⟨_, hlt_u, _⟩
      · exact heq.symm ▸ hc_Ktop
      · exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hlt_u) hu_le_Ktop
    refine ⟨hd1_spec.1, le_trans hd1_spec.2.1 hd_ub, hd2_spec.2.1,
      le_trans hc_lb hc_step, hc1_ub, hc2_spec.1, hgdk1_le, hgck1_ge, ?_, ?_, ?_,
      hc1_Ktop, ?_⟩
    · intro y hy
      rcases le_or_gt y (blockDSeq g m K Ktop β (k + 1)) with hyle | hygt
      · exact hd2_spec.2.2.1 y ⟨hy.1, hyle⟩
      · exact le_trans (hd_Icc y ⟨hygt.le, hy.2⟩) hc_step
    · intro y hy
      rcases le_or_gt y (blockCSeq g m K Ktop β k) with hyle | hygt
      · exact le_trans hd_step (hc_Icc y ⟨hy.1, hyle⟩)
      · exact hc1_spec.2.1 y ⟨hygt.le, hy.2⟩
    · rcases hd1_spec.2.2.2 with ⟨_, heq⟩ | ⟨_, hval⟩
      · rwa [heq]
      · right; rw [hval]; exact lt_of_le_of_lt (le_trans hd_step hd_ub) (lt_of_lt_of_le hK13 hc_lb)
    · rcases hc1_spec.2.2 with ⟨_, heq⟩ | ⟨_, _, hval⟩
      · rwa [heq]
      · right; rw [hval]
        exact lt_of_le_of_lt (le_trans hd_step hd_ub)
          (lt_of_lt_of_le hK13 (le_trans hc_lb hc_step))

/-! ### 2. Monotonicity and Forward Invariance of Attracting Intervals -/

private lemma le_pbcMap_left_of_dich {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β α d x : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hα : α ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hd0 : K 0 < d) (hd1 : d ≤ K (2 * m + 1))
    (hd_dich : d = K (2 * m + 1) ∨ d < pbcMap g β d)
    (hx : x ∈ Set.Icc d (K (2 * m + 1))) :
    d ≤ pbcMap g α x := by
  have hmap := h.toArbEquilibriaMap
  have hlt3 := h.two_m_add_three_lt
  have hα_bL : α ∈ Set.Ioo
      (barL g (2 * (m + r)) K Ktop Lminus Lplus /
        (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1)) 1 := by
    rwa [← h.blockBetaZero_eq]
  rcases hd_dich with rfl | hd_gt
  · have hx_eq : x = K (2 * m + 1) := le_antisymm hx.2 hx.1
    rw [hx_eq, pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
  · have hd_sub : d ∈ upperIoo (K 0) (equilAt K (2 * (m + r)) Ktop (2 * m + 1)) := by
      rw [equilAt_of_lt (by omega), upperIoo_coe]
      exact ⟨hd0, lt_of_le_of_ne hd1 fun heq ↦ by
        rw [heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))] at hd_gt
        exact lt_irrefl _ hd_gt⟩
    rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) (by omega) hd_sub with
      ⟨p, _, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
    · rw [heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))] at hd_gt
      exact absurd hd_gt (lt_irrefl _)
    · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [← two_mul] at hp2 hp_seg
        rw [segIoo_of_add_one_lt (by omega)] at hp_seg
        rcases le_or_gt x (K (2 * i + 1)) with hx_le | hx_gt
        · rcases eq_or_lt_of_le hx_le with rfl | hx_lt
          · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; exact hx.1
          · have hx_seg : x ∈ segIoo K (2 * (m + r)) Ktop (2 * i) := by
              rw [segIoo_of_add_one_lt (by omega)]
              exact ⟨lt_of_lt_of_le hp_seg.1 hx.1, hx_lt⟩
            have hgx := hmap.even_sub_nonneg (by omega) ⟨i, by ring⟩ hx_seg
            have hstep : x ≤ pbcMap g α x := by
              linarith [mul_nonneg (sub_pos.mpr hα.2).le hgx, pbcMap_sub_self g α x]
            exact le_trans hx.1 hstep
        · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt_top
          · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; exact hd1
          · have hi_lt : 2 * i + 1 < 2 * m + 1 := by
              by_contra hge
              have heq_idx : 2 * i + 1 = 2 * m + 1 := by omega
              rw [heq_idx] at hx_gt
              exact lt_irrefl _ (lt_trans hx_gt hx_lt_top)
            have hx_sub : x ∈ upperIoo (K (2 * i + 1))
                (equilAt K (2 * (m + r)) Ktop (2 * m + 1)) := by
              rw [equilAt_of_lt (by omega), upperIoo_coe]; exact ⟨hx_gt, hx_lt_top⟩
            rcases eq_K_or_mem_segIoo_of_subrange hmap hi_lt (by omega) hx_sub with
              ⟨q, hq1, hq2, rfl⟩ | ⟨q, hq1, hq2, hq_seg⟩
            · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
              exact le_trans hp_seg.2.le (hmap.le_of_le hq1.le (by omega))
            · rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
              · have hgx := hmap.even_sub_nonneg (by omega) ⟨j, rfl⟩ hq_seg
                have hstep : x ≤ pbcMap g α x := by
                  linarith [mul_nonneg (sub_pos.mpr hα.2).le hgx, pbcMap_sub_self g α x]
                exact le_trans hx.1 hstep
              · have hj_mem : j ∈ iPlusSet (2 * (m + r)) Lminus Lplus :=
                  h.mem_iPlusSet_of_le (by omega)
                have hm := (step_segIoo_of_mem_iPlusSet h.toAdmissible hj_mem hα_bL hq_seg).2
                exact le_trans (le_trans hp_seg.2.le (hmap.le_of_le hq1 (by omega)))
                  (mem_segIoo_iff.mp hm).1.le
      · have hgd_le : g d - d ≤ 0 := hmap.odd_sub_nonpos (by omega) ⟨i, rfl⟩ hp_seg
        have hstep : pbcMap g β d ≤ d := by
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hβ.2).le hgd_le,
            pbcMap_sub_self g β d]
        exact absurd (lt_of_lt_of_le hd_gt hstep) (lt_irrefl _)

private lemma pbcMap_le_right_of_dich {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β α c x : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hα : α ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hc0 : K (2 * m + 3) ≤ c) (hc_top : (c : WithTop ℝ) < Ktop)
    (hc_dich : c = K (2 * m + 3) ∨ pbcMap g β c < c)
    (hx : x ∈ Set.Icc (K (2 * m + 3)) c) :
    pbcMap g α x ≤ c := by
  have hmap := h.toArbEquilibriaMap
  have hlt3 := h.two_m_add_three_lt
  have hα_bL : α ∈ Set.Ioo
      (barL g (2 * (m + r)) K Ktop Lminus Lplus /
        (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1)) 1 := by
    rwa [← h.blockBetaZero_eq]
  rcases hc_dich with rfl | hc_lt
  · have hx_eq : x = K (2 * m + 3) := le_antisymm hx.2 hx.1
    rw [hx_eq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]
  · have hc_gt : K (2 * m + 3) < c := lt_of_le_of_ne hc0 fun heq ↦ by
      rw [← heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)] at hc_lt
      exact lt_irrefl _ hc_lt
    have hc_sub : c ∈ upperIoo (K (2 * m + 3)) (equilAt K (2 * (m + r)) Ktop (2 * (m + r))) := by
      rw [equilAt_of_ge le_rfl]; exact mem_upperIoo.mpr ⟨hc_gt, hc_top⟩
    rcases eq_K_or_mem_segIoo_of_subrange hmap hlt3 le_rfl hc_sub with
      ⟨p, _, hp2, heq⟩ | ⟨p, hp1, hp2, hp_seg⟩
    · rw [heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hp2)] at hc_lt
      exact absurd hc_lt (lt_irrefl _)
    · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hgc_ge : 0 ≤ g c - c := hmap.even_sub_nonneg hp2 ⟨i, rfl⟩ hp_seg
        have hstep : c ≤ pbcMap g β c := by
          linarith [mul_nonneg (sub_pos.mpr hβ.2).le hgc_ge, pbcMap_sub_self g β c]
        exact absurd (lt_of_le_of_lt hstep hc_lt) (lt_irrefl _)
      · rcases le_or_gt (K (2 * i + 1)) x with hx_ge | hx_lt
        · rcases eq_or_lt_of_le hx_ge with heq | hx_gt
          · rw [← heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hp2)]
            exact (mem_segIoo_iff.mp hp_seg).1.le
          · have hx_seg : x ∈ segIoo K (2 * (m + r)) Ktop (2 * i + 1) :=
              mem_segIoo_iff.mpr ⟨hx_gt,
                lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) (mem_segIoo_iff.mp hp_seg).2⟩
            have hgx := hmap.odd_sub_nonpos hp2 ⟨i, rfl⟩ hx_seg
            have hstep : pbcMap g α x ≤ x := by
              linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα.2).le hgx,
                pbcMap_sub_self g α x]
            exact le_trans hstep hx.2
        · rcases eq_or_lt_of_le hx.1 with heq | hx_gt_bot
          · rw [← heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]; exact hc0
          · have hi_gt : 2 * m + 3 < 2 * i + 1 := by
              by_contra hle
              have heq_idx : 2 * i + 1 = 2 * m + 3 := by omega
              rw [heq_idx] at hx_lt
              exact lt_irrefl _ (lt_trans hx_gt_bot hx_lt)
            have hx_sub : x ∈ upperIoo (K (2 * m + 3))
                (equilAt K (2 * (m + r)) Ktop (2 * i + 1)) := by
              rw [equilAt_of_lt hp2, upperIoo_coe]; exact ⟨hx_gt_bot, hx_lt⟩
            rcases eq_K_or_mem_segIoo_of_subrange hmap hi_gt hp2.le hx_sub with
              ⟨q, _, hq2, rfl⟩ | ⟨q, hq1, hq2, hq_seg⟩
            · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (lt_trans hq2 hp2))]
              exact le_trans (hmap.le_of_le hq2.le hp2) (mem_segIoo_iff.mp hp_seg).1.le
            · rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
              · rw [← two_mul] at hq1 hq2 hq_seg
                rw [segIoo_of_add_one_lt (by omega)] at hq_seg
                have hj_mem : j ∈ iMinusSet (2 * (m + r)) Lminus Lplus :=
                  h.mem_iMinusSet_of_Ico (by omega) (by omega)
                have hm := (step_Ioo_of_mem_iMinusSet h.toAdmissible hj_mem hα_bL hq_seg).2
                exact le_trans (le_trans hm.2.le (hmap.le_of_le (by omega) hp2))
                  (mem_segIoo_iff.mp hp_seg).1.le
              · have hgx := hmap.odd_sub_nonpos (lt_trans hq2 hp2) ⟨j, rfl⟩ hq_seg
                have hstep : pbcMap g α x ≤ x := by
                  linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα.2).le hgx,
                    pbcMap_sub_self g α x]
                exact le_trans hstep hx.2

private lemma block_base_facts {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    IsArbEquilibriaMap g (2 * (m + r)) K Ktop ∧
    2 * m + 3 < 2 * (m + r) ∧
    K 0 < K (2 * m + 1) ∧
    K (2 * m + 1) < K (2 * m + 3) := by
  have hmap := h.toArbEquilibriaMap
  have hlt3 := h.two_m_add_three_lt
  exact ⟨hmap, hlt3, hmap.lt_of_lt (by omega) (by omega), hmap.lt_of_lt (by omega) hlt3⟩

/-- Antitonicity of `blockDSeq` and monotonicity of `blockCSeq`, together with convergence to
`blockDLim` and `blockCLim` and bracketing by `blockLowerKappa` and `blockUpperKappa`. -/
theorem blockDCSeq_monotone_and_tendsto {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (β : ℝ) :
    Antitone (blockDSeq g m K Ktop β) ∧ Monotone (blockCSeq g m K Ktop β) ∧
    Filter.Tendsto (blockDSeq g m K Ktop β) Filter.atTop (nhds (blockDLim g m K Ktop β)) ∧
    Filter.Tendsto (blockCSeq g m K Ktop β) Filter.atTop (nhds (blockCLim g m K Ktop β)) ∧
    (∀ k : ℕ, blockLowerKappa g m K β ≤ blockDSeq g m K Ktop β k ∧
      blockDSeq g m K Ktop β k ≤ K (2 * m + 1)) ∧
    (∀ k : ℕ, K (2 * m + 3) ≤ blockCSeq g m K Ktop β k ∧
      blockCSeq g m K Ktop β k ≤ blockUpperKappa g m K Ktop β) ∧
    blockDLim g m K Ktop β ∈ Set.Icc (blockLowerKappa g m K β) (K (2 * m + 1)) ∧
    blockCLim g m K Ktop β ∈ Set.Icc (K (2 * m + 3)) (blockUpperKappa g m K Ktop β) := by
  obtain ⟨hmap, _, hK01, hK13⟩ := block_base_facts h
  have hcore := blockDCSeq_core h β
  have hd_anti : Antitone (blockDSeq g m K Ktop β) :=
    antitone_nat_of_succ_le fun k ↦ (hcore k).2.2.1
  have hc_mono : Monotone (blockCSeq g m K Ktop β) :=
    monotone_nat_of_le_succ fun k ↦ (hcore k).2.2.2.2.2.1
  obtain ⟨hκL_mem, hκL_val⟩ := blockLowerKappa_spec h β
  obtain ⟨hκU_mem, hκU_val⟩ := blockUpperKappa_spec h β
  have hκL_le : ∀ k : ℕ, blockLowerKappa g m K β ≤ blockDSeq g m K Ktop β k := by
    intro k; induction k with
    | zero => rw [blockDSeq_zero]; exact hκL_mem.2
    | succ k ih =>
      have hK0ck : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
        rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
        exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore k).2.2.2.1
      have hspec := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
        hmap.continuous (k := k) (hcore k).1 hK0ck (hcore k).2.2.2.2.2.2.1
      rcases hspec.2.2.2 with ⟨_, heq⟩ | ⟨hnot_all, _⟩
      · exact heq ▸ ih
      · by_contra hlt; push Not at hlt hnot_all
        obtain ⟨y₀, hy₀, hy₀_gt⟩ := hnot_all
        have hM_le : pbcMap g β (blockLowerKappa g m K β) ≤ blockCSeq g m K Ktop β k :=
          (hcore k).2.2.2.2.2.2.2.2.1 _ ⟨hlt.le, hκL_mem.2⟩
        have hy₀_le : pbcMap g β y₀ ≤ pbcMap g β (blockLowerKappa g m K β) := by
          rw [hκL_val]
          exact le_csSup (isCompact_Icc.image
            (continuous_pbcMap hmap.continuous β)).bddAbove
            ⟨y₀, ⟨hy₀.1, le_trans hy₀.2 (hcore k).2.1⟩, rfl⟩
        linarith
  have hκU_ge : ∀ k : ℕ, blockCSeq g m K Ktop β k ≤ blockUpperKappa g m K Ktop β := by
    intro k; induction k with
    | zero => rw [blockCSeq_zero]; exact hκU_mem.1
    | succ k ih =>
      have hspec := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
        hmap.continuous (k := k) (le_trans (hcore k).2.2.1 (hcore k).2.2.2.2.2.2.2.1)
      rcases hspec.2.2 with ⟨_, heq⟩ | ⟨hnot_all, _, _⟩
      · exact heq ▸ ih
      · by_contra hgt; push Not at hgt hnot_all
        obtain ⟨y₀, hy₀, hy₀_lt⟩ := hnot_all
        have hd_le_M : blockDSeq g m K Ktop β (k + 1) ≤
            pbcMap g β (blockUpperKappa g m K Ktop β) :=
          (hcore (k + 1)).2.2.2.2.2.2.2.2.2.1 _ ⟨hκU_mem.1, hgt.le⟩
        have hy₀_Icc : y₀ ∈ Set.Icc (K (2 * m + 3))
            (max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)) := by
          rw [← coe_blockUpperCapReal, upperIco_coe] at hy₀
          exact ⟨le_trans (hcore k).2.2.2.1 hy₀.1, le_trans hy₀.2.le (le_max_right _ _)⟩
        have hM_le_y₀ : pbcMap g β (blockUpperKappa g m K Ktop β) ≤ pbcMap g β y₀ := by
          rw [hκU_val]
          exact csInf_le (isCompact_Icc.image
            (continuous_pbcMap hmap.continuous β)).bddBelow ⟨y₀, hy₀_Icc, rfl⟩
        linarith
  have hd_bdd : BddBelow (Set.range (blockDSeq g m K Ktop β)) :=
    ⟨blockLowerKappa g m K β, by rintro _ ⟨k, rfl⟩; exact hκL_le k⟩
  have hc_bdd : BddAbove (Set.range (blockCSeq g m K Ktop β)) :=
    ⟨blockUpperKappa g m K Ktop β, by rintro _ ⟨k, rfl⟩; exact hκU_ge k⟩
  refine ⟨hd_anti, hc_mono, blockDLim_apply g m K Ktop β ▸ tendsto_atTop_ciInf hd_anti hd_bdd,
    blockCLim_apply g m K Ktop β ▸ tendsto_atTop_ciSup hc_mono hc_bdd,
    fun k ↦ ⟨hκL_le k, (hcore k).2.1⟩, fun k ↦ ⟨(hcore k).2.2.2.1, hκU_ge k⟩,
    ⟨by rw [blockDLim_apply]; exact le_ciInf hκL_le,
      by rw [blockDLim_apply]; exact le_trans (ciInf_le hd_bdd 0) (by simp)⟩,
    ⟨by rw [blockCLim_apply]; exact le_trans (by simp) (le_ciSup hc_bdd 0),
      by rw [blockCLim_apply]; exact ciSup_le hκU_ge⟩⟩

/-- Forward invariance of $[d_{k+1}(\beta), c_k(\beta)]$, $[d_k(\beta), c_k(\beta)]$, and
$[\hat{d}(\beta), \hat{c}(\beta)]$ under `pbcMap g α` for $\beta \in (\beta_0, 1)$ and
$\alpha \in [\beta, 1)$. -/
theorem mapsTo_blockDCSeq_and_lim {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β α : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hα : α ∈ Set.Ico β 1) :
    (∀ k : ℕ, Set.MapsTo (pbcMap g α)
      (Set.Icc (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k))
      (Set.Icc (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k))) ∧
    (∀ k : ℕ, Set.MapsTo (pbcMap g α)
      (Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k))
      (Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k))) ∧
    (∀ k : ℕ, Set.MapsTo (pbcMap g α)
      (Set.Icc (K (2 * m + 3)) (blockCSeq g m K Ktop β k))
      (Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k))) ∧
    Set.MapsTo (pbcMap g α) (Set.Icc (blockDLim g m K Ktop β) (blockCLim g m K Ktop β))
      (Set.Icc (blockDLim g m K Ktop β) (blockCLim g m K Ktop β)) := by
  have hα_Ioo : α ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_of_lt_of_le hβ.1 hα.1, hα.2⟩
  have hcore := blockDCSeq_core h β
  obtain ⟨hd_anti, hc_mono, _, _, _, _, hdLim_mem, hcLim_mem⟩ := blockDCSeq_monotone_and_tendsto h β
  have hK13 : K (2 * m + 1) < K (2 * m + 3) :=
    h.toArbEquilibriaMap.lt_of_lt (by have := h.two_m_add_three_lt; omega) h.two_m_add_three_lt
  have hleft : ∀ k : ℕ, ∀ x ∈ Set.Icc (blockDSeq g m K Ktop β (k + 1)) (K (2 * m + 1)),
      pbcMap g α x ∈ Set.Icc (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k) := by
    intro k x hx
    refine ⟨le_pbcMap_left_of_dich h hβ hα_Ioo (hcore (k + 1)).1 (hcore (k + 1)).2.1
      (hcore (k + 1)).2.2.2.2.2.2.2.2.2.2.1 hx, ?_⟩
    exact pbcMap_le_of_le_param hα.1 hα.2
      (lt_of_le_of_lt hx.2 (lt_of_lt_of_le hK13 (hcore k).2.2.2.1))
      ((hcore k).2.2.2.2.2.2.2.2.1 x hx)
  have hright : ∀ k : ℕ, ∀ x ∈ Set.Icc (K (2 * m + 3)) (blockCSeq g m K Ktop β k),
      pbcMap g α x ∈ Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k) := by
    intro k x hx
    refine ⟨le_pbcMap_of_le_param hα.1 hα.2
      (lt_of_le_of_lt (hcore k).2.1 (lt_of_lt_of_le hK13 hx.1))
      ((hcore k).2.2.2.2.2.2.2.2.2.1 x hx), ?_⟩
    exact pbcMap_le_right_of_dich h hβ hα_Ioo (hcore k).2.2.2.1
      (hcore k).2.2.2.2.2.2.2.2.2.2.2.1 (hcore k).2.2.2.2.2.2.2.2.2.2.2.2 hx
  have hmid := h.mapsTo_mid_Icc hα_Ioo
  have hmaps1 : ∀ k : ℕ, Set.MapsTo (pbcMap g α)
      (Set.Icc (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k))
      (Set.Icc (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k)) := by
    intro k x hx
    rcases le_or_gt x (K (2 * m + 1)) with hx1 | hx1
    · exact hleft k x ⟨hx.1, hx1⟩
    · rcases le_or_gt x (K (2 * m + 3)) with hx3 | hx3
      · have hm := hmid ⟨hx1.le, hx3⟩
        exact ⟨le_trans (hcore (k + 1)).2.1 hm.1, le_trans hm.2 (hcore k).2.2.2.1⟩
      · have hm := hright k x ⟨hx3.le, hx.2⟩
        exact ⟨le_trans (hcore k).2.2.1 hm.1, hm.2⟩
  have hmaps2 : ∀ k : ℕ, Set.MapsTo (pbcMap g α)
      (Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k))
      (Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k)) := by
    intro k
    cases k with
    | zero => simpa only [blockDSeq_zero, blockCSeq_zero] using hmid
    | succ k =>
      intro x hx
      rcases le_or_gt x (blockCSeq g m K Ktop β k) with hxk | hxk
      · have hm := hmaps1 k ⟨hx.1, hxk⟩
        exact ⟨hm.1, le_trans hm.2 (hcore k).2.2.2.2.2.1⟩
      · exact hright (k + 1) x ⟨le_trans (hcore k).2.2.2.1 hxk.le, hx.2⟩
  refine ⟨hmaps1, hmaps2, hright, ?_⟩
  have hcont : Continuous (pbcMap g α) := continuous_pbcMap h.toArbEquilibriaMap.continuous α
  have hsub_oo : Set.MapsTo (pbcMap g α)
      (Set.Ioo (blockDLim g m K Ktop β) (blockCLim g m K Ktop β))
      (Set.Icc (blockDLim g m K Ktop β) (blockCLim g m K Ktop β)) := by
    intro x hx
    rw [blockDLim_apply] at hx
    obtain ⟨k₁, hk₁⟩ := exists_lt_of_ciInf_lt hx.1
    rw [blockCLim_apply] at hx
    obtain ⟨k₂, hk₂⟩ := exists_lt_of_lt_ciSup hx.2
    set k := max k₁ k₂
    have hxk : x ∈ Set.Icc (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k) :=
      ⟨le_trans (hd_anti (le_max_left k₁ k₂)) hk₁.le,
        le_trans hk₂.le (hc_mono (le_max_right k₁ k₂))⟩
    have hm := hmaps2 k hxk
    have hd_bdd : BddBelow (Set.range (blockDSeq g m K Ktop β)) :=
      ⟨blockLowerKappa g m K β, by
        rintro _ ⟨j, rfl⟩; exact ((blockDCSeq_monotone_and_tendsto h β).2.2.2.2.1 j).1⟩
    have hc_bdd : BddAbove (Set.range (blockCSeq g m K Ktop β)) :=
      ⟨blockUpperKappa g m K Ktop β, by
        rintro _ ⟨j, rfl⟩; exact ((blockDCSeq_monotone_and_tendsto h β).2.2.2.2.2.1 j).2⟩
    exact ⟨le_trans (by rw [blockDLim_apply]; exact ciInf_le hd_bdd k) hm.1,
      le_trans hm.2 (by rw [blockCLim_apply]; exact le_ciSup hc_bdd k)⟩
  have hcl : IsClosed (pbcMap g α ⁻¹' Set.Icc (blockDLim g m K Ktop β) (blockCLim g m K Ktop β)) :=
    isClosed_Icc.preimage hcont
  have hd_lt_c : blockDLim g m K Ktop β < blockCLim g m K Ktop β :=
    lt_of_le_of_lt hdLim_mem.2 (lt_of_lt_of_le hK13 hcLim_mem.1)
  have hcl_sub := hcl.closure_subset_iff.mpr hsub_oo
  rwa [closure_Ioo hd_lt_c.ne] at hcl_sub

/-! ### 3. Finite-Stopping Stabilization vs. Period-Two Cycle Dichotomy -/

/-- Whenever $k \in \text{blockStopSet}$, the sequences $(d_n(\beta), c_n(\beta))$ stabilize at
$(\hat{d}(\beta), \hat{c}(\beta))$ for all $n \ge k + 1$. -/
theorem blockDCSeq_eq_of_mem_blockStopSet {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} {k : ℕ} (hk : k ∈ blockStopSet g m K Ktop β) :
    ∀ n ≥ k + 1, blockDSeq g m K Ktop β n = blockDLim g m K Ktop β ∧
      blockCSeq g m K Ktop β n = blockCLim g m K Ktop β := by
  obtain ⟨hmap, hlt3, hK01, hK13⟩ := block_base_facts h
  have hcore := blockDCSeq_core h β
  obtain ⟨hd_anti, hc_mono, _, _, hbd, hbc, _, _⟩ := blockDCSeq_monotone_and_tendsto h β
  obtain ⟨hk1, hstop⟩ := mem_blockStopSet.mp hk
  have hpair_eq : blockDCPair g m K Ktop β (k + 2) = blockDCPair g m K Ktop β (k + 1) := by
    rcases hstop with hd_eq | hc_eq
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
      have hp1 := blockDCPair_succ_succ_eq_of_dSeq_succ_eq (m := m) (K := K) (Ktop := Ktop)
        (β := β) hmap.continuous (k := j)
        (le_trans (hcore j).2.2.1 (hcore j).2.2.2.2.2.2.2.1) hd_eq.symm
      exact blockDCPair_const_of_eq hp1 (j + 1 + 2) (by omega) |>.trans
        (blockDCPair_const_of_eq hp1 (j + 1 + 1) (by omega)).symm
    · have hK0ck : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
        rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
        exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore k).2.2.2.1
      exact blockDCPair_succ_succ_eq_of_cSeq_eq hmap.continuous (hcore k).1 hK0ck
        (hcore k).2.2.2.2.2.2.1 hc_eq.symm
  have hconst := blockDCPair_const_of_eq hpair_eq
  have hd_const : ∀ n ≥ k + 1, blockDSeq g m K Ktop β n = blockDSeq g m K Ktop β (k + 1) :=
    fun n hn ↦ by rw [blockDSeq_apply, blockDSeq_apply]; exact congrArg Prod.fst (hconst n hn)
  have hc_const : ∀ n ≥ k + 1, blockCSeq g m K Ktop β n = blockCSeq g m K Ktop β (k + 1) :=
    fun n hn ↦ by rw [blockCSeq_apply, blockCSeq_apply]; exact congrArg Prod.snd (hconst n hn)
  have hd_bdd : BddBelow (Set.range (blockDSeq g m K Ktop β)) :=
    ⟨blockLowerKappa g m K β, by rintro _ ⟨j, rfl⟩; exact (hbd j).1⟩
  have hc_bdd : BddAbove (Set.range (blockCSeq g m K Ktop β)) :=
    ⟨blockUpperKappa g m K Ktop β, by rintro _ ⟨j, rfl⟩; exact (hbc j).2⟩
  have hd_lim_eq : blockDSeq g m K Ktop β (k + 1) = blockDLim g m K Ktop β := by
    rw [blockDLim_apply]
    refine le_antisymm (le_ciInf fun n ↦ ?_) (ciInf_le hd_bdd (k + 1))
    rcases le_or_gt (k + 1) n with hn | hn
    · exact (hd_const n hn).ge
    · exact hd_anti hn.le
  have hc_lim_eq : blockCSeq g m K Ktop β (k + 1) = blockCLim g m K Ktop β := by
    rw [blockCLim_apply]
    refine le_antisymm (le_ciSup hc_bdd (k + 1)) (ciSup_le fun n ↦ ?_)
    rcases le_or_gt (k + 1) n with hn | hn
    · exact (hc_const n hn).le
    · exact hc_mono hn.le
  exact fun n hn ↦ ⟨(hd_const n hn).trans hd_lim_eq, (hc_const n hn).trans hc_lim_eq⟩

/-- When $k_0(\beta) = k_0 < \top$, $k_0 \in \text{blockStopSet}$ and
$(d_n(\beta), c_n(\beta)) = (\hat{d}(\beta), \hat{c}(\beta))$ for all $n \ge k_0 + 1$. -/
theorem blockDCSeq_eq_lim_of_blockKZero_eq_coe {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {β : ℝ} {k₀ : ℕ}
    (hk₀ : blockKZero g m K Ktop β = (k₀ : ℕ∞)) :
    k₀ ∈ blockStopSet g m K Ktop β ∧
    ∀ n ≥ k₀ + 1, blockDSeq g m K Ktop β n = blockDLim g m K Ktop β ∧
      blockCSeq g m K Ktop β n = blockCLim g m K Ktop β := by
  have hne : ((Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [blockKZero_apply, hemp, sInf_empty] at hk₀
    exact ENat.natCast_ne_top k₀ hk₀.symm
  obtain ⟨j, hj, hj_eq⟩ := (hk₀ ▸ blockKZero_apply g m K Ktop β ▸ csInf_mem hne :
    (k₀ : ℕ∞) ∈ (Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β)
  have hjk : j = k₀ := Nat.cast_injective hj_eq
  subst hjk
  exact ⟨hj, blockDCSeq_eq_of_mem_blockStopSet h hj⟩

/-- Stopping characterization for `blockKZero`: when $k_0(\beta) = \top$, both `blockDSeq` and
`blockCSeq` move strictly at every step and $\{\hat{d}(\beta), \hat{c}(\beta)\}$ is a genuine
period-$2$ cycle of `pbcMap g β` with minimal period $2$. -/
theorem isPeriodicPt_two_of_blockKZero_eq_top {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (htop : blockKZero g m K Ktop β = ⊤) :
    (∀ k : ℕ, blockDSeq g m K Ktop β (k + 1) < blockDSeq g m K Ktop β k ∧
      blockCSeq g m K Ktop β k < blockCSeq g m K Ktop β (k + 1) ∧
      pbcMap g β (blockDSeq g m K Ktop β (k + 1)) = blockCSeq g m K Ktop β k ∧
      pbcMap g β (blockCSeq g m K Ktop β (k + 1)) = blockDSeq g m K Ktop β (k + 1)) ∧
    pbcMap g β (blockDLim g m K Ktop β) = blockCLim g m K Ktop β ∧
    pbcMap g β (blockCLim g m K Ktop β) = blockDLim g m K Ktop β ∧
    blockDLim g m K Ktop β < blockCLim g m K Ktop β ∧
    Function.IsPeriodicPt (pbcMap g β) 2 (blockDLim g m K Ktop β) ∧
    Function.minimalPeriod (pbcMap g β) (blockDLim g m K Ktop β) = 2 := by
  obtain ⟨hmap, hlt3, hK01, hK13⟩ := block_base_facts h
  have hcore := blockDCSeq_core h β
  have hemp : blockStopSet g m K Ktop β = ∅ := by
    ext k; simp only [Set.mem_empty_iff_false, iff_false]
    intro hk
    have hle : blockKZero g m K Ktop β ≤ (k : ℕ∞) := by
      rw [blockKZero_apply]
      exact csInf_le (OrderBot.bddBelow _) ⟨k, hk, rfl⟩
    rw [htop] at hle
    exact ENat.natCast_ne_top k (top_unique hle)
  have hno_stop : ∀ k : ℕ, 1 ≤ k →
      blockDSeq g m K Ktop β (k + 1) < blockDSeq g m K Ktop β k ∧
      blockCSeq g m K Ktop β k < blockCSeq g m K Ktop β (k + 1) := by
    intro k hk1
    have hnot : k ∉ blockStopSet g m K Ktop β := hemp.symm ▸ Set.notMem_empty k
    rw [mem_blockStopSet] at hnot; push Not at hnot
    obtain ⟨hd_ne, hc_ne⟩ := hnot hk1
    exact ⟨lt_of_le_of_ne (hcore k).2.2.1 (Ne.symm hd_ne),
      lt_of_le_of_ne (hcore k).2.2.2.2.2.1 hc_ne⟩
  have hstep_d : ∀ k : ℕ,
      blockDSeq g m K Ktop β (k + 1) < blockDSeq g m K Ktop β k ∧
      pbcMap g β (blockDSeq g m K Ktop β (k + 1)) = blockCSeq g m K Ktop β k := by
    intro k
    have hK0c : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
      exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore k).2.2.2.1
    have hspec := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k) (hcore k).1 hK0c (hcore k).2.2.2.2.2.2.1
    rcases hspec.2.2.2 with ⟨hall, heq⟩ | ⟨_, hval⟩
    · exfalso
      have hall1 : ∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β (k + 1)),
          pbcMap g β y ≤ blockCSeq g m K Ktop β (k + 1) := fun y hy ↦
        le_trans (hall y (heq ▸ hy)) (hcore k).2.2.2.2.2.1
      have hd2 : blockDSeq g m K Ktop β (k + 2) = blockDSeq g m K Ktop β (k + 1) := by
        rw [blockDSeq_succ]; split_ifs; rfl
      exact (hno_stop (k + 1) (by omega)).1.ne hd2
    · refine ⟨?_, hval⟩
      cases k with
      | zero =>
        refine lt_of_le_of_ne (hcore 0).2.2.1 fun heq ↦ ?_
        rw [heq, blockDSeq_zero, blockCSeq_zero,
          pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))] at hval
        exact hK13.ne hval
      | succ k => exact (hno_stop (k + 1) (by omega)).1
  have hstep_c : ∀ k : ℕ,
      blockCSeq g m K Ktop β k < blockCSeq g m K Ktop β (k + 1) ∧
      pbcMap g β (blockCSeq g m K Ktop β (k + 1)) = blockDSeq g m K Ktop β (k + 1) := by
    intro k
    have hspec := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k) (le_trans (hcore k).2.2.1 (hcore k).2.2.2.2.2.2.2.1)
    rcases hspec.2.2 with ⟨_, heq⟩ | ⟨_, _, hval⟩
    · exfalso
      have hK0ck : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
        rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
        exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore k).2.2.2.1
      have hp := blockDCPair_succ_succ_eq_of_cSeq_eq hmap.continuous (hcore k).1 hK0ck
        (hcore k).2.2.2.2.2.2.1 heq
      have hd2 : blockDSeq g m K Ktop β (k + 2) = blockDSeq g m K Ktop β (k + 1) := by
        rw [blockDSeq_apply, blockDSeq_apply]; exact congrArg Prod.fst hp
      exact (hno_stop (k + 1) (by omega)).1.ne hd2
    · refine ⟨?_, hval⟩
      cases k with
      | zero =>
        refine lt_of_le_of_ne (hcore 0).2.2.2.2.2.1 fun heq ↦ ?_
        rw [← heq, blockCSeq_zero, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)] at hval
        exact (lt_of_le_of_lt (hcore 1).2.1 hK13).ne hval.symm
      | succ k => exact (hno_stop (k + 1) (by omega)).2
  obtain ⟨_, _, hd_lim, hc_lim, _, _, hdLim_mem, hcLim_mem⟩ := blockDCSeq_monotone_and_tendsto h β
  have hd_shift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hd_lim
  have hc_shift := (Filter.tendsto_add_atTop_iff_nat 1).mpr hc_lim
  have hcont := continuous_pbcMap hmap.continuous β
  have hGd : pbcMap g β (blockDLim g m K Ktop β) = blockCLim g m K Ktop β :=
    tendsto_nhds_unique ((hcont.tendsto _).comp hd_shift)
      (by simpa only [Function.comp_def, fun k ↦ (hstep_d k).2] using hc_lim)
  have hGc : pbcMap g β (blockCLim g m K Ktop β) = blockDLim g m K Ktop β :=
    tendsto_nhds_unique ((hcont.tendsto _).comp hc_shift)
      (by simpa only [Function.comp_def, fun k ↦ (hstep_c k).2] using hd_shift)
  have hlt_lim : blockDLim g m K Ktop β < blockCLim g m K Ktop β :=
    lt_of_le_of_lt hdLim_mem.2 (lt_of_lt_of_le hK13 hcLim_mem.1)
  have hper2 : Function.IsPeriodicPt (pbcMap g β) 2 (blockDLim g m K Ktop β) := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply',
      Function.iterate_one, hGd, hGc]
  have hmin : Function.minimalPeriod (pbcMap g β) (blockDLim g m K Ktop β) = 2 := by
    have hdvd := hper2.minimalPeriod_dvd
    have hpos := hper2.minimalPeriod_pos (by omega)
    have hle := Nat.le_of_dvd (by omega) hdvd
    rcases (show Function.minimalPeriod (pbcMap g β) (blockDLim g m K Ktop β) = 1 ∨
        Function.minimalPeriod (pbcMap g β) (blockDLim g m K Ktop β) = 2 by omega) with h1 | h2
    · have hp1 : Function.IsPeriodicPt (pbcMap g β) 1 (blockDLim g m K Ktop β) :=
        h1 ▸ Function.isPeriodicPt_minimalPeriod (pbcMap g β) (blockDLim g m K Ktop β)
      rw [Function.IsPeriodicPt, Function.iterate_one] at hp1
      exact absurd (hGd.symm.trans hp1.eq) hlt_lim.ne'
    · exact h2
  exact ⟨fun k ↦ ⟨(hstep_d k).1, (hstep_c k).1, (hstep_d k).2, (hstep_c k).2⟩,
    hGd, hGc, hlt_lim, hper2, hmin⟩

/-! ### 4. Parameter Monotonicity and Threshold `blockBetaOne` Sharpness -/

/-- Strict parameter monotonicity prior to stopping: if $\beta_2 < \beta_1 < 1$ and
$k_0(\beta_1) = \top$, then $d_{k+1}(\beta_1) < d_{k+1}(\beta_2)$ and
$c_{k+1}(\beta_2) < c_{k+1}(\beta_1)$ for every $k \in \mathbb{N}$ (hence
$\hat{d}(\beta_1) \le \hat{d}(\beta_2)$ and $\hat{c}(\beta_2) \le \hat{c}(\beta_1)$). -/
theorem blockDCSeq_strict_param_of_kZero_eq_top {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β₁ β₂ : ℝ} (hβ₂₁ : β₂ < β₁) (hβ₁ : β₁ < 1) (htop : blockKZero g m K Ktop β₁ = ⊤) :
    (∀ k : ℕ, blockDSeq g m K Ktop β₁ (k + 1) < blockDSeq g m K Ktop β₂ (k + 1) ∧
      blockCSeq g m K Ktop β₂ (k + 1) < blockCSeq g m K Ktop β₁ (k + 1)) ∧
    blockDLim g m K Ktop β₁ ≤ blockDLim g m K Ktop β₂ ∧
    blockCLim g m K Ktop β₂ ≤ blockCLim g m K Ktop β₁ := by
  have hc1 := blockDCSeq_core h β₁
  have hc2 := blockDCSeq_core h β₂
  have hact := (isPeriodicPt_two_of_blockKZero_eq_top h htop).1
  have hK13 : K (2 * m + 1) < K (2 * m + 3) :=
    h.toArbEquilibriaMap.lt_of_lt (by have := h.two_m_add_three_lt; omega) h.two_m_add_three_lt
  have hseq : ∀ k : ℕ, blockDSeq g m K Ktop β₁ (k + 1) < blockDSeq g m K Ktop β₂ (k + 1) ∧
      blockCSeq g m K Ktop β₂ (k + 1) < blockCSeq g m K Ktop β₁ (k + 1) := by
    have hstep : ∀ k : ℕ,
        blockDSeq g m K Ktop β₁ k ≤ blockDSeq g m K Ktop β₂ k →
        blockCSeq g m K Ktop β₂ k ≤ blockCSeq g m K Ktop β₁ k →
        blockDSeq g m K Ktop β₁ (k + 1) < blockDSeq g m K Ktop β₂ (k + 1) ∧
        blockCSeq g m K Ktop β₂ (k + 1) < blockCSeq g m K Ktop β₁ (k + 1) := by
      intro k _ _
      obtain ⟨_, _, hGd1, hGc1⟩ := hact k
      have hd_next : blockDSeq g m K Ktop β₁ (k + 1) < blockDSeq g m K Ktop β₂ (k + 1) := by
        by_contra hge; push Not at hge
        have hval2 : pbcMap g β₂ (blockDSeq g m K Ktop β₁ (k + 1)) ≤ blockCSeq g m K Ktop β₂ k :=
          (hc2 k).2.2.2.2.2.2.2.2.1 _ ⟨hge, (hc1 (k + 1)).2.1⟩
        have hlt1 : pbcMap g β₁ (blockDSeq g m K Ktop β₁ (k + 1)) < blockCSeq g m K Ktop β₂ k :=
          pbcMap_lt_of_lt_param hβ₂₁ hβ₁
            (lt_of_le_of_lt (hc1 (k + 1)).2.1 (lt_of_lt_of_le hK13 (hc2 k).2.2.2.1)) hval2
        linarith
      refine ⟨hd_next, ?_⟩
      by_contra hle; push Not at hle
      have hval2 : blockDSeq g m K Ktop β₂ (k + 1) ≤
          pbcMap g β₂ (blockCSeq g m K Ktop β₁ (k + 1)) :=
        (hc2 (k + 1)).2.2.2.2.2.2.2.2.2.1 _ ⟨(hc1 (k + 1)).2.2.2.1, hle⟩
      have hgt1 : blockDSeq g m K Ktop β₂ (k + 1) <
          pbcMap g β₁ (blockCSeq g m K Ktop β₁ (k + 1)) :=
        lt_pbcMap_of_lt_param hβ₂₁ hβ₁
          (lt_of_le_of_lt (hc2 (k + 1)).2.1 (lt_of_lt_of_le hK13 (hc1 (k + 1)).2.2.2.1)) hval2
      linarith
    intro k; induction k with
    | zero => exact hstep 0 (by simp) (by simp)
    | succ k ih => exact hstep (k + 1) ih.1.le ih.2.le
  obtain ⟨_, _, _, _, hbd1, hbc1, _, _⟩ := blockDCSeq_monotone_and_tendsto h β₁
  have hd_bdd1 : BddBelow (Set.range (blockDSeq g m K Ktop β₁)) :=
    ⟨blockLowerKappa g m K β₁, by rintro _ ⟨j, rfl⟩; exact (hbd1 j).1⟩
  have hc_bdd1 : BddAbove (Set.range (blockCSeq g m K Ktop β₁)) :=
    ⟨blockUpperKappa g m K Ktop β₁, by rintro _ ⟨j, rfl⟩; exact (hbc1 j).2⟩
  refine ⟨hseq, ?_, ?_⟩
  · rw [blockDLim_apply, blockDLim_apply]
    refine le_ciInf fun k ↦ le_trans (ciInf_le hd_bdd1 k) ?_
    cases k with
    | zero => simp
    | succ k => exact (hseq k).1.le
  · rw [blockCLim_apply, blockCLim_apply]
    refine ciSup_le fun k ↦ le_trans ?_ (le_ciSup hc_bdd1 k)
    cases k with
    | zero => simp
    | succ k => exact (hseq k).2.le

private def blockStopPred (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (β : ℝ) (n : ℕ) : Prop :=
  if n % 2 = 0 then
    ∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β (n / 2)),
      pbcMap g β y ≤ blockCSeq g m K Ktop β (n / 2)
  else
    ∀ y ∈ upperIco (blockCSeq g m K Ktop β (n / 2)) (blockUpperCap g m K Ktop),
      blockDSeq g m K Ktop β (n / 2 + 1) ≤ pbcMap g β y

private lemma exists_blockStopPred_of_kZero_lt_top {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (hfin : blockKZero g m K Ktop β < ⊤) :
    ∃ n : ℕ, blockStopPred g m K Ktop β n := by
  obtain ⟨hmap, hlt3, hK01, hK13⟩ := block_base_facts h
  have hcore := blockDCSeq_core h β
  have hne : ((Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [blockKZero_apply, hemp, sInf_empty] at hfin; exact lt_irrefl ⊤ hfin
  obtain ⟨_, ⟨k₀, hk₀, rfl⟩⟩ := hne
  have hk₀_ex : ∃ k : ℕ,
      blockDSeq g m K Ktop β (k + 1) = blockDSeq g m K Ktop β k ∨
      blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k := by
    obtain ⟨_, hst⟩ := mem_blockStopSet.mp hk₀
    exact ⟨k₀, hst.imp Eq.symm Eq.symm⟩
  classical
  set k := Nat.find hk₀_ex
  have hk_spec : blockDSeq g m K Ktop β (k + 1) = blockDSeq g m K Ktop β k ∨
      blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k := Nat.find_spec hk₀_ex
  have hk_min : ∀ j < k,
      blockDSeq g m K Ktop β (j + 1) < blockDSeq g m K Ktop β j ∧
      blockCSeq g m K Ktop β j < blockCSeq g m K Ktop β (j + 1) := by
    intro j hj
    have hnot := Nat.find_min hk₀_ex hj
    push Not at hnot
    exact ⟨lt_of_le_of_ne (hcore j).2.2.1 hnot.1,
      lt_of_le_of_ne (hcore j).2.2.2.2.2.1 (Ne.symm hnot.2)⟩
  by_cases hd_eq : blockDSeq g m K Ktop β (k + 1) = blockDSeq g m K Ktop β k
  · refine ⟨2 * k, ?_⟩
    dsimp [blockStopPred]
    simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * k / 2 = k by omega]
    have hK0c : pbcMap g β (K 0) < blockCSeq g m K Ktop β k := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
      exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore k).2.2.2.1
    have hspec := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k) (hcore k).1 hK0c (hcore k).2.2.2.2.2.2.1
    rcases hspec.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
    · exact hall
    · exfalso
      have hval' : pbcMap g β (blockDSeq g m K Ktop β k) = blockCSeq g m K Ktop β k :=
        hd_eq ▸ hval
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0, blockDSeq_zero, blockCSeq_zero,
          pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))] at hval'
        exact hK13.ne hval'
      · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        have hcj_lt := (hk_min j (by omega)).2
        rw [← hj_eq] at hcj_lt
        have hle := (hcore j).2.2.2.2.2.2.2.2.1 (blockDSeq g m K Ktop β k)
          ⟨by rw [hj_eq], (hcore k).2.1⟩
        linarith
  · have hc_eq : blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k :=
      hk_spec.resolve_left hd_eq
    refine ⟨2 * k + 1, ?_⟩
    dsimp [blockStopPred]
    simp only [show (2 * k + 1) % 2 ≠ 0 by omega, ↓reduceIte, show (2 * k + 1) / 2 = k by omega]
    have hspec := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := k) (le_trans (hcore k).2.2.1 (hcore k).2.2.2.2.2.2.2.1)
    rcases hspec.2.2 with ⟨hall, _⟩ | ⟨_, _, hval⟩
    · exact hall
    · exfalso
      rw [hc_eq] at hval
      have hd_lt : blockDSeq g m K Ktop β (k + 1) < blockDSeq g m K Ktop β k :=
        lt_of_le_of_ne (hcore k).2.2.1 hd_eq
      exact not_lt_of_ge (hval ▸ (hcore k).2.2.2.2.2.2.2.1) hd_lt

/-- Upward persistence of finite stopping: if $k_0(\beta) < \top$, then $k_0(\gamma) < \top$ for
every $\gamma \in (\beta, 1)$. -/
theorem blockStop_implies_all_gt_kZero_lt_top {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (hfin : blockKZero g m K Ktop β < ⊤) :
    ∀ γ ∈ Set.Ioo β 1, blockKZero g m K Ktop γ < ⊤ := by
  obtain ⟨hmap, _, _, hK13⟩ := block_base_facts h
  have hcore := blockDCSeq_core h β
  obtain ⟨n, hn⟩ := exists_blockStopPred_of_kZero_lt_top h hfin
  set k := n / 2
  intro γ hγ
  by_contra hnot
  have htop_γ : blockKZero g m K Ktop γ = ⊤ := top_unique (not_lt.mp hnot)
  obtain ⟨hstrict, _, _⟩ := blockDCSeq_strict_param_of_kZero_eq_top h hγ.1 hγ.2 htop_γ
  have hact_γ := (isPeriodicPt_two_of_blockKZero_eq_top h htop_γ).1
  by_cases heven : n % 2 = 0
  · have hall_d : ∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β k),
        pbcMap g β y ≤ blockCSeq g m K Ktop β k := by
      simpa [blockStopPred, heven] using hn
    have hd_le : blockDSeq g m K Ktop γ (k + 1) ≤ blockDSeq g m K Ktop β k :=
      le_trans (hstrict k).1.le (hcore k).2.2.1
    have hval_β : pbcMap g β (blockDSeq g m K Ktop γ (k + 1)) ≤ blockCSeq g m K Ktop β k :=
      hall_d _ ⟨(blockDCSeq_core h γ (k + 1)).1.le, hd_le⟩
    have hval_γ : pbcMap g γ (blockDSeq g m K Ktop γ (k + 1)) < blockCSeq g m K Ktop β k :=
      pbcMap_lt_of_lt_param hγ.1 hγ.2
        (lt_of_le_of_lt (blockDCSeq_core h γ (k + 1)).2.1
          (lt_of_lt_of_le hK13 (hcore k).2.2.2.1)) hval_β
    have hc_le : blockCSeq g m K Ktop β k ≤ blockCSeq g m K Ktop γ k := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0]; simp
      · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hj_eq]; exact (hstrict j).2.le
    linarith [(hact_γ k).2.2.1]
  · have hall_c : ∀ y ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop),
        blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y := by
      simpa [blockStopPred, heven] using hn
    have hspec_γ := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := γ)
      hmap.continuous (k := k) (le_trans (blockDCSeq_core h γ k).2.2.1
        (blockDCSeq_core h γ k).2.2.2.2.2.2.2.1)
    have hc_lt_u : blockCSeq g m K Ktop γ (k + 1) < blockUpperCapReal g m K Ktop := by
      rcases hspec_γ.2.2 with ⟨_, heq⟩ | ⟨_, hltu, _⟩
      · exact absurd heq (hact_γ k).2.1.ne'
      · exact hltu
    have hc_ge : blockCSeq g m K Ktop β k ≤ blockCSeq g m K Ktop γ (k + 1) :=
      le_trans (hcore k).2.2.2.2.2.1 (hstrict k).2.le
    have hmem_u : blockCSeq g m K Ktop γ (k + 1) ∈
        upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop) := by
      rw [← coe_blockUpperCapReal, upperIco_coe]; exact ⟨hc_ge, hc_lt_u⟩
    have hval_β := hall_c _ hmem_u
    have hval_γ : blockDSeq g m K Ktop β (k + 1) <
        pbcMap g γ (blockCSeq g m K Ktop γ (k + 1)) :=
      lt_pbcMap_of_lt_param hγ.1 hγ.2
        (lt_of_le_of_lt (hcore (k + 1)).2.1
          (lt_of_lt_of_le hK13 (blockDCSeq_core h γ (k + 1)).2.2.2.1)) hval_β
    linarith [(hact_γ k).2.2.2, (hstrict k).1]

private lemma mem_blockBetaOneSet_of_gt_beta_close_to_one {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    ∃ β₁ ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1,
      ∀ β ∈ Set.Ioo β₁ 1, β ∈ blockBetaOneSet g m r K Ktop Lminus Lplus := by
  obtain ⟨_, _, _, hK13⟩ := block_base_facts h
  have hβ0 := h.blockBetaZero_mem_Ioo
  obtain ⟨hKm, hgmax⟩ := blockGMax_bounds h
  set M := max (blockGMax g m K - K 0) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set ε := (K (2 * m + 3) - K (2 * m + 1)) / (2 * M)
  have hε_pos : 0 < ε := div_pos (sub_pos.mpr hK13) (by linarith)
  set η := min ε ((1 - blockBetaZero g m r K Ktop Lminus Lplus) / 2)
  have hη_pos : 0 < η := lt_min hε_pos (by linarith [hβ0.2])
  set β₁ := max (blockBetaZero g m r K Ktop Lminus Lplus) (1 - η)
  have hβ₁_lt : β₁ < 1 := max_lt hβ0.2 (by linarith)
  have hβ₁_ge : blockBetaZero g m r K Ktop Lminus Lplus ≤ β₁ := le_max_left _ _
  refine ⟨(β₁ + 1) / 2, ⟨by linarith, by linarith⟩, fun β hβ ↦ ?_⟩
  have hβ_Ioo : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨by linarith [hβ.1], hβ.2⟩
  have h1β_lt : 1 - β < ε := by
    have hle : 1 - η ≤ β₁ := le_max_right _ _
    linarith [min_le_left ε ((1 - blockBetaZero g m r K Ktop Lminus Lplus) / 2), hβ.1]
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  refine mem_blockBetaOneSet.mpr ⟨hβ_Ioo, Or.inl ?_⟩
  obtain ⟨hκ_mem, hκ_val⟩ := blockLowerKappa_spec h β
  rw [← hκ_val]
  have hcLim_ge : K (2 * m + 3) ≤ blockCLim g m K Ktop β :=
    (blockDCSeq_monotone_and_tendsto h β).2.2.2.2.2.2.2.1
  have hdiff_le : g (blockLowerKappa g m K β) - blockLowerKappa g m K β ≤ M := by
    have h1 := hgmax _ hκ_mem
    linarith [hκ_mem.1, le_max_left (blockGMax g m K - K 0) 1]
  have hstep : pbcMap g β (blockLowerKappa g m K β) ≤ K (2 * m + 1) + (1 - β) * M := by
    have hid := pbcMap_sub_self g β (blockLowerKappa g m K β)
    have hmul : (1 - β) * (g (blockLowerKappa g m K β) - blockLowerKappa g m K β) ≤ (1 - β) * M :=
      mul_le_mul_of_nonneg_left hdiff_le h1β_pos.le
    linarith [hκ_mem.2]
  have hlt_mid : (1 - β) * M < (K (2 * m + 3) - K (2 * m + 1)) / 2 := by
    calc (1 - β) * M < ε * M := mul_lt_mul_of_pos_right h1β_lt hM_pos
      _ = (K (2 * m + 3) - K (2 * m + 1)) / 2 := by dsimp [ε]; field_simp [hM_pos.ne']
  linarith

/-- Membership in `blockBetaOneSet` implies $k_0(\beta) < \top$. -/
lemma blockKZero_lt_top_of_mem_blockBetaOneSet {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {γ : ℝ}
    (hγ_mem : γ ∈ blockBetaOneSet g m r K Ktop Lminus Lplus) :
    blockKZero g m K Ktop γ < ⊤ := by
  by_contra hnot
  have htop : blockKZero g m K Ktop γ = ⊤ := top_unique (not_lt.mp hnot)
  obtain ⟨_, hGd, hGc, _, _, _⟩ := isPeriodicPt_two_of_blockKZero_eq_top h htop
  obtain ⟨_, _, _, _, _, _, hdLim_mem, hcLim_mem⟩ := blockDCSeq_monotone_and_tendsto h γ
  have hd_Icc : blockDLim g m K Ktop γ ∈ Set.Icc (K 0) (K (2 * m + 1)) :=
    ⟨le_trans (blockLowerKappa_spec h γ).1.1 hdLim_mem.1, hdLim_mem.2⟩
  rcases (mem_blockBetaOneSet.mp hγ_mem).2 with hsup_lt | ⟨hcap, hinf_gt⟩
  · have hle : pbcMap g γ (blockDLim g m K Ktop γ) ≤
        sSup (pbcMap g γ '' Set.Icc (K 0) (K (2 * m + 1))) :=
      le_csSup (isCompact_Icc.image (continuous_pbcMap h.toArbEquilibriaMap.continuous γ)).bddAbove
        ⟨_, hd_Icc, rfl⟩
    linarith
  · have hinf_eq : pbcMap g γ (blockUpperKappa g m K Ktop γ) =
        sInf (pbcMap g γ '' upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)) :=
      pbcMap_blockUpperKappa_eq_sInf_upperIoo h hcap γ
    have hc_Icc : blockCLim g m K Ktop γ ∈
        Set.Icc (K (2 * m + 3)) (max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)) :=
      ⟨hcLim_mem.1, le_trans hcLim_mem.2 (blockUpperKappa_spec h γ).1.2⟩
    have hge' : pbcMap g γ (blockUpperKappa g m K Ktop γ) ≤
        pbcMap g γ (blockCLim g m K Ktop γ) := by
      rw [(blockUpperKappa_spec h γ).2]
      exact csInf_le (isCompact_Icc.image
        (continuous_pbcMap h.toArbEquilibriaMap.continuous γ)).bddBelow ⟨_, hc_Icc, rfl⟩
    linarith

/-- Well-definedness of `blockBetaOne`: $\beta_0 \le \beta_1 < 1$, and for every
$\beta \in (\beta_1, 1)$ we have $k_0(\beta) < \top$. -/
theorem blockBetaOne_bounds {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    (blockBetaOneSet g m r K Ktop Lminus Lplus).Nonempty ∧
    blockBetaZero g m r K Ktop Lminus Lplus ≤ blockBetaOne g m r K Ktop Lminus Lplus ∧
    blockBetaOne g m r K Ktop Lminus Lplus < 1 ∧
    (∀ β ∈ Set.Ioo (blockBetaOne g m r K Ktop Lminus Lplus) 1,
      blockKZero g m K Ktop β < ⊤) := by
  obtain ⟨β₁, hβ₁_Ioo, hβ₁_mem⟩ := mem_blockBetaOneSet_of_gt_beta_close_to_one h
  set β₂ := (β₁ + 1) / 2
  have hβ₂_mem : β₂ ∈ blockBetaOneSet g m r K Ktop Lminus Lplus :=
    hβ₁_mem β₂ ⟨by dsimp [β₂]; linarith [hβ₁_Ioo.2], by dsimp [β₂]; linarith [hβ₁_Ioo.2]⟩
  have hne : (blockBetaOneSet g m r K Ktop Lminus Lplus).Nonempty := ⟨β₂, hβ₂_mem⟩
  have hbdd : BddBelow (blockBetaOneSet g m r K Ktop Lminus Lplus) :=
    ⟨blockBetaZero g m r K Ktop Lminus Lplus, fun β hβ ↦ (mem_blockBetaOneSet.mp hβ).1.1.le⟩
  have hge : blockBetaZero g m r K Ktop Lminus Lplus ≤ blockBetaOne g m r K Ktop Lminus Lplus := by
    rw [blockBetaOne_def]; exact le_csInf hne fun β hβ ↦ (mem_blockBetaOneSet.mp hβ).1.1.le
  have hlt : blockBetaOne g m r K Ktop Lminus Lplus < 1 := by
    rw [blockBetaOne_def]
    exact lt_of_le_of_lt (csInf_le hbdd hβ₂_mem) (by dsimp [β₂]; linarith [hβ₁_Ioo.2])
  refine ⟨hne, hge, hlt, fun β hβ ↦ ?_⟩
  have hlt_inf : sInf (blockBetaOneSet g m r K Ktop Lminus Lplus) < β := by
    rw [← blockBetaOne_def]; exact hβ.1
  obtain ⟨γ, hγ_mem, hγ_lt⟩ := exists_lt_of_csInf_lt hne hlt_inf
  exact blockStop_implies_all_gt_kZero_lt_top h
    (blockKZero_lt_top_of_mem_blockBetaOneSet h hγ_mem) β ⟨hγ_lt, hβ.2⟩

private lemma active_of_forall_not_blockStopPred {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} {n : ℕ} (hnot : ∀ t < n, ¬ blockStopPred g m K Ktop β t) :
    (∀ j : ℕ, 2 * j < n →
      blockDSeq g m K Ktop β (j + 1) < blockDSeq g m K Ktop β j ∧
      pbcMap g β (blockDSeq g m K Ktop β (j + 1)) = blockCSeq g m K Ktop β j) ∧
    (∀ j : ℕ, 2 * j + 1 < n →
      blockCSeq g m K Ktop β j < blockCSeq g m K Ktop β (j + 1) ∧
      blockCSeq g m K Ktop β (j + 1) < blockUpperCapReal g m K Ktop ∧
      pbcMap g β (blockCSeq g m K Ktop β (j + 1)) = blockDSeq g m K Ktop β (j + 1)) := by
  obtain ⟨hmap, hlt3, hK01, hK13⟩ := block_base_facts h
  have hcore := blockDCSeq_core h β
  have hmain : ∀ j : ℕ,
      (2 * j < n →
        blockDSeq g m K Ktop β (j + 1) < blockDSeq g m K Ktop β j ∧
        pbcMap g β (blockDSeq g m K Ktop β (j + 1)) = blockCSeq g m K Ktop β j) ∧
      (2 * j + 1 < n →
        blockCSeq g m K Ktop β j < blockCSeq g m K Ktop β (j + 1) ∧
        blockCSeq g m K Ktop β (j + 1) < blockUpperCapReal g m K Ktop ∧
        pbcMap g β (blockCSeq g m K Ktop β (j + 1)) = blockDSeq g m K Ktop β (j + 1)) := by
    intro j; induction j with
    | zero =>
      have hd0 : 2 * 0 < n →
          blockDSeq g m K Ktop β 1 < blockDSeq g m K Ktop β 0 ∧
          pbcMap g β (blockDSeq g m K Ktop β 1) = blockCSeq g m K Ktop β 0 := by
        intro hlt
        have hK0c : pbcMap g β (K 0) < blockCSeq g m K Ktop β 0 := by
          rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
          exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore 0).2.2.2.1
        have hsd := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
          hmap.continuous (k := 0) (hcore 0).1 hK0c (hcore 0).2.2.2.2.2.2.1
        rcases hsd.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
        · exact absurd (by simpa [blockStopPred] using hall) (hnot 0 hlt)
        · refine ⟨lt_of_le_of_ne (hcore 0).2.2.1 fun heq ↦ ?_, hval⟩
          rw [heq, blockDSeq_zero, blockCSeq_zero,
            pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))] at hval
          exact hK13.ne hval
      refine ⟨hd0, fun hlt ↦ ?_⟩
      obtain ⟨hd_lt, _⟩ := hd0 (by omega)
      have hsc := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
        hmap.continuous (k := 0) (le_trans (hcore 0).2.2.1 (hcore 0).2.2.2.2.2.2.2.1)
      rcases hsc.2.2 with ⟨hall, _⟩ | ⟨_, hltu, hval⟩
      · exact absurd (by simpa [blockStopPred] using hall) (hnot 1 hlt)
      · refine ⟨lt_of_le_of_ne (hcore 0).2.2.2.2.2.1 fun heq ↦ ?_, hltu, hval⟩
        rw [← heq] at hval
        exact not_lt_of_ge (hval ▸ (hcore 0).2.2.2.2.2.2.2.1) hd_lt
    | succ j ih =>
      obtain ⟨_, hc_prev⟩ := ih
      have hd_cur : 2 * (j + 1) < n →
          blockDSeq g m K Ktop β (j + 2) < blockDSeq g m K Ktop β (j + 1) ∧
          pbcMap g β (blockDSeq g m K Ktop β (j + 2)) = blockCSeq g m K Ktop β (j + 1) := by
        intro hlt
        obtain ⟨hc_lt_prev, _, _⟩ := hc_prev (by omega)
        have hK0c : pbcMap g β (K 0) < blockCSeq g m K Ktop β (j + 1) := by
          rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
          exact lt_of_lt_of_le (lt_trans hK01 hK13) (hcore (j + 1)).2.2.2.1
        have hsd := blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
          hmap.continuous (k := j + 1) (hcore (j + 1)).1 hK0c (hcore (j + 1)).2.2.2.2.2.2.1
        rcases hsd.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
        · refine absurd ?_ (hnot (2 * (j + 1)) hlt)
          dsimp [blockStopPred]
          simp only [Nat.mul_mod_right, ↓reduceIte, show 2 * (j + 1) / 2 = j + 1 by omega]
          exact hall
        · refine ⟨lt_of_le_of_ne (hcore (j + 1)).2.2.1 fun heq ↦ ?_, hval⟩
          rw [heq] at hval
          have hle := (hcore j).2.2.2.2.2.2.2.2.1 (blockDSeq g m K Ktop β (j + 1))
            ⟨le_rfl, (hcore (j + 1)).2.1⟩
          linarith
      refine ⟨hd_cur, fun hlt ↦ ?_⟩
      obtain ⟨hd_lt, _⟩ := hd_cur (by omega)
      have hsc := blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
        hmap.continuous (k := j + 1)
        (le_trans (hcore (j + 1)).2.2.1 (hcore (j + 1)).2.2.2.2.2.2.2.1)
      rcases hsc.2.2 with ⟨hall, _⟩ | ⟨_, hltu, hval⟩
      · refine absurd ?_ (hnot (2 * (j + 1) + 1) hlt)
        dsimp [blockStopPred]
        simp only [show (2 * (j + 1) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * (j + 1) + 1) / 2 = j + 1 by omega]
        exact hall
      · refine ⟨lt_of_le_of_ne (hcore (j + 1)).2.2.2.2.2.1 fun heq ↦ ?_, hltu, hval⟩
        rw [← heq] at hval
        exact not_lt_of_ge (hval ▸ (hcore (j + 1)).2.2.2.2.2.2.2.1) hd_lt
  exact ⟨fun j hj ↦ (hmain j).1 hj, fun j hj ↦ (hmain j).2 hj⟩

private lemma exists_mem_blockBetaOneSet_of_forall_kZero_lt_top {g : ℝ → ℝ} {m r : ℕ}
    {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {a b : ℝ} (ha : blockBetaZero g m r K Ktop Lminus Lplus < a) (hab : a < b) (hb : b < 1)
    (hfin : ∀ β ∈ Set.Ioo a b, blockKZero g m K Ktop β < ⊤) :
    ∃ γ ∈ Set.Ioo a b, γ ∈ blockBetaOneSet g m r K Ktop Lminus Lplus := by
  classical
  have hmap := h.toArbEquilibriaMap
  have hlt3 := h.two_m_add_three_lt
  have hK13 : K (2 * m + 1) < K (2 * m + 3) := hmap.lt_of_lt (by omega) hlt3
  have hex_n : ∃ n : ℕ, ∃ β ∈ Set.Ioo a b, blockStopPred g m K Ktop β n := by
    let βm := (a + b) / 2
    have hβm : βm ∈ Set.Ioo a b := ⟨by dsimp [βm]; linarith, by dsimp [βm]; linarith⟩
    obtain ⟨n, hn⟩ := exists_blockStopPred_of_kZero_lt_top h (hfin βm hβm)
    exact ⟨n, βm, hβm, hn⟩
  set nMin := Nat.find hex_n
  obtain ⟨β₀, hβ₀_ab, hβ₀_stop⟩ : ∃ β ∈ Set.Ioo a b, blockStopPred g m K Ktop β nMin :=
    Nat.find_spec hex_n
  have hβ₀ : β₀ ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_trans ha hβ₀_ab.1, lt_trans hβ₀_ab.2 hb⟩
  let γ := (β₀ + b) / 2
  have hγ_ab : γ ∈ Set.Ioo a b :=
    ⟨lt_trans hβ₀_ab.1 (by dsimp [γ]; linarith [hβ₀_ab.2]), by dsimp [γ]; linarith [hβ₀_ab.2]⟩
  have hγ : γ ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    ⟨lt_trans ha hγ_ab.1, lt_trans hγ_ab.2 hb⟩
  have hlt_βγ : β₀ < γ := by dsimp [γ]; linarith [hβ₀_ab.2]
  have hnot_γ : ∀ t < nMin, ¬ blockStopPred g m K Ktop γ t :=
    fun t ht hpt ↦ Nat.find_min hex_n ht ⟨γ, hγ_ab, hpt⟩
  obtain ⟨hact_dγ, hact_cγ⟩ := active_of_forall_not_blockStopPred h hnot_γ
  have hc0 : ∀ j : ℕ, 2 * j + 1 < nMin →
      blockDSeq g m K Ktop γ (j + 1) < blockDSeq g m K Ktop β₀ (j + 1) ∧
      blockCSeq g m K Ktop β₀ (j + 1) < blockCSeq g m K Ktop γ (j + 1) := by
    have hstep_dc : ∀ j : ℕ, 2 * j + 1 < nMin →
        blockCSeq g m K Ktop β₀ j ≤ blockCSeq g m K Ktop γ j →
        blockDSeq g m K Ktop γ (j + 1) < blockDSeq g m K Ktop β₀ (j + 1) ∧
        blockCSeq g m K Ktop β₀ (j + 1) < blockCSeq g m K Ktop γ (j + 1) := by
      intro j hj hc_le
      obtain ⟨_, hGd_γ⟩ := hact_dγ j (by omega)
      obtain ⟨_, _, hGc_γ⟩ := hact_cγ j hj
      have hd_lt : blockDSeq g m K Ktop γ (j + 1) < blockDSeq g m K Ktop β₀ (j + 1) := by
        by_contra hge; push Not at hge
        have hval_β := (blockDCSeq_core h β₀ j).2.2.2.2.2.2.2.2.1 _
          ⟨hge, (blockDCSeq_core h γ (j + 1)).2.1⟩
        have hval_γ := pbcMap_lt_of_lt_param hlt_βγ hγ.2
          (lt_of_le_of_lt (blockDCSeq_core h γ (j + 1)).2.1
            (lt_of_lt_of_le hK13 (blockDCSeq_core h β₀ j).2.2.2.1)) hval_β
        linarith
      refine ⟨hd_lt, ?_⟩
      by_contra hle; push Not at hle
      have hval_β := (blockDCSeq_core h β₀ (j + 1)).2.2.2.2.2.2.2.2.2.1 _
        ⟨(blockDCSeq_core h γ (j + 1)).2.2.2.1, hle⟩
      have hval_γ := lt_pbcMap_of_lt_param hlt_βγ hγ.2
        (lt_of_le_of_lt (blockDCSeq_core h β₀ (j + 1)).2.1
          (lt_of_lt_of_le hK13 (blockDCSeq_core h γ (j + 1)).2.2.2.1)) hval_β
      linarith
    intro j; induction j with
    | zero => intro hj; exact hstep_dc 0 hj (by simp)
    | succ j ih =>
      intro hj
      exact hstep_dc (j + 1) hj (ih (by omega)).2.le
  obtain ⟨_, _, _, _, hbd_γ, hbc_γ, _, _⟩ := blockDCSeq_monotone_and_tendsto h γ
  have hc_bdd_γ : BddAbove (Set.range (blockCSeq g m K Ktop γ)) :=
    ⟨blockUpperKappa g m K Ktop γ, by rintro _ ⟨j, rfl⟩; exact (hbc_γ j).2⟩
  have hd_bdd_γ : BddBelow (Set.range (blockDSeq g m K Ktop γ)) :=
    ⟨blockLowerKappa g m K γ, by rintro _ ⟨j, rfl⟩; exact (hbd_γ j).1⟩
  refine ⟨γ, hγ_ab, ?_⟩
  by_cases heven : nMin % 2 = 0
  · set k := nMin / 2
    have hn_eq : nMin = 2 * k := by omega
    have hstop' : ∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β₀ k),
        pbcMap g β₀ y ≤ blockCSeq g m K Ktop β₀ k := by
      simpa [blockStopPred, heven] using hβ₀_stop
    have hall_full : ∀ y ∈ Set.Icc (K 0) (K (2 * m + 1)),
        pbcMap g β₀ y ≤ blockCSeq g m K Ktop β₀ k := fun y hy ↦ by
      rcases le_or_gt y (blockDSeq g m K Ktop β₀ k) with hyle | hygt
      · exact hstop' y ⟨hy.1, hyle⟩
      · rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, blockDSeq_zero] at hygt; linarith [hy.2]
        · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hj_eq] at hygt
          exact le_trans ((blockDCSeq_core h β₀ j).2.2.2.2.2.2.2.2.1 y ⟨hygt.le, hy.2⟩)
            (hj_eq ▸ (blockDCSeq_core h β₀ j).2.2.2.2.2.1)
    have hc_le_k : blockCSeq g m K Ktop β₀ k ≤ blockCLim g m K Ktop γ := by
      have hcLim_ge : blockCSeq g m K Ktop γ k ≤ blockCLim g m K Ktop γ := by
        rw [blockCLim_apply]; exact le_ciSup hc_bdd_γ k
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0] at hcLim_ge ⊢; simpa using hcLim_ge
      · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hj_eq] at hcLim_ge ⊢
        exact le_trans (hc0 j (by omega)).2.le hcLim_ge
    refine mem_blockBetaOneSet.mpr ⟨hγ, Or.inl ?_⟩
    obtain ⟨hκ_mem, hκ_val⟩ := blockLowerKappa_spec h γ
    rw [← hκ_val]
    exact lt_of_lt_of_le (pbcMap_lt_of_lt_param hlt_βγ hγ.2
      (lt_of_le_of_lt hκ_mem.2 (lt_of_lt_of_le hK13 (blockDCSeq_core h β₀ k).2.2.2.1))
      (hall_full _ hκ_mem)) hc_le_k
  · set k := nMin / 2
    have hn_eq : nMin = 2 * k + 1 := by omega
    have hstop' : ∀ y ∈ upperIco (blockCSeq g m K Ktop β₀ k) (blockUpperCap g m K Ktop),
        blockDSeq g m K Ktop β₀ (k + 1) ≤ pbcMap g β₀ y := by
      simpa [blockStopPred, heven] using hβ₀_stop
    by_cases hcap : ((K (2 * m + 3) : ℝ) : WithTop ℝ) < blockUpperCap g m K Ktop
    · refine mem_blockBetaOneSet.mpr ⟨hγ, Or.inr ⟨hcap, ?_⟩⟩
      rw [← pbcMap_blockUpperKappa_eq_sInf_upperIoo h hcap γ]
      have hlt_u : K (2 * m + 3) < blockUpperCapReal g m K Ktop :=
        (coe_lt_blockUpperCap_iff h).2.mp hcap
      obtain ⟨hκ_mem, _⟩ := blockUpperKappa_spec h γ
      rw [max_eq_right hlt_u.le] at hκ_mem
      have hc_le_k : blockCSeq g m K Ktop β₀ k ≤ blockCSeq g m K Ktop γ k := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0]; simp
        · obtain ⟨j, hj_eq⟩ : ∃ j : ℕ, k = j + 1 := ⟨k - 1, by omega⟩
          rw [hj_eq]; exact (hc0 j (by omega)).2.le
      have hd_lt_k1 : blockDSeq g m K Ktop γ (k + 1) < blockDSeq g m K Ktop β₀ (k + 1) := by
        obtain ⟨_, hGd_γ⟩ := hact_dγ k (by omega)
        by_contra hge; push Not at hge
        have hval_β := (blockDCSeq_core h β₀ k).2.2.2.2.2.2.2.2.1 _
          ⟨hge, (blockDCSeq_core h γ (k + 1)).2.1⟩
        have hval_γ := pbcMap_lt_of_lt_param hlt_βγ hγ.2
          (lt_of_le_of_lt (blockDCSeq_core h γ (k + 1)).2.1
            (lt_of_lt_of_le hK13 (blockDCSeq_core h β₀ k).2.2.2.1)) hval_β
        linarith
      have hdLim_lt : blockDLim g m K Ktop γ < blockDSeq g m K Ktop β₀ (k + 1) :=
        lt_of_le_of_lt (by rw [blockDLim_apply]; exact ciInf_le hd_bdd_γ (k + 1)) hd_lt_k1
      have hall_Ico : ∀ y ∈ Set.Ico (K (2 * m + 3)) (blockUpperCapReal g m K Ktop),
          blockDSeq g m K Ktop β₀ (k + 1) ≤ pbcMap g β₀ y := fun y hy ↦ by
        rcases lt_or_ge y (blockCSeq g m K Ktop β₀ k) with hylt | hyge
        · exact le_trans (blockDCSeq_core h β₀ k).2.2.1
            ((blockDCSeq_core h β₀ k).2.2.2.2.2.2.2.2.2.1 y ⟨hy.1, hylt.le⟩)
        · exact hstop' y (by rw [← coe_blockUpperCapReal, upperIco_coe]; exact ⟨hyge, hy.2⟩)
      have hcl : IsClosed {y : ℝ | blockDSeq g m K Ktop β₀ (k + 1) ≤ pbcMap g β₀ y} :=
        isClosed_le continuous_const (continuous_pbcMap hmap.continuous β₀)
      have hall_Icc := hcl.closure_subset_iff.mpr hall_Ico
      rw [closure_Ico hlt_u.ne] at hall_Icc
      exact lt_of_lt_of_le hdLim_lt (le_pbcMap_of_le_param hlt_βγ.le hγ.2
        (lt_of_le_of_lt (blockDCSeq_core h β₀ (k + 1)).2.1 (lt_of_lt_of_le hK13 hκ_mem.1))
        (hall_Icc hκ_mem))
    · push Not at hcap
      have hle_u : blockUpperCapReal g m K Ktop ≤ K (2 * m + 3) := by
        rw [← WithTop.coe_le_coe, coe_blockUpperCapReal]; exact hcap
      refine mem_blockBetaOneSet.mpr ⟨hγ, Or.inl ?_⟩
      obtain ⟨hκ_mem, hκ_val⟩ := blockLowerKappa_spec h γ
      rw [← hκ_val]
      have hle_β : pbcMap g β₀ (blockLowerKappa g m K γ) ≤ K (2 * m + 3) :=
        le_trans (pbcMap_le_blockUpperCapReal h hβ₀ hκ_mem) hle_u
      have hc0_le : K (2 * m + 3) ≤ blockCLim g m K Ktop γ :=
        (blockDCSeq_monotone_and_tendsto h γ).2.2.2.2.2.2.2.1
      exact lt_of_lt_of_le (pbcMap_lt_of_lt_param hlt_βγ hγ.2
        (lt_of_le_of_lt hκ_mem.2 hK13) hle_β) hc0_le

/-- Equality $\beta_0 = \beta_1$ holds if and only if $k_0(\beta) < \top$ for every
$\beta \in (\beta_0, 1)$. -/
theorem blockBetaZero_eq_blockBetaOne_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    blockBetaZero g m r K Ktop Lminus Lplus = blockBetaOne g m r K Ktop Lminus Lplus ↔
      ∀ β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1,
        blockKZero g m K Ktop β < ⊤ := by
  obtain ⟨hne, hge, hlt1, hgt⟩ := blockBetaOne_bounds h
  refine ⟨fun heq β hβ ↦ hgt β ⟨heq ▸ hβ.1, hβ.2⟩, fun hall ↦ le_antisymm hge ?_⟩
  by_contra hlt_b; push Not at hlt_b
  let a := (blockBetaZero g m r K Ktop Lminus Lplus +
    blockBetaOne g m r K Ktop Lminus Lplus) / 2
  obtain ⟨γ, hγ_ab, hγ_mem⟩ := exists_mem_blockBetaOneSet_of_forall_kZero_lt_top h
    (a := a) (b := blockBetaOne g m r K Ktop Lminus Lplus)
    (by dsimp [a]; linarith) (by dsimp [a]; linarith) hlt1
    fun β hβ ↦ hall β ⟨lt_trans (by dsimp [a]; linarith) hβ.1, lt_trans hβ.2 hlt1⟩
  have hle : blockBetaOne g m r K Ktop Lminus Lplus ≤ γ := by
    rw [blockBetaOne_def]
    exact csInf_le ⟨blockBetaZero g m r K Ktop Lminus Lplus,
      fun z hz ↦ (mem_blockBetaOneSet.mp hz).1.1.le⟩ hγ_mem
  exact not_lt_of_ge hle hγ_ab.2

/-- Strict inequality $\beta_0 < \beta_1$ holds if and only if there exists
$\beta \in (\beta_0, 1)$ with $k_0(\beta) = \top$ (Remark `\label{rem:2cycle}`). -/
theorem blockBetaZero_lt_blockBetaOne_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    blockBetaZero g m r K Ktop Lminus Lplus < blockBetaOne g m r K Ktop Lminus Lplus ↔
      ∃ β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1,
        blockKZero g m K Ktop β = ⊤ := by
  obtain ⟨_, hge, _, _⟩ := blockBetaOne_bounds h
  rw [lt_iff_le_and_ne, and_iff_right hge, ne_eq, blockBetaZero_eq_blockBetaOne_iff h]
  push Not
  simp only [top_le_iff]

/-- Upper bound $\beta_1 \le a$ whenever $\beta_0 \le a$ and $k_0(\beta) < \top$ for all
$\beta \in (a, 1)$. -/
theorem blockBetaOne_le_of_forall_kZero_lt_top {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {a : ℝ} (ha : blockBetaZero g m r K Ktop Lminus Lplus ≤ a)
    (hfin : ∀ β ∈ Set.Ioo a 1, blockKZero g m K Ktop β < ⊤) :
    blockBetaOne g m r K Ktop Lminus Lplus ≤ a := by
  by_contra hlt; push Not at hlt
  have hlt1 := (blockBetaOne_bounds h).2.2.1
  let c := (a + blockBetaOne g m r K Ktop Lminus Lplus) / 2
  obtain ⟨γ, hγ_ab, hγ_mem⟩ := exists_mem_blockBetaOneSet_of_forall_kZero_lt_top h
    (a := c) (b := blockBetaOne g m r K Ktop Lminus Lplus)
    (lt_of_le_of_lt ha (by dsimp [c]; linarith)) (by dsimp [c]; linarith) hlt1
    fun β hβ ↦ hfin β ⟨lt_trans (by dsimp [c]; linarith) hβ.1, lt_trans hβ.2 hlt1⟩
  have hle : blockBetaOne g m r K Ktop Lminus Lplus ≤ γ := by
    rw [blockBetaOne_def]
    exact csInf_le ⟨blockBetaZero g m r K Ktop Lminus Lplus,
      fun z hz ↦ (mem_blockBetaOneSet.mp hz).1.1.le⟩ hγ_mem
  exact not_lt_of_ge hle hγ_ab.2

end Papers.arxiv_2208_08980
