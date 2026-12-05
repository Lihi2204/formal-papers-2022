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

public import Papers.arxiv_2208_08980.Defs

import Mathlib.Topology.ContinuousMap.Compact

/-!
# First-Trap Stabilization for Maps with Four Equilibria

This module formalizes Section 2.2 (`\label{subsec:trap1}`) and the corresponding proofs in
Appendix 6.1 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles
with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), under standard Lean axioms:

1. Invariance and monotone/contracting stabilization above $L / (L + 1)$ (`\label{lem:LL+2}`).
2. First-trap admissible control set `firstTrapSet` and critical threshold `alphaZero`
   (`\eqref{def:alpha0}`), nonemptiness and bounds (`\label{lem:alpha0}`), local basin invariance
   and stabilization on $(K_1 - \delta, K_2) \cup (K_2, K_3 + \delta)$ (`\label{lem:delta01}`),
   and monotone convergence on $[K_1, K_3]$ when $\delta = 0$ (`\label{rem:nonmon}`).
3. Global basin extension under one-sided no-overshoot conditions (`\eqref{cond:or1}`,
   `\label{lem:alpha01}`), paired with `erratum1Map` showing that when $K_4 < \infty$ the printed
   unguarded domain $x_0 > 0$ and $(K_3 + \delta, \infty)$ must be restricted to `upperIoo K₀ K₄`
   and `upperIoo (K₃ + δ) K₄`.

## Main declarations

* `Papers.«arxiv-2208.08980».firstTrapSet`, `Papers.«arxiv-2208.08980».alphaZero`:
  admissible first-trap control set and critical threshold $\underline{\alpha}_0$.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_K₁_or_K₃_of_gt_div`:
  stabilization on $[K_1 - \delta, K_2) \cup (K_2, K_3 + \delta]$ above $L / (L + 1)$.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_K₁_of_mem_Ioo_firstTrap`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_K₃_of_mem_Ioo_firstTrap`:
  stabilization on $(K_1 - \delta, K_2)$ and $(K_2, K_3 + \delta)$ above $\underline{\alpha}_0$.
* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_isFixedPt_of_or_cond`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_K₁_or_K₃_of_or_cond`:
  global stabilization on `upperIoo K₀ K₄` under one-sided no-overshoot conditions.
* `Papers.«arxiv-2208.08980».erratum1Map`,
  `Papers.«arxiv-2208.08980».erratum1_fourEquilibria_printed_unbounded_domain_false`:
  piecewise-linear counterexample refuting the unguarded domain $x_0 > 0$ when $K_4 < \infty$.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{lem:LL+2}` (lines 260--271, 1012--1031): `mapsTo_pbcMap_Icc_K₁_K₃`,
    `mapsTo_pbcMap_Icc_K₁_sub_delta`, `mapsTo_pbcMap_Icc_K₃_add_delta`,
    `tendsto_K₁_or_K₃_of_gt_div`.
  * `\eqref{def:alpha0}` (lines 275--282): `firstTrapSet`, `alphaZero`.
  * `\label{lem:alpha0}` (lines 283--291, 1033--1037): `nonempty_firstTrapSet`,
    `alphaZero_le_div`.
  * `\label{lem:delta01}` (lines 292--299, 1041--1062): `mapsTo_pbcMap_Ioo_firstTrap`,
    `tendsto_K₁_of_mem_Ioo_firstTrap`, `tendsto_K₃_of_mem_Ioo_firstTrap`.
  * `\label{rem:nonmon}` (lines 301--308): `monotone_or_antitone_of_forall_mem_Icc_K₁_K₃`.
  * `\eqref{cond:or1}`, `\label{lem:alpha01}` (lines 311--322, 1065--1070):
    `tendsto_isFixedPt_of_or_cond`, `tendsto_K₁_or_K₃_of_or_cond`.

## Formalization notes

* **Erratum 1 (`\label{lem:alpha01}`, lines 311--322)**: When $K_4 < \infty$, Assumption
  `\ref{as:4eq1}` constrains $g$ only on $[K_0, K_4)$, whereas `\eqref{cond:or1}` and the
  conclusion quantify over $(K_3 + \delta, \infty)$ and $x_0 > 0$. `erratum1Map` and
  `erratum1_fourEquilibria_printed_unbounded_domain_false` show that a continuous map on
  $\mathbb{R}$ satisfying Assumption `\ref{as:4eq1}` on $[0, 4)$ and `\eqref{cond:or1}` can
  diverge to $+\infty$ from $x_0 = 5 > 0$. Replacing $(K_3 + \delta, \infty)$ by
  `upperIoo (K₃ + δ) K₄` and $x_0 > 0$ by `x 0 ∈ upperIoo K₀ K₄` yields the sharp repaired
  convergence theorems.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Invariance Above $L / (L + 1)$ -/

namespace IsFourEquilibriaMap

section AboveDivThreshold

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

private lemma mul_one_sub_lt_of_div_lt (hL : 1 < L) {α : ℝ} (hα : L / (L + 1) < α) :
    L * (1 - α) - α < 0 := by
  have hlt := (div_lt_iff₀ (by linarith : 0 < L + 1)).mp hα; linarith

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $(K_1, K_2)$ into $(K_1, K_2)$. -/
theorem mapsTo_pbcMap_Ioo_K₁_K₂ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioo K₁ K₂) (Set.Ioo K₁ K₂) := by
  intro x hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlt := sub_pbcMap_lt_of_lip h.isFixedPt_K₁ h1α.le (mul_one_sub_lt_of_div_lt h.one_lt_L hα.1)
    (by simpa [abs_sub_comm K₁ (g x), abs_sub_comm K₁ x] using
      h.abs_map_sub_K₁_le ⟨by linarith [hx.1, h.delta_nonneg], hx.2⟩) hx.1
  exact ⟨by linarith,
    by linarith [mul_neg_of_pos_of_neg h1α (h.sub_neg_Ioo_K₁_K₂ hx), pbcMap_sub_self g α x, hx.2]⟩

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $(K_2, K_3)$ into $(K_2, K_3)$. -/
theorem mapsTo_pbcMap_Ioo_K₂_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioo K₂ K₃) (Set.Ioo K₂ K₃) := by
  intro x hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlt := pbcMap_sub_lt_of_lip h.isFixedPt_K₃ h1α.le (mul_one_sub_lt_of_div_lt h.one_lt_L hα.1)
    (by simpa [abs_sub_comm K₃ (g x), abs_sub_comm K₃ x] using
      h.abs_K₃_sub_map_le ⟨hx.1, by linarith [hx.2, h.delta_nonneg]⟩) hx.2
  exact ⟨by linarith [mul_pos h1α (h.sub_pos_Ioo_K₂_K₃ hx), pbcMap_sub_self g α x, hx.1],
    by linarith⟩

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $[K_1, K_3]$ into $[K_1, K_3]$. -/
theorem mapsTo_pbcMap_Icc_K₁_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc K₁ K₃) (Set.Icc K₁ K₃) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hK₁x
  · rw [pbcMap_of_isFixedPt h.isFixedPt_K₁]; exact ⟨le_rfl, le_trans h.lt_K₂.le h.lt_K₃.le⟩
  · rcases lt_trichotomy x K₂ with hxK₂ | rfl | hK₂x
    · have hm := h.mapsTo_pbcMap_Ioo_K₁_K₂ hα ⟨hK₁x, hxK₂⟩
      exact ⟨hm.1.le, le_trans hm.2.le h.lt_K₃.le⟩
    · rw [pbcMap_of_isFixedPt h.isFixedPt_K₂]; exact ⟨h.lt_K₂.le, h.lt_K₃.le⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hxK₃
      · rw [pbcMap_of_isFixedPt h.isFixedPt_K₃]; exact ⟨le_trans h.lt_K₂.le h.lt_K₃.le, le_rfl⟩
      · have hm := h.mapsTo_pbcMap_Ioo_K₂_K₃ hα ⟨hK₂x, hxK₃⟩
        exact ⟨le_trans h.lt_K₂.le hm.1.le, hm.2.le⟩

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $[K_1 - \delta, K_1)$ into
$(K_1 - \delta, K_1)$. -/
theorem mapsTo_pbcMap_Ico_K₁_sub_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ico (K₁ - δ) K₁) (Set.Ioo (K₁ - δ) K₁) := by
  intro x hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hlt := pbcMap_sub_lt_of_lip h.isFixedPt_K₁ h1α.le (mul_one_sub_lt_of_div_lt h.one_lt_L hα.1)
    (h.abs_map_sub_K₁_le_Icc ⟨hx.1, le_trans hx.2.le h.lt_K₂.le⟩) hx.2
  have hx_Ioo : x ∈ Set.Ioo K₀ K₁ := ⟨by linarith [hx.1, h.delta_lt_sub_K₁_K₀], hx.2⟩
  exact ⟨by linarith [mul_pos h1α (h.sub_pos_Ioo_K₀_K₁ hx_Ioo), pbcMap_sub_self g α x, hx.1],
    by linarith⟩

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $(K_3, K_3 + \delta]$ into
$(K_3, K_3 + \delta)$. -/
theorem mapsTo_pbcMap_Ioc_K₃_add_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioc K₃ (K₃ + δ)) (Set.Ioo K₃ (K₃ + δ)) := by
  intro x hx
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hx_upper : x ∈ upperIoo K₃ K₄ :=
    mem_upperIoo.mpr ⟨hx.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2) h.add_delta_coe_lt_K₄⟩
  have hlt := sub_pbcMap_lt_of_lip h.isFixedPt_K₃ h1α.le (mul_one_sub_lt_of_div_lt h.one_lt_L hα.1)
    (h.abs_K₃_sub_map_le_Icc ⟨le_trans h.lt_K₃.le hx.1.le, hx.2⟩) hx.1
  exact ⟨by linarith,
    by linarith [mul_neg_of_pos_of_neg h1α (h.sub_neg_upperIoo_K₃_K₄ hx_upper),
      pbcMap_sub_self g α x, hx.2]⟩

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $[K_1 - \delta, K_1]$ into itself. -/
theorem mapsTo_pbcMap_Icc_K₁_sub_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc (K₁ - δ) K₁) (Set.Icc (K₁ - δ) K₁) := by
  intro x hx; rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · rw [pbcMap_of_isFixedPt h.isFixedPt_K₁]; exact ⟨by linarith [h.delta_nonneg], le_rfl⟩
  · have hm := h.mapsTo_pbcMap_Ico_K₁_sub_delta hα ⟨hx.1, hlt⟩; exact ⟨hm.1.le, hm.2.le⟩

/-- For $\alpha \in (L / (L + 1), 1)$, `pbcMap g α` maps $[K_3, K_3 + \delta]$ into itself. -/
theorem mapsTo_pbcMap_Icc_K₃_add_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc K₃ (K₃ + δ)) (Set.Icc K₃ (K₃ + δ)) := by
  intro x hx; rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [pbcMap_of_isFixedPt h.isFixedPt_K₃]; exact ⟨le_rfl, by linarith [h.delta_nonneg]⟩
  · have hm := h.mapsTo_pbcMap_Ioc_K₃_add_delta hα ⟨hgt, hx.2⟩; exact ⟨hm.1.le, hm.2.le⟩

/-- Strict inward mapping of outer endpoints when $0 < \delta$ and $\alpha \in (L / (L + 1), 1)$. -/
theorem mapsTo_pbcMap_Ioc_and_Ico_of_delta_pos (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hδ : 0 < δ) {α : ℝ} (hα : α ∈ Set.Ioo (L / (L + 1)) 1) :
    Set.MapsTo (pbcMap g α) (Set.Icc (K₁ - δ) K₁) (Set.Ioc (K₁ - δ) K₁) ∧
      Set.MapsTo (pbcMap g α) (Set.Icc K₃ (K₃ + δ)) (Set.Ico K₃ (K₃ + δ)) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · rw [pbcMap_of_isFixedPt h.isFixedPt_K₁]; exact ⟨by linarith, le_rfl⟩
    · have hm := h.mapsTo_pbcMap_Ico_K₁_sub_delta hα ⟨hx.1, hlt⟩; exact ⟨hm.1, hm.2.le⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hgt
    · rw [pbcMap_of_isFixedPt h.isFixedPt_K₃]; exact ⟨le_rfl, by linarith⟩
    · have hm := h.mapsTo_pbcMap_Ioc_K₃_add_delta hα ⟨hgt, hx.2⟩; exact ⟨hm.1.le, hm.2⟩

/-- Any PBC trajectory with controls in $[0, \bar{\alpha}]$ ($\bar{\alpha} \in (0, 1)$) that remains
in $[K_1, K_3]$ and avoids $K_2$ converges monotonically to $K_1$ (antitone) or $K_3$ (monotone). -/
theorem monotone_or_antitone_of_forall_mem_Icc_K₁_K₃ (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αBar : ℝ} {αSeq x : ℕ → ℝ} (hαBar : αBar ∈ Set.Ioo (0 : ℝ) 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc 0 αBar) (hx : IsPBCSolution g αSeq x)
    (hmem : ∀ n : ℕ, x n ∈ Set.Icc K₁ K₃) (hne : ∀ n : ℕ, x n ≠ K₂) :
    (Antitone x ∧ Filter.Tendsto x Filter.atTop (nhds K₁)) ∨
      (Monotone x ∧ Filter.Tendsto x Filter.atTop (nhds K₃)) := by
  rcases lt_or_gt_of_ne (hne 0) with hx0 | hx0
  · left
    have hside : ∀ n : ℕ, x n ∈ Set.Ico K₁ K₂ := by
      intro n
      induction n with
      | zero => exact ⟨(hmem 0).1, hx0⟩
      | succ n ih =>
        have h1α : 0 < 1 - αSeq n := sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαBar.2)
        refine ⟨(hmem (n + 1)).1, ?_⟩
        rcases eq_or_lt_of_le ih.1 with heq | hgt
        · rw [hx.step_eq_pbcMap n, ← heq, pbcMap_of_isFixedPt h.isFixedPt_K₁]; exact h.lt_K₂
        · have hstep : x (n + 1) < x n := by
            linarith [mul_neg_of_pos_of_neg h1α (h.sub_neg_Ioo_K₁_K₂ ⟨hgt, ih.2⟩),
              hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
          exact lt_trans hstep ih.2
    have hant : Antitone x := antitone_nat_of_succ_le fun n ↦ by
      have h1α : 0 < 1 - αSeq n := sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαBar.2)
      rcases eq_or_lt_of_le (hside n).1 with heq | hgt
      · rw [hx.step_eq_pbcMap n, ← heq, pbcMap_of_isFixedPt h.isFixedPt_K₁]
      · linarith [mul_neg_of_pos_of_neg h1α (h.sub_neg_Ioo_K₁_K₂ ⟨hgt, (hside n).2⟩),
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
    have hbdd : BddBelow (Set.range x) := ⟨K₁, by rintro _ ⟨n, rfl⟩; exact (hside n).1⟩
    have hlim := tendsto_atTop_ciInf hant hbdd
    have hfix := isFixedPt_of_tendsto_isPBCSolution h.continuous hx hαBar hαSeq hlim
    have hK₁_le : K₁ ≤ ⨅ n, x n := le_ciInf fun n ↦ (hside n).1
    have hle_x0 : ⨅ n, x n ≤ x 0 := ciInf_le hbdd 0
    have hmem_lim : ⨅ n, x n ∈ upperIoo K₀ K₄ :=
      mem_upperIoo.mpr ⟨lt_of_lt_of_le h.lt_K₁ hK₁_le,
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (by linarith [hle_x0, hx0, h.lt_K₃])) h.coe_lt_K₄⟩
    rcases (h.isFixedPt_iff_of_mem_upperIoo hmem_lim).mp hfix with heq | heq | heq
    · exact ⟨hant, heq ▸ hlim⟩
    · exact False.elim (by linarith [hle_x0, hx0])
    · exact False.elim (by linarith [hle_x0, hx0, h.lt_K₃])
  · right
    have hside : ∀ n : ℕ, x n ∈ Set.Ioc K₂ K₃ := by
      intro n
      induction n with
      | zero => exact ⟨hx0, (hmem 0).2⟩
      | succ n ih =>
        have h1α : 0 < 1 - αSeq n := sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαBar.2)
        refine ⟨?_, (hmem (n + 1)).2⟩
        rcases eq_or_lt_of_le ih.2 with heq | hlt
        · rw [hx.step_eq_pbcMap n, heq, pbcMap_of_isFixedPt h.isFixedPt_K₃]; exact h.lt_K₃
        · have hstep : x n < x (n + 1) := by
            linarith [mul_pos h1α (h.sub_pos_Ioo_K₂_K₃ ⟨ih.1, hlt⟩),
              hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
          exact lt_trans ih.1 hstep
    have hmono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
      have h1α : 0 < 1 - αSeq n := sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαBar.2)
      rcases eq_or_lt_of_le (hside n).2 with heq | hlt
      · rw [hx.step_eq_pbcMap n, heq, pbcMap_of_isFixedPt h.isFixedPt_K₃]
      · linarith [mul_pos h1α (h.sub_pos_Ioo_K₂_K₃ ⟨(hside n).1, hlt⟩),
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
    have hbdd : BddAbove (Set.range x) := ⟨K₃, by rintro _ ⟨n, rfl⟩; exact (hside n).2⟩
    have hlim := tendsto_atTop_ciSup hmono hbdd
    have hfix := isFixedPt_of_tendsto_isPBCSolution h.continuous hx hαBar hαSeq hlim
    have hle_K₃ : ⨆ n, x n ≤ K₃ := ciSup_le fun n ↦ (hside n).2
    have hx0_le : x 0 ≤ ⨆ n, x n := le_ciSup hbdd 0
    have hmem_lim : ⨆ n, x n ∈ upperIoo K₀ K₄ :=
      mem_upperIoo.mpr ⟨by linarith [hx0_le, hx0, h.lt_K₁, h.lt_K₂],
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle_K₃) h.coe_lt_K₄⟩
    rcases (h.isFixedPt_iff_of_mem_upperIoo hmem_lim).mp hfix with heq | heq | heq
    · exact False.elim (by linarith [hx0_le, hx0, h.lt_K₂])
    · exact False.elim (by linarith [hx0_le, hx0])
    · exact ⟨hmono, heq ▸ hlim⟩

end AboveDivThreshold

end IsFourEquilibriaMap

/-! ### 2. First-Trap Control Threshold $\underline{\alpha}_0$ and Local Stabilization -/

/-- Set of control parameters $\beta \in ((L - 1)/(L + 1), 1)$ keeping the controlled image of
$[K_1 - \delta, K_2]$ strictly above $K_1 - \delta$ and $[K_2, K_3 + \delta]$ strictly below
$K_3 + \delta$. -/
def firstTrapSet (g : ℝ → ℝ) (K₁ K₂ K₃ L δ : ℝ) : Set ℝ :=
  { β ∈ Set.Ioo ((L - 1) / (L + 1)) 1 |
    K₁ - δ < sInf (pbcMap g β '' Set.Icc (K₁ - δ) K₂) ∧
    sSup (pbcMap g β '' Set.Icc K₂ (K₃ + δ)) < K₃ + δ }

/-- Definitional unfolding of `firstTrapSet`. -/
lemma firstTrapSet_def (g : ℝ → ℝ) (K₁ K₂ K₃ L δ : ℝ) :
    firstTrapSet g K₁ K₂ K₃ L δ =
      { β ∈ Set.Ioo ((L - 1) / (L + 1)) 1 |
        K₁ - δ < sInf (pbcMap g β '' Set.Icc (K₁ - δ) K₂) ∧
        sSup (pbcMap g β '' Set.Icc K₂ (K₃ + δ)) < K₃ + δ } := by rfl

@[simp, grind =]
lemma mem_firstTrapSet_iff {g : ℝ → ℝ} {K₁ K₂ K₃ L δ β : ℝ} :
    β ∈ firstTrapSet g K₁ K₂ K₃ L δ ↔
      β ∈ Set.Ioo ((L - 1) / (L + 1)) 1 ∧
        K₁ - δ < sInf (pbcMap g β '' Set.Icc (K₁ - δ) K₂) ∧
        sSup (pbcMap g β '' Set.Icc K₂ (K₃ + δ)) < K₃ + δ := by rfl

/-- Critical first-trap control threshold $\underline{\alpha}_0$. -/
noncomputable def alphaZero (g : ℝ → ℝ) (K₁ K₂ K₃ L δ : ℝ) : ℝ :=
  if δ = 0 then L / (L + 1) else sInf (firstTrapSet g K₁ K₂ K₃ L δ)

/-- Definitional unfolding of `alphaZero`. -/
lemma alphaZero_def (g : ℝ → ℝ) (K₁ K₂ K₃ L δ : ℝ) :
    alphaZero g K₁ K₂ K₃ L δ =
      if δ = 0 then L / (L + 1) else sInf (firstTrapSet g K₁ K₂ K₃ L δ) := by rfl

/-- Pointwise characterization of membership in `firstTrapSet` on compact intervals. -/
theorem mem_firstTrapSet_iff_forall {g : ℝ → ℝ} {K₁ K₂ K₃ L δ β : ℝ} (hg : Continuous g)
    (h12 : K₁ < K₂) (h23 : K₂ < K₃) (hδ : 0 ≤ δ) :
    β ∈ firstTrapSet g K₁ K₂ K₃ L δ ↔
      β ∈ Set.Ioo ((L - 1) / (L + 1)) 1 ∧
        (∀ x ∈ Set.Icc (K₁ - δ) K₂, K₁ - δ < pbcMap g β x) ∧
        (∀ x ∈ Set.Icc K₂ (K₃ + δ), pbcMap g β x < K₃ + δ) := by
  have hS₁_ne : (Set.Icc (K₁ - δ) K₂).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have hS₂_ne : (Set.Icc K₂ (K₃ + δ)).Nonempty := Set.nonempty_Icc.mpr (by linarith)
  have hc₁ : IsCompact (pbcMap g β '' Set.Icc (K₁ - δ) K₂) :=
    isCompact_Icc.image (continuous_pbcMap hg β)
  have hc₂ : IsCompact (pbcMap g β '' Set.Icc K₂ (K₃ + δ)) :=
    isCompact_Icc.image (continuous_pbcMap hg β)
  rw [mem_firstTrapSet_iff]
  refine ⟨fun ⟨hβ, hinf, hsup⟩ ↦ ⟨hβ, ?_, ?_⟩, fun ⟨hβ, h₁, h₂⟩ ↦ ⟨hβ, ?_, ?_⟩⟩
  · exact fun x hx ↦ lt_of_lt_of_le hinf (csInf_le hc₁.bddBelow (Set.mem_image_of_mem _ hx))
  · exact fun x hx ↦ lt_of_le_of_lt (le_csSup hc₂.bddAbove (Set.mem_image_of_mem _ hx)) hsup
  · obtain ⟨x₀, hx₀, hval⟩ := hc₁.sInf_mem (hS₁_ne.image _); exact hval ▸ h₁ x₀ hx₀
  · obtain ⟨x₀, hx₀, hval⟩ := hc₂.sSup_mem (hS₂_ne.image _); exact hval ▸ h₂ x₀ hx₀

/-- `firstTrapSet` is bounded below by $(L - 1) / (L + 1)$. -/
lemma bddBelow_firstTrapSet (g : ℝ → ℝ) (K₁ K₂ K₃ L δ : ℝ) :
    BddBelow (firstTrapSet g K₁ K₂ K₃ L δ) :=
  ⟨(L - 1) / (L + 1), fun _ hβ ↦ (mem_firstTrapSet_iff.mp hβ).1.1.le⟩

namespace IsFourEquilibriaMap

section FirstTrap

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- When $0 < \delta$, every $\alpha \in (L / (L + 1), 1)$ belongs to `firstTrapSet`. -/
theorem Ioo_div_subset_firstTrapSet (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hδ : 0 < δ) :
    Set.Ioo (L / (L + 1)) 1 ⊆ firstTrapSet g K₁ K₂ K₃ L δ := by
  intro β hβ
  rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg]
  have hβ_range : β ∈ Set.Ioo ((L - 1) / (L + 1)) 1 :=
    ⟨lt_trans (div_lt_div_of_pos_right (by linarith) (by linarith [h.one_lt_L])) hβ.1, hβ.2⟩
  obtain ⟨hm₁, hm₃⟩ := h.mapsTo_pbcMap_Ioc_and_Ico_of_delta_pos hδ hβ
  refine ⟨hβ_range, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rcases le_or_gt x K₁ with hxK₁ | hK₁x
    · exact (hm₁ ⟨hx.1, hxK₁⟩).1
    · rcases eq_or_lt_of_le hx.2 with rfl | hxK₂
      · rw [pbcMap_of_isFixedPt h.isFixedPt_K₂]; linarith [h.lt_K₂]
      · linarith [(h.mapsTo_pbcMap_Ioo_K₁_K₂ hβ ⟨hK₁x, hxK₂⟩).1]
  · rcases lt_or_ge x K₃ with hxK₃ | hK₃x
    · rcases eq_or_lt_of_le hx.1 with rfl | hK₂x
      · rw [pbcMap_of_isFixedPt h.isFixedPt_K₂]; linarith [h.lt_K₃]
      · linarith [(h.mapsTo_pbcMap_Ioo_K₂_K₃ hβ ⟨hK₂x, hxK₃⟩).2]
    · exact (hm₃ ⟨hK₃x, hx.2⟩).2

/-- Nonemptiness of `firstTrapSet` whenever $0 < \delta$. -/
theorem nonempty_firstTrapSet (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hδ : 0 < δ) :
    (firstTrapSet g K₁ K₂ K₃ L δ).Nonempty :=
  (Set.nonempty_Ioo.mpr ((div_lt_one (by linarith [h.one_lt_L])).mpr (by linarith))).mono
    (h.Ioo_div_subset_firstTrapSet hδ)

/-- Upper bound $\underline{\alpha}_0 \le L / (L + 1)$. -/
theorem alphaZero_le_div (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    alphaZero g K₁ K₂ K₃ L δ ≤ L / (L + 1) := by
  rw [alphaZero_def]
  split_ifs with hδ0
  · exact le_rfl
  · have hδ : 0 < δ := lt_of_le_of_ne h.delta_nonneg (Ne.symm hδ0)
    have hdiv_lt : L / (L + 1) < 1 := (div_lt_one (by linarith [h.one_lt_L])).mpr (by linarith)
    have hle₁ : sInf (firstTrapSet g K₁ K₂ K₃ L δ) ≤ (L / (L + 1) + 1) / 2 :=
      csInf_le (bddBelow_firstTrapSet g K₁ K₂ K₃ L δ)
        (h.Ioo_div_subset_firstTrapSet hδ ⟨by linarith, by linarith⟩)
    by_contra hgt; push Not at hgt
    have hle₂ :
        sInf (firstTrapSet g K₁ K₂ K₃ L δ) ≤
          (L / (L + 1) + sInf (firstTrapSet g K₁ K₂ K₃ L δ)) / 2 :=
      csInf_le (bddBelow_firstTrapSet g K₁ K₂ K₃ L δ)
        (h.Ioo_div_subset_firstTrapSet hδ ⟨by linarith, by linarith⟩)
    linarith

/-- Lower bound $(L - 1) / (L + 1) \le \underline{\alpha}_0$. -/
theorem div_sub_one_le_alphaZero (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    (L - 1) / (L + 1) ≤ alphaZero g K₁ K₂ K₃ L δ := by
  rw [alphaZero_def]
  split_ifs with hδ0
  · exact div_le_div_of_nonneg_right (by linarith) (by linarith [h.one_lt_L])
  · exact le_csInf (h.nonempty_firstTrapSet (lt_of_le_of_ne h.delta_nonneg (Ne.symm hδ0)))
      fun _ hβ ↦ (mem_firstTrapSet_iff.mp hβ).1.1.le

/-- Strict positivity $0 < \underline{\alpha}_0$. -/
theorem alphaZero_pos (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    0 < alphaZero g K₁ K₂ K₃ L δ :=
  lt_of_lt_of_le (div_pos (by linarith [h.one_lt_L]) (by linarith [h.one_lt_L]))
    h.div_sub_one_le_alphaZero

/-- Nonnegativity $0 \le \underline{\alpha}_0$. -/
theorem alphaZero_nonneg (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    0 ≤ alphaZero g K₁ K₂ K₃ L δ := h.alphaZero_pos.le

/-- Strict upper bound $\underline{\alpha}_0 < 1$. -/
theorem alphaZero_lt_one (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    alphaZero g K₁ K₂ K₃ L δ < 1 :=
  lt_of_le_of_lt h.alphaZero_le_div ((div_lt_one (by linarith [h.one_lt_L])).mpr (by linarith))

/-- When $0 < \delta$, every $\alpha \in (\underline{\alpha}_0, 1)$ belongs to `firstTrapSet`. -/
theorem mem_firstTrapSet_of_mem_Ioo_alphaZero (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (hδ : 0 < δ) {α : ℝ} (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    α ∈ firstTrapSet g K₁ K₂ K₃ L δ := by
  have hα_sInf : sInf (firstTrapSet g K₁ K₂ K₃ L δ) < α := by
    simpa [alphaZero_def, hδ.ne'] using hα.1
  obtain ⟨β₀, hβ₀_mem, hβ₀_lt⟩ := exists_lt_of_csInf_lt (h.nonempty_firstTrapSet hδ) hα_sInf
  rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hβ₀_mem ⊢
  obtain ⟨hβ₀_Ioo, hβ₀_left, hβ₀_right⟩ := hβ₀_mem
  have hβ₀_pos : 0 < β₀ :=
    lt_trans (div_pos (by linarith [h.one_lt_L]) (by linarith [h.one_lt_L])) hβ₀_Ioo.1
  refine ⟨⟨lt_trans hβ₀_Ioo.1 hβ₀_lt, hα.2⟩, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hμ, hrep⟩ := pbcMap_reparam_Ioo ⟨hβ₀_pos, hβ₀_Ioo.2⟩ ⟨hβ₀_lt, hα.2⟩ x
    rw [hrep]; nlinarith [hβ₀_left x hx, hx.1, hμ.1, sub_pos.mpr hμ.2]
  · obtain ⟨hμ, hrep⟩ := pbcMap_reparam_Ioo ⟨hβ₀_pos, hβ₀_Ioo.2⟩ ⟨hβ₀_lt, hα.2⟩ x
    rw [hrep]; nlinarith [hβ₀_right x hx, hx.2, hμ.1, sub_pos.mpr hμ.2]

/-- Strict inward step at $K_1 - \delta$ for $0 < \delta$ and
$\alpha \in (\underline{\alpha}_0, 1)$. -/
theorem pbcMap_K₁_sub_delta_mem_Ioo (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hδ : 0 < δ)
    {α : ℝ} (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    pbcMap g α (K₁ - δ) ∈ Set.Ioo (K₁ - δ) K₂ := by
  have hmem := h.mem_firstTrapSet_of_mem_Ioo_alphaZero hδ hα
  rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hmem
  obtain ⟨hα_L, hleft, _⟩ := hmem
  have hcoef : L * (1 - α) - α < 1 := by
    have hlt := (div_lt_iff₀ (by linarith [h.one_lt_L] : 0 < L + 1)).mp hα_L.1; nlinarith
  have hbd := pbcMap_sub_lt_of_lip h.isFixedPt_K₁ (sub_nonneg.mpr hα.2.le) hcoef
    (h.abs_map_sub_K₁_le_Icc ⟨le_rfl, by linarith [h.lt_K₂]⟩) (by linarith)
  exact ⟨hleft (K₁ - δ) ⟨le_rfl, by linarith [h.lt_K₂]⟩, by linarith [h.delta_lt_sub_K₂_K₁]⟩

/-- Strict inward step at $K_3 + \delta$ for $0 < \delta$ and
$\alpha \in (\underline{\alpha}_0, 1)$. -/
theorem pbcMap_K₃_add_delta_mem_Ioo (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) (hδ : 0 < δ)
    {α : ℝ} (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    pbcMap g α (K₃ + δ) ∈ Set.Ioo K₂ (K₃ + δ) := by
  have hmem := h.mem_firstTrapSet_of_mem_Ioo_alphaZero hδ hα
  rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hmem
  obtain ⟨hα_L, _, hright⟩ := hmem
  have hcoef : L * (1 - α) - α < 1 := by
    have hlt := (div_lt_iff₀ (by linarith [h.one_lt_L] : 0 < L + 1)).mp hα_L.1; nlinarith
  have hbd := sub_pbcMap_lt_of_lip h.isFixedPt_K₃ (sub_nonneg.mpr hα.2.le) hcoef
    (h.abs_K₃_sub_map_le_Icc ⟨by linarith [h.lt_K₃], le_rfl⟩) (by linarith)
  exact ⟨by linarith [h.delta_lt_sub_K₃_K₂], hright (K₃ + δ) ⟨by linarith [h.lt_K₃], le_rfl⟩⟩

/-- For $\alpha \in (\underline{\alpha}_0, 1)$, `pbcMap g α` maps $(K_1 - \delta, K_2)$ into
itself. -/
theorem mapsTo_pbcMap_Ioo_firstTrap_left (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioo (K₁ - δ) K₂) (Set.Ioo (K₁ - δ) K₂) := by
  rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
  · subst hδ0; rw [sub_zero]; exact h.mapsTo_pbcMap_Ioo_K₁_K₂ (by simpa [alphaZero_def] using hα)
  · have hmem := h.mem_firstTrapSet_of_mem_Ioo_alphaZero hδ hα
    rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hmem
    obtain ⟨hα_L, hleft, _⟩ := hmem
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have hcoef : L * (1 - α) - α < 1 := by
      have hlt := (div_lt_iff₀ (by linarith [h.one_lt_L] : 0 < L + 1)).mp hα_L.1; nlinarith
    intro x hx; refine ⟨hleft x ⟨hx.1.le, hx.2.le⟩, ?_⟩
    rcases lt_trichotomy x K₁ with hxK₁ | rfl | hK₁x
    · have hbd := pbcMap_sub_lt_of_lip h.isFixedPt_K₁ h1α.le hcoef (h.abs_map_sub_K₁_le hx) hxK₁
      linarith [hx.1, h.delta_lt_sub_K₂_K₁]
    · rw [pbcMap_of_isFixedPt h.isFixedPt_K₁]; exact h.lt_K₂
    · linarith [mul_neg_of_pos_of_neg h1α (h.sub_neg_Ioo_K₁_K₂ ⟨hK₁x, hx.2⟩),
        pbcMap_sub_self g α x, hx.2]

/-- For $\alpha \in (\underline{\alpha}_0, 1)$, `pbcMap g α` maps $(K_2, K_3 + \delta)$ into
itself. -/
theorem mapsTo_pbcMap_Ioo_firstTrap_right (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioo K₂ (K₃ + δ)) (Set.Ioo K₂ (K₃ + δ)) := by
  rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
  · subst hδ0; rw [add_zero]; exact h.mapsTo_pbcMap_Ioo_K₂_K₃ (by simpa [alphaZero_def] using hα)
  · have hmem := h.mem_firstTrapSet_of_mem_Ioo_alphaZero hδ hα
    rw [mem_firstTrapSet_iff_forall h.continuous h.lt_K₂ h.lt_K₃ h.delta_nonneg] at hmem
    obtain ⟨hα_L, _, hright⟩ := hmem
    have h1α : 0 < 1 - α := sub_pos.mpr hα.2
    have hcoef : L * (1 - α) - α < 1 := by
      have hlt := (div_lt_iff₀ (by linarith [h.one_lt_L] : 0 < L + 1)).mp hα_L.1; nlinarith
    intro x hx; refine ⟨?_, hright x ⟨hx.1.le, hx.2.le⟩⟩
    rcases lt_trichotomy x K₃ with hxK₃ | rfl | hK₃x
    · linarith [mul_pos h1α (h.sub_pos_Ioo_K₂_K₃ ⟨hx.1, hxK₃⟩), pbcMap_sub_self g α x, hx.1]
    · rw [pbcMap_of_isFixedPt h.isFixedPt_K₃]; exact h.lt_K₃
    · have hbd := sub_pbcMap_lt_of_lip h.isFixedPt_K₃ h1α.le hcoef (h.abs_K₃_sub_map_le hx) hK₃x
      linarith [hx.2, h.delta_lt_sub_K₃_K₂]

/-- For $\alpha \in (\underline{\alpha}_0, 1)$, `pbcMap g α` maps $(K_1 - \delta, K_3 + \delta)$
into itself. -/
theorem mapsTo_pbcMap_Ioo_firstTrap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) :
    Set.MapsTo (pbcMap g α) (Set.Ioo (K₁ - δ) (K₃ + δ)) (Set.Ioo (K₁ - δ) (K₃ + δ)) := by
  intro x hx; rcases lt_trichotomy x K₂ with hxK₂ | rfl | hK₂x
  · have hm := h.mapsTo_pbcMap_Ioo_firstTrap_left hα ⟨hx.1, hxK₂⟩
    exact ⟨hm.1, by linarith [hm.2, h.lt_K₃, h.delta_nonneg]⟩
  · rw [pbcMap_of_isFixedPt h.isFixedPt_K₂]
    exact ⟨by linarith [h.lt_K₂, h.delta_nonneg], by linarith [h.lt_K₃, h.delta_nonneg]⟩
  · have hm := h.mapsTo_pbcMap_Ioo_firstTrap_right hα ⟨hK₂x, hx.2⟩
    exact ⟨by linarith [hm.1, h.lt_K₂, h.delta_nonneg], hm.2⟩

/-- Convergence to $K_1$ from $x_0 \in (K_1 - \delta, K_2)$ under controls in
$[\alpha_*, \alpha^*]$ with $\underline{\alpha}_0 < \alpha_* \le \alpha^* < 1$. -/
theorem tendsto_K₁_of_mem_Ioo_firstTrap_Ico (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (K₁ - δ) K₂) : Filter.Tendsto x Filter.atTop (nhds K₁) := by
  have hx_mem : ∀ n : ℕ, x n ∈ Set.Ioo (K₁ - δ) K₂ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx.step_eq_pbcMap n]
      exact h.mapsTo_pbcMap_Ioo_firstTrap_left
        ⟨lt_of_lt_of_le hαStar.1 (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩ ih
  exact tendsto_sink_of_forall_mem_Ioo h.continuous h.isFixedPt_K₁ h.one_lt_L
    (fun y hy ↦ h.sub_pos_Ioo_K₀_K₁ ⟨by linarith [hy.1, h.delta_lt_sub_K₁_K₀], hy.2⟩)
    (fun y hy ↦ h.sub_neg_Ioo_K₁_K₂ hy)
    (fun y hy ↦ by simpa [abs_sub_comm K₁ y] using h.abs_map_sub_K₁_le hy)
    ⟨lt_of_le_of_lt h.div_sub_one_le_alphaZero hαStar.1, hαStar.2⟩ hαTop hαSeq hx hx_mem

/-- Convergence to $K_1$ from $x_0 \in (K_1 - \delta, K_2)$ for
$\alpha_* \in (\underline{\alpha}_0, 1)$ and $\alpha^* \in (\alpha_*, 1)$. -/
theorem tendsto_K₁_of_mem_Ioo_firstTrap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (K₁ - δ) K₂) : Filter.Tendsto x Filter.atTop (nhds K₁) :=
  h.tendsto_K₁_of_mem_Ioo_firstTrap_Ico hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0

/-- Convergence to $K_3$ from $x_0 \in (K_2, K_3 + \delta)$ under controls in
$[\alpha_*, \alpha^*]$ with $\underline{\alpha}_0 < \alpha_* \le \alpha^* < 1$. -/
theorem tendsto_K₃_of_mem_Ioo_firstTrap_Ico (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo K₂ (K₃ + δ)) : Filter.Tendsto x Filter.atTop (nhds K₃) := by
  have hx_mem : ∀ n : ℕ, x n ∈ Set.Ioo K₂ (K₃ + δ) := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx.step_eq_pbcMap n]
      exact h.mapsTo_pbcMap_Ioo_firstTrap_right
        ⟨lt_of_lt_of_le hαStar.1 (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩ ih
  exact tendsto_sink_of_forall_mem_Ioo h.continuous h.isFixedPt_K₃ h.one_lt_L
    (fun y hy ↦ h.sub_pos_Ioo_K₂_K₃ hy)
    (fun y hy ↦ h.sub_neg_upperIoo_K₃_K₄
      (mem_upperIoo.mpr ⟨hy.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hy.2)
        h.add_delta_coe_lt_K₄.le⟩))
    (fun y hy ↦ by simpa [abs_sub_comm K₃ (g y)] using h.abs_K₃_sub_map_le hy)
    ⟨lt_of_le_of_lt h.div_sub_one_le_alphaZero hαStar.1, hαStar.2⟩ hαTop hαSeq hx hx_mem

/-- Convergence to $K_3$ from $x_0 \in (K_2, K_3 + \delta)$ for
$\alpha_* \in (\underline{\alpha}_0, 1)$ and $\alpha^* \in (\alpha_*, 1)$. -/
theorem tendsto_K₃_of_mem_Ioo_firstTrap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo K₂ (K₃ + δ)) : Filter.Tendsto x Filter.atTop (nhds K₃) :=
  h.tendsto_K₃_of_mem_Ioo_firstTrap_Ico hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0

/-- Directional stabilization to $K_1$ starting in $[K_1 - \delta, K_2)$ above $L/(L+1)$. -/
theorem tendsto_K₁_of_gt_div (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α αBar : ℝ}
    {αSeq x : ℕ → ℝ} (hα : α ∈ Set.Ioo (L / (L + 1)) 1) (hαBar : αBar ∈ Set.Ico α 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc α αBar) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ico (K₁ - δ) K₂) : Filter.Tendsto x Filter.atTop (nhds K₁) := by
  have hα_zero : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_of_le_of_lt h.alphaZero_le_div hα.1, hα.2⟩
  rcases lt_trichotomy (x 0) K₁ with hlt | heq | hgt
  · have hα0 : αSeq 0 ∈ Set.Ioo (L / (L + 1)) 1 :=
      ⟨lt_of_lt_of_le hα.1 (hαSeq 0).1, lt_of_le_of_lt (hαSeq 0).2 hαBar.2⟩
    have hx1 : (fun k ↦ x (k + 1)) 0 ∈ Set.Ioo (K₁ - δ) K₂ := by
      dsimp only; rw [Nat.zero_add, hx.step_eq_pbcMap 0]
      have hm := h.mapsTo_pbcMap_Ico_K₁_sub_delta hα0 ⟨hx0.1, hlt⟩
      exact ⟨hm.1, lt_trans hm.2 h.lt_K₂⟩
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp
      (h.tendsto_K₁_of_mem_Ioo_firstTrap_Ico hα_zero hαBar (fun n ↦ hαSeq (n + 1)) (hx.shift 1) hx1)
  · have hconst : x = fun _ ↦ K₁ := by
      rw [hx.eq_pbcTraj, heq, ← (isPBCSolution_const_of_isFixedPt h.isFixedPt_K₁ αSeq).eq_pbcTraj]
    exact hconst ▸ tendsto_const_nhds
  · exact h.tendsto_K₁_of_mem_Ioo_firstTrap_Ico hα_zero hαBar hαSeq hx
      ⟨by linarith [h.delta_nonneg, hgt], hx0.2⟩

/-- Directional stabilization to $K_3$ starting in $(K_2, K_3 + \delta]$ above $L/(L+1)$. -/
theorem tendsto_K₃_of_gt_div (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α αBar : ℝ}
    {αSeq x : ℕ → ℝ} (hα : α ∈ Set.Ioo (L / (L + 1)) 1) (hαBar : αBar ∈ Set.Ico α 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc α αBar) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioc K₂ (K₃ + δ)) : Filter.Tendsto x Filter.atTop (nhds K₃) := by
  have hα_zero : α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_of_le_of_lt h.alphaZero_le_div hα.1, hα.2⟩
  rcases lt_trichotomy (x 0) K₃ with hlt | heq | hgt
  · exact h.tendsto_K₃_of_mem_Ioo_firstTrap_Ico hα_zero hαBar hαSeq hx
      ⟨hx0.1, by linarith [h.delta_nonneg, hlt]⟩
  · have hconst : x = fun _ ↦ K₃ := by
      rw [hx.eq_pbcTraj, heq, ← (isPBCSolution_const_of_isFixedPt h.isFixedPt_K₃ αSeq).eq_pbcTraj]
    exact hconst ▸ tendsto_const_nhds
  · have hα0 : αSeq 0 ∈ Set.Ioo (L / (L + 1)) 1 :=
      ⟨lt_of_lt_of_le hα.1 (hαSeq 0).1, lt_of_le_of_lt (hαSeq 0).2 hαBar.2⟩
    have hx1 : (fun k ↦ x (k + 1)) 0 ∈ Set.Ioo K₂ (K₃ + δ) := by
      dsimp only; rw [Nat.zero_add, hx.step_eq_pbcMap 0]
      have hm := h.mapsTo_pbcMap_Ioc_K₃_add_delta hα0 ⟨hgt, hx0.2⟩
      exact ⟨lt_trans h.lt_K₃ hm.1, hm.2⟩
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp
      (h.tendsto_K₃_of_mem_Ioo_firstTrap_Ico hα_zero hαBar (fun n ↦ hαSeq (n + 1)) (hx.shift 1) hx1)

/-- Stabilization to $K_1$ or $K_3$ from $[K_1 - \delta, K_2) \cup (K_2, K_3 + \delta]$ above
$L/(L+1)$. -/
theorem tendsto_K₁_or_K₃_of_gt_div (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α αBar : ℝ}
    {αSeq x : ℕ → ℝ} (hα : α ∈ Set.Ioo (L / (L + 1)) 1) (hαBar : αBar ∈ Set.Ico α 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc α αBar) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ico (K₁ - δ) K₂ ∪ Set.Ioc K₂ (K₃ + δ)) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) :=
  hx0.imp (h.tendsto_K₁_of_gt_div hα hαBar hαSeq hx) (h.tendsto_K₃_of_gt_div hα hαBar hαSeq hx)

/-! ### 3. Global Basin Extension Under One-Sided No-Overshoot Conditions -/

/-- Nonemptiness of the image `pbcMap g α '' Set.Ioo K₀ (K₁ - δ)`. -/
theorem nonempty_image_pbcMap_Ioo_K₀_sub_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (α : ℝ) : (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)).Nonempty :=
  (Set.nonempty_Ioo.mpr (by linarith [h.delta_lt_sub_K₁_K₀])).image _

/-- Upper boundedness of `pbcMap g α '' Set.Ioo K₀ (K₁ - δ)`. -/
theorem bddAbove_image_pbcMap_Ioo_K₀_sub_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (α : ℝ) : BddAbove (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)) :=
  (isCompact_Icc.image (continuous_pbcMap h.continuous α)).bddAbove.mono
    (Set.image_mono Set.Ioo_subset_Icc_self)

/-- Lower boundedness of `pbcMap g α '' Set.Ioo K₀ (K₁ - δ)`. -/
theorem bddBelow_image_pbcMap_Ioo_K₀_sub_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (α : ℝ) : BddBelow (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)) :=
  (isCompact_Icc.image (continuous_pbcMap h.continuous α)).bddBelow.mono
    (Set.image_mono Set.Ioo_subset_Icc_self)

/-- Nonemptiness of `pbcMap g α '' upperIoo (K₃ + δ) K₄`. -/
theorem nonempty_image_pbcMap_upperIoo_add_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    (α : ℝ) : (pbcMap g α '' upperIoo (K₃ + δ) K₄).Nonempty :=
  (upperIoo_nonempty h.add_delta_coe_lt_K₄).image _

/-- Lower boundedness of `pbcMap g α '' upperIoo (K₃ + δ) K₄` for $\alpha \in [0, 1]$. -/
theorem bddBelow_image_pbcMap_upperIoo_add_delta (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) : BddBelow (pbcMap g α '' upperIoo (K₃ + δ) K₄) := by
  refine ⟨K₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' := mem_upperIoo.mp hx
  have hK₀x : K₀ < x := by linarith [h.lt_K₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hx'.1]
  have hgK₀ := h.K₀_lt_map (mem_upperIoo.mpr ⟨hK₀x, hx'.2⟩)
  rw [pbcMap_apply]; nlinarith [hα.1, sub_nonneg.mpr hα.2]

/-- Any PBC trajectory entering $[K_1 - \delta, K_3 + \delta]$ at step $N$ under controls in
$[\alpha_*, \alpha^*]$ ($\underline{\alpha}_0 < \alpha_* \le \alpha^* < 1$) converges to $K_1$,
$K_3$, or hits $K_2$ in finitely many steps and stays at $K_2$. -/
theorem tendsto_of_mem_Icc_firstTrap (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x) {N : ℕ}
    (hxN : x N ∈ Set.Icc (K₁ - δ) (K₃ + δ)) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) ∨
      (∃ M : ℕ, x M = K₂ ∧ Filter.Tendsto x Filter.atTop (nhds K₂)) := by
  have hαN : αSeq N ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_of_lt_of_le hαStar.1 (hαSeq N).1, lt_of_le_of_lt (hαSeq N).2 hαTop.2⟩
  rcases eq_or_lt_of_le hxN.1 with heq₁ | hgt₁
  · rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
    · left
      have hconst : (fun k ↦ x (k + N)) = fun _ ↦ K₁ := by
        rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, show x N = K₁ by linarith,
          ← (isPBCSolution_const_of_isFixedPt h.isFixedPt_K₁ _).eq_pbcTraj]
      exact (Filter.tendsto_add_atTop_iff_nat N).mp (hconst ▸ tendsto_const_nhds)
    · left
      have hmem1 : (fun k ↦ x (k + (N + 1))) 0 ∈ Set.Ioo (K₁ - δ) K₂ := by
        dsimp only; rw [Nat.zero_add, hx.step_eq_pbcMap N, ← heq₁]
        exact h.pbcMap_K₁_sub_delta_mem_Ioo hδ hαN
      exact (Filter.tendsto_add_atTop_iff_nat (N + 1)).mp
        (h.tendsto_K₁_of_mem_Ioo_firstTrap_Ico hαStar hαTop (fun k ↦ hαSeq (k + (N + 1)))
          (hx.shift (N + 1)) hmem1)
  · rcases lt_trichotomy (x N) K₂ with hlt₂ | heq₂ | hgt₂
    · left
      have hmem0 : (fun k ↦ x (k + N)) 0 ∈ Set.Ioo (K₁ - δ) K₂ := by
        dsimp only; rw [Nat.zero_add]; exact ⟨hgt₁, hlt₂⟩
      exact (Filter.tendsto_add_atTop_iff_nat N).mp
        (h.tendsto_K₁_of_mem_Ioo_firstTrap_Ico hαStar hαTop (fun k ↦ hαSeq (k + N))
          (hx.shift N) hmem0)
    · right; right
      have hconst : (fun k ↦ x (k + N)) = fun _ ↦ K₂ := by
        rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, heq₂,
          ← (isPBCSolution_const_of_isFixedPt h.isFixedPt_K₂ _).eq_pbcTraj]
      exact ⟨N, heq₂, (Filter.tendsto_add_atTop_iff_nat N).mp (hconst ▸ tendsto_const_nhds)⟩
    · rcases eq_or_lt_of_le hxN.2 with heq₃ | hlt₃
      · rcases eq_or_lt_of_le h.delta_nonneg with hδ0 | hδ
        · right; left
          have hconst : (fun k ↦ x (k + N)) = fun _ ↦ K₃ := by
            rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, show x N = K₃ by linarith,
              ← (isPBCSolution_const_of_isFixedPt h.isFixedPt_K₃ _).eq_pbcTraj]
          exact (Filter.tendsto_add_atTop_iff_nat N).mp (hconst ▸ tendsto_const_nhds)
        · right; left
          have hmem1 : (fun k ↦ x (k + (N + 1))) 0 ∈ Set.Ioo K₂ (K₃ + δ) := by
            dsimp only; rw [Nat.zero_add, hx.step_eq_pbcMap N, heq₃]
            exact h.pbcMap_K₃_add_delta_mem_Ioo hδ hαN
          exact (Filter.tendsto_add_atTop_iff_nat (N + 1)).mp
            (h.tendsto_K₃_of_mem_Ioo_firstTrap_Ico hαStar hαTop (fun k ↦ hαSeq (k + (N + 1)))
              (hx.shift (N + 1)) hmem1)
      · right; left
        have hmem0 : (fun k ↦ x (k + N)) 0 ∈ Set.Ioo K₂ (K₃ + δ) := by
          dsimp only; rw [Nat.zero_add]; exact ⟨hgt₂, hlt₃⟩
        exact (Filter.tendsto_add_atTop_iff_nat N).mp
          (h.tendsto_K₃_of_mem_Ioo_firstTrap_Ico hαStar hαTop (fun k ↦ hαSeq (k + N))
            (hx.shift N) hmem0)

/-- Any PBC trajectory eventually remaining in $(K_0, K_1 - \delta)$ converges to $K_1$. -/
theorem tendsto_K₁_of_forall_mem_left (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x) {N : ℕ}
    (hleft : ∀ k : ℕ, x (k + N) ∈ Set.Ioo K₀ (K₁ - δ)) :
    Filter.Tendsto x Filter.atTop (nhds K₁) := by
  let y : ℕ → ℝ := fun k ↦ x (k + N)
  have hy_mono : Monotone y := monotone_nat_of_le_succ fun k ↦ by
    have h1α : 0 < 1 - αSeq (k + N) := sub_pos.mpr (lt_of_le_of_lt (hαSeq (k + N)).2 hαTop.2)
    have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨(hleft k).1, by linarith [(hleft k).2, h.delta_nonneg]⟩
    have hp : x (k + N) ≤ x (k + N + 1) := by
      linarith [mul_pos h1α hdisp, hx.step_eq_pbcMap (k + N),
        pbcMap_sub_self g (αSeq (k + N)) (x (k + N))]
    simpa only [y, Nat.add_right_comm k 1 N] using hp
  have hy_bdd : BddAbove (Set.range y) := ⟨K₁ - δ, by rintro _ ⟨k, rfl⟩; exact (hleft k).2.le⟩
  have hy_lim := tendsto_atTop_ciSup hy_mono hy_bdd
  have hαStar_pos : 0 < αStar := lt_trans h.alphaZero_pos hαStar.1
  have hfix := isFixedPt_of_tendsto_isPBCSolution h.continuous (hx.shift N)
    ⟨lt_of_lt_of_le hαStar_pos hαTop.1, hαTop.2⟩
    (fun k ↦ ⟨le_trans hαStar_pos.le (hαSeq (k + N)).1, (hαSeq (k + N)).2⟩) hy_lim
  have hle_sub : ⨆ k, y k ≤ K₁ - δ := ciSup_le fun k ↦ (hleft k).2.le
  have hmem_upper : ⨆ k, y k ∈ upperIoo K₀ K₄ :=
    mem_upperIoo.mpr ⟨lt_of_lt_of_le (hleft 0).1 (le_ciSup hy_bdd 0),
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr
        (by linarith [hle_sub, h.delta_nonneg, h.lt_K₂, h.lt_K₃])) h.coe_lt_K₄⟩
  rcases (h.isFixedPt_iff_of_mem_upperIoo hmem_upper).mp hfix with heq | heq | heq
  · rw [heq] at hy_lim; exact (Filter.tendsto_add_atTop_iff_nat N).mp hy_lim
  · exact False.elim (by linarith [hle_sub, h.delta_nonneg, h.lt_K₂])
  · exact False.elim (by linarith [hle_sub, h.delta_nonneg, h.lt_K₂, h.lt_K₃])

/-- Any PBC trajectory eventually remaining in `upperIoo (K₃ + δ) K₄` converges to $K_3$. -/
theorem tendsto_K₃_of_forall_mem_right (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x) {N : ℕ}
    (hright : ∀ k : ℕ, x (k + N) ∈ upperIoo (K₃ + δ) K₄) :
    Filter.Tendsto x Filter.atTop (nhds K₃) := by
  let y : ℕ → ℝ := fun k ↦ x (k + N)
  have hy_anti : Antitone y := antitone_nat_of_succ_le fun k ↦ by
    have h1α : 0 < 1 - αSeq (k + N) := sub_pos.mpr (lt_of_le_of_lt (hαSeq (k + N)).2 hαTop.2)
    have hrk := mem_upperIoo.mp (hright k)
    have hdisp := h.sub_neg_upperIoo_K₃_K₄
      (mem_upperIoo.mpr ⟨by linarith [hrk.1, h.delta_nonneg], hrk.2⟩)
    have hn : x (k + N + 1) ≤ x (k + N) := by
      linarith [mul_neg_of_pos_of_neg h1α hdisp, hx.step_eq_pbcMap (k + N),
        pbcMap_sub_self g (αSeq (k + N)) (x (k + N))]
    simpa only [y, Nat.add_right_comm k 1 N] using hn
  have hy_bdd : BddBelow (Set.range y) :=
    ⟨K₃ + δ, by rintro _ ⟨k, rfl⟩; exact (mem_upperIoo.mp (hright k)).1.le⟩
  have hy_lim := tendsto_atTop_ciInf hy_anti hy_bdd
  have hαStar_pos : 0 < αStar := lt_trans h.alphaZero_pos hαStar.1
  have hfix := isFixedPt_of_tendsto_isPBCSolution h.continuous (hx.shift N)
    ⟨lt_of_lt_of_le hαStar_pos hαTop.1, hαTop.2⟩
    (fun k ↦ ⟨le_trans hαStar_pos.le (hαSeq (k + N)).1, (hαSeq (k + N)).2⟩) hy_lim
  have hge_add : K₃ + δ ≤ ⨅ k, y k := le_ciInf fun k ↦ (mem_upperIoo.mp (hright k)).1.le
  have hmem_upper : ⨅ k, y k ∈ upperIoo K₀ K₄ :=
    mem_upperIoo.mpr ⟨by linarith [hge_add, h.delta_nonneg, h.lt_K₁, h.lt_K₂, h.lt_K₃],
      lt_of_le_of_lt (WithTop.coe_le_coe.mpr (ciInf_le hy_bdd 0))
        (mem_upperIoo.mp (hright 0)).2⟩
  rcases (h.isFixedPt_iff_of_mem_upperIoo hmem_upper).mp hfix with heq | heq | heq
  · exact False.elim (by linarith [hge_add, h.delta_nonneg, h.lt_K₂, h.lt_K₃])
  · exact False.elim (by linarith [hge_add, h.delta_nonneg, h.lt_K₃])
  · rw [heq] at hy_lim; exact (Filter.tendsto_add_atTop_iff_nat N).mp hy_lim

/-- Complete classification of PBC trajectories starting in `upperIoo K₀ K₄` under the one-sided
no-overshoot condition. -/
theorem tendsto_K₁_or_K₃_or_hit_K₂_of_or_cond (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hcond : ∀ α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1,
      sSup (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)) < K₃ + δ ∨
        K₁ - δ < sInf (pbcMap g α '' upperIoo (K₃ + δ) K₄))
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo K₀ K₄) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) ∨
      (∃ N : ℕ, x N = K₂ ∧ Filter.Tendsto x Filter.atTop (nhds K₂)) := by
  by_cases hhit : ∃ N : ℕ, x N ∈ Set.Icc (K₁ - δ) (K₃ + δ)
  · obtain ⟨N, hxN⟩ := hhit; exact h.tendsto_of_mem_Icc_firstTrap hαStar hαTop hαSeq hx hxN
  · push Not at hhit
    have hαStar_pos : 0 < αStar := lt_trans h.alphaZero_pos hαStar.1
    have hx_upper : ∀ n : ℕ, x n ∈ upperIoo K₀ K₄ := fun n ↦ by
      induction n with
      | zero => exact hx0
      | succ n ih =>
        rw [hx.step_eq_pbcMap n]
        exact h.mapsTo_pbcMap_upperIoo
          ⟨lt_of_lt_of_le hαStar_pos (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩ ih
    have hsplit : ∀ n : ℕ, x n ∈ Set.Ioo K₀ (K₁ - δ) ∨ x n ∈ upperIoo (K₃ + δ) K₄ := fun n ↦
      (lt_or_ge (x n) (K₁ - δ)).imp (fun hlt ↦ ⟨(mem_upperIoo.mp (hx_upper n)).1, hlt⟩)
        (fun hge ↦ mem_upperIoo.mpr ⟨not_le.mp fun hle ↦ hhit n ⟨hge, hle⟩,
          (mem_upperIoo.mp (hx_upper n)).2⟩)
    let β₀ : ℝ := (alphaZero g K₁ K₂ K₃ L δ + αStar) / 2
    have hβ₀ : β₀ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
      ⟨by dsimp [β₀]; linarith [hαStar.1], by dsimp [β₀]; linarith [hαStar.1, hαStar.2]⟩
    have hβ₀_pos : 0 < β₀ := lt_trans h.alphaZero_pos hβ₀.1
    have hβ₀_le : ∀ n : ℕ, β₀ ≤ αSeq n := fun n ↦
      le_trans (by dsimp [β₀]; linarith [hαStar.1]) (hαSeq n).1
    rcases hcond β₀ hβ₀ with hsup | hinf
    · have hstay_left : ∀ n : ℕ, x n ∈ Set.Ioo K₀ (K₁ - δ) → x (n + 1) ∈ Set.Ioo K₀ (K₁ - δ) := by
        intro n hxn
        have hdisp := (h.sub_pos_Ioo_K₀_K₁ ⟨hxn.1, by linarith [hxn.2, h.delta_nonneg]⟩).le
        have hmono : pbcMap g (αSeq n) (x n) ≤ pbcMap g β₀ (x n) := by
          have hid : pbcMap g β₀ (x n) - pbcMap g (αSeq n) (x n) =
              (αSeq n - β₀) * (g (x n) - x n) := by rw [pbcMap_apply, pbcMap_apply]; ring
          linarith [mul_nonneg (sub_nonneg.mpr (hβ₀_le n)) hdisp]
        have hlt_add : x (n + 1) < K₃ + δ := by
          rw [hx.step_eq_pbcMap n]
          exact lt_of_le_of_lt (le_trans hmono
            (le_csSup (h.bddAbove_image_pbcMap_Ioo_K₀_sub_delta β₀)
              (Set.mem_image_of_mem _ hxn))) hsup
        exact (hsplit (n + 1)).resolve_right fun hr ↦ not_lt_of_ge (mem_upperIoo.mp hr).1.le hlt_add
      by_cases hex : ∃ N : ℕ, x N ∈ Set.Ioo K₀ (K₁ - δ)
      · obtain ⟨N, hN⟩ := hex
        have hall : ∀ k : ℕ, x (k + N) ∈ Set.Ioo K₀ (K₁ - δ) := fun k ↦ by
          induction k with
          | zero => simpa using hN
          | succ k ih => simpa only [Nat.add_right_comm k 1 N] using hstay_left (k + N) ih
        exact Or.inl (h.tendsto_K₁_of_forall_mem_left hαStar hαTop hαSeq hx hall)
      · push Not at hex
        exact Or.inr (Or.inl (h.tendsto_K₃_of_forall_mem_right (N := 0) hαStar hαTop hαSeq hx
          fun k ↦ by simpa using (hsplit k).resolve_left (hex k)))
    · have hstay_right :
          ∀ n : ℕ, x n ∈ upperIoo (K₃ + δ) K₄ → x (n + 1) ∈ upperIoo (K₃ + δ) K₄ := by
        intro n hxn
        have hxn' := mem_upperIoo.mp hxn
        have hdisp : 0 ≤ x n - g (x n) := by
          linarith [h.sub_neg_upperIoo_K₃_K₄
            (mem_upperIoo.mpr ⟨by linarith [hxn'.1, h.delta_nonneg], hxn'.2⟩)]
        have hmono : pbcMap g β₀ (x n) ≤ pbcMap g (αSeq n) (x n) := by
          have hid : pbcMap g (αSeq n) (x n) - pbcMap g β₀ (x n) =
              (αSeq n - β₀) * (x n - g (x n)) := by rw [pbcMap_apply, pbcMap_apply]; ring
          linarith [mul_nonneg (sub_nonneg.mpr (hβ₀_le n)) hdisp]
        have hgt_sub : K₁ - δ < x (n + 1) := by
          rw [hx.step_eq_pbcMap n]
          exact lt_of_lt_of_le hinf (le_trans
            (csInf_le (h.bddBelow_image_pbcMap_upperIoo_add_delta ⟨hβ₀_pos.le, hβ₀.2.le⟩)
              (Set.mem_image_of_mem _ hxn)) hmono)
        exact (hsplit (n + 1)).resolve_left fun hl ↦ not_lt_of_ge hl.2.le hgt_sub
      by_cases hex : ∃ N : ℕ, x N ∈ upperIoo (K₃ + δ) K₄
      · obtain ⟨N, hN⟩ := hex
        have hall : ∀ k : ℕ, x (k + N) ∈ upperIoo (K₃ + δ) K₄ := fun k ↦ by
          induction k with
          | zero => simpa using hN
          | succ k ih => simpa only [Nat.add_right_comm k 1 N] using hstay_right (k + N) ih
        exact Or.inr (Or.inl (h.tendsto_K₃_of_forall_mem_right hαStar hαTop hαSeq hx hall))
      · push Not at hex
        exact Or.inl (h.tendsto_K₁_of_forall_mem_left (N := 0) hαStar hαTop hαSeq hx
          fun k ↦ by simpa using (hsplit k).resolve_right (hex k))

/-- Repaired convergence to an equilibrium from every $x_0 \in (K_0, K_4)$ under the one-sided
no-overshoot condition on $(K_0, K_1 - \delta)$ and `upperIoo (K₃ + δ) K₄`. -/
theorem tendsto_isFixedPt_of_or_cond (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hcond : ∀ α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1,
      sSup (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)) < K₃ + δ ∨
        K₁ - δ < sInf (pbcMap g α '' upperIoo (K₃ + δ) K₄))
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo K₀ K₄) :
    ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) := by
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_or_cond hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hcond hx hx0
    with h₁ | h₃ | ⟨_, _, h₂⟩
  · exact ⟨K₁, h.isFixedPt_K₁, h₁⟩
  · exact ⟨K₃, h.isFixedPt_K₃, h₃⟩
  · exact ⟨K₂, h.isFixedPt_K₂, h₂⟩

/-- Repaired convergence to $K_1$ or $K_3$ under the one-sided no-overshoot condition for every
PBC trajectory starting in $(K_0, K_4)$ that avoids $K_2$. -/
theorem tendsto_K₁_or_K₃_of_or_cond (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hcond : ∀ α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1,
      sSup (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)) < K₃ + δ ∨
        K₁ - δ < sInf (pbcMap g α '' upperIoo (K₃ + δ) K₄))
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo K₀ K₄) (hne : ∀ n : ℕ, x n ≠ K₂) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) := by
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_or_cond hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hcond hx hx0
    with h₁ | h₃ | ⟨N, hN, _⟩
  · exact Or.inl h₁
  · exact Or.inr h₃
  · exact False.elim (hne N hN)

end FirstTrap

end IsFourEquilibriaMap

/-! ### 4. Erratum 1 Counterexample for Finite $K_4$ -/

/-- Explicit continuous piecewise-linear map on $\mathbb{R}$ satisfying `IsFourEquilibriaMap` on
$[0, 4)$ and escaping to $+\infty$ from $x_0 \ge 5$ under PBC controls bounded away from $1$. -/
noncomputable def erratum1Map (x : ℝ) : ℝ :=
  if x ≤ 0 then 0
  else if x ≤ 1 then x + (1 / 2) * min x (1 - x)
  else if x ≤ 2 then x - (1 / 2) * min (x - 1) (2 - x)
  else if x ≤ 3 then x + (1 / 2) * min (x - 2) (3 - x)
  else if x ≤ 4 then 3
  else if x ≤ 5 then 3 * x - 9
  else x + 1

/-- Unapplied definitional unfolding of `erratum1Map`. -/
lemma erratum1Map_def :
    erratum1Map = fun x ↦
      if x ≤ 0 then 0 else if x ≤ 1 then x + (1 / 2) * min x (1 - x)
      else if x ≤ 2 then x - (1 / 2) * min (x - 1) (2 - x)
      else if x ≤ 3 then x + (1 / 2) * min (x - 2) (3 - x)
      else if x ≤ 4 then 3 else if x ≤ 5 then 3 * x - 9 else x + 1 := by rfl

@[simp, grind =]
lemma erratum1Map_apply (x : ℝ) :
    erratum1Map x =
      if x ≤ 0 then 0 else if x ≤ 1 then x + (1 / 2) * min x (1 - x)
      else if x ≤ 2 then x - (1 / 2) * min (x - 1) (2 - x)
      else if x ≤ 3 then x + (1 / 2) * min (x - 2) (3 - x)
      else if x ≤ 4 then 3 else if x ≤ 5 then 3 * x - 9 else x + 1 := by rfl

/-- On $[5, \infty)$, `erratum1Map x = x + 1`. -/
lemma erratum1Map_of_ge_five {x : ℝ} (hx : 5 ≤ x) : erratum1Map x = x + 1 := by
  rw [erratum1Map_apply]; split_ifs <;> linarith

/-- On $[5, \infty)$, `pbcMap erratum1Map v x = x + (1 - v)`. -/
lemma pbcMap_erratum1Map_of_ge_five {x : ℝ} (hx : 5 ≤ x) (v : ℝ) :
    pbcMap erratum1Map v x = x + (1 - v) := by
  rw [pbcMap_apply, erratum1Map_of_ge_five hx]; ring

/-- Continuity of `erratum1Map` on $\mathbb{R}$. -/
theorem continuous_erratum1Map : Continuous erratum1Map := by
  rw [erratum1Map_def]
  refine continuous_const.if_le ((continuous_id.add (continuous_const.mul
    (continuous_id.min (continuous_const.sub continuous_id)))).if_le
    ((continuous_id.sub (continuous_const.mul ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id)))).if_le
      ((continuous_id.add (continuous_const.mul ((continuous_id.sub continuous_const).min
        (continuous_const.sub continuous_id)))).if_le
        (continuous_const.if_le (((continuous_const.mul continuous_id).sub continuous_const).if_le
          (continuous_id.add continuous_const) continuous_id continuous_const
          fun x hx ↦ by subst hx; norm_num)
          continuous_id continuous_const fun x hx ↦ by subst hx; norm_num)
        continuous_id continuous_const fun x hx ↦ by subst hx; norm_num)
      continuous_id continuous_const fun x hx ↦ by subst hx; norm_num)
    continuous_id continuous_const fun x hx ↦ by subst hx; norm_num)
    continuous_id continuous_const fun x hx ↦ by subst hx; norm_num

private lemma erratum1Map_of_Ioc_zero_one {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) :
    erratum1Map x = x + (1 / 2) * min x (1 - x) := by
  rw [erratum1Map_apply]; split_ifs <;> linarith

private lemma erratum1Map_of_Ioc_one_two {x : ℝ} (h1 : 1 < x) (h2 : x ≤ 2) :
    erratum1Map x = x - (1 / 2) * min (x - 1) (2 - x) := by
  rw [erratum1Map_apply]; split_ifs <;> linarith

private lemma erratum1Map_of_Ioc_two_three {x : ℝ} (h2 : 2 < x) (h3 : x ≤ 3) :
    erratum1Map x = x + (1 / 2) * min (x - 2) (3 - x) := by
  rw [erratum1Map_apply]; split_ifs <;> linarith

private lemma erratum1Map_of_Ioc_three_four {x : ℝ} (h3 : 3 < x) (h4 : x ≤ 4) :
    erratum1Map x = 3 := by
  rw [erratum1Map_apply]; split_ifs <;> linarith

/-- `erratum1Map` satisfies `IsFourEquilibriaMap` on $[0, 4)$ with $L = 3/2$ and $\delta = 0$. -/
theorem isFourEquilibriaMap_erratum1Map :
    IsFourEquilibriaMap erratum1Map 0 1 2 3 ((4 : ℝ) : WithTop ℝ) (3 / 2) 0 := by
  rw [isFourEquilibriaMap_iff]
  refine ⟨continuous_erratum1Map, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, by norm_num, ?_, ⟨?_, ?_⟩⟩
  · intro x hx; rw [upperIco_coe] at hx ⊢
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [erratum1Map_apply]; norm_num
    · rcases le_or_gt x 1 with h1 | h1
      · rw [erratum1Map_of_Ioc_zero_one hx0 h1]
        have := le_min hx0.le (by linarith : 0 ≤ 1 - x); have := min_le_right x (1 - x)
        exact ⟨by linarith, by linarith⟩
      · rcases le_or_gt x 2 with h2 | h2
        · rw [erratum1Map_of_Ioc_one_two h1 h2]
          have := le_min (by linarith : 0 ≤ x - 1) (by linarith : 0 ≤ 2 - x)
          have := min_le_left (x - 1) (2 - x); exact ⟨by linarith, by linarith⟩
        · rcases le_or_gt x 3 with h3 | h3
          · rw [erratum1Map_of_Ioc_two_three h2 h3]
            have := le_min (by linarith : 0 ≤ x - 2) (by linarith : 0 ≤ 3 - x)
            have := min_le_right (x - 2) (3 - x); exact ⟨by linarith, by linarith⟩
          · rw [erratum1Map_of_Ioc_three_four h3 hx.2.le]; norm_num
  · exact ⟨by norm_num, by norm_num, by norm_num, WithTop.coe_lt_coe.mpr (by norm_num)⟩
  · simp only [erratum1Map_apply]; norm_num
  · intro x hx; rw [upperIoo_coe] at hx
    rcases le_or_gt x 1 with h1 | h1
    · rw [erratum1Map_of_Ioc_zero_one hx.1 h1]
      have := le_min hx.1.le (sub_nonneg.mpr h1); linarith [hx.1]
    · rcases le_or_gt x 2 with h2 | h2
      · rw [erratum1Map_of_Ioc_one_two h1 h2]; have := min_le_left (x - 1) (2 - x); linarith
      · rcases le_or_gt x 3 with h3 | h3
        · rw [erratum1Map_of_Ioc_two_three h2 h3]
          have := le_min (by linarith : 0 ≤ x - 2) (sub_nonneg.mpr h3); linarith
        · rw [erratum1Map_of_Ioc_three_four h3 hx.2.le]; norm_num
  · intro x hx; rw [erratum1Map_of_Ioc_zero_one hx.1 hx.2.le]
    linarith [lt_min hx.1 (sub_pos.mpr hx.2)]
  · intro x hx; rw [erratum1Map_of_Ioc_one_two hx.1 hx.2.le]
    linarith [lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  · intro x hx; rw [erratum1Map_of_Ioc_two_three hx.1 hx.2.le]
    linarith [lt_min (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  · intro x hx; rw [upperIoo_coe] at hx
    rw [erratum1Map_of_Ioc_three_four hx.1 hx.2.le]; linarith [hx.1]
  · exact ⟨le_rfl, by norm_num, by norm_num, by norm_num, WithTop.coe_lt_coe.mpr (by norm_num)⟩
  · intro x hx; rw [sub_zero] at hx
    rw [erratum1Map_of_Ioc_one_two hx.1 hx.2.le, abs_sub_comm 1 x, abs_of_pos (sub_pos.mpr hx.1)]
    have := le_min (by linarith [hx.1] : 0 ≤ x - 1) (by linarith [hx.2] : 0 ≤ 2 - x)
    have := min_le_left (x - 1) (2 - x); exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro x hx; rw [add_zero] at hx
    rw [erratum1Map_of_Ioc_two_three hx.1 hx.2.le, abs_of_neg (sub_neg.mpr hx.2), neg_sub]
    have := le_min (by linarith [hx.1] : 0 ≤ x - 2) (by linarith [hx.2] : 0 ≤ 3 - x)
    have := min_le_right (x - 2) (3 - x); exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Left no-overshoot inequality on $(0, 1)$ for `erratum1Map`. -/
theorem erratum1Map_sSup_Ioo_lt {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    sSup (pbcMap erratum1Map α '' Set.Ioo 0 (1 - 0)) < 3 + 0 := by
  have hne := isFourEquilibriaMap_erratum1Map.nonempty_image_pbcMap_Ioo_K₀_sub_delta α
  refine lt_of_le_of_lt (csSup_le hne ?_) (by norm_num : (1 : ℝ) < 3 + 0)
  rintro _ ⟨x, hx, rfl⟩; rw [sub_zero] at hx
  have hg_le : erratum1Map x ≤ 1 := by
    rw [erratum1Map_of_Ioc_zero_one hx.1 hx.2.le]
    have := min_le_right x (1 - x); linarith [hx.2]
  rw [pbcMap_apply]; nlinarith [hα.1, sub_nonneg.mpr hα.2, hx.2]

/-- Right no-overshoot inequality on $(3, \infty)$ for `erratum1Map`. -/
theorem erratum1Map_lt_sInf_Ioi {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    1 - 0 < sInf (pbcMap erratum1Map α '' Set.Ioi (3 + 0)) := by
  have hne : (pbcMap erratum1Map α '' Set.Ioi (3 + 0)).Nonempty :=
    ⟨pbcMap erratum1Map α 4, 4, by norm_num, rfl⟩
  refine lt_of_lt_of_le (by norm_num : (1 : ℝ) - 0 < 3) (le_csInf hne ?_)
  rintro _ ⟨x, hx, rfl⟩; have hx3 : 3 < x := by simpa using hx
  have hg_ge : 3 ≤ erratum1Map x := by
    rw [erratum1Map_apply]; split_ifs <;> linarith
  rw [pbcMap_apply]; nlinarith [hα.1, sub_nonneg.mpr hα.2]

/-- Linear escape lower bound from $x_0 \ge 5$ for `erratum1Map`. -/
theorem le_of_isPBCSolution_erratum1Map {αSeq x : ℕ → ℝ} {αTop : ℝ}
    (hx : IsPBCSolution erratum1Map αSeq x) (hαTop : αTop < 1) (hα : ∀ n : ℕ, αSeq n ≤ αTop)
    (hx0 : 5 ≤ x 0) (n : ℕ) : 5 + (n : ℝ) * (1 - αTop) ≤ x n := by
  induction n with
  | zero => simp [hx0]
  | succ n ih =>
    have hn_nonneg : 0 ≤ (n : ℝ) * (1 - αTop) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
    rw [hx.step_eq_pbcMap n, pbcMap_erratum1Map_of_ge_five (by linarith),
      Nat.cast_add, Nat.cast_one]
    linarith [hα n]

/-- Divergence to $+\infty$ from $x_0 \ge 5$ for `erratum1Map` under controls $\le \alpha^* < 1$. -/
theorem tendsto_atTop_of_isPBCSolution_erratum1Map {αSeq x : ℕ → ℝ} {αTop : ℝ}
    (hx : IsPBCSolution erratum1Map αSeq x) (hαTop : αTop < 1) (hα : ∀ n : ℕ, αSeq n ≤ αTop)
    (hx0 : 5 ≤ x 0) : Filter.Tendsto x Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (le_of_isPBCSolution_erratum1Map hx hαTop hα hx0)
    (Filter.tendsto_atTop_add_const_left _ 5
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hαTop)))

/-- Disproof of the unguarded $x_0 > 0$ conclusion when $K_4 < \infty$: `erratum1Map` satisfies
`IsFourEquilibriaMap` on $[0, 4)$ and both unguarded one-sided no-overshoot bounds on
$(K_0, K_1 - \delta)$ and $(K_3 + \delta, \infty)$ for all $\alpha \in (\underline{\alpha}_0, 1)$,
yet diverges to $+\infty$ from $x_0 = 5 > K_0$. -/
theorem erratum1_fourEquilibria_printed_unbounded_domain_false :
    ∃ (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ K₄ L δ : ℝ),
      IsFourEquilibriaMap g K₀ K₁ K₂ K₃ (K₄ : WithTop ℝ) L δ ∧
      (∀ α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1,
        sSup (pbcMap g α '' Set.Ioo K₀ (K₁ - δ)) < K₃ + δ ∧
          K₁ - δ < sInf (pbcMap g α '' Set.Ioi (K₃ + δ))) ∧
      ∃ x₀ ∈ Set.Ioi K₀, x₀ ≠ K₂ ∧
        ∀ αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1,
          ∀ αTop ∈ Set.Ioo αStar 1,
            ∀ αSeq : ℕ → ℝ, (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) →
              ∀ x : ℕ → ℝ, IsPBCSolution g αSeq x → x 0 = x₀ →
                ¬ ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧
                  Filter.Tendsto x Filter.atTop (nhds xLim) := by
  refine ⟨erratum1Map, 0, 1, 2, 3, 4, 3 / 2, 0, isFourEquilibriaMap_erratum1Map, ?_,
    5, by norm_num, by norm_num, ?_⟩
  · intro α hα
    have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans isFourEquilibriaMap_erratum1Map.alphaZero_nonneg hα.1.le, hα.2.le⟩
    exact ⟨erratum1Map_sSup_Ioo_lt hα_Icc, erratum1Map_lt_sInf_Ioi hα_Icc⟩
  · intro αStar _ αTop hαTop αSeq hαSeq x hx hx0 ⟨xLim, _, hlim⟩
    exact not_tendsto_atTop_of_tendsto_nhds hlim
      (tendsto_atTop_of_isPBCSolution_erratum1Map hx hαTop.2 (fun n ↦ (hαSeq n).2)
        (by linarith [hx0]))

end Papers.arxiv_2208_08980
