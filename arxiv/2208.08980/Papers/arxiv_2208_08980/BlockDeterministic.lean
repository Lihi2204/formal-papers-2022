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

public import Papers.arxiv_2208_08980.BlockAttracting

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Deterministic Stabilization on Circulation Blocks, Arbitrary Equilibria, and Infinite Grids

This module establishes deterministic stabilization on a single circulation block above $\beta_1$,
global multi-block stabilization for an arbitrary number of equilibria, a piecewise-linear
counterexample demonstrating one-step overshoot onto an even-indexed equilibrium above $\beta_1$
and $\max\{\alpha^{(1)}, \beta_1(s)\}$, and the extension to countably infinite equilibrium grids
from Section 3 and Appendices 6.3.2--6.3.3 of Elena Braverman and Alexandra Rodkina, *Stabilizing
multiple equilibria and cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».tendsto_of_mem_Icc_blockDCSeq`,
  `Papers.«arxiv-2208.08980».tendsto_of_mem_Ioo_blockDLim_blockCLim`,
  `Papers.«arxiv-2208.08980».tendsto_of_gt_blockBetaOne_Ico`,
  `Papers.«arxiv-2208.08980».tendsto_of_gt_blockBetaOne`,
  `Papers.«arxiv-2208.08980».tendsto_odd_or_interior_of_gt_blockBetaOne`: single-block convergence
  on $[d_k(\alpha_*), c_k(\alpha_*)]$, $(\hat{d}(\alpha_*), \hat{c}(\alpha_*))$, and
  $(K_0, K_{2(m+r)})$ above $\beta_1$.
* `Papers.«arxiv-2208.08980».circBlockBetaOne`, `Papers.«arxiv-2208.08980».globalDetAlpha`,
  `Papers.«arxiv-2208.08980».globalDetAlpha_mem_Ioo`,
  `Papers.«arxiv-2208.08980».tendsto_of_gt_globalDetAlpha`,
  `Papers.«arxiv-2208.08980».tendsto_of_gt_globalDetAlpha_even`,
  `Papers.«arxiv-2208.08980».exists_alphaStar_tendsto_arbEquilibria`,
  `Papers.«arxiv-2208.08980».exists_alphaStar_tendsto_arbEquilibria_even`: multi-block threshold
  and global deterministic convergence on $(K_0, K_{j_0})$.
* `Papers.«arxiv-2208.08980».erratum4Map`,
  `Papers.«arxiv-2208.08980».erratum4_even_equilibrium_overshoot_counterexample`: continuous
  admissible block with zero interior segment equilibria where $x_0 \in (K_0, K_1)$ hits $K_2$ in
  one step for $\alpha_* \in (\text{globalDetAlpha}, 1) \subseteq (\beta_1, 1)$.
* `Papers.«arxiv-2208.08980».IsInfiniteEquilibriaMap`,
  `Papers.«arxiv-2208.08980».IsInfiniteEquilibriaMap.exists_alphaStar_tendsto_subinterval`:
  stabilization on finite subintervals of countably infinite equilibrium sequences.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{lem:detmr}` (lines 1403--1409): `tendsto_of_mem_Icc_blockDCSeq`,
    `tendsto_of_mem_Ioo_blockDLim_blockCLim`, `tendsto_of_gt_blockBetaOne_Ico`,
    `tendsto_of_gt_blockBetaOne`, `tendsto_odd_or_interior_of_gt_blockBetaOne`.
  * `\label{thm:det}` and Subsection 6.3.3 (lines 666--670, 1419--1423): `circBlockBetaOne`,
    `globalDetAlpha`, `globalDetAlpha_mem_Ioo`, `tendsto_of_gt_globalDetAlpha`,
    `tendsto_of_gt_globalDetAlpha_even`, `exists_alphaStar_tendsto_arbEquilibria`,
    `exists_alphaStar_tendsto_arbEquilibria_even`.
  * `\label{rem:inf}` (lines 673--677): `IsInfiniteEquilibriaMap`,
    `IsInfiniteEquilibriaMap.toAdmissible_even`,
    `IsInfiniteEquilibriaMap.exists_alphaStar_tendsto_subinterval`,
    `IsInfiniteEquilibriaMap.exists_even_cutoff_and_alphaStar_of_bound`.

## Formalization notes

* In `arXiv:2208.08980v1`, Lemma 6.1 (`\label{lem:detmr}`, lines 1403--1409) asserts for all
  $\alpha_* \in (\beta_1, 1)$ and $x_0 \in (K_0, K_{2(m+r)})$ that $x_n$ converges either to some
  $K_{2i+1}$ ($i \in I$) or to an equilibrium inside $(K_p, K_{p+1})$, and Subsection 6.3.3 (line
  1422) sets $\alpha_* > \max\{\alpha^{(1)}, \beta_1(s) : s < s_0\}$ while excluding only $x_0 =
  K_{2j}$ (line 663). Even when $x_0 \notin \{K_0, \dots, K_{j_0}\}$ and no interior equilibria
  exist in any $(K_p, K_{p+1})$, a trajectory under $\alpha_* \in (\max\{\alpha^{(1)},
  \beta_1(s)\}, 1) \subseteq (\beta_1, 1)$ can hit $K_{2j}$ at step $N = 1$ and remain there
  (`erratum4Map`, `erratum4_even_equilibrium_overshoot_counterexample`); also, when $j_0$ is odd
  ($K_{j_0} < \infty$), $K_{j_0}$ is an odd-indexed attractor outside $\{K_{2i+1} : i \in I\}$.
  Both outcomes are recorded in `tendsto_of_gt_blockBetaOne` and `tendsto_of_gt_globalDetAlpha`,
  while `exists_alphaStar_tendsto_arbEquilibria` chooses $\alpha_*$ close enough to $1$ to avoid
  overshoot onto $K_{2j}$ from any $x_0 \neq K_{2j}$.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Single-Block Wing Lemmas and Convergence Above `blockBetaOne` -/

private def BlockLimitOutcome (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (x : ℕ → ℝ) : Prop :=
  (∃ i ∈ oddPairIdxSet (2 * (m + r)), Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
  (∃ p < 2 * (m + r), ∃ xLim ∈ segIoo K (2 * (m + r)) Ktop p,
    Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
  (∃ j : ℕ, 0 < j ∧ 2 * j < 2 * (m + r) ∧
    ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j))))

private lemma blockLimitOutcome_of_shift {g : ℝ → ℝ} {m r N : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {x : ℕ → ℝ} (h : BlockLimitOutcome g m r K Ktop (fun n ↦ x (n + N))) :
    BlockLimitOutcome g m r K Ktop x := by
  rcases h with ⟨i, hi, hlim⟩ | ⟨p, hp, xLim, hseg, hfix, hlim⟩ | ⟨j, hj1, hj2, M, hM, hlim⟩
  · exact Or.inl ⟨i, hi, (Filter.tendsto_add_atTop_iff_nat N).mp hlim⟩
  · exact Or.inr (Or.inl ⟨p, hp, xLim, hseg, hfix, (Filter.tendsto_add_atTop_iff_nat N).mp hlim⟩)
  · exact Or.inr (Or.inr ⟨j, hj1, hj2, M + N, hM, (Filter.tendsto_add_atTop_iff_nat N).mp hlim⟩)

private lemma fixedPt_upperIoo_of_even_outcome {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {x : ℕ → ℝ} (hmap : IsArbEquilibriaMap g j₀ K Ktop)
    (hout : (∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < j₀ ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j))))) :
    ∃ xLim ∈ upperIoo (K 0) Ktop,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) := by
  rcases hout with ⟨i, hi, hlim⟩ | ⟨p, hp, xLim, hseg, hfix, hlim⟩ | ⟨j, hj1, hj2, _, _, hlim⟩
  · have hidx : 2 * i + 1 < j₀ := by rw [mem_oddPairIdxSet] at hi; omega
    exact ⟨K (2 * i + 1), mem_upperIoo.mpr ⟨hmap.lt_of_lt (by omega) hidx, hmap.coe_lt_Ktop hidx⟩,
      hmap.isFixedPt_K hidx, hlim⟩
  · have hm := mem_segIoo_iff.mp hseg
    have hp_top : equilAt K j₀ Ktop (p + 1) ≤ Ktop := by
      have := hmap.monotone_equilAt (show p + 1 ≤ j₀ by omega)
      rwa [equilAt_of_ge le_rfl] at this
    exact ⟨xLim, mem_upperIoo.mpr ⟨lt_of_le_of_lt (hmap.le_of_le (Nat.zero_le _) hp) hm.1,
      lt_of_lt_of_le hm.2 hp_top⟩, hfix, hlim⟩
  · exact ⟨K (2 * j), mem_upperIoo.mpr ⟨hmap.lt_of_lt (by omega) hj2, hmap.coe_lt_Ktop hj2⟩,
      hmap.isFixedPt_K hj2, hlim⟩

private lemma tendsto_const_grid {g : ℝ → ℝ} {j₀ p N : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {αSeq x : ℕ → ℝ} (hmap : IsArbEquilibriaMap g j₀ K Ktop) (hp : p < j₀)
    (hx : IsPBCSolution g αSeq x) (hxN : x N = K p) :
    Filter.Tendsto x Filter.atTop (nhds (K p)) := by
  have hshift : (fun k ↦ x (k + N)) = fun _ ↦ K p := by
    rw [(hx.shift N).eq_pbcTraj, Nat.zero_add, hxN]
    exact (isPBCSolution_const_of_isFixedPt (hmap.isFixedPt_K hp)
      (fun k ↦ αSeq (k + N))).eq_pbcTraj.symm
  exact (Filter.tendsto_add_atTop_iff_nat N).mp (hshift ▸ tendsto_const_nhds)

private lemma blockLimitOutcome_of_forall_mem_left_wing {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hαStar : αStar ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) (hαTop : αTop < 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hwing : ∀ n : ℕ, x n ∈ Set.Ioc (K 0) (K (2 * m + 1))) :
    BlockLimitOutcome g m r K Ktop x := by
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hα_bL : barL g (2 * (m + r)) K Ktop Lminus Lplus /
      (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1) < αStar := h.blockBetaZero_eq ▸ hαStar.1
  by_cases hhit : ∃ N p : ℕ, 0 < p ∧ p ≤ 2 * m + 1 ∧ x N = K p
  · obtain ⟨N, p, hp0, hp_le, hxN⟩ := hhit
    have hlim := tendsto_const_grid hmap (by omega) hx hxN
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr (Or.inr ⟨j, by omega, by omega, N, by simpa [two_mul] using hxN,
        by simpa [two_mul] using hlim⟩)
    · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (by omega), hlim⟩
  · by_cases hodd_enter : ∃ N : ℕ, ∃ i < m, x N ∈ segIoo K (2 * (m + r)) Ktop (2 * i + 1)
    · obtain ⟨N, i, hi_lt, hxN⟩ := hodd_enter
      obtain ⟨_, xLim, hlim_s, hfix, hloc⟩ := tendsto_segIoo_of_mem_iPlusSet h.toAdmissible
        (h.mem_iPlusSet_of_le hi_lt.le) hα_bL hαTop (fun k ↦ hαSeq (k + N)) (hx.shift N)
        (by simpa using hxN)
      exact blockLimitOutcome_of_shift (hloc.elim
        (fun he ↦ Or.inl ⟨i, mem_oddPairIdxSet.mpr (by omega), he ▸ hlim_s⟩)
        fun hm ↦ Or.inr (Or.inl ⟨2 * i + 1, by omega, xLim, hm, hfix, hlim_s⟩))
    · push Not at hhit hodd_enter
      have heven_all : ∀ n : ℕ, ∃ i ≤ m, x n ∈ segIoo K (2 * (m + r)) Ktop (2 * i) := fun n ↦ by
        have hsub : x n ∈ upperIoo (K 0) (equilAt K (2 * (m + r)) Ktop (2 * m + 1)) := by
          rw [equilAt_of_lt (by omega), upperIoo_coe]
          exact ⟨(hwing n).1, lt_of_le_of_ne (hwing n).2 (hhit n (2 * m + 1) (by omega) le_rfl)⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) (by omega) hsub with
          ⟨p, hp0, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
        · exact absurd heq (hhit n p hp0 hp2.le)
        · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hp2 hp_seg; exact ⟨i, by omega, hp_seg⟩
          · exact absurd hp_seg (hodd_enter n i (by omega))
      have hmono : Monotone x := monotone_nat_of_le_succ fun n ↦ by
        obtain ⟨i, _, hseg⟩ := heven_all n
        linarith [mul_nonneg (sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop)).le
          (hmap.even_sub_nonneg (by omega) ⟨i, by ring⟩ hseg),
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
      have hbdd : BddAbove (Set.range x) := ⟨K (2 * m + 1), by rintro _ ⟨n, rfl⟩; exact (hwing n).2⟩
      have hlim := tendsto_atTop_ciSup hmono hbdd
      have hα0_pos := lt_trans h.blockBetaZero_mem_Ioo.1 hαStar.1
      have hfix := isFixedPt_of_tendsto_isPBCSolution hmap.continuous hx
        ⟨lt_of_lt_of_le hα0_pos (le_trans (hαSeq 0).1 (hαSeq 0).2), hαTop⟩
        (fun n ↦ ⟨le_trans hα0_pos.le (hαSeq n).1, (hαSeq n).2⟩) hlim
      set xLim := ⨆ n, x n
      rcases eq_or_lt_of_le (ciSup_le fun n ↦ (hwing n).2 : xLim ≤ K (2 * m + 1)) with heq | hlt
      · exact Or.inl ⟨m, mem_oddPairIdxSet.mpr (by omega), heq ▸ hlim⟩
      · have hsub : xLim ∈ upperIoo (K 0) (equilAt K (2 * (m + r)) Ktop (2 * m + 1)) := by
          rw [equilAt_of_lt (by omega), upperIoo_coe]
          exact ⟨lt_of_lt_of_le (hwing 0).1 (le_ciSup hbdd 0), hlt⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap (by omega) (by omega) hsub with
          ⟨p, hp0, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
        · rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
          · exfalso; rw [show j + j = 2 * j by ring] at heq hp0 hp2
            have hgt_pred : K (2 * j - 1) < K (2 * j) := by
              simpa [show 2 * j - 1 + 1 = 2 * j by omega] using
                hmap.lt_succ (j := 2 * j - 1) (by omega)
            obtain ⟨N, hN⟩ := (hlim.eventually (Ioi_mem_nhds (heq ▸ hgt_pred))).exists
            rcases eq_or_lt_of_le (heq ▸ le_ciSup hbdd N : x N ≤ K (2 * j)) with heqN | hltN
            · exact hhit N (2 * j) hp0 hp2.le heqN
            · refine hodd_enter N (j - 1) (by omega) ?_
              rw [segIoo_of_add_one_lt (by omega)]
              exact ⟨by convert hN using 2; omega, by convert hltN using 2; omega⟩
          · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (by omega), heq ▸ hlim⟩
        · exact Or.inr (Or.inl ⟨p, by omega, xLim, hp_seg, hfix, hlim⟩)

private lemma blockLimitOutcome_of_forall_mem_right_wing {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hαStar : αStar ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) (hαTop : αTop < 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hwing : ∀ n : ℕ, x n ∈ upperIco (K (2 * m + 3)) Ktop) :
    BlockLimitOutcome g m r K Ktop x := by
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hα_bL : barL g (2 * (m + r)) K Ktop Lminus Lplus /
      (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1) < αStar := h.blockBetaZero_eq ▸ hαStar.1
  by_cases hhit : ∃ N p : ℕ, 2 * m + 3 ≤ p ∧ p < 2 * (m + r) ∧ x N = K p
  · obtain ⟨N, p, hp_ge, hp_lt, hxN⟩ := hhit
    have hlim := tendsto_const_grid hmap hp_lt hx hxN
    rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inr (Or.inr ⟨j, by omega, by simpa [two_mul] using hp_lt, N,
        by simpa [two_mul] using hxN, by simpa [two_mul] using hlim⟩)
    · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (by omega), hlim⟩
  · by_cases heven_enter : ∃ N i : ℕ, m + 2 ≤ i ∧ i < m + r ∧
        x N ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1))
    · obtain ⟨N, i, hi1, hi2, hxN⟩ := heven_enter
      obtain ⟨_, xLim, hlim_s, hfix, hloc⟩ := tendsto_Ioo_of_mem_iMinusSet h.toAdmissible
        (h.mem_iMinusSet_of_Ico (i := i) (by omega) hi2) hα_bL hαTop
        (fun k ↦ hαSeq (k + N)) (hx.shift N) (by simpa using hxN)
      refine blockLimitOutcome_of_shift (N := N) ?_
      rcases hloc with rfl | hm
      · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (by omega), hlim_s⟩
      · rw [← segIoo_of_add_one_lt (j₀ := 2 * (m + r)) (Ktop := Ktop) (by omega)] at hm
        exact Or.inr (Or.inl ⟨2 * i, by omega, xLim, hm, hfix, hlim_s⟩)
    · push Not at hhit heven_enter
      have hodd_all : ∀ n : ℕ, ∃ i : ℕ, m + 1 ≤ i ∧ i < m + r ∧
          x n ∈ segIoo K (2 * (m + r)) Ktop (2 * i + 1) := fun n ↦ by
        have hw := mem_upperIco.mp (hwing n)
        have hsub : x n ∈ upperIoo (K (2 * m + 3))
            (equilAt K (2 * (m + r)) Ktop (2 * (m + r))) := by
          rw [equilAt_of_ge le_rfl]
          exact mem_upperIoo.mpr ⟨lt_of_le_of_ne hw.1 (Ne.symm (hhit n (2 * m + 3) le_rfl hlt3)),
            hw.2⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap hlt3 le_rfl hsub with
          ⟨p, hp1, hp2, heq⟩ | ⟨p, hp1, hp2, hp_seg⟩
        · exact absurd heq (hhit n p hp1.le hp2)
        · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hp1 hp2 hp_seg; rw [segIoo_of_add_one_lt (by omega)] at hp_seg
            exact absurd hp_seg (heven_enter n i (by omega) (by omega))
          · exact ⟨i, by omega, by omega, hp_seg⟩
      have hanti : Antitone x := antitone_nat_of_succ_le fun n ↦ by
        obtain ⟨i, _, hi2, hseg⟩ := hodd_all n
        linarith [mul_nonpos_of_nonneg_of_nonpos
          (sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop)).le
          (hmap.odd_sub_nonpos (by omega) ⟨i, rfl⟩ hseg),
          hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
      have hbdd : BddBelow (Set.range x) :=
        ⟨K (2 * m + 3), by rintro _ ⟨n, rfl⟩; exact (mem_upperIco.mp (hwing n)).1⟩
      have hlim := tendsto_atTop_ciInf hanti hbdd
      have hα0_pos := lt_trans h.blockBetaZero_mem_Ioo.1 hαStar.1
      have hfix := isFixedPt_of_tendsto_isPBCSolution hmap.continuous hx
        ⟨lt_of_lt_of_le hα0_pos (le_trans (hαSeq 0).1 (hαSeq 0).2), hαTop⟩
        (fun n ↦ ⟨le_trans hα0_pos.le (hαSeq n).1, (hαSeq n).2⟩) hlim
      set xLim := ⨅ n, x n
      have hxLim_lt : (xLim : WithTop ℝ) < Ktop :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr (ciInf_le hbdd 0)) (mem_upperIco.mp (hwing 0)).2
      rcases eq_or_lt_of_le (le_ciInf fun n ↦ (mem_upperIco.mp (hwing n)).1 :
          K (2 * m + 3) ≤ xLim) with heq | hgt
      · exact Or.inl ⟨m + 1, mem_oddPairIdxSet.mpr (by omega),
          by simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using (heq.symm ▸ hlim)⟩
      · have hsub : xLim ∈ upperIoo (K (2 * m + 3))
            (equilAt K (2 * (m + r)) Ktop (2 * (m + r))) := by
          rw [equilAt_of_ge le_rfl]; exact mem_upperIoo.mpr ⟨hgt, hxLim_lt⟩
        rcases eq_K_or_mem_segIoo_of_subrange hmap hlt3 le_rfl hsub with
          ⟨p, hp1, hp2, heq⟩ | ⟨p, _, hp2, hp_seg⟩
        · rcases Nat.even_or_odd p with ⟨j, rfl⟩ | ⟨i, rfl⟩
          · exfalso; rw [show j + j = 2 * j by ring] at heq hp1 hp2
            obtain ⟨N, hN⟩ := (hlim.eventually
              (Iio_mem_nhds (heq ▸ hmap.lt_succ (j := 2 * j) (by omega)))).exists
            rcases eq_or_lt_of_le (heq ▸ ciInf_le hbdd N : K (2 * j) ≤ x N) with heqN | hgtN
            · exact hhit N (2 * j) hp1.le hp2 heqN.symm
            · exact heven_enter N j (by omega) (by omega) ⟨hgtN, hN⟩
          · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (by omega), heq ▸ hlim⟩
        · exact Or.inr (Or.inl ⟨p, hp2, xLim, hp_seg, hfix, hlim⟩)

/-- Every PBC trajectory starting in $[d_k(\alpha_*), c_k(\alpha_*)]$ on a circulation block under
controls in $[\alpha_*, \alpha^*] \subset (\beta_0, 1)$ converges to an odd-indexed equilibrium
$K_{2i+1}$ ($i \in I$), an interior equilibrium in $(K_p, K_{p+1})$, or hits an even-indexed
equilibrium $K_{2j}$ at a finite step. -/
theorem tendsto_of_mem_Icc_blockDCSeq {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {αStar αTop : ℝ} (hαStar : αStar ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ico αStar 1) (k : ℕ) :
    ∀ {αSeq x : ℕ → ℝ}, (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) → IsPBCSolution g αSeq x →
      x 0 ∈ Set.Icc (blockDSeq g m K Ktop αStar k) (blockCSeq g m K Ktop αStar k) →
      (∃ i ∈ oddPairIdxSet (2 * (m + r)), Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (∃ p < 2 * (m + r), ∃ xLim ∈ segIoo K (2 * (m + r)) Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < 2 * (m + r) ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j)))) := by
  change ∀ {αSeq x : ℕ → ℝ}, _ → _ → _ → BlockLimitOutcome g m r K Ktop x
  have hlt3 := h.two_m_add_three_lt; have hcore := blockDCSeq_core h αStar
  induction k with
  | zero =>
    intro αSeq x hαSeq hx hx0
    rw [blockDSeq_zero, blockCSeq_zero] at hx0
    obtain ⟨_, xLim, hlim, hfix, hloc⟩ := tendsto_Icc_of_iPlus_iMinus h.toAdmissible
      h.m_mem_iPlusSet h.m_add_one_mem_iMinusSet (h.blockBetaZero_eq ▸ hαStar.1) hαTop.2 hαSeq hx
      hx0
    rcases hloc with rfl | ⟨hx0_eq, rfl⟩ | rfl | (hm1 | hm2)
    · exact Or.inl ⟨m, mem_oddPairIdxSet.mpr (by omega), hlim⟩
    · exact Or.inr (Or.inr ⟨m + 1, by omega, by omega, 0,
        by simpa [show 2 * (m + 1) = 2 * m + 2 by ring] using hx0_eq,
        by simpa [show 2 * (m + 1) = 2 * m + 2 by ring] using hlim⟩)
    · exact Or.inl ⟨m + 1, mem_oddPairIdxSet.mpr (by omega),
        by simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using hlim⟩
    · rw [← segIoo_of_add_one_lt (j₀ := 2 * (m + r)) (Ktop := Ktop) (by omega)] at hm1
      exact Or.inr (Or.inl ⟨2 * m + 1, by omega, xLim, hm1, hfix, hlim⟩)
    · rw [← segIoo_of_add_one_lt (j₀ := 2 * (m + r)) (Ktop := Ktop) (by omega)] at hm2
      exact Or.inr (Or.inl ⟨2 * m + 2, by omega, xLim, hm2, hfix, hlim⟩)
  | succ k ih =>
    have hhalf : ∀ {αSeq x : ℕ → ℝ}, (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) →
        IsPBCSolution g αSeq x →
        x 0 ∈ Set.Icc (blockDSeq g m K Ktop αStar (k + 1)) (blockCSeq g m K Ktop αStar k) →
        BlockLimitOutcome g m r K Ktop x := fun {αSeq x} hαSeq hx hx0 ↦ by
      have hinv : ∀ n : ℕ,
          x n ∈ Set.Icc (blockDSeq g m K Ktop αStar (k + 1)) (blockCSeq g m K Ktop αStar k) :=
        fun n ↦ Nat.rec hx0 (fun n ihn ↦ hx.step_eq_pbcMap n ▸
          (mapsTo_blockDCSeq_and_lim h hαStar
            ⟨(hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩).1 k ihn) n
      by_cases hleft : ∀ n : ℕ, x n ≤ K (2 * m + 1)
      · exact blockLimitOutcome_of_forall_mem_left_wing h hαStar hαTop.2 hαSeq hx
          fun n ↦ ⟨lt_of_lt_of_le (hcore (k + 1)).1 (hinv n).1, hleft n⟩
      · push Not at hleft; obtain ⟨N, hN⟩ := hleft
        exact blockLimitOutcome_of_shift (ih (fun n ↦ hαSeq (n + N)) (hx.shift N)
          (by simpa using (⟨le_trans (hcore k).2.1 hN.le, (hinv N).2⟩ :
            x N ∈ Set.Icc (blockDSeq g m K Ktop αStar k) (blockCSeq g m K Ktop αStar k))))
    intro αSeq x hαSeq hx hx0
    have hinv : ∀ n : ℕ, x n ∈
        Set.Icc (blockDSeq g m K Ktop αStar (k + 1)) (blockCSeq g m K Ktop αStar (k + 1)) :=
      fun n ↦ Nat.rec hx0 (fun n ihn ↦ hx.step_eq_pbcMap n ▸
        (mapsTo_blockDCSeq_and_lim h hαStar
          ⟨(hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩).2.1 (k + 1) ihn) n
    by_cases hright : ∀ n : ℕ, K (2 * m + 3) ≤ x n
    · exact blockLimitOutcome_of_forall_mem_right_wing h hαStar hαTop.2 hαSeq hx fun n ↦
        mem_upperIco.mpr ⟨hright n, lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hinv n).2)
          (hcore (k + 1)).2.2.2.2.2.2.2.2.2.2.2.1⟩
    · push Not at hright; obtain ⟨N, hN⟩ := hright
      exact blockLimitOutcome_of_shift (hhalf (fun n ↦ hαSeq (n + N)) (hx.shift N)
        (by simpa using (⟨(hinv N).1, le_trans hN.le (hcore k).2.2.2.1⟩ :
          x N ∈ Set.Icc (blockDSeq g m K Ktop αStar (k + 1)) (blockCSeq g m K Ktop αStar k))))

/-- Convergence classification on the extended attracting interval
$(\hat{d}(\alpha_*), \hat{c}(\alpha_*))$ for controls in $[\alpha_*, \alpha^*] \subset
(\beta_0, 1)$. -/
theorem tendsto_of_mem_Ioo_blockDLim_blockCLim {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ico αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (blockDLim g m K Ktop αStar) (blockCLim g m K Ktop αStar)) :
    (∃ i ∈ oddPairIdxSet (2 * (m + r)), Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
    (∃ p < 2 * (m + r), ∃ xLim ∈ segIoo K (2 * (m + r)) Ktop p,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
    (∃ j : ℕ, 0 < j ∧ 2 * j < 2 * (m + r) ∧
      ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j)))) := by
  obtain ⟨hd_anti, hc_mono, _, _, _, _, _, _⟩ := blockDCSeq_monotone_and_tendsto h αStar
  obtain ⟨k₁, hk₁⟩ := exists_lt_of_ciInf_lt (by rw [← blockDLim_apply]; exact hx0.1)
  obtain ⟨k₂, hk₂⟩ := exists_lt_of_lt_ciSup (by rw [← blockCLim_apply]; exact hx0.2)
  exact tendsto_of_mem_Icc_blockDCSeq h hαStar hαTop (max k₁ k₂) hαSeq hx
    ⟨le_trans (hd_anti (le_max_left k₁ k₂)) hk₁.le,
      le_trans hk₂.le (hc_mono (le_max_right k₁ k₂))⟩

private lemma step_le_self_of_right_wing_drop {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {αSeq x : ℕ → ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hα : ∀ n : ℕ, αSeq n ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hx : IsPBCSolution g αSeq x) {s T : ℕ} (hsT : s ≤ T)
    (hxs : x s ∈ upperIco (K (2 * m + 3)) Ktop) (hxT : x T < K (2 * m + 3)) :
    x (s + 1) ≤ x s := by
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hws := mem_upperIco.mp hxs
  rcases eq_or_lt_of_le hws.1 with heq | hgt
  · rw [hx.step_eq_pbcMap s, ← heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]
  · have hsub : x s ∈ upperIoo (K (2 * m + 3)) (equilAt K (2 * (m + r)) Ktop (2 * (m + r))) := by
      rw [equilAt_of_ge le_rfl]; exact mem_upperIoo.mpr ⟨hgt, hws.2⟩
    rcases eq_K_or_mem_segIoo_of_subrange hmap hlt3 le_rfl hsub with
      ⟨p, _, hp2, hxs_eq⟩ | ⟨p, hp1, hp2, hp_seg⟩
    · rw [hx.step_eq_pbcMap s, hxs_eq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hp2)]
    · rcases Nat.even_or_odd p with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exfalso; rw [← two_mul] at hp1 hp2 hp_seg; rw [segIoo_of_add_one_lt (by omega)] at hp_seg
        obtain ⟨hmem_all, _⟩ := monotone_Ioo_of_mem_iMinusSet h.toAdmissible
          (h.mem_iMinusSet_of_Ico (i := i) (by omega) (by omega))
          (fun k ↦ h.blockBetaZero_eq ▸ hα (k + s)) (hx.shift s) (by simpa using hp_seg)
        have hmemT := hmem_all (T - s); rw [Nat.sub_add_cancel hsT] at hmemT
        exact not_lt_of_ge (le_trans (hmap.le_of_le (by omega) hp2) hmemT.1.le) hxT
      · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hα s).2).le
          (hmap.odd_sub_nonpos hp2 ⟨i, rfl⟩ hp_seg),
          hx.step_eq_pbcMap s, pbcMap_sub_self g (αSeq s) (x s)]

private theorem blockLimitOutcome_of_gt_blockBetaOne {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (blockBetaOne g m r K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ico αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo (K 0) Ktop) :
    BlockLimitOutcome g m r K Ktop x := by
  classical
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hK13 : K (2 * m + 1) < K (2 * m + 3) := hmap.lt_of_lt (by omega) hlt3
  obtain ⟨γ, hγ_mem, hγ_lt⟩ := exists_lt_of_csInf_lt (blockBetaOne_bounds h).1
    (blockBetaOne_def g m r K Ktop Lminus Lplus ▸ hαStar.1)
  obtain ⟨hγ_Ioo, hγ_disj⟩ := mem_blockBetaOneSet.mp hγ_mem
  have hα_Ioo : ∀ n : ℕ, αSeq n ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 :=
    fun n ↦ ⟨lt_of_lt_of_le (lt_trans hγ_Ioo.1 hγ_lt) (hαSeq n).1,
      lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩
  have hγ_seq : ∀ n : ℕ, αSeq n ∈ Set.Icc γ αTop :=
    fun n ↦ ⟨le_trans hγ_lt.le (hαSeq n).1, (hαSeq n).2⟩
  have hγ_Top : αTop ∈ Set.Ico γ 1 := ⟨le_trans hγ_lt.le hαTop.1, hαTop.2⟩
  have hx_dom : ∀ n : ℕ, x n ∈ upperIoo (K 0) Ktop := fun n ↦ Nat.rec hx0
    (fun n ih ↦ hx.step_eq_pbcMap n ▸
      h.mapsTo_upperIoo_of_gt_blockBetaZero ⟨(hα_Ioo n).1, (hα_Ioo n).2.le⟩ ih) n
  by_cases hmid : ∃ N : ℕ, x N ∈ Set.Icc (K (2 * m + 1)) (K (2 * m + 3))
  · obtain ⟨N, hN⟩ := hmid
    exact blockLimitOutcome_of_shift (tendsto_of_mem_Icc_blockDCSeq h hγ_Ioo hγ_Top 0
      (fun n ↦ hγ_seq (n + N)) (hx.shift N) (by simpa using hN))
  · push Not at hmid
    by_cases hex_left : ∃ n₁ : ℕ, x n₁ < K (2 * m + 1)
    · obtain ⟨n₁, hn₁⟩ := hex_left
      by_cases hstay_left : ∀ k : ℕ, x (k + n₁) ≤ K (2 * m + 1)
      · exact blockLimitOutcome_of_shift (blockLimitOutcome_of_forall_mem_left_wing h hγ_Ioo
          hαTop.2 (fun k ↦ hγ_seq (k + n₁)) (hx.shift n₁)
          fun k ↦ ⟨(mem_upperIoo.mp (hx_dom (k + n₁))).1, hstay_left k⟩)
      · push Not at hstay_left
        set k₁ := Nat.find hstay_left
        have hk₁_gt : K (2 * m + 1) < x (k₁ + n₁) := Nat.find_spec hstay_left
        have hk₁_pos : 0 < k₁ := by
          by_contra hz; rw [show k₁ = 0 by omega, Nat.zero_add] at hk₁_gt; linarith
        set n := (k₁ - 1) + n₁
        have hxn_lt : x n < K (2 * m + 1) := lt_of_le_of_ne
          (not_lt.mp (Nat.find_min hstay_left (by omega)))
          fun heq ↦ hmid n ⟨heq.ge, le_trans heq.le hK13.le⟩
        have hxn1_eq : x (n + 1) = x (k₁ + n₁) := by congr 1; omega
        have hxn1_gt3 : K (2 * m + 3) < x (n + 1) := by
          rw [hxn1_eq]; by_contra hle; exact hmid (k₁ + n₁) ⟨hk₁_gt.le, not_lt.mp hle⟩
        have hxn_Icc : x n ∈ Set.Icc (K 0) (K (2 * m + 1)) :=
          ⟨(mem_upperIoo.mp (hx_dom n)).1.le, hxn_lt.le⟩
        have hgx_gt : x n < g (x n) := by
          by_contra hle
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr (hα_Ioo n).2).le
            (sub_nonpos.mpr (not_lt.mp hle)), hx.step_eq_pbcMap n,
            pbcMap_sub_self g (αSeq n) (x n), hxn_lt, hK13, hxn1_gt3]
        have hlt_γ : x (n + 1) < pbcMap g γ (x n) := by
          rw [hx.step_eq_pbcMap n]
          have hid : pbcMap g γ (x n) - pbcMap g (αSeq n) (x n) =
              (αSeq n - γ) * (g (x n) - x n) := by rw [pbcMap_apply, pbcMap_apply]; ring
          linarith [mul_pos (sub_pos.mpr (lt_of_lt_of_le hγ_lt (hαSeq n).1)) (sub_pos.mpr hgx_gt)]
        obtain ⟨_, _, _, _, _, _, hdLim_mem, hcLim_mem⟩ := blockDCSeq_monotone_and_tendsto h γ
        rcases hγ_disj with hsup_lt | ⟨_, hinf_gt⟩
        · have hle_sup :=
            le_csSup (isCompact_Icc.image (continuous_pbcMap hmap.continuous γ)).bddAbove
              ⟨x n, hxn_Icc, rfl⟩
          have hmem_lim : x (n + 1) ∈ Set.Ioo (blockDLim g m K Ktop γ) (blockCLim g m K Ktop γ) :=
            ⟨lt_of_le_of_lt hdLim_mem.2 (lt_trans hK13 hxn1_gt3),
              lt_trans hlt_γ (lt_of_le_of_lt hle_sup hsup_lt)⟩
          exact blockLimitOutcome_of_shift (tendsto_of_mem_Ioo_blockDLim_blockCLim h hγ_Ioo hγ_Top
            (fun k ↦ hγ_seq (k + (n + 1))) (hx.shift (n + 1)) (by simpa using hmem_lim))
        · have hxn1_lt_cap := lt_of_lt_of_le hlt_γ (pbcMap_le_blockUpperCapReal h hγ_Ioo hxn_Icc)
          by_cases hstay_right : ∀ k : ℕ, K (2 * m + 3) ≤ x (k + (n + 1))
          · exact blockLimitOutcome_of_shift (blockLimitOutcome_of_forall_mem_right_wing h hγ_Ioo
              hαTop.2 (fun k ↦ hγ_seq (k + (n + 1))) (hx.shift (n + 1))
              fun k ↦ mem_upperIco.mpr ⟨hstay_right k, (mem_upperIoo.mp (hx_dom _)).2⟩)
          · push Not at hstay_right
            set t := Nat.find hstay_right
            have ht_lt : x (t + (n + 1)) < K (2 * m + 3) := Nat.find_spec hstay_right
            have ht_pos : 0 < t := by
              by_contra hz; rw [show t = 0 by omega, Nat.zero_add] at ht_lt; linarith
            have hdecr : ∀ j ≤ t - 1, x (j + (n + 1)) ≤ x (n + 1) := fun j hj ↦ by
              induction j with
              | zero => simp
              | succ j ihj =>
                have hstep := step_le_self_of_right_wing_drop h hα_Ioo hx
                  (s := j + (n + 1)) (T := t + (n + 1)) (by omega)
                  (mem_upperIco.mpr ⟨not_lt.mp (Nat.find_min hstay_right (by omega)),
                    (mem_upperIoo.mp (hx_dom _)).2⟩) ht_lt
                rw [show j + 1 + (n + 1) = j + (n + 1) + 1 by omega]
                exact le_trans hstep (ihj (by omega))
            set M := (t - 1) + (n + 1)
            have hxM1_eq : x (M + 1) = x (t + (n + 1)) := by congr 1; omega
            have hxM_gt : K (2 * m + 3) < x M := lt_of_le_of_ne
              (not_lt.mp (Nat.find_min hstay_right (by omega))) fun heq ↦ by
                have hfixM : x (M + 1) = K (2 * m + 3) := by
                  rw [hx.step_eq_pbcMap M, ← heq, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]
                linarith [hxM1_eq]
            have hxM_cap : x M ∈ upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop) := by
              rw [← coe_blockUpperCapReal, upperIoo_coe]
              exact ⟨hxM_gt, lt_of_le_of_lt (hdecr (t - 1) le_rfl) hxn1_lt_cap⟩
            have hgxM_lt : g (x M) < x M := by
              by_contra hge
              linarith [mul_nonneg (sub_pos.mpr (hα_Ioo M).2).le (sub_nonneg.mpr (not_lt.mp hge)),
                hx.step_eq_pbcMap M, pbcMap_sub_self g (αSeq M) (x M), hxM1_eq, ht_lt, hxM_gt]
            have hge_γ : pbcMap g γ (x M) ≤ x (M + 1) := by
              rw [hx.step_eq_pbcMap M]
              have hid : pbcMap g (αSeq M) (x M) - pbcMap g γ (x M) =
                  (αSeq M - γ) * (x M - g (x M)) := by rw [pbcMap_apply, pbcMap_apply]; ring
              linarith [mul_nonneg (sub_nonneg.mpr (hγ_seq M).1) (sub_pos.mpr hgxM_lt).le]
            have hbdd_inf : BddBelow
                (pbcMap g γ '' upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)) := by
              rw [← coe_blockUpperCapReal, upperIoo_coe]
              exact (isCompact_Icc.image (continuous_pbcMap hmap.continuous γ)).bddBelow.mono
                (Set.image_mono Set.Ioo_subset_Icc_self)
            have hmem_lim : x (M + 1) ∈
                Set.Ioo (blockDLim g m K Ktop γ) (blockCLim g m K Ktop γ) :=
              ⟨lt_of_lt_of_le hinf_gt (le_trans (csInf_le hbdd_inf ⟨x M, hxM_cap, rfl⟩) hge_γ),
                lt_of_lt_of_le (hxM1_eq ▸ ht_lt) hcLim_mem.1⟩
            exact blockLimitOutcome_of_shift (tendsto_of_mem_Ioo_blockDLim_blockCLim h hγ_Ioo hγ_Top
              (fun k ↦ hγ_seq (k + (M + 1))) (hx.shift (M + 1)) (by simpa using hmem_lim))
    · push Not at hex_left
      refine blockLimitOutcome_of_forall_mem_right_wing h hγ_Ioo hαTop.2 hγ_seq hx fun n ↦ ?_
      have hgt3 : K (2 * m + 3) < x n := by
        by_contra hle; exact hmid n ⟨hex_left n, not_lt.mp hle⟩
      exact mem_upperIco.mpr ⟨hgt3.le, (mem_upperIoo.mp (hx_dom n)).2⟩

/-- Global deterministic stabilization on a single circulation block $(K_0, K_{2(m+r)})$ for
$\alpha_* \in (\beta_1, 1)$ and $\alpha^* \in [\alpha_*, 1)$. -/
theorem tendsto_of_gt_blockBetaOne_Ico {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (blockBetaOne g m r K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ico αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo (K 0) Ktop) :
    (∃ xLim ∈ upperIoo (K 0) Ktop,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
    ((∃ i ∈ oddPairIdxSet (2 * (m + r)), Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (∃ p < 2 * (m + r), ∃ xLim ∈ segIoo K (2 * (m + r)) Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < 2 * (m + r) ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j))))) := by
  have hout := blockLimitOutcome_of_gt_blockBetaOne h hαStar hαTop hαSeq hx hx0
  exact ⟨fixedPt_upperIoo_of_even_outcome h.toArbEquilibriaMap hout, hout⟩

/-- Global deterministic stabilization on a single circulation block $(K_0, K_{2(m+r)})$ for
$\alpha_* \in (\beta_1, 1)$ and $\alpha^* \in (\alpha_*, 1)$. -/
theorem tendsto_of_gt_blockBetaOne {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (blockBetaOne g m r K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ioo αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo (K 0) Ktop) :
    (∃ xLim ∈ upperIoo (K 0) Ktop,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
    ((∃ i ∈ oddPairIdxSet (2 * (m + r)), Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (∃ p < 2 * (m + r), ∃ xLim ∈ segIoo K (2 * (m + r)) Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < 2 * (m + r) ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j))))) :=
  tendsto_of_gt_blockBetaOne_Ico h hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0

/-- Even-grid-avoiding corollary on a single circulation block above $\beta_1$. -/
theorem tendsto_odd_or_interior_of_gt_blockBetaOne {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (blockBetaOne g m r K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ioo αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo (K 0) Ktop)
    (hne : ∀ (n j : ℕ), 0 < j → 2 * j < 2 * (m + r) → x n ≠ K (2 * j)) :
    (∃ i ∈ oddPairIdxSet (2 * (m + r)), Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
    (∃ p < 2 * (m + r), ∃ xLim ∈ segIoo K (2 * (m + r)) Ktop p,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) := by
  rcases (tendsto_of_gt_blockBetaOne h hαStar hαTop hαSeq hx hx0).2 with
    h1 | h2 | ⟨j, hj1, hj2, N, hN, _⟩
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd hN (hne N j hj1 hj2)

/-! ### 2. Multi-Block Deterministic Threshold and Global Stabilization -/

/-- Circulation-elimination threshold $\beta_1(s)$ of the $s$-th shifted circulation block. -/
noncomputable def circBlockBetaOne (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) : ℝ :=
  blockBetaOne g (circBlockM j₀ Lminus Lplus s) (circBlockR j₀ Lminus Lplus s)
    (circBlockK j₀ K Lminus Lplus s) (circBlockKtop j₀ K Ktop Lminus Lplus s)
    (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s)

/-- Unapplied definitional unfolding of `circBlockBetaOne`. -/
lemma circBlockBetaOne_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    circBlockBetaOne g j₀ K Ktop Lminus Lplus = fun s ↦
      blockBetaOne g (circBlockM j₀ Lminus Lplus s) (circBlockR j₀ Lminus Lplus s)
        (circBlockK j₀ K Lminus Lplus s) (circBlockKtop j₀ K Ktop Lminus Lplus s)
        (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s) := by rfl

@[simp, grind =]
lemma circBlockBetaOne_apply (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (s : ℕ) :
    circBlockBetaOne g j₀ K Ktop Lminus Lplus s =
      blockBetaOne g (circBlockM j₀ Lminus Lplus s) (circBlockR j₀ Lminus Lplus s)
        (circBlockK j₀ K Lminus Lplus s) (circBlockKtop j₀ K Ktop Lminus Lplus s)
        (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s) := by rfl

/-- Global deterministic control threshold $\max\{\alpha^{(1)}, \beta_1(s) : 0 \le s < s_0\}$. -/
noncomputable def globalDetAlpha (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  (insert (firstStageAlpha g j₀ K Ktop Lminus Lplus)
    ((Finset.range (numCircBlocks j₀ Lminus Lplus)).image
      (circBlockBetaOne g j₀ K Ktop Lminus Lplus))).max' (Finset.insert_nonempty _ _)

/-- Unapplied definitional unfolding of `globalDetAlpha`. -/
lemma globalDetAlpha_def (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus : ℕ → WithTop ℝ) :
    globalDetAlpha g j₀ K Ktop Lminus = fun Lplus ↦
      (insert (firstStageAlpha g j₀ K Ktop Lminus Lplus)
        ((Finset.range (numCircBlocks j₀ Lminus Lplus)).image
          (circBlockBetaOne g j₀ K Ktop Lminus Lplus))).max' (Finset.insert_nonempty _ _) := by rfl

/-- Pointwise evaluation of `globalDetAlpha`. -/
lemma globalDetAlpha_apply (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    globalDetAlpha g j₀ K Ktop Lminus Lplus =
      (insert (firstStageAlpha g j₀ K Ktop Lminus Lplus)
        ((Finset.range (numCircBlocks j₀ Lminus Lplus)).image
          (circBlockBetaOne g j₀ K Ktop Lminus Lplus))).max' (Finset.insert_nonempty _ _) := by rfl

/-- Bound `firstStageAlpha ≤ globalDetAlpha`. -/
lemma firstStageAlpha_le_globalDetAlpha (g : ℝ → ℝ) (j₀ : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    firstStageAlpha g j₀ K Ktop Lminus Lplus ≤ globalDetAlpha g j₀ K Ktop Lminus Lplus := by
  rw [globalDetAlpha_apply]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

/-- Bound `circBlockBetaOne s ≤ globalDetAlpha` for every active block $s < s_0$. -/
lemma circBlockBetaOne_le_globalDetAlpha (g : ℝ → ℝ) {j₀ s : ℕ} (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) (hs : s < numCircBlocks j₀ Lminus Lplus) :
    circBlockBetaOne g j₀ K Ktop Lminus Lplus s ≤ globalDetAlpha g j₀ K Ktop Lminus Lplus := by
  rw [globalDetAlpha_apply]
  exact Finset.le_max' _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩))

/-- Under `IsAdmissibleArbEquilibria`, `globalDetAlpha` lies strictly inside
$(\bar{L}/(\bar{L} + 1), 1)$. -/
theorem globalDetAlpha_mem_Ioo {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) :
    globalDetAlpha g j₀ K Ktop Lminus Lplus ∈
      Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 := by
  have h1 := firstStageAlpha_mem_Ioo g j₀ K Ktop Lminus Lplus
  refine ⟨lt_of_lt_of_le h1.1 (firstStageAlpha_le_globalDetAlpha g j₀ K Ktop Lminus Lplus), ?_⟩
  rw [globalDetAlpha_apply, Finset.max'_lt_iff]
  rintro y hy; rcases Finset.mem_insert.mp hy with rfl | hy_img
  · exact h1.2
  · obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.mp hy_img
    rw [circBlockBetaOne_apply]
    exact (blockBetaOne_bounds (isCirculationBlock_circBlock h (Finset.mem_range.mp hs_mem))).2.2.1

/-- Quantitative global deterministic convergence on $(K_0, K_{j_0})$ for controls in
$[\alpha_*, \alpha^*]$ with $\alpha_* \in (\text{globalDetAlpha}, 1)$ and $\alpha^* \in
[\alpha_*, 1)$. -/
theorem tendsto_of_gt_globalDetAlpha {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (globalDetAlpha g j₀ K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ico αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo (K 0) Ktop) :
    (∃ xLim ∈ upperIoc (K 0) Ktop,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
    ((∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (Odd j₀ ∧ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧ Function.IsFixedPt g k ∧
        Filter.Tendsto x Filter.atTop (nhds k)) ∨
      (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < j₀ ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j))))) := by
  have hmap := h.toArbEquilibriaMap
  have hα_bL := lt_trans (globalDetAlpha_mem_Ioo h).1 hαStar.1
  have hclass :
      (∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (Odd j₀ ∧ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧ Function.IsFixedPt g k ∧
        Filter.Tendsto x Filter.atTop (nhds k)) ∨
      (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < j₀ ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j)))) := by
    rcases mem_block_partition Lminus Lplus hmap hx0 with
      ⟨hm₀, hx_pre⟩ | ⟨s, hs, hx_blk⟩ | ⟨htail, hx_tail⟩ | ⟨j, hj0, hj_lt, hx_even⟩
    · obtain ⟨xLim, hlim, hfix, hloc⟩ :=
        tendsto_prefix_block h hm₀ hα_bL hαTop.2 hαSeq hx hx_pre
      have hb0_le := blockBound_le j₀ Lminus Lplus 0
      rcases hloc with ⟨i, hi, rfl⟩ | ⟨p, hp, hseg⟩ | ⟨j, hj1, hj2, N, hxN, rfl⟩
      · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (lt_of_lt_of_le hi hb0_le), hlim⟩
      · exact Or.inr (Or.inr (Or.inl ⟨p, by omega, xLim, hseg, hfix, hlim⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, hj1, by omega, N, hxN, hlim⟩))
    · have hblk := isCirculationBlock_circBlock h hs
      have hα_blk : αStar ∈ Set.Ioo (circBlockBetaOne g j₀ K Ktop Lminus Lplus s) 1 :=
        ⟨lt_of_le_of_lt (circBlockBetaOne_le_globalDetAlpha g K Ktop Lminus Lplus hs) hαStar.1,
          hαStar.2⟩
      rw [circBlockBetaOne_apply] at hα_blk
      obtain ⟨_, hout⟩ := tendsto_of_gt_blockBetaOne_Ico hblk hα_blk hαTop hαSeq hx
        (by simpa [circBlockK_apply, circBlockKtop_apply] using hx_blk)
      obtain ⟨_, hmr_eq, hlen_eq⟩ := circBlock_params_spec hs
      have hb2_le := blockBound_le j₀ Lminus Lplus (2 * s + 2)
      rcases hout with ⟨i', hi', hlim⟩ | ⟨p', hp', xLim, hseg, hfix, hlim⟩ |
        ⟨j', hj1', hj2', N, hxN, hlim⟩
      · rw [mem_oddPairIdxSet] at hi'
        set i := blockBound j₀ Lminus Lplus (2 * s) + i'
        have hK_eq : circBlockK j₀ K Lminus Lplus s (2 * i' + 1) = K (2 * i + 1) := by
          rw [circBlockK_apply]; congr 1; dsimp [i]; ring
        exact Or.inl ⟨i, mem_oddPairIdxSet.mpr (by dsimp [i]; omega), hK_eq ▸ hlim⟩
      · rw [← circBlockLen_apply] at hp' hseg
        rw [circBlock_segIoo_eq K Ktop Lminus Lplus hs hp'] at hseg
        exact Or.inr (Or.inr (Or.inl ⟨2 * blockBound j₀ Lminus Lplus (2 * s) + p',
          by omega, xLim, hseg, hfix, hlim⟩))
      · set j := blockBound j₀ Lminus Lplus (2 * s) + j'
        have hK_eq : circBlockK j₀ K Lminus Lplus s (2 * j') = K (2 * j) := by
          rw [circBlockK_apply]; congr 1; dsimp [j]; ring
        exact Or.inr (Or.inr (Or.inr ⟨j, by dsimp [j]; omega, by dsimp [j]; omega, N,
          hK_eq ▸ hxN, hK_eq ▸ hlim⟩))
    · obtain ⟨xLim, hlim, hfix, hloc⟩ :=
        tendsto_tail_block h htail hα_bL hαTop.2 hαSeq hx hx_tail
      rcases hloc with ⟨i, _, hi2, rfl⟩ | ⟨hodd, heq_top⟩ | ⟨p, _, hp2, hseg⟩ |
        ⟨j, hj1, hj2, N, hxN, rfl⟩
      · exact Or.inl ⟨i, mem_oddPairIdxSet.mpr hi2, hlim⟩
      · exact Or.inr (Or.inl ⟨hodd, xLim, heq_top.symm, hfix, hlim⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨p, hp2, xLim, hseg, hfix, hlim⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, hj2, N, hxN, hlim⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, hj_lt, 0, hx_even,
        tendsto_const_grid hmap hj_lt hx hx_even⟩))
  refine ⟨?_, hclass⟩
  rcases hclass with h1 | ⟨_, k, hk_eq, hfix, hlim⟩ | h3 | h4
  · obtain ⟨xLim, hm, hf, hl⟩ := fixedPt_upperIoo_of_even_outcome hmap (Or.inl h1)
    exact ⟨xLim, upperIoo_subset_upperIoc _ _ hm, hf, hl⟩
  · have hK0_lt : K 0 < k := WithTop.coe_lt_coe.mp (hk_eq ▸ hmap.coe_lt_Ktop hmap.one_le_j₀)
    exact ⟨k, mem_upperIoc.mpr ⟨hK0_lt, hk_eq ▸ le_rfl⟩, hfix, hlim⟩
  · obtain ⟨xLim, hm, hf, hl⟩ := fixedPt_upperIoo_of_even_outcome hmap (Or.inr (Or.inl h3))
    exact ⟨xLim, upperIoo_subset_upperIoc _ _ hm, hf, hl⟩
  · obtain ⟨xLim, hm, hf, hl⟩ := fixedPt_upperIoo_of_even_outcome hmap (Or.inr (Or.inr h4))
    exact ⟨xLim, upperIoo_subset_upperIoc _ _ hm, hf, hl⟩

/-- Quantitative global deterministic convergence when $j_0$ is even. -/
theorem tendsto_of_gt_globalDetAlpha_even {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (heven : Even j₀) {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (globalDetAlpha g j₀ K Ktop Lminus Lplus) 1)
    (hαTop : αTop ∈ Set.Ioo αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo (K 0) Ktop) :
    (∃ xLim ∈ upperIoo (K 0) Ktop,
      Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
    ((∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < j₀ ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j))))) := by
  obtain ⟨_, hclass⟩ := tendsto_of_gt_globalDetAlpha h hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0
  have h3 : (∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
      (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
        Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∨
      (∃ j : ℕ, 0 < j ∧ 2 * j < j₀ ∧
        ∃ N : ℕ, x N = K (2 * j) ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * j)))) := by
    rcases hclass with h1 | ⟨hodd, _⟩ | h3 | h4
    · exact Or.inl h1
    · exact absurd hodd (Nat.not_odd_iff_even.mpr heven)
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h4)
  exact ⟨fixedPt_upperIoo_of_even_outcome h.toArbEquilibriaMap h3, h3⟩

private lemma exists_abs_le_Icc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    ∃ C : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩

private lemma exists_alpha_avoid_single_even {g : ℝ → ℝ} {j₀ j : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    (hmap : IsArbEquilibriaMap g j₀ K Ktop) (hj1 : 0 < j) (hj2 : 2 * j < j₀) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ico β 1, ∀ y ∈ upperIoo (K 0) Ktop,
      y ≠ K (2 * j) → pbcMap g α y ≠ K (2 * j) := by
  have hK_pred : K (2 * j - 1) < K (2 * j) := by
    simpa [show 2 * j - 1 + 1 = 2 * j by omega] using hmap.lt_succ (j := 2 * j - 1) (by omega)
  obtain ⟨C_L, hC_L⟩ := exists_abs_le_Icc (hmap.continuous.sub continuous_id) (K 0) (K (2 * j - 1))
  set M_L := max 1 C_L
  have hM_L_pos : 0 < M_L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε_L := (K (2 * j) - K (2 * j - 1)) / (2 * M_L)
  have hε_L_pos : 0 < ε_L := div_pos (sub_pos.mpr hK_pred) (by linarith)
  have hex_R : ∃ ε_R > 0, ∀ α : ℝ, 0 < α → α < 1 → 1 - α < ε_R →
      ∀ y ∈ upperIoo (K (2 * j)) Ktop, K (2 * j) < pbcMap g α y := by
    by_cases hnext : 2 * j + 1 < j₀
    · have hbdd_R : ∃ B : ℝ, ∀ y ∈ upperIco (K (2 * j + 1)) Ktop, B ≤ g y := by
        cases Ktop with
        | coe k =>
          obtain ⟨C, hC⟩ := exists_abs_le_Icc hmap.continuous (K (2 * j + 1)) k
          exact ⟨-C, fun y hy ↦ by
            rw [upperIco_coe] at hy; linarith [neg_le_abs (g y), hC y ⟨hy.1, hy.2.le⟩]⟩
        | top =>
          obtain ⟨_, b, hb⟩ := hmap.even_and_bdd_of_top rfl
          obtain ⟨C, hC⟩ := exists_abs_le_Icc hmap.continuous (K (2 * j + 1)) (K (j₀ - 1))
          refine ⟨min (-C) b, fun y hy ↦ ?_⟩
          rw [upperIco_top] at hy
          rcases le_or_gt y (K (j₀ - 1)) with hyle | hygt
          · exact le_trans (min_le_left _ _) (by linarith [neg_le_abs (g y), hC y ⟨hy, hyle⟩])
          · exact le_trans (min_le_right _ _) (hb y hygt).1
      obtain ⟨B_R, hB_R⟩ := hbdd_R
      set M_R := max 1 (K (2 * j + 1) - B_R)
      have hM_R_pos : 0 < M_R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      set ε_R := (K (2 * j + 1) - K (2 * j)) / (2 * M_R)
      refine ⟨ε_R, div_pos (sub_pos.mpr (hmap.lt_succ hnext)) (by linarith),
        fun α _ hα1 h1α y hy ↦ ?_⟩
      rcases lt_or_ge y (K (2 * j + 1)) with hylt | hyge
      · have hseg : y ∈ segIoo K j₀ Ktop (2 * j) := by
          rw [segIoo_of_add_one_lt hnext]; exact ⟨(mem_upperIoo.mp hy).1, hylt⟩
        linarith [mul_nonneg (sub_pos.mpr hα1).le (hmap.even_sub_nonneg hj2 ⟨j, by ring⟩ hseg),
          pbcMap_sub_self g α y, (mem_upperIoo.mp hy).1]
      · have hgy := hB_R y (mem_upperIco.mpr ⟨hyge, (mem_upperIoo.mp hy).2⟩)
        have hmul := mul_le_mul_of_nonneg_left (le_max_right 1 (K (2 * j + 1) - B_R))
          (sub_pos.mpr hα1).le
        have hlt_mid : (1 - α) * M_R < (K (2 * j + 1) - K (2 * j)) / 2 := by
          calc (1 - α) * M_R < ε_R * M_R := mul_lt_mul_of_pos_right h1α hM_R_pos
            _ = (K (2 * j + 1) - K (2 * j)) / 2 := by dsimp [ε_R]; field_simp [hM_R_pos.ne']
        have hid : pbcMap g α y = K (2 * j + 1) + α * (y - K (2 * j + 1)) +
            (1 - α) * (g y - B_R) - (1 - α) * (K (2 * j + 1) - B_R) := by
          rw [pbcMap_apply]; ring
        nlinarith
    · refine ⟨1, zero_lt_one, fun α _ hα1 _ y hy ↦ ?_⟩
      have hseg : y ∈ segIoo K j₀ Ktop (2 * j) := by
        rw [segIoo_of_le_add_one (not_lt.mp hnext)]; exact hy
      linarith [mul_nonneg (sub_pos.mpr hα1).le (hmap.even_sub_nonneg hj2 ⟨j, by ring⟩ hseg),
        pbcMap_sub_self g α y, (mem_upperIoo.mp hy).1]
  obtain ⟨ε_R, hε_R_pos, hR_spec⟩ := hex_R
  set η := min (1 / 2) (min ε_L ε_R)
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min hε_L_pos hε_R_pos)
  refine ⟨1 - η / 2, ⟨by linarith [min_le_left (1 / 2) (min ε_L ε_R)], by linarith⟩,
    fun α hα y hy hy_ne ↦ ?_⟩
  have hα0 : 0 < α := by linarith [hα.1, min_le_left (1 / 2) (min ε_L ε_R)]
  have h1α_L : 1 - α < ε_L :=
    by linarith [hα.1, le_trans (min_le_right (1 / 2) (min ε_L ε_R)) (min_le_left ε_L ε_R)]
  have h1α_R : 1 - α < ε_R :=
    by linarith [hα.1, le_trans (min_le_right (1 / 2) (min ε_L ε_R)) (min_le_right ε_L ε_R)]
  rcases lt_trichotomy y (K (2 * j)) with hlt | rfl | hgt
  · rcases le_or_gt y (K (2 * j - 1)) with hyle | hygt
    · have hbd : g y - y ≤ M_L := le_trans (le_abs_self _)
        (le_trans (hC_L y ⟨(mem_upperIoo.mp hy).1.le, hyle⟩) (le_max_right _ _))
      have hmul := mul_le_mul_of_nonneg_left hbd (sub_pos.mpr hα.2).le
      have hlt_mid : (1 - α) * M_L < (K (2 * j) - K (2 * j - 1)) / 2 := by
        calc (1 - α) * M_L < ε_L * M_L := mul_lt_mul_of_pos_right h1α_L hM_L_pos
          _ = (K (2 * j) - K (2 * j - 1)) / 2 := by dsimp [ε_L]; field_simp [hM_L_pos.ne']
      exact (by linarith [pbcMap_sub_self g α y] : pbcMap g α y < K (2 * j)).ne
    · have hseg : y ∈ segIoo K j₀ Ktop (2 * (j - 1) + 1) := by
        rw [show 2 * (j - 1) + 1 = 2 * j - 1 by omega, segIoo_of_add_one_lt (by omega)]
        exact ⟨hygt, by convert hlt using 2; omega⟩
      have hstep : pbcMap g α y ≤ y := by
        linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hα.2).le
          (hmap.odd_sub_nonpos (by omega) ⟨j - 1, rfl⟩ hseg), pbcMap_sub_self g α y]
      exact (lt_of_le_of_lt hstep hlt).ne
  · exact absurd rfl hy_ne
  · exact (hR_spec α hα0 hα.2 h1α_R y (mem_upperIoo.mpr ⟨hgt, (mem_upperIoo.mp hy).2⟩)).ne'

private lemma exists_alpha_avoid_all_even {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    (hmap : IsArbEquilibriaMap g j₀ K Ktop) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ico β 1, ∀ (j : ℕ), 0 < j → 2 * j < j₀ →
      ∀ y ∈ upperIoo (K 0) Ktop, y ≠ K (2 * j) → pbcMap g α y ≠ K (2 * j) := by
  classical
  have hfin : ∀ m : ℕ, ∃ β ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ico β 1,
      ∀ j < m, 0 < j → 2 * j < j₀ → ∀ y ∈ upperIoo (K 0) Ktop,
        y ≠ K (2 * j) → pbcMap g α y ≠ K (2 * j) := fun m ↦ by
    induction m with
    | zero => exact ⟨1 / 2, by norm_num, fun _ _ j hj ↦ absurd hj (Nat.not_lt_zero j)⟩
    | succ m ih =>
      obtain ⟨β₁, hβ₁, h1⟩ := ih
      by_cases hm : 0 < m ∧ 2 * m < j₀
      · obtain ⟨β₂, hβ₂, h2⟩ := exists_alpha_avoid_single_even hmap hm.1 hm.2
        refine ⟨max β₁ β₂, ⟨lt_of_lt_of_le hβ₁.1 (le_max_left _ _), max_lt hβ₁.2 hβ₂.2⟩,
          fun α hα j hj hj0 hj2 y hy hne ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact h1 α ⟨le_trans (le_max_left _ _) hα.1, hα.2⟩ j hlt hj0 hj2 y hy hne
        · exact h2 α ⟨le_trans (le_max_right _ _) hα.1, hα.2⟩ y hy hne
      · refine ⟨β₁, hβ₁, fun α hα j hj hj0 hj2 y hy hne ↦ ?_⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact h1 α hα j hlt hj0 hj2 y hy hne
        · exact absurd ⟨hj0, hj2⟩ hm
  obtain ⟨β, hβ, hspec⟩ := hfin j₀
  exact ⟨β, hβ, fun α hα j hj0 hj2 ↦ hspec α hα j (by omega) hj0 hj2⟩

/-- Global deterministic stabilization theorem for an arbitrary number of equilibria: there exists
$\alpha_* \in (\bar{L}/(\bar{L} + 1), 1)$ such that for every $\alpha^* \in (\alpha_*, 1)$ and
controls $\alpha_n \in [\alpha_*, \alpha^*]$, every trajectory starting in $(K_0, K_{j_0})
\setminus \{K_{2j} : 0 < 2j < j_0\}$ avoids all even grid equilibria for all $n \in \mathbb{N}$ and
converges to some $K_{2i+1}$ ($i \in I$), to $K_{j_0}$ when $j_0$ is odd, or to an interior
equilibrium in $(K_p, K_{p+1})$. -/
theorem exists_alphaStar_tendsto_arbEquilibria {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) :
    ∃ αStar ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1,
      globalDetAlpha g j₀ K Ktop Lminus Lplus < αStar ∧
      ∀ αTop ∈ Set.Ioo αStar 1, ∀ {αSeq x : ℕ → ℝ},
        (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) → IsPBCSolution g αSeq x →
        x 0 ∈ upperIoo (K 0) Ktop →
        (∃ xLim ∈ upperIoc (K 0) Ktop,
          Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
        ((∀ j : ℕ, 0 < j → 2 * j < j₀ → x 0 ≠ K (2 * j)) →
          (∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
          (Odd j₀ ∧ ∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧ Function.IsFixedPt g k ∧
            Filter.Tendsto x Filter.atTop (nhds k)) ∨
          (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
            Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim))) := by
  have hg_mem := globalDetAlpha_mem_Ioo h
  obtain ⟨β_av, hβ_av, hav_spec⟩ := exists_alpha_avoid_all_even h.toArbEquilibriaMap
  set α₀ := max (globalDetAlpha g j₀ K Ktop Lminus Lplus) β_av
  have hα₀_lt : α₀ < 1 := max_lt hg_mem.2 hβ_av.2
  set αStar := (α₀ + 1) / 2
  have hαStar_gt_g : globalDetAlpha g j₀ K Ktop Lminus Lplus < αStar := by
    dsimp [αStar]; linarith [le_max_left (globalDetAlpha g j₀ K Ktop Lminus Lplus) β_av, hα₀_lt]
  have hαStar_ge_av : β_av ≤ αStar := by
    dsimp [αStar]; linarith [le_max_right (globalDetAlpha g j₀ K Ktop Lminus Lplus) β_av, hα₀_lt]
  have hαStar_lt1 : αStar < 1 := by dsimp [αStar]; linarith
  refine ⟨αStar, ⟨lt_trans hg_mem.1 hαStar_gt_g, hαStar_lt1⟩, hαStar_gt_g,
    fun αTop hαTop αSeq x hαSeq hx hx0 ↦ ?_⟩
  obtain ⟨hfix_lim, hclass⟩ := tendsto_of_gt_globalDetAlpha h ⟨hαStar_gt_g, hαStar_lt1⟩
    ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0
  refine ⟨hfix_lim, fun hne0 ↦ ?_⟩
  rcases hclass with h1 | h2 | h3 | ⟨j, hj1, hj2, N, hxN, _⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exfalso
    have hα_bL : ∀ n : ℕ, αSeq n ∈ Set.Ioc
        (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1 :=
      fun n ↦ ⟨lt_of_lt_of_le (lt_trans hg_mem.1 hαStar_gt_g) (hαSeq n).1,
        (lt_of_le_of_lt (hαSeq n).2 hαTop.2).le⟩
    have hx_dom : ∀ n : ℕ, x n ∈ upperIoo (K 0) Ktop := fun n ↦ Nat.rec hx0
      (fun n ihn ↦ hx.step_eq_pbcMap n ▸ h.mapsTo_pbcMap_upperIoo (hα_bL n) ihn) n
    have hne_all : ∀ n : ℕ, x n ≠ K (2 * j) := fun n ↦ Nat.rec (hne0 j hj1 hj2)
      (fun n ihn ↦ hx.step_eq_pbcMap n ▸ hav_spec (αSeq n)
        ⟨le_trans hαStar_ge_av (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩
        j hj1 hj2 (x n) (hx_dom n) ihn) n
    exact hne_all N hxN

/-- Specialization of `exists_alphaStar_tendsto_arbEquilibria` to even $j_0$. -/
theorem exists_alphaStar_tendsto_arbEquilibria_even {g : ℝ → ℝ} {j₀ : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus) (heven : Even j₀) :
    ∃ αStar ∈ Set.Ioo (barL g j₀ K Ktop Lminus Lplus / (barL g j₀ K Ktop Lminus Lplus + 1)) 1,
      ∀ αTop ∈ Set.Ioo αStar 1, ∀ {αSeq x : ℕ → ℝ},
        (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) → IsPBCSolution g αSeq x →
        x 0 ∈ upperIoo (K 0) Ktop →
        (∃ xLim ∈ upperIoo (K 0) Ktop,
          Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
        ((∀ j : ℕ, 0 < j → 2 * j < j₀ → x 0 ≠ K (2 * j)) →
          (∃ i ∈ oddPairIdxSet j₀, Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
          (∃ p < j₀, ∃ xLim ∈ segIoo K j₀ Ktop p,
            Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim))) := by
  obtain ⟨αStar, hαStar, hgt_g, hspec⟩ := exists_alphaStar_tendsto_arbEquilibria h
  refine ⟨αStar, hαStar, fun αTop hαTop αSeq x hαSeq hx hx0 ↦ ?_⟩
  obtain ⟨hfix_oo, _⟩ :=
    tendsto_of_gt_globalDetAlpha_even h heven ⟨hgt_g, hαStar.2⟩ hαTop hαSeq hx hx0
  refine ⟨hfix_oo, fun hne0 ↦ ?_⟩
  rcases (hspec αTop hαTop hαSeq hx hx0).2 hne0 with h1 | ⟨hodd, _⟩ | h3
  · exact Or.inl h1
  · exact absurd hodd (Nat.not_odd_iff_even.mpr heven)
  · exact Or.inr h3

/-! ### 3. Counterexample: One-Step Overshoot onto an Even Equilibrium -/

/-- Continuous piecewise-linear map on $\mathbb{R}$ with five equilibria $0 < 1 < 2 < 7 < 8$, zero
interior segment equilibria, $0 \in I^+$, $1 \in I^-$, $\beta_0 = \beta_1 = 1 / 2$, and
$\text{globalDetAlpha} \le 2 / 3$. -/
noncomputable def erratum4Map (x : ℝ) : ℝ :=
  max 0 (min 6 (12 * x)) - max 0 (min 5 (10 * (x - 1 / 2))) +
    max 0 (min 6 (2 * (x - 3 / 2))) + max 0 (min 1 (2 * (x - 15 / 2)))

/-- Unapplied definitional unfolding of `erratum4Map`. -/
lemma erratum4Map_def :
    erratum4Map = fun x ↦
      max 0 (min 6 (12 * x)) - max 0 (min 5 (10 * (x - 1 / 2))) +
        max 0 (min 6 (2 * (x - 3 / 2))) + max 0 (min 1 (2 * (x - 15 / 2))) := by rfl

@[simp, grind =]
lemma erratum4Map_apply (x : ℝ) :
    erratum4Map x =
      max 0 (min 6 (12 * x)) - max 0 (min 5 (10 * (x - 1 / 2))) +
        max 0 (min 6 (2 * (x - 3 / 2))) + max 0 (min 1 (2 * (x - 15 / 2))) := by rfl

private def erratum4K (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if j = 3 then 7 else 8

private noncomputable def erratum4Lminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then (10 : ℝ) else ((1 / 2 : ℝ) : WithTop ℝ)

private def erratum4Lplus (_ : ℕ) : WithTop ℝ := (1 : ℝ)

private lemma e4_clamp_zero {a y : ℝ} (hy : y ≤ 0) : max 0 (min a y) = 0 :=
  max_eq_left (le_trans (min_le_right a y) hy)

private lemma e4_clamp_top {a y : ℝ} (ha : 0 ≤ a) (hy : a ≤ y) : max 0 (min a y) = a := by
  rw [min_eq_left hy, max_eq_right ha]

private lemma e4_clamp_mid {a y : ℝ} (hy0 : 0 ≤ y) (hya : y ≤ a) : max 0 (min a y) = y := by
  rw [min_eq_right hya, max_eq_right hy0]

private lemma continuous_erratum4Map : Continuous erratum4Map := by
  rw [erratum4Map_def]
  have hc (a b c : ℝ) : Continuous fun x : ℝ ↦ max 0 (min a (b * (x - c))) :=
    continuous_const.max (continuous_const.min
      (continuous_const.mul (continuous_id.sub continuous_const)))
  have h1 : Continuous fun x : ℝ ↦ max 0 (min 6 (12 * x)) := by simpa using hc 6 12 0
  exact (((h1.sub (hc 5 10 (1 / 2))).add (hc 6 2 (3 / 2))).add (hc 1 2 (15 / 2)))

private lemma erratum4Map_seg0 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x < erratum4Map x ∧ erratum4Map x ≤ 6 ∧ erratum4Map x - 1 ≤ 10 * (1 - x) := by
  rw [erratum4Map_apply, e4_clamp_zero (a := 6) (y := 2 * (x - 3 / 2)) (by linarith),
    e4_clamp_zero (a := 1) (y := 2 * (x - 15 / 2)) (by linarith)]
  rcases le_or_gt x (1 / 2) with hm | hm
  · rw [e4_clamp_mid (a := 6) (y := 12 * x) (by linarith) (by linarith),
      e4_clamp_zero (a := 5) (y := 10 * (x - 1 / 2)) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩
  · rw [e4_clamp_top (a := 6) (y := 12 * x) (by norm_num) (by linarith),
      e4_clamp_mid (a := 5) (y := 10 * (x - 1 / 2)) (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith, by linarith⟩

private lemma erratum4Map_seg1 {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) :
    1 ≤ erratum4Map x ∧ erratum4Map x < x := by
  rw [erratum4Map_apply, e4_clamp_top (a := 6) (y := 12 * x) (by norm_num) (by linarith),
    e4_clamp_top (a := 5) (y := 10 * (x - 1 / 2)) (by norm_num) (by linarith),
    e4_clamp_zero (a := 1) (y := 2 * (x - 15 / 2)) (by linarith)]
  rcases le_or_gt x (3 / 2) with hm | hm
  · rw [e4_clamp_zero (a := 6) (y := 2 * (x - 3 / 2)) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [e4_clamp_mid (a := 6) (y := 2 * (x - 3 / 2)) (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma erratum4Map_seg2 {x : ℝ} (hx2 : 2 < x) (hx7 : x < 7) :
    x < erratum4Map x ∧ erratum4Map x ≤ 7 := by
  rw [erratum4Map_apply, e4_clamp_top (a := 6) (y := 12 * x) (by norm_num) (by linarith),
    e4_clamp_top (a := 5) (y := 10 * (x - 1 / 2)) (by norm_num) (by linarith),
    e4_clamp_zero (a := 1) (y := 2 * (x - 15 / 2)) (by linarith)]
  rcases le_or_gt x (9 / 2) with hm | hm
  · rw [e4_clamp_mid (a := 6) (y := 2 * (x - 3 / 2)) (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [e4_clamp_top (a := 6) (y := 2 * (x - 3 / 2)) (by norm_num) (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma erratum4Map_seg3 {x : ℝ} (hx7 : 7 < x) (hx8 : x < 8) :
    7 ≤ erratum4Map x ∧ erratum4Map x < x := by
  rw [erratum4Map_apply, e4_clamp_top (a := 6) (y := 12 * x) (by norm_num) (by linarith),
    e4_clamp_top (a := 5) (y := 10 * (x - 1 / 2)) (by norm_num) (by linarith),
    e4_clamp_top (a := 6) (y := 2 * (x - 3 / 2)) (by norm_num) (by linarith)]
  rcases le_or_gt x (15 / 2) with hm | hm
  · rw [e4_clamp_zero (a := 1) (y := 2 * (x - 15 / 2)) (by linarith)]
    exact ⟨by linarith, by linarith⟩
  · rw [e4_clamp_mid (a := 1) (y := 2 * (x - 15 / 2)) (by linarith) (by linarith)]
    exact ⟨by linarith, by linarith⟩

private lemma erratum4Map_Ioo_0_8 {x : ℝ} (hx0 : 0 < x) (hx8 : x < 8) :
    0 < erratum4Map x ∧ erratum4Map x < 8 := by
  rcases lt_trichotomy x 1 with h1 | rfl | h1
  · exact ⟨lt_trans hx0 (erratum4Map_seg0 hx0 h1).1,
      lt_of_le_of_lt (erratum4Map_seg0 hx0 h1).2.1 (by norm_num)⟩
  · rw [erratum4Map_apply]; norm_num
  · rcases lt_trichotomy x 2 with h2 | rfl | h2
    · exact ⟨lt_of_lt_of_le zero_lt_one (erratum4Map_seg1 h1 h2).1,
        lt_trans (erratum4Map_seg1 h1 h2).2 (by linarith)⟩
    · rw [erratum4Map_apply]; norm_num
    · rcases lt_trichotomy x 7 with h7 | rfl | h7
      · exact ⟨lt_trans (by linarith) (erratum4Map_seg2 h2 h7).1,
          lt_of_le_of_lt (erratum4Map_seg2 h2 h7).2 (by norm_num)⟩
      · rw [erratum4Map_apply]; norm_num
      · exact ⟨lt_of_lt_of_le (by norm_num) (erratum4Map_seg3 h7 hx8).1,
          lt_trans (erratum4Map_seg3 h7 hx8).2 hx8⟩

private lemma isCirculationBlock_erratum4 :
    IsCirculationBlock erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus := by
  refine isCirculationBlock_iff.mpr ⟨le_rfl,
    isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
      isArbOneSidedLip_iff.mpr ?_, ?_, Or.inl ⟨2, rfl⟩⟩,
    fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩
  · refine ⟨by omega, continuous_erratum4Map,
      ⟨fun j hj ↦ ?_, WithTop.coe_lt_coe.mpr (by change (7 : ℝ) < 8; norm_num)⟩,
      ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun p hp ↦ ?_, fun htop ↦ (WithTop.coe_ne_top htop).elim⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        (dsimp [erratum4K]; norm_num)
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        (simp [erratum4K, erratum4Map_apply]; norm_num)
    · cases WithTop.coe_inj.mp hk.symm; rw [erratum4Map_apply]; norm_num
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; simp only [erratum4K] at hx; norm_num at hx
        exact (sub_pos.mpr (erratum4Map_seg0 hx.1 hx.2).1).le
      · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; simp only [erratum4K] at hx; norm_num at hx
        exact (sub_neg.mpr (erratum4Map_seg1 hx.1 hx.2).2).le
      · refine ⟨fun _ x hx ↦ ?_, fun ho ↦ absurd ho (by decide)⟩
        rw [segIoo_of_add_one_lt (by omega)] at hx; simp only [erratum4K] at hx; norm_num at hx
        exact (sub_pos.mpr (erratum4Map_seg2 hx.1 hx.2).1).le
      · refine ⟨fun he ↦ absurd he (by decide), fun _ x hx ↦ ?_⟩
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        simp only [erratum4K] at hx; norm_num at hx
        exact (sub_neg.mpr (erratum4Map_seg3 hx.1 hx.2).2).le
  · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨by simp [erratum4Lplus], fun L hL x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratum4Lplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        change x ∈ Set.Ioo 1 2 at hx; change 1 - erratum4Map x ≤ 1 * (x - 1)
        linarith [(erratum4Map_seg1 hx.1 hx.2).1, hx.1]
      · refine ⟨by simp [erratum4Lplus], fun L hL x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratum4Lplus] using hL.symm)
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        change x ∈ Set.Ioo 7 8 at hx; change 7 - erratum4Map x ≤ 1 * (x - 7)
        linarith [(erratum4Map_seg3 hx.1 hx.2).1, hx.1]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · refine ⟨by simp [erratum4Lminus], fun L k hL hk x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratum4Lminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratum4K] using hk.symm)
        simp only [erratum4K] at hx; norm_num at hx; exact (erratum4Map_seg0 hx.1 hx.2).2.2
      · refine ⟨by simp [erratum4Lminus], fun L k hL hk x hx ↦ ?_⟩
        have hL_eq : L = 1 / 2 := WithTop.coe_inj.mp (by simpa [erratum4Lminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        have hk_eq : k = 7 := WithTop.coe_inj.mp (by simpa [erratum4K] using hk.symm)
        subst hL_eq hk_eq; simp only [erratum4K] at hx; norm_num at hx
        linarith [(erratum4Map_seg2 hx.1 hx.2).2, hx.2]
  · intro i hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      simp [erratum4Lminus, erratum4Lplus, WithTop.coe_lt_top]
  · have hi0 : i = 0 := by omega
    subst hi0; rw [mem_iPlusSet]; simp [erratum4Lplus, erratum4Lminus]
  · have hi1' : i = 1 := by omega
    subst hi1'; rw [mem_iMinusSet]; simp [erratum4Lplus, erratum4Lminus]; norm_num

private lemma erratum4_barL_eq_one :
    barL erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ) erratum4Lminus erratum4Lplus = 1 := by
  have hK0 : erratum4K 0 = 0 := rfl
  have hleft : leftBoundLip erratum4Map (erratum4K 0) ((8 : ℝ) : WithTop ℝ) = 1 := by
    rw [leftBoundLip_apply, upperIoo_coe, hK0]
    refine max_eq_left (csSup_le ⟨(0 - erratum4Map 1) / (1 - 0), 1, by norm_num, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith [(erratum4Map_Ioo_0_8 hx.1 hx.2).1]) (by linarith [hx.1])) zero_le_one
  have hright : rightBoundLip erratum4Map (erratum4K 0) ((8 : ℝ) : WithTop ℝ) = 1 := by
    rw [rightBoundLip_coe, hK0]
    refine max_eq_left (csSup_le ⟨(erratum4Map 1 - 8) / (8 - 1), 1, by norm_num, rfl⟩ ?_)
    rintro _ ⟨x, hx, rfl⟩
    exact le_trans (div_nonpos_of_nonpos_of_nonneg
      (by linarith [(erratum4Map_Ioo_0_8 hx.1 hx.2).2]) (by linarith [hx.2])) zero_le_one
  refine le_antisymm ?_ (one_le_barL _ _ _ _ _ _)
  rw [barL_def, Finset.max'_le_iff]
  intro y hy; simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
  rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
  · linarith
  · linarith
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · rw [minLip_apply]; simp [erratum4Lminus, erratum4Lplus]
    · rw [minLip_apply]; dsimp [erratum4Lminus, erratum4Lplus]
      rw [min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]; simp; norm_num

private lemma erratum4_blockBetaOne_eq_half :
    blockBetaOne erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus = 1 / 2 := by
  have hblk := isCirculationBlock_erratum4
  have hβ0 : blockBetaZero erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus = 1 / 2 := by
    rw [hblk.blockBetaZero_eq, show 2 * (0 + 2) = 4 by norm_num, erratum4_barL_eq_one]; norm_num
  refine le_antisymm ?_ (hβ0 ▸ (blockBetaOne_bounds hblk).2.1)
  have hmem_all : ∀ β ∈ Set.Ioo (1 / 2 : ℝ) 1,
      β ∈ blockBetaOneSet erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
        erratum4Lminus erratum4Lplus := fun β hβ ↦ by
    refine mem_blockBetaOneSet.mpr ⟨hβ0.symm ▸ hβ, Or.inl ?_⟩
    have hc_ge : (7 : ℝ) ≤ blockCLim erratum4Map 0 erratum4K ((8 : ℝ) : WithTop ℝ) β := by
      simpa [erratum4K] using (blockDCSeq_monotone_and_tendsto hblk β).2.2.2.2.2.2.2.1
    have hsup_le : sSup (pbcMap erratum4Map β '' Set.Icc (erratum4K 0) (erratum4K 1)) ≤ 6 := by
      change sSup (pbcMap erratum4Map β '' Set.Icc 0 1) ≤ 6
      refine csSup_le ⟨pbcMap erratum4Map β 0, 0, by norm_num, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hg_le : erratum4Map x ≤ 6 := by
        rcases eq_or_lt_of_le hx.1 with rfl | hx0
        · rw [erratum4Map_apply]; norm_num
        · rcases eq_or_lt_of_le hx.2 with rfl | hx1
          · rw [erratum4Map_apply]; norm_num
          · exact (erratum4Map_seg0 hx0 hx1).2.1
      rw [pbcMap_apply]; nlinarith [hx.2, hβ.1, hβ.2]
    linarith
  by_contra hgt; push Not at hgt
  set γ := min (3 / 4) ((1 / 2 + blockBetaOne erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
    erratum4Lminus erratum4Lplus) / 2)
  have hγ_mem := hmem_all γ ⟨lt_min (by norm_num) (by linarith),
    lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hle : blockBetaOne erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus ≤ γ := by
    rw [blockBetaOne_def]
    exact csInf_le ⟨1 / 2, fun z hz ↦ (hβ0 ▸ (mem_blockBetaOneSet.mp hz).1.1).le⟩ hγ_mem
  linarith [min_le_right (3 / 4)
    ((1 / 2 + blockBetaOne erratum4Map 0 2 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus) / 2)]

private lemma erratum4_globalDetAlpha_le :
    globalDetAlpha erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus ≤ 2 / 3 := by
  have hblk_id : ∀ s < numCircBlocks 4 erratum4Lminus erratum4Lplus,
      circBlockM 4 erratum4Lminus erratum4Lplus s = 0 ∧
      circBlockR 4 erratum4Lminus erratum4Lplus s = 2 ∧
      circBlockLen 4 erratum4Lminus erratum4Lplus s = 4 ∧
      circBlockK 4 erratum4K erratum4Lminus erratum4Lplus s = erratum4K ∧
      circBlockKtop 4 erratum4K ((8 : ℝ) : WithTop ℝ) erratum4Lminus erratum4Lplus s =
        ((8 : ℝ) : WithTop ℝ) ∧
      circBlockLminus 4 erratum4Lminus erratum4Lplus s = erratum4Lminus ∧
      circBlockLplus 4 erratum4Lminus erratum4Lplus s = erratum4Lplus := fun s hs ↦ by
    obtain ⟨h01, h12, _, _⟩ := active_block_spec (blockBound_odd_lt_of_lt_numCircBlocks hs)
    have hle2 := blockBound_le 4 erratum4Lminus erratum4Lplus (2 * s + 2)
    have hb0 : blockBound 4 erratum4Lminus erratum4Lplus (2 * s) = 0 := by omega
    have hb1 : blockBound 4 erratum4Lminus erratum4Lplus (2 * s + 1) = 1 := by omega
    have hb2 : blockBound 4 erratum4Lminus erratum4Lplus (2 * s + 2) = 2 := by omega
    refine ⟨by rw [circBlockM_apply, hb1, hb0], by rw [circBlockR_apply, hb2, hb1],
      by rw [circBlockLen_apply, circBlockM_apply, circBlockR_apply, hb0, hb1, hb2],
      by ext j; rw [circBlockK_apply, hb0]; simp,
      by rw [circBlockKtop_apply, hb2, equilAt_of_ge (by norm_num)],
      by ext i; rw [circBlockLminus_apply, hb0]; simp,
      by ext i; rw [circBlockLplus_apply, hb0]; simp⟩
  have hfs_bar : firstStageBarL erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus ≤ 2 := by
    rw [firstStageBarL_def, Finset.max'_le_iff]
    rintro y hy; rcases Finset.mem_insert.mp hy with rfl | hy_img
    · rw [erratum4_barL_eq_one]; norm_num
    · obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.mp hy_img
      obtain ⟨_, _, hLen, hK, hKt, hLm, hLp⟩ := hblk_id s (Finset.mem_range.mp hs_mem)
      rw [circBlockBarL_apply, hLen, hK, hKt, hLm, hLp, erratum4_barL_eq_one]; norm_num
  have hfs_alpha : firstStageAlpha erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus ≤ 2 / 3 := by
    have h1 := one_le_barL erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ)
      erratum4Lminus erratum4Lplus
    have hge : barL erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ) erratum4Lminus erratum4Lplus + 1 ≤
        firstStageBarL erratum4Map 4 erratum4K ((8 : ℝ) : WithTop ℝ)
          erratum4Lminus erratum4Lplus := by
      rw [firstStageBarL_def]; exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
    rw [firstStageAlpha_def, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [globalDetAlpha_apply, Finset.max'_le_iff]
  rintro y hy; rcases Finset.mem_insert.mp hy with rfl | hy_img
  · exact hfs_alpha
  · obtain ⟨s, hs_mem, rfl⟩ := Finset.mem_image.mp hy_img
    obtain ⟨hM, hR, _, hK, hKt, hLm, hLp⟩ := hblk_id s (Finset.mem_range.mp hs_mem)
    rw [circBlockBetaOne_apply, hM, hR, hK, hKt, hLm, hLp, erratum4_blockBetaOne_eq_half]; norm_num

/-- Counterexample demonstrating one-step overshoot onto an even-indexed equilibrium above both
$\beta_1$ and `globalDetAlpha`: `erratum4Map` satisfies `IsCirculationBlock` ($m = 0, r = 2$,
$j_0 = 4$) and has zero interior fixed points in every open segment $(K_p, K_{p+1})$, yet for
$\alpha_* = 7 / 10 \in (\text{globalDetAlpha}, 1) \subseteq (\beta_1, 1)$ and non-equilibrium
initial state $x_0 = 20 / 43 \in (K_0, K_1)$, the trajectory hits $x_1 = K_2 = 2$ and converges to
$K_2$, which is neither $K_1$, nor $K_3$, nor inside any $(K_p, K_{p+1})$. -/
theorem erratum4_even_equilibrium_overshoot_counterexample :
    ∃ (g : ℝ → ℝ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (Lminus Lplus : ℕ → WithTop ℝ)
      (αStar αTop x₀ : ℝ),
      IsCirculationBlock g 0 2 K Ktop Lminus Lplus ∧
      IsAdmissibleArbEquilibria g 4 K Ktop Lminus Lplus ∧
      (∀ p < 4, ∀ y ∈ segIoo K 4 Ktop p, ¬ Function.IsFixedPt g y) ∧
      αStar ∈ Set.Ioo (blockBetaOne g 0 2 K Ktop Lminus Lplus) 1 ∧
      αStar ∈ Set.Ioo (globalDetAlpha g 4 K Ktop Lminus Lplus) 1 ∧
      αTop ∈ Set.Ioo αStar 1 ∧ x₀ ∈ Set.Ioo (K 0) (K 1) ∧ (∀ j ≤ 4, x₀ ≠ K j) ∧
      let x := pbcTraj g (fun _ ↦ αStar) x₀
      x 1 = K 2 ∧ Filter.Tendsto x Filter.atTop (nhds (K 2)) ∧
      (∀ i ∈ oddPairIdxSet 4, ¬ Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∧
      (∀ p < 4, ∀ xLim ∈ segIoo K 4 Ktop p, ¬ Filter.Tendsto x Filter.atTop (nhds xLim)) := by
  have hblk := isCirculationBlock_erratum4
  have hadm4 := hblk.toAdmissible
  refine ⟨erratum4Map, erratum4K, ((8 : ℝ) : WithTop ℝ), erratum4Lminus, erratum4Lplus,
    7 / 10, 4 / 5, 20 / 43, hblk, hadm4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp y hy hfix
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · rw [segIoo_of_add_one_lt (by omega)] at hy; simp only [erratum4K] at hy; norm_num at hy
      exact (erratum4Map_seg0 hy.1 hy.2).1.ne' hfix.eq
    · rw [segIoo_of_add_one_lt (by omega)] at hy; simp only [erratum4K] at hy; norm_num at hy
      exact (erratum4Map_seg1 hy.1 hy.2).2.ne hfix.eq
    · rw [segIoo_of_add_one_lt (by omega)] at hy; simp only [erratum4K] at hy; norm_num at hy
      exact (erratum4Map_seg2 hy.1 hy.2).1.ne' hfix.eq
    · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hy
      simp only [erratum4K] at hy; norm_num at hy
      exact (erratum4Map_seg3 hy.1 hy.2).2.ne hfix.eq
  · rw [erratum4_blockBetaOne_eq_half]; norm_num
  · exact ⟨lt_of_le_of_lt erratum4_globalDetAlpha_le (by norm_num), by norm_num⟩
  · norm_num
  · simp [erratum4K]; norm_num
  · intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
      rfl | rfl | rfl | rfl | rfl <;> (simp only [erratum4K]; norm_num)
  · dsimp only
    set x := pbcTraj erratum4Map (fun _ ↦ (7 / 10 : ℝ)) (20 / 43)
    have hx1 : x 1 = erratum4K 2 := by
      dsimp [x]; rw [pbcTraj_succ, pbcTraj_zero, pbcMap_apply, erratum4Map_apply]
      simp only [erratum4K]; norm_num
    have hx_lim : Filter.Tendsto x Filter.atTop (nhds (erratum4K 2)) :=
      tendsto_const_grid hadm4.toArbEquilibriaMap (by omega) (isPBCSolution_pbcTraj _ _ _) hx1
    refine ⟨hx1, hx_lim, fun i hi hlim_i ↦ ?_, fun p hp xLim hseg hlim_p ↦ ?_⟩
    · have heq := tendsto_nhds_unique hx_lim hlim_i
      rw [mem_oddPairIdxSet] at hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        (simp only [erratum4K] at heq; norm_num at heq)
    · have heq := tendsto_nhds_unique hx_lim hlim_p; rw [← heq] at hseg
      rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hseg; simp [erratum4K] at hseg
      · rw [segIoo_of_add_one_lt (by omega)] at hseg; simp [erratum4K] at hseg
      · rw [segIoo_of_add_one_lt (by omega)] at hseg; simp [erratum4K] at hseg
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hseg
        simp only [erratum4K] at hseg; norm_num at hseg

/-! ### 4. Extension to Countably Infinite Equilibrium Sequences -/

/-- Structural assumption for a continuous map $g : \mathbb{R} \to \mathbb{R}$ possessing a
strictly increasing, unbounded equilibrium sequence $\mathbb{K} = \{K_j\}_{j \in \mathbb{N}}$ with
$\lim_{j \to \infty} K_j = \infty$, alternating displacement signs on $(K_p, K_{p+1})$, and at
least one finite one-sided Lipschitz constant at every odd equilibrium $K_{2i+1}$. -/
def IsInfiniteEquilibriaMap (g : ℝ → ℝ) (K : ℕ → ℝ) (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  Continuous g ∧ StrictMono K ∧ Filter.Tendsto K Filter.atTop Filter.atTop ∧
  (∀ j : ℕ, g (K j) = K j) ∧
  (∀ p : ℕ, (Even p → ∀ x ∈ Set.Ioo (K p) (K (p + 1)), 0 ≤ g x - x) ∧
    (Odd p → ∀ x ∈ Set.Ioo (K p) (K (p + 1)), g x - x ≤ 0)) ∧
  (∀ i : ℕ, ((0 : WithTop ℝ) < Lplus i ∧ ∀ L : ℝ, Lplus i = (L : WithTop ℝ) →
      ∀ x ∈ Set.Ioo (K (2 * i + 1)) (K (2 * i + 2)),
        K (2 * i + 1) - g x ≤ L * (x - K (2 * i + 1))) ∧
    ((0 : WithTop ℝ) < Lminus i ∧ ∀ L : ℝ, Lminus i = (L : WithTop ℝ) →
      ∀ x ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1)),
        g x - K (2 * i + 1) ≤ L * (K (2 * i + 1) - x))) ∧
  (∀ i : ℕ, min (Lminus i) (Lplus i) < ⊤)

/-- Definitional unfolding of `IsInfiniteEquilibriaMap`. -/
lemma isInfiniteEquilibriaMap_def (g : ℝ → ℝ) (K : ℕ → ℝ) (Lminus Lplus : ℕ → WithTop ℝ) :
    IsInfiniteEquilibriaMap g K Lminus Lplus =
      (Continuous g ∧ StrictMono K ∧ Filter.Tendsto K Filter.atTop Filter.atTop ∧
      (∀ j : ℕ, g (K j) = K j) ∧
      (∀ p : ℕ, (Even p → ∀ x ∈ Set.Ioo (K p) (K (p + 1)), 0 ≤ g x - x) ∧
        (Odd p → ∀ x ∈ Set.Ioo (K p) (K (p + 1)), g x - x ≤ 0)) ∧
      (∀ i : ℕ, ((0 : WithTop ℝ) < Lplus i ∧ ∀ L : ℝ, Lplus i = (L : WithTop ℝ) →
          ∀ x ∈ Set.Ioo (K (2 * i + 1)) (K (2 * i + 2)),
            K (2 * i + 1) - g x ≤ L * (x - K (2 * i + 1))) ∧
        ((0 : WithTop ℝ) < Lminus i ∧ ∀ L : ℝ, Lminus i = (L : WithTop ℝ) →
          ∀ x ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1)),
            g x - K (2 * i + 1) ≤ L * (K (2 * i + 1) - x))) ∧
      (∀ i : ℕ, min (Lminus i) (Lplus i) < ⊤)) := by rfl

@[simp, grind =]
lemma isInfiniteEquilibriaMap_iff {g : ℝ → ℝ} {K : ℕ → ℝ} {Lminus Lplus : ℕ → WithTop ℝ} :
    IsInfiniteEquilibriaMap g K Lminus Lplus ↔
      Continuous g ∧ StrictMono K ∧ Filter.Tendsto K Filter.atTop Filter.atTop ∧
      (∀ j : ℕ, g (K j) = K j) ∧
      (∀ p : ℕ, (Even p → ∀ x ∈ Set.Ioo (K p) (K (p + 1)), 0 ≤ g x - x) ∧
        (Odd p → ∀ x ∈ Set.Ioo (K p) (K (p + 1)), g x - x ≤ 0)) ∧
      (∀ i : ℕ, ((0 : WithTop ℝ) < Lplus i ∧ ∀ L : ℝ, Lplus i = (L : WithTop ℝ) →
          ∀ x ∈ Set.Ioo (K (2 * i + 1)) (K (2 * i + 2)),
            K (2 * i + 1) - g x ≤ L * (x - K (2 * i + 1))) ∧
        ((0 : WithTop ℝ) < Lminus i ∧ ∀ L : ℝ, Lminus i = (L : WithTop ℝ) →
          ∀ x ∈ Set.Ioo (K (2 * i)) (K (2 * i + 1)),
            g x - K (2 * i + 1) ≤ L * (K (2 * i + 1) - x))) ∧
      (∀ i : ℕ, min (Lminus i) (Lplus i) < ⊤) := by rfl

namespace IsInfiniteEquilibriaMap

variable {g : ℝ → ℝ} {K : ℕ → ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

private lemma segIoo_eq_Ioo_of_lt {j₀ p : ℕ} (hp : p < j₀) :
    segIoo K j₀ (K j₀ : WithTop ℝ) p = Set.Ioo (K p) (K (p + 1)) := by
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hp) with hlt | heq
  · exact segIoo_of_add_one_lt hlt
  · rw [segIoo_of_le_add_one heq.ge, ← heq, upperIoo_coe]

/-- Restricting an infinite equilibrium grid to any even index $2 q$ ($q \ge 1$) yields an
admissible finite-grid instance `IsAdmissibleArbEquilibria` on $(K_0, K_{2q})$. -/
theorem toAdmissible_even (h : IsInfiniteEquilibriaMap g K Lminus Lplus) {q : ℕ} (hq : 1 ≤ q) :
    IsAdmissibleArbEquilibria g (2 * q) K (K (2 * q) : WithTop ℝ) Lminus Lplus := by
  obtain ⟨hg, hmono, _, hfix, hsign, hlip, hmin⟩ := isInfiniteEquilibriaMap_iff.mp h
  refine isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
    isArbOneSidedLip_iff.mpr ?_, fun i _ ↦ hmin i, Or.inl ⟨q, by ring⟩⟩
  · refine ⟨by omega, hg,
      ⟨fun j _ ↦ hmono (Nat.lt_succ_self j),
        WithTop.coe_lt_coe.mpr (hmono (by omega : 2 * q - 1 < 2 * q))⟩,
      ⟨fun j _ ↦ hfix j, fun k hk ↦ ?_⟩,
      fun p hp ↦ ?_, fun htop ↦ (WithTop.coe_ne_top htop).elim⟩
    · cases WithTop.coe_inj.mp hk.symm; exact hfix (2 * q)
    · rw [segIoo_eq_Ioo_of_lt hp]; exact hsign p
  · refine ⟨fun i hi ↦ ⟨(hlip i).1.1, fun L hL x hx ↦ ?_⟩,
      fun i hi ↦ ⟨(hlip i).2.1, fun L k hL hk x hx ↦ ?_⟩⟩
    · rw [segIoo_eq_Ioo_of_lt (by omega)] at hx; exact (hlip i).1.2 L hL x hx
    · rw [equilAt_of_lt (by omega : 2 * i + 1 < 2 * q)] at hk
      cases WithTop.coe_inj.mp hk.symm; exact (hlip i).2.2 L hL x hx

/-- Stabilization on every finite subinterval $(K_0, K_p)$ ($p \ge 1$) of an infinite equilibrium
grid. -/
theorem exists_alphaStar_tendsto_subinterval (h : IsInfiniteEquilibriaMap g K Lminus Lplus)
    {p : ℕ} (hp : 1 ≤ p) :
    ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
      ∀ αTop ∈ Set.Ioo αStar 1, ∀ {αSeq x : ℕ → ℝ},
        (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) → IsPBCSolution g αSeq x →
        x 0 ∈ Set.Ioo (K 0) (K p) →
        (∃ xLim : ℝ, Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim)) ∧
        ((∀ j : ℕ, 0 < j → 2 * j < p → x 0 ≠ K (2 * j)) →
          (∃ i : ℕ, 2 * i + 1 ≤ p ∧ Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∨
          (∃ r ≤ p, ∃ xLim ∈ Set.Ioo (K r) (K (r + 1)),
            Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim))) := by
  obtain ⟨_, hmono, _, _, _, _, _⟩ := isInfiniteEquilibriaMap_iff.mp h
  set q : ℕ := (p + 1) / 2
  have hq : 1 ≤ q := by dsimp [q]; omega
  have hbar := barL_div_add_one_mem_Ioo g (2 * q) K (K (2 * q) : WithTop ℝ) Lminus Lplus
  obtain ⟨αStar, hαStar, hspec⟩ :=
    exists_alphaStar_tendsto_arbEquilibria_even (h.toAdmissible_even hq) ⟨q, by ring⟩
  refine ⟨αStar, ⟨lt_trans hbar.1 hαStar.1, hαStar.2⟩,
    fun αTop hαTop αSeq x hαSeq hx hx0 ↦ ?_⟩
  have hx0_dom : x 0 ∈ upperIoo (K 0) (K (2 * q) : WithTop ℝ) := by
    rw [upperIoo_coe]; exact ⟨hx0.1, lt_of_lt_of_le hx0.2 (hmono.monotone (by dsimp [q]; omega))⟩
  obtain ⟨⟨xLim, _, hfix, hlim⟩, h2⟩ := hspec αTop hαTop hαSeq hx hx0_dom
  refine ⟨⟨xLim, hfix, hlim⟩, fun hne0 ↦ ?_⟩
  have hne0' : ∀ j : ℕ, 0 < j → 2 * j < 2 * q → x 0 ≠ K (2 * j) := fun j hj1 hj2 ↦ by
    rcases lt_or_ge (2 * j) p with hlt | hge
    · exact hne0 j hj1 hlt
    · exact (lt_of_lt_of_le hx0.2 (hmono.monotone hge)).ne
  rcases h2 hne0' with ⟨i, hi, hlim_i⟩ | ⟨r, hr, yLim, hseg, hfix_y, hlim_y⟩
  · rw [mem_oddPairIdxSet] at hi; exact Or.inl ⟨i, by dsimp [q] at hi; omega, hlim_i⟩
  · rw [segIoo_eq_Ioo_of_lt hr] at hseg
    exact Or.inr ⟨r, by dsimp [q] at hr; omega, yLim, hseg, hfix_y, hlim_y⟩

/-- Using $\lim_{j \to \infty} K_j = \infty$, any prescribed upper bound $B \in \mathbb{R}$ is
dominated by some even grid equilibrium $K_{2q}$ ($q \ge 1$), yielding a deterministic threshold
$\alpha_* \in (0, 1)$ that stabilizes all trajectories starting in $(K_0, B)$. -/
theorem exists_even_cutoff_and_alphaStar_of_bound
    (h : IsInfiniteEquilibriaMap g K Lminus Lplus) (B : ℝ) :
    ∃ q : ℕ, 1 ≤ q ∧ B < K (2 * q) ∧
      ∃ αStar ∈ Set.Ioo (0 : ℝ) 1,
        ∀ αTop ∈ Set.Ioo αStar 1, ∀ {αSeq x : ℕ → ℝ},
          (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) → IsPBCSolution g αSeq x →
          x 0 ∈ Set.Ioo (K 0) B →
          ∃ xLim ∈ Set.Ioo (K 0) (K (2 * q)),
            Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) := by
  obtain ⟨_, hmono, htend, _, _, _, _⟩ := isInfiniteEquilibriaMap_iff.mp h
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp htend (B + 1)).exists
  set q := max 1 N
  have hq : 1 ≤ q := le_max_left 1 N
  have hB_lt : B < K (2 * q) := by
    linarith [hN, hmono.monotone (show N ≤ 2 * q by dsimp [q]; omega)]
  have hbar := barL_div_add_one_mem_Ioo g (2 * q) K (K (2 * q) : WithTop ℝ) Lminus Lplus
  obtain ⟨αStar, hαStar, hspec⟩ :=
    exists_alphaStar_tendsto_arbEquilibria_even (h.toAdmissible_even hq) ⟨q, by ring⟩
  refine ⟨q, hq, hB_lt, αStar, ⟨lt_trans hbar.1 hαStar.1, hαStar.2⟩,
    fun αTop hαTop αSeq x hαSeq hx hx0 ↦ ?_⟩
  have hx0_dom : x 0 ∈ upperIoo (K 0) (K (2 * q) : WithTop ℝ) := by
    rw [upperIoo_coe]; exact ⟨hx0.1, lt_trans hx0.2 hB_lt⟩
  obtain ⟨⟨xLim, hxLim, hfix, hlim⟩, _⟩ := hspec αTop hαTop hαSeq hx hx0_dom
  rw [upperIoo_coe] at hxLim; exact ⟨xLim, hxLim, hfix, hlim⟩

end IsInfiniteEquilibriaMap

end Papers.arxiv_2208_08980
