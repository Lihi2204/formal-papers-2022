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

public import Papers.arxiv_2208_08980.BlockDeterministic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Counterexample for Odd Finite Terminal Equilibrium in Global Deterministic Stabilization

Constructs an explicit continuous piecewise-linear admissible map `erratumOddTerminalMap` on
$[0, 3]$ with $j_0 = 3$, $K_j = j$, $K_{j_0} = 3 < \infty$, and zero interior equilibria in any
open segment $(K_p, K_{p+1})$ ($p < 3$), demonstrating that for every
$\alpha_* \in (\bar{L}/(\bar{L} + 1), 1)$ there exist $\alpha^* \in (\alpha_*, 1)$, controls in
$[\alpha_*, \alpha^*]$, and an initial point $x_0 = 5 / 2 \in (K_0, K_3) \setminus \{K_2\}$ whose
PBC trajectory converges to $K_3 = 3 \notin \{K_{2i+1} : i \in I\}$, from Theorem 3.1
(`\label{thm:det}`) of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and
cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».erratumOddTerminalMap`: continuous piecewise-linear map on
  $\mathbb{R}$ with $j_0 = 3$, $K = (0, 1, 2)$, $K_3 = 3 < \infty$, and $g(x) = (x + 3) / 2$ on
  $[5 / 2, 3]$.
* `Papers.«arxiv-2208.08980».continuous_erratumOddTerminalMap`: global continuity on $\mathbb{R}$.
* `Papers.«arxiv-2208.08980».isAdmissibleArbEquilibria_erratumOddTerminalMap`: verification of
  `IsAdmissibleArbEquilibria` with $L_{2i+1}^\pm = 1$.
* `Papers.«arxiv-2208.08980».erratumOddTerminalMap_no_interior_fixedPt`: absence of interior
  fixed points on $(K_p, K_{p+1})$ for all $p < 3$.
* `Papers.«arxiv-2208.08980».erratum_thm_det_odd_finite_Ktop_counterexample`: counterexample to the
  omission of $K_{j_0}$ from the odd-equilibrium limit alternative in `\label{thm:det}` when $j_0$
  is odd and $K_{j_0} < \infty$.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{thm:det}` (lines 666--670): `erratumOddTerminalMap`,
    `erratum_thm_det_odd_finite_Ktop_counterexample`.
-/

public section

namespace Papers.arxiv_2208_08980

/-- Continuous piecewise-linear map on $\mathbb{R}$ with $j_0 = 3$, $K_j = j$ for $j < 3$, finite
odd terminal equilibrium $K_3 = 3$, and $g(x) = (x + 3) / 2$ on $[5 / 2, 3]$. -/
noncomputable def erratumOddTerminalMap (x : ℝ) : ℝ :=
  x + (1 / 2) * max 0 (min x (1 - x)) - (1 / 2) * max 0 (min (x - 1) (2 - x)) +
    (1 / 2) * max 0 (min (x - 2) (3 - x))

/-- Unapplied definitional unfolding of `erratumOddTerminalMap`. -/
lemma erratumOddTerminalMap_def :
    erratumOddTerminalMap = fun x ↦
      x + (1 / 2) * max 0 (min x (1 - x)) - (1 / 2) * max 0 (min (x - 1) (2 - x)) +
        (1 / 2) * max 0 (min (x - 2) (3 - x)) := by rfl

@[simp, grind =]
lemma erratumOddTerminalMap_apply (x : ℝ) :
    erratumOddTerminalMap x =
      x + (1 / 2) * max 0 (min x (1 - x)) - (1 / 2) * max 0 (min (x - 1) (2 - x)) +
        (1 / 2) * max 0 (min (x - 2) (3 - x)) := by rfl

/-- Global continuity of `erratumOddTerminalMap`. -/
theorem continuous_erratumOddTerminalMap : Continuous erratumOddTerminalMap := by
  rw [erratumOddTerminalMap_def]
  have ht : ∀ a b : ℝ, Continuous fun x : ℝ ↦ max 0 (min (x - a) (b - x)) := fun a b ↦
    continuous_const.max ((continuous_id.sub continuous_const).min
      (continuous_const.sub continuous_id))
  have ht0 : Continuous fun x : ℝ ↦ max 0 (min x (1 - x)) := by simpa using ht 0 1
  exact ((continuous_id.add (continuous_const.mul ht0)).sub
    (continuous_const.mul (ht 1 2))).add (continuous_const.mul (ht 2 3))

private lemma eotm_tent_zero_of_le {a b x : ℝ} (h : x ≤ a ∨ b ≤ x) :
    max 0 (min (x - a) (b - x)) = 0 := by
  refine max_eq_left ?_
  rcases h with ha | hb
  · exact min_le_of_left_le (by linarith)
  · exact min_le_of_right_le (by linarith)

private lemma eotm_seg0 {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x < erratumOddTerminalMap x ∧ erratumOddTerminalMap x < 1 := by
  rw [erratumOddTerminalMap_apply,
    eotm_tent_zero_of_le (a := 1) (b := 2) (Or.inl (by linarith)),
    eotm_tent_zero_of_le (a := 2) (b := 3) (Or.inl (by linarith))]
  have hmin_pos : 0 < min x (1 - x) := lt_min hx0 (by linarith)
  have hmax_eq : max 0 (min x (1 - x)) = min x (1 - x) := max_eq_right hmin_pos.le
  rw [hmax_eq]
  have hle : min x (1 - x) ≤ 1 - x := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

private lemma eotm_seg1 {x : ℝ} (hx1 : 1 < x) (hx2 : x < 2) :
    1 < erratumOddTerminalMap x ∧ erratumOddTerminalMap x < x := by
  rw [erratumOddTerminalMap_apply]
  have h0 : max 0 (min x (1 - x)) = 0 := by
    simpa using eotm_tent_zero_of_le (a := 0) (b := 1) (x := x) (Or.inr hx1.le)
  rw [h0, eotm_tent_zero_of_le (a := 2) (b := 3) (Or.inl hx2.le)]
  have hmin_pos : 0 < min (x - 1) (2 - x) := lt_min (by linarith) (by linarith)
  have hmax_eq : max 0 (min (x - 1) (2 - x)) = min (x - 1) (2 - x) := max_eq_right hmin_pos.le
  rw [hmax_eq]
  have hle : min (x - 1) (2 - x) ≤ x - 1 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private lemma eotm_seg2 {x : ℝ} (hx2 : 2 < x) (hx3 : x < 3) :
    x < erratumOddTerminalMap x ∧ erratumOddTerminalMap x < 3 := by
  rw [erratumOddTerminalMap_apply]
  have h0 : max 0 (min x (1 - x)) = 0 := by
    simpa using eotm_tent_zero_of_le (a := 0) (b := 1) (x := x) (Or.inr (by linarith))
  rw [h0, eotm_tent_zero_of_le (a := 1) (b := 2) (Or.inr hx2.le)]
  have hmin_pos : 0 < min (x - 2) (3 - x) := lt_min (by linarith) (by linarith)
  have hmax_eq : max 0 (min (x - 2) (3 - x)) = min (x - 2) (3 - x) := max_eq_right hmin_pos.le
  rw [hmax_eq]
  have hle : min (x - 2) (3 - x) ≤ 3 - x := min_le_right _ _
  exact ⟨by linarith, by linarith⟩

private lemma eotm_seg2_top {x : ℝ} (hx_ge : 5 / 2 ≤ x) (hx_lt : x ≤ 3) :
    erratumOddTerminalMap x = (x + 3) / 2 := by
  rw [erratumOddTerminalMap_apply]
  have h0 : max 0 (min x (1 - x)) = 0 := by
    simpa using eotm_tent_zero_of_le (a := 0) (b := 1) (x := x) (Or.inr (by linarith))
  rw [h0, eotm_tent_zero_of_le (a := 1) (b := 2) (Or.inr (by linarith))]
  rw [min_eq_right (by linarith : 3 - x ≤ x - 2), max_eq_right (by linarith : 0 ≤ 3 - x)]
  ring

/-- Verification that `erratumOddTerminalMap` satisfies `IsAdmissibleArbEquilibria` with $j_0 = 3$,
$K_j = j$, $K_3 = 3 < \infty$, and $L_{2i+1}^\pm = 1$. -/
theorem isAdmissibleArbEquilibria_erratumOddTerminalMap :
    IsAdmissibleArbEquilibria erratumOddTerminalMap 3 Nat.cast ((3 : ℝ) : WithTop ℝ)
      (fun _ ↦ 1) (fun _ ↦ 1) := by
  refine isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ?_,
    isArbOneSidedLip_iff.mpr ?_, fun _ _ ↦ by norm_num [WithTop.coe_lt_top],
    Or.inr ⟨3, rfl, 1 / 2, by norm_num, 1, by norm_num, fun x hx ↦ ?_⟩⟩
  · refine ⟨by omega, continuous_erratumOddTerminalMap,
      ⟨fun j hj ↦ by norm_cast; omega, WithTop.coe_lt_coe.mpr (by norm_num)⟩,
      ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun p hp ↦ ⟨fun he x hx ↦ ?_, fun ho x hx ↦ ?_⟩,
      fun ht ↦ absurd ht WithTop.coe_ne_top⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [erratumOddTerminalMap_apply]
    · cases WithTop.coe_inj.mp hk.symm; norm_num [erratumOddTerminalMap_apply]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num at hx
        exact sub_nonneg.mpr (eotm_seg0 hx.1 hx.2).1.le
      · exact absurd he (by decide)
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx; norm_num at hx
        exact sub_nonneg.mpr (eotm_seg2 hx.1 hx.2).1.le
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num at hx
        exact sub_nonpos.mpr (eotm_seg1 hx.1 hx.2).2.le
      · exact absurd ho (by decide)
  · refine ⟨fun i hi ↦ ⟨by norm_num, fun L hL x hx ↦ ?_⟩,
      fun i hi ↦ ⟨by norm_num, fun L k hL hk x hx ↦ ?_⟩⟩
    · have hi0 : i = 0 := by omega
      subst hi0; cases WithTop.coe_inj.mp hL.symm
      rw [segIoo_of_add_one_lt (by omega)] at hx; norm_num [-erratumOddTerminalMap_apply] at hx ⊢
      linarith [(eotm_seg1 hx.1 hx.2).1]
    · cases WithTop.coe_inj.mp hL.symm
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp hk.symm; norm_num [-erratumOddTerminalMap_apply] at hx ⊢
        linarith [(eotm_seg0 hx.1 hx.2).2]
      · rw [equilAt_of_ge (by omega)] at hk
        cases WithTop.coe_inj.mp hk.symm; norm_num [-erratumOddTerminalMap_apply] at hx ⊢
        linarith [(eotm_seg2 hx.1 hx.2).2]
  · rw [eotm_seg2_top (by linarith [hx.1]) hx.2.le]; linarith [hx.2]

/-- Absence of interior fixed points of `erratumOddTerminalMap` on all open segments $(K_p,
K_{p+1})$ ($p < 3$). -/
theorem erratumOddTerminalMap_no_interior_fixedPt :
    ∀ p < 3, ∀ y ∈ segIoo Nat.cast 3 ((3 : ℝ) : WithTop ℝ) p,
      ¬ Function.IsFixedPt erratumOddTerminalMap y := by
  intro p hp y hy hfix
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
  · rw [segIoo_of_add_one_lt (by omega)] at hy; norm_num at hy
    exact (eotm_seg0 hy.1 hy.2).1.ne' hfix.eq
  · rw [segIoo_of_add_one_lt (by omega)] at hy; norm_num at hy
    exact (eotm_seg1 hy.1 hy.2).2.ne hfix.eq
  · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hy; norm_num at hy
    exact (eotm_seg2 hy.1 hy.2).1.ne' hfix.eq

/-- Counterexample to the omission of $K_{j_0}$ from the odd-equilibrium limit alternative in
Theorem 3.1 (`\label{thm:det}`) of `arXiv:2208.08980v1`: when $j_0$ is odd and $K_{j_0} < \infty$,
every $\alpha_* \in (\bar{L}/(\bar{L} + 1), 1)$ admits a non-equilibrium initial point $x_0 = 5 / 2$
whose trajectory under constant control $\alpha_n = \alpha_*$ converges to $K_3 = 3$, outside both
$\{K_{2i+1} : i \in I\} = \{K_1\}$ and all open segments $(K_p, K_{p+1})$ ($p < 3$). -/
theorem erratum_thm_det_odd_finite_Ktop_counterexample :
    ∃ (g : ℝ → ℝ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (Lminus Lplus : ℕ → WithTop ℝ),
      IsAdmissibleArbEquilibria g 3 K Ktop Lminus Lplus ∧
      Odd 3 ∧
      (∃ k : ℝ, Ktop = (k : WithTop ℝ) ∧ Function.IsFixedPt g k) ∧
      ∀ αStar ∈ Set.Ioo
        (barL g 3 K Ktop Lminus Lplus / (barL g 3 K Ktop Lminus Lplus + 1)) 1,
        ∃ αTop ∈ Set.Ioo αStar 1, ∃ (αSeq : ℕ → ℝ) (x₀ : ℝ),
          (∀ n, αSeq n ∈ Set.Icc αStar αTop) ∧
          x₀ ∈ upperIoo (K 0) Ktop ∧
          (∀ j : ℕ, 0 < j → 2 * j < 3 → x₀ ≠ K (2 * j)) ∧
          let x := pbcTraj g αSeq x₀;
          Filter.Tendsto x Filter.atTop (nhds 3) ∧
          (∀ i ∈ oddPairIdxSet 3, ¬ Filter.Tendsto x Filter.atTop (nhds (K (2 * i + 1)))) ∧
          (∀ p < 3, ∀ xLim ∈ segIoo K 3 Ktop p, ¬ Filter.Tendsto x Filter.atTop (nhds xLim)) := by
  have hadm := isAdmissibleArbEquilibria_erratumOddTerminalMap
  have hbar := barL_div_add_one_mem_Ioo erratumOddTerminalMap 3 Nat.cast ((3 : ℝ) : WithTop ℝ)
    (fun _ ↦ 1) (fun _ ↦ 1)
  refine ⟨erratumOddTerminalMap, Nat.cast, ((3 : ℝ) : WithTop ℝ), fun _ ↦ 1, fun _ ↦ 1,
    hadm, ⟨1, by norm_num⟩, ⟨3, rfl, hadm.toArbEquilibriaMap.map_of_Ktop_eq rfl⟩,
    fun αStar hαStar ↦ ?_⟩
  have hα0 : 0 < αStar := lt_trans hbar.1 hαStar.1
  have hα1 : αStar < 1 := hαStar.2
  refine ⟨(αStar + 1) / 2, ⟨by linarith, by linarith⟩, fun _ ↦ αStar, 5 / 2,
    fun _ ↦ ⟨le_rfl, by linarith⟩, by rw [upperIoo_coe]; norm_num,
    fun j hj1 hj2 ↦ by rcases (by omega : j = 1) with rfl; norm_num, ?_⟩
  dsimp only
  set x := pbcTraj erratumOddTerminalMap (fun _ ↦ αStar) (5 / 2)
  set r : ℝ := (1 + αStar) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lt1 : r < 1 := by dsimp [r]; linarith
  have hx_formula : ∀ n : ℕ, 5 / 2 ≤ x n ∧ x n < 3 ∧ 3 - x n = r ^ n * (1 / 2) := by
    intro n; induction n with
    | zero => dsimp [x]; norm_num
    | succ n ih =>
      obtain ⟨hge, hlt, heq⟩ := ih
      have hg : erratumOddTerminalMap (x n) = (x n + 3) / 2 := eotm_seg2_top hge hlt.le
      have hstep : 3 - x (n + 1) = r * (3 - x n) := by
        dsimp [x]; rw [pbcTraj_succ, pbcMap_apply, hg]; dsimp [r]; ring
      have hpow : 3 - x (n + 1) = r ^ (n + 1) * (1 / 2) := by rw [hstep, heq, pow_succ']; ring
      have hdiff_pos : 0 < 3 - x (n + 1) := by rw [hstep]; exact mul_pos hr_pos (by linarith)
      have hdiff_le : 3 - x (n + 1) ≤ 1 / 2 := by
        rw [hstep]; nlinarith [hr_lt1]
      exact ⟨by linarith, by linarith, hpow⟩
  have hx_eq : x = fun n ↦ 3 - r ^ n * (1 / 2) := funext fun n ↦ by linarith [(hx_formula n).2.2]
  have hlim : Filter.Tendsto x Filter.atTop (nhds 3) := by
    rw [hx_eq]
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1).mul tendsto_const_nhds)
  refine ⟨hlim, fun i hi hlim_i ↦ ?_, fun p hp xLim hseg hlim_p ↦ ?_⟩
  · have hi0 : i = 0 := by rw [mem_oddPairIdxSet] at hi; omega
    subst hi0; have heq := tendsto_nhds_unique hlim hlim_i; norm_num at heq
  · have heq := tendsto_nhds_unique hlim hlim_p; rw [← heq] at hseg
    rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with rfl | rfl | rfl
    · rw [segIoo_of_add_one_lt (by omega)] at hseg; norm_num at hseg
    · rw [segIoo_of_add_one_lt (by omega)] at hseg; norm_num at hseg
    · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hseg; norm_num at hseg

end Papers.arxiv_2208_08980
