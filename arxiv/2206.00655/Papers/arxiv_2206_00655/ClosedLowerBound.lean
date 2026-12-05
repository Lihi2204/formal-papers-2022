module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Gouleakis, Konstantinos Lakis,
   Golnoosh Shahkarami, "Learning-Augmented Algorithms for Online TSP on the Line",
   arXiv:2206.00655, https://arxiv.org/abs/2206.00655. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00655.Defs
public import Papers.arxiv_2206_00655.OptTheory

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed Online TSP Lower Bound (`1.5 - ε`) and Magician-Trick Attack Machinery

This module formalizes the "magician's trick" attack on the evenly spaced grid in `[-1, 1]`
and proves Theorem 2 (`the:CompetitiveRatio`, `main.tex:159-163, 411`) of Gouleakis, Lakis,
and Shahkarami, *"Learning-Augmented Algorithms for Online TSP on the Line"*
(`arXiv:2206.00655`).

The grid definitions, stopping-time lemma `exists_attack_stopping_time`, and offline tour
construction `attackOptWaypoints` are shared with the `1.25 - ε` open `LF` lower bound
(`the:LFAttack`) in `OpenBounds.lean`.

## Main definitions

* `gridPos`, `gridSideIdx`, `gridBaseInst`, `gridAttackInst`, `gridPred`: base and frozen
  `2k`-point grid instances on `[-1, 1]` with perfect `LOCATIONS` predictions.
* `attackOptWaypoints`, `attackOptTraj`: the 4-unit-time optimal closed tour
  `0 → -s → s → 0` serving all grid requests (and `(0, 4)` at `t = 4`).

## Main results

* `exists_attack_stopping_time`: stopping time `t* ∈ [1, 2]` with `t* + |γ(t*)| = 2` and
  `t + |γ(t)| < 2` for all `t ∈ [0, t*)`.
* `gridAttack_no_serve_le_tStar`: no non-origin grid request of `gridAttackInst` can be
  served at or before `t*`.
* `theorem_CompetitiveRatio`: Theorem 2 (`the:CompetitiveRatio`), showing that for every
  `ε > 0`, no closed `LOCATIONS` algorithm is `(1.5 - ε)`-competitive even under perfect
  predictions (`η = 0`).
-/

namespace Papers.arxiv_2206_00655

public section

/-! ### Stopping-time lemma for the magician's trick -/

/-- For any unit-speed trajectory `γ` starting at `0`, there exists a stopping time
`tStar ∈ [1, 2]` such that `tStar + |γ.pos tStar| = 2` and `t + |γ.pos t| < 2` for every
`t ∈ [0, tStar)`. -/
public theorem exists_attack_stopping_time (γ : Trajectory) :
    ∃ tStar : ℝ, 1 ≤ tStar ∧ tStar ≤ 2 ∧
      tStar + |γ.pos tStar| = 2 ∧
      ∀ t : ℝ, 0 ≤ t → t < tStar → t + |γ.pos t| < 2 := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ 2 ∧ 2 ≤ t + |γ.pos t|}
  have h2_mem : (2 : ℝ) ∈ S := ⟨by norm_num, le_rfl, by linarith [abs_nonneg (γ.pos 2)]⟩
  have hS_ne : S.Nonempty := ⟨2, h2_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  let tStar : ℝ := sInf S
  have htStar_ge0 : 0 ≤ tStar := le_csInf hS_ne (fun t ht => ht.1)
  have htStar_le2 : tStar ≤ 2 := csInf_le hS_bdd h2_mem
  have hlt_lt2 : ∀ t : ℝ, 0 ≤ t → t < tStar → t + |γ.pos t| < 2 := by
    intro t ht0 htlt
    by_contra hge
    push Not at hge
    have hmem : t ∈ S := ⟨ht0, le_of_lt (htlt.trans_le htStar_le2), hge⟩
    linarith [csInf_le hS_bdd hmem]
  have hge2 : 2 ≤ tStar + |γ.pos tStar| := by
    by_contra hlt
    push Not at hlt
    let δ : ℝ := (2 - (tStar + |γ.pos tStar|)) / 3
    have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
    obtain ⟨t, htS, ht_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ_pos
    have ht_ge : tStar ≤ t := csInf_le hS_bdd htS
    have hlip := γ.unit_speed t tStar htS.1 htStar_ge0
    have habs_diff : |γ.pos t| - |γ.pos tStar| ≤ |γ.pos t - γ.pos tStar| :=
      abs_sub_abs_le_abs_sub (γ.pos t) (γ.pos tStar)
    have ht_sub : |t - tStar| = t - tStar := abs_of_nonneg (sub_nonneg.mpr ht_ge)
    rw [ht_sub] at hlip
    have ht_lt' : t < tStar + (2 - (tStar + |γ.pos tStar|)) / 3 := ht_lt
    linarith [htS.2.2]
  have htStar_ge1 : 1 ≤ tStar := by
    have hpos := γ.abs_pos_le htStar_ge0
    linarith
  have hle2 : tStar + |γ.pos tStar| ≤ 2 := by
    by_contra hgt
    push Not at hgt
    let δ : ℝ := min (tStar / 2) ((tStar + |γ.pos tStar| - 2) / 3)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le1 : δ ≤ tStar / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ (tStar + |γ.pos tStar| - 2) / 3 := min_le_right _ _
    have ht0 : 0 ≤ tStar - δ := by linarith
    have ht_lt : tStar - δ < tStar := by linarith
    have hlt2 := hlt_lt2 (tStar - δ) ht0 ht_lt
    have hlip := γ.unit_speed tStar (tStar - δ) htStar_ge0 ht0
    have habs_diff : |γ.pos tStar| - |γ.pos (tStar - δ)| ≤ |γ.pos tStar - γ.pos (tStar - δ)| :=
      abs_sub_abs_le_abs_sub (γ.pos tStar) (γ.pos (tStar - δ))
    have ht_sub : |tStar - (tStar - δ)| = δ := by
      have : tStar - (tStar - δ) = δ := by ring
      rw [this, abs_of_pos hδ_pos]
    rw [ht_sub] at hlip
    linarith
  exact ⟨tStar, htStar_ge1, htStar_le2, le_antisymm hle2 hge2, hlt_lt2⟩

/-! ### Grid positions, base/attack instances, and optimal tour -/

/-- Position of index `i : Fin (2 * k + 1)` on the uniform grid in `[-1, 1]`:
index `0` is the origin `0`, indices `1..k` are `-j/k`, and indices `k+1..2k` are `+j/k`. -/
@[expose] public noncomputable def gridPos (k : ℕ) (i : Fin (2 * k + 1)) : ℝ :=
  if i.1 = 0 then 0
  else if i.1 ≤ k then -((i.1 : ℝ) / (k : ℝ))
  else ((i.1 - k : ℕ) : ℝ) / (k : ℝ)

public theorem gridPos_zero (k : ℕ) : gridPos k 0 = 0 := by
  simp [gridPos]

public theorem gridPos_ne_zero (k : ℕ) (hk : 0 < k) {i : Fin (2 * k + 1)} (hi : i ≠ 0) :
    gridPos k i ≠ 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
  unfold gridPos
  simp only [h0, ↓reduceIte]
  split_ifs with hle
  · have hpos : (0 : ℝ) < (i.1 : ℝ) / (k : ℝ) :=
      div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hk_pos
    linarith
  · have hsub : 0 < i.1 - k := by omega
    have hpos : (0 : ℝ) < ((i.1 - k : ℕ) : ℝ) / (k : ℝ) :=
      div_pos (Nat.cast_pos.mpr hsub) hk_pos
    linarith

public theorem gridPos_abs_le_one (k : ℕ) (hk : 0 < k) (i : Fin (2 * k + 1)) :
    |gridPos k i| ≤ 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  unfold gridPos
  split_ifs with h0 hle
  · simp
  · rw [abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos))]
    exact (div_le_one hk_pos).mpr (Nat.cast_le.mpr hle)
  · rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (le_of_lt hk_pos))]
    have hsub : i.1 - k ≤ k := by omega
    exact (div_le_one hk_pos).mpr (Nat.cast_le.mpr hsub)

public theorem gridPos_neg_idx (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    gridPos k ⟨j, by omega⟩ = -((j : ℝ) / (k : ℝ)) := by
  unfold gridPos
  have h0 : j ≠ 0 := by omega
  simp [h0, hjk]

public theorem gridPos_pos_idx (k j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    gridPos k ⟨k + j, by omega⟩ = (j : ℝ) / (k : ℝ) := by
  unfold gridPos
  have h0 : k + j ≠ 0 := by omega
  have hle : ¬ (k + j ≤ k) := by omega
  simp only [h0, hle, ↓reduceIte, Nat.add_sub_cancel_left]

/-- Index of `s * (j / k)` on the `2k`-grid for `s ∈ {-1, 1}` and `1 ≤ j ≤ k`. -/
@[expose] public noncomputable def gridSideIdx (k : ℕ) (s : ℝ) (j : ℕ) (_hj1 : 1 ≤ j)
    (hjk : j ≤ k) : Fin (2 * k + 1) :=
  if s < 0 then ⟨j, by omega⟩ else ⟨k + j, by omega⟩

public theorem gridPos_sideIdx (k : ℕ) (s : ℝ) (hs : s = -1 ∨ s = 1)
    (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    gridPos k (gridSideIdx k s j hj1 hjk) = s * ((j : ℝ) / (k : ℝ)) := by
  unfold gridSideIdx
  rcases hs with rfl | rfl
  · simp only [show (-1 : ℝ) < 0 by norm_num, ↓reduceIte]
    rw [gridPos_neg_idx k j hj1 hjk]; ring
  · simp only [show ¬ ((1 : ℝ) < 0) by norm_num, ↓reduceIte]
    rw [gridPos_pos_idx k j hj1 hjk]; ring

public theorem gridSideIdx_ne_zero (k : ℕ) (s : ℝ) (j : ℕ) (hj1 : 1 ≤ j) (hjk : j ≤ k) :
    gridSideIdx k s j hj1 hjk ≠ 0 := by
  unfold gridSideIdx
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega

/-- Perfect `LOCATIONS` prediction on the `2k`-grid. -/
@[expose] public noncomputable def gridPred (k : ℕ) : LocationsPred (2 * k) where
  pred := gridPos k
  pred_zero := gridPos_zero k

/-- Base instance on the `2k`-grid: origin `(0, 0)` plus `(x, 2 - |x|)` for `x = ±j/k`. -/
@[expose] public noncomputable def gridBaseInst (k : ℕ) (hk : 0 < k) : Instance (2 * k) where
  req i :=
    if i.1 = 0 then Request.origin
    else ⟨gridPos k i, 2 - |gridPos k i|, by linarith [gridPos_abs_le_one k hk i]⟩
  req_zero := by simp

/-- Attack instance freezing grid points on side `s ∈ {-1, 1}` with `|x| ≤ r` to release time
`4 - |x|`. -/
@[expose] public noncomputable def gridAttackInst (k : ℕ) (hk : 0 < k) (s r : ℝ) :
    Instance (2 * k) where
  req i :=
    if i.1 = 0 then Request.origin
    else if 0 < s * gridPos k i ∧ |gridPos k i| ≤ r then
      ⟨gridPos k i, 4 - |gridPos k i|, by linarith [gridPos_abs_le_one k hk i]⟩
    else
      ⟨gridPos k i, 2 - |gridPos k i|, by linarith [gridPos_abs_le_one k hk i]⟩
  req_zero := by simp

public theorem gridAttackInst_pos (k : ℕ) (hk : 0 < k) (s r : ℝ) (i : Fin (2 * k + 1)) :
    ((gridAttackInst k hk s r).req i).pos = gridPos k i := by
  unfold gridAttackInst
  dsimp only
  split_ifs with h0
  · have : i = 0 := Fin.ext h0
    rw [this, gridPos_zero]; rfl
  · rfl
  · rfl

public theorem gridBaseInst_pos (k : ℕ) (hk : 0 < k) (i : Fin (2 * k + 1)) :
    ((gridBaseInst k hk).req i).pos = gridPos k i := by
  unfold gridBaseInst
  dsimp only
  split_ifs with h0
  · have : i = 0 := Fin.ext h0
    rw [this, gridPos_zero]; rfl
  · rfl

public theorem gridBaseInst_rel (k : ℕ) (hk : 0 < k) {i : Fin (2 * k + 1)} (h0 : i.1 ≠ 0) :
    ((gridBaseInst k hk).req i).rel = 2 - |gridPos k i| := by
  unfold gridBaseInst; dsimp only; split_ifs with h <;> [exact absurd h h0; rfl]

public theorem gridAttackInst_rel_frz (k : ℕ) (hk : 0 < k) (s r : ℝ) {i : Fin (2 * k + 1)}
    (h0 : i.1 ≠ 0) (hfrz : 0 < s * gridPos k i ∧ |gridPos k i| ≤ r) :
    ((gridAttackInst k hk s r).req i).rel = 4 - |gridPos k i| := by
  unfold gridAttackInst; dsimp only; split_ifs with h1 <;> [exact absurd h1 h0; rfl]

public theorem gridAttackInst_rel_unfrz (k : ℕ) (hk : 0 < k) (s r : ℝ) {i : Fin (2 * k + 1)}
    (h0 : i.1 ≠ 0) (hfrz : ¬ (0 < s * gridPos k i ∧ |gridPos k i| ≤ r)) :
    ((gridAttackInst k hk s r).req i).rel = 2 - |gridPos k i| := by
  unfold gridAttackInst; dsimp only; split_ifs with h1 <;> [exact absurd h1 h0; rfl]

public theorem gridAttackInst_maxPredErr (k : ℕ) (hk : 0 < k) (s r : ℝ) :
    maxPredErr (gridAttackInst k hk s r) (gridPred k) = 0 := by
  apply le_antisymm _ (maxPredErr_nonneg _ _)
  refine maxPredErr_le_of_forall _ _ fun i => ?_
  simp [gridAttackInst_pos, gridPred]

public theorem gridAttackInst_span (k : ℕ) (hk : 0 < k) (s r : ℝ) :
    span (gridAttackInst k hk s r) = 2 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hk)
  have hL : leftExt (gridAttackInst k hk s r) = -1 := by
    apply le_antisymm
    · calc leftExt (gridAttackInst k hk s r)
          ≤ ((gridAttackInst k hk s r).req ⟨k, by omega⟩).pos := leftExt_le _ _
        _ = -1 := by
            rw [gridAttackInst_pos, gridPos_neg_idx k k hk le_rfl, div_self hk_ne]
    · refine le_leftExt_of_forall _ fun i => ?_
      rw [gridAttackInst_pos]
      exact (abs_le.mp (gridPos_abs_le_one k hk i)).1
  have hR : rightExt (gridAttackInst k hk s r) = 1 := by
    apply le_antisymm
    · refine rightExt_le_of_forall _ fun i => ?_
      rw [gridAttackInst_pos]
      exact (abs_le.mp (gridPos_abs_le_one k hk i)).2
    · calc (1 : ℝ)
          = ((gridAttackInst k hk s r).req ⟨k + k, by omega⟩).pos := by
            rw [gridAttackInst_pos, gridPos_pos_idx k k hk le_rfl, div_self hk_ne]
        _ ≤ rightExt (gridAttackInst k hk s r) := le_rightExt _ _
  rw [span_eq_right_sub_left, hL, hR]
  norm_num

/-- Base and attack instances agree strictly before `tStar = 2 - r`. -/
public theorem gridBase_attack_agree_lt (k : ℕ) (hk : 0 < k) (s r : ℝ) (i : Fin (2 * k + 1)) :
    (((gridBaseInst k hk).req i).rel < 2 - r ∨ ((gridAttackInst k hk s r).req i).rel < 2 - r) →
    (gridBaseInst k hk).req i = (gridAttackInst k hk s r).req i := by
  intro hlt
  by_cases h0 : i.1 = 0
  · have hi0 : i = 0 := Fin.ext h0
    rw [hi0, (gridBaseInst k hk).req_zero, (gridAttackInst k hk s r).req_zero]
  · by_cases hfrz : 0 < s * gridPos k i ∧ |gridPos k i| ≤ r
    · exfalso
      rw [gridBaseInst_rel k hk h0, gridAttackInst_rel_frz k hk s r h0 hfrz] at hlt
      have h1 := gridPos_abs_le_one k hk i
      rcases hfrz with ⟨_, hle⟩
      rcases hlt with h1' | h2' <;> linarith
    · unfold gridBaseInst gridAttackInst
      dsimp only
      split_ifs; rfl

/-- The 4-unit-time optimal closed tour `0 → -s → s → 0` for the magician's trick. -/
@[expose] public def attackOptWaypoints (s : ℝ) (hs : s = -1 ∨ s = 1) : Waypoints where
  pts := [(0, 0), (1, -s), (3, s), (4, 0)]
  nonempty := by simp
  head_zero := rfl
  chain := by
    have habs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine List.IsChain.cons_cons ⟨by norm_num, ?_⟩
      (List.IsChain.cons_cons ⟨by norm_num, ?_⟩
        (List.IsChain.cons_cons ⟨by norm_num, ?_⟩ (List.IsChain.singleton _)))
    · simp only [sub_zero, abs_neg, habs]; norm_num
    · have : s - -s = 2 * s := by ring
      rw [this, abs_mul, habs]; norm_num
    · simp only [zero_sub, abs_neg, habs]; norm_num

/-- Trajectory of the 4-unit-time optimal closed tour `0 → -s → s → 0`. -/
@[expose] public noncomputable def attackOptTraj (s : ℝ) (hs : s = -1 ∨ s = 1) : Trajectory :=
  (attackOptWaypoints s hs).toTrajectory

public theorem attackOptTraj_pos_four (s : ℝ) (hs : s = -1 ∨ s = 1) :
    (attackOptTraj s hs).pos 4 = 0 := by
  have hmem : ((4 : ℝ), (0 : ℝ)) ∈ (attackOptWaypoints s hs).pts := by
    simp [attackOptWaypoints]
  exact (attackOptWaypoints s hs).pos_of_mem hmem

public theorem attackOptTraj_seg13 (s : ℝ) (hs : s = -1 ∨ s = 1) {t : ℝ}
    (ht1 : 1 ≤ t) (ht3 : t ≤ 3) :
    (attackOptTraj s hs).pos t = s * (t - 2) := by
  have h := (attackOptWaypoints s hs).pos_of_adj [(0, 0)] [(4, 0)] (a := (1, -s)) (b := (3, s))
    rfl ht1 ht3
  change (attackOptWaypoints s hs).toTrajectory.pos t = _
  rw [h, linInterp_of_ne (by norm_num)]
  ring

public theorem attackOptTraj_seg34 (s : ℝ) (hs : s = -1 ∨ s = 1) {t : ℝ}
    (ht3 : 3 ≤ t) (ht4 : t ≤ 4) :
    (attackOptTraj s hs).pos t = s * (4 - t) := by
  have h := (attackOptWaypoints s hs).pos_of_adj [(0, 0), (1, -s)] [] (a := (3, s)) (b := (4, 0))
    rfl ht3 ht4
  change (attackOptWaypoints s hs).toTrajectory.pos t = _
  rw [h, linInterp_of_ne (by norm_num)]
  ring

/-- `attackOptTraj s hs` serves every grid request of `gridAttackInst` by `t = 4`. -/
public theorem attackOptTraj_serves_grid (k : ℕ) (hk : 0 < k) (s r : ℝ)
    (hs : s = -1 ∨ s = 1) (i : Fin (2 * k + 1)) :
    ((gridAttackInst k hk s r).req i).ServedBy (attackOptTraj s hs) 4 := by
  by_cases h0 : i.1 = 0
  · have hi0 : i = 0 := Fin.ext h0
    rw [hi0, (gridAttackInst k hk s r).req_zero]
    exact ⟨0, le_rfl, by norm_num, (attackOptTraj s hs).pos_zero⟩
  · set x := gridPos k i
    have hx_le1 : |x| ≤ 1 := gridPos_abs_le_one k hk i
    have hx_nn : 0 ≤ |x| := abs_nonneg x
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hmul_abs : |s * x| = |x| := by rw [abs_mul, hs_abs, one_mul]
    by_cases hfrz : 0 < s * x ∧ |x| ≤ r
    · have hrel : ((gridAttackInst k hk s r).req i).rel = 4 - |x| :=
        gridAttackInst_rel_frz k hk s r h0 hfrz
      have hpos : ((gridAttackInst k hk s r).req i).pos = x := gridAttackInst_pos k hk s r i
      have hsx : s * x = |x| := by rw [← hmul_abs, abs_of_pos hfrz.1]
      refine ⟨4 - |x|, by linarith, by linarith, ?_⟩
      rw [hpos, attackOptTraj_seg34 s hs (by linarith) (by linarith)]
      have hcalc : s * (4 - (4 - |x|)) = s * (s * x) := by rw [← hsx]; ring
      rw [hcalc, ← mul_assoc, hs2, one_mul]
    · have hrel : ((gridAttackInst k hk s r).req i).rel = 2 - |x| :=
        gridAttackInst_rel_unfrz k hk s r h0 hfrz
      have hpos : ((gridAttackInst k hk s r).req i).pos = x := gridAttackInst_pos k hk s r i
      by_cases hsign : 0 ≤ s * x
      · have hsx : s * x = |x| := by rw [← hmul_abs, abs_of_nonneg hsign]
        refine ⟨2 + |x|, by linarith, by linarith, ?_⟩
        rw [hpos, attackOptTraj_seg13 s hs (by linarith) (by linarith)]
        have hcalc : s * (2 + |x| - 2) = s * (s * x) := by rw [← hsx]; ring
        rw [hcalc, ← mul_assoc, hs2, one_mul]
      · push Not at hsign
        have hsx : s * x = -|x| := by rw [← hmul_abs, abs_of_neg hsign]; ring
        refine ⟨2 - |x|, by linarith, by linarith, ?_⟩
        rw [hpos, attackOptTraj_seg13 s hs (by linarith) (by linarith)]
        have hcalc : s * (2 - |x| - 2) = s * (s * x) := by rw [hsx]; ring
        rw [hcalc, ← mul_assoc, hs2, one_mul]

public theorem gridAttackInst_closedOpt_eq_four (k : ℕ) (hk : 0 < k) (s r : ℝ)
    (hs : s = -1 ∨ s = 1) :
    closedOpt (gridAttackInst k hk s r) = 4 := by
  apply le_antisymm
  · exact closedOpt_le
      ⟨⟨by norm_num, fun i => attackOptTraj_serves_grid k hk s r hs i⟩,
        attackOptTraj_pos_four s hs⟩
  · have h := two_mul_span_le_closedOpt (gridAttackInst k hk s r)
    rw [gridAttackInst_span k hk s r] at h
    linarith

/-- No non-origin grid request of `gridAttackInst` can be served at or before `tStar`. -/
public theorem gridAttack_no_serve_le_tStar (k : ℕ) (hk : 0 < k)
    (γ_base γ_atk : Trajectory) (tStar s r : ℝ)
    (hs : s = -1 ∨ s = 1)
    (htStar_le2 : tStar ≤ 2)
    (hr_eq : r = 2 - tStar)
    (hpos_tStar : γ_base.pos tStar = s * r)
    (hlt2 : ∀ t : ℝ, 0 ≤ t → t < tStar → t + |γ_base.pos t| < 2)
    (hagree : ∀ t : ℝ, 0 ≤ t → t ≤ tStar → γ_atk.pos t = γ_base.pos t)
    {i : Fin (2 * k + 1)} (hi : i ≠ 0) {t_i : ℝ}
    (hrel : ((gridAttackInst k hk s r).req i).rel ≤ t_i)
    (hpos : γ_atk.pos t_i = ((gridAttackInst k hk s r).req i).pos) :
    tStar < t_i := by
  by_contra hle
  push Not at hle
  have h0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
  have ht_nn : 0 ≤ t_i := ((gridAttackInst k hk s r).req i).rel_nonneg.trans hrel
  have hx_ne : gridPos k i ≠ 0 := gridPos_ne_zero k hk hi
  have hx_le1 : |gridPos k i| ≤ 1 := gridPos_abs_le_one k hk i
  rw [gridAttackInst_pos] at hpos
  by_cases hfrz : 0 < s * gridPos k i ∧ |gridPos k i| ≤ r
  · have hrel_eq : ((gridAttackInst k hk s r).req i).rel = 4 - |gridPos k i| :=
      gridAttackInst_rel_frz k hk s r h0 hfrz
    rw [hrel_eq] at hrel
    linarith
  · have hrel_eq : ((gridAttackInst k hk s r).req i).rel = 2 - |gridPos k i| :=
      gridAttackInst_rel_unfrz k hk s r h0 hfrz
    rw [hrel_eq] at hrel
    rw [hagree t_i ht_nn hle] at hpos
    rcases lt_or_eq_of_le hle with hlt | rfl
    · have hlt' := hlt2 t_i ht_nn hlt
      rw [hpos] at hlt'
      linarith
    · rw [hpos_tStar] at hpos
      have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
      have hr_nn : 0 ≤ r := by linarith
      have hr_pos : 0 < r := by
        rcases eq_or_lt_of_le hr_nn with hr0 | hrp
        · exfalso; apply hx_ne; rw [← hpos, ← hr0, mul_zero]
        · exact hrp
      apply hfrz
      constructor
      · rw [← hpos, ← mul_assoc, hs2, one_mul]; exact hr_pos
      · rw [← hpos, abs_mul, hs_abs, one_mul, abs_of_nonneg hr_nn]

/-- Helper for travel time lower bound between two non-negative timestamps on a trajectory. -/
public theorem traj_dist_le_time_diff (γ : Trajectory) {t₁ t₂ : ℝ} (ht1 : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    |γ.pos t₂ - γ.pos t₁| ≤ t₂ - t₁ := by
  have h := γ.unit_speed t₂ t₁ (ht1.trans hle) ht1
  rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at h

/-- Key lower bound of the closed magician-trick attack: any valid closed makespan `T` on
`gridAttackInst` satisfies `6 - 2 / k < T`. -/
public theorem gridAttack_closed_makespan_gt (k : ℕ) (hk : 0 < k)
    (γ_base γ_atk : Trajectory) (tStar s r T : ℝ)
    (hs : s = -1 ∨ s = 1)
    (htStar_ge1 : 1 ≤ tStar) (htStar_le2 : tStar ≤ 2)
    (hr_eq : r = 2 - tStar)
    (hpos_tStar : γ_base.pos tStar = s * r)
    (hlt2 : ∀ t : ℝ, 0 ≤ t → t < tStar → t + |γ_base.pos t| < 2)
    (hagree : ∀ t : ℝ, 0 ≤ t → t ≤ tStar → γ_atk.pos t = γ_base.pos t)
    (hvalid : IsClosedValid (gridAttackInst k hk s r) γ_atk T) :
    6 - 2 / (k : ℝ) < T := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hr_nn : 0 ≤ r := by linarith
  have hr_le1 : r ≤ 1 := by linarith
  have htStar_nn : 0 ≤ tStar := by linarith
  have h2div : 2 * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
  have hpos_atk_tStar : γ_atk.pos tStar = s * r := by
    rw [hagree tStar htStar_nn le_rfl, hpos_tStar]
  have hpos_T : γ_atk.pos T = 0 := hvalid.2
  -- Serving time `t_same` of endpoint `+s`
  let iSame := gridSideIdx k s k hk le_rfl
  rcases hvalid.1.2 iSame with ⟨tSame, hrelSame, htSame_le, hposSame⟩
  have htSame_gt : tStar < tSame :=
    gridAttack_no_serve_le_tStar k hk γ_base γ_atk tStar s r hs htStar_le2 hr_eq
      hpos_tStar hlt2 hagree (gridSideIdx_ne_zero k s k hk le_rfl) hrelSame hposSame
  have htSame_nn : 0 ≤ tSame := htStar_nn.trans (le_of_lt htSame_gt)
  have hposSame_eq : γ_atk.pos tSame = s := by
    rw [hposSame, gridAttackInst_pos, gridPos_sideIdx k s hs k hk le_rfl, div_self hk_ne, mul_one]
  -- Serving time `t_opp` of opposite endpoint `-s`
  have hns : -s = -1 ∨ -s = 1 := by rcases hs with rfl | rfl <;> norm_num
  let iOpp := gridSideIdx k (-s) k hk le_rfl
  rcases hvalid.1.2 iOpp with ⟨tOpp, hrelOpp, htOpp_le, hposOpp⟩
  have htOpp_gt : tStar < tOpp :=
    gridAttack_no_serve_le_tStar k hk γ_base γ_atk tStar s r hs htStar_le2 hr_eq
      hpos_tStar hlt2 hagree (gridSideIdx_ne_zero k (-s) k hk le_rfl) hrelOpp hposOpp
  have htOpp_nn : 0 ≤ tOpp := htStar_nn.trans (le_of_lt htOpp_gt)
  have hposOpp_eq : γ_atk.pos tOpp = -s := by
    rw [hposOpp, gridAttackInst_pos, gridPos_sideIdx k (-s) hns k hk le_rfl,
      div_self hk_ne, mul_one]
  -- Useful distance identities
  have hdist_opp_same : |s - (-s)| = 2 := by
    have : s - (-s) = 2 * s := by ring
    rw [this, abs_mul, hs_abs]; norm_num
  have hdist_same_opp : |-s - s| = 2 := by
    have : -s - s = -(s - (-s)) := by ring
    rw [this, abs_neg, hdist_opp_same]
  have hdist_tStar_opp : |-s - s * r| = 1 + r := by
    have : -s - s * r = (-s) * (1 + r) := by ring
    rw [this, abs_mul, abs_neg, hs_abs, one_mul, abs_of_nonneg (by linarith)]
  have hdist_tStar_same : |s - s * r| = 1 - r := by
    have : s - s * r = s * (1 - r) := by ring
    rw [this, abs_mul, hs_abs, one_mul, abs_of_nonneg (by linarith)]
  by_cases hord : tOpp ≤ tSame
  · -- Case 1: `tStar < tOpp ≤ tSame ≤ T` gives `T ≥ 6 > 6 - 2/k`.
    have d1 := traj_dist_le_time_diff γ_atk htStar_nn (le_of_lt htOpp_gt)
    have d2 := traj_dist_le_time_diff γ_atk htOpp_nn hord
    have d3 := traj_dist_le_time_diff γ_atk htSame_nn htSame_le
    rw [hpos_atk_tStar, hposOpp_eq, hdist_tStar_opp] at d1
    rw [hposOpp_eq, hposSame_eq, hdist_opp_same] at d2
    rw [hposSame_eq, hpos_T, zero_sub, abs_neg, hs_abs] at d3
    have h2k_pos : (0 : ℝ) < 2 / (k : ℝ) := by positivity
    linarith
  · -- Case 2: `tStar < tSame < tOpp ≤ T`.
    push Not at hord
    by_cases hr_small : r < 1 / (k : ℝ)
    · have d1 := traj_dist_le_time_diff γ_atk htStar_nn (le_of_lt htSame_gt)
      have d2 := traj_dist_le_time_diff γ_atk htSame_nn (le_of_lt hord)
      have d3 := traj_dist_le_time_diff γ_atk htOpp_nn htOpp_le
      rw [hpos_atk_tStar, hposSame_eq, hdist_tStar_same] at d1
      rw [hposSame_eq, hposOpp_eq, hdist_same_opp] at d2
      rw [hposOpp_eq, hpos_T, zero_sub, abs_neg, abs_neg, hs_abs] at d3
      linarith
    · push Not at hr_small
      -- Pick the largest grid point `q = j₀ / k ≤ r` (frozen on side `s`)
      let j₀ : ℕ := Nat.floor (r * (k : ℝ))
      have hrk_ge1 : ((1 : ℕ) : ℝ) ≤ r * (k : ℝ) := by
        have := mul_le_mul_of_nonneg_right hr_small (le_of_lt hk_pos)
        rw [div_mul_cancel₀ _ hk_ne] at this
        simpa using this
      have hj1 : 1 ≤ j₀ := Nat.le_floor hrk_ge1
      have hjk : j₀ ≤ k := Nat.floor_le_of_le (by nlinarith)
      set q : ℝ := (j₀ : ℝ) / (k : ℝ)
      have hq_le_r : q ≤ r := by
        rw [div_le_iff₀ hk_pos]
        exact Nat.floor_le (by positivity)
      have hr_lt_q : r - 1 / (k : ℝ) < q := by
        have hlt : r * (k : ℝ) < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one (r * (k : ℝ))
        have hdiv : (r * (k : ℝ)) / (k : ℝ) < ((j₀ : ℝ) + 1) / (k : ℝ) :=
          div_lt_div_of_pos_right hlt hk_pos
        rw [mul_div_cancel_right₀ _ hk_ne, add_div] at hdiv
        linarith
      have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hk_pos
      let iFroz := gridSideIdx k s j₀ hj1 hjk
      have hiFroz_ne0 : iFroz ≠ 0 := gridSideIdx_ne_zero k s j₀ hj1 hjk
      have hiFroz_pos : gridPos k iFroz = s * q := gridPos_sideIdx k s hs j₀ hj1 hjk
      have hiFroz_frz : 0 < s * gridPos k iFroz ∧ |gridPos k iFroz| ≤ r := by
        rw [hiFroz_pos, ← mul_assoc, hs2, one_mul, abs_mul, hs_abs, one_mul,
          abs_of_pos hq_pos]
        exact ⟨hq_pos, hq_le_r⟩
      have hiFroz_rel : ((gridAttackInst k hk s r).req iFroz).rel = 4 - q := by
        have h0 : iFroz.1 ≠ 0 := fun h => hiFroz_ne0 (Fin.ext h)
        rw [gridAttackInst_rel_frz k hk s r h0 hiFroz_frz, hiFroz_pos, abs_mul, hs_abs, one_mul,
          abs_of_pos hq_pos]
      rcases hvalid.1.2 iFroz with ⟨tFroz, hrelFroz, htFroz_le, hposFroz⟩
      rw [hiFroz_rel] at hrelFroz
      have htFroz_nn : 0 ≤ tFroz := by linarith
      have hposFroz_eq : γ_atk.pos tFroz = s * q := by
        rw [hposFroz, gridAttackInst_pos, hiFroz_pos]
      have hdist_froz_opp : |-s - s * q| = 1 + q := by
        have : -s - s * q = (-s) * (1 + q) := by ring
        rw [this, abs_mul, abs_neg, hs_abs, one_mul, abs_of_nonneg (by linarith)]
      have hdist_opp_froz : |s * q - (-s)| = 1 + q := by
        have : s * q - (-s) = -(-s - s * q) := by ring
        rw [this, abs_neg, hdist_froz_opp]
      have hdist_froz_zero : |0 - s * q| = q := by
        rw [zero_sub, abs_neg, abs_mul, hs_abs, one_mul, abs_of_pos hq_pos]
      by_cases hfo : tFroz ≤ tOpp
      · -- Subcase: `tFroz ≤ tOpp ≤ T` gives `T ≥ (4 - q) + (1 + q) + 1 = 6`.
        have d1 := traj_dist_le_time_diff γ_atk htFroz_nn hfo
        have d2 := traj_dist_le_time_diff γ_atk htOpp_nn htOpp_le
        rw [hposFroz_eq, hposOpp_eq, hdist_froz_opp] at d1
        rw [hposOpp_eq, hpos_T, zero_sub, abs_neg, abs_neg, hs_abs] at d2
        have h2k_pos : (0 : ℝ) < 2 / (k : ℝ) := by positivity
        linarith
      · -- Subcase: `tStar < tSame < tOpp < tFroz ≤ T` gives `T ≥ 6 - 2(r - q) > 6 - 2/k`.
        push Not at hfo
        have d1 := traj_dist_le_time_diff γ_atk htStar_nn (le_of_lt htSame_gt)
        have d2 := traj_dist_le_time_diff γ_atk htSame_nn (le_of_lt hord)
        have d3 := traj_dist_le_time_diff γ_atk htOpp_nn (le_of_lt hfo)
        have d4 := traj_dist_le_time_diff γ_atk htFroz_nn htFroz_le
        rw [hpos_atk_tStar, hposSame_eq, hdist_tStar_same] at d1
        rw [hposSame_eq, hposOpp_eq, hdist_same_opp] at d2
        rw [hposOpp_eq, hposFroz_eq, hdist_opp_froz] at d3
        rw [hposFroz_eq, hpos_T, hdist_froz_zero] at d4
        linarith

/-! ### Theorem 2 (`the:CompetitiveRatio`) -/

/-- **Theorem 2 (`the:CompetitiveRatio`, `main.tex:159-163, 411`)**:
For any `ε > 0`, no closed online TSP algorithm under the `LOCATIONS` prediction model is
`(1.5 - ε)`-competitive — even when predictions are perfect (`η = 0`) and `span Q > 0`. -/
public theorem theorem_CompetitiveRatio (A : LocationsAlg) (hF : A.FeasibleClosed)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (Q : Instance n) (P : LocationsPred n),
      0 < span Q ∧ eta Q P = 0 ∧
      (3 / 2 - ε) * closedOpt Q < closedMakespan Q (A.traj Q P) := by
  let k : ℕ := Nat.ceil (1 / (2 * ε)) + 1
  have hk : 0 < k := Nat.succ_pos _
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk_gt : 1 / (2 * ε) < (k : ℝ) := by
    have h1 : 1 / (2 * ε) ≤ (Nat.ceil (1 / (2 * ε)) : ℝ) := Nat.le_ceil _
    have h2 : ((Nat.ceil (1 / (2 * ε)) : ℝ) + 1) = (k : ℝ) := by simp [k]
    linarith
  have h2k_lt : 2 / (k : ℝ) < 4 * ε := by
    rw [div_lt_iff₀ hk_pos]
    have hmul := mul_lt_mul_of_pos_right hk_gt (show (0 : ℝ) < 4 * ε by linarith)
    have hsimp : 1 / (2 * ε) * (4 * ε) = 2 := by field_simp; ring
    linarith
  let Qbase := gridBaseInst k hk
  let P := gridPred k
  let γ_base := A.traj Qbase P
  rcases exists_attack_stopping_time γ_base with
    ⟨tStar, htStar_ge1, htStar_le2, hsum_eq, hlt2⟩
  set xStar := γ_base.pos tStar
  set r := |xStar|
  set s : ℝ := if xStar ≤ 0 then -1 else 1
  have hs : s = -1 ∨ s = 1 := by
    unfold s; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hr_eq : r = 2 - tStar := by linarith
  have hpos_tStar : γ_base.pos tStar = s * r := by
    unfold s r xStar
    split_ifs with hle
    · rw [abs_of_nonpos hle]; ring
    · push Not at hle; rw [abs_of_pos hle]; ring
  let Qatk := gridAttackInst k hk s r
  let γ_atk := A.traj Qatk P
  have hagree : ∀ t : ℝ, 0 ≤ t → t ≤ tStar → γ_atk.pos t = γ_base.pos t := by
    refine A.causal_strict Qatk Qbase P (t := tStar) fun i hi => ?_
    have hlt_r : (Qbase.req i).rel < 2 - r ∨ (Qatk.req i).rel < 2 - r := by
      rcases hi with h1 | h2
      · right; linarith
      · left; linarith
    exact (gridBase_attack_agree_lt k hk s r i hlt_r).symm
  have hvalid : IsClosedValid Qatk γ_atk (closedMakespan Qatk γ_atk) :=
    closedMakespan_valid (hF Qatk P)
  have hgt : 6 - 2 / (k : ℝ) < closedMakespan Qatk γ_atk :=
    gridAttack_closed_makespan_gt k hk γ_base γ_atk tStar s r (closedMakespan Qatk γ_atk)
      hs htStar_ge1 htStar_le2 hr_eq hpos_tStar hlt2 hagree hvalid
  have hopt : closedOpt Qatk = 4 := gridAttackInst_closedOpt_eq_four k hk s r hs
  have hspan : span Qatk = 2 := gridAttackInst_span k hk s r
  have heta : eta Qatk P = 0 := by
    rw [eta_eq_div, gridAttackInst_maxPredErr k hk s r, zero_div]
  refine ⟨2 * k, Qatk, P, by linarith, heta, ?_⟩
  rw [hopt]
  linarith

end

end Papers.arxiv_2206_00655
