module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Gokce Dogan, Martina Cardone,
   Christina Fragouli, "Proactive Resilient Transmission and Scheduling Mechanisms for mmWave
   Networks", arXiv:2211.09307 (v1), https://arxiv.org/abs/2211.09307. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equal-Capacity Variance Reduction (Remark 7 and Example 4)

Formalization of Remark 7 and Example 4 from `arXiv:2211.09307v1` (Section III), built on
`FD121Network`, `SimplePath`, and the delivered-rate moment identities in `LPProperties`, using
only standard Lean axioms.

On Fig. 5 with path `p_5` removed (`11` directed links, all of capacity `2` and blockage probability
`1 / 5`), an edge-disjoint optimal schedule activating only `p_1` and an overlapping optimal
schedule activating all four paths `p_1..p_4` with activation time `1 / 4` each achieve the same
optimal expected delivered rate `8192 / 15625` (`≈ 0.52`), while the overlapping schedule strictly
reduces the delivered-rate variance from `188891136 / 244140625` (`≈ 0.77`) to
`91590656 / 244140625` (`≈ 0.38`).

## Main declarations

- `Papers.arxiv_2211_09307.Ex4Arrow`, `Papers.arxiv_2211_09307.ex4Q`,
  `Papers.arxiv_2211_09307.ex4SimplePathEquiv`: 11-link quiver (`Fin 14`) of Fig. 5 without
  `p_5` and exact bijection `SimplePath ex4Q ≃ Fin 4` (`p_1..p_4`).
- `Papers.arxiv_2211_09307.ex4Net`, `Papers.arxiv_2211_09307.optimalAvgRate_ex4Net`:
  equal-capacity (`2`), equal-blockage (`1 / 5`) network with optimal average rate `8192 / 15625`.
- `Papers.arxiv_2211_09307.ex4EdgeDisjointSched`,
  `Papers.arxiv_2211_09307.varianceDeliveredRate_ex4EdgeDisjointSched`: edge-disjoint optimal
  schedule with variance `188891136 / 244140625` (`∈ (0.77, 0.78)`).
- `Papers.arxiv_2211_09307.ex4OverlapSched`,
  `Papers.arxiv_2211_09307.varianceDeliveredRate_ex4OverlapSched`,
  `Papers.arxiv_2211_09307.varianceDeliveredRate_ex4Overlap_lt_edgeDisjoint`: overlapping optimal
  schedule with variance `91590656 / 244140625` (`∈ (0.37, 0.38)`), strictly below the
  edge-disjoint variance.

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:370-375` (Remark 7 and Example 4): `Ex4Arrow`, `ex4Q`,
  `ex4SimplePathEquiv`, `ex4Net`, `isOptimalAvgRate_ex4EdgeDisjointSched`,
  `isEdgeDisjointSchedule_ex4EdgeDisjointSched`, `isOptimalAvgRate_ex4OverlapSched`,
  `not_isEdgeDisjointSchedule_ex4OverlapSched`, `optimalAvgRate_ex4Net`,
  `expectedDeliveredRate_ex4EdgeDisjointSched`, `varianceDeliveredRate_ex4EdgeDisjointSched`,
  `varianceDeliveredRate_ex4EdgeDisjointSched_bounds`, `expectedDeliveredRate_ex4OverlapSched`,
  `varianceDeliveredRate_ex4OverlapSched`, `varianceDeliveredRate_ex4OverlapSched_bounds`,
  `varianceDeliveredRate_ex4Overlap_lt_edgeDisjoint`.

## Formalization Notes

None in this module (the reported two-decimal values `0.52`, `0.77`, and `0.38` match the exact
rational values `8192/15625 = 0.524288`, `188891136/244140625 ≈ 0.7737`, and
`91590656/244140625 ≈ 0.3752` to two decimal places).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti

/-! ### Remark 7 and Example 4: Equal-capacity variance reduction -/

/-- The 11 directed links of Fig. 5 with path `p_5` removed (Example 4). -/
inductive Ex4Arrow : Fin 14 → Fin 14 → Type where
  | e01 : Ex4Arrow 0 1
  | e12 : Ex4Arrow 1 2
  | e06 : Ex4Arrow 0 6
  | e62 : Ex4Arrow 6 2
  | e23 : Ex4Arrow 2 3
  | e34 : Ex4Arrow 3 4
  | e45 : Ex4Arrow 4 5
  | e513 : Ex4Arrow 5 13
  | e37 : Ex4Arrow 3 7
  | e78 : Ex4Arrow 7 8
  | e813 : Ex4Arrow 8 13

/-- Arrow family of the Example 4 network (Fig. 5 without `p_5`). -/
abbrev ex4Q : Fin 14 → Fin 14 → Type := Ex4Arrow

/-- Every ordered pair of nodes in `ex4Q` has at most one directed link. -/
scoped instance instSubsingletonEx4Arrow (u v : Fin 14) : Subsingleton (Ex4Arrow u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

/-- Finiteness of each hom-type in `ex4Q`. -/
scoped instance instFiniteEx4Arrow (u v : Fin 14) : Finite (Ex4Arrow u v) :=
  Finite.of_subsingleton

/-- Explicit bijection between the 11 directed edges of `ex4Q` and `Fin 11`. -/
def ex4EdgeEquiv : Edge ex4Q ≃ Fin 11 where
  toFun := fun ⟨_, _, e⟩ ↦ match e with
    | .e01 => 0 | .e12 => 1 | .e06 => 2 | .e62 => 3
    | .e23 => 4 | .e34 => 5 | .e45 => 6 | .e513 => 7
    | .e37 => 8 | .e78 => 9 | .e813 => 10
  invFun := fun i ↦ match i.val with
    | 0 => ⟨0, 1, .e01⟩ | 1 => ⟨1, 2, .e12⟩
    | 2 => ⟨0, 6, .e06⟩ | 3 => ⟨6, 2, .e62⟩
    | 4 => ⟨2, 3, .e23⟩ | 5 => ⟨3, 4, .e34⟩
    | 6 => ⟨4, 5, .e45⟩ | 7 => ⟨5, 13, .e513⟩
    | 8 => ⟨3, 7, .e37⟩ | 9 => ⟨7, 8, .e78⟩
    | _ => ⟨8, 13, .e813⟩
  left_inv := fun ⟨_, _, e⟩ ↦ by cases e <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

private def ex4Walk : Fin 4 → ArrowWalk ex4Q (sourceNode 12) (destNode 12)
  | ⟨0, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e01).cons .e12).cons .e23).cons
      .e34).cons .e45).cons (show ex4Q 5 (destNode 12) from .e513)
  | ⟨1, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e01).cons .e12).cons .e23).cons
      .e37).cons .e78).cons (show ex4Q 8 (destNode 12) from .e813)
  | ⟨2, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e06).cons .e62).cons .e23).cons
      .e34).cons .e45).cons (show ex4Q 5 (destNode 12) from .e513)
  | ⟨3, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e06).cons .e62).cons .e23).cons
      .e37).cons .e78).cons (show ex4Q 8 (destNode 12) from .e813)

private theorem ex4Walk_vertices (k : Fin 4) :
    (ex4Walk k).vertices = match k with
      | ⟨0, _⟩ => [0, 1, 2, 3, 4, 5, 13]
      | ⟨1, _⟩ => [0, 1, 2, 3, 7, 8, 13]
      | ⟨2, _⟩ => [0, 6, 2, 3, 4, 5, 13]
      | ⟨3, _⟩ => [0, 6, 2, 3, 7, 8, 13] := by
  fin_cases k <;> simp [ex4Walk, sourceNode_def, destNode_def]

private theorem ex4Walk_arrows (k : Fin 4) :
    (ex4Walk k).arrows = match k with
      | ⟨0, _⟩ => [⟨0, 1, .e01⟩, ⟨1, 2, .e12⟩, ⟨2, 3, .e23⟩, ⟨3, 4, .e34⟩, ⟨4, 5, .e45⟩,
          ⟨5, 13, .e513⟩]
      | ⟨1, _⟩ => [⟨0, 1, .e01⟩, ⟨1, 2, .e12⟩, ⟨2, 3, .e23⟩, ⟨3, 7, .e37⟩, ⟨7, 8, .e78⟩,
          ⟨8, 13, .e813⟩]
      | ⟨2, _⟩ => [⟨0, 6, .e06⟩, ⟨6, 2, .e62⟩, ⟨2, 3, .e23⟩, ⟨3, 4, .e34⟩, ⟨4, 5, .e45⟩,
          ⟨5, 13, .e513⟩]
      | ⟨3, _⟩ => [⟨0, 6, .e06⟩, ⟨6, 2, .e62⟩, ⟨2, 3, .e23⟩, ⟨3, 7, .e37⟩, ⟨7, 8, .e78⟩,
          ⟨8, 13, .e813⟩] := by
  fin_cases k <;> simp [ex4Walk, sourceNode_def, destNode_def]

private theorem ex4Walk_isPath (k : Fin 4) : (ex4Walk k).IsPath := by
  rw [ArrowWalk.isPath_def, ex4Walk_vertices]
  fin_cases k <;> decide

private theorem ex4Walk_0 (w : ArrowWalk ex4Q 0 0) : w = ArrowWalk.nil 0 := by
  cases w with | nil => rfl | cons _ e => cases e

private theorem ex4Walk_1 (w : ArrowWalk ex4Q 0 1) : w = (ArrowWalk.nil 0).cons .e01 := by
  cases w with | cons p e => cases e; rw [ex4Walk_0 p]

private theorem ex4Walk_6 (w : ArrowWalk ex4Q 0 6) : w = (ArrowWalk.nil 0).cons .e06 := by
  cases w with | cons p e => cases e; rw [ex4Walk_0 p]

private theorem ex4Walk_2 (w : ArrowWalk ex4Q 0 2) :
    w = ((ArrowWalk.nil 0).cons .e01).cons .e12 ∨
    w = ((ArrowWalk.nil 0).cons .e06).cons .e62 := by
  cases w with
  | cons p e =>
    cases e with
    | e12 => left; rw [ex4Walk_1 p]
    | e62 => right; rw [ex4Walk_6 p]

private theorem ex4Walk_3 (w : ArrowWalk ex4Q 0 3) :
    w = (((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23 ∨
    w = (((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23 := by
  cases w with | cons p e => cases e; rcases ex4Walk_2 p with rfl | rfl <;> simp

private theorem ex4Walk_4 (w : ArrowWalk ex4Q 0 4) :
    w = ((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e34 ∨
    w = ((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e34 := by
  cases w with | cons p e => cases e; rcases ex4Walk_3 p with rfl | rfl <;> simp

private theorem ex4Walk_5 (w : ArrowWalk ex4Q 0 5) :
    w = (((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e34).cons .e45 ∨
    w = (((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e34).cons .e45 := by
  cases w with | cons p e => cases e; rcases ex4Walk_4 p with rfl | rfl <;> simp

private theorem ex4Walk_7 (w : ArrowWalk ex4Q 0 7) :
    w = ((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e37 ∨
    w = ((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e37 := by
  cases w with | cons p e => cases e; rcases ex4Walk_3 p with rfl | rfl <;> simp

private theorem ex4Walk_8 (w : ArrowWalk ex4Q 0 8) :
    w = (((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e37).cons .e78 ∨
    w = (((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e37).cons .e78 := by
  cases w with | cons p e => cases e; rcases ex4Walk_7 p with rfl | rfl <;> simp

private theorem ex4Walk_13 (w : ArrowWalk ex4Q (sourceNode 12) (destNode 12)) :
    ∃ k : Fin 4, w = ex4Walk k := by
  cases w with
  | cons p e =>
    cases e with
    | e513 =>
      rcases ex4Walk_5 p with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    | e813 =>
      rcases ex4Walk_8 p with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩

/-- The four simple source-to-destination paths `p_1..p_4` of Example 4. -/
def ex4Path (k : Fin 4) : SimplePath ex4Q :=
  ⟨ex4Walk k, ex4Walk_isPath k⟩

private theorem ex4Path_arrows (k : Fin 4) :
    (ex4Path k).walk.arrows = (ex4Walk k).arrows := rfl

private theorem ex4Path_injective : Function.Injective ex4Path := by
  intro i j h
  have hv : (ex4Walk i).vertices = (ex4Walk j).vertices :=
    congrArg (fun p : SimplePath ex4Q ↦ p.walk.vertices) h
  rw [ex4Walk_vertices, ex4Walk_vertices] at hv
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by decide)

private theorem ex4Path_surjective : Function.Surjective ex4Path := by
  intro p
  obtain ⟨k, hk⟩ := ex4Walk_13 p.walk
  exact ⟨k, SimplePath.ext hk.symm⟩

/-- Exact bijection `SimplePath ex4Q ≃ Fin 4` indexing `p_1..p_4` in Example 4. -/
noncomputable def ex4SimplePathEquiv : SimplePath ex4Q ≃ Fin 4 :=
  (Equiv.ofBijective ex4Path ⟨ex4Path_injective, ex4Path_surjective⟩).symm

@[simp]
theorem ex4SimplePathEquiv_symm_apply (i : Fin 4) : ex4SimplePathEquiv.symm i = ex4Path i := by
  dsimp [ex4SimplePathEquiv]; rfl

@[simp]
theorem ex4SimplePathEquiv_ex4Path (i : Fin 4) : ex4SimplePathEquiv (ex4Path i) = i :=
  ex4SimplePathEquiv.apply_symm_apply i

/-- Expansion of a sum over all simple paths of Example 4 into four explicit terms. -/
theorem sum_ex4SimplePath {α : Type*} [AddCommMonoid α] (f : SimplePath ex4Q → α) :
    ∑ p : SimplePath ex4Q, f p =
      f (ex4Path 0) + f (ex4Path 1) + f (ex4Path 2) + f (ex4Path 3) := by
  rw [← Equiv.sum_comp ex4SimplePathEquiv.symm]
  simp only [ex4SimplePathEquiv_symm_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

/-- Example 4 network: Fig. 5 without `p_5`, constant link capacity `2`, constant blockage
probability `1 / 5`. -/
noncomputable def ex4Net : FD121Network ex4Q where
  cap := fun {_ _} _ ↦ 2
  cap_pos := fun {_ _} _ ↦ by norm_num
  blockProb := fun {_ _} _ ↦ 1 / 5
  blockProb_nonneg := fun {_ _} _ ↦ by norm_num
  blockProb_le_one := fun {_ _} _ ↦ by norm_num

/-- Edge-disjoint optimal schedule in Example 4 activating only `p_1` with activation time `1`. -/
noncomputable def ex4EdgeDisjointSched : SimplePath ex4Q → ℝ :=
  fun p ↦ if ex4SimplePathEquiv p = 0 then 1 else 0

/-- Overlapping optimal schedule in Example 4 activating all four paths with time `1 / 4`. -/
noncomputable def ex4OverlapSched : SimplePath ex4Q → ℝ :=
  fun _ ↦ 1 / 4

private theorem avgRateObj_ex4Net (x : SimplePath ex4Q → ℝ) :
    avgRateObj ex4Net x = (∑ p : SimplePath ex4Q, x p) * (8192 / 15625) := by
  rw [avgRateObj_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcap : pathCap ex4Net p = 2 := pathCap_eq_const ex4Net (fun {_ _} _ ↦ rfl) p
  have hlen : p.walk.length = 6 := by
    obtain ⟨k, rfl⟩ := ex4Path_surjective p
    rw [← ArrowWalk.length_arrows, ex4Path_arrows, ex4Walk_arrows]
    fin_cases k <;> rfl
  have hprob : pathSuccessProb ex4Net p = (4 / 5 : ℝ) ^ 6 := by
    rw [pathSuccessProb_eq_pow_of_const_blockProb ex4Net (q := 1 / 5) (fun {_ _} _ ↦ rfl) p, hlen]
    norm_num
  rw [hcap, hprob]
  ring

private theorem isOptimalAvgRate_ex4Net_of_sum_eq_one {x : SimplePath ex4Q → ℝ}
    (hnn : ∀ p, 0 ≤ x p) (hsum : ∑ p : SimplePath ex4Q, x p = 1) :
    IsOptimalAvgRate ex4Net x := by
  have hfeas : IsFeasibleSchedule ex4Net x :=
    (isFeasibleSchedule_iff_sum_le_one_of_const_cap ex4Net (fun {_ _} _ ↦ rfl) x).2 ⟨hnn, hsum.le⟩
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  have hysum : ∑ p : SimplePath ex4Q, y p ≤ 1 :=
    ((isFeasibleSchedule_iff_sum_le_one_of_const_cap ex4Net (fun {_ _} _ ↦ rfl) y).1 hy).2
  rw [avgRateObj_ex4Net, avgRateObj_ex4Net, hsum]
  nlinarith

/-- `ex4EdgeDisjointSched` achieves the optimal average packet rate on `ex4Net`. -/
theorem isOptimalAvgRate_ex4EdgeDisjointSched :
    IsOptimalAvgRate ex4Net ex4EdgeDisjointSched := by
  refine isOptimalAvgRate_ex4Net_of_sum_eq_one (fun p ↦ ?_) ?_
  · dsimp only [ex4EdgeDisjointSched]
    split_ifs <;> norm_num
  · rw [sum_ex4SimplePath]
    simp [ex4EdgeDisjointSched]

/-- `ex4EdgeDisjointSched` activates only edge-disjoint paths (a single path `p_1`). -/
theorem isEdgeDisjointSchedule_ex4EdgeDisjointSched :
    IsEdgeDisjointSchedule ex4EdgeDisjointSched := by
  rw [isEdgeDisjointSchedule_iff]
  intro p q hp hq hpq
  obtain ⟨i, rfl⟩ := ex4Path_surjective p
  obtain ⟨j, rfl⟩ := ex4Path_surjective q
  fin_cases i <;> fin_cases j <;> simp [ex4EdgeDisjointSched] at hp hq
  exact absurd rfl hpq

/-- `ex4OverlapSched` achieves the optimal average packet rate on `ex4Net`. -/
theorem isOptimalAvgRate_ex4OverlapSched :
    IsOptimalAvgRate ex4Net ex4OverlapSched := by
  refine isOptimalAvgRate_ex4Net_of_sum_eq_one (fun _ ↦ by norm_num [ex4OverlapSched]) ?_
  rw [sum_ex4SimplePath]
  simp only [ex4OverlapSched]
  norm_num

/-- `ex4OverlapSched` activates overlapping paths (`p_1..p_4` all share edge `2→3`). -/
theorem not_isEdgeDisjointSchedule_ex4OverlapSched :
    ¬ IsEdgeDisjointSchedule ex4OverlapSched := by
  rw [isEdgeDisjointSchedule_iff]
  intro h
  have hdisj := h (ex4Path 0) (ex4Path 1) (by norm_num [ex4OverlapSched])
    (by norm_num [ex4OverlapSched])
    (fun heq ↦ by have := ex4Path_injective heq; exact absurd this (by decide))
  exact hdisj (a := ⟨2, 3, .e23⟩)
    (by rw [ex4Path_arrows, ex4Walk_arrows]; simp)
    (by rw [ex4Path_arrows, ex4Walk_arrows]; simp)

/-- The optimal average packet rate of Example 4 is `8192 / 15625` (`= 0.524288`). -/
theorem optimalAvgRate_ex4Net : optimalAvgRate ex4Net = 8192 / 15625 := by
  rw [← avgRateObj_eq_optimalAvgRate isOptimalAvgRate_ex4EdgeDisjointSched, avgRateObj_ex4Net,
    sum_ex4SimplePath]
  simp [ex4EdgeDisjointSched]

/-- Expected delivered packet rate of `ex4EdgeDisjointSched` is `8192 / 15625`. -/
theorem expectedDeliveredRate_ex4EdgeDisjointSched :
    expectedDeliveredRate ex4Net ex4EdgeDisjointSched = 8192 / 15625 := by
  rw [expectedDeliveredRate_eq_avgRateObj,
    avgRateObj_eq_optimalAvgRate isOptimalAvgRate_ex4EdgeDisjointSched, optimalAvgRate_ex4Net]

/-- Expected delivered packet rate of `ex4OverlapSched` is `8192 / 15625`. -/
theorem expectedDeliveredRate_ex4OverlapSched :
    expectedDeliveredRate ex4Net ex4OverlapSched = 8192 / 15625 := by
  rw [expectedDeliveredRate_eq_avgRateObj,
    avgRateObj_eq_optimalAvgRate isOptimalAvgRate_ex4OverlapSched, optimalAvgRate_ex4Net]

private def ex4MemBool (k : Fin 11) (i : Fin 4) : Bool :=
  match k.val, i.val with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 => true
  | 2, 2 | 2, 3 | 3, 2 | 3, 3 => true
  | 4, _ => true
  | 5, 0 | 5, 2 | 6, 0 | 6, 2 | 7, 0 | 7, 2 => true
  | 8, 1 | 8, 3 | 9, 1 | 9, 3 | 10, 1 | 10, 3 => true
  | _, _ => false

private def ex4UnionCard (i j : Fin 4) : ℕ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 => 6
  | 0, 2 | 2, 0 | 1, 3 | 3, 1 => 8
  | 0, 1 | 1, 0 | 2, 3 | 3, 2 => 9
  | _, _ => 11

private theorem ex4MemBool_iff (k : Fin 11) (i : Fin 4) :
    ex4EdgeEquiv.symm k ∈ (ex4Path i).walk.arrows ↔ ex4MemBool k i = true := by
  rw [ex4Path_arrows]
  fin_cases i <;> rw [ex4Walk_arrows] <;> fin_cases k <;>
    simp [ex4EdgeEquiv, ex4MemBool]

private theorem ex4UnionCard_eq (i j : Fin 4) :
    (Finset.univ.filter fun k : Fin 11 ↦ (ex4MemBool k i || ex4MemBool k j) = true).card =
      ex4UnionCard i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem ex4Net_unionProb (i j : Fin 4) :
    (∏ e ∈ (@Finset.univ (Edge ex4Q) (Fintype.ofFinite (Edge ex4Q))),
      @ite ℝ (e ∈ (ex4Path i).walk.arrows ∨ e ∈ (ex4Path j).walk.arrows)
        (Classical.propDecidable _) (1 - ex4Net.blockProb e.2.2) 1) =
    (4 / 5 : ℝ) ^ ex4UnionCard i j := by
  let inst := Fintype.ofFinite (Edge ex4Q)
  rw [← @Equiv.prod_comp _ _ _ _ inst _ ex4EdgeEquiv.symm]
  have hcongr :
      (∏ k : Fin 11,
        @ite ℝ (ex4EdgeEquiv.symm k ∈ (ex4Path i).walk.arrows ∨
            ex4EdgeEquiv.symm k ∈ (ex4Path j).walk.arrows)
          (Classical.propDecidable _) (1 - ex4Net.blockProb (ex4EdgeEquiv.symm k).2.2) 1) =
      ∏ k : Fin 11,
        if (ex4MemBool k i || ex4MemBool k j) = true then (4 / 5 : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hiff : (ex4EdgeEquiv.symm k ∈ (ex4Path i).walk.arrows ∨
        ex4EdgeEquiv.symm k ∈ (ex4Path j).walk.arrows) ↔
        (ex4MemBool k i || ex4MemBool k j) = true := by
      rw [ex4MemBool_iff, ex4MemBool_iff, Bool.or_eq_true]
    by_cases h : (ex4MemBool k i || ex4MemBool k j) = true
    · rw [ite_eq_left (hiff.2 h), ite_eq_left h]; simp [ex4Net]; norm_num
    · rw [ite_eq_right (fun hm ↦ h (hiff.1 hm)), ite_eq_right h]
  rw [hcongr, ← Finset.prod_filter, Finset.prod_const, ex4UnionCard_eq]

/-- Exact variance `188891136 / 244140625` (`≈ 0.7737`) of the edge-disjoint optimal schedule in
Example 4. -/
theorem varianceDeliveredRate_ex4EdgeDisjointSched :
    varianceDeliveredRate ex4Net ex4EdgeDisjointSched = 188891136 / 244140625 := by
  rw [varianceDeliveredRate_def, expectedDeliveredRate_ex4EdgeDisjointSched,
    secondMomentDeliveredRate_eq_double_sum, sum_ex4SimplePath]
  simp only [sum_ex4SimplePath, ex4EdgeDisjointSched, ex4SimplePathEquiv_ex4Path,
    ex4Net_unionProb, ex4UnionCard]
  have hcap0 : pathCap ex4Net (ex4Path 0) = 2 := pathCap_eq_const ex4Net (fun {_ _} _ ↦ rfl) _
  simp only [↓reduceIte, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (3 : Fin 4) ≠ 0 by decide, zero_mul, mul_zero, add_zero, hcap0]
  norm_num

/-- Two-decimal bounds `0.77 < V(R) < 0.78` for the edge-disjoint optimal schedule in Example 4. -/
theorem varianceDeliveredRate_ex4EdgeDisjointSched_bounds :
    (77 / 100 : ℝ) < varianceDeliveredRate ex4Net ex4EdgeDisjointSched ∧
    varianceDeliveredRate ex4Net ex4EdgeDisjointSched < (78 / 100 : ℝ) := by
  rw [varianceDeliveredRate_ex4EdgeDisjointSched]
  norm_num

/-- Exact variance `91590656 / 244140625` (`≈ 0.3752`) of the overlapping optimal schedule in
Example 4. -/
theorem varianceDeliveredRate_ex4OverlapSched :
    varianceDeliveredRate ex4Net ex4OverlapSched = 91590656 / 244140625 := by
  rw [varianceDeliveredRate_def, expectedDeliveredRate_ex4OverlapSched,
    secondMomentDeliveredRate_eq_double_sum]
  have hcap : ∀ i : Fin 4, pathCap ex4Net (ex4Path i) = 2 :=
    fun i ↦ pathCap_eq_const ex4Net (fun {_ _} _ ↦ rfl) (ex4Path i)
  rw [sum_ex4SimplePath]
  simp only [sum_ex4SimplePath, ex4OverlapSched, hcap, ex4Net_unionProb, ex4UnionCard]
  norm_num

/-- Two-decimal bounds `0.37 < V(R) < 0.38` for the overlapping optimal schedule in Example 4. -/
theorem varianceDeliveredRate_ex4OverlapSched_bounds :
    (37 / 100 : ℝ) < varianceDeliveredRate ex4Net ex4OverlapSched ∧
    varianceDeliveredRate ex4Net ex4OverlapSched < (38 / 100 : ℝ) := by
  rw [varianceDeliveredRate_ex4OverlapSched]
  norm_num

/-- Remark 7 and Example 4: activating the four overlapping paths strictly reduces the delivered
rate variance compared to the edge-disjoint optimal schedule while maintaining the same optimal
mean rate `8192 / 15625`. -/
theorem varianceDeliveredRate_ex4Overlap_lt_edgeDisjoint :
    varianceDeliveredRate ex4Net ex4OverlapSched <
      varianceDeliveredRate ex4Net ex4EdgeDisjointSched := by
  rw [varianceDeliveredRate_ex4OverlapSched, varianceDeliveredRate_ex4EdgeDisjointSched]
  norm_num

/-- Every edge-disjoint optimal schedule in Example 4 activates a single path `p_i` with
activation time `1` (since all four paths share edge `2 → 3`). -/
theorem ex4EdgeDisjoint_eq_single_one {y : SimplePath ex4Q → ℝ}
    (hopt : IsOptimalAvgRate ex4Net y) (hed : IsEdgeDisjointSchedule y) :
    ∃ i : Fin 4, y = fun p ↦ if ex4SimplePathEquiv p = i then 1 else 0 := by
  have hsum_one : ∑ p : SimplePath ex4Q, y p = 1 := by
    have havg : avgRateObj ex4Net y = 8192 / 15625 := by
      rw [avgRateObj_eq_optimalAvgRate hopt, optimalAvgRate_ex4Net]
    rw [avgRateObj_ex4Net] at havg
    linarith
  have hpair : ∀ i j : Fin 4, i ≠ j → y (ex4Path i) = 0 ∨ y (ex4Path j) = 0 := by
    intro i j hij
    by_contra h
    push Not at h
    have hi_pos : 0 < y (ex4Path i) := lt_of_le_of_ne (hopt.1.1 _) (Ne.symm h.1)
    have hj_pos : 0 < y (ex4Path j) := lt_of_le_of_ne (hopt.1.1 _) (Ne.symm h.2)
    have hdisj := (isEdgeDisjointSchedule_iff y).1 hed (ex4Path i) (ex4Path j) hi_pos hj_pos
      (fun heq ↦ hij (ex4Path_injective heq))
    have he23 : ∀ k : Fin 4, (⟨2, 3, .e23⟩ : Edge ex4Q) ∈ (ex4Path k).walk.arrows := fun k ↦ by
      rw [ex4Path_arrows]; fin_cases k <;> rw [ex4Walk_arrows] <;> simp
    exact hdisj (he23 i) (he23 j)
  have hex : ∃ i : Fin 4, y (ex4Path i) ≠ 0 := by
    by_contra hall; push Not at hall
    rw [sum_ex4SimplePath] at hsum_one
    simp [hall] at hsum_one
  rcases hex with ⟨i, hi⟩
  have hzero : ∀ j : Fin 4, j ≠ i → y (ex4Path j) = 0 := fun j hj ↦
    (hpair j i hj).resolve_right hi
  have hyi : y (ex4Path i) = 1 := by
    rw [sum_ex4SimplePath] at hsum_one
    fin_cases i
    · simpa [hzero 1 (by decide), hzero 2 (by decide), hzero 3 (by decide)] using hsum_one
    · simpa [hzero 0 (by decide), hzero 2 (by decide), hzero 3 (by decide)] using hsum_one
    · simpa [hzero 0 (by decide), hzero 1 (by decide), hzero 3 (by decide)] using hsum_one
    · simpa [hzero 0 (by decide), hzero 1 (by decide), hzero 2 (by decide)] using hsum_one
  refine ⟨i, funext fun p ↦ ?_⟩
  obtain ⟨j, rfl⟩ := ex4Path_surjective p
  rw [ex4SimplePathEquiv_ex4Path]
  split_ifs with hji
  · subst hji; exact hyi
  · exact hzero j hji

/-- Universal Example 4 comparison: every optimal edge-disjoint schedule on `ex4Net` has exact
variance `188891136 / 244140625`, strictly larger than the overlapping optimal schedule's variance
`91590656 / 244140625`. -/
theorem varianceDeliveredRate_ex4Net_of_edgeDisjoint_optimal {y : SimplePath ex4Q → ℝ}
    (hopt : IsOptimalAvgRate ex4Net y) (hed : IsEdgeDisjointSchedule y) :
    varianceDeliveredRate ex4Net y = 188891136 / 244140625 ∧
    varianceDeliveredRate ex4Net ex4OverlapSched < varianceDeliveredRate ex4Net y := by
  obtain ⟨i, rfl⟩ := ex4EdgeDisjoint_eq_single_one hopt hed
  have hvar : varianceDeliveredRate ex4Net
      (fun p ↦ if ex4SimplePathEquiv p = i then (1 : ℝ) else 0) = 188891136 / 244140625 := by
    have hexp : expectedDeliveredRate ex4Net
        (fun p ↦ if ex4SimplePathEquiv p = i then (1 : ℝ) else 0) = 8192 / 15625 := by
      rw [expectedDeliveredRate_eq_avgRateObj, avgRateObj_eq_optimalAvgRate hopt,
        optimalAvgRate_ex4Net]
    have hcap : ∀ j : Fin 4, pathCap ex4Net (ex4Path j) = 2 :=
      fun j ↦ pathCap_eq_const ex4Net (fun {_ _} _ ↦ rfl) (ex4Path j)
    rw [varianceDeliveredRate_def, hexp, secondMomentDeliveredRate_eq_double_sum,
      sum_ex4SimplePath]
    simp only [sum_ex4SimplePath, ex4SimplePathEquiv_ex4Path, hcap, ex4Net_unionProb]
    fin_cases i <;> simp [ex4UnionCard] <;> norm_num
  refine ⟨hvar, ?_⟩
  rw [hvar, varianceDeliveredRate_ex4OverlapSched]
  norm_num

end Papers.arxiv_2211_09307
