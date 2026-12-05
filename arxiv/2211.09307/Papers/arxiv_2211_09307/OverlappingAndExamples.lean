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

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Overlapping-Path Optimality and Asymptotic Gain on Figure 5

Formalization of Theorem 1 `(P2)` and Remark 6 from `arXiv:2211.09307v1` (Section III), built
on `FD121Network`, `SimplePath`, and the rate identities in `LPProperties`, using only standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2211_09307.Fig5Arrow`, `Papers.arxiv_2211_09307.fig5Q`,
  `Papers.arxiv_2211_09307.fig5SimplePathEquiv`: 12-relay (`Fin 14`), 16-link network of Fig. 5
  and exact equivalence `SimplePath fig5Q ≃ Fin 5` (`p_1..p_5`).
- `Papers.arxiv_2211_09307.fig5WorstNet`, `Papers.arxiv_2211_09307.fig5WorstOptSched`,
  `Papers.arxiv_2211_09307.isOptimalWorstCaseRate_fig5WorstOptSched`,
  `Papers.arxiv_2211_09307.theorem1_P2_worstCase`: Theorem 1 `(P2)` worst-case separation
  (`6/5` vs. `≤ 1` for all edge-disjoint schedules under `k = 1`).
- `Papers.arxiv_2211_09307.fig5AvgNet`, `Papers.arxiv_2211_09307.fig5AvgOptSched`,
  `Papers.arxiv_2211_09307.isOptimalAvgRate_fig5AvgOptSched`,
  `Papers.arxiv_2211_09307.theorem1_P2_avgCase`: Theorem 1 `(P2)` average-case separation
  (`6144/15625` vs. `≤ 1245328/3796875` for all edge-disjoint schedules).
- `Papers.arxiv_2211_09307.fig5WorstNetM`, `Papers.arxiv_2211_09307.remark6_worstCase_gap`,
  `Papers.arxiv_2211_09307.remark6_worstCase_tendsto_two`,
  `Papers.arxiv_2211_09307.fig5AvgNetParam`,
  `Papers.arxiv_2211_09307.remark6_avgCase_tendsto_two`: Remark 6 parametric families whose
  overlapping optima approach `2` while edge-disjoint rates stay bounded by `1` (resp. approach
  `1`), yielding asymptotic gain `1`.

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:329-358` (, Theorem 1 `(P2)`, Fig. 5 `paper_ex.png`):
  `fig5Q`, `fig5SimplePathEquiv`, `fig5WorstNet`, `isOptimalWorstCaseRate_fig5WorstOptSched`,
  `worstCaseRateObj_fig5WorstNet_le_one_of_edgeDisjoint`, `theorem1_P2_worstCase`, `fig5AvgNet`,
  `isOptimalAvgRate_fig5AvgOptSched`, `avgRateObj_fig5AvgNet_le_of_edgeDisjoint`,
  `theorem1_P2_avgCase`.
- `bare_jrnl_new_sample4.tex:364-368` (Remark 6): `fig5WorstNetM`,
  `worstCaseRateObj_fig5WorstSchedM`, `optimalWorstCaseRate_fig5WorstNetM`,
  `remark6_worstCase_gap`, `remark6_worstCase_tendsto_two`, `fig5AvgNetParam`,
  `avgRateObj_fig5AvgSchedM`, `avgRateObj_fig5AvgNetParam_le_of_edgeDisjoint`,
  `remark6_avgCase_tendsto_two`.

## Formalization Notes

None in this module (the reported two-decimal figure `0.39` matches the exact rational value
`6144/15625 = 0.393216` to two decimal places).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti Filter

/-! ### Figure 5 network quiver and enumeration of simple paths -/

/-- The 16 directed links of the 12-relay (`Fin 14`) network in Fig. 5. -/
inductive Fig5Arrow : Fin 14 → Fin 14 → Type where
  | e01 : Fig5Arrow 0 1
  | e12 : Fig5Arrow 1 2
  | e06 : Fig5Arrow 0 6
  | e62 : Fig5Arrow 6 2
  | e23 : Fig5Arrow 2 3
  | e34 : Fig5Arrow 3 4
  | e45 : Fig5Arrow 4 5
  | e513 : Fig5Arrow 5 13
  | e37 : Fig5Arrow 3 7
  | e78 : Fig5Arrow 7 8
  | e813 : Fig5Arrow 8 13
  | e09 : Fig5Arrow 0 9
  | e910 : Fig5Arrow 9 10
  | e1011 : Fig5Arrow 10 11
  | e1112 : Fig5Arrow 11 12
  | e1213 : Fig5Arrow 12 13

/-- Arrow family of the 12-relay network in Fig. 5. -/
abbrev fig5Q : Fin 14 → Fin 14 → Type := Fig5Arrow

/-- Every ordered pair of nodes in Fig. 5 has at most one directed link. -/
scoped instance instSubsingletonFig5Arrow (u v : Fin 14) : Subsingleton (Fig5Arrow u v) :=
  ⟨fun a b ↦ by cases a <;> cases b <;> rfl⟩

/-- Finiteness of each hom-type in `fig5Q`. -/
scoped instance instFiniteFig5Arrow (u v : Fin 14) : Finite (Fig5Arrow u v) :=
  Finite.of_subsingleton

/-- Explicit bijection between the 16 directed edges of Fig. 5 and `Fin 16`. -/
def fig5EdgeEquiv : Edge fig5Q ≃ Fin 16 where
  toFun := fun ⟨_, _, e⟩ ↦ match e with
    | .e01 => 0 | .e12 => 1 | .e06 => 2 | .e62 => 3
    | .e23 => 4 | .e34 => 5 | .e45 => 6 | .e513 => 7
    | .e37 => 8 | .e78 => 9 | .e813 => 10 | .e09 => 11
    | .e910 => 12 | .e1011 => 13 | .e1112 => 14 | .e1213 => 15
  invFun := fun i ↦ match i.val with
    | 0 => ⟨0, 1, .e01⟩ | 1 => ⟨1, 2, .e12⟩
    | 2 => ⟨0, 6, .e06⟩ | 3 => ⟨6, 2, .e62⟩
    | 4 => ⟨2, 3, .e23⟩ | 5 => ⟨3, 4, .e34⟩
    | 6 => ⟨4, 5, .e45⟩ | 7 => ⟨5, 13, .e513⟩
    | 8 => ⟨3, 7, .e37⟩ | 9 => ⟨7, 8, .e78⟩
    | 10 => ⟨8, 13, .e813⟩ | 11 => ⟨0, 9, .e09⟩
    | 12 => ⟨9, 10, .e910⟩ | 13 => ⟨10, 11, .e1011⟩
    | 14 => ⟨11, 12, .e1112⟩ | _ => ⟨12, 13, .e1213⟩
  left_inv := fun ⟨_, _, e⟩ ↦ by cases e <;> rfl
  right_inv := fun i ↦ by fin_cases i <;> rfl

/-- Fig. 5 has exactly 16 directed edges. -/
theorem card_edge_fig5Q : Nat.card (Edge fig5Q) = 16 := by
  rw [Nat.card_congr fig5EdgeEquiv, Nat.card_fin]

private def fig5Walk : Fin 5 → ArrowWalk fig5Q (sourceNode 12) (destNode 12)
  | ⟨0, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e01).cons .e12).cons .e23).cons
      .e34).cons .e45).cons (show fig5Q 5 (destNode 12) from .e513)
  | ⟨1, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e01).cons .e12).cons .e23).cons
      .e37).cons .e78).cons (show fig5Q 8 (destNode 12) from .e813)
  | ⟨2, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e06).cons .e62).cons .e23).cons
      .e34).cons .e45).cons (show fig5Q 5 (destNode 12) from .e513)
  | ⟨3, _⟩ => ((((((ArrowWalk.nil (sourceNode 12)).cons .e06).cons .e62).cons .e23).cons
      .e37).cons .e78).cons (show fig5Q 8 (destNode 12) from .e813)
  | ⟨4, _⟩ => (((((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e910).cons .e1011).cons
      .e1112).cons (show fig5Q 12 (destNode 12) from .e1213)

private theorem fig5Walk_vertices (k : Fin 5) :
    (fig5Walk k).vertices = match k with
      | ⟨0, _⟩ => [0, 1, 2, 3, 4, 5, 13]
      | ⟨1, _⟩ => [0, 1, 2, 3, 7, 8, 13]
      | ⟨2, _⟩ => [0, 6, 2, 3, 4, 5, 13]
      | ⟨3, _⟩ => [0, 6, 2, 3, 7, 8, 13]
      | ⟨4, _⟩ => [0, 9, 10, 11, 12, 13] := by
  fin_cases k <;> simp [fig5Walk, sourceNode_def, destNode_def]

private theorem fig5Walk_arrows (k : Fin 5) :
    (fig5Walk k).arrows = match k with
      | ⟨0, _⟩ => [⟨0, 1, .e01⟩, ⟨1, 2, .e12⟩, ⟨2, 3, .e23⟩, ⟨3, 4, .e34⟩, ⟨4, 5, .e45⟩,
          ⟨5, 13, .e513⟩]
      | ⟨1, _⟩ => [⟨0, 1, .e01⟩, ⟨1, 2, .e12⟩, ⟨2, 3, .e23⟩, ⟨3, 7, .e37⟩, ⟨7, 8, .e78⟩,
          ⟨8, 13, .e813⟩]
      | ⟨2, _⟩ => [⟨0, 6, .e06⟩, ⟨6, 2, .e62⟩, ⟨2, 3, .e23⟩, ⟨3, 4, .e34⟩, ⟨4, 5, .e45⟩,
          ⟨5, 13, .e513⟩]
      | ⟨3, _⟩ => [⟨0, 6, .e06⟩, ⟨6, 2, .e62⟩, ⟨2, 3, .e23⟩, ⟨3, 7, .e37⟩, ⟨7, 8, .e78⟩,
          ⟨8, 13, .e813⟩]
      | ⟨4, _⟩ => [⟨0, 9, .e09⟩, ⟨9, 10, .e910⟩, ⟨10, 11, .e1011⟩, ⟨11, 12, .e1112⟩,
          ⟨12, 13, .e1213⟩] := by
  fin_cases k <;> simp [fig5Walk, sourceNode_def, destNode_def]

private theorem fig5Walk_isPath (k : Fin 5) : (fig5Walk k).IsPath := by
  rw [ArrowWalk.isPath_def, fig5Walk_vertices]
  fin_cases k <;> decide

private theorem fig5Walk_0 (w : ArrowWalk fig5Q 0 0) : w = ArrowWalk.nil 0 := by
  cases w with | nil => rfl | cons _ e => cases e

private theorem fig5Walk_1 (w : ArrowWalk fig5Q 0 1) : w = (ArrowWalk.nil 0).cons .e01 := by
  cases w with | cons p e => cases e; rw [fig5Walk_0 p]

private theorem fig5Walk_6 (w : ArrowWalk fig5Q 0 6) : w = (ArrowWalk.nil 0).cons .e06 := by
  cases w with | cons p e => cases e; rw [fig5Walk_0 p]

private theorem fig5Walk_2 (w : ArrowWalk fig5Q 0 2) :
    w = ((ArrowWalk.nil 0).cons .e01).cons .e12 ∨
    w = ((ArrowWalk.nil 0).cons .e06).cons .e62 := by
  cases w with
  | cons p e =>
    cases e with
    | e12 => left; rw [fig5Walk_1 p]
    | e62 => right; rw [fig5Walk_6 p]

private theorem fig5Walk_3 (w : ArrowWalk fig5Q 0 3) :
    w = (((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23 ∨
    w = (((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23 := by
  cases w with | cons p e => cases e; rcases fig5Walk_2 p with rfl | rfl <;> simp

private theorem fig5Walk_4 (w : ArrowWalk fig5Q 0 4) :
    w = ((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e34 ∨
    w = ((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e34 := by
  cases w with | cons p e => cases e; rcases fig5Walk_3 p with rfl | rfl <;> simp

private theorem fig5Walk_5 (w : ArrowWalk fig5Q 0 5) :
    w = (((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e34).cons .e45 ∨
    w = (((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e34).cons .e45 := by
  cases w with | cons p e => cases e; rcases fig5Walk_4 p with rfl | rfl <;> simp

private theorem fig5Walk_7 (w : ArrowWalk fig5Q 0 7) :
    w = ((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e37 ∨
    w = ((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e37 := by
  cases w with | cons p e => cases e; rcases fig5Walk_3 p with rfl | rfl <;> simp

private theorem fig5Walk_8 (w : ArrowWalk fig5Q 0 8) :
    w = (((((ArrowWalk.nil 0).cons .e01).cons .e12).cons .e23).cons .e37).cons .e78 ∨
    w = (((((ArrowWalk.nil 0).cons .e06).cons .e62).cons .e23).cons .e37).cons .e78 := by
  cases w with | cons p e => cases e; rcases fig5Walk_7 p with rfl | rfl <;> simp

private theorem fig5Walk_9 (w : ArrowWalk fig5Q 0 9) : w = (ArrowWalk.nil 0).cons .e09 := by
  cases w with | cons p e => cases e; rw [fig5Walk_0 p]

private theorem fig5Walk_10 (w : ArrowWalk fig5Q 0 10) :
    w = ((ArrowWalk.nil 0).cons .e09).cons .e910 := by
  cases w with | cons p e => cases e; rw [fig5Walk_9 p]

private theorem fig5Walk_11 (w : ArrowWalk fig5Q 0 11) :
    w = (((ArrowWalk.nil 0).cons .e09).cons .e910).cons .e1011 := by
  cases w with | cons p e => cases e; rw [fig5Walk_10 p]

private theorem fig5Walk_12 (w : ArrowWalk fig5Q 0 12) :
    w = ((((ArrowWalk.nil 0).cons .e09).cons .e910).cons .e1011).cons .e1112 := by
  cases w with | cons p e => cases e; rw [fig5Walk_11 p]

private theorem fig5Walk_13 (w : ArrowWalk fig5Q (sourceNode 12) (destNode 12)) :
    ∃ k : Fin 5, w = fig5Walk k := by
  cases w with
  | cons p e =>
    cases e with
    | e513 =>
      rcases fig5Walk_5 p with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
    | e813 =>
      rcases fig5Walk_8 p with rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨3, rfl⟩
    | e1213 =>
      rw [fig5Walk_12 p]
      exact ⟨4, rfl⟩

/-- The five simple source-to-destination paths `p_1..p_5` of Fig. 5, indexed by `Fin 5`. -/
def fig5Path (k : Fin 5) : SimplePath fig5Q :=
  ⟨fig5Walk k, fig5Walk_isPath k⟩

private theorem fig5Path_arrows (k : Fin 5) :
    (fig5Path k).walk.arrows = (fig5Walk k).arrows := rfl

private theorem fig5Path_injective : Function.Injective fig5Path := by
  intro i j h
  have hv : (fig5Walk i).vertices = (fig5Walk j).vertices :=
    congrArg (fun p : SimplePath fig5Q ↦ p.walk.vertices) h
  rw [fig5Walk_vertices, fig5Walk_vertices] at hv
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hv (by decide)

private theorem fig5Path_surjective : Function.Surjective fig5Path := by
  intro p
  obtain ⟨k, hk⟩ := fig5Walk_13 p.walk
  exact ⟨k, SimplePath.ext hk.symm⟩

/-- Exact bijection `SimplePath fig5Q ≃ Fin 5` indexing the five paths `p_1..p_5` of Fig. 5. -/
noncomputable def fig5SimplePathEquiv : SimplePath fig5Q ≃ Fin 5 :=
  (Equiv.ofBijective fig5Path ⟨fig5Path_injective, fig5Path_surjective⟩).symm

@[simp]
theorem fig5SimplePathEquiv_symm_apply (i : Fin 5) : fig5SimplePathEquiv.symm i = fig5Path i := by
  dsimp [fig5SimplePathEquiv]; rfl

@[simp]
theorem fig5SimplePathEquiv_fig5Path (i : Fin 5) : fig5SimplePathEquiv (fig5Path i) = i :=
  fig5SimplePathEquiv.apply_symm_apply i

/-- Expansion of a sum over all simple paths of Fig. 5 into the five explicit path terms. -/
theorem sum_fig5SimplePath {α : Type*} [AddCommMonoid α] (f : SimplePath fig5Q → α) :
    ∑ p : SimplePath fig5Q, f p =
      f (fig5Path 0) + f (fig5Path 1) + f (fig5Path 2) + f (fig5Path 3) + f (fig5Path 4) := by
  rw [← Equiv.sum_comp fig5SimplePathEquiv.symm]
  simp only [fig5SimplePathEquiv_symm_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  abel

/-! ### Parametric Fig. 5 network family and LP P1 characterization -/

/-- General parametric Fig. 5 network: non-bottleneck links on `p_4` (`0→6, 6→2, 2→3, 3→7, 8→13`)
have capacity `M ≥ 1`, links on `p_5` have capacity `c5 > 0`, all remaining links have capacity `1`,
links on `p_1..p_4` have blockage probability `q14`, and links on `p_5` have blockage probability
`q5`. -/
noncomputable def fig5Net (M c5 q14 q5 : ℝ) (hM : 1 ≤ M) (hc5 : 0 < c5)
    (hq14 : 0 ≤ q14 ∧ q14 ≤ 1) (hq5 : 0 ≤ q5 ∧ q5 ≤ 1) : FD121Network fig5Q where
  cap := fun {_ _} e ↦ match e with
    | .e06 | .e62 | .e23 | .e37 | .e813 => M
    | .e09 | .e910 | .e1011 | .e1112 | .e1213 => c5
    | .e01 | .e12 | .e34 | .e45 | .e513 | .e78 => 1
  cap_pos := fun {_ _} e ↦ by
    cases e <;> first | exact zero_lt_one | exact lt_of_lt_of_le zero_lt_one hM | exact hc5
  blockProb := fun {_ _} e ↦ match e with
    | .e09 | .e910 | .e1011 | .e1112 | .e1213 => q5
    | .e01 | .e12 | .e06 | .e62 | .e23 | .e34 | .e45 | .e513 | .e37 | .e78 | .e813 => q14
  blockProb_nonneg := fun {_ _} e ↦ by cases e <;> first | exact hq14.1 | exact hq5.1
  blockProb_le_one := fun {_ _} e ↦ by cases e <;> first | exact hq14.2 | exact hq5.2

/-- Path capacities in the parametric Fig. 5 network: `C_{p_1..p_4} = 1` and `C_{p_5} = c5`. -/
theorem pathCap_fig5Net {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 5) :
    pathCap (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) (fig5Path i) = if i = 4 then c5 else 1 := by
  let G := fig5Net M c5 q14 q5 hM hc5 hq14 hq5
  fin_cases i <;> apply le_antisymm
  · exact pathCap_le_cap G (fig5Path 0) (a := ⟨0, 1, .e01⟩)
      (by rw [fig5Path_arrows, fig5Walk_arrows]; simp)
  · rw [le_pathCap_iff]; intro a ha; rw [fig5Path_arrows, fig5Walk_arrows] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact le_rfl | exact hM
  · exact pathCap_le_cap G (fig5Path 1) (a := ⟨0, 1, .e01⟩)
      (by rw [fig5Path_arrows, fig5Walk_arrows]; simp)
  · rw [le_pathCap_iff]; intro a ha; rw [fig5Path_arrows, fig5Walk_arrows] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact le_rfl | exact hM
  · exact pathCap_le_cap G (fig5Path 2) (a := ⟨3, 4, .e34⟩)
      (by rw [fig5Path_arrows, fig5Walk_arrows]; simp)
  · rw [le_pathCap_iff]; intro a ha; rw [fig5Path_arrows, fig5Walk_arrows] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact le_rfl | exact hM
  · exact pathCap_le_cap G (fig5Path 3) (a := ⟨7, 8, .e78⟩)
      (by rw [fig5Path_arrows, fig5Walk_arrows]; simp)
  · rw [le_pathCap_iff]; intro a ha; rw [fig5Path_arrows, fig5Walk_arrows] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact le_rfl | exact hM
  · exact pathCap_le_cap G (fig5Path 4) (a := ⟨0, 9, .e09⟩)
      (by rw [fig5Path_arrows, fig5Walk_arrows]; simp)
  · rw [le_pathCap_iff]; intro a ha; rw [fig5Path_arrows, fig5Walk_arrows] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact le_rfl

/-- Path success probabilities in the parametric Fig. 5 network. -/
theorem pathSuccessProb_fig5Net {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 5) :
    pathSuccessProb (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) (fig5Path i) =
      if i = 4 then (1 - q5) ^ 5 else (1 - q14) ^ 6 := by
  fin_cases i <;> rw [pathSuccessProb_def, fig5Path_arrows, fig5Walk_arrows] <;>
    simp [fig5Net] <;> ring

private noncomputable def fig5TagVal (M : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1 / M
  | ⟨2, _⟩ => 1

private theorem fig5TagVal_0 (M : ℝ) : fig5TagVal M 0 = 0 := rfl
private theorem fig5TagVal_1 (M : ℝ) : fig5TagVal M 1 = 1 / M := rfl
private theorem fig5TagVal_2 (M : ℝ) : fig5TagVal M 2 = 1 := rfl

private theorem fig5TagVal_mono {M : ℝ} (hM : 1 ≤ M) {a b : Fin 3} (h : a ≤ b) :
    fig5TagVal M a ≤ fig5TagVal M b := by
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h0 : 0 ≤ 1 / M := div_nonneg zero_le_one hMpos.le
  have h1 : 1 / M ≤ 1 := (div_le_one hMpos).2 hM
  fin_cases a <;> fin_cases b <;> simp only [fig5TagVal] <;>
    first | exact le_rfl | exact h0 | exact h1 | exact zero_le_one | exact absurd h (by decide)

private def fig5TxTag (i : Fin 14) (k : Fin 5) : Fin 3 :=
  match i.val, k.val with
  | 0, 0 | 0, 1 | 0, 4 => 2
  | 0, 2 | 0, 3 => 1
  | 1, 0 | 1, 1 => 2
  | 2, 0 | 2, 1 | 2, 2 | 2, 3 => 1
  | 3, 0 | 3, 2 => 2
  | 3, 1 | 3, 3 => 1
  | 4, 0 | 4, 2 => 2
  | 5, 0 | 5, 2 => 2
  | 6, 2 | 6, 3 => 1
  | 7, 1 | 7, 3 => 2
  | 8, 1 | 8, 3 => 1
  | 9, 4 | 10, 4 | 11, 4 | 12, 4 => 2
  | _, _ => 0

private def fig5RxTag (i : Fin 14) (k : Fin 5) : Fin 3 :=
  match i.val, k.val with
  | 1, 0 | 1, 1 => 2
  | 2, 0 | 2, 1 => 2
  | 2, 2 | 2, 3 => 1
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 => 1
  | 4, 0 | 4, 2 => 2
  | 5, 0 | 5, 2 => 2
  | 6, 2 | 6, 3 => 1
  | 7, 1 | 7, 3 => 1
  | 8, 1 | 8, 3 => 2
  | 9, 4 | 10, 4 | 11, 4 | 12, 4 => 2
  | 13, 0 | 13, 2 | 13, 4 => 2
  | 13, 1 | 13, 3 => 1
  | _, _ => 0

private theorem fig5Net_txCoeff_k0 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    txCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 0) =
      fig5TagVal M (fig5TxTag i 0) := by
  rw [txCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5TxTag, fig5TagVal]

private theorem fig5Net_txCoeff_k1 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    txCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 1) =
      fig5TagVal M (fig5TxTag i 1) := by
  rw [txCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5TxTag, fig5TagVal]

private theorem fig5Net_txCoeff_k2 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    txCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 2) =
      fig5TagVal M (fig5TxTag i 2) := by
  rw [txCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5TxTag, fig5TagVal]

private theorem fig5Net_txCoeff_k3 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    txCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 3) =
      fig5TagVal M (fig5TxTag i 3) := by
  rw [txCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5TxTag, fig5TagVal]

private theorem fig5Net_txCoeff_k4 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    txCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 4) =
      fig5TagVal M (fig5TxTag i 4) := by
  have hc5ne : c5 ≠ 0 := hc5.ne'
  rw [txCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5TxTag, fig5TagVal, hc5ne]

private theorem fig5Net_txCoeff_eq {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) (k : Fin 5) :
    txCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path k) =
      fig5TagVal M (fig5TxTag i k) := by
  fin_cases k
  · exact fig5Net_txCoeff_k0 i
  · exact fig5Net_txCoeff_k1 i
  · exact fig5Net_txCoeff_k2 i
  · exact fig5Net_txCoeff_k3 i
  · exact fig5Net_txCoeff_k4 i

private theorem fig5Net_rxCoeff_k0 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    rxCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 0) =
      fig5TagVal M (fig5RxTag i 0) := by
  rw [rxCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5RxTag, fig5TagVal]

private theorem fig5Net_rxCoeff_k1 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    rxCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 1) =
      fig5TagVal M (fig5RxTag i 1) := by
  rw [rxCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5RxTag, fig5TagVal]

private theorem fig5Net_rxCoeff_k2 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    rxCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 2) =
      fig5TagVal M (fig5RxTag i 2) := by
  rw [rxCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5RxTag, fig5TagVal]

private theorem fig5Net_rxCoeff_k3 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    rxCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 3) =
      fig5TagVal M (fig5RxTag i 3) := by
  rw [rxCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5RxTag, fig5TagVal]

private theorem fig5Net_rxCoeff_k4 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) :
    rxCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path 4) =
      fig5TagVal M (fig5RxTag i 4) := by
  have hc5ne : c5 ≠ 0 := hc5.ne'
  rw [rxCoeff_def, fig5Path_arrows, pathCap_fig5Net, fig5Walk_arrows]
  fin_cases i <;> simp [fig5Net, fig5RxTag, fig5TagVal, hc5ne]

private theorem fig5Net_rxCoeff_eq {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (i : Fin 14) (k : Fin 5) :
    rxCoeff (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) i (fig5Path k) =
      fig5TagVal M (fig5RxTag i k) := by
  fin_cases k
  · exact fig5Net_rxCoeff_k0 i
  · exact fig5Net_rxCoeff_k1 i
  · exact fig5Net_rxCoeff_k2 i
  · exact fig5Net_rxCoeff_k3 i
  · exact fig5Net_rxCoeff_k4 i

private theorem fig5TxTag_0_eval :
    fig5TxTag 0 0 = 2 ∧ fig5TxTag 0 1 = 2 ∧ fig5TxTag 0 2 = 1 ∧
      fig5TxTag 0 3 = 1 ∧ fig5TxTag 0 4 = 2 := by
  decide

private theorem fig5RxTag_13_eval :
    fig5RxTag 13 0 = 2 ∧ fig5RxTag 13 1 = 1 ∧ fig5RxTag 13 2 = 2 ∧
      fig5RxTag 13 3 = 1 ∧ fig5RxTag 13 4 = 2 := by
  decide

private theorem fig5TxTag_7_eval :
    fig5TxTag 7 0 = 0 ∧ fig5TxTag 7 1 = 2 ∧ fig5TxTag 7 2 = 0 ∧
      fig5TxTag 7 3 = 2 ∧ fig5TxTag 7 4 = 0 := by
  decide

private theorem fig5TxTag_dom (i : Fin 14) :
    (∀ k : Fin 5, fig5TxTag i k ≤ fig5TxTag 0 k) ∨
    (∀ k : Fin 5, fig5TxTag i k ≤ fig5RxTag 13 k) ∨
    (∀ k : Fin 5, fig5TxTag i k ≤ fig5TxTag 7 k) := by
  fin_cases i <;> decide

private theorem fig5RxTag_dom (i : Fin 14) :
    (∀ k : Fin 5, fig5RxTag i k ≤ fig5TxTag 0 k) ∨
    (∀ k : Fin 5, fig5RxTag i k ≤ fig5RxTag 13 k) ∨
    (∀ k : Fin 5, fig5RxTag i k ≤ fig5TxTag 7 k) := by
  fin_cases i <;> decide

/-- Exact three-inequality characterization of LP P1 feasibility on the parametric Fig. 5
network. -/
theorem isFeasibleSchedule_fig5Net_iff {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (x : SimplePath fig5Q → ℝ) :
    IsFeasibleSchedule (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) x ↔
      (∀ p, 0 ≤ x p) ∧
      x (fig5Path 0) + x (fig5Path 1) +
        x (fig5Path 2) * (1 / M) + x (fig5Path 3) * (1 / M) + x (fig5Path 4) ≤ 1 ∧
      x (fig5Path 0) + x (fig5Path 1) * (1 / M) +
        x (fig5Path 2) + x (fig5Path 3) * (1 / M) + x (fig5Path 4) ≤ 1 ∧
      x (fig5Path 1) + x (fig5Path 3) ≤ 1 := by
  let G := fig5Net M c5 q14 q5 hM hc5 hq14 hq5
  have hsum0 : ∑ p : SimplePath fig5Q, x p * txCoeff G 0 p =
      x (fig5Path 0) + x (fig5Path 1) +
        x (fig5Path 2) * (1 / M) + x (fig5Path 3) * (1 / M) + x (fig5Path 4) := by
    rw [sum_fig5SimplePath]
    simp only [G, fig5Net_txCoeff_eq, fig5TxTag_0_eval.1, fig5TxTag_0_eval.2.1,
      fig5TxTag_0_eval.2.2.1, fig5TxTag_0_eval.2.2.2.1, fig5TxTag_0_eval.2.2.2.2,
      fig5TagVal_1, fig5TagVal_2]
    ring
  have hsum13 : ∑ p : SimplePath fig5Q, x p * rxCoeff G 13 p =
      x (fig5Path 0) + x (fig5Path 1) * (1 / M) +
        x (fig5Path 2) + x (fig5Path 3) * (1 / M) + x (fig5Path 4) := by
    rw [sum_fig5SimplePath]
    simp only [G, fig5Net_rxCoeff_eq, fig5RxTag_13_eval.1, fig5RxTag_13_eval.2.1,
      fig5RxTag_13_eval.2.2.1, fig5RxTag_13_eval.2.2.2.1, fig5RxTag_13_eval.2.2.2.2,
      fig5TagVal_1, fig5TagVal_2]
    ring
  have hsum7 : ∑ p : SimplePath fig5Q, x p * txCoeff G 7 p =
      x (fig5Path 1) + x (fig5Path 3) := by
    rw [sum_fig5SimplePath]
    simp only [G, fig5Net_txCoeff_eq, fig5TxTag_7_eval.1, fig5TxTag_7_eval.2.1,
      fig5TxTag_7_eval.2.2.1, fig5TxTag_7_eval.2.2.2.1, fig5TxTag_7_eval.2.2.2.2,
      fig5TagVal_0, fig5TagVal_2]
    ring
  rw [isFeasibleSchedule_iff]
  constructor
  · rintro ⟨hnn, htx, hrx⟩
    exact ⟨hnn, hsum0 ▸ htx 0 (by decide), hsum13 ▸ hrx 13 (by decide), hsum7 ▸ htx 7 (by decide)⟩
  · rintro ⟨hnn, h0, h13, h7⟩
    refine ⟨hnn, fun i _ ↦ ?_, fun i _ ↦ ?_⟩
    · rcases fig5TxTag_dom i with h | h | h
      · refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hsum0.symm ▸ h0)
        obtain ⟨k, rfl⟩ := fig5Path_surjective p
        rw [fig5Net_txCoeff_eq, fig5Net_txCoeff_eq]
        exact mul_le_mul_of_nonneg_left (fig5TagVal_mono hM (h k)) (hnn _)
      · refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hsum13.symm ▸ h13)
        obtain ⟨k, rfl⟩ := fig5Path_surjective p
        rw [fig5Net_txCoeff_eq, fig5Net_rxCoeff_eq]
        exact mul_le_mul_of_nonneg_left (fig5TagVal_mono hM (h k)) (hnn _)
      · refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hsum7.symm ▸ h7)
        obtain ⟨k, rfl⟩ := fig5Path_surjective p
        rw [fig5Net_txCoeff_eq, fig5Net_txCoeff_eq]
        exact mul_le_mul_of_nonneg_left (fig5TagVal_mono hM (h k)) (hnn _)
    · rcases fig5RxTag_dom i with h | h | h
      · refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hsum0.symm ▸ h0)
        obtain ⟨k, rfl⟩ := fig5Path_surjective p
        rw [fig5Net_rxCoeff_eq, fig5Net_txCoeff_eq]
        exact mul_le_mul_of_nonneg_left (fig5TagVal_mono hM (h k)) (hnn _)
      · refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hsum13.symm ▸ h13)
        obtain ⟨k, rfl⟩ := fig5Path_surjective p
        rw [fig5Net_rxCoeff_eq, fig5Net_rxCoeff_eq]
        exact mul_le_mul_of_nonneg_left (fig5TagVal_mono hM (h k)) (hnn _)
      · refine (Finset.sum_le_sum fun p _ ↦ ?_).trans (hsum7.symm ▸ h7)
        obtain ⟨k, rfl⟩ := fig5Path_surjective p
        rw [fig5Net_rxCoeff_eq, fig5Net_txCoeff_eq]
        exact mul_le_mul_of_nonneg_left (fig5TagVal_mono hM (h k)) (hnn _)

private theorem fig5_share_e23 (i j : Fin 5) (hi : i ≠ 4) (hj : j ≠ 4) :
    ¬ (fig5Path i).walk.arrows.Disjoint (fig5Path j).walk.arrows := by
  intro hdisj
  have hmem : ∀ k : Fin 5, k ≠ 4 → (⟨2, 3, .e23⟩ : Edge fig5Q) ∈ (fig5Path k).walk.arrows := by
    intro k hk; rw [fig5Path_arrows, fig5Walk_arrows]
    fin_cases k
    · simp
    · simp
    · simp
    · simp
    · exact absurd rfl hk
  exact hdisj (hmem i hi) (hmem j hj)

private theorem fig5_edgeDisjoint_cases {y : SimplePath fig5Q → ℝ}
    (hnn : ∀ p, 0 ≤ y p) (hed : IsEdgeDisjointSchedule y) :
    (y (fig5Path 1) = 0 ∧ y (fig5Path 2) = 0 ∧ y (fig5Path 3) = 0) ∨
    (y (fig5Path 0) = 0 ∧ y (fig5Path 2) = 0 ∧ y (fig5Path 3) = 0) ∨
    (y (fig5Path 0) = 0 ∧ y (fig5Path 1) = 0 ∧ y (fig5Path 3) = 0) ∨
    (y (fig5Path 0) = 0 ∧ y (fig5Path 1) = 0 ∧ y (fig5Path 2) = 0) := by
  rw [isEdgeDisjointSchedule_iff] at hed
  have hpair : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 → i ≠ j →
      0 < y (fig5Path i) → y (fig5Path j) = 0 := by
    intro i j hi hj hij hpos
    by_contra hne
    have hposj : 0 < y (fig5Path j) := lt_of_le_of_ne (hnn (fig5Path j)) (Ne.symm hne)
    exact fig5_share_e23 i j hi hj
      (hed (fig5Path i) (fig5Path j) hpos hposj fun heq ↦ hij (fig5Path_injective heq))
  by_cases h0 : 0 < y (fig5Path 0)
  · exact Or.inl ⟨hpair 0 1 (by decide) (by decide) (by decide) h0,
      hpair 0 2 (by decide) (by decide) (by decide) h0,
      hpair 0 3 (by decide) (by decide) (by decide) h0⟩
  · have h0z : y (fig5Path 0) = 0 := le_antisymm (not_lt.1 h0) (hnn _)
    by_cases h1 : 0 < y (fig5Path 1)
    · exact Or.inr (Or.inl ⟨h0z, hpair 1 2 (by decide) (by decide) (by decide) h1,
        hpair 1 3 (by decide) (by decide) (by decide) h1⟩)
    · have h1z : y (fig5Path 1) = 0 := le_antisymm (not_lt.1 h1) (hnn _)
      by_cases h2 : 0 < y (fig5Path 2)
      · exact Or.inr (Or.inr (Or.inl ⟨h0z, h1z, hpair 2 3 (by decide) (by decide) (by decide) h2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h0z, h1z, le_antisymm (not_lt.1 h2) (hnn _)⟩))

/-- Any edge-disjoint feasible schedule on the parametric Fig. 5 network activates at most one of
`p_1..p_4`, so their total activation time is at most `1`. -/
theorem edgeDisjoint_fig5_sum_le_one {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} {y : SimplePath fig5Q → ℝ}
    (hy : IsFeasibleSchedule (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) y)
    (hed : IsEdgeDisjointSchedule y) :
    y (fig5Path 0) + y (fig5Path 1) + y (fig5Path 2) + y (fig5Path 3) ≤ 1 := by
  rw [isFeasibleSchedule_fig5Net_iff] at hy
  rcases hy with ⟨hnn, h0, h13, h7⟩
  have hy0 : 0 ≤ y (fig5Path 0) := hnn _; have hy1 : 0 ≤ y (fig5Path 1) := hnn _
  have hy2 : 0 ≤ y (fig5Path 2) := hnn _; have hy3 : 0 ≤ y (fig5Path 3) := hnn _
  have hy4 : 0 ≤ y (fig5Path 4) := hnn _
  rcases fig5_edgeDisjoint_cases hnn hed with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · rw [a, b, c] at h0 ⊢; linarith
  · linarith
  · rw [a, b, c] at h13 ⊢; linarith
  · linarith

private theorem unblockedRate_fig5Net_singleton {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1}
    (x : SimplePath fig5Q → ℝ) {u v : Fin 14} (e : fig5Q u v) :
    unblockedRate (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) {⟨u, v, e⟩} x =
      (if (⟨u, v, e⟩ : Edge fig5Q) ∈ (fig5Path 0).walk.arrows then 0 else x (fig5Path 0)) +
      (if (⟨u, v, e⟩ : Edge fig5Q) ∈ (fig5Path 1).walk.arrows then 0 else x (fig5Path 1)) +
      (if (⟨u, v, e⟩ : Edge fig5Q) ∈ (fig5Path 2).walk.arrows then 0 else x (fig5Path 2)) +
      (if (⟨u, v, e⟩ : Edge fig5Q) ∈ (fig5Path 3).walk.arrows then 0 else x (fig5Path 3)) +
      (if (⟨u, v, e⟩ : Edge fig5Q) ∈ (fig5Path 4).walk.arrows then 0 else x (fig5Path 4) * c5) := by
  let G := fig5Net M c5 q14 q5 hM hc5 hq14 hq5
  rw [unblockedRate_def, sum_fig5SimplePath]
  have hterm : ∀ (p : SimplePath fig5Q) (c : ℝ), pathCap G p = c →
      @ite ℝ (∀ a ∈ p.walk.arrows, a ∉ ({⟨u, v, e⟩} : Finset (Edge fig5Q)))
        (Classical.propDecidable _) (x p * pathCap G p) 0 =
      if (⟨u, v, e⟩ : Edge fig5Q) ∈ p.walk.arrows then 0 else x p * c := by
    intro p c hc
    by_cases hm : (⟨u, v, e⟩ : Edge fig5Q) ∈ p.walk.arrows
    · have hnot : ¬ ∀ a ∈ p.walk.arrows, a ∉ ({⟨u, v, e⟩} : Finset (Edge fig5Q)) :=
        fun hall ↦ hall ⟨u, v, e⟩ hm (Finset.mem_singleton_self _)
      rw [ite_eq_right hnot, ite_eq_left hm]
    · have hall : ∀ a ∈ p.walk.arrows, a ∉ ({⟨u, v, e⟩} : Finset (Edge fig5Q)) := by
        intro a ha hmem; rw [Finset.mem_singleton] at hmem; subst hmem; exact hm ha
      rw [ite_eq_left hall, ite_eq_right hm, hc]
  have hcap0 : pathCap G (fig5Path 0) = 1 := by simpa [G] using pathCap_fig5Net 0
  have hcap1 : pathCap G (fig5Path 1) = 1 := by simpa [G] using pathCap_fig5Net 1
  have hcap2 : pathCap G (fig5Path 2) = 1 := by simpa [G] using pathCap_fig5Net 2
  have hcap3 : pathCap G (fig5Path 3) = 1 := by simpa [G] using pathCap_fig5Net 3
  have hcap4 : pathCap G (fig5Path 4) = c5 := by simpa [G] using pathCap_fig5Net 4
  rw [hterm (fig5Path 0) 1 hcap0, hterm (fig5Path 1) 1 hcap1,
    hterm (fig5Path 2) 1 hcap2, hterm (fig5Path 3) 1 hcap3,
    hterm (fig5Path 4) c5 hcap4]
  simp only [mul_one]

private theorem unblockedRate_fig5Net_e09 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (x : SimplePath fig5Q → ℝ) :
    unblockedRate (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) {⟨0, 9, .e09⟩} x =
      x (fig5Path 0) + x (fig5Path 1) + x (fig5Path 2) + x (fig5Path 3) := by
  rw [unblockedRate_fig5Net_singleton]
  simp only [fig5Path_arrows, fig5Walk_arrows, List.mem_cons, List.not_mem_nil, or_false,
    Sigma.mk.inj_iff, Fin.reduceEq, heq_eq_eq, false_and, true_and, or_self, ↓reduceIte,
    add_zero]

private theorem unblockedRate_fig5Net_e23 {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (x : SimplePath fig5Q → ℝ) :
    unblockedRate (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) {⟨2, 3, .e23⟩} x =
      x (fig5Path 4) * c5 := by
  rw [unblockedRate_fig5Net_singleton]
  simp only [fig5Path_arrows, fig5Walk_arrows, List.mem_cons, List.not_mem_nil, or_false,
    Sigma.mk.inj_iff, Fin.reduceEq, false_and, or_self, or_true, ↓reduceIte, zero_add]

private theorem le_worstCaseRateObj_fig5Net {M c5 q14 q5 t : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} {x : SimplePath fig5Q → ℝ}
    (hx0 : x (fig5Path 0) = 0) (hx1 : x (fig5Path 1) = 0)
    (hx2 : 0 ≤ x (fig5Path 2)) (hx3 : 0 ≤ x (fig5Path 3)) (hx4 : 0 ≤ x (fig5Path 4) * c5)
    (ht1 : t ≤ x (fig5Path 2) + x (fig5Path 3)) (ht2 : t ≤ x (fig5Path 4) * c5) :
    t ≤ worstCaseRateObj (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) 1 x := by
  rw [le_worstCaseRateObj_iff (by rw [card_edge_fig5Q]; norm_num)]
  intro a ha
  obtain ⟨⟨u, v, e⟩, rfl⟩ := Finset.card_eq_one.1 ha
  rw [unblockedRate_fig5Net_singleton, hx0, hx1]
  simp only [fig5Path_arrows, fig5Walk_arrows, List.mem_cons, List.not_mem_nil, or_false,
    ite_self]
  cases e <;> simp only [Sigma.mk.inj_iff, Fin.reduceEq, heq_eq_eq, false_and, true_and,
    or_self, or_true, true_or, ↓reduceIte] <;> linarith

/-! ### Theorem 1 (P2) and Remark 6: Worst-case scenario (`k = 1`) -/

/-- Remark 6 worst-case parametric family on Fig. 5 (`M ≥ 2`): links on `p_4 \ {7→8}` have
capacity `M`, links on `p_5` have capacity `2 * M`, and all other links have capacity `1`. -/
noncomputable def fig5WorstNetM (M : ℝ) (hM : 2 ≤ M) : FD121Network fig5Q :=
  fig5Net M (2 * M) 0 0 (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩

/-- Theorem 1 `(P2)` worst-case network on Fig. 5 (case `M = 2`, `p_5` capacity `4`). -/
noncomputable def fig5WorstNet : FD121Network fig5Q :=
  fig5WorstNetM 2 le_rfl

/-- Simple overlapping schedule `(0, 0, 1 - 2/M, 1, 1/M)` for Remark 6 (worst-case). -/
noncomputable def fig5WorstSchedM (M : ℝ) : SimplePath fig5Q → ℝ :=
  fun p ↦ match (fig5SimplePathEquiv p).val with
    | 2 => 1 - 2 / M
    | 3 => 1
    | 4 => 1 / M
    | _ => 0

private theorem fig5WorstSchedM_0 (M : ℝ) : fig5WorstSchedM M (fig5Path 0) = 0 := by
  simp [fig5WorstSchedM]
private theorem fig5WorstSchedM_1 (M : ℝ) : fig5WorstSchedM M (fig5Path 1) = 0 := by
  simp [fig5WorstSchedM]
private theorem fig5WorstSchedM_2 (M : ℝ) : fig5WorstSchedM M (fig5Path 2) = 1 - 2 / M := by
  simp [fig5WorstSchedM]
private theorem fig5WorstSchedM_3 (M : ℝ) : fig5WorstSchedM M (fig5Path 3) = 1 := by
  simp [fig5WorstSchedM]
private theorem fig5WorstSchedM_4 (M : ℝ) : fig5WorstSchedM M (fig5Path 4) = 1 / M := by
  simp [fig5WorstSchedM]

/-- Exact optimal overlapping schedule for `fig5WorstNetM M`:
`p_3 ↦ (2*M - 3)/(2*M + 1)`, `p_4 ↦ 1`, `p_5 ↦ (2*M - 1)/(M*(2*M + 1))`. -/
noncomputable def fig5WorstOptSchedM (M : ℝ) : SimplePath fig5Q → ℝ :=
  fun p ↦ match (fig5SimplePathEquiv p).val with
    | 2 => (2 * M - 3) / (2 * M + 1)
    | 3 => 1
    | 4 => (2 * M - 1) / (M * (2 * M + 1))
    | _ => 0

private theorem fig5WorstOptSchedM_0 (M : ℝ) : fig5WorstOptSchedM M (fig5Path 0) = 0 := by
  simp [fig5WorstOptSchedM]
private theorem fig5WorstOptSchedM_1 (M : ℝ) : fig5WorstOptSchedM M (fig5Path 1) = 0 := by
  simp [fig5WorstOptSchedM]
private theorem fig5WorstOptSchedM_2 (M : ℝ) :
    fig5WorstOptSchedM M (fig5Path 2) = (2 * M - 3) / (2 * M + 1) := by
  simp [fig5WorstOptSchedM]
private theorem fig5WorstOptSchedM_3 (M : ℝ) : fig5WorstOptSchedM M (fig5Path 3) = 1 := by
  simp [fig5WorstOptSchedM]
private theorem fig5WorstOptSchedM_4 (M : ℝ) :
    fig5WorstOptSchedM M (fig5Path 4) = (2 * M - 1) / (M * (2 * M + 1)) := by
  simp [fig5WorstOptSchedM]

/-- Theorem 1 `(P2)` optimal worst-case schedule on Fig. 5 (`p_3 ↦ 1/5, p_4 ↦ 1, p_5 ↦ 3/10`). -/
noncomputable def fig5WorstOptSched : SimplePath fig5Q → ℝ :=
  fun p ↦ match (fig5SimplePathEquiv p).val with
    | 2 => 1 / 5
    | 3 => 1
    | 4 => 3 / 10
    | _ => 0

private theorem fig5WorstOptSched_2 : fig5WorstOptSched (fig5Path 2) = 1 / 5 := by
  simp [fig5WorstOptSched]
private theorem fig5WorstOptSched_3 : fig5WorstOptSched (fig5Path 3) = 1 := by
  simp [fig5WorstOptSched]

/-- Sharp edge-disjoint schedule on `fig5WorstNetM M` (`p_4 ↦ 1, p_5 ↦ 1 - 1/M`). -/
noncomputable def fig5WorstEdgeDisjointSchedM (M : ℝ) : SimplePath fig5Q → ℝ :=
  fun p ↦ match (fig5SimplePathEquiv p).val with
    | 3 => 1
    | 4 => 1 - 1 / M
    | _ => 0

private theorem fig5WorstEdgeDisjointSchedM_0 (M : ℝ) :
    fig5WorstEdgeDisjointSchedM M (fig5Path 0) = 0 := by
  simp [fig5WorstEdgeDisjointSchedM]
private theorem fig5WorstEdgeDisjointSchedM_1 (M : ℝ) :
    fig5WorstEdgeDisjointSchedM M (fig5Path 1) = 0 := by
  simp [fig5WorstEdgeDisjointSchedM]
private theorem fig5WorstEdgeDisjointSchedM_2 (M : ℝ) :
    fig5WorstEdgeDisjointSchedM M (fig5Path 2) = 0 := by
  simp [fig5WorstEdgeDisjointSchedM]
private theorem fig5WorstEdgeDisjointSchedM_3 (M : ℝ) :
    fig5WorstEdgeDisjointSchedM M (fig5Path 3) = 1 := by
  simp [fig5WorstEdgeDisjointSchedM]
private theorem fig5WorstEdgeDisjointSchedM_4 (M : ℝ) :
    fig5WorstEdgeDisjointSchedM M (fig5Path 4) = 1 - 1 / M := by
  simp [fig5WorstEdgeDisjointSchedM]

/-- Feasibility of `fig5WorstSchedM M` on `fig5WorstNetM M`. -/
theorem isFeasibleSchedule_fig5WorstSchedM {M : ℝ} (hM : 2 ≤ M) :
    IsFeasibleSchedule (fig5WorstNetM M hM) (fig5WorstSchedM M) := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  rw [fig5WorstNetM, isFeasibleSchedule_fig5Net_iff]
  refine ⟨fun p ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := fig5Path_surjective p
    fin_cases k
    · simp [fig5WorstSchedM]
    · simp [fig5WorstSchedM]
    · simpa [fig5WorstSchedM] using (sub_nonneg.2 ((div_le_one hMpos).2 hM))
    · simp [fig5WorstSchedM]
    · simpa [fig5WorstSchedM] using div_nonneg zero_le_one hMpos.le
  · rw [fig5WorstSchedM_0, fig5WorstSchedM_1, fig5WorstSchedM_2, fig5WorstSchedM_3,
      fig5WorstSchedM_4]
    have hdiff : 1 - (0 + 0 + (1 - 2 / M) * (1 / M) + 1 * (1 / M) + 1 / M) =
        (M - 1) * (M - 2) / M ^ 2 := by field_simp; ring
    have hnn : 0 ≤ (M - 1) * (M - 2) / M ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg M)
    linarith
  · rw [fig5WorstSchedM_0, fig5WorstSchedM_1, fig5WorstSchedM_2, fig5WorstSchedM_3,
      fig5WorstSchedM_4]
    have heq : 0 + 0 * (1 / M) + (1 - 2 / M) + 1 * (1 / M) + 1 / M = 1 := by field_simp; ring
    linarith
  · rw [fig5WorstSchedM_1, fig5WorstSchedM_3]; norm_num

/-- `fig5WorstSchedM M` achieves worst-case packet rate `2 - 2 / M` under `k = 1` link failure. -/
theorem worstCaseRateObj_fig5WorstSchedM {M : ℝ} (hM : 2 ≤ M) :
    worstCaseRateObj (fig5WorstNetM M hM) 1 (fig5WorstSchedM M) = 2 - 2 / M := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have hmul : 1 / M * (2 * M) = 2 := by field_simp
  have h2div : 0 ≤ 2 / M := div_nonneg (by norm_num) hMpos.le
  apply le_antisymm
  · refine (worstCaseRateObj_le (a := {⟨0, 9, .e09⟩}) (Finset.card_singleton _)).trans ?_
    rw [fig5WorstNetM, unblockedRate_fig5Net_e09, fig5WorstSchedM_0, fig5WorstSchedM_1,
      fig5WorstSchedM_2, fig5WorstSchedM_3]
    linarith
  · refine le_worstCaseRateObj_fig5Net
      (fig5WorstSchedM_0 M) (fig5WorstSchedM_1 M)
      (by rw [fig5WorstSchedM_2, sub_nonneg, div_le_one hMpos]; exact hM)
      (by rw [fig5WorstSchedM_3]; exact zero_le_one)
      (by rw [fig5WorstSchedM_4, hmul]; norm_num)
      (by rw [fig5WorstSchedM_2, fig5WorstSchedM_3]; linarith)
      (by rw [fig5WorstSchedM_4, hmul]; linarith)

/-- Optimality of `fig5WorstOptSchedM M` on `fig5WorstNetM M` with exact worst-case rate
`(4 * M - 2) / (2 * M + 1)`. -/
theorem isOptimalWorstCaseRate_fig5WorstOptSchedM {M : ℝ} (hM : 2 ≤ M) :
    IsOptimalWorstCaseRate (fig5WorstNetM M hM) 1 (fig5WorstOptSchedM M) ∧
      worstCaseRateObj (fig5WorstNetM M hM) 1 (fig5WorstOptSchedM M) =
        (4 * M - 2) / (2 * M + 1) := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have h2M1pos : 0 < 2 * M + 1 := by linarith
  have h2M1ne : 2 * M + 1 ≠ 0 := h2M1pos.ne'
  have hfeas : IsFeasibleSchedule (fig5WorstNetM M hM) (fig5WorstOptSchedM M) := by
    rw [fig5WorstNetM, isFeasibleSchedule_fig5Net_iff]
    refine ⟨fun p ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := fig5Path_surjective p
      fin_cases k
      · simp [fig5WorstOptSchedM]
      · simp [fig5WorstOptSchedM]
      · simpa [fig5WorstOptSchedM] using div_nonneg (by linarith) h2M1pos.le
      · simp [fig5WorstOptSchedM]
      · simpa [fig5WorstOptSchedM] using div_nonneg (by linarith) (mul_nonneg hMpos.le h2M1pos.le)
    · rw [fig5WorstOptSchedM_0, fig5WorstOptSchedM_1, fig5WorstOptSchedM_2, fig5WorstOptSchedM_3,
        fig5WorstOptSchedM_4]
      have hdiff : 1 - (0 + 0 + (2 * M - 3) / (2 * M + 1) * (1 / M) + 1 * (1 / M) +
          (2 * M - 1) / (M * (2 * M + 1))) = (2 * M - 3) * (M - 1) / (M * (2 * M + 1)) := by
        field_simp; ring
      have hnn : 0 ≤ (2 * M - 3) * (M - 1) / (M * (2 * M + 1)) :=
        div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hMpos.le h2M1pos.le)
      linarith
    · rw [fig5WorstOptSchedM_0, fig5WorstOptSchedM_1, fig5WorstOptSchedM_2, fig5WorstOptSchedM_3,
        fig5WorstOptSchedM_4]
      have heq : 0 + 0 * (1 / M) + (2 * M - 3) / (2 * M + 1) + 1 * (1 / M) +
          (2 * M - 1) / (M * (2 * M + 1)) = 1 := by field_simp; ring
      linarith
    · rw [fig5WorstOptSchedM_1, fig5WorstOptSchedM_3]; norm_num
  have hval : worstCaseRateObj (fig5WorstNetM M hM) 1 (fig5WorstOptSchedM M) =
      (4 * M - 2) / (2 * M + 1) := by
    have hmul : (2 * M - 1) / (M * (2 * M + 1)) * (2 * M) = (4 * M - 2) / (2 * M + 1) := by
      field_simp; ring
    have hsum : (2 * M - 3) / (2 * M + 1) + 1 = (4 * M - 2) / (2 * M + 1) := by
      field_simp; ring
    apply le_antisymm
    · refine (worstCaseRateObj_le (a := {⟨0, 9, .e09⟩}) (Finset.card_singleton _)).trans ?_
      rw [fig5WorstNetM, unblockedRate_fig5Net_e09, fig5WorstOptSchedM_0, fig5WorstOptSchedM_1,
        fig5WorstOptSchedM_2, fig5WorstOptSchedM_3]
      linarith
    · refine le_worstCaseRateObj_fig5Net
        (fig5WorstOptSchedM_0 M) (fig5WorstOptSchedM_1 M)
        (by rw [fig5WorstOptSchedM_2]; exact div_nonneg (by linarith) h2M1pos.le)
        (by rw [fig5WorstOptSchedM_3]; exact zero_le_one)
        (by rw [fig5WorstOptSchedM_4, hmul]; exact div_nonneg (by linarith) h2M1pos.le)
        (by rw [fig5WorstOptSchedM_2, fig5WorstOptSchedM_3]; linarith)
        (by rw [fig5WorstOptSchedM_4, hmul])
  refine ⟨⟨hfeas, fun y hy ↦ ?_⟩, hval⟩
  rw [hval]
  rcases (isFeasibleSchedule_fig5Net_iff y).1 hy with ⟨_, _, h13, h7⟩
  have ht1 : worstCaseRateObj (fig5WorstNetM M hM) 1 y ≤
      y (fig5Path 0) + y (fig5Path 1) + y (fig5Path 2) + y (fig5Path 3) := by
    have hle := worstCaseRateObj_le (G := fig5WorstNetM M hM) (k := 1) (x := y)
      (a := {⟨0, 9, .e09⟩}) (Finset.card_singleton _)
    rwa [fig5WorstNetM, unblockedRate_fig5Net_e09] at hle
  have ht2 : worstCaseRateObj (fig5WorstNetM M hM) 1 y ≤ y (fig5Path 4) * (2 * M) := by
    have hle := worstCaseRateObj_le (G := fig5WorstNetM M hM) (k := 1) (x := y)
      (a := {⟨2, 3, .e23⟩}) (Finset.card_singleton _)
    rwa [fig5WorstNetM, unblockedRate_fig5Net_e23] at hle
  have h1m : 0 ≤ 1 - 1 / M := by rw [sub_nonneg, div_le_one hMpos]; linarith
  have h7s : (1 - 1 / M) * (y (fig5Path 1) + y (fig5Path 3)) ≤ 1 - 1 / M := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left h7 h1m
  have hsum : y (fig5Path 0) + y (fig5Path 1) + y (fig5Path 2) + y (fig5Path 3) +
      y (fig5Path 4) ≤ 2 - 1 / M := by linarith
  have hcomb : worstCaseRateObj (fig5WorstNetM M hM) 1 y * (2 * M + 1) ≤
      (2 * M) * (2 - 1 / M) := by nlinarith
  have hrhs : (2 * M) * (2 - 1 / M) = 4 * M - 2 := by field_simp; ring
  rw [hrhs] at hcomb
  exact (le_div_iff₀ h2M1pos).2 hcomb

/-- Exact closed form for the optimal worst-case packet rate of `fig5WorstNetM M`. -/
theorem optimalWorstCaseRate_fig5WorstNetM {M : ℝ} (hM : 2 ≤ M) :
    optimalWorstCaseRate (fig5WorstNetM M hM) 1 = (4 * M - 2) / (2 * M + 1) := by
  obtain ⟨hopt, hval⟩ := isOptimalWorstCaseRate_fig5WorstOptSchedM hM
  rw [← worstCaseRateObj_eq_optimalWorstCaseRate hopt, hval]

/-- Every edge-disjoint feasible schedule on `fig5WorstNetM M` has worst-case rate at most `1`. -/
theorem worstCaseRateObj_fig5WorstNetM_le_one_of_edgeDisjoint {M : ℝ} (hM : 2 ≤ M)
    {y : SimplePath fig5Q → ℝ} (hy : IsFeasibleSchedule (fig5WorstNetM M hM) y)
    (hed : IsEdgeDisjointSchedule y) :
    worstCaseRateObj (fig5WorstNetM M hM) 1 y ≤ 1 := by
  have hle := worstCaseRateObj_le (G := fig5WorstNetM M hM) (k := 1) (x := y)
    (a := {⟨0, 9, .e09⟩}) (Finset.card_singleton _)
  rw [fig5WorstNetM, unblockedRate_fig5Net_e09] at hle
  exact hle.trans (edgeDisjoint_fig5_sum_le_one hy hed)

/-- The edge-disjoint schedule `p_4 ↦ 1, p_5 ↦ 1 - 1/M` is feasible, edge-disjoint, and attains
the sharp worst-case rate `1` on `fig5WorstNetM M`. -/
theorem worstCaseRateObj_fig5WorstEdgeDisjointSchedM {M : ℝ} (hM : 2 ≤ M) :
    IsFeasibleSchedule (fig5WorstNetM M hM) (fig5WorstEdgeDisjointSchedM M) ∧
    IsEdgeDisjointSchedule (fig5WorstEdgeDisjointSchedM M) ∧
    worstCaseRateObj (fig5WorstNetM M hM) 1 (fig5WorstEdgeDisjointSchedM M) = 1 := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  have hfeas : IsFeasibleSchedule (fig5WorstNetM M hM) (fig5WorstEdgeDisjointSchedM M) := by
    rw [fig5WorstNetM, isFeasibleSchedule_fig5Net_iff]
    refine ⟨fun p ↦ ?_, ?_, ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := fig5Path_surjective p
      fin_cases k
      · simp [fig5WorstEdgeDisjointSchedM]
      · simp [fig5WorstEdgeDisjointSchedM]
      · simp [fig5WorstEdgeDisjointSchedM]
      · simp [fig5WorstEdgeDisjointSchedM]
      · simpa [fig5WorstEdgeDisjointSchedM] using
          (sub_nonneg.2 ((div_le_one hMpos).2 (by linarith : (1 : ℝ) ≤ M)))
    · rw [fig5WorstEdgeDisjointSchedM_0, fig5WorstEdgeDisjointSchedM_1,
        fig5WorstEdgeDisjointSchedM_2, fig5WorstEdgeDisjointSchedM_3,
        fig5WorstEdgeDisjointSchedM_4]
      linarith
    · rw [fig5WorstEdgeDisjointSchedM_0, fig5WorstEdgeDisjointSchedM_1,
        fig5WorstEdgeDisjointSchedM_2, fig5WorstEdgeDisjointSchedM_3,
        fig5WorstEdgeDisjointSchedM_4]
      linarith
    · rw [fig5WorstEdgeDisjointSchedM_1, fig5WorstEdgeDisjointSchedM_3]; norm_num
  have hed : IsEdgeDisjointSchedule (fig5WorstEdgeDisjointSchedM M) := by
    rw [isEdgeDisjointSchedule_iff]
    intro p q hp hq hpq
    obtain ⟨i, rfl⟩ := fig5Path_surjective p
    obtain ⟨j, rfl⟩ := fig5Path_surjective q
    fin_cases i <;> fin_cases j <;> simp [fig5WorstEdgeDisjointSchedM] at hp hq
    · exact absurd rfl hpq
    · rw [fig5Path_arrows, fig5Path_arrows, fig5Walk_arrows, fig5Walk_arrows]
      intro a ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hb
    · rw [fig5Path_arrows, fig5Path_arrows, fig5Walk_arrows, fig5Walk_arrows]
      intro a ha hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp at hb
    · exact absurd rfl hpq
  have hmul : (1 - 1 / M) * (2 * M) = 2 * M - 2 := by field_simp
  have hval : worstCaseRateObj (fig5WorstNetM M hM) 1 (fig5WorstEdgeDisjointSchedM M) = 1 := by
    apply le_antisymm
    · exact worstCaseRateObj_fig5WorstNetM_le_one_of_edgeDisjoint hM hfeas hed
    · exact le_worstCaseRateObj_fig5Net
        (fig5WorstEdgeDisjointSchedM_0 M) (fig5WorstEdgeDisjointSchedM_1 M)
        (by rw [fig5WorstEdgeDisjointSchedM_2])
        (by rw [fig5WorstEdgeDisjointSchedM_3]; exact zero_le_one)
        (by rw [fig5WorstEdgeDisjointSchedM_4, hmul]; linarith)
        (by rw [fig5WorstEdgeDisjointSchedM_2, fig5WorstEdgeDisjointSchedM_3]; norm_num)
        (by rw [fig5WorstEdgeDisjointSchedM_4, hmul]; linarith)
  exact ⟨hfeas, hed, hval⟩

private theorem fig5WorstOptSched_eq : fig5WorstOptSched = fig5WorstOptSchedM 2 := by
  ext p
  obtain ⟨k, rfl⟩ := fig5Path_surjective p
  fin_cases k <;> simp [fig5WorstOptSched, fig5WorstOptSchedM] <;> norm_num

/-- `fig5WorstOptSched` is feasible on `fig5WorstNet`. -/
theorem isFeasibleSchedule_fig5WorstOptSched :
    IsFeasibleSchedule fig5WorstNet fig5WorstOptSched := by
  rw [fig5WorstOptSched_eq, fig5WorstNet]
  exact (isOptimalWorstCaseRate_fig5WorstOptSchedM le_rfl).1.1

/-- `fig5WorstOptSched` activates overlapping paths (`p_3` and `p_4` share links). -/
theorem not_isEdgeDisjointSchedule_fig5WorstOptSched :
    ¬ IsEdgeDisjointSchedule fig5WorstOptSched := by
  rw [isEdgeDisjointSchedule_iff]
  intro h
  have hdisj := h (fig5Path 2) (fig5Path 3)
    (by rw [fig5WorstOptSched_2]; norm_num) (by rw [fig5WorstOptSched_3]; norm_num)
    (fun heq ↦ by have := fig5Path_injective heq; exact absurd this (by decide))
  exact fig5_share_e23 2 3 (by decide) (by decide) hdisj

/-- `fig5WorstOptSched` achieves worst-case packet rate `6 / 5` (`1.2`) under `k = 1`. -/
theorem worstCaseRateObj_fig5WorstOptSched :
    worstCaseRateObj fig5WorstNet 1 fig5WorstOptSched = 6 / 5 := by
  rw [fig5WorstOptSched_eq, fig5WorstNet, (isOptimalWorstCaseRate_fig5WorstOptSchedM le_rfl).2]
  norm_num

/-- `fig5WorstOptSched` is optimal for the worst-case packet rate under `k = 1` on Fig. 5. -/
theorem isOptimalWorstCaseRate_fig5WorstOptSched :
    IsOptimalWorstCaseRate fig5WorstNet 1 fig5WorstOptSched := by
  rw [fig5WorstOptSched_eq, fig5WorstNet]
  exact (isOptimalWorstCaseRate_fig5WorstOptSchedM le_rfl).1

/-- The optimal worst-case packet rate of Fig. 5 under `k = 1` is `6 / 5` (`1.2`). -/
theorem optimalWorstCaseRate_fig5WorstNet : optimalWorstCaseRate fig5WorstNet 1 = 6 / 5 := by
  rw [← worstCaseRateObj_eq_optimalWorstCaseRate isOptimalWorstCaseRate_fig5WorstOptSched,
    worstCaseRateObj_fig5WorstOptSched]

/-- Every edge-disjoint feasible schedule on `fig5WorstNet` achieves worst-case rate at most `1`. -/
theorem worstCaseRateObj_fig5WorstNet_le_one_of_edgeDisjoint {y : SimplePath fig5Q → ℝ}
    (hy : IsFeasibleSchedule fig5WorstNet y) (hed : IsEdgeDisjointSchedule y) :
    worstCaseRateObj fig5WorstNet 1 y ≤ 1 :=
  worstCaseRateObj_fig5WorstNetM_le_one_of_edgeDisjoint le_rfl hy hed

/-- Theorem 1 `(P2)` (worst-case): on the unequal-capacity network of Fig. 5 (`k = 1`), an
overlapping schedule attains the optimal worst-case rate (`6/5`), strictly beating every
edge-disjoint feasible schedule (`≤ 1`). -/
theorem theorem1_P2_worstCase :
    ∃ x : SimplePath fig5Q → ℝ,
      IsOptimalWorstCaseRate fig5WorstNet 1 x ∧
      ¬ IsEdgeDisjointSchedule x ∧
      ∀ y, IsFeasibleSchedule fig5WorstNet y → IsEdgeDisjointSchedule y →
        worstCaseRateObj fig5WorstNet 1 y < worstCaseRateObj fig5WorstNet 1 x := by
  refine ⟨fig5WorstOptSched, isOptimalWorstCaseRate_fig5WorstOptSched,
    not_isEdgeDisjointSchedule_fig5WorstOptSched, fun y hy hed ↦ ?_⟩
  rw [worstCaseRateObj_fig5WorstOptSched]
  linarith [worstCaseRateObj_fig5WorstNet_le_one_of_edgeDisjoint hy hed]

/-- Remark 6 (worst-case gap): on `fig5WorstNetM M`, the gap between the optimal worst-case rate
and every edge-disjoint feasible schedule is at least `1 - 2 / M`. -/
theorem remark6_worstCase_gap {M : ℝ} (hM : 2 ≤ M) {y : SimplePath fig5Q → ℝ}
    (hy : IsFeasibleSchedule (fig5WorstNetM M hM) y) (hed : IsEdgeDisjointSchedule y) :
    1 - 2 / M ≤ optimalWorstCaseRate (fig5WorstNetM M hM) 1 -
      worstCaseRateObj (fig5WorstNetM M hM) 1 y := by
  have hopt_ge : 2 - 2 / M ≤ optimalWorstCaseRate (fig5WorstNetM M hM) 1 := by
    rw [← worstCaseRateObj_fig5WorstSchedM hM]
    obtain ⟨hopt, _⟩ := isOptimalWorstCaseRate_fig5WorstOptSchedM hM
    rw [← worstCaseRateObj_eq_optimalWorstCaseRate hopt]
    exact hopt.2 _ (isFeasibleSchedule_fig5WorstSchedM hM)
  linarith [worstCaseRateObj_fig5WorstNetM_le_one_of_edgeDisjoint hM hy hed]

/-- Remark 6 (worst-case limit): as `M → ∞`, the optimal worst-case rate of `fig5WorstNetM M`
converges to `2`. -/
theorem remark6_worstCase_tendsto_two :
    Tendsto
      (fun M : ℝ ↦ optimalWorstCaseRate (fig5WorstNetM (max M 2) (le_max_right M 2)) 1)
      atTop (nhds 2) := by
  have hinv : Tendsto (fun M : ℝ ↦ (2 * M + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right atTop 1
        (Filter.tendsto_id.const_mul_atTop (by norm_num)))
  have hlim : Tendsto (fun M : ℝ ↦ (2 : ℝ) - 4 * (2 * M + 1)⁻¹) atTop (nhds 2) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.const_mul 4)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with M hM
  rw [optimalWorstCaseRate_fig5WorstNetM (le_max_right M 2), max_eq_left hM]
  have hne : 2 * M + 1 ≠ 0 := by linarith
  field_simp; ring

/-- Remark 6 (worst-case edge-disjoint limit): on `fig5WorstNetM M`, the optimal edge-disjoint
worst-case rate is constantly `1`, converging to `1` as `M → ∞`. -/
theorem remark6_worstCase_edgeDisjoint_tendsto_one :
    Tendsto
      (fun M : ℝ ↦ worstCaseRateObj (fig5WorstNetM (max M 2) (le_max_right M 2)) 1
        (fig5WorstEdgeDisjointSchedM (max M 2)))
      atTop (nhds 1) := by
  have heq : (fun M : ℝ ↦ worstCaseRateObj (fig5WorstNetM (max M 2) (le_max_right M 2)) 1
      (fig5WorstEdgeDisjointSchedM (max M 2))) = fun _ ↦ (1 : ℝ) := by
    ext M
    exact (worstCaseRateObj_fig5WorstEdgeDisjointSchedM (le_max_right M 2)).2.2
  rw [heq]
  exact tendsto_const_nhds

/-! ### Theorem 1 (P2) and Remark 6: Average-case scenario -/

/-- Theorem 1 `(P2)` average-case network on Fig. 5: links on `p_4 \ {7→8}` have capacity `2`,
all other links (including `p_5`) have capacity `1`, blockage probability is `1/5` on `p_1..p_4`
and `1/3` on `p_5`. -/
noncomputable def fig5AvgNet : FD121Network fig5Q :=
  fig5Net 2 1 (1 / 5) (1 / 3) (by norm_num) zero_lt_one (by norm_num) (by norm_num)

/-- Theorem 1 `(P2)` optimal average-case schedule on Fig. 5 (`p_2, p_3, p_4 ↦ 1/2`, others `0`). -/
noncomputable def fig5AvgOptSched : SimplePath fig5Q → ℝ :=
  fun p ↦ match (fig5SimplePathEquiv p).val with
    | 1 | 2 | 3 => 1 / 2
    | _ => 0

private theorem fig5AvgOptSched_0 : fig5AvgOptSched (fig5Path 0) = 0 := by
  simp [fig5AvgOptSched]
private theorem fig5AvgOptSched_1 : fig5AvgOptSched (fig5Path 1) = 1 / 2 := by
  simp [fig5AvgOptSched]
private theorem fig5AvgOptSched_2 : fig5AvgOptSched (fig5Path 2) = 1 / 2 := by
  simp [fig5AvgOptSched]
private theorem fig5AvgOptSched_3 : fig5AvgOptSched (fig5Path 3) = 1 / 2 := by
  simp [fig5AvgOptSched]
private theorem fig5AvgOptSched_4 : fig5AvgOptSched (fig5Path 4) = 0 := by
  simp [fig5AvgOptSched]

/-- `fig5AvgOptSched` is feasible on `fig5AvgNet`. -/
theorem isFeasibleSchedule_fig5AvgOptSched :
    IsFeasibleSchedule fig5AvgNet fig5AvgOptSched := by
  rw [fig5AvgNet, isFeasibleSchedule_fig5Net_iff]
  refine ⟨fun p ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := fig5Path_surjective p
    fin_cases k <;> simp [fig5AvgOptSched]
  · rw [fig5AvgOptSched_0, fig5AvgOptSched_1, fig5AvgOptSched_2, fig5AvgOptSched_3,
      fig5AvgOptSched_4]
    norm_num
  · rw [fig5AvgOptSched_0, fig5AvgOptSched_1, fig5AvgOptSched_2, fig5AvgOptSched_3,
      fig5AvgOptSched_4]
    norm_num
  · rw [fig5AvgOptSched_1, fig5AvgOptSched_3]; norm_num

/-- `fig5AvgOptSched` activates overlapping paths (`p_2, p_3, p_4` share edge `2→3`). -/
theorem not_isEdgeDisjointSchedule_fig5AvgOptSched :
    ¬ IsEdgeDisjointSchedule fig5AvgOptSched := by
  rw [isEdgeDisjointSchedule_iff]
  intro h
  have hdisj := h (fig5Path 1) (fig5Path 2)
    (by rw [fig5AvgOptSched_1]; norm_num) (by rw [fig5AvgOptSched_2]; norm_num)
    (fun heq ↦ by have := fig5Path_injective heq; exact absurd this (by decide))
  exact fig5_share_e23 1 2 (by decide) (by decide) hdisj

private theorem avgRateObj_fig5Net {M c5 q14 q5 : ℝ} {hM : 1 ≤ M} {hc5 : 0 < c5}
    {hq14 : 0 ≤ q14 ∧ q14 ≤ 1} {hq5 : 0 ≤ q5 ∧ q5 ≤ 1} (x : SimplePath fig5Q → ℝ) :
    avgRateObj (fig5Net M c5 q14 q5 hM hc5 hq14 hq5) x =
      (x (fig5Path 0) + x (fig5Path 1) + x (fig5Path 2) + x (fig5Path 3)) * (1 - q14) ^ 6 +
        x (fig5Path 4) * c5 * (1 - q5) ^ 5 := by
  rw [avgRateObj_def, sum_fig5SimplePath]
  simp only [pathCap_fig5Net, pathSuccessProb_fig5Net]
  norm_num
  ring

/-- `fig5AvgOptSched` achieves exact average packet rate `6144 / 15625` (`= 0.393216`). -/
theorem avgRateObj_fig5AvgOptSched :
    avgRateObj fig5AvgNet fig5AvgOptSched = 6144 / 15625 := by
  rw [fig5AvgNet, avgRateObj_fig5Net, fig5AvgOptSched_0, fig5AvgOptSched_1, fig5AvgOptSched_2,
    fig5AvgOptSched_3, fig5AvgOptSched_4]
  norm_num

/-- `fig5AvgOptSched` is optimal for the average packet rate on `fig5AvgNet`. -/
theorem isOptimalAvgRate_fig5AvgOptSched :
    IsOptimalAvgRate fig5AvgNet fig5AvgOptSched := by
  refine ⟨isFeasibleSchedule_fig5AvgOptSched, fun y hy ↦ ?_⟩
  rw [avgRateObj_fig5AvgOptSched, fig5AvgNet, avgRateObj_fig5Net]
  rw [fig5AvgNet, isFeasibleSchedule_fig5Net_iff] at hy
  rcases hy with ⟨hnn, _, h13, h7⟩
  have hy4 : 0 ≤ y (fig5Path 4) := hnn (fig5Path 4)
  have hsum : y (fig5Path 0) + y (fig5Path 1) + y (fig5Path 2) + y (fig5Path 3) +
      y (fig5Path 4) ≤ 3 / 2 := by linarith
  nlinarith

/-- The optimal average packet rate on `fig5AvgNet` is `6144 / 15625` (`= 0.393216`). -/
theorem optimalAvgRate_fig5AvgNet : optimalAvgRate fig5AvgNet = 6144 / 15625 := by
  rw [← avgRateObj_eq_optimalAvgRate isOptimalAvgRate_fig5AvgOptSched, avgRateObj_fig5AvgOptSched]

/-- Every edge-disjoint feasible schedule on `fig5AvgNet` achieves average rate at most
`(4/5)^6 + (1/2) * (2/3)^5 = 1245328 / 3796875 < 6144 / 15625`. -/
theorem avgRateObj_fig5AvgNet_le_of_edgeDisjoint {y : SimplePath fig5Q → ℝ}
    (hy : IsFeasibleSchedule fig5AvgNet y) (hed : IsEdgeDisjointSchedule y) :
    avgRateObj fig5AvgNet y ≤ 1245328 / 3796875 := by
  rw [fig5AvgNet, avgRateObj_fig5Net]
  rw [fig5AvgNet, isFeasibleSchedule_fig5Net_iff] at hy
  rcases hy with ⟨hnn, h0, h13, h7⟩
  have hy0 : 0 ≤ y (fig5Path 0) := hnn _; have hy1 : 0 ≤ y (fig5Path 1) := hnn _
  have hy2 : 0 ≤ y (fig5Path 2) := hnn _; have hy3 : 0 ≤ y (fig5Path 3) := hnn _
  have hy4 : 0 ≤ y (fig5Path 4) := hnn _
  rcases fig5_edgeDisjoint_cases hnn hed with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · linarith
  · linarith
  · linarith
  · linarith

/-- Theorem 1 `(P2)` (average-case): on the unequal-capacity network of Fig. 5, an overlapping
schedule attains the optimal average rate (`6144/15625`), strictly beating every edge-disjoint
feasible schedule (`≤ 1245328/3796875`). -/
theorem theorem1_P2_avgCase :
    ∃ x : SimplePath fig5Q → ℝ,
      IsOptimalAvgRate fig5AvgNet x ∧
      ¬ IsEdgeDisjointSchedule x ∧
      ∀ y, IsFeasibleSchedule fig5AvgNet y → IsEdgeDisjointSchedule y →
        avgRateObj fig5AvgNet y < avgRateObj fig5AvgNet x := by
  refine ⟨fig5AvgOptSched, isOptimalAvgRate_fig5AvgOptSched,
    not_isEdgeDisjointSchedule_fig5AvgOptSched, fun y hy hed ↦ ?_⟩
  rw [avgRateObj_fig5AvgOptSched]
  linarith [avgRateObj_fig5AvgNet_le_of_edgeDisjoint hy hed]

/-- Remark 6 average-case parametric family on Fig. 5: links on `p_4 \ {7→8}` have capacity
`M ≥ 2`, all other links have capacity `1`, blockage probability is `q ∈ [0, 1]` on `p_1..p_4`
and `1 - q` on `p_5`. -/
noncomputable def fig5AvgNetParam (M q : ℝ) (hM : 2 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    FD121Network fig5Q :=
  fig5Net M 1 q (1 - q) (by linarith) zero_lt_one ⟨hq0, hq1⟩ ⟨by linarith, by linarith⟩

/-- Overlapping schedule `(0, 0, 1 - 1/M, 1, 0)` for Remark 6 (average-case). -/
noncomputable def fig5AvgSchedM (M : ℝ) : SimplePath fig5Q → ℝ :=
  fun p ↦ match (fig5SimplePathEquiv p).val with
    | 2 => 1 - 1 / M
    | 3 => 1
    | _ => 0

private theorem fig5AvgSchedM_0 (M : ℝ) : fig5AvgSchedM M (fig5Path 0) = 0 := by
  simp [fig5AvgSchedM]
private theorem fig5AvgSchedM_1 (M : ℝ) : fig5AvgSchedM M (fig5Path 1) = 0 := by
  simp [fig5AvgSchedM]
private theorem fig5AvgSchedM_2 (M : ℝ) : fig5AvgSchedM M (fig5Path 2) = 1 - 1 / M := by
  simp [fig5AvgSchedM]
private theorem fig5AvgSchedM_3 (M : ℝ) : fig5AvgSchedM M (fig5Path 3) = 1 := by
  simp [fig5AvgSchedM]
private theorem fig5AvgSchedM_4 (M : ℝ) : fig5AvgSchedM M (fig5Path 4) = 0 := by
  simp [fig5AvgSchedM]

/-- Edge-disjoint schedule activating only `p_4` with time `1` for Remark 6 (average-case). -/
noncomputable def fig5AvgEdgeDisjointSched : SimplePath fig5Q → ℝ :=
  fun p ↦ if fig5SimplePathEquiv p = 3 then 1 else 0

/-- Feasibility of `fig5AvgSchedM M` on `fig5AvgNetParam M q`. -/
theorem isFeasibleSchedule_fig5AvgSchedM {M q : ℝ} (hM : 2 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsFeasibleSchedule (fig5AvgNetParam M q hM hq0 hq1) (fig5AvgSchedM M) := by
  have hMpos : 0 < M := by linarith
  have hMne : M ≠ 0 := hMpos.ne'
  rw [fig5AvgNetParam, isFeasibleSchedule_fig5Net_iff]
  refine ⟨fun p ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := fig5Path_surjective p
    fin_cases k
    · simp [fig5AvgSchedM]
    · simp [fig5AvgSchedM]
    · simpa [fig5AvgSchedM] using (sub_nonneg.2 ((div_le_one hMpos).2 (by linarith : (1 : ℝ) ≤ M)))
    · simp [fig5AvgSchedM]
    · simp [fig5AvgSchedM]
  · rw [fig5AvgSchedM_0, fig5AvgSchedM_1, fig5AvgSchedM_2, fig5AvgSchedM_3, fig5AvgSchedM_4]
    have hdiff : 1 - (0 + 0 + (1 - 1 / M) * (1 / M) + 1 * (1 / M) + 0) =
        (M - 1) ^ 2 / M ^ 2 := by field_simp; ring
    have hnn : 0 ≤ (M - 1) ^ 2 / M ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  · rw [fig5AvgSchedM_0, fig5AvgSchedM_1, fig5AvgSchedM_2, fig5AvgSchedM_3, fig5AvgSchedM_4]
    linarith
  · rw [fig5AvgSchedM_1, fig5AvgSchedM_3]; norm_num

/-- `fig5AvgSchedM M` achieves average rate `(2 - 1 / M) * (1 - q) ^ 6`. -/
theorem avgRateObj_fig5AvgSchedM {M q : ℝ} (hM : 2 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    avgRateObj (fig5AvgNetParam M q hM hq0 hq1) (fig5AvgSchedM M) =
      (2 - 1 / M) * (1 - q) ^ 6 := by
  rw [fig5AvgNetParam, avgRateObj_fig5Net, fig5AvgSchedM_0, fig5AvgSchedM_1, fig5AvgSchedM_2,
    fig5AvgSchedM_3, fig5AvgSchedM_4]
  ring

/-- Every edge-disjoint feasible schedule on `fig5AvgNetParam M q` achieves average rate at most
`(1 - q) ^ 6 + q ^ 5` (and hence at most `1 + q ^ 5`). -/
theorem avgRateObj_fig5AvgNetParam_le_of_edgeDisjoint {M q : ℝ} (hM : 2 ≤ M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {y : SimplePath fig5Q → ℝ}
    (hy : IsFeasibleSchedule (fig5AvgNetParam M q hM hq0 hq1) y)
    (hed : IsEdgeDisjointSchedule y) :
    avgRateObj (fig5AvgNetParam M q hM hq0 hq1) y ≤ (1 - q) ^ 6 + q ^ 5 := by
  rw [fig5AvgNetParam, avgRateObj_fig5Net]
  have hsum : y (fig5Path 0) + y (fig5Path 1) + y (fig5Path 2) + y (fig5Path 3) ≤ 1 :=
    edgeDisjoint_fig5_sum_le_one hy hed
  rw [fig5AvgNetParam, isFeasibleSchedule_fig5Net_iff] at hy
  rcases hy with ⟨hnn, h0, _, _⟩
  have hMpos : 0 < M := by linarith
  have hinv : 0 ≤ 1 / M := div_nonneg zero_le_one hMpos.le
  have hy4_le : y (fig5Path 4) ≤ 1 := by
    have h0' := hnn (fig5Path 0); have h1' := hnn (fig5Path 1)
    have h2' := hnn (fig5Path 2); have h3' := hnn (fig5Path 3)
    nlinarith
  have h1q : 0 ≤ (1 - q) ^ 6 := pow_nonneg (by linarith) 6
  have hq5 : 0 ≤ q ^ 5 := pow_nonneg hq0 5
  have hsub : (1 - (1 - q)) ^ 5 = q ^ 5 := by ring
  rw [hsub]
  nlinarith

/-- Two-sided sandwich on `optimalAvgRate (fig5AvgNetParam M q)`:
`(2 - 1 / M) * (1 - q) ^ 6 ≤ optimalAvgRate ≤ 2 * (1 - q) ^ 6 + q ^ 5`. -/
theorem optimalAvgRate_fig5AvgNetParam_bounds {M q : ℝ} (hM : 2 ≤ M)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (2 - 1 / M) * (1 - q) ^ 6 ≤ optimalAvgRate (fig5AvgNetParam M q hM hq0 hq1) ∧
    optimalAvgRate (fig5AvgNetParam M q hM hq0 hq1) ≤ 2 * (1 - q) ^ 6 + q ^ 5 := by
  obtain ⟨x, hopt⟩ := exists_isOptimalAvgRate (fig5AvgNetParam M q hM hq0 hq1)
  rw [← avgRateObj_eq_optimalAvgRate hopt]
  constructor
  · rw [← avgRateObj_fig5AvgSchedM hM hq0 hq1]
    exact hopt.2 _ (isFeasibleSchedule_fig5AvgSchedM hM hq0 hq1)
  · rw [fig5AvgNetParam, avgRateObj_fig5Net]
    rcases (isFeasibleSchedule_fig5Net_iff x).1 hopt.1 with ⟨hnn, h0, h13, h7⟩
    have hMpos : 0 < M := by linarith
    have hinv : 0 ≤ 1 / M := div_nonneg zero_le_one hMpos.le
    have hsum14 : x (fig5Path 0) + x (fig5Path 1) + x (fig5Path 2) + x (fig5Path 3) ≤ 2 := by
      have h1' := hnn (fig5Path 1); have h3' := hnn (fig5Path 3); have h4' := hnn (fig5Path 4)
      nlinarith
    have hx4 : x (fig5Path 4) ≤ 1 := by
      have h0' := hnn (fig5Path 0); have h1' := hnn (fig5Path 1)
      have h2' := hnn (fig5Path 2); have h3' := hnn (fig5Path 3)
      nlinarith
    have h1q : 0 ≤ (1 - q) ^ 6 := pow_nonneg (by linarith) 6
    have hq5 : 0 ≤ q ^ 5 := pow_nonneg hq0 5
    have hsub : (1 - (1 - q)) ^ 5 = q ^ 5 := by ring
    rw [hsub]
    nlinarith

/-- `fig5AvgEdgeDisjointSched` is feasible, edge-disjoint, and achieves average rate
`(1 - q) ^ 6` on `fig5AvgNetParam M q`. -/
theorem avgRateObj_fig5AvgEdgeDisjointSched {M q : ℝ} (hM : 2 ≤ M) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsFeasibleSchedule (fig5AvgNetParam M q hM hq0 hq1) fig5AvgEdgeDisjointSched ∧
    IsEdgeDisjointSchedule fig5AvgEdgeDisjointSched ∧
    avgRateObj (fig5AvgNetParam M q hM hq0 hq1) fig5AvgEdgeDisjointSched = (1 - q) ^ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fig5AvgNetParam, isFeasibleSchedule_fig5Net_iff]
    refine ⟨fun p ↦ by dsimp [fig5AvgEdgeDisjointSched]; split_ifs <;> norm_num, ?_, ?_, ?_⟩
    · simp only [fig5AvgEdgeDisjointSched, fig5SimplePathEquiv_fig5Path]
      norm_num; exact inv_le_one_of_one_le₀ (by linarith)
    · simp only [fig5AvgEdgeDisjointSched, fig5SimplePathEquiv_fig5Path]
      norm_num; exact inv_le_one_of_one_le₀ (by linarith)
    · simp only [fig5AvgEdgeDisjointSched, fig5SimplePathEquiv_fig5Path]; norm_num
  · rw [isEdgeDisjointSchedule_iff]
    intro p r hp hr hne
    obtain ⟨i, rfl⟩ := fig5Path_surjective p; obtain ⟨j, rfl⟩ := fig5Path_surjective r
    fin_cases i <;> fin_cases j <;> simp [fig5AvgEdgeDisjointSched] at hp hr
    exact absurd rfl hne
  · rw [fig5AvgNetParam, avgRateObj_fig5Net]
    simp only [fig5AvgEdgeDisjointSched, fig5SimplePathEquiv_fig5Path]; norm_num

/-- Remark 6 (average-case limit): along `q = 1 / M` as `M → ∞`, the optimal average packet rate
of `fig5AvgNetParam M (1/M)` converges to `2`, while the edge-disjoint upper bound
`(1 - 1/M)^6 + (1/M)^5` and attained edge-disjoint rate `avgRateObj ... fig5AvgEdgeDisjointSched`
both converge to `1`. -/
theorem remark6_avgCase_tendsto_two :
    Tendsto
      (fun M : ℝ ↦
        optimalAvgRate
          (fig5AvgNetParam (max M 2) (1 / max M 2) (le_max_right M 2)
            (div_nonneg zero_le_one (by linarith [le_max_right M 2]))
            ((div_le_one (by linarith [le_max_right M 2])).2 (by linarith [le_max_right M 2]))))
      atTop (nhds 2) ∧
    Tendsto (fun M : ℝ ↦ (1 - 1 / max M 2) ^ 6 + (1 / max M 2) ^ 5) atTop (nhds 1) ∧
    Tendsto
      (fun M : ℝ ↦
        avgRateObj
          (fig5AvgNetParam (max M 2) (1 / max M 2) (le_max_right M 2)
            (div_nonneg zero_le_one (by linarith [le_max_right M 2]))
            ((div_le_one (by linarith [le_max_right M 2])).2 (by linarith [le_max_right M 2])))
          fig5AvgEdgeDisjointSched)
      atTop (nhds 1) := by
  have hinv_id : Tendsto (fun M : ℝ ↦ 1 / M) atTop (nhds 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have hinv : Tendsto (fun M : ℝ ↦ 1 / max M 2) atTop (nhds 0) := by
    refine hinv_id.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with M hM
    rw [max_eq_left hM]
  have hpow6 : Tendsto (fun M : ℝ ↦ (1 - 1 / max M 2) ^ 6) atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).pow 6
  have hpow5 : Tendsto (fun M : ℝ ↦ (1 / max M 2) ^ 5) atTop (nhds 0) := by
    simpa using hinv.pow 5
  have hlow : Tendsto (fun M : ℝ ↦ (2 - 1 / max M 2) * (1 - 1 / max M 2) ^ 6)
      atTop (nhds 2) := by
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).sub hinv).mul hpow6
  have hhigh : Tendsto (fun M : ℝ ↦ 2 * (1 - 1 / max M 2) ^ 6 + (1 / max M 2) ^ 5)
      atTop (nhds 2) := by
    simpa using (hpow6.const_mul 2).add hpow5
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hhigh ?_ ?_, ?_, ?_⟩
  · intro M
    exact (optimalAvgRate_fig5AvgNetParam_bounds (le_max_right M 2)
      (div_nonneg zero_le_one (by linarith [le_max_right M 2]))
      ((div_le_one (by linarith [le_max_right M 2])).2 (by linarith [le_max_right M 2]))).1
  · intro M
    exact (optimalAvgRate_fig5AvgNetParam_bounds (le_max_right M 2)
      (div_nonneg zero_le_one (by linarith [le_max_right M 2]))
      ((div_le_one (by linarith [le_max_right M 2])).2 (by linarith [le_max_right M 2]))).2
  · simpa using hpow6.add hpow5
  · exact hpow6.congr fun M ↦ (avgRateObj_fig5AvgEdgeDisjointSched (le_max_right M 2)
      (div_nonneg zero_le_one (by linarith [le_max_right M 2]))
      ((div_le_one (by linarith [le_max_right M 2])).2 (by linarith [le_max_right M 2]))).2.2.symm

end Papers.arxiv_2211_09307
