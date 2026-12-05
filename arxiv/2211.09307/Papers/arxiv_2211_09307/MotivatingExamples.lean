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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2211_09307.Defs
public import Papers.arxiv_2211_09307.LPProperties
public import Papers.arxiv_2211_09307.ParallelTwoHop

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Motivating Examples and Trade-off Analysis for Gaussian FD 1-2-1 Networks

Formalizes Examples 1, 2, and 3, the Fig. 2b resilience-optimal packet rate trade-off curve,
and Remark 4 from `arXiv:2211.09307v1` (Sections II.A and III), building on the general $N$-relay
parallel two-hop infrastructure in `Papers.arxiv_2211_09307.ParallelTwoHop`, showing how LP P1
diverges from permanent-blockage optimization, how optimal worst-case schedules trade peak rate for
failure resilience, and how single-path schedules can achieve the optimal average packet rate
despite thousands of source-to-destination paths.

## Main declarations

- `Papers.arxiv_2211_09307.ex1Net`, `ex1ErasureNet`: Example 1 diamond-plus-tail network
  comparing the erasure-channel LP P1 solution (`4`, giving `4 / 3` under permanent blockage)
  with the permanent-blockage optimal average rate (`3`).
- `Papers.arxiv_2211_09307.ex2WorstNet`, `ex2AvgNet`, `ex2TradeoffSched`: Example 2
  five-relay parallel networks (worst-case rate `400 / 41 * c^2`, average rate `81 / 25 * c`)
  and the exact Fig. 2b trade-off curves for `c = 1` across `kStar ∈ 0..4` and `kStar ≥ 5`.
- `Papers.arxiv_2211_09307.rem4Net`, `equalCapParallelNet`: Remark 4 ten-path networks
  (top-3 optimal for `k = 1`, top-5 optimal for `k = 2`) and equal-capacity parallel networks
  (uniform `1 / N` schedule achieving `m * (N - k) / N`).
- `Papers.arxiv_2211_09307.Ex3Edge`, `ex3Net`, `ex3_card_simplePath`: Example 3 twelve-relay
  multigraph with `2705` simple paths whose optimal average packet rate `64 / 125` is achieved by
  a single three-hop path.

## Source correspondence

Compiled source `bare_jrnl_new_sample4.tex` (`arXiv:2211.09307v1`):
- `bare_jrnl_new_sample4.tex:191-201` (Example 1, Fig. 1 `path_selection_example.png`):
  `Ex1Edge`, `ex1Net`, `ex1ErasureNet`, `ex1SimplePathEquiv`, `ex1Erasure_optimalApproxCap`,
  `ex1_avgRate_erasureOpt`, `ex1_optimalAvgRate`.
- `bare_jrnl_new_sample4.tex:249-289` (Example 2, Fig. 2a `ex_motivating2.png`, Fig. 2b
  `tradeoff_worst2.png`): `ex2Q`, `ex2WorstNet`, `ex2Worst_optimalApproxCap`,
  `ex2WorstOptSched`, `ex2Worst_optimalWorstCaseRate`, `ex2TradeoffSched`,
  `ex2TradeoffSched_curve`, `ex2Tradeoff_optimalWorstCaseRate`, `ex2AvgNet`,
  `ex2Avg_lpP1_avgRate`, `ex2Avg_optimalAvgRate`.
- `bare_jrnl_new_sample4.tex:290-295` (Remark 4): `rem4Q`, `rem4Net`, `rem4Opt1Sched`,
  `rem4_k1_optimalWorstCaseRate`, `rem4_k1_top2_lt_opt`, `rem4Opt2Sched`,
  `rem4_k2_optimalWorstCaseRate`, `equalCapParallelNet`, `equalCapParallel_optimalWorstCaseRate`.
- `bare_jrnl_new_sample4.tex:313-325` (Example 3, Fig. 3 `linear_paths.png`): `Ex3Edge`,
  `ex3Net`, `ex3SimplePathEquiv`, `ex3_card_simplePath`, `ex3DirectPath`,
  `ex3_isOptimalAvgRate`, `ex3_optimalAvgRate`.

## Formalization Notes

None in this module (the decimal values `9.76` and `0.56` in Example 2 are two-decimal
roundings of `400 / 41` and `5 / 9`, verified via tight inequalities; see `README.md` under
`## Formalization Notes` for overall notes).
-/

public section

namespace Papers.arxiv_2211_09307

open scoped BigOperators Papers.arxiv_2211_09307
open TauCeti

/-! ### Example 1: Erasure channel vs. permanent blockage (`N = 3`) -/

/-- Arrow family for Example 1 (`N = 3`, Fig. 1): `0→1`, `0→2`, `1→3`, `2→3`, `3→4`. -/
inductive Ex1Edge : Fin 5 → Fin 5 → Type where
  /-- Link `0 → 1`. -/ | e01 : Ex1Edge 0 1
  /-- Link `0 → 2`. -/ | e02 : Ex1Edge 0 2
  /-- Link `1 → 3`. -/ | e13 : Ex1Edge 1 3
  /-- Link `2 → 3`. -/ | e23 : Ex1Edge 2 3
  /-- Link `3 → 4`. -/ | e34 : Ex1Edge 3 4

/-- Each vertex pair in `Ex1Edge` has at most one directed link. -/
scoped instance instSubsingletonEx1Edge (u v : Fin 5) : Subsingleton (Ex1Edge u v) where
  allEq a b := by cases a <;> cases b <;> rfl

/-- Finiteness of each edge set in `Ex1Edge`. -/
scoped instance instFiniteEx1Edge (u v : Fin 5) : Finite (Ex1Edge u v) := Finite.of_subsingleton

/-- First path `p₁ : 0 → 1 → 3 → 4` in Example 1. -/
@[expose] def ex1Path1 : SimplePath Ex1Edge where
  walk := (((ArrowWalk.nil (sourceNode 3)).cons .e01).cons .e13).cons
    (show Ex1Edge 3 (destNode 3) from .e34)
  isPath := arrowWalk_isPath_of_lt Fin.val (fun e ↦ by cases e <;> decide) _

/-- Second path `p₂ : 0 → 2 → 3 → 4` in Example 1. -/
@[expose] def ex1Path2 : SimplePath Ex1Edge where
  walk := (((ArrowWalk.nil (sourceNode 3)).cons .e02).cons .e23).cons
    (show Ex1Edge 3 (destNode 3) from .e34)
  isPath := arrowWalk_isPath_of_lt Fin.val (fun e ↦ by cases e <;> decide) _

@[simp] private theorem ex1Path1_arrows :
    ex1Path1.walk.arrows = [⟨0, 1, .e01⟩, ⟨1, 3, .e13⟩, ⟨3, 4, .e34⟩] := by
  simp [ex1Path1, sourceNode_def, destNode_def]

@[simp] private theorem ex1Path2_arrows :
    ex1Path2.walk.arrows = [⟨0, 2, .e02⟩, ⟨2, 3, .e23⟩, ⟨3, 4, .e34⟩] := by
  simp [ex1Path2, sourceNode_def, destNode_def]

private theorem ex1Path1_vertices : ex1Path1.walk.vertices = [0, 1, 3, 4] := by
  simp [ex1Path1, sourceNode_def, destNode_def]

private theorem ex1Path2_vertices : ex1Path2.walk.vertices = [0, 2, 3, 4] := by
  simp [ex1Path2, sourceNode_def, destNode_def]

private theorem ex1_walk_spec {v : Fin 5} (w : ArrowWalk Ex1Edge (sourceNode 3) v) :
    (v = 0 → w.vertices = [0]) ∧ (v = 1 → w.vertices = [0, 1]) ∧
    (v = 2 → w.vertices = [0, 2]) ∧
    (v = 3 → w.vertices = [0, 1, 3] ∨ w.vertices = [0, 2, 3]) ∧
    (v = 4 → w.vertices = [0, 1, 3, 4] ∨ w.vertices = [0, 2, 3, 4]) := by
  induction w with
  | nil => refine ⟨fun _ ↦ rfl, ?_, ?_, ?_, ?_⟩ <;> exact fun h ↦ absurd h (by decide)
  | cons p e ih => cases e with
    | e01 =>
      refine ⟨?_, fun _ ↦ by rw [ArrowWalk.vertices_cons, ih.1 rfl]; rfl, ?_, ?_, ?_⟩ <;>
        exact fun h ↦ absurd h (by decide)
    | e02 =>
      refine ⟨?_, ?_, fun _ ↦ by rw [ArrowWalk.vertices_cons, ih.1 rfl]; rfl, ?_, ?_⟩ <;>
        exact fun h ↦ absurd h (by decide)
    | e13 =>
      refine ⟨?_, ?_, ?_, fun _ ↦ .inl (by rw [ArrowWalk.vertices_cons, ih.2.1 rfl]; rfl), ?_⟩ <;>
        exact fun h ↦ absurd h (by decide)
    | e23 =>
      refine ⟨?_, ?_, ?_, fun _ ↦ .inr (by rw [ArrowWalk.vertices_cons, ih.2.2.1 rfl]; rfl),
        ?_⟩ <;> exact fun h ↦ absurd h (by decide)
    | e34 =>
      refine ⟨?_, ?_, ?_, ?_, fun _ ↦ ?_⟩ <;> try exact fun h ↦ absurd h (by decide)
      rcases ih.2.2.2.1 rfl with h | h
      · exact .inl (by rw [ArrowWalk.vertices_cons, h]; rfl)
      · exact .inr (by rw [ArrowWalk.vertices_cons, h]; rfl)

private theorem ex1SimplePath_cases (p : SimplePath Ex1Edge) : p = ex1Path1 ∨ p = ex1Path2 := by
  rcases (ex1_walk_spec p.walk).2.2.2.2 rfl with h | h
  · exact .inl (SimplePath.ext (ArrowWalk.vertices_injective (h.trans ex1Path1_vertices.symm)))
  · exact .inr (SimplePath.ext (ArrowWalk.vertices_injective (h.trans ex1Path2_vertices.symm)))

/-- Explicit equivalence `SimplePath Ex1Edge ≃ Fin 2` (`0 ↦ ex1Path1`, `1 ↦ ex1Path2`). -/
def ex1SimplePathEquiv : SimplePath Ex1Edge ≃ Fin 2 where
  toFun p := if p.walk.vertices = [0, 1, 3, 4] then 0 else 1
  invFun i := if i = 0 then ex1Path1 else ex1Path2
  left_inv p := by
    rcases ex1SimplePath_cases p with rfl | rfl <;> simp [ex1Path1_vertices, ex1Path2_vertices]
  right_inv i := by fin_cases i <;> simp [ex1Path1_vertices, ex1Path2_vertices]

/-- Constructive decidable equality on `SimplePath Ex1Edge`. -/
scoped instance instDecidableEqSimplePathEx1 : DecidableEq (SimplePath Ex1Edge) :=
  fun a b ↦ decidable_of_iff (ex1SimplePathEquiv a = ex1SimplePathEquiv b)
    ⟨fun h ↦ ex1SimplePathEquiv.injective h, congrArg _⟩

/-- The two simple paths of Example 1 are distinct. -/
theorem ex1Path1_ne_ex1Path2 : ex1Path1 ≠ ex1Path2 := by
  intro h; have := congrArg (fun p : SimplePath Ex1Edge ↦ p.walk.vertices) h
  simp [ex1Path1_vertices, ex1Path2_vertices] at this

/-- Example 1 network `ex1Net` (`ℓ_{1,0}=ℓ_{3,1}=3`, `ℓ_{2,0}=4`, `ℓ_{3,2}=12`, `ℓ_{4,3}=6`;
`p_{3,2}=2/3` and all other blockage probabilities `0`). -/
@[expose] noncomputable def ex1Net : FD121Network Ex1Edge where
  cap := fun {_ _} e ↦ match e with
    | .e01 => 3 | .e02 => 4 | .e13 => 3 | .e23 => 12 | .e34 => 6
  cap_pos := fun {_ _} e ↦ by cases e <;> norm_num
  blockProb := fun {_ _} e ↦ match e with | .e23 => 2 / 3 | _ => 0
  blockProb_nonneg := fun {_ _} e ↦ by cases e <;> norm_num
  blockProb_le_one := fun {_ _} e ↦ by cases e <;> norm_num

/-- Erasure-channel counterpart of Example 1 replacing link capacities `ℓ_e` by
`(1 - p_e) * ℓ_e` and setting blockage probabilities to `0`. -/
@[expose] noncomputable def ex1ErasureNet : FD121Network Ex1Edge where
  cap := fun {_ _} e ↦ (1 - ex1Net.blockProb e) * ex1Net.cap e
  cap_pos := fun {_ _} e ↦ by cases e <;> norm_num [ex1Net]
  blockProb := fun {_ _} _ ↦ 0
  blockProb_nonneg := fun {_ _} _ ↦ le_rfl
  blockProb_le_one := fun {_ _} _ ↦ zero_le_one

private theorem ex1_pathCap_eq (G : FD121Network Ex1Edge) (p : SimplePath Ex1Edge)
    {a0 : Edge Ex1Edge} (ha0 : a0 ∈ p.walk.arrows) {m : ℝ} (hm : G.cap a0.2.2 = m)
    (hle : ∀ a ∈ p.walk.arrows, m ≤ G.cap a.2.2) : pathCap G p = m :=
  le_antisymm (hm ▸ pathCap_le_cap G p ha0) ((le_pathCap_iff G p).2 hle)

/-- Path capacity of `p₁` in `ex1Net` is `3`. -/
@[simp] theorem ex1Net_pathCap_p1 : pathCap ex1Net ex1Path1 = 3 :=
  ex1_pathCap_eq ex1Net ex1Path1 (a0 := ⟨0, 1, .e01⟩) (by simp) (by norm_num [ex1Net])
    (fun a ha ↦ by
      simp only [ex1Path1_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num [ex1Net])

/-- Path capacity of `p₂` in `ex1Net` is `4`. -/
@[simp] theorem ex1Net_pathCap_p2 : pathCap ex1Net ex1Path2 = 4 :=
  ex1_pathCap_eq ex1Net ex1Path2 (a0 := ⟨0, 2, .e02⟩) (by simp) (by norm_num [ex1Net])
    (fun a ha ↦ by
      simp only [ex1Path2_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num [ex1Net])

/-- Path success probability of `p₁` in `ex1Net` is `1`. -/
@[simp] theorem ex1Net_pathSuccessProb_p1 : pathSuccessProb ex1Net ex1Path1 = 1 := by
  rw [pathSuccessProb_def]; simp [ex1Net]

/-- Path success probability of `p₂` in `ex1Net` is `1 / 3`. -/
@[simp] theorem ex1Net_pathSuccessProb_p2 : pathSuccessProb ex1Net ex1Path2 = 1 / 3 := by
  rw [pathSuccessProb_def]; norm_num [ex1Net]

/-- Path capacity of `p₁` in `ex1ErasureNet` is `3`. -/
@[simp] theorem ex1ErasureNet_pathCap_p1 : pathCap ex1ErasureNet ex1Path1 = 3 :=
  ex1_pathCap_eq ex1ErasureNet ex1Path1 (a0 := ⟨0, 1, .e01⟩) (by simp)
    (by norm_num [ex1ErasureNet, ex1Net]) (fun a ha ↦ by
      simp only [ex1Path1_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num [ex1ErasureNet, ex1Net])

/-- Path capacity of `p₂` in `ex1ErasureNet` is `4`. -/
@[simp] theorem ex1ErasureNet_pathCap_p2 : pathCap ex1ErasureNet ex1Path2 = 4 :=
  ex1_pathCap_eq ex1ErasureNet ex1Path2 (a0 := ⟨0, 2, .e02⟩) (by simp)
    (by norm_num [ex1ErasureNet, ex1Net]) (fun a ha ↦ by
      simp only [ex1Path2_arrows, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> norm_num [ex1ErasureNet, ex1Net])

private theorem ex1_sum_paths (f : SimplePath Ex1Edge → ℝ) :
    (∑ p : SimplePath Ex1Edge, f p) = f ex1Path1 + f ex1Path2 := by
  rw [Fintype.sum_equiv ex1SimplePathEquiv f (fun i ↦ f (ex1SimplePathEquiv.symm i)) fun _ ↦ by
    simp, Fin.sum_univ_two]
  rfl

private theorem ex1_isFeasible_of_sum_le_one (G : FD121Network Ex1Edge)
    (htx1 : txCoeff G (sourceNode 3) ex1Path1 = 1)
    (htx2 : txCoeff G (sourceNode 3) ex1Path2 = 1) (x : SimplePath Ex1Edge → ℝ) :
    IsFeasibleSchedule G x ↔ 0 ≤ x ex1Path1 ∧ 0 ≤ x ex1Path2 ∧ x ex1Path1 + x ex1Path2 ≤ 1 := by
  rw [isFeasibleSchedule_iff]; constructor
  · rintro ⟨hnn, htx, _⟩
    have h0 := htx (sourceNode 3) (sourceNode_ne_destNode 3)
    rw [ex1_sum_paths, htx1, htx2, mul_one, mul_one] at h0
    exact ⟨hnn ex1Path1, hnn ex1Path2, h0⟩
  · rintro ⟨hx1, hx2, hsum⟩
    refine ⟨fun p ↦ by rcases ex1SimplePath_cases p with rfl | rfl <;> assumption,
      fun i _ ↦ ?_, fun i _ ↦ ?_⟩
    · rw [ex1_sum_paths]; linarith [mul_le_of_le_one_right hx1 (txCoeff_le_one G i ex1Path1),
        mul_le_of_le_one_right hx2 (txCoeff_le_one G i ex1Path2)]
    · rw [ex1_sum_paths]; linarith [mul_le_of_le_one_right hx1 (rxCoeff_le_one G i ex1Path1),
        mul_le_of_le_one_right hx2 (rxCoeff_le_one G i ex1Path2)]

private theorem ex1Net_txCoeff_p1 : txCoeff ex1Net (sourceNode 3) ex1Path1 = 1 := by
  rw [sourceNode_def, txCoeff_eq_ratio_of_mem_arrows ex1Net ex1Path1 (i := 0) (j := 1) (e := .e01)
    (by simp), ex1Net_pathCap_p1]; norm_num [ex1Net]

private theorem ex1Net_txCoeff_p2 : txCoeff ex1Net (sourceNode 3) ex1Path2 = 1 := by
  rw [sourceNode_def, txCoeff_eq_ratio_of_mem_arrows ex1Net ex1Path2 (i := 0) (j := 2) (e := .e02)
    (by simp), ex1Net_pathCap_p2]; norm_num [ex1Net]

private theorem ex1ErasureNet_txCoeff_p1 : txCoeff ex1ErasureNet (sourceNode 3) ex1Path1 = 1 := by
  rw [sourceNode_def, txCoeff_eq_ratio_of_mem_arrows ex1ErasureNet ex1Path1 (i := 0) (j := 1)
    (e := .e01) (by simp), ex1ErasureNet_pathCap_p1]; norm_num [ex1ErasureNet, ex1Net]

private theorem ex1ErasureNet_txCoeff_p2 : txCoeff ex1ErasureNet (sourceNode 3) ex1Path2 = 1 := by
  rw [sourceNode_def, txCoeff_eq_ratio_of_mem_arrows ex1ErasureNet ex1Path2 (i := 0) (j := 2)
    (e := .e02) (by simp), ex1ErasureNet_pathCap_p2]; norm_num [ex1ErasureNet, ex1Net]

/-- Under the erasure-channel replacement in Example 1, activating `p₂` alone is LP P1 optimal. -/
theorem ex1Erasure_isOptimalApproxCap :
    IsOptimalApproxCap ex1ErasureNet (Pi.single ex1Path2 1) := by
  have hiff := ex1_isFeasible_of_sum_le_one ex1ErasureNet ex1ErasureNet_txCoeff_p1
    ex1ErasureNet_txCoeff_p2
  refine ⟨(hiff _).2 (by simp [ex1Path1_ne_ex1Path2]), fun y hy ↦ ?_⟩
  have hy' := (hiff y).1 hy
  rw [approxCapObj_def, ex1_sum_paths, approxCapObj_def, ex1_sum_paths]
  simp only [Pi.single_apply, ex1Path1_ne_ex1Path2, ↓reduceIte, zero_mul, one_mul, zero_add,
    ex1ErasureNet_pathCap_p1, ex1ErasureNet_pathCap_p2]
  linarith

/-- Optimal approximate capacity of `ex1ErasureNet` is `4`. -/
theorem ex1Erasure_optimalApproxCap : optimalApproxCap ex1ErasureNet = 4 := by
  rw [← approxCapObj_eq_optimalApproxCap ex1Erasure_isOptimalApproxCap, approxCapObj_def,
    ex1_sum_paths]
  simp [ex1Path1_ne_ex1Path2]

/-- Evaluating the erasure-channel optimal schedule `Pi.single ex1Path2 1` under permanent
blockage (`ex1Net`) yields average rate `4 / 3`. -/
theorem ex1_avgRate_erasureOpt : avgRateObj ex1Net (Pi.single ex1Path2 1) = 4 / 3 := by
  rw [avgRateObj_def, ex1_sum_paths]
  simp only [Pi.single_apply, ex1Path1_ne_ex1Path2, ↓reduceIte, zero_mul, one_mul, zero_add,
    ex1Net_pathCap_p2, ex1Net_pathSuccessProb_p2]
  norm_num

/-- Under permanent blockage (`ex1Net`), activating `p₁` alone achieves optimal average rate. -/
theorem ex1_isOptimalAvgRate : IsOptimalAvgRate ex1Net (Pi.single ex1Path1 1) := by
  have hiff := ex1_isFeasible_of_sum_le_one ex1Net ex1Net_txCoeff_p1 ex1Net_txCoeff_p2
  refine ⟨(hiff _).2 (by simp [ex1Path1_ne_ex1Path2.symm]), fun y hy ↦ ?_⟩
  have hy' := (hiff y).1 hy
  rw [avgRateObj_def, ex1_sum_paths, avgRateObj_def, ex1_sum_paths]
  simp only [Pi.single_apply, ex1Path1_ne_ex1Path2.symm, ↓reduceIte, one_mul, zero_mul, add_zero,
    ex1Net_pathCap_p1, ex1Net_pathCap_p2, ex1Net_pathSuccessProb_p1, ex1Net_pathSuccessProb_p2]
  linarith

/-- Optimal average packet rate of `ex1Net` is `3` (strictly greater than `4 / 3`). -/
theorem ex1_optimalAvgRate : optimalAvgRate ex1Net = 3 := by
  rw [← avgRateObj_eq_optimalAvgRate ex1_isOptimalAvgRate, avgRateObj_def, ex1_sum_paths]
  simp [ex1Path1_ne_ex1Path2.symm]

/-- In Example 1, `p₁` strictly outperforms `p₂` under the permanent blockage objective. -/
theorem ex1_avgRate_p1_gt_p2 :
    avgRateObj ex1Net (Pi.single ex1Path2 1) < avgRateObj ex1Net (Pi.single ex1Path1 1) := by
  rw [ex1_avgRate_erasureOpt, avgRateObj_eq_optimalAvgRate ex1_isOptimalAvgRate, ex1_optimalAvgRate]
  norm_num

/-! ### Example 2 and Fig. 2b Trade-off Curve (`N = 5`) -/

/-- Arrow family for Example 2 (`N = 5` parallel two-hop paths, Fig. 2a). -/
abbrev ex2Q : Fin 7 → Fin 7 → Type := ParallelTwoHopEdge 5

/-- Path `i : Fin 5` in Example 2 (`0 → i + 1 → 6`, indexed `0..4` for `p₁..p₅`). -/
@[expose] def ex2Path (i : Fin 5) : SimplePath ex2Q := parallelTwoHopPath i

/-- Worst-case Example 2 network with path capacities `(i + 1)^2 * c^2` (`c ≥ 1`) and zero
blockage probabilities. -/
@[expose] noncomputable def ex2WorstNet (c : ℝ) (hc : 1 ≤ c) : FD121Network ex2Q :=
  parallelTwoHopNet (fun i : Fin 5 ↦ ((i.val + 1 : ℝ) ^ 2) * c ^ 2)
    (fun _ ↦ by positivity) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

/-- Under LP P1 (`k = 0`), activating only `p₅` (`ex2Path 4`) is optimal for `ex2WorstNet`. -/
theorem ex2Worst_lpP1_optimal (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalApproxCap (ex2WorstNet c hc) (Pi.single (ex2Path 4) 1) := by
  have hlin := parallelTwoHop_linear_max_single (N := 5)
    (fun i : Fin 5 ↦ ((i.val + 1 : ℝ) ^ 2) * c ^ 2) 4 (by positivity)
    (fun i ↦ by fin_cases i <;> dsimp <;> norm_num <;> nlinarith [sq_nonneg c])
  rw [ex2WorstNet]; refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [parallelTwoHop_isFeasibleSchedule_iff]; exact hlin.1
  · rw [parallelTwoHop_isFeasibleSchedule_iff] at hy
    rw [parallelTwoHop_approxCapObj, parallelTwoHop_approxCapObj, ex2Path, hlin.2.1]
    exact hlin.2.2 y hy.1 hy.2

/-- Optimal approximate capacity of `ex2WorstNet c hc` is `25 * c^2`. -/
theorem ex2Worst_optimalApproxCap (c : ℝ) (hc : 1 ≤ c) :
    optimalApproxCap (ex2WorstNet c hc) = 25 * c ^ 2 := by
  rw [← approxCapObj_eq_optimalApproxCap (ex2Worst_lpP1_optimal c hc), ex2WorstNet,
    parallelTwoHop_approxCapObj, Fin.sum_univ_five]
  simp [ex2Path, parallelTwoHopPath_injective.eq_iff]; norm_num

/-- The LP P1 optimal schedule `Pi.single (ex2Path 4) 1` has `k = 1` worst-case rate `0`. -/
theorem ex2Worst_lpP1_worstCase_zero (c : ℝ) (hc : 1 ≤ c) :
    worstCaseRateObj (ex2WorstNet c hc) 1 (Pi.single (ex2Path 4) 1) = 0 := by
  let x : SimplePath ex2Q → ℝ := Pi.single (ex2Path 4) (1 : ℝ)
  have hle : worstCaseRateObj (ex2WorstNet c hc) 1 x ≤ 0 :=
    (parallelTwoHop_worstCaseRateObj_le_of_subset _ _ _ _ _ (Finset.card_singleton 4) x).trans_eq
      (by rw [Fin.sum_univ_five]; simp [x, ex2Path, parallelTwoHopPath_injective.eq_iff])
  refine le_antisymm hle (worstCaseRateObj_nonneg _ 1 fun p ↦ ?_)
  simp only [Pi.single_apply]; split_ifs <;> norm_num

/-- Optimal `k = 1` worst-case schedule for `ex2WorstNet`: `25/41` on `p₄` and `16/41` on `p₅`. -/
@[expose] noncomputable def ex2WorstOptSched : SimplePath ex2Q → ℝ := fun p ↦
  let i := parallelTwoHopSimplePathEquiv 5 p
  if i = 3 then 25 / 41 else if i = 4 then 16 / 41 else 0

/-- `ex2WorstOptSched` is feasible for LP P1 on `ex2WorstNet c hc`. -/
theorem ex2WorstOptSched_feasible (c : ℝ) (hc : 1 ≤ c) :
    IsFeasibleSchedule (ex2WorstNet c hc) ex2WorstOptSched := by
  rw [ex2WorstNet, parallelTwoHop_isFeasibleSchedule_iff]
  refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_five]; dsimp [ex2WorstOptSched]; simp; norm_num⟩
  dsimp [ex2WorstOptSched]; rw [parallelTwoHopSimplePathEquiv_apply]; fin_cases i <;> norm_num

private theorem ex2Worst_sqOpt (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalWorstCaseRate (ex2WorstNet c hc) 1 ex2WorstOptSched ∧
      optimalWorstCaseRate (ex2WorstNet c hc) 1 = (400 / 41 : ℝ) * c ^ 2 := by
  let A : Finset (Fin 5) := {3, 4}
  have hH : (∑ j ∈ A, ((j.val + 1 : ℝ) ^ 2)⁻¹) = (41 / 400 : ℝ) := by
    dsimp [A]; rw [Finset.sum_pair (by decide)]; norm_num
  have hmain := sqParallel_isOptimal (N := 5) (k := 1) le_rfl (by linarith : 0 < c) A
    (by decide) hH
    (fun i hi ↦ by fin_cases i <;> first | (exfalso; apply hi; decide) | (dsimp [A]; norm_num))
    (fun i hi ↦ by fin_cases i <;> first | (exfalso; revert hi; decide) | (dsimp [A]; norm_num))
  dsimp only at hmain
  have hx_eq : (fun p : SimplePath ex2Q ↦
      let i := parallelTwoHopSimplePathEquiv 5 p
      if i ∈ A then ((i.val + 1 : ℝ) ^ 2)⁻¹ / (41 / 400 : ℝ) else 0) = ex2WorstOptSched := by
    ext p; generalize hi : parallelTwoHopSimplePathEquiv 5 p = i
    dsimp only [ex2WorstOptSched]; rw [hi]; fin_cases i <;> simp [A] <;> norm_num
  rw [hx_eq] at hmain
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  have hcard : A.card = 2 := by decide
  rw [hcard]; norm_num

/-- Optimal `k = 1` worst-case schedule achieves optimality on `ex2WorstNet c hc`. -/
theorem ex2Worst_isOptimalWorstCaseRate (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalWorstCaseRate (ex2WorstNet c hc) 1 ex2WorstOptSched := (ex2Worst_sqOpt c hc).1

/-- `ex2WorstOptSched` attains `(400 / 41) * c^2` under `worstCaseRateObj` for `k = 1`. -/
theorem ex2WorstOptSched_obj (c : ℝ) (hc : 1 ≤ c) :
    worstCaseRateObj (ex2WorstNet c hc) 1 ex2WorstOptSched = (400 / 41 : ℝ) * c ^ 2 :=
  (worstCaseRateObj_eq_optimalWorstCaseRate (ex2Worst_isOptimalWorstCaseRate c hc)).trans
    (ex2Worst_sqOpt c hc).2

/-- Optimal `k = 1` worst-case packet rate of `ex2WorstNet c hc` is `(400 / 41) * c^2`. -/
theorem ex2Worst_optimalWorstCaseRate (c : ℝ) (hc : 1 ≤ c) :
    optimalWorstCaseRate (ex2WorstNet c hc) 1 = (400 / 41 : ℝ) * c ^ 2 :=
  (ex2Worst_sqOpt c hc).2

/-- Tight decimal bracket `9.75 c^2 < 400 / 41 c^2 < 9.76 c^2` matching `9.76 c^2` in Example 2. -/
theorem ex2Worst_optimalWorstCaseRate_bounds (c : ℝ) (hc : 1 ≤ c) :
    (9.75 : ℝ) * c ^ 2 < optimalWorstCaseRate (ex2WorstNet c hc) 1 ∧
      optimalWorstCaseRate (ex2WorstNet c hc) 1 < (9.76 : ℝ) * c ^ 2 := by
  rw [ex2Worst_optimalWorstCaseRate c hc]; have hc2 : 0 < c ^ 2 := by positivity
  constructor <;> nlinarith

/-- Inverse-capacity sum `H_{k*} = ∑_{5 - (k* + 1) ≤ i < 5} (i + 1)^{-2}` for Fig. 2b. -/
@[expose] noncomputable def ex2InvCapSum (kStar : ℕ) : ℝ :=
  ∑ i : Fin 5, if 5 - (kStar + 1) ≤ i.val then ((i.val + 1 : ℝ) ^ 2)⁻¹ else 0

private theorem ex2InvCapSum_pos (kStar : ℕ) : 0 < ex2InvCapSum kStar := by
  rw [ex2InvCapSum]
  refine Finset.sum_pos' (fun i _ ↦ by split_ifs <;> positivity) ⟨4, Finset.mem_univ 4, ?_⟩
  rw [ite_eq_left (by omega)]; positivity

/-- Top-`(kStar + 1)` inverse-capacity schedule for the Fig. 2b trade-off curve (`c = 1`). -/
@[expose] noncomputable def ex2TradeoffSched (kStar : ℕ) : SimplePath ex2Q → ℝ := fun p ↦
  let i := parallelTwoHopSimplePathEquiv 5 p
  if 5 - (kStar + 1) ≤ i.val then ((i.val + 1 : ℝ) ^ 2)⁻¹ / ex2InvCapSum kStar else 0

private theorem ex2_filter_card (kStar : ℕ) (hk : kStar ≤ 4) :
    (Finset.univ.filter fun i : Fin 5 ↦ 5 - (kStar + 1) ≤ i.val).card = kStar + 1 := by
  interval_cases kStar <;> decide

/-- `ex2TradeoffSched kStar` is feasible on `ex2WorstNet 1 le_rfl` for all `kStar ≤ 4`. -/
theorem ex2TradeoffSched_feasible (kStar : ℕ) (_hk : kStar ≤ 4) :
    IsFeasibleSchedule (ex2WorstNet 1 le_rfl) (ex2TradeoffSched kStar) := by
  rw [ex2WorstNet, parallelTwoHop_isFeasibleSchedule_iff]
  have hH := ex2InvCapSum_pos kStar
  refine ⟨fun i ↦ ?_, ?_⟩
  · dsimp [ex2TradeoffSched]; rw [parallelTwoHopSimplePathEquiv_apply]
    split_ifs
    · exact div_nonneg (by positivity) hH.le
    · exact le_rfl
  · have hsum : (∑ i : Fin 5, ex2TradeoffSched kStar (parallelTwoHopPath i)) =
        ex2InvCapSum kStar / ex2InvCapSum kStar := by
      calc ∑ i : Fin 5, ex2TradeoffSched kStar (parallelTwoHopPath i)
          = ∑ i : Fin 5,
              (if 5 - (kStar + 1) ≤ i.val then ((i.val + 1 : ℝ) ^ 2)⁻¹ else 0) /
                ex2InvCapSum kStar := Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [ex2TradeoffSched]; rw [parallelTwoHopSimplePathEquiv_apply]
            split_ifs <;> simp
        _ = ex2InvCapSum kStar / ex2InvCapSum kStar := by rw [← Finset.sum_div, ex2InvCapSum]
    rw [hsum, div_self hH.ne']

/-- Exact Fig. 2b trade-off curve: for `kStar ≤ 4` and any `k : ℕ`, `ex2TradeoffSched kStar`
achieves `(kStar + 1 - k) / H_{kStar}` when `k ≤ kStar`, and `0` when `k > kStar`. -/
theorem ex2TradeoffSched_curve (kStar : ℕ) (hk : kStar ≤ 4) (k : ℕ) :
    worstCaseRateObj (ex2WorstNet 1 le_rfl) k (ex2TradeoffSched kStar) =
      if k ≤ kStar then (kStar + 1 - k : ℝ) / ex2InvCapSum kStar else 0 := by
  let A : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ 5 - (kStar + 1) ≤ i.val
  have hA_card : A.card = kStar + 1 := ex2_filter_card kStar hk
  have hH := ex2InvCapSum_pos kStar
  have hx_eq : ∀ i : Fin 5,
      ex2TradeoffSched kStar (parallelTwoHopPath i) * (((i.val + 1 : ℝ) ^ 2) * (1 : ℝ) ^ 2) =
        if i ∈ A then (ex2InvCapSum kStar)⁻¹ else 0 := fun i ↦ by
    dsimp only [ex2TradeoffSched]; rw [parallelTwoHopSimplePathEquiv_apply]
    by_cases hi : 5 - (kStar + 1) ≤ i.val
    · rw [ite_eq_left hi, ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)]
      field_simp [hH.ne']
    · have hiA : i ∉ A := fun h ↦ hi (Finset.mem_filter.1 h).2
      rw [ite_eq_right hi, ite_eq_right hiA, zero_mul]
  have hx_nn : ∀ p, 0 ≤ ex2TradeoffSched kStar p := fun p ↦ by
    rw [← (parallelTwoHopSimplePathEquiv 5).symm_apply_apply p,
      parallelTwoHopSimplePathEquiv_symm_apply]
    exact ((parallelTwoHop_isFeasibleSchedule_iff _ _ _ _ _ _).1
      (ex2TradeoffSched_feasible kStar hk)).1 _
  rw [ex2WorstNet, parallelTwoHop_worstCaseRateObj_of_uniform_subset _ _ _ _ _ A
    (inv_pos.2 hH).le (ex2TradeoffSched kStar) hx_eq hx_nn k, hA_card]
  by_cases hle : k ≤ kStar
  · rw [ite_eq_left (Nat.lt_succ_iff.2 hle), ite_eq_left hle, div_eq_mul_inv]; push_cast; ring
  · rw [ite_eq_right (fun h ↦ hle (Nat.lt_succ_iff.1 h)), ite_eq_right hle]

/-- `ex2TradeoffSched kStar` is optimal on `ex2WorstNet 1 le_rfl` for each `kStar ≤ 4`. -/
theorem ex2TradeoffSched_isOptimal (kStar : ℕ) (hk : kStar ≤ 4) :
    IsOptimalWorstCaseRate (ex2WorstNet 1 le_rfl) kStar (ex2TradeoffSched kStar) := by
  by_cases hk0 : kStar = 0
  · subst hk0
    have h0 : ex2TradeoffSched 0 = Pi.single (ex2Path 4) 1 := by
      ext p; generalize hi : parallelTwoHopSimplePathEquiv 5 p = i
      have hp : p = parallelTwoHopPath i := by
        rw [← hi, ← parallelTwoHopSimplePathEquiv_symm_apply, Equiv.symm_apply_apply]
      have hH0 : ex2InvCapSum 0 = 1 / 25 := by rw [ex2InvCapSum, Fin.sum_univ_five]; norm_num
      rw [hp]; dsimp only [ex2TradeoffSched, ex2Path]
      rw [parallelTwoHopSimplePathEquiv_apply, hH0]
      fin_cases i <;> simp [parallelTwoHopPath_injective.eq_iff]; norm_num
    rw [h0]
    refine ⟨(ex2Worst_lpP1_optimal 1 le_rfl).1, fun y hy ↦ ?_⟩
    rw [worstCaseRateObj_zero_eq_approxCapObj, worstCaseRateObj_zero_eq_approxCapObj]
    exact (ex2Worst_lpP1_optimal 1 le_rfl).2 y hy
  · have hk1 : 1 ≤ kStar := Nat.pos_of_ne_zero hk0
    let A : Finset (Fin 5) := Finset.univ.filter fun i : Fin 5 ↦ 5 - (kStar + 1) ≤ i.val
    have hA_card : A.card = kStar + 1 := ex2_filter_card kStar hk
    have hH_eq : (∑ j ∈ A, ((j.val + 1 : ℝ) ^ 2)⁻¹) = ex2InvCapSum kStar := by
      rw [ex2InvCapSum, Finset.sum_filter]
    have hmain := sqParallel_isOptimal (N := 5) hk1 zero_lt_one A (by rw [hA_card]; omega) hH_eq
      (fun i hi ↦ by
        rw [hA_card]; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        interval_cases kStar
        all_goals fin_cases i <;> first
          | exact absurd (by decide) hi | norm_num [ex2InvCapSum, Fin.sum_univ_five])
      (fun i hi ↦ by
        rw [hA_card]; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        interval_cases kStar
        all_goals fin_cases i <;> first
          | (exfalso; revert hi; decide) | norm_num [ex2InvCapSum, Fin.sum_univ_five])
    dsimp only at hmain
    have hx_eq : (fun p : SimplePath ex2Q ↦
        let i := parallelTwoHopSimplePathEquiv 5 p
        if i ∈ A then ((i.val + 1 : ℝ) ^ 2)⁻¹ / ex2InvCapSum kStar else 0) =
        ex2TradeoffSched kStar := by
      ext p; dsimp only [ex2TradeoffSched, A]; simp only [Finset.mem_filter, Finset.mem_univ,
        true_and]
    rw [hx_eq] at hmain; exact hmain.1

/-- Optimal worst-case packet rate for Fig. 2b (`c = 1`) is `1 / ex2InvCapSum kStar` for
`kStar ≤ 4`. -/
theorem ex2Tradeoff_optimalWorstCaseRate (kStar : ℕ) (hk : kStar ≤ 4) :
    optimalWorstCaseRate (ex2WorstNet 1 le_rfl) kStar = 1 / ex2InvCapSum kStar := by
  rw [← worstCaseRateObj_eq_optimalWorstCaseRate (ex2TradeoffSched_isOptimal kStar hk),
    ex2TradeoffSched_curve kStar hk kStar, ite_eq_left le_rfl]
  ring_nf

/-- For `kStar ≥ 5`, the optimal worst-case packet rate on `ex2WorstNet 1 le_rfl` is `0`. -/
theorem ex2Tradeoff_optimalWorstCaseRate_ge_five (kStar : ℕ) (hk : 5 ≤ kStar) :
    optimalWorstCaseRate (ex2WorstNet 1 le_rfl) kStar = 0 :=
  parallelTwoHop_optimalWorstCaseRate_eq_zero_of_le _ _ _ _ _ hk

/-- Average-case Example 2 network with path capacities `(i + 1) * c` (`c ≥ 1`) and link blockage
probabilities `1/10`, except `2/3` on `p₅`. -/
@[expose] noncomputable def ex2AvgNet (c : ℝ) (hc : 1 ≤ c) : FD121Network ex2Q :=
  parallelTwoHopNet (fun i : Fin 5 ↦ (i.val + 1 : ℝ) * c) (fun _ ↦ by positivity)
    (fun i : Fin 5 ↦ if i = 4 then 2 / 3 else 1 / 10)
    (fun i ↦ by split_ifs <;> norm_num) (fun i ↦ by split_ifs <;> norm_num)

/-- Under LP P1, activating only `p₅` (`ex2Path 4`) is optimal for `ex2AvgNet c hc`. -/
theorem ex2Avg_lpP1_optimal (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalApproxCap (ex2AvgNet c hc) (Pi.single (ex2Path 4) 1) := by
  have hlin := parallelTwoHop_linear_max_single (N := 5)
    (fun i : Fin 5 ↦ (i.val + 1 : ℝ) * c) 4 (by positivity)
    (fun i ↦ by fin_cases i <;> dsimp <;> norm_num <;> nlinarith)
  rw [ex2AvgNet]; refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [parallelTwoHop_isFeasibleSchedule_iff]; exact hlin.1
  · rw [parallelTwoHop_isFeasibleSchedule_iff] at hy
    rw [parallelTwoHop_approxCapObj, parallelTwoHop_approxCapObj, ex2Path, hlin.2.1]
    exact hlin.2.2 y hy.1 hy.2

/-- Optimal approximate capacity of `ex2AvgNet c hc` is `5 * c`. -/
theorem ex2Avg_optimalApproxCap (c : ℝ) (hc : 1 ≤ c) :
    optimalApproxCap (ex2AvgNet c hc) = 5 * c := by
  rw [← approxCapObj_eq_optimalApproxCap (ex2Avg_lpP1_optimal c hc), ex2AvgNet,
    parallelTwoHop_approxCapObj, Fin.sum_univ_five]
  simp [ex2Path, parallelTwoHopPath_injective.eq_iff]; norm_num

/-- LP P1 optimal schedule `Pi.single (ex2Path 4) 1` achieves average rate `(5 / 9) * c` on
`ex2AvgNet c hc`. -/
theorem ex2Avg_lpP1_avgRate (c : ℝ) (hc : 1 ≤ c) :
    avgRateObj (ex2AvgNet c hc) (Pi.single (ex2Path 4) 1) = (5 / 9 : ℝ) * c := by
  rw [ex2AvgNet, parallelTwoHop_avgRateObj, Fin.sum_univ_five]
  simp [ex2Path, parallelTwoHopPath_injective.eq_iff]; norm_num; ring

/-- Tight decimal check `|5 / 9 - 0.56| < 0.005` matching `0.56 c` in Example 2. -/
theorem ex2Avg_lpP1_approx_decimal : |(5 / 9 : ℝ) - 0.56| < 0.005 := by norm_num

/-- Activating only `p₄` (`ex2Path 3`) achieves the optimal average packet rate on `ex2AvgNet`. -/
theorem ex2Avg_isOptimalAvgRate (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalAvgRate (ex2AvgNet c hc) (Pi.single (ex2Path 3) 1) := by
  have hlin := parallelTwoHop_linear_max_single (N := 5)
    (fun i : Fin 5 ↦ ((i.val + 1 : ℝ) * c) * (1 - if i = 4 then (2 : ℝ) / 3 else 1 / 10) ^ 2)
    3 (by norm_num; linarith) (fun i ↦ by fin_cases i <;> dsimp <;> norm_num <;> nlinarith)
  rw [ex2AvgNet]
  have hrew : ∀ y : SimplePath ex2Q → ℝ,
      (∑ i : Fin 5, y (parallelTwoHopPath i) * ((i.val + 1 : ℝ) * c) *
        (1 - if i = 4 then (2 : ℝ) / 3 else 1 / 10) ^ 2) =
      ∑ i : Fin 5, y (parallelTwoHopPath i) * (((i.val + 1 : ℝ) * c) *
        (1 - if i = 4 then (2 : ℝ) / 3 else 1 / 10) ^ 2) := fun _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨?_, fun y hy ↦ ?_⟩
  · rw [parallelTwoHop_isFeasibleSchedule_iff]; exact hlin.1
  · rw [parallelTwoHop_isFeasibleSchedule_iff] at hy
    rw [parallelTwoHop_avgRateObj, parallelTwoHop_avgRateObj, hrew, hrew, ex2Path, hlin.2.1]
    exact hlin.2.2 y hy.1 hy.2

/-- Optimal average packet rate of `ex2AvgNet c hc` is `(81 / 25) * c = 3.24 * c`. -/
theorem ex2Avg_optimalAvgRate (c : ℝ) (hc : 1 ≤ c) :
    optimalAvgRate (ex2AvgNet c hc) = (81 / 25 : ℝ) * c := by
  rw [← avgRateObj_eq_optimalAvgRate (ex2Avg_isOptimalAvgRate c hc), ex2AvgNet,
    parallelTwoHop_avgRateObj, Fin.sum_univ_five]
  simp [ex2Path, parallelTwoHopPath_injective.eq_iff]; norm_num; ring

/-! ### Remark 4: 10-path network and equal-capacity parallel networks -/

/-- Arrow family for Remark 4 (`N = 10` parallel two-hop paths). -/
abbrev rem4Q : Fin 12 → Fin 12 → Type := ParallelTwoHopEdge 10

/-- Path `i : Fin 10` in Remark 4 (`0 → i + 1 → 11`). -/
@[expose] def rem4Path (i : Fin 10) : SimplePath rem4Q := parallelTwoHopPath i

/-- Explicit equivalence `SimplePath rem4Q ≃ Fin 10`. -/
def rem4SimplePathEquiv : SimplePath rem4Q ≃ Fin 10 := parallelTwoHopSimplePathEquiv 10

/-- Remark 4 ten-path network with path capacities `(i + 1)^2 * c^2` (`c ≥ 1`). -/
@[expose] noncomputable def rem4Net (c : ℝ) (hc : 1 ≤ c) : FD121Network rem4Q :=
  parallelTwoHopNet (fun i : Fin 10 ↦ ((i.val + 1 : ℝ) ^ 2) * c ^ 2)
    (fun _ ↦ by positivity) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

/-- Optimal `k = 1` schedule on `rem4Net`: activates the top 3 paths (`8, 9, 10`) inversely
proportionally to capacities `64, 81, 100`. -/
@[expose] noncomputable def rem4Opt1Sched : SimplePath rem4Q → ℝ := fun p ↦
  let i := parallelTwoHopSimplePathEquiv 10 p
  if i = 7 then 2025 / 4921 else if i = 8 then 1600 / 4921 else if i = 9 then 1296 / 4921 else 0

/-- Comparison `k = 1` schedule activating only the strongest 2 paths (`9, 10`). -/
@[expose] noncomputable def rem4Top2Sched : SimplePath rem4Q → ℝ := fun p ↦
  let i := parallelTwoHopSimplePathEquiv 10 p
  if i = 8 then 100 / 181 else if i = 9 then 81 / 181 else 0

private theorem rem4_k1_sqOpt (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalWorstCaseRate (rem4Net c hc) 1 rem4Opt1Sched ∧
      optimalWorstCaseRate (rem4Net c hc) 1 = (259200 / 4921 : ℝ) * c ^ 2 := by
  let A : Finset (Fin 10) := {7, 8, 9}
  have hH : (∑ j ∈ A, ((j.val + 1 : ℝ) ^ 2)⁻¹) = (4921 / 129600 : ℝ) := by
    dsimp [A]; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num
  have hmain := sqParallel_isOptimal (N := 10) (k := 1) le_rfl (by linarith : 0 < c) A
    (by decide) hH
    (fun i hi ↦ by fin_cases i <;> first | (exfalso; apply hi; decide) | (dsimp [A]; norm_num))
    (fun i hi ↦ by fin_cases i <;> first | (exfalso; revert hi; decide) | (dsimp [A]; norm_num))
  dsimp only at hmain
  have hx_eq : (fun p : SimplePath rem4Q ↦
      let i := parallelTwoHopSimplePathEquiv 10 p
      if i ∈ A then ((i.val + 1 : ℝ) ^ 2)⁻¹ / (4921 / 129600 : ℝ) else 0) = rem4Opt1Sched := by
    ext p; generalize hi : parallelTwoHopSimplePathEquiv 10 p = i
    dsimp only [rem4Opt1Sched]; rw [hi]; fin_cases i <;> simp [A] <;> norm_num
  rw [hx_eq] at hmain
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  have hcard : A.card = 3 := by decide
  rw [hcard]; norm_num

/-- `rem4Opt1Sched` is optimal for `k = 1` on `rem4Net c hc`. -/
theorem rem4_k1_isOptimal (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalWorstCaseRate (rem4Net c hc) 1 rem4Opt1Sched := (rem4_k1_sqOpt c hc).1

/-- Optimal `k = 1` worst-case packet rate on `rem4Net c hc` is `(259200 / 4921) * c^2`. -/
theorem rem4_k1_optimalWorstCaseRate (c : ℝ) (hc : 1 ≤ c) :
    optimalWorstCaseRate (rem4Net c hc) 1 = (259200 / 4921 : ℝ) * c ^ 2 :=
  (rem4_k1_sqOpt c hc).2

/-- Activating only the top 2 paths achieves `(8100 / 181) * c^2`, strictly worse than top 3 on
`rem4Net c hc` for `k = 1`. -/
theorem rem4_k1_top2_lt_opt (c : ℝ) (hc : 1 ≤ c) :
    worstCaseRateObj (rem4Net c hc) 1 rem4Top2Sched = (8100 / 181 : ℝ) * c ^ 2 ∧
      worstCaseRateObj (rem4Net c hc) 1 rem4Top2Sched < optimalWorstCaseRate (rem4Net c hc) 1 := by
  let A : Finset (Fin 10) := {8, 9}
  have hx_eq : ∀ i : Fin 10, rem4Top2Sched (parallelTwoHopPath i) *
      (((i.val + 1 : ℝ) ^ 2) * c ^ 2) = if i ∈ A then (8100 / 181 : ℝ) * c ^ 2 else 0 := fun i ↦ by
    dsimp [rem4Top2Sched, A]; rw [parallelTwoHopSimplePathEquiv_apply]
    fin_cases i <;> simp <;> ring
  have hnn : ∀ p, 0 ≤ rem4Top2Sched p := fun p ↦ by dsimp [rem4Top2Sched]; split_ifs <;> norm_num
  have hobj : worstCaseRateObj (rem4Net c hc) 1 rem4Top2Sched = (8100 / 181 : ℝ) * c ^ 2 := by
    rw [rem4Net, parallelTwoHop_worstCaseRateObj_of_uniform_subset _ _ _ _ _ A
      (by positivity) rem4Top2Sched hx_eq hnn 1]
    have hcard : A.card = 2 := by decide
    rw [hcard]; norm_num
  refine ⟨hobj, ?_⟩
  rw [hobj, rem4_k1_optimalWorstCaseRate c hc]
  have hc2 : 0 < c ^ 2 := by positivity
  nlinarith

/-- Optimal `k = 2` schedule on `rem4Net`: activates the top 5 paths (`6..10`) inversely
proportionally to capacities `36, 49, 64, 81, 100`. -/
@[expose] noncomputable def rem4Opt2Sched : SimplePath rem4Q → ℝ := fun p ↦
  let i := parallelTwoHopSimplePathEquiv 10 p
  if 5 ≤ i.val then
    ((i.val + 1 : ℝ) ^ 2)⁻¹ / ((1 : ℝ) / 36 + 1 / 49 + 1 / 64 + 1 / 81 + 1 / 100)
  else 0

private theorem rem4_k2_sqOpt (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalWorstCaseRate (rem4Net c hc) 2 rem4Opt2Sched ∧
      optimalWorstCaseRate (rem4Net c hc) 2 =
        3 / ((1 : ℝ) / 36 + 1 / 49 + 1 / 64 + 1 / 81 + 1 / 100) * c ^ 2 := by
  let A : Finset (Fin 10) := {5, 6, 7, 8, 9}
  have hH : (∑ j ∈ A, ((j.val + 1 : ℝ) ^ 2)⁻¹) =
      ((1 : ℝ) / 36 + 1 / 49 + 1 / 64 + 1 / 81 + 1 / 100) := by
    dsimp [A]; rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; norm_num
  have hmain := sqParallel_isOptimal (N := 10) (k := 2) (by decide) (by linarith : 0 < c) A
    (by decide) hH
    (fun i hi ↦ by fin_cases i <;> first | (exfalso; apply hi; decide) | (dsimp [A]; norm_num))
    (fun i hi ↦ by fin_cases i <;> first | (exfalso; revert hi; decide) | (dsimp [A]; norm_num))
  dsimp only at hmain
  have hx_eq : (fun p : SimplePath rem4Q ↦
      let i := parallelTwoHopSimplePathEquiv 10 p
      if i ∈ A then ((i.val + 1 : ℝ) ^ 2)⁻¹ /
        ((1 : ℝ) / 36 + 1 / 49 + 1 / 64 + 1 / 81 + 1 / 100) else 0) = rem4Opt2Sched := by
    ext p; generalize hi : parallelTwoHopSimplePathEquiv 10 p = i
    dsimp only [rem4Opt2Sched]; rw [hi]; fin_cases i <;> simp [A]
  rw [hx_eq] at hmain
  refine ⟨hmain.1, hmain.2.trans ?_⟩
  have hcard : A.card = 5 := by decide
  rw [hcard]; norm_num

/-- `rem4Opt2Sched` is optimal for `k = 2` on `rem4Net c hc`. -/
theorem rem4_k2_isOptimal (c : ℝ) (hc : 1 ≤ c) :
    IsOptimalWorstCaseRate (rem4Net c hc) 2 rem4Opt2Sched := (rem4_k2_sqOpt c hc).1

/-- Optimal `k = 2` worst-case rate on `rem4Net c hc` is
`3 / (1/36 + 1/49 + 1/64 + 1/81 + 1/100) * c^2`. -/
theorem rem4_k2_optimalWorstCaseRate (c : ℝ) (hc : 1 ≤ c) :
    optimalWorstCaseRate (rem4Net c hc) 2 =
      3 / ((1 : ℝ) / 36 + 1 / 49 + 1 / 64 + 1 / 81 + 1 / 100) * c ^ 2 :=
  (rem4_k2_sqOpt c hc).2

/-- Equal-capacity `N`-relay parallel two-hop network with all link capacities equal to `m > 0`. -/
@[expose] noncomputable def equalCapParallelNet (N : ℕ) (m : ℝ) (hm : 0 < m) :
    FD121Network (ParallelTwoHopEdge N) :=
  parallelTwoHopNet (fun _ ↦ m) (fun _ ↦ hm) (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

/-- For equal-capacity `N`-relay parallel paths (`0 < N`) and `k ≤ N`, uniform schedule `1 / N`
achieves the optimal worst-case packet rate. -/
theorem equalCapParallel_isOptimalWorstCaseRate {N k : ℕ} (hN : 0 < N) (hk : k ≤ N)
    (m : ℝ) (hm : 0 < m) :
    IsOptimalWorstCaseRate (equalCapParallelNet N m hm) k (fun _ ↦ (1 : ℝ) / N) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hfeas : IsFeasibleSchedule (equalCapParallelNet N m hm) (fun _ ↦ (1 : ℝ) / N) := by
    rw [equalCapParallelNet, parallelTwoHop_isFeasibleSchedule_iff]
    refine ⟨fun _ ↦ by positivity, ?_⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hN_pos.ne']; exact le_rfl
  by_cases hk0 : k = 0
  · subst hk0; refine ⟨hfeas, fun y hy ↦ ?_⟩
    rw [worstCaseRateObj_zero_eq_approxCapObj, worstCaseRateObj_zero_eq_approxCapObj,
      equalCapParallelNet, parallelTwoHop_approxCapObj, parallelTwoHop_approxCapObj]
    rw [equalCapParallelNet, parallelTwoHop_isFeasibleSchedule_iff] at hy
    calc ∑ i : Fin N, y (parallelTwoHopPath i) * m
        = (∑ i : Fin N, y (parallelTwoHopPath i)) * m := by rw [Finset.sum_mul]
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right hy.2 hm.le
      _ = m := one_mul m
      _ = ∑ _i : Fin N, ((1 : ℝ) / N) * m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hN_pos.ne']
  · by_cases hkN : k = N
    · subst hkN; refine ⟨hfeas, fun y hy ↦ ?_⟩
      rw [equalCapParallelNet,
        parallelTwoHop_worstCaseRateObj_eq_zero_of_le _ _ _ _ _ le_rfl hy.1,
        parallelTwoHop_worstCaseRateObj_eq_zero_of_le _ _ _ _ _ le_rfl fun _ ↦ by positivity]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hklt : k < N := lt_of_le_of_ne hk hkN
      let A : Finset (Fin N) := Finset.univ
      have hcard : A.card = N := by simp [A]
      have hH : (∑ _j ∈ A, m⁻¹) = (N : ℝ) * m⁻¹ := by simp [A, nsmul_eq_mul]
      have hW : ((A.card - k : ℝ) / ∑ _j ∈ A, m⁻¹) = m * (N - k : ℝ) / N := by
        rw [hcard, hH]; field_simp [hm.ne', hN_pos.ne']
      have hmain := parallelTwoHop_isOptimalWorstCaseRate_subset (N := N) (fun _ ↦ m) (fun _ ↦ hm)
        (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one) hk1 A (by rw [hcard]; exact hklt)
        (fun i hi ↦ absurd (Finset.mem_univ i) hi)
        (fun _ _ ↦ by
          rw [hW]
          have hdiv : (N - k : ℝ) / N ≤ 1 :=
            (div_le_one hN_pos).2 (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)
          exact (show m * (N - k : ℝ) / N = m * ((N - k : ℝ) / N) by ring).trans_le
            ((mul_le_mul_of_nonneg_left hdiv hm.le).trans_eq (mul_one m)))
      have hx_eq : (fun p : SimplePath (ParallelTwoHopEdge N) ↦
          let i := parallelTwoHopSimplePathEquiv N p
          if i ∈ A then m⁻¹ / ∑ _j ∈ A, m⁻¹ else 0) = fun _ ↦ (1 : ℝ) / N := by
        ext p; rw [ite_eq_left (Finset.mem_univ _), hH]; field_simp [hm.ne', hN_pos.ne']
      dsimp only at hmain; rw [hx_eq] at hmain; exact hmain.1

/-- On an equal-capacity `N`-relay parallel two-hop network (`m > 0`), the optimal worst-case
packet rate for any `k ≤ N` is `m * (N - k) / N`. -/
theorem equalCapParallel_optimalWorstCaseRate {N k : ℕ} (hk : k ≤ N) (m : ℝ) (hm : 0 < m) :
    optimalWorstCaseRate (equalCapParallelNet N m hm) k = m * (N - k : ℝ) / N := by
  by_cases hN : N = 0
  · subst hN; obtain rfl := Nat.le_zero.1 hk
    rw [equalCapParallelNet, parallelTwoHop_optimalWorstCaseRate_eq_zero_of_le _ _ _ _ _ le_rfl]
    simp
  · have hopt := equalCapParallel_isOptimalWorstCaseRate (Nat.pos_of_ne_zero hN) hk m hm
    rw [← worstCaseRateObj_eq_optimalWorstCaseRate hopt]
    let A : Finset (Fin N) := Finset.univ
    have hx_eq : ∀ i : Fin N, ((1 : ℝ) / N) * m = if i ∈ A then m / N else 0 := fun i ↦ by
      rw [ite_eq_left (Finset.mem_univ i)]; ring
    rw [equalCapParallelNet, parallelTwoHop_worstCaseRateObj_of_uniform_subset _ _ _ _ _ A
      (by positivity) (fun _ ↦ (1 : ℝ) / N) hx_eq (fun _ ↦ by positivity) k]
    have hcard : A.card = N := by simp [A]
    rw [hcard]
    by_cases hkN : k = N
    · subst hkN; simp
    · rw [ite_eq_left (lt_of_le_of_ne hk hkN)]; ring

/-! ### Example 3: 12-relay network with 2705 paths and optimal single-path rate (`64 / 125`) -/

/-- Arrow family for Example 3 (`N = 12`, `Fin 14`, Fig. 3): 50 parallel links on `0 → 2` and
`3 → 13`, plus 16 unit links. -/
inductive Ex3Edge : Fin 14 → Fin 14 → Type where
  /-- Link `0 → 1`. -/ | e01 : Ex3Edge 0 1
  /-- Link `1 → 2`. -/ | e12 : Ex3Edge 1 2
  /-- Fifty parallel links `0 → 2`. -/ | e02 (i : Fin 50) : Ex3Edge 0 2
  /-- Link `0 → 6`. -/ | e06 : Ex3Edge 0 6
  /-- Link `6 → 2`. -/ | e62 : Ex3Edge 6 2
  /-- Bridge link `2 → 3`. -/ | e23 : Ex3Edge 2 3
  /-- Link `3 → 4`. -/ | e34 : Ex3Edge 3 4
  /-- Link `4 → 5`. -/ | e45 : Ex3Edge 4 5
  /-- Link `5 → 13`. -/ | e5_13 : Ex3Edge 5 13
  /-- Fifty parallel links `3 → 13`. -/ | e3_13 (i : Fin 50) : Ex3Edge 3 13
  /-- Link `3 → 7`. -/ | e37 : Ex3Edge 3 7
  /-- Link `7 → 8`. -/ | e78 : Ex3Edge 7 8
  /-- Link `8 → 13`. -/ | e8_13 : Ex3Edge 8 13
  /-- Link `0 → 9`. -/ | e09 : Ex3Edge 0 9
  /-- Link `9 → 10`. -/ | e9_10 : Ex3Edge 9 10
  /-- Link `10 → 11`. -/ | e10_11 : Ex3Edge 10 11
  /-- Link `11 → 12`. -/ | e11_12 : Ex3Edge 11 12
  /-- Link `12 → 13`. -/ | e12_13 : Ex3Edge 12 13

private def ex3EdgeToFin50 {u v : Fin 14} : Ex3Edge u v → Fin 50
  | .e02 i => i | .e3_13 i => i | _ => 0

private theorem ex3EdgeToFin50_injective {u v : Fin 14} :
    Function.Injective (ex3EdgeToFin50 (u := u) (v := v)) := fun a b h ↦ by
  cases a <;> cases b <;> first | rfl | (dsimp [ex3EdgeToFin50] at h; rw [h])

/-- Finiteness of each edge set in `Ex3Edge`. -/
scoped instance instFiniteEx3Edge (u v : Fin 14) : Finite (Ex3Edge u v) :=
  Finite.of_injective ex3EdgeToFin50 ex3EdgeToFin50_injective

private def ex3Rank (v : Fin 14) : ℕ :=
  match v.val with
  | 0 => 0 | 1 | 6 | 9 => 1 | 2 | 10 => 2 | 3 | 11 => 3 | 4 | 7 | 12 => 4 | 5 | 8 => 5 | _ => 6

private theorem ex3Rank_lt_of_edge {u v : Fin 14} (e : Ex3Edge u v) : ex3Rank u < ex3Rank v := by
  cases e <;> decide

private abbrev Ex3Code (v : Fin 14) : Type :=
  match v.val with
  | 2 | 3 | 4 | 5 | 7 | 8 => Unit ⊕ Unit ⊕ Fin 50
  | 13 => (Unit ⊕ Unit ⊕ Fin 50) × (Unit ⊕ Unit ⊕ Fin 50) ⊕ Unit
  | _ => Unit

private def ex3EncodeStep : ∀ {u v : Fin 14}, Ex3Edge u v → Ex3Code u → Ex3Code v
  | _, _, .e01, _ | _, _, .e06, _ | _, _, .e09, _ | _, _, .e9_10, _ | _, _, .e10_11, _
  | _, _, .e11_12, _ => ()
  | _, _, .e12, _ => .inl ()
  | _, _, .e62, _ => .inr (.inl ())
  | _, _, .e02 i, _ => .inr (.inr i)
  | _, _, .e23, c | _, _, .e34, c | _, _, .e37, c | _, _, .e45, c | _, _, .e78, c => c
  | _, _, .e5_13, c => .inl (c, .inl ())
  | _, _, .e8_13, c => .inl (c, .inr (.inl ()))
  | _, _, .e3_13 j, c => .inl (c, .inr (.inr j))
  | _, _, .e12_13, _ => .inr ()

private def ex3Encode : ∀ {v : Fin 14}, ArrowWalk Ex3Edge (sourceNode 12) v → Ex3Code v
  | _, .nil _ => ()
  | _, .cons p e => ex3EncodeStep e (ex3Encode p)

private def ex3Walk2 : Unit ⊕ Unit ⊕ Fin 50 → ArrowWalk Ex3Edge (sourceNode 12) 2
  | .inl () => ((ArrowWalk.nil (sourceNode 12)).cons .e01).cons .e12
  | .inr (.inl ()) => ((ArrowWalk.nil (sourceNode 12)).cons .e06).cons .e62
  | .inr (.inr i) => (ArrowWalk.nil (sourceNode 12)).cons (.e02 i)

private def ex3Decode : ∀ (v : Fin 14), Ex3Code v → ArrowWalk Ex3Edge (sourceNode 12) v
  | ⟨0, _⟩, _ => ArrowWalk.nil (sourceNode 12)
  | ⟨1, _⟩, _ => (ArrowWalk.nil (sourceNode 12)).cons .e01
  | ⟨2, _⟩, c => ex3Walk2 c
  | ⟨3, _⟩, c => (ex3Walk2 c).cons .e23
  | ⟨4, _⟩, c => ((ex3Walk2 c).cons .e23).cons .e34
  | ⟨5, _⟩, c => (((ex3Walk2 c).cons .e23).cons .e34).cons .e45
  | ⟨6, _⟩, _ => (ArrowWalk.nil (sourceNode 12)).cons .e06
  | ⟨7, _⟩, c => ((ex3Walk2 c).cons .e23).cons .e37
  | ⟨8, _⟩, c => (((ex3Walk2 c).cons .e23).cons .e37).cons .e78
  | ⟨9, _⟩, _ => (ArrowWalk.nil (sourceNode 12)).cons .e09
  | ⟨10, _⟩, _ => ((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10
  | ⟨11, _⟩, _ => (((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10).cons .e10_11
  | ⟨12, _⟩, _ => ((((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10).cons
      .e10_11).cons .e11_12
  | ⟨13, _⟩, c =>
      match (c : (Unit ⊕ Unit ⊕ Fin 50) × (Unit ⊕ Unit ⊕ Fin 50) ⊕ Unit) with
      | .inl (l, .inl ()) =>
          ((((ex3Walk2 l).cons .e23).cons .e34).cons .e45).cons .e5_13
      | .inl (l, .inr (.inl ())) =>
          ((((ex3Walk2 l).cons .e23).cons .e37).cons .e78).cons .e8_13
      | .inl (l, .inr (.inr j)) => ((ex3Walk2 l).cons .e23).cons (.e3_13 j)
      | .inr () => (((((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10).cons
          .e10_11).cons .e11_12).cons .e12_13

private theorem ex3Encode_ex3Decode (v : Fin 14) (c : Ex3Code v) :
    ex3Encode (ex3Decode v c) = c := by
  fin_cases v <;> first
    | (rcases c with ⟨⟩ <;> rfl)
    | (rcases c with ⟨⟩ | ⟨⟩ | i <;> rfl)
    | (rcases c with ⟨l, r⟩ | ⟨⟩
       · rcases l with ⟨⟩ | ⟨⟩ | i <;> rcases r with ⟨⟩ | ⟨⟩ | j <;> rfl
       · rfl)

private theorem ex3Decode_ex3Encode :
    ∀ {v : Fin 14} (w : ArrowWalk Ex3Edge (sourceNode 12) v), ex3Decode v (ex3Encode w) = w
  | _, .nil _ => rfl
  | _, .cons p e => by
    have ih := ex3Decode_ex3Encode p
    cases e with
    | e23 | e34 | e37 | e45 | e78 | e5_13 | e8_13 | e3_13 _ =>
      change (ex3Decode _ (ex3Encode p)).cons _ = p.cons _; rw [ih]
    | e01 | e06 | e09 | e02 _ =>
      have hp : p = ArrowWalk.nil (sourceNode 12) := by rw [← ih]; rfl
      subst hp; rfl
    | e12 => have hp : p = (ArrowWalk.nil (sourceNode 12)).cons .e01 := by rw [← ih]; rfl
             subst hp; rfl
    | e62 => have hp : p = (ArrowWalk.nil (sourceNode 12)).cons .e06 := by rw [← ih]; rfl
             subst hp; rfl
    | e9_10 => have hp : p = (ArrowWalk.nil (sourceNode 12)).cons .e09 := by rw [← ih]; rfl
               subst hp; rfl
    | e10_11 =>
      have hp : p = ((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10 := by rw [← ih]; rfl
      subst hp; rfl
    | e11_12 =>
      have hp : p = (((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10).cons .e10_11 := by
        rw [← ih]; rfl
      subst hp; rfl
    | e12_13 =>
      have hp : p = ((((ArrowWalk.nil (sourceNode 12)).cons .e09).cons .e9_10).cons
          .e10_11).cons .e11_12 := by rw [← ih]; rfl
      subst hp; rfl

/-- Explicit equivalence
`SimplePath Ex3Edge ≃ (Unit ⊕ Unit ⊕ Fin 50) × (Unit ⊕ Unit ⊕ Fin 50) ⊕ Unit`. -/
def ex3SimplePathEquiv :
    SimplePath Ex3Edge ≃ (Unit ⊕ Unit ⊕ Fin 50) × (Unit ⊕ Unit ⊕ Fin 50) ⊕ Unit where
  toFun p := ex3Encode p.walk
  invFun c := ⟨ex3Decode (destNode 12) c,
    arrowWalk_isPath_of_lt ex3Rank ex3Rank_lt_of_edge (ex3Decode (destNode 12) c)⟩
  left_inv p := SimplePath.ext (ex3Decode_ex3Encode p.walk)
  right_inv c := ex3Encode_ex3Decode (destNode 12) c

/-- Constructive decidable equality on `SimplePath Ex3Edge`. -/
scoped instance instDecidableEqSimplePathEx3 : DecidableEq (SimplePath Ex3Edge) :=
  fun a b ↦ decidable_of_iff (ex3SimplePathEquiv a = ex3SimplePathEquiv b)
    ⟨fun h ↦ ex3SimplePathEquiv.injective h, congrArg _⟩

/-- Example 3 has exactly `2705` simple source-to-destination paths (`52 * 52 + 1`). -/
theorem ex3_card_simplePath : Fintype.card (SimplePath Ex3Edge) = 2705 := by
  rw [Fintype.card_congr ex3SimplePathEquiv, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

/-- Example 3 network (`N = 12`): unitary link capacities and link blockage probabilities `1/5`. -/
@[expose] noncomputable def ex3Net : FD121Network Ex3Edge where
  cap := fun {_ _} _ ↦ 1
  cap_pos := fun {_ _} _ ↦ zero_lt_one
  blockProb := fun {_ _} _ ↦ 1 / 5
  blockProb_nonneg := fun {_ _} _ ↦ by norm_num
  blockProb_le_one := fun {_ _} _ ↦ by norm_num

/-- Highlighted three-hop path `0 → 2 → 3 → 13` (dashed in Fig. 3) using index `0` links. -/
@[expose] def ex3DirectPath : SimplePath Ex3Edge where
  walk := (((ArrowWalk.nil (sourceNode 12)).cons (.e02 0)).cons .e23).cons
    (show Ex3Edge 3 (destNode 12) from .e3_13 0)
  isPath := by rw [ArrowWalk.isPath_def]; simp [sourceNode_def, destNode_def]

private theorem ex3DirectPath_length : ex3DirectPath.walk.length = 3 := by
  simp [ex3DirectPath, sourceNode_def, destNode_def]

private theorem ex3_length_ge_three (p : SimplePath Ex3Edge) : 3 ≤ p.walk.length := by
  suffices ∀ c : Ex3Code 13, 3 ≤ (ex3Decode 13 c).length by
    rw [← ex3Decode_ex3Encode (v := (13 : Fin 14)) p.walk]; exact this _
  intro c
  rcases c with ⟨l, r⟩ | ⟨⟩
  · rcases l with ⟨⟩ | ⟨⟩ | i <;> rcases r with ⟨⟩ | ⟨⟩ | j <;>
      simp [ex3Decode, ex3Walk2, Quiver.Path.length]
  · simp [ex3Decode]

/-- Activating `ex3DirectPath` alone achieves average packet rate `64 / 125` on `ex3Net`. -/
theorem ex3_avgRate_directPath : avgRateObj ex3Net (Pi.single ex3DirectPath 1) = 64 / 125 := by
  rw [avgRateObj_def]
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [pathCap_eq_const ex3Net (m := (1 : ℝ)) (fun _ _ _ ↦ rfl),
    pathSuccessProb_eq_pow_of_const_blockProb ex3Net (q := (1 / 5 : ℝ)) (fun _ _ _ ↦ rfl),
    ex3DirectPath_length]
  norm_num

/-- Activating `ex3DirectPath` alone achieves the optimal average packet rate on `ex3Net`. -/
theorem ex3_isOptimalAvgRate : IsOptimalAvgRate ex3Net (Pi.single ex3DirectPath 1) := by
  have hfeas : IsFeasibleSchedule ex3Net (Pi.single ex3DirectPath (1 : ℝ)) := by
    rw [isFeasibleSchedule_iff_sum_le_one_of_const_cap ex3Net (m := (1 : ℝ)) (fun _ _ _ ↦ rfl)]
    exact ⟨fun p ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  rw [isFeasibleSchedule_iff_sum_le_one_of_const_cap ex3Net (m := (1 : ℝ)) (fun _ _ _ ↦ rfl)] at hy
  rw [ex3_avgRate_directPath, avgRateObj_def]
  have hy_le : ∀ p : SimplePath Ex3Edge,
      y p * pathCap ex3Net p * pathSuccessProb ex3Net p ≤ y p * (64 / 125 : ℝ) := fun p ↦ by
    rw [pathCap_eq_const ex3Net (m := (1 : ℝ)) (fun _ _ _ ↦ rfl), mul_one,
      pathSuccessProb_eq_pow_of_const_blockProb ex3Net (q := (1 / 5 : ℝ)) (fun _ _ _ ↦ rfl)]
    have hpow := pow_le_pow_of_le_one (a := (1 - (1 / 5 : ℝ))) (by norm_num) (by norm_num)
      (ex3_length_ge_three p)
    exact mul_le_mul_of_nonneg_left ((show (1 - (1 / 5 : ℝ)) ^ 3 = 64 / 125 by norm_num) ▸ hpow)
      (hy.1 p)
  calc ∑ p : SimplePath Ex3Edge, y p * pathCap ex3Net p * pathSuccessProb ex3Net p
      ≤ ∑ p : SimplePath Ex3Edge, y p * (64 / 125 : ℝ) := Finset.sum_le_sum fun p _ ↦ hy_le p
    _ = (∑ p : SimplePath Ex3Edge, y p) * (64 / 125 : ℝ) := by rw [Finset.sum_mul]
    _ ≤ 1 * (64 / 125 : ℝ) := mul_le_mul_of_nonneg_right hy.2 (by norm_num)
    _ = 64 / 125 := one_mul _

/-- Optimal average packet rate of Example 3 is `64 / 125`. -/
theorem ex3_optimalAvgRate : optimalAvgRate ex3Net = 64 / 125 := by
  rw [← avgRateObj_eq_optimalAvgRate ex3_isOptimalAvgRate, ex3_avgRate_directPath]

end Papers.arxiv_2211_09307
