module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Szykuła, Adam Zyzik, "An Improved
   Algorithm for Finding the Shortest Synchronizing Words", arXiv:2207.05495,
   https://arxiv.org/abs/2207.05495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Order.WithBot

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Decision Procedure Cost Model (Section 2.1.2)

Formalizes the five step types (`BFS`, `BFS^NH`, `IBFS`, `IBFS^NH`, `DFS`) and the heuristic
cost-estimation formulas of Section 2.1.2 (`main.tex:395-517`), including list density, the
`ExpMark` subset-checking cost estimator, single-step costs, expected DFS branching factor,
predicted full costs with `⊤` (`∞`) masking for memory-infeasible or history-disabled steps, and
the `CalculateBestStep` selector.
-/

public section

namespace Papers.arxiv_2207_05495

/-- The five step types available in each iteration of Algorithm 1
(`main.tex:317-344, 401`). -/
inductive StepChoice where
  /-- Forward BFS step with history list `H_BFS`. -/
  | bfs
  /-- Forward BFS step without history list (`BFS^NH`). -/
  | bfsNH
  /-- Inverse BFS step with history list `H_IBFS`. -/
  | ibfs
  /-- Inverse BFS step without history list (`IBFS^NH`). -/
  | ibfsNH
  /-- Transition to Phase 2 inverse depth-first search (`DFS`). -/
  | dfs
  deriving DecidableEq, Repr

/-- Density of a list `L` of subsets of `Fin n`:
`density(L) = (∑_{S ∈ L} |S|) / (n · |L|)` (`main.tex:407`). -/
noncomputable def listDensity (n : ℕ) (L : List (Finset (Fin n))) : ℝ :=
  ((L.map Finset.card).sum : ℝ) / ((n : ℝ) * (L.length : ℝ))

/-- List density is always nonnegative. -/
theorem listDensity_nonneg (n : ℕ) (L : List (Finset (Fin n))) : 0 ≤ listDensity n L := by
  unfold listDensity
  positivity

private theorem list_sum_card_le (n : ℕ) (L : List (Finset (Fin n))) :
    (L.map Finset.card).sum ≤ n * L.length := by
  induction L with
  | nil => simp
  | cons s ss ih =>
    have hs : s.card ≤ n := by simpa using Finset.card_le_univ s
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- List density is always at most `1`. -/
theorem listDensity_le_one (n : ℕ) (L : List (Finset (Fin n))) : listDensity n L ≤ 1 := by
  unfold listDensity
  by_cases hden : (n : ℝ) * (L.length : ℝ) = 0
  · simp [hden]
  · have hpos : 0 < (n : ℝ) * (L.length : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hpos]
    have hnat : (L.map Finset.card).sum ≤ n * L.length := list_sum_card_le n L
    exact_mod_cast hnat

private theorem list_sum_card_compl (n : ℕ) (L : List (Finset (Fin n))) :
    ((L.map compl).map Finset.card).sum + (L.map Finset.card).sum = n * L.length := by
  induction L with
  | nil => simp
  | cons s ss ih =>
    have hs : sᶜ.card + s.card = n := by
      simp
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

/-- **Complement density identity (`main.tex:451, 453, 460`)**: for `n > 0` and nonempty `L`,
complementing every set in `L` transforms `density(L)` to `1 - density(L)`, explaining the
`1 - density(L_IBFS)` and `1 - density(H_IBFS)` arguments in `IBFS_cost` and `IBFS_cost^NH`. -/
theorem listDensity_compl {n : ℕ} (hn : 0 < n) {L : List (Finset (Fin n))} (hL : L ≠ []) :
    listDensity n (L.map compl) = 1 - listDensity n L := by
  unfold listDensity
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hL
  have hdenPos : (0 : ℝ) < (n : ℝ) * (L.length : ℝ) := by positivity
  have hdenNe : (n : ℝ) * (L.length : ℝ) ≠ 0 := ne_of_gt hdenPos
  have hsum : (((L.map compl).map Finset.card).sum : ℝ) + ((L.map Finset.card).sum : ℝ) =
      (n : ℝ) * (L.length : ℝ) := by
    exact_mod_cast list_sum_card_compl n L
  simp only [List.length_map]
  rw [eq_sub_iff_add_eq, ← add_div, hsum, div_self hdenNe]

/-- Logarithm base `w = (1 + B_d) / (1 + A_d B_d - A_d)` in `ExpMark` (`main.tex:412`). -/
noncomputable def expMarkBase (ad bd : ℝ) : ℝ :=
  (1 + bd) / (1 + ad * bd - ad)

/-- Expected subset-checking cost estimator `ExpMark(A_s, B_s, A_d, B_d)` (`main.tex:410-412`). -/
noncomputable def expMark (as bs ad bd : ℝ) : ℝ :=
  bs * ((1 + bd) / bd + 1 / (ad - ad * bd)) *
    Real.rpow as (Real.logb (expMarkBase ad bd) (1 + bd))

/-- For interior densities `0 < A_d < 1` and `0 < B_d < 1`, the denominator `1 + A_d B_d - A_d` is
strictly positive and `1 < w`. -/
theorem one_lt_expMarkBase {ad bd : ℝ} (had0 : 0 < ad) (had1 : ad < 1)
    (hbd0 : 0 < bd) (hbd1 : bd < 1) : 1 < expMarkBase ad bd := by
  unfold expMarkBase
  have hden : 0 < 1 + ad * bd - ad := by nlinarith
  rw [one_lt_div hden]
  nlinarith

/-- For interior densities `0 < A_d < 1` and `0 < B_d < 1`, the exponent `log_w(1 + B_d)` in
`ExpMark` is strictly positive. -/
theorem logb_expMarkBase_pos {ad bd : ℝ} (had0 : 0 < ad) (had1 : ad < 1)
    (hbd0 : 0 < bd) (hbd1 : bd < 1) :
    0 < Real.logb (expMarkBase ad bd) (1 + bd) :=
  Real.logb_pos (one_lt_expMarkBase had0 had1 hbd0 hbd1) (by linarith)

/-- For positive list sizes and densities `0 < A_d`, `0 < B_d < 1`, `ExpMark` is strictly
positive. -/
theorem expMark_pos {as bs ad bd : ℝ} (has : 0 < as) (hbs : 0 < bs)
    (had0 : 0 < ad) (hbd0 : 0 < bd) (hbd1 : bd < 1) :
    0 < expMark as bs ad bd := by
  unfold expMark
  have h1 : 0 < (1 + bd) / bd := by positivity
  have h2 : 0 < ad - ad * bd := by nlinarith
  have h3 : 0 < 1 / (ad - ad * bd) := by positivity
  have h4 : 0 < Real.rpow as (Real.logb (expMarkBase ad bd) (1 + bd)) :=
    Real.rpow_pos_of_pos has _
  have h5 : 0 < (1 + bd) / bd + 1 / (ad - ad * bd) := by linarith
  exact mul_pos (mul_pos hbs h5) h4

/-- Statistics and tuning constants consumed by the Section 2.1.2 decision procedure
(`main.tex:414-516`). -/
structure CostStats where
  /-- Alphabet size `k`. -/
  k : ℝ
  /-- Current sizes `|L_BFS|`, `|H_BFS|`, `|L_IBFS|`, `|H_IBFS|`. -/
  lBFSSize : ℝ
  /-- Size `|H_BFS|` of BFS history list. -/
  hBFSSize : ℝ
  /-- Size `|L_IBFS|` of IBFS frontier list. -/
  lIBFSSize : ℝ
  /-- Size `|H_IBFS|` of IBFS history list. -/
  hIBFSSize : ℝ
  /-- Densities of `L_BFS`, `H_BFS`, `L_IBFS`, `H_IBFS`. -/
  dLBFS : ℝ
  /-- Density of `H_BFS`. -/
  dHBFS : ℝ
  /-- Density of `L_IBFS`. -/
  dLIBFS : ℝ
  /-- Density of `H_IBFS`. -/
  dHIBFS : ℝ
  /-- Observed BFS reduction ratios `r_BFS^dupl`, `r_BFS^self`, `r_BFS^hist`. -/
  rBFSdupl : ℝ
  /-- Observed BFS self-reduction ratio `r_BFS^self`. -/
  rBFSself : ℝ
  /-- Observed BFS history-reduction ratio `r_BFS^hist`. -/
  rBFShist : ℝ
  /-- Observed IBFS reduction ratios `r_IBFS^dupl`, `r_IBFS^self`, `r_IBFS^hist`. -/
  rIBFSdupl : ℝ
  /-- Observed IBFS self-reduction ratio `r_IBFS^self`. -/
  rIBFSself : ℝ
  /-- Observed IBFS history-reduction ratio `r_IBFS^hist`. -/
  rIBFShist : ℝ
  /-- Remaining steps `R - r` (`main.tex:473`). -/
  remSteps : ℕ
  /-- Constant `SetCost` (default `512`, `main.tex:417`). -/
  setCost : ℝ := 512
  /-- Constant `DFSReductionOfReduction` (default `1 / k`, `main.tex:471`). -/
  dfsRedOfRed : ℝ
  /-- Constant `DFSSetCostWeight` (default `0.25`, `main.tex:481`). -/
  dfsSetWeight : ℝ := 0.25
  /-- Constant `DFSCheckCostWeight` (default `0.25`, `main.tex:481`). -/
  dfsCheckWeight : ℝ := 0.25
  /-- Whether each non-DFS option is currently permitted (memory and history availability,
  `main.tex:465-466`). -/
  allowBFS : Bool := true
  /-- Whether `BFS^NH` fits in memory. -/
  allowBFSNH : Bool := true
  /-- Whether `IBFS` with history is available and fits in memory. -/
  allowIBFS : Bool := true
  /-- Whether `IBFS^NH` fits in memory. -/
  allowIBFSNH : Bool := true

namespace CostStats

/-- Single-step expected cost `BFS_cost` (`main.tex:420-428`). -/
noncomputable def bfsCost (s : CostStats) : ℝ :=
  s.setCost * s.k * s.lBFSSize +
    expMark (s.k * (1 - s.rBFSdupl) * s.lBFSSize) (s.k * (1 - s.rBFSdupl) * s.lBFSSize)
      s.dLBFS s.dLBFS +
    expMark s.hBFSSize (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * s.lBFSSize)
      s.dHBFS s.dLBFS +
    expMark (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * (1 - s.rBFShist) * s.lBFSSize)
      s.lIBFSSize s.dLBFS s.dLIBFS

/-- Single-step expected cost `BFS_cost^NH` without history (`main.tex:441-447`). -/
noncomputable def bfsNHCost (s : CostStats) : ℝ :=
  s.setCost * s.k * s.lBFSSize +
    expMark (s.k * (1 - s.rBFSdupl) * s.lBFSSize) (s.k * (1 - s.rBFSdupl) * s.lBFSSize)
      s.dLBFS s.dLBFS +
    expMark (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * s.lBFSSize)
      s.lIBFSSize s.dLBFS s.dLIBFS

/-- Single-step expected cost `IBFS_cost` (`main.tex:448-456`). -/
noncomputable def ibfsCost (s : CostStats) : ℝ :=
  s.setCost * s.k * s.lIBFSSize +
    expMark (s.k * (1 - s.rIBFSdupl) * s.lIBFSSize) (s.k * (1 - s.rIBFSdupl) * s.lIBFSSize)
      (1 - s.dLIBFS) (1 - s.dLIBFS) +
    expMark s.hIBFSSize (s.k * (1 - s.rIBFSdupl) * (1 - s.rIBFSself) * s.lIBFSSize)
      (1 - s.dHIBFS) (1 - s.dLIBFS) +
    expMark s.lBFSSize
      (s.k * (1 - s.rIBFSdupl) * (1 - s.rIBFSself) * (1 - s.rIBFShist) * s.lIBFSSize)
      s.dLBFS s.dLIBFS

/-- Single-step expected cost `IBFS_cost^NH` without history (`main.tex:457-463`). -/
noncomputable def ibfsNHCost (s : CostStats) : ℝ :=
  s.setCost * s.k * s.lIBFSSize +
    expMark (s.k * (1 - s.rIBFSdupl) * s.lIBFSSize) (s.k * (1 - s.rIBFSdupl) * s.lIBFSSize)
      (1 - s.dLIBFS) (1 - s.dLIBFS) +
    expMark s.lBFSSize (s.k * (1 - s.rIBFSdupl) * (1 - s.rIBFSself) * s.lIBFSSize)
      s.dLBFS s.dLIBFS

/-- Expected DFS branching factor `f = k · (1 - r_IBFS^dupl · DFSReductionOfReduction)`
(`main.tex:470`). -/
noncomputable def dfsBranchingFactor (s : CostStats) : ℝ :=
  s.k * (1 - s.rIBFSdupl * s.dfsRedOfRed)

/-- Geometric series factor `f · (f ^ m - 1) / (f - 1)` for `m` remaining DFS levels
(`main.tex:476, 485`). -/
noncomputable def dfsTreeFactor (f : ℝ) (m : ℕ) : ℝ :=
  f * (f ^ m - 1) / (f - 1)

/-- Predicted full cost `DFS_pred` (`main.tex:475-480`). -/
noncomputable def dfsPred (s : CostStats) : ℝ :=
  let f := s.dfsBranchingFactor
  dfsTreeFactor f s.remSteps *
    (s.setCost * s.dfsSetWeight * s.k / f +
      s.dfsCheckWeight * expMark s.lBFSSize s.lIBFSSize s.dLBFS s.dLIBFS)

/-- Predicted full cost `BFS_pred` (`main.tex:484-490`). -/
noncomputable def bfsPred (s : CostStats) : ℝ :=
  let f := s.dfsBranchingFactor
  s.bfsCost + dfsTreeFactor f (s.remSteps - 1) *
    (s.setCost * s.dfsSetWeight * s.k / f +
      s.dfsCheckWeight *
        expMark (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * (1 - s.rBFShist) * s.lBFSSize)
          s.lIBFSSize s.dLBFS s.dLIBFS)

/-- Predicted full cost `BFS_pred^NH` (`main.tex:491-497`). -/
noncomputable def bfsNHPred (s : CostStats) : ℝ :=
  let f := s.dfsBranchingFactor
  s.bfsNHCost + dfsTreeFactor f (s.remSteps - 1) *
    (s.setCost * s.dfsSetWeight * s.k / f +
      s.dfsCheckWeight *
        expMark (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * s.lBFSSize)
          s.lIBFSSize s.dLBFS s.dLIBFS)

/-- Predicted full cost `IBFS_pred` (`main.tex:498-504`). -/
noncomputable def ibfsPred (s : CostStats) : ℝ :=
  let f := s.dfsBranchingFactor
  s.ibfsCost + dfsTreeFactor f (s.remSteps - 1) *
    (s.setCost * s.dfsSetWeight * s.k / f +
      s.dfsCheckWeight *
        expMark s.lBFSSize
          (s.k * (1 - s.rIBFSdupl) * (1 - s.rIBFSself) * (1 - s.rIBFShist) * s.lIBFSSize)
          s.dLBFS s.dLIBFS)

/-- Predicted full cost `IBFS_pred^NH` (`main.tex:505-511`). -/
noncomputable def ibfsNHPred (s : CostStats) : ℝ :=
  let f := s.dfsBranchingFactor
  s.ibfsNHCost + dfsTreeFactor f (s.remSteps - 1) *
    (s.setCost * s.dfsSetWeight * s.k / f +
      s.dfsCheckWeight *
        expMark s.lBFSSize (s.k * (1 - s.rIBFSdupl) * (1 - s.rIBFSself) * s.lIBFSSize)
          s.dLBFS s.dLIBFS)

/-- Masked predicted cost (setting infeasible or history-dropped options to `⊤ = ∞`,
`main.tex:465-466`). -/
noncomputable def maskedPredCost (s : CostStats) : StepChoice → WithTop ℝ
  | .bfs => if s.allowBFS then (s.bfsPred : WithTop ℝ) else ⊤
  | .bfsNH => if s.allowBFSNH then (s.bfsNHPred : WithTop ℝ) else ⊤
  | .ibfs => if s.allowIBFS then (s.ibfsPred : WithTop ℝ) else ⊤
  | .ibfsNH => if s.allowIBFSNH then (s.ibfsNHPred : WithTop ℝ) else ⊤
  | .dfs => (s.dfsPred : WithTop ℝ)

/-- Decision procedure `CalculateBestStep` (`main.tex:317, 513-516`): when both no-history steps
have higher predicted costs than their history-enabled counterparts, greedily picks the cheaper
single-step option between `BFS` and `IBFS`; otherwise picks the option minimizing `maskedPredCost`.
-/
noncomputable def calculateBestStep (s : CostStats) : StepChoice := by
  classical
  exact
    if s.allowBFS ∧ s.allowIBFS ∧ s.bfsPred < s.bfsNHPred ∧ s.ibfsPred < s.ibfsNHPred then
      if s.bfsCost ≤ s.ibfsCost then .bfs else .ibfs
    else
      let opts : List StepChoice := [.bfs, .bfsNH, .ibfs, .ibfsNH, .dfs]
      opts.foldl (fun best c ↦ if s.maskedPredCost c < s.maskedPredCost best then c else best) .dfs

/-- For `f > 1` and `m ≥ 1`, the geometric DFS tree factor `f · (f^m - 1) / (f - 1)` is strictly
positive and equals `∑_{j=1}^m f^j`. -/
theorem dfsTreeFactor_pos {f : ℝ} (hf : 1 < f) {m : ℕ} (hm : 1 ≤ m) :
    0 < dfsTreeFactor f m := by
  unfold dfsTreeFactor
  have hfpos : 0 < f := by linarith
  have hsub : 0 < f - 1 := by linarith
  have hpow : 1 < f ^ m := one_lt_pow₀ hf (by omega)
  have hnum : 0 < f * (f ^ m - 1) := mul_pos hfpos (by linarith)
  exact div_pos hnum hsub

/-- Exact algebraic difference between `BFS_cost` and `BFS_cost^NH` (`main.tex:420-447`): dropping
the history list saves the history-reduction `ExpMark` call while replacing the meet-check size
factor `(1 - r_BFS^hist)` with `1`. -/
theorem bfsCost_sub_bfsNHCost (s : CostStats) :
    s.bfsCost - s.bfsNHCost =
      expMark s.hBFSSize (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * s.lBFSSize)
        s.dHBFS s.dLBFS +
      expMark (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * (1 - s.rBFShist) * s.lBFSSize)
        s.lIBFSSize s.dLBFS s.dLIBFS -
      expMark (s.k * (1 - s.rBFSdupl) * (1 - s.rBFSself) * s.lBFSSize)
        s.lIBFSSize s.dLBFS s.dLIBFS := by
  unfold bfsCost bfsNHCost
  ring

end CostStats

end Papers.arxiv_2207_05495
