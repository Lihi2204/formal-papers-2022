module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evangelos Markakis, Georgios
   Papasotiropoulos, "On the Complexity of Winner Determination and Strategic Control in
   Conditional Approval Voting", arXiv:2202.01660, https://arxiv.org/abs/2202.01660. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Papers.arxiv_2202_01660.Defs
public import Papers.arxiv_2202_01660.Elimination

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Section 4 (Part 2): Lemma 3 (`lem:basic_positive`) and Claim 2 (`cl:sameopt2`)

This module formalizes Lemma 3 (`lem:basic_positive`, `main.tex:407-467`) and Claim 2
(`cl:sameopt2`, `main.tex:459-462`) of `arXiv:2202.01660`:

Given a conditional approval voting profile `P` with `Δ_i ≤ 1` and a vertex `y` of its global
dependency graph with `|N(y)| ≤ 2`, `elimProfile P y` produces in polynomial time a reduced
profile `P'` over `V(G) \ {y}` (`Cases 1, 2, 3`) such that:

* `elimProfile_wellFormed` & `elimProfile_inDegreeLe_one`: `P'` is well-formed and maintains
  `Δ_i ≤ 1` for every voter.
* `elimProfile_numIssues` & `elimProfile_numVoters_le`: `P'` has `m - 1` issues and adds at
  most `O(n)` new voters (`≤ 21 * n`).
* `elimProfile_undirGraph_isMinor` & `elimProfile_treewidth_le`: the undirected global
  dependency graph of `P'` is a minor of `P.globalUndirGraph` and has treewidth at most
  `P.globalUndirGraph.treewidth`.
* `elimProfile_case1_cost_and_opt`: in Case 1 (`|N(y)| = 0`), `OPT(P) = OPT(P') + OPT(y)` and
  optimal outcomes lift via `liftAssign`.
* `claim2_sameopt` (`cl:sameopt2`): in Cases 2 and 3 (`1 ≤ |N(y)| ≤ 2`), every assignment `s'`
  of `P'` lifts to `liftAssign P y s'` with identical cost, every assignment `s` of `P`
  restricts with cost `≤ P.totalDissat s`, and `OPT(P) = OPT(P')`.
* `computableInPolyTime_elimProfile`: the reduction `(P, y) ↦ elimProfile P y` is computable
  in deterministic polynomial time (`ComputableInPolyTime`).
-/

public section

namespace Papers.arxiv_2202_01660

open SimpleGraph Turing.MultiTapeTM ComputableInPolyTime

/-! ### Index shifting between `{0, ..., m - 1} \ {y}` and `{0, ..., m - 2}` -/

/-- Compress issue indices in `{0, ..., m - 1} \ {y}` into `{0, ..., m - 2}`. -/
def shrinkIdx (y u : ℕ) : ℕ :=
  if u < y then u else u - 1

/-- Expand issue indices in `{0, ..., m - 2}` back into `{0, ..., m - 1} \ {y}`. -/
def expandIdx (y u : ℕ) : ℕ :=
  if u < y then u else u + 1

/-- `expandIdx y` never hits `y`. -/
theorem expandIdx_ne (y u : ℕ) : expandIdx y u ≠ y := by
  unfold expandIdx; split_ifs <;> omega

/-- `expandIdx y` is injective. -/
theorem expandIdx_injective (y : ℕ) : Function.Injective (expandIdx y) := by
  intro a b h
  unfold expandIdx at h
  split_ifs at h <;> omega

/-- `expandIdx y` maps `{0, ..., m - 2}` into `{0, ..., m - 1}` when `y < m`. -/
theorem expandIdx_lt {m y u : ℕ} (hy : y < m) (hu : u < m - 1) :
    expandIdx y u < m := by
  unfold expandIdx; split_ifs <;> omega

/-- `shrinkIdx y` maps `{0, ..., m - 1} \ {y}` into `{0, ..., m - 2}`. -/
theorem shrinkIdx_lt {m y u : ℕ} (hy : y < m) (hu : u < m) (hne : u ≠ y) :
    shrinkIdx y u < m - 1 := by
  unfold shrinkIdx; split_ifs <;> omega

/-- `shrinkIdx y` is a left inverse to `expandIdx y`. -/
theorem shrinkIdx_expandIdx (y u : ℕ) : shrinkIdx y (expandIdx y u) = u := by
  unfold shrinkIdx expandIdx; split_ifs <;> omega

/-- `expandIdx y` is a left inverse to `shrinkIdx y` away from `y`. -/
theorem expandIdx_shrinkIdx {y u : ℕ} (hne : u ≠ y) : expandIdx y (shrinkIdx y u) = u := by
  unfold shrinkIdx expandIdx; split_ifs <;> omega

/-- `shrinkIdx y` is injective away from `y`. -/
theorem shrinkIdx_inj {y u v : ℕ} (hu : u ≠ y) (hv : v ≠ y)
    (h : shrinkIdx y u = shrinkIdx y v) : u = v := by
  have := congrArg (expandIdx y) h
  rwa [expandIdx_shrinkIdx hu, expandIdx_shrinkIdx hv] at this

/-! ### Penalty voters and explicit Lemma 3 profile elimination (`main.tex:407-467`) -/

/-- New voter introduced in Case 2 (`main.tex:438`): dissatisfied ONLY when issue `x'` takes
value `a`, and unconditionally satisfied on all other issues. -/
def uncondPenaltyVoter (m' x' : ℕ) (a : Bool) : List IssueBallot :=
  (List.range m').map fun j =>
    if j == x' then ⟨[], [([], !a)]⟩ else alwaysSatBallot

/-- New voter introduced in Case 3 (`main.tex:454`): has a conditional ballot on issue `z'`
dependent on `x'`, dissatisfied ONLY on `(x' = a, z' = b)`, and unconditionally satisfied on
all other issues. -/
def pairPenaltyVoter (m' x' z' : ℕ) (a b : Bool) : List IssueBallot :=
  let app : List (List Bool × Bool) :=
    ([([false], false), ([false], true), ([true], false), ([true], true)]).filter
      fun td => !(td.1 == [a] && td.2 == b)
  (List.range m').map fun j =>
    if j == z' then ⟨[x'], app⟩ else alwaysSatBallot

/-- Dissatisfaction of `uncondPenaltyVoter m' x' a` is `1` iff `s x' = a` (for `x' < m'`). -/
theorem voterDissat_uncondPenaltyVoter {m' x' : ℕ} (hx' : x' < m') (a : Bool) (s : ℕ → Bool) :
    voterDissat (uncondPenaltyVoter m' x' a) s = if s x' == a then 1 else 0 := by
  rw [voterDissat_eq_sum]
  have hlen : (uncondPenaltyVoter m' x' a).length = m' := by simp [uncondPenaltyVoter]
  have h1 :
      (∑ j : Fin (uncondPenaltyVoter m' x' a).length,
        if (uncondPenaltyVoter m' x' a)[j].isDissatisfied s j.val then 1 else 0) =
      ∑ j : Fin m',
        if (if j.val == x' then ⟨[], [([], !a)]⟩ else alwaysSatBallot).isDissatisfied s j.val
        then 1 else 0 := by
    refine Finset.sum_equiv (finCongr hlen) (by simp) fun j _ => ?_
    have hget : (uncondPenaltyVoter m' x' a)[j.val] =
        if j.val == x' then ⟨[], [([], !a)]⟩ else alwaysSatBallot := by
      simp only [uncondPenaltyVoter, List.getElem_map, List.getElem_range]
    rw [Fin.getElem_fin, hget]
    rfl
  rw [h1, Finset.sum_eq_single ⟨x', hx'⟩]
  · simp only [beq_self_eq_true, ↓reduceIte, IssueBallot.isDissatisfied_eq_not_contains,
      List.map_nil]
    cases s x' <;> cases a <;> decide
  · intro j _ hne
    have hnev : (j.val == x') = false := beq_false_of_ne (fun h => hne (Fin.ext h))
    simp [hnev, alwaysSatBallot_isDissatisfied]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Dissatisfaction of `pairPenaltyVoter m' x' z' a b` is `1` iff `s x' = a ∧ s z' = b`
(for `z' < m'`). -/
theorem voterDissat_pairPenaltyVoter {m' x' z' : ℕ} (hz' : z' < m') (a b : Bool) (s : ℕ → Bool) :
    voterDissat (pairPenaltyVoter m' x' z' a b) s =
      if (s x' == a) && (s z' == b) then 1 else 0 := by
  rw [voterDissat_eq_sum]
  have hlen : (pairPenaltyVoter m' x' z' a b).length = m' := by simp [pairPenaltyVoter]
  let app : List (List Bool × Bool) :=
    ([([false], false), ([false], true), ([true], false), ([true], true)]).filter
      fun td => !(td.1 == [a] && td.2 == b)
  have h1 :
      (∑ j : Fin (pairPenaltyVoter m' x' z' a b).length,
        if (pairPenaltyVoter m' x' z' a b)[j].isDissatisfied s j.val then 1 else 0) =
      ∑ j : Fin m',
        if (if j.val == z' then ⟨[x'], app⟩ else alwaysSatBallot).isDissatisfied s j.val
        then 1 else 0 := by
    refine Finset.sum_equiv (finCongr hlen) (by simp) fun j _ => ?_
    have hget : (pairPenaltyVoter m' x' z' a b)[j.val] =
        if j.val == z' then ⟨[x'], app⟩ else alwaysSatBallot := by
      simp only [pairPenaltyVoter, List.getElem_map, List.getElem_range]
      rfl
    rw [Fin.getElem_fin, hget]
    rfl
  rw [h1, Finset.sum_eq_single ⟨z', hz'⟩]
  · simp only [beq_self_eq_true, ↓reduceIte, IssueBallot.isDissatisfied_eq_not_contains,
      List.map_cons, List.map_nil]
    cases s x' <;> cases s z' <;> cases a <;> cases b <;> decide
  · intro j _ hne
    have hnev : (j.val == z') = false := beq_false_of_ne (fun h => hne (Fin.ext h))
    simp [hnev, alwaysSatBallot_isDissatisfied]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Case-2 cost for setting `y` to `k` given neighbor `x = a` (`Equation (2)`, `main.tex:431`). -/
def case2Term (P : Profile) (y x : ℕ) (a k : Bool) : ℕ :=
  uncondCost P y k + edgeCost P x y a k + edgeCost P y x k a

/-- Case-2 reduced cost `c*(x_a) = min_{k ∈ {0,1}} (c(y_k) + c(x_a, y_k) + c(y_k, x_a))`
(`Equation (2)`, `main.tex:431-432`). -/
def cStar1 (P : Profile) (y x : ℕ) (a : Bool) : ℕ :=
  min (case2Term P y x a false) (case2Term P y x a true)

/-- Case-3 cost for setting `y` to `k` given neighbors `x = a, z = b` (`main.tex:447`). -/
def case3Term (P : Profile) (y x z : ℕ) (a b k : Bool) : ℕ :=
  uncondCost P y k + edgeCost P x y a k + edgeCost P y x k a +
    edgeCost P z y b k + edgeCost P y z k b

/-- Case-3 reduced cost `c*(x_a, z_b)` (`main.tex:447`). -/
def cStar2 (P : Profile) (y x z : ℕ) (a b : Bool) : ℕ :=
  min (case3Term P y x z a b false) (case3Term P y x z a b true)

/-- Transform an original voter's ballot when deleting issue `y` (`main.tex:437, 452-453`):
delete issue `y`, replace any remaining issue's ballot that depended on `y` with
`alwaysSatBallot`, and re-index all remaining predecessors via `shrinkIdx y`. -/
def elimOrigVoter (y : ℕ) (b : List IssueBallot) : List IssueBallot :=
  (b.take y ++ b.drop (y + 1)).map fun ib =>
    if ib.preds.contains y then alwaysSatBallot
    else ⟨ib.preds.map (shrinkIdx y), ib.approved⟩

/-- **Lemma 3 (`lem:basic_positive`, `main.tex:407-467`)**: construct the reduced profile `P'`
obtained by eliminating issue `y` with `|N(y)| ≤ 2` (Cases 1, 2, and 3). -/
def elimProfile (P : Profile) (y : ℕ) : Profile :=
  let m' := P.numIssues - 1
  let orig := P.ballots.map (elimOrigVoter y)
  let nbrs := undirNeighbors P y
  if nbrs.length == 0 then
    ⟨m', orig⟩
  else if nbrs.length == 1 then
    let x := nbrs.headD 0
    let x' := shrinkIdx y x
    ⟨m', orig ++
      List.replicate (cStar1 P y x false) (uncondPenaltyVoter m' x' false) ++
      List.replicate (cStar1 P y x true) (uncondPenaltyVoter m' x' true)⟩
  else if nbrs.length == 2 then
    let x := nbrs.getD 0 0
    let z := nbrs.getD 1 0
    let x' := shrinkIdx y x
    let z' := shrinkIdx y z
    ⟨m', orig ++
      List.replicate (cStar2 P y x z false false) (pairPenaltyVoter m' x' z' false false) ++
      List.replicate (cStar2 P y x z false true) (pairPenaltyVoter m' x' z' false true) ++
      List.replicate (cStar2 P y x z true false) (pairPenaltyVoter m' x' z' true false) ++
      List.replicate (cStar2 P y x z true true) (pairPenaltyVoter m' x' z' true true)⟩
  else
    P

/-- Restrict an assignment on `{0, ..., m - 1}` to `{0, ..., m - 2}` by skipping `y`. -/
def restrictAssign (y : ℕ) (s : ℕ → Bool) : ℕ → Bool :=
  fun u => s (expandIdx y u)

/-- Optimal choice for issue `y` given an assignment `s'` on the remaining issues
(`main.tex:424, 434, 466`). -/
def bestBitForY (P : Profile) (y : ℕ) (s' : ℕ → Bool) : Bool :=
  let nbrs := undirNeighbors P y
  if nbrs.length == 0 then
    decide (uncondCost P y true < uncondCost P y false)
  else if nbrs.length == 1 then
    let x := nbrs.headD 0
    let a := s' (shrinkIdx y x)
    decide (case2Term P y x a true < case2Term P y x a false)
  else
    let x := nbrs.getD 0 0
    let z := nbrs.getD 1 0
    let a := s' (shrinkIdx y x)
    let b := s' (shrinkIdx y z)
    decide (case3Term P y x z a b true < case3Term P y x z a b false)

/-- Lift an assignment `s'` on `P'` back to an assignment on `P` via `bestBitForY`
(`main.tex:434, 466`). -/
def liftAssign (P : Profile) (y : ℕ) (s' : ℕ → Bool) : ℕ → Bool :=
  fun u => if u == y then bestBitForY P y s' else s' (shrinkIdx y u)

/-- Restricting a lifted assignment recovers `s'`. -/
theorem restrictAssign_liftAssign (P : Profile) (y : ℕ) (s' : ℕ → Bool) (u : ℕ) :
    restrictAssign y (liftAssign P y s') u = s' u := by
  unfold restrictAssign liftAssign
  have hne : (expandIdx y u == y) = false := beq_false_of_ne (expandIdx_ne y u)
  simp only [hne, Bool.false_eq_true, ↓reduceIte, shrinkIdx_expandIdx]

/-- Below the eliminated index `y`, `restrictAssign y s` agrees with `s`. -/
theorem restrictAssign_of_lt {y u : ℕ} (h : u < y) (s : ℕ → Bool) :
    restrictAssign y s u = s u := by
  unfold restrictAssign expandIdx
  simp [h]

/-- At or above the eliminated index `y`, `restrictAssign y s` shifts indices up by `1`. -/
theorem restrictAssign_of_le {y u : ℕ} (h : y ≤ u) (s : ℕ → Bool) :
    restrictAssign y s u = s (u + 1) := by
  unfold restrictAssign expandIdx
  have hnot : ¬u < y := by omega
  simp [hnot]

private theorem getElem_take_append_drop_succ {α : Type*} (l : List α) {y j : ℕ}
    (hy : y < l.length) (hj : j < l.length - 1) :
    (l.take y ++ l.drop (y + 1))[j]'(by simp; omega) = l[expandIdx y j]'(by
      have := expandIdx_lt hy hj; omega) := by
  by_cases hlt : j < y
  · have htake : j < (l.take y).length := by simp; omega
    have hexp : expandIdx y j = j := by simp [expandIdx, hlt]
    rw [List.getElem_append_left htake, List.getElem_take]
    simp only [hexp]
  · have hge : (l.take y).length ≤ j := by simp; omega
    have hlt' : (l.take y).length = y := by simp; omega
    have hexp : expandIdx y j = j + 1 := by simp [expandIdx, hlt]
    rw [List.getElem_append_right hge, List.getElem_drop]
    have hidx : y + 1 + (j - (l.take y).length) = expandIdx y j := by omega
    simp only [hidx]

private theorem getElem_elimOrigVoter (y : ℕ) (b : List IssueBallot) {j : ℕ}
    (hy : y < b.length) (hj : j < (elimOrigVoter y b).length) :
    (elimOrigVoter y b)[j] =
      if (b[expandIdx y j]'(expandIdx_lt hy (by
          simp only [elimOrigVoter, List.length_map, List.length_append, List.length_take,
            List.length_drop] at hj; omega))).preds.contains y then alwaysSatBallot
      else ⟨(b[expandIdx y j]'(expandIdx_lt hy (by
          simp only [elimOrigVoter, List.length_map, List.length_append, List.length_take,
            List.length_drop] at hj; omega))).preds.map (shrinkIdx y),
            (b[expandIdx y j]'(expandIdx_lt hy (by
          simp only [elimOrigVoter, List.length_map, List.length_append, List.length_take,
            List.length_drop] at hj; omega))).approved⟩ := by
  have hjb : j < b.length - 1 := by
    simp only [elimOrigVoter, List.length_map, List.length_append, List.length_take,
      List.length_drop] at hj
    omega
  simp only [elimOrigVoter, List.getElem_map]
  rw [getElem_take_append_drop_succ b hy hjb]

private theorem elimOrigVoter_wellFormed {P : Profile} (hP : P.WellFormed)
    {b : List IssueBallot} (hb : b ∈ P.ballots) {y : ℕ} (hy : y < P.numIssues) :
    (elimOrigVoter y b).length = P.numIssues - 1 ∧
    ∀ (j : ℕ) (hj : j < (elimOrigVoter y b).length),
      ((elimOrigVoter y b)[j].preds).Nodup ∧
      (∀ u ∈ (elimOrigVoter y b)[j].preds, u < P.numIssues - 1 ∧ u ≠ j) ∧
      (∀ td ∈ (elimOrigVoter y b)[j].approved,
        td.1.length = (elimOrigVoter y b)[j].preds.length) := by
  have hblen : b.length = P.numIssues := hP.ballot_length hb
  have hlen : (elimOrigVoter y b).length = P.numIssues - 1 := by
    simp only [elimOrigVoter, List.length_map, List.length_append, List.length_take,
      List.length_drop, hblen]
    omega
  refine ⟨hlen, fun j hj => ?_⟩
  have hj' : j < P.numIssues - 1 := hlen ▸ hj
  have hyb : y < b.length := hblen.symm ▸ hy
  have hexp_lt : expandIdx y j < b.length := by rw [hblen]; exact expandIdx_lt hy hj'
  rw [getElem_elimOrigVoter y b hyb hj]
  split_ifs with hcont
  · refine ⟨by simp [alwaysSatBallot_preds], by simp [alwaysSatBallot_preds], ?_⟩
    intro td htd
    rw [alwaysSatBallot_approved] at htd
    rw [alwaysSatBallot_preds]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htd
    rcases htd with rfl | rfl <;> rfl
  · have hnod : (b[expandIdx y j]'hexp_lt).preds.Nodup := hP.preds_nodup hb hexp_lt
    have hnoty : ∀ v ∈ (b[expandIdx y j]'hexp_lt).preds, v ≠ y := by
      intro v hv heq
      subst heq
      exact hcont (List.contains_iff_mem.mpr hv)
    refine ⟨?_, ?_, ?_⟩
    · exact hnod.map_on fun v₁ hv₁ v₂ hv₂ heq =>
        shrinkIdx_inj (hnoty v₁ hv₁) (hnoty v₂ hv₂) heq
    · intro u hu
      rw [List.mem_map] at hu
      rcases hu with ⟨v, hv, rfl⟩
      have hv_lt : v < P.numIssues := hP.preds_lt hb hexp_lt hv
      have hv_ne_exp : v ≠ expandIdx y j := hP.preds_ne hb hexp_lt hv
      refine ⟨shrinkIdx_lt hy hv_lt (hnoty v hv), fun heq => ?_⟩
      have := congrArg (expandIdx y) heq
      rw [expandIdx_shrinkIdx (hnoty v hv)] at this
      exact hv_ne_exp this
    · intro td htd
      simp only [List.length_map]
      exact hP.approved_length hb hexp_lt htd

private theorem uncondPenaltyVoter_wellFormed {m' x' : ℕ} (a : Bool) :
    (uncondPenaltyVoter m' x' a).length = m' ∧
    ∀ (j : ℕ) (hj : j < (uncondPenaltyVoter m' x' a).length),
      ((uncondPenaltyVoter m' x' a)[j].preds).Nodup ∧
      (∀ u ∈ (uncondPenaltyVoter m' x' a)[j].preds, u < m' ∧ u ≠ j) ∧
      (∀ td ∈ (uncondPenaltyVoter m' x' a)[j].approved,
        td.1.length = (uncondPenaltyVoter m' x' a)[j].preds.length) := by
  refine ⟨by simp [uncondPenaltyVoter], fun j hj => ?_⟩
  simp only [uncondPenaltyVoter, List.getElem_map, List.getElem_range]
  split_ifs
  · refine ⟨List.nodup_nil, by simp, fun td htd => ?_⟩
    simp only [List.mem_singleton] at htd
    rw [htd]
    rfl
  · refine ⟨by simp [alwaysSatBallot_preds], by simp [alwaysSatBallot_preds], fun td htd => ?_⟩
    rw [alwaysSatBallot_approved] at htd
    rw [alwaysSatBallot_preds]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htd
    rcases htd with rfl | rfl <;> rfl

private theorem pairPenaltyVoter_wellFormed {m' x' z' : ℕ}
    (hx' : x' < m') (hxz' : x' ≠ z') (a b : Bool) :
    (pairPenaltyVoter m' x' z' a b).length = m' ∧
    ∀ (j : ℕ) (hj : j < (pairPenaltyVoter m' x' z' a b).length),
      ((pairPenaltyVoter m' x' z' a b)[j].preds).Nodup ∧
      (∀ u ∈ (pairPenaltyVoter m' x' z' a b)[j].preds, u < m' ∧ u ≠ j) ∧
      (∀ td ∈ (pairPenaltyVoter m' x' z' a b)[j].approved,
        td.1.length = (pairPenaltyVoter m' x' z' a b)[j].preds.length) := by
  refine ⟨by simp [pairPenaltyVoter], fun j hj => ?_⟩
  simp only [pairPenaltyVoter, List.getElem_map, List.getElem_range]
  split_ifs with heq
  · have hjz : j = z' := beq_iff_eq.mp heq
    subst hjz
    refine ⟨by simp, fun u hu => ?_, fun td htd => ?_⟩
    · simp only [List.mem_singleton] at hu; subst hu; exact ⟨hx', hxz'⟩
    · have hmem := (List.mem_filter.mp htd).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨by simp [alwaysSatBallot_preds], by simp [alwaysSatBallot_preds], fun td htd => ?_⟩
    rw [alwaysSatBallot_approved] at htd
    rw [alwaysSatBallot_preds]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at htd
    rcases htd with rfl | rfl <;> rfl

private theorem elimProfile_eq_case1 {P : Profile} {y : ℕ}
    (h0 : (undirNeighbors P y).length = 0) :
    elimProfile P y = ⟨P.numIssues - 1, P.ballots.map (elimOrigVoter y)⟩ := by
  simp only [elimProfile, h0, beq_self_eq_true, ↓reduceIte]

private theorem elimProfile_eq_case2 {P : Profile} {y : ℕ}
    (h1 : (undirNeighbors P y).length = 1) :
    let m' := P.numIssues - 1
    let x := (undirNeighbors P y).headD 0
    let x' := shrinkIdx y x
    elimProfile P y =
      ⟨m', P.ballots.map (elimOrigVoter y) ++
        List.replicate (cStar1 P y x false) (uncondPenaltyVoter m' x' false) ++
        List.replicate (cStar1 P y x true) (uncondPenaltyVoter m' x' true)⟩ := by
  have h10 : ((1 : ℕ) == 0) = false := rfl
  simp only [elimProfile, h1, h10, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

private theorem elimProfile_eq_case3 {P : Profile} {y : ℕ}
    (h2 : (undirNeighbors P y).length = 2) :
    let m' := P.numIssues - 1
    let x := (undirNeighbors P y).getD 0 0
    let z := (undirNeighbors P y).getD 1 0
    let x' := shrinkIdx y x
    let z' := shrinkIdx y z
    elimProfile P y =
      ⟨m', P.ballots.map (elimOrigVoter y) ++
        List.replicate (cStar2 P y x z false false) (pairPenaltyVoter m' x' z' false false) ++
        List.replicate (cStar2 P y x z false true) (pairPenaltyVoter m' x' z' false true) ++
        List.replicate (cStar2 P y x z true false) (pairPenaltyVoter m' x' z' true false) ++
        List.replicate (cStar2 P y x z true true) (pairPenaltyVoter m' x' z' true true)⟩ := by
  have h20 : ((2 : ℕ) == 0) = false := rfl
  have h21 : ((2 : ℕ) == 1) = false := rfl
  simp only [elimProfile, h2, h20, h21, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]

/-- Number of issues of `elimProfile P y` when `|N(y)| ≤ 2`. -/
theorem elimProfile_numIssues {P : Profile} {y : ℕ} (hdeg : (undirNeighbors P y).length ≤ 2) :
    (elimProfile P y).numIssues = P.numIssues - 1 := by
  have hcases : (undirNeighbors P y).length = 0 ∨ (undirNeighbors P y).length = 1 ∨
      (undirNeighbors P y).length = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [elimProfile_eq_case1 h0]
  · rw [elimProfile_eq_case2 h1]
  · rw [elimProfile_eq_case3 h2]

private theorem case3_neighbors_spec {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (h2 : (undirNeighbors P y.val).length = 2) :
    let x := (undirNeighbors P y.val).getD 0 0
    let z := (undirNeighbors P y.val).getD 1 0
    ∃ (hx : x < P.numIssues) (hz : z < P.numIssues),
      P.globalUndirGraph.Adj y ⟨x, hx⟩ ∧
      P.globalUndirGraph.Adj y ⟨z, hz⟩ ∧
      x ≠ y.val ∧ z ≠ y.val ∧ x ≠ z := by
  intro x z
  have hnod : (undirNeighbors P y.val).Nodup := undirNeighbors_nodup P y.val
  have hx_eq : x = (undirNeighbors P y.val)[0]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hz_eq : z = (undirNeighbors P y.val)[1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  have hx_mem : x ∈ undirNeighbors P y.val := hx_eq ▸ List.getElem_mem (by omega)
  have hz_mem : z ∈ undirNeighbors P y.val := hz_eq ▸ List.getElem_mem (by omega)
  obtain ⟨hx, hadjx⟩ := (mem_undirNeighbors_iff hP y x).mp hx_mem
  obtain ⟨hz, hadjz⟩ := (mem_undirNeighbors_iff hP y z).mp hz_mem
  have hx_ne : x ≠ y.val := fun h => hadjx.ne (Fin.ext h.symm)
  have hz_ne : z ≠ y.val := fun h => hadjz.ne (Fin.ext h.symm)
  have hxz : x ≠ z := by
    rw [hx_eq, hz_eq]
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnod
    have hfin := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩) heq
    simp at hfin
  exact ⟨hx, hz, hadjx, hadjz, hx_ne, hz_ne, hxz⟩

/-- **Lemma 3 (well-formedness)**: `elimProfile P y` is well-formed whenever `P` is well-formed
and `|N(y)| ≤ 2`. -/
theorem elimProfile_wellFormed {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (hdeg : (undirNeighbors P y.val).length ≤ 2) :
    (elimProfile P y.val).WellFormed := by
  rw [Profile.wellFormed_iff]
  have hcases : (undirNeighbors P y.val).length = 0 ∨ (undirNeighbors P y.val).length = 1 ∨
      (undirNeighbors P y.val).length = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [elimProfile_eq_case1 h0]
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨b₀, hb₀, rfl⟩
    exact elimOrigVoter_wellFormed hP hb₀ y.isLt
  · rw [elimProfile_eq_case2 h1]
    intro b hb
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
    rcases hb with (⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact elimOrigVoter_wellFormed hP hb₀ y.isLt
    · exact uncondPenaltyVoter_wellFormed false
    · exact uncondPenaltyVoter_wellFormed true
  · rw [elimProfile_eq_case3 h2]
    obtain ⟨hx, _hz, _hadjx, _hadjz, hx_ne, hz_ne, hxz⟩ := case3_neighbors_spec hP y h2
    have hx'_lt : shrinkIdx y.val ((undirNeighbors P y.val).getD 0 0) < P.numIssues - 1 :=
      shrinkIdx_lt y.isLt hx hx_ne
    have hxz'_ne : shrinkIdx y.val ((undirNeighbors P y.val).getD 0 0) ≠
        shrinkIdx y.val ((undirNeighbors P y.val).getD 1 0) :=
      fun h => hxz (shrinkIdx_inj hx_ne hz_ne h)
    intro b hb
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
    rcases hb with (((⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact elimOrigVoter_wellFormed hP hb₀ y.isLt
    · exact pairPenaltyVoter_wellFormed hx'_lt hxz'_ne false false
    · exact pairPenaltyVoter_wellFormed hx'_lt hxz'_ne false true
    · exact pairPenaltyVoter_wellFormed hx'_lt hxz'_ne true false
    · exact pairPenaltyVoter_wellFormed hx'_lt hxz'_ne true true

/-- **Lemma 3 (in-degree preservation)**: `elimProfile P y` preserves `Δ_i ≤ 1`. -/
theorem elimProfile_inDegreeLe_one {P : Profile} (hdeg1 : P.InDegreeLe 1)
    (y : ℕ) (hdegN : (undirNeighbors P y).length ≤ 2) :
    (elimProfile P y).InDegreeLe 1 := by
  rw [Profile.inDegreeLe_iff]
  have horig : ∀ b ∈ P.ballots, ∀ ib ∈ elimOrigVoter y b, ib.preds.length ≤ 1 := by
    intro b hb ib hib
    unfold elimOrigVoter at hib
    rw [List.mem_map] at hib
    rcases hib with ⟨ib₀, hib₀, rfl⟩
    have hib₀_mem : ib₀ ∈ b := by
      rw [List.mem_append] at hib₀
      rcases hib₀ with h | h
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    split_ifs
    · simp [alwaysSatBallot_preds]
    · simp only [List.length_map]
      exact hdeg1.preds_length_le hb hib₀_mem
  have hunc : ∀ (m' x' : ℕ) (a : Bool), ∀ ib ∈ uncondPenaltyVoter m' x' a, ib.preds.length ≤ 1 := by
    intro m' x' a ib hib
    unfold uncondPenaltyVoter at hib
    rw [List.mem_map] at hib
    rcases hib with ⟨j, _, rfl⟩
    split_ifs <;> simp [alwaysSatBallot_preds]
  have hpair : ∀ (m' x' z' : ℕ) (a b : Bool),
      ∀ ib ∈ pairPenaltyVoter m' x' z' a b, ib.preds.length ≤ 1 := by
    intro m' x' z' a b ib hib
    unfold pairPenaltyVoter at hib
    rw [List.mem_map] at hib
    rcases hib with ⟨j, _, rfl⟩
    split_ifs <;> simp [alwaysSatBallot_preds]
  have hcases : (undirNeighbors P y).length = 0 ∨ (undirNeighbors P y).length = 1 ∨
      (undirNeighbors P y).length = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [elimProfile_eq_case1 h0]
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨b₀, hb₀, rfl⟩
    exact horig b₀ hb₀
  · rw [elimProfile_eq_case2 h1]
    intro b hb
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
    rcases hb with (⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact horig b₀ hb₀
    · exact hunc _ _ _
    · exact hunc _ _ _
  · rw [elimProfile_eq_case3 h2]
    intro b hb
    simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
    rcases hb with (((⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · exact horig b₀ hb₀
    · exact hpair _ _ _ _ _
    · exact hpair _ _ _ _ _
    · exact hpair _ _ _ _ _
    · exact hpair _ _ _ _ _

/-- **Lemma 3 (voter growth bound, `main.tex:466`)**: eliminating one vertex adds at most
`O(n)` new voters (specifically `(elimProfile P y).numVoters ≤ 21 * P.numVoters`). -/
theorem elimProfile_numVoters_le (P : Profile) (y : ℕ) :
    (elimProfile P y).numVoters ≤ 21 * P.numVoters := by
  have hc1 : ∀ x a, cStar1 P y x a ≤ 3 * P.numVoters := fun x a => by
    unfold cStar1 case2Term
    have := uncondCost_le_numVoters P y false
    have := edgeCost_le_numVoters P x y a false
    have := edgeCost_le_numVoters P y x false a
    exact (Nat.min_le_left _ _).trans (by omega)
  have hc2 : ∀ x z a b, cStar2 P y x z a b ≤ 5 * P.numVoters := fun x z a b => by
    unfold cStar2 case3Term
    have := uncondCost_le_numVoters P y false
    have := edgeCost_le_numVoters P x y a false
    have := edgeCost_le_numVoters P y x false a
    have := edgeCost_le_numVoters P z y b false
    have := edgeCost_le_numVoters P y z false b
    exact (Nat.min_le_left _ _).trans (by omega)
  change (elimProfile P y).ballots.length ≤ 21 * P.ballots.length
  unfold elimProfile
  dsimp only
  split_ifs
  · simp; omega
  · simp only [List.length_append, List.length_map, List.length_replicate]
    have h1 : cStar1 P y ((undirNeighbors P y).headD 0) false ≤ 3 * P.ballots.length :=
      hc1 ((undirNeighbors P y).headD 0) false
    have h2 : cStar1 P y ((undirNeighbors P y).headD 0) true ≤ 3 * P.ballots.length :=
      hc1 ((undirNeighbors P y).headD 0) true
    omega
  · simp only [List.length_append, List.length_map, List.length_replicate]
    have h1 : cStar2 P y ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0)
        false false ≤ 5 * P.ballots.length :=
      hc2 ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0) false false
    have h2 : cStar2 P y ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0)
        false true ≤ 5 * P.ballots.length :=
      hc2 ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0) false true
    have h3 : cStar2 P y ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0)
        true false ≤ 5 * P.ballots.length :=
      hc2 ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0) true false
    have h4 : cStar2 P y ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0)
        true true ≤ 5 * P.ballots.length :=
      hc2 ((undirNeighbors P y).getD 0 0) ((undirNeighbors P y).getD 1 0) true true
    omega
  · omega

/-- **Lemma 3 (graph minor and treewidth preservation, `main.tex:440, 457, 491`)**: the
undirected global dependency graph of `elimProfile P y` is a minor of `P.globalUndirGraph`. -/
theorem elimProfile_undirGraph_isMinor {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (hdeg : (undirNeighbors P y.val).length ≤ 2) :
    SimpleGraph.IsMinor (elimProfile P y.val).globalUndirGraph P.globalUndirGraph := by
  have hwf' := elimProfile_wellFormed hP y hdeg
  have hnum := elimProfile_numIssues hdeg
  let f : Fin (elimProfile P y.val).numIssues → Fin P.numIssues :=
    fun w => ⟨expandIdx y.val w.val, expandIdx_lt y.isLt (hnum ▸ w.isLt)⟩
  have hf_inj : Function.Injective f := fun a b h =>
    Fin.ext (expandIdx_injective y.val (congrArg Fin.val h))
  have hf_ne : ∀ w, f w ≠ y := fun w h => expandIdx_ne y.val w.val (congrArg Fin.val h)
  have horig_dep : ∀ {b₀ : List IssueBallot} (hb₀ : b₀ ∈ P.ballots)
      {u v : Fin (elimProfile P y.val).numIssues}
      (hv : v.val < (elimOrigVoter y.val b₀).length),
      u.val ∈ (elimOrigVoter y.val b₀)[v.val].preds →
      P.globalDepAdj (f u) (f v) := by
    intro b₀ hb₀ u v hv hmem
    have hblen : b₀.length = P.numIssues := hP.ballot_length hb₀
    have hyb : y.val < b₀.length := hblen.symm ▸ y.isLt
    have hexp_lt : expandIdx y.val v.val < b₀.length := by rw [hblen]; exact (f v).isLt
    rw [getElem_elimOrigVoter y.val b₀ hyb hv] at hmem
    split_ifs at hmem with hcont
    · simp [alwaysSatBallot_preds] at hmem
    · rw [List.mem_map] at hmem
      rcases hmem with ⟨w, hw, hshrink⟩
      have hw_ne : w ≠ y.val := fun heq => hcont (List.contains_iff_mem.mpr (heq ▸ hw))
      have hw_eq : w = expandIdx y.val u.val := by
        rw [← expandIdx_shrinkIdx hw_ne, hshrink]
      rw [Profile.globalDepAdj_iff]
      exact ⟨b₀, hb₀, hexp_lt, by simpa only [f, ← hw_eq] using hw⟩
  have hcases : (undirNeighbors P y.val).length = 0 ∨ (undirNeighbors P y.val).length = 1 ∨
      (undirNeighbors P y.val).length = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · refine isMinor_of_elimVertex_le_two hf_inj hf_ne (Or.inl fun u v hadj => ?_)
    have hdep := ((elimProfile P y.val).globalUndirGraph_adj_iff hwf' u v).mp hadj
    refine (P.globalUndirGraph_adj_iff hP (f u) (f v)).mpr ?_
    rcases hdep with h | h <;> rw [Profile.globalDepAdj_iff] at h
    · rcases h with ⟨b, hb, hv, hmem⟩
      rw [elimProfile_eq_case1 h0] at hb
      rw [List.mem_map] at hb
      rcases hb with ⟨b₀, hb₀, rfl⟩
      exact Or.inl (horig_dep hb₀ hv hmem)
    · rcases h with ⟨b, hb, hu, hmem⟩
      rw [elimProfile_eq_case1 h0] at hb
      rw [List.mem_map] at hb
      rcases hb with ⟨b₀, hb₀, rfl⟩
      exact Or.inr (horig_dep hb₀ hu hmem)
  · refine isMinor_of_elimVertex_le_two hf_inj hf_ne (Or.inl fun u v hadj => ?_)
    have hdep := ((elimProfile P y.val).globalUndirGraph_adj_iff hwf' u v).mp hadj
    refine (P.globalUndirGraph_adj_iff hP (f u) (f v)).mpr ?_
    have hunc_empty : ∀ (m' x' : ℕ) (a : Bool) (w : ℕ)
        (hw : w < (uncondPenaltyVoter m' x' a).length),
        (uncondPenaltyVoter m' x' a)[w].preds = [] := by
      intro m' x' a w hw
      simp only [uncondPenaltyVoter, List.getElem_map, List.getElem_range]
      split_ifs
      · rfl
      · exact alwaysSatBallot_preds
    rcases hdep with h | h <;> rw [Profile.globalDepAdj_iff] at h
    · rcases h with ⟨b, hb, hv, hmem⟩
      rw [elimProfile_eq_case2 h1] at hb
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
      rcases hb with (⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inl (horig_dep hb₀ hv hmem)
      · rw [hunc_empty] at hmem; simp at hmem
      · rw [hunc_empty] at hmem; simp at hmem
    · rcases h with ⟨b, hb, hu, hmem⟩
      rw [elimProfile_eq_case2 h1] at hb
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
      rcases hb with (⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inr (horig_dep hb₀ hu hmem)
      · rw [hunc_empty] at hmem; simp at hmem
      · rw [hunc_empty] at hmem; simp at hmem
  · obtain ⟨hx, hz, hadjx, hadjz, hx_ne, hz_ne, hxz⟩ := case3_neighbors_spec hP y h2
    let x := (undirNeighbors P y.val).getD 0 0
    let z := (undirNeighbors P y.val).getD 1 0
    let x₀ : Fin (elimProfile P y.val).numIssues :=
      ⟨shrinkIdx y.val x, hnum.symm ▸ shrinkIdx_lt y.isLt hx hx_ne⟩
    let z₀ : Fin (elimProfile P y.val).numIssues :=
      ⟨shrinkIdx y.val z, hnum.symm ▸ shrinkIdx_lt y.isLt hz hz_ne⟩
    have hfx₀ : f x₀ = ⟨x, hx⟩ := Fin.ext (expandIdx_shrinkIdx hx_ne)
    have hfz₀ : f z₀ = ⟨z, hz⟩ := Fin.ext (expandIdx_shrinkIdx hz_ne)
    have hx₀z₀ : x₀ ≠ z₀ := fun h => hxz (shrinkIdx_inj hx_ne hz_ne (congrArg Fin.val h))
    refine isMinor_of_elimVertex_le_two hf_inj hf_ne
      (Or.inr ⟨x₀, z₀, hx₀z₀, hfx₀ ▸ hadjx.symm, hfz₀ ▸ hadjz.symm, fun u v hadj => ?_⟩)
    have hpair_edge : ∀ (a b : Bool) (u' v' : Fin (elimProfile P y.val).numIssues)
        (hv' : v'.val < (pairPenaltyVoter (P.numIssues - 1) x₀.val z₀.val a b).length),
        u'.val ∈ (pairPenaltyVoter (P.numIssues - 1) x₀.val z₀.val a b)[v'.val].preds →
        u' = x₀ ∧ v' = z₀ := by
      intro a b u' v' hv' hmem
      simp only [pairPenaltyVoter, List.getElem_map, List.getElem_range] at hmem
      split_ifs at hmem with heq
      · simp only [List.mem_singleton] at hmem
        exact ⟨Fin.ext hmem, Fin.ext (beq_iff_eq.mp heq)⟩
      · simp [alwaysSatBallot_preds] at hmem
    have hdep := ((elimProfile P y.val).globalUndirGraph_adj_iff hwf' u v).mp hadj
    rcases hdep with h | h <;> rw [Profile.globalDepAdj_iff] at h
    · rcases h with ⟨b, hb, hv, hmem⟩
      rw [elimProfile_eq_case3 h2] at hb
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
      rcases hb with (((⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inl ((P.globalUndirGraph_adj_iff hP (f u) (f v)).mpr
          (Or.inl (horig_dep hb₀ hv hmem)))
      · exact Or.inr (Or.inl (hpair_edge false false u v hv hmem))
      · exact Or.inr (Or.inl (hpair_edge false true u v hv hmem))
      · exact Or.inr (Or.inl (hpair_edge true false u v hv hmem))
      · exact Or.inr (Or.inl (hpair_edge true true u v hv hmem))
    · rcases h with ⟨b, hb, hu, hmem⟩
      rw [elimProfile_eq_case3 h2] at hb
      simp only [List.mem_append, List.mem_map, List.mem_replicate] at hb
      rcases hb with (((⟨b₀, hb₀, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact Or.inl ((P.globalUndirGraph_adj_iff hP (f u) (f v)).mpr
          (Or.inr (horig_dep hb₀ hu hmem)))
      · exact Or.inr (Or.inr (hpair_edge false false v u hu hmem |>.symm))
      · exact Or.inr (Or.inr (hpair_edge false true v u hu hmem |>.symm))
      · exact Or.inr (Or.inr (hpair_edge true false v u hu hmem |>.symm))
      · exact Or.inr (Or.inr (hpair_edge true true v u hu hmem |>.symm))

/-- **Lemma 3 (treewidth monotonicity, `main.tex:491`)**:
`(elimProfile P y).globalUndirGraph.treewidth ≤ P.globalUndirGraph.treewidth`. -/
theorem elimProfile_treewidth_le {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (hdeg : (undirNeighbors P y.val).length ≤ 2) :
    (elimProfile P y.val).globalUndirGraph.treewidth ≤ P.globalUndirGraph.treewidth :=
  (elimProfile_undirGraph_isMinor hP y hdeg).treewidth_le

/-! ### Exact cost preservation and Claim 2 (`cl:sameopt2`, `main.tex:424-462`) -/

private theorem origTransformed_dissat {P : Profile} (hP : P.WellFormed) (hdeg1 : P.InDegreeLe 1)
    (y : Fin P.numIssues) (s' : ℕ → Bool) (k : Bool) :
    let s : ℕ → Bool := fun u => if u == y.val then k else s' (shrinkIdx y.val u)
    P.totalDissat s =
      ((P.ballots.map (elimOrigVoter y.val)).map fun b => voterDissat b s').sum +
        (uncondCost P y.val k +
          ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
            (edgeCost P u.val y.val (s u.val) k + edgeCost P y.val u.val k (s u.val))) := by
  intro s
  have hsy : s y.val = k := by simp [s]
  have hs_exp : ∀ j : ℕ, s (expandIdx y.val j) = s' j := fun j => by
    simp [s, expandIdx_ne, shrinkIdx_expandIdx]
  have hvoter : ∀ b ∈ P.ballots,
      voterDissat b s =
        voterDissat (elimOrigVoter y.val b) s' +
          ((if (b.getD y.val default).preds.isEmpty &&
              !(b.getD y.val default).approved.contains ([], k) then 1 else 0) +
           ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
            ((if ((b.getD y.val default).preds == [u.val]) &&
                !(b.getD y.val default).approved.contains ([s u.val], k) then 1 else 0) +
             (if ((b.getD u.val default).preds == [y.val]) &&
                !(b.getD u.val default).approved.contains ([k], s u.val) then 1 else 0))) := by
    intro b hb
    have hblen : b.length = P.numIssues := hP.ballot_length hb
    have helimlen : (elimOrigVoter y.val b).length = P.numIssues - 1 :=
      (elimOrigVoter_wellFormed hP hb y.isLt).1
    rw [voterDissat_eq_sum, voterDissat_eq_sum]
    have hL : (∑ j : Fin b.length, if b[j].isDissatisfied s j.val then 1 else 0) =
        ∑ j : Fin P.numIssues,
          if (b.getD j.val default).isDissatisfied s j.val then 1 else 0 := by
      refine Finset.sum_equiv (finCongr hblen) (by simp) fun j _ => ?_
      simp only [finCongr_apply, Fin.val_cast, List.getD_eq_getElem _ _ j.isLt, Fin.getElem_fin]
    rw [hL, ← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have hy_term :
        (if (b.getD y.val default).isDissatisfied s y.val then 1 else 0) =
          (if (b.getD y.val default).preds.isEmpty &&
              !(b.getD y.val default).approved.contains ([], k) then 1 else 0) +
          ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
            if ((b.getD y.val default).preds == [u.val]) &&
                !(b.getD y.val default).approved.contains ([s u.val], k) then 1 else 0 := by
      have hyb : y.val < b.length := hblen.symm ▸ y.isLt
      rw [List.getD_eq_getElem _ _ hyb, IssueBallot.isDissatisfied_eq_not_contains, hsy]
      have hdeg_y : b[y.val].preds.length ≤ 1 := hdeg1.preds_length_le hb (List.getElem_mem hyb)
      cases hp : b[y.val].preds with
      | nil =>
        have hz : ∀ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
            (if (([] : List ℕ) == [u.val]) && !b[y.val].approved.contains ([s u.val], k)
              then 1 else 0) = 0 := fun u _ => by simp
        rw [Finset.sum_eq_zero hz]
        simp
      | cons w rest =>
        have hrest : rest = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hp] at hdeg_y; simpa using hdeg_y)
        subst hrest
        have hw_lt : w < P.numIssues := hP.preds_lt hb hyb (by rw [hp]; exact List.mem_cons_self ..)
        have hw_ne : w ≠ y.val := hP.preds_ne hb hyb (by rw [hp]; exact List.mem_cons_self ..)
        have hmem_erase : (⟨w, hw_lt⟩ : Fin P.numIssues) ∈
            (Finset.univ : Finset (Fin P.numIssues)).erase y :=
          Finset.mem_erase.mpr ⟨fun h => hw_ne (congrArg Fin.val h), Finset.mem_univ _⟩
        rw [Finset.sum_eq_single ⟨w, hw_lt⟩]
        · simp
        · intro u _ hne
          have hnev : w ≠ u.val := fun h => hne (Fin.ext h.symm)
          simp [hnev]
        · intro h; exact absurd hmem_erase h
    have hR :
        (∑ j : Fin (elimOrigVoter y.val b).length,
          if (elimOrigVoter y.val b)[j].isDissatisfied s' j.val then 1 else 0) =
        ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
          if (b.getD u.val default).preds.contains y.val then 0
          else if (b.getD u.val default).isDissatisfied s u.val then 1 else 0 := by
      refine Finset.sum_bij (fun j _ => ⟨expandIdx y.val j.val,
          expandIdx_lt y.isLt (helimlen ▸ j.isLt)⟩) ?_ ?_ ?_ ?_
      · intro j _
        exact Finset.mem_erase.mpr
          ⟨fun h => expandIdx_ne y.val j.val (congrArg Fin.val h), Finset.mem_univ _⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext (expandIdx_injective y.val (congrArg Fin.val h))
      · intro u hu
        have hne : u.val ≠ y.val := fun h => (Finset.mem_erase.mp hu).1 (Fin.ext h)
        have hlt : shrinkIdx y.val u.val < (elimOrigVoter y.val b).length := by
          rw [helimlen]; exact shrinkIdx_lt y.isLt u.isLt hne
        exact ⟨⟨shrinkIdx y.val u.val, hlt⟩, Finset.mem_univ _,
          Fin.ext (expandIdx_shrinkIdx hne)⟩
      · intro j _
        have hyb : y.val < b.length := hblen.symm ▸ y.isLt
        have hexp_lt : expandIdx y.val j.val < b.length := by
          rw [hblen]; exact expandIdx_lt y.isLt (helimlen ▸ j.isLt)
        rw [Fin.getElem_fin, getElem_elimOrigVoter y.val b hyb j.isLt,
          List.getD_eq_getElem _ _ hexp_lt]
        by_cases hcont : (b[expandIdx y.val j.val]'hexp_lt).preds.contains y.val
        · simp only [hcont, ↓reduceIte, alwaysSatBallot_isDissatisfied, Bool.false_eq_true]
        · have hcont' : (b[expandIdx y.val j.val]'hexp_lt).preds.contains y.val = false :=
            Bool.eq_false_iff.mpr hcont
          simp only [hcont', Bool.false_eq_true, ↓reduceIte]
          congr 2
          rw [IssueBallot.isDissatisfied_eq_not_contains,
            IssueBallot.isDissatisfied_eq_not_contains, hs_exp]
          have hmap : ((b[expandIdx y.val j.val]'hexp_lt).preds.map (shrinkIdx y.val)).map s' =
              (b[expandIdx y.val j.val]'hexp_lt).preds.map s := by
            rw [List.map_map]
            refine List.map_congr_left fun w hw => ?_
            have hw_ne : w ≠ y.val := fun heq => hcont (List.contains_iff_mem.mpr (heq ▸ hw))
            simp [s, hw_ne]
          rw [hmap]
    have hu_split : ∀ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
        (if (b.getD u.val default).isDissatisfied s u.val then 1 else 0) =
          (if (b.getD u.val default).preds.contains y.val then 0
            else if (b.getD u.val default).isDissatisfied s u.val then 1 else 0) +
          (if ((b.getD u.val default).preds == [y.val]) &&
              !(b.getD u.val default).approved.contains ([k], s u.val) then 1 else 0) := by
      intro u _hu
      have hub : u.val < b.length := hblen.symm ▸ u.isLt
      rw [List.getD_eq_getElem _ _ hub]
      have hdeg_u : b[u.val].preds.length ≤ 1 := hdeg1.preds_length_le hb (List.getElem_mem hub)
      cases hp : b[u.val].preds with
      | nil => simp
      | cons w rest =>
        have hrest : rest = [] :=
          List.eq_nil_of_length_eq_zero (by rw [hp] at hdeg_u; simpa using hdeg_u)
        subst hrest
        by_cases hwy : w = y.val
        · subst hwy
          rw [IssueBallot.isDissatisfied_eq_not_contains, hp]
          simp [hsy]
        · have hne_b : (w == y.val) = false := beq_false_of_ne hwy
          simp [Ne.symm hwy, hne_b]
    rw [hy_term, hR, Finset.sum_congr rfl hu_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
    omega
  rw [P.totalDissat_eq_sum]
  have hsum_orig :
      ((P.ballots.map (elimOrigVoter y.val)).map fun b => voterDissat b s').sum =
        ∑ i : Fin P.numVoters, voterDissat (elimOrigVoter y.val P.ballots[i]) s' := by
    rw [List.map_map]
    change (P.ballots.map fun b => voterDissat (elimOrigVoter y.val b) s').sum =
      ∑ i : Fin P.ballots.length, voterDissat (elimOrigVoter y.val P.ballots[i.val]) s'
    rw [Fin.sum_univ_fun_getElem P.ballots (fun b => voterDissat (elimOrigVoter y.val b) s')]
  rw [hsum_orig]
  have hvoter_i : ∀ i : Fin P.numVoters,
      voterDissat P.ballots[i] s =
        voterDissat (elimOrigVoter y.val P.ballots[i]) s' +
          ((if (P.ballots[i].getD y.val default).preds.isEmpty &&
              !(P.ballots[i].getD y.val default).approved.contains ([], k) then 1 else 0) +
           ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
            ((if ((P.ballots[i].getD y.val default).preds == [u.val]) &&
                !(P.ballots[i].getD y.val default).approved.contains ([s u.val], k) then 1 else 0) +
             (if ((P.ballots[i].getD u.val default).preds == [y.val]) &&
                !(P.ballots[i].getD u.val default).approved.contains ([k], s u.val)
              then 1 else 0))) :=
    fun i => hvoter P.ballots[i] (List.getElem_mem i.isLt)
  simp_rw [hvoter_i, Finset.sum_add_distrib]
  congr 1
  congr 1
  · exact (uncondCost_eq_sum P y.val k).symm
  · congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => (edgeCost_eq_sum P u.val y.val (s u.val) k).symm
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun u _ => (edgeCost_eq_sum P y.val u.val k (s u.val)).symm

private theorem sum_y_edges_eq_case1 {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (h0 : (undirNeighbors P y.val).length = 0) (s : ℕ → Bool) (k : Bool) :
    ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
      (edgeCost P u.val y.val (s u.val) k + edgeCost P y.val u.val k (s u.val)) = 0 := by
  refine Finset.sum_eq_zero fun u _hu => ?_
  have hnot_adj : ¬P.globalUndirGraph.Adj y u := by
    intro hadj
    have hmem := (mem_undirNeighbors_iff hP y u.val).mpr ⟨u.isLt, hadj⟩
    have := List.eq_nil_of_length_eq_zero h0
    rw [this] at hmem
    simp at hmem
  have hnot_dep := mt (P.globalUndirGraph_adj_iff hP y u).mpr hnot_adj
  push Not at hnot_dep
  rw [edgeCost_eq_zero_of_not_globalDepAdj hP hnot_dep.2,
    edgeCost_eq_zero_of_not_globalDepAdj hP hnot_dep.1]
  rfl

private theorem sum_y_edges_eq_case2 {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (h1 : (undirNeighbors P y.val).length = 1) (s : ℕ → Bool) (k : Bool) :
    let x := (undirNeighbors P y.val).headD 0
    ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
      (edgeCost P u.val y.val (s u.val) k + edgeCost P y.val u.val k (s u.val)) =
      edgeCost P x y.val (s x) k + edgeCost P y.val x k (s x) := by
  intro x
  have hx_mem : x ∈ undirNeighbors P y.val := by
    cases h : undirNeighbors P y.val with
    | nil => rw [h] at h1; simp at h1
    | cons a l => simp [x, h]
  have hx_spec := (mem_undirNeighbors_iff hP y x).mp hx_mem
  have hx_ne : (⟨x, hx_spec.1⟩ : Fin P.numIssues) ≠ y := hx_spec.2.ne.symm
  rw [Finset.sum_eq_single ⟨x, hx_spec.1⟩]
  · intro u _ hne
    have hnot_adj : ¬P.globalUndirGraph.Adj y u := by
      intro hadj
      have hu_mem := (mem_undirNeighbors_iff hP y u.val).mpr ⟨u.isLt, hadj⟩
      cases h : undirNeighbors P y.val with
      | nil => rw [h] at h1; simp at h1
      | cons a l =>
        have hl : l = [] := List.eq_nil_of_length_eq_zero (by rw [h] at h1; simpa using h1)
        subst hl
        have ha : x = a := by simp [x, h]
        rw [h, List.mem_singleton] at hu_mem
        exact hne (Fin.ext (hu_mem.trans ha.symm))
    have hnot_dep := mt (P.globalUndirGraph_adj_iff hP y u).mpr hnot_adj
    push Not at hnot_dep
    rw [edgeCost_eq_zero_of_not_globalDepAdj hP hnot_dep.2,
      edgeCost_eq_zero_of_not_globalDepAdj hP hnot_dep.1]
    rfl
  · intro h; exact absurd (Finset.mem_erase.mpr ⟨hx_ne, Finset.mem_univ _⟩) h

private theorem sum_y_edges_eq_case3 {P : Profile} (hP : P.WellFormed)
    (y : Fin P.numIssues) (h2 : (undirNeighbors P y.val).length = 2) (s : ℕ → Bool) (k : Bool) :
    let x := (undirNeighbors P y.val).getD 0 0
    let z := (undirNeighbors P y.val).getD 1 0
    ∑ u ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y,
      (edgeCost P u.val y.val (s u.val) k + edgeCost P y.val u.val k (s u.val)) =
      (edgeCost P x y.val (s x) k + edgeCost P y.val x k (s x)) +
      (edgeCost P z y.val (s z) k + edgeCost P y.val z k (s z)) := by
  intro x z
  cases h : undirNeighbors P y.val with
  | nil => rw [h] at h2; simp at h2
  | cons a rest =>
    cases rest with
    | nil => rw [h] at h2; simp at h2
    | cons b tail =>
      have htail : tail = [] := List.eq_nil_of_length_eq_zero (by rw [h] at h2; simpa using h2)
      subst htail
      have hxa : x = a := by simp [x, h]
      have hzb : z = b := by simp [z, h]
      have ha_spec := (mem_undirNeighbors_iff hP y a).mp (by rw [h]; simp)
      have hb_spec := (mem_undirNeighbors_iff hP y b).mp (by rw [h]; simp)
      have hab : a ≠ b := by
        have hnod := undirNeighbors_nodup P y.val
        rw [h, List.nodup_cons] at hnod
        intro heq; exact hnod.1 (by simp [heq])
      let fa : Fin P.numIssues := ⟨a, ha_spec.1⟩
      let fb : Fin P.numIssues := ⟨b, hb_spec.1⟩
      have hfa_mem : fa ∈ (Finset.univ : Finset (Fin P.numIssues)).erase y :=
        Finset.mem_erase.mpr ⟨ha_spec.2.ne.symm, Finset.mem_univ _⟩
      have hfb_mem : fb ∈ ((Finset.univ : Finset (Fin P.numIssues)).erase y).erase fa :=
        Finset.mem_erase.mpr ⟨fun heq => hab (congrArg Fin.val heq).symm,
          Finset.mem_erase.mpr ⟨hb_spec.2.ne.symm, Finset.mem_univ _⟩⟩
      rw [← Finset.add_sum_erase _ _ hfa_mem, ← Finset.add_sum_erase _ _ hfb_mem]
      have hrest_zero :
          ∑ u ∈ (((Finset.univ : Finset (Fin P.numIssues)).erase y).erase fa).erase fb,
            (edgeCost P u.val y.val (s u.val) k + edgeCost P y.val u.val k (s u.val)) = 0 := by
        refine Finset.sum_eq_zero fun u hu => ?_
        have hne_b : u ≠ fb := (Finset.mem_erase.mp hu).1
        have hne_a : u ≠ fa := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
        have hnot_adj : ¬P.globalUndirGraph.Adj y u := by
          intro hadj
          have hu_mem := (mem_undirNeighbors_iff hP y u.val).mpr ⟨u.isLt, hadj⟩
          rw [h, List.mem_cons, List.mem_singleton] at hu_mem
          rcases hu_mem with h1 | h2
          · exact hne_a (Fin.ext h1)
          · exact hne_b (Fin.ext h2)
        have hnot_dep := mt (P.globalUndirGraph_adj_iff hP y u).mpr hnot_adj
        push Not at hnot_dep
        rw [edgeCost_eq_zero_of_not_globalDepAdj hP hnot_dep.2,
          edgeCost_eq_zero_of_not_globalDepAdj hP hnot_dep.1]
        rfl
      rw [hrest_zero, Nat.add_zero, hxa, hzb]

private theorem sum_replicate_voterDissat (k : ℕ) (v : List IssueBallot) (s : ℕ → Bool) :
    ((List.replicate k v).map fun b => voterDissat b s).sum = k * voterDissat v s := by
  simp [List.map_replicate, List.sum_replicate]

/-- **Lemma 3 (Case 1, `main.tex:424`)**: when `|N(y)| = 0`, lifting via `liftAssign` achieves
`P.totalDissat (liftAssign P y s') = (elimProfile P y).totalDissat s' + min(c(y_0), c(y_1))`,
and `OPT(P) = OPT(P') + min(c(y_0), c(y_1))`. -/
theorem elimProfile_case1_cost_and_opt {P : Profile} (hP : P.WellFormed) (hdeg1 : P.InDegreeLe 1)
    (y : Fin P.numIssues) (h0 : (undirNeighbors P y.val).length = 0) :
    (∀ s' : ℕ → Bool,
      P.totalDissat (liftAssign P y.val s') =
        (elimProfile P y.val).totalDissat s' +
          min (uncondCost P y.val false) (uncondCost P y.val true)) ∧
    (∀ s : ℕ → Bool,
      (elimProfile P y.val).totalDissat (restrictAssign y.val s) +
          min (uncondCost P y.val false) (uncondCost P y.val true) ≤ P.totalDissat s) ∧
    P.optCost = (elimProfile P y.val).optCost +
      min (uncondCost P y.val false) (uncondCost P y.val true) := by
  have hcost_k : ∀ (s' : ℕ → Bool) (k : Bool),
      P.totalDissat (fun u => if u == y.val then k else s' (shrinkIdx y.val u)) =
        (elimProfile P y.val).totalDissat s' + uncondCost P y.val k := by
    intro s' k
    have h := origTransformed_dissat hP hdeg1 y s' k
    dsimp only at h
    have hsum := sum_y_edges_eq_case1 hP y h0
      (fun u => if u == y.val then k else s' (shrinkIdx y.val u)) k
    rw [h, hsum, Nat.add_zero, Profile.totalDissat_eq_listSum, elimProfile_eq_case1 h0]
  have hlift : ∀ s' : ℕ → Bool,
      P.totalDissat (liftAssign P y.val s') =
        (elimProfile P y.val).totalDissat s' +
          min (uncondCost P y.val false) (uncondCost P y.val true) := by
    intro s'
    have h := hcost_k s' (bestBitForY P y.val s')
    change P.totalDissat (liftAssign P y.val s') = _ at h
    rw [h]
    congr 1
    unfold bestBitForY
    simp only [h0, beq_self_eq_true, ↓reduceIte]
    by_cases hlt : uncondCost P y.val true < uncondCost P y.val false
    · simp only [hlt, decide_true]; omega
    · simp only [hlt, decide_false]; omega
  have hrest : ∀ s : ℕ → Bool,
      (elimProfile P y.val).totalDissat (restrictAssign y.val s) +
          min (uncondCost P y.val false) (uncondCost P y.val true) ≤ P.totalDissat s := by
    intro s
    have hs_eq : (fun u => if u == y.val then s y.val
        else restrictAssign y.val s (shrinkIdx y.val u)) = s := by
      funext u
      by_cases huy : u = y.val
      · simp [huy]
      · have hne : (u == y.val) = false := beq_false_of_ne huy
        simp [hne, restrictAssign, expandIdx_shrinkIdx huy]
    have h := hcost_k (restrictAssign y.val s) (s y.val)
    rw [hs_eq] at h
    rw [h]
    cases s y.val
    · exact Nat.add_le_add_left (Nat.min_le_left _ _) _
    · exact Nat.add_le_add_left (Nat.min_le_right _ _) _
  refine ⟨hlift, hrest, le_antisymm ?_ ?_⟩
  · obtain ⟨s', hs'⟩ := (elimProfile P y.val).exists_optimal
    calc
      P.optCost ≤ P.totalDissat (liftAssign P y.val s') := P.optCost_le _
      _ = (elimProfile P y.val).optCost +
            min (uncondCost P y.val false) (uncondCost P y.val true) := by rw [hlift, hs']
  · obtain ⟨s, hs⟩ := P.exists_optimal
    calc
      (elimProfile P y.val).optCost +
          min (uncondCost P y.val false) (uncondCost P y.val true)
        ≤ (elimProfile P y.val).totalDissat (restrictAssign y.val s) +
            min (uncondCost P y.val false) (uncondCost P y.val true) :=
          Nat.add_le_add_right ((elimProfile P y.val).optCost_le _) _
      _ ≤ P.totalDissat s := hrest s
      _ = P.optCost := hs

/-- **Claim 2 (`cl:sameopt2`, `main.tex:459-462`)**: for Cases 2 and 3 (`1 ≤ |N(y)| ≤ 2`),
every assignment `s'` of `P'` lifts via `liftAssign` to an assignment of `P` with identical
cost, every assignment `s` of `P` restricts to an assignment of `P'` with cost
`≤ P.totalDissat s` (with equality on optimal solutions), and therefore `OPT(P) = OPT(P')`. -/
theorem claim2_sameopt {P : Profile} (hP : P.WellFormed) (hdeg1 : P.InDegreeLe 1)
    (y : Fin P.numIssues) (hge : 1 ≤ (undirNeighbors P y.val).length)
    (hle : (undirNeighbors P y.val).length ≤ 2) :
    (∀ s' : ℕ → Bool,
      P.totalDissat (liftAssign P y.val s') = (elimProfile P y.val).totalDissat s') ∧
    (∀ s : ℕ → Bool,
      (elimProfile P y.val).totalDissat (restrictAssign y.val s) ≤ P.totalDissat s) ∧
    (elimProfile P y.val).optCost = P.optCost := by
  have h12 : (undirNeighbors P y.val).length = 1 ∨ (undirNeighbors P y.val).length = 2 := by omega
  have hmain : (∀ s' : ℕ → Bool,
        P.totalDissat (liftAssign P y.val s') = (elimProfile P y.val).totalDissat s') ∧
      (∀ s : ℕ → Bool,
        (elimProfile P y.val).totalDissat (restrictAssign y.val s) ≤ P.totalDissat s) := by
    rcases h12 with h1 | h2
    · let x := (undirNeighbors P y.val).headD 0
      have hx_mem : x ∈ undirNeighbors P y.val := by
        cases h : undirNeighbors P y.val with
        | nil => rw [h] at h1; simp at h1
        | cons a l => simp [x, h]
      have hx_spec := (mem_undirNeighbors_iff hP y x).mp hx_mem
      have hx_ne : x ≠ y.val := fun h => hx_spec.2.ne (Fin.ext h.symm)
      have hx'_lt : shrinkIdx y.val x < P.numIssues - 1 := shrinkIdx_lt y.isLt hx_spec.1 hx_ne
      have hP'_dissat : ∀ s' : ℕ → Bool,
          (elimProfile P y.val).totalDissat s' =
            ((P.ballots.map (elimOrigVoter y.val)).map fun b => voterDissat b s').sum +
              cStar1 P y.val x (s' (shrinkIdx y.val x)) := by
        intro s'
        rw [Profile.totalDissat_eq_listSum, elimProfile_eq_case2 h1]
        simp only [List.map_append, List.sum_append, sum_replicate_voterDissat]
        have hx' : shrinkIdx y.val ((undirNeighbors P y.val).headD 0) < P.numIssues - 1 := hx'_lt
        rw [voterDissat_uncondPenaltyVoter hx', voterDissat_uncondPenaltyVoter hx']
        change _ + cStar1 P y.val x false *
            (if (s' (shrinkIdx y.val x) == false) = true then 1 else 0) +
          cStar1 P y.val x true *
            (if (s' (shrinkIdx y.val x) == true) = true then 1 else 0) = _
        cases s' (shrinkIdx y.val x) <;> simp
      have hP_dissat : ∀ (s' : ℕ → Bool) (k : Bool),
          P.totalDissat (fun u => if u == y.val then k else s' (shrinkIdx y.val u)) =
            ((P.ballots.map (elimOrigVoter y.val)).map fun b => voterDissat b s').sum +
              case2Term P y.val x (s' (shrinkIdx y.val x)) k := by
        intro s' k
        have h := origTransformed_dissat hP hdeg1 y s' k
        dsimp only at h
        have hsum := sum_y_edges_eq_case2 hP y h1
          (fun u => if u == y.val then k else s' (shrinkIdx y.val u)) k
        dsimp only at hsum
        rw [h, hsum]
        have hxbeq : (x == y.val) = false := beq_false_of_ne hx_ne
        simp only [x, hxbeq, Bool.false_eq_true, ↓reduceIte, case2Term, Nat.add_assoc]
      have h10 : ((1 : ℕ) == 0) = false := rfl
      constructor
      · intro s'
        rw [hP'_dissat s']
        have h := hP_dissat s' (bestBitForY P y.val s')
        change P.totalDissat (liftAssign P y.val s') = _ at h
        rw [h]
        congr 1
        unfold bestBitForY cStar1
        simp only [h1, h10, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        change case2Term P y.val x (s' (shrinkIdx y.val x))
            (decide (case2Term P y.val x (s' (shrinkIdx y.val x)) true <
              case2Term P y.val x (s' (shrinkIdx y.val x)) false)) = _
        by_cases hlt : case2Term P y.val x (s' (shrinkIdx y.val x)) true <
            case2Term P y.val x (s' (shrinkIdx y.val x)) false
        · simp only [hlt, decide_true]; omega
        · simp only [hlt, decide_false]; omega
      · intro s
        have hs_eq : (fun u => if u == y.val then s y.val
            else restrictAssign y.val s (shrinkIdx y.val u)) = s := by
          funext u
          by_cases huy : u = y.val
          · simp [huy]
          · have hne : (u == y.val) = false := beq_false_of_ne huy
            simp [hne, restrictAssign, expandIdx_shrinkIdx huy]
        have h := hP_dissat (restrictAssign y.val s) (s y.val)
        rw [hs_eq] at h
        rw [hP'_dissat, h]
        unfold cStar1
        cases s y.val
        · exact Nat.add_le_add_left (Nat.min_le_left _ _) _
        · exact Nat.add_le_add_left (Nat.min_le_right _ _) _
    · obtain ⟨_hx, hz, _hadjx, _hadjz, hx_ne, hz_ne, _hxz⟩ := case3_neighbors_spec hP y h2
      let x := (undirNeighbors P y.val).getD 0 0
      let z := (undirNeighbors P y.val).getD 1 0
      have hz'_lt : shrinkIdx y.val z < P.numIssues - 1 := shrinkIdx_lt y.isLt hz hz_ne
      have hP'_dissat : ∀ s' : ℕ → Bool,
          (elimProfile P y.val).totalDissat s' =
            ((P.ballots.map (elimOrigVoter y.val)).map fun b => voterDissat b s').sum +
              cStar2 P y.val x z (s' (shrinkIdx y.val x)) (s' (shrinkIdx y.val z)) := by
        intro s'
        rw [Profile.totalDissat_eq_listSum, elimProfile_eq_case3 h2]
        simp only [List.map_append, List.sum_append, sum_replicate_voterDissat]
        have hz' : shrinkIdx y.val ((undirNeighbors P y.val).getD 1 0) < P.numIssues - 1 := hz'_lt
        rw [voterDissat_pairPenaltyVoter hz', voterDissat_pairPenaltyVoter hz',
          voterDissat_pairPenaltyVoter hz', voterDissat_pairPenaltyVoter hz']
        change _ + cStar2 P y.val x z false false *
            (if ((s' (shrinkIdx y.val x) == false) && (s' (shrinkIdx y.val z) == false)) = true
              then 1 else 0) +
          cStar2 P y.val x z false true *
            (if ((s' (shrinkIdx y.val x) == false) && (s' (shrinkIdx y.val z) == true)) = true
              then 1 else 0) +
          cStar2 P y.val x z true false *
            (if ((s' (shrinkIdx y.val x) == true) && (s' (shrinkIdx y.val z) == false)) = true
              then 1 else 0) +
          cStar2 P y.val x z true true *
            (if ((s' (shrinkIdx y.val x) == true) && (s' (shrinkIdx y.val z) == true)) = true
              then 1 else 0) = _
        cases s' (shrinkIdx y.val x) <;> cases s' (shrinkIdx y.val z) <;> simp
      have hP_dissat : ∀ (s' : ℕ → Bool) (k : Bool),
          P.totalDissat (fun u => if u == y.val then k else s' (shrinkIdx y.val u)) =
            ((P.ballots.map (elimOrigVoter y.val)).map fun b => voterDissat b s').sum +
              case3Term P y.val x z (s' (shrinkIdx y.val x)) (s' (shrinkIdx y.val z)) k := by
        intro s' k
        have h := origTransformed_dissat hP hdeg1 y s' k
        dsimp only at h
        have hsum := sum_y_edges_eq_case3 hP y h2
          (fun u => if u == y.val then k else s' (shrinkIdx y.val u)) k
        dsimp only at hsum
        rw [h, hsum]
        have hxbeq : (x == y.val) = false := beq_false_of_ne hx_ne
        have hzbeq : (z == y.val) = false := beq_false_of_ne hz_ne
        simp only [x, z, hxbeq, hzbeq, Bool.false_eq_true, ↓reduceIte, case3Term, Nat.add_assoc]
      have h20 : ((2 : ℕ) == 0) = false := rfl
      have h21 : ((2 : ℕ) == 1) = false := rfl
      constructor
      · intro s'
        rw [hP'_dissat s']
        have h := hP_dissat s' (bestBitForY P y.val s')
        change P.totalDissat (liftAssign P y.val s') = _ at h
        rw [h]
        congr 1
        unfold bestBitForY cStar2
        simp only [h2, h20, h21, Bool.false_eq_true, ↓reduceIte]
        change case3Term P y.val x z (s' (shrinkIdx y.val x)) (s' (shrinkIdx y.val z))
            (decide (case3Term P y.val x z (s' (shrinkIdx y.val x)) (s' (shrinkIdx y.val z)) true <
              case3Term P y.val x z (s' (shrinkIdx y.val x)) (s' (shrinkIdx y.val z)) false)) = _
        by_cases hlt : case3Term P y.val x z (s' (shrinkIdx y.val x))
              (s' (shrinkIdx y.val z)) true <
            case3Term P y.val x z (s' (shrinkIdx y.val x)) (s' (shrinkIdx y.val z)) false
        · simp only [hlt, decide_true]; omega
        · simp only [hlt, decide_false]; omega
      · intro s
        have hs_eq : (fun u => if u == y.val then s y.val
            else restrictAssign y.val s (shrinkIdx y.val u)) = s := by
          funext u
          by_cases huy : u = y.val
          · simp [huy]
          · have hne : (u == y.val) = false := beq_false_of_ne huy
            simp [hne, restrictAssign, expandIdx_shrinkIdx huy]
        have h := hP_dissat (restrictAssign y.val s) (s y.val)
        rw [hs_eq] at h
        rw [hP'_dissat, h]
        unfold cStar2
        cases s y.val
        · exact Nat.add_le_add_left (Nat.min_le_left _ _) _
        · exact Nat.add_le_add_left (Nat.min_le_right _ _) _
  refine ⟨hmain.1, hmain.2, le_antisymm ?_ ?_⟩
  · obtain ⟨s, hs⟩ := P.exists_optimal
    exact ((elimProfile P y.val).optCost_le _).trans ((hmain.2 s).trans (le_of_eq hs))
  · obtain ⟨s', hs'⟩ := (elimProfile P y.val).exists_optimal
    exact (P.optCost_le _).trans (by rw [hmain.1 s', hs'])

/-! ### Polynomial-time computability of `elimProfile` (`main.tex:409, 466`) -/

private theorem computableInPolyTime_shrinkIdx :
    ComputableInPolyTime (fun p : ℕ × ℕ => shrinkIdx p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  unfold shrinkIdx
  fun_prop

private theorem computableInPolyTime_uncondPenaltyVoter (a : Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => uncondPenaltyVoter p.1 p.2 a)
      (encPair encUnary encUnary) (encList encIssueBallot) := by
  unfold uncondPenaltyVoter
  fun_prop

private theorem computableInPolyTime_pairPenaltyVoter (a b : Bool) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => pairPenaltyVoter p.1.1 p.1.2 p.2 a b)
      (encPair (encPair encUnary encUnary) encUnary) (encList encIssueBallot) := by
  unfold pairPenaltyVoter
  fun_prop

private theorem computableInPolyTime_elimOrigVoter :
    ComputableInPolyTime (fun p : ℕ × List IssueBallot => elimOrigVoter p.1 p.2)
      (encPair encUnary (encList encIssueBallot)) (encList encIssueBallot) := by
  have hsh := computableInPolyTime_shrinkIdx
  unfold elimOrigVoter
  fun_prop

private theorem computableInPolyTime_cStar1 (a : Bool) :
    ComputableInPolyTime (fun p : (Profile × ℕ) × ℕ => cStar1 p.1.1 p.1.2 p.2 a)
      (encPair (encPair encProfile encUnary) encUnary) encUnary := by
  let encQ := encPair (encPair encProfile encUnary) encUnary
  have hP : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.1) encQ encProfile := by
    fun_prop
  have hY : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.1.2) encQ encUnary := by
    fun_prop
  have hX : ComputableInPolyTime (fun q : (Profile × ℕ) × ℕ => q.2) encQ encUnary := by
    fun_prop
  have ht (k : Bool) : ComputableInPolyTime
      (fun q : (Profile × ℕ) × ℕ => case2Term q.1.1 q.1.2 q.2 a k) encQ encUnary := by
    have hu := (computableInPolyTime_uncondCost k).comp (hP.prod hY)
    have he1 := (computableInPolyTime_edgeCost a k).comp ((hP.prod hX).prod hY)
    have he2 := (computableInPolyTime_edgeCost k a).comp ((hP.prod hY).prod hX)
    unfold case2Term
    exact unary_add' (unary_add' hu he1) he2
  unfold cStar1
  exact unary_min.comp ((ht false).prod (ht true))

private theorem computableInPolyTime_cStar2 (a b : Bool) :
    ComputableInPolyTime (fun p : ((Profile × ℕ) × ℕ) × ℕ => cStar2 p.1.1.1 p.1.1.2 p.1.2 p.2 a b)
      (encPair (encPair (encPair encProfile encUnary) encUnary) encUnary) encUnary := by
  let encQ := encPair (encPair (encPair encProfile encUnary) encUnary) encUnary
  have hP : ComputableInPolyTime (fun q : ((Profile × ℕ) × ℕ) × ℕ => q.1.1.1) encQ encProfile := by
    fun_prop
  have hY : ComputableInPolyTime (fun q : ((Profile × ℕ) × ℕ) × ℕ => q.1.1.2) encQ encUnary := by
    fun_prop
  have hX : ComputableInPolyTime (fun q : ((Profile × ℕ) × ℕ) × ℕ => q.1.2) encQ encUnary := by
    fun_prop
  have hZ : ComputableInPolyTime (fun q : ((Profile × ℕ) × ℕ) × ℕ => q.2) encQ encUnary := by
    fun_prop
  have ht (k : Bool) : ComputableInPolyTime
      (fun q : ((Profile × ℕ) × ℕ) × ℕ => case3Term q.1.1.1 q.1.1.2 q.1.2 q.2 a b k)
      encQ encUnary := by
    have hu := (computableInPolyTime_uncondCost k).comp (hP.prod hY)
    have he1 := (computableInPolyTime_edgeCost a k).comp ((hP.prod hX).prod hY)
    have he2 := (computableInPolyTime_edgeCost k a).comp ((hP.prod hY).prod hX)
    have he3 := (computableInPolyTime_edgeCost b k).comp ((hP.prod hZ).prod hY)
    have he4 := (computableInPolyTime_edgeCost k b).comp ((hP.prod hY).prod hZ)
    unfold case3Term
    exact unary_add' (unary_add' (unary_add' (unary_add' hu he1) he2) he3) he4
  unfold cStar2
  exact unary_min.comp ((ht false).prod (ht true))

/-- **Lemma 3 (polynomial-time computability, `main.tex:409, 466`)**: constructing the reduced
profile `elimProfile P y` from `(P, y)` is computable in deterministic polynomial time
(`ComputableInPolyTime`). -/
@[fun_prop]
theorem computableInPolyTime_elimProfile :
    ComputableInPolyTime (fun p : Profile × ℕ => elimProfile p.1 p.2)
      (encPair encProfile encUnary) encProfile := by
  let encIn := encPair encProfile encUnary
  have hP : ComputableInPolyTime (fun p : Profile × ℕ => p.1) encIn encProfile := by fun_prop
  have hY : ComputableInPolyTime (fun p : Profile × ℕ => p.2) encIn encUnary := by fun_prop
  have hM' : ComputableInPolyTime (fun p : Profile × ℕ => p.1.numIssues - 1) encIn encUnary := by
    fun_prop
  have hNbrs : ComputableInPolyTime (fun p : Profile × ℕ => undirNeighbors p.1 p.2)
      encIn (encList encUnary) := computableInPolyTime_undirNeighbors
  have hLen : ComputableInPolyTime (fun p : Profile × ℕ => (undirNeighbors p.1 p.2).length)
      encIn encUnary := (length_list encUnary).comp hNbrs
  have hOrig : ComputableInPolyTime (fun p : Profile × ℕ => p.1.ballots.map (elimOrigVoter p.2))
      encIn (encList (encList encIssueBallot)) :=
    mapWith computableInPolyTime_elimOrigVoter hY
      (computableInPolyTime_profile_ballots.comp hP)
  have hX1 : ComputableInPolyTime (fun p : Profile × ℕ => (undirNeighbors p.1 p.2).headD 0)
      encIn encUnary := (headD 0).comp hNbrs
  have hX2 : ComputableInPolyTime (fun p : Profile × ℕ => (undirNeighbors p.1 p.2).getD 0 0)
      encIn encUnary := listGetDWithInput hNbrs (const 0) 0
  have hZ2 : ComputableInPolyTime (fun p : Profile × ℕ => (undirNeighbors p.1 p.2).getD 1 0)
      encIn encUnary := listGetDWithInput hNbrs (const 1) 0
  have hX1' : ComputableInPolyTime
      (fun p : Profile × ℕ => shrinkIdx p.2 ((undirNeighbors p.1 p.2).headD 0)) encIn encUnary :=
    computableInPolyTime_shrinkIdx.comp (hY.prod hX1)
  have hX2' : ComputableInPolyTime
      (fun p : Profile × ℕ => shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 0 0)) encIn encUnary :=
    computableInPolyTime_shrinkIdx.comp (hY.prod hX2)
  have hZ2' : ComputableInPolyTime
      (fun p : Profile × ℕ => shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 1 0)) encIn encUnary :=
    computableInPolyTime_shrinkIdx.comp (hY.prod hZ2)
  have hRep1 (a : Bool) : ComputableInPolyTime
      (fun p : Profile × ℕ =>
        List.replicate (cStar1 p.1 p.2 ((undirNeighbors p.1 p.2).headD 0) a)
          (uncondPenaltyVoter (p.1.numIssues - 1)
            (shrinkIdx p.2 ((undirNeighbors p.1 p.2).headD 0)) a))
      encIn (encList (encList encIssueBallot)) :=
    replicate ((computableInPolyTime_cStar1 a).comp (id'.prod hX1))
      ((computableInPolyTime_uncondPenaltyVoter a).comp (hM'.prod hX1'))
  have hRep2 (a b : Bool) : ComputableInPolyTime
      (fun p : Profile × ℕ =>
        List.replicate
          (cStar2 p.1 p.2 ((undirNeighbors p.1 p.2).getD 0 0)
            ((undirNeighbors p.1 p.2).getD 1 0) a b)
          (pairPenaltyVoter (p.1.numIssues - 1)
            (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 0 0))
            (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 1 0)) a b))
      encIn (encList (encList encIssueBallot)) :=
    replicate ((computableInPolyTime_cStar2 a b).comp ((id'.prod hX2).prod hZ2))
      ((computableInPolyTime_pairPenaltyVoter a b).comp ((hM'.prod hX2').prod hZ2'))
  have hCase1 : ComputableInPolyTime
      (fun p : Profile × ℕ => Profile.mk (p.1.numIssues - 1) (p.1.ballots.map (elimOrigVoter p.2)))
      encIn encProfile :=
    computableInPolyTime_profile_mk.comp (hM'.prod hOrig)
  have hCase2 : ComputableInPolyTime
      (fun p : Profile × ℕ =>
        Profile.mk (p.1.numIssues - 1)
          (p.1.ballots.map (elimOrigVoter p.2) ++
            List.replicate (cStar1 p.1 p.2 ((undirNeighbors p.1 p.2).headD 0) false)
              (uncondPenaltyVoter (p.1.numIssues - 1)
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).headD 0)) false) ++
            List.replicate (cStar1 p.1 p.2 ((undirNeighbors p.1 p.2).headD 0) true)
              (uncondPenaltyVoter (p.1.numIssues - 1)
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).headD 0)) true)))
      encIn encProfile := by
    have hb1 := (listAppend (encList encIssueBallot)).comp (hOrig.prod (hRep1 false))
    have hb2 := (listAppend (encList encIssueBallot)).comp (hb1.prod (hRep1 true))
    exact computableInPolyTime_profile_mk.comp (hM'.prod hb2)
  have hCase3 : ComputableInPolyTime
      (fun p : Profile × ℕ =>
        Profile.mk (p.1.numIssues - 1)
          (p.1.ballots.map (elimOrigVoter p.2) ++
            List.replicate
              (cStar2 p.1 p.2 ((undirNeighbors p.1 p.2).getD 0 0)
                ((undirNeighbors p.1 p.2).getD 1 0) false false)
              (pairPenaltyVoter (p.1.numIssues - 1)
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 0 0))
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 1 0)) false false) ++
            List.replicate
              (cStar2 p.1 p.2 ((undirNeighbors p.1 p.2).getD 0 0)
                ((undirNeighbors p.1 p.2).getD 1 0) false true)
              (pairPenaltyVoter (p.1.numIssues - 1)
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 0 0))
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 1 0)) false true) ++
            List.replicate
              (cStar2 p.1 p.2 ((undirNeighbors p.1 p.2).getD 0 0)
                ((undirNeighbors p.1 p.2).getD 1 0) true false)
              (pairPenaltyVoter (p.1.numIssues - 1)
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 0 0))
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 1 0)) true false) ++
            List.replicate
              (cStar2 p.1 p.2 ((undirNeighbors p.1 p.2).getD 0 0)
                ((undirNeighbors p.1 p.2).getD 1 0) true true)
              (pairPenaltyVoter (p.1.numIssues - 1)
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 0 0))
                (shrinkIdx p.2 ((undirNeighbors p.1 p.2).getD 1 0)) true true)))
      encIn encProfile := by
    have hb1 := (listAppend (encList encIssueBallot)).comp (hOrig.prod (hRep2 false false))
    have hb2 := (listAppend (encList encIssueBallot)).comp (hb1.prod (hRep2 false true))
    have hb3 := (listAppend (encList encIssueBallot)).comp (hb2.prod (hRep2 true false))
    have hb4 := (listAppend (encList encIssueBallot)).comp (hb3.prod (hRep2 true true))
    exact computableInPolyTime_profile_mk.comp (hM'.prod hb4)
  have hc0 := unary_beq' hLen (const 0)
  have hc1 := unary_beq' hLen (const 1)
  have hc2 := unary_beq' hLen (const 2)
  unfold elimProfile
  exact hc0.ite hCase1 (hc1.ite hCase2 (hc2.ite hCase3 hP))

end Papers.arxiv_2202_01660
