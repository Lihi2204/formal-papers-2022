module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Devansh Jalota, Karthik Gopalakrishnan,
   Navid Azizan, Ramesh Johari, Marco Pavone, "Online Learning for Traffic Routing under Unknown
   Preferences", arXiv:2203.17150 (v1), https://arxiv.org/abs/2203.17150. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_17150.VCGMechanism

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# VCG Equilibrium Impossibility Counterexample on General Road Networks

This module formalizes the six-vertex, seven-edge directed road network and two-user single
origin-destination routing counterexample from Appendix B.2 of Jalota, Gopalakrishnan, Azizan,
Johari, and Pavone, *Online Learning for Traffic Routing under Unknown Preferences*
(`arXiv:2203.17150v1`), proving that edge tolls matching Clarke pivot VCG payments do not in
general induce the system-optimal routing assignment as a user equilibrium.

## Main declarations

* `Papers.arxiv_2203_17150.CounteregVertex`, `Papers.arxiv_2203_17150.CounteregEdge`,
  `Papers.arxiv_2203_17150.counteregP1`, `Papers.arxiv_2203_17150.counteregP2`,
  `Papers.arxiv_2203_17150.counteregP3`, `Papers.arxiv_2203_17150.countereg_simplePath_cases`,
  `Papers.arxiv_2203_17150.simplePathFinset_countereg`: six-vertex, seven-edge directed graph
  of Figure 7, its three directed simple paths from `v₁` to `v₆`, and their exhaustive
  classification.
* `Papers.arxiv_2203_17150.counteregOD`, `Papers.arxiv_2203_17150.counteregOptFlow`,
  `Papers.arxiv_2203_17150.counteregSwapFlow`,
  `Papers.arxiv_2203_17150.countereg_isNoOutsideFeasible_iff`,
  `Papers.arxiv_2203_17150.countereg_isNoOutsideOptimal_iff`: exact classification of two-user
  feasible binary flows and uniqueness of the system-optimal assignment.
* `Papers.arxiv_2203_17150.countereg_vcgPayment_high`,
  `Papers.arxiv_2203_17150.countereg_vcgPayment_low`: closed-form Clarke pivot VCG payments for
  the higher and lower value-of-time users.
* `Papers.arxiv_2203_17150.counteregVCGTolls`,
  `Papers.arxiv_2203_17150.walkCost_counteregVCGTolls_eq_vcgPayment`,
  `Papers.arxiv_2203_17150.countereg_pathCost_diff_of_vcg_tolls`,
  `Papers.arxiv_2203_17150.countereg_not_isNoOutsideEquilibrium_of_vcg_tolls`,
  `Papers.arxiv_2203_17150.countereg_not_isNoOutsideMarketClearing_of_vcg_tolls`: nonnegative
  complementary-slack VCG edge tolls and impossibility of equilibrium under any VCG-matching tolls.
* `Papers.arxiv_2203_17150.counteregPrintedTolls`,
  `Papers.arxiv_2203_17150.counteregPrintedTolls_not_match_vcgPayment`,
  `Papers.arxiv_2203_17150.countereg_not_isNoOutsideEquilibrium_printedTolls`,
  `Papers.arxiv_2203_17150.exists_countereg_figure7_instance`: analysis of the transposed edge
  tolls written in prose on line 1056 and concrete joint non-vacuity witness for Figure 7 and
  Lemma 6.

## Source correspondence

Formalizes Appendix B.2 (, Figure 7 , and Lemma 6,
lines 1034–1078) of `Arxiv_March_2022.tex` (`arXiv:2203.17150v1`)
and `countereg.png`.

## Formalization Notes

None (formalization note: in the proof of Lemma 6 on line 1056 of `Arxiv_March_2022.tex`, the prose
writes `τ₁ = v₃(l_{P₃} - l_{P₁})` on `e₁` and `τ₃ = v₂(l_{P₂} - l_{P₁})` on `e₃`, transposing the
two saturated edges relative to `P₂ = e₄ - e₅ - e₃` and `P₃ = e₁ - e₆ - e₇`, whereas the displayed
inequality on line 1062 evaluates user `true`'s path costs under the exact VCG path-payment-matching
edge tolls `τ(e₃) = v₃(l_{P₃} - l_{P₁})` and `τ(e₁) = v₂(l_{P₂} - l_{P₁})` formalized in
`counteregVCGTolls`; both edge-toll assignments fail to induce `counteregOptFlow` as an
equilibrium, as proved in `countereg_not_isNoOutsideEquilibrium_of_vcg_tolls` and
`countereg_not_isNoOutsideEquilibrium_printedTolls`).
-/

public section

namespace Papers.arxiv_2203_17150

open Finset

/-! ### Six-vertex, seven-edge directed counterexample graph and simple paths -/

section CounteregGraph

/-- Six vertices `v₁, …, v₆` of the single-commodity counterexample road network. -/
inductive CounteregVertex : Type
  | v1 | v2 | v3 | v4 | v5 | v6
  deriving DecidableEq

/-- Explicit finite enumeration of `CounteregVertex`. -/
instance instFintypeCounteregVertex : Fintype CounteregVertex where
  elems := {.v1, .v2, .v3, .v4, .v5, .v6}
  complete x := by cases x <;> decide

/-- `CounteregVertex` has cardinality `6`. -/
@[simp]
theorem card_counteregVertex : Fintype.card CounteregVertex = 6 := by decide

/-- Seven directed edges `e₁, …, e₇` of the counterexample road network on `CounteregVertex`. -/
inductive CounteregEdge : CounteregVertex → CounteregVertex → Type
  | e1 : CounteregEdge .v1 .v2
  | e2 : CounteregEdge .v2 .v3
  | e3 : CounteregEdge .v3 .v6
  | e4 : CounteregEdge .v1 .v5
  | e5 : CounteregEdge .v5 .v3
  | e6 : CounteregEdge .v2 .v4
  | e7 : CounteregEdge .v4 .v6

/-- At most one directed edge runs between any pair of vertices in `CounteregEdge`. -/
instance instSubsingletonCounteregEdge (a b : CounteregVertex) :
    Subsingleton (CounteregEdge a b) :=
  ⟨fun x y ↦ by cases x <;> cases y <;> rfl⟩

/-- Decidable equality on `CounteregEdge a b` for every vertex pair `(a, b)`. -/
instance instDecidableEqCounteregEdge (a b : CounteregVertex) :
    DecidableEq (CounteregEdge a b) := fun _ _ ↦ isTrue (Subsingleton.elim _ _)

/-- Explicit finite enumeration of directed edges between each pair of vertices in
`CounteregEdge`. -/
instance instFintypeCounteregEdge : ∀ a b : CounteregVertex, Fintype (CounteregEdge a b)
  | .v1, .v2 => ⟨{.e1}, fun x ↦ by cases x; simp⟩
  | .v2, .v3 => ⟨{.e2}, fun x ↦ by cases x; simp⟩
  | .v3, .v6 => ⟨{.e3}, fun x ↦ by cases x; simp⟩
  | .v1, .v5 => ⟨{.e4}, fun x ↦ by cases x; simp⟩
  | .v5, .v3 => ⟨{.e5}, fun x ↦ by cases x; simp⟩
  | .v2, .v4 => ⟨{.e6}, fun x ↦ by cases x; simp⟩
  | .v4, .v6 => ⟨{.e7}, fun x ↦ by cases x; simp⟩
  | .v1, .v1 | .v1, .v3 | .v1, .v4 | .v1, .v6
  | .v2, .v1 | .v2, .v2 | .v2, .v5 | .v2, .v6
  | .v3, .v1 | .v3, .v2 | .v3, .v3 | .v3, .v4 | .v3, .v5
  | .v4, .v1 | .v4, .v2 | .v4, .v3 | .v4, .v4 | .v4, .v5
  | .v5, .v1 | .v5, .v2 | .v5, .v4 | .v5, .v5 | .v5, .v6
  | .v6, _ => ⟨∅, fun x ↦ by nomatch x⟩

/-- Decidable equality on simple directed paths in `CounteregEdge` via vertex-list injectivity. -/
instance instDecidableEqCounteregSimplePath (a b : CounteregVertex) :
    DecidableEq (TauCeti.SimplePath CounteregEdge a b) := fun p q ↦
  decidable_of_iff (p.1.vertices = q.1.vertices)
    ⟨fun h ↦ Subtype.ext (TauCeti.ArrowWalk.vertices_injective h),
      fun h ↦ congrArg (fun x ↦ x.1.vertices) h⟩

/-- First directed simple path `P₁ = e₁ - e₂ - e₃` from `v₁` to `v₆`. -/
@[expose]
def counteregP1 : TauCeti.SimplePath CounteregEdge .v1 .v6 :=
  ⟨(((TauCeti.ArrowWalk.nil CounteregVertex.v1).cons CounteregEdge.e1).cons
      CounteregEdge.e2).cons CounteregEdge.e3,
    by rw [TauCeti.ArrowWalk.isPath_def]; decide⟩

/-- Second directed simple path `P₂ = e₄ - e₅ - e₃` from `v₁` to `v₆`. -/
@[expose]
def counteregP2 : TauCeti.SimplePath CounteregEdge .v1 .v6 :=
  ⟨(((TauCeti.ArrowWalk.nil CounteregVertex.v1).cons CounteregEdge.e4).cons
      CounteregEdge.e5).cons CounteregEdge.e3,
    by rw [TauCeti.ArrowWalk.isPath_def]; decide⟩

/-- Third directed simple path `P₃ = e₁ - e₆ - e₇` from `v₁` to `v₆`. -/
@[expose]
def counteregP3 : TauCeti.SimplePath CounteregEdge .v1 .v6 :=
  ⟨(((TauCeti.ArrowWalk.nil CounteregVertex.v1).cons CounteregEdge.e1).cons
      CounteregEdge.e6).cons CounteregEdge.e7,
    by rw [TauCeti.ArrowWalk.isPath_def]; decide⟩

/-- Distinctness of `counteregP1` and `counteregP2`. -/
theorem counteregP1_ne_P2 : counteregP1 ≠ counteregP2 := by decide

/-- Distinctness of `counteregP1` and `counteregP3`. -/
theorem counteregP1_ne_P3 : counteregP1 ≠ counteregP3 := by decide

/-- Distinctness of `counteregP2` and `counteregP3`. -/
theorem counteregP2_ne_P3 : counteregP2 ≠ counteregP3 := by decide

/-- Additive walk cost of `counteregP1` along `e₁ - e₂ - e₃`. -/
@[simp]
theorem walkCost_counteregP1 {M : Type*} [AddCommMonoid M]
    (c : TauCeti.Assignment CounteregEdge M) :
    TauCeti.walkCost c counteregP1.1 = c .e1 + c .e2 + c .e3 := by simp [counteregP1]

/-- Additive walk cost of `counteregP2` along `e₄ - e₅ - e₃`. -/
@[simp]
theorem walkCost_counteregP2 {M : Type*} [AddCommMonoid M]
    (c : TauCeti.Assignment CounteregEdge M) :
    TauCeti.walkCost c counteregP2.1 = c .e4 + c .e5 + c .e3 := by simp [counteregP2]

/-- Additive walk cost of `counteregP3` along `e₁ - e₆ - e₇`. -/
@[simp]
theorem walkCost_counteregP3 {M : Type*} [AddCommMonoid M]
    (c : TauCeti.Assignment CounteregEdge M) :
    TauCeti.walkCost c counteregP3.1 = c .e1 + c .e6 + c .e7 := by simp [counteregP3]

/-- Exhaustive classification of directed simple paths from `v₁` to `v₆` in `CounteregEdge`:
every such path equals `counteregP1`, `counteregP2`, or `counteregP3`. -/
theorem countereg_simplePath_cases (P : TauCeti.SimplePath CounteregEdge .v1 .v6) :
    P = counteregP1 ∨ P = counteregP2 ∨ P = counteregP3 := by
  rcases P with ⟨w, _⟩
  cases w with | @cons _ _ p3 a3 => cases a3 with
  | e3 =>
    cases p3 with | @cons _ _ p2 a2 => cases a2 with
    | e2 =>
      cases p2 with | @cons _ _ p1 a1 => cases a1; cases p1 with
      | nil => exact Or.inl (Subtype.ext rfl)
      | cons _ a0 => nomatch a0
    | e5 =>
      cases p2 with | @cons _ _ p1 a1 => cases a1; cases p1 with
      | nil => exact Or.inr (Or.inl (Subtype.ext rfl))
      | cons _ a0 => nomatch a0
  | e7 =>
    cases p3 with | @cons _ _ p2 a2 => cases a2; cases p2 with | @cons _ _ p1 a1 =>
      cases a1; cases p1 with
      | nil => exact Or.inr (Or.inr (Subtype.ext rfl))
      | cons _ a0 => nomatch a0

/-- The finite set of all simple directed paths from `v₁` to `v₆` in `CounteregEdge` is
`{counteregP1, counteregP2, counteregP3}`. -/
theorem simplePathFinset_countereg :
    TauCeti.simplePathFinset CounteregEdge .v1 .v6 =
      {counteregP1, counteregP2, counteregP3} := by
  ext P
  simp only [TauCeti.mem_simplePathFinset, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact countereg_simplePath_cases P

private lemma sum_simplePathFinset_countereg {M : Type*} [AddCommMonoid M]
    (g : TauCeti.SimplePath CounteregEdge .v1 .v6 → M) :
    ∑ P ∈ TauCeti.simplePathFinset CounteregEdge .v1 .v6, g P =
      g counteregP1 + g counteregP2 + g counteregP3 := by
  rw [simplePathFinset_countereg,
    Finset.sum_insert (by simp [counteregP1_ne_P2, counteregP1_ne_P3]),
    Finset.sum_pair counteregP2_ne_P3, ← add_assoc]

private lemma edgeFlow_countereg_e1 {U : Type*} [Fintype U]
    (f : PathFlow CounteregVertex CounteregEdge U (fun _ ↦ (.v1, .v6))) :
    edgeFlow f CounteregEdge.e1 = ∑ u : U, (f u counteregP1 + f u counteregP3) := by
  classical
  rw [edgeFlow_apply_eq_sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_filter, sum_simplePathFinset_countereg]
  simp [counteregP1, counteregP2, counteregP3, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_nil]

private lemma edgeFlow_countereg_e3 {U : Type*} [Fintype U]
    (f : PathFlow CounteregVertex CounteregEdge U (fun _ ↦ (.v1, .v6))) :
    edgeFlow f CounteregEdge.e3 = ∑ u : U, (f u counteregP1 + f u counteregP2) := by
  classical
  rw [edgeFlow_apply_eq_sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_filter, sum_simplePathFinset_countereg]
  simp [counteregP1, counteregP2, counteregP3, TauCeti.ArrowWalk.arrows_cons,
    TauCeti.ArrowWalk.arrows_nil]

private lemma edgeFlow_countereg_other {U : Type*} [Fintype U]
    (f : PathFlow CounteregVertex CounteregEdge U (fun _ ↦ (.v1, .v6))) :
    edgeFlow f CounteregEdge.e2 = (∑ u : U, f u counteregP1) ∧
      edgeFlow f CounteregEdge.e4 = (∑ u : U, f u counteregP2) ∧
      edgeFlow f CounteregEdge.e5 = (∑ u : U, f u counteregP2) ∧
      edgeFlow f CounteregEdge.e6 = (∑ u : U, f u counteregP3) ∧
      edgeFlow f CounteregEdge.e7 = (∑ u : U, f u counteregP3) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [edgeFlow_apply_eq_sum_filter]; refine Finset.sum_congr rfl fun _ _ ↦ ?_;
      rw [Finset.sum_filter, sum_simplePathFinset_countereg];
      simp [counteregP1, counteregP2, counteregP3, TauCeti.ArrowWalk.arrows_cons,
        TauCeti.ArrowWalk.arrows_nil])

end CounteregGraph

/-! ### Feasible and system-optimal two-user routing assignments -/

section CounteregFlows

/-- Common origin-destination assignment routing both users (`Bool`) from `v₁` to `v₆`. -/
abbrev counteregOD : Bool → CounteregVertex × CounteregVertex := fun _ ↦ (.v1, .v6)

/-- System-optimal two-user binary path flow routing the higher value-of-time user `false` on
`counteregP2` and the lower value-of-time user `true` on `counteregP3`. -/
@[expose]
def counteregOptFlow : PathFlow CounteregVertex CounteregEdge Bool counteregOD
  | false, P => if P = counteregP2 then 1 else 0
  | true, P => if P = counteregP3 then 1 else 0

/-- Swapped two-user feasible binary path flow routing `false` on `counteregP3` and `true` on
`counteregP2`. -/
@[expose]
def counteregSwapFlow : PathFlow CounteregVertex CounteregEdge Bool counteregOD
  | false, P => if P = counteregP3 then 1 else 0
  | true, P => if P = counteregP2 then 1 else 0

@[simp] private lemma counteregOptFlow_false_P1 : counteregOptFlow false counteregP1 = 0 := by
  simp [counteregOptFlow, counteregP1_ne_P2]
@[simp] private lemma counteregOptFlow_false_P2 : counteregOptFlow false counteregP2 = 1 := by
  simp [counteregOptFlow]
@[simp] private lemma counteregOptFlow_false_P3 : counteregOptFlow false counteregP3 = 0 := by
  simp [counteregOptFlow, counteregP2_ne_P3.symm]
@[simp] private lemma counteregOptFlow_true_P1 : counteregOptFlow true counteregP1 = 0 := by
  simp [counteregOptFlow, counteregP1_ne_P3]
@[simp] private lemma counteregOptFlow_true_P2 : counteregOptFlow true counteregP2 = 0 := by
  simp [counteregOptFlow, counteregP2_ne_P3]
@[simp] private lemma counteregOptFlow_true_P3 : counteregOptFlow true counteregP3 = 1 := by
  simp [counteregOptFlow]

@[simp] private lemma counteregSwapFlow_false_P1 : counteregSwapFlow false counteregP1 = 0 := by
  simp [counteregSwapFlow, counteregP1_ne_P3]
@[simp] private lemma counteregSwapFlow_false_P2 : counteregSwapFlow false counteregP2 = 0 := by
  simp [counteregSwapFlow, counteregP2_ne_P3]
@[simp] private lemma counteregSwapFlow_false_P3 : counteregSwapFlow false counteregP3 = 1 := by
  simp [counteregSwapFlow]
@[simp] private lemma counteregSwapFlow_true_P1 : counteregSwapFlow true counteregP1 = 0 := by
  simp [counteregSwapFlow, counteregP1_ne_P2]
@[simp] private lemma counteregSwapFlow_true_P2 : counteregSwapFlow true counteregP2 = 1 := by
  simp [counteregSwapFlow]
@[simp] private lemma counteregSwapFlow_true_P3 : counteregSwapFlow true counteregP3 = 0 := by
  simp [counteregSwapFlow, counteregP2_ne_P3.symm]

private lemma isNoOutsideFeasible_of_p2_p3 {N : RoadNetwork CounteregVertex CounteregEdge}
    (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1)
    (hc_other : 2 ≤ N.capacity .e2 ∧ 2 ≤ N.capacity .e4 ∧ 2 ≤ N.capacity .e5 ∧
      2 ≤ N.capacity .e6 ∧ 2 ≤ N.capacity .e7)
    {f : PathFlow CounteregVertex CounteregEdge Bool counteregOD}
    (hf : f = counteregOptFlow ∨ f = counteregSwapFlow) :
    IsNoOutsideFeasible N counteregOD f := by
  have hbin : IsBinaryFlow counteregOD f 0 := by
    refine ⟨fun u P ↦ ?_, fun _ ↦ Or.inl rfl⟩
    rcases hf with rfl | rfl <;> rcases countereg_simplePath_cases P with rfl | rfl | rfl <;>
      cases u <;> simp
  have hunit : IsUnitSumFlow counteregOD f 0 := by
    intro u; rw [sum_simplePathFinset_countereg]
    rcases hf with rfl | rfl <;> cases u <;> simp
  refine ⟨⟨hunit, hbin.nonneg, hbin.outside_nonneg, fun a b e ↦ ?_⟩, hbin⟩
  rcases hc_other with ⟨hc2, hc4, hc5, hc6, hc7⟩
  obtain ⟨he2, he4, he5, he6, he7⟩ := edgeFlow_countereg_other f
  cases e
  · rw [edgeFlow_countereg_e1, Fintype.sum_bool, hc1]; rcases hf with rfl | rfl <;> norm_num
  · rw [he2, Fintype.sum_bool]
    rcases hf with rfl | rfl <;>
      (simp only [counteregOptFlow_true_P1, counteregOptFlow_false_P1,
        counteregSwapFlow_true_P1, counteregSwapFlow_false_P1]; linarith)
  · rw [edgeFlow_countereg_e3, Fintype.sum_bool, hc3]; rcases hf with rfl | rfl <;> norm_num
  · rw [he4, Fintype.sum_bool]
    rcases hf with rfl | rfl <;>
      (simp only [counteregOptFlow_true_P2, counteregOptFlow_false_P2,
        counteregSwapFlow_true_P2, counteregSwapFlow_false_P2]; linarith)
  · rw [he5, Fintype.sum_bool]
    rcases hf with rfl | rfl <;>
      (simp only [counteregOptFlow_true_P2, counteregOptFlow_false_P2,
        counteregSwapFlow_true_P2, counteregSwapFlow_false_P2]; linarith)
  · rw [he6, Fintype.sum_bool]
    rcases hf with rfl | rfl <;>
      (simp only [counteregOptFlow_true_P3, counteregOptFlow_false_P3,
        counteregSwapFlow_true_P3, counteregSwapFlow_false_P3]; linarith)
  · rw [he7, Fintype.sum_bool]
    rcases hf with rfl | rfl <;>
      (simp only [counteregOptFlow_true_P3, counteregOptFlow_false_P3,
        counteregSwapFlow_true_P3, counteregSwapFlow_false_P3]; linarith)

/-- Exact classification of two-user no-outside-option feasible binary flows when `c(e₁) = 1`,
`c(e₃) = 1`, and all remaining edges have capacity at least `2`: the only feasible assignments are
`counteregOptFlow` and `counteregSwapFlow`. -/
theorem countereg_isNoOutsideFeasible_iff {N : RoadNetwork CounteregVertex CounteregEdge}
    (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1)
    (hc_other : 2 ≤ N.capacity .e2 ∧ 2 ≤ N.capacity .e4 ∧ 2 ≤ N.capacity .e5 ∧
      2 ≤ N.capacity .e6 ∧ 2 ≤ N.capacity .e7)
    {f : PathFlow CounteregVertex CounteregEdge Bool counteregOD} :
    IsNoOutsideFeasible N counteregOD f ↔ f = counteregOptFlow ∨ f = counteregSwapFlow := by
  refine ⟨fun hf ↦ ?_, isNoOutsideFeasible_of_p2_p3 hc1 hc3 hc_other⟩
  have hbin := hf.to_isBinaryFlow
  have hsum_f : f false counteregP1 + f false counteregP2 + f false counteregP3 = 1 := by
    have h := hf.to_isUnitSumFlow false; rw [sum_simplePathFinset_countereg] at h; simpa using h
  have hsum_t : f true counteregP1 + f true counteregP2 + f true counteregP3 = 1 := by
    have h := hf.to_isUnitSumFlow true; rw [sum_simplePathFinset_countereg] at h; simpa using h
  have hcap1 : (f true counteregP1 + f true counteregP3) +
      (f false counteregP1 + f false counteregP3) ≤ 1 := by
    have h := hf.capacity_le CounteregEdge.e1
    rwa [edgeFlow_countereg_e1, Fintype.sum_bool, hc1] at h
  have hcap3 : (f true counteregP1 + f true counteregP2) +
      (f false counteregP1 + f false counteregP2) ≤ 1 := by
    have h := hf.capacity_le CounteregEdge.e3
    rwa [edgeFlow_countereg_e3, Fintype.sum_bool, hc3] at h
  have ha1 : f false counteregP1 = 0 := by
    linarith [hbin.nonneg false counteregP1, hbin.nonneg true counteregP1]
  have hb1 : f true counteregP1 = 0 := by
    linarith [hbin.nonneg false counteregP1, hbin.nonneg true counteregP1]
  rcases hbin.1 false counteregP2 with ha2 | ha2
  · have ha3 : f false counteregP3 = 1 := by linarith
    have hb2 : f true counteregP2 = 1 := by linarith
    have hb3 : f true counteregP3 = 0 := by linarith
    exact Or.inr (by ext u P; rcases countereg_simplePath_cases P with rfl | rfl | rfl <;>
      cases u <;> simp [ha1, ha2, ha3, hb1, hb2, hb3])
  · have ha3 : f false counteregP3 = 0 := by linarith
    have hb2 : f true counteregP2 = 0 := by linarith
    have hb3 : f true counteregP3 = 1 := by linarith
    exact Or.inl (by ext u P; rcases countereg_simplePath_cases P with rfl | rfl | rfl <;>
      cases u <;> simp [ha1, ha2, ha3, hb1, hb2, hb3])

/-- System cost of `counteregOptFlow` under edge latencies `l` and values of time `v`. -/
theorem noOutsideCost_counteregOptFlow (l : TauCeti.Assignment CounteregEdge ℝ) (v : Bool → ℝ) :
    noOutsideCost l v counteregOptFlow =
      v false * TauCeti.walkCost l counteregP2.1 + v true * TauCeti.walkCost l counteregP3.1 := by
  rw [noOutsideCost_eq_sum, Fintype.sum_bool, userLatencyCost_def, userLatencyCost_def,
    sum_simplePathFinset_countereg, sum_simplePathFinset_countereg]
  simp only [counteregOptFlow_false_P1, counteregOptFlow_false_P2, counteregOptFlow_false_P3,
    counteregOptFlow_true_P1, counteregOptFlow_true_P2, counteregOptFlow_true_P3]; ring

/-- System cost of `counteregSwapFlow` under edge latencies `l` and values of time `v`. -/
theorem noOutsideCost_counteregSwapFlow (l : TauCeti.Assignment CounteregEdge ℝ) (v : Bool → ℝ) :
    noOutsideCost l v counteregSwapFlow =
      v false * TauCeti.walkCost l counteregP3.1 + v true * TauCeti.walkCost l counteregP2.1 := by
  rw [noOutsideCost_eq_sum, Fintype.sum_bool, userLatencyCost_def, userLatencyCost_def,
    sum_simplePathFinset_countereg, sum_simplePathFinset_countereg]
  simp only [counteregSwapFlow_false_P1, counteregSwapFlow_false_P2, counteregSwapFlow_false_P3,
    counteregSwapFlow_true_P1, counteregSwapFlow_true_P2, counteregSwapFlow_true_P3]; ring

/-- Exact system-cost excess of `counteregSwapFlow` over `counteregOptFlow`. -/
theorem noOutsideCost_counteregSwapFlow_sub_optFlow (l : TauCeti.Assignment CounteregEdge ℝ)
    (v : Bool → ℝ) :
    noOutsideCost l v counteregSwapFlow - noOutsideCost l v counteregOptFlow =
      (v false - v true) *
        (TauCeti.walkCost l counteregP3.1 - TauCeti.walkCost l counteregP2.1) := by
  rw [noOutsideCost_counteregSwapFlow, noOutsideCost_counteregOptFlow]; ring

/-- Unique system-optimal two-user assignment: when `c(e₁) = c(e₃) = 1`, all other capacities are
at least `2`, `l(P₂) < l(P₃)`, and `v true < v false`, `counteregOptFlow` is the unique
no-outside-option system-optimal flow. -/
theorem countereg_isNoOutsideOptimal_iff {N : RoadNetwork CounteregVertex CounteregEdge}
    (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1)
    (hc_other : 2 ≤ N.capacity .e2 ∧ 2 ≤ N.capacity .e4 ∧ 2 ≤ N.capacity .e5 ∧
      2 ≤ N.capacity .e6 ∧ 2 ≤ N.capacity .e7)
    (hl23 : TauCeti.walkCost N.latency counteregP2.1 < TauCeti.walkCost N.latency counteregP3.1)
    {v : Bool → ℝ} (hv_lt : v true < v false)
    {f : PathFlow CounteregVertex CounteregEdge Bool counteregOD} :
    IsNoOutsideOptimal N counteregOD v f ↔ f = counteregOptFlow := by
  have hfeas_opt := isNoOutsideFeasible_of_p2_p3 hc1 hc3 hc_other (Or.inl rfl)
  have hdiff_pos : 0 < noOutsideCost N.latency v counteregSwapFlow -
      noOutsideCost N.latency v counteregOptFlow := by
    rw [noOutsideCost_counteregSwapFlow_sub_optFlow]
    exact mul_pos (sub_pos.mpr hv_lt) (sub_pos.mpr hl23)
  refine ⟨fun hopt ↦ ?_, fun h ↦ ?_⟩
  · rcases (countereg_isNoOutsideFeasible_iff hc1 hc3 hc_other).mp hopt.to_isNoOutsideFeasible
      with rfl | rfl
    · rfl
    · linarith [hopt.noOutsideCost_le hfeas_opt]
  · subst h; refine ⟨hfeas_opt, fun f' hf' ↦ ?_⟩
    rcases (countereg_isNoOutsideFeasible_iff hc1 hc3 hc_other).mp hf' with rfl | rfl <;> linarith

end CounteregFlows

/-! ### Clarke pivot VCG payments and impossibility of equilibrium tolls -/

section CounteregVCG

private def singleUserP1Flow (u : Bool) :
    PathFlow CounteregVertex CounteregEdge {u' : Bool // u' ≠ u} (odWithout counteregOD u) :=
  fun _ P ↦ if P = counteregP1 then 1 else 0

@[simp] private lemma singleUserP1Flow_P1 (u : Bool) (u' : {x : Bool // x ≠ u}) :
    singleUserP1Flow u u' counteregP1 = 1 := by simp [singleUserP1Flow]
@[simp] private lemma singleUserP1Flow_P2 (u : Bool) (u' : {x : Bool // x ≠ u}) :
    singleUserP1Flow u u' counteregP2 = 0 := by simp [singleUserP1Flow, counteregP1_ne_P2.symm]
@[simp] private lemma singleUserP1Flow_P3 (u : Bool) (u' : {x : Bool // x ≠ u}) :
    singleUserP1Flow u u' counteregP3 = 0 := by simp [singleUserP1Flow, counteregP1_ne_P3.symm]

private lemma univ_subtype_ne_bool (u : Bool) :
    (Finset.univ : Finset {x : Bool // x ≠ u}) = {⟨!u, by cases u <;> decide⟩} := by
  ext ⟨x, hx⟩; cases u <;> cases x <;> first | exact absurd rfl hx | simp

private lemma isNoOutsideOptimal_singleUserP1Flow {N : RoadNetwork CounteregVertex CounteregEdge}
    (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1) (hc2 : 2 ≤ N.capacity .e2)
    (hl12 : TauCeti.walkCost N.latency counteregP1.1 < TauCeti.walkCost N.latency counteregP2.1)
    (hl23 : TauCeti.walkCost N.latency counteregP2.1 < TauCeti.walkCost N.latency counteregP3.1)
    {v : Bool → ℝ} (hv_pos : 0 < v true) (hv_lt : v true < v false) (u : Bool) :
    IsNoOutsideOptimal N (odWithout counteregOD u) (vWithout v u) (singleUserP1Flow u) := by
  refine isNoOutsideOptimal_of_isNoOutsideMarketClearing (τ := 0) ?_
  rw [isNoOutsideMarketClearing_def, isNoOutsideEquilibrium_def, isBinaryFlow_def,
    isUnitSumFlow_def]
  refine ⟨⟨⟨fun u' P ↦ ?_, fun _ ↦ Or.inl rfl⟩, fun u' ↦ ?_, fun u' P hP Q' ↦ ?_⟩,
    fun _ _ _ ↦ le_rfl, fun a b e ↦ ?_, fun _ _ _ _ ↦ rfl⟩
  · rcases countereg_simplePath_cases P with rfl | rfl | rfl <;> simp
  · rw [sum_simplePathFinset_countereg]; simp
  · have hP1 : P = counteregP1 := by
      rcases countereg_simplePath_cases P with rfl | rfl | rfl <;> simp at hP ⊢
    subst hP1
    have hv_nn : 0 ≤ v u'.1 := by cases u'.1 <;> linarith
    rw [pathCost_zero_toll, pathCost_zero_toll]
    refine mul_le_mul_of_nonneg_left ?_ hv_nn
    rcases countereg_simplePath_cases Q' with rfl | rfl | rfl <;>
      first | exact le_rfl | exact hl12.le | exact (hl12.trans hl23).le
  · have hcap_nn := N.capacity_nonneg e
    obtain ⟨he2, he4, he5, he6, he7⟩ := edgeFlow_countereg_other (singleUserP1Flow u)
    cases e
    · rw [edgeFlow_countereg_e1, univ_subtype_ne_bool, Finset.sum_singleton, hc1]; norm_num
    · rw [he2, univ_subtype_ne_bool, Finset.sum_singleton]; simp only [singleUserP1Flow_P1]
      linarith
    · rw [edgeFlow_countereg_e3, univ_subtype_ne_bool, Finset.sum_singleton, hc3]; norm_num
    · rw [he4, univ_subtype_ne_bool, Finset.sum_singleton]; simpa using hcap_nn
    · rw [he5, univ_subtype_ne_bool, Finset.sum_singleton]; simpa using hcap_nn
    · rw [he6, univ_subtype_ne_bool, Finset.sum_singleton]; simpa using hcap_nn
    · rw [he7, univ_subtype_ne_bool, Finset.sum_singleton]; simpa using hcap_nn

/-- Nonnegative edge toll assignment supported on the saturated unit-capacity edges `e₁` and `e₃`
whose induced path tolls on `counteregOptFlow` equal each user's Clarke pivot VCG payment:
`τ(e₃) = vcgPayment N counteregOD v counteregOptFlow false` (paid along `counteregP2`),
`τ(e₁) = vcgPayment N counteregOD v counteregOptFlow true` (paid along `counteregP3`), and `0` on
all remaining edges. -/
@[expose]
noncomputable def counteregVCGTolls (N : RoadNetwork CounteregVertex CounteregEdge)
    (v : Bool → ℝ) : TauCeti.Assignment CounteregEdge ℝ := fun a b e ↦
  match a, b, e with
  | .v1, .v2, .e1 => vcgPayment N counteregOD v counteregOptFlow true
  | .v3, .v6, .e3 => vcgPayment N counteregOD v counteregOptFlow false
  | .v2, .v3, .e2 | .v1, .v5, .e4 | .v5, .v3, .e5 | .v2, .v4, .e6 | .v4, .v6, .e7 => 0

/-- Under `counteregVCGTolls`, every user's routed path in `counteregOptFlow` carries total edge
toll equal to that user's Clarke pivot VCG payment. -/
theorem walkCost_counteregVCGTolls_eq_vcgPayment
    (N : RoadNetwork CounteregVertex CounteregEdge) (v : Bool → ℝ) :
    ∀ u P, counteregOptFlow u P = 1 →
      TauCeti.walkCost (counteregVCGTolls N v) P.1 =
        vcgPayment N counteregOD v counteregOptFlow u := by
  intro u P hP
  have _ := N.capacity
  rcases countereg_simplePath_cases P with rfl | rfl | rfl <;> cases u <;>
    simp [counteregVCGTolls] at hP ⊢

/-- Every edge toll in `counteregVCGTolls` is nonnegative when `counteregOptFlow` is feasible. -/
theorem counteregVCGTolls_nonneg {N : RoadNetwork CounteregVertex CounteregEdge}
    (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1)
    (hc_other : 2 ≤ N.capacity .e2 ∧ 2 ≤ N.capacity .e4 ∧ 2 ≤ N.capacity .e5 ∧
      2 ≤ N.capacity .e6 ∧ 2 ≤ N.capacity .e7) (v : Bool → ℝ) :
    ∀ ⦃a b : CounteregVertex⦄ (e : CounteregEdge a b), 0 ≤ counteregVCGTolls N v e := by
  have hfeas := isNoOutsideFeasible_of_p2_p3 hc1 hc3 hc_other (Or.inl rfl)
  intro _ _ e; cases e <;> first | exact vcgPayment_nonneg v hfeas _ | exact le_rfl

/-- `counteregVCGTolls` vanishes on every edge with strictly positive capacity slack under
`counteregOptFlow`. -/
theorem counteregVCGTolls_eq_zero_of_slack {N : RoadNetwork CounteregVertex CounteregEdge}
    (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1) (v : Bool → ℝ) :
    ∀ ⦃a b : CounteregVertex⦄ (e : CounteregEdge a b),
      edgeFlow counteregOptFlow e < N.capacity e → counteregVCGTolls N v e = 0 := by
  intro _ _ e hlt
  cases e <;> first
    | (rw [edgeFlow_countereg_e1, Fintype.sum_bool, hc1] at hlt; norm_num at hlt)
    | (rw [edgeFlow_countereg_e3, Fintype.sum_bool, hc3] at hlt; norm_num at hlt)
    | rfl

/-- Edge toll assignment setting `τ(e₁) = v true * (l(P₃) - l(P₁))`,
`τ(e₃) = v false * (l(P₂) - l(P₁))`, and `0` on all remaining edges. Since `counteregP2` uses `e₃`
(not `e₁`) and `counteregP3` uses `e₁` (not `e₃`), this assignment transposes the two saturated
edge tolls relative to the VCG path-payment-matching assignment `counteregVCGTolls`. -/
@[expose]
def counteregPrintedTolls (N : RoadNetwork CounteregVertex CounteregEdge)
    (v : Bool → ℝ) : TauCeti.Assignment CounteregEdge ℝ := fun a b e ↦
  match a, b, e with
  | .v1, .v2, .e1 =>
    v true * (TauCeti.walkCost N.latency counteregP3.1 -
      TauCeti.walkCost N.latency counteregP1.1)
  | .v3, .v6, .e3 =>
    v false * (TauCeti.walkCost N.latency counteregP2.1 -
      TauCeti.walkCost N.latency counteregP1.1)
  | .v2, .v3, .e2 | .v1, .v5, .e4 | .v5, .v3, .e5 | .v2, .v4, .e6 | .v4, .v6, .e7 => 0

section ParametricVCG

variable {N : RoadNetwork CounteregVertex CounteregEdge}
  (hc1 : N.capacity .e1 = 1) (hc3 : N.capacity .e3 = 1)
  (hc_other : 2 ≤ N.capacity .e2 ∧ 2 ≤ N.capacity .e4 ∧ 2 ≤ N.capacity .e5 ∧
    2 ≤ N.capacity .e6 ∧ 2 ≤ N.capacity .e7)
  (hl12 : TauCeti.walkCost N.latency counteregP1.1 < TauCeti.walkCost N.latency counteregP2.1)
  (hl23 : TauCeti.walkCost N.latency counteregP2.1 < TauCeti.walkCost N.latency counteregP3.1)
  {v : Bool → ℝ} (hv_pos : 0 < v true) (hv_lt : v true < v false)

include hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt

private lemma countereg_vcgPayment_bool (u : Bool) :
    vcgPayment N counteregOD v counteregOptFlow u =
      v (!u) *
        (TauCeti.walkCost N.latency (if u then counteregP2 else counteregP3).1 -
          TauCeti.walkCost N.latency counteregP1.1) := by
  have hf_opt := (countereg_isNoOutsideOptimal_iff hc1 hc3 hc_other hl23 hv_lt).mpr rfl
  have hf_minus :=
    isNoOutsideOptimal_singleUserP1Flow hc1 hc3 hc_other.1 hl12 hl23 hv_pos hv_lt u
  let uNot : {x : Bool // x ≠ u} := ⟨!u, by cases u <;> decide⟩
  have hsel_opt : selectedPath counteregOptFlow hf_opt.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_opt.to_isNoOutsideFeasible.to_isUnitSumFlow (!u) =
      if u then counteregP2 else counteregP3 :=
    (eq_selectedPath_of_eq_one hf_opt.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_opt.to_isNoOutsideFeasible.to_isUnitSumFlow (by
        cases u
        · exact counteregOptFlow_true_P3
        · exact counteregOptFlow_false_P2)).symm
  have hsel_minus := (eq_selectedPath_of_eq_one hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
      hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow (singleUserP1Flow_P1 u uNot)).symm
  rw [vcgPayment_eq_sum_latency_diff hf_opt u hf_minus, univ_subtype_ne_bool u,
    Finset.sum_singleton]
  change v (!u) * (TauCeti.walkCost N.latency
      (selectedPath counteregOptFlow hf_opt.to_isNoOutsideFeasible.to_isBinaryFlow
        hf_opt.to_isNoOutsideFeasible.to_isUnitSumFlow (!u)).1 -
    TauCeti.walkCost N.latency
      (selectedPath (singleUserP1Flow u) hf_minus.to_isNoOutsideFeasible.to_isBinaryFlow
        hf_minus.to_isNoOutsideFeasible.to_isUnitSumFlow uNot).1) = _
  rw [hsel_opt, hsel_minus]

/-- Clarke pivot VCG payment of the higher value-of-time user `false` under `counteregOptFlow`:
`vcgPayment N counteregOD v counteregOptFlow false = v true * (l(P₃) - l(P₁))`. -/
theorem countereg_vcgPayment_high :
    vcgPayment N counteregOD v counteregOptFlow false =
      v true * (TauCeti.walkCost N.latency counteregP3.1 -
        TauCeti.walkCost N.latency counteregP1.1) :=
  countereg_vcgPayment_bool hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt false

/-- Clarke pivot VCG payment of the lower value-of-time user `true` under `counteregOptFlow`:
`vcgPayment N counteregOD v counteregOptFlow true = v false * (l(P₂) - l(P₁))`. -/
theorem countereg_vcgPayment_low :
    vcgPayment N counteregOD v counteregOptFlow true =
      v false * (TauCeti.walkCost N.latency counteregP2.1 -
        TauCeti.walkCost N.latency counteregP1.1) :=
  countereg_vcgPayment_bool hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt true

/-- For any edge toll assignment `τ` whose path tolls on the routed paths of `counteregOptFlow`
match the Clarke pivot VCG payments, the lower value-of-time user `true` incurs strictly higher
total cost on their assigned path `counteregP3` than on `counteregP2`, by the exact margin
`(v false - v true) * (l(P₂) - l(P₁))`. -/
theorem countereg_pathCost_diff_of_vcg_tolls {τ : TauCeti.Assignment CounteregEdge ℝ}
    (hτ : ∀ u P, counteregOptFlow u P = 1 →
      TauCeti.walkCost τ P.1 = vcgPayment N counteregOD v counteregOptFlow u) :
    pathCost N.latency τ (v true) counteregP3 - pathCost N.latency τ (v true) counteregP2 =
      (v false - v true) *
        (TauCeti.walkCost N.latency counteregP2.1 -
          TauCeti.walkCost N.latency counteregP1.1) := by
  have hτ2 : TauCeti.walkCost τ counteregP2.1 =
      v true * (TauCeti.walkCost N.latency counteregP3.1 -
        TauCeti.walkCost N.latency counteregP1.1) := by
    rw [hτ false counteregP2 counteregOptFlow_false_P2,
      countereg_vcgPayment_high hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt]
  have hτ3 : TauCeti.walkCost τ counteregP3.1 =
      v false * (TauCeti.walkCost N.latency counteregP2.1 -
        TauCeti.walkCost N.latency counteregP1.1) := by
    rw [hτ true counteregP3 counteregOptFlow_true_P3,
      countereg_vcgPayment_low hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt]
  rw [pathCost_def, pathCost_def, hτ2, hτ3]; ring

/-- Impossibility of VCG-induced equilibrium: no edge toll assignment `τ` (even without
nonnegativity or support restrictions) whose path tolls on the routed paths of `counteregOptFlow`
match the Clarke pivot VCG payments can induce `counteregOptFlow` as a user equilibrium. -/
theorem countereg_not_isNoOutsideEquilibrium_of_vcg_tolls
    {τ : TauCeti.Assignment CounteregEdge ℝ}
    (hτ : ∀ u P, counteregOptFlow u P = 1 →
      TauCeti.walkCost τ P.1 = vcgPayment N counteregOD v counteregOptFlow u) :
    ¬ IsNoOutsideEquilibrium N.latency counteregOD v τ counteregOptFlow := by
  intro heq
  have hle := heq.2.2 true counteregP3 counteregOptFlow_true_P3 counteregP2
  have hdiff := countereg_pathCost_diff_of_vcg_tolls hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt hτ
  linarith [mul_pos (sub_pos.mpr hv_lt) (sub_pos.mpr hl12)]

/-- No edge toll assignment `τ` matching the VCG path payments on `counteregOptFlow` can form a
no-outside-option market-clearing pair with `counteregOptFlow`. -/
theorem countereg_not_isNoOutsideMarketClearing_of_vcg_tolls
    {τ : TauCeti.Assignment CounteregEdge ℝ}
    (hτ : ∀ u P, counteregOptFlow u P = 1 →
      TauCeti.walkCost τ P.1 = vcgPayment N counteregOD v counteregOptFlow u) :
    ¬ IsNoOutsideMarketClearing N counteregOD v τ counteregOptFlow := fun hmc ↦
  countereg_not_isNoOutsideEquilibrium_of_vcg_tolls hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt hτ
    hmc.1

/-- In particular, the nonnegative complementary-slack VCG edge tolls `counteregVCGTolls` do not
induce `counteregOptFlow` as a no-outside-option user equilibrium. -/
theorem countereg_not_isNoOutsideEquilibrium_counteregVCGTolls :
    ¬ IsNoOutsideEquilibrium N.latency counteregOD v (counteregVCGTolls N v) counteregOptFlow :=
  countereg_not_isNoOutsideEquilibrium_of_vcg_tolls hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt
    (walkCost_counteregVCGTolls_eq_vcgPayment N v)

/-- Whenever `v false * (l(P₂) - l(P₁)) ≠ v true * (l(P₃) - l(P₁))`, the transposed edge-toll
assignment `counteregPrintedTolls` does not match the users' Clarke pivot VCG payments on their
routed paths in `counteregOptFlow`. -/
theorem counteregPrintedTolls_not_match_vcgPayment
    (hne : v false * (TauCeti.walkCost N.latency counteregP2.1 -
        TauCeti.walkCost N.latency counteregP1.1) ≠
      v true * (TauCeti.walkCost N.latency counteregP3.1 -
        TauCeti.walkCost N.latency counteregP1.1)) :
    ¬ ∀ u P, counteregOptFlow u P = 1 →
      TauCeti.walkCost (counteregPrintedTolls N v) P.1 =
        vcgPayment N counteregOD v counteregOptFlow u := by
  intro hmatch
  have hfalse := hmatch false counteregP2 counteregOptFlow_false_P2
  have hw2 :
      TauCeti.walkCost (counteregPrintedTolls N v) counteregP2.1 =
        v false * (TauCeti.walkCost N.latency counteregP2.1 -
          TauCeti.walkCost N.latency counteregP1.1) := by simp [counteregPrintedTolls]
  rw [hw2, countereg_vcgPayment_high hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt] at hfalse
  exact hne hfalse

end ParametricVCG

/-! ### Transposed edge-toll equilibrium failure and concrete Figure 7 witness -/

/-- The transposed edge-toll assignment `counteregPrintedTolls` also fails to induce
`counteregOptFlow` as a no-outside-option user equilibrium whenever `l(P₂) < l(P₃)` and
`0 < v true`: either `false` strictly prefers `counteregP1` to `counteregP2` or `true` strictly
prefers `counteregP2` to `counteregP3`. -/
theorem countereg_not_isNoOutsideEquilibrium_printedTolls
    {N : RoadNetwork CounteregVertex CounteregEdge}
    (hl23 : TauCeti.walkCost N.latency counteregP2.1 < TauCeti.walkCost N.latency counteregP3.1)
    {v : Bool → ℝ} (hv_pos : 0 < v true) :
    ¬ IsNoOutsideEquilibrium N.latency counteregOD v (counteregPrintedTolls N v)
      counteregOptFlow := by
  intro heq
  have hle_false := heq.2.2 false counteregP2 counteregOptFlow_false_P2 counteregP1
  have hle_true := heq.2.2 true counteregP3 counteregOptFlow_true_P3 counteregP2
  have hsum :
      (pathCost N.latency (counteregPrintedTolls N v) (v false) counteregP2 -
        pathCost N.latency (counteregPrintedTolls N v) (v false) counteregP1) +
      (pathCost N.latency (counteregPrintedTolls N v) (v true) counteregP3 -
        pathCost N.latency (counteregPrintedTolls N v) (v true) counteregP2) =
      v true * (TauCeti.walkCost N.latency counteregP3.1 -
        TauCeti.walkCost N.latency counteregP2.1) := by
    simp only [pathCost_def, walkCost_counteregP1, walkCost_counteregP2, walkCost_counteregP3,
      counteregPrintedTolls]
    ring
  linarith [mul_pos hv_pos (sub_pos.mpr hl23)]

private def figure7Cap : TauCeti.Assignment CounteregEdge ℝ := fun a b e ↦
  match a, b, e with
  | .v1, .v2, .e1 | .v3, .v6, .e3 => 1
  | .v2, .v3, .e2 | .v1, .v5, .e4 | .v5, .v3, .e5 | .v2, .v4, .e6 | .v4, .v6, .e7 => 3

private def figure7Lat : TauCeti.Assignment CounteregEdge ℝ := fun a b e ↦
  match a, b, e with
  | .v1, .v2, .e1 | .v2, .v3, .e2 | .v5, .v3, .e5 => 0
  | .v3, .v6, .e3 | .v1, .v5, .e4 => 1
  | .v2, .v4, .e6 | .v4, .v6, .e7 => 2

private def figure7Network : RoadNetwork CounteregVertex CounteregEdge where
  capacity := figure7Cap
  latency := figure7Lat
  capacity_nonneg _ _ e := by cases e <;> norm_num [figure7Cap]
  latency_nonneg _ _ e := by cases e <;> norm_num [figure7Lat]

private def figure7VoT : Bool → ℝ
  | false => 2
  | true => 1

/-- Concrete road-network and two-user value-of-time instance (`c(e₁) = c(e₃) = 1`, all remaining
capacities `= 3 > 2`, `l(P₁) = 1 < l(P₂) = 2 < l(P₃) = 4`, and `v = (2, 1)`) witnessing joint
non-vacuity of the single-commodity VCG equilibrium impossibility construction, unique optimality
of `counteregOptFlow`, exact VCG payments `(3, 2)`, and failure of both VCG-matching tolls and
`counteregPrintedTolls` to induce `counteregOptFlow` as an equilibrium. -/
theorem exists_countereg_figure7_instance :
    ∃ (N : RoadNetwork CounteregVertex CounteregEdge) (v : Bool → ℝ),
      N.capacity .e1 = 1 ∧ N.capacity .e3 = 1 ∧
      (∀ ⦃a b⦄ (e : CounteregEdge a b),
        ⟨a, b, e⟩ ≠ (⟨.v1, .v2, .e1⟩ : Σ x y, CounteregEdge x y) →
        ⟨a, b, e⟩ ≠ (⟨.v3, .v6, .e3⟩ : Σ x y, CounteregEdge x y) → 2 < N.capacity e) ∧
      TauCeti.walkCost N.latency counteregP1.1 = 1 ∧
      TauCeti.walkCost N.latency counteregP2.1 = 2 ∧
      TauCeti.walkCost N.latency counteregP3.1 = 4 ∧
      v false = 2 ∧ v true = 1 ∧
      (∀ f, IsNoOutsideOptimal N counteregOD v f ↔ f = counteregOptFlow) ∧
      vcgPayment N counteregOD v counteregOptFlow false = 3 ∧
      vcgPayment N counteregOD v counteregOptFlow true = 2 ∧
      (∀ τ : TauCeti.Assignment CounteregEdge ℝ,
        (∀ u P, counteregOptFlow u P = 1 →
          TauCeti.walkCost τ P.1 = vcgPayment N counteregOD v counteregOptFlow u) →
        ¬ IsNoOutsideEquilibrium N.latency counteregOD v τ counteregOptFlow) ∧
      ¬ IsNoOutsideEquilibrium N.latency counteregOD v (counteregVCGTolls N v) counteregOptFlow ∧
      ¬ (∀ u P, counteregOptFlow u P = 1 →
          TauCeti.walkCost (counteregPrintedTolls N v) P.1 =
            vcgPayment N counteregOD v counteregOptFlow u) ∧
      ¬ IsNoOutsideEquilibrium N.latency counteregOD v (counteregPrintedTolls N v)
        counteregOptFlow := by
  have hc1 : figure7Network.capacity .e1 = 1 := rfl
  have hc3 : figure7Network.capacity .e3 = 1 := rfl
  have hc_other :
      2 ≤ figure7Network.capacity .e2 ∧ 2 ≤ figure7Network.capacity .e4 ∧
        2 ≤ figure7Network.capacity .e5 ∧ 2 ≤ figure7Network.capacity .e6 ∧
        2 ≤ figure7Network.capacity .e7 := by norm_num [figure7Network, figure7Cap]
  have hl1 : TauCeti.walkCost figure7Network.latency counteregP1.1 = 1 := by
    norm_num [figure7Network, figure7Lat]
  have hl2 : TauCeti.walkCost figure7Network.latency counteregP2.1 = 2 := by
    norm_num [figure7Network, figure7Lat]
  have hl3 : TauCeti.walkCost figure7Network.latency counteregP3.1 = 4 := by
    norm_num [figure7Network, figure7Lat]
  have hl12 : TauCeti.walkCost figure7Network.latency counteregP1.1 <
      TauCeti.walkCost figure7Network.latency counteregP2.1 := by linarith
  have hl23 : TauCeti.walkCost figure7Network.latency counteregP2.1 <
      TauCeti.walkCost figure7Network.latency counteregP3.1 := by linarith
  have hv_pos : 0 < figure7VoT true := by norm_num [figure7VoT]
  have hv_lt : figure7VoT true < figure7VoT false := by norm_num [figure7VoT]
  have hvcg_f : vcgPayment figure7Network counteregOD figure7VoT counteregOptFlow false = 3 := by
    rw [countereg_vcgPayment_high hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt, hl3, hl1]
    norm_num [figure7VoT]
  have hvcg_t : vcgPayment figure7Network counteregOD figure7VoT counteregOptFlow true = 2 := by
    rw [countereg_vcgPayment_low hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt, hl2, hl1]
    norm_num [figure7VoT]
  have hne : figure7VoT false * (TauCeti.walkCost figure7Network.latency counteregP2.1 -
      TauCeti.walkCost figure7Network.latency counteregP1.1) ≠
    figure7VoT true * (TauCeti.walkCost figure7Network.latency counteregP3.1 -
      TauCeti.walkCost figure7Network.latency counteregP1.1) := by
    rw [hl1, hl2, hl3]; norm_num [figure7VoT]
  refine ⟨figure7Network, figure7VoT, hc1, hc3, fun _ _ e he1 he3 ↦ ?_, hl1, hl2, hl3, rfl, rfl,
    fun f ↦ countereg_isNoOutsideOptimal_iff hc1 hc3 hc_other hl23 hv_lt, hvcg_f, hvcg_t,
    fun τ hτ ↦ countereg_not_isNoOutsideEquilibrium_of_vcg_tolls hc1 hc3 hc_other hl12 hl23
      hv_pos hv_lt hτ,
    countereg_not_isNoOutsideEquilibrium_counteregVCGTolls hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt,
    counteregPrintedTolls_not_match_vcgPayment hc1 hc3 hc_other hl12 hl23 hv_pos hv_lt hne,
    countereg_not_isNoOutsideEquilibrium_printedTolls hl23 hv_pos⟩
  cases e <;> first | exact absurd rfl he1 | exact absurd rfl he3 |
    norm_num [figure7Network, figure7Cap]

end CounteregVCG

end Papers.arxiv_2203_17150
