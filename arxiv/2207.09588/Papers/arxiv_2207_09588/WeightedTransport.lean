module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitri Bertsekas, "New Auction Algorithms
   for Path Planning, Network Transport, and Reinforcement Learning", arXiv:2207.09588 (v1),
   https://arxiv.org/abs/2207.09588. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09588.Defs
public import Papers.arxiv_2207_09588.Invariants
public import Papers.arxiv_2207_09588.Termination
public import Papers.arxiv_2207_09588.OptimalityAndScaling
public import Papers.arxiv_2207_09588.NetworkTransport
public import PaperLib.Combinatorics.Network.MinCostFlow
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Function

import PaperLib.Optimization.Combinatorial.ShortestPath
import TauCeti.Combinatorics.Network.Decomposition

/-!
# Linearly Weighted and Convex Separable Network Transport via AWPC

Formalization of Section 5.2 (linearly weighted minimum-cost network transport via AWPC/ModAWPC
augmentations on the reduced graph, `ε`-complementary slackness suboptimality and duality bounds,
small-`ε` exactness) and Section 5.3 (convex separable cost extensions and `ε`-CS optimality
bounds) from `Auction_Path_Planning.tex`.

## Main declarations
- `Papers.arxiv_2207_09588.residualMinWeight`,
  `Papers.arxiv_2207_09588.liftMinReducedWalk`,
  `Papers.arxiv_2207_09588.nonnegCycleWeights_residualMinWeight`
- `Papers.arxiv_2207_09588.FlowEpsCS`,
  `Papers.arxiv_2207_09588.flowEpsCS_zero_iff_isComplementarySlack`,
  `Papers.arxiv_2207_09588.FlowEpsCS.dual_gap_bound`,
  `Papers.arxiv_2207_09588.FlowEpsCS.suboptimality_bound`,
  `Papers.arxiv_2207_09588.FlowEpsCSWithTop.augmentWalk_preserve`,
  `Papers.arxiv_2207_09588.minCostFlow_modAWPC_step`,
  `Papers.arxiv_2207_09588.minCostFlow_small_eps_exact_step`,
  `Papers.arxiv_2207_09588.minCostFlow_small_eps_multi_terminates`,
  `Papers.arxiv_2207_09588.minCostFlow_small_eps_witness`
- `Papers.arxiv_2207_09588.separableCost`,
  `Papers.arxiv_2207_09588.IsSeparableMinCost`,
  `Papers.arxiv_2207_09588.SeparableEpsCS`,
  `Papers.arxiv_2207_09588.separableEpsCS_linear_iff`,
  `Papers.arxiv_2207_09588.SeparableEpsCS.of_convex_deriv`,
  `Papers.arxiv_2207_09588.SeparableEpsCS.suboptimality_bound`,
  `Papers.arxiv_2207_09588.SeparableEpsCS.isSeparableMinCost_of_zero`

## Source correspondence
- `Auction_Path_Planning.tex` (`arXiv:2207.09588v1`):
  - Section 5.2 (L746-756): linearly weighted minimum-cost fixed-flow transport via AWPC with
    price reuse and `ε`-suboptimality.
  - Section 5.3 (L757-764): convex separable cost functions `∑ f_{ij}(x_{ij})` and `ε`-CS.

## Formalization Notes
None in this module.
-/

public section

namespace Papers.arxiv_2207_09588

open TauCeti

section MinCostFlows
variable {V : Type*} {Q : V → V → Type*}

/-- Minimum signed residual cost over positive-capacity residual arrows `a : ResidualHom Q u v`
under flow `f` (`0` when none exist). -/
noncomputable def residualMinWeight [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) (u v : V) : ℝ := by
  classical
  let S := Finset.univ.filter fun a : ResidualHom Q u v ↦ 0 < residualCapacity 0 cap f.toFun a
  exact if h : S.Nonempty then S.inf' h (fun a ↦ residualCost c a) else 0

lemma residualMinWeight_le [Fintype V] [∀ u v, Fintype (Q u v)] (c cap : Assignment Q ℝ)
    {s t : V} (f : Flow cap s t) {u v : V} (a : ResidualHom Q u v)
    (ha : 0 < residualCapacity 0 cap f.toFun a) :
    residualMinWeight c cap f u v ≤ residualCost c a := by
  classical
  let S := Finset.univ.filter fun b : ResidualHom Q u v ↦ 0 < residualCapacity 0 cap f.toFun b
  have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have hne : S.Nonempty := ⟨a, hmem⟩
  dsimp only [residualMinWeight]
  split_ifs with h'
  · exact Finset.inf'_le (fun b ↦ residualCost c b) hmem
  · exact absurd hne h'

lemma exists_residualArrow_eq_residualMinWeight [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (hadj : (reducedDigraph cap f).Adj u v) :
    ∃ a : ResidualHom Q u v,
      0 < residualCapacity 0 cap f.toFun a ∧ residualCost c a = residualMinWeight c cap f u v := by
  classical
  rw [reducedDigraph_adj] at hadj
  obtain ⟨a₀, ha₀⟩ := hadj.2
  let S := Finset.univ.filter fun b : ResidualHom Q u v ↦ 0 < residualCapacity 0 cap f.toFun b
  have hne : S.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩⟩
  obtain ⟨a, ha_mem, ha_eq⟩ := Finset.exists_mem_eq_inf' hne (fun b ↦ residualCost c b)
  refine ⟨a, (Finset.mem_filter.mp ha_mem).2, ?_⟩
  dsimp only [residualMinWeight]
  split_ifs with h'
  · exact ha_eq.symm
  · exact absurd hne h'

/-- Lifts a walk in `reducedDigraph cap f` to a positive-capacity residual walk in `ResidualHom Q`
choosing a minimum-cost residual arrow at each step. -/
noncomputable def liftMinReducedWalk [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) :
    ∀ {u v : V}, ArrowWalk (reducedDigraph cap f).AdjHom u v → ArrowWalk (ResidualHom Q) u v
  | _, _, .nil u => .nil u
  | _, _, .cons w e =>
    (liftMinReducedWalk c cap f w).cons
      (Classical.choose (exists_residualArrow_eq_residualMinWeight c cap f e.down))

@[simp] lemma liftMinReducedWalk_vertices [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (w : ArrowWalk (reducedDigraph cap f).AdjHom u v) :
    (liftMinReducedWalk c cap f w).vertices = w.vertices := by
  induction w with
  | nil => simp [liftMinReducedWalk]
  | cons _ _ ih => simp [liftMinReducedWalk, ih]

lemma liftMinReducedWalk_pos [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (w : ArrowWalk (reducedDigraph cap f).AdjHom u v) :
    ∀ a ∈ (liftMinReducedWalk c cap f w).arrows, 0 < residualCapacity 0 cap f.toFun a.2.2 := by
  induction w with
  | nil => simp [liftMinReducedWalk]
  | cons _ e ih =>
    intro a ha
    rw [liftMinReducedWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact ih a ha
    · exact (Classical.choose_spec (exists_residualArrow_eq_residualMinWeight c cap f e.down)).1

lemma liftMinReducedWalk_isPath [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    {w : ArrowWalk (reducedDigraph cap f).AdjHom u v} (hw : w.IsPath) :
    (liftMinReducedWalk c cap f w).IsPath := by
  rwa [ArrowWalk.isPath_def, liftMinReducedWalk_vertices, ← ArrowWalk.isPath_def]

theorem walkCost_liftMinReducedWalk [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (w : ArrowWalk (reducedDigraph cap f).AdjHom u v) :
    walkCost (residualCost c) (liftMinReducedWalk c cap f w) =
      walkWeight (residualMinWeight c cap f) w := by
  induction w with
  | nil => simp [liftMinReducedWalk]
  | cons _ e ih =>
    rw [liftMinReducedWalk, walkCost_cons, walkWeight_cons, ih,
      (Classical.choose_spec (exists_residualArrow_eq_residualMinWeight c cap f e.down)).2]

private lemma mem_liftMinReducedWalk_arrows [Fintype V] [∀ u v, Fintype (Q u v)]
    (c cap : Assignment Q ℝ) {s t : V} (f : Flow cap s t) {u v : V}
    (w : ArrowWalk (reducedDigraph cap f).AdjHom u v) {p : V → WithTop ℝ}
    (hmod : ModDownhillPathProperty (residualMinWeight c cap f) p w)
    {a : Σ x y, ResidualHom Q x y} (ha : a ∈ (liftMinReducedWalk c cap f w).arrows) :
    residualCost c a.2.2 = residualMinWeight c cap f a.1 a.2.1 ∧
      IsLevelOrDownhill (residualMinWeight c cap f) p a.1 a.2.1 ∧
      a.1 ∈ w.vertices ∧ a.2.1 ∈ w.vertices := by
  let _ : Quiver V := ⟨(reducedDigraph cap f).AdjHom⟩
  induction w with
  | nil => simp [liftMinReducedWalk] at ha
  | @cons m z q e ih =>
    have hcons := (modDownhillPathProperty_cons _ _ _ _).mp hmod
    rw [liftMinReducedWalk, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · obtain ⟨hc, hld, hx, hy⟩ := ih hcons.1 ha
      refine ⟨hc, hld, ?_, ?_⟩ <;>
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ ‹_›
    · refine ⟨(Classical.choose_spec
        (exists_residualArrow_eq_residualMinWeight c cap f e.down)).2, hcons.2, ?_, ?_⟩
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ (Quiver.Path.end_mem_vertices q)
      · rw [ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_right _ (List.mem_singleton_self _)

/-- When `f` is a minimum-cost flow for `c`, `residualMinWeight c cap f` has nonnegative cycle
weights on `reducedDigraph cap f` (via `Flow.klein_isMinCost_tfae`). -/
theorem nonnegCycleWeights_residualMinWeight [Fintype V] [∀ u v, Fintype (Q u v)]
    {c cap : Assignment Q ℝ} {s t : V} {f : Flow cap s t} (hf : f.IsMinCost c) :
    NonnegCycleWeights (reducedDigraph cap f) (residualMinWeight c cap f) := by
  rw [nonnegCycleWeights_iff]
  intro u w
  rw [← walkCost_liftMinReducedWalk]
  obtain ⟨q, hq⟩ := ArrowWalk.exists_coePositive_eq (liftMinReducedWalk c cap f w)
    (liftMinReducedWalk_pos c cap f w)
  rw [← hq]
  have hklein : ∀ (v : V) (p : ArrowWalk (PositiveHom (residualCapacity 0 cap f.toFun)) v v),
      0 ≤ walkCost (residualCost c) p.coePositive :=
    ((Flow.klein_isMinCost_tfae c f).out 1 2).mp hf
  exact hklein u q

/-- **`ε`-Complementary Slackness for Linearly Weighted Flows** (Sec. 5.2, L753): every
positive-capacity residual arrow `a : ResidualHom Q x y` satisfies
`p x ≤ residualCost c a + p y + ε`, equivalently `(-p y) - (-p x) ≤ residualCost c a + ε`. -/
def FlowEpsCS (cap c f : Assignment Q ℝ) (ε : ℝ) (p : V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
    0 < residualCapacity 0 cap f a → p x ≤ residualCost c a + p y + ε

lemma flowEpsCS_def (cap c f : Assignment Q ℝ) (ε : ℝ) (p : V → ℝ) :
    FlowEpsCS cap c f ε p =
      (∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
        0 < residualCapacity 0 cap f a → p x ≤ residualCost c a + p y + ε) := by
  unfold FlowEpsCS; rfl

@[simp, grind =] lemma flowEpsCS_iff (cap c f : Assignment Q ℝ) (ε : ℝ) (p : V → ℝ) :
    FlowEpsCS cap c f ε p ↔
      ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
        0 < residualCapacity 0 cap f a → p x ≤ residualCost c a + p y + ε := Iff.rfl

/-- At `ε = 0`, `FlowEpsCS cap c f 0 p` coincides with `IsComplementarySlack 0 cap c f (-p)`. -/
theorem flowEpsCS_zero_iff_isComplementarySlack (cap c f : Assignment Q ℝ) (p : V → ℝ) :
    FlowEpsCS cap c f 0 p ↔ IsComplementarySlack 0 cap c f (-p) := by
  rw [flowEpsCS_iff, isComplementarySlack_iff_residual]
  refine forall_congr' fun x ↦ forall_congr' fun y ↦ forall_congr' fun a ↦
    imp_congr_right fun _ ↦ ?_
  simp only [Pi.neg_apply]
  constructor <;> intro h <;> linarith

/-- **Duality Gap Bound for `FlowEpsCS`** (Sec. 5.2, L753): under `0 ≤ ε` and `FlowEpsCS`, the
primal-dual gap with dual potential `π = -p` is at most `ε * ∑_{(u,v)} cap e`. -/
theorem FlowEpsCS.dual_gap_bound [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap : Assignment Q ℝ} {s t : V} {c : Assignment Q ℝ} {f : Flow cap s t} {ε : ℝ}
    (hε : 0 ≤ ε) {p : V → ℝ} (hcs : FlowEpsCS cap c f.toFun ε p) :
    assignmentCost c f.toFun - minCostDualObjective 0 cap (excessAt f.toFun) c (-p) ≤
      ε * arrowSum cap Finset.univ Finset.univ := by
  have hrc := assignmentCost_reducedCost c (-p) f.toFun
  have heq : assignmentCost c f.toFun - minCostDualObjective 0 cap (excessAt f.toFun) c (-p) =
      ∑ x, ∑ y, ∑ e : Q x y,
        (f.toFun e * max (c.reducedCost (-p) e) 0 +
          (cap e - f.toFun e) * max (-c.reducedCost (-p) e) 0) := by
    have hcost : assignmentCost c f.toFun =
        (∑ v : V, excessAt f.toFun v • (-p v)) + assignmentCost (c.reducedCost (-p)) f.toFun := by
      rw [hrc]; simp only [Pi.neg_apply, smul_eq_mul]; ring
    rw [hcost, minCostDualObjective_def]
    simp only [Pi.zero_apply, Pi.neg_apply, add_sub_add_left_eq_sub,
      assignmentCost_def, smul_eq_mul]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
      Finset.sum_congr rfl fun e _ ↦ ?_
    have hz := (max_zero_sub_max_neg_zero_eq_self (c.reducedCost (-p) e)).symm
    linear_combination f.toFun e * hz
  rw [heq, arrowSum_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have hf_ge : 0 ≤ f.toFun e := f.nonneg e
  have hf_le : f.toFun e ≤ cap e := f.toBoundedFlow.le_upper e
  have h1 : f.toFun e * max (c.reducedCost (-p) e) 0 ≤ f.toFun e * ε := by
    rcases eq_or_lt_of_le hf_ge with h0 | hpos
    · rw [← h0]; simp
    · have hrc_le : c.reducedCost (-p) e ≤ ε := by
        have hp := hcs (Sum.inr e : ResidualHom Q y x) (by simpa [residualCapacity_inr] using hpos)
        simp only [residualCost_inr] at hp
        rw [Assignment.reducedCost_apply, Pi.neg_apply, Pi.neg_apply]
        linarith
      exact mul_le_mul_of_nonneg_left (max_le hrc_le hε) hf_ge
  have h2 : (cap e - f.toFun e) * max (-c.reducedCost (-p) e) 0 ≤ (cap e - f.toFun e) * ε := by
    rcases eq_or_lt_of_le hf_le with hcap | hlt
    · rw [hcap, sub_self]; simp
    · have hrc_le : -c.reducedCost (-p) e ≤ ε := by
        have hp := hcs (Sum.inl e : ResidualHom Q x y)
          (by simpa [residualCapacity_inl, sub_pos] using hlt)
        simp only [residualCost_inl] at hp
        rw [Assignment.reducedCost_apply, Pi.neg_apply, Pi.neg_apply]
        linarith
      exact mul_le_mul_of_nonneg_left (max_le hrc_le hε) (sub_nonneg.mpr hf_le)
  linarith

/-- **`ε`-Suboptimality Bound for `FlowEpsCS`** (Sec. 5.2, L753): every flow `f` satisfying
`FlowEpsCS cap c f.toFun ε p` (`0 ≤ ε`) is within `ε * ∑ cap` of any equal-value flow `g`. -/
theorem FlowEpsCS.suboptimality_bound [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap : Assignment Q ℝ} {s t : V} {c : Assignment Q ℝ} {f g : Flow cap s t}
    (hg : g.val = f.val) {ε : ℝ} (hε : 0 ≤ ε) {p : V → ℝ} (hcs : FlowEpsCS cap c f.toFun ε p) :
    assignmentCost c f.toFun ≤
      assignmentCost c g.toFun + ε * arrowSum cap Finset.univ Finset.univ := by
  classical
  have hex : excessAt g.toFun = excessAt f.toFun := by
    rw [g.toBoundedFlow.excessAt_eq_single_sub_single,
      f.toBoundedFlow.excessAt_eq_single_sub_single, hg]
  let eg : ExcessFlow 0 cap (excessAt f.toFun) := ⟨g.toFun, g.mem_Icc, hex⟩
  have hweak := minCostDualObjective_le_assignmentCost c eg (-p)
  have hgap := hcs.dual_gap_bound hε
  dsimp only [eg] at hweak
  linarith

/-- `WithTop ℝ` price version of `FlowEpsCS` for AWPC/ModAWPC iterates. -/
def FlowEpsCSWithTop (cap c f : Assignment Q ℝ) (ε : ℝ) (p : V → WithTop ℝ) : Prop :=
  ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
    0 < residualCapacity 0 cap f a →
      p x ≤ ((residualCost c a : ℝ) : WithTop ℝ) + p y + (ε : WithTop ℝ)

@[simp] lemma flowEpsCSWithTop_iff (cap c f : Assignment Q ℝ) (ε : ℝ) (p : V → WithTop ℝ) :
    FlowEpsCSWithTop cap c f ε p ↔
      ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
        0 < residualCapacity 0 cap f a →
          p x ≤ ((residualCost c a : ℝ) : WithTop ℝ) + p y + (ε : WithTop ℝ) := Iff.rfl

theorem FlowEpsCSWithTop.of_finite {cap c f : Assignment Q ℝ} {ε : ℝ} {p : V → ℝ}
    (hcs : FlowEpsCS cap c f ε p) : FlowEpsCSWithTop cap c f ε (fun v ↦ (p v : WithTop ℝ)) := by
  rw [flowEpsCSWithTop_iff]
  intro x y a ha
  exact_mod_cast hcs a ha

private lemma modDownhill_to_reverse_epsCS [Fintype V] [∀ u v, Fintype (Q u v)]
    {c cap : Assignment Q ℝ} {s t : V} {f : Flow cap s t} {p : V → WithTop ℝ}
    {w : ArrowWalk (reducedDigraph cap f).AdjHom s t}
    (hmod : ModDownhillPathProperty (residualMinWeight c cap f) p w)
    (htop : TopClosed (reducedDigraph cap f) p) (hpt : p t ≠ ⊤)
    {ε : ℝ} (hε : 0 ≤ ε) {x y : V} {a : ResidualHom Q x y}
    (hmem : (⟨y, x, (a.swap : ResidualHom Q y x)⟩ : Σ u v, ResidualHom Q u v) ∈
      (liftMinReducedWalk c cap f w).arrows) :
    p x ≤ ((residualCost c a : ℝ) : WithTop ℝ) + p y + (ε : WithTop ℝ) ∧
      p x ≠ ⊤ ∧ p y ≠ ⊤ := by
  obtain ⟨hc, hld, hy_v, hx_v⟩ := mem_liftMinReducedWalk_arrows c cap f w hmod hmem
  have hpx : p x ≠ ⊤ := topClosed_ne_top_of_walk htop w hpt x hx_v
  have hpy : p y ≠ ⊤ := topClosed_ne_top_of_walk htop w hpt y hy_v
  obtain ⟨rx, hrx⟩ := WithTop.ne_top_iff_exists.mp hpx
  obtain ⟨ry, hry⟩ := WithTop.ne_top_iff_exists.mp hpy
  rw [isLevelOrDownhill_iff, ← hrx, ← hry, ← WithTop.coe_add, WithTop.coe_le_coe] at hld
  have hcost : residualCost c a = -residualMinWeight c cap f y x := by
    have hsym := residualCost_symm c a
    rw [ResidualHom.symm_def] at hsym
    rw [← hc]
    linarith
  refine ⟨?_, hpx, hpy⟩
  rw [← hrx, ← hry, hcost, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]
  linarith

/-- **Section 5.2 Price Preservation under Augmentation**: augmenting a flow `f` along the walk
lifted from a terminating `ModAWPC` path `w` preserves `FlowEpsCSWithTop` and `TopClosed` at the
exact same terminal price vector `p` (backward residual arcs satisfy `0`-slackness because `w` is
downhill/level). -/
theorem FlowEpsCSWithTop.augmentWalk_preserve [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap c : Assignment Q ℝ} {s t : V} {f : Flow cap s t} {ε : ℝ} (hε : 0 ≤ ε)
    {p : V → WithTop ℝ} (hcs : FlowEpsCSWithTop cap c f.toFun ε p)
    (htop : TopClosed (reducedDigraph cap f) p) (hpt : p t ≠ ⊤)
    {w : ArrowWalk (reducedDigraph cap f).AdjHom s t} (hw : w.IsPath)
    (hmod : ModDownhillPathProperty (residualMinWeight c cap f) p w)
    {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ a ∈ (liftMinReducedWalk c cap f w).arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2) :
    let P := liftMinReducedWalk c cap f w
    let f' := f.augmentWalk P (liftMinReducedWalk_isPath c cap f hw).nodup_arrows hq0 hq
    FlowEpsCSWithTop cap c f'.toFun ε p ∧ TopClosed (reducedDigraph cap f') p := by
  intro P f'
  have hswap : ∀ {x y : V} (a : ResidualHom Q x y),
      0 < residualCapacity 0 cap f'.toFun a → ¬ 0 < residualCapacity 0 cap f.toFun a →
      (⟨y, x, (a.swap : ResidualHom Q y x)⟩ : Σ u v, ResidualHom Q u v) ∈ P.arrows := by
    intro x y a hpos' hnpos
    rw [Flow.augmentWalk_toFun, residualCapacity_residualUpdate] at hpos'
    have hsw : 0 < walkAssignment P q (a.swap : ResidualHom Q y x) := by
      by_contra hle0
      have hwa : (0 : ℝ) ≤ walkAssignment P q a := walkAssignment_nonneg P hq0 x y a
      have hres : residualCapacity 0 cap f.toFun a ≤ 0 := not_lt.mp hnpos
      have hsw' : walkAssignment P q (a.swap : ResidualHom Q y x) ≤ 0 := not_lt.mp hle0
      linarith
    by_contra hnot
    rw [walkAssignment_eq_zero_of_notMem P q hnot] at hsw
    exact lt_irrefl 0 hsw
  rw [flowEpsCSWithTop_iff, topClosed_iff]
  refine ⟨fun x y a hpos' ↦ ?_, fun x y hx hadj ↦ ?_⟩
  · by_cases hpos : 0 < residualCapacity 0 cap f.toFun a
    · exact hcs a hpos
    · exact (modDownhill_to_reverse_epsCS hmod htop hpt hε (hswap a hpos' hpos)).1
  · rw [reducedDigraph_adj] at hadj
    obtain ⟨a, ha⟩ := hadj.2
    by_cases hpos : 0 < residualCapacity 0 cap f.toFun a
    · exact (topClosed_iff _ _).mp htop hx ((reducedDigraph_adj cap f x y).mpr ⟨hadj.1, ⟨a, hpos⟩⟩)
    · exact absurd hx (modDownhill_to_reverse_epsCS hmod htop hpt hε (hswap a ha hpos)).2.1

private lemma epsCSWithTop_top_closed_reconcile [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap c : Assignment Q ℝ} {s t : V} {f : Flow cap s t} {ε : ℝ}
    {pOld : V → ℝ} {pNew : V → WithTop ℝ}
    (hmono : ∀ v, (pOld v : WithTop ℝ) ≤ pNew v)
    (hcs : FlowEpsCSWithTop cap c f.toFun ε pNew)
    (htop : TopClosed (reducedDigraph cap f) pNew)
    (htop_same : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y), pNew x = ⊤ → pNew y = ⊤ →
      0 < residualCapacity 0 cap f.toFun a → pOld x ≤ residualCost c a + pOld y + ε) :
    ∃ pNext : V → ℝ, (∀ v, pOld v ≤ pNext v) ∧ FlowEpsCS cap c f.toFun ε pNext := by
  classical
  let topArrows : Finset (Σ x y, ResidualHom Q x y) :=
    Finset.univ.filter fun a ↦
      pNew a.1 ≠ ⊤ ∧ pNew a.2.1 = ⊤ ∧ 0 < residualCapacity 0 cap f.toFun a.2.2
  let bound : (Σ x y, ResidualHom Q x y) → ℝ := fun a ↦
    if h : pNew a.1 = ⊤ then 0
    else (pNew a.1).untop h - residualCost c a.2.2 - ε - pOld a.2.1
  let C : ℝ := if h : topArrows.Nonempty then max 0 (topArrows.sup' h bound) else 0
  have hC0 : 0 ≤ C := by
    dsimp only [C]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hC_ge : ∀ a ∈ topArrows, bound a ≤ C := fun a ha ↦ by
    dsimp only [C]; split_ifs with hne
    · exact le_max_of_le_right (Finset.le_sup' bound ha)
    · exact absurd ⟨a, ha⟩ hne
  refine ⟨fun v ↦ if hv : pNew v = ⊤ then pOld v + C else (pNew v).untop hv, fun v ↦ ?_, ?_⟩
  · dsimp only; split_ifs with hv
    · linarith
    · exact WithTop.coe_le_coe.mp (by simpa [WithTop.coe_untop] using hmono v)
  · intro x y a ha
    by_cases hx : pNew x = ⊤ <;> by_cases hy : pNew y = ⊤
    · simp only [hx, hy, ↓reduceDIte]
      linarith [htop_same a hx hy ha]
    · by_cases hxy : x = y
      · subst hxy; exact absurd hx hy
      · exact absurd ((topClosed_iff _ _).mp htop hx
          ((reducedDigraph_adj cap f x y).mpr ⟨hxy, ⟨a, ha⟩⟩)) hy
    · simp only [hx, hy, ↓reduceDIte]
      have ha_mem : (⟨x, y, a⟩ : Σ u v, ResidualHom Q u v) ∈ topArrows :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy, ha⟩
      have hbd := hC_ge ⟨x, y, a⟩ ha_mem
      dsimp only [bound] at hbd
      simp only [hx, ↓reduceDIte] at hbd
      linarith
    · simp only [hx, hy, ↓reduceDIte]
      have hp := (flowEpsCSWithTop_iff _ _ _ _ _).mp hcs a ha
      rw [← WithTop.coe_untop (pNew x) hx, ← WithTop.coe_untop (pNew y) hy,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe] at hp
      exact hp

private lemma exists_walk_min_cost [Fintype V] [∀ u v, Fintype (Q u v)]
    {c cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) (hf : f.IsMinCost c)
    (w : ArrowWalk (reducedDigraph cap f).AdjHom s t)
    (hw : ∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t,
      walkWeight (residualMinWeight c cap f) w ≤ walkWeight (residualMinWeight c cap f) q) :
    ∀ γ : ArrowWalk (ResidualHom Q) s t,
      (∀ a ∈ γ.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) →
      walkCost (residualCost c) (liftMinReducedWalk c cap f w) ≤ walkCost (residualCost c) γ := by
  classical
  intro γ hγ
  let capR := residualCapacity 0 cap f.toFun
  have _ : ∀ u v : V, Finite (PositiveHom capR u v) := fun _ _ ↦ Subtype.finite
  obtain ⟨γp, hγp⟩ := ArrowWalk.exists_coePositive_eq γ hγ
  let wt : ∀ {u v : V}, PositiveHom capR u v → ℝ := fun a ↦ residualCost c a.1
  have conv : ∀ {u v : V} (p : ArrowWalk (PositiveHom capR) u v),
      walkCost (residualCost c) p.coePositive =
        @Quiver.Path.addWeight V ⟨PositiveHom capR⟩ ℝ _ wt u v p := by
    intro u v p
    rw [walkCost_coePositive]
    let _ : Quiver V := ⟨PositiveHom capR⟩
    induction p with | nil => simp | cons _ _ ih => simp [wt, ih]
  have hklein : ∀ (v : V) (p : ArrowWalk (PositiveHom capR) v v),
      0 ≤ walkCost (residualCost c) p.coePositive :=
    ((Flow.klein_isMinCost_tfae c f).out 1 2).mp hf
  have hcons_pos : @Quiver.IsConservativeWeight V ⟨PositiveHom capR⟩ ℝ _ _ wt := by
    rw [@Quiver.isConservativeWeight_iff V ⟨PositiveHom capR⟩ ℝ _ _]
    intro v cyc
    rw [← conv cyc]
    exact hklein v cyc
  obtain ⟨(γ₀ : ArrowWalk (PositiveHom capR) s t), hγ₀_nd, -, hγ₀_wt⟩ :=
    @Quiver.IsConservativeWeight.exists_nodup_vertices_addWeight_le
      V ⟨PositiveHom capR⟩ ℝ _ _ _ wt hcons_pos s t γp
  have hγ₀_le : walkCost (residualCost c) γ₀.coePositive ≤ walkCost (residualCost c) γ := by
    rw [← hγp, conv γ₀, conv γp]
    exact hγ₀_wt
  have hnodup_red : ∀ {x y : V} (q : ArrowWalk (PositiveHom capR) x y), q.IsPath →
      ∃ r : ArrowWalk (reducedDigraph cap f).AdjHom x y,
        walkWeight (residualMinWeight c cap f) r ≤ walkCost (residualCost c) q.coePositive := by
    let _ : Quiver V := ⟨PositiveHom capR⟩
    intro x y q hqp
    induction q with
    | nil => exact ⟨.nil x, by simp⟩
    | @cons m z q₀ e ih =>
      obtain ⟨r₀, hr₀⟩ := ih (ArrowWalk.IsPath.of_cons (p := q₀) (e := e) hqp)
      have hne : m ≠ z := fun h ↦
        ArrowWalk.IsPath.target_notMem_vertices_of_cons (p := q₀) (e := e) hqp
          (h ▸ Quiver.Path.end_mem_vertices q₀)
      have hadj : (reducedDigraph cap f).Adj m z :=
        (reducedDigraph_adj cap f m z).mpr ⟨hne, ⟨e.1, e.2⟩⟩
      refine ⟨r₀.cons ⟨hadj⟩, ?_⟩
      rw [walkWeight_cons, ArrowWalk.coePositive_cons, walkCost_cons]
      exact add_le_add hr₀ (residualMinWeight_le c cap f e.1 e.2)
  obtain ⟨r, hr⟩ := hnodup_red γ₀ ((ArrowWalk.isPath_def _).mpr hγ₀_nd)
  rw [walkCost_liftMinReducedWalk]
  exact (hw r).trans (hr.trans hγ₀_le)

/-- **Section 5.2 Single-Phase `ModAWPC` Step (L746-756)**: starting from a minimum-cost flow
`f : Flow cap s t` (`s ≠ t`) and finite prices `p₀` satisfying `FlowEpsCS cap c f.toFun ε p₀`, any
`IsModAWPCRun` on `reducedDigraph cap f` with weight `residualMinWeight c cap f` either reaches
`t` and augments `f` by `q ≤ r - f.val` to `f'` preserving `FlowEpsCS` at updated monotonic prices
`p' ≥ p₀` (hence `f'` satisfies the `ε * ∑ cap` duality/suboptimality bound), or diverges yielding a
saturated `s`-`t` min-cut proving `r` is infeasible. -/
theorem minCostFlow_modAWPC_step [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {cap c : Assignment Q ℝ} {s t : V} (hst : s ≠ t) (f : Flow cap s t) (hf : f.IsMinCost c)
    {r : ℝ} (hfr : f.val < r) {ε : ℝ} (hε : 0 < ε) {p₀ : V → ℝ}
    (hp₀ : FlowEpsCS cap c f.toFun ε p₀)
    {seq : ℕ → AuctionIterate (reducedDigraph cap f) s}
    (hrun : IsModAWPCRun (residualMinWeight c cap f) ε s t p₀ seq) :
    (∃ (m : ℕ) (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ [])
        (f' : Flow cap s t) (p' : V → ℝ),
      (seq m).term = t ∧ P.IsPath ∧
      (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
      f.val < f'.val ∧ f'.val ≤ r ∧
      (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
        IsFixedFlow cap s t r f') ∧
      (∀ v, p₀ v ≤ p' v) ∧ FlowEpsCS cap c f'.toFun ε p') ∨
    ((∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ f.val = arrowSum cap S Sᶜ ∧ arrowSum cap S Sᶜ < r ∧
        ∀ g : Flow cap s t, ¬ IsFixedFlow cap s t r g) := by
  classical
  have hnnc := nonnegCycleWeights_residualMinWeight hf
  have hloop := reducedDigraph_isLoopless cap f
  have hp₀_arc : ∀ i j : V, (reducedDigraph cap f).Adj i j →
      p₀ i ≤ residualMinWeight c cap f i j + p₀ j + ε := fun i j hij ↦ by
    obtain ⟨a, ha_pos, ha_eq⟩ := exists_residualArrow_eq_residualMinWeight c cap f hij
    rw [← ha_eq]; exact hp₀ a ha_pos
  by_cases hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t
  · left
    obtain ⟨m, hm⟩ := modAWPC_terminates hloop hnnc hε hp₀_arc hrun
      ((positiveReachable_iff_nonempty_reducedWalk cap f).mp hreach)
    obtain ⟨hcs_w, hpath_w, htop_w⟩ := hrun.invariant hloop hnnc hε.le hp₀_arc m
    have hpt : (seq m).price t ≠ ⊤ := by rw [hrun.price_target_eq m]; exact WithTop.coe_ne_top
    have hmono : ∀ v, (p₀ v : WithTop ℝ) ≤ (seq m).price v := fun v ↦ by
      have h0 : (seq 0).price v = (p₀ v : WithTop ℝ) := by
        rw [((isModAWPCRun_iff _ _ _ _ _ _).mp hrun).1, AuctionIterate.init_price]
      exact h0 ▸ hrun.price_mono_of_le hloop hnnc hε.le hp₀_arc (Nat.zero_le m) v
    have hklein : ∀ (v : V)
        (p : ArrowWalk (PositiveHom (residualCapacity 0 cap f.toFun)) v v),
        0 ≤ walkCost (residualCost c) p.coePositive :=
      ((Flow.klein_isMinCost_tfae c f).out 1 2).mp hf
    have hf_cs_wt : FlowEpsCSWithTop cap c f.toFun ε (seq m).price := by
      rw [flowEpsCSWithTop_iff]
      intro x y a ha
      by_cases hxy : x = y
      · subst hxy
        have hcyc : 0 ≤ residualCost c a := by
          let cyc : ArrowWalk (PositiveHom (residualCapacity 0 cap f.toFun)) x x :=
            ArrowWalk.cons (.nil x) ⟨a, ha⟩
          simpa [cyc] using hklein x cyc
        cases hpx : (seq m).price x with
        | top => simp
        | coe rx =>
          rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]; linarith
      · have hadj : (reducedDigraph cap f).Adj x y :=
          (reducedDigraph_adj cap f x y).mpr ⟨hxy, ⟨a, ha⟩⟩
        have harc := ((epsCS_iff _ _ _ _).mp hcs_w).1 x y hadj
        have hmw : (residualMinWeight c cap f x y : WithTop ℝ) ≤
            ((residualCost c a : ℝ) : WithTop ℝ) :=
          WithTop.coe_le_coe.mpr (residualMinWeight_le c cap f a ha)
        have hsum : (residualMinWeight c cap f x y : WithTop ℝ) + (seq m).price y +
              (ε : WithTop ℝ) ≤
            ((residualCost c a : ℝ) : WithTop ℝ) + (seq m).price y + (ε : WithTop ℝ) :=
          add_le_add (add_le_add hmw le_rfl) le_rfl
        exact harc.trans hsum
    have haug : ∀ {u : V} (w : ArrowWalk (reducedDigraph cap f).AdjHom s u), u = t → w.IsPath →
        ModDownhillPathProperty (residualMinWeight c cap f) (seq m).price w →
        ∃ (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ [])
          (f' : Flow cap s t) (p' : V → ℝ),
          P.IsPath ∧ (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
          f.val < f'.val ∧ f'.val ≤ r ∧
          (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
            IsFixedFlow cap s t r f') ∧
          (∀ v, p₀ v ≤ p' v) ∧ FlowEpsCS cap c f'.toFun ε p' := by
      intro u w hut hw_path hmod
      subst u
      let P := liftMinReducedWalk c cap f w
      have hP_path : P.IsPath := liftMinReducedWalk_isPath c cap f hw_path
      have hP_nd : P.arrows.Nodup := hP_path.nodup_arrows
      have hP_ne : P.arrows ≠ [] := ArrowWalk.arrows_ne_nil P hst
      have hP_pos := liftMinReducedWalk_pos c cap f w
      let bn := P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne
      have hbn_pos : 0 < bn := ArrowWalk.lt_bottleneck_iff.mpr hP_pos
      let q := min (r - f.val) bn
      have hq_pos : 0 < q := lt_min (sub_pos.mpr hfr) hbn_pos
      have hq_le : ∀ a ∈ P.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2 := fun a ha ↦
        (min_le_right _ _).trans (ArrowWalk.bottleneck_le ha)
      let f' := f.augmentWalk P hP_nd hq_pos.le hq_le
      obtain ⟨hf'_cs, htop'⟩ := FlowEpsCSWithTop.augmentWalk_preserve hε.le hf_cs_wt htop_w hpt
        hw_path hmod hq_pos.le hq_le
      have hsame : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y), (seq m).price x = ⊤ →
          (seq m).price y = ⊤ → 0 < residualCapacity 0 cap f'.toFun a →
          p₀ x ≤ residualCost c a + p₀ y + ε := by
        intro x y a hx _ ha'
        have hpos_f : 0 < residualCapacity 0 cap f.toFun a := by
          by_contra hnpos
          rw [Flow.augmentWalk_toFun, residualCapacity_residualUpdate] at ha'
          have hsw : 0 < walkAssignment P q (a.swap : ResidualHom Q y x) := by
            by_contra hle0
            have hwa : (0 : ℝ) ≤ walkAssignment P q a := walkAssignment_nonneg P hq_pos.le x y a
            have hres : residualCapacity 0 cap f.toFun a ≤ 0 := not_lt.mp hnpos
            have hsw' : walkAssignment P q (a.swap : ResidualHom Q y x) ≤ 0 := not_lt.mp hle0
            linarith
          have hmem : (⟨y, x, (a.swap : ResidualHom Q y x)⟩ : Σ u v, ResidualHom Q u v) ∈
              P.arrows := by
            by_contra hnot
            rw [walkAssignment_eq_zero_of_notMem P q hnot] at hsw
            exact lt_irrefl 0 hsw
          obtain ⟨_, _, _, hx_v⟩ := mem_liftMinReducedWalk_arrows c cap f w hmod hmem
          exact (topClosed_ne_top_of_walk htop_w w hpt x hx_v) hx
        exact hp₀ a hpos_f
      obtain ⟨p', hp'_mono, hp'_cs⟩ := epsCSWithTop_top_closed_reconcile hmono hf'_cs htop' hsame
      refine ⟨P, hP_ne, f', p', hP_path, hP_pos, ?_, ?_, ?_, hp'_mono, hp'_cs⟩
      · rw [f.val_augmentWalk hst]; linarith
      · rw [f.val_augmentWalk hst]; linarith [min_le_left (r - f.val) bn]
      · intro hle
        rw [isFixedFlow_iff, f.val_augmentWalk hst, show q = r - f.val from min_eq_left hle]
        ring
    obtain ⟨P, hP_ne, f', p', hP_path, hP_pos, hlt, hle, hfix, hp'_mono, hp'_cs⟩ :=
      haug (seq m).walk hm hpath_w ((epsCS_iff _ _ _ _).mp hcs_w).2
    exact ⟨m, P, hP_ne, f', p', hm, hP_path, hP_pos, hlt, hle, hfix, hp'_mono, hp'_cs⟩
  · right
    have hno : IsEmpty (ArrowWalk (reducedDigraph cap f).AdjHom s t) :=
      ⟨fun w ↦ hreach ((positiveReachable_iff_nonempty_reducedWalk cap f).mpr ⟨w⟩)⟩
    obtain ⟨hnt, hs_div, ht_div, -, hclosed⟩ :=
      modAWPC_diverges hloop hnnc hε hp₀_arc hrun hno
    let S : Finset V := Finset.univ.filter (· ∈ divergentNodes seq)
    have hsS : s ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_div⟩
    have htS : t ∉ S := fun h ↦ ht_div (Finset.mem_filter.mp h).2
    have hres0 : arrowSum (residualCapacity 0 cap f.toFun) S Sᶜ = 0 := by
      refine (arrowSum_eq_zero_iff_of_nonneg (residualCapacity_nonneg f.mem_Icc)).mpr
        fun u hu v hv a ↦ le_antisymm ?_ (residualCapacity_nonneg f.mem_Icc u v a)
      by_contra hpos; rw [not_le] at hpos
      have huv : u ≠ v := fun heq ↦ (Finset.mem_compl.mp hv) (heq ▸ hu)
      have hadj : (reducedDigraph cap f).Adj u v :=
        (reducedDigraph_adj cap f u v).mpr ⟨huv, ⟨a, hpos⟩⟩
      have hv_div := hclosed hadj (Finset.mem_filter.mp hu).2
      exact (Finset.mem_compl.mp hv) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_div⟩)
    have hsub := f.toBoundedFlow.cutBound_sub_val hsS htS
    rw [cutBound_zero_left, hres0, sub_eq_zero] at hsub
    have hval_cut : f.val = arrowSum cap S Sᶜ := hsub.symm
    refine ⟨hnt, hs_div, ht_div, S, hsS, htS, hval_cut, hval_cut ▸ hfr, fun g hg ↦ ?_⟩
    have hle := g.val_le_arrowSum hsS htS
    rw [(isFixedFlow_iff _ _ _ _ _).mp hg] at hle
    linarith [hval_cut ▸ hfr]

private lemma isMinCost_of_shortest_walk [Fintype V] [∀ u v, Fintype (Q u v)]
    {c cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) (hf : f.IsMinCost c)
    {P : ArrowWalk (ResidualHom Q) s t} (hP_nd : P.arrows.Nodup)
    (hP_pos : ∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2)
    (hmin : ∀ γ : ArrowWalk (ResidualHom Q) s t,
      (∀ a ∈ γ.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) →
      walkCost (residualCost c) P ≤ walkCost (residualCost c) γ)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ a ∈ P.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2) :
    (f.augmentWalk P hP_nd hq0 hq).IsMinCost c := by
  classical
  let capR := residualCapacity 0 cap f.toFun
  have hex_cs : ∃ π : V → ℝ, IsComplementarySlack 0 cap c f.toFun π :=
    ((Flow.tfae_isMinCost c f).out 1 4).mp hf
  obtain ⟨π, hπ⟩ := hex_cs
  let _ : Quiver V := ⟨PositiveHom capR⟩
  have _ : ∀ u v : V, Finite (u ⟶ v) := fun _ _ ↦ Subtype.finite
  let wt : ∀ {u v : V}, (u ⟶ v) → ℝ := fun a ↦ (residualCost (c.reducedCost π)) a.1
  have hwt_nonneg : ∀ ⦃u v : V⦄ (a : u ⟶ v), 0 ≤ wt a := by
    intro u v a
    have hrc : wt a = (residualCost c).reducedCost π a.1 := by
      dsimp only [wt]; rw [residualCost_reducedCost]
    rw [hrc]
    exact isComplementarySlack_iff_residual_reducedCost_nonneg.mp hπ a.1 a.2
  have hcons := Quiver.isConservativeWeight_of_nonneg hwt_nonneg
  obtain ⟨pPos, hpPos⟩ := ArrowWalk.exists_coePositive_eq P hP_pos
  have hadd_eq : ∀ {u v : V} (r : ArrowWalk (PositiveHom capR) u v),
      Quiver.Path.addWeight wt r = walkCost (residualCost c) r.coePositive + π u - π v := by
    intro u v r
    have hcost_wt : Quiver.Path.addWeight wt r =
        walkCost (residualCost (c.reducedCost π)) r.coePositive := by
      rw [walkCost_coePositive]
      induction r with
      | nil => simp
      | cons r₀ e ih =>
        rw [Quiver.Path.addWeight_cons, walkCost_cons, ih]
    rw [hcost_wt, residualCost_reducedCost, walkCost_reducedCost]
  have hmin_pos : ∀ r : Quiver.Path s t,
      Quiver.Path.addWeight wt pPos ≤ Quiver.Path.addWeight wt r := by
    intro r
    have hr' := hmin (ArrowWalk.coePositive (r : ArrowWalk (PositiveHom capR) s t))
      (ArrowWalk.pos_of_mem_arrows_coePositive (r : ArrowWalk (PositiveHom capR) s t))
    have h1 := hadd_eq pPos
    have h2 := hadd_eq (r : ArrowWalk (PositiveHom capR) s t)
    rw [hpPos] at h1
    linarith
  obtain ⟨σ, hσ_feas, hσ_zero⟩ := hcons.addWeight_le_iff_exists_reducedCost_zero pPos |>.mp hmin_pos
  have hσ_feas' : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y),
      0 < capR a → 0 ≤ (residualCost (c.reducedCost π)).reducedCost σ a := fun x y a ha ↦ by
    have h1 := (Quiver.isFeasiblePotential_iff_reducedCost_nonneg).mp hσ_feas ⟨a, ha⟩
    simpa [wt, Quiver.reducedCost_apply, Assignment.reducedCost_apply] using h1
  have hred_eq : ∀ {u v : V} (r : ArrowWalk (PositiveHom capR) u v),
      Quiver.Path.addWeight (Quiver.reducedCost wt σ) r =
        walkCost ((residualCost (c.reducedCost π)).reducedCost σ) r.coePositive := by
    intro u v r
    rw [walkCost_coePositive]
    induction r with
    | nil => simp
    | cons r₀ e ih =>
      rw [Quiver.Path.addWeight_cons, walkCost_cons, ih]
      simp [wt, Quiver.reducedCost_apply, Assignment.reducedCost_apply]
  have hwalk_zero : walkCost ((residualCost (c.reducedCost π)).reducedCost σ) P = 0 := by
    have h1 := hred_eq pPos
    rw [hpPos] at h1
    exact h1.symm.trans hσ_zero
  have hσ_tight : ∀ a ∈ P.arrows,
      (residualCost (c.reducedCost π)).reducedCost σ a.2.2 = 0 :=
    (walkCost_eq_zero_iff_forall_mem_arrows_of_nonneg fun a ha ↦
      hσ_feas' a.2.2 (hP_pos a ha)).mp hwalk_zero
  have hcs' : IsComplementarySlack 0 cap c (f.augmentWalk P hP_nd hq0 hq).toFun (π + σ) := by
    rw [Flow.augmentWalk_toFun]
    exact isComplementarySlack_residualUpdate_walkAssignment hq0 hσ_feas' hσ_tight
  exact (Flow.isMinCost_iff_toBoundedFlow c _).mpr
    (((f.augmentWalk P hP_nd hq0 hq).toBoundedFlow.isMinCost_iff_excessFlow c).mpr
      ((ExcessFlow.exists_isComplementarySlack_iff_isMinCost _).mp ⟨π + σ, hcs'⟩))

/-- **Section 5.2 Small-`ε` Exact Augmentation Step**: when `f.IsMinCost c` and every suboptimal
simple augmenting walk exceeds minimum weight by `> (card V - 1) * ε`, `ModAWPC` finds an exact
shortest augmenting path and preserves `f'.IsMinCost c` as well as `FlowEpsCS`. -/
theorem minCostFlow_small_eps_exact_step [Fintype V] [∀ u v, Fintype (Q u v)]
    {c cap : Assignment Q ℝ} {s t : V} (hst : s ≠ t) (f : Flow cap s t) (hf : f.IsMinCost c)
    {r : ℝ} (hfr : f.val < r) {ε : ℝ} (hε : 0 < ε) {p₀ : V → ℝ}
    (hp₀ : FlowEpsCS cap c f.toFun ε p₀)
    {seq : ℕ → AuctionIterate (reducedDigraph cap f) s}
    (hrun : IsModAWPCRun (residualMinWeight c cap f) ε s t p₀ seq)
    (hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t)
    (wStar : ArrowWalk (reducedDigraph cap f).AdjHom s t)
    (hwStar : ∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t,
      walkWeight (residualMinWeight c cap f) wStar ≤ walkWeight (residualMinWeight c cap f) q)
    (hgap : ∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t, q.IsPath →
      walkWeight (residualMinWeight c cap f) wStar < walkWeight (residualMinWeight c cap f) q →
      ((Fintype.card V : ℝ) - 1) * ε <
        walkWeight (residualMinWeight c cap f) q - walkWeight (residualMinWeight c cap f) wStar) :
    ∃ (m : ℕ) (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ [])
      (f' : Flow cap s t) (p' : V → ℝ),
      (seq m).term = t ∧ P.IsPath ∧
      (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
      f.val < f'.val ∧ f'.val ≤ r ∧
      f'.val = f.val + min (r - f.val) (P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne) ∧
      f'.IsMinCost c ∧
      (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
        IsFixedFlow cap s t r f') ∧
      (∀ v, p₀ v ≤ p' v) ∧ FlowEpsCS cap c f'.toFun ε p' ∧
      (∀ (H : AddSubgroup ℝ),
        (∀ ⦃x y : V⦄ (e : Q x y), f.toFun e ∈ H) →
        (∀ ⦃x y : V⦄ (e : Q x y), cap e ∈ H) →
        r ∈ H → ∀ ⦃x y : V⦄ (e : Q x y), f'.toFun e ∈ H) := by
  classical
  have hnnc := nonnegCycleWeights_residualMinWeight hf
  have hloop := reducedDigraph_isLoopless cap f
  have hp₀_arc : ∀ i j : V, (reducedDigraph cap f).Adj i j →
      p₀ i ≤ residualMinWeight c cap f i j + p₀ j + ε := fun i j hij ↦ by
    obtain ⟨a, ha_pos, ha_eq⟩ := exists_residualArrow_eq_residualMinWeight c cap f hij
    rw [← ha_eq]; exact hp₀ a ha_pos
  obtain ⟨m, hm⟩ := modAWPC_terminates hloop hnnc hε hp₀_arc hrun
    ((positiveReachable_iff_nonempty_reducedWalk cap f).mp hreach)
  have hopt_w := modAWPC_optimal_of_small_eps hloop hnnc hε.le hp₀_arc hrun hm wStar hwStar hgap
  obtain ⟨hcs_w, hpath_w, htop_w⟩ := hrun.invariant hloop hnnc hε.le hp₀_arc m
  have hpt : (seq m).price t ≠ ⊤ := by rw [hrun.price_target_eq m]; exact WithTop.coe_ne_top
  have hmono : ∀ v, (p₀ v : WithTop ℝ) ≤ (seq m).price v := fun v ↦ by
    have h0 : (seq 0).price v = (p₀ v : WithTop ℝ) := by
      rw [((isModAWPCRun_iff _ _ _ _ _ _).mp hrun).1, AuctionIterate.init_price]
    exact h0 ▸ hrun.price_mono_of_le hloop hnnc hε.le hp₀_arc (Nat.zero_le m) v
  have hklein : ∀ (v : V)
      (p : ArrowWalk (PositiveHom (residualCapacity 0 cap f.toFun)) v v),
      0 ≤ walkCost (residualCost c) p.coePositive :=
    ((Flow.klein_isMinCost_tfae c f).out 1 2).mp hf
  have hf_cs_wt : FlowEpsCSWithTop cap c f.toFun ε (seq m).price := by
    rw [flowEpsCSWithTop_iff]
    intro x y a ha
    by_cases hxy : x = y
    · subst hxy
      have hcyc : 0 ≤ residualCost c a := by
        let cyc : ArrowWalk (PositiveHom (residualCapacity 0 cap f.toFun)) x x :=
          ArrowWalk.cons (.nil x) ⟨a, ha⟩
        simpa [cyc] using hklein x cyc
      cases hpx : (seq m).price x with
      | top => simp
      | coe rx => rw [← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_le_coe]; linarith
    · have hadj : (reducedDigraph cap f).Adj x y :=
        (reducedDigraph_adj cap f x y).mpr ⟨hxy, ⟨a, ha⟩⟩
      have harc := ((epsCS_iff _ _ _ _).mp hcs_w).1 x y hadj
      have hmw : (residualMinWeight c cap f x y : WithTop ℝ) ≤
          ((residualCost c a : ℝ) : WithTop ℝ) :=
        WithTop.coe_le_coe.mpr (residualMinWeight_le c cap f a ha)
      have hsum : (residualMinWeight c cap f x y : WithTop ℝ) + (seq m).price y +
            (ε : WithTop ℝ) ≤
          ((residualCost c a : ℝ) : WithTop ℝ) + (seq m).price y + (ε : WithTop ℝ) :=
        add_le_add (add_le_add hmw le_rfl) le_rfl
      exact harc.trans hsum
  have haug : ∀ {u : V} (w : ArrowWalk (reducedDigraph cap f).AdjHom s u), u = t → w.IsPath →
      ModDownhillPathProperty (residualMinWeight c cap f) (seq m).price w →
      (∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t,
        walkWeight (residualMinWeight c cap f) w ≤ walkWeight (residualMinWeight c cap f) q) →
      ∃ (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ [])
        (f' : Flow cap s t) (p' : V → ℝ),
        P.IsPath ∧ (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
        f.val < f'.val ∧ f'.val ≤ r ∧
        f'.val = f.val + min (r - f.val) (P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne) ∧
        f'.IsMinCost c ∧
        (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
          IsFixedFlow cap s t r f') ∧
        (∀ v, p₀ v ≤ p' v) ∧ FlowEpsCS cap c f'.toFun ε p' ∧
        (∀ (H : AddSubgroup ℝ),
          (∀ ⦃x y : V⦄ (e : Q x y), f.toFun e ∈ H) →
          (∀ ⦃x y : V⦄ (e : Q x y), cap e ∈ H) →
          r ∈ H → ∀ ⦃x y : V⦄ (e : Q x y), f'.toFun e ∈ H) := by
    intro u w hut hw_path hmod hw_min
    subst u
    let P := liftMinReducedWalk c cap f w
    have hP_path : P.IsPath := liftMinReducedWalk_isPath c cap f hw_path
    have hP_nd : P.arrows.Nodup := hP_path.nodup_arrows
    have hP_ne : P.arrows ≠ [] := ArrowWalk.arrows_ne_nil P hst
    have hP_pos := liftMinReducedWalk_pos c cap f w
    let bn := P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne
    have hbn_pos : 0 < bn := ArrowWalk.lt_bottleneck_iff.mpr hP_pos
    let q := min (r - f.val) bn
    have hq_pos : 0 < q := lt_min (sub_pos.mpr hfr) hbn_pos
    have hq_le : ∀ a ∈ P.arrows, q ≤ residualCapacity 0 cap f.toFun a.2.2 := fun a ha ↦
      (min_le_right _ _).trans (ArrowWalk.bottleneck_le ha)
    let f' := f.augmentWalk P hP_nd hq_pos.le hq_le
    have hf'_min : f'.IsMinCost c :=
      isMinCost_of_shortest_walk f hf hP_nd hP_pos
        (exists_walk_min_cost f hf w hw_min) hq_pos.le hq_le
    obtain ⟨hf'_cs, htop'⟩ := FlowEpsCSWithTop.augmentWalk_preserve hε.le hf_cs_wt htop_w hpt
      hw_path hmod hq_pos.le hq_le
    have hsame : ∀ ⦃x y : V⦄ (a : ResidualHom Q x y), (seq m).price x = ⊤ →
        (seq m).price y = ⊤ → 0 < residualCapacity 0 cap f'.toFun a →
        p₀ x ≤ residualCost c a + p₀ y + ε := by
      intro x y a hx _ ha'
      have hpos_f : 0 < residualCapacity 0 cap f.toFun a := by
        by_contra hnpos
        rw [Flow.augmentWalk_toFun, residualCapacity_residualUpdate] at ha'
        have hsw : 0 < walkAssignment P q (a.swap : ResidualHom Q y x) := by
          by_contra hle0
          have hwa : (0 : ℝ) ≤ walkAssignment P q a := walkAssignment_nonneg P hq_pos.le x y a
          have hres : residualCapacity 0 cap f.toFun a ≤ 0 := not_lt.mp hnpos
          have hsw' : walkAssignment P q (a.swap : ResidualHom Q y x) ≤ 0 := not_lt.mp hle0
          linarith
        have hmem : (⟨y, x, (a.swap : ResidualHom Q y x)⟩ : Σ u v, ResidualHom Q u v) ∈
            P.arrows := by
          by_contra hnot
          rw [walkAssignment_eq_zero_of_notMem P q hnot] at hsw
          exact lt_irrefl 0 hsw
        obtain ⟨_, _, _, hx_v⟩ := mem_liftMinReducedWalk_arrows c cap f w hmod hmem
        exact (topClosed_ne_top_of_walk htop_w w hpt x hx_v) hx
      exact hp₀ a hpos_f
    obtain ⟨p', hp'_mono, hp'_cs⟩ := epsCSWithTop_top_closed_reconcile hmono hf'_cs htop' hsame
    have hf'_mem : ∀ (H : AddSubgroup ℝ),
        (∀ ⦃x y : V⦄ (e : Q x y), f.toFun e ∈ H) →
        (∀ ⦃x y : V⦄ (e : Q x y), cap e ∈ H) →
        r ∈ H → ∀ ⦃x y : V⦄ (e : Q x y), f'.toFun e ∈ H := by
      intro H hf_H hcap_H hr_H x y e
      have hbn_H : bn ∈ H := ArrowWalk.bottleneck_mem fun a _ ↦
        residualCapacity_mem H (fun _ _ _ ↦ zero_mem H) hcap_H hf_H a.2.2
      have hfval_H : f.val ∈ H := by
        rw [f.toBoundedFlow.val_def]
        exact excessAt_mem (H := H) hf_H t
      have hrf_H : r - f.val ∈ H := H.sub_mem hr_H hfval_H
      have hq_H : q ∈ H := by
        by_cases hcmp : r - f.val ≤ bn
        · simpa [q, min_eq_left hcmp] using hrf_H
        · simpa [q, min_eq_right (le_of_not_ge hcmp)] using hbn_H
      exact f.augmentWalk_mem hf_H hq_H e
    refine ⟨P, hP_ne, f', p', hP_path, hP_pos, ?_, ?_, f.val_augmentWalk hst, hf'_min, ?_,
      hp'_mono, hp'_cs, hf'_mem⟩
    · rw [f.val_augmentWalk hst]; linarith
    · rw [f.val_augmentWalk hst]; linarith [min_le_left (r - f.val) bn]
    · intro hle
      rw [isFixedFlow_iff, f.val_augmentWalk hst, show q = r - f.val from min_eq_left hle]
      ring
  have hopt_cast : ∀ {u} (w : ArrowWalk (reducedDigraph cap f).AdjHom s u), u = t → w.IsPath →
      ModDownhillPathProperty (residualMinWeight c cap f) (seq m).price w →
      (∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t,
        walkWeight (residualMinWeight c cap f) w ≤ walkWeight (residualMinWeight c cap f) q) →
      ∃ (P : ArrowWalk (ResidualHom Q) s t) (hP_ne : P.arrows ≠ [])
        (f' : Flow cap s t) (p' : V → ℝ),
        P.IsPath ∧ (∀ a ∈ P.arrows, 0 < residualCapacity 0 cap f.toFun a.2.2) ∧
        f.val < f'.val ∧ f'.val ≤ r ∧
        f'.val = f.val + min (r - f.val) (P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne) ∧
        f'.IsMinCost c ∧
        (r - f.val ≤ P.bottleneck (residualCapacity 0 cap f.toFun) hP_ne →
          IsFixedFlow cap s t r f') ∧
        (∀ v, p₀ v ≤ p' v) ∧ FlowEpsCS cap c f'.toFun ε p' ∧
        (∀ (H : AddSubgroup ℝ),
          (∀ ⦃x y : V⦄ (e : Q x y), f.toFun e ∈ H) →
          (∀ ⦃x y : V⦄ (e : Q x y), cap e ∈ H) →
          r ∈ H → ∀ ⦃x y : V⦄ (e : Q x y), f'.toFun e ∈ H) := fun w hut hp hm' hmin ↦
    haug w hut hp hm' hmin
  obtain ⟨P, hP_ne, f', p', hP_path, hP_pos, hlt, hle, hval, hf'_min, hfix, hp'_mono, hp'_cs,
      hf'_mem⟩ :=
    hopt_cast (seq m).walk hm hpath_w ((epsCS_iff _ _ _ _).mp hcs_w).2 hopt_w
  exact ⟨m, P, hP_ne, f', p', hm, hP_path, hP_pos, hlt, hle, hval, hf'_min, hfix, hp'_mono, hp'_cs,
    hf'_mem⟩

private lemma exists_min_reduced_walk [Fintype V] [∀ u v, Fintype (Q u v)]
    {c cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) (hf : f.IsMinCost c)
    (hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t) :
    ∃ wStar : ArrowWalk (reducedDigraph cap f).AdjHom s t,
      ∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t,
        walkWeight (residualMinWeight c cap f) wStar ≤
          walkWeight (residualMinWeight c cap f) q := by
  have _ : ∀ u v : V, Finite ((reducedDigraph cap f).AdjHom u v) :=
    fun _ _ ↦ @Finite.of_subsingleton _ ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  have hnnc := nonnegCycleWeights_residualMinWeight hf
  have hred_nnc :=
    (nonnegCycleWeights_iff_isConservativeWeight (reducedDigraph cap f)
      (residualMinWeight c cap f)).mp hnnc
  obtain ⟨(wStar : ArrowWalk (reducedDigraph cap f).AdjHom s t), -, -, hwStar_dist⟩ :=
    @Quiver.IsConservativeWeight.exists_lt_card_addWeight_eq_shortestPathDist
      V ⟨(reducedDigraph cap f).AdjHom⟩ _ ℝ _ _ _ _ _
      hred_nnc s t ((positiveReachable_iff_nonempty_reducedWalk cap f).mp hreach)
  have conv : ∀ {u v : V} (q : ArrowWalk (reducedDigraph cap f).AdjHom u v),
      walkWeight (residualMinWeight c cap f) q =
        @Quiver.Path.addWeight V ⟨(reducedDigraph cap f).AdjHom⟩ ℝ _
          (arcWeight (D := reducedDigraph cap f) (residualMinWeight c cap f)) u v q := by
    let _ : Quiver V := ⟨(reducedDigraph cap f).AdjHom⟩
    intro u v q
    induction q with | nil => simp | cons _ _ ih => simp [ih]
  refine ⟨wStar, fun q ↦ ?_⟩
  have hle :=
    @Quiver.IsConservativeWeight.shortestPathDist_le_addWeight
      V ⟨(reducedDigraph cap f).AdjHom⟩ _ ℝ _ _ _ _ _
      hred_nnc s t q
  rw [← hwStar_dist, WithTop.coe_le_coe] at hle
  rwa [conv wStar, conv q]

/-- **Section 5.2 Multi-Phase Exact Minimum-Cost Transport (L748-756)**: for `d`-discrete
capacities (`d > 0`), `δ`-discrete arc costs (`δ > 0`, nonneg cycles under `0`), and
`(card V - 1) * ε < δ`, iterating `ModAWPC` from `Flow.zero` and `FlowEpsCS` prices `p₀` terminates
in finitely many phases either at a minimum-cost fixed flow of value `r` (satisfying `FlowEpsCS` and
monotonic `pF ≥ p₀`) or with a saturated min-cut proving `r` is infeasible. -/
theorem minCostFlow_small_eps_multi_terminates [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
    {cap c : Assignment Q ℝ} (hcap : 0 ≤ cap) {s t : V}
    (hc0 : (Flow.zero hcap (s := s) (t := t)).IsMinCost c) (hst : s ≠ t)
    {d δ r : ℝ} (hd : 0 < d) (hδ : 0 < δ) (hr0 : 0 ≤ r)
    (hcap_d : ∀ ⦃u v : V⦄ (e : Q u v), cap e ∈ AddSubgroup.zmultiples d)
    (hr_d : r ∈ AddSubgroup.zmultiples d)
    (hc_δ : ∀ ⦃u v : V⦄ (e : Q u v), c e ∈ AddSubgroup.zmultiples δ)
    {ε : ℝ} (hε : 0 < ε) (hsmall : ((Fintype.card V : ℝ) - 1) * ε < δ)
    {p₀ : V → ℝ} (hp₀ : FlowEpsCS cap c 0 ε p₀) :
    (∃ (f : Flow cap s t) (pF : V → ℝ), (∀ v, p₀ v ≤ pF v) ∧
      IsFixedFlow cap s t r f ∧ f.IsMinCost c ∧ FlowEpsCS cap c f.toFun ε pF) ∨
    (∃ (f : Flow cap s t) (S : Finset V) (p : V → ℝ)
        (seq : ℕ → AuctionIterate (reducedDigraph cap f) s),
      IsModAWPCRun (residualMinWeight c cap f) ε s t p seq ∧
      (∀ v, p₀ v ≤ p v) ∧
      (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
      s ∈ S ∧ t ∉ S ∧ f.val = arrowSum cap S Sᶜ ∧ arrowSum cap S Sᶜ < r ∧
      ∀ g : Flow cap s t, ¬ IsFixedFlow cap s t r g) := by
  classical
  have hrec : ∀ (k : ℕ) (f : Flow cap s t) (p : V → ℝ),
      f.IsMinCost c → (∀ v, p₀ v ≤ p v) → FlowEpsCS cap c f.toFun ε p →
      (∀ ⦃u v : V⦄ (e : Q u v), f.toFun e ∈ AddSubgroup.zmultiples d) →
      f.val ≤ r → r - f.val ≤ (k : ℝ) * d →
      (∃ (f' : Flow cap s t) (pF : V → ℝ), (∀ v, p₀ v ≤ pF v) ∧
        IsFixedFlow cap s t r f' ∧ f'.IsMinCost c ∧ FlowEpsCS cap c f'.toFun ε pF) ∨
      (∃ (f' : Flow cap s t) (S : Finset V) (p' : V → ℝ)
          (seq : ℕ → AuctionIterate (reducedDigraph cap f') s),
        IsModAWPCRun (residualMinWeight c cap f') ε s t p' seq ∧
        (∀ v, p₀ v ≤ p' v) ∧
        (∀ m, (seq m).term ≠ t) ∧ s ∈ divergentNodes seq ∧ t ∉ divergentNodes seq ∧
        s ∈ S ∧ t ∉ S ∧ f'.val = arrowSum cap S Sᶜ ∧ arrowSum cap S Sᶜ < r ∧
        ∀ g : Flow cap s t, ¬ IsFixedFlow cap s t r g) := by
    intro k
    induction k with
    | zero =>
      intro f p hf hp hp_cs _ hle hgap
      have h0 : r - f.val ≤ 0 := by simpa using hgap
      exact Or.inl ⟨f, p, hp, (isFixedFlow_iff _ _ _ _ _).mpr (le_antisymm hle (by linarith)),
        hf, hp_cs⟩
    | succ k ih =>
      intro f p hf hp hp_cs hf_d hle hgap
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl ⟨f, p, hp, (isFixedFlow_iff _ _ _ _ _).mpr heq, hf, hp_cs⟩
      · obtain ⟨seq, hrun⟩ := exists_isModAWPCRun (D := reducedDigraph cap f)
          (residualMinWeight c cap f) ε s t p
        by_cases hreach : PositiveReachable (residualCapacity 0 cap f.toFun) s t
        · let wwt := residualMinWeight c cap f
          have hw_δ : ∀ x y, (reducedDigraph cap f).Adj x y →
              wwt x y ∈ AddSubgroup.zmultiples δ := fun x y hij ↦ by
            obtain ⟨a, _, ha_eq⟩ := exists_residualArrow_eq_residualMinWeight c cap f hij
            dsimp only [wwt]
            rw [← ha_eq]
            rcases a with e | e
            · simpa [residualCost_inl] using hc_δ e
            · simpa [residualCost_inr] using (AddSubgroup.zmultiples δ).neg_mem (hc_δ e)
          have hwalk_δ : ∀ {u v : V} (q : ArrowWalk (reducedDigraph cap f).AdjHom u v),
              walkWeight wwt q ∈ AddSubgroup.zmultiples δ := fun q ↦ by
            induction q with
            | nil => simp [zero_mem]
            | cons _ e ihq => rw [walkWeight_cons]; exact add_mem ihq (hw_δ _ _ e.down)
          obtain ⟨wStar, hwStar_min⟩ := exists_min_reduced_walk f hf hreach
          have hw_gap : ∀ q : ArrowWalk (reducedDigraph cap f).AdjHom s t, q.IsPath →
              walkWeight wwt wStar < walkWeight wwt q →
              ((Fintype.card V : ℝ) - 1) * ε < walkWeight wwt q - walkWeight wwt wStar :=
            fun q _ hq_lt ↦ by
              have hmem := (AddSubgroup.zmultiples δ).sub_mem (hwalk_δ q) (hwalk_δ wStar)
              obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
              have hz_pos : (0 : ℤ) < z := by
                by_contra hle0; rw [not_lt] at hle0
                have : z • δ ≤ 0 := smul_nonpos_of_nonpos_of_nonneg hle0 hδ.le
                linarith
              have hδ_le : δ ≤ walkWeight wwt q - walkWeight wwt wStar := by
                rw [← hz]
                calc δ = (1 : ℤ) • δ := by simp
                  _ ≤ z • δ := smul_le_smul_of_nonneg_right hz_pos hδ.le
              linarith
          obtain ⟨m, P, hP_ne, f', p', _, _, _, hlt', hle', _, hf'_min, _, hp'_mono, hp'_cs,
              hf'_mem⟩ :=
            minCostFlow_small_eps_exact_step hst f hf hlt hε hp_cs hrun hreach
              wStar hwStar_min hw_gap
          have hf'_d := hf'_mem (AddSubgroup.zmultiples d) hf_d hcap_d hr_d
          have hf_val_d : f.val ∈ AddSubgroup.zmultiples d := by
            rw [f.toBoundedFlow.val_def]
            exact excessAt_mem (H := AddSubgroup.zmultiples d) hf_d t
          have hf'_val_d : f'.val ∈ AddSubgroup.zmultiples d := by
            rw [f'.toBoundedFlow.val_def]
            exact excessAt_mem (H := AddSubgroup.zmultiples d) hf'_d t
          have hstep_d : d ≤ f'.val - f.val := by
            obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.mp
              ((AddSubgroup.zmultiples d).sub_mem hf'_val_d hf_val_d)
            have hz_pos : (0 : ℤ) < z := by
              by_contra hle0; rw [not_lt] at hle0
              have : z • d ≤ 0 := smul_nonpos_of_nonpos_of_nonneg hle0 hd.le
              linarith
            rw [← hz]
            calc d = (1 : ℤ) • d := by simp
              _ ≤ z • d := smul_le_smul_of_nonneg_right hz_pos hd.le
          have hgap' : r - f'.val ≤ (k : ℝ) * d := by
            push_cast at hgap; linarith
          exact ih f' p' hf'_min (fun v ↦ (hp v).trans (hp'_mono v)) hp'_cs hf'_d hle' hgap'
        · rcases minCostFlow_modAWPC_step hst f hf hlt hε hp_cs hrun with
            ⟨_, P, _, _, _, _, _, hP_pos, _⟩ | ⟨hnt, hsd, htd, S, hsS, htS, hval, hlt_cut, hno⟩
          · exact absurd (positiveReachable_def.mpr ⟨P, hP_pos⟩) hreach
          · exact Or.inr ⟨f, S, p, seq, hrun, hp, hnt, hsd, htd, hsS, htS, hval, hlt_cut, hno⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hr_d
  have hk0 : 0 ≤ k := by
    by_contra hlt; rw [not_le] at hlt
    have : k • d < 0 := smul_neg_of_neg_of_pos hlt hd
    linarith [hk ▸ this]
  refine hrec k.toNat (Flow.zero hcap) p₀ hc0 (fun _ ↦ le_rfl)
    (by simpa [Flow.zero_toFun] using hp₀)
    (fun _ _ _ ↦ by rw [Flow.zero_toFun]; exact zero_mem _) (by simp [Flow.val_zero, hr0]) ?_
  rw [Flow.val_zero, sub_zero, ← hk, zsmul_eq_mul, ← Int.toNat_of_nonneg hk0]
  exact le_rfl

/-- Non-degenerate 4-node witness instantiating `minCostFlow_small_eps_multi_terminates`
(`d = 1`, `δ = 1`, `ε = 1 / 4`, `r = 2`) on parallel paths `0 → 1 → 3` and `0 → 2 → 3` with unit
capacities and distinct path costs, resolving to the feasible min-cost `2`-flow branch. -/
theorem minCostFlow_small_eps_witness :
    let D : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 3)⟩
    let cap : Assignment D.AdjHom ℝ := fun _ _ _ ↦ 1
    let c : Assignment D.AdjHom ℝ := fun u v _ ↦ if u = 2 ∨ v = 2 then 2 else 1
    ∃ (f : Flow cap 0 3) (pF : Fin 4 → ℝ), (∀ v, 0 ≤ pF v) ∧
      IsFixedFlow cap 0 3 2 f ∧ f.IsMinCost c ∧ FlowEpsCS cap c f.toFun (1 / 4) pF := by
  intro D cap c
  have hcap : 0 ≤ cap := fun _ _ _ ↦ zero_le_one
  have hc_nn : ∀ ⦃u v : Fin 4⦄ (e : D.AdjHom u v), 0 ≤ c e := fun u v _ ↦ by
    dsimp [c]; split_ifs <;> norm_num
  have hc0 : (Flow.zero hcap (s := 0) (t := 3)).IsMinCost c := by
    rw [Flow.isMinCost_iff]
    intro g _
    simp only [assignmentCost_def, Flow.zero_toFun, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ Finset.sum_nonneg fun e _ ↦
      smul_nonneg (g.nonneg e) (hc_nn e)
  have hcap_d : ∀ ⦃u v : Fin 4⦄ (e : D.AdjHom u v), cap e ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    fun _ _ _ ↦ AddSubgroup.mem_zmultiples 1
  have hr_d : (2 : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) := ⟨2, by simp⟩
  have hc_δ : ∀ ⦃u v : Fin 4⦄ (e : D.AdjHom u v), c e ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    fun u v _ ↦ by
      dsimp [c]; split_ifs
      · exact ⟨2, by simp⟩
      · exact AddSubgroup.mem_zmultiples 1
  have hp₀ : FlowEpsCS cap c 0 (1 / 4) (fun _ ↦ 0) := by
    intro x y a ha
    rcases a with e | e
    · have hc1 := hc_nn e
      simp only [residualCost_inl]; linarith
    · simp only [residualCapacity_inr, Pi.zero_apply] at ha
      linarith
  have hsmall : ((Fintype.card (Fin 4) : ℝ) - 1) * (1 / 4) < 1 := by norm_num
  have hex_sum : ∀ u v : Fin 4, (∑ _e : D.AdjHom u v, (1 : ℝ)) = if D.Adj u v then 1 else 0 := by
    intro u v
    by_cases h : D.Adj u v
    · have : Unique (D.AdjHom u v) := ⟨⟨⟨h⟩⟩, fun ⟨_⟩ ↦ rfl⟩
      simp [h]
    · have : IsEmpty (D.AdjHom u v) := ⟨fun e ↦ h e.down⟩
      simp [h]
  have hcons : ∀ v : Fin 4, v ≠ 0 → v ≠ 3 → excessAt cap v = 0 := fun v hv0 hv3 ↦ by
    rw [excessAt_def]
    have hsum : ∀ x y : Fin 4, ∑ e : D.AdjHom x y, cap e = if D.Adj x y then 1 else 0 :=
      fun x y ↦ hex_sum x y
    simp only [hsum]
    fin_cases v <;> simp_all [D]
  have hex3 : excessAt cap 3 = 2 := by
    rw [excessAt_def]
    have hsum : ∀ x y : Fin 4, ∑ e : D.AdjHom x y, cap e = if D.Adj x y then 1 else 0 :=
      fun x y ↦ hex_sum x y
    simp only [hsum, Fin.sum_univ_four, D]
    norm_num
  let g : Flow cap 0 3 :=
    ⟨⟨cap, Set.mem_Icc.mpr ⟨hcap, le_rfl⟩, hcons⟩, by dsimp; rw [hex3]; norm_num⟩
  have hg_fix : IsFixedFlow cap 0 3 2 g := by
    rw [isFixedFlow_iff, BoundedFlow.val_def, hex3]
  exact (minCostFlow_small_eps_multi_terminates hcap hc0 (by decide) zero_lt_one zero_lt_one
    (by norm_num) hcap_d hr_d hc_δ (by norm_num) hsmall hp₀).resolve_right
      fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hno⟩ ↦ hno g hg_fix

end MinCostFlows

section ConvexSeparableFlows
variable {V : Type*} {Q : V → V → Type*}

/-- Separable arc objective `∑_{(u, v)} fCost e (x e)` (Section 5.3, L760). -/
def separableCost [Fintype V] [∀ u v, Fintype (Q u v)]
    (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ) (x : Assignment Q ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ e : Q u v, fCost e (x e)

@[simp] lemma separableCost_def [Fintype V] [∀ u v, Fintype (Q u v)]
    (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ) (x : Assignment Q ℝ) :
    separableCost fCost x = ∑ u, ∑ v, ∑ e : Q u v, fCost e (x e) := by
  unfold separableCost; rfl

/-- Optimality of `f : Flow cap s t` for separable arc costs `fCost` (Section 5.3, L761). -/
def IsSeparableMinCost [Fintype V] [∀ u v, Fintype (Q u v)]
    (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ) {cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) :
    Prop :=
  ∀ g : Flow cap s t, g.val = f.val → separableCost fCost f.toFun ≤ separableCost fCost g.toFun

lemma isSeparableMinCost_def [Fintype V] [∀ u v, Fintype (Q u v)]
    (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ) {cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) :
    IsSeparableMinCost fCost f =
      (∀ g : Flow cap s t, g.val = f.val →
        separableCost fCost f.toFun ≤ separableCost fCost g.toFun) := by
  unfold IsSeparableMinCost; rfl

@[simp, grind =] lemma isSeparableMinCost_iff [Fintype V] [∀ u v, Fintype (Q u v)]
    (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ) {cap : Assignment Q ℝ} {s t : V} (f : Flow cap s t) :
    IsSeparableMinCost fCost f ↔
      ∀ g : Flow cap s t, g.val = f.val →
        separableCost fCost f.toFun ≤ separableCost fCost g.toFun := Iff.rfl

/-- For linear arc costs `fCost e z = c e * z`, `IsSeparableMinCost` equals `Flow.IsMinCost`. -/
theorem isSeparableMinCost_linear_iff [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap c : Assignment Q ℝ} {s t : V} (f : Flow cap s t) :
    IsSeparableMinCost (fun _ _ e z ↦ c e * z) f ↔ f.IsMinCost c := by
  rw [isSeparableMinCost_iff, Flow.isMinCost_iff]
  refine forall_congr' fun g ↦ imp_congr_right fun _ ↦ ?_
  simp only [separableCost_def, assignmentCost_def, smul_eq_mul, mul_comm]

/-- **Convex Separable `ε`-Complementary Slackness** (Section 5.3, L761; Bertsekas [Ber98] §9.6):
at flow `f` and price vector `p`, `p x - p y - ε` lower-bounds right secants on `[f e, cap e]` and
`p x - p y + ε` upper-bounds left secants on `[0, f e]`. -/
def SeparableEpsCS (cap : Assignment Q ℝ) (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ)
    (f : Assignment Q ℝ) (ε : ℝ) (p : V → ℝ) : Prop :=
  ∀ ⦃x y : V⦄ (e : Q x y),
    (∀ z ∈ Set.Icc (f e) (cap e), (p x - p y - ε) * (z - f e) ≤ fCost e z - fCost e (f e)) ∧
    (∀ z ∈ Set.Icc 0 (f e), (p x - p y + ε) * (z - f e) ≤ fCost e z - fCost e (f e))

lemma separableEpsCS_def (cap : Assignment Q ℝ) (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ)
    (f : Assignment Q ℝ) (ε : ℝ) (p : V → ℝ) :
    SeparableEpsCS cap fCost f ε p =
      (∀ ⦃x y : V⦄ (e : Q x y),
        (∀ z ∈ Set.Icc (f e) (cap e), (p x - p y - ε) * (z - f e) ≤ fCost e z - fCost e (f e)) ∧
        (∀ z ∈ Set.Icc 0 (f e), (p x - p y + ε) * (z - f e) ≤ fCost e z - fCost e (f e))) := by
  unfold SeparableEpsCS; rfl

@[simp, grind =] lemma separableEpsCS_iff (cap : Assignment Q ℝ)
    (fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ) (f : Assignment Q ℝ) (ε : ℝ) (p : V → ℝ) :
    SeparableEpsCS cap fCost f ε p ↔
      ∀ ⦃x y : V⦄ (e : Q x y),
        (∀ z ∈ Set.Icc (f e) (cap e), (p x - p y - ε) * (z - f e) ≤ fCost e z - fCost e (f e)) ∧
        (∀ z ∈ Set.Icc 0 (f e), (p x - p y + ε) * (z - f e) ≤ fCost e z - fCost e (f e)) :=
  Iff.rfl

/-- For linear arc costs `fCost e z = c e * z`, `SeparableEpsCS` on a valid flow `f` is equivalent
to `FlowEpsCS cap c f.toFun ε p`. -/
theorem separableEpsCS_linear_iff [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap c : Assignment Q ℝ} {s t : V} (f : Flow cap s t) (ε : ℝ) (p : V → ℝ) :
    SeparableEpsCS cap (fun _ _ e z ↦ c e * z) f.toFun ε p ↔ FlowEpsCS cap c f.toFun ε p := by
  rw [separableEpsCS_iff, flowEpsCS_iff]
  constructor
  · intro h x y a ha
    rcases a with e | e
    · have hpos : 0 < cap e - f.toFun e := by simpa [residualCapacity_inl] using ha
      have h1 := (h e).1 (cap e) ⟨by linarith, le_rfl⟩
      have hdiff : (p x - p y - ε - c e) * (cap e - f.toFun e) ≤ 0 := by linarith
      have hle : p x - p y - ε - c e ≤ 0 := nonpos_of_mul_nonpos_left hdiff hpos
      simp only [residualCost_inl]; linarith
    · have hpos : 0 < f.toFun e := by simpa [residualCapacity_inr] using ha
      have h2 := (h e).2 0 ⟨le_rfl, hpos.le⟩
      have hdiff : (c e - (p y - p x + ε)) * f.toFun e ≤ 0 := by linarith
      have hle : c e - (p y - p x + ε) ≤ 0 := nonpos_of_mul_nonpos_left hdiff hpos
      simp only [residualCost_inr]; linarith
  · intro h x y e
    constructor
    · intro z hz
      have hz_le : f.toFun e ≤ z := hz.1
      rcases eq_or_lt_of_le hz_le with rfl | hlt
      · simp
      · have hp := h (Sum.inl e : ResidualHom Q x y)
          (by simpa [residualCapacity_inl, sub_pos] using hlt.trans_le hz.2)
        simp only [residualCost_inl] at hp
        have hmul : (p x - p y - ε) * (z - f.toFun e) ≤ c e * (z - f.toFun e) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hz_le)
        linarith
    · intro z hz
      have hz_le : z ≤ f.toFun e := hz.2
      rcases eq_or_lt_of_le hz_le with rfl | hlt
      · simp
      · have hp := h (Sum.inr e : ResidualHom Q y x)
          (by simpa [residualCapacity_inr] using (hz.1.trans_lt hlt))
        simp only [residualCost_inr] at hp
        have hmul : c e * (f.toFun e - z) ≤ (p x - p y + ε) * (f.toFun e - z) :=
          mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hz_le)
        linarith

/-- **Subdifferential Directional-Derivative Characterization** (Sec. 5.3, L761): for convex
`fCost e` on `ℝ`, right/left derivative `ε`-CS on active residual directions implies
`SeparableEpsCS`. -/
theorem SeparableEpsCS.of_convex_deriv {cap : Assignment Q ℝ}
    {fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ}
    (hconv : ∀ ⦃x y : V⦄ (e : Q x y), ConvexOn ℝ Set.univ (fCost e))
    {f : Assignment Q ℝ} {ε : ℝ} {p : V → ℝ}
    (hright : ∀ ⦃x y : V⦄ (e : Q x y), f e < cap e →
      p x - p y - ε ≤ derivWithin (fCost e) (Set.Ioi (f e)) (f e))
    (hleft : ∀ ⦃x y : V⦄ (e : Q x y), 0 < f e →
      derivWithin (fCost e) (Set.Iio (f e)) (f e) ≤ p x - p y + ε) :
    SeparableEpsCS cap fCost f ε p := by
  intro x y e
  constructor
  · intro z hz
    rcases eq_or_lt_of_le hz.1 with rfl | hfz
    · simp
    · have hslope : derivWithin (fCost e) (Set.Ioi (f e)) (f e) ≤ slope (fCost e) (f e) z :=
        (hconv e).rightDeriv_le_slope_of_mem_interior
          (by rw [interior_univ]; exact Set.mem_univ _) (Set.mem_univ z) hfz
      rw [slope_def_field] at hslope
      have hr := (hright e (hfz.trans_le hz.2)).trans hslope
      exact (le_div_iff₀ (sub_pos.mpr hfz)).mp hr
  · intro z hz
    rcases eq_or_lt_of_le hz.2 with rfl | hzf
    · simp
    · have hslope : slope (fCost e) z (f e) ≤ derivWithin (fCost e) (Set.Iio (f e)) (f e) :=
        (hconv e).slope_le_leftDeriv_of_mem_interior
          (Set.mem_univ z) (by rw [interior_univ]; exact Set.mem_univ _) hzf
      rw [slope_def_field] at hslope
      have hl := hslope.trans (hleft e (hz.1.trans_lt hzf))
      have hmul := (div_le_iff₀ (sub_pos.mpr hzf)).mp hl
      linarith

/-- **`ε`-Suboptimality Bound for Convex Separable Costs** (Sec. 5.3, L761): every flow `f`
satisfying `SeparableEpsCS` (`0 ≤ ε`) is within `ε * ∑_{(u, v)} cap e` of any equal-value flow
`g`. -/
theorem SeparableEpsCS.suboptimality_bound [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap : Assignment Q ℝ} {s t : V} {fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ}
    {f g : Flow cap s t} (hg : g.val = f.val) {ε : ℝ} (hε : 0 ≤ ε) {p : V → ℝ}
    (hcs : SeparableEpsCS cap fCost f.toFun ε p) :
    separableCost fCost f.toFun ≤
      separableCost fCost g.toFun + ε * arrowSum cap Finset.univ Finset.univ := by
  classical
  have hcirc : IsCirculation (g.toFun - f.toFun) := by
    rw [isCirculation_iff]
    intro v
    rw [excessAt_sub, g.toBoundedFlow.excessAt_eq_single_sub_single,
      f.toBoundedFlow.excessAt_eq_single_sub_single, hg, sub_self]
  have hpot : assignmentCost (potentialDiff (-p)) (g.toFun - f.toFun) = 0 :=
    hcirc.assignmentCost_potentialDiff_eq_zero (-p)
  have hpot_sum : ∑ x, ∑ y, ∑ e : Q x y, (g.toFun e - f.toFun e) * (p x - p y) = 0 := by
    simpa only [assignmentCost_def, potentialDiff_apply, Pi.sub_apply, Pi.neg_apply,
      smul_eq_mul, sub_neg_eq_add, neg_add_eq_sub] using hpot
  have harc : ∀ ⦃x y : V⦄ (e : Q x y),
      (g.toFun e - f.toFun e) * (p x - p y) - ε * cap e ≤
        fCost e (g.toFun e) - fCost e (f.toFun e) := fun x y e ↦ by
    have hf0 : 0 ≤ f.toFun e := f.nonneg e
    have hf_cap : f.toFun e ≤ cap e := f.toBoundedFlow.le_upper e
    have hg0 : 0 ≤ g.toFun e := g.nonneg e
    have hg_cap : g.toFun e ≤ cap e := g.toBoundedFlow.le_upper e
    rcases le_or_gt (f.toFun e) (g.toFun e) with hfg | hgf
    · have h1 := (hcs e).1 (g.toFun e) ⟨hfg, hg_cap⟩
      have hmul : ε * (g.toFun e - f.toFun e) ≤ ε * cap e :=
        mul_le_mul_of_nonneg_left (by linarith) hε
      linarith
    · have h2 := (hcs e).2 (g.toFun e) ⟨hg0, hgf.le⟩
      have hmul : ε * (f.toFun e - g.toFun e) ≤ ε * cap e :=
        mul_le_mul_of_nonneg_left (by linarith) hε
      linarith
  have hsum_le :
      (∑ x, ∑ y, ∑ e : Q x y, ((g.toFun e - f.toFun e) * (p x - p y) - ε * cap e)) ≤
        ∑ x, ∑ y, ∑ e : Q x y, (fCost e (g.toFun e) - fCost e (f.toFun e)) :=
    Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
      Finset.sum_le_sum fun e _ ↦ harc e
  simp only [Finset.sum_sub_distrib] at hsum_le
  rw [hpot_sum, zero_sub] at hsum_le
  have hcap_sum : (∑ x, ∑ y, ∑ e : Q x y, ε * cap e) =
      ε * arrowSum cap Finset.univ Finset.univ := by
    rw [arrowSum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact (Finset.mul_sum _ _ _).symm
  rw [hcap_sum, ← separableCost_def fCost g.toFun, ← separableCost_def fCost f.toFun] at hsum_le
  linarith

/-- At `ε = 0`, `SeparableEpsCS` certifies global separable-cost optimality (Sec. 5.3). -/
theorem SeparableEpsCS.isSeparableMinCost_of_zero [Fintype V] [∀ u v, Fintype (Q u v)]
    {cap : Assignment Q ℝ} {s t : V} {fCost : ∀ ⦃u v : V⦄, Q u v → ℝ → ℝ}
    {f : Flow cap s t} {p : V → ℝ} (hcs : SeparableEpsCS cap fCost f.toFun 0 p) :
    IsSeparableMinCost fCost f := fun _ hg ↦ by
  have hb := hcs.suboptimality_bound hg le_rfl
  simpa using hb

end ConvexSeparableFlows

end Papers.arxiv_2207_09588
