module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11784.BFS
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# One-Step Red/Blue Forest Update and Phase Recursion

Combinatorial specification of one growing/deletion step (`stepForest`) and full phase/multi-phase
recursion (`phaseForestSeq`, `runPhase`, `runPhases`) from Section 2 (`sec:outline_one_phase`,
`main.tex:583-611`) of `arXiv:2210.11784`:

* Red/blue tree partition by bit `i` of root identifiers (`isRed`, `isBlue`).
* Proposing set `V_j^{propose}` via `highestRedAdj`, subtree disjointness
  (`disjoint_subtree_of_isProposer`), and growth predicate `redGrows`.
* Structural preservation (`validForest_stepForest`), frozen-tree invariance for declined red trees
  (`stepForest_declined_red_tree`), and growth lower bound
  (`card_treeFinset_stepForest_of_redGrows`).
-/

public section

namespace Papers.arxiv_2210_11784

/-! ### Red/blue coloring and initial forest -/

/-- A vertex `u` is red in phase `i` iff it is alive and bit `i` of its root's identifier is `0`.
-/
@[expose] def isRed {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Bool :=
  F.alive u && !(id (F.root u)).testBit i

/-- A vertex `u` is blue in phase `i` iff it is alive and bit `i` of its root's identifier is `1`.
-/
@[expose] def isBlue {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Bool :=
  F.alive u && (id (F.root u)).testBit i

/-- Characterization of `isRed id i F u = true`. -/
theorem isRed_eq_true_iff {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    isRed id i F u = true ↔ F.alive u = true ∧ (id (F.root u)).testBit i = false := by
  simp [isRed]

/-- Dead vertices are not red. -/
theorem isRed_of_not_alive {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) {u : V}
    (h : F.alive u = false) : isRed id i F u = false := by
  simp [isRed, h]

/-- For an alive vertex, `isRed` is the negated `i`-th bit of its root's identifier. -/
theorem isRed_of_alive {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) {u : V}
    (h : F.alive u = true) : isRed id i F u = !(id (F.root u)).testBit i := by
  simp [isRed, h]

/-- Characterization of `isBlue id i F u = true`. -/
theorem isBlue_eq_true_iff {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    isBlue id i F u = true ↔ F.alive u = true ∧ (id (F.root u)).testBit i = true := by
  simp [isBlue]

/-- Dead vertices are not blue. -/
theorem isBlue_of_not_alive {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) {u : V}
    (h : F.alive u = false) : isBlue id i F u = false := by
  simp [isBlue, h]

/-- For an alive vertex, `isBlue` is the `i`-th bit of its root's identifier. -/
theorem isBlue_of_alive {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) {u : V}
    (h : F.alive u = true) : isBlue id i F u = (id (F.root u)).testBit i := by
  simp [isBlue, h]

/-- Every alive vertex is either red or blue (and not both). -/
theorem isRed_xor_isBlue {V : Type*} (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    (isRed id i F u = true → isBlue id i F u = false) ∧
    (F.alive u = true → isRed id i F u = true ∨ isBlue id i F u = true) := by
  simp only [isRed, isBlue]
  cases F.alive u <;> cases (id (F.root u)).testBit i <;> simp

/-- Initial trivial forest on an active vertex subset `active : V → Bool` (`V_0 = Q_0`). -/
@[expose] def initForest {V : Type*} (active : V → Bool) : ForestState V where
  alive := active
  root u := u
  parent _ := none
  depth _ := 0

/-- Alive mask of `initForest active`. -/
theorem initForest_alive {V : Type*} (active : V → Bool) (u : V) :
    (initForest active).alive u = active u := rfl

/-- `initForest active` is always a valid forest. -/
theorem validForest_initForest {V : Type*} (G : SimpleGraph V) (active : V → Bool) :
    ValidForest G (initForest active) where
  root_alive _ hu := hu
  parent_none_iff _ _ := by simp [initForest]
  root_of_parent_none _ _ _ := rfl
  parent_spec _ _ _ hp := by simp [initForest] at hp

/-- Uniform depth upper bound `D = 4 b³` used in every phase (`R_b = b · 2(2b²) = 4b³`). -/
@[expose] def phaseDepthBound (b : ℕ) : ℕ := 4 * b ^ 3

/-- Formula for `phaseDepthBound b`. -/
theorem phaseDepthBound_eq_four_mul_cube (b : ℕ) : phaseDepthBound b = 4 * b ^ 3 := rfl

/-- For `b ≥ 1`, `phaseDepthBound b` is positive. -/
theorem phaseDepthBound_pos {b : ℕ} (hb : 1 ≤ b) : 1 ≤ phaseDepthBound b := by
  have : 1 ≤ b ^ 3 := Nat.one_le_pow 3 b hb
  unfold phaseDepthBound
  omega

/-- Number of growing/deletion steps per phase: `t = 2 b²` (`main.tex:585`). -/
@[expose] def phaseSteps (b : ℕ) : ℕ := 2 * b ^ 2

/-- Formula for `phaseSteps b`. -/
theorem phaseSteps_eq_two_mul_sq (b : ℕ) : phaseSteps b = 2 * b ^ 2 := rfl

/-! ### Proposers and one-step forest update -/

section Proposers

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Red neighbors of `u` in `F`. -/
def redNbrs (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Finset V :=
  (G.neighborFinset u).filter fun w => isRed id i F w = true

/-- Whether `u` has at least one red neighbor in `F`. -/
def hasRedNbr (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Bool :=
  decide (redNbrs G id i F u).Nonempty

@[simp]
theorem hasRedNbr_eq_true_iff (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    hasRedNbr G id i F u = true ↔ ∃ w, G.Adj u w ∧ isRed id i F w = true := by
  simp only [hasRedNbr, decide_eq_true_eq, Finset.Nonempty, redNbrs, Finset.mem_filter,
    SimpleGraph.mem_neighborFinset]

/-- Deterministic minimum-`id` red neighbor of `u` in `F`. -/
noncomputable def bestRedNbr (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Option V :=
  minById id (redNbrs G id i F u)

/-- Unfolding formula for `bestRedNbr` as minimum-`id` over red neighbors of `u`. -/
theorem bestRedNbr_eq (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    bestRedNbr G id i F u =
      minById id ((G.neighborFinset u).filter fun w => isRed id i F w = true) := by
  rfl

/-- `bestRedNbr` is `some w` iff `w` is the minimum-`id` red neighbor of `u`. -/
theorem bestRedNbr_eq_some_iff {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) (F : ForestState V) (u w : V) :
    bestRedNbr G id i F u = some w ↔
      (G.Adj u w ∧ isRed id i F w = true) ∧
      ∀ w', G.Adj u w' → isRed id i F w' = true → id w ≤ id w' := by
  rw [bestRedNbr, minById_eq_some_iff hid]
  simp only [redNbrs, Finset.mem_filter, SimpleGraph.mem_neighborFinset, and_imp]

/-- `bestRedNbr` is `none` iff `hasRedNbr = false`. -/
theorem bestRedNbr_eq_none_iff (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) :
    bestRedNbr G id i F u = none ↔ hasRedNbr G id i F u = false := by
  rw [bestRedNbr, minById_eq_none_iff, hasRedNbr, decide_eq_false_iff_not,
    Finset.not_nonempty_iff_eq_empty]

/-- Highest (closest-to-root) ancestor of `u` in `F` that has a red neighbor, computed with `k`
steps of parent fuel. -/
def highestRedAdjFuel (id : V → ℕ) (i : ℕ) (F : ForestState V) : ℕ → V → Option V
  | 0, u => if F.alive u && hasRedNbr G id i F u then some u else none
  | k + 1, u =>
    if F.alive u then
      match F.parent u with
      | none => if hasRedNbr G id i F u then some u else none
      | some p =>
        match highestRedAdjFuel id i F k p with
        | some v => some v
        | none => if hasRedNbr G id i F u then some u else none
    else none

/-- Highest ancestor of `u` in `F` with a red neighbor (`k = F.depth u`). -/
def highestRedAdj (id : V → ℕ) (i : ℕ) (F : ForestState V) (u : V) : Option V :=
  highestRedAdjFuel G id i F (F.depth u) u

/-- Predicate characterizing `v ∈ V_j^{propose}` (`main.tex:594`): `v` is blue in `F`, has a red
neighbor in `F`, and no proper ancestor of `v` in `F` has a red neighbor in `F`. -/
def IsProposer (id : V → ℕ) (i : ℕ) (F : ForestState V) (v : V) : Prop :=
  isBlue id i F v = true ∧
  hasRedNbr G id i F v = true ∧
  ∀ a, IsAncestor F a v → a ≠ v → hasRedNbr G id i F a = false

/-- Characterization of `IsProposer`. -/
theorem isProposer_iff (id : V → ℕ) (i : ℕ) (F : ForestState V) (v : V) :
    IsProposer G id i F v ↔
      isBlue id i F v = true ∧
      hasRedNbr G id i F v = true ∧
      ∀ a, IsAncestor F a v → a ≠ v → hasRedNbr G id i F a = false := by
  rfl

/-- Characterization of `highestRedAdjFuel G id i F k u` for `F.depth u ≤ k` in a valid forest. -/
theorem highestRedAdjFuel_spec {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) {k : ℕ} {u : V} (hu : F.alive u = true) (hk : F.depth u ≤ k) :
    (∀ v, highestRedAdjFuel G id i F k u = some v ↔
      IsAncestor F v u ∧ hasRedNbr G id i F v = true ∧
      ∀ a, IsAncestor F a v → a ≠ v → hasRedNbr G id i F a = false) ∧
    (highestRedAdjFuel G id i F k u = none ↔
      ∀ a, IsAncestor F a u → hasRedNbr G id i F a = false) := by
  induction k generalizing u with
  | zero =>
    have hd0 : F.depth u = 0 := by omega
    have hpar : F.parent u = none := (hF.parent_none_iff u hu).2 hd0
    have hanc_only : ∀ a, IsAncestor F a u → a = u := by
      intro a ha
      cases ha with
      | refl _ => rfl
      | step _ hp _ => rw [hpar] at hp; cases hp
    simp only [highestRedAdjFuel, hu, Bool.true_and]
    constructor
    · intro v
      cases hr : hasRedNbr G id i F u with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro hvu hvr
        have hEq := hanc_only v hvu
        subst hEq
        rw [hr] at hvr
        cases hvr
      | true =>
        simp only [↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨IsAncestor.refl hu, hr, fun a ha hne => absurd (hanc_only a ha) hne⟩
        · rintro ⟨hvu, _, _⟩
          exact (hanc_only v hvu).symm
    · cases hr : hasRedNbr G id i F u with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
        intro a ha
        rw [hanc_only a ha]
        exact hr
      | true =>
        simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
        exact ⟨u, IsAncestor.refl hu, by simp [hr]⟩
  | succ k ih =>
    simp only [highestRedAdjFuel, hu, ↓reduceIte]
    cases hp : F.parent u with
    | none =>
      have hanc_only : ∀ a, IsAncestor F a u → a = u := by
        intro a ha
        cases ha with
        | refl _ => rfl
        | step _ hp' _ => rw [hp] at hp'; cases hp'
      constructor
      · intro v
        cases hr : hasRedNbr G id i F u with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
          intro hvu hvr
          have hEq := hanc_only v hvu
          subst hEq
          rw [hr] at hvr; cases hvr
        | true =>
          simp only [↓reduceIte, Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨IsAncestor.refl hu, hr, fun a ha hne => absurd (hanc_only a ha) hne⟩
          · rintro ⟨hvu, _, _⟩
            exact (hanc_only v hvu).symm
      · cases hr : hasRedNbr G id i F u with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
          intro a ha
          rw [hanc_only a ha]
          exact hr
        | true =>
          simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
          exact ⟨u, IsAncestor.refl hu, by simp [hr]⟩
    | some p =>
      obtain ⟨hp_a, _, _, hdepth⟩ := hF.parent_spec u p hu hp
      obtain ⟨ih_some, ih_none⟩ := ih hp_a (by omega)
      cases hfp : highestRedAdjFuel G id i F k p with
      | some w =>
        simp only [hfp]
        obtain ⟨hwp, hwr, hw_min⟩ := (ih_some w).1 hfp
        constructor
        · intro v
          simp only [Option.some.injEq]
          constructor
          · rintro rfl
            exact ⟨IsAncestor.step hu hp hwp, hwr, hw_min⟩
          · rintro ⟨hvu, hvr, hv_min⟩
            by_cases hvu_eq : v = u
            · subst hvu_eq
              have hwu : IsAncestor F w v := IsAncestor.step hu hp hwp
              have hne : w ≠ v := by
                intro heq
                have := (hwp.spec hF).2.2.2
                subst heq
                omega
              have := hv_min w hwu hne
              rw [hwr] at this; cases this
            · have hvp : IsAncestor F v p := hvu.of_ne_parent hvu_eq hp
              have hvw : highestRedAdjFuel G id i F k p = some v :=
                (ih_some v).2 ⟨hvp, hvr, hv_min⟩
              exact Option.some.inj (hfp.symm.trans hvw)
        · simp only [reduceCtorEq, false_iff, not_forall]
          exact ⟨w, IsAncestor.step hu hp hwp, by simp [hwr]⟩
      | none =>
        simp only [hfp]
        have hp_all : ∀ a, IsAncestor F a p → hasRedNbr G id i F a = false := ih_none.1 hfp
        constructor
        · intro v
          cases hr : hasRedNbr G id i F u with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
            intro hvu hvr
            by_cases hvu_eq : v = u
            · subst hvu_eq; rw [hr] at hvr; cases hvr
            · have := hp_all v (hvu.of_ne_parent hvu_eq hp)
              rw [hvr] at this; cases this
          | true =>
            simp only [↓reduceIte, Option.some.injEq]
            constructor
            · rintro rfl
              refine ⟨IsAncestor.refl hu, hr, fun a ha hne => ?_⟩
              exact hp_all a (ha.of_ne_parent hne hp)
            · rintro ⟨hvu, hvr, _⟩
              by_contra hne
              have := hp_all v (hvu.of_ne_parent (Ne.symm hne) hp)
              rw [hvr] at this; cases this
        · cases hr : hasRedNbr G id i F u with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
            intro a ha
            by_cases hau : a = u
            · subst hau; exact hr
            · exact hp_all a (ha.of_ne_parent hau hp)
          | true =>
            simp only [↓reduceIte, reduceCtorEq, false_iff, not_forall]
            exact ⟨u, IsAncestor.refl hu, by simp [hr]⟩

/-- For a blue vertex `u` in a valid forest `F`, `highestRedAdj G id i F u = some v` iff `v` is an
ancestor of `u` satisfying `IsProposer G id i F v`. -/
theorem highestRedAdj_eq_some_iff {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) {u : V} (hu : isBlue id i F u = true) (v : V) :
    highestRedAdj G id i F u = some v ↔ IsAncestor F v u ∧ IsProposer G id i F v := by
  obtain ⟨hu_a, hu_bit⟩ := (isBlue_eq_true_iff id i F u).1 hu
  rw [highestRedAdj, (highestRedAdjFuel_spec G hF hu_a le_rfl).1 v]
  constructor
  · rintro ⟨hvu, hvr, hmin⟩
    obtain ⟨hv_a, _, hroot_eq, _⟩ := hvu.spec hF
    refine ⟨hvu, ?_, hvr, hmin⟩
    exact (isBlue_eq_true_iff id i F v).2 ⟨hv_a, hroot_eq.symm ▸ hu_bit⟩
  · rintro ⟨hvu, _, hvr, hmin⟩
    exact ⟨hvu, hvr, hmin⟩

/-- For an alive vertex `u` in a valid forest `F`, `highestRedAdj G id i F u = none` iff no
ancestor of `u` has a red neighbor in `F`. -/
theorem highestRedAdj_eq_none_iff {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) {u : V} (hu : F.alive u = true) :
    highestRedAdj G id i F u = none ↔ ∀ a, IsAncestor F a u → hasRedNbr G id i F a = false :=
  (highestRedAdjFuel_spec G hF hu le_rfl).2

/-- A blue vertex `v` is in `V_j^{propose}` iff `highestRedAdj G id i F v = some v`. -/
theorem isProposer_iff_highestRedAdj_eq_self {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) (v : V) :
    IsProposer G id i F v ↔ isBlue id i F v = true ∧ highestRedAdj G id i F v = some v := by
  constructor
  · intro hv
    refine ⟨hv.1, (highestRedAdj_eq_some_iff G hF hv.1 v).2 ?_⟩
    exact ⟨IsAncestor.refl ((isBlue_eq_true_iff id i F v).1 hv.1).1, hv⟩
  · rintro ⟨hblue, hhi⟩
    exact ((highestRedAdj_eq_some_iff G hF hblue v).1 hhi).2

/-- Distinct proposers have disjoint subtrees in a forest (`main.tex:595`). -/
theorem disjoint_subtree_of_isProposer {id : V → ℕ} {i : ℕ} {F : ForestState V}
    {v₁ v₂ : V} (h₁ : IsProposer G id i F v₁)
    (h₂ : IsProposer G id i F v₂) (hne : v₁ ≠ v₂) :
    Disjoint (subtreeFinset F v₁) (subtreeFinset F v₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_subtreeFinset] at hu₁ hu₂
  rcases hu₁.total hu₂ with h₁₂ | h₂₁
  · have := h₂.2.2 v₁ h₁₂ hne
    rw [h₁.2.1] at this; cases this
  · have := h₁.2.2 v₂ h₂₁ (Ne.symm hne)
    rw [h₂.2.1] at this; cases this

end Proposers

section ForestUpdate

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Finset of proposing vertices `V_j^{propose}`. -/
def proposerFinset (id : V → ℕ) (i : ℕ) (F : ForestState V) : Finset V :=
  Finset.univ.filter fun v => isBlue id i F v = true ∧ highestRedAdj G id i F v = some v

@[simp]
theorem mem_proposerFinset_iff {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) (v : V) :
    v ∈ proposerFinset G id i F ↔ IsProposer G id i F v := by
  simp only [proposerFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (isProposer_iff_highestRedAdj_eq_self G hF v).symm

/-- Target red tree root proposed to by `v` (via `bestRedNbr`). -/
noncomputable def targetRoot (id : V → ℕ) (i : ℕ) (F : ForestState V) (v : V) : Option V :=
  (bestRedNbr G id i F v).map F.root

omit [DecidableEq V] in
/-- Characterization of `targetRoot G id i F v = some r`. -/
theorem targetRoot_eq_some_iff (id : V → ℕ) (i : ℕ) (F : ForestState V) (v r : V) :
    targetRoot G id i F v = some r ↔ ∃ w, bestRedNbr G id i F v = some w ∧ F.root w = r := by
  exact Option.map_eq_some_iff

/-- Total subtree weight proposing to red tree rooted at `r`. -/
noncomputable def proposedWeight (id : V → ℕ) (i : ℕ) (F : ForestState V) (r : V) : ℕ :=
  ∑ v ∈ (proposerFinset G id i F).filter fun v => targetRoot G id i F v = some r,
    (subtreeFinset F v).card

/-- Unfolding formula for `proposedWeight`. -/
theorem proposedWeight_eq (id : V → ℕ) (i : ℕ) (F : ForestState V) (r : V) :
    proposedWeight G id i F r =
      ∑ v ∈ (proposerFinset G id i F).filter fun v => targetRoot G id i F v = some r,
        (subtreeFinset F v).card := by
  rfl

/-- Card of the disjoint union of proposing subtrees targeting `r` equals `proposedWeight`. -/
theorem card_biUnion_proposers_eq_proposedWeight {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) (r : V) :
    (((proposerFinset G id i F).filter fun v => targetRoot G id i F v = some r).biUnion
      (subtreeFinset F)).card = proposedWeight G id i F r := by
  apply Finset.card_biUnion
  intro v₁ hv₁ v₂ hv₂ hne
  simp only [Finset.mem_coe, Finset.mem_filter, mem_proposerFinset_iff G hF] at hv₁ hv₂
  exact disjoint_subtree_of_isProposer G hv₁.1 hv₂.1 hne

/-- Single proposer term lower-bounds `proposedWeight`. -/
theorem card_subtree_le_proposedWeight {id : V → ℕ} {i : ℕ} {F : ForestState V}
    (hF : ValidForest G F) {v r : V} (hv : IsProposer G id i F v)
    (ht : targetRoot G id i F v = some r) :
    (subtreeFinset F v).card ≤ proposedWeight G id i F r := by
  unfold proposedWeight
  exact Finset.single_le_sum (f := fun u => (subtreeFinset F u).card)
    (fun _ _ => Nat.zero_le _)
    (by simp only [Finset.mem_filter, mem_proposerFinset_iff G hF]; exact ⟨hv, ht⟩)

/-- Whether red tree rooted at `r` decides to grow (`∑ |V(T_v)| ≥ |V(T)| / (2b)`, i.e.,
`|V(T)| ≤ 2b · ∑ |V(T_v)|`, `main.tex:599`). -/
noncomputable def redGrows (b : ℕ) (id : V → ℕ) (i : ℕ) (F : ForestState V) (r : V) : Bool :=
  decide ((treeFinset F r).card ≤ 2 * b * proposedWeight G id i F r)

/-- Characterization of `redGrows = true`. -/
theorem redGrows_eq_true_iff (b : ℕ) (id : V → ℕ) (i : ℕ) (F : ForestState V) (r : V) :
    redGrows G b id i F r = true ↔ (treeFinset F r).card ≤ 2 * b * proposedWeight G id i F r := by
  simp [redGrows]

/-- Characterization of `redGrows = false`. -/
theorem redGrows_eq_false_iff (b : ℕ) (id : V → ℕ) (i : ℕ) (F : ForestState V) (r : V) :
    redGrows G b id i F r = false ↔ 2 * b * proposedWeight G id i F r < (treeFinset F r).card := by
  simp [redGrows]

/-- One step `F_j ↦ F_{j+1}` of phase `i` (`sec:outline_one_phase`, `main.tex:589-610`). -/
noncomputable def stepForest (b : ℕ) (id : V → ℕ) (i : ℕ) (F : ForestState V) : ForestState V where
  alive u :=
    if isBlue id i F u then
      match highestRedAdj G id i F u with
      | none => F.alive u
      | some v =>
        match bestRedNbr G id i F v with
        | none => F.alive u
        | some w => redGrows G b id i F (F.root w)
    else F.alive u
  root u :=
    if isBlue id i F u then
      match highestRedAdj G id i F u with
      | none => F.root u
      | some v =>
        match bestRedNbr G id i F v with
        | none => F.root u
        | some w => if redGrows G b id i F (F.root w) then F.root w else u
    else F.root u
  parent u :=
    if isBlue id i F u then
      match highestRedAdj G id i F u with
      | none => F.parent u
      | some v =>
        match bestRedNbr G id i F v with
        | none => F.parent u
        | some w =>
          if redGrows G b id i F (F.root w) then
            if u = v then some w else F.parent u
          else none
    else F.parent u
  depth u :=
    if isBlue id i F u then
      match highestRedAdj G id i F u with
      | none => F.depth u
      | some v =>
        match bestRedNbr G id i F v with
        | none => F.depth u
        | some w =>
          if redGrows G b id i F (F.root w) then
            (F.depth u - F.depth v) + F.depth w + 1
          else 0
    else F.depth u

/-- Dead vertices remain dead after `stepForest`. -/
theorem stepForest_dead (b : ℕ) {id : V → ℕ} {i : ℕ} {F : ForestState V} {u : V}
    (hu : F.alive u = false) :
    (stepForest G b id i F).alive u = false := by
  have hnb : isBlue id i F u = false := by simp [isBlue, hu]
  simp [stepForest, hnb, hu]

/-- Alive vertices in `stepForest` form a subset of alive vertices in `F`. -/
theorem stepForest_alive_imp {b : ℕ} {id : V → ℕ} {i : ℕ} {F : ForestState V} {u : V}
    (hu : (stepForest G b id i F).alive u = true) :
    F.alive u = true := by
  cases h : F.alive u with
  | true => rfl
  | false => rw [stepForest_dead G b h] at hu; cases hu

/-- Red vertices stay red with identical `alive`, `root`, `parent`, and `depth` in `stepForest`. -/
theorem stepForest_of_isRed (b : ℕ) {id : V → ℕ} {i : ℕ} {F : ForestState V} {u : V}
    (hu : isRed id i F u = true) :
    let F' := stepForest G b id i F
    F'.alive u = true ∧ F'.root u = F.root u ∧ F'.parent u = F.parent u ∧
    F'.depth u = F.depth u ∧ isRed id i F' u = true := by
  have hnb : isBlue id i F u = false := (isRed_xor_isBlue id i F u).1 hu
  obtain ⟨ha, hbit⟩ := (isRed_eq_true_iff id i F u).1 hu
  simp [stepForest, hnb, ha, isRed, hbit]

/-- Kept blue vertices (with `highestRedAdj = none`) stay blue with identical `alive`, `root`,
`parent`, and `depth` in `stepForest`. -/
theorem stepForest_of_isBlue_none (b : ℕ) {id : V → ℕ} {i : ℕ} {F : ForestState V} {u : V}
    (hu : isBlue id i F u = true) (hhi : highestRedAdj G id i F u = none) :
    let F' := stepForest G b id i F
    F'.alive u = true ∧ F'.root u = F.root u ∧ F'.parent u = F.parent u ∧
    F'.depth u = F.depth u ∧ isBlue id i F' u = true := by
  obtain ⟨ha, hbit⟩ := (isBlue_eq_true_iff id i F u).1 hu
  simp [stepForest, hhi, ha, isBlue, hbit]

/-- Rehung blue vertices (with proposing ancestor `v`, best red neighbor `w`, and
`redGrows (F.root w) = true`) become red with exact new `root`, `parent`, and `depth`. -/
theorem stepForest_of_isBlue_accepted {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} {u v w : V}
    (hu : isBlue id i F u = true) (hhi : highestRedAdj G id i F u = some v)
    (hw : bestRedNbr G id i F v = some w) (hacc : redGrows G b id i F (F.root w) = true) :
    let F' := stepForest G b id i F
    F'.alive u = true ∧ F'.root u = F.root w ∧
    F'.parent u = (if u = v then some w else F.parent u) ∧
    F'.depth u = (F.depth u - F.depth v) + F.depth w + 1 ∧
    isRed id i F' u = true := by
  have hw_red : isRed id i F w = true := ((bestRedNbr_eq_some_iff G hid i F v w).1 hw).1.2
  have hw_bit : (id (F.root w)).testBit i = false := (isRed_eq_true_iff id i F w).1 hw_red |>.2
  simp [stepForest, hu, hhi, hw, hacc, isRed, hw_bit]

/-- Declined blue vertices (with proposing ancestor `v`, best red neighbor `w`, and
`redGrows (F.root w) = false`) are deleted. -/
theorem stepForest_of_isBlue_declined {b : ℕ} {id : V → ℕ} {i : ℕ} {F : ForestState V} {u v w : V}
    (hu : isBlue id i F u = true) (hhi : highestRedAdj G id i F u = some v)
    (hw : bestRedNbr G id i F v = some w) (hdec : redGrows G b id i F (F.root w) = false) :
    (stepForest G b id i F).alive u = false := by
  simp [stepForest, hu, hhi, hw, hdec]

/-- If a blue vertex `u` with proposing ancestor `v` survives `stepForest`, then `v` has a best red
neighbor `w` whose red root accepts its proposal. -/
private lemma exists_accepted_redNbr_of_isBlue_alive {b : ℕ} {id : V → ℕ} {i : ℕ}
    {F : ForestState V} (hF : ValidForest G F) {u v : V}
    (hblue : isBlue id i F u = true) (hhi : highestRedAdj G id i F u = some v)
    (hu' : (stepForest G b id i F).alive u = true) :
    ∃ w, bestRedNbr G id i F v = some w ∧ redGrows G b id i F (F.root w) = true := by
  have hv_prop : IsProposer G id i F v := ((highestRedAdj_eq_some_iff G hF hblue v).1 hhi).2
  cases hw : bestRedNbr G id i F v with
  | none =>
    have hnr := (bestRedNbr_eq_none_iff G id i F v).1 hw
    rw [hv_prop.2.1] at hnr; cases hnr
  | some w =>
    cases hacc : redGrows G b id i F (F.root w) with
    | false =>
      have hdel := stepForest_of_isBlue_declined G hblue hhi hw hacc
      rw [hdel] at hu'; cases hu'
    | true => exact ⟨w, rfl, hacc⟩

/-- Every blue vertex in `stepForest G b id i F` was already blue in `F` with `highestRedAdj = none`
and preserves its `root`, `parent`, and `depth`. -/
theorem isBlue_stepForest_spec {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} (hF : ValidForest G F) {u : V}
    (hu : isBlue id i (stepForest G b id i F) u = true) :
    isBlue id i F u = true ∧ highestRedAdj G id i F u = none ∧
    (stepForest G b id i F).root u = F.root u ∧
    (stepForest G b id i F).parent u = F.parent u ∧
    (stepForest G b id i F).depth u = F.depth u := by
  have ha' : (stepForest G b id i F).alive u = true := (isBlue_eq_true_iff id i _ u).1 hu |>.1
  have ha : F.alive u = true := stepForest_alive_imp G ha'
  rcases (isRed_xor_isBlue id i F u).2 ha with hred | hblue
  · have hred' := (stepForest_of_isRed G b hred).2.2.2.2
    have hnb' := (isRed_xor_isBlue id i (stepForest G b id i F) u).1 hred'
    rw [hu] at hnb'; cases hnb'
  · cases hhi : highestRedAdj G id i F u with
    | none =>
      have hspec := stepForest_of_isBlue_none G b hblue hhi
      exact ⟨hblue, rfl, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1⟩
    | some v =>
      obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi ha'
      have hred' := (stepForest_of_isBlue_accepted G hid hblue hhi hw hacc).2.2.2.2
      have hnb' := (isRed_xor_isBlue id i (stepForest G b id i F) u).1 hred'
      rw [hu] at hnb'; cases hnb'

/-- `stepForest` preserves `ValidForest`. -/
theorem validForest_stepForest (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) {F : ForestState V} (hF : ValidForest G F) :
    ValidForest G (stepForest G b id i F) := by
  constructor
  · intro u hu'
    have hu : F.alive u = true := stepForest_alive_imp G hu'
    rcases (isRed_xor_isBlue id i F u).2 hu with hred | hblue
    · obtain ⟨_, hroot, _, _, _⟩ := stepForest_of_isRed G b hred
      rw [hroot]
      have hrt_red : isRed id i F (F.root u) = true := by
        have hrt_a := hF.root_alive u hu
        have hrt_rt := hF.root_of_parent_none (F.root u) hrt_a (hF.root_parent_none hu)
        have hbit := (isRed_eq_true_iff id i F u).1 hred |>.2
        exact (isRed_eq_true_iff id i F (F.root u)).2 ⟨hrt_a, by rw [hrt_rt]; exact hbit⟩
      exact (stepForest_of_isRed G b hrt_red).1
    · cases hhi : highestRedAdj G id i F u with
      | none =>
        obtain ⟨_, hroot, _, _, _⟩ := stepForest_of_isBlue_none G b hblue hhi
        rw [hroot]
        have hrt_a := hF.root_alive u hu
        have hrt_rt := hF.root_of_parent_none (F.root u) hrt_a (hF.root_parent_none hu)
        have hrt_blue : isBlue id i F (F.root u) = true := by
          have hbit := (isBlue_eq_true_iff id i F u).1 hblue |>.2
          exact (isBlue_eq_true_iff id i F (F.root u)).2 ⟨hrt_a, by rw [hrt_rt]; exact hbit⟩
        have hrt_hi : highestRedAdj G id i F (F.root u) = none := by
          rw [highestRedAdj_eq_none_iff G hF hrt_a]
          intro a ha
          exact ((highestRedAdj_eq_none_iff G hF hu).1 hhi) a (ha.trans (hF.root_isAncestor hu))
        exact (stepForest_of_isBlue_none G b hrt_blue hrt_hi).1
      | some v =>
        obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi hu'
        obtain ⟨_, hroot, _, _, _⟩ := stepForest_of_isBlue_accepted G hid hblue hhi hw hacc
        rw [hroot]
        have hw_red : isRed id i F w = true :=
          ((bestRedNbr_eq_some_iff G hid i F v w).1 hw).1.2
        obtain ⟨hw_a, hw_bit⟩ := (isRed_eq_true_iff id i F w).1 hw_red
        have hrt_a := hF.root_alive w hw_a
        have hrt_rt := hF.root_of_parent_none (F.root w) hrt_a (hF.root_parent_none hw_a)
        have hrt_red : isRed id i F (F.root w) = true :=
          (isRed_eq_true_iff id i F (F.root w)).2 ⟨hrt_a, by rw [hrt_rt]; exact hw_bit⟩
        exact (stepForest_of_isRed G b hrt_red).1
  · intro u hu'
    have hu : F.alive u = true := stepForest_alive_imp G hu'
    rcases (isRed_xor_isBlue id i F u).2 hu with hred | hblue
    · obtain ⟨_, _, hpar, hdep, _⟩ := stepForest_of_isRed G b hred
      rw [hpar, hdep]
      exact hF.parent_none_iff u hu
    · cases hhi : highestRedAdj G id i F u with
      | none =>
        obtain ⟨_, _, hpar, hdep, _⟩ := stepForest_of_isBlue_none G b hblue hhi
        rw [hpar, hdep]
        exact hF.parent_none_iff u hu
      | some v =>
        obtain ⟨hvu, _⟩ := (highestRedAdj_eq_some_iff G hF hblue v).1 hhi
        obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi hu'
        obtain ⟨_, _, hpar, hdep, _⟩ := stepForest_of_isBlue_accepted G hid hblue hhi hw hacc
        rw [hpar, hdep]
        constructor
        · intro hpn
          split_ifs at hpn with huv
          obtain ⟨p, hp, _⟩ := hvu.exists_parent (Ne.symm huv)
          rw [hp] at hpn; cases hpn
        · intro h0; omega
  · intro u hu' hpar'
    have hu : F.alive u = true := stepForest_alive_imp G hu'
    rcases (isRed_xor_isBlue id i F u).2 hu with hred | hblue
    · obtain ⟨_, hroot, hpar, _, _⟩ := stepForest_of_isRed G b hred
      rw [hroot]
      exact hF.root_of_parent_none u hu (hpar ▸ hpar')
    · cases hhi : highestRedAdj G id i F u with
      | none =>
        obtain ⟨_, hroot, hpar, _, _⟩ := stepForest_of_isBlue_none G b hblue hhi
        rw [hroot]
        exact hF.root_of_parent_none u hu (hpar ▸ hpar')
      | some v =>
        obtain ⟨hvu, _⟩ := (highestRedAdj_eq_some_iff G hF hblue v).1 hhi
        obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi hu'
        obtain ⟨_, _, hpar, _, _⟩ := stepForest_of_isBlue_accepted G hid hblue hhi hw hacc
        rw [hpar] at hpar'
        split_ifs at hpar' with huv
        obtain ⟨p, hp, _⟩ := hvu.exists_parent (Ne.symm huv)
        rw [hp] at hpar'; cases hpar'
  · intro u p hu' hpar'
    have hu : F.alive u = true := stepForest_alive_imp G hu'
    rcases (isRed_xor_isBlue id i F u).2 hu with hred | hblue
    · obtain ⟨_, hroot, hpar, hdep, _⟩ := stepForest_of_isRed G b hred
      rw [hpar] at hpar'
      obtain ⟨hp_a, hadj, hp_root, hp_dep⟩ := hF.parent_spec u p hu hpar'
      have hp_red : isRed id i F p = true := by
        have hbit := (isRed_eq_true_iff id i F u).1 hred |>.2
        exact (isRed_eq_true_iff id i F p).2 ⟨hp_a, by rw [hp_root]; exact hbit⟩
      obtain ⟨hp_a', hp_root', _, hp_dep', _⟩ := stepForest_of_isRed G b hp_red
      exact ⟨hp_a', hadj, hp_root'.trans (hp_root.trans hroot.symm), by omega⟩
    · cases hhi : highestRedAdj G id i F u with
      | none =>
        obtain ⟨_, hroot, hpar, hdep, _⟩ := stepForest_of_isBlue_none G b hblue hhi
        rw [hpar] at hpar'
        obtain ⟨hp_a, hadj, hp_root, hp_dep⟩ := hF.parent_spec u p hu hpar'
        have hp_blue : isBlue id i F p = true := by
          have hbit := (isBlue_eq_true_iff id i F u).1 hblue |>.2
          exact (isBlue_eq_true_iff id i F p).2 ⟨hp_a, by rw [hp_root]; exact hbit⟩
        have hp_hi : highestRedAdj G id i F p = none := by
          rw [highestRedAdj_eq_none_iff G hF hp_a]
          intro a ha
          exact ((highestRedAdj_eq_none_iff G hF hu).1 hhi) a (IsAncestor.step hu hpar' ha)
        obtain ⟨hp_a', hp_root', _, hp_dep', _⟩ := stepForest_of_isBlue_none G b hp_blue hp_hi
        exact ⟨hp_a', hadj, hp_root'.trans (hp_root.trans hroot.symm), by omega⟩
      | some v =>
        obtain ⟨hvu, hv_prop⟩ := (highestRedAdj_eq_some_iff G hF hblue v).1 hhi
        obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi hu'
        obtain ⟨_, hroot, hpar, hdep, _⟩ :=
          stepForest_of_isBlue_accepted G hid hblue hhi hw hacc
        rw [hpar] at hpar'
        split_ifs at hpar' with huv
        · subst huv
          have hpw : p = w := (Option.some.inj hpar').symm
          subst hpw
          obtain ⟨⟨hadj, hw_red⟩, _⟩ := (bestRedNbr_eq_some_iff G hid i F u p).1 hw
          obtain ⟨hp_a', hp_root', _, hp_dep', _⟩ := stepForest_of_isRed G b hw_red
          exact ⟨hp_a', hadj, hp_root'.trans hroot.symm, by omega⟩
        · obtain ⟨hp_a, hadj, hp_root, hp_dep⟩ := hF.parent_spec u p hu hpar'
          have hp_blue : isBlue id i F p = true := by
            have hbit := (isBlue_eq_true_iff id i F u).1 hblue |>.2
            exact (isBlue_eq_true_iff id i F p).2 ⟨hp_a, by rw [hp_root]; exact hbit⟩
          have hvp : IsAncestor F v p := hvu.of_ne_parent (Ne.symm huv) hpar'
          have hp_hi : highestRedAdj G id i F p = some v :=
            (highestRedAdj_eq_some_iff G hF hp_blue v).2 ⟨hvp, hv_prop⟩
          obtain ⟨hp_a', hp_root', _, hp_dep', _⟩ :=
            stepForest_of_isBlue_accepted G hid hp_blue hp_hi hw hacc
          have hdv_le : F.depth v ≤ F.depth p := (hvp.spec hF).2.2.2
          exact ⟨hp_a', hadj, hp_root'.trans hroot.symm, by omega⟩

/-- Every root of `stepForest G b id i F` is already a root of `F` (`main.tex:589`). -/
theorem stepForest_root_imp {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} (hF : ValidForest G F) {r : V}
    (hr_a : (stepForest G b id i F).alive r = true)
    (hr_p : (stepForest G b id i F).parent r = none) :
    F.alive r = true ∧ F.parent r = none := by
  have ha : F.alive r = true := stepForest_alive_imp G hr_a
  rcases (isRed_xor_isBlue id i F r).2 ha with hred | hblue
  · exact ⟨ha, (stepForest_of_isRed G b hred).2.2.1.symm.trans hr_p⟩
  · cases hhi : highestRedAdj G id i F r with
    | none => exact ⟨ha, (stepForest_of_isBlue_none G b hblue hhi).2.2.1.symm.trans hr_p⟩
    | some v =>
      obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi hr_a
      have hF' := validForest_stepForest G b hid i hF
      have hd0 : (stepForest G b id i F).depth r = 0 :=
        (hF'.parent_none_iff r hr_a).1 hr_p
      have hdpos := (stepForest_of_isBlue_accepted G hid hblue hhi hw hacc).2.2.2.1
      omega

/-- If a red root `r` does not grow in step `j`, then its tree `treeFinset F r` is unchanged in
`stepForest G b id i F`, and no node of `treeFinset F r` is adjacent to any blue node in
`stepForest G b id i F` (`main.tex:609`). -/
theorem stepForest_declined_red_tree {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} (hF : ValidForest G F) {r : V}
    (hr : isRed id i F r = true) (hdec : redGrows G b id i F r = false) :
    let F' := stepForest G b id i F
    treeFinset F' r = treeFinset F r ∧
    ∀ x ∈ treeFinset F' r, ∀ y, isBlue id i F' y = true → ¬ G.Adj x y := by
  set F' := stepForest G b id i F
  obtain ⟨hr_a, hr_bit⟩ := (isRed_eq_true_iff id i F r).1 hr
  have htree_eq : treeFinset F' r = treeFinset F r := by
    ext u
    simp only [mem_treeFinset]
    constructor
    · rintro ⟨hu', hrt'⟩
      have hu : F.alive u = true := stepForest_alive_imp G hu'
      rcases (isRed_xor_isBlue id i F u).2 hu with hred | hblue
      · have hspec := stepForest_of_isRed G b hred
        exact ⟨hu, hspec.2.1.symm.trans hrt'⟩
      · cases hhi : highestRedAdj G id i F u with
        | none =>
          have hspec := stepForest_of_isBlue_none G b hblue hhi
          have hbit_u : (id (F.root u)).testBit i = true :=
            (isBlue_eq_true_iff id i F u).1 hblue |>.2
          have hrt_u : F.root u = r := hspec.2.1.symm.trans hrt'
          have hrr : F.root r = r := by
            have := hF.root_parent_none hu
            rw [hrt_u] at this
            exact hF.root_of_parent_none r hr_a this
          rw [hrt_u, ← hrr] at hbit_u
          rw [hr_bit] at hbit_u; cases hbit_u
        | some v =>
          obtain ⟨w, hw, hacc⟩ := exists_accepted_redNbr_of_isBlue_alive G hF hblue hhi hu'
          have hspec := stepForest_of_isBlue_accepted G hid hblue hhi hw hacc
          have hrw : F.root w = r := hspec.2.1.symm.trans hrt'
          rw [hrw, hdec] at hacc; cases hacc
    · rintro ⟨hu, hrt⟩
      have hrr : F.root r = r := by
        have := hF.root_parent_none hu
        rw [hrt] at this
        exact hF.root_of_parent_none r hr_a this
      have hu_red : isRed id i F u = true :=
        (isRed_eq_true_iff id i F u).2 ⟨hu, by rw [hrt, ← hrr]; exact hr_bit⟩
      have hspec := stepForest_of_isRed G b hu_red
      exact ⟨hspec.1, hspec.2.1.trans hrt⟩
  refine ⟨htree_eq, fun x hx y hy hadj => ?_⟩
  rw [htree_eq, mem_treeFinset] at hx
  obtain ⟨hy_blue, hy_hi, _, _, _⟩ := isBlue_stepForest_spec G hid hF hy
  have hy_a : F.alive y = true := (isBlue_eq_true_iff id i F y).1 hy_blue |>.1
  have hrr : F.root r = r := by
    have := hF.root_parent_none hx.1
    rw [hx.2] at this
    exact hF.root_of_parent_none r hr_a this
  have hx_red : isRed id i F x = true :=
    (isRed_eq_true_iff id i F x).2 ⟨hx.1, by rw [hx.2, ← hrr]; exact hr_bit⟩
  have hy_has : hasRedNbr G id i F y = true :=
    (hasRedNbr_eq_true_iff G id i F y).2 ⟨x, hadj.symm, hx_red⟩
  have hy_no := ((highestRedAdj_eq_none_iff G hF hy_a).1 hy_hi) y (IsAncestor.refl hy_a)
  rw [hy_has] at hy_no; cases hy_no

/-- If a red tree `r` has no blue neighbors in `F`, then `proposedWeight = 0` and
`redGrows = false`. -/
theorem redGrows_false_of_no_blue_nbr {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} (hF : ValidForest G F) {r : V}
    (hr_a : F.alive r = true) (hr_p : F.parent r = none)
    (hno : ∀ x ∈ treeFinset F r, ∀ y, isBlue id i F y = true → ¬ G.Adj x y) :
    proposedWeight G id i F r = 0 ∧ redGrows G b id i F r = false := by
  have hpw : proposedWeight G id i F r = 0 := by
    unfold proposedWeight
    apply Finset.sum_eq_zero
    intro v hv
    simp only [Finset.mem_filter, mem_proposerFinset_iff G hF] at hv
    obtain ⟨hv_prop, hv_targ⟩ := hv
    simp only [targetRoot, Option.map_eq_some_iff] at hv_targ
    obtain ⟨w, hw_best, hw_root⟩ := hv_targ
    obtain ⟨⟨hadj, hw_red⟩, _⟩ := (bestRedNbr_eq_some_iff G hid i F v w).1 hw_best
    have hw_in : w ∈ treeFinset F r :=
      (mem_treeFinset F r w).2 ⟨(isRed_eq_true_iff id i F w).1 hw_red |>.1, hw_root⟩
    exact absurd hadj.symm (hno w hw_in v hv_prop.1)
  refine ⟨hpw, ?_⟩
  have hr_in : r ∈ treeFinset F r :=
    (mem_treeFinset F r r).2 ⟨hr_a, hF.root_of_parent_none r hr_a hr_p⟩
  have hpos : 0 < (treeFinset F r).card := Finset.card_pos.2 ⟨r, hr_in⟩
  simp only [redGrows, hpw, mul_zero, decide_eq_false_iff_not]
  omega

/-- Growth factor when a red root `r` decides to grow: its tree in `stepForest` contains
`treeFinset F r` plus the disjoint union of all proposing subtrees targeting `r`, hence has size
`≥ (treeFinset F r).card + proposedWeight G id i F r`. -/
theorem card_treeFinset_stepForest_of_redGrows {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    {i : ℕ} {F : ForestState V} (hF : ValidForest G F) {r : V}
    (hr : isRed id i F r = true) (hr_p : F.parent r = none)
    (hacc : redGrows G b id i F r = true) :
    (treeFinset F r).card + proposedWeight G id i F r ≤
      (treeFinset (stepForest G b id i F) r).card := by
  set F' := stepForest G b id i F
  set P := (proposerFinset G id i F).filter fun v => targetRoot G id i F v = some r
  obtain ⟨hr_a, hr_bit⟩ := (isRed_eq_true_iff id i F r).1 hr
  have hrr : F.root r = r := hF.root_of_parent_none r hr_a hr_p
  have hP_disj : (P : Set V).PairwiseDisjoint (subtreeFinset F) := by
    intro v₁ hv₁ v₂ hv₂ hne
    simp only [Finset.mem_coe, P, Finset.mem_filter, mem_proposerFinset_iff G hF] at hv₁ hv₂
    exact disjoint_subtree_of_isProposer G hv₁.1 hv₂.1 hne
  have hdisj_base : Disjoint (treeFinset F r) (P.biUnion (subtreeFinset F)) := by
    rw [Finset.disjoint_left]
    intro u hu_t hu_p
    rw [mem_treeFinset] at hu_t
    rw [Finset.mem_biUnion] at hu_p
    obtain ⟨v, hvP, huv⟩ := hu_p
    simp only [P, Finset.mem_filter, mem_proposerFinset_iff G hF] at hvP
    rw [mem_subtreeFinset] at huv
    have hroot_eq : F.root v = F.root u := (huv.spec hF).2.2.1
    have hbit_v : (id (F.root v)).testBit i = true := (isBlue_eq_true_iff id i F v).1 hvP.1.1 |>.2
    rw [hroot_eq, hu_t.2, ← hrr] at hbit_v
    rw [hr_bit] at hbit_v; cases hbit_v
  have hsub : treeFinset F r ∪ P.biUnion (subtreeFinset F) ⊆ treeFinset F' r := by
    intro u hu
    rw [mem_treeFinset]
    rcases Finset.mem_union.1 hu with hu_t | hu_p
    · rw [mem_treeFinset] at hu_t
      have hu_red : isRed id i F u = true :=
        (isRed_eq_true_iff id i F u).2 ⟨hu_t.1, by rw [hu_t.2, ← hrr]; exact hr_bit⟩
      have hspec := stepForest_of_isRed G b hu_red
      exact ⟨hspec.1, hspec.2.1.trans hu_t.2⟩
    · rw [Finset.mem_biUnion] at hu_p
      obtain ⟨v, hvP, huv⟩ := hu_p
      simp only [P, Finset.mem_filter, mem_proposerFinset_iff G hF] at hvP
      rw [mem_subtreeFinset] at huv
      obtain ⟨_, hu_a, hroot_eq, _⟩ := huv.spec hF
      have hu_blue : isBlue id i F u = true := by
        have hbit := (isBlue_eq_true_iff id i F v).1 hvP.1.1 |>.2
        exact (isBlue_eq_true_iff id i F u).2 ⟨hu_a, by rw [← hroot_eq]; exact hbit⟩
      have hu_hi : highestRedAdj G id i F u = some v :=
        (highestRedAdj_eq_some_iff G hF hu_blue v).2 ⟨huv, hvP.1⟩
      have htr := hvP.2
      simp only [targetRoot, Option.map_eq_some_iff] at htr
      obtain ⟨w, hw_best, hw_root⟩ := htr
      have hspec :=
        stepForest_of_isBlue_accepted G hid hu_blue hu_hi hw_best (hw_root ▸ hacc)
      exact ⟨hspec.1, hspec.2.1.trans hw_root⟩
  calc
    (treeFinset F r).card + proposedWeight G id i F r
        = (treeFinset F r).card + (P.biUnion (subtreeFinset F)).card := by
          rw [Finset.card_biUnion hP_disj]; rfl
    _ = (treeFinset F r ∪ P.biUnion (subtreeFinset F)).card :=
          (Finset.card_union_of_disjoint hdisj_base).symm
    _ ≤ (treeFinset F' r).card := Finset.card_le_card hsub

/-! ### Phase and multi-phase combinatorial recursion -/

/-- Sequence of forests `F_0, F_1, …, F_t` inside phase `i`. -/
noncomputable def phaseForestSeq (b : ℕ) (id : V → ℕ) (i : ℕ) (F₀ : ForestState V) :
    ℕ → ForestState V
  | 0 => F₀
  | j + 1 => stepForest G b id i (phaseForestSeq b id i F₀ j)

@[simp]
theorem phaseForestSeq_zero (b : ℕ) (id : V → ℕ) (i : ℕ) (F₀ : ForestState V) :
    phaseForestSeq G b id i F₀ 0 = F₀ := by rfl

@[simp]
theorem phaseForestSeq_succ (b : ℕ) (id : V → ℕ) (i : ℕ) (F₀ : ForestState V) (j : ℕ) :
    phaseForestSeq G b id i F₀ (j + 1) = stepForest G b id i (phaseForestSeq G b id i F₀ j) := by
  rfl

/-- Phase-`i` initial BFS forest `F_0` built from the alive vertices and roots of `F_prev`. -/
@[expose] noncomputable def phaseInitForest (b : ℕ) (id : V → ℕ) (F_prev : ForestState V) :
    ForestState V :=
  bfsForest G id F_prev.alive (fun u => F_prev.alive u && (F_prev.parent u).isNone)
    (phaseDepthBound b)

omit [DecidableEq V] in
/-- Characterization of `phaseInitForest` as `bfsForest`. -/
theorem phaseInitForest_eq_bfsForest (b : ℕ) (id : V → ℕ) (F_prev : ForestState V) :
    phaseInitForest G b id F_prev =
      bfsForest G id F_prev.alive (fun u => F_prev.alive u && (F_prev.parent u).isNone)
        (phaseDepthBound b) := rfl

/-- Full phase `i`: build `F_0` by BFS, then run `t = 2 b²` steps of `stepForest`. -/
@[expose] noncomputable def runPhase (b : ℕ) (id : V → ℕ) (i : ℕ) (F_prev : ForestState V) :
    ForestState V :=
  phaseForestSeq G b id i (phaseInitForest G b id F_prev) (phaseSteps b)

/-- Forest state after `i` phases starting from `initForest active`. -/
noncomputable def runPhases (b : ℕ) (id : V → ℕ) (active : V → Bool) : ℕ → ForestState V
  | 0 => initForest active
  | i + 1 => runPhase G b id i (runPhases b id active i)

@[simp]
theorem runPhases_zero (b : ℕ) (id : V → ℕ) (active : V → Bool) :
    runPhases G b id active 0 = initForest active := by rfl

@[simp]
theorem runPhases_succ (b : ℕ) (id : V → ℕ) (active : V → Bool) (i : ℕ) :
    runPhases G b id active (i + 1) = runPhase G b id i (runPhases G b id active i) := by rfl

end ForestUpdate

end Papers.arxiv_2210_11784
