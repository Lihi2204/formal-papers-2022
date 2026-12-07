module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import PaperLib.Probability.GraphicalModel.MinSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2207_00504.MaxSumLimit
public import Papers.arxiv_2207_00504.Model
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactness of Max-Sum Fixed Points on Cycle Codes (`vnDegree ≤ 2`)

This module formalizes Section 3.2 (`subsec:proof_MS`) and Figure `fig:ct`
(`images/computation_tree.tex`, `images/graph.pdf`, `images/comp_tree.pdf`) of
Braunstein–Budzynski–Crotti–Ricci-Tersenghi (`arXiv:2207.00504v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2207_00504.IsMSFixedPoint`, `Papers.arxiv_2207_00504.msBelief`,
  `Papers.arxiv_2207_00504.msDecision`: finite-`G` Max-Sum fixed-point equations `(127)-(129)`,
  beliefs `(136)`, and decisions `(89)-(93)`.
* `Papers.arxiv_2207_00504.CTVar`, `Papers.arxiv_2207_00504.CTFactor`,
  `Papers.arxiv_2207_00504.computationTreeFG`,
  `Papers.arxiv_2207_00504.isTree_computationTreeFG`: level-`k` computation tree `T_{i₀}^k`
  and its exact `DiscreteFactorGraph` tree lift.
* `Papers.arxiv_2207_00504.figCtGraph`: concrete 5-variable, 3-factor example from `fig:ct`.
* `Papers.arxiv_2207_00504.msFixedPoint_decision_eq_optimal`,
  `Papers.arxiv_2207_00504.msFixedPoint_decision_eq_optimal_hammingDist`: exactness of
  non-vanishing Max-Sum fixed points on cycle codes (`∀ i, G.vnDegree i ≤ 2`).
* `Papers.arxiv_2207_00504.exists_msFixedPoint_zero_belief_disagree`: explicit counterexample
  showing why non-vanishing beliefs (`∀ i, msBelief G s u i ≠ 0`) are required.

## Source correspondence

* `sections/definitions.tex:125-139`: `IsMSFixedPoint`, `msBelief`.
* `sections/deg2_results.tex:54-164`: `computationTreeFG`, `msFixedPoint_decision_eq_optimal`.
* `images/computation_tree.tex`, `images/graph.pdf`, `images/comp_tree.pdf`: `figCtGraph`.

## Formalization Notes

* `sections/deg2_results.tex:98-99` (`Claim`) omits the implicit non-vanishing belief assumption
  `∀ i, msBelief G s u i ≠ 0` (witnessed by `exists_msFixedPoint_zero_belief_disagree`) as well
  as `∀ a, 2 ≤ G.checkDegree a`.
* `sections/deg2_results.tex:155,159` writes `k ε > u_max` where `k` is the tree depth rather than
  the cycle-repetition count and where each of the up-to-two boundary leaves shifts the tree
  Ising energy `-u * spinOfBit x` by up to `2 * |u|` (total boundary bound `4 * u_max`).
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset ProbabilityTheory

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

private lemma zmod2_ne_iff_eq_add_one {a b : ZMod 2} : a ≠ b ↔ a = b + 1 := by
  revert a b; decide

/-! ### 1. Finite-`G` Max-Sum Fixed-Point Equations and Decisions -/

section MSFixedPoint

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Finite-`G` Max-Sum fixed-point equations `(127)-(129)` for real external fields `s : V → ℝ`,
variable-to-factor messages `h : V → F → ℝ`, and factor-to-variable messages `u : F → V → ℝ`,
unified with `IsMaxSumFixedPoint`. -/
abbrev IsMSFixedPoint [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) : Prop :=
  IsMaxSumFixedPoint G s h u

/-- Definitional unfolding of `IsMSFixedPoint`. -/
theorem isMSFixedPoint_def [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) :
    IsMSFixedPoint G s h u ↔
      (∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
      (∀ a i, G.adj i a → ∀ hne : ((G.vnNeighbors a).erase i).Nonempty,
        u a i = (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
          ((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) :=
  isMaxSumFixedPoint_iff G s h u

/-- Max-Sum belief `h_i = s_i + ∑_{a ∈ ∂i} u_{a → i}` (`(136)`), unified with `maxSumBelief`. -/
abbrev msBelief (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) (i : V) : ℝ :=
  maxSumBelief G s u i

/-- Definitional unfolding of `msBelief`. -/
theorem msBelief_def (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) :
    msBelief G s u = fun i ↦ s i + ∑ a ∈ G.checkNeighbors i, u a i :=
  maxSumBelief_def G s u

/-- Pointwise evaluation of `msBelief`. -/
theorem msBelief_apply (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) (i : V) :
    msBelief G s u i = s i + ∑ a ∈ G.checkNeighbors i, u a i :=
  maxSumBelief_apply G s u i

/-- Max-Sum hard decision `g_i` (`(89)-(93)`): `0` when `h_i > 0` and `1` when `h_i < 0`. -/
noncomputable def msDecision (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) (i : V) : ZMod 2 :=
  if 0 < msBelief G s u i then 0 else 1

/-- Definitional unfolding of `msDecision`. -/
theorem msDecision_def (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) :
    msDecision G s u = fun i ↦ if 0 < msBelief G s u i then (0 : ZMod 2) else 1 := by rfl

/-- Pointwise evaluation of `msDecision`. -/
@[simp, grind =]
theorem msDecision_apply (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) (i : V) :
    msDecision G s u i = if 0 < msBelief G s u i then 0 else 1 := by rfl

/-- Whenever `msBelief G s u i ≠ 0`, `msBelief G s u i * spinOfBit (msDecision G s u i) =
|msBelief G s u i|`. -/
theorem msBelief_mul_spinOfBit_msDecision {G : TannerGraph V F} {s : V → ℝ} {u : F → V → ℝ}
    {i : V} (hne : msBelief G s u i ≠ 0) :
    msBelief G s u i * spinOfBit (msDecision G s u i) = |msBelief G s u i| := by
  rw [msDecision_apply]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hneg)), spinOfBit_one,
      abs_of_neg hneg]; ring
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), spinOfBit_zero, abs_of_pos hpos]; ring

end MSFixedPoint

/-! ### 2. Computation Tree `T_{i₀}^k` and Factor Graph Lift -/

section ComputationTree

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Step validity predicate for a depth-`d` non-backtracking alternating path `(a_t, v_t)` in `G`
starting at variable `i₀`. -/
def IsCTVarSeq (G : TannerGraph V F) (i₀ : V) (d : ℕ) (seq : Fin d → F × V) : Prop :=
  ∀ t : Fin d,
    let prevV : V := if t.1 = 0 then i₀ else (seq ⟨t.1 - 1, by omega⟩).2
    G.adj prevV (seq t).1 ∧ G.adj (seq t).2 (seq t).1 ∧
    (seq t).2 ≠ prevV ∧ (∀ _ : 0 < t.1, (seq t).1 ≠ (seq ⟨t.1 - 1, by omega⟩).1)

/-- Definitional unfolding of `IsCTVarSeq`. -/
theorem isCTVarSeq_def (G : TannerGraph V F) (i₀ : V) (d : ℕ) (seq : Fin d → F × V) :
    IsCTVarSeq G i₀ d seq ↔
      ∀ t : Fin d,
        let prevV : V := if t.1 = 0 then i₀ else (seq ⟨t.1 - 1, by omega⟩).2
        G.adj prevV (seq t).1 ∧ G.adj (seq t).2 (seq t).1 ∧
        (seq t).2 ≠ prevV ∧ (∀ _ : 0 < t.1, (seq t).1 ≠ (seq ⟨t.1 - 1, by omega⟩).1) :=
  Iff.rfl

instance instDecidablePredIsCTVarSeq [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (i₀ : V) (d : ℕ) : DecidablePred (IsCTVarSeq G i₀ d) :=
  fun seq ↦ decidable_of_iff _ (isCTVarSeq_def G i₀ d seq).symm

/-- Variable nodes of the level-`k` computation tree `T_{i₀}^k` (`0 ≤ depth ≤ k`). -/
@[ext]
structure CTVar (G : TannerGraph V F) (i₀ : V) (k : ℕ) where
  /-- Depth `0 ≤ depth ≤ k` in the computation tree. -/
  depth : Fin (k + 1)
  /-- Non-backtracking alternating sequence of `(factor, variable)` steps from `i₀`. -/
  seq : Fin depth.1 → F × V
  /-- Local incidence and non-backtracking invariants at every step. -/
  valid : IsCTVarSeq G i₀ depth.1 seq

/-- Factor nodes of the level-`k` computation tree `T_{i₀}^k` (`0 ≤ depth < k`). -/
@[ext]
structure CTFactor (G : TannerGraph V F) (i₀ : V) (k : ℕ) where
  /-- Depth `0 ≤ depth < k` of the parent variable node. -/
  depth : Fin k
  /-- Non-backtracking alternating sequence reaching the parent variable node. -/
  seq : Fin depth.1 → F × V
  /-- Parent variable node's path validity. -/
  valid : IsCTVarSeq G i₀ depth.1 seq
  /-- Factor node in `G` attached below the parent variable node. -/
  factor : F
  /-- Incidence with the parent variable node. -/
  adj_parent :
    G.adj (if _ : depth.1 = 0 then i₀ else (seq ⟨depth.1 - 1, by omega⟩).2) factor
  /-- Non-backtracking with respect to the incoming factor (when `depth > 0`). -/
  ne_prev : ∀ _ : 0 < depth.1, factor ≠ (seq ⟨depth.1 - 1, by omega⟩).1

instance instFintypeCTVar [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (i₀ : V) (k : ℕ) : Fintype (CTVar G i₀ k) :=
  Fintype.ofEquiv _ ({
    toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩, invFun := fun v ↦ ⟨v.depth, ⟨v.seq, v.valid⟩⟩
    left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun _ ↦ rfl } :
    (Σ d : Fin (k + 1), {seq : Fin d.1 → F × V // IsCTVarSeq G i₀ d.1 seq}) ≃ CTVar G i₀ k)

instance instDecidableEqCTVar [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (i₀ : V) (k : ℕ) : DecidableEq (CTVar G i₀ k) :=
  Equiv.decidableEq ({
    toFun := fun v ↦ ⟨v.depth, ⟨v.seq, v.valid⟩⟩, invFun := fun x ↦ ⟨x.1, x.2.1, x.2.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl } :
    CTVar G i₀ k ≃ Σ d : Fin (k + 1), {seq : Fin d.1 → F × V // IsCTVarSeq G i₀ d.1 seq})

instance instFintypeCTFactor [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (i₀ : V) (k : ℕ) : Fintype (CTFactor G i₀ k) :=
  Fintype.ofEquiv _ ({
    toFun := fun x ↦ ⟨x.1, x.2.1.1, x.2.2.1, x.2.1.2, x.2.2.2.1, x.2.2.2.2⟩
    invFun := fun q ↦ ⟨q.depth, ⟨(q.seq, q.factor), q.valid, q.adj_parent, q.ne_prev⟩⟩
    left_inv := fun x ↦ by rcases x with ⟨_, ⟨_, _⟩⟩; rfl, right_inv := fun _ ↦ rfl } :
    (Σ d : Fin k, {p : (Fin d.1 → F × V) × F // IsCTVarSeq G i₀ d.1 p.1 ∧
      G.adj (if _ : d.1 = 0 then i₀ else (p.1 ⟨d.1 - 1, by omega⟩).2) p.2 ∧
      (∀ _ : 0 < d.1, p.2 ≠ (p.1 ⟨d.1 - 1, by omega⟩).1)}) ≃ CTFactor G i₀ k)

instance instDecidableEqCTFactor [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (i₀ : V) (k : ℕ) : DecidableEq (CTFactor G i₀ k) :=
  Equiv.decidableEq ({
    toFun := fun q ↦ ⟨q.depth, ⟨(q.seq, q.factor), q.valid, q.adj_parent, q.ne_prev⟩⟩
    invFun := fun x ↦ ⟨x.1, x.2.1.1, x.2.2.1, x.2.1.2, x.2.2.2.1, x.2.2.2.2⟩
    left_inv := fun _ ↦ rfl, right_inv := fun x ↦ by rcases x with ⟨_, ⟨_, _⟩⟩; rfl } :
    CTFactor G i₀ k ≃ Σ d : Fin k, {p : (Fin d.1 → F × V) × F // IsCTVarSeq G i₀ d.1 p.1 ∧
      G.adj (if _ : d.1 = 0 then i₀ else (p.1 ⟨d.1 - 1, by omega⟩).2) p.2 ∧
      (∀ _ : 0 < d.1, p.2 ≠ (p.1 ⟨d.1 - 1, by omega⟩).1)})

/-- Root variable node `i₀` of the level-`k` computation tree `T_{i₀}^k`. -/
def ctRoot (G : TannerGraph V F) (i₀ : V) (k : ℕ) : CTVar G i₀ k :=
  ⟨0, Fin.elim0, fun t ↦ Fin.elim0 t⟩

/-- Projection from variable nodes of `T_{i₀}^k` to `V`. -/
def ctProjVar {G : TannerGraph V F} {i₀ : V} {k : ℕ} (v : CTVar G i₀ k) : V :=
  if _ : v.depth.1 = 0 then i₀ else (v.seq ⟨v.depth.1 - 1, by omega⟩).2

/-- Projection from factor nodes of `T_{i₀}^k` to `F`. -/
def ctProjFactor {G : TannerGraph V F} {i₀ : V} {k : ℕ} (q : CTFactor G i₀ k) : F := q.factor

/-- Parent variable node of a factor node in `T_{i₀}^k`. -/
def ctFactorParent {G : TannerGraph V F} {i₀ : V} {k : ℕ} (q : CTFactor G i₀ k) : CTVar G i₀ k :=
  ⟨q.depth.castSucc, q.seq, q.valid⟩

private def ctVarParent {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (v : CTVar G i₀ k) (hv0 : v.depth.1 ≠ 0) : CTFactor G i₀ k where
  depth := ⟨v.depth.1 - 1, by have h := v.depth.2; omega⟩
  seq t := v.seq ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le _ _)⟩
  valid t := by
    have hvt := v.valid ⟨t.1, Nat.lt_of_lt_of_le t.2 (Nat.sub_le _ _)⟩
    dsimp only at hvt ⊢; by_cases ht0 : t.1 = 0 <;> simpa [ht0] using hvt
  factor := (v.seq ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩).1
  adj_parent := by
    have hl := v.valid ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩
    dsimp only at hl ⊢; by_cases hd0 : v.depth.1 - 1 = 0 <;> simpa [hd0] using hl.1
  ne_prev hd0 := by
    convert (v.valid ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩).2.2.2
      hd0 using 2

/-- Parent factor node of a non-root variable node in `T_{i₀}^k` (`none` at the root). -/
def ctVarParent? {G : TannerGraph V F} {i₀ : V} {k : ℕ} (v : CTVar G i₀ k) :
    Option (CTFactor G i₀ k) :=
  if hv : v.depth.1 = 0 then none else some (ctVarParent v hv)

/-- Bipartite incidence relation of `T_{i₀}^k`: `v` and `q` are adjacent iff one is the parent of
the other. -/
def ctAdj {G : TannerGraph V F} {i₀ : V} {k : ℕ} (v : CTVar G i₀ k) (q : CTFactor G i₀ k) : Prop :=
  ctFactorParent q = v ∨ ctVarParent? v = some q

/-- Definitional unfolding of `ctAdj`. -/
theorem ctAdj_def {G : TannerGraph V F} {i₀ : V} {k : ℕ} (v : CTVar G i₀ k) (q : CTFactor G i₀ k) :
    ctAdj v q ↔ ctFactorParent q = v ∨ ctVarParent? v = some q := Iff.rfl

instance instDecidableRelCtAdj [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (i₀ : V) (k : ℕ) : DecidableRel (ctAdj (G := G) (i₀ := i₀) (k := k)) :=
  fun v q ↦ decidable_of_iff _ (ctAdj_def v q).symm

instance instNonemptyCTVar (G : TannerGraph V F) (i₀ : V) (k : ℕ) : Nonempty (CTVar G i₀ k) :=
  ⟨ctRoot G i₀ k⟩

private lemma ctProjVar_ctRoot (G : TannerGraph V F) (i₀ : V) (k : ℕ) :
    ctProjVar (ctRoot G i₀ k) = i₀ := by simp [ctProjVar, ctRoot]

private lemma ctProjVar_ctFactorParent {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (q : CTFactor G i₀ k) : ctProjVar (ctFactorParent q) =
      if _ : q.depth.1 = 0 then i₀ else (q.seq ⟨q.depth.1 - 1, by omega⟩).2 := rfl

private lemma ctVarParent?_eq_some_iff {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {v : CTVar G i₀ k} {q : CTFactor G i₀ k} :
    ctVarParent? v = some q ↔ ∃ hv0 : v.depth.1 ≠ 0, ctVarParent v hv0 = q := by
  dsimp only [ctVarParent?]; by_cases hv : v.depth.1 = 0 <;> simp [hv]

private lemma ctAdj_factor_proj {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {v : CTVar G i₀ k} {q : CTFactor G i₀ k} (h : ctAdj v q) :
    G.adj (ctProjVar v) (ctProjFactor q) := by
  rcases (ctAdj_def v q).mp h with rfl | hpar
  · simpa [ctProjVar_ctFactorParent, ctProjFactor] using q.adj_parent
  · obtain ⟨hv0, rfl⟩ := ctVarParent?_eq_some_iff.mp hpar
    have hl := v.valid ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩
    simpa [ctProjVar, ctProjFactor, ctVarParent, hv0] using hl.2.1

/-- Missing-check boundary message sum attached to variable `v` in `T_{i₀}^k` (vanishes for
interior nodes `v.depth < k` and true leaves of `G`). -/
def ctMissingCheckSum [DecidableEq F] (G : TannerGraph V F) (u : F → V → ℝ) (i₀ : V) (k : ℕ)
    (v : CTVar G i₀ k) : ℝ :=
  if v.depth.1 < k then 0
  else match ctVarParent? v with
    | none => ∑ a ∈ G.checkNeighbors (ctProjVar v), u a (ctProjVar v)
    | some q => ∑ a ∈ (G.checkNeighbors (ctProjVar v)).erase (ctProjFactor q), u a (ctProjVar v)

/-- `DiscreteFactorGraph` lifting `G` and Max-Sum boundary messages `u` onto the level-`k`
computation tree `T_{i₀}^k`. -/
def computationTreeFG [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (s : V → ℝ)
    (u : F → V → ℝ) (i₀ : V) (k : ℕ) :
    DiscreteFactorGraph (CTVar G i₀ k) (CTFactor G i₀ k) (fun _ ↦ ZMod 2) where
  adj := ctAdj
  unary v z :=
    ((-(s (ctProjVar v) + ctMissingCheckSum G u i₀ k v) * spinOfBit z : ℝ) : WithTop ℝ)
  factor q x :=
    if ∑ v ∈ Finset.univ.filter (fun v ↦ ctAdj v q), x v = 0 then (0 : WithTop ℝ) else ⊤
  factor_local q x y hxy := by
    have hsum : (∑ v ∈ Finset.univ.filter (fun v ↦ ctAdj v q), x v) =
        ∑ v ∈ Finset.univ.filter (fun v ↦ ctAdj v q), y v :=
      Finset.sum_congr rfl fun v hv ↦ hxy v (Finset.mem_filter.mp hv).2
    rw [hsum]

/-- Definitional unfolding of `computationTreeFG.adj`. -/
theorem computationTreeFG_adj_iff [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ) (v : CTVar G i₀ k) (q : CTFactor G i₀ k) :
    (computationTreeFG G s u i₀ k).adj v q ↔ ctAdj v q := Iff.rfl

private lemma computationTreeFG_unary [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ) (v : CTVar G i₀ k) (z : ZMod 2) :
    (computationTreeFG G s u i₀ k).unary v z =
      ((-(s (ctProjVar v) + ctMissingCheckSum G u i₀ k v) * spinOfBit z : ℝ) : WithTop ℝ) := rfl

private lemma computationTreeFG_factor [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ) (q : CTFactor G i₀ k)
    (x : CTVar G i₀ k → ZMod 2) :
    (computationTreeFG G s u i₀ k).factor q x =
      if ∑ v ∈ Finset.univ.filter (fun v ↦ ctAdj v q), x v = 0 then (0 : WithTop ℝ) else ⊤ := rfl

private def ctNodeDepth {G : TannerGraph V F} {i₀ : V} {k : ℕ} :
    CTVar G i₀ k ⊕ CTFactor G i₀ k → ℕ
  | .inl v => 2 * v.depth.1
  | .inr q => 2 * q.depth.1 + 1

private def ctNodeParent? {G : TannerGraph V F} {i₀ : V} {k : ℕ} :
    CTVar G i₀ k ⊕ CTFactor G i₀ k → Option (CTVar G i₀ k ⊕ CTFactor G i₀ k)
  | .inl v => (ctVarParent? v).map Sum.inr
  | .inr q => some (.inl (ctFactorParent q))

private lemma ctNodeParent?_eq_none_iff {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (w : CTVar G i₀ k ⊕ CTFactor G i₀ k) :
    ctNodeParent? w = none ↔ w = .inl (ctRoot G i₀ k) := by
  cases w with
  | inl v =>
    simp only [ctNodeParent?, Option.map_eq_none_iff, Sum.inl.injEq]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [ctVarParent?, ctRoot]⟩
    have hv0 : v.depth.1 = 0 := by by_contra hv0; simp [ctVarParent?, hv0] at h
    exact CTVar.ext (Fin.ext (by simp [ctRoot, hv0])) (Function.hfunext (by simp [ctRoot, hv0])
      fun i _ _ ↦ False.elim (Nat.not_lt_zero i.1 (hv0 ▸ i.2)))
  | inr q => simp [ctNodeParent?]

private lemma ctNodeDepth_parent {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {w p : CTVar G i₀ k ⊕ CTFactor G i₀ k} (hp : ctNodeParent? w = some p) :
    ctNodeDepth p + 1 = ctNodeDepth w := by
  cases w with
  | inl v =>
    simp only [ctNodeParent?, Option.map_eq_some_iff] at hp
    rcases hp with ⟨q, hq, rfl⟩; obtain ⟨hv0, rfl⟩ := ctVarParent?_eq_some_iff.mp hq
    simp only [ctNodeDepth, ctVarParent]; omega
  | inr q => simp only [ctNodeParent?, Option.some.injEq] at hp; subst hp; rfl

private lemma ctBipartiteAdj_iff_parent [DecidableEq V] [DecidableEq F] {G : TannerGraph V F}
    (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ) (x y : CTVar G i₀ k ⊕ CTFactor G i₀ k) :
    (computationTreeFG G s u i₀ k).bipartiteGraph.Adj x y ↔
      ctNodeParent? x = some y ∨ ctNodeParent? y = some x := by
  cases x <;> cases y <;> simp [DiscreteFactorGraph.bipartiteGraph_adj_inl_inr,
    DiscreteFactorGraph.bipartiteGraph_adj_inr_inl, computationTreeFG_adj_iff, ctAdj_def,
    ctNodeParent?, or_comm]

private lemma ct_walk_to_root [DecidableEq V] [DecidableEq F] {G : TannerGraph V F} (s : V → ℝ)
    (u : F → V → ℝ) (i₀ : V) (k : ℕ) (n : ℕ) (w : CTVar G i₀ k ⊕ CTFactor G i₀ k)
    (hdw : ctNodeDepth w = n) :
    (computationTreeFG G s u i₀ k).bipartiteGraph.Reachable w (.inl (ctRoot G i₀ k)) := by
  induction n using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases hp : ctNodeParent? w with
    | none => rw [(ctNodeParent?_eq_none_iff w).mp hp]
    | some p =>
      have hdp := ctNodeDepth_parent hp
      exact ((ctBipartiteAdj_iff_parent s u i₀ k w p).mpr (Or.inl hp)).reachable.trans
        (ih (ctNodeDepth p) (by omega) p rfl)

/-- The computation tree `computationTreeFG G s u i₀ k` is a bipartite tree factor graph
(`IsTree`) for every `G`, `s`, `u`, `i₀`, and `k`. -/
theorem isTree_computationTreeFG [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ) :
    (computationTreeFG G s u i₀ k).IsTree := by
  rw [DiscreteFactorGraph.isTree_iff]
  refine ⟨⟨fun x y ↦ (ct_walk_to_root s u i₀ k (ctNodeDepth x) x rfl).trans
    (ct_walk_to_root s u i₀ k (ctNodeDepth y) y rfl).symm⟩, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_not_isCycle]; intro v c hc
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image c.support.toFinset ctNodeDepth
    ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hpar : ∀ idx ≤ c.length, (computationTreeFG G s u i₀ k).bipartiteGraph.Adj m
      (c.getVert idx) → ctNodeParent? m = some (c.getVert idx) := fun idx _ hmx ↦ by
    rcases (ctBipartiteAdj_iff_parent s u i₀ k m _).mp hmx with hm | hx
    · exact hm
    · have := ctNodeDepth_parent hx
      have := hm_max _ (List.mem_toFinset.mpr (c.getVert_mem_support idx)); omega
  have hlen : 3 ≤ c.length := hc.three_le_length
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hm_mem)
  have hj_le : j ≤ c.length := by have := c.length_support; omega
  have hm_eq : c.getVert j = m := by rw [← hj_eq, c.support_getElem_eq_getVert]
  have hinj : ∀ a b, a < c.length → b < c.length → c.getVert a = c.getVert b → a = b :=
    fun a b ha hb hab ↦ (hc.nodup_dropLast_support.getElem_inj_iff
      (hi := by simp only [List.length_dropLast, c.length_support, Nat.add_sub_cancel]; exact ha)
      (hj := by
        simp only [List.length_dropLast, c.length_support, Nat.add_sub_cancel]; exact hb)).mp
      (by simpa [List.getElem_dropLast, c.support_getElem_eq_getVert] using hab)
  by_cases hj0 : j = 0 ∨ j = c.length
  · have hmv : m = v := by rcases hj0 with rfl | rfl <;>
      simpa [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] using hm_eq.symm
    subst hmv
    have hp1 := hpar 1 (by omega) (by simpa using c.adj_getVert_succ (i := 0) (by omega))
    have hp2 := hpar (c.length - 1) (by omega) (by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ c.length)] using
        (c.adj_getVert_succ (i := c.length - 1) (by omega)).symm)
    exact absurd (hinj 1 (c.length - 1) (by omega) (by omega)
      (Option.some.inj (hp1.symm.trans hp2))) (by omega)
  · have hp1 := hpar (j - 1) (by omega) (by
      rw [← hm_eq]
      simpa [Nat.sub_add_cancel (by omega : 0 < j)] using
        (c.adj_getVert_succ (i := j - 1) (by omega)).symm)
    have hp2 := hpar (j + 1) (by omega) (hm_eq ▸ c.adj_getVert_succ (i := j) (by omega))
    have heq := Option.some.inj (hp1.symm.trans hp2)
    by_cases hj_last : j + 1 = c.length
    · exact absurd (hinj (j - 1) 0 (by omega) (by omega) (by simpa [hj_last] using heq)) (by omega)
    · exact absurd (hinj (j - 1) (j + 1) (by omega) (by omega) heq) (by omega)

end ComputationTree

/-! ### 3. Max-Sum Message Lifting on `T_{i₀}^k` -/

section TreeMessages

variable {V F : Type*} [Fintype V] [Fintype F]

private def ctVarChild {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (q : CTFactor G i₀ k) (j : V) (hjq : G.adj j q.factor)
    (hj_ne : j ≠ ctProjVar (ctFactorParent q)) : CTVar G i₀ k where
  depth := ⟨q.depth.1 + 1, by have h := q.depth.2; omega⟩
  seq t := if ht : t.1 < q.depth.1 then q.seq ⟨t.1, ht⟩ else (q.factor, j)
  valid t := by
    have htd : t.1 < q.depth.1 + 1 := t.2
    by_cases ht : t.1 < q.depth.1
    · have hqt := q.valid ⟨t.1, ht⟩; dsimp only at hqt ⊢
      by_cases ht0 : t.1 = 0
      · have hqpos : 0 < q.depth.1 := by omega
        simpa [ht, ht0, hqpos] using hqt
      · have ht1 : t.1 - 1 < q.depth.1 := by omega
        simpa [ht, ht0, ht1] using hqt
    · have hteq : t.1 = q.depth.1 := by omega
      dsimp only; by_cases ht0 : t.1 = 0
      · have hq0 : q.depth.1 = 0 := by omega
        simp only [ht0, ↓reduceIte, show ¬ 0 < q.depth.1 by omega, ↓reduceDIte]
        exact ⟨by simpa [hq0] using q.adj_parent, hjq,
          by simpa [ctProjVar_ctFactorParent, hq0] using hj_ne, fun h ↦ absurd h (by omega)⟩
      · have hqpos : 0 < q.depth.1 := by omega
        have ht1 : t.1 - 1 < q.depth.1 := by omega
        have hidx : (⟨t.1 - 1, ht1⟩ : Fin q.depth.1) = ⟨q.depth.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [ht0, ↓reduceIte, ht1, ↓reduceDIte, ht]; rw [hidx]
        exact ⟨by simpa [hqpos.ne'] using q.adj_parent, hjq,
          by simpa [ctProjVar_ctFactorParent, hqpos.ne'] using hj_ne, fun _ ↦ q.ne_prev hqpos⟩

private lemma ctProjVar_ctVarChild {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (q : CTFactor G i₀ k) (j : V) (hjq : G.adj j q.factor)
    (hj_ne : j ≠ ctProjVar (ctFactorParent q)) :
    ctProjVar (ctVarChild q j hjq hj_ne) = j := by simp [ctProjVar, ctVarChild]

private lemma ctVarParent?_ctVarChild {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (q : CTFactor G i₀ k) (j : V) (hjq : G.adj j q.factor)
    (hj_ne : j ≠ ctProjVar (ctFactorParent q)) :
    ctVarParent? (ctVarChild q j hjq hj_ne) = some q := by
  rw [ctVarParent?_eq_some_iff]; refine ⟨by simp [ctVarChild], ?_⟩; ext
  · simp [ctVarParent, ctVarChild]
  · refine Function.hfunext (congrArg Fin (by simp [ctVarParent, ctVarChild])) fun t₁ t₂ ht ↦ ?_
    have ht1 : t₁.1 < q.depth.1 := by
      have h := t₁.2; simp only [ctVarParent, ctVarChild] at h; omega
    simp only [ctVarParent, ctVarChild, ht1, ↓reduceDIte]
    congr 1; exact Fin.ext ((Fin.heq_ext_iff (by simp)).mp ht)
  · simp [ctVarParent, ctVarChild]

private lemma ctAdj_ctVarChild {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (q : CTFactor G i₀ k) (j : V) (hjq : G.adj j q.factor)
    (hj_ne : j ≠ ctProjVar (ctFactorParent q)) : ctAdj (ctVarChild q j hjq hj_ne) q :=
  (ctAdj_def _ _).mpr (Or.inr (ctVarParent?_ctVarChild q j hjq hj_ne))

private lemma ctAdj_factor_iff {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (q : CTFactor G i₀ k) (v : CTVar G i₀ k) :
    ctAdj v q ↔ v = ctFactorParent q ∨ ∃ (j : V) (hjq : G.adj j q.factor)
      (hj_ne : j ≠ ctProjVar (ctFactorParent q)), v = ctVarChild q j hjq hj_ne := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hp ↦ hp ▸ (ctAdj_def _ _).mpr (Or.inl rfl))
    fun ⟨j, hjq, hj_ne, hc⟩ ↦ hc ▸ ctAdj_ctVarChild q j hjq hj_ne⟩
  rcases (ctAdj_def v q).mp h with rfl | hpar
  · exact Or.inl rfl
  · obtain ⟨hv0, hq⟩ := ctVarParent?_eq_some_iff.mp hpar; subst hq
    have hlast := v.valid ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩
    have hne : ctProjVar v ≠ ctProjVar (ctFactorParent (ctVarParent v hv0)) := by
      dsimp only [ctProjVar, ctFactorParent, ctVarParent]; simp only [hv0, ↓reduceDIte]
      by_cases hd0 : v.depth.1 - 1 = 0 <;> simpa [hd0] using hlast.2.2.1
    have hdeq : (v.depth : ℕ) = (ctVarParent v hv0).depth.1 + 1 := by
      change (v.depth : ℕ) = v.depth.1 - 1 + 1; omega
    refine Or.inr ⟨ctProjVar v, ctAdj_factor_proj h, hne, CTVar.ext (Fin.ext hdeq)
      (Function.hfunext (congrArg Fin hdeq) fun t₁ t₂ ht ↦ ?_)⟩
    have ht_eq := (Fin.heq_ext_iff hdeq).mp ht
    have ht2 : t₂.1 < v.depth.1 - 1 + 1 := t₂.2
    by_cases htq : t₂.1 < v.depth.1 - 1
    · simp only [ctVarChild, ctVarParent, htq, ↓reduceDIte]; congr 1; exact Fin.ext ht_eq
    · have ht1 : t₁.1 = v.depth.1 - 1 := by omega
      simp only [ctVarChild, ctVarParent, htq, ↓reduceDIte]
      rw [show t₁ = ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩
        from Fin.ext ht1]; simp [ctProjVar, hv0]

private def ctVarFactorChild {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (v : CTVar G i₀ k) (hv : v.depth.1 < k) (a : F) (hva : G.adj (ctProjVar v) a)
    (ha_ne : ∀ q, ctVarParent? v = some q → a ≠ q.factor) : CTFactor G i₀ k where
  depth := ⟨v.depth.1, hv⟩
  seq := v.seq
  valid := v.valid
  factor := a
  adj_parent := by simpa [ctProjVar] using hva
  ne_prev hpos := ha_ne (ctVarParent v (Nat.ne_of_gt hpos))
    (ctVarParent?_eq_some_iff.mpr ⟨Nat.ne_of_gt hpos, rfl⟩)

private lemma ctFactorParent_ctVarFactorChild {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (v : CTVar G i₀ k) (hv : v.depth.1 < k) (a : F) (hva : G.adj (ctProjVar v) a)
    (ha_ne : ∀ q, ctVarParent? v = some q → a ≠ q.factor) :
    ctFactorParent (ctVarFactorChild v hv a hva ha_ne) = v := by
  ext <;> simp [ctFactorParent, ctVarFactorChild]

private lemma ctVarParent_depth_lt_of_eq_some {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {v : CTVar G i₀ k} {q : CTFactor G i₀ k} (h : ctVarParent? v = some q) :
    q.depth.1 + 1 = v.depth.1 ∧ v.depth.1 ≤ k := by
  obtain ⟨hv0, rfl⟩ := ctVarParent?_eq_some_iff.mp h
  have hvd := v.depth.2; have : 0 < v.depth.1 := Nat.pos_of_ne_zero hv0
  dsimp [ctVarParent]; omega

private lemma ctFactor_adj_eq_or_child_inj {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {v : CTVar G i₀ k} {q₁ q₂ : CTFactor G i₀ k} (hv : v.depth.1 < k)
    (h₁ : ctAdj v q₁) (h₂ : ctAdj v q₂) (hf : q₁.factor = q₂.factor) : q₁ = q₂ := by
  have hnot : ∀ q₀ q', ctFactorParent q₀ = v → ctVarParent? v = some q' →
      q₀.factor ≠ q'.factor := fun q₀ q' hp hpar heq ↦ by
    obtain ⟨hv0, rfl⟩ := ctVarParent?_eq_some_iff.mp hpar
    have hpos : 0 < q₀.depth.1 := by
      change 0 < (ctFactorParent q₀).depth.1; rw [hp]; exact Nat.pos_of_ne_zero hv0
    apply q₀.ne_prev hpos
    have hs : (q₀.seq ⟨q₀.depth.1 - 1, Nat.sub_lt hpos Nat.one_pos⟩).1 =
        (v.seq ⟨v.depth.1 - 1, Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos⟩).1 := by
      subst hp; rfl
    rw [heq]; exact hs.symm
  rcases (ctAdj_def v q₁).mp h₁ with hp₁ | hpar₁ <;>
    rcases (ctAdj_def v q₂).mp h₂ with hp₂ | hpar₂
  · have hsig : (⟨q₁.depth.1, q₁.seq⟩ : Σ d : ℕ, Fin d → F × V) = ⟨q₂.depth.1, q₂.seq⟩ :=
      congrArg (fun x : CTVar G i₀ k ↦ (⟨x.depth.1, x.seq⟩ : Σ d : ℕ, Fin d → F × V))
        (hp₁.trans hp₂.symm)
    exact CTFactor.ext (Fin.ext (Sigma.ext_iff.mp hsig).1) (Sigma.ext_iff.mp hsig).2 hf
  · exact False.elim (hnot q₁ q₂ hp₁ hpar₂ hf)
  · exact False.elim (hnot q₂ q₁ hp₂ hpar₁ hf.symm)
  · exact Option.some.inj (hpar₁.symm.trans hpar₂)

private lemma ctAdj_exists_factor {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {v : CTVar G i₀ k} (hv : v.depth.1 < k) {b : F} (hb : b ∈ G.checkNeighbors (ctProjVar v)) :
    ∃ q : CTFactor G i₀ k, ctAdj v q ∧ q.factor = b := by
  by_cases hpb : ∃ q₀, ctVarParent? v = some q₀ ∧ q₀.factor = b
  · obtain ⟨q₀, hq₀, rfl⟩ := hpb; exact ⟨q₀, (ctAdj_def v q₀).mpr (Or.inr hq₀), rfl⟩
  · exact ⟨ctVarFactorChild v hv b ((G.mem_checkNeighbors _ _).mp hb)
      (fun q₀ hq₀ heq ↦ hpb ⟨q₀, hq₀, heq.symm⟩),
      (ctAdj_def _ _).mpr (Or.inl (ctFactorParent_ctVarFactorChild _ _ _ _ _)), rfl⟩

private lemma factorMinSumStep_exact {ι : Type*} [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty)
    (m0 m1 h : ι → ℝ) (hm : ∀ i ∈ s, m1 i - m0 i = 2 * h i) :
    ∃ r0 r1 : ℝ,
      (Finset.univ.inf' Finset.univ_nonempty (fun y : s → ZMod 2 ↦
        (if (0 : ZMod 2) + ∑ i : s, y i = 0 then (0 : WithTop ℝ) else ⊤) +
          ∑ i : s, ((if y i = 0 then m0 i.1 else m1 i.1 : ℝ) : WithTop ℝ)) = ↑r0) ∧
      (Finset.univ.inf' Finset.univ_nonempty (fun y : s → ZMod 2 ↦
        (if (1 : ZMod 2) + ∑ i : s, y i = 0 then (0 : WithTop ℝ) else ⊤) +
          ∑ i : s, ((if y i = 0 then m0 i.1 else m1 i.1 : ℝ) : WithTop ℝ)) = ↑r1) ∧
      r1 - r0 = 2 * ((∏ i ∈ s, Real.sign (h i)) * s.inf' hne fun i ↦ |h i|) := by
  classical
  let c₀ : ℝ := ∑ i : s, (m0 i.1 + m1 i.1) / 2
  let absSum : ℝ := ∑ i : s, |h i.1|
  let yStar : s → ZMod 2 := fun i ↦ if 0 ≤ h i.1 then 0 else 1
  have hyStar : ∀ i : s, h i.1 * spinOfBit (yStar i) = |h i.1| := fun i ↦ by
    dsimp [yStar]; split_ifs with hhi
    · rw [spinOfBit_zero, mul_one, abs_of_nonneg hhi]
    · rw [spinOfBit_one, mul_neg, mul_one, abs_of_neg (lt_of_not_ge hhi)]
  have hsum_eq : ∀ y : s → ZMod 2, (∑ i : s, (if y i = 0 then m0 i.1 else m1 i.1)) =
      c₀ - absSum + 2 * ∑ i ∈ Finset.univ.filter (fun i : s ↦ y i ≠ yStar i), |h i.1| := fun y ↦ by
    have hpt : ∀ i : s, (if y i = 0 then m0 i.1 else m1 i.1) = (m0 i.1 + m1 i.1) / 2 - |h i.1| +
        (if y i ≠ yStar i then 2 * |h i.1| else 0) := fun i ↦ by
      have hterm : (if y i = 0 then m0 i.1 else m1 i.1) =
          (m0 i.1 + m1 i.1) / 2 - h i.1 * spinOfBit (y i) := by
        rcases zmod2_cases (y i) with hy0 | hy1 <;>
          [simp only [hy0, ↓reduceIte, spinOfBit_zero, mul_one];
            simp only [hy1, one_ne_zero, ↓reduceIte, spinOfBit_one, mul_neg, mul_one]] <;>
          linarith [hm i.1 i.2]
      rw [hterm]; by_cases hy : y i = yStar i
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd hy h'), hy, hyStar i]; ring
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hy h'), zmod2_ne_iff_eq_add_one.mp hy,
          spinOfBit_add, spinOfBit_one]; linarith [hyStar i]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, ← Finset.mul_sum]; rfl
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun i ↦ |h i|)
  let j₀s : s := ⟨j₀, hj₀_mem⟩
  have hj₀_le : ∀ i : s, |h j₀s.1| ≤ |h i.1| := fun i ↦ hj₀_eq ▸ Finset.inf'_le (fun j ↦ |h j|) i.2
  let parStar : ZMod 2 := ∑ i : s, yStar i
  let yFlip : s → ZMod 2 := fun i ↦ if i = j₀s then yStar i + 1 else yStar i
  have hflip_sum : ∑ i : s, yFlip i = parStar + 1 := by
    rw [← Finset.sum_erase_add _ yFlip (Finset.mem_univ j₀s), Finset.sum_congr rfl
      (fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hi).1)]
    dsimp [yFlip, parStar]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← add_assoc,
      Finset.sum_erase_add s.attach yStar (Finset.mem_univ j₀s)]
  have hmin_at : ∀ z : ZMod 2, Finset.univ.inf' Finset.univ_nonempty (fun y : s → ZMod 2 ↦
        (if z + ∑ i : s, y i = 0 then (0 : WithTop ℝ) else ⊤) +
          ∑ i : s, ((if y i = 0 then m0 i.1 else m1 i.1 : ℝ) : WithTop ℝ)) =
      ((c₀ - absSum + (if z + parStar = 0 then 0 else 2 * |h j₀s.1|) : ℝ) : WithTop ℝ) :=
    fun z ↦ le_antisymm (by
      by_cases hz : z + parStar = 0
      · refine Finset.inf'_le_of_le _ (Finset.mem_univ yStar) ?_
        rw [show z + ∑ i : s, yStar i = 0 from hz]
        simp only [↓reduceIte, zero_add, add_zero, ← WithTop.coe_sum, hsum_eq yStar, ne_eq,
          not_true_eq_false, Finset.filter_false, Finset.sum_empty, mul_zero, le_refl]
      · refine Finset.inf'_le_of_le _ (Finset.mem_univ yFlip) ?_
        have hparFlip : z + ∑ i : s, yFlip i = 0 := by
          rw [hflip_sum, ← add_assoc, (zmod2_cases (z + parStar)).resolve_left hz]; decide
        have hfilt : Finset.univ.filter (fun i : s ↦ yFlip i ≠ yStar i) = {j₀s} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            yFlip]
          exact ⟨fun hn ↦ by by_contra hij; exact hn (ite_eq_right_iff.mpr fun h ↦ absurd h hij),
            fun h ↦ by subst h; simp [show (1 : ZMod 2) ≠ 0 by decide]⟩
        rw [hparFlip]; simp only [↓reduceIte, zero_add, hz, ← WithTop.coe_sum, hsum_eq yFlip,
          hfilt, Finset.sum_singleton, le_refl])
      (Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦ by
        by_cases hp : z + ∑ i : s, y i = 0
        · simp only [hp, ↓reduceIte, zero_add, ← WithTop.coe_sum, WithTop.coe_le_coe, hsum_eq y]
          by_cases hz : z + parStar = 0
          · simp only [hz, ↓reduceIte, add_zero]
            linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Finset.sum_nonneg
              (s := Finset.univ.filter fun i : s ↦ y i ≠ yStar i) fun i _ ↦ abs_nonneg (h i.1))]
          · simp only [hz, ↓reduceIte]
            obtain ⟨i, hi_ne⟩ := Function.ne_iff.mp
              (fun heq : y = yStar ↦ hz (by dsimp only [parStar]; rw [← heq]; exact hp))
            have hle : |h j₀s.1| ≤ ∑ j ∈ Finset.univ.filter (fun j : s ↦ y j ≠ yStar j), |h j.1| :=
              le_trans (hj₀_le i) (Finset.single_le_sum (f := fun j : s ↦ |h j.1|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩))
            linarith
        · simp only [hp, ↓reduceIte, top_add, le_top])
  refine ⟨_, _, hmin_at 0, hmin_at 1, ?_⟩
  rcases em (∃ i ∈ s, h i = 0) with ⟨i₀, hi₀_mem, hi₀⟩ | hzero
  · have hj₀_zero : |h j₀s.1| = 0 :=
      le_antisymm (by simpa [hi₀] using hj₀_le ⟨i₀, hi₀_mem⟩) (abs_nonneg _)
    rw [hj₀_eq, hj₀_zero, Finset.prod_eq_zero hi₀_mem (by simp [hi₀])]; simp
  · have hsign : ∀ i : s, Real.sign (h i.1) = spinOfBit (yStar i) := fun i ↦ by
      have hne0 : h i.1 ≠ 0 := fun hi ↦ hzero ⟨i.1, i.2, hi⟩
      dsimp [yStar]; split_ifs with hhi
      · exact spinOfBit_zero ▸ Real.sign_of_pos (lt_of_le_of_ne hhi hne0.symm)
      · exact spinOfBit_one ▸ Real.sign_of_neg (lt_of_not_ge hhi)
    have hprod : (∏ i ∈ s, Real.sign (h i)) = spinOfBit parStar := by
      rw [← Finset.prod_attach s (fun i ↦ Real.sign (h i))]
      change (∏ i : s, Real.sign (h i.1)) = spinOfBit parStar
      simp_rw [hsign, ← spinOfBit_sum]; rfl
    rw [← hj₀_eq, hprod]; rcases zmod2_cases parStar with hpar0 | hpar1
    · simp only [hpar0, add_zero, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, spinOfBit_zero]; ring
    · simp only [hpar1, show (1 + 1 : ZMod 2) = 0 by decide, show (0 + 1 : ZMod 2) = 1 by decide,
        show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, spinOfBit_one]; ring

section
variable [DecidableEq V] [DecidableEq F]

private local instance instDecidableRelComputationTreeFGAdj (G : TannerGraph V F) (s : V → ℝ)
    (u : F → V → ℝ) (i₀ : V) (k : ℕ) :
    DecidableRel (computationTreeFG G s u i₀ k).adj := instDecidableRelCtAdj G i₀ k

private def ctFactorNeighborsEquiv {G : TannerGraph V F} {i₀ : V} {k : ℕ} (q : CTFactor G i₀ k) :
    {w : CTVar G i₀ k // ctAdj w q} ≃ G.vnNeighbors q.factor where
  toFun w := ⟨ctProjVar w.1, (G.mem_vnNeighbors _ _).mpr (ctAdj_factor_proj w.2)⟩
  invFun j := if hj : j.1 = ctProjVar (ctFactorParent q) then
      ⟨ctFactorParent q, (ctAdj_def _ _).mpr (Or.inl rfl)⟩
    else ⟨ctVarChild q j.1 ((G.mem_vnNeighbors _ _).mp j.2) hj,
        ctAdj_ctVarChild q j.1 ((G.mem_vnNeighbors _ _).mp j.2) hj⟩
  left_inv w := Subtype.ext (by
    dsimp only; split_ifs with hj
    · rcases (ctAdj_factor_iff q w.1).mp w.2 with hp | ⟨_, _, hjne, hwc⟩
      · exact hp.symm
      · exact absurd (by simpa [hwc, ctProjVar_ctVarChild] using hj) hjne
    · rcases (ctAdj_factor_iff q w.1).mp w.2 with hp | ⟨_, _, _, hwc⟩
      · exact absurd (congrArg ctProjVar hp) hj
      · simp_rw [hwc, ctProjVar_ctVarChild])
  right_inv j := Subtype.ext (by
    dsimp only; split_ifs with hj
    · exact hj.symm
    · exact ctProjVar_ctVarChild q j.1 ((G.mem_vnNeighbors _ _).mp j.2) hj)

private def ctFactorAdjEquiv {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    (v : CTVar G i₀ k) (q : CTFactor G i₀ k) (hadj : ctAdj v q) :
    {w : CTVar G i₀ k // ctAdj w q ∧ w ≠ v} ≃ (G.vnNeighbors q.factor).erase (ctProjVar v) where
  toFun w := ⟨ctProjVar w.1, Finset.mem_erase.mpr
    ⟨fun heq ↦ w.2.2 (congrArg Subtype.val ((ctFactorNeighborsEquiv q).injective
      (Subtype.ext heq : ctFactorNeighborsEquiv q ⟨w.1, w.2.1⟩ =
        ctFactorNeighborsEquiv q ⟨v, hadj⟩))),
      (G.mem_vnNeighbors _ _).mpr (ctAdj_factor_proj w.2.1)⟩⟩
  invFun j :=
    let hj := Finset.mem_erase.mp j.2; let w := (ctFactorNeighborsEquiv q).symm ⟨j.1, hj.2⟩
    ⟨w.1, w.2, fun heq ↦ hj.1 (by
      have h' := congrArg Subtype.val ((ctFactorNeighborsEquiv q).apply_symm_apply ⟨j.1, hj.2⟩)
      change ctProjVar w.1 = j.1 at h'; rw [← h', heq])⟩
  left_inv w := Subtype.ext (by
    simpa [ctFactorNeighborsEquiv] using
      congrArg Subtype.val ((ctFactorNeighborsEquiv q).symm_apply_apply ⟨w.1, w.2.1⟩))
  right_inv j := Subtype.ext (by
    simpa [ctFactorNeighborsEquiv] using congrArg Subtype.val
      ((ctFactorNeighborsEquiv q).apply_symm_apply ⟨j.1, (Finset.mem_erase.mp j.2).2⟩))

private def IsRealMsgPair (f : ZMod 2 → WithTop ℝ) (d : ℝ) : Prop :=
  ∃ m0 m1 : ℝ, f 0 = ↑m0 ∧ f 1 = ↑m1 ∧ m1 - m0 = 2 * d

private lemma factorToVarMsg_diff_step {G : TannerGraph V F} (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMSFixedPoint G s h u)
    (i₀ : V) (k : ℕ) (v : CTVar G i₀ k) (q : CTFactor G i₀ k) (hadj : ctAdj v q)
    (hmsg : ∀ w : CTVar G i₀ k, ctAdj w q → w ≠ v →
      IsRealMsgPair ((computationTreeFG G s u i₀ k).varToFactorMsg w q)
        (h (ctProjVar w) q.factor)) :
    IsRealMsgPair ((computationTreeFG G s u i₀ k).factorToVarMsg q v)
      (u q.factor (ctProjVar v)) := by
  let FG := computationTreeFG G s u i₀ k
  let S := (G.vnNeighbors q.factor).erase (ctProjVar v)
  let eJ : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v} ≃ S := ctFactorAdjEquiv v q hadj
  choose r0 r1 hr0 hr1 hrdiff using (fun w : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v} ↦
    show IsRealMsgPair (FG.varToFactorMsg w.1 q) (h (ctProjVar w.1) q.factor) from
      hmsg w.1 w.2.1 w.2.2)
  have hJ_ne : S.Nonempty := Finset.card_pos.mp (by
    have hmem : ctProjVar v ∈ G.vnNeighbors q.factor :=
      (G.mem_vnNeighbors _ _).mpr (ctAdj_factor_proj hadj)
    have hc := hcheck q.factor
    rw [TannerGraph.checkDegree_def, ← Finset.card_erase_add_one hmem] at hc; dsimp only [S]; omega)
  let m0f : V → ℝ := fun j ↦ if hj : j ∈ S then r0 (eJ.symm ⟨j, hj⟩) else 0
  let m1f : V → ℝ := fun j ↦ if hj : j ∈ S then r1 (eJ.symm ⟨j, hj⟩) else 0
  obtain ⟨res0, res1, hres0, hres1, hres_diff⟩ := factorMinSumStep_exact S hJ_ne m0f m1f
    (fun j ↦ h j q.factor) fun j hj ↦ by
      simp only [m0f, m1f, hj, ↓reduceDIte]
      have hpt : ctProjVar (eJ.symm ⟨j, hj⟩).1 = j :=
        congrArg Subtype.val (eJ.apply_symm_apply ⟨j, hj⟩)
      rw [hrdiff (eJ.symm ⟨j, hj⟩), hpt]
  have hterm_eq : ∀ (z : ZMod 2) (y : ∀ w : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v}, ZMod 2)
      (y' : S → ZMod 2), (∀ w, y w = y' (eJ w)) →
      FG.factor q (FG.extendAdjConfig v z q y) +
        ∑ w : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v}, FG.varToFactorMsg w.1 q (y w) =
      (if z + ∑ j : S, y' j = 0 then (0 : WithTop ℝ) else ⊤) +
        ∑ j : S, ((if y' j = 0 then m0f j.1 else m1f j.1 : ℝ) : WithTop ℝ) := fun z y y' hy ↦ by
    have hsum_y : ∑ w : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v}, FG.extendAdjConfig v z q y w.1 =
        ∑ j : S, y' j := Fintype.sum_equiv eJ _ y' fun w ↦ by
      rw [DiscreteFactorGraph.extendAdjConfig_of_adj_ne _ _ _ _ _ w.2.1 w.2.2, hy w]
    have hpar_eq : (∑ w ∈ Finset.univ.filter (fun w ↦ ctAdj w q),
        FG.extendAdjConfig v z q y w) = z + ∑ j : S, y' j := by
      rw [← Finset.add_sum_erase (Finset.univ.filter (fun w ↦ ctAdj w q)) _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩),
        DiscreteFactorGraph.extendAdjConfig_self, ← hsum_y]
      congr 1; exact Finset.sum_bij (fun w hw ↦
          ⟨w, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2, (Finset.mem_erase.mp hw).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h' ↦ by cases h'; rfl)
        (fun b _ ↦ ⟨b.1, Finset.mem_erase.mpr ⟨b.2.2, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, b.2.1⟩⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hmsg_eq : (∑ w : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v}, FG.varToFactorMsg w.1 q (y w)) =
        ∑ j : S, ((if y' j = 0 then m0f j.1 else m1f j.1 : ℝ) : WithTop ℝ) :=
      Fintype.sum_equiv eJ _ _ fun w ↦ by
        simp only [m0f, m1f, (eJ w).2, ↓reduceDIte]; rw [hy w]
        rcases zmod2_cases (y' (eJ w)) with h' | h' <;> [simp [h', hr0 w]; simp [h', hr1 w]]
    rw [computationTreeFG_factor, hpar_eq, hmsg_eq]
  have htrans : ∀ z : ZMod 2, Finset.univ.inf' Finset.univ_nonempty (fun y ↦
        FG.factor q (FG.extendAdjConfig v z q y) +
        ∑ w : {w : CTVar G i₀ k // FG.adj w q ∧ w ≠ v}, FG.varToFactorMsg w.1 q (y w)) =
      Finset.univ.inf' Finset.univ_nonempty (fun y : S → ZMod 2 ↦
        (if z + ∑ j : S, y j = 0 then (0 : WithTop ℝ) else ⊤) +
        ∑ j : S, ((if y j = 0 then m0f j.1 else m1f j.1 : ℝ) : WithTop ℝ)) := fun z ↦
    le_antisymm
      (Finset.le_inf' Finset.univ_nonempty _ fun y' _ ↦ Finset.inf'_le_of_le _
        (Finset.mem_univ (fun w ↦ y' (eJ w)))
        (by rw [hterm_eq z (fun w ↦ y' (eJ w)) y' (fun _ ↦ rfl)]))
      (Finset.le_inf' Finset.univ_nonempty _ fun y _ ↦ Finset.inf'_le_of_le _
        (Finset.mem_univ (fun j ↦ y (eJ.symm j)))
        (by rw [hterm_eq z y (fun j ↦ y (eJ.symm j)) (fun w ↦ by simp)]))
  have hrec := fun z ↦ FG.factorToVarMsg_eq (isTree_computationTreeFG G s u i₀ k).isAcyclic hadj z
  exact ⟨res0, res1, by rw [hrec 0, htrans 0, hres0], by rw [hrec 1, htrans 1, hres1],
    by rw [hres_diff, ← ((isMSFixedPoint_def G s h u).mp hfp).2 q.factor (ctProjVar v)
      (ctAdj_factor_proj hadj) hJ_ne]⟩

private lemma sum_ctAdj_factor_eq {G : TannerGraph V F} {i₀ : V} {k : ℕ}
    {v : CTVar G i₀ k} (hv : v.depth.1 < k) (g : F → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : CTFactor G i₀ k ↦ ctAdj v q), g q.factor =
      ∑ a ∈ G.checkNeighbors (ctProjVar v), g a :=
  Finset.sum_bij (fun q _ ↦ q.factor)
    (fun _ hq ↦ (G.mem_checkNeighbors _ _).mpr (ctAdj_factor_proj (Finset.mem_filter.mp hq).2))
    (fun _ h₁ _ h₂ hf ↦ ctFactor_adj_eq_or_child_inj hv
      (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hf)
    (fun _ hb ↦ let ⟨q, hqa, hqf⟩ := ctAdj_exists_factor hv hb
      ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqa⟩, hqf⟩) (fun _ _ ↦ rfl)

private lemma varRealMsg_of_adjFinset {G : TannerGraph V F} (s : V → ℝ) (u : F → V → ℝ) (i₀ : V)
    (k : ℕ) (v : CTVar G i₀ k) (N : Finset (CTFactor G i₀ k)) (f : ZMod 2 → WithTop ℝ)
    (hf : ∀ z : ZMod 2, f z = (computationTreeFG G s u i₀ k).unary v z +
      ∑ q ∈ N, (computationTreeFG G s u i₀ k).factorToVarMsg q v z)
    (hN : ∀ q ∈ N, IsRealMsgPair ((computationTreeFG G s u i₀ k).factorToVarMsg q v)
      (u q.factor (ctProjVar v)))
    {d : ℝ} (hd : ctMissingCheckSum G u i₀ k v + ∑ q ∈ N, u q.factor (ctProjVar v) = d) :
    IsRealMsgPair f (s (ctProjVar v) + d) := by
  classical
  let FG := computationTreeFG G s u i₀ k
  choose r0 r1 hr0 hr1 hrdiff using (fun q hq ↦ hN q hq :
    ∀ q ∈ N, IsRealMsgPair (FG.factorToVarMsg q v) (u q.factor (ctProjVar v)))
  let miss := ctMissingCheckSum G u i₀ k v
  have hcoe : ∀ (z : ZMod 2) (r : ∀ q ∈ N, ℝ), (∀ q hq, FG.factorToVarMsg q v z = ↑(r q hq)) →
      f z = ↑(-(s (ctProjVar v) + miss) * spinOfBit z + ∑ q ∈ N.attach, r q.1 q.2) := by
    intro z r hr; rw [hf z, computationTreeFG_unary, ← Finset.sum_attach (s := N)]
    simp only [miss, WithTop.coe_add, WithTop.coe_sum]
    rw [Finset.sum_congr rfl fun q _ ↦ hr q.1 q.2]
  refine ⟨_, _, hcoe 0 r0 hr0, hcoe 1 r1 hr1, ?_⟩
  have h1 : (-(s (ctProjVar v) + miss) * spinOfBit 1 + ∑ q ∈ N.attach, r1 q.1 q.2) -
      (-(s (ctProjVar v) + miss) * spinOfBit 0 + ∑ q ∈ N.attach, r0 q.1 q.2) =
      2 * s (ctProjVar v) + 2 * (miss + ∑ q ∈ N.attach, (r1 q.1 q.2 - r0 q.1 q.2) / 2) := by
    simp only [spinOfBit_zero, spinOfBit_one, mul_one, mul_neg]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun q _ ↦
      show r1 q.1 q.2 - r0 q.1 q.2 = 2 * ((r1 q.1 q.2 - r0 q.1 q.2) / 2) by ring,
      ← Finset.mul_sum]; ring
  rw [h1, Finset.sum_congr rfl (fun q _ ↦
      show (r1 q.1 q.2 - r0 q.1 q.2) / 2 = u q.1.factor (ctProjVar v) by
        rw [hrdiff q.1 q.2]; ring),
    Finset.sum_attach (s := N) (f := fun q ↦ u q.factor (ctProjVar v)), hd]; ring

private lemma varToFactorMsg_diff_step {G : TannerGraph V F} {s : V → ℝ} {h : V → F → ℝ}
    {u : F → V → ℝ} (hfp : IsMSFixedPoint G s h u) (i₀ : V) (k : ℕ)
    (v : CTVar G i₀ k) (q : CTFactor G i₀ k) (hadj : ctAdj v q)
    (hN_msg : ∀ q' : CTFactor G i₀ k, ctAdj v q' → q' ≠ q →
      IsRealMsgPair ((computationTreeFG G s u i₀ k).factorToVarMsg q' v)
        (u q'.factor (ctProjVar v))) :
    IsRealMsgPair ((computationTreeFG G s u i₀ k).varToFactorMsg v q)
      (h (ctProjVar v) q.factor) := by
  let FG := computationTreeFG G s u i₀ k
  let N := Finset.univ.filter (fun q' : CTFactor G i₀ k ↦ FG.adj v q' ∧ q' ≠ q)
  have hd : ctMissingCheckSum G u i₀ k v + ∑ q' ∈ N, u q'.factor (ctProjVar v) =
      ∑ b ∈ (G.checkNeighbors (ctProjVar v)).erase q.factor, u b (ctProjVar v) := by
    by_cases hlt : v.depth.1 < k
    · have hN_eq : N = (Finset.univ.filter (fun q' : CTFactor G i₀ k ↦ ctAdj v q')).erase q := by
        ext q'; simp [N, FG, computationTreeFG_adj_iff, and_comm]
      have h1 := Finset.sum_erase_add _ (fun q' : CTFactor G i₀ k ↦ u q'.factor (ctProjVar v))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
      have h2 := Finset.sum_erase_add _ (fun b ↦ u b (ctProjVar v))
        ((G.mem_checkNeighbors _ _).mpr (ctAdj_factor_proj hadj))
      dsimp only [ctProjFactor] at h2
      rw [show ctMissingCheckSum G u i₀ k v = 0 by simp [ctMissingCheckSum, hlt], zero_add, hN_eq]
      rw [sum_ctAdj_factor_eq hlt (fun a ↦ u a (ctProjVar v))] at h1; linarith
    · have hpar : ctVarParent? v = some q := (ctAdj_def v q).mp hadj |>.resolve_left fun hp ↦ by
        have hqd := q.depth.2; change q.depth.1 < k at hqd
        have hvd : v.depth.1 = q.depth.1 := by rw [← hp]; rfl
        omega
      have hN_emp : N = ∅ := by
        ext q'; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hadj' hne'
        have hp' := (ctAdj_def v q').mp hadj' |>.resolve_right
          fun hp ↦ hne' (Option.some.inj (hp.symm.trans hpar))
        have hqd := q'.depth.2; change q'.depth.1 < k at hqd
        have hvd : v.depth.1 = q'.depth.1 := by rw [← hp']; rfl
        omega
      rw [hN_emp, Finset.sum_empty, add_zero]; simp [ctMissingCheckSum, hlt, hpar, ctProjFactor]
  rw [((isMSFixedPoint_def G s h u).mp hfp).1 (ctProjVar v) q.factor (ctAdj_factor_proj hadj)]
  exact varRealMsg_of_adjFinset s u i₀ k v N (FG.varToFactorMsg v q)
    (fun z ↦ FG.varToFactorMsg_eq (isTree_computationTreeFG G s u i₀ k).isAcyclic hadj z)
    (fun q' hq' ↦ let hm := Finset.mem_filter.mp hq'; hN_msg q' hm.2.1 hm.2.2) hd

private lemma varToFactorMsg_diff_up {G : TannerGraph V F} (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMSFixedPoint G s h u)
    (i₀ : V) (k d : ℕ) :
    (∀ (v : CTVar G i₀ k) (q : CTFactor G i₀ k), k - v.depth.1 = d → ctVarParent? v = some q →
      IsRealMsgPair ((computationTreeFG G s u i₀ k).varToFactorMsg v q)
        (h (ctProjVar v) q.factor)) ∧
    (∀ (q : CTFactor G i₀ k), k - 1 - q.depth.1 = d →
      IsRealMsgPair ((computationTreeFG G s u i₀ k).factorToVarMsg q (ctFactorParent q))
        (u q.factor (ctProjVar (ctFactorParent q)))) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hv : ∀ (v : CTVar G i₀ k) (q : CTFactor G i₀ k), k - v.depth.1 = d →
        ctVarParent? v = some q → IsRealMsgPair ((computationTreeFG G s u i₀ k).varToFactorMsg v q)
          (h (ctProjVar v) q.factor) := fun v q hdv hpar ↦
      varToFactorMsg_diff_step hfp i₀ k v q ((ctAdj_def v q).mpr (Or.inr hpar)) fun q' ha hne ↦ by
        have hp' := (ctAdj_def v q').mp ha |>.resolve_right
          fun hp ↦ hne (Option.some.inj (hp.symm.trans hpar))
        have hqd' : q'.depth.1 = v.depth.1 := by rw [← hp']; rfl
        have hlt_k : q'.depth.1 < k := q'.depth.2
        subst hp'; exact (ih (k - 1 - q'.depth.1) (by omega)).2 q' rfl
    refine ⟨hv, fun q hdq ↦ factorToVarMsg_diff_step hcheck hfp i₀ k (ctFactorParent q) q
      ((ctAdj_def _ _).mpr (Or.inl rfl)) fun w ha hne ↦ ?_⟩
    have hpar := (ctAdj_def w q).mp ha |>.resolve_left (fun hp ↦ hne hp.symm)
    obtain ⟨_, _⟩ := ctVarParent_depth_lt_of_eq_some hpar
    by_cases heq_d : k - w.depth.1 = d
    · exact hv w q heq_d hpar
    · exact (ih (k - w.depth.1) (by omega)).1 w q rfl hpar

private lemma varToFactorMsg_diff_down {G : TannerGraph V F} (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMSFixedPoint G s h u)
    (i₀ : V) (k d : ℕ) :
    (∀ (v : CTVar G i₀ k) (q : CTFactor G i₀ k), v.depth.1 = d → ctFactorParent q = v →
      IsRealMsgPair ((computationTreeFG G s u i₀ k).varToFactorMsg v q)
        (h (ctProjVar v) q.factor)) ∧
    (∀ (v : CTVar G i₀ k) (q : CTFactor G i₀ k), v.depth.1 = d + 1 → ctVarParent? v = some q →
      IsRealMsgPair ((computationTreeFG G s u i₀ k).factorToVarMsg q v)
        (u q.factor (ctProjVar v))) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    have hv : ∀ (v : CTVar G i₀ k) (q : CTFactor G i₀ k), v.depth.1 = d → ctFactorParent q = v →
        IsRealMsgPair ((computationTreeFG G s u i₀ k).varToFactorMsg v q)
          (h (ctProjVar v) q.factor) := fun v q hvd hpar ↦
      varToFactorMsg_diff_step hfp i₀ k v q ((ctAdj_def v q).mpr (Or.inl hpar)) fun q' ha _ ↦ by
        rcases (ctAdj_def v q').mp ha with hp' | hpar'
        · subst hp'; exact (varToFactorMsg_diff_up hcheck hfp i₀ k (k - 1 - q'.depth.1)).2 q' rfl
        · obtain ⟨_, _⟩ := ctVarParent_depth_lt_of_eq_some hpar'
          exact (ih q'.depth.1 (by omega)).2 v q' (by omega) hpar'
    refine ⟨hv, fun v q hvd hpar ↦ ?_⟩
    obtain ⟨_, _⟩ := ctVarParent_depth_lt_of_eq_some hpar
    refine factorToVarMsg_diff_step hcheck hfp i₀ k v q ((ctAdj_def v q).mpr (Or.inr hpar))
      fun w ha _ ↦ ?_
    rcases (ctAdj_def w q).mp ha with hp | hpar_w
    · exact hv w q (by rw [← hp]; change q.depth.1 = d; omega) hp
    · exact (varToFactorMsg_diff_up hcheck hfp i₀ k (k - w.depth.1)).1 w q rfl hpar_w

private lemma minSumBelief_computationTreeFG_diff {G : TannerGraph V F}
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a) {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (i₀ : V) (k : ℕ) (v : CTVar G i₀ k) :
    IsRealMsgPair ((computationTreeFG G s u i₀ k).minSumBelief v)
      (msBelief G s u (ctProjVar v)) := by
  let FG := computationTreeFG G s u i₀ k
  let N := Finset.univ.filter (fun q : CTFactor G i₀ k ↦ FG.adj v q)
  have hd : ctMissingCheckSum G u i₀ k v + ∑ q ∈ N, u q.factor (ctProjVar v) =
      ∑ a ∈ G.checkNeighbors (ctProjVar v), u a (ctProjVar v) := by
    by_cases hlt : v.depth.1 < k
    · rw [show ctMissingCheckSum G u i₀ k v = 0 by simp [ctMissingCheckSum, hlt], zero_add]
      exact sum_ctAdj_factor_eq hlt (fun a ↦ u a (ctProjVar v))
    · cases hpar : ctVarParent? v with
      | none =>
        have hN_emp : N = ∅ := by
          ext q; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; intro hadj
          rcases (ctAdj_def v q).mp hadj with rfl | hpar'
          · have hq := q.depth.2; change q.depth.1 < k at hq; dsimp [ctFactorParent] at hlt; omega
          · rw [hpar'] at hpar; cases hpar
        rw [hN_emp, Finset.sum_empty, add_zero]; simp [ctMissingCheckSum, hlt, hpar]
      | some q₀ =>
        have hN_eq : N = {q₀} := by
          ext q; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          refine ⟨fun hadj ↦ ?_, by rintro rfl; exact (ctAdj_def v q).mpr (Or.inr hpar)⟩
          rcases (ctAdj_def v q).mp hadj with rfl | hpar'
          · have hq := q.depth.2; change q.depth.1 < k at hq; dsimp [ctFactorParent] at hlt; omega
          · exact Option.some.inj (hpar'.symm.trans hpar)
        have hq₀ : q₀.factor ∈ G.checkNeighbors (ctProjVar v) :=
          (G.mem_checkNeighbors _ _).mpr (ctAdj_factor_proj ((ctAdj_def v q₀).mpr (Or.inr hpar)))
        rw [hN_eq, Finset.sum_singleton, show ctMissingCheckSum G u i₀ k v =
          ∑ a ∈ (G.checkNeighbors (ctProjVar v)).erase q₀.factor, u a (ctProjVar v) by
            simp [ctMissingCheckSum, hlt, hpar, ctProjFactor], Finset.sum_erase_add _ _ hq₀]
  rw [msBelief_apply]
  refine varRealMsg_of_adjFinset s u i₀ k v N (FG.minSumBelief v)
    (fun z ↦ FG.minSumBelief_def v z) (fun q hq ↦ ?_) hd
  rw [Finset.mem_filter] at hq; rcases (ctAdj_def v q).mp hq.2 with hp | hpar
  · subst hp; exact (varToFactorMsg_diff_up hcheck hfp i₀ k (k - 1 - q.depth.1)).2 q rfl
  · obtain ⟨_, _⟩ := ctVarParent_depth_lt_of_eq_some hpar
    exact (varToFactorMsg_diff_down hcheck hfp i₀ k q.depth.1).2 v q (by omega) hpar

/-- Under non-vanishing beliefs (`∀ i, msBelief G s u i ≠ 0`) and `∀ a, 2 ≤ G.checkDegree a`, the
replicated Max-Sum decision `fun v ↦ msDecision G s u (ctProjVar v)` is the unique global minimizer
of `(computationTreeFG G s u i₀ k).energy`. -/
theorem computationTreeFG_unique_min {G : TannerGraph V F} (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMSFixedPoint G s h u)
    (hbel : ∀ i : V, msBelief G s u i ≠ 0) (i₀ : V) (k : ℕ) :
    (∀ x : CTVar G i₀ k → ZMod 2,
      (computationTreeFG G s u i₀ k).energy (fun v ↦ msDecision G s u (ctProjVar v)) ≤
        (computationTreeFG G s u i₀ k).energy x) ∧
    (∀ x : CTVar G i₀ k → ZMod 2,
      (computationTreeFG G s u i₀ k).energy x =
        (computationTreeFG G s u i₀ k).energy (fun v ↦ msDecision G s u (ctProjVar v)) →
      x = fun v ↦ msDecision G s u (ctProjVar v)) := by
  classical
  have hTree := isTree_computationTreeFG G s u i₀ k
  let FG := computationTreeFG G s u i₀ k
  let gLift : CTVar G i₀ k → ZMod 2 := fun v ↦ msDecision G s u (ctProjVar v)
  have hmin_lt : ∀ v : CTVar G i₀ k, ∀ z : ZMod 2, z ≠ gLift v →
      FG.minMarginal v (gLift v) < FG.minMarginal v z := fun v z hz ↦ by
    rw [← FG.minSumBelief_eq_minMarginal hTree v (gLift v),
      ← FG.minSumBelief_eq_minMarginal hTree v z]
    obtain ⟨b0, b1, hb0, hb1, hdiff⟩ := minSumBelief_computationTreeFG_diff hcheck hfp i₀ k v
    have hval : ∀ y : ZMod 2, FG.minSumBelief v y =
        ↑((b0 + b1) / 2 - msBelief G s u (ctProjVar v) * spinOfBit y) := fun y ↦ by
      dsimp only [FG]; rcases zmod2_cases y with rfl | rfl
      · rw [hb0, spinOfBit_zero, mul_one]; exact congrArg WithTop.some (by linarith)
      · rw [hb1, spinOfBit_one, mul_neg, mul_one]; exact congrArg WithTop.some (by linarith)
    rw [hval (gLift v), hval z, WithTop.coe_lt_coe, zmod2_ne_iff_eq_add_one.mp hz, spinOfBit_add,
      spinOfBit_one]
    have hpos : 0 < msBelief G s u (ctProjVar v) * spinOfBit (gLift v) := by
      rw [msBelief_mul_spinOfBit_msDecision (hbel (ctProjVar v))]
      exact abs_pos.mpr (hbel (ctProjVar v))
    linarith
  obtain ⟨xOpt, hxOpt⟩ := FG.exists_eq_minEnergy
  have hxOpt_eq : xOpt = gLift := by
    ext v; by_contra hne
    exact absurd (lt_of_le_of_lt (FG.minEnergy_le_minMarginal v (gLift v))
      (lt_of_lt_of_le (hmin_lt v (xOpt v) hne) (hxOpt ▸ FG.minMarginal_le_energy v xOpt)))
      (lt_irrefl _)
  subst hxOpt_eq; refine ⟨fun x ↦ hxOpt ▸ FG.minEnergy_le_energy x, fun x hx ↦ ?_⟩
  ext v; by_contra hne
  have hle₂ := FG.minEnergy_le_minMarginal v (gLift v); rw [hxOpt, ← hx] at hle₂
  exact absurd (lt_of_le_of_lt hle₂ (lt_of_lt_of_le (hmin_lt v (x v) hne)
    (FG.minMarginal_le_energy v x))) (lt_irrefl _)

end

end TreeMessages

/-! ### 4. Cycle-Code Augmenting Path Proof (`vnDegree ≤ 2`) -/

section Deg2Augmenting

variable {V F : Type*} [Fintype V] [Fintype F]

private lemma even_card_of_involution {α : Type*} [Fintype α] (σ : α → α)
    (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) : Even (Fintype.card α) := by
  classical
  let e := Fintype.equivFin α; let p : α → Prop := fun x ↦ (e x).1 < (e (σ x)).1
  have hAB : (Finset.univ.filter p).card = (Finset.univ.filter fun x ↦ ¬ p x).card :=
    Finset.card_bij (fun x _ ↦ σ x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by have := (Finset.mem_filter.mp hx).2; dsimp [p] at *; rw [hinv]; omega⟩)
      (fun x _ y _ hxy ↦ by simpa [hinv] using congrArg σ hxy)
      (fun y hy ↦ by
        have hyn := (Finset.mem_filter.mp hy).2; dsimp [p] at hyn ⊢
        have hyne : (e (σ y)).1 ≠ (e y).1 := fun h ↦ hne y (e.injective (Fin.ext h))
        exact ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; omega⟩, hinv y⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (p := p)
  rw [Finset.card_univ] at hsum; exact ⟨(Finset.univ.filter p).card, by omega⟩

private lemma even_card_filter_of_sum_zmod2 {ι : Type*} (s : Finset ι)
    (p : ι → Prop) [DecidablePred p] (h : (∑ x ∈ s, if p x then (1 : ZMod 2) else 0) = 0) :
    Even (s.filter p).card := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact Nat.even_iff.mpr (by simpa [ZMod.val_natCast] using congrArg ZMod.val h)

private lemma exists_involution_of_even_card {α : Type*} [Fintype α]
    (h : Even (Fintype.card α)) : ∃ σ : α → α, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) := by
  obtain ⟨m, hm⟩ := h; let e := Fintype.equivFinOfCardEq hm
  let sw : Fin (m + m) → Fin (m + m) := fun i ↦
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  refine ⟨fun x ↦ e.symm (sw (e x)), fun x ↦ ?_, fun x hxeq ↦ ?_⟩
  · have hsw : sw (sw (e x)) = e x := Fin.ext (by dsimp [sw]; split_ifs <;> omega)
    simp [hsw]
  · have hval := congrArg Fin.val (by simpa using congrArg e hxeq : sw (e x) = e x)
    dsimp [sw] at hval; split_ifs at hval <;> omega

private lemma computationTreeFG_energy_eq_coe [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ)
    {x : CTVar G i₀ k → ZMod 2}
    (hx : ∀ q : CTFactor G i₀ k, ∑ v ∈ Finset.univ.filter (fun v ↦ ctAdj v q), x v = 0) :
    (computationTreeFG G s u i₀ k).energy x =
      ((∑ v : CTVar G i₀ k, -(s (ctProjVar v) + ctMissingCheckSum G u i₀ k v) *
        spinOfBit (x v) : ℝ) : WithTop ℝ) := by
  rw [DiscreteFactorGraph.energy_def]
  have hf : ∑ q : CTFactor G i₀ k, (computationTreeFG G s u i₀ k).factor q x = 0 :=
    Finset.sum_eq_zero fun q _ ↦ by simp [computationTreeFG_factor, hx q]
  simp_rw [computationTreeFG_unary]; rw [hf, add_zero, ← WithTop.coe_sum]

private lemma computationTreeFG_energy_lt_top_iff [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (s : V → ℝ) (u : F → V → ℝ) (i₀ : V) (k : ℕ)
    (x : CTVar G i₀ k → ZMod 2) :
    (computationTreeFG G s u i₀ k).energy x < ⊤ ↔
      ∀ q : CTFactor G i₀ k, ∑ v ∈ Finset.univ.filter (fun v ↦ ctAdj v q), x v = 0 := by
  refine ⟨fun hlt q ↦ ?_, fun hx ↦ by rw [computationTreeFG_energy_eq_coe s u i₀ k hx]; simp⟩
  by_contra hne
  have hfac : (computationTreeFG G s u i₀ k).factor q x = ⊤ := by
    simp [computationTreeFG_factor, hne]
  have hsum : ∑ q' : CTFactor G i₀ k, (computationTreeFG G s u i₀ k).factor q' x = ⊤ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q), hfac, WithTop.top_add]
  exact ne_of_lt hlt (by rw [DiscreteFactorGraph.energy_def, hsum, WithTop.add_top])

/-- Any non-vanishing Max-Sum fixed-point decision `msDecision G s u` is a valid codeword in
`G.toBinaryMatrix.checkedBy` whenever every check has degree at least `2`. -/
theorem msDecision_mem_checkedBy [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (hbel : ∀ i : V, msBelief G s u i ≠ 0) :
    msDecision G s u ∈ G.toBinaryMatrix.checkedBy := by
  rw [G.mem_checkedBy_toBinaryMatrix_iff]; intro a
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp
    (show 0 < (G.vnNeighbors a).card by have := hcheck a; rw [G.checkDegree_def] at this; omega)
  let gLift : CTVar G i₀ 1 → ZMod 2 := fun v ↦ msDecision G s u (ctProjVar v)
  have hg_lt := lt_of_le_of_lt ((computationTreeFG_unique_min hcheck hfp hbel i₀ 1).1 0)
    ((computationTreeFG_energy_lt_top_iff s u i₀ 1 0).mpr fun _ ↦ by simp)
  let q := ctVarFactorChild (ctRoot G i₀ 1) (by simp [ctRoot]) a
    ((G.mem_vnNeighbors _ _).mp hi₀) (fun q' hq ↦ by simp [ctVarParent?, ctRoot] at hq)
  have hsum := (computationTreeFG_energy_lt_top_iff s u i₀ 1 gLift).mp hg_lt q
  have hbij : ∑ w ∈ Finset.univ.filter (fun w ↦ ctAdj w q), gLift w =
      ∑ j ∈ G.vnNeighbors a, msDecision G s u j :=
    Finset.sum_bij (fun w _ ↦ ctProjVar w)
      (fun w hw ↦ (G.mem_vnNeighbors _ _).mpr (ctAdj_factor_proj (Finset.mem_filter.mp hw).2))
      (fun w₁ hw₁ w₂ hw₂ heq ↦ congrArg Subtype.val ((ctFactorNeighborsEquiv q).injective
        (Subtype.ext heq : ctFactorNeighborsEquiv q ⟨w₁, (Finset.mem_filter.mp hw₁).2⟩ =
          ctFactorNeighborsEquiv q ⟨w₂, (Finset.mem_filter.mp hw₂).2⟩)))
      (fun j hj ↦ let w := (ctFactorNeighborsEquiv q).symm ⟨j, hj⟩
        ⟨w.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2⟩,
          congrArg Subtype.val ((ctFactorNeighborsEquiv q).apply_symm_apply ⟨j, hj⟩)⟩)
      (fun _ _ ↦ rfl)
  rw [← hbij, hsum]

private structure FlipCtx (G : TannerGraph V F) where
  hvn : ∀ i : V, G.vnDegree i ≤ 2
  g : V → ZMod 2
  xStar : V → ZMod 2
  hg : g ∈ G.toBinaryMatrix.checkedBy
  hx : xStar ∈ G.toBinaryMatrix.checkedBy

private abbrev FlipEdge {G : TannerGraph V F} (P : FlipCtx G) :=
  {e : V × F // G.adj e.1 e.2 ∧ P.g e.1 ≠ P.xStar e.1}

section Flip
variable {G : TannerGraph V F}

private noncomputable def flipSigma (P : FlipCtx G) (a : F) :
    {σ : ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i) →
        ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i) //
      (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x)} := by
  classical
  have hinv : ∃ σ : ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i) →
      ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i),
      (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) := by
    have hpt : ∀ b c : ZMod 2, (if b ≠ c then (1 : ZMod 2) else 0) = b + c := by decide
    have hsum : ∑ i ∈ G.vnNeighbors a, (if P.g i ≠ P.xStar i then (1 : ZMod 2) else 0) = 0 := by
      simp_rw [hpt, Finset.sum_add_distrib, (G.mem_checkedBy_toBinaryMatrix_iff _).mp P.hg a,
        (G.mem_checkedBy_toBinaryMatrix_iff _).mp P.hx a, add_zero]
    exact exists_involution_of_even_card (by
      rw [Fintype.card_coe]
      exact even_card_filter_of_sum_zmod2 (G.vnNeighbors a) (fun i ↦ P.g i ≠ P.xStar i) hsum)
  exact ⟨Classical.choose hinv, Classical.choose_spec hinv⟩

private noncomputable def flipTau1 {P : FlipCtx G} (e : FlipEdge P) : FlipEdge P :=
  let y := (flipSigma P e.1.2).1 ⟨e.1.1,
    Finset.mem_filter.mpr ⟨(G.mem_vnNeighbors _ _).mpr e.2.1, e.2.2⟩⟩
  have hy := Finset.mem_filter.mp y.2
  ⟨(y.1, e.1.2), (G.mem_vnNeighbors _ _).mp hy.1, hy.2⟩

private lemma flipTau1_snd {P : FlipCtx G} (e : FlipEdge P) : (flipTau1 e).1.2 = e.1.2 := rfl

private lemma flipTau1_invol {P : FlipCtx G} (e : FlipEdge P) : flipTau1 (flipTau1 e) = e :=
  Subtype.ext (Prod.ext (congrArg Subtype.val ((flipSigma P e.1.2).2.1 _)) rfl)

private lemma flipTau1_fst_ne {P : FlipCtx G} (e : FlipEdge P) : (flipTau1 e).1.1 ≠ e.1.1 :=
  fun heq ↦ (flipSigma P e.1.2).2.2 _ (Subtype.ext heq)

private lemma flipTau1_ne {P : FlipCtx G} (e : FlipEdge P) : flipTau1 e ≠ e := fun h ↦
  flipTau1_fst_ne e (congrArg (fun z ↦ z.1.1) h)

private noncomputable def flipTau2 {P : FlipCtx G} (e : FlipEdge P) : Option (FlipEdge P) := by
  classical
  exact if h : ((G.checkNeighbors e.1.1).erase e.1.2).Nonempty then
    let hb := Finset.mem_erase.mp (Classical.choose_spec h)
    some ⟨(e.1.1, Classical.choose h), (G.mem_checkNeighbors _ _).mp hb.2, e.2.2⟩
  else none

private lemma flipTau2_eq_some_iff {P : FlipCtx G} (e e' : FlipEdge P) :
    flipTau2 e = some e' ↔ e.1.1 = e'.1.1 ∧ e.1.2 ≠ e'.1.2 := by
  classical
  dsimp only [flipTau2]; split_ifs with hne
  · simp only [Option.some.injEq, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨hfst, hsnd⟩ ↦ ⟨hfst, hsnd ▸
        (Finset.mem_erase.mp (Classical.choose_spec hne)).1.symm⟩,
      fun ⟨hfst, hsnd⟩ ↦ ⟨hfst, Finset.card_le_one.mp (by
        have hmem : e.1.2 ∈ G.checkNeighbors e.1.1 := (G.mem_checkNeighbors _ _).mpr e.2.1
        have hd := P.hvn e.1.1; rw [G.vnDegree_def, ← Finset.card_erase_add_one hmem] at hd; omega)
        _ (Classical.choose_spec hne) _ (Finset.mem_erase.mpr
          ⟨hsnd.symm, (G.mem_checkNeighbors _ _).mpr (hfst ▸ e'.2.1)⟩)⟩⟩
  · refine ⟨fun h ↦ by simp at h, fun ⟨hfst, hsnd⟩ ↦ absurd ⟨e'.1.2, Finset.mem_erase.mpr
      ⟨hsnd.symm, (G.mem_checkNeighbors _ _).mpr (hfst ▸ e'.2.1)⟩⟩ hne⟩

private lemma flipTau2_symm {P : FlipCtx G} (e e' : FlipEdge P) :
    flipTau2 e = some e' ↔ flipTau2 e' = some e := by
  rw [flipTau2_eq_some_iff, flipTau2_eq_some_iff, eq_comm, ne_comm]

private noncomputable def flipNext {P : FlipCtx G} (e : FlipEdge P) : Option (FlipEdge P) :=
  flipTau2 (flipTau1 e)

private noncomputable def flipStep {P : FlipCtx G} : ℕ → FlipEdge P → Option (FlipEdge P)
  | 0, e => some e
  | t + 1, e => (flipStep t e).bind flipNext

private lemma flipStep_add {P : FlipCtx G} (a b : ℕ) (e : FlipEdge P) :
    flipStep (a + b) e = (flipStep a e).bind (flipStep b) := by
  induction b with
  | zero => cases flipStep a e <;> rfl
  | succ b ih => rw [← add_assoc, flipStep, ih, Option.bind_assoc]; rfl

private lemma flipStep_isSome_of_le {P : FlipCtx G} {s t : ℕ} (hst : s ≤ t) {e : FlipEdge P}
    (hsome : (flipStep t e).isSome) : (flipStep s e).isSome := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [flipStep_add] at hsome; cases h : flipStep s e <;> simp_all

private lemma flipNext_symm {P : FlipCtx G} (x y : FlipEdge P) :
    flipNext x = some y ↔ flipNext (flipTau1 y) = some (flipTau1 x) := by
  dsimp only [flipNext]; rw [flipTau1_invol, flipTau2_symm]

private lemma flipStep_symm {P : FlipCtx G} (t : ℕ) (x y : FlipEdge P) :
    flipStep t x = some y ↔ flipStep t (flipTau1 y) = some (flipTau1 x) := by
  induction t generalizing x y with
  | zero =>
    simp only [flipStep, Option.some.injEq]
    exact ⟨fun h ↦ by subst h; rfl,
      fun h ↦ by simpa [flipTau1_invol] using (congrArg flipTau1 h).symm⟩
  | succ t ih =>
    conv_lhs => rw [show t + 1 = 1 + t by omega, flipStep_add]
    rw [flipStep_add (a := t) (b := 1)]
    simp only [flipStep, Option.bind_some, Option.bind_eq_some_iff]
    exact ⟨fun ⟨w, hxw, hwy⟩ ↦ ⟨flipTau1 w, (ih w y).mp hwy, (flipNext_symm x w).mp hxw⟩,
      fun ⟨w', hyw', hw'x⟩ ↦ ⟨flipTau1 w',
        (flipNext_symm x _).mpr (by simpa [flipTau1_invol] using hw'x),
        (ih _ y).mpr (by simpa [flipTau1_invol] using hyw')⟩⟩

private lemma flipNext_inj {P : FlipCtx G} {x₁ x₂ y : FlipEdge P}
    (h₁ : flipNext x₁ = some y) (h₂ : flipNext x₂ = some y) : x₁ = x₂ := by
  dsimp only [flipNext] at h₁ h₂; rw [flipTau2_symm] at h₁ h₂
  simpa [flipTau1_invol] using congrArg flipTau1 (Option.some.inj (h₁.symm.trans h₂))

private lemma flipStep_inj {P : FlipCtx G} {t : ℕ} {x₁ x₂ y : FlipEdge P}
    (h₁ : flipStep t x₁ = some y) (h₂ : flipStep t x₂ = some y) : x₁ = x₂ := by
  induction t generalizing x₁ x₂ y with
  | zero => exact Option.some.inj (h₁.trans h₂.symm)
  | succ t ih =>
    simp only [flipStep, Option.bind_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨z₁, hz₁, hy₁⟩; rcases h₂ with ⟨z₂, hz₂, hy₂⟩
    exact ih hz₁ ((flipNext_inj hy₁ hy₂).symm ▸ hz₂)

private lemma flipStep_ne_tau1 {P : FlipCtx G} :
    ∀ (t : ℕ) (x y : FlipEdge P), flipStep t x = some y → flipTau1 y ≠ x
  | 0, x, y, h => by
    simp only [flipStep, Option.some.injEq] at h; subst h; exact flipTau1_ne x
  | 1, x, y, h => fun heq ↦ by
    simp only [flipStep, Option.bind_some, flipNext] at h
    have hsnd := ((flipTau2_eq_some_iff _ _).mp h).2
    have h1 := congrArg (fun z : FlipEdge P ↦ z.1.2) heq
    rw [flipTau1_snd] at hsnd h1; exact hsnd (h1.symm.trans (flipTau1_snd y).symm)
  | t + 2, x, y, h => fun heq ↦ by
    have hadd : flipStep (t + 2) x = ((flipNext x).bind (flipStep t)).bind flipNext := by
      rw [show t + 2 = (1 + t) + 1 by omega, flipStep_add, flipStep_add]; rfl
    rw [hadd] at h; simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨z, ⟨w, hxw, hwz⟩, hzy⟩; dsimp only [flipNext] at hzy
    have hy : y = flipTau1 x := by simpa [flipTau1_invol] using congrArg flipTau1 heq
    rw [flipTau2_symm, hy] at hzy
    exact flipStep_ne_tau1 t (flipTau1 z) z ((Option.some.inj (hxw.symm.trans hzy)) ▸ hwz) rfl

private lemma mem_checkedBy_flipEdgeSet [DecidableEq V] {P : FlipCtx G} (E : Finset (FlipEdge P))
    (h1 : ∀ e ∈ E, flipTau1 e ∈ E) (h2 : ∀ e ∈ E, ∀ e', flipTau2 e = some e' → e' ∈ E) :
    (fun v ↦ if v ∈ E.image (fun e ↦ e.1.1) then P.g v else P.xStar v) ∈
      G.toBinaryMatrix.checkedBy := by
  let VS := E.image (fun e : FlipEdge P ↦ e.1.1)
  have hne : ∀ v ∈ VS, P.g v ≠ P.xStar v := fun v hv ↦ by
    obtain ⟨e, _, hev⟩ := Finset.mem_image.mp hv; exact hev ▸ e.2.2
  have hmemE : ∀ e : FlipEdge P, e.1.1 ∈ VS → e ∈ E := fun e hv ↦ by
    obtain ⟨e₁, he₁, hfst⟩ := Finset.mem_image.mp hv
    by_cases hsnd : e₁.1.2 = e.1.2
    · exact (Subtype.ext (Prod.ext hfst hsnd) : e₁ = e) ▸ he₁
    · exact h2 e₁ he₁ e ((flipTau2_eq_some_iff e₁ e).mpr ⟨hfst, hsnd⟩)
  rw [G.mem_checkedBy_toBinaryMatrix_iff]; intro a
  have hpt : ∀ v : V, (if v ∈ VS then P.g v else P.xStar v) =
      P.xStar v + if v ∈ VS then (1 : ZMod 2) else 0 := fun v ↦ by
    by_cases hv : v ∈ VS
    · simp only [hv, ↓reduceIte]; exact zmod2_ne_iff_eq_add_one.mp (hne v hv)
    · simp only [hv, ↓reduceIte, add_zero]
  change ∑ v ∈ G.vnNeighbors a, (if v ∈ VS then P.g v else P.xStar v) = 0
  simp_rw [hpt, Finset.sum_add_distrib, (G.mem_checkedBy_toBinaryMatrix_iff _).mp P.hx a, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  classical
  let Sa := (G.vnNeighbors a).filter (· ∈ VS)
  let Ca := E.filter (fun e ↦ e.1.2 = a)
  have hcard : Sa.card = Ca.card := Finset.card_bij
    (fun v hv ↦ ⟨(v, a), (G.mem_vnNeighbors _ _).mp (Finset.mem_filter.mp hv).1,
      hne v (Finset.mem_filter.mp hv).2⟩)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨hmemE _ (Finset.mem_filter.mp hv).2, rfl⟩)
    (fun _ _ _ _ heq ↦ congrArg (fun z : FlipEdge P ↦ z.1.1) heq)
    (fun e he ↦ let hm := Finset.mem_filter.mp he
      ⟨e.1.1, Finset.mem_filter.mpr ⟨(G.mem_vnNeighbors _ _).mpr (hm.2 ▸ e.2.1),
        Finset.mem_image.mpr ⟨e, hm.1, rfl⟩⟩, Subtype.ext (Prod.ext rfl hm.2.symm)⟩)
  obtain ⟨m, hm⟩ := even_card_of_involution (fun e : ↥Ca ↦ ⟨flipTau1 e.1,
    Finset.mem_filter.mpr ⟨h1 e.1 (Finset.mem_filter.mp e.2).1,
      by rw [flipTau1_snd, (Finset.mem_filter.mp e.2).2]⟩⟩)
    (fun e ↦ Subtype.ext (flipTau1_invol e.1))
    (fun e heq ↦ flipTau1_ne e.1 (congrArg Subtype.val heq))
  rw [Fintype.card_coe] at hm; rw [hcard, hm, Nat.cast_add, ← two_mul,
    show (2 : ZMod 2) = 0 by decide, zero_mul]

end Flip

end Deg2Augmenting

end Papers.arxiv_2207_00504

