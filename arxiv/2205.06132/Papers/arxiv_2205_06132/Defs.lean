module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleni Batziou, Martin Bichler, Maximilian
   Fichtl, "Assignment Markets with Budget Constraints", arXiv:2205.06132,
   https://arxiv.org/abs/2205.06132. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Assignment Markets with Budget Constraints: Core Definitions

Core structures and definitions for two-sided unit-demand assignment markets with hard budget
constraints, following Section 3 and Section 4 of Eleni Batziou, Martin Bichler, and Maximilian
Fichtl, *Assignment Markets with Budget Constraints* (`arXiv:2205.06132`).

## Main definitions

* `Papers.arxiv_2205_06132.AssignmentMarket`: a two-sided assignment market with bidders `B`,
  real sellers/goods `S` (augmented by the dummy item `none` in `Option S`), integer valuations
  `val`, positive integer budgets `budget`, and nonnegative integer reserve prices `reserve`.
* `Papers.arxiv_2205_06132.AssignmentMarket.IsAssignment`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsOutcome`,
  `Papers.arxiv_2205_06132.AssignmentMarket.utility`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsBlockingPair`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsCoreOutcome`,
  `Papers.arxiv_2205_06132.AssignmentMarket.socialWelfare`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsWelfareMaxCoreOutcome`: assignments, outcomes,
  quasilinear utilities with hard budgets (`WithBot ℝ`), core outcomes (Definition 1), and
  welfare maximization.
* `Papers.arxiv_2205_06132.AssignmentMarket.demandSet`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsCompetitiveEquilibrium`: demand sets and
  competitive equilibria (Definition 2, `def:ce`).
* `Papers.arxiv_2205_06132.AssignmentMarket.restrictedDemandSet`,
  `Papers.arxiv_2205_06132.AssignmentMarket.strictBudgetSet`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsOverdemanded`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsUnderdemanded`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsMinimallyOverdemanded`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsMinimallyUnderdemanded`: restricted demand sets
  and overdemanded or underdemanded sets (Section 4, Definition 4).
* `Papers.arxiv_2205_06132.EndEdge`, `Papers.arxiv_2205_06132.AltWalk`,
  `Papers.arxiv_2205_06132.AssignmentMarket.IsGeneralPosition`: alternating walks and the
  general position condition (Definition 3, `def:genpos`), with forward, backward, and
  maximum-price edges ranging over real goods `S` and terminal edges going to the dummy item.

## Main results

* `Papers.arxiv_2205_06132.AssignmentMarket.isCoreOutcome_iff_no_blockingCoalition`:
  equivalence between pairwise blocking and coalitional blocking (`main.tex:285`).
* `Papers.arxiv_2205_06132.isGeneralPosition_nonempty_witness`: concrete non-degenerate
  `2 × 2` market satisfying `IsGeneralPosition`.
* `Papers.arxiv_2205_06132.AssignmentMarket.not_isGeneralPositionWithDummy`: disproof showing
  that allowing forward/backward edges through the dummy item `none` makes general position
  unsatisfiable whenever there are at least two bidders.
-/

public section

namespace Papers.arxiv_2205_06132

open scoped BigOperators

universe u v

/-- A two-sided assignment market with bidders `B` and real sellers/goods `S`.
The dummy item `0` is represented as `none : Option S`, and real goods as `some j`.
Valuations are nonnegative integers with `val i none = 0`, budgets are positive integers,
and reserve prices are nonnegative integers with `reserve none = 0`. -/
@[ext]
structure AssignmentMarket (B : Type u) (S : Type v) where
  /-- Valuation `v_i(j)` of bidder `i` for real item `j`. -/
  val : B → S → ℕ
  /-- Budget `b^i` of bidder `i`. -/
  budget : B → ℕ
  /-- Each bidder has a strictly positive budget (`b^i ∈ ℤ_{>0}`). -/
  budget_pos : ∀ i, 0 < budget i
  /-- Seller reserve / ask price `r_j` for real item `j`. -/
  reserve : S → ℕ := fun _ => 0

/-- The final edge of an alternating walk in the general-position graph (Definition 3,
`def:genpos`, `main.tex:355-364`): either a maximum-price edge `(i, j)` to a real good `j : S`
with weight `b^i - v_i(j)`, or a terminal edge `(i, 0)` to the dummy good with weight `0`. -/
inductive EndEdge (B : Type u) (S : Type v) where
  /-- Maximum-price edge from bidder `i` to real item `j`. -/
  | maxPrice (i : B) (j : S) : EndEdge B S
  /-- Terminal edge from bidder `i` to dummy item `0`. -/
  | terminal (i : B) : EndEdge B S
deriving DecidableEq

/-- An alternating walk in the general-position graph starting at a bidder `i : B`,
consisting of alternating forward (`i → j`, weight `-v_i(j)`) and backward (`j → i'`,
weight `v_{i'}(j)`) edges through real goods `j : S`, ending with a maximum-price edge
or a terminal edge (Definition 3, `def:genpos`). -/
inductive AltWalk (B : Type u) (S : Type v) : B → Type (max u v) where
  /-- A walk consisting of a single maximum-price edge `i → j`. -/
  | maxPrice (i : B) (j : S) : AltWalk B S i
  /-- A walk consisting of a single terminal edge `i → 0`. -/
  | terminal (i : B) : AltWalk B S i
  /-- Prepending a forward edge `i → j` and backward edge `j → i'` to a walk from `i'`. -/
  | step (i : B) (j : S) {i' : B} (rest : AltWalk B S i') : AltWalk B S i

/-- The ending maximum-price or terminal edge of an alternating walk. -/
@[expose] def AltWalk.endEdge {B : Type u} {S : Type v} {i : B} : AltWalk B S i → EndEdge B S
  | .maxPrice i j => .maxPrice i j
  | .terminal i => .terminal i
  | .step _ _ rest => rest.endEdge

@[simp] theorem AltWalk.endEdge_maxPrice {B : Type u} {S : Type v} (i : B) (j : S) :
    (AltWalk.maxPrice i j).endEdge = .maxPrice i j := rfl

@[simp] theorem AltWalk.endEdge_terminal {B : Type u} {S : Type v} (i : B) :
    (AltWalk.terminal (S := S) i).endEdge = .terminal i := rfl

@[simp] theorem AltWalk.endEdge_step {B : Type u} {S : Type v} (i : B) (j : S) {i' : B}
    (rest : AltWalk B S i') : (AltWalk.step i j rest).endEdge = rest.endEdge := rfl

/-- Variant of alternating walks where forward/backward edges are literally allowed to pass
through the dummy item `none : Option S`, used to document why dummy forward/backward edges
cannot be included when `|B| ≥ 2`. -/
inductive AltWalkWithDummy (B : Type u) (S : Type v) : B → Type (max u v) where
  /-- Single maximum-price edge `i → j` (`j : Option S`). -/
  | maxPrice (i : B) (j : Option S) : AltWalkWithDummy B S i
  /-- Single terminal edge `i → none`. -/
  | terminal (i : B) : AltWalkWithDummy B S i
  /-- Forward edge `i → j` followed by backward edge `j → i'`, with `j : Option S`. -/
  | step (i : B) (j : Option S) {i' : B} (rest : AltWalkWithDummy B S i') :
      AltWalkWithDummy B S i

/-- Ending edge for `AltWalkWithDummy`. -/
def AltWalkWithDummy.endEdge {B : Type u} {S : Type v} {i : B} :
    AltWalkWithDummy B S i → Sum (B × Option S) B
  | .maxPrice i j => .inl (i, j)
  | .terminal i => .inr i
  | .step _ _ rest => rest.endEdge

namespace AssignmentMarket

variable {B : Type u} {S : Type v}

/-- Valuation extended to `Option S`, with `none` (dummy item `0`) having value `0`. -/
@[expose] def itemVal (M : AssignmentMarket B S) (i : B) : Option S → ℕ
  | none => 0
  | some j => M.val i j

/-- Reserve price extended to `Option S`, with `none` (dummy item `0`) having reserve `0`. -/
@[expose] def itemReserve (M : AssignmentMarket B S) : Option S → ℕ
  | none => 0
  | some j => M.reserve j

@[simp] theorem itemVal_none (M : AssignmentMarket B S) (i : B) : M.itemVal i none = 0 := rfl
@[simp] theorem itemVal_some (M : AssignmentMarket B S) (i : B) (j : S) :
    M.itemVal i (some j) = M.val i j := rfl
@[simp] theorem itemReserve_none (M : AssignmentMarket B S) : M.itemReserve none = 0 := rfl
@[simp] theorem itemReserve_some (M : AssignmentMarket B S) (j : S) :
    M.itemReserve (some j) = M.reserve j := rfl

/-- A price vector `p : Option S → ℝ` assigns price `0` to the dummy item `none` and at least
the seller reserve price `r_j` to every real item `some j`. -/
@[expose] def IsPriceVector (M : AssignmentMarket B S) (p : Option S → ℝ) : Prop :=
  p none = 0 ∧ ∀ j : S, (M.reserve j : ℝ) ≤ p (some j)

theorem IsPriceVector.price_none {M : AssignmentMarket B S} {p : Option S → ℝ}
    (hp : M.IsPriceVector p) : p none = 0 :=
  hp.1

theorem IsPriceVector.reserve_le {M : AssignmentMarket B S} {p : Option S → ℝ}
    (hp : M.IsPriceVector p) (j : Option S) :
    (M.itemReserve j : ℝ) ≤ p j := by
  cases j with
  | none => simp [hp.1]
  | some s => exact hp.2 s

theorem IsPriceVector.nonneg {M : AssignmentMarket B S} {p : Option S → ℝ}
    (hp : M.IsPriceVector p) (j : Option S) :
    0 ≤ p j :=
  le_trans (Nat.cast_nonneg _) (hp.reserve_le j)

/-- Quasilinear utility `π_i(j, p)` with hard budget `b^i`: equals `v_i(j) - p(j)` when
`p(j) ≤ b^i`, and `⊥` (`-∞`) otherwise. -/
noncomputable def utility (M : AssignmentMarket B S) (i : B) (j : Option S)
    (p : Option S → ℝ) : WithBot ℝ :=
  if p j ≤ M.budget i then ((M.itemVal i j : ℝ) - p j : ℝ) else ⊥

theorem utility_of_le_budget (M : AssignmentMarket B S) {i : B} {j : Option S}
    {p : Option S → ℝ} (h : p j ≤ M.budget i) :
    M.utility i j p = ((M.itemVal i j : ℝ) - p j : ℝ) := by
  simp only [utility, ite_eq_left_iff, not_le]
  intro hlt
  exact False.elim (not_lt_of_ge h hlt)

theorem utility_of_budget_lt (M : AssignmentMarket B S) {i : B} {j : Option S}
    {p : Option S → ℝ} (h : (M.budget i : ℝ) < p j) :
    M.utility i j p = ⊥ := by
  simp only [utility, ite_eq_right_iff]
  intro hle
  exact False.elim (not_lt_of_ge hle h)

theorem utility_none_eq_zero (M : AssignmentMarket B S) {p : Option S → ℝ}
    (hp : p none = 0) (i : B) :
    M.utility i none p = (0 : ℝ) := by
  have hb : p none ≤ M.budget i := by
    rw [hp]
    exact Nat.cast_nonneg _
  rw [M.utility_of_le_budget hb]
  simp only [itemVal_none, Nat.cast_zero, hp, sub_zero]

theorem utility_lt_utility_iff_of_le (M : AssignmentMarket B S) {i : B} {j₁ j₂ : Option S}
    {p₁ p₂ : Option S → ℝ} (h₁ : p₁ j₁ ≤ M.budget i) (h₂ : p₂ j₂ ≤ M.budget i) :
    M.utility i j₁ p₁ < M.utility i j₂ p₂ ↔
      (M.itemVal i j₁ : ℝ) - p₁ j₁ < (M.itemVal i j₂ : ℝ) - p₂ j₂ := by
  rw [M.utility_of_le_budget h₁, M.utility_of_le_budget h₂, WithBot.coe_lt_coe]

theorem utility_le_utility_iff_of_le (M : AssignmentMarket B S) {i : B} {j₁ j₂ : Option S}
    {p₁ p₂ : Option S → ℝ} (h₁ : p₁ j₁ ≤ M.budget i) (h₂ : p₂ j₂ ≤ M.budget i) :
    M.utility i j₁ p₁ ≤ M.utility i j₂ p₂ ↔
      (M.itemVal i j₁ : ℝ) - p₁ j₁ ≤ (M.itemVal i j₂ : ℝ) - p₂ j₂ := by
  rw [M.utility_of_le_budget h₁, M.utility_of_le_budget h₂, WithBot.coe_le_coe]

/-- An assignment `μ : B → Option S` assigns each real item `some j` to at most one bidder. -/
@[expose] def IsAssignment (μ : B → Option S) : Prop :=
  ∀ i₁ i₂ : B, ∀ j : S, μ i₁ = some j → μ i₂ = some j → i₁ = i₂

/-- An outcome `(μ, p)` consists of an assignment `μ` and a price vector `p` such that
no budget constraint is violated (`p (μ i) ≤ b^i`) and every unassigned real item is priced
at its reserve price (`p (some j) = r_j`, reducing to `p j > 0 → ∃ i, μ i = j` when `r = 0`). -/
structure IsOutcome (M : AssignmentMarket B S) (μ : B → Option S) (p : Option S → ℝ) : Prop where
  /-- `μ` assigns each real good to at most one bidder. -/
  isAssignment : IsAssignment μ
  /-- `p` is a valid price vector (`p none = 0` and `r_j ≤ p (some j)`). -/
  isPriceVector : M.IsPriceVector p
  /-- No bidder exceeds their budget on their assigned item. -/
  budget_feasible : ∀ i : B, p (μ i) ≤ M.budget i
  /-- Every unassigned real item has price equal to its reserve value. -/
  unsold_price : ∀ j : S, (∀ i : B, μ i ≠ some j) → p (some j) = M.reserve j

theorem IsOutcome.exists_assigned_of_reserve_lt {M : AssignmentMarket B S} {μ : B → Option S}
    {p : Option S → ℝ} (ho : M.IsOutcome μ p) {j : S} (h : (M.reserve j : ℝ) < p (some j)) :
    ∃ i : B, μ i = some j := by
  by_contra hnone
  push Not at hnone
  exact ne_of_lt h (ho.unsold_price j hnone).symm

/-- A bidder-item pair `(i, j)` is a blocking pair for `(μ, p)` if `π_i(j, p) > π_i(μ(i), p)`
and `p(j) < b^i` (Definition 1, `main.tex:280-282`). -/
@[expose] def IsBlockingPair (M : AssignmentMarket B S) (μ : B → Option S) (p : Option S → ℝ)
    (i : B) (j : Option S) : Prop :=
  M.utility i (μ i) p < M.utility i j p ∧ p j < M.budget i

/-- An outcome `(μ, p)` is a core outcome (core-stable) if it is a valid outcome with no
blocking pairs (Definition 1, `main.tex:280-282`). -/
structure IsCoreOutcome (M : AssignmentMarket B S) (μ : B → Option S)
    (p : Option S → ℝ) : Prop where
  /-- `(μ, p)` is a valid outcome. -/
  isOutcome : M.IsOutcome μ p
  /-- No bidder-item pair blocks `(μ, p)`. -/
  no_blocking : ∀ i : B, ∀ j : Option S, ¬ M.IsBlockingPair μ p i j

theorem IsCoreOutcome.le_of_lt_budget {M : AssignmentMarket B S} {μ : B → Option S}
    {p : Option S → ℝ} (hc : M.IsCoreOutcome μ p) {i : B} {j : Option S}
    (hlt : p j < M.budget i) :
    M.utility i j p ≤ M.utility i (μ i) p :=
  not_lt.mp fun h => hc.no_blocking i j ⟨h, hlt⟩

theorem IsCoreOutcome.val_sub_price_ge_of_lt_budget {M : AssignmentMarket B S}
    {μ : B → Option S} {p : Option S → ℝ} (hc : M.IsCoreOutcome μ p) {i : B} {j : Option S}
    (hlt : p j < M.budget i) :
    (M.itemVal i j : ℝ) - p j ≤ (M.itemVal i (μ i) : ℝ) - p (μ i) := by
  have hle := hc.le_of_lt_budget hlt
  rwa [M.utility_le_utility_iff_of_le (le_of_lt hlt) (hc.isOutcome.budget_feasible i)] at hle

/-- In any core outcome, every bidder has nonnegative utility (individual rationality),
because `(i, none)` cannot be a blocking pair. -/
theorem IsCoreOutcome.buyer_ir {M : AssignmentMarket B S} {μ : B → Option S}
    {p : Option S → ℝ} (hc : M.IsCoreOutcome μ p) (i : B) :
    p (μ i) ≤ M.itemVal i (μ i) := by
  have hlt : p none < M.budget i := by
    rw [hc.isOutcome.isPriceVector.price_none]
    exact Nat.cast_pos.mpr (M.budget_pos i)
  have h := hc.val_sub_price_ge_of_lt_budget hlt
  simp only [itemVal_none, Nat.cast_zero, hc.isOutcome.isPriceVector.price_none, sub_self] at h
  linarith

/-- Total social welfare (gains from trade) `∑_i (v_i(μ(i)) - r_{μ(i)})` in `ℤ`,
reducing to `∑_i v_i(μ(i))` when all reserve prices are zero. -/
@[expose] def socialWelfare [Fintype B] (M : AssignmentMarket B S) (μ : B → Option S) : ℤ :=
  ∑ i : B, ((M.itemVal i (μ i) : ℤ) - (M.itemReserve (μ i) : ℤ))

/-- Social welfare equals `∑_i v_i(μ(i))` when all reserve prices vanish. -/
theorem socialWelfare_eq_sum_val [Fintype B] (M : AssignmentMarket B S)
    (hr : ∀ j : S, M.reserve j = 0) (μ : B → Option S) :
    M.socialWelfare μ = ∑ i : B, (M.itemVal i (μ i) : ℤ) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : μ i with
  | none => simp
  | some j => simp [hr j]

/-- Social welfare splits into total buyer valuation minus total reserve price of assigned goods. -/
theorem socialWelfare_eq_sum_val_sub_sum_reserve [Fintype B] (M : AssignmentMarket B S)
    (μ : B → Option S) :
    M.socialWelfare μ =
      (∑ i : B, (M.itemVal i (μ i) : ℤ)) - ∑ i : B, (M.itemReserve (μ i) : ℤ) :=
  Finset.sum_sub_distrib _ _

/-- An outcome `(μ, p)` is a welfare-maximizing core outcome if it is a core outcome and
achieves maximum social welfare among all core outcomes (`main.tex:288-290`). -/
@[expose] def IsWelfareMaxCoreOutcome [Fintype B] (M : AssignmentMarket B S)
    (μ : B → Option S) (p : Option S → ℝ) : Prop :=
  M.IsCoreOutcome μ p ∧
    ∀ ν q, M.IsCoreOutcome ν q → M.socialWelfare ν ≤ M.socialWelfare μ

/-- Coalitional blocking (`main.tex:285`): a nonempty subset of bidders `B'` and a subset of
real sellers `S'` together with a sub-assignment `μ'` and prices `p'` strictly improving every
bidder in `B'` and every seller in `S'`. -/
def IsBlockingCoalition (M : AssignmentMarket B S) (μ : B → Option S)
    (p : Option S → ℝ) : Prop :=
  ∃ (B' : Set B) (S' : Set S) (μ' : B → Option S) (p' : Option S → ℝ),
    B'.Nonempty ∧
    IsAssignment μ' ∧
    p' none = 0 ∧
    (∀ i ∈ B', ∀ s, μ' i = some s → s ∈ S') ∧
    (∀ i ∈ B', p' (μ' i) ≤ M.budget i) ∧
    (∀ i ∈ B', M.utility i (μ i) p < M.utility i (μ' i) p') ∧
    (∀ s ∈ S', p (some s) < p' (some s))

/-- Equivalence of pairwise blocking and coalitional blocking (`main.tex:285`). -/
theorem isCoreOutcome_iff_no_blockingCoalition (M : AssignmentMarket B S)
    {μ : B → Option S} {p : Option S → ℝ} (ho : M.IsOutcome μ p) :
    M.IsCoreOutcome μ p ↔ ¬ M.IsBlockingCoalition μ p := by
  classical
  constructor
  · rintro hc ⟨B', S', μ', p', ⟨i, hiB⟩, _, hp0, hmem, hbud, hbu, hsu⟩
    have hlt : M.utility i (μ i) p < M.utility i (μ' i) p' := hbu i hiB
    cases hμ' : μ' i with
    | none =>
      have h0 : p none < M.budget i := by
        rw [ho.isPriceVector.price_none]
        exact Nat.cast_pos.mpr (M.budget_pos i)
      rw [hμ'] at hlt
      rw [M.utility_none_eq_zero hp0, ← M.utility_none_eq_zero ho.isPriceVector.price_none] at hlt
      exact hc.no_blocking i none ⟨hlt, h0⟩
    | some s =>
      have hsS : s ∈ S' := hmem i hiB s hμ'
      have hps : p (some s) < p' (some s) := hsu s hsS
      have hpb : p' (some s) ≤ M.budget i := hμ' ▸ hbud i hiB
      have hplt : p (some s) < M.budget i := lt_of_lt_of_le hps hpb
      rw [hμ'] at hlt
      rw [M.utility_lt_utility_iff_of_le (ho.budget_feasible i) hpb] at hlt
      have hstrict :
          (M.itemVal i (μ i) : ℝ) - p (μ i) < (M.itemVal i (some s) : ℝ) - p (some s) := by
        linarith
      have hutil : M.utility i (μ i) p < M.utility i (some s) p :=
        (M.utility_lt_utility_iff_of_le (ho.budget_feasible i) (le_of_lt hplt)).mpr hstrict
      exact hc.no_blocking i (some s) ⟨hutil, hplt⟩
  · intro hno
    refine ⟨ho, fun i j ⟨hutil, hlt⟩ => hno ?_⟩
    rw [M.utility_lt_utility_iff_of_le (ho.budget_feasible i) (le_of_lt hlt)] at hutil
    cases j with
    | none =>
      refine ⟨{i}, ∅, fun _ => none, fun _ => 0, ⟨i, rfl⟩, ?_, rfl, ?_, ?_, ?_,
        fun _ h => False.elim h⟩
      · intro _ _ _ h
        exact absurd h (by simp)
      · intro _ _ _ h
        exact absurd h (by simp)
      · intro i' hi'
        simp only [Set.mem_singleton_iff] at hi'
        rw [hi']
        exact Nat.cast_nonneg _
      · intro i' hi'
        simp only [Set.mem_singleton_iff] at hi'
        rw [hi']
        rw [M.utility_lt_utility_iff_of_le (ho.budget_feasible i) (Nat.cast_nonneg _)]
        simpa [ho.isPriceVector.price_none] using hutil
    | some s =>
      let ε : ℝ := min ((M.budget i : ℝ) - p (some s))
        (((M.itemVal i (some s) : ℝ) - p (some s) -
          ((M.itemVal i (μ i) : ℝ) - p (μ i))) / 2)
      have hεpos : 0 < ε := lt_min (by linarith) (by linarith)
      have hε1 : ε ≤ (M.budget i : ℝ) - p (some s) := min_le_left _ _
      have hε2 : ε ≤ ((M.itemVal i (some s) : ℝ) - p (some s) -
          ((M.itemVal i (μ i) : ℝ) - p (μ i))) / 2 := min_le_right _ _
      let p' : Option S → ℝ := fun k => if k = some s then p (some s) + ε else 0
      let μ' : B → Option S := fun i' => if i' = i then some s else none
      refine ⟨{i}, {s}, μ', p', ⟨i, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i₁ i₂ s' h₁ h₂
        simp only [μ'] at h₁ h₂
        split_ifs at h₁ h₂ with hi₁ hi₂
        · exact hi₁.trans hi₂.symm
      · simp [p']
      · intro i' hi' s' hμ'
        simp only [Set.mem_singleton_iff] at hi'
        rw [hi'] at hμ'
        simp only [μ', ↓reduceIte, Option.some.injEq] at hμ'
        exact hμ'.symm
      · intro i' hi'
        simp only [Set.mem_singleton_iff] at hi'
        rw [hi']
        simp only [μ', ↓reduceIte, p']
        linarith
      · intro i' hi'
        simp only [Set.mem_singleton_iff] at hi'
        rw [hi']
        have hbud : p' (μ' i) ≤ M.budget i := by
          simp only [μ', ↓reduceIte, p']
          linarith
        rw [M.utility_lt_utility_iff_of_le (ho.budget_feasible i) hbud]
        simp only [μ', ↓reduceIte, p']
        linarith
      · intro s' hs'
        simp only [Set.mem_singleton_iff] at hs'
        rw [hs']
        simp only [p', ↓reduceIte]
        linarith

/-! ### Demand sets and competitive equilibria -/

/-- The demand set `D_i(p)` of bidder `i` at prices `p`: all affordable items maximizing
`i`'s utility among all affordable items (`main.tex:293-295`). -/
@[expose] def demandSet (M : AssignmentMarket B S) (i : B) (p : Option S → ℝ) : Set (Option S) :=
  {j | p j ≤ M.budget i ∧ ∀ k, p k ≤ M.budget i → M.utility i k p ≤ M.utility i j p}

/-- An outcome `(μ, p)` is a competitive equilibrium if `μ(i) ∈ D_i(p)` for all bidders `i`
(Definition 2, `def:ce`, `main.tex:296-298`). -/
structure IsCompetitiveEquilibrium (M : AssignmentMarket B S)
    (μ : B → Option S) (p : Option S → ℝ) : Prop where
  /-- `(μ, p)` is a valid outcome. -/
  isOutcome : M.IsOutcome μ p
  /-- Every bidder receives an item in their demand set. -/
  mem_demand : ∀ i : B, μ i ∈ M.demandSet i p

/-- Every competitive equilibrium is a core outcome. -/
theorem IsCompetitiveEquilibrium.isCoreOutcome {M : AssignmentMarket B S}
    {μ : B → Option S} {p : Option S → ℝ}
    (hce : M.IsCompetitiveEquilibrium μ p) : M.IsCoreOutcome μ p :=
  ⟨hce.isOutcome, fun i j ⟨hutil, hlt⟩ =>
    not_le_of_gt hutil ((hce.mem_demand i).2 j (le_of_lt hlt))⟩

/-! ### Restricted demand sets and overdemanded/underdemanded sets (Section 4) -/

/-- The restricted demand set `D_i(p, R_i)` of bidder `i` at prices `p` restricted to `R_i`
(`main.tex:383-386`). -/
noncomputable def restrictedDemandSet [Fintype S] (M : AssignmentMarket B S) (i : B)
    (p : Option S → ℝ) (R : Finset (Option S)) : Finset (Option S) := by
  classical
  exact R.filter fun j =>
    p j ≤ M.budget i ∧ ∀ k ∈ R, p k ≤ M.budget i → M.utility i k p ≤ M.utility i j p

theorem mem_restrictedDemandSet [Fintype S] (M : AssignmentMarket B S) {i : B}
    {p : Option S → ℝ} {R : Finset (Option S)} {j : Option S} :
    j ∈ M.restrictedDemandSet i p R ↔
      j ∈ R ∧ p j ≤ M.budget i ∧
        ∀ k ∈ R, p k ≤ M.budget i → M.utility i k p ≤ M.utility i j p := by
  classical
  simp only [restrictedDemandSet, Finset.mem_filter]

theorem restrictedDemandSet_subset [Fintype S] (M : AssignmentMarket B S) (i : B)
    (p : Option S → ℝ) (R : Finset (Option S)) :
    M.restrictedDemandSet i p R ⊆ R := by
  intro j hj
  exact (M.mem_restrictedDemandSet.mp hj).1

theorem restrictedDemandSet_nonempty [Fintype S] (M : AssignmentMarket B S) {i : B}
    {p : Option S → ℝ} {R : Finset (Option S)} (haff : ∃ k ∈ R, p k ≤ M.budget i) :
    (M.restrictedDemandSet i p R).Nonempty := by
  classical
  let A := R.filter fun k => p k ≤ M.budget i
  have hA : A.Nonempty := by
    obtain ⟨k, hkR, hkp⟩ := haff
    exact ⟨k, Finset.mem_filter.mpr ⟨hkR, hkp⟩⟩
  obtain ⟨j, hjA, hmax⟩ := A.exists_max_image (fun k => (M.itemVal i k : ℝ) - p k) hA
  obtain ⟨hjR, hjp⟩ := Finset.mem_filter.mp hjA
  refine ⟨j, M.mem_restrictedDemandSet.mpr ⟨hjR, hjp, fun k hkR hkp => ?_⟩⟩
  rw [M.utility_le_utility_iff_of_le hkp hjp]
  exact hmax k (Finset.mem_filter.mpr ⟨hkR, hkp⟩)

/-- The strict budget set `B_i(p) = {j ∈ S : p(j) < b^i}` (`main.tex:397`). -/
noncomputable def strictBudgetSet [Fintype S] (M : AssignmentMarket B S) (i : B)
    (p : Option S → ℝ) : Finset (Option S) := by
  classical
  exact Finset.univ.filter fun j => p j < M.budget i

theorem mem_strictBudgetSet [Fintype S] (M : AssignmentMarket B S) {i : B}
    {p : Option S → ℝ} {j : Option S} :
    j ∈ M.strictBudgetSet i p ↔ p j < M.budget i := by
  classical
  simp only [strictBudgetSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem none_mem_strictBudgetSet [Fintype S] (M : AssignmentMarket B S) {p : Option S → ℝ}
    (hp : p none = 0) (i : B) :
    none ∈ M.strictBudgetSet i p := by
  rw [M.mem_strictBudgetSet, hp]
  exact Nat.cast_pos.mpr (M.budget_pos i)

/-- The set of bidders whose restricted demand set is contained in `T`. -/
noncomputable def exclusiveDemanders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (p : Option S → ℝ) (R : B → Finset (Option S)) (T : Finset (Option S)) : Finset B := by
  classical
  exact Finset.univ.filter fun i => M.restrictedDemandSet i p (R i) ⊆ T

/-- The set of bidders whose restricted demand set intersects `T`. -/
noncomputable def touchingDemanders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (p : Option S → ℝ) (R : B → Finset (Option S)) (T : Finset (Option S)) : Finset B := by
  classical
  exact Finset.univ.filter fun i => ∃ j ∈ M.restrictedDemandSet i p (R i), j ∈ T

theorem mem_exclusiveDemanders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {T : Finset (Option S)} {i : B} :
    i ∈ M.exclusiveDemanders p R T ↔ M.restrictedDemandSet i p (R i) ⊆ T := by
  classical
  simp only [exclusiveDemanders, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_touchingDemanders [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {T : Finset (Option S)} {i : B} :
    i ∈ M.touchingDemanders p R T ↔ ∃ j ∈ M.restrictedDemandSet i p (R i), j ∈ T := by
  classical
  simp only [touchingDemanders, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A set `T ⊆ Option S` is overdemanded if `none ∉ T` and
`|{i : D_i(p, R_i) ⊆ T}| > |T|` (Definition 4, `main.tex:389-396`). -/
@[expose] def IsOverdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S) (p : Option S → ℝ)
    (R : B → Finset (Option S)) (T : Finset (Option S)) : Prop :=
  none ∉ T ∧ T.card < (M.exclusiveDemanders p R T).card

/-- A real-good set that is not overdemanded has at most `|T|` exclusive demanders. -/
theorem card_exclusiveDemanders_le_of_not_isOverdemanded [Fintype B] [Fintype S]
    (M : AssignmentMarket B S) {p : Option S → ℝ} {R : B → Finset (Option S)}
    {T : Finset (Option S)} (hnone : none ∉ T) (hnot : ¬ M.IsOverdemanded p R T) :
    (M.exclusiveDemanders p R T).card ≤ T.card := by
  by_contra hlt
  exact hnot ⟨hnone, Nat.lt_of_not_le hlt⟩

/-- A set `T ⊆ Option S` is underdemanded if every `j ∈ T` has `p(j) > 0` and
`|{i : D_i(p, R_i) ∩ T ≠ ∅}| < |T|` (Definition 4, `main.tex:389-396`). -/
@[expose] def IsUnderdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S) (p : Option S → ℝ)
    (R : B → Finset (Option S)) (T : Finset (Option S)) : Prop :=
  (∀ j ∈ T, 0 < p j) ∧ (M.touchingDemanders p R T).card < T.card

/-- `T` is minimally overdemanded if it is overdemanded and has no proper overdemanded subset. -/
@[expose] def IsMinimallyOverdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (p : Option S → ℝ) (R : B → Finset (Option S)) (T : Finset (Option S)) : Prop :=
  M.IsOverdemanded p R T ∧ ∀ T' ⊂ T, ¬ M.IsOverdemanded p R T'

/-- `T` is minimally underdemanded if it is underdemanded and has no proper underdemanded
subset. -/
@[expose] def IsMinimallyUnderdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    (p : Option S → ℝ) (R : B → Finset (Option S)) (T : Finset (Option S)) : Prop :=
  M.IsUnderdemanded p R T ∧ ∀ T' ⊂ T, ¬ M.IsUnderdemanded p R T'

/-- Any overdemanded set contains a minimally overdemanded subset. -/
theorem exists_isMinimallyOverdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {T : Finset (Option S)}
    (hT : M.IsOverdemanded p R T) :
    ∃ O ⊆ T, M.IsMinimallyOverdemanded p R O := by
  classical
  let P : Finset (Option S) → Prop := fun X => X ⊆ T ∧ M.IsOverdemanded p R X
  have hex : ∃ n, ∃ X : Finset (Option S), X.card = n ∧ P X :=
    ⟨T.card, T, rfl, Finset.Subset.refl T, hT⟩
  obtain ⟨O, hOcard, hOT, hOover⟩ := Nat.find_spec hex
  refine ⟨O, hOT, hOover, fun O' hO' hO'over => ?_⟩
  have hlt : O'.card < Nat.find hex := by
    rw [← hOcard]
    exact Finset.card_lt_card hO'
  exact Nat.find_min hex hlt ⟨O', rfl, hO'.subset.trans hOT, hO'over⟩

/-- Any underdemanded set contains a minimally underdemanded subset. -/
theorem exists_isMinimallyUnderdemanded [Fintype B] [Fintype S] (M : AssignmentMarket B S)
    {p : Option S → ℝ} {R : B → Finset (Option S)} {T : Finset (Option S)}
    (hT : M.IsUnderdemanded p R T) :
    ∃ U ⊆ T, M.IsMinimallyUnderdemanded p R U := by
  classical
  let P : Finset (Option S) → Prop := fun X => X ⊆ T ∧ M.IsUnderdemanded p R X
  have hex : ∃ n, ∃ X : Finset (Option S), X.card = n ∧ P X :=
    ⟨T.card, T, rfl, Finset.Subset.refl T, hT⟩
  obtain ⟨U, hUcard, hUT, hUunder⟩ := Nat.find_spec hex
  refine ⟨U, hUT, hUunder, fun U' hU' hU'under => ?_⟩
  have hlt : U'.card < Nat.find hex := by
    rw [← hUcard]
    exact Finset.card_lt_card hU'
  exact Nat.find_min hex hlt ⟨U', rfl, hU'.subset.trans hUT, hU'under⟩

/-! ### General position (Definition 3, `def:genpos`) -/

/-- The total integer weight of an alternating walk in market `M`. -/
@[expose] def altWalkWeight (M : AssignmentMarket B S) : ∀ {i : B}, AltWalk B S i → ℤ
  | _, .maxPrice i j => (M.budget i : ℤ) - (M.val i j : ℤ)
  | _, .terminal _ => 0
  | _, .step i j (i' := i') rest =>
      -(M.val i j : ℤ) + (M.val i' j : ℤ) + M.altWalkWeight rest

@[simp] theorem altWalkWeight_maxPrice (M : AssignmentMarket B S) (i : B) (j : S) :
    M.altWalkWeight (.maxPrice i j) = (M.budget i : ℤ) - (M.val i j : ℤ) := rfl

@[simp] theorem altWalkWeight_terminal (M : AssignmentMarket B S) (i : B) :
    M.altWalkWeight (.terminal i) = 0 := rfl

@[simp] theorem altWalkWeight_step (M : AssignmentMarket B S) (i : B) (j : S) {i' : B}
    (rest : AltWalk B S i') :
    M.altWalkWeight (.step i j rest) =
      -(M.val i j : ℤ) + (M.val i' j : ℤ) + M.altWalkWeight rest := rfl

/-- A market `M` is in *general position* (Definition 3, `def:genpos`, `main.tex:355-364`)
if for every bidder `i`, no two alternating walks starting from `i` and ending with distinct
maximum-price or terminal edges have the same total weight.
Here forward, backward, and maximum-price edges range over real goods `S` (following
Aggarwal et al. 2009), while terminal edges go to the dummy good `none`. -/
@[expose] def IsGeneralPosition (M : AssignmentMarket B S) : Prop :=
  ∀ (i : B) (w₁ w₂ : AltWalk B S i),
    w₁.endEdge ≠ w₂.endEdge → M.altWalkWeight w₁ ≠ M.altWalkWeight w₂

/-- Total weight for `AltWalkWithDummy`. -/
def altWalkWithDummyWeight (M : AssignmentMarket B S) : ∀ {i : B}, AltWalkWithDummy B S i → ℤ
  | _, .maxPrice i j => (M.budget i : ℤ) - (M.itemVal i j : ℤ)
  | _, .terminal _ => 0
  | _, .step i j (i' := i') rest =>
      -(M.itemVal i j : ℤ) + (M.itemVal i' j : ℤ) + M.altWalkWithDummyWeight rest

/-- Allowing forward and backward edges through the dummy item `none` renders the general
position condition unsatisfiable on every market with at least two bidders: for `i₁ ≠ i₂`,
the terminal walk `i₁ → 0` and the walk `i₁ → 0 → i₂ → 0` end in distinct terminal edges
and both have weight `0`. -/
theorem not_isGeneralPositionWithDummy (M : AssignmentMarket B S) {i₁ i₂ : B} (hne : i₁ ≠ i₂) :
    ¬ (∀ (i : B) (w₁ w₂ : AltWalkWithDummy B S i),
        w₁.endEdge ≠ w₂.endEdge →
          M.altWalkWithDummyWeight w₁ ≠ M.altWalkWithDummyWeight w₂) := by
  intro h
  let w₁ : AltWalkWithDummy B S i₁ := .terminal i₁
  let w₂ : AltWalkWithDummy B S i₁ := .step i₁ none (.terminal i₂)
  have hend : w₁.endEdge ≠ w₂.endEdge := by
    simp only [w₁, w₂, AltWalkWithDummy.endEdge, ne_eq, Sum.inr.injEq]
    exact hne
  have hwt : M.altWalkWithDummyWeight w₁ = M.altWalkWithDummyWeight w₂ := by
    simp [w₁, w₂, altWalkWithDummyWeight]
  exact h i₁ w₁ w₂ hend hwt

end AssignmentMarket

/-! ### Non-degenerate `2 × 2` general-position witness -/

private def genPosWitnessMarket : AssignmentMarket (Fin 2) (Fin 2) where
  val
    | ⟨0, _⟩, ⟨0, _⟩ => 20
    | ⟨0, _⟩, ⟨1, _⟩ => 21
    | ⟨1, _⟩, ⟨0, _⟩ => 30
    | ⟨1, _⟩, ⟨1, _⟩ => 51
  budget
    | ⟨0, _⟩ => 22
    | ⟨1, _⟩ => 34
  budget_pos i := by fin_cases i <;> decide

private def genPosEndResidue : EndEdge (Fin 2) (Fin 2) → ZMod 20
  | .terminal ⟨0, _⟩ => 0
  | .terminal ⟨1, _⟩ => 10
  | .maxPrice ⟨0, _⟩ ⟨0, _⟩ => 2
  | .maxPrice ⟨0, _⟩ ⟨1, _⟩ => 1
  | .maxPrice ⟨1, _⟩ ⟨0, _⟩ => 14
  | .maxPrice ⟨1, _⟩ ⟨1, _⟩ => 13

private def genPosStartShift : Fin 2 → ZMod 20
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 10

private theorem genPosWitnessMarket_weight_mod {i : Fin 2} (w : AltWalk (Fin 2) (Fin 2) i) :
    ((genPosWitnessMarket.altWalkWeight w : ℤ) : ZMod 20) =
      genPosEndResidue w.endEdge - genPosStartShift i := by
  induction w with
  | maxPrice i j =>
    fin_cases i <;> fin_cases j <;> decide
  | terminal i =>
    fin_cases i <;> decide
  | step i j rest ih =>
    rename_i i'
    have hstep :
        ((-(genPosWitnessMarket.val i j : ℤ) + (genPosWitnessMarket.val i' j : ℤ) : ℤ) : ZMod 20) =
          genPosStartShift i' - genPosStartShift i := by
      fin_cases i <;> fin_cases i' <;> fin_cases j <;> decide
    simp only [AssignmentMarket.altWalkWeight, AltWalk.endEdge, Int.cast_add]
    rw [ih, ← Int.cast_add, hstep]
    ring

private theorem genPosEndResidue_injective : Function.Injective genPosEndResidue := by
  intro e₁ e₂ he
  cases e₁ with
  | maxPrice i₁ j₁ =>
    cases e₂ with
    | maxPrice i₂ j₂ =>
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> first | rfl | cases he
    | terminal i₂ =>
      fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> cases he
  | terminal i₁ =>
    cases e₂ with
    | maxPrice i₂ j₂ =>
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> cases he
    | terminal i₂ =>
      fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | cases he

/-- Joint non-vacuity witness: there exists a non-degenerate `2 × 2` assignment market with
positive integer valuations and budgets that satisfies `IsGeneralPosition`. -/
theorem isGeneralPosition_nonempty_witness :
    ∃ M : AssignmentMarket (Fin 2) (Fin 2), M.IsGeneralPosition := by
  refine ⟨genPosWitnessMarket, fun i w₁ w₂ hne hwt => hne ?_⟩
  have hmod : ((genPosWitnessMarket.altWalkWeight w₁ : ℤ) : ZMod 20) =
      ((genPosWitnessMarket.altWalkWeight w₂ : ℤ) : ZMod 20) := congrArg Int.cast hwt
  rw [genPosWitnessMarket_weight_mod, genPosWitnessMarket_weight_mod] at hmod
  exact genPosEndResidue_injective (sub_left_inj.mp hmod)

end Papers.arxiv_2205_06132
