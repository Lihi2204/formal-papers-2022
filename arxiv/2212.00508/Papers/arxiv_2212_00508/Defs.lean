module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ta-Wei Tu, "Subquadratic Weighted Matroid
   Intersection Under Rank Oracles", arXiv:2212.00508, https://arxiv.org/abs/2212.00508.
   Original paper copyright (c) 2022 Ta-Wei Tu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import CslibFrontier.Algorithms.Lean.Matroid.Intersection
public import CslibFrontier.Algorithms.Lean.Query.Matroid.IndepQuery
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Matroid.Basic
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Matroid.Circuit
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import PaperLib.Combinatorics.Matroid.BasisExchange

/-!
# Core Definitions for Subquadratic Weighted Matroid Intersection Under Rank Oracles

This module defines the rank-oracle query model (`RankQuery`, `RankPairQuery`), weight-splitting
notions (`IsMaxWeightBasis`, `IsEpsSplitting`, `IsEpsPartialSolution`, `IsEpsSolution`), and the
weighted exchange directed multi-graph (`ExchEdge`, `IsExchEdge`, `IsValidWalk`, `IsSTPath`,
`IsShortestSTPath`) from Sections 2 and 3.2 of Ta-Wei Tu, *Subquadratic Weighted Matroid
Intersection Under Rank Oracles* (`arXiv:2212.00508`).

## Main definitions

* `RankQuery`, `RankPairQuery`: single-matroid and two-matroid rank-oracle query signatures in
  `Cslib.FreeM`, with `RankQuery.ImplementsMatroid` and `RankQuery.indepToRank`.
* `IsMaxWeightBasis`: a basis `S` of `M` maximizing `∑ x ∈ S, f x`.
* `IsEpsSplitting`, `IsEpsPartialSolution`, `IsEpsSolution`: `ε`-splittings, partial solutions,
  and full `ε`-solutions of a weight function `w` on `V`.
* `ExchEdgeKind`, `ExchEdge`, `IsExchEdge`, `exchEdgeWeight`: edges and weights of the directed
  multi-graph `G_{w^ε, S}` (Section 3.2).
* `IsValidWalk`, `IsSTPath`, `IsShortestSTPath`: walks and shortest least-edge `st`-paths in
  `G_{w^ε, S}`.

## Main results

* `isMaxWeightBasis_iff_forall_exchange`: local single-exchange optimality characterization of
  `f`-maximum bases via strong basis exchange.
* `exchEdgeWeight_nonneg`: all edge weights in `G_{w^ε, S}` are nonnegative for an
  `ε`-partial-solution.
-/

public section

open Cslib Cslib.Query Cslib.Algorithms.Lean.Matroid

namespace Papers.arxiv_2212_00508

/-! ### Rank-oracle query signatures -/

/-- Rank-oracle query for a single matroid on ground type `α`: asks for the rank `M.rk S` of a
finite subset `S : Finset α`, returning a natural number. -/
inductive RankQuery (α : Type) : Type → Type where
  /-- Query the rank of the finite set `S`. -/
  | rank (S : Finset α) : RankQuery α ℕ

namespace RankQuery

/-- Lift `RankQuery.rank S` into `FreeM (RankQuery α) ℕ`. -/
abbrev ask {α : Type} (S : Finset α) : FreeM (RankQuery α) ℕ :=
  FreeM.lift (.rank S)

@[simp] theorem eval_ask {α : Type} (oracle : {ι : Type} → RankQuery α ι → ι) (S : Finset α) :
    (RankQuery.ask S).eval oracle = oracle (.rank S) := rfl

@[simp] theorem countQueries_ask {α : Type} (oracle : {ι : Type} → RankQuery α ι → ι)
    (S : Finset α) : (RankQuery.ask S).countQueries oracle = 1 := rfl

/-- Build a `RankQuery α` oracle from a rank function `Finset α → ℕ`. -/
@[expose] def oracleOf {α : Type} (f : Finset α → ℕ) : {ι : Type} → RankQuery α ι → ι
  | _, .rank S => f S

@[simp] theorem oracleOf_rank {α : Type} (f : Finset α → ℕ) (S : Finset α) :
    oracleOf f (.rank S) = f S := rfl

/-- `ImplementsMatroid oracle M` states that `oracle` faithfully answers rank queries for finite
subsets of `M : Matroid α`, returning `(M.eRk (S : Set α)).toNat`. -/
@[expose] def ImplementsMatroid {α : Type} (oracle : {ι : Type} → RankQuery α ι → ι)
    (M : Matroid α) : Prop :=
  ∀ S : Finset α, oracle (.rank S) = (M.eRk (S : Set α)).toNat

/-- Classical rank oracle associated with an arbitrary `M : Matroid α`. -/
noncomputable def matroidOracle {α : Type} (M : Matroid α) : {ι : Type} → RankQuery α ι → ι :=
  oracleOf fun S ↦ (M.eRk (S : Set α)).toNat

theorem implementsMatroid_matroidOracle {α : Type} (M : Matroid α) :
    ImplementsMatroid (matroidOracle M) M := fun _ ↦ rfl

/-- Translate an `IndepQuery α` into a 1-query `FreeM (RankQuery α)` program testing
`rank S == S.card`. -/
@[expose] def indepToRank {α : Type} : {ι : Type} → IndepQuery α ι → FreeM (RankQuery α) ι
  | _, .indep S => do
    let r ← RankQuery.ask S
    pure (decide (r = S.card))

theorem eval_indepToRank_iff {α : Type} {M : Matroid α}
    {oracle : {ι : Type} → RankQuery α ι → ι} (hM : ImplementsMatroid oracle M) (S : Finset α) :
    (indepToRank (.indep S)).eval oracle = true ↔ M.Indep (S : Set α) := by
  simp only [indepToRank, FreeM.eval_bind, eval_ask, FreeM.eval_pure, decide_eq_true_eq, hM S]
  have hfin : (S : Set α).Finite := S.finite_toSet
  have hlt : M.eRk (S : Set α) ≠ ⊤ := (M.isRkFinite_of_finite hfin).eRk_lt_top.ne
  rw [← ENat.natCast_inj, ENat.natCast_toNat hlt, ← Set.encard_coe_eq_coe_finsetCard]
  exact (M.indep_iff_eRk_eq_encard_of_finite hfin).symm

/-- The independence oracle induced by a rank oracle via `indepToRank` implements `M`. -/
theorem implementsIndep_of_implementsRank {α : Type} {M : Matroid α}
    {oracle : {ι : Type} → RankQuery α ι → ι} (hM : ImplementsMatroid oracle M) :
    IndepQuery.ImplementsMatroid (fun q ↦ (indepToRank q).eval oracle) M := fun S ↦
  eval_indepToRank_iff hM S

@[simp] theorem countQueries_indepToRank {α : Type} (oracle : {ι : Type} → RankQuery α ι → ι)
    {ι : Type} (q : IndepQuery α ι) :
    (indepToRank q).countQueries oracle = 1 := by
  cases q
  simp [indepToRank]

end RankQuery

/-- Rank-oracle queries to two matroids: `.inl (.rank S)` queries `M₁` and `.inr (.rank S)`
queries `M₂`. -/
abbrev RankPairQuery (α : Type) (ι : Type) : Type := RankQuery α ι ⊕ RankQuery α ι

namespace RankPairQuery

/-- Query the rank of `S` in the first matroid. -/
abbrev ask₁ {α : Type} (S : Finset α) : FreeM (RankPairQuery α) ℕ :=
  FreeM.lift (.inl (.rank S))

/-- Query the rank of `S` in the second matroid. -/
abbrev ask₂ {α : Type} (S : Finset α) : FreeM (RankPairQuery α) ℕ :=
  FreeM.lift (.inr (.rank S))

/-- The first-matroid part of a pair rank oracle. -/
@[expose] def left {α : Type} (oracle : {ι : Type} → RankPairQuery α ι → ι) :
    {ι : Type} → RankQuery α ι → ι :=
  fun q ↦ oracle (.inl q)

/-- The second-matroid part of a pair rank oracle. -/
@[expose] def right {α : Type} (oracle : {ι : Type} → RankPairQuery α ι → ι) :
    {ι : Type} → RankQuery α ι → ι :=
  fun q ↦ oracle (.inr q)

/-- Combine two single-matroid rank oracles into a pair rank oracle. -/
@[expose] def pair {α : Type} (oracle₁ oracle₂ : {ι : Type} → RankQuery α ι → ι) :
    {ι : Type} → RankPairQuery α ι → ι
  | _, .inl q => oracle₁ q
  | _, .inr q => oracle₂ q

@[simp] theorem left_pair {α : Type} (oracle₁ oracle₂ : {ι : Type} → RankQuery α ι → ι)
    {ι : Type} (q : RankQuery α ι) : left (pair oracle₁ oracle₂) q = oracle₁ q := rfl

@[simp] theorem right_pair {α : Type} (oracle₁ oracle₂ : {ι : Type} → RankQuery α ι → ι)
    {ι : Type} (q : RankQuery α ι) : right (pair oracle₁ oracle₂) q = oracle₂ q := rfl

/-- Embed a single-matroid rank-query program into the first slot of `RankPairQuery`. -/
@[expose] def liftLeft {α β : Type} (p : FreeM (RankQuery α) β) : FreeM (RankPairQuery α) β :=
  p.liftM fun q ↦ FreeM.lift (.inl q)

/-- Embed a single-matroid rank-query program into the second slot of `RankPairQuery`. -/
@[expose] def liftRight {α β : Type} (p : FreeM (RankQuery α) β) : FreeM (RankPairQuery α) β :=
  p.liftM fun q ↦ FreeM.lift (.inr q)

@[simp] theorem eval_liftLeft {α β : Type} (oracle : {ι : Type} → RankPairQuery α ι → ι)
    (p : FreeM (RankQuery α) β) :
    (liftLeft p).eval oracle = p.eval (left oracle) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change (FreeM.lift (.inl op) >>= fun r ↦ liftLeft (cont r)).eval oracle = _
    rw [FreeM.eval_liftBind, ih]
    rfl

@[simp] theorem eval_liftRight {α β : Type} (oracle : {ι : Type} → RankPairQuery α ι → ι)
    (p : FreeM (RankQuery α) β) :
    (liftRight p).eval oracle = p.eval (right oracle) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change (FreeM.lift (.inr op) >>= fun r ↦ liftRight (cont r)).eval oracle = _
    rw [FreeM.eval_liftBind, ih]
    rfl

@[simp] theorem countQueries_liftLeft {α β : Type} (oracle : {ι : Type} → RankPairQuery α ι → ι)
    (p : FreeM (RankQuery α) β) :
    (liftLeft p).countQueries oracle = p.countQueries (left oracle) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change (FreeM.lift (.inl op) >>= fun r ↦ liftLeft (cont r)).countQueries oracle = _
    rw [FreeM.countQueries_liftBind, ih]
    rfl

@[simp] theorem countQueries_liftRight {α β : Type} (oracle : {ι : Type} → RankPairQuery α ι → ι)
    (p : FreeM (RankQuery α) β) :
    (liftRight p).countQueries oracle = p.countQueries (right oracle) := by
  induction p with
  | pure a => rfl
  | lift_bind op cont ih =>
    change (FreeM.lift (.inr op) >>= fun r ↦ liftRight (cont r)).countQueries oracle = _
    rw [FreeM.countQueries_liftBind, ih]
    rfl

end RankPairQuery

/-! ### Weight-splitting and maximum-weight bases -/

section WeightSplitting

variable {α β : Type*}

/-- A finite set `S : Finset α` is an `f`-maximum basis of `M` if `S` is a basis of `M` and
`∑ x ∈ R, f x ≤ ∑ x ∈ S, f x` for every finite basis `R` of `M`. -/
def IsMaxWeightBasis [AddCommMonoid β] [Preorder β]
    (M : Matroid α) (f : α → β) (S : Finset α) : Prop :=
  M.IsBase (S : Set α) ∧ ∀ R : Finset α, M.IsBase (R : Set α) → ∑ x ∈ R, f x ≤ ∑ x ∈ S, f x

theorem isMaxWeightBasis_iff [AddCommMonoid β] [Preorder β]
    {M : Matroid α} {f : α → β} {S : Finset α} :
    IsMaxWeightBasis M f S ↔
      M.IsBase (S : Set α) ∧ ∀ R : Finset α, M.IsBase (R : Set α) → ∑ x ∈ R, f x ≤ ∑ x ∈ S, f x :=
  Iff.rfl

theorem IsMaxWeightBasis.isBase [AddCommMonoid β] [Preorder β]
    {M : Matroid α} {f : α → β} {S : Finset α} (h : IsMaxWeightBasis M f S) :
    M.IsBase (S : Set α) := h.1

theorem IsMaxWeightBasis.indep [AddCommMonoid β] [Preorder β]
    {M : Matroid α} {f : α → β} {S : Finset α} (h : IsMaxWeightBasis M f S) :
    M.Indep (S : Set α) := h.1.indep

theorem IsMaxWeightBasis.sum_le [AddCommMonoid β] [Preorder β]
    {M : Matroid α} {f : α → β} {S R : Finset α}
    (h : IsMaxWeightBasis M f S) (hR : M.IsBase (R : Set α)) :
    ∑ x ∈ R, f x ≤ ∑ x ∈ S, f x := h.2 R hR

/-- Every single-element exchange from an `f`-maximum basis has non-increasing weight. -/
theorem IsMaxWeightBasis.le_of_exchange [DecidableEq α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {M : Matroid α} {f : α → β} {S : Finset α} (hS : IsMaxWeightBasis M f S)
    {x y : α} (hx : x ∈ S) (hy : y ∉ S)
    (hex : M.Indep ((insert y (S.erase x) : Finset α) : Set α)) :
    f y ≤ f x := by
  have hbase : M.IsBase ((insert y (S.erase x) : Finset α) : Set α) := by
    rw [Finset.coe_insert, Finset.coe_erase]
    exact hS.1.exchange_isBase_of_indep hy
      (by simpa [Finset.coe_insert, Finset.coe_erase] using hex)
  have hle := hS.2 (insert y (S.erase x)) hbase
  have hy_not_er : y ∉ S.erase x := fun h ↦ hy (Finset.mem_of_mem_erase h)
  rw [Finset.sum_insert hy_not_er, ← Finset.add_sum_erase _ _ hx] at hle
  exact le_of_add_le_add_right hle

/-- **Local exchange optimality characterization of maximum-weight bases**: a finite basis `S` of
`M` is `f`-maximum if and only if `f y ≤ f x` whenever `x ∈ S`, `y ∉ S`, and
`(S \ {x}) ∪ {y}` is independent in `M`. -/
theorem isMaxWeightBasis_iff_forall_exchange [DecidableEq α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {M : Matroid α} {f : α → β} {S : Finset α} (hS : M.IsBase (S : Set α)) :
    IsMaxWeightBasis M f S ↔
      ∀ x ∈ S, ∀ y, y ∉ S → M.Indep ((insert y (S.erase x) : Finset α) : Set α) → f y ≤ f x := by
  constructor
  · intro hmax x hx y hy hex
    exact hmax.le_of_exchange hx hy hex
  · intro hex
    refine ⟨hS, fun R hR ↦ ?_⟩
    -- Induction on `|R \ S|` using strong (symmetric) basis exchange.
    suffices ∀ k (R : Finset α), M.IsBase (R : Set α) → (R \ S).card = k →
        ∑ z ∈ R, f z ≤ ∑ z ∈ S, f z from this (R \ S).card R hR rfl
    intro k
    induction k with
    | zero =>
      intro R hR hcard
      have hRS : R ⊆ S := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hcard)
      have heq : (R : Set α) = (S : Set α) :=
        hR.eq_of_subset_indep hS.indep (Finset.coe_subset.mpr hRS)
      rw [Finset.coe_inj.mp heq]
    | succ k ih =>
      intro R hR hcard
      have hne : (R \ S).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyRS⟩ := hne
      have hyR : y ∈ R := (Finset.mem_sdiff.mp hyRS).1
      have hyS : y ∉ S := (Finset.mem_sdiff.mp hyRS).2
      obtain ⟨x, hxSR, hbaseR', hbaseS'⟩ := hR.symmetric_exchange hS ⟨hyR, hyS⟩
      have hxS : x ∈ S := hxSR.1
      have hxR : x ∉ R := hxSR.2
      have hS'_ind : M.Indep ((insert y (S.erase x) : Finset α) : Set α) := by
        simpa [Finset.coe_insert, Finset.coe_erase] using hbaseS'.indep
      have hfyx : f y ≤ f x := hex x hxS y hyS hS'_ind
      let R' : Finset α := insert x (R.erase y)
      have hR'_base : M.IsBase (R' : Set α) := by
        simpa [R', Finset.coe_insert, Finset.coe_erase] using hbaseR'
      have hR'_sdiff : R' \ S = (R \ S).erase y := by
        ext z
        simp only [R', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        by_cases hzx : z = x
        · subst hzx; simp [hxS]
        · simp [hzx]
          tauto
      have hR'_card : (R' \ S).card = k := by
        rw [hR'_sdiff, Finset.card_erase_of_mem hyRS, hcard]
        omega
      have hih := ih R' hR'_base hR'_card
      have hx_not_er : x ∉ R.erase y := fun h ↦ hxR (Finset.mem_of_mem_erase h)
      have hsumR' : ∑ z ∈ R', f z = f x + ∑ z ∈ R.erase y, f z :=
        Finset.sum_insert hx_not_er
      have hsumR : f y + ∑ z ∈ R.erase y, f z = ∑ z ∈ R, f z :=
        Finset.add_sum_erase R f hyR
      calc ∑ z ∈ R, f z = f y + ∑ z ∈ R.erase y, f z := hsumR.symm
        _ ≤ f x + ∑ z ∈ R.erase y, f z := add_le_add_left hfyx _
        _ = ∑ z ∈ R', f z := hsumR'.symm
        _ ≤ ∑ z ∈ S, f z := hih

/-- `(w₁, w₂)` is an `ε`-splitting of `w` on `V` (`main.tex:319-321`):
`w x ≤ w₁ x + w₂ x ≤ w x + ε` for every `x ∈ V`. -/
def IsEpsSplitting [AddCommMonoid β] [Preorder β]
    (V : Finset α) (w : α → β) (ε : β) (w₁ w₂ : α → β) : Prop :=
  ∀ x ∈ V, w x ≤ w₁ x + w₂ x ∧ w₁ x + w₂ x ≤ w x + ε

theorem isEpsSplitting_iff [AddCommMonoid β] [Preorder β]
    {V : Finset α} {w : α → β} {ε : β} {w₁ w₂ : α → β} :
    IsEpsSplitting V w ε w₁ w₂ ↔ ∀ x ∈ V, w x ≤ w₁ x + w₂ x ∧ w₁ x + w₂ x ≤ w x + ε := Iff.rfl

/-- `(w₁, w₂, S₁, S₂)` is an `ε`-partial-solution of `w` for `(M₁, M₂)` on `V`
(`main.tex:322-325`): `(w₁, w₂)` is an `ε`-splitting of `w`, `S₁` is a `w₁`-maximum basis of `M₁`,
and `S₂` is a `w₂`-maximum basis of `M₂`. -/
def IsEpsPartialSolution [AddCommMonoid β] [Preorder β]
    (M₁ M₂ : Matroid α) (V : Finset α) (w : α → β) (ε : β)
    (w₁ w₂ : α → β) (S₁ S₂ : Finset α) : Prop :=
  IsEpsSplitting V w ε w₁ w₂ ∧ IsMaxWeightBasis M₁ w₁ S₁ ∧ IsMaxWeightBasis M₂ w₂ S₂

theorem isEpsPartialSolution_iff [AddCommMonoid β] [Preorder β]
    {M₁ M₂ : Matroid α} {V : Finset α} {w : α → β} {ε : β}
    {w₁ w₂ : α → β} {S₁ S₂ : Finset α} :
    IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S₁ S₂ ↔
      IsEpsSplitting V w ε w₁ w₂ ∧ IsMaxWeightBasis M₁ w₁ S₁ ∧ IsMaxWeightBasis M₂ w₂ S₂ := Iff.rfl

/-- `(w₁, w₂, S)` is an `ε`-solution of `w` for `(M₁, M₂)` on `V` (`main.tex:328`):
an `ε`-partial-solution with `S₁ = S₂ = S`. -/
def IsEpsSolution [AddCommMonoid β] [Preorder β]
    (M₁ M₂ : Matroid α) (V : Finset α) (w : α → β) (ε : β)
    (w₁ w₂ : α → β) (S : Finset α) : Prop :=
  IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S S

theorem isEpsSolution_iff [AddCommMonoid β] [Preorder β]
    {M₁ M₂ : Matroid α} {V : Finset α} {w : α → β} {ε : β}
    {w₁ w₂ : α → β} {S : Finset α} :
    IsEpsSolution M₁ M₂ V w ε w₁ w₂ S ↔
      IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S S := Iff.rfl

theorem IsEpsSolution.isPartial [AddCommMonoid β] [Preorder β]
    {M₁ M₂ : Matroid α} {V : Finset α} {w : α → β} {ε : β}
    {w₁ w₂ : α → β} {S : Finset α}
    (h : IsEpsSolution M₁ M₂ V w ε w₁ w₂ S) :
    IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S S := h

theorem IsEpsPartialSolution.commonIndep_inter [DecidableEq α] [AddCommMonoid β] [Preorder β]
    {M₁ M₂ : Matroid α} {V : Finset α} {w : α → β} {ε : β}
    {w₁ w₂ : α → β} {S₁ S₂ : Finset α}
    (h : IsEpsPartialSolution M₁ M₂ V w ε w₁ w₂ S₁ S₂) :
    IsCommonIndep M₁ M₂ (S₁ ∩ S₂) := by
  refine ⟨h.2.1.indep.subset ?_, h.2.2.indep.subset ?_⟩
  · exact Finset.coe_subset.mpr Finset.inter_subset_left
  · exact Finset.coe_subset.mpr Finset.inter_subset_right

/-- Any two finite bases of the same matroid have the same cardinality. -/
theorem isBase_card_eq {M : Matroid α} {B₁ B₂ : Finset α}
    (h₁ : M.IsBase (B₁ : Set α)) (h₂ : M.IsBase (B₂ : Set α)) :
    B₁.card = B₂.card := by
  have henc := h₁.encard_eq_encard_of_isBase h₂
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at henc
  exact Nat.cast_injective henc

/-- For an `ε`-solution `(w₁, w₂, S*)` with integer weights `w` and `r · ε < 1`, `S*` maximizes
`w(S)` over all common bases `S` of `M₁` and `M₂` (`main.tex:400-403`). -/
theorem IsEpsSolution.isMaxWeightCommonBasis_of_mul_lt_one
    [Field β] [LinearOrder β] [IsStrictOrderedRing β]
    {M₁ M₂ : Matroid α} {V : Finset α} {w : α → ℤ} {ε : β}
    {w₁ w₂ : α → β} {S_opt : Finset α}
    (hV₁ : M₁.E = (V : Set α))
    (hsol : IsEpsSolution M₁ M₂ V (fun x ↦ (w x : β)) ε w₁ w₂ S_opt)
    (hε : (S_opt.card : β) * ε < 1)
    {S : Finset α} (hS₁ : M₁.IsBase (S : Set α)) (hS₂ : M₂.IsBase (S : Set α)) :
    ∑ x ∈ S, w x ≤ ∑ x ∈ S_opt, w x := by
  have hSV : S ⊆ V := by
    rw [← Finset.coe_subset, ← hV₁]
    exact hS₁.subset_ground
  have hSoptV : S_opt ⊆ V := by
    rw [← Finset.coe_subset, ← hV₁]
    exact hsol.2.1.isBase.subset_ground
  have h1 : ∑ x ∈ S, (w x : β) ≤ ∑ x ∈ S, (w₁ x + w₂ x) :=
    Finset.sum_le_sum fun x hx ↦ (hsol.1 x (hSV hx)).1
  have h2 : ∑ x ∈ S, (w₁ x + w₂ x) ≤ ∑ x ∈ S_opt, (w₁ x + w₂ x) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    exact add_le_add (hsol.2.1.sum_le hS₁) (hsol.2.2.sum_le hS₂)
  have h3 : ∑ x ∈ S_opt, (w₁ x + w₂ x) ≤ ∑ x ∈ S_opt, ((w x : β) + ε) :=
    Finset.sum_le_sum fun x hx ↦ (hsol.1 x (hSoptV hx)).2
  have h4 : ∑ x ∈ S_opt, ((w x : β) + ε) = ∑ x ∈ S_opt, (w x : β) + (S_opt.card : β) * ε := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hcast : ∀ T : Finset α, ((∑ x ∈ T, w x : ℤ) : β) = ∑ x ∈ T, (w x : β) := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => simp [Finset.sum_cons, ih]
  have hlt : ((∑ x ∈ S, w x : ℤ) : β) < ((∑ x ∈ S_opt, w x + 1 : ℤ) : β) := by
    rw [hcast S, Int.cast_add, Int.cast_one, hcast S_opt]
    linarith
  have hltZ : ∑ x ∈ S, w x < ∑ x ∈ S_opt, w x + 1 := Int.cast_lt.mp hlt
  omega

end WeightSplitting

/-! ### Weighted exchange directed multi-graph `G_{w^ε, S}` -/

section ExchangeGraph

variable {α β : Type*}

/-- Tag distinguishing `E₁`-edges (`M₁` exchanges) from `E₂`-edges (`M₂` exchanges) in the
directed multi-graph `G_{w^ε, S}` (`main.tex:492-502`). -/
inductive ExchEdgeKind where
  /-- Edge in `E₁` (`x ∈ S₁ → y ∉ S₁`, `(S₁ \ {x}) ∪ {y} ∈ I₁`). -/
  | e1
  /-- Edge in `E₂` (`y ∉ S₂ → x ∈ S₂`, `(S₂ \ {x}) ∪ {y} ∈ I₂`). -/
  | e2
  deriving DecidableEq, Repr

/-- A directed edge inside `V` in the exchange multi-graph `G_{w^ε, S}`, tagged with its edge set
`E₁` or `E₂`. -/
@[ext]
structure ExchEdge (α : Type*) where
  /-- Tail (source) vertex of the edge. -/
  tail : α
  /-- Head (target) vertex of the edge. -/
  head : α
  /-- Which matroid exchange set (`E₁` or `E₂`) the edge belongs to. -/
  kind : ExchEdgeKind
  deriving DecidableEq

/-- Membership of `e` in `E₁ ∪ E₂` of the exchange multi-graph `G_{w^ε, S}` (`main.tex:495-499`). -/
def IsExchEdge [DecidableEq α] (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α) (e : ExchEdge α) : Prop :=
  match e.kind with
  | .e1 =>
    e.tail ∈ S₁ ∧ e.head ∈ V \ S₁ ∧
      M₁.Indep ((insert e.head (S₁.erase e.tail) : Finset α) : Set α)
  | .e2 =>
    e.tail ∈ V \ S₂ ∧ e.head ∈ S₂ ∧
      M₂.Indep ((insert e.tail (S₂.erase e.head) : Finset α) : Set α)

theorem isExchEdge_e1_iff [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {u v : α} :
    IsExchEdge M₁ M₂ V S₁ S₂ ⟨u, v, .e1⟩ ↔
      u ∈ S₁ ∧ v ∈ V \ S₁ ∧ M₁.Indep ((insert v (S₁.erase u) : Finset α) : Set α) := Iff.rfl

theorem isExchEdge_e2_iff [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {u v : α} :
    IsExchEdge M₁ M₂ V S₁ S₂ ⟨u, v, .e2⟩ ↔
      u ∈ V \ S₂ ∧ v ∈ S₂ ∧ M₂.Indep ((insert u (S₂.erase v) : Finset α) : Set α) := Iff.rfl

/-- Edge weight in `G_{w^ε, S}` (`main.tex:496-499`): `w₁ u - w₁ v` for `e1` and `w₂ v - w₂ u`
for `e2`. -/
def exchEdgeWeight [Sub β] (w₁ w₂ : α → β) (e : ExchEdge α) : β :=
  match e.kind with
  | .e1 => w₁ e.tail - w₁ e.head
  | .e2 => w₂ e.head - w₂ e.tail

@[simp] theorem exchEdgeWeight_e1 [Sub β] (w₁ w₂ : α → β) (u v : α) :
    exchEdgeWeight w₁ w₂ ⟨u, v, .e1⟩ = w₁ u - w₁ v := by rfl

@[simp] theorem exchEdgeWeight_e2 [Sub β] (w₁ w₂ : α → β) (u v : α) :
    exchEdgeWeight w₁ w₂ ⟨u, v, .e2⟩ = w₂ v - w₂ u := by rfl

/-- All edge weights in `G_{w^ε, S}` are nonnegative when `S₁, S₂` are `w₁, w₂`-maximum bases
(`main.tex:504-505`). -/
theorem exchEdgeWeight_nonneg [DecidableEq α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {e : ExchEdge α} (he : IsExchEdge M₁ M₂ V S₁ S₂ e) :
    0 ≤ exchEdgeWeight w₁ w₂ e := by
  cases hk : e.kind with
  | e1 =>
    simp only [IsExchEdge, hk] at he
    simp only [exchEdgeWeight, hk, sub_nonneg]
    exact hS₁.le_of_exchange he.1 (Finset.mem_sdiff.mp he.2.1).2 he.2.2
  | e2 =>
    simp only [IsExchEdge, hk] at he
    simp only [exchEdgeWeight, hk, sub_nonneg]
    exact hS₂.le_of_exchange he.2.1 (Finset.mem_sdiff.mp he.1).2 he.2.2

/-- The endpoint reached by starting at `v₀` and following `edges`. -/
def walkEnd (v₀ : α) (edges : List (ExchEdge α)) : α :=
  match edges.getLast? with
  | none => v₀
  | some e => e.head

@[simp] theorem walkEnd_nil (v₀ : α) : walkEnd v₀ [] = v₀ := by rfl

theorem walkEnd_cons (v₀ : α) (e : ExchEdge α) (es : List (ExchEdge α)) :
    walkEnd v₀ (e :: es) = walkEnd e.head es := by
  cases es with
  | nil => rfl
  | cons e' es' =>
    simp only [walkEnd, List.getLast?_cons_cons]
    have hne : e' :: es' ≠ [] := List.cons_ne_nil e' es'
    rw [List.getLast?_eq_some_getLast hne]

/-- The vertex list visited by starting at `v₀` and following `edges`. -/
def walkVertices (v₀ : α) (edges : List (ExchEdge α)) : List α :=
  v₀ :: edges.map ExchEdge.head

@[simp] theorem walkVertices_nil (v₀ : α) : walkVertices v₀ [] = [v₀] := by rfl

theorem walkVertices_cons (v₀ : α) (e : ExchEdge α) (es : List (ExchEdge α)) :
    walkVertices v₀ (e :: es) = v₀ :: walkVertices e.head es := by rfl

theorem walkVertices_eq (v₀ : α) (edges : List (ExchEdge α)) :
    walkVertices v₀ edges = v₀ :: edges.map ExchEdge.head := by rfl

@[simp] theorem length_walkVertices (v₀ : α) (edges : List (ExchEdge α)) :
    (walkVertices v₀ edges).length = edges.length + 1 := by
  simp [walkVertices]

/-- Total weight of a walk's edges in `G_{w^ε, S}`. -/
def walkWeight [AddCommMonoid β] [Sub β] (w₁ w₂ : α → β) (edges : List (ExchEdge α)) : β :=
  (edges.map (exchEdgeWeight w₁ w₂)).sum

@[simp] theorem walkWeight_nil [AddCommMonoid β] [Sub β] (w₁ w₂ : α → β) :
    walkWeight w₁ w₂ [] = 0 := by rfl

@[simp] theorem walkWeight_cons [AddCommMonoid β] [Sub β] (w₁ w₂ : α → β)
    (e : ExchEdge α) (es : List (ExchEdge α)) :
    walkWeight w₁ w₂ (e :: es) = exchEdgeWeight w₁ w₂ e + walkWeight w₁ w₂ es := by rfl

@[simp] theorem walkWeight_append [AddCommMonoid β] [Sub β] (w₁ w₂ : α → β)
    (es₁ es₂ : List (ExchEdge α)) :
    walkWeight w₁ w₂ (es₁ ++ es₂) = walkWeight w₁ w₂ es₁ + walkWeight w₁ w₂ es₂ := by
  simp [walkWeight]

/-- `IsValidWalk M₁ M₂ V S₁ S₂ v₀ edges` asserts that starting from `v₀ ∈ V`, the edge list
`edges` forms a valid directed walk in `G_{w^ε, S}` (all edges in `E₁ ∪ E₂`, consecutive
tail = previous head). -/
def IsValidWalk [DecidableEq α] (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α)
    (v₀ : α) : List (ExchEdge α) → Prop
  | [] => v₀ ∈ V
  | e :: es => v₀ ∈ V ∧ e.tail = v₀ ∧ IsExchEdge M₁ M₂ V S₁ S₂ e ∧
      IsValidWalk M₁ M₂ V S₁ S₂ e.head es

theorem isValidWalk_nil_iff [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {v₀ : α} :
    IsValidWalk M₁ M₂ V S₁ S₂ v₀ [] ↔ v₀ ∈ V := Iff.rfl

theorem isValidWalk_cons_iff [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {e : ExchEdge α} {es : List (ExchEdge α)} :
    IsValidWalk M₁ M₂ V S₁ S₂ v₀ (e :: es) ↔
      v₀ ∈ V ∧ e.tail = v₀ ∧ IsExchEdge M₁ M₂ V S₁ S₂ e ∧
        IsValidWalk M₁ M₂ V S₁ S₂ e.head es := Iff.rfl

theorem IsValidWalk.start_mem [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) :
    v₀ ∈ V := by
  cases es with
  | nil => exact h
  | cons _ _ => exact h.1

theorem IsValidWalk.end_mem [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) :
    walkEnd v₀ es ∈ V := by
  induction es generalizing v₀ with
  | nil => exact h
  | cons e es ih =>
    rw [walkEnd_cons]
    exact ih h.2.2.2

theorem IsValidWalk.all_edges [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) :
    ∀ e ∈ es, IsExchEdge M₁ M₂ V S₁ S₂ e := by
  induction es generalizing v₀ with
  | nil => intro _ he; exact absurd he (List.not_mem_nil)
  | cons e es ih =>
    intro e' he'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact h.2.2.1
    · exact ih h.2.2.2 e' hmem

theorem IsValidWalk.append [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es₁ es₂ : List (ExchEdge α)}
    (h₁ : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es₁)
    (h₂ : IsValidWalk M₁ M₂ V S₁ S₂ (walkEnd v₀ es₁) es₂) :
    IsValidWalk M₁ M₂ V S₁ S₂ v₀ (es₁ ++ es₂) := by
  induction es₁ generalizing v₀ with
  | nil => exact h₂
  | cons e es ih =>
    rw [walkEnd_cons] at h₂
    exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, ih h₁.2.2.2 h₂⟩

theorem IsValidWalk.walkEnd_append {v₀ : α}
    (es₁ es₂ : List (ExchEdge α)) :
    walkEnd v₀ (es₁ ++ es₂) = walkEnd (walkEnd v₀ es₁) es₂ := by
  induction es₁ generalizing v₀ with
  | nil => rfl
  | cons e es ih =>
    rw [List.cons_append, walkEnd_cons, walkEnd_cons, ih]

theorem IsValidWalk.walkWeight_nonneg [DecidableEq α]
    [AddCommGroup β] [PartialOrder β] [IsOrderedAddMonoid β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    (hS₁ : IsMaxWeightBasis M₁ w₁ S₁) (hS₂ : IsMaxWeightBasis M₂ w₂ S₂)
    {v₀ : α} {es : List (ExchEdge α)} (h : IsValidWalk M₁ M₂ V S₁ S₂ v₀ es) :
    0 ≤ walkWeight w₁ w₂ es := by
  induction es generalizing v₀ with
  | nil => simp
  | cons e es ih =>
    rw [walkWeight_cons]
    exact add_nonneg (exchEdgeWeight_nonneg hS₁ hS₂ h.2.2.1) (ih h.2.2.2)

/-- An `s`-to-`x` walk in `G_{w^ε, S}` (whose first internal vertex is `v₀ ∈ S₁ \ S₂` via the
zero-weight edge `(s, v₀) ∈ E_s`, ending at `x`). -/
def IsSXWalk [DecidableEq α] (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α)
    (x v₀ : α) (es : List (ExchEdge α)) : Prop :=
  v₀ ∈ S₁ \ S₂ ∧ IsValidWalk M₁ M₂ V S₁ S₂ v₀ es ∧ walkEnd v₀ es = x

theorem isSXWalk_iff [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {x v₀ : α} {es : List (ExchEdge α)} :
    IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es ↔
      v₀ ∈ S₁ \ S₂ ∧ IsValidWalk M₁ M₂ V S₁ S₂ v₀ es ∧ walkEnd v₀ es = x := Iff.rfl

/-- An `st`-walk (or `st`-path) in `G_{w^ε, S}` (`main.tex:526-535`): starts at `v₀ ∈ S₁ \ S₂`
via `E_s`, follows valid `E₁ ∪ E₂` edges `es`, and ends at `walkEnd v₀ es ∈ S₂ \ S₁` via `E_t`. -/
def IsSTPath [DecidableEq α] (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α)
    (v₀ : α) (es : List (ExchEdge α)) : Prop :=
  v₀ ∈ S₁ \ S₂ ∧ IsValidWalk M₁ M₂ V S₁ S₂ v₀ es ∧ walkEnd v₀ es ∈ S₂ \ S₁

theorem isSTPath_iff [DecidableEq α] {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α}
    {v₀ : α} {es : List (ExchEdge α)} :
    IsSTPath M₁ M₂ V S₁ S₂ v₀ es ↔
      v₀ ∈ S₁ \ S₂ ∧ IsValidWalk M₁ M₂ V S₁ S₂ v₀ es ∧ walkEnd v₀ es ∈ S₂ \ S₁ := Iff.rfl

/-- Lexicographic `(weight, edgeCount)` key used to define shortest paths with the least number of
edges (`main.tex:534, 560`). -/
abbrev LexKey (β : Type*) := β ×ₗ ℕ

/-- The lexicographic `(walkWeight, es.length)` cost of an `s`-to-`v` walk in `G_{w^ε, S}`. -/
def walkLexKey [AddCommMonoid β] [Sub β] (w₁ w₂ : α → β) (es : List (ExchEdge α)) : LexKey β :=
  toLex (walkWeight w₁ w₂ es, es.length)

theorem walkLexKey_eq [AddCommMonoid β] [Sub β] (w₁ w₂ : α → β) (es : List (ExchEdge α)) :
    walkLexKey w₁ w₂ es = toLex (walkWeight w₁ w₂ es, es.length) := by rfl

/-- `IsShortestSTPath` characterizes a shortest `st`-path in `G_{w^ε, S}` with the least number
of edges (`main.tex:534`). -/
def IsShortestSTPath [DecidableEq α] [AddCommMonoid β] [Sub β] [Preorder β]
    (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α) (w₁ w₂ : α → β)
    (v₀ : α) (es : List (ExchEdge α)) : Prop :=
  IsSTPath M₁ M₂ V S₁ S₂ v₀ es ∧
    ∀ u₀ es', IsSTPath M₁ M₂ V S₁ S₂ u₀ es' →
      walkLexKey w₁ w₂ es ≤ walkLexKey w₁ w₂ es'

theorem isShortestSTPath_iff [DecidableEq α] [AddCommMonoid β] [Sub β] [Preorder β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    {v₀ : α} {es : List (ExchEdge α)} :
    IsShortestSTPath M₁ M₂ V S₁ S₂ w₁ w₂ v₀ es ↔
      IsSTPath M₁ M₂ V S₁ S₂ v₀ es ∧
        ∀ u₀ es', IsSTPath M₁ M₂ V S₁ S₂ u₀ es' →
          walkLexKey w₁ w₂ es ≤ walkLexKey w₁ w₂ es' := Iff.rfl

/-- `IsShortestSXWalk` characterizes a shortest `sx`-walk in `G_{w^ε, S}` with the least number
of edges. -/
def IsShortestSXWalk [DecidableEq α] [AddCommMonoid β] [Sub β] [Preorder β]
    (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α) (w₁ w₂ : α → β)
    (x v₀ : α) (es : List (ExchEdge α)) : Prop :=
  IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es ∧
    ∀ u₀ es', IsSXWalk M₁ M₂ V S₁ S₂ x u₀ es' →
      walkLexKey w₁ w₂ es ≤ walkLexKey w₁ w₂ es'

theorem isShortestSXWalk_iff [DecidableEq α] [AddCommMonoid β] [Sub β] [Preorder β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ : α → β}
    {x v₀ : α} {es : List (ExchEdge α)} :
    IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es ↔
      IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es ∧
        ∀ u₀ es', IsSXWalk M₁ M₂ V S₁ S₂ x u₀ es' →
          walkLexKey w₁ w₂ es ≤ walkLexKey w₁ w₂ es' := Iff.rfl

/-- `IsValidDistPotential` captures exact shortest-path distances `d : α → β` on all vertices
reachable from `s`, together with the triangle inequality on every edge of `G_{w^ε, S}` (which
holds automatically when unreachable vertices are assigned any sufficiently large value `M_big`,
`main.tex:531-533`). -/
def IsValidDistPotential [DecidableEq α] [AddCommGroup β] [Preorder β]
    (M₁ M₂ : Matroid α) (V S₁ S₂ : Finset α) (w₁ w₂ : α → β) (d : α → β) : Prop :=
  (∀ x ∈ S₁ \ S₂, d x = 0) ∧
    (∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
      d e.tail + exchEdgeWeight w₁ w₂ e ≥ d e.head) ∧
    (∀ x ∈ V, ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es → d x ≤ walkWeight w₁ w₂ es) ∧
    (∀ x ∈ V, (∃ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es) →
      ∃ v₀ es, IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es ∧ walkWeight w₁ w₂ es = d x)

theorem isValidDistPotential_iff [DecidableEq α] [AddCommGroup β] [Preorder β]
    {M₁ M₂ : Matroid α} {V S₁ S₂ : Finset α} {w₁ w₂ d : α → β} :
    IsValidDistPotential M₁ M₂ V S₁ S₂ w₁ w₂ d ↔
      (∀ x ∈ S₁ \ S₂, d x = 0) ∧
        (∀ e : ExchEdge α, IsExchEdge M₁ M₂ V S₁ S₂ e →
          d e.tail + exchEdgeWeight w₁ w₂ e ≥ d e.head) ∧
        (∀ x ∈ V, ∀ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es → d x ≤ walkWeight w₁ w₂ es) ∧
        (∀ x ∈ V, (∃ v₀ es, IsSXWalk M₁ M₂ V S₁ S₂ x v₀ es) →
          ∃ v₀ es, IsShortestSXWalk M₁ M₂ V S₁ S₂ w₁ w₂ x v₀ es ∧ walkWeight w₁ w₂ es = d x) :=
  Iff.rfl

/-- Edges of `es` belonging to `E₁`, as a finset of tails and heads for augmentation
(`main.tex:537`). -/
def augSet₁ [DecidableEq α] (S₁ : Finset α) (es : List (ExchEdge α)) : Finset α :=
  (S₁ \ ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.tail).toFinset) ∪
    ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.head).toFinset

theorem augSet₁_eq [DecidableEq α] (S₁ : Finset α) (es : List (ExchEdge α)) :
    augSet₁ S₁ es =
      (S₁ \ ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.tail).toFinset) ∪
        ((es.filter (fun e ↦ e.kind == .e1)).map ExchEdge.head).toFinset := by rfl

/-- Augmented second basis `\hat{S}_2 = (S₂ \ head(P ∩ E₂)) ∪ tail(P ∩ E₂)` (`main.tex:539`). -/
def augSet₂ [DecidableEq α] (S₂ : Finset α) (es : List (ExchEdge α)) : Finset α :=
  (S₂ \ ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.head).toFinset) ∪
    ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.tail).toFinset

theorem augSet₂_eq [DecidableEq α] (S₂ : Finset α) (es : List (ExchEdge α)) :
    augSet₂ S₂ es =
      (S₂ \ ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.head).toFinset) ∪
        ((es.filter (fun e ↦ e.kind == .e2)).map ExchEdge.tail).toFinset := by rfl

/-- Dual-shifted first weight function `\hat{w}_1(x) = w₁(x) + d(x)` (`main.tex:542`). -/
def shiftWeight₁ [Add β] (w₁ d : α → β) : α → β := fun x ↦ w₁ x + d x

/-- Dual-shifted second weight function `\hat{w}_2(x) = w₂(x) - d(x)` (`main.tex:543`). -/
def shiftWeight₂ [Sub β] (w₂ d : α → β) : α → β := fun x ↦ w₂ x - d x

@[simp] theorem shiftWeight₁_apply [Add β] (w₁ d : α → β) (x : α) :
    shiftWeight₁ w₁ d x = w₁ x + d x := by rfl

@[simp] theorem shiftWeight₂_apply [Sub β] (w₂ d : α → β) (x : α) :
    shiftWeight₂ w₂ d x = w₂ x - d x := by rfl

/-- Shifting `(w₁, w₂)` by `(d, -d)` preserves the sum `w₁(x) + w₂(x)` and hence preserves
`ε`-splittings (`main.tex:579`). -/
theorem IsEpsSplitting.shift [AddCommGroup β] [Preorder β]
    {V : Finset α} {w : α → β} {ε : β} {w₁ w₂ : α → β} (d : α → β)
    (h : IsEpsSplitting V w ε w₁ w₂) :
    IsEpsSplitting V w ε (shiftWeight₁ w₁ d) (shiftWeight₂ w₂ d) := by
  intro x hx
  simpa [shiftWeight₁, shiftWeight₂, add_add_sub_cancel, add_sub_assoc] using h x hx

end ExchangeGraph

end Papers.arxiv_2212_00508
