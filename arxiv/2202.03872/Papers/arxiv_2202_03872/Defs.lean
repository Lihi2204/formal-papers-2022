module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingli Ran, Yaoyao Zhang, Zhao Zhang, "A
   parallel algorithm for minimum weight set cover with small neighborhood property",
   arXiv:2202.03872, https://arxiv.org/abs/2202.03872. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Minimum Weight Set Cover with Small Neighborhood Cover Property — Core Definitions

Core structures and definitions for the formalization of Ran, Zhang, and Zhang,
"A parallel algorithm for minimum weight set cover with small neighborhood property"
(`arXiv:2202.03872`), covering Section 2 (Preliminaries, `main.tex:117-176`) and the
LP / dual LP formulation of Section 3.1 (`main.tex:199-226`).

## Main definitions

* `Papers.arxiv_2202_03872.SetSystem` and `WeightedSetSystem`: finite set systems `(X, S)`
  and weighted set systems `(X, S, w)` (`main.tex:117-119`).
* `Papers.arxiv_2202_03872.coverUnion`, `neighborhood`, `commonSets`, `neighborGraph`:
  covered-element union `U(S')`, incident sets `N_{S'}(e)`, common sets `R_{S'}(e, e')`,
  and the neighbor adjacency graph (`main.tex:118-124`, `eq1220`).
* `Papers.arxiv_2202_03872.SetSystem.IsPrimalFeasible`,
  `WeightedSetSystem.IsDualFeasible`, `WeightedSetSystem.weak_duality`:
  LP relaxation (`1-2`), dual LP (`1-3`), and weak duality (`main.tex:209-226, 582`).
* `Papers.arxiv_2202_03872.restrictedNeighborhood`, `IsBaseGroupSet`, `IsTauCollapsible`,
  `IsTauSNCElement`, `SetSystem.HasTauSNC`: `τ`-collapsibility, base group sets, and the
  `τ`-SNC property (`main.tex:163-176`).
-/

public section

namespace Papers.arxiv_2202_03872

open scoped BigOperators

section BasicStructures

variable {α : Type*}

/-- A finite set system `(X, S)` consisting of a finite ground set `ground` (`X`) and a finite
collection `sets` (`S`) of finite subsets (`main.tex:117-119`). -/
@[ext]
structure SetSystem (α : Type*) where
  /-- The finite ground set `X`. -/
  ground : Finset α
  /-- The finite collection `S` of subsets. -/
  sets : Finset (Finset α)

/-- A finite weighted set system `(X, S, w)` extending `SetSystem` with a real weight function
`weight` (`main.tex:117-119`). -/
@[ext]
structure WeightedSetSystem (α : Type*) extends SetSystem α where
  /-- The weight function `w` on sets. -/
  weight : Finset α → ℝ

/-- Total weight `w(C) = ∑_{S ∈ C} w(S)` of a subcollection `C` (`main.tex:118`). -/
def WeightedSetSystem.coverWeight (G : WeightedSetSystem α) (C : Finset (Finset α)) : ℝ :=
  ∑ S ∈ C, G.weight S

/-- Sum formula for `coverWeight`. -/
theorem WeightedSetSystem.coverWeight_eq_sum (G : WeightedSetSystem α) (C : Finset (Finset α)) :
    G.coverWeight C = ∑ S ∈ C, G.weight S := by
  unfold coverWeight
  rfl

@[simp]
theorem WeightedSetSystem.coverWeight_empty (G : WeightedSetSystem α) :
    G.coverWeight ∅ = 0 := by
  simp [coverWeight]

/-- Monotonicity of `coverWeight` under subset inclusion and nonnegativity. -/
theorem WeightedSetSystem.coverWeight_mono (G : WeightedSetSystem α)
    {C₁ C₂ : Finset (Finset α)} (hsub : C₁ ⊆ C₂) (hw : ∀ S ∈ C₂, 0 ≤ G.weight S) :
    G.coverWeight C₁ ≤ G.coverWeight C₂ := by
  unfold coverWeight
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun S hS _ => hw S hS

/-- Nonnegativity of `coverWeight` when weights on `C` are nonnegative. -/
theorem WeightedSetSystem.coverWeight_nonneg (G : WeightedSetSystem α)
    {C : Finset (Finset α)} (hw : ∀ S ∈ C, 0 ≤ G.weight S) :
    0 ≤ G.coverWeight C :=
  Finset.sum_nonneg hw

/-- Two elements `e` and `e'` are neighbors in `C` if some set `S ∈ C` contains both
(`main.tex:121-124`, `eq1220`). -/
def AreNeighbors (C : Finset (Finset α)) (e e' : α) : Prop :=
  ∃ S ∈ C, e ∈ S ∧ e' ∈ S

/-- Characterization of `AreNeighbors`. -/
theorem areNeighbors_iff {C : Finset (Finset α)} {e e' : α} :
    AreNeighbors C e e' ↔ ∃ S ∈ C, e ∈ S ∧ e' ∈ S :=
  Iff.rfl

/-- `AreNeighbors` is symmetric. -/
theorem areNeighbors_symm {C : Finset (Finset α)} {e e' : α} (h : AreNeighbors C e e') :
    AreNeighbors C e' e := by
  obtain ⟨S, hS, he, he'⟩ := h
  exact ⟨S, hS, he', he⟩

/-- The simple graph on `α` whose edges join distinct elements that are neighbors in `C`
(`main.tex:272`, `eq1216`). -/
def neighborGraph (C : Finset (Finset α)) : SimpleGraph α where
  Adj u v := u ≠ v ∧ AreNeighbors C u v
  symm := ⟨fun _ _ h => ⟨h.1.symm, areNeighbors_symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `neighborGraph`. -/
theorem neighborGraph_adj_iff {C : Finset (Finset α)} {u v : α} :
    (neighborGraph C).Adj u v ↔ u ≠ v ∧ ∃ S ∈ C, u ∈ S ∧ v ∈ S :=
  Iff.rfl

/-- Monotonicity of `IsIndepSet` when shrinking `C`. -/
theorem isIndepSet_neighborGraph_anti {C₁ C₂ : Finset (Finset α)} {I : Set α}
    (hsub : C₁ ⊆ C₂) (hI : (neighborGraph C₂).IsIndepSet I) :
    (neighborGraph C₁).IsIndepSet I := by
  intro u hu v hv huv hadj
  obtain ⟨hne, S, hS, huS, hvS⟩ := hadj
  exact hI hu hv huv ⟨hne, S, hsub hS, huS, hvS⟩

end BasicStructures

section SetSystems

variable {α : Type*} [DecidableEq α]

/-- Subadditivity of `coverWeight` over unions under nonnegativity. -/
theorem WeightedSetSystem.coverWeight_union_le (G : WeightedSetSystem α)
    {C₁ C₂ : Finset (Finset α)} (hw : ∀ S ∈ C₁ ∪ C₂, 0 ≤ G.weight S) :
    G.coverWeight (C₁ ∪ C₂) ≤ G.coverWeight C₁ + G.coverWeight C₂ := by
  unfold coverWeight
  have h := Finset.sum_union_inter (s₁ := C₁) (s₂ := C₂) (f := G.weight)
  have hinter : 0 ≤ ∑ S ∈ C₁ ∩ C₂, G.weight S :=
    Finset.sum_nonneg fun S hS => hw S (Finset.mem_union_left _ (Finset.mem_inter.mp hS).1)
  linarith

/-- The set of elements covered by a subcollection `C`, denoted `U(C) = ⋃_{S ∈ C} S`
(`main.tex:118`). -/
def coverUnion (C : Finset (Finset α)) : Finset α :=
  C.biUnion id

/-- Membership characterization for `coverUnion`. -/
theorem mem_coverUnion_iff {C : Finset (Finset α)} {e : α} :
    e ∈ coverUnion C ↔ ∃ S ∈ C, e ∈ S := by
  simp [coverUnion]

@[simp]
theorem coverUnion_empty : coverUnion (∅ : Finset (Finset α)) = ∅ := by
  simp [coverUnion]

@[simp]
theorem coverUnion_singleton (S : Finset α) : coverUnion ({S} : Finset (Finset α)) = S := by
  simp [coverUnion]

@[simp]
theorem coverUnion_union (C₁ C₂ : Finset (Finset α)) :
    coverUnion (C₁ ∪ C₂) = coverUnion C₁ ∪ coverUnion C₂ := by
  simp [coverUnion, Finset.union_biUnion]

@[simp]
theorem coverUnion_insert (S : Finset α) (C : Finset (Finset α)) :
    coverUnion (insert S C) = S ∪ coverUnion C := by
  simp [coverUnion]

/-- Monotonicity of `coverUnion` in the subcollection. -/
@[gcongr]
theorem coverUnion_mono {C₁ C₂ : Finset (Finset α)} (h : C₁ ⊆ C₂) :
    coverUnion C₁ ⊆ coverUnion C₂ := by
  intro e he
  rw [mem_coverUnion_iff] at he ⊢
  obtain ⟨S, hS, heS⟩ := he
  exact ⟨S, h hS, heS⟩

/-- A subcollection `C ⊆ G.sets` is a feasible set cover of `G` if `G.ground ⊆ coverUnion C`
(`main.tex:118`). -/
def SetSystem.IsCover (G : SetSystem α) (C : Finset (Finset α)) : Prop :=
  C ⊆ G.sets ∧ G.ground ⊆ coverUnion C

/-- Characterization of `SetSystem.IsCover`. -/
theorem SetSystem.isCover_iff (G : SetSystem α) (C : Finset (Finset α)) :
    G.IsCover C ↔ C ⊆ G.sets ∧ ∀ e ∈ G.ground, ∃ S ∈ C, e ∈ S := by
  constructor
  · rintro ⟨hsub, hcov⟩
    exact ⟨hsub, fun e he => mem_coverUnion_iff.mp (hcov he)⟩
  · rintro ⟨hsub, hcov⟩
    exact ⟨hsub, fun e he => mem_coverUnion_iff.mpr (hcov e he)⟩

/-- A feasible set cover is a subcollection of `G.sets`. -/
theorem SetSystem.IsCover.subset {G : SetSystem α} {C : Finset (Finset α)} (hC : G.IsCover C) :
    C ⊆ G.sets :=
  hC.1

/-- A feasible set cover covers `G.ground`. -/
theorem SetSystem.IsCover.ground_subset {G : SetSystem α} {C : Finset (Finset α)}
    (hC : G.IsCover C) : G.ground ⊆ coverUnion C :=
  hC.2

/-- Constructor for `SetSystem.IsCover`. -/
theorem SetSystem.isCover_of_subset_coverUnion {G : SetSystem α} {C : Finset (Finset α)}
    (hsub : C ⊆ G.sets) (hcov : G.ground ⊆ coverUnion C) : G.IsCover C :=
  ⟨hsub, hcov⟩

/-- A set system is coverable if its full set collection covers the ground set. -/
def SetSystem.Coverable (G : SetSystem α) : Prop :=
  G.ground ⊆ coverUnion G.sets

/-- Characterization of `SetSystem.Coverable`. -/
theorem SetSystem.coverable_iff (G : SetSystem α) :
    G.Coverable ↔ G.ground ⊆ coverUnion G.sets :=
  Iff.rfl

/-- A set system is coverable iff it admits some feasible set cover. -/
theorem SetSystem.coverable_iff_exists_isCover (G : SetSystem α) :
    G.Coverable ↔ ∃ C, G.IsCover C := by
  constructor
  · intro h
    exact ⟨G.sets, Finset.Subset.rfl, h⟩
  · rintro ⟨C, hsub, hcov⟩
    exact hcov.trans (coverUnion_mono hsub)

/-- The finite set of all feasible covers of `G`. -/
def SetSystem.feasibleCovers (G : SetSystem α) : Finset (Finset (Finset α)) :=
  G.sets.powerset.filter fun C => G.ground ⊆ coverUnion C

/-- Membership in `G.feasibleCovers` characterizes `G.IsCover`. -/
theorem SetSystem.mem_feasibleCovers_iff (G : SetSystem α) (C : Finset (Finset α)) :
    C ∈ G.feasibleCovers ↔ G.IsCover C := by
  simp [feasibleCovers, IsCover]

/-- `G.feasibleCovers` is nonempty iff `G.Coverable`. -/
theorem SetSystem.feasibleCovers_nonempty_iff (G : SetSystem α) :
    G.feasibleCovers.Nonempty ↔ G.Coverable := by
  rw [SetSystem.coverable_iff_exists_isCover]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨C, (G.mem_feasibleCovers_iff C).mp hC⟩
  · rintro ⟨C, hC⟩
    exact ⟨C, (G.mem_feasibleCovers_iff C).mpr hC⟩

/-- Minimum weight of a feasible set cover of `G` (and `0` when `G` is not coverable)
(`main.tex:117-119`, `1-1`). -/
noncomputable def WeightedSetSystem.optCoverWeight (G : WeightedSetSystem α) : ℝ :=
  if h : G.toSetSystem.feasibleCovers.Nonempty then
    G.toSetSystem.feasibleCovers.inf' h G.coverWeight
  else 0

/-- Every feasible cover has weight at least `G.optCoverWeight`. -/
theorem WeightedSetSystem.optCoverWeight_le (G : WeightedSetSystem α)
    {C : Finset (Finset α)} (hC : G.IsCover C) :
    G.optCoverWeight ≤ G.coverWeight C := by
  have hmem : C ∈ G.toSetSystem.feasibleCovers := (G.toSetSystem.mem_feasibleCovers_iff C).mpr hC
  have hne : G.toSetSystem.feasibleCovers.Nonempty := ⟨C, hmem⟩
  simp only [optCoverWeight, hne, ↓reduceDIte]
  exact Finset.inf'_le G.coverWeight hmem

/-- Every coverable weighted set system attains `G.optCoverWeight` at an optimal cover `B*`. -/
theorem WeightedSetSystem.exists_optimal_cover (G : WeightedSetSystem α)
    (hcov : G.Coverable) :
    ∃ B : Finset (Finset α), G.IsCover B ∧ G.coverWeight B = G.optCoverWeight := by
  have hne : G.toSetSystem.feasibleCovers.Nonempty :=
    G.toSetSystem.feasibleCovers_nonempty_iff.mpr hcov
  obtain ⟨B, hBmem, hBmin⟩ :=
    Finset.exists_mem_eq_inf' hne G.coverWeight
  refine ⟨B, (G.toSetSystem.mem_feasibleCovers_iff B).mp hBmem, ?_⟩
  simp only [optCoverWeight, hne, ↓reduceDIte, hBmin]

/-- The collection `N_{C}(e) = {S ∈ C : e ∈ S}` of sets in `C` containing `e` (`main.tex:120`). -/
def neighborhood (C : Finset (Finset α)) (e : α) : Finset (Finset α) :=
  C.filter fun S => e ∈ S

/-- Membership characterization for `neighborhood`. -/
theorem mem_neighborhood_iff {C : Finset (Finset α)} {e : α} {S : Finset α} :
    S ∈ neighborhood C e ↔ S ∈ C ∧ e ∈ S := by
  simp [neighborhood]

@[simp]
theorem neighborhood_empty (e : α) : neighborhood (∅ : Finset (Finset α)) e = ∅ := by
  simp [neighborhood]

/-- Insertion formula for `neighborhood`. -/
theorem neighborhood_insert (S : Finset α) (C : Finset (Finset α)) (e : α) :
    neighborhood (insert S C) e =
      if e ∈ S then insert S (neighborhood C e) else neighborhood C e := by
  simp [neighborhood, Finset.filter_insert]

/-- `neighborhood C e` is a subset of `C`. -/
theorem neighborhood_subset (C : Finset (Finset α)) (e : α) :
    neighborhood C e ⊆ C :=
  Finset.filter_subset _ _

/-- Monotonicity of `neighborhood` in `C`. -/
@[gcongr]
theorem neighborhood_mono {C₁ C₂ : Finset (Finset α)} (h : C₁ ⊆ C₂) (e : α) :
    neighborhood C₁ e ⊆ neighborhood C₂ e :=
  Finset.filter_subset_filter _ h

/-- `neighborhood (C₁ ∪ C₂) e = neighborhood C₁ e ∪ neighborhood C₂ e`. -/
theorem neighborhood_union (C₁ C₂ : Finset (Finset α)) (e : α) :
    neighborhood (C₁ ∪ C₂) e = neighborhood C₁ e ∪ neighborhood C₂ e := by
  ext S
  simp only [mem_neighborhood_iff, Finset.mem_union]
  tauto

/-- The collection `R_C(e, e') = N_C(e) ∩ N_C(e')` of sets in `C` containing both `e` and `e'`
(`main.tex:120`). -/
def commonSets (C : Finset (Finset α)) (e e' : α) : Finset (Finset α) :=
  neighborhood C e ∩ neighborhood C e'

/-- Membership characterization for `commonSets`. -/
theorem mem_commonSets_iff {C : Finset (Finset α)} {e e' : α} {S : Finset α} :
    S ∈ commonSets C e e' ↔ S ∈ C ∧ e ∈ S ∧ e' ∈ S := by
  simp only [commonSets, Finset.mem_inter, mem_neighborhood_iff]
  tauto

/-- Equivalence between `AreNeighbors` and membership in `coverUnion (neighborhood C e)`. -/
theorem areNeighbors_iff_mem_coverUnion {C : Finset (Finset α)} {e e' : α} :
    AreNeighbors C e e' ↔ e' ∈ coverUnion (neighborhood C e) := by
  simp only [AreNeighbors, mem_coverUnion_iff, mem_neighborhood_iff]
  constructor
  · rintro ⟨S, hSC, he, he'⟩
    exact ⟨S, ⟨hSC, he⟩, he'⟩
  · rintro ⟨S, ⟨hSC, he⟩, he'⟩
    exact ⟨S, hSC, he, he'⟩

/-- An independent set in `neighborGraph C` has pairwise disjoint neighborhoods in `C`
(`main.tex:279-282`, `eq0114-3`). -/
theorem disjoint_neighborhood_of_isIndepSet {C : Finset (Finset α)} {I : Set α}
    (hI : (neighborGraph C).IsIndepSet I) {u v : α} (hu : u ∈ I) (hv : v ∈ I) (huv : u ≠ v) :
    Disjoint (neighborhood C u) (neighborhood C v) := by
  rw [Finset.disjoint_left]
  intro S hSu hSv
  rw [mem_neighborhood_iff] at hSu hSv
  exact hI hu hv huv ⟨huv, S, hSu.1, hSu.2, hSv.2⟩

end SetSystems

section LPAndDuality

variable {α : Type*} [DecidableEq α]

/-- Feasibility for the LP relaxation (`1-2`, `main.tex:210-217`): `x(S) ≥ 0` for all `S ∈ S`
and `∑_{S ∈ N_S(e)} x(S) ≥ 1` for all `e ∈ X`. -/
def SetSystem.IsPrimalFeasible (G : SetSystem α) (x : Finset α → ℝ) : Prop :=
  (∀ S ∈ G.sets, 0 ≤ x S) ∧ ∀ e ∈ G.ground, 1 ≤ ∑ S ∈ neighborhood G.sets e, x S

/-- Characterization of `SetSystem.IsPrimalFeasible`. -/
theorem SetSystem.isPrimalFeasible_iff (G : SetSystem α) (x : Finset α → ℝ) :
    G.IsPrimalFeasible x ↔
      (∀ S ∈ G.sets, 0 ≤ x S) ∧ ∀ e ∈ G.ground, 1 ≤ ∑ S ∈ neighborhood G.sets e, x S :=
  Iff.rfl

/-- Feasibility for the dual LP (`1-3`, `main.tex:219-226`): `y(e) ≥ 0` for all `e ∈ X`
and `∑_{e ∈ S ∩ X} y(e) ≤ w(S)` for all `S ∈ S`. -/
def WeightedSetSystem.IsDualFeasible (G : WeightedSetSystem α) (y : α → ℝ) : Prop :=
  (∀ e ∈ G.ground, 0 ≤ y e) ∧ ∀ S ∈ G.sets, ∑ e ∈ S ∩ G.ground, y e ≤ G.weight S

/-- Characterization of `WeightedSetSystem.IsDualFeasible`. -/
theorem WeightedSetSystem.isDualFeasible_iff (G : WeightedSetSystem α) (y : α → ℝ) :
    G.IsDualFeasible y ↔
      (∀ e ∈ G.ground, 0 ≤ y e) ∧ ∀ S ∈ G.sets, ∑ e ∈ S ∩ G.ground, y e ≤ G.weight S :=
  Iff.rfl

/-- Indicator of a feasible set cover is primal feasible for the LP relaxation (`1-1` to `1-2`). -/
theorem SetSystem.isPrimalFeasible_of_isCover (G : SetSystem α) {C : Finset (Finset α)}
    (hC : G.IsCover C) :
    G.IsPrimalFeasible (fun S => if S ∈ C then (1 : ℝ) else 0) := by
  refine ⟨fun S _ => by dsimp only; split_ifs <;> norm_num, fun e he => ?_⟩
  obtain ⟨S₀, hS₀C, heS₀⟩ := (G.isCover_iff C).mp hC |>.2 e he
  have hmem : S₀ ∈ neighborhood G.sets e :=
    mem_neighborhood_iff.mpr ⟨hC.1 hS₀C, heS₀⟩
  calc (1 : ℝ) = (if S₀ ∈ C then (1 : ℝ) else 0) := by simp [hS₀C]
    _ ≤ ∑ S ∈ neighborhood G.sets e, (if S ∈ C then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun S => if S ∈ C then (1 : ℝ) else 0)
          (fun S _ => by split_ifs <;> norm_num) hmem

/-- Double-counting identity `∑_{S ∈ C} ∑_{e ∈ S ∩ X} y(e) = ∑_{e ∈ X} y(e) * |N_C(e)|`
(`main.tex:579`). -/
theorem sum_sets_sum_elements_eq (X : Finset α) (C : Finset (Finset α)) (y : α → ℝ) :
    ∑ S ∈ C, ∑ e ∈ S ∩ X, y e = ∑ e ∈ X, y e * (neighborhood C e).card := by
  have h1 : ∀ S ∈ C, ∑ e ∈ S ∩ X, y e = ∑ e ∈ X, if e ∈ S then y e else 0 := by
    intro S _
    rw [← Finset.sum_filter]
    congr 1
    ext e
    simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_filter]
  have hfilt : C.filter (fun S => e ∈ S) = neighborhood C e := rfl
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Weak duality between the LP relaxation (`1-2`) and its dual (`1-3`) (`main.tex:582`). -/
theorem WeightedSetSystem.weak_duality (G : WeightedSetSystem α)
    {x : Finset α → ℝ} {y : α → ℝ}
    (hx : G.IsPrimalFeasible x) (hy : G.IsDualFeasible y) :
    ∑ e ∈ G.ground, y e ≤ ∑ S ∈ G.sets, x S * G.weight S := by
  have hstep1 : ∑ e ∈ G.ground, y e ≤
      ∑ e ∈ G.ground, y e * (∑ S ∈ neighborhood G.sets e, x S) := by
    refine Finset.sum_le_sum fun e he => ?_
    have hye := hy.1 e he
    have hxe := hx.2 e he
    nlinarith
  have hswap : ∑ e ∈ G.ground, y e * (∑ S ∈ neighborhood G.sets e, x S) =
      ∑ S ∈ G.sets, x S * (∑ e ∈ S ∩ G.ground, y e) := by
    have hlhs : ∀ e ∈ G.ground,
        y e * (∑ S ∈ neighborhood G.sets e, x S) =
          ∑ S ∈ G.sets, if e ∈ S then x S * y e else 0 := by
      intro e _
      rw [Finset.mul_sum, neighborhood, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_filter]
    congr 1
    ext e
    simp [Finset.mem_inter, Finset.mem_filter, and_comm]
  have hstep2 : ∑ S ∈ G.sets, x S * (∑ e ∈ S ∩ G.ground, y e) ≤
      ∑ S ∈ G.sets, x S * G.weight S := by
    refine Finset.sum_le_sum fun S hS => ?_
    exact mul_le_mul_of_nonneg_left (hy.2 S hS) (hx.1 S hS)
  exact hstep1.trans (hswap.le.trans hstep2)

/-- Weak duality specialized to any feasible integer set cover `C`:
`∑_{e ∈ X} y(e) ≤ w(C)` (`main.tex:580, 582`). -/
theorem WeightedSetSystem.dual_sum_le_coverWeight (G : WeightedSetSystem α)
    {C : Finset (Finset α)} {y : α → ℝ}
    (hC : G.IsCover C) (hy : G.IsDualFeasible y) :
    ∑ e ∈ G.ground, y e ≤ G.coverWeight C := by
  have hwd := G.weak_duality (G.isPrimalFeasible_of_isCover hC) hy
  refine hwd.trans (le_of_eq ?_)
  unfold coverWeight
  have hsum : ∑ S ∈ G.sets, (if S ∈ C then (1 : ℝ) else 0) * G.weight S =
      ∑ S ∈ G.sets.filter (· ∈ C), G.weight S := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> ring
  rw [hsum, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hC.1]

/-- Weak duality against the optimal cover weight: `∑_{e ∈ X} y(e) ≤ optCoverWeight G`
(`main.tex:580`). -/
theorem WeightedSetSystem.dual_sum_le_optCoverWeight (G : WeightedSetSystem α)
    {y : α → ℝ} (hcov : G.Coverable) (hy : G.IsDualFeasible y) :
    ∑ e ∈ G.ground, y e ≤ G.optCoverWeight := by
  obtain ⟨B, hBcov, hBopt⟩ := G.exists_optimal_cover hcov
  rw [← hBopt]
  exact G.dual_sum_le_coverWeight hBcov hy

end LPAndDuality

section SmallNeighborhoodCover

variable {α : Type*} [DecidableEq α]

/-- The neighborhood of `e` restricted to `(X', S')`, defined as
`RN(e, X', S') = U(N_{S'}(e)) ∩ X'` (`main.tex:164`). -/
def restrictedNeighborhood (e : α) (X' : Finset α) (S' : Finset (Finset α)) : Finset α :=
  coverUnion (neighborhood S' e) ∩ X'

/-- Membership characterization for `restrictedNeighborhood`. -/
theorem mem_restrictedNeighborhood_iff {e x : α} {X' : Finset α} {S' : Finset (Finset α)} :
    x ∈ restrictedNeighborhood e X' S' ↔ x ∈ X' ∧ ∃ S ∈ S', e ∈ S ∧ x ∈ S := by
  simp only [restrictedNeighborhood, Finset.mem_inter, mem_coverUnion_iff, mem_neighborhood_iff]
  constructor
  · rintro ⟨⟨S, ⟨hS, he⟩, hx⟩, hx'⟩
    exact ⟨hx', S, hS, he, hx⟩
  · rintro ⟨hx', S, hS, he, hx⟩
    exact ⟨⟨S, ⟨hS, he⟩, hx⟩, hx'⟩

/-- `restrictedNeighborhood` is monotone in `X'` and `S'`. -/
@[gcongr]
theorem restrictedNeighborhood_mono {e : α} {X₁ X₂ : Finset α} {S₁ S₂ : Finset (Finset α)}
    (hX : X₁ ⊆ X₂) (hS : S₁ ⊆ S₂) :
    restrictedNeighborhood e X₁ S₁ ⊆ restrictedNeighborhood e X₂ S₂ := by
  unfold restrictedNeighborhood
  gcongr

/-- A subcollection `B` is a `τ`-base group set of `e` restricted to `(X', S')` if
`B ⊆ N_{S'}(e)`, `|B| ≤ τ`, and `B` covers `RN(e, X', S')` (`main.tex:163-165`). -/
def IsBaseGroupSet (τ : ℕ) (e : α) (X' : Finset α) (S' B : Finset (Finset α)) : Prop :=
  B ⊆ neighborhood S' e ∧ B.card ≤ τ ∧ restrictedNeighborhood e X' S' ⊆ coverUnion B

/-- Characterization of `IsBaseGroupSet`. -/
theorem isBaseGroupSet_iff {τ : ℕ} {e : α} {X' : Finset α} {S' B : Finset (Finset α)} :
    IsBaseGroupSet τ e X' S' B ↔
      B ⊆ neighborhood S' e ∧ B.card ≤ τ ∧ restrictedNeighborhood e X' S' ⊆ coverUnion B :=
  Iff.rfl

/-- `RN(e, X', S')` is `τ`-collapsible if there exists a `τ`-base group set of `e` restricted
to `(X', S')` (`main.tex:163-165`). -/
def IsTauCollapsible (τ : ℕ) (e : α) (X' : Finset α) (S' : Finset (Finset α)) : Prop :=
  ∃ B : Finset (Finset α), IsBaseGroupSet τ e X' S' B

/-- Characterization of `IsTauCollapsible`. -/
theorem isTauCollapsible_iff {τ : ℕ} {e : α} {X' : Finset α} {S' : Finset (Finset α)} :
    IsTauCollapsible τ e X' S' ↔ ∃ B : Finset (Finset α), IsBaseGroupSet τ e X' S' B :=
  Iff.rfl

/-- Any subcollection `S'` with `|N_{S'}(e)| ≤ τ` is trivially `τ`-collapsible. -/
theorem isTauCollapsible_of_card_le {τ : ℕ} {e : α} {X' : Finset α} {S' : Finset (Finset α)}
    (hcard : (neighborhood S' e).card ≤ τ) :
    IsTauCollapsible τ e X' S' :=
  ⟨neighborhood S' e, Finset.Subset.rfl, hcard, Finset.inter_subset_left⟩

/-- `IsTauCollapsible` is antimonotone in `X'`. -/
theorem IsTauCollapsible.anti_ground {τ : ℕ} {e : α} {X₁ X₂ : Finset α} {S' : Finset (Finset α)}
    (hX : X₂ ⊆ X₁) (h : IsTauCollapsible τ e X₁ S') :
    IsTauCollapsible τ e X₂ S' := by
  obtain ⟨B, hBsub, hBcard, hBcov⟩ := h
  exact ⟨B, hBsub, hBcard, (restrictedNeighborhood_mono hX Finset.Subset.rfl).trans hBcov⟩

/-- An element `e ∈ X'` is a `τ`-SNC element in `X'` (with respect to set collection `S`) if for
every `S' ⊆ N_S(e)`, `RN(e, X', S')` is `τ`-collapsible (`main.tex:172-174`). -/
def IsTauSNCElement (S : Finset (Finset α)) (τ : ℕ) (X' : Finset α) (e : α) : Prop :=
  e ∈ X' ∧ ∀ S' ⊆ neighborhood S e, IsTauCollapsible τ e X' S'

/-- Characterization of `IsTauSNCElement`. -/
theorem isTauSNCElement_iff {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α} {e : α} :
    IsTauSNCElement S τ X' e ↔ e ∈ X' ∧ ∀ S' ⊆ neighborhood S e, IsTauCollapsible τ e X' S' :=
  Iff.rfl

/-- A `τ`-SNC element in `X'` belongs to `X'`. -/
theorem IsTauSNCElement.mem {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α} {e : α}
    (h : IsTauSNCElement S τ X' e) : e ∈ X' :=
  h.1

/-- For a `τ`-SNC element `e` in `X'`, `RN(e, X', S')` is `τ`-collapsible for EVERY `S' ⊆ S`
(not just `S' ⊆ N_S(e)`), because `RN(e, X', S') = RN(e, X', N_{S'}(e))`. -/
theorem IsTauSNCElement.collapsible_of_subset {S : Finset (Finset α)} {τ : ℕ} {X' : Finset α}
    {e : α} (he : IsTauSNCElement S τ X' e) {S' : Finset (Finset α)} (hS' : S' ⊆ S) :
    IsTauCollapsible τ e X' S' := by
  have hsub : neighborhood S' e ⊆ neighborhood S e := neighborhood_mono hS' e
  obtain ⟨B, hBsub, hBcard, hBcov⟩ := he.2 (neighborhood S' e) hsub
  have hnn : neighborhood (neighborhood S' e) e = neighborhood S' e := by
    ext T
    simp only [mem_neighborhood_iff]
    tauto
  rw [hnn] at hBsub
  refine ⟨B, hBsub, hBcard, ?_⟩
  unfold restrictedNeighborhood at hBcov ⊢
  rwa [hnn] at hBcov

/-- Hereditary property of `τ`-SNC elements (`main.tex:176`): if `e` is `τ`-SNC in `X₁` and
`e ∈ X₂ ⊆ X₁`, then `e` is `τ`-SNC in `X₂`; also hereditary under subcollections `S₂ ⊆ S₁`. -/
theorem IsTauSNCElement.mono {S₁ S₂ : Finset (Finset α)} {τ : ℕ} {X₁ X₂ : Finset α} {e : α}
    (hS : S₂ ⊆ S₁) (hX : X₂ ⊆ X₁) (heX₂ : e ∈ X₂) (h : IsTauSNCElement S₁ τ X₁ e) :
    IsTauSNCElement S₂ τ X₂ e := by
  refine ⟨heX₂, fun S' hS' => ?_⟩
  exact (h.2 S' (hS'.trans (neighborhood_mono hS e))).anti_ground hX

/-- A set system `(X, S)` has the `τ`-SNC property if every nonempty subset `X' ⊆ X` contains a
`τ`-SNC element in `X'` (`main.tex:172-174`). -/
def SetSystem.HasTauSNC (G : SetSystem α) (τ : ℕ) : Prop :=
  ∀ X' ⊆ G.ground, X'.Nonempty → ∃ e ∈ X', IsTauSNCElement G.sets τ X' e

/-- Characterization of `SetSystem.HasTauSNC`. -/
theorem SetSystem.hasTauSNC_iff (G : SetSystem α) (τ : ℕ) :
    G.HasTauSNC τ ↔
      ∀ X' ⊆ G.ground, X'.Nonempty → ∃ e ∈ X', IsTauSNCElement G.sets τ X' e :=
  Iff.rfl

/-- The `τ`-SNC property is hereditary under passing to a sub-instance `(X₂, S₂)` with
`X₂ ⊆ X` and `S₂ ⊆ S` (used for `G'` in Algorithm 3, `main.tex:557`). -/
theorem SetSystem.HasTauSNC.subinstance {G₁ G₂ : SetSystem α} {τ : ℕ}
    (hX : G₂.ground ⊆ G₁.ground) (hS : G₂.sets ⊆ G₁.sets) (h : G₁.HasTauSNC τ) :
    G₂.HasTauSNC τ := by
  intro X' hX' hne
  obtain ⟨e, heX', heSNC⟩ := h X' (hX'.trans hX) hne
  exact ⟨e, heX', heSNC.mono hS Finset.Subset.rfl heX'⟩

/-- Every coverable set system with nonempty ground set and the `τ`-SNC property has `1 ≤ τ`. -/
theorem SetSystem.HasTauSNC.pos_of_coverable {G : SetSystem α} {τ : ℕ}
    (hsnc : G.HasTauSNC τ) (hcov : G.Coverable) (hne : G.ground.Nonempty) :
    1 ≤ τ := by
  obtain ⟨e, heX, heSNC⟩ := hsnc G.ground Finset.Subset.rfl hne
  obtain ⟨S, hSS, heS⟩ := mem_coverUnion_iff.mp (hcov heX)
  obtain ⟨B, hBsub, hBcard, hBcov⟩ :=
    heSNC.collapsible_of_subset (Finset.singleton_subset_iff.mpr hSS)
  have heRN : e ∈ restrictedNeighborhood e G.ground {S} :=
    mem_restrictedNeighborhood_iff.mpr ⟨heX, S, Finset.mem_singleton_self S, heS, heS⟩
  have hBne : B.Nonempty := by
    obtain ⟨T, hTB, _⟩ := mem_coverUnion_iff.mp (hBcov heRN)
    exact ⟨T, hTB⟩
  exact le_trans (Finset.one_le_card.mpr hBne) hBcard

end SmallNeighborhoodCover

end Papers.arxiv_2202_03872
