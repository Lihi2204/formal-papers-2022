module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vijay V. Vazirani, "Cores of Games via
   Total Dual Integrality, with Applications to Perfect Graphs and Polymatroids",
   arXiv:2209.04903, https://arxiv.org/abs/2209.04903. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2209_04903.TUMAndTDI

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Core of the Assignment Game and the Deng et al. Framework

This module formalizes Section 3 of Vijay V. Vazirani, *Cores of Games via Total Dual
Integrality, with Applications to Perfect Graphs and Polymatroids* (`arXiv:2209.04903`),
under standard Lean axioms:

- **Definitions 4–7** (`\label{sec.coalition}`, `main.tex:504-524`): Bipartite assignment game
  `AssignmentGame`, coalition
  worth `AssignmentGame.worth`, cooperative game bridge `AssignmentGame.toCooperativeGame`,
  imputation `AssignmentGame.IsImputation`, and core `AssignmentGame.InCore`.
- **Total unimodularity of the bipartite incidence matrix** (`main.tex:555`): proved directly
  via cofactor induction (`AssignmentGame.incidenceMatrix_isTotallyUnimodular`).
- **Theorem 2** (`\label{thm.Birkhoff}`, `main.tex:558-561`): Birkhoff's characterization of the
  vertices (extreme points) of the bipartite matching polytope LP as `0/1` matching indicator
  vectors
  (`AssignmentGame.extremePoints_matchingPolytope`), together with the square-matrix connection
  to Mathlib's `extremePoints_doublyStochastic`.
- **Theorem 1** (`\label{thm.SS}`, `main.tex:549-553`): Shapley–Shubik characterization of the
  core of the assignment game as the set of optimal solutions to the dual LP
  (`AssignmentGame.inCore_iff_isDualOptimal`), non-emptiness
  (`AssignmentGame.core_nonempty`), and convexity (`AssignmentGame.convex_core`).
- **Subsection 3.1** (`\label{sec.Deng}`, `main.tex:563-590`): Deng–Ibaraki–Nagamochi (1999)
  combinatorial packing game framework (`PackingGame`, `PackingGame.inCore_iff_isDualOptimal`)
  and counterexample (`deng_row_restriction_counterexample`) showing why sub-coalition worth
  uses right-hand-side restriction `A *ᵥ x ≤ 1_{T'}` rather than dropping rows outside `T'`.
-/

public section

namespace Papers.arxiv_2209_04903

open Matrix
open Cslib.GameTheory

/-! ## Definitions 4–7: The Assignment Game -/

/-- **Definition 4** (`\label{sec.coalition}`, `main.tex:504-508`): an assignment game consists
of a bipartite graph `G = (U, V, E)` and a nonnegative edge-weight function `w : E → ℝ≥0`. -/
@[ext]
structure AssignmentGame (U V : Type*) where
  /-- Eligible mixed-doubles teams (edges of the bipartite graph). -/
  edges : Finset (U × V)
  /-- Edge-weight (profit) function on pairs `(i, j)`. -/
  weight : U × V → ℝ
  /-- Edge weights are nonnegative on `edges`. -/
  weight_nonneg : ∀ e ∈ edges, 0 ≤ weight e

namespace AssignmentGame

variable {U V : Type*}

/-- A subset `M ⊆ G.edges` is a matching if no agent in `U` or `V` appears in two edges of `M`. -/
def IsMatching (G : AssignmentGame U V) (M : Finset (U × V)) : Prop :=
  M ⊆ G.edges ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- A matching `M` restricted to a coalition `S_u ∪ S_v` (`main.tex:511`). -/
def IsMatchingIn (G : AssignmentGame U V) (Su : Finset U) (Sv : Finset V)
    (M : Finset (U × V)) : Prop :=
  G.IsMatching M ∧ ∀ e ∈ M, e.1 ∈ Su ∧ e.2 ∈ Sv

/-- Total profit of a matching `M`. -/
def matchingWeight (G : AssignmentGame U V) (M : Finset (U × V)) : ℝ :=
  ∑ e ∈ M, G.weight e

lemma isMatching_empty (G : AssignmentGame U V) : G.IsMatching ∅ :=
  ⟨Finset.empty_subset _, by simp, by simp⟩

lemma isMatchingIn_empty (G : AssignmentGame U V) (Su : Finset U) (Sv : Finset V) :
    G.IsMatchingIn Su Sv ∅ :=
  ⟨G.isMatching_empty, by simp⟩

lemma isMatchingIn_univ_iff [Fintype U] [Fintype V] (G : AssignmentGame U V)
    (M : Finset (U × V)) :
    G.IsMatchingIn Finset.univ Finset.univ M ↔ G.IsMatching M := by
  simp [IsMatchingIn]

lemma isMatchingIn_singleton_pair {G : AssignmentGame U V} {e : U × V} (he : e ∈ G.edges) :
    G.IsMatchingIn {e.1} {e.2} {e} := by
  refine ⟨⟨Finset.singleton_subset_iff.mpr he, ?_, ?_⟩, ?_⟩ <;> simp

/-- **Definition 5** (`\label{def.worth}`, `main.tex:510-513`): the worth `p(S_u ∪ S_v)` of a
coalition is the weight of a maximum-weight matching in `G` restricted to `S_u ∪ S_v`. -/
noncomputable def worth (G : AssignmentGame U V) (Su : Finset U) (Sv : Finset V) : ℝ := by
  classical
  let ms := G.edges.powerset.filter fun M ↦ G.IsMatchingIn Su Sv M
  have hne : ms.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), G.isMatchingIn_empty Su Sv⟩⟩
  exact ms.sup' hne G.matchingWeight

/-- Every matching in `S_u ∪ S_v` has weight at most `G.worth Su Sv`. -/
theorem matchingWeight_le_worth {G : AssignmentGame U V} {Su : Finset U} {Sv : Finset V}
    {M : Finset (U × V)} (hM : G.IsMatchingIn Su Sv M) :
    G.matchingWeight M ≤ G.worth Su Sv := by
  classical
  unfold worth
  exact Finset.le_sup' G.matchingWeight
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1.1, hM⟩)

/-- There exists a matching in `S_u ∪ S_v` attaining `G.worth Su Sv`. -/
theorem exists_matching_eq_worth (G : AssignmentGame U V) (Su : Finset U) (Sv : Finset V) :
    ∃ M : Finset (U × V), G.IsMatchingIn Su Sv M ∧ G.matchingWeight M = G.worth Su Sv := by
  classical
  unfold worth
  obtain ⟨M, hM, hEq⟩ := Finset.exists_mem_eq_sup'
    (s := G.edges.powerset.filter fun M ↦ G.IsMatchingIn Su Sv M)
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), G.isMatchingIn_empty Su Sv⟩⟩
    G.matchingWeight
  exact ⟨M, (Finset.mem_filter.mp hM).2, hEq.symm⟩

/-- The worth of any coalition is nonnegative. -/
theorem worth_nonneg (G : AssignmentGame U V) (Su : Finset U) (Sv : Finset V) :
    0 ≤ G.worth Su Sv := by
  have h := G.matchingWeight_le_worth (G.isMatchingIn_empty Su Sv)
  simpa [matchingWeight] using h

/-- The empty coalition has worth `0`. -/
@[simp]
theorem worth_empty (G : AssignmentGame U V) : G.worth ∅ ∅ = 0 := by
  obtain ⟨M, hM, hEq⟩ := G.exists_matching_eq_worth ∅ ∅
  have hM0 : M = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    exact Finset.notMem_empty _ (hM.2 e he).1
  rw [← hEq, hM0, matchingWeight, Finset.sum_empty]

/-- A one-sided coalition has worth `0`. -/
theorem worth_empty_right (G : AssignmentGame U V) (Su : Finset U) : G.worth Su ∅ = 0 := by
  obtain ⟨M, hM, hEq⟩ := G.exists_matching_eq_worth Su ∅
  have hM0 : M = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    exact Finset.notMem_empty _ (hM.2 e he).2
  rw [← hEq, hM0, matchingWeight, Finset.sum_empty]

/-- A one-sided coalition has worth `0`. -/
theorem worth_empty_left (G : AssignmentGame U V) (Sv : Finset V) : G.worth ∅ Sv = 0 := by
  obtain ⟨M, hM, hEq⟩ := G.exists_matching_eq_worth ∅ Sv
  have hM0 : M = ∅ := by
    ext e
    simp only [Finset.notMem_empty, iff_false]
    intro he
    exact Finset.notMem_empty _ (hM.2 e he).1
  rw [← hEq, hM0, matchingWeight, Finset.sum_empty]

/-- The worth of the grand coalition `p(U ∪ V)` (`main.tex:511`). -/
noncomputable def grandWorth [Fintype U] [Fintype V] (G : AssignmentGame U V) : ℝ :=
  G.worth Finset.univ Finset.univ

/-- The characteristic function `p : 2^{U ∪ V} → ℝ≥0` viewed as a `CooperativeGame (U ⊕ V)`
(`main.tex:511`). -/
noncomputable def toCooperativeGame (G : AssignmentGame U V) : CooperativeGame (U ⊕ V) where
  val S := by
    classical
    exact G.worth (S.preimage Sum.inl Sum.inl_injective.injOn)
      (S.preimage Sum.inr Sum.inr_injective.injOn)
  val_empty := by
    classical
    simp

/-- **Definition 6** (`\label{def.imputation}`, `main.tex:516-519`): an imputation `(u, v)`
distributes the worth of the grand coalition nonnegatively among the agents in `U` and `V`. -/
def IsImputation [Fintype U] [Fintype V] (G : AssignmentGame U V)
    (u : U → ℝ) (v : V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ ∑ i : U, u i + ∑ j : V, v j = G.grandWorth

/-- **Definition 7** (`\label{def.core}`, `main.tex:521-524`): an imputation `(u, v)` lies in
the core of the assignment game if every coalition `S_u ∪ S_v` receives at least its worth. -/
def InCore [Fintype U] [Fintype V] (G : AssignmentGame U V) (u : U → ℝ) (v : V → ℝ) : Prop :=
  G.IsImputation u v ∧
    ∀ (Su : Finset U) (Sv : Finset V), G.worth Su Sv ≤ ∑ i ∈ Su, u i + ∑ j ∈ Sv, v j

/-- Equivalence between `AssignmentGame.InCore` and `Cslib.GameTheory.CooperativeGame.InCore`
for `G.toCooperativeGame`. -/
theorem inCore_iff_cooperativeGame_inCore [Fintype U] [Fintype V] (G : AssignmentGame U V)
    (u : U → ℝ) (v : V → ℝ) :
    G.InCore u v ↔ G.toCooperativeGame.InCore (Sum.elim u v) := by
  classical
  have huniv : G.toCooperativeGame.val Finset.univ = G.grandWorth := by
    simp only [toCooperativeGame, grandWorth]
    congr 1 <;> ext x <;> simp
  constructor
  · rintro ⟨⟨_, _, hsum⟩, hcoal⟩
    refine ⟨?_, fun S ↦ ?_⟩
    · rw [Fintype.sum_sum_type, huniv]
      simpa using hsum
    · let Su : Finset U := S.preimage Sum.inl Sum.inl_injective.injOn
      let Sv : Finset V := S.preimage Sum.inr Sum.inr_injective.injOn
      have hSsum : ∑ x ∈ S, Sum.elim u v x = ∑ i ∈ Su, u i + ∑ j ∈ Sv, v j := by
        have hSsplit : S = Su.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
            Sv.map ⟨Sum.inr, Sum.inr_injective⟩ := by
          ext (i | j) <;> simp [Su, Sv]
        have hdisj : Disjoint (Su.map ⟨Sum.inl, Sum.inl_injective⟩)
            (Sv.map ⟨Sum.inr, Sum.inr_injective⟩) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
          obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
          cases h
        rw [hSsplit, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
        rfl
      rw [hSsum]
      exact hcoal Su Sv
  · rintro ⟨hsum, hcoal⟩
    have hu0 : ∀ i : U, 0 ≤ u i := fun i ↦ by
      have hi := hcoal {Sum.inl i}
      have hval : G.toCooperativeGame.val {Sum.inl i} = 0 := by
        have : ({Sum.inl i} : Finset (U ⊕ V)).preimage Sum.inr Sum.inr_injective.injOn = ∅ := by
          ext j; simp
        simp only [toCooperativeGame, this]
        exact G.worth_empty_right _
      simpa [hval] using hi
    have hv0 : ∀ j : V, 0 ≤ v j := fun j ↦ by
      have hj := hcoal {Sum.inr j}
      have hval : G.toCooperativeGame.val {Sum.inr j} = 0 := by
        have : ({Sum.inr j} : Finset (U ⊕ V)).preimage Sum.inl Sum.inl_injective.injOn = ∅ := by
          ext i; simp
        simp only [toCooperativeGame, this]
        exact G.worth_empty_left _
      simpa [hval] using hj
    refine ⟨⟨hu0, hv0, ?_⟩, fun Su Sv ↦ ?_⟩
    · rw [← huniv, ← hsum, Fintype.sum_sum_type]
      rfl
    · let S : Finset (U ⊕ V) :=
        Su.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sv.map ⟨Sum.inr, Sum.inr_injective⟩
      have hpreU : S.preimage Sum.inl Sum.inl_injective.injOn = Su := by
        ext i; simp [S]
      have hpreV : S.preimage Sum.inr Sum.inr_injective.injOn = Sv := by
        ext j; simp [S]
      have hdisj : Disjoint (Su.map ⟨Sum.inl, Sum.inl_injective⟩)
          (Sv.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
        obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
        cases h
      have hS := hcoal S
      simp only [toCooperativeGame, hpreU, hpreV] at hS
      rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at hS
      exact hS

/-! ## Primal & Dual LPs, TUM of the Bipartite Incidence Matrix, and Birkhoff's Theorem -/

/-- The bipartite matching polytope defined by the constraints of LP
(`\label{eq.core-primal-bipartite}`, `main.tex:527-534`). -/
def matchingPolytope [DecidableEq U] [DecidableEq V] (G : AssignmentGame U V) :
    Set (G.edges → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧
    (∀ i : U, ∑ e : G.edges, (if e.1.1 = i then x e else 0) ≤ 1) ∧
    (∀ j : V, ∑ e : G.edges, (if e.1.2 = j then x e else 0) ≤ 1)}

/-- The `0/1` indicator vector of an edge subset `M` on `G.edges`. -/
def matchingIndicator [DecidableEq U] [DecidableEq V] (G : AssignmentGame U V)
    (M : Finset (U × V)) : G.edges → ℝ :=
  fun e ↦ if e.1 ∈ M then 1 else 0

/-- Dual feasibility for LP (`\label{eq.core-dual-bipartite}`, `main.tex:538-545`). -/
def IsDualFeasible (G : AssignmentGame U V) (u : U → ℝ) (v : V → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ (∀ j, 0 ≤ v j) ∧ ∀ e ∈ G.edges, G.weight e ≤ u e.1 + v e.2

/-- Dual optimality for LP (`\label{eq.core-dual-bipartite}`, `main.tex:538-545`). -/
def IsDualOptimal [Fintype U] [Fintype V] (G : AssignmentGame U V)
    (u : U → ℝ) (v : V → ℝ) : Prop :=
  G.IsDualFeasible u v ∧
    ∀ u' v', G.IsDualFeasible u' v' → ∑ i : U, u i + ∑ j : V, v j ≤ ∑ i : U, u' i + ∑ j : V, v' j

/-- The `(U ⊕ V) × G.edges` bipartite vertex–edge incidence matrix with `0/1` integer entries. -/
def incidenceMatrix [DecidableEq U] [DecidableEq V] (G : AssignmentGame U V) :
    Matrix (U ⊕ V) G.edges ℤ :=
  Matrix.of fun r e ↦
    match r with
    | Sum.inl i => if e.1.1 = i then 1 else 0
    | Sum.inr j => if e.1.2 = j then 1 else 0

private lemma signType_neg_mem_range {z : ℤ} (hz : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    -z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  obtain ⟨s, rfl⟩ := hz
  refine ⟨-s, ?_⟩
  cases s <;> simp

private lemma signType_pow_neg_one_mul {z : ℤ} (n : ℕ)
    (hz : z ∈ Set.range (SignType.cast : SignType → ℤ)) :
    (-1 : ℤ) ^ n * z ∈ Set.range (SignType.cast : SignType → ℤ) := by
  induction n with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    have hmul : (-1 : ℤ) ^ k * ((-1 : ℤ) * z) = -((-1 : ℤ) ^ k * z) := by ring
    rw [hmul]
    exact signType_neg_mem_range ih

/-- **Total unimodularity of the bipartite incidence matrix** (`main.tex:555`): every square
submatrix of the vertex–edge incidence matrix of a bipartite graph has determinant in
`{0, 1, -1}`. -/
theorem incidenceMatrix_isTotallyUnimodular [DecidableEq U] [DecidableEq V]
    (G : AssignmentGame U V) :
    IsTotallyUnimodular G.incidenceMatrix := by
  refine (Matrix.isTotallyUnimodular_iff _).mpr fun k ↦ ?_
  induction k with
  | zero =>
    intro f g
    refine ⟨SignType.pos, ?_⟩
    simp
  | succ k ih =>
    intro f g
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := G.incidenceMatrix.submatrix f g
    by_cases hfinj : Function.Injective f
    · have hcol_sum : ∀ c : Fin (k + 1),
          (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0).card ≤ 2 := by
        intro c
        let su : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun r ↦ f r = Sum.inl (g c).1.1
        let sv : Finset (Fin (k + 1)) :=
          Finset.univ.filter fun r ↦ f r = Sum.inr (g c).1.2
        have hsub : (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0) ⊆ su ∪ sv := by
          intro r hr
          have hne : M r c ≠ 0 := (Finset.mem_filter.mp hr).2
          rw [Finset.mem_union]
          rcases hfr : f r with i | j
          · left
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            have hM : M r c = if (g c).1.1 = i then 1 else 0 := by
              simp [M, incidenceMatrix, hfr]
            rw [hM] at hne
            split_ifs at hne with heq
            · rw [hfr, heq]
            · exact (hne rfl).elim
          · right
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
            have hM : M r c = if (g c).1.2 = j then 1 else 0 := by
              simp [M, incidenceMatrix, hfr]
            rw [hM] at hne
            split_ifs at hne with heq
            · rw [hfr, heq]
            · exact (hne rfl).elim
        have hsu : su.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
          hfinj ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
        have hsv : sv.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
          hfinj ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
        calc
          (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0).card ≤ (su ∪ sv).card :=
            Finset.card_le_card hsub
          _ ≤ su.card + sv.card := Finset.card_union_le su sv
          _ ≤ 1 + 1 := Nat.add_le_add hsu hsv
          _ = 2 := rfl
      by_cases hzero_col : ∃ c : Fin (k + 1), ∀ r : Fin (k + 1), M r c = 0
      · obtain ⟨c, hc⟩ := hzero_col
        refine ⟨0, ?_⟩
        rw [SignType.coe_zero]
        exact (Matrix.det_eq_zero_of_column_eq_zero c hc).symm
      · push Not at hzero_col
        by_cases hone_col : ∃ c : Fin (k + 1),
            (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0).card = 1
        · obtain ⟨c, hc1⟩ := hone_col
          obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hc1
          have hr₀_ne : M r₀ c ≠ 0 := by
            have : r₀ ∈ Finset.univ.filter (fun r : Fin (k + 1) ↦ M r c ≠ 0) := by
              rw [hr₀_eq]; exact Finset.mem_singleton_self r₀
            exact (Finset.mem_filter.mp this).2
          have hother : ∀ r : Fin (k + 1), r ≠ r₀ → M r c = 0 := by
            intro r hne
            by_contra hMne
            have hmem : r ∈ Finset.univ.filter (fun r' : Fin (k + 1) ↦ M r' c ≠ 0) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, hMne⟩
            rw [hr₀_eq, Finset.mem_singleton] at hmem
            exact hne hmem
          have hM_one : M r₀ c = 1 := by
            rcases hfr : f r₀ with i | j <;> simp only [M, Matrix.submatrix_apply,
              incidenceMatrix, Matrix.of_apply, hfr] at hr₀_ne ⊢
            · split_ifs at hr₀_ne ⊢ with h <;> first | rfl | exact (hr₀_ne rfl).elim
            · split_ifs at hr₀_ne ⊢ with h <;> first | rfl | exact (hr₀_ne rfl).elim
          rw [Matrix.det_succ_column M c, Finset.sum_eq_single r₀]
          · rw [hM_one, mul_one]
            have hsub : M.submatrix r₀.succAbove c.succAbove =
                G.incidenceMatrix.submatrix (f ∘ r₀.succAbove) (g ∘ c.succAbove) := rfl
            rw [hsub]
            exact signType_pow_neg_one_mul _ (ih (f ∘ r₀.succAbove) (g ∘ c.succAbove))
          · intro r _ hne
            rw [hother r hne, mul_zero, zero_mul]
          · intro hmem
            exact (hmem (Finset.mem_univ r₀)).elim
        · -- Every column has exactly 2 nonzero entries: one in U-rows and one in V-rows.
          let s : Fin (k + 1) → ℤ := fun r ↦
            match f r with
            | Sum.inl _ => 1
            | Sum.inr _ => -1
          have hvecMul : s ᵥ* M = 0 := by
            ext c
            have hne1 : (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0).card ≠ 1 :=
              fun h ↦ hone_col ⟨c, h⟩
            have hne0 : (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0).card ≠ 0 := by
              intro h0
              obtain ⟨r, hr⟩ := hzero_col c
              have : r ∈ Finset.univ.filter (fun r' : Fin (k + 1) ↦ M r' c ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
              rw [Finset.card_eq_zero.mp h0] at this
              exact Finset.notMem_empty _ this
            have hcard2 : (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0).card = 2 := by
              have := hcol_sum c; omega
            let su : Finset (Fin (k + 1)) :=
              Finset.univ.filter fun r ↦ f r = Sum.inl (g c).1.1
            let sv : Finset (Fin (k + 1)) :=
              Finset.univ.filter fun r ↦ f r = Sum.inr (g c).1.2
            have hsub : (Finset.univ.filter fun r : Fin (k + 1) ↦ M r c ≠ 0) ⊆ su ∪ sv := by
              intro r hr
              have hne : M r c ≠ 0 := (Finset.mem_filter.mp hr).2
              rw [Finset.mem_union]
              rcases hfr : f r with i | j <;>
                simp only [M, Matrix.submatrix_apply, incidenceMatrix, Matrix.of_apply, hfr] at hne
              · left; split_ifs at hne with heq
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by rw [hfr, heq]⟩
                · exact (hne rfl).elim
              · right; split_ifs at hne with heq
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, by rw [hfr, heq]⟩
                · exact (hne rfl).elim
            have hsu : su.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
              hfinj ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
            have hsv : sv.card ≤ 1 := Finset.card_le_one.mpr fun r₁ hr₁ r₂ hr₂ ↦
              hfinj ((Finset.mem_filter.mp hr₁).2.trans (Finset.mem_filter.mp hr₂).2.symm)
            have hunion : 2 ≤ su.card + sv.card := by
              have h1 := Finset.card_le_card hsub
              have h2 := Finset.card_union_le su sv
              omega
            have hsu1 : su.card = 1 := by omega
            have hsv1 : sv.card = 1 := by omega
            obtain ⟨ru, hru_eq⟩ := Finset.card_eq_one.mp hsu1
            obtain ⟨rv, hrv_eq⟩ := Finset.card_eq_one.mp hsv1
            have hru : f ru = Sum.inl (g c).1.1 := by
              have : ru ∈ su := by rw [hru_eq]; exact Finset.mem_singleton_self ru
              exact (Finset.mem_filter.mp this).2
            have hrv : f rv = Sum.inr (g c).1.2 := by
              have : rv ∈ sv := by rw [hrv_eq]; exact Finset.mem_singleton_self rv
              exact (Finset.mem_filter.mp this).2
            have hruv_ne : ru ≠ rv := by
              intro h; subst h; rw [hru] at hrv; cases hrv
            simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
            have hsum_eq : ∑ r : Fin (k + 1), s r * M r c =
                s ru * M ru c + s rv * M rv c := by
              rw [← Finset.sum_subset (s₁ := {ru, rv}) (Finset.subset_univ _)]
              · rw [Finset.sum_pair hruv_ne]
              · intro r _ hrnot
                have hM0 : M r c = 0 := by
                  by_contra hne
                  have hmem := hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)
                  rw [hru_eq, hrv_eq] at hmem
                  simp only [Finset.mem_union, Finset.mem_singleton] at hmem
                  exact hrnot (Finset.mem_insert.mpr (hmem.imp id Finset.mem_singleton.mpr))
                rw [hM0, mul_zero]
            rw [hsum_eq]
            simp [s, M, incidenceMatrix, hru, hrv]
          refine ⟨0, ?_⟩
          rw [SignType.coe_zero]
          have hmul : Mᵀ *ᵥ s = 0 := by
            simpa [Matrix.mulVec_transpose] using hvecMul
          have hs0 : s 0 ∈ nonZeroDivisors ℤ := by
            rw [mem_nonZeroDivisors_iff_ne_zero]
            dsimp only [s]
            cases f 0 <;> norm_num
          have hdetT := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul hs0
          rw [Matrix.det_transpose] at hdetT
          exact hdetT.symm
    · have hpair : ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j := by
        by_contra h
        push Not at h
        exact hfinj fun i j hij ↦ by_contra fun hne ↦ h i j hne hij
      obtain ⟨i, j, hij, hfeq⟩ := hpair
      refine ⟨0, ?_⟩
      rw [SignType.coe_zero]
      have hrow : M i = M j := by
        ext c
        simp [M, hfeq]
      exact (Matrix.det_zero_of_row_eq hij hrow).symm

/-- **Theorem 2** (`\label{thm.Birkhoff}`, `main.tex:558-561`): the extreme points (vertices)
of the bipartite matching polytope defined by LP are
precisely the `0/1` indicator vectors of matchings in `G`. -/
theorem extremePoints_matchingPolytope [Finite U] [Finite V] [DecidableEq U] [DecidableEq V]
    (G : AssignmentGame U V) :
    G.matchingPolytope.extremePoints ℝ =
      {x : G.edges → ℝ | ∃ M : Finset (U × V), G.IsMatching M ∧ x = G.matchingIndicator M} := by
  let A : Matrix ((U ⊕ V) ⊕ G.edges) G.edges ℤ :=
    Matrix.fromRows G.incidenceMatrix (-1 : Matrix G.edges G.edges ℤ)
  let b : (U ⊕ V) ⊕ G.edges → ℤ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hpoly_eq : G.matchingPolytope = polyhedron (A.map Int.cast) (fun r ↦ (b r : ℝ)) := by
    ext x
    rw [mem_polyhedron_iff]
    constructor
    · rintro ⟨hx0, hU, hV⟩ ((i | j) | e)
      · simp only [b, Sum.elim_inl, Int.cast_one]
        have hrow : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl (Sum.inl i)) =
            ∑ e : G.edges, if e.1.1 = i then x e else 0 := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            incidenceMatrix, Matrix.of_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
        rw [hrow]; exact hU i
      · simp only [b, Sum.elim_inl, Int.cast_one]
        have hrow : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl (Sum.inr j)) =
            ∑ e : G.edges, if e.1.2 = j then x e else 0 := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            incidenceMatrix, Matrix.of_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
        rw [hrow]; exact hV j
      · simp only [b, Sum.elim_inr, Int.cast_zero]
        have hrow : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inr e) = -x e := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
            Matrix.neg_apply, Matrix.one_apply, Int.cast_neg, Int.cast_ite, Int.cast_one,
            Int.cast_zero, neg_ite, neg_zero, ite_mul, neg_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hrow, neg_nonpos]; exact hx0 e
    · intro hx
      refine ⟨fun e ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · have h := hx (Sum.inr e)
        have hrow : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inr e) = -x e := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inr,
            Matrix.neg_apply, Matrix.one_apply, Int.cast_neg, Int.cast_ite, Int.cast_one,
            Int.cast_zero, neg_ite, neg_zero, ite_mul, neg_mul, one_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [hrow] at h
        have hb : (b (Sum.inr e) : ℝ) = 0 := by simp [b]
        linarith
      · have h := hx (Sum.inl (Sum.inl i))
        have hrow : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl (Sum.inl i)) =
            ∑ e : G.edges, if e.1.1 = i then x e else 0 := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            incidenceMatrix, Matrix.of_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
        rw [hrow] at h
        simpa [b] using h
      · have h := hx (Sum.inl (Sum.inr j))
        have hrow : (A.map (Int.cast : ℤ → ℝ) *ᵥ x) (Sum.inl (Sum.inr j)) =
            ∑ e : G.edges, if e.1.2 = j then x e else 0 := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.fromRows_apply_inl,
            incidenceMatrix, Matrix.of_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
        rw [hrow] at h
        simpa [b] using h
  have hTUM : IsTotallyUnimodular A := by
    refine G.incidenceMatrix_isTotallyUnimodular.fromRows_unitlike fun _ e ↦ ?_
    refine ⟨e, SignType.neg, ?_⟩
    ext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [Ne.symm h, h]
  ext x
  constructor
  · intro hx
    have hx' : x ∈ (polyhedron (A.map Int.cast) (fun r ↦ (b r : ℝ))).extremePoints ℝ := by
      rwa [← hpoly_eq]
    have hint : IsIntegralVec x := hTUM.integral_extremePoints b hx'
    have hxP := hx.1
    have h01 : ∀ e : G.edges, x e = 0 ∨ x e = 1 := by
      intro e
      have hge : 0 ≤ x e := hxP.1 e
      have hle : x e ≤ 1 := by
        have hsingle : x e ≤ ∑ e' : G.edges, if e'.1.1 = e.1.1 then x e' else 0 := by
          have hnonneg : ∀ e' ∈ (Finset.univ : Finset G.edges),
              0 ≤ if e'.1.1 = e.1.1 then x e' else 0 := fun e' _ ↦ by
            split_ifs
            · exact hxP.1 e'
            · exact le_rfl
          simpa using Finset.single_le_sum hnonneg (Finset.mem_univ e)
        exact hsingle.trans (hxP.2.1 e.1.1)
      obtain ⟨k, hk⟩ := isIntegralVec_iff.mp hint e
      rw [hk] at hge hle
      have hk0 : 0 ≤ k := by exact_mod_cast hge
      have hk1 : k ≤ 1 := by exact_mod_cast hle
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [hk]
    let M : Finset (U × V) := G.edges.filter fun e ↦ ∃ he : e ∈ G.edges, x ⟨e, he⟩ = 1
    refine ⟨M, ⟨Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
    · intro e₁ he₁ e₂ he₂ hu
      by_contra hne
      obtain ⟨he₁E, _, hx₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂E, _, hx₂⟩ := Finset.mem_filter.mp he₂
      have hpair : x ⟨e₁, he₁E⟩ + x ⟨e₂, he₂E⟩ ≤
          ∑ e : G.edges, if e.1.1 = e₁.1 then x e else 0 := by
        have hne' : (⟨e₁, he₁E⟩ : G.edges) ≠ ⟨e₂, he₂E⟩ := fun h ↦ hne (congrArg Subtype.val h)
        have hsub : ({⟨e₁, he₁E⟩, ⟨e₂, he₂E⟩} : Finset G.edges) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun e : G.edges ↦ if e.1.1 = e₁.1 then x e else 0) hsub fun e _ _ ↦ by
          split_ifs
          · exact hxP.1 e
          · exact le_rfl
        rw [Finset.sum_pair hne'] at hsum_le
        simpa [hu.symm] using hsum_le
      linarith [hxP.2.1 e₁.1, hx₁, hx₂]
    · intro e₁ he₁ e₂ he₂ hv
      by_contra hne
      obtain ⟨he₁E, _, hx₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨he₂E, _, hx₂⟩ := Finset.mem_filter.mp he₂
      have hpair : x ⟨e₁, he₁E⟩ + x ⟨e₂, he₂E⟩ ≤
          ∑ e : G.edges, if e.1.2 = e₁.2 then x e else 0 := by
        have hne' : (⟨e₁, he₁E⟩ : G.edges) ≠ ⟨e₂, he₂E⟩ := fun h ↦ hne (congrArg Subtype.val h)
        have hsub : ({⟨e₁, he₁E⟩, ⟨e₂, he₂E⟩} : Finset G.edges) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
          (f := fun e : G.edges ↦ if e.1.2 = e₁.2 then x e else 0) hsub fun e _ _ ↦ by
          split_ifs
          · exact hxP.1 e
          · exact le_rfl
        rw [Finset.sum_pair hne'] at hsum_le
        simpa [hv.symm] using hsum_le
      linarith [hxP.2.2 e₁.2, hx₁, hx₂]
    · ext e
      simp only [matchingIndicator, M, Finset.mem_filter, e.2, exists_true_left, true_and]
      rcases h01 e with h0 | h1
      · simp [h0]
      · simp [h1]
  · rintro ⟨M, hM, rfl⟩
    have hmem : G.matchingIndicator M ∈ G.matchingPolytope := by
      refine ⟨fun e ↦ by dsimp only [matchingIndicator]; split_ifs <;> norm_num, fun i ↦ ?_,
        fun j ↦ ?_⟩
      · by_cases hi : ∃ e : G.edges, e.1 ∈ M ∧ e.1.1 = i
        · obtain ⟨e₀, he₀M, he₀i⟩ := hi
          rw [Finset.sum_eq_single e₀]
          · simp [matchingIndicator, he₀M, he₀i]
          · intro e _ hne
            split_ifs with h1
            · simp only [matchingIndicator]
              split_ifs with h2
              · exfalso
                exact hne (Subtype.ext (hM.2.1 e.1 h2 e₀.1 he₀M (h1.trans he₀i.symm)))
              · rfl
            · rfl
          · intro h; exact (h (Finset.mem_univ e₀)).elim
        · push Not at hi
          have hzero : ∀ e ∈ (Finset.univ : Finset G.edges),
              (if e.1.1 = i then G.matchingIndicator M e else 0) = 0 := fun e _ ↦ by
            split_ifs with h1
            · have hnotM : e.1 ∉ M := fun hMmem ↦ hi e hMmem h1
              simp [matchingIndicator, hnotM]
            · rfl
          rw [Finset.sum_eq_zero hzero]
          norm_num
      · by_cases hj : ∃ e : G.edges, e.1 ∈ M ∧ e.1.2 = j
        · obtain ⟨e₀, he₀M, he₀j⟩ := hj
          rw [Finset.sum_eq_single e₀]
          · simp [matchingIndicator, he₀M, he₀j]
          · intro e _ hne
            split_ifs with h1
            · simp only [matchingIndicator]
              split_ifs with h2
              · exfalso
                exact hne (Subtype.ext (hM.2.2 e.1 h2 e₀.1 he₀M (h1.trans he₀j.symm)))
              · rfl
            · rfl
          · intro h; exact (h (Finset.mem_univ e₀)).elim
        · push Not at hj
          have hzero : ∀ e ∈ (Finset.univ : Finset G.edges),
              (if e.1.2 = j then G.matchingIndicator M e else 0) = 0 := fun e _ ↦ by
            split_ifs with h1
            · have hnotM : e.1 ∉ M := fun hMmem ↦ hj e hMmem h1
              simp [matchingIndicator, hnotM]
            · rfl
          rw [Finset.sum_eq_zero hzero]
          norm_num
    rw [mem_extremePoints_iff_left]
    refine ⟨hmem, fun x₁ hx₁ x₂ hx₂ hseg ↦ ?_⟩
    obtain ⟨a, b', ha, hb', hab, hcomb⟩ := hseg
    ext e
    have hx₁_le : x₁ e ≤ 1 := by
      have hsingle : x₁ e ≤ ∑ e' : G.edges, if e'.1.1 = e.1.1 then x₁ e' else 0 := by
        simpa using Finset.single_le_sum (f := fun e' : G.edges ↦
          if e'.1.1 = e.1.1 then x₁ e' else 0) (fun e' _ ↦ by split_ifs <;> [exact hx₁.1 e'; rfl])
          (Finset.mem_univ e)
      exact hsingle.trans (hx₁.2.1 e.1.1)
    have hx₂_le : x₂ e ≤ 1 := by
      have hsingle : x₂ e ≤ ∑ e' : G.edges, if e'.1.1 = e.1.1 then x₂ e' else 0 := by
        simpa using Finset.single_le_sum (f := fun e' : G.edges ↦
          if e'.1.1 = e.1.1 then x₂ e' else 0) (fun e' _ ↦ by split_ifs <;> [exact hx₂.1 e'; rfl])
          (Finset.mem_univ e)
      exact hsingle.trans (hx₂.2.1 e.1.1)
    have he := congrFun hcomb e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matchingIndicator] at he ⊢
    split_ifs at he ⊢ with hMmem
    · nlinarith [hx₁.1 e, hx₂.1 e]
    · nlinarith [hx₁.1 e, hx₂.1 e]

/-- Direct recall of Mathlib's Birkhoff–von Neumann theorem (`Mathlib.Analysis.Convex.Birkhoff`)
for the square complete bipartite doubly-stochastic case (`main.tex:558-561`). -/
theorem extremePoints_doublyStochastic_eq_permMatrix (n : Type*) [Fintype n] [DecidableEq n] :
    Set.extremePoints ℝ (doublyStochastic ℝ n : Set (Matrix n n ℝ)) =
      {σ.permMatrix ℝ | σ : Equiv.Perm n} :=
  extremePoints_doublyStochastic

private lemma isCompact_matchingPolytope [DecidableEq U] [DecidableEq V] (G : AssignmentGame U V) :
    IsCompact G.matchingPolytope := by
  have hbox : IsCompact (Set.univ.pi fun _ : G.edges ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : G.matchingPolytope ⊆ Set.univ.pi fun _ : G.edges ↦ Set.Icc (0 : ℝ) 1 := by
    intro x hx e _
    refine ⟨hx.1 e, ?_⟩
    have hsingle : x e ≤ ∑ e' : G.edges, if e'.1.1 = e.1.1 then x e' else 0 := by
      simpa using Finset.single_le_sum (f := fun e' : G.edges ↦
        if e'.1.1 = e.1.1 then x e' else 0) (fun e' _ ↦ by split_ifs <;> [exact hx.1 e'; rfl])
        (Finset.mem_univ e)
    exact hsingle.trans (hx.2.1 e.1.1)
  have hclosed : IsClosed G.matchingPolytope := by
    have heq : G.matchingPolytope =
        (⋂ e : G.edges, {x : G.edges → ℝ | 0 ≤ x e}) ∩
        ((⋂ i : U, {x : G.edges → ℝ | ∑ e : G.edges, (if e.1.1 = i then x e else 0) ≤ 1}) ∩
         (⋂ j : V, {x : G.edges → ℝ | ∑ e : G.edges, (if e.1.2 = j then x e else 0) ≤ 1})) := by
      ext x
      simp [matchingPolytope]
    rw [heq]
    refine (isClosed_iInter fun e ↦ isClosed_le continuous_const (continuous_apply e)).inter ?_
    refine (isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const).inter
      (isClosed_iInter fun j ↦ isClosed_le ?_ continuous_const)
    · exact continuous_finsetSum _ fun e _ ↦ by
        split_ifs
        · exact continuous_apply e
        · exact continuous_const
    · exact continuous_finsetSum _ fun e _ ↦ by
        split_ifs
        · exact continuous_apply e
        · exact continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private lemma convex_matchingPolytope [DecidableEq U] [DecidableEq V] (G : AssignmentGame U V) :
    Convex ℝ G.matchingPolytope := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun e ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1 e, hy.1 e]
  · have hsplit : (∑ e : G.edges, if e.1.1 = i then (a • x + b • y) e else 0) =
        a * (∑ e : G.edges, if e.1.1 = i then x e else 0) +
        b * (∑ e : G.edges, if e.1.1 = i then y e else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsplit]
    nlinarith [hx.2.1 i, hy.2.1 i]
  · have hsplit : (∑ e : G.edges, if e.1.2 = j then (a • x + b • y) e else 0) =
        a * (∑ e : G.edges, if e.1.2 = j then x e else 0) +
        b * (∑ e : G.edges, if e.1.2 = j then y e else 0) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hsplit]
    nlinarith [hx.2.2 j, hy.2.2 j]

/-- The primal LP relaxation achieves exact optimum
`G.grandWorth`. -/
theorem primalLP_le_grandWorth [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : AssignmentGame U V) {x : G.edges → ℝ} (hx : x ∈ G.matchingPolytope) :
    ∑ e : G.edges, G.weight e.1 * x e ≤ G.grandWorth := by
  let H : Set (G.edges → ℝ) := {z | ∑ e : G.edges, G.weight e.1 * z e ≤ G.grandWorth}
  have hH_closed : IsClosed H :=
    isClosed_le (continuous_finsetSum _ fun e _ ↦ continuous_const.mul (continuous_apply e))
      continuous_const
  have hH_conv : Convex ℝ H := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have hx₁' : ∑ e : G.edges, G.weight e.1 * x₁ e ≤ G.grandWorth := hx₁
    have hx₂' : ∑ e : G.edges, G.weight e.1 * x₂ e ≤ G.grandWorth := hx₂
    change ∑ e : G.edges, G.weight e.1 * (a * x₁ e + b * x₂ e) ≤ G.grandWorth
    have hsplit : (∑ e : G.edges, G.weight e.1 * (a * x₁ e + b * x₂ e)) =
        a * (∑ e : G.edges, G.weight e.1 * x₁ e) +
        b * (∑ e : G.edges, G.weight e.1 * x₂ e) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hsplit]
    calc
      a * (∑ e : G.edges, G.weight e.1 * x₁ e) + b * (∑ e : G.edges, G.weight e.1 * x₂ e)
          ≤ a * G.grandWorth + b * G.grandWorth :=
        add_le_add (mul_le_mul_of_nonneg_left hx₁' ha) (mul_le_mul_of_nonneg_left hx₂' hb)
      _ = G.grandWorth := by rw [← add_mul, hab, one_mul]
  have hext : G.matchingPolytope.extremePoints ℝ ⊆ H := by
    rw [G.extremePoints_matchingPolytope]
    rintro z ⟨M, hM, rfl⟩
    change ∑ e : G.edges, G.weight e.1 * G.matchingIndicator M e ≤ G.grandWorth
    have hsum : ∑ e : G.edges, G.weight e.1 * G.matchingIndicator M e = G.matchingWeight M := by
      simp only [matchingIndicator, matchingWeight, mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ ↦ e.1) (fun e he ↦ (Finset.mem_filter.mp he).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun e heM ↦ ?_) (fun _ _ ↦ rfl)
      exact ⟨⟨e, hM.1 heM⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heM⟩, rfl⟩
    rw [hsum]
    exact G.matchingWeight_le_worth ((G.isMatchingIn_univ_iff M).mpr hM)
  have hsub : G.matchingPolytope ⊆ H := by
    rw [← closure_convexHull_extremePoints G.isCompact_matchingPolytope G.convex_matchingPolytope]
    exact closure_minimal (convexHull_min hext hH_conv) hH_closed
  exact hsub hx

/-- Weak duality for any coalition `S_u ∪ S_v`: every dual feasible `(u, v)` bounds
`G.worth Su Sv` from above. -/
theorem worth_le_of_isDualFeasible {G : AssignmentGame U V} {u : U → ℝ} {v : V → ℝ}
    (hfeas : G.IsDualFeasible u v) (Su : Finset U) (Sv : Finset V) :
    G.worth Su Sv ≤ ∑ i ∈ Su, u i + ∑ j ∈ Sv, v j := by
  classical
  obtain ⟨M, hM, hEq⟩ := G.exists_matching_eq_worth Su Sv
  rw [← hEq, matchingWeight]
  have hstep : ∑ e ∈ M, G.weight e ≤ ∑ e ∈ M, (u e.1 + v e.2) :=
    Finset.sum_le_sum fun e he ↦ hfeas.2.2 e (hM.1.1 he)
  have hU : ∑ e ∈ M, u e.1 ≤ ∑ i ∈ Su, u i := by
    have hinj : Set.InjOn Prod.fst (M : Set (U × V)) := fun e₁ he₁ e₂ he₂ h ↦
      hM.1.2.1 e₁ he₁ e₂ he₂ h
    have hsub : M.image Prod.fst ⊆ Su := by
      intro i hi
      obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hi
      exact (hM.2 e heM).1
    rw [← Finset.sum_image (f := u) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hfeas.1 i
  have hV : ∑ e ∈ M, v e.2 ≤ ∑ j ∈ Sv, v j := by
    have hinj : Set.InjOn Prod.snd (M : Set (U × V)) := fun e₁ he₁ e₂ he₂ h ↦
      hM.1.2.2 e₁ he₁ e₂ he₂ h
    have hsub : M.image Prod.snd ⊆ Sv := by
      intro j hj
      obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hj
      exact (hM.2 e heM).2
    rw [← Finset.sum_image (f := v) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ hfeas.2.1 j
  rw [Finset.sum_add_distrib] at hstep
  linarith

/-- Strong duality for the assignment game: there exists a dual feasible solution `(u, v)` whose
objective equals `G.grandWorth`. -/
theorem exists_isDualFeasible_sum_eq_grandWorth [Fintype U] [Fintype V] (G : AssignmentGame U V) :
    ∃ (u : U → ℝ) (v : V → ℝ),
      G.IsDualFeasible u v ∧ ∑ i : U, u i + ∑ j : V, v j = G.grandWorth := by
  classical
  let A : Matrix (U ⊕ V) G.edges ℝ := G.incidenceMatrix.map Int.cast
  let b : U ⊕ V → ℝ := fun _ ↦ 1
  let c : G.edges → ℝ := fun e ↦ G.weight e.1
  have hP : ∃ x : G.edges → ℝ, 0 ≤ x ∧ A *ᵥ x ≤ b := by
    refine ⟨0, le_rfl, fun r ↦ ?_⟩
    simp [b]
  let W : ℝ := ∑ e ∈ G.edges, G.weight e
  have hW_ge : ∀ e ∈ G.edges, G.weight e ≤ W := fun e he ↦
    Finset.single_le_sum (fun e' he' ↦ G.weight_nonneg e' he') he
  have hW_nonneg : 0 ≤ W := Finset.sum_nonneg fun e he ↦ G.weight_nonneg e he
  have hD : ∃ y : U ⊕ V → ℝ, 0 ≤ y ∧ c ≤ y ᵥ* A := by
    refine ⟨Sum.elim (fun _ ↦ W) (fun _ ↦ 0), ?_, fun e ↦ ?_⟩
    · rintro (i | j)
      · exact hW_nonneg
      · exact le_rfl
    · have hval : (Sum.elim (fun _ ↦ W) (fun _ ↦ 0) ᵥ* A) e = W := by
        simp only [A, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          add_zero, Matrix.map_apply, incidenceMatrix, Matrix.of_apply, Int.cast_ite, Int.cast_one,
          Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hval]
      exact hW_ge e.1 e.2
  obtain ⟨val, hPopt, hDopt⟩ := Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  obtain ⟨y, ⟨hy0, hcy⟩, hyval⟩ := hDopt.1
  let u : U → ℝ := fun i ↦ y (Sum.inl i)
  let v : V → ℝ := fun j ↦ y (Sum.inr j)
  have hfeas : G.IsDualFeasible u v := by
    refine ⟨fun i ↦ hy0 (Sum.inl i), fun j ↦ hy0 (Sum.inr j), fun e he ↦ ?_⟩
    have hce := hcy ⟨e, he⟩
    have hsum : (y ᵥ* A) ⟨e, he⟩ = u e.1 + v e.2 := by
      simp only [A, u, v, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
        incidenceMatrix, Matrix.of_apply, Int.cast_ite, Int.cast_one, Int.cast_zero, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simpa [c, hsum] using hce
  have hval_le : val ≤ G.grandWorth := by
    obtain ⟨x, ⟨hx0, hAx⟩, hxval⟩ := hPopt.1
    have hxpoly : x ∈ G.matchingPolytope := by
      refine ⟨hx0, fun i ↦ ?_, fun j ↦ ?_⟩
      · have hi := hAx (Sum.inl i)
        have hrow : (A *ᵥ x) (Sum.inl i) = ∑ e : G.edges, if e.1.1 = i then x e else 0 := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, incidenceMatrix,
            Matrix.of_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
        simpa [hrow, b] using hi
      · have hj := hAx (Sum.inr j)
        have hrow : (A *ᵥ x) (Sum.inr j) = ∑ e : G.edges, if e.1.2 = j then x e else 0 := by
          simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, incidenceMatrix,
            Matrix.of_apply]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          split_ifs <;> simp
        simpa [hrow, b] using hj
    rw [← hxval]
    exact G.primalLP_le_grandWorth hxpoly
  have hsum_eq : ∑ i : U, u i + ∑ j : V, v j = val := by
    rw [← hyval]
    simp [u, v, b, dotProduct, Fintype.sum_sum_type]
  have hge : G.grandWorth ≤ ∑ i : U, u i + ∑ j : V, v j :=
    G.worth_le_of_isDualFeasible hfeas Finset.univ Finset.univ
  exact ⟨u, v, hfeas, le_antisymm (hsum_eq.le.trans hval_le) hge⟩

/-! ## Theorem 1: Shapley–Shubik Characterization of the Core -/

/-- **Theorem 1** (`\label{thm.SS}`, `main.tex:549-553`, Shapley and Shubik 1971): `(u, v)` is
in the core of the assignment game if and only if it is an optimal solution to the dual LP. -/
theorem inCore_iff_isDualOptimal [Fintype U] [Fintype V] (G : AssignmentGame U V)
    (u : U → ℝ) (v : V → ℝ) :
    G.InCore u v ↔ G.IsDualOptimal u v := by
  constructor
  · rintro ⟨⟨hu0, hv0, hsum⟩, hcoal⟩
    have hfeas : G.IsDualFeasible u v := by
      refine ⟨hu0, hv0, fun e he ↦ ?_⟩
      have h1 : G.weight e ≤ G.worth {e.1} {e.2} := by
        simpa [matchingWeight] using G.matchingWeight_le_worth (G.isMatchingIn_singleton_pair he)
      have h2 := hcoal {e.1} {e.2}
      simp only [Finset.sum_singleton] at h2
      exact h1.trans h2
    refine ⟨hfeas, fun u' v' hfeas' ↦ ?_⟩
    rw [hsum]
    exact G.worth_le_of_isDualFeasible hfeas' Finset.univ Finset.univ
  · rintro ⟨hfeas, hopt⟩
    obtain ⟨u₀, v₀, hfeas₀, hsum₀⟩ := G.exists_isDualFeasible_sum_eq_grandWorth
    have hle : ∑ i : U, u i + ∑ j : V, v j ≤ G.grandWorth := by
      rw [← hsum₀]; exact hopt u₀ v₀ hfeas₀
    have hge : G.grandWorth ≤ ∑ i : U, u i + ∑ j : V, v j :=
      G.worth_le_of_isDualFeasible hfeas Finset.univ Finset.univ
    exact ⟨⟨hfeas.1, hfeas.2.1, le_antisymm hle hge⟩,
      fun Su Sv ↦ G.worth_le_of_isDualFeasible hfeas Su Sv⟩

/-- The core of every assignment game is nonempty (`main.tex:551`). -/
theorem core_nonempty [Fintype U] [Fintype V] (G : AssignmentGame U V) :
    ∃ (u : U → ℝ) (v : V → ℝ), G.InCore u v := by
  obtain ⟨u, v, hfeas, hsum⟩ := G.exists_isDualFeasible_sum_eq_grandWorth
  refine ⟨u, v, (G.inCore_iff_isDualOptimal u v).mpr ⟨hfeas, fun u' v' hfeas' ↦ ?_⟩⟩
  rw [hsum]
  exact G.worth_le_of_isDualFeasible hfeas' Finset.univ Finset.univ

/-- The core of the assignment game is convex (`main.tex:555`). -/
theorem convex_core [Fintype U] [Fintype V] (G : AssignmentGame U V) :
    Convex ℝ {p : (U → ℝ) × (V → ℝ) | G.InCore p.1 p.2} := by
  intro p hp q hq a b ha hb hab
  rw [Set.mem_ofPred_eq, G.inCore_iff_isDualOptimal] at hp hq ⊢
  refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_, fun e he ↦ ?_⟩, fun u' v' hfeas' ↦ ?_⟩
  · change 0 ≤ a * p.1 i + b * q.1 i
    nlinarith [hp.1.1 i, hq.1.1 i]
  · change 0 ≤ a * p.2 j + b * q.2 j
    nlinarith [hp.1.2.1 j, hq.1.2.1 j]
  · change G.weight e ≤ (a * p.1 e.1 + b * q.1 e.1) + (a * p.2 e.2 + b * q.2 e.2)
    have hp_e : G.weight e ≤ p.1 e.1 + p.2 e.2 := hp.1.2.2 e he
    have hq_e : G.weight e ≤ q.1 e.1 + q.2 e.2 := hq.1.2.2 e he
    calc
      G.weight e = a * G.weight e + b * G.weight e := by rw [← add_mul, hab, one_mul]
      _ ≤ a * (p.1 e.1 + p.2 e.2) + b * (q.1 e.1 + q.2 e.2) :=
        add_le_add (mul_le_mul_of_nonneg_left hp_e ha) (mul_le_mul_of_nonneg_left hq_e hb)
      _ = (a * p.1 e.1 + b * q.1 e.1) + (a * p.2 e.2 + b * q.2 e.2) := by ring
  · have hsplit : (∑ i : U, (a * p.1 i + b * q.1 i)) + (∑ j : V, (a * p.2 j + b * q.2 j)) =
        a * (∑ i : U, p.1 i + ∑ j : V, p.2 j) + b * (∑ i : U, q.1 i + ∑ j : V, q.2 j) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hp_opt : ∑ i : U, p.1 i + ∑ j : V, p.2 j ≤ ∑ i : U, u' i + ∑ j : V, v' j :=
      hp.2 u' v' hfeas'
    have hq_opt : ∑ i : U, q.1 i + ∑ j : V, q.2 j ≤ ∑ i : U, u' i + ∑ j : V, v' j :=
      hq.2 u' v' hfeas'
    change (∑ i : U, (a * p.1 i + b * q.1 i)) + (∑ j : V, (a * p.2 j + b * q.2 j)) ≤ _
    rw [hsplit]
    calc
      a * (∑ i : U, p.1 i + ∑ j : V, p.2 j) + b * (∑ i : U, q.1 i + ∑ j : V, q.2 j)
          ≤ a * (∑ i : U, u' i + ∑ j : V, v' j) + b * (∑ i : U, u' i + ∑ j : V, v' j) :=
        add_le_add (mul_le_mul_of_nonneg_left hp_opt ha) (mul_le_mul_of_nonneg_left hq_opt hb)
      _ = ∑ i : U, u' i + ∑ j : V, v' j := by rw [← add_mul, hab, one_mul]

end AssignmentGame

/-! ## Subsection 3.1: The Framework of Deng et al. (1999) -/

/-- A `0/1` combinatorial packing game in the framework of Deng, Ibaraki, and Nagamochi (1999)
(`\label{sec.Deng}`, `main.tex:563-590`): `T` is the set of agents, `O` is the set of objects,
`A : Matrix T O ℕ` is a `0/1` incidence matrix in which every object involves at least one agent,
and `w : O → ℝ≥0` assigns nonnegative object weights. -/
@[ext]
structure PackingGame (T O : Type*) where
  /-- `0/1` agent–object incidence matrix. -/
  A : Matrix T O ℕ
  /-- Every entry of `A` is `0` or `1`. -/
  entries_zero_or_one : ∀ i j, A i j = 0 ∨ A i j = 1
  /-- Every object involves at least one agent (guarantees boundedness and `worth ∅ = 0`). -/
  col_nonempty : ∀ j, ∃ i, A i j = 1
  /-- Object weight function. -/
  w : O → ℝ
  /-- Object weights are nonnegative. -/
  w_nonneg : ∀ j, 0 ≤ w j

namespace PackingGame

variable {T O : Type*}

/-- A subset `S ⊆ O` of objects is feasible for sub-coalition `T' ⊆ T` under the Deng et al.
constraint `A *ᵥ 1_S ≤ 1_{T'}` (only objects whose incident agents all belong to `T'` may be
selected, and each agent in `T'` participates in at most one selected object). -/
def IsCoalitionFeasible (G : PackingGame T O) (T' : Finset T) (S : Finset O) : Prop :=
  ∀ i : T, (i ∈ T' → ∑ j ∈ S, G.A i j ≤ 1) ∧ (i ∉ T' → ∑ j ∈ S, G.A i j = 0)

lemma isCoalitionFeasible_empty (G : PackingGame T O) (T' : Finset T) :
    G.IsCoalitionFeasible T' ∅ := fun _ ↦ ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩

/-- Worth of sub-coalition `T' ⊆ T` in the packing game (`\label{eq.IP}`, `main.tex:569-578`). -/
noncomputable def worth [Fintype O] (G : PackingGame T O) (T' : Finset T) : ℝ := by
  classical
  let fs := (Finset.univ : Finset O).powerset.filter fun S ↦ G.IsCoalitionFeasible T' S
  have hne : fs.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), G.isCoalitionFeasible_empty T'⟩⟩
  exact fs.sup' hne fun S ↦ ∑ j ∈ S, G.w j

/-- Every feasible object subset for `T'` has total weight at most `G.worth T'`. -/
theorem sum_le_worth [Fintype O] {G : PackingGame T O} {T' : Finset T} {S : Finset O}
    (hS : G.IsCoalitionFeasible T' S) :
    ∑ j ∈ S, G.w j ≤ G.worth T' := by
  classical
  unfold worth
  exact Finset.le_sup' (fun S' ↦ ∑ j ∈ S', G.w j)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hS⟩)

/-- There exists a feasible object subset attaining `G.worth T'`. -/
theorem exists_subset_eq_worth [Fintype O] (G : PackingGame T O) (T' : Finset T) :
    ∃ S : Finset O, G.IsCoalitionFeasible T' S ∧ ∑ j ∈ S, G.w j = G.worth T' := by
  classical
  unfold worth
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup'
    (s := (Finset.univ : Finset O).powerset.filter fun S ↦ G.IsCoalitionFeasible T' S)
    ⟨∅, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), G.isCoalitionFeasible_empty T'⟩⟩
    (fun S ↦ ∑ j ∈ S, G.w j)
  exact ⟨S, (Finset.mem_filter.mp hS).2, hEq.symm⟩

/-- The worth of every coalition is nonnegative. -/
theorem worth_nonneg [Fintype O] (G : PackingGame T O) (T' : Finset T) : 0 ≤ G.worth T' := by
  simpa using G.sum_le_worth (G.isCoalitionFeasible_empty T')

/-- The cooperative game associated with a `PackingGame`. -/
noncomputable def toCooperativeGame [Fintype O] (G : PackingGame T O) : CooperativeGame T where
  val T' := G.worth T'
  val_empty := by
    obtain ⟨S, hS, hEq⟩ := G.exists_subset_eq_worth ∅
    have hS0 : S = ∅ := by
      ext j
      simp only [Finset.notMem_empty, iff_false]
      intro hj
      obtain ⟨i, hi⟩ := G.col_nonempty j
      have h0 : ∑ j' ∈ S, G.A i j' = 0 := (hS i).2 (Finset.notMem_empty i)
      have h1 : G.A i j ≤ ∑ j' ∈ S, G.A i j' :=
        Finset.single_le_sum (f := fun j' ↦ G.A i j') (fun _ _ ↦ Nat.zero_le _) hj
      omega
    rw [← hEq, hS0, Finset.sum_empty]

/-- Primal LP feasibility for LP (`\label{eq.Primal}`, `main.tex:580-586`). -/
def IsPrimalFeasible [Fintype O] (G : PackingGame T O) (x : O → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ ∀ i : T, ∑ j : O, (G.A i j : ℝ) * x j ≤ 1

/-- Dual LP feasibility for LP (`\label{eq.Primal}`, `main.tex:580-586`). -/
def IsDualFeasible [Fintype T] (G : PackingGame T O) (y : T → ℝ) : Prop :=
  (∀ i, 0 ≤ y i) ∧ ∀ j : O, G.w j ≤ ∑ i : T, (G.A i j : ℝ) * y i

/-- Dual LP optimality for LP (`\label{eq.Primal}`, `main.tex:580-586`). -/
def IsDualOptimal [Fintype T] (G : PackingGame T O) (y : T → ℝ) : Prop :=
  G.IsDualFeasible y ∧ ∀ y', G.IsDualFeasible y' → ∑ i : T, y i ≤ ∑ i : T, y' i

/-- **Deng–Ibaraki–Nagamochi (1999) Theorem** (`\label{sec.Deng}`, `main.tex:589`): if the LP
relaxation has an integral optimal solution (its maximum equals
`G.worth Finset.univ`), then the core of the packing game coincides with the set of optimal
solutions to the dual LP. -/
theorem inCore_iff_isDualOptimal [Fintype T] [Fintype O] (G : PackingGame T O)
    (hint : ∀ x : O → ℝ, G.IsPrimalFeasible x → ∑ j : O, G.w j * x j ≤ G.worth Finset.univ)
    (y : T → ℝ) :
    G.toCooperativeGame.InCore y ↔ G.IsDualOptimal y := by
  classical
  have hweak : ∀ (T' : Finset T) (y' : T → ℝ), G.IsDualFeasible y' →
      G.worth T' ≤ ∑ i ∈ T', y' i := by
    intro T' y' hy'
    obtain ⟨S, hS, hEq⟩ := G.exists_subset_eq_worth T'
    rw [← hEq]
    calc
      ∑ j ∈ S, G.w j ≤ ∑ j ∈ S, ∑ i : T, (G.A i j : ℝ) * y' i :=
        Finset.sum_le_sum fun j _ ↦ hy'.2 j
      _ = ∑ i : T, (∑ j ∈ S, (G.A i j : ℝ)) * y' i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : T, (if i ∈ T' then (1 : ℝ) else 0) * y' i := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hi : (∑ j ∈ S, (G.A i j : ℝ)) ≤ if i ∈ T' then 1 else 0 := by
          split_ifs with hmem
          · exact_mod_cast (hS i).1 hmem
          · have h0 : ∑ j ∈ S, G.A i j = 0 := (hS i).2 hmem
            have : (∑ j ∈ S, (G.A i j : ℝ)) = 0 := by exact_mod_cast h0
            rw [this]
        exact mul_le_mul_of_nonneg_right hi (hy'.1 i)
      _ = ∑ i ∈ T', y' i := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  constructor
  · rintro ⟨hsum, hcoal⟩
    have hy0 : ∀ i : T, 0 ≤ y i := fun i ↦ by
      have hi := hcoal {i}
      simp only [Finset.sum_singleton] at hi
      exact (G.worth_nonneg {i}).trans hi
    have hfeas : G.IsDualFeasible y := by
      refine ⟨hy0, fun j ↦ ?_⟩
      let Tj : Finset T := Finset.univ.filter fun i ↦ G.A i j = 1
      have hfeas_j : G.IsCoalitionFeasible Tj {j} := by
        intro i
        constructor
        · intro _
          simp only [Finset.sum_singleton]
          rcases G.entries_zero_or_one i j with h0 | h1 <;> omega
        · intro hnot
          simp only [Finset.sum_singleton]
          have hne1 : G.A i j ≠ 1 := fun h1 ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩)
          rcases G.entries_zero_or_one i j with h0 | h1
          · exact h0
          · exact (hne1 h1).elim
      have hwj : G.w j ≤ G.worth Tj := by simpa using G.sum_le_worth hfeas_j
      have hsumTj : ∑ i ∈ Tj, y i = ∑ i : T, (G.A i j : ℝ) * y i := by
        symm
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ G.A i j = 1)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i ↦ G.A i j = 1), (G.A i j : ℝ) * y i =
            ∑ i ∈ Tj, y i := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]; simp
        have h0 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ G.A i j = 1), (G.A i j : ℝ) * y i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : G.A i j ≠ 1 := (Finset.mem_filter.mp hi).2
          rcases G.entries_zero_or_one i j with hA0 | hA1
          · simp [hA0]
          · exact (hne hA1).elim
        rw [h1, h0, add_zero]
      calc
        G.w j ≤ G.worth Tj := hwj
        _ ≤ ∑ i ∈ Tj, y i := hcoal Tj
        _ = ∑ i : T, (G.A i j : ℝ) * y i := hsumTj
    refine ⟨hfeas, fun y' hy' ↦ ?_⟩
    rw [hsum]
    exact hweak Finset.univ y' hy'
  · rintro ⟨hfeas, hopt⟩
    let AR : Matrix T O ℝ := Matrix.of fun i j ↦ (G.A i j : ℝ)
    let b : T → ℝ := fun _ ↦ 1
    have hP : ∃ x : O → ℝ, 0 ≤ x ∧ AR *ᵥ x ≤ b := ⟨0, le_rfl, fun i ↦ by simp [b]⟩
    let W : ℝ := ∑ j : O, G.w j
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun j _ ↦ G.w_nonneg j
    have hD : ∃ y' : T → ℝ, 0 ≤ y' ∧ G.w ≤ y' ᵥ* AR := by
      refine ⟨fun _ ↦ W, fun _ ↦ hW0, fun j ↦ ?_⟩
      obtain ⟨i₀, hi₀⟩ := G.col_nonempty j
      have hwj : G.w j ≤ W :=
        Finset.single_le_sum (fun j' _ ↦ G.w_nonneg j') (Finset.mem_univ j)
      have hterm : W ≤ ∑ i : T, W * (G.A i j : ℝ) := by
        have hsingle : W * (G.A i₀ j : ℝ) ≤ ∑ i : T, W * (G.A i j : ℝ) :=
          Finset.single_le_sum (f := fun i ↦ W * (G.A i j : ℝ))
            (fun i _ ↦ mul_nonneg hW0 (Nat.cast_nonneg _)) (Finset.mem_univ i₀)
        simpa [hi₀] using hsingle
      simpa [Matrix.vecMul, dotProduct, AR, mul_comm] using hwj.trans hterm
    obtain ⟨val, hPopt, hDopt⟩ :=
      Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg AR b G.w hP hD
    obtain ⟨x₀, ⟨hx₀0, hAx₀⟩, hx₀val⟩ := hPopt.1
    obtain ⟨y₀, ⟨hy₀0, hcy₀⟩, hy₀val⟩ := hDopt.1
    have hval_le : val ≤ G.worth Finset.univ := by
      rw [← hx₀val]
      exact hint x₀ ⟨hx₀0, fun i ↦ by simpa [AR, Matrix.mulVec, dotProduct, b] using hAx₀ i⟩
    have hy₀_feas : G.IsDualFeasible y₀ :=
      ⟨hy₀0, fun j ↦ by simpa [Matrix.vecMul, dotProduct, AR, mul_comm] using hcy₀ j⟩
    have hy_le : ∑ i : T, y i ≤ G.worth Finset.univ := by
      have h1 : ∑ i : T, y i ≤ ∑ i : T, y₀ i := hopt y₀ hy₀_feas
      have h2 : ∑ i : T, y₀ i = val := by simpa [b, dotProduct] using hy₀val
      linarith
    have hy_ge : G.worth Finset.univ ≤ ∑ i : T, y i := hweak Finset.univ y hfeas
    exact ⟨le_antisymm hy_le hy_ge, fun T' ↦ hweak T' y hfeas⟩

end PackingGame

/-- Counterexample for the literal row-dropping phrasing of Subsection 3.1 (`\label{sec.Deng}`,
`main.tex:577`): on a 2-agent, 1-object game (`A = !![1; 1]`, `w = ![1]`), dropping rows outside
`T'` makes `x = 1` feasible for every `T'`, giving worth `1` to both singletons `{0}` and `{1}`
while the grand coalition has worth `1`, yielding an empty core even though the LP relaxation is
integral and has a dual optimal solution. -/
theorem deng_row_restriction_counterexample :
    ∃ (G : PackingGame (Fin 2) (Fin 1)) (rowWorth : Finset (Fin 2) → ℝ),
      (∀ T',
        (∃ x : Fin 1 → ℕ, (∀ j, x j = 0 ∨ x j = 1) ∧
          (∀ i ∈ T', ∑ j : Fin 1, G.A i j * x j ≤ 1) ∧
          ∑ j : Fin 1, G.w j * (x j : ℝ) = rowWorth T') ∧
        (∀ x : Fin 1 → ℕ, (∀ j, x j = 0 ∨ x j = 1) →
          (∀ i ∈ T', ∑ j : Fin 1, G.A i j * x j ≤ 1) →
          ∑ j : Fin 1, G.w j * (x j : ℝ) ≤ rowWorth T')) ∧
      (∀ x : Fin 1 → ℝ, G.IsPrimalFeasible x → ∑ j : Fin 1, G.w j * x j ≤ G.worth Finset.univ) ∧
      (∃ y : Fin 2 → ℝ, G.IsDualOptimal y) ∧
      ¬ ∃ y : Fin 2 → ℝ,
        ∑ i : Fin 2, y i = rowWorth Finset.univ ∧ ∀ T' : Finset (Fin 2), rowWorth T' ≤ ∑ i ∈ T', y i
    := by
  let G : PackingGame (Fin 2) (Fin 1) :=
    { A := Matrix.of fun _ _ ↦ 1
      entries_zero_or_one := fun _ _ ↦ Or.inr rfl
      col_nonempty := fun _ ↦ ⟨0, rfl⟩
      w := fun _ ↦ 1
      w_nonneg := fun _ ↦ zero_le_one }
  let rowWorth : Finset (Fin 2) → ℝ := fun _ ↦ 1
  have hworth_univ : G.worth Finset.univ = 1 := by
    apply le_antisymm
    · obtain ⟨S, _, hEq⟩ := G.exists_subset_eq_worth Finset.univ
      rw [← hEq]
      calc
        ∑ j ∈ S, G.w j ≤ ∑ j : Fin 1, G.w j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ G.w_nonneg j
        _ = 1 := by simp [G]
    · have hfeas : G.IsCoalitionFeasible Finset.univ Finset.univ := fun i ↦
        ⟨fun _ ↦ by simp [G], fun h ↦ (h (Finset.mem_univ i)).elim⟩
      simpa [G] using G.sum_le_worth hfeas
  refine ⟨G, rowWorth, fun T' ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ 1, fun _ ↦ Or.inr rfl, fun _ _ ↦ by simp [G], by simp [G, rowWorth]⟩
  · intro x hx01 _
    simp only [G, rowWorth, Fin.sum_univ_one, one_mul]
    rcases hx01 0 with h | h <;> simp [h]
  · intro x hx
    rw [hworth_univ]
    have h0 := hx.2 0
    simp only [G, Matrix.of_apply, Nat.cast_one, one_mul, Fin.sum_univ_one] at h0 ⊢
    exact h0
  · refine ⟨fun i ↦ if i = 0 then 1 else 0, ⟨fun i ↦ by dsimp only; split_ifs <;> norm_num,
      fun j ↦ ?_⟩, fun y' hy' ↦ ?_⟩
    · fin_cases j; simp [G]
    · have h0 := hy'.2 0
      simpa [G] using h0
  · rintro ⟨y, hsum, hcoal⟩
    have h0 : 1 ≤ y 0 := by simpa [rowWorth] using hcoal {0}
    have h1 : 1 ≤ y 1 := by simpa [rowWorth] using hcoal {1}
    rw [Fin.sum_univ_two] at hsum
    change y 0 + y 1 = 1 at hsum
    linarith

/-! ## Concrete Non-Degenerate Witness for the Assignment Game -/

/-- Non-degenerate 2×2 asymmetric assignment game witness satisfying all hypotheses of Theorems 1
and 2, with explicit core imputation / optimal dual
`u = ![3, 2]`, `v = ![2, 2]` and grand worth `9`. -/
theorem assignmentGame_nondegenerate_witness :
    ∃ (G : AssignmentGame (Fin 2) (Fin 2)) (u v : Fin 2 → ℝ),
      G.edges.card = 3 ∧
      G.grandWorth = 9 ∧
      G.InCore u v ∧
      G.IsDualOptimal u v := by
  let E : Finset (Fin 2 × Fin 2) := {(0, 0), (0, 1), (1, 1)}
  let w : Fin 2 × Fin 2 → ℝ := fun e ↦
    if e = (0, 0) then 5 else if e = (0, 1) then 4 else if e = (1, 1) then 4 else 0
  let G : AssignmentGame (Fin 2) (Fin 2) :=
    { edges := E
      weight := w
      weight_nonneg := fun e _ ↦ by dsimp only [w]; split_ifs <;> norm_num }
  let u : Fin 2 → ℝ := ![3, 2]
  let v : Fin 2 → ℝ := ![2, 2]
  have hfeas : G.IsDualFeasible u v := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [u], fun j ↦ by fin_cases j <;> norm_num [v],
      fun e he ↦ ?_⟩
    simp only [G, E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> norm_num [G, w, u, v]
  have hsum : ∑ i : Fin 2, u i + ∑ j : Fin 2, v j = 9 := by
    simp [Fin.sum_univ_two, u, v]; norm_num
  have hM : G.IsMatchingIn Finset.univ Finset.univ {(0, 0), (1, 1)} := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> simp [G, E]
    · intro e₁ he₁ e₂ he₂ h1
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> simp_all
    · intro e₁ he₁ e₂ he₂ h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
      rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;> simp_all
    · intro _ _; simp
  have hworth_ge : 9 ≤ G.grandWorth := by
    have h1 : G.matchingWeight {(0, 0), (1, 1)} ≤ G.grandWorth := G.matchingWeight_le_worth hM
    have hmw : G.matchingWeight {(0, 0), (1, 1)} = 9 := by
      rw [AssignmentGame.matchingWeight, Finset.sum_pair (by decide)]
      norm_num [G, w]
    linarith
  have hworth_le : G.grandWorth ≤ 9 := by
    rw [← hsum]
    exact G.worth_le_of_isDualFeasible hfeas Finset.univ Finset.univ
  have hworth : G.grandWorth = 9 := le_antisymm hworth_le hworth_ge
  have hopt : G.IsDualOptimal u v := by
    refine ⟨hfeas, fun u' v' hfeas' ↦ ?_⟩
    rw [hsum, ← hworth]
    exact G.worth_le_of_isDualFeasible hfeas' Finset.univ Finset.univ
  exact ⟨G, u, v, by decide, hworth, (G.inCore_iff_isDualOptimal u v).mpr hopt, hopt⟩

end Papers.arxiv_2209_04903
