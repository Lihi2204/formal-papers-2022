module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George Spahn, "Enumerating solutions to grid based puzzles with a fixed number of rows",
arXiv:2202.06234, https://arxiv.org/abs/2202.06234. Original paper copyright (c) 2022 George Spahn,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2202_06234.CircuitBoard
public import Papers.arxiv_2202_06234.CircuitBoardThreeAutomaton

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Three-Row Circuit Board Prefix Graph and Frontier Invariant

This module develops the column-edge extraction `colOfGraph`, the prefix-cut subgraph
`prefixWithCut`, the column-reconstruction graph `graphOfCols`, the degree formula
`cb3_degree_formula`, and the column-frontier invariant `MatchesFrontier` relating $3 \times k$
Circuit Board spanning trees `CircuitBoardTree 3 k` to the $15$-state frontier automaton `CB3Step`
from `Papers.arxiv_2202_06234.CircuitBoardThreeAutomaton`.

## Main declarations

- `Papers.arxiv_2202_06234.colOfGraph`, `Papers.arxiv_2202_06234.colOfGraph_dec_irrel`
- `Papers.arxiv_2202_06234.prefixWithCut`, `Papers.arxiv_2202_06234.prefixWithCut_le`,
  `Papers.arxiv_2202_06234.prefixWithCut_mono`,
  `Papers.arxiv_2202_06234.prefixWithCut_zero`,
  `Papers.arxiv_2202_06234.prefixWithCut_eq_self`,
  `Papers.arxiv_2202_06234.prefixWithCut_adj_at_col`
- `Papers.arxiv_2202_06234.graphOfCols`,
  `Papers.arxiv_2202_06234.graphOfCols_le_rectGrid`,
  `Papers.arxiv_2202_06234.graphOfCols_colOfGraph`,
  `Papers.arxiv_2202_06234.colOfGraph_graphOfCols`
- `Papers.arxiv_2202_06234.cb3_degree_formula`
- `Papers.arxiv_2202_06234.MatchesFrontier`, `Papers.arxiv_2202_06234.matchesFrontier_zero`,
  `Papers.arxiv_2202_06234.matchesFrontier_self`

## Source correspondence

- `main.tex` (Section 6, lines 155–165):
  tracking vertex degrees and prefix connectivity partitions along the columns of a $3 \times k$
  grid for Circuit Board spanning trees.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2202_06234

open Combinatorics.Grid SimpleGraph Finset

@[expose] public section

section TreeAutomatonPrefix

private lemma fin3_eq_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> decide

private lemma ne_of_fst_ne {k : ℕ} {a b : Fin 3} {c : Fin k} (h : a ≠ b) :
    (a, c) ≠ (b, c) :=
  fun heq ↦ h (congrArg Prod.fst heq)

/-- Extract the column edge configuration `CB3Col` at column `c` from a subgraph
`T ≤ rectGridGraph 3 k`. For `c = k - 1`, all outgoing horizontal edges are `false`. -/
def colOfGraph {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) [DecidableRel T.Adj] (c : Fin k) :
    CB3Col where
  v01 := decide (T.Adj (0, c) (1, c))
  v12 := decide (T.Adj (1, c) (2, c))
  h0 := if h : c.1 + 1 < k then decide (T.Adj (0, c) (0, ⟨c.1 + 1, h⟩)) else false
  h1 := if h : c.1 + 1 < k then decide (T.Adj (1, c) (1, ⟨c.1 + 1, h⟩)) else false
  h2 := if h : c.1 + 1 < k then decide (T.Adj (2, c) (2, ⟨c.1 + 1, h⟩)) else false

/-- Definitional unfolding of `Papers.arxiv_2202_06234.colOfGraph`. -/
theorem colOfGraph_def {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) [DecidableRel T.Adj]
    (c : Fin k) :
    colOfGraph T c =
      ⟨decide (T.Adj (0, c) (1, c)),
       decide (T.Adj (1, c) (2, c)),
       if h : c.1 + 1 < k then decide (T.Adj (0, c) (0, ⟨c.1 + 1, h⟩)) else false,
       if h : c.1 + 1 < k then decide (T.Adj (1, c) (1, ⟨c.1 + 1, h⟩)) else false,
       if h : c.1 + 1 < k then decide (T.Adj (2, c) (2, ⟨c.1 + 1, h⟩)) else false⟩ := rfl

/-- Decidability-instance irrelevance for `Papers.arxiv_2202_06234.colOfGraph`. -/
theorem colOfGraph_dec_irrel {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    (d₁ d₂ : DecidableRel T.Adj) (c : Fin k) :
    @colOfGraph k T d₁ c = @colOfGraph k T d₂ c := by
  have h : d₁ = d₂ := Subsingleton.elim d₁ d₂
  subst h; rfl

/-- The prefix subgraph `T` on columns `0, ..., m - 1` together with the horizontal cut edges
joining column `m - 1` to column `m`. -/
def prefixWithCut {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) (m : ℕ) :
    SimpleGraph (Fin 3 × Fin k) where
  Adj u v := T.Adj u v ∧ (u.2.1 < m ∨ v.2.1 < m)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun u h ↦ T.loopless.irrefl u h.1⟩

/-- Definitional unfolding of `Papers.arxiv_2202_06234.prefixWithCut`. -/
theorem prefixWithCut_def {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) (m : ℕ) :
    prefixWithCut T m =
      { Adj := fun u v ↦ T.Adj u v ∧ (u.2.1 < m ∨ v.2.1 < m)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun u h ↦ T.loopless.irrefl u h.1⟩ } := rfl

/-- `prefixWithCut T m` is a subgraph of `T`. -/
theorem prefixWithCut_le {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) (m : ℕ) :
    prefixWithCut T m ≤ T := fun _ _ h ↦ h.1

/-- Monotonicity of `prefixWithCut T` in the column cutoff `m`. -/
theorem prefixWithCut_mono {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) : prefixWithCut T m₁ ≤ prefixWithCut T m₂ :=
  fun _ _ h ↦ ⟨h.1, h.2.imp (fun h1 ↦ lt_of_lt_of_le h1 hm) (fun h2 ↦ lt_of_lt_of_le h2 hm)⟩

/-- At `m = 0`, `prefixWithCut T 0` has no edges. -/
@[simp, grind =]
theorem prefixWithCut_zero {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) :
    prefixWithCut T 0 = ⊥ := by
  ext u v; simp [prefixWithCut]

/-- At `m = k`, `prefixWithCut T k` recovers all edges of `T`. -/
@[simp, grind =]
theorem prefixWithCut_eq_self {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) :
    prefixWithCut T k = T := by
  ext u v
  simp only [prefixWithCut, and_iff_left_iff_imp]
  intro _
  exact Or.inl u.2.isLt

/-- Reconstruct a simple graph on `Fin 3 × Fin k` from a column-choice sequence
`cols : Fin k → CB3Col`. -/
def graphOfCols {k : ℕ} (cols : Fin k → CB3Col) : SimpleGraph (Fin 3 × Fin k) where
  Adj u v :=
    (u.2 = v.2 ∧
      (((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) ∧ (cols u.2).v01 = true ∨
       ((u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)) ∧ (cols u.2).v12 = true)) ∨
    (u.1 = v.1 ∧
      ((u.2.1 + 1 = v.2.1 ∧ (cols u.2).hOut u.1 = true) ∨
       (v.2.1 + 1 = u.2.1 ∧ (cols v.2).hOut v.1 = true)))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hcol, hv⟩ | ⟨hrow, hh⟩
    · left; refine ⟨hcol.symm, ?_⟩
      rw [← hcol]; rcases hv with ⟨h01, hb⟩ | ⟨h12, hb⟩
      · exact Or.inl ⟨h01.symm.imp And.symm And.symm, hb⟩
      · exact Or.inr ⟨h12.symm.imp And.symm And.symm, hb⟩
    · right; refine ⟨hrow.symm, hh.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, ⟨h01, _⟩ | ⟨h12, _⟩⟩ | ⟨_, ⟨h1, _⟩ | ⟨h2, _⟩⟩
    · rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> rw [h0] at h1 <;> exact absurd h1 (by decide)
    · rcases h12 with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> rw [h1] at h2 <;> exact absurd h2 (by decide)
    · omega
    · omega⟩

/-- Definitional unfolding of `Papers.arxiv_2202_06234.graphOfCols`. -/
theorem graphOfCols_def {k : ℕ} (cols : Fin k → CB3Col) :
    graphOfCols cols =
      { Adj := fun u v ↦
          (u.2 = v.2 ∧
            (((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)) ∧ (cols u.2).v01 = true ∨
             ((u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1)) ∧ (cols u.2).v12 = true)) ∨
          (u.1 = v.1 ∧
            ((u.2.1 + 1 = v.2.1 ∧ (cols u.2).hOut u.1 = true) ∨
             (v.2.1 + 1 = u.2.1 ∧ (cols v.2).hOut v.1 = true)))
        symm := (graphOfCols cols).symm
        loopless := (graphOfCols cols).loopless } := rfl

/-- Decidability of adjacency in `Papers.arxiv_2202_06234.graphOfCols`. -/
instance instDecidableRelGraphOfCols {k : ℕ} (cols : Fin k → CB3Col) :
    DecidableRel (graphOfCols cols).Adj := fun u v ↦ by
  unfold graphOfCols
  infer_instance

/-- Every graph constructed by `Papers.arxiv_2202_06234.graphOfCols` is a subgraph of
`rectGridGraph 3 k`. -/
theorem graphOfCols_le_rectGrid {k : ℕ} (cols : Fin k → CB3Col) :
    graphOfCols cols ≤ rectGridGraph 3 k := by
  intro u v h
  rw [rectGridGraph_adj_iff]
  rcases h with ⟨hcol, ⟨h01, _⟩ | ⟨h12, _⟩⟩ | ⟨hrow, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · right; refine ⟨hcol, ?_⟩
    rcases h01 with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> simp [h0, h1]
  · right; refine ⟨hcol, ?_⟩
    rcases h12 with ⟨h1, h2⟩ | ⟨h2, h1⟩ <;> simp [h1, h2]
  · exact Or.inl ⟨hrow, Or.inl h1⟩
  · exact Or.inl ⟨hrow, Or.inr h2⟩

/-- Reconstructing `graphOfCols (colOfGraph T)` recovers any subgraph `T ≤ rectGridGraph 3 k`. -/
theorem graphOfCols_colOfGraph {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) :
    graphOfCols (colOfGraph T) = T := by
  ext u v
  constructor
  · intro h
    rcases h with ⟨hcol, ⟨h01, hb⟩ | ⟨h12, hb⟩⟩ | ⟨hrow, ⟨h1, hb⟩ | ⟨h2, hb⟩⟩
    · simp only [colOfGraph, decide_eq_true_eq] at hb
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hcol h01 hb; subst hcol
      rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb
      · exact hb.symm
    · simp only [colOfGraph, decide_eq_true_eq] at hb
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hcol h12 hb; subst hcol
      rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hb
      · exact hb.symm
    · rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hrow h1 hb; subst hrow
      have hlt : u2.1 + 1 < k := by have := v2.isLt; omega
      have hv2 : v2 = ⟨u2.1 + 1, hlt⟩ := Fin.ext h1.symm
      subst hv2
      fin_cases u1 <;>
        simpa [cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two, colOfGraph, hlt,
          Fin.zero_eta, Fin.isValue] using hb
    · rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hrow h2 hb; subst hrow
      have hlt : v2.1 + 1 < k := by have := u2.isLt; omega
      have hu2 : u2 = ⟨v2.1 + 1, hlt⟩ := Fin.ext h2.symm
      subst hu2
      fin_cases u1 <;>
        exact (by
          simpa [cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two, colOfGraph, hlt,
            Fin.zero_eta, Fin.isValue] using hb :
            T.Adj (_, v2) (_, ⟨v2.1 + 1, hlt⟩)).symm
  · intro hadj
    have hrect := rectGridGraph_adj_iff.mp (hle hadj)
    rcases hrect with ⟨hrow, h1 | h2⟩ | ⟨hcol, h1 | h2⟩
    · right; refine ⟨hrow, Or.inl ⟨h1, ?_⟩⟩
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hrow h1 hadj ⊢; subst hrow
      have hlt : u2.1 + 1 < k := by have := v2.isLt; omega
      have hv2 : v2 = ⟨u2.1 + 1, hlt⟩ := Fin.ext h1.symm
      subst hv2
      fin_cases u1 <;>
        simpa [cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two, colOfGraph, hlt] using hadj
    · right; refine ⟨hrow, Or.inr ⟨h2, ?_⟩⟩
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hrow h2 hadj ⊢; subst hrow
      have hlt : v2.1 + 1 < k := by have := u2.isLt; omega
      have hu2 : u2 = ⟨v2.1 + 1, hlt⟩ := Fin.ext h2.symm
      subst hu2
      fin_cases u1 <;>
        simpa [cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two, colOfGraph, hlt] using hadj.symm
    · left; refine ⟨hcol, ?_⟩
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hcol h1 hadj ⊢; subst hcol
      fin_cases u1 <;> fin_cases v1 <;> simp at h1 <;> simpa [colOfGraph] using hadj
    · left; refine ⟨hcol, ?_⟩
      rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
      dsimp only at hcol h2 hadj ⊢; subst hcol
      fin_cases u1 <;> fin_cases v1 <;> simp at h2 <;> simpa [colOfGraph] using hadj.symm

/-- Extracting columns from `graphOfCols cols` recovers `cols`, provided the last column has no
outgoing horizontal edges. -/
theorem colOfGraph_graphOfCols {k : ℕ} (cols : Fin k → CB3Col)
    (hlast : ∀ c : Fin k, ¬ (c.1 + 1 < k) → (cols c).h0 = false ∧ (cols c).h1 = false ∧
      (cols c).h2 = false) (c : Fin k) :
    colOfGraph (graphOfCols cols) c = cols c := by
  ext
  · simp [colOfGraph, graphOfCols]
  · simp [colOfGraph, graphOfCols]
  · simp only [colOfGraph]
    split_ifs with h
    · simp only [graphOfCols, cb3Col_hOut_zero]
      simp [show ¬ (c.1 + 1 + 1 = c.1) by omega]
    · exact (hlast c h).1.symm
  · simp only [colOfGraph]
    split_ifs with h
    · simp only [graphOfCols, cb3Col_hOut_one]
      simp [show ¬ (c.1 + 1 + 1 = c.1) by omega]
    · exact (hlast c h).2.1.symm
  · simp only [colOfGraph]
    split_ifs with h
    · simp only [graphOfCols, cb3Col_hOut_two]
      simp [show ¬ (c.1 + 1 + 1 = c.1) by omega]
    · exact (hlast c h).2.2.symm

/-- Local vertex degree formula at column `c` for any subgraph `T ≤ rectGridGraph 3 k` in terms
of the incoming horizontal edge indicators `hIn` and `colOfGraph T c`. -/
theorem cb3_degree_formula {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k))
    [DecidableRel T.Adj] (hle : T ≤ rectGridGraph 3 k) (c : Fin k) :
    let hIn : Fin 3 → Bool := fun i ↦
      if h : 0 < c.1 then decide (T.Adj (i, ⟨c.1 - 1, by omega⟩) (i, c)) else false
    let col := colOfGraph T c
    T.degree (0, c) =
      (if hIn 0 then 1 else 0) + (if col.v01 then 1 else 0) + (if col.h0 then 1 else 0) ∧
    T.degree (1, c) =
      (if hIn 1 then 1 else 0) + (if col.v01 then 1 else 0) +
        (if col.v12 then 1 else 0) + (if col.h1 then 1 else 0) ∧
    T.degree (2, c) =
      (if hIn 2 then 1 else 0) + (if col.v12 then 1 else 0) + (if col.h2 then 1 else 0) := by
  intro hIn col
  have hcard : ∀ r : Fin 3, T.degree (r, c) =
      ∑ x : Fin 3, ∑ y : Fin k, if T.Adj (r, c) (x, y) then 1 else 0 := by
    intro r
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_def]
    rw [Set.toFinset_card, Fintype.card_of_subtype (Finset.univ.filter fun v ↦ T.Adj (r, c) v)
      (by intro v; simp)]
    rw [Finset.card_filter, Fintype.sum_prod_type]
  have hsum_col : ∀ r : Fin 3,
      (∑ y : Fin k, if T.Adj (r, c) (r, y) then 1 else 0) =
        (if hIn r then 1 else 0) + (if col.hOut r then 1 else 0) := by
    intro r
    have hsplit : ∀ y : Fin k, T.Adj (r, c) (r, y) →
        (∃ h : 0 < c.1, y = ⟨c.1 - 1, by omega⟩) ∨
        (∃ h : c.1 + 1 < k, y = ⟨c.1 + 1, h⟩) := by
      intro y hadj
      have hrect := rectGridGraph_adj_iff.mp (hle hadj)
      rcases hrect with ⟨_, h1 | h2⟩ | ⟨_, h1 | h2⟩
      · dsimp only at h1; right; refine ⟨by have := y.isLt; omega, Fin.ext (by dsimp only; omega)⟩
      · dsimp only at h2; left; refine ⟨by omega, Fin.ext (by dsimp only; omega)⟩
      · dsimp only at h1; omega
      · dsimp only at h2; omega
    have hprev_ne_next : ∀ (h1 : 0 < c.1) (h2 : c.1 + 1 < k),
        (⟨c.1 - 1, by omega⟩ : Fin k) ≠ ⟨c.1 + 1, h2⟩ := by
      intro h1 h2 heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have hout_eq : (if col.hOut r then (1 : ℕ) else 0) =
        if h : c.1 + 1 < k then if T.Adj (r, c) (r, ⟨c.1 + 1, h⟩) then 1 else 0 else 0 := by
      rcases fin3_eq_cases r with rfl | rfl | rfl <;>
        simp only [col, colOfGraph, cb3Col_hOut_zero, cb3Col_hOut_one, cb3Col_hOut_two] <;>
        split_ifs <;> simp_all
    have hin_eq : (if hIn r then (1 : ℕ) else 0) =
        if h : 0 < c.1 then if T.Adj (r, c) (r, ⟨c.1 - 1, by omega⟩) then 1 else 0 else 0 := by
      dsimp only [hIn]
      by_cases h1 : 0 < c.1
      · simp only [h1, ↓reduceDIte, decide_eq_true_eq, T.adj_comm]
      · simp only [h1, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    rw [hin_eq, hout_eq]
    by_cases h1 : 0 < c.1 <;> by_cases h2 : c.1 + 1 < k
    · let y₁ : Fin k := ⟨c.1 - 1, by omega⟩
      let y₂ : Fin k := ⟨c.1 + 1, h2⟩
      rw [← Finset.sum_subset (Finset.subset_univ ({y₁, y₂} : Finset (Fin k)))]
      · rw [Finset.sum_pair (hprev_ne_next h1 h2)]; simp [h1, h2]
      · intro y _ hy
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        rw [ite_eq_right]
        intro hadj
        rcases hsplit y hadj with ⟨_, heq⟩ | ⟨_, heq⟩
        · exact hy.1 heq
        · exact hy.2 heq
    · let y₁ : Fin k := ⟨c.1 - 1, by omega⟩
      rw [← Finset.sum_subset (Finset.subset_univ ({y₁} : Finset (Fin k)))]
      · rw [Finset.sum_singleton]; simp [h1, h2, y₁]
      · intro y _ hy
        simp only [Finset.mem_singleton] at hy
        rw [ite_eq_right]
        intro hadj
        rcases hsplit y hadj with ⟨_, heq⟩ | ⟨h2', _⟩
        · exact hy heq
        · exact h2 h2'
    · let y₂ : Fin k := ⟨c.1 + 1, h2⟩
      rw [← Finset.sum_subset (Finset.subset_univ ({y₂} : Finset (Fin k)))]
      · rw [Finset.sum_singleton]; simp [h1, h2, y₂]
      · intro y _ hy
        simp only [Finset.mem_singleton] at hy
        rw [ite_eq_right]
        intro hadj
        rcases hsplit y hadj with ⟨h1', _⟩ | ⟨_, heq⟩
        · exact h1 h1'
        · exact hy heq
    · rw [Finset.sum_eq_zero]
      · simp [h1, h2]
      · intro y _
        rw [ite_eq_right]
        intro hadj
        rcases hsplit y hadj with ⟨h1', _⟩ | ⟨h2', _⟩
        · exact h1 h1'
        · exact h2 h2'
  have hsum_other : ∀ r x : Fin 3, r ≠ x →
      (∑ y : Fin k, if T.Adj (r, c) (x, y) then 1 else 0) =
        if T.Adj (r, c) (x, c) then 1 else 0 := by
    intro r x hne
    rw [Finset.sum_eq_single c]
    · intro y _ hyc
      rw [ite_eq_right]
      intro hadj
      rcases rectGridGraph_adj_iff.mp (hle hadj) with ⟨hrow, _⟩ | ⟨hcol, _⟩
      · exact hne hrow
      · exact hyc hcol.symm
    · intro hm; exact (hm (Finset.mem_univ c)).elim
  have hno02 : ¬ T.Adj (0, c) (2, c) := fun hadj ↦ by
    have hrect := rectGridGraph_adj_iff.mp (hle hadj)
    simp at hrect
  have hno20 : ¬ T.Adj (2, c) (0, c) := fun hadj ↦ hno02 hadj.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hcard 0, Fin.sum_univ_three, hsum_col 0, hsum_other 0 1 (by decide),
      hsum_other 0 2 (by decide), ite_eq_right hno02]
    dsimp only [col, colOfGraph]
    simp only [cb3Col_hOut_zero, decide_eq_true_eq, add_zero]
    by_cases hc0 : 0 < c.1 <;> by_cases hck : c.1 + 1 < k <;> by_cases hv : T.Adj (0, c) (1, c) <;>
      simp [hck, hv] <;> split_ifs <;> omega
  · rw [hcard 1, Fin.sum_univ_three, hsum_other 1 0 (by decide), hsum_col 1,
      hsum_other 1 2 (by decide)]
    have hsym : T.Adj (1, c) (0, c) ↔ T.Adj (0, c) (1, c) := T.adj_comm _ _
    dsimp only [col, colOfGraph]
    simp only [cb3Col_hOut_one, decide_eq_true_eq, hsym]
    by_cases hc0 : 0 < c.1 <;> by_cases hck : c.1 + 1 < k <;>
      by_cases hv1 : T.Adj (0, c) (1, c) <;> by_cases hv2 : T.Adj (1, c) (2, c) <;>
      simp [hck, hv1, hv2] <;> split_ifs <;> omega
  · rw [hcard 2, Fin.sum_univ_three, hsum_other 2 0 (by decide), hsum_other 2 1 (by decide),
      hsum_col 2, ite_eq_right hno20]
    have hsym : T.Adj (2, c) (1, c) ↔ T.Adj (1, c) (2, c) := T.adj_comm _ _
    dsimp only [col, colOfGraph]
    simp only [cb3Col_hOut_two, decide_eq_true_eq, hsym, zero_add]
    by_cases hc0 : 0 < c.1 <;> by_cases hck : c.1 + 1 < k <;>
      by_cases hv : T.Adj (1, c) (2, c) <;>
      simp [hck, hv] <;> split_ifs <;> omega

/-- Frontier invariant at column boundary `m ≤ k` (`m` columns `0, ..., m - 1` processed). -/
def MatchesFrontier {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) (m : ℕ) (s : CB3State) : Prop :=
  if m = 0 then
    s = CB3State.start
  else if hlt : m < k then
    s ≠ CB3State.start ∧ s ≠ CB3State.accept ∧
    (∀ i : Fin 3, s.hMask i = true ↔ T.Adj (i, ⟨m - 1, by omega⟩) (i, ⟨m, hlt⟩)) ∧
    (prefixWithCut T m).IsAcyclic ∧
    (∀ u : Fin 3 × Fin k, u.2.1 < m →
      ∃ i : Fin 3, s.hMask i = true ∧ (prefixWithCut T m).Reachable u (i, ⟨m, hlt⟩)) ∧
    (∀ i j : Fin 3, s.hMask i = true → s.hMask j = true →
      ((prefixWithCut T m).Reachable (i, ⟨m, hlt⟩) (j, ⟨m, hlt⟩) ↔ s.compId i = s.compId j))
  else
    s = CB3State.accept ∧ T.IsTree

/-- Definitional unfolding of `Papers.arxiv_2202_06234.MatchesFrontier`. -/
theorem matchesFrontier_def {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) (m : ℕ) (s : CB3State) :
    MatchesFrontier T m s =
      (if m = 0 then
        s = CB3State.start
      else if hlt : m < k then
        s ≠ CB3State.start ∧ s ≠ CB3State.accept ∧
        (∀ i : Fin 3, s.hMask i = true ↔ T.Adj (i, ⟨m - 1, by omega⟩) (i, ⟨m, hlt⟩)) ∧
        (prefixWithCut T m).IsAcyclic ∧
        (∀ u : Fin 3 × Fin k, u.2.1 < m →
          ∃ i : Fin 3, s.hMask i = true ∧ (prefixWithCut T m).Reachable u (i, ⟨m, hlt⟩)) ∧
        (∀ i j : Fin 3, s.hMask i = true → s.hMask j = true →
          ((prefixWithCut T m).Reachable (i, ⟨m, hlt⟩) (j, ⟨m, hlt⟩) ↔ s.compId i = s.compId j))
      else
        s = CB3State.accept ∧ T.IsTree) := rfl

/-- Frontier invariant at `m = 0`: `MatchesFrontier T 0 s ↔ s = CB3State.start`. -/
@[simp, grind =]
theorem matchesFrontier_zero {k : ℕ} (T : SimpleGraph (Fin 3 × Fin k)) (s : CB3State) :
    MatchesFrontier T 0 s ↔ s = CB3State.start := by
  simp [matchesFrontier_def]

/-- Frontier invariant at the final boundary `m = k` (`k ≠ 0`):
`MatchesFrontier T k s ↔ s = CB3State.accept ∧ T.IsTree`. -/
theorem matchesFrontier_self {k : ℕ} (hk : k ≠ 0) (T : SimpleGraph (Fin 3 × Fin k))
    (s : CB3State) :
    MatchesFrontier T k s ↔ s = CB3State.accept ∧ T.IsTree := by
  simp [matchesFrontier_def, hk]

/-- Every edge of `prefixWithCut T m` either stays within columns `< m` or crosses between
`m - 1` and `m`. -/
theorem prefixWithCut_adj_at_col {k : ℕ} {T : SimpleGraph (Fin 3 × Fin k)}
    (hle : T ≤ rectGridGraph 3 k) {m : ℕ} {u v : Fin 3 × Fin k}
    (h : (prefixWithCut T m).Adj u v) :
    u.2.1 ≤ m ∧ v.2.1 ≤ m ∧
      (u.2.1 = m → v.2.1 + 1 = m ∧ u.1 = v.1) ∧
      (v.2.1 = m → u.2.1 + 1 = m ∧ u.1 = v.1) := by
  have hrect := rectGridGraph_adj_iff.mp (hle h.1)
  rcases h.2 with hu | hv <;> rcases hrect with ⟨hrow, h1 | h2⟩ | ⟨hcol, _⟩
  · refine ⟨by omega, by omega, fun h' ↦ by omega, fun _ ↦ ⟨by omega, hrow⟩⟩
  · refine ⟨by omega, by omega, fun h' ↦ by omega, fun h' ↦ by omega⟩
  · have : u.2.1 = v.2.1 := congrArg Fin.val hcol
    refine ⟨by omega, by omega, fun h' ↦ by omega, fun h' ↦ by omega⟩
  · refine ⟨by omega, by omega, fun h' ↦ by omega, fun h' ↦ by omega⟩
  · refine ⟨by omega, by omega, fun _ ↦ ⟨by omega, hrow⟩, fun h' ↦ by omega⟩
  · have : u.2.1 = v.2.1 := congrArg Fin.val hcol
    refine ⟨by omega, by omega, fun h' ↦ by omega, fun h' ↦ by omega⟩

end TreeAutomatonPrefix

end

end Papers.arxiv_2202_06234
