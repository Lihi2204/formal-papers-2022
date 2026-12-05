module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abeer M. Albalahi, Igor Z. Milovanovic,
   Zahid Raza, Akbar Ali, Amjad E. Hamza, "On the Vertex-Degree-Function Indices of Connected
   (n,m)-Graphs of Maximum Degree at Most Four", arXiv:2207.00353,
   https://arxiv.org/abs/2207.00353. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00353.MainBounds

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Concrete Chemical Graphs and Evaluation Helpers (`arXiv:2207.00353`)

Concrete finite simple graph constructions, degree-profile evaluation lemmas, and verified
chemical invariants supporting the errata counterexamples and joint non-vacuity witnesses for the
bounds in `MainBounds.lean`, `RandicExdegLodeg.lean`, and `ZagrebForgotten.lean`, proved under
standard Lean axioms.

## Main declarations

- Degree-profile and index evaluation helpers:
  `Papers.arxiv_2207_00353.card_edgeFinset_eq_of_degree_eq`,
  `Papers.arxiv_2207_00353.degreeSet_eq_of_degree_eq`,
  `Papers.arxiv_2207_00353.degreeCount_eq_of_degree_eq`,
  `Papers.arxiv_2207_00353.vertexDegreeFunctionIndex_eq_of_degree_eq`,
  `Papers.arxiv_2207_00353.vertexDegreeFunctionIndex_of_regular`,
  `Papers.arxiv_2207_00353.forgottenCoindex_eq_natCast`,
  `Papers.arxiv_2207_00353.xi_neg_sq`,
  `Papers.arxiv_2207_00353.xi_pos_neg_sq`.
- Concrete chemical graphs, degree formulas, and verified invariants:
  `Papers.arxiv_2207_00353.starChemicalGraph`,
  `Papers.arxiv_2207_00353.starChemicalGraph_invariants`,
  `Papers.arxiv_2207_00353.subdividedStar6`,
  `Papers.arxiv_2207_00353.subdividedStar6_invariants`,
  `Papers.arxiv_2207_00353.subdividedStar7`,
  `Papers.arxiv_2207_00353.subdividedStar7_invariants`,
  `Papers.arxiv_2207_00353.doubleLeafTree11`,
  `Papers.arxiv_2207_00353.doubleLeafTree11_invariants`,
  `Papers.arxiv_2207_00353.subdividedK5`,
  `Papers.arxiv_2207_00353.subdividedK5_invariants`,
  `Papers.arxiv_2207_00353.circulantFour11`,
  `Papers.arxiv_2207_00353.circulantFour11_invariants`,
  `Papers.arxiv_2207_00353.subdividedCirculant12`,
  `Papers.arxiv_2207_00353.subdividedCirculant12_invariants`,
  `Papers.arxiv_2207_00353.top_fin_five_invariants`.

## Source correspondence

- `main.tex` (Section 2):
  - Extremal chemical graphs across `2m - n ≡ 0, 1, 2 (mod 3)` and `11 ≤ n`:
    `starChemicalGraph`, `subdividedStar6`, `subdividedStar7`, `doubleLeafTree11`.
  - Boundary `1 ∉ degreeSet` extremal graphs (`{4}` and `{2, 4}`):
    `top_fin_five_invariants`, `subdividedK5`, `circulantFour11`, `subdividedCirculant12`.
-/

public section

namespace Papers.arxiv_2207_00353

open SimpleGraph
open scoped Finset

section Helpers

/-- Computes the edge count `#G.edgeFinset` from an explicit vertex degree formula `d` whose sum is
`2 * m`. -/
theorem card_edgeFinset_eq_of_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : V → ℕ} {m : ℕ} (hdeg : ∀ v : V, G.degree v = d v)
    (hsum : ∑ v : V, d v = 2 * m) : #G.edgeFinset = m := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 : ∑ v : V, G.degree v = ∑ v : V, d v := Finset.sum_congr rfl fun v _ ↦ hdeg v
  omega

/-- Identifies `G.degreeSet` with a finite set `S` from an explicit vertex degree formula `d`
taking values in `S` and attaining every element of `S`. -/
theorem degreeSet_eq_of_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : V → ℕ} (hdeg : ∀ v : V, G.degree v = d v) {S : Finset ℕ}
    (hmem : ∀ v : V, d v ∈ S) (hwit : ∀ k ∈ S, ∃ v : V, d v = k) :
    G.degreeSet = S := by
  ext k
  rw [G.mem_degreeSet_iff]
  constructor
  · rintro ⟨v, rfl⟩
    rw [hdeg v]
    exact hmem v
  · intro hk
    obtain ⟨v, hv⟩ := hwit k hk
    exact ⟨v, (hdeg v).trans hv⟩

/-- Computes `G.degreeCount r` from an explicit vertex degree formula `d`. -/
theorem degreeCount_eq_of_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : V → ℕ} (hdeg : ∀ v : V, G.degree v = d v) {r c : ℕ}
    (hcnt : (Finset.univ.filter fun v : V ↦ d v = r).card = c) :
    G.degreeCount r = c := by
  rw [degreeCount_def]
  have hfilt : (Finset.univ.filter fun v : V ↦ G.degree v = r) =
      Finset.univ.filter fun v : V ↦ d v = r := by
    ext v
    simp [hdeg v]
  rw [hfilt, hcnt]

/-- Evaluates `G.vertexDegreeFunctionIndex f` using an explicit vertex degree formula `d`. -/
theorem vertexDegreeFunctionIndex_eq_of_degree_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : V → ℕ} (hdeg : ∀ v : V, G.degree v = d v)
    (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f = ∑ v : V, f (d v) := by
  rw [G.vertexDegreeFunctionIndex_def]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [hdeg v]

/-- Evaluates `G.vertexDegreeFunctionIndex f` for a `k`-regular finite simple graph. -/
theorem vertexDegreeFunctionIndex_of_regular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hdeg : ∀ v : V, G.degree v = k)
    (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f = (Fintype.card V : ℝ) * f k := by
  rw [vertexDegreeFunctionIndex_eq_of_degree_eq G hdeg f, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]

/-- Evaluates `G.forgottenCoindex` as a natural-number sum cast to `ℝ` from an explicit vertex
degree formula `d`. -/
theorem forgottenCoindex_eq_natCast {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : V → ℕ} (hdeg : ∀ v : V, G.degree v = d v) :
    G.forgottenCoindex =
      ((∑ v : V, (Fintype.card V - 1 - d v) * d v ^ 2 : ℕ) : ℝ) := by
  rw [G.forgottenCoindex_def, vertexDegreeFunctionIndex_eq_of_degree_eq G hdeg]
  push_cast
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hlt : d v < Fintype.card V := hdeg v ▸ G.degree_lt_card_verts v
  have h1 : 1 ≤ Fintype.card V := Nat.one_le_of_lt hlt
  have h2 : d v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt hlt
  rw [Nat.cast_sub h2, Nat.cast_sub h1]
  simp

/-- The quadratic function `d ↦ d ^ 2` satisfies the negative-`ξ` hypotheses of the upper bound. -/
theorem xi_neg_sq :
    xiOne (fun d : ℕ ↦ (d : ℝ) ^ 2) < 0 ∧ xiTwo (fun d : ℕ ↦ (d : ℝ) ^ 2) < 0 ∧
      2 * xiTwo (fun d : ℕ ↦ (d : ℝ) ^ 2) < xiOne (fun d : ℕ ↦ (d : ℝ) ^ 2) ∧
      xiOne (fun d : ℕ ↦ (d : ℝ) ^ 2) < xiTwo (fun d : ℕ ↦ (d : ℝ) ^ 2) / 2 := by
  rw [xiOne_def, xiTwo_def]
  norm_num

/-- The negated quadratic function `d ↦ -(d ^ 2)` satisfies the positive-`ξ` hypotheses of the lower
bound. -/
theorem xi_pos_neg_sq :
    0 < xiOne (fun d : ℕ ↦ -((d : ℝ) ^ 2)) ∧ 0 < xiTwo (fun d : ℕ ↦ -((d : ℝ) ^ 2)) ∧
      xiTwo (fun d : ℕ ↦ -((d : ℝ) ^ 2)) / 2 < xiOne (fun d : ℕ ↦ -((d : ℝ) ^ 2)) ∧
      xiOne (fun d : ℕ ↦ -((d : ℝ) ^ 2)) < 2 * xiTwo (fun d : ℕ ↦ -((d : ℝ) ^ 2)) := by
  rw [xiOne_def, xiTwo_def]
  norm_num

end Helpers

/-! ### Concrete Graph Constructions and Verified Invariants -/

section ConcreteGraphs

/-- The `5`-vertex star graph `K_{1,4}` (`0` adjacent to `1, 2, 3, 4`). -/
@[expose] def starChemicalGraph : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩

/-- Adjacency characterization for `starChemicalGraph`. -/
theorem starChemicalGraph_adj (u v : Fin 5) :
    starChemicalGraph.Adj u v ↔ (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0) := Iff.rfl

instance instDecidableRelStarChemicalGraphAdj : DecidableRel starChemicalGraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (starChemicalGraph_adj _ _)

/-- Explicit vertex degrees of `starChemicalGraph`. -/
theorem starChemicalGraph_degree_eq :
    ∀ v : Fin 5, starChemicalGraph.degree v = if v = 0 then 4 else 1 := by
  decide

/-- Verified chemical invariants of `starChemicalGraph`. -/
theorem starChemicalGraph_invariants :
    Fintype.card (Fin 5) = 5 ∧ starChemicalGraph.Connected ∧ starChemicalGraph.maxDegree ≤ 4 ∧
      #starChemicalGraph.edgeFinset = 4 ∧
      (2 * (#starChemicalGraph.edgeFinset : ℤ) - (Fintype.card (Fin 5) : ℤ)) % 3 = 0 ∧
      starChemicalGraph.degreeSet = {1, 4} ∧
      IsExtremalChemicalDegreeSet starChemicalGraph := by
  have hconn : starChemicalGraph.Connected :=
    Connected.of_isUniversal (v := 0) fun w hw ↦
      (starChemicalGraph_adj 0 w).mpr (Or.inl ⟨rfl, hw.symm⟩)
  have hmax : starChemicalGraph.maxDegree ≤ 4 :=
    (starChemicalGraph.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [starChemicalGraph_degree_eq]
      split_ifs <;> omega
  have hedge : #starChemicalGraph.edgeFinset = 4 :=
    card_edgeFinset_eq_of_degree_eq starChemicalGraph starChemicalGraph_degree_eq (by decide)
  have hmod : (2 * (#starChemicalGraph.edgeFinset : ℤ) - (Fintype.card (Fin 5) : ℤ)) % 3 = 0 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : starChemicalGraph.degreeSet = {1, 4} :=
    degreeSet_eq_of_degree_eq starChemicalGraph starChemicalGraph_degree_eq (by decide) (by decide)
  have hext : IsExtremalChemicalDegreeSet starChemicalGraph :=
    (isExtremalChemicalDegreeSet_iff_mod_zero starChemicalGraph hmod).mpr (Or.inl hdegSet)
  exact ⟨Fintype.card_fin 5, hconn, hmax, hedge, hmod, hdegSet, hext⟩

/-- The `6`-vertex subdivided star (`0` adjacent to `1, 2, 3, 4`, and `1` adjacent to `5`). -/
@[expose] def subdividedStar6 : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4)) ∨
      ((u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1))
  symm := ⟨by
    intro _ _ h
    rcases h with (h0 | h0) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl (Or.inr h0)
    · exact Or.inl (Or.inl h0)
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    intro _ h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩

/-- Adjacency characterization for `subdividedStar6`. -/
theorem subdividedStar6_adj (u v : Fin 6) :
    subdividedStar6.Adj u v ↔
      ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4)) ∨
        ((u.val = 1 ∧ v.val = 5) ∨ (u.val = 5 ∧ v.val = 1)) := Iff.rfl

instance instDecidableRelSubdividedStar6Adj : DecidableRel subdividedStar6.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (subdividedStar6_adj _ _)

/-- Explicit vertex degrees of `subdividedStar6`. -/
theorem subdividedStar6_degree_eq :
    ∀ v : Fin 6,
      subdividedStar6.degree v = if v.val = 0 then 4 else if v.val = 1 then 2 else 1 := by
  decide

/-- Verified chemical invariants of `subdividedStar6`. -/
theorem subdividedStar6_invariants :
    5 ≤ Fintype.card (Fin 6) ∧ subdividedStar6.Connected ∧ subdividedStar6.maxDegree ≤ 4 ∧
      #subdividedStar6.edgeFinset = 5 ∧
      (2 * (#subdividedStar6.edgeFinset : ℤ) - (Fintype.card (Fin 6) : ℤ)) % 3 = 1 ∧
      subdividedStar6.degreeSet = {1, 2, 4} ∧ subdividedStar6.degreeCount 2 = 1 ∧
      IsExtremalChemicalDegreeSet subdividedStar6 := by
  have hconn : subdividedStar6.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : subdividedStar6.Adj 0 1)).trans
        (Adj.reachable (by decide : subdividedStar6.Adj 1 5))
  have hmax : subdividedStar6.maxDegree ≤ 4 :=
    (subdividedStar6.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [subdividedStar6_degree_eq]
      split_ifs <;> omega
  have hedge : #subdividedStar6.edgeFinset = 5 :=
    card_edgeFinset_eq_of_degree_eq subdividedStar6 subdividedStar6_degree_eq (by decide)
  have hmod : (2 * (#subdividedStar6.edgeFinset : ℤ) - (Fintype.card (Fin 6) : ℤ)) % 3 = 1 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : subdividedStar6.degreeSet = {1, 2, 4} :=
    degreeSet_eq_of_degree_eq subdividedStar6 subdividedStar6_degree_eq (by decide) (by decide)
  have hcnt2 : subdividedStar6.degreeCount 2 = 1 :=
    degreeCount_eq_of_degree_eq subdividedStar6 subdividedStar6_degree_eq (by decide)
  have hext : IsExtremalChemicalDegreeSet subdividedStar6 :=
    (isExtremalChemicalDegreeSet_iff_mod_one subdividedStar6 hmod).mpr ⟨Or.inl hdegSet, hcnt2⟩
  exact ⟨by decide, hconn, hmax, hedge, hmod, hdegSet, hcnt2, hext⟩

/-- The `7`-vertex subdivided star (`0` adjacent to `1, 2, 3, 4`, and `1` adjacent to `5, 6`). -/
@[expose] def subdividedStar7 : SimpleGraph (Fin 7) where
  Adj u v :=
    ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4)) ∨
      ((u.val = 1 ∧ (v.val = 5 ∨ v.val = 6)) ∨ (v.val = 1 ∧ (u.val = 5 ∨ u.val = 6)))
  symm := ⟨by
    intro _ _ h
    rcases h with (h0 | h0) | (h1 | h1)
    · exact Or.inl (Or.inr h0)
    · exact Or.inl (Or.inl h0)
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h1)⟩
  loopless := ⟨by
    intro _ h
    rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩

/-- Adjacency characterization for `subdividedStar7`. -/
theorem subdividedStar7_adj (u v : Fin 7) :
    subdividedStar7.Adj u v ↔
      ((u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ 4) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ 4)) ∨
        ((u.val = 1 ∧ (v.val = 5 ∨ v.val = 6)) ∨ (v.val = 1 ∧ (u.val = 5 ∨ u.val = 6))) :=
  Iff.rfl

instance instDecidableRelSubdividedStar7Adj : DecidableRel subdividedStar7.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (subdividedStar7_adj _ _)

/-- Explicit vertex degrees of `subdividedStar7`. -/
theorem subdividedStar7_degree_eq :
    ∀ v : Fin 7,
      subdividedStar7.degree v = if v.val = 0 then 4 else if v.val = 1 then 3 else 1 := by
  decide

/-- Verified chemical invariants of `subdividedStar7`. -/
theorem subdividedStar7_invariants :
    5 ≤ Fintype.card (Fin 7) ∧ subdividedStar7.Connected ∧ subdividedStar7.maxDegree ≤ 4 ∧
      #subdividedStar7.edgeFinset = 6 ∧
      (2 * (#subdividedStar7.edgeFinset : ℤ) - (Fintype.card (Fin 7) : ℤ)) % 3 = 2 ∧
      subdividedStar7.degreeSet = {1, 3, 4} ∧ subdividedStar7.degreeCount 3 = 1 ∧
      IsExtremalChemicalDegreeSet subdividedStar7 := by
  have hconn : subdividedStar7.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : subdividedStar7.Adj 0 1)).trans
        (Adj.reachable (by decide : subdividedStar7.Adj 1 5))
    · exact (Adj.reachable (by decide : subdividedStar7.Adj 0 1)).trans
        (Adj.reachable (by decide : subdividedStar7.Adj 1 6))
  have hmax : subdividedStar7.maxDegree ≤ 4 :=
    (subdividedStar7.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [subdividedStar7_degree_eq]
      split_ifs <;> omega
  have hedge : #subdividedStar7.edgeFinset = 6 :=
    card_edgeFinset_eq_of_degree_eq subdividedStar7 subdividedStar7_degree_eq (by decide)
  have hmod : (2 * (#subdividedStar7.edgeFinset : ℤ) - (Fintype.card (Fin 7) : ℤ)) % 3 = 2 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : subdividedStar7.degreeSet = {1, 3, 4} :=
    degreeSet_eq_of_degree_eq subdividedStar7 subdividedStar7_degree_eq (by decide) (by decide)
  have hcnt3 : subdividedStar7.degreeCount 3 = 1 :=
    degreeCount_eq_of_degree_eq subdividedStar7 subdividedStar7_degree_eq (by decide)
  have hext : IsExtremalChemicalDegreeSet subdividedStar7 :=
    (isExtremalChemicalDegreeSet_iff_mod_two subdividedStar7 hmod).mpr ⟨hdegSet, hcnt3⟩
  exact ⟨by decide, hconn, hmax, hedge, hmod, hdegSet, hcnt3, hext⟩

/-- The `11`-vertex tree formed by path `0-1-2` with leaves `3, 4, 5` on `0`, `6, 7` on `1`,
and `8, 9, 10` on `2`. -/
@[expose] def doubleLeafTree11 : SimpleGraph (Fin 11) where
  Adj u v :=
    ((u.val = 0 ∧ (v.val = 1 ∨ (3 ≤ v.val ∧ v.val ≤ 5))) ∨
      (u.val = 1 ∧ (v.val = 2 ∨ v.val = 6 ∨ v.val = 7)) ∨
      (u.val = 2 ∧ 8 ≤ v.val ∧ v.val ≤ 10)) ∨
    ((v.val = 0 ∧ (u.val = 1 ∨ (3 ≤ u.val ∧ u.val ≤ 5))) ∨
      (v.val = 1 ∧ (u.val = 2 ∨ u.val = 6 ∨ u.val = 7)) ∨
      (v.val = 2 ∧ 8 ≤ u.val ∧ u.val ≤ 10))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h <;> omega⟩

/-- Adjacency characterization for `doubleLeafTree11`. -/
theorem doubleLeafTree11_adj (u v : Fin 11) :
    doubleLeafTree11.Adj u v ↔
      ((u.val = 0 ∧ (v.val = 1 ∨ (3 ≤ v.val ∧ v.val ≤ 5))) ∨
        (u.val = 1 ∧ (v.val = 2 ∨ v.val = 6 ∨ v.val = 7)) ∨
        (u.val = 2 ∧ 8 ≤ v.val ∧ v.val ≤ 10)) ∨
      ((v.val = 0 ∧ (u.val = 1 ∨ (3 ≤ u.val ∧ u.val ≤ 5))) ∨
        (v.val = 1 ∧ (u.val = 2 ∨ u.val = 6 ∨ u.val = 7)) ∨
        (v.val = 2 ∧ 8 ≤ u.val ∧ u.val ≤ 10)) := Iff.rfl

instance instDecidableRelDoubleLeafTree11Adj : DecidableRel doubleLeafTree11.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (doubleLeafTree11_adj _ _)

/-- Explicit vertex degrees of `doubleLeafTree11`. -/
theorem doubleLeafTree11_degree_eq :
    ∀ v : Fin 11, doubleLeafTree11.degree v = if v.val ≤ 2 then 4 else 1 := by
  decide

/-- Verified chemical invariants of `doubleLeafTree11`. -/
theorem doubleLeafTree11_invariants :
    11 ≤ Fintype.card (Fin 11) ∧ doubleLeafTree11.Connected ∧ doubleLeafTree11.maxDegree ≤ 4 ∧
      #doubleLeafTree11.edgeFinset = 10 ∧
      (2 * (#doubleLeafTree11.edgeFinset : ℤ) - (Fintype.card (Fin 11) : ℤ)) % 3 = 0 ∧
      doubleLeafTree11.degreeSet = {1, 4} ∧
      IsExtremalChemicalDegreeSet doubleLeafTree11 := by
  have hconn : doubleLeafTree11.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨1, fun w ↦ ?_⟩
    fin_cases w
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 1
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : doubleLeafTree11.Adj 1 0)).trans
        (Adj.reachable (by decide : doubleLeafTree11.Adj 0 3))
    · exact (Adj.reachable (by decide : doubleLeafTree11.Adj 1 0)).trans
        (Adj.reachable (by decide : doubleLeafTree11.Adj 0 4))
    · exact (Adj.reachable (by decide : doubleLeafTree11.Adj 1 0)).trans
        (Adj.reachable (by decide : doubleLeafTree11.Adj 0 5))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : doubleLeafTree11.Adj 1 2)).trans
        (Adj.reachable (by decide : doubleLeafTree11.Adj 2 8))
    · exact (Adj.reachable (by decide : doubleLeafTree11.Adj 1 2)).trans
        (Adj.reachable (by decide : doubleLeafTree11.Adj 2 9))
    · exact (Adj.reachable (by decide : doubleLeafTree11.Adj 1 2)).trans
        (Adj.reachable (by decide : doubleLeafTree11.Adj 2 10))
  have hmax : doubleLeafTree11.maxDegree ≤ 4 :=
    (doubleLeafTree11.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [doubleLeafTree11_degree_eq]
      split_ifs <;> omega
  have hedge : #doubleLeafTree11.edgeFinset = 10 :=
    card_edgeFinset_eq_of_degree_eq doubleLeafTree11 doubleLeafTree11_degree_eq (by decide)
  have hmod : (2 * (#doubleLeafTree11.edgeFinset : ℤ) - (Fintype.card (Fin 11) : ℤ)) % 3 = 0 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : doubleLeafTree11.degreeSet = {1, 4} :=
    degreeSet_eq_of_degree_eq doubleLeafTree11 doubleLeafTree11_degree_eq (by decide) (by decide)
  have hext : IsExtremalChemicalDegreeSet doubleLeafTree11 :=
    (isExtremalChemicalDegreeSet_iff_mod_zero doubleLeafTree11 hmod).mpr (Or.inl hdegSet)
  exact ⟨by decide, hconn, hmax, hedge, hmod, hdegSet, hext⟩

/-- The `6`-vertex graph obtained by subdividing edge `{0, 1}` of `K₅` with vertex `5`. -/
@[expose] def subdividedK5 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u.val < 5 ∧ v.val < 5 ∧ u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))) ∨
      (u.val = 5 ∧ (v.val = 0 ∨ v.val = 1)) ∨
      (v.val = 5 ∧ (u.val = 0 ∨ u.val = 1))
  symm := ⟨by
    intro _ _ h
    rcases h with ⟨hu, hv, hne, h01⟩ | h | h
    · refine Or.inl ⟨hv, hu, hne.symm, fun h' ↦ h01 ?_⟩
      rcases h' with h' | h'
      · exact Or.inr ⟨h'.2, h'.1⟩
      · exact Or.inl ⟨h'.2, h'.1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro _ h
    rcases h with ⟨_, _, hne, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne rfl
    · omega
    · omega⟩

/-- Adjacency characterization for `subdividedK5`. -/
theorem subdividedK5_adj (u v : Fin 6) :
    subdividedK5.Adj u v ↔
      (u.val < 5 ∧ v.val < 5 ∧ u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))) ∨
        (u.val = 5 ∧ (v.val = 0 ∨ v.val = 1)) ∨
        (v.val = 5 ∧ (u.val = 0 ∨ u.val = 1)) := Iff.rfl

instance instDecidableRelSubdividedK5Adj : DecidableRel subdividedK5.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (subdividedK5_adj _ _)

/-- Explicit vertex degrees of `subdividedK5`. -/
theorem subdividedK5_degree_eq :
    ∀ v : Fin 6, subdividedK5.degree v = if v.val = 5 then 2 else 4 := by
  decide

/-- Verified chemical invariants of `subdividedK5`. -/
theorem subdividedK5_invariants :
    5 ≤ Fintype.card (Fin 6) ∧ subdividedK5.Connected ∧ subdividedK5.maxDegree ≤ 4 ∧
      #subdividedK5.edgeFinset = 11 ∧
      (2 * (#subdividedK5.edgeFinset : ℤ) - (Fintype.card (Fin 6) : ℤ)) % 3 = 1 ∧
      subdividedK5.degreeSet = {2, 4} ∧ subdividedK5.degreeCount 2 = 1 ∧
      IsExtremalChemicalDegreeSet subdividedK5 ∧ subdividedK5.degreeSet ≠ {1, 2, 4} := by
  have hconn : subdividedK5.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨2, fun w ↦ ?_⟩
    fin_cases w
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : subdividedK5.Adj 2 0)).trans
        (Adj.reachable (by decide : subdividedK5.Adj 0 5))
  have hmax : subdividedK5.maxDegree ≤ 4 :=
    (subdividedK5.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [subdividedK5_degree_eq]
      split_ifs <;> omega
  have hedge : #subdividedK5.edgeFinset = 11 :=
    card_edgeFinset_eq_of_degree_eq subdividedK5 subdividedK5_degree_eq (by decide)
  have hmod : (2 * (#subdividedK5.edgeFinset : ℤ) - (Fintype.card (Fin 6) : ℤ)) % 3 = 1 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : subdividedK5.degreeSet = {2, 4} :=
    degreeSet_eq_of_degree_eq subdividedK5 subdividedK5_degree_eq (by decide) (by decide)
  have hcnt2 : subdividedK5.degreeCount 2 = 1 :=
    degreeCount_eq_of_degree_eq subdividedK5 subdividedK5_degree_eq (by decide)
  have hext : IsExtremalChemicalDegreeSet subdividedK5 :=
    (isExtremalChemicalDegreeSet_iff_mod_one subdividedK5 hmod).mpr ⟨Or.inr hdegSet, hcnt2⟩
  have hne : subdividedK5.degreeSet ≠ {1, 2, 4} := by
    rw [hdegSet]
    decide
  exact ⟨by decide, hconn, hmax, hedge, hmod, hdegSet, hcnt2, hext, hne⟩

/-- The `4`-regular circulant graph `C₁₁(1, 2)` on `11` vertices. -/
@[expose] def circulantFour11 : SimpleGraph (Fin 11) where
  Adj u v :=
    (u.val + 11 - v.val) % 11 = 1 ∨ (u.val + 11 - v.val) % 11 = 2 ∨
      (u.val + 11 - v.val) % 11 = 9 ∨ (u.val + 11 - v.val) % 11 = 10
  symm := ⟨by
    intro u v h
    have hu := u.isLt
    have hv := v.isLt
    omega⟩
  loopless := ⟨fun u h ↦ by omega⟩

/-- Adjacency characterization for `circulantFour11`. -/
theorem circulantFour11_adj (u v : Fin 11) :
    circulantFour11.Adj u v ↔
      (u.val + 11 - v.val) % 11 = 1 ∨ (u.val + 11 - v.val) % 11 = 2 ∨
        (u.val + 11 - v.val) % 11 = 9 ∨ (u.val + 11 - v.val) % 11 = 10 := Iff.rfl

instance instDecidableRelCirculantFour11Adj : DecidableRel circulantFour11.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (circulantFour11_adj _ _)

/-- Explicit vertex degrees of `circulantFour11`. -/
theorem circulantFour11_degree_eq :
    ∀ v : Fin 11, circulantFour11.degree v = 4 := by
  decide

/-- Verified chemical invariants of `circulantFour11`. -/
theorem circulantFour11_invariants :
    11 ≤ Fintype.card (Fin 11) ∧ circulantFour11.Connected ∧ circulantFour11.maxDegree ≤ 4 ∧
      #circulantFour11.edgeFinset = 22 ∧
      (2 * (#circulantFour11.edgeFinset : ℤ) - (Fintype.card (Fin 11) : ℤ)) % 3 = 0 ∧
      circulantFour11.degreeSet = {4} ∧
      IsExtremalChemicalDegreeSet circulantFour11 ∧ circulantFour11.degreeSet ≠ {1, 4} := by
  have hle : pathGraph 11 ≤ circulantFour11 := by
    intro u v huv
    rw [pathGraph_adj] at huv
    rw [circulantFour11_adj]
    have hu := u.isLt
    have hv := v.isLt
    omega
  have hconn : circulantFour11.Connected := (connected_pathGraph_add_one 10).mono hle
  have hmax : circulantFour11.maxDegree ≤ 4 :=
    (circulantFour11.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [circulantFour11_degree_eq]
  have hedge : #circulantFour11.edgeFinset = 22 :=
    card_edgeFinset_eq_of_degree_eq circulantFour11 circulantFour11_degree_eq (by decide)
  have hmod : (2 * (#circulantFour11.edgeFinset : ℤ) - (Fintype.card (Fin 11) : ℤ)) % 3 = 0 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : circulantFour11.degreeSet = {4} :=
    degreeSet_eq_of_degree_eq circulantFour11 circulantFour11_degree_eq (by decide) (by decide)
  have hext : IsExtremalChemicalDegreeSet circulantFour11 :=
    (isExtremalChemicalDegreeSet_iff_mod_zero circulantFour11 hmod).mpr (Or.inr hdegSet)
  have hne : circulantFour11.degreeSet ≠ {1, 4} := by
    rw [hdegSet]
    decide
  exact ⟨by decide, hconn, hmax, hedge, hmod, hdegSet, hext, hne⟩

/-- The `12`-vertex graph obtained by subdividing edge `{0, 1}` of `circulantFour11` with
vertex `11`. -/
@[expose] def subdividedCirculant12 : SimpleGraph (Fin 12) where
  Adj u v :=
    (u.val < 11 ∧ v.val < 11 ∧
        ((u.val + 11 - v.val) % 11 = 1 ∨ (u.val + 11 - v.val) % 11 = 2 ∨
          (u.val + 11 - v.val) % 11 = 9 ∨ (u.val + 11 - v.val) % 11 = 10) ∧
        ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))) ∨
      (u.val = 11 ∧ (v.val = 0 ∨ v.val = 1)) ∨
      (v.val = 11 ∧ (u.val = 0 ∨ u.val = 1))
  symm := ⟨by
    intro u v h
    rcases h with ⟨hu11, hv11, hcirc, h01⟩ | h | h
    · refine Or.inl ⟨hv11, hu11, ?_, fun h' ↦ h01 ?_⟩
      · omega
      · rcases h' with h' | h'
        · exact Or.inr ⟨h'.2, h'.1⟩
        · exact Or.inl ⟨h'.2, h'.1⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)⟩
  loopless := ⟨by
    intro _ h
    rcases h with ⟨_, _, hcirc, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Adjacency characterization for `subdividedCirculant12`. -/
theorem subdividedCirculant12_adj (u v : Fin 12) :
    subdividedCirculant12.Adj u v ↔
      (u.val < 11 ∧ v.val < 11 ∧
          ((u.val + 11 - v.val) % 11 = 1 ∨ (u.val + 11 - v.val) % 11 = 2 ∨
            (u.val + 11 - v.val) % 11 = 9 ∨ (u.val + 11 - v.val) % 11 = 10) ∧
          ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))) ∨
        (u.val = 11 ∧ (v.val = 0 ∨ v.val = 1)) ∨
        (v.val = 11 ∧ (u.val = 0 ∨ u.val = 1)) := Iff.rfl

instance instDecidableRelSubdividedCirculant12Adj :
    DecidableRel subdividedCirculant12.Adj :=
  fun _ _ ↦ decidable_of_iff' _ (subdividedCirculant12_adj _ _)

/-- Explicit vertex degrees of `subdividedCirculant12`. -/
theorem subdividedCirculant12_degree_eq :
    ∀ v : Fin 12, subdividedCirculant12.degree v = if v.val = 11 then 2 else 4 := by
  decide

private lemma subdividedCirculant12_reach_of_one_le :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k < 11, subdividedCirculant12.Reachable 0 ⟨k, by omega⟩
  | 0, hk, _ => by omega
  | 1, _, _ =>
      (Adj.reachable (by decide : subdividedCirculant12.Adj 0 11)).trans
        (Adj.reachable (by decide : subdividedCirculant12.Adj 11 1))
  | k + 2, _, hk => by
      have hprev := subdividedCirculant12_reach_of_one_le (k + 1) (by omega) (by omega)
      have hadj : subdividedCirculant12.Adj ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ := by
        rw [subdividedCirculant12_adj]
        left
        have hk1 : (⟨k + 1, by omega⟩ : Fin 12).val = k + 1 := rfl
        have hk2 : (⟨k + 2, by omega⟩ : Fin 12).val = k + 2 := rfl
        rw [hk1, hk2]
        refine ⟨by omega, by omega, ?_, by omega⟩
        omega
      exact hprev.trans hadj.reachable

/-- Verified chemical invariants of `subdividedCirculant12`. -/
theorem subdividedCirculant12_invariants :
    11 ≤ Fintype.card (Fin 12) ∧ subdividedCirculant12.Connected ∧
      subdividedCirculant12.maxDegree ≤ 4 ∧ #subdividedCirculant12.edgeFinset = 23 ∧
      (2 * (#subdividedCirculant12.edgeFinset : ℤ) - (Fintype.card (Fin 12) : ℤ)) % 3 = 1 ∧
      subdividedCirculant12.degreeSet = {2, 4} ∧ subdividedCirculant12.degreeCount 2 = 1 ∧
      IsExtremalChemicalDegreeSet subdividedCirculant12 ∧
      subdividedCirculant12.degreeSet ≠ {1, 2, 4} := by
  have hconn : subdividedCirculant12.Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    rcases eq_or_ne w.val 0 with h0 | hne0
    · have hw0 : w = 0 := Fin.ext h0
      rw [hw0]
    · rcases eq_or_ne w.val 11 with h11 | hne11
      · have hw11 : w = 11 := Fin.ext h11
        rw [hw11]
        exact Adj.reachable (by decide)
      · have hw := subdividedCirculant12_reach_of_one_le w.val (by omega) (by omega)
        simpa using hw
  have hmax : subdividedCirculant12.maxDegree ≤ 4 :=
    (subdividedCirculant12.maxDegree_le_iff_forall_degree_le 4).mpr fun v ↦ by
      rw [subdividedCirculant12_degree_eq]
      split_ifs <;> omega
  have hedge : #subdividedCirculant12.edgeFinset = 23 :=
    card_edgeFinset_eq_of_degree_eq subdividedCirculant12 subdividedCirculant12_degree_eq
      (by decide)
  have hmod :
      (2 * (#subdividedCirculant12.edgeFinset : ℤ) - (Fintype.card (Fin 12) : ℤ)) % 3 = 1 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : subdividedCirculant12.degreeSet = {2, 4} :=
    degreeSet_eq_of_degree_eq subdividedCirculant12 subdividedCirculant12_degree_eq
      (by decide) (by decide)
  have hcnt2 : subdividedCirculant12.degreeCount 2 = 1 :=
    degreeCount_eq_of_degree_eq subdividedCirculant12 subdividedCirculant12_degree_eq (by decide)
  have hext : IsExtremalChemicalDegreeSet subdividedCirculant12 :=
    (isExtremalChemicalDegreeSet_iff_mod_one subdividedCirculant12 hmod).mpr
      ⟨Or.inr hdegSet, hcnt2⟩
  have hne : subdividedCirculant12.degreeSet ≠ {1, 2, 4} := by
    rw [hdegSet]
    decide
  exact ⟨by decide, hconn, hmax, hedge, hmod, hdegSet, hcnt2, hext, hne⟩

/-- Verified chemical invariants of the complete graph `K₅` (`⊤ : SimpleGraph (Fin 5)`). -/
theorem top_fin_five_invariants :
    5 ≤ Fintype.card (Fin 5) ∧ (⊤ : SimpleGraph (Fin 5)).Connected ∧
      (⊤ : SimpleGraph (Fin 5)).maxDegree ≤ 4 ∧ #(⊤ : SimpleGraph (Fin 5)).edgeFinset = 10 ∧
      (2 * (#(⊤ : SimpleGraph (Fin 5)).edgeFinset : ℤ) - (Fintype.card (Fin 5) : ℤ)) % 3 = 0 ∧
      (⊤ : SimpleGraph (Fin 5)).degreeSet = {4} ∧
      IsExtremalChemicalDegreeSet (⊤ : SimpleGraph (Fin 5)) ∧
      (⊤ : SimpleGraph (Fin 5)).degreeSet ≠ {1, 4} := by
  have hdeg : ∀ v : Fin 5, (⊤ : SimpleGraph (Fin 5)).degree v = 4 := fun v ↦ by simp
  have hmax : (⊤ : SimpleGraph (Fin 5)).maxDegree ≤ 4 := by simp
  have hedge : #(⊤ : SimpleGraph (Fin 5)).edgeFinset = 10 :=
    card_edgeFinset_eq_of_degree_eq (⊤ : SimpleGraph (Fin 5)) hdeg (by decide)
  have hmod :
      (2 * (#(⊤ : SimpleGraph (Fin 5)).edgeFinset : ℤ) - (Fintype.card (Fin 5) : ℤ)) % 3 = 0 := by
    rw [hedge, Fintype.card_fin]
    norm_num
  have hdegSet : (⊤ : SimpleGraph (Fin 5)).degreeSet = {4} :=
    degreeSet_eq_of_degree_eq (⊤ : SimpleGraph (Fin 5)) hdeg (by decide) (by decide)
  have hext : IsExtremalChemicalDegreeSet (⊤ : SimpleGraph (Fin 5)) :=
    (isExtremalChemicalDegreeSet_iff_mod_zero (⊤ : SimpleGraph (Fin 5)) hmod).mpr (Or.inr hdegSet)
  have hne : (⊤ : SimpleGraph (Fin 5)).degreeSet ≠ {1, 4} := by
    rw [hdegSet]
    decide
  exact ⟨by decide, connected_top, hmax, hedge, hmod, hdegSet, hext, hne⟩

end ConcreteGraphs

end Papers.arxiv_2207_00353
