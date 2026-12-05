module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Konnov, "Primal-Dual Method for
   Optimization Problems with Changing Constraints", arXiv:2201.00334,
   https://arxiv.org/abs/2201.00334. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Cholesky
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2201_00334.SaddlePoint

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Constructions

/-!
# Communication Graphs, Kronecker Laplacians, and Multi-Agent Problem Reduction

This module formalizes the multi-agent graph model, consensus equivalence, standing assumption
reduction, Lagrangian block expansion, Kirchhoff Kronecker identity, Laplacian operator-norm bound,
stepsize characterization, and penalized feasibility example under standard Lean axioms.

## Main declarations

- `IsCompleteOrientation`, `canonicalSrc`, `canonicalTgt`, `isCompleteOrientation_canonical`:
  complete graph orientations, arc count identity, and canonical lexicographic orientation.
- `outArcs`, `inArcs`, `commGraph`, `commGraph_adj_iff`, `commGraph_univ_eq_top`, `commGraph_mono`,
  `degree_commGraph_le`, `maxDegree_commGraph_le`: oriented arc neighborhoods and undirected
  communication graphs.
- `edgeIncidenceMatrix`, `multiAgentMatrix`, `dualBlock_matCLM_multiAgentMatrix`,
  `mem_affineSet_multiAgent_iff`, `mem_fullAffineSet_multiAgent_iff`,
  `isBasicIndexSet_of_commGraph_preconnected`, `isBasicIndexSet_of_commGraph_connected`:
  Kronecker constraint matrix and basic index sets from graph connectedness.
- `multiAgentObj`, `multiAgentSet`, `consensusSet`, `diagPrimal`, `consensusSolSet`,
  `consensusOptVal`, `AssumptionB1`, `AssumptionB2`,
  `assumptionA1_of_assumptionB1_assumptionB2`, `assumptionA2_of_assumptionB1`, `dualAggregate`,
  `lagrangian_multiAgent_eq_sum_of_mem_dualSubspace`, `lagrangian_multiAgent_eq_sum`:
  consensus problem equivalence, standing assumption transfer, and Lagrangian expansion.
- `transpose_mul_submatrixRow_multiAgentMatrix`, `norm_lapMatrix_le_two_mul_maxDegree`,
  `norm_submatCLM_multiAgentMatrix_eq_sqrt_norm_lapMatrix`, `norm_submatCLM_multiAgentMatrix_le`,
  `MultiAgentStepsizeCond`, `exists_tau_le_half_sqrt_div`: Kirchhoff Kronecker factorization,
  operator-norm estimate via maximum degree, and decentralized stepsize bounds.
- `feasibilityObj`, `feasibilitySet`, `convexOn_feasibilityObj`, `assumptionB1_feasibility`,
  `nonempty_unconstrainedSolSet_inter_feasibility`, `assumptionB2_feasibility`: penalized convex
  feasibility specialization.

## Source correspondence

Formalizes Section 4 part 1 (, `main.tex` lines
589–707 and lines 794–835):
- Multi-agent and consensus problem equivalence (`\eqref{eq:4.1}`–`\eqref{eq:4.4}`):
  `consensusSet`, `consensusSolSet`, `consensusOptVal`, `multiAgentObj`, `multiAgentSet`,
  `diagPrimal`, `mem_affineSet_multiAgent_iff`, `mem_fullAffineSet_multiAgent_iff`.
- Standing assumptions (B1)–(B2) $\implies$ (A1)–(A2) and connectedness:
  `assumptionA1_of_assumptionB1_assumptionB2`, `assumptionA2_of_assumptionB1`,
  `isBasicIndexSet_of_commGraph_connected`.
- Arc neighborhoods and Lagrangian expansion (`\eqref{eq:4.5}`): `outArcs`, `inArcs`,
  `dualAggregate`, `lagrangian_multiAgent_eq_sum`.
- Kirchhoff Kronecker identity, Laplacian operator-norm bound, and stepsize (`\eqref{eq:4.9}`):
  `transpose_mul_submatrixRow_multiAgentMatrix`, `norm_lapMatrix_le_two_mul_maxDegree`,
  `norm_submatCLM_multiAgentMatrix_eq_sqrt_norm_lapMatrix`, `norm_submatCLM_multiAgentMatrix_le`,
  `MultiAgentStepsizeCond`, `multiAgentStepsizeCond_const_of_maxDegree_le`.
- Penalized feasibility problem: `feasibilityObj`, `feasibilitySet`,
  `assumptionB1_feasibility`, `nonempty_unconstrainedSolSet_inter_feasibility`,
  `assumptionB2_feasibility`.

## Formalization Notes

None for the graph, Kronecker, norm-bound, and feasibility statements in this module. See
`Papers/arxiv_2201_00334/SaddlePoint.lean` for the Section 3 Slater qualification erratum.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2201_00334

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace Kronecker

/-! ### Complete graph orientations and communication graphs -/

section GraphOrientation

/-- An orientation `(src, tgt)` of `Fin l` onto unordered distinct vertex pairs of `Fin m` is a
complete orientation when every arc has distinct endpoints and each unordered pair `{u, v}` with
`u ≠ v` corresponds to a unique arc index. -/
def IsCompleteOrientation {m l : ℕ} (src tgt : Fin l → Fin m) : Prop :=
  (∀ i : Fin l, src i ≠ tgt i) ∧
    ∀ {u v : Fin m}, u ≠ v → ∃! i : Fin l, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u)

/-- Definition of `IsCompleteOrientation`. -/
theorem isCompleteOrientation_def {m l : ℕ} (src tgt : Fin l → Fin m) :
    IsCompleteOrientation src tgt ↔
      (∀ i : Fin l, src i ≠ tgt i) ∧
        ∀ {u v : Fin m}, u ≠ v →
          ∃! i : Fin l, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u) :=
  Iff.rfl

/-- Characterization of `IsCompleteOrientation`. -/
@[simp, grind =]
theorem isCompleteOrientation_iff {m l : ℕ} {src tgt : Fin l → Fin m} :
    IsCompleteOrientation src tgt ↔
      (∀ i : Fin l, src i ≠ tgt i) ∧
        ∀ {u v : Fin m}, u ≠ v →
          ∃! i : Fin l, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u) :=
  Iff.rfl

/-- Every arc in a complete orientation has distinct source and target vertices. -/
theorem IsCompleteOrientation.ne {m l : ℕ} {src tgt : Fin l → Fin m}
    (h : IsCompleteOrientation src tgt) (i : Fin l) : src i ≠ tgt i := h.1 i

/-- Every unordered pair of distinct vertices in a complete orientation has a unique arc. -/
theorem IsCompleteOrientation.existsUnique {m l : ℕ} {src tgt : Fin l → Fin m}
    (h : IsCompleteOrientation src tgt) {u v : Fin m} (huv : u ≠ v) :
    ∃! i : Fin l, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u) := h.2 huv

/-- Uniqueness of an arc matching an unordered pair of endpoints in a complete orientation. -/
theorem IsCompleteOrientation.eq_of_unordered {m l : ℕ} {src tgt : Fin l → Fin m}
    (h : IsCompleteOrientation src tgt) {i j : Fin l}
    (hij : (src i = src j ∧ tgt i = tgt j) ∨ (src i = tgt j ∧ tgt i = src j)) : i = j := by
  obtain ⟨k, _, hk⟩ := h.existsUnique (h.ne j)
  exact (hk i hij).trans (hk j (Or.inl ⟨rfl, rfl⟩)).symm

/-- The number of arcs in a complete orientation on `m` vertices equals `m * (m - 1) / 2`. -/
theorem IsCompleteOrientation.card_eq {m l : ℕ} {src tgt : Fin l → Fin m}
    (h : IsCompleteOrientation src tgt) : l = m * (m - 1) / 2 := by
  let S := (Finset.univ : Finset (Fin m)).powersetCard 2
  let f : Fin l → S := fun i ↦
    ⟨{src i, tgt i}, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (h.ne i)⟩⟩
  have hf : Function.Bijective f := by
    rw [Function.bijective_iff_existsUnique]
    rintro ⟨s, hs⟩
    obtain ⟨hs_sub, hs_card⟩ := Finset.mem_powersetCard.mp hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs_card
    obtain ⟨i, hi, hi_uniq⟩ := h.existsUnique huv
    refine ⟨i, Subtype.ext ?_, fun j hj ↦ hi_uniq j ?_⟩
    · rcases hi with ⟨hsu, htv⟩ | ⟨hsv, htu⟩
      · dsimp [f]; rw [hsu, htv]
      · dsimp [f]; rw [hsv, htu, Finset.pair_comm]
    · have hpair : ({src j, tgt j} : Finset (Fin m)) = {u, v} := congr_arg Subtype.val hj
      have hsrc : src j = u ∨ src j = v := by
        simpa using (hpair ▸ Finset.mem_insert_self (src j) {tgt j} : src j ∈ ({u, v} : Finset _))
      have htgt : tgt j = u ∨ tgt j = v := by
        have ht : tgt j ∈ ({src j, tgt j} : Finset (Fin m)) := by simp
        simpa using (hpair ▸ ht : tgt j ∈ ({u, v} : Finset _))
      rcases hsrc with hsu | hsv <;> rcases htgt with htu | htv
      · exact absurd (hsu.trans htu.symm) (h.ne j)
      · exact Or.inl ⟨hsu, htv⟩
      · exact Or.inr ⟨hsv, htu⟩
      · exact absurd (hsv.trans htv.symm) (h.ne j)
  have hcard : Fintype.card (Fin l) = Fintype.card S := Fintype.card_of_bijective hf
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_two_right] at hcard
  exact hcard

/-- Lexicographically ordered set of pairs `(u, v)` with `u < v` in `Fin m`. -/
def canonicalPairs (m : ℕ) : Finset (Fin m ×ₗ Fin m) :=
  Finset.univ.filter fun p ↦ (ofLex p).1 < (ofLex p).2

/-- Cardinality of `canonicalPairs m`. -/
theorem card_canonicalPairs (m : ℕ) : (canonicalPairs m).card = m * (m - 1) / 2 := by
  let S := (Finset.univ : Finset (Fin m)).powersetCard 2
  have hbij : (canonicalPairs m).card = S.card := by
    refine Finset.card_bij (fun p _ ↦ {(ofLex p).1, (ofLex p).2}) ?_ ?_ ?_
    · intro p hp
      have hlt : (ofLex p).1 < (ofLex p).2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p hp q hq hpq
      have hp_lt : (ofLex p).1 < (ofLex p).2 := (Finset.mem_filter.mp hp).2
      have hq_lt : (ofLex q).1 < (ofLex q).2 := (Finset.mem_filter.mp hq).2
      have hmem : ∀ z : Fin m, z ∈ ({(ofLex p).1, (ofLex p).2} : Finset (Fin m)) ↔
          z ∈ ({(ofLex q).1, (ofLex q).2} : Finset (Fin m)) := by rw [hpq]; exact fun _ ↦ Iff.rfl
      have hp1 := (hmem (ofLex p).1).mp (by simp)
      have hp2 := (hmem (ofLex p).2).mp (by simp)
      have hq1 := (hmem (ofLex q).1).mpr (by simp)
      have hq2 := (hmem (ofLex q).2).mpr (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2 hq1 hq2
      exact ofLex.injective (Prod.ext (by omega) (by omega))
    · intro s hs
      obtain ⟨_, hs_card⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs_card
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · refine ⟨toLex (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · refine ⟨toLex (v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
        exact Finset.pair_comm v u
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

/-- Canonical order isomorphism from `Fin (m * (m - 1) / 2)` onto `canonicalPairs m`. -/
def canonicalEdgeIso (m : ℕ) : Fin (m * (m - 1) / 2) ≃o canonicalPairs m :=
  (canonicalPairs m).orderIsoOfFin (card_canonicalPairs m)

/-- Canonical source vertex of arc `i` in the lexicographic orientation of the complete graph on
`m` vertices. -/
def canonicalSrc (m : ℕ) (i : Fin (m * (m - 1) / 2)) : Fin m :=
  (ofLex (canonicalEdgeIso m i).1).1

/-- Canonical target vertex of arc `i` in the lexicographic orientation of the complete graph on
`m` vertices. -/
def canonicalTgt (m : ℕ) (i : Fin (m * (m - 1) / 2)) : Fin m :=
  (ofLex (canonicalEdgeIso m i).1).2

/-- Every canonical arc satisfies `canonicalSrc m i < canonicalTgt m i`. -/
theorem canonicalSrc_lt_canonicalTgt (m : ℕ) (i : Fin (m * (m - 1) / 2)) :
    canonicalSrc m i < canonicalTgt m i := by
  change (ofLex (canonicalEdgeIso m i).1).1 < (ofLex (canonicalEdgeIso m i).1).2
  exact (Finset.mem_filter.mp (canonicalEdgeIso m i).2).2

/-- The canonical lexicographic orientation `(canonicalSrc m, canonicalTgt m)` is a complete
orientation. -/
theorem isCompleteOrientation_canonical (m : ℕ) :
    IsCompleteOrientation (canonicalSrc m) (canonicalTgt m) := by
  refine ⟨fun i ↦ (canonicalSrc_lt_canonicalTgt m i).ne, fun {u v} huv ↦ ?_⟩
  rcases lt_or_gt_of_ne huv with hlt | hgt
  · let p : canonicalPairs m :=
      ⟨toLex (u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    let i₀ := (canonicalEdgeIso m).symm p
    have hp : canonicalEdgeIso m i₀ = p := (canonicalEdgeIso m).apply_symm_apply p
    refine ⟨i₀, Or.inl ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · change (ofLex (canonicalEdgeIso m i₀).1).1 = u
      rw [hp]; rfl
    · change (ofLex (canonicalEdgeIso m i₀).1).2 = v
      rw [hp]; rfl
    · apply (canonicalEdgeIso m).injective
      apply Subtype.ext
      apply ofLex.injective
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hp]
        exact Prod.ext h1 h2
      · exfalso
        have hlt_j : canonicalSrc m j < canonicalTgt m j := canonicalSrc_lt_canonicalTgt m j
        rw [h1, h2] at hlt_j
        exact hlt.asymm hlt_j
  · let p : canonicalPairs m :=
      ⟨toLex (v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
    let i₀ := (canonicalEdgeIso m).symm p
    have hp : canonicalEdgeIso m i₀ = p := (canonicalEdgeIso m).apply_symm_apply p
    refine ⟨i₀, Or.inr ⟨?_, ?_⟩, fun j hj ↦ ?_⟩
    · change (ofLex (canonicalEdgeIso m i₀).1).1 = v
      rw [hp]; rfl
    · change (ofLex (canonicalEdgeIso m i₀).1).2 = u
      rw [hp]; rfl
    · apply (canonicalEdgeIso m).injective
      apply Subtype.ext
      apply ofLex.injective
      rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exfalso
        have hlt_j : canonicalSrc m j < canonicalTgt m j := canonicalSrc_lt_canonicalTgt m j
        rw [h1, h2] at hlt_j
        exact hgt.asymm hlt_j
      · rw [hp]
        exact Prod.ext h1 h2

/-- The set $\mathcal{N}^-_I(j)$ of active outgoing arcs from vertex `j`. -/
def outArcs {m l : ℕ} (src : Fin l → Fin m) (I : Finset (Fin l)) (j : Fin m) : Finset (Fin l) :=
  I.filter fun i ↦ src i = j

/-- The set $\mathcal{N}^+_I(j)$ of active incoming arcs into vertex `j`. -/
def inArcs {m l : ℕ} (tgt : Fin l → Fin m) (I : Finset (Fin l)) (j : Fin m) : Finset (Fin l) :=
  I.filter fun i ↦ tgt i = j

/-- Membership characterization for `outArcs`. -/
@[simp, grind =]
theorem mem_outArcs_iff {m l : ℕ} {src : Fin l → Fin m} {I : Finset (Fin l)} {j : Fin m}
    {i : Fin l} : i ∈ outArcs src I j ↔ i ∈ I ∧ src i = j :=
  Finset.mem_filter

/-- Membership characterization for `inArcs`. -/
@[simp, grind =]
theorem mem_inArcs_iff {m l : ℕ} {tgt : Fin l → Fin m} {I : Finset (Fin l)} {j : Fin m}
    {i : Fin l} : i ∈ inArcs tgt I j ↔ i ∈ I ∧ tgt i = j :=
  Finset.mem_filter

/-- Outgoing and incoming arcs at the same vertex are disjoint when arcs are loopless. -/
theorem disjoint_outArcs_inArcs {m l : ℕ} {src tgt : Fin l → Fin m} (hne : ∀ i, src i ≠ tgt i)
    (I : Finset (Fin l)) (j : Fin m) : Disjoint (outArcs src I j) (inArcs tgt I j) := by
  rw [Finset.disjoint_left]
  intro i hi_out hi_in
  rw [mem_outArcs_iff] at hi_out
  rw [mem_inArcs_iff] at hi_in
  exact hne i (hi_out.2.trans hi_in.2.symm)

/-- Under a complete orientation, outgoing and incoming arcs at any vertex are disjoint. -/
theorem IsCompleteOrientation.disjoint_outArcs_inArcs {m l : ℕ} {src tgt : Fin l → Fin m}
    (h : IsCompleteOrientation src tgt) (I : Finset (Fin l)) (j : Fin m) :
    Disjoint (outArcs src I j) (inArcs tgt I j) :=
  Papers.arxiv_2201_00334.disjoint_outArcs_inArcs h.ne I j

/-- The undirected communication graph $\mathcal{F}_I$ induced by active arcs `I`. -/
def commGraph {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l)) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ i ∈ I, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u)
  symm := ⟨fun _ _ ⟨huv, i, hi, hor⟩ ↦ ⟨huv.symm, i, hi, hor.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance instDecidableRelCommGraphAdj {m l : ℕ} (src tgt : Fin l → Fin m)
    (I : Finset (Fin l)) : DecidableRel (commGraph src tgt I).Adj :=
  fun u v ↦ decidable_of_iff
    (u ≠ v ∧ ∃ i ∈ I, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u))
    Iff.rfl

/-- Adjacency characterization for `commGraph`. -/
@[simp, grind =]
theorem commGraph_adj_iff {m l : ℕ} {src tgt : Fin l → Fin m} {I : Finset (Fin l)}
    {u v : Fin m} :
    (commGraph src tgt I).Adj u v ↔
      u ≠ v ∧ ∃ i ∈ I, (src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u) :=
  Iff.rfl

/-- For the empty active set, the communication graph has no edges. -/
@[simp]
theorem commGraph_empty {m l : ℕ} (src tgt : Fin l → Fin m) :
    commGraph src tgt ∅ = ⊥ := by
  ext u v; simp

/-- Under a complete orientation, the full active set yields the complete communication graph. -/
theorem commGraph_univ_eq_top {m l : ℕ} {src tgt : Fin l → Fin m}
    (h : IsCompleteOrientation src tgt) : commGraph src tgt Finset.univ = ⊤ := by
  ext u v
  simp only [commGraph_adj_iff, Finset.mem_univ, true_and, SimpleGraph.top_adj]
  refine ⟨And.left, fun huv ↦ ⟨huv, ?_⟩⟩
  obtain ⟨i, hi, _⟩ := h.existsUnique huv
  exact ⟨i, hi⟩

/-- Larger active arc sets yield larger communication graphs. -/
theorem commGraph_mono {m l : ℕ} (src tgt : Fin l → Fin m) {I J : Finset (Fin l)}
    (hIJ : I ⊆ J) : commGraph src tgt I ≤ commGraph src tgt J := by
  rintro u v ⟨huv, i, hi, hor⟩
  exact ⟨huv, i, hIJ hi, hor⟩

/-- Monotonicity of vertex degrees in the communication graph with respect to active arc sets. -/
theorem degree_commGraph_le_of_subset {m l : ℕ} (src tgt : Fin l → Fin m)
    {I J : Finset (Fin l)} (hIJ : I ⊆ J) (j : Fin m) :
    (commGraph src tgt I).degree j ≤ (commGraph src tgt J).degree j :=
  SimpleGraph.degree_le_of_le (commGraph_mono src tgt hIJ)

/-- The vertex degree in `commGraph` is bounded by `m - 1`. -/
theorem degree_commGraph_le {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l))
    (j : Fin m) : (commGraph src tgt I).degree j ≤ m - 1 := by
  have hlt := (commGraph src tgt I).degree_lt_card_verts j
  rw [Fintype.card_fin] at hlt
  exact Nat.le_sub_one_of_lt hlt

/-- The maximum vertex degree of `commGraph` is bounded by `m - 1`. -/
theorem maxDegree_commGraph_le {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l)) :
    (commGraph src tgt I).maxDegree ≤ m - 1 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ (m - 1) fun j ↦
    degree_commGraph_le src tgt I j

/-- Monotonicity of the maximum vertex degree of `commGraph` with respect to active arc sets. -/
theorem maxDegree_commGraph_le_of_subset {m l : ℕ} (src tgt : Fin l → Fin m)
    {I J : Finset (Fin l)} (hIJ : I ⊆ J) :
    (commGraph src tgt I).maxDegree ≤ (commGraph src tgt J).maxDegree :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun j ↦
    (degree_commGraph_le_of_subset src tgt hIJ j).trans (SimpleGraph.degree_le_maxDegree _ j)

end GraphOrientation

/-! ### Edge incidence matrix, multi-agent matrix, consensus, and connectedness -/

section MultiAgentMatrix

/-- Oriented vertex-arc incidence matrix $B \in \mathbb{R}^{l \times m}$ with entries
$B_{ij} = 1$ if `src i = j`, $-1$ if `tgt i = j` (and `src i ≠ j`), and $0$ otherwise. -/
def edgeIncidenceMatrix {m l : ℕ} (src tgt : Fin l → Fin m) : Matrix (Fin l) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if src i = j then 1 else if tgt i = j then -1 else 0

/-- Definition of `edgeIncidenceMatrix`. -/
theorem edgeIncidenceMatrix_def {m l : ℕ} (src tgt : Fin l → Fin m) :
    edgeIncidenceMatrix src tgt =
      Matrix.of fun i j ↦ if src i = j then 1 else if tgt i = j then -1 else 0 :=
  rfl

/-- Entrywise evaluation of `edgeIncidenceMatrix`. -/
@[simp, grind =]
theorem edgeIncidenceMatrix_apply {m l : ℕ} (src tgt : Fin l → Fin m) (i : Fin l) (j : Fin m) :
    edgeIncidenceMatrix src tgt i j =
      if src i = j then 1 else if tgt i = j then -1 else 0 :=
  rfl

/-- Multi-agent block constraint matrix $A = B \otimes I_n \in \mathbb{R}^{ln \times mn}$. -/
def multiAgentMatrix {m l : ℕ} (src tgt : Fin l → Fin m) (n : ℕ) :
    Matrix (Fin l × Fin n) (Fin m × Fin n) ℝ :=
  edgeIncidenceMatrix src tgt ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Definition of `multiAgentMatrix`. -/
theorem multiAgentMatrix_def {m l : ℕ} (src tgt : Fin l → Fin m) (n : ℕ) :
    multiAgentMatrix src tgt n =
      edgeIncidenceMatrix src tgt ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) :=
  rfl

/-- Block-entry evaluation of `multiAgentMatrix` at the source vertex `j = src i`. -/
theorem multiAgentMatrix_apply_src {m l : ℕ} (src tgt : Fin l → Fin m) (n : ℕ)
    (i : Fin l) (c₁ c₂ : Fin n) :
    multiAgentMatrix src tgt n (i, c₁) (src i, c₂) =
      (1 : Matrix (Fin n) (Fin n) ℝ) c₁ c₂ := by
  simp [multiAgentMatrix_def]

/-- Block-entry evaluation of `multiAgentMatrix` at the target vertex `j = tgt i` when
`src i ≠ tgt i`. -/
theorem multiAgentMatrix_apply_tgt {m l : ℕ} {src tgt : Fin l → Fin m} (n : ℕ) {i : Fin l}
    (hne : src i ≠ tgt i) (c₁ c₂ : Fin n) :
    multiAgentMatrix src tgt n (i, c₁) (tgt i, c₂) =
      -(1 : Matrix (Fin n) (Fin n) ℝ) c₁ c₂ := by
  simp [multiAgentMatrix_def, hne]

/-- Block-entry evaluation of `multiAgentMatrix` at a vertex incident to neither endpoint of
arc `i`. -/
theorem multiAgentMatrix_apply_ne {m l : ℕ} (src tgt : Fin l → Fin m) (n : ℕ)
    {i : Fin l} {j : Fin m} (hs : src i ≠ j) (ht : tgt i ≠ j) (c₁ c₂ : Fin n) :
    multiAgentMatrix src tgt n (i, c₁) (j, c₂) = 0 := by
  simp [multiAgentMatrix_def, hs, ht]

/-- Row submatrix of `multiAgentMatrix` indexed by `I` as a Kronecker product with `I_n`. -/
theorem submatrixRow_multiAgentMatrix {m l : ℕ} (src tgt : Fin l → Fin m) (n : ℕ)
    (I : Finset (Fin l)) :
    submatrixRow (multiAgentMatrix src tgt n) I =
      ((edgeIncidenceMatrix src tgt).submatrix (Subtype.val : ↥I → Fin l) id) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨⟨i, hi⟩, c₁⟩ ⟨j, c₂⟩
  rfl

/-- Blockwise action of `matCLM (multiAgentMatrix src tgt n)` on a primal vector. -/
@[simp, grind =]
theorem dualBlock_matCLM_multiAgentMatrix {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne : ∀ i : Fin l, src i ≠ tgt i) (x : PrimalSpace m n) (i : Fin l) :
    dualBlock (matCLM (multiAgentMatrix src tgt n) x) i =
      primalBlock x (src i) - primalBlock x (tgt i) := by
  ext c
  rw [dualBlock_ofLp, matCLM_apply_ofLp, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [multiAgentMatrix_def, Matrix.kronecker_apply, edgeIncidenceMatrix_apply]
  have hinner : ∀ j : Fin m,
      (∑ c' : Fin n,
        (if src i = j then (1 : ℝ) else if tgt i = j then -1 else 0) *
          (1 : Matrix (Fin n) (Fin n) ℝ) c c' * x.ofLp (j, c')) =
        (if src i = j then (1 : ℝ) else if tgt i = j then -1 else 0) * x.ofLp (j, c) := by
    intro j
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [Matrix.one_apply]
  simp_rw [hinner]
  rw [Finset.sum_eq_add (src i) (tgt i) (hne i)
    (fun j _ hj ↦ by simp [hj.1.symm, hj.2.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [ite_true, one_mul, hne i, ite_false, neg_one_mul]
  rw [← sub_eq_add_neg]
  rfl

/-- Characterization of the affine subspace $F_I$ for the multi-agent matrix when arcs are
loopless. -/
theorem mem_affineSet_multiAgent_iff {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne : ∀ i : Fin l, src i ≠ tgt i) {I : Finset (Fin l)} {x : PrimalSpace m n} :
    x ∈ affineSet (multiAgentMatrix src tgt n) 0 I ↔
      ∀ i ∈ I, primalBlock x (src i) = primalBlock x (tgt i) := by
  rw [mem_affineSet_iff, submatCLM_eq_subvec_matCLM, subvec_eq_iff_forall_mem]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hi0 := h i hi
    rw [dualBlock_matCLM_multiAgentMatrix hne, dualBlock_zero, sub_eq_zero] at hi0
    exact hi0
  · rw [dualBlock_matCLM_multiAgentMatrix hne, dualBlock_zero, sub_eq_zero]
    exact h i hi

/-- Under a complete orientation, the full affine subspace $F_L$ equals the consensus diagonal
$\tilde{F}$. -/
theorem mem_fullAffineSet_multiAgent_iff {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) {x : PrimalSpace m n} :
    x ∈ fullAffineSet (multiAgentMatrix src tgt n) 0 ↔
      ∀ u v : Fin m, primalBlock x u = primalBlock x v := by
  rw [fullAffineSet_def, mem_affineSet_multiAgent_iff hOrient.ne]
  refine ⟨fun h u v ↦ ?_, fun h i _ ↦ h (src i) (tgt i)⟩
  by_cases huv : u = v
  · rw [huv]
  · obtain ⟨i, hi, _⟩ := hOrient.existsUnique huv
    have heq := h i (Finset.mem_univ i)
    rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact heq
    · exact heq.symm

/-- If the communication graph $\mathcal{F}_I$ is preconnected under a complete orientation, then
`I` is a basic index set. -/
theorem isBasicIndexSet_of_commGraph_preconnected {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) {I : Finset (Fin l)}
    (hconn : (commGraph src tgt I).Preconnected) :
    IsBasicIndexSet (multiAgentMatrix src tgt n) 0 I := by
  rw [isBasicIndexSet_iff]
  intro x hx
  have hx_aff : x ∈ affineSet (multiAgentMatrix src tgt n) 0 I := hx
  rw [mem_affineSet_multiAgent_iff hOrient.ne] at hx_aff
  have hadj : ∀ {a b : Fin m}, (commGraph src tgt I).Adj a b →
      primalBlock x a = primalBlock x b := by
    intro a b hab
    obtain ⟨_, i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hab
    · exact hx_aff i hi
    · exact (hx_aff i hi).symm
  have hreach : ∀ u v : Fin m, primalBlock x u = primalBlock x v := by
    intro u v
    obtain ⟨w⟩ := hconn u v
    induction w with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  exact mem_fullAffineSet_iff.mp ((mem_fullAffineSet_multiAgent_iff hOrient).mpr hreach)

/-- If the communication graph $\mathcal{F}_I$ is connected under a complete orientation, then
`I` is a basic index set. -/
theorem isBasicIndexSet_of_commGraph_connected {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) {I : Finset (Fin l)}
    (hconn : (commGraph src tgt I).Connected) :
    IsBasicIndexSet (multiAgentMatrix src tgt n) 0 I :=
  isBasicIndexSet_of_commGraph_preconnected hOrient hconn.preconnected

end MultiAgentMatrix

/-! ### Multi-agent problem, consensus equivalence, (B1)–(B2) $\implies$ (A1)–(A2), and (4.5) -/

section MultiAgentProblem

/-- Separable multi-agent objective $f(x) = \sum_{j=1}^m f_j(x_j)$. -/
def multiAgentObj {m n : ℕ} (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : PrimalSpace m n) : ℝ :=
  ∑ j : Fin m, f_i j (primalBlock x j)

/-- Definition of `multiAgentObj`. -/
theorem multiAgentObj_def {m n : ℕ} (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : PrimalSpace m n) :
    multiAgentObj f_i x = ∑ j : Fin m, f_i j (primalBlock x j) :=
  rfl

/-- Product constraint set $X = \prod_{j=1}^m X_j \subseteq \mathbb{R}^{mn}$. -/
def multiAgentSet {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Set (PrimalSpace m n) :=
  {x | ∀ j : Fin m, primalBlock x j ∈ X_i j}

/-- Definition of `multiAgentSet`. -/
theorem multiAgentSet_def {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    multiAgentSet X_i = {x | ∀ j : Fin m, primalBlock x j ∈ X_i j} :=
  rfl

/-- Membership characterization for `multiAgentSet`. -/
@[simp, grind =]
theorem mem_multiAgentSet_iff {m n : ℕ} {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {x : PrimalSpace m n} :
    x ∈ multiAgentSet X_i ↔ ∀ j : Fin m, primalBlock x j ∈ X_i j :=
  Iff.rfl

/-- If every agent constraint set is `Set.univ`, then `multiAgentSet` equals `Set.univ`. -/
@[simp]
theorem multiAgentSet_univ (m n : ℕ) :
    multiAgentSet (fun _ : Fin m ↦ (Set.univ : Set (EuclideanSpace ℝ (Fin n)))) = Set.univ := by
  ext x; simp

/-- Consensus feasible set $\bigcap_{j=1}^m X_j \subseteq \mathbb{R}^n$. -/
def consensusSet {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  ⋂ j : Fin m, X_i j

/-- Definition of `consensusSet`. -/
theorem consensusSet_def {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    consensusSet X_i = ⋂ j : Fin m, X_i j :=
  rfl

/-- Membership characterization for `consensusSet`. -/
@[simp, grind =]
theorem mem_consensusSet_iff {m n : ℕ} {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ consensusSet X_i ↔ ∀ j : Fin m, v ∈ X_i j :=
  Set.mem_iInter

/-- Diagonal embedding of a consensus vector $v \in \mathbb{R}^n$ into `PrimalSpace m n`. -/
def diagPrimal (m : ℕ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) : PrimalSpace m n :=
  primalOfBlocks fun _ ↦ v

/-- Definition of `diagPrimal`. -/
theorem diagPrimal_def (m : ℕ) {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    diagPrimal m v = primalOfBlocks fun _ ↦ v :=
  rfl

/-- Every primal block of `diagPrimal m v` equals `v`. -/
@[simp, grind =]
theorem primalBlock_diagPrimal {m n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    primalBlock (diagPrimal m v) j = v :=
  primalBlock_primalOfBlocks _ j

/-- `diagPrimal m` is injective when `0 < m`. -/
theorem diagPrimal_injective {m n : ℕ} (hm : 0 < m) :
    Function.Injective (diagPrimal m (n := n)) := by
  intro v₁ v₂ h
  have hj := congr_arg (fun x ↦ primalBlock x ⟨0, hm⟩) h
  simpa using hj

/-- Evaluating `multiAgentObj` at `diagPrimal m v` gives the sum $\sum_{j=1}^m f_j(v)$. -/
@[simp, grind =]
theorem multiAgentObj_diagPrimal {m n : ℕ} (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    multiAgentObj f_i (diagPrimal m v) = ∑ j : Fin m, f_i j v := by
  simp [multiAgentObj_def]

/-- `diagPrimal m v` belongs to `multiAgentSet X_i` iff `v` belongs to `consensusSet X_i`. -/
@[grind =]
theorem diagPrimal_mem_multiAgentSet_iff {m n : ℕ}
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    diagPrimal m v ∈ multiAgentSet X_i ↔ v ∈ consensusSet X_i := by
  simp

/-- Any diagonal vector lies in the full affine consensus subspace when arcs are loopless. -/
theorem diagPrimal_mem_fullAffineSet {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne : ∀ i : Fin l, src i ≠ tgt i) (v : EuclideanSpace ℝ (Fin n)) :
    diagPrimal m v ∈ fullAffineSet (multiAgentMatrix src tgt n) 0 := by
  rw [fullAffineSet_def, mem_affineSet_multiAgent_iff hne]
  intro i _
  simp

/-- Under a complete orientation and `0 < m`, `fullAffineSet` consists precisely of diagonal
vectors `diagPrimal m v`. -/
theorem mem_fullAffineSet_multiAgent_iff_exists_diagPrimal {m l n : ℕ}
    {src tgt : Fin l → Fin m} (hm : 0 < m) (hOrient : IsCompleteOrientation src tgt)
    {x : PrimalSpace m n} :
    x ∈ fullAffineSet (multiAgentMatrix src tgt n) 0 ↔
      ∃ v : EuclideanSpace ℝ (Fin n), x = diagPrimal m v := by
  rw [mem_fullAffineSet_multiAgent_iff hOrient]
  refine ⟨fun h ↦ ⟨primalBlock x ⟨0, hm⟩, ?_⟩, ?_⟩
  · rw [primal_ext_iff_primalBlock]
    intro j
    rw [primalBlock_diagPrimal]
    exact h j ⟨0, hm⟩
  · rintro ⟨v, rfl⟩ u w
    simp

/-- Solution set of the centralized consensus optimization problem. -/
def consensusSolSet {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v ∈ consensusSet X_i | IsMinOn (fun u ↦ ∑ j : Fin m, f_i j u) (consensusSet X_i) v}

/-- Definition of `consensusSolSet`. -/
theorem consensusSolSet_def {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    consensusSolSet X_i f_i =
      {v ∈ consensusSet X_i | IsMinOn (fun u ↦ ∑ j : Fin m, f_i j u) (consensusSet X_i) v} :=
  rfl

/-- Membership characterization for `consensusSolSet`. -/
@[simp, grind =]
theorem mem_consensusSolSet_iff {m n : ℕ} {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ consensusSolSet X_i f_i ↔
      v ∈ consensusSet X_i ∧ IsMinOn (fun u ↦ ∑ j : Fin m, f_i j u) (consensusSet X_i) v :=
  Iff.rfl

/-- Optimal value of the centralized consensus optimization problem in `EReal`. -/
def consensusOptVal {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : EReal :=
  sInf ((fun v ↦ ((∑ j : Fin m, f_i j v : ℝ) : EReal)) '' consensusSet X_i)

/-- Definition of `consensusOptVal`. -/
theorem consensusOptVal_def {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    consensusOptVal X_i f_i =
      sInf ((fun v ↦ ((∑ j : Fin m, f_i j v : ℝ) : EReal)) '' consensusSet X_i) :=
  rfl

/-- Feasibility of `diagPrimal m v` in the full multi-agent problem. -/
theorem diagPrimal_mem_fullFeasibleSet_iff {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne : ∀ i : Fin l, src i ≠ tgt i) (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    diagPrimal m v ∈ fullFeasibleSet (multiAgentSet X_i) (multiAgentMatrix src tgt n) 0 ↔
      v ∈ consensusSet X_i := by
  rw [fullFeasibleSet_def, mem_feasibleSet_iff, diagPrimal_mem_multiAgentSet_iff]
  refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
  exact diagPrimal_mem_fullAffineSet hne v

/-- When `0 < m` and the orientation is complete, `diagPrimal m` maps `consensusSet X_i`
bijectively onto the full multi-agent feasible set. -/
theorem image_diagPrimal_consensusSet {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hm : 0 < m) (hOrient : IsCompleteOrientation src tgt)
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    diagPrimal m '' consensusSet X_i =
      fullFeasibleSet (multiAgentSet X_i) (multiAgentMatrix src tgt n) 0 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (diagPrimal_mem_fullFeasibleSet_iff hOrient.ne X_i v).mpr hv
  · intro hx
    have hx_aff : x ∈ fullAffineSet (multiAgentMatrix src tgt n) 0 := hx.2
    obtain ⟨v, rfl⟩ := (mem_fullAffineSet_multiAgent_iff_exists_diagPrimal hm hOrient).mp hx_aff
    exact ⟨v, (diagPrimal_mem_fullFeasibleSet_iff hOrient.ne X_i v).mp hx, rfl⟩

/-- When `0 < m` and the orientation is complete, `diagPrimal m v` solves the full multi-agent
problem iff `v` solves the centralized consensus problem. -/
theorem diagPrimal_mem_fullSolSet_iff {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hm : 0 < m) (hOrient : IsCompleteOrientation src tgt)
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    diagPrimal m v ∈
        fullSolSet (multiAgentSet X_i) (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0 ↔
      v ∈ consensusSolSet X_i f_i := by
  rw [mem_fullSolSet_iff, mem_consensusSolSet_iff, diagPrimal_mem_fullFeasibleSet_iff hOrient.ne]
  refine and_congr_right fun _ ↦ ⟨fun hmin u hu ↦ ?_, fun hmin y hy ↦ ?_⟩
  · have hy : multiAgentObj f_i (diagPrimal m v) ≤ multiAgentObj f_i (diagPrimal m u) :=
      hmin ((diagPrimal_mem_fullFeasibleSet_iff hOrient.ne X_i u).mpr hu)
    change (∑ j : Fin m, f_i j v) ≤ ∑ j : Fin m, f_i j u
    simpa only [multiAgentObj_diagPrimal] using hy
  · have hy_img : y ∈ diagPrimal m '' consensusSet X_i := by
      rw [image_diagPrimal_consensusSet hm hOrient X_i]
      exact hy
    obtain ⟨u, hu, rfl⟩ := hy_img
    have hmu : (∑ j : Fin m, f_i j v) ≤ ∑ j : Fin m, f_i j u := hmin hu
    change multiAgentObj f_i (diagPrimal m v) ≤ multiAgentObj f_i (diagPrimal m u)
    simpa only [multiAgentObj_diagPrimal] using hmu

/-- When `0 < m` and the orientation is complete, `diagPrimal m` maps `consensusSolSet X_i f_i`
bijectively onto the full multi-agent solution set. -/
theorem image_diagPrimal_consensusSolSet {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hm : 0 < m) (hOrient : IsCompleteOrientation src tgt)
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    diagPrimal m '' consensusSolSet X_i f_i =
      fullSolSet (multiAgentSet X_i) (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0 := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (diagPrimal_mem_fullSolSet_iff hm hOrient X_i f_i v).mpr hv
  · intro hx
    have hx_feas : x ∈ fullFeasibleSet (multiAgentSet X_i) (multiAgentMatrix src tgt n) 0 := hx.1
    have hx_aff : x ∈ fullAffineSet (multiAgentMatrix src tgt n) 0 := hx_feas.2
    obtain ⟨v, rfl⟩ := (mem_fullAffineSet_multiAgent_iff_exists_diagPrimal hm hOrient).mp hx_aff
    exact ⟨v, (diagPrimal_mem_fullSolSet_iff hm hOrient X_i f_i v).mp hx, rfl⟩

/-- When `0 < m` and the orientation is complete, the centralized consensus optimal value equals
the full multi-agent optimal value. -/
theorem consensusOptVal_eq_fullOptVal {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hm : 0 < m) (hOrient : IsCompleteOrientation src tgt)
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    consensusOptVal X_i f_i =
      fullOptVal (multiAgentSet X_i) (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0 := by
  rw [consensusOptVal_def, fullOptVal_def, optVal_def, ← fullFeasibleSet_def]
  congr 1
  rw [← image_diagPrimal_consensusSet hm hOrient X_i, Set.image_image]
  simp only [multiAgentObj_diagPrimal]

/-- Topological interior of the product constraint set `multiAgentSet X_i`. -/
theorem interior_multiAgentSet {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))) :
    interior (multiAgentSet X_i) = multiAgentSet fun j ↦ interior (X_i j) := by
  let h : PrimalSpace m n ≃ₜ (Fin m → EuclideanSpace ℝ (Fin n)) :=
    (primalBlockEquiv m n).toHomeomorph.trans (PiLp.homeomorph 2 _)
  have hx : ∀ (x : PrimalSpace m n) (j : Fin m), h x j = primalBlock x j := fun _ _ ↦ rfl
  have hpre : multiAgentSet X_i = h ⁻¹' Set.univ.pi X_i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_multiAgentSet_iff, hx]
  have hpre_int : multiAgentSet (fun j ↦ interior (X_i j)) =
      h ⁻¹' Set.univ.pi (fun j ↦ interior (X_i j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_multiAgentSet_iff, hx]
  rw [hpre, hpre_int, ← interior_pi_set Set.finite_univ, h.preimage_interior]

/-- If `v` lies in the interior of every agent's constraint set, then `diagPrimal m v` lies in the
interior of `multiAgentSet X_i`. -/
theorem diagPrimal_mem_interior_multiAgentSet {m n : ℕ}
    {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
    (hv : ∀ j : Fin m, v ∈ interior (X_i j)) :
    diagPrimal m v ∈ interior (multiAgentSet X_i) := by
  rw [interior_multiAgentSet, mem_multiAgentSet_iff]
  intro j
  simpa using hv j

/-- Standing assumption (B1): each agent set $X_j$ is convex and closed, and each agent objective
$f_j$ is convex on $\mathbb{R}^n$. -/
def AssumptionB1 {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ j : Fin m, Convex ℝ (X_i j) ∧ IsClosed (X_i j) ∧ ConvexOn ℝ Set.univ (f_i j)

/-- Definition of `AssumptionB1`. -/
theorem assumptionB1_def {m n : ℕ} (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    AssumptionB1 X_i f_i ↔
      ∀ j : Fin m, Convex ℝ (X_i j) ∧ IsClosed (X_i j) ∧ ConvexOn ℝ Set.univ (f_i j) :=
  Iff.rfl

/-- Characterization of `AssumptionB1`. -/
@[simp, grind =]
theorem assumptionB1_iff {m n : ℕ} {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} :
    AssumptionB1 X_i f_i ↔
      ∀ j : Fin m, Convex ℝ (X_i j) ∧ IsClosed (X_i j) ∧ ConvexOn ℝ Set.univ (f_i j) :=
  Iff.rfl

/-- Standing assumption (B2): the full multi-agent solution set $D^* = D^*_L$ is nonempty. -/
def AssumptionB2 {m l n : ℕ} (src tgt : Fin l → Fin m)
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (fullSolSet (multiAgentSet X_i) (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0).Nonempty

/-- Definition of `AssumptionB2`. -/
theorem assumptionB2_def {m l n : ℕ} (src tgt : Fin l → Fin m)
    (X_i : Fin m → Set (EuclideanSpace ℝ (Fin n)))
    (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    AssumptionB2 src tgt X_i f_i ↔
      (fullSolSet (multiAgentSet X_i) (multiAgentObj f_i)
        (multiAgentMatrix src tgt n) 0).Nonempty :=
  Iff.rfl

/-- Characterization of `AssumptionB2`. -/
@[simp, grind =]
theorem assumptionB2_iff {m l n : ℕ} {src tgt : Fin l → Fin m}
    {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} :
    AssumptionB2 src tgt X_i f_i ↔
      (fullSolSet (multiAgentSet X_i) (multiAgentObj f_i)
        (multiAgentMatrix src tgt n) 0).Nonempty :=
  Iff.rfl

/-- If the centralized consensus solution set is nonempty under a complete orientation, then
`AssumptionB2` holds. -/
theorem assumptionB2_of_consensusSolSet_nonempty {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt)
    {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hne : (consensusSolSet X_i f_i).Nonempty) :
    AssumptionB2 src tgt X_i f_i := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨v, _⟩ := hne
    refine ⟨diagPrimal 0 v, ?_⟩
    rw [mem_fullSolSet_iff]
    refine ⟨(diagPrimal_mem_fullFeasibleSet_iff hOrient.ne X_i v).mpr (by simp), ?_⟩
    intro y _
    have hy0 : y = diagPrimal 0 v := Subsingleton.elim _ _
    change multiAgentObj f_i (diagPrimal 0 v) ≤ multiAgentObj f_i y
    rw [hy0]
  · obtain ⟨v, hv⟩ := hne
    exact ⟨diagPrimal m v, (diagPrimal_mem_fullSolSet_iff hm hOrient X_i f_i v).mpr hv⟩

/-- The product set `multiAgentSet X_i` is convex whenever each `X_i j` is convex. -/
theorem convex_multiAgentSet {m n : ℕ} {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hconv : ∀ j : Fin m, Convex ℝ (X_i j)) : Convex ℝ (multiAgentSet X_i) := by
  intro x hx y hy a b ha hb hab j
  rw [primalBlock_add, primalBlock_smul, primalBlock_smul]
  exact hconv j (hx j) (hy j) ha hb hab

/-- The product set `multiAgentSet X_i` is closed whenever each `X_i j` is closed. -/
theorem isClosed_multiAgentSet {m n : ℕ} {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    (hcl : ∀ j : Fin m, IsClosed (X_i j)) : IsClosed (multiAgentSet X_i) := by
  let h : PrimalSpace m n ≃ₜ (Fin m → EuclideanSpace ℝ (Fin n)) :=
    (primalBlockEquiv m n).toHomeomorph.trans (PiLp.homeomorph 2 _)
  have hx : ∀ (x : PrimalSpace m n) (j : Fin m), h x j = primalBlock x j := fun _ _ ↦ rfl
  have hpre : multiAgentSet X_i = h ⁻¹' Set.univ.pi X_i := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_multiAgentSet_iff, hx]
  rw [hpre]
  exact (isClosed_set_pi fun j _ ↦ hcl j).preimage h.continuous

/-- Assumptions (B1)–(B2) imply standing assumption (A1) for the multi-agent problem. -/
theorem assumptionA1_of_assumptionB1_assumptionB2 {m l n : ℕ} {src tgt : Fin l → Fin m}
    {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hB1 : AssumptionB1 X_i f_i) (hB2 : AssumptionB2 src tgt X_i f_i) :
    AssumptionA1 (multiAgentSet X_i) (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0 :=
  ⟨hB2, convex_multiAgentSet fun j ↦ (hB1 j).1, isClosed_multiAgentSet fun j ↦ (hB1 j).2.1⟩

/-- Assumption (B1) implies standing assumption (A2) for `multiAgentObj`. -/
theorem assumptionA2_of_assumptionB1 {m n : ℕ}
    {X_i : Fin m → Set (EuclideanSpace ℝ (Fin n))}
    {f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hB1 : AssumptionB1 X_i f_i) : AssumptionA2 (multiAgentObj f_i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [multiAgentObj_def, primalBlock_add, primalBlock_smul, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [smul_eq_mul] using (hB1 j).2.2.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Net dual aggregate vector $v_j = \sum_{i \in \mathcal{N}^-_I(j)} p_i -
\sum_{i \in \mathcal{N}^+_I(j)} p_i$ at vertex `j`. -/
def dualAggregate {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l)) {n : ℕ}
    (p : DualSpace l n) (j : Fin m) : EuclideanSpace ℝ (Fin n) :=
  (∑ i ∈ outArcs src I j, dualBlock p i) - ∑ i ∈ inArcs tgt I j, dualBlock p i

/-- Definition of `dualAggregate`. -/
theorem dualAggregate_def {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l)) {n : ℕ}
    (p : DualSpace l n) (j : Fin m) :
    dualAggregate src tgt I p j =
      (∑ i ∈ outArcs src I j, dualBlock p i) - ∑ i ∈ inArcs tgt I j, dualBlock p i :=
  rfl

private lemma sum_filter_eq_inner {m l n : ℕ} (key : Fin l → Fin m) (I : Finset (Fin l))
    (p : DualSpace l n) (x : PrimalSpace m n) :
    (∑ j : Fin m, ∑ i ∈ I.filter fun i ↦ key i = j, ⟪dualBlock p i, primalBlock x j⟫_ℝ) =
      ∑ i ∈ I, ⟪dualBlock p i, primalBlock x (key i)⟫_ℝ := by
  have hterm : ∀ j : Fin m,
      (∑ i ∈ I.filter fun i ↦ key i = j, ⟪dualBlock p i, primalBlock x j⟫_ℝ) =
        ∑ i ∈ I, if key i = j then ⟪dualBlock p i, primalBlock x (key i)⟫_ℝ else 0 := by
    intro j
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with h <;> simp [h]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Agent-decomposed Lagrangian identity when $p \in Y_I$ and arcs are loopless. -/
theorem lagrangian_multiAgent_eq_sum_of_mem_dualSubspace {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne : ∀ i : Fin l, src i ≠ tgt i) (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    {I : Finset (Fin l)} (x : PrimalSpace m n) {p : DualSpace l n} (hp : p ∈ dualSubspace n I) :
    lagrangian (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0 x p =
      ∑ j : Fin m, (f_i j (primalBlock x j) + ⟪dualAggregate src tgt I p j, primalBlock x j⟫_ℝ) :=
by
  rw [lagrangian_def, sub_zero, inner_dual_eq_sum_dualBlock]
  have hdual_I :
      (∑ i : Fin l, ⟪dualBlock p i, dualBlock (matCLM (multiAgentMatrix src tgt n) x) i⟫_ℝ) =
      ∑ i ∈ I, ⟪dualBlock p i, primalBlock x (src i) - primalBlock x (tgt i)⟫_ℝ := by
    rw [← Finset.sum_subset (Finset.subset_univ I)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [dualBlock_matCLM_multiAgentMatrix hne]
    · intro i _ hi
      rw [(mem_dualSubspace_iff.mp hp) i hi, inner_zero_left]
  have hagg : (∑ j : Fin m, ⟪dualAggregate src tgt I p j, primalBlock x j⟫_ℝ) =
      ∑ i ∈ I, ⟪dualBlock p i, primalBlock x (src i) - primalBlock x (tgt i)⟫_ℝ := by
    simp only [dualAggregate_def, outArcs, inArcs, inner_sub_left, sum_inner,
      Finset.sum_sub_distrib, sum_filter_eq_inner]
    simp_rw [← Finset.sum_sub_distrib, ← inner_sub_right]
  rw [hdual_I, ← hagg, multiAgentObj_def, ← Finset.sum_add_distrib]

/-- Agent-decomposed Lagrangian identity over the full arc index set when arcs are loopless. -/
theorem lagrangian_multiAgent_eq_sum {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne : ∀ i : Fin l, src i ≠ tgt i) (f_i : Fin m → EuclideanSpace ℝ (Fin n) → ℝ)
    (x : PrimalSpace m n) (p : DualSpace l n) :
    lagrangian (multiAgentObj f_i) (multiAgentMatrix src tgt n) 0 x p =
      ∑ j : Fin m,
        (f_i j (primalBlock x j) + ⟪dualAggregate src tgt Finset.univ p j, primalBlock x j⟫_ℝ) :=
  lagrangian_multiAgent_eq_sum_of_mem_dualSubspace hne f_i x (by simp)

end MultiAgentProblem

/-! ### Kirchhoff Kronecker identity, Laplacian norm bound, and stepsize -/

section KirchhoffAndStepsize

private lemma submatrix_edgeIncidence_transpose_mul_self {m l : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) (I : Finset (Fin l)) :
    ((edgeIncidenceMatrix src tgt).submatrix (Subtype.val : ↥I → Fin l) id)ᵀ *
      ((edgeIncidenceMatrix src tgt).submatrix (Subtype.val : ↥I → Fin l) id) =
      (commGraph src tgt I).lapMatrix ℝ := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  rw [Finset.sum_coe_sort I fun i ↦
    edgeIncidenceMatrix src tgt i u * edgeIncidenceMatrix src tgt i v]
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix, Matrix.diagonal_apply,
    SimpleGraph.adjMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · simp only [ite_true, (commGraph src tgt I).loopless.irrefl, ite_false, sub_zero]
    let incident := I.filter fun i ↦ src i = u ∨ tgt i = u
    have hinc_sub : incident ⊆ I := Finset.filter_subset _ I
    have hsum : (∑ i ∈ I, edgeIncidenceMatrix src tgt i u * edgeIncidenceMatrix src tgt i u) =
        (incident.card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      rw [← Finset.sum_subset hinc_sub]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hinc : src i = u ∨ tgt i = u := (Finset.mem_filter.mp hi).2
        rcases hinc with hs | ht
        · simp [edgeIncidenceMatrix_apply, hs]
        · have hsne : src i ≠ u := fun hs ↦ hOrient.ne i (hs.trans ht.symm)
          simp [edgeIncidenceMatrix_apply, hsne, ht]
      · intro i hi hni
        have hnot : ¬ (src i = u ∨ tgt i = u) := fun h ↦ hni (Finset.mem_filter.mpr ⟨hi, h⟩)
        push Not at hnot
        simp [edgeIncidenceMatrix_apply, hnot.1, hnot.2]
    rw [hsum]
    congr 1
    refine Finset.card_nbij (fun i ↦ if src i = u then tgt i else src i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨hiI, hinc⟩ := Finset.mem_filter.mp hi
      dsimp only
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, commGraph_adj_iff]
      rcases hinc with rfl | rfl
      · simp only [ite_true]
        exact ⟨hOrient.ne i, i, hiI, Or.inl ⟨rfl, rfl⟩⟩
      · have hsne : src i ≠ tgt i := hOrient.ne i
        simp only [hsne, ite_false]
        exact ⟨hsne.symm, i, hiI, Or.inr ⟨rfl, rfl⟩⟩
    · intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨_, hinc₁⟩ := Finset.mem_filter.mp hi₁
      obtain ⟨_, hinc₂⟩ := Finset.mem_filter.mp hi₂
      apply hOrient.eq_of_unordered
      rcases hinc₁ with h₁ | h₁ <;> rcases hinc₂ with h₂ | h₂
      · simp only [h₁, h₂, ite_true] at heq
        exact Or.inl ⟨h₁.trans h₂.symm, heq⟩
      · have hsne₂ : src i₂ ≠ u := fun h ↦ hOrient.ne i₂ (h.trans h₂.symm)
        simp only [h₁, hsne₂, ite_true, ite_false] at heq
        exact Or.inr ⟨h₁.trans h₂.symm, heq⟩
      · have hsne₁ : src i₁ ≠ u := fun h ↦ hOrient.ne i₁ (h.trans h₁.symm)
        simp only [hsne₁, h₂, ite_false, ite_true] at heq
        exact Or.inr ⟨heq, h₁.trans h₂.symm⟩
      · have hsne₁ : src i₁ ≠ u := fun h ↦ hOrient.ne i₁ (h.trans h₁.symm)
        have hsne₂ : src i₂ ≠ u := fun h ↦ hOrient.ne i₂ (h.trans h₂.symm)
        simp only [hsne₁, hsne₂, ite_false] at heq
        exact Or.inl ⟨heq, h₁.trans h₂.symm⟩
    · intro w hw
      rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, commGraph_adj_iff] at hw
      obtain ⟨huw, i, hiI, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hw
      · exact ⟨i, Finset.mem_filter.mpr ⟨hiI, Or.inl rfl⟩, by simp⟩
      · exact ⟨i, Finset.mem_filter.mpr ⟨hiI, Or.inr rfl⟩, by simp [huw.symm]⟩
  · simp only [huv, ite_false, zero_sub]
    have hzero_term : ∀ i : Fin l, ¬ ((src i = u ∧ tgt i = v) ∨ (src i = v ∧ tgt i = u)) →
        edgeIncidenceMatrix src tgt i u * edgeIncidenceMatrix src tgt i v = 0 := by
      intro i hnot
      simp only [edgeIncidenceMatrix_apply]
      split_ifs <;> simp_all
    by_cases hadj : (commGraph src tgt I).Adj u v
    · simp only [hadj, ite_true]
      obtain ⟨_, i₀, hi₀, hor₀⟩ := hadj
      rw [Finset.sum_eq_single_of_mem i₀ hi₀]
      · rcases hor₀ with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · simp [edgeIncidenceMatrix_apply, hs, ht, huv]
        · simp [edgeIncidenceMatrix_apply, hs, ht, huv.symm]
      · intro i hi hne
        refine hzero_term i fun hor ↦ ?_
        obtain ⟨k, _, hk⟩ := hOrient.existsUnique huv
        exact hne ((hk i hor).trans (hk i₀ hor₀).symm)
    · simp only [hadj, ite_false, neg_zero]
      exact Finset.sum_eq_zero fun i hi ↦ hzero_term i fun hor ↦ hadj ⟨huv, i, hi, hor⟩

/-- Kirchhoff Kronecker identity $A_I^\top A_I = H_I \otimes I_n$ under a complete orientation. -/
theorem transpose_mul_submatrixRow_multiAgentMatrix {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) (I : Finset (Fin l)) :
    (submatrixRow (multiAgentMatrix src tgt n) I)ᵀ *
      (submatrixRow (multiAgentMatrix src tgt n) I) =
      ((commGraph src tgt I).lapMatrix ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  let B_I := (edgeIncidenceMatrix src tgt).submatrix (Subtype.val : ↥I → Fin l) id
  have hsub : submatrixRow (multiAgentMatrix src tgt n) I =
      B_I ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) :=
    submatrixRow_multiAgentMatrix src tgt n I
  have htrans : (B_I ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ))ᵀ =
      B_Iᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext ⟨j, c₂⟩ ⟨i, c₁⟩
    simp [Matrix.one_apply, eq_comm]
  rw [hsub, htrans, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    submatrix_edgeIncidence_transpose_mul_self hOrient I]

/-- Euclidean $\ell_2$ operator-norm bound for the Laplacian matrix of any finite simple graph:
$\|L_G\| \le 2 d(G)$. -/
theorem norm_lapMatrix_le_two_mul_maxDegree {m : ℕ} (G : SimpleGraph (Fin m))
    [DecidableRel G.Adj] : ‖G.lapMatrix ℝ‖ ≤ 2 * (G.maxDegree : ℝ) := by
  let M := G.lapMatrix ℝ
  have hM : M.PosSemidef := G.posSemidef_lapMatrix ℝ
  let L := hM.choleskyLower
  have hquad : ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪x, M.toEuclideanLin x⟫_ℝ ≤ (2 * (G.maxDegree : ℝ)) * ‖x‖ ^ 2 := by
    intro x
    have hinner : ⟪x, M.toEuclideanLin x⟫_ℝ = Matrix.toLinearMap₂' ℝ M x.ofLp x.ofLp := by
      change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M x⟫_ℝ = _
      rw [Matrix.inner_toEuclideanCLM, Matrix.toLinearMap₂'_apply']
    rw [hinner, G.lapMatrix_toLinearMap₂' ℝ x.ofLp]
    have hterm : ∀ i j : Fin m,
        (if G.Adj i j then (x.ofLp i - x.ofLp j) ^ 2 else 0) ≤
          (if G.Adj i j then 2 * x.ofLp i ^ 2 + 2 * x.ofLp j ^ 2 else 0) := by
      intro i j
      split_ifs
      · have hsq : 0 ≤ (x.ofLp i + x.ofLp j) ^ 2 := sq_nonneg _
        linarith
      · exact le_rfl
    have hsum₁ : (∑ i : Fin m, ∑ j : Fin m,
        if G.Adj i j then (x.ofLp i - x.ofLp j) ^ 2 else 0) ≤
        2 * (∑ i : Fin m, ∑ j : Fin m, if G.Adj i j then x.ofLp i ^ 2 else 0) +
          2 * (∑ i : Fin m, ∑ j : Fin m, if G.Adj i j then x.ofLp j ^ 2 else 0) := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j).trans ?_
      have hsplit : ∀ i j : Fin m,
          (if G.Adj i j then 2 * x.ofLp i ^ 2 + 2 * x.ofLp j ^ 2 else (0 : ℝ)) =
            2 * (if G.Adj i j then x.ofLp i ^ 2 else 0) +
              2 * (if G.Adj i j then x.ofLp j ^ 2 else 0) := by
        intro i j
        split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp_rw [← Finset.mul_sum]
      exact le_rfl
    have hdeg_left : (∑ i : Fin m, ∑ j : Fin m, if G.Adj i j then x.ofLp i ^ 2 else 0) ≤
        (G.maxDegree : ℝ) * ‖x‖ ^ 2 := by
      have hfactor : (∑ i : Fin m, ∑ j : Fin m, if G.Adj i j then x.ofLp i ^ 2 else 0) =
          ∑ i : Fin m, x.ofLp i ^ 2 * (G.degree i : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [G.degree_eq_sum_if_adj i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> ring
      rw [hfactor, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdeg : (G.degree i : ℝ) ≤ (G.maxDegree : ℝ) := by
        exact_mod_cast G.degree_le_maxDegree i
      have hsq : x.ofLp i ^ 2 = x.ofLp i * x.ofLp i := sq _
      rw [hsq, mul_comm (G.maxDegree : ℝ)]
      exact mul_le_mul_of_nonneg_left hdeg (mul_self_nonneg _)
    have hdeg_right : (∑ i : Fin m, ∑ j : Fin m, if G.Adj i j then x.ofLp j ^ 2 else 0) ≤
        (G.maxDegree : ℝ) * ‖x‖ ^ 2 := by
      rw [Finset.sum_comm]
      have hsymm : (∑ j : Fin m, ∑ i : Fin m, if G.Adj i j then x.ofLp j ^ 2 else 0) =
          ∑ j : Fin m, ∑ i : Fin m, if G.Adj j i then x.ofLp j ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [G.adj_comm]
      rw [hsymm]
      exact hdeg_left
    linarith
  have hL : ‖L‖ ≤ Real.sqrt (2 * (G.maxDegree : ℝ)) := by
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖L.toEuclideanLin x‖ ^ 2 ≤ (Real.sqrt (2 * (G.maxDegree : ℝ)) * ‖x‖) ^ 2 := by
      have hnonneg : 0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
        have hinner : ⟪x, M.toEuclideanLin x⟫_ℝ = Matrix.toLinearMap₂' ℝ M x.ofLp x.ofLp := by
          change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) M x⟫_ℝ = _
          rw [Matrix.inner_toEuclideanCLM, Matrix.toLinearMap₂'_apply']
        rw [hinner, G.lapMatrix_toLinearMap₂' ℝ x.ofLp]
        positivity
      have hnorm : ‖L.toEuclideanLin x‖ ^ 2 = ⟪x, M.toEuclideanLin x⟫_ℝ := by
        rw [hM.norm_choleskyLower_toEuclideanLin_real x, Real.sq_sqrt hnonneg]
      rw [hnorm, mul_pow, Real.sq_sqrt (by positivity)]
      exact hquad x
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖M‖ = ‖L‖ ^ 2 := hM.l2_opNorm_choleskyLower_sq.symm
    _ ≤ (Real.sqrt (2 * (G.maxDegree : ℝ))) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg L, Real.sqrt_nonneg (2 * (G.maxDegree : ℝ))]) hL
    _ = 2 * (G.maxDegree : ℝ) := Real.sq_sqrt (by positivity)

private def sliceVec {β : Type*} {n : ℕ} (x : EuclideanSpace ℝ (β × Fin n)) (c : Fin n) :
    EuclideanSpace ℝ β :=
  WithLp.toLp 2 fun j ↦ x.ofLp (j, c)

private lemma norm_sq_eq_sum_sliceVec {β : Type*} [Fintype β] {n : ℕ}
    (x : EuclideanSpace ℝ (β × Fin n)) :
    ‖x‖ ^ 2 = ∑ c : Fin n, ‖sliceVec x c‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private lemma kronecker_one_sliceVec {α β : Type*} [Fintype β] [DecidableEq β]
    {n : ℕ} (H : Matrix α β ℝ) (x : EuclideanSpace ℝ (β × Fin n)) (c : Fin n) :
    sliceVec ((H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x) c =
      H.toEuclideanLin (sliceVec x c) := by
  ext i
  change ((H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.ofLp) (i, c) =
    (H *ᵥ (sliceVec x c).ofLp) i
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : (∑ c' : Fin n, H i j * (1 : Matrix (Fin n) (Fin n) ℝ) c c' * x.ofLp (j, c')) =
      H i j * x.ofLp (j, c) := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [Matrix.one_apply]
  exact hsum

/-- The $\ell_2$ operator norm of $H \otimes I_n$ is always at most $\|H\|$. -/
theorem l2_opNorm_kronecker_one_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (H : Matrix α β ℝ) (n : ℕ) :
    ‖H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ ‖H‖ := by
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg H) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_sq_eq_sum_sliceVec]
  have hle : ∀ c : Fin n,
      ‖sliceVec ((H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x) c‖ ^ 2 ≤
        (‖H‖ * ‖sliceVec x c‖) ^ 2 := by
    intro c
    rw [kronecker_one_sliceVec]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (Matrix.norm_toEuclideanLin_le H _)
  calc (∑ c : Fin n, ‖sliceVec ((H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x) c‖ ^ 2)
      ≤ ∑ c : Fin n, (‖H‖ * ‖sliceVec x c‖) ^ 2 := Finset.sum_le_sum fun c _ ↦ hle c
    _ = ‖H‖ ^ 2 * ∑ c : Fin n, ‖sliceVec x c‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.mul_sum]
    _ = (‖H‖ * ‖x‖) ^ 2 := by rw [← norm_sq_eq_sum_sliceVec, mul_pow]

/-- When `0 < n`, the $\ell_2$ operator norm of $H \otimes I_n$ equals $\|H\|$. -/
theorem l2_opNorm_kronecker_one {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (H : Matrix α β ℝ) {n : ℕ} (hn : 0 < n) :
    ‖H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)‖ = ‖H‖ := by
  refine le_antisymm (l2_opNorm_kronecker_one_le H n) ?_
  refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le (norm_nonneg _) fun y ↦ ?_
  let c₀ : Fin n := ⟨0, hn⟩
  let embed : EuclideanSpace ℝ β → EuclideanSpace ℝ (β × Fin n) :=
    fun z ↦ WithLp.toLp 2 fun p ↦ if p.2 = c₀ then z.ofLp p.1 else 0
  have hembed_slice : ∀ (z : EuclideanSpace ℝ β) (c : Fin n),
      sliceVec (embed z) c = if c = c₀ then z else 0 := by
    intro z c
    ext j
    change (if c = c₀ then z.ofLp j else 0) = (if c = c₀ then z else 0).ofLp j
    split_ifs <;> rfl
  have hembed_norm : ‖embed y‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_sliceVec]
    simp only [hembed_slice]
    have hite : ∀ c : Fin n, ‖if c = c₀ then y else 0‖ ^ 2 = if c = c₀ then ‖y‖ ^ 2 else 0 := by
      intro c
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hout_norm : ‖(H ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin (embed y)‖ =
      ‖H.toEuclideanLin y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_sum_sliceVec]
    simp_rw [kronecker_one_sliceVec, hembed_slice]
    have hite : ∀ c : Fin n,
        ‖H.toEuclideanLin (if c = c₀ then y else 0)‖ ^ 2 =
          if c = c₀ then ‖H.toEuclideanLin y‖ ^ 2 else 0 := by
      intro c
      split_ifs <;> simp
    simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← hout_norm, ← hembed_norm]
  exact Matrix.norm_toEuclideanLin_le _ _

/-- Under a complete orientation and `0 < n`, the operator norm of the multi-agent submatrix
$A_I$ equals $\sqrt{\|H_I\|}$. -/
theorem norm_submatCLM_multiAgentMatrix_eq_sqrt_norm_lapMatrix {m l n : ℕ}
    {src tgt : Fin l → Fin m} (hOrient : IsCompleteOrientation src tgt)
    (I : Finset (Fin l)) (hn : 0 < n) :
    ‖submatCLM (multiAgentMatrix src tgt n) I‖ =
      Real.sqrt ‖(commGraph src tgt I).lapMatrix ℝ‖ := by
  have hclm : ‖submatCLM (multiAgentMatrix src tgt n) I‖ =
      ‖submatrixRow (multiAgentMatrix src tgt n) I‖ :=
    (Matrix.l2_opNorm_def (submatrixRow (multiAgentMatrix src tgt n) I)).symm
  rw [hclm, Matrix.l2_opNorm_eq_sqrt_of_eq_transpose_mul_self
    (transpose_mul_submatrixRow_multiAgentMatrix hOrient I).symm,
    l2_opNorm_kronecker_one _ hn]

/-- For every `m`, `l`, `n`, under a complete orientation, $\|A_I\| \le \sqrt{2 d(\mathcal{F}_I)}$.
-/
theorem norm_submatCLM_multiAgentMatrix_le {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) (I : Finset (Fin l)) :
    ‖submatCLM (multiAgentMatrix src tgt n) I‖ ≤
      Real.sqrt (2 * ((commGraph src tgt I).maxDegree : ℝ)) := by
  have hclm : ‖submatCLM (multiAgentMatrix src tgt n) I‖ =
      ‖submatrixRow (multiAgentMatrix src tgt n) I‖ :=
    (Matrix.l2_opNorm_def (submatrixRow (multiAgentMatrix src tgt n) I)).symm
  rw [hclm, Matrix.l2_opNorm_eq_sqrt_of_eq_transpose_mul_self
    (transpose_mul_submatrixRow_multiAgentMatrix hOrient I).symm]
  exact Real.sqrt_le_sqrt
    ((l2_opNorm_kronecker_one_le _ n).trans (norm_lapMatrix_le_two_mul_maxDegree _))

/-- Multi-agent stepsize condition using the maximum vertex degree bound $2 d(\mathcal{F}_I)$. -/
def MultiAgentStepsizeCond {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l))
    (τ lam : ℝ) : Prop :=
  τ ≤ lam ∧ 2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) * lam ≤ Real.sqrt (1 - τ)

/-- Definition of `MultiAgentStepsizeCond`. -/
theorem multiAgentStepsizeCond_def {m l : ℕ} (src tgt : Fin l → Fin m) (I : Finset (Fin l))
    (τ lam : ℝ) :
    MultiAgentStepsizeCond src tgt I τ lam ↔
      τ ≤ lam ∧ 2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) * lam ≤ Real.sqrt (1 - τ) :=
  Iff.rfl

/-- Characterization of `MultiAgentStepsizeCond`. -/
@[simp, grind =]
theorem multiAgentStepsizeCond_iff {m l : ℕ} {src tgt : Fin l → Fin m} {I : Finset (Fin l)}
    {τ lam : ℝ} :
    MultiAgentStepsizeCond src tgt I τ lam ↔
      τ ≤ lam ∧ 2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) * lam ≤ Real.sqrt (1 - τ) :=
  Iff.rfl

/-- When `commGraph src tgt I` has positive maximum degree, `MultiAgentStepsizeCond` is
equivalent to membership in the closed interval $[\tau, \tfrac{1}{2}\sqrt{(1-\tau)/d}]$. -/
theorem multiAgentStepsizeCond_iff_mem_Icc {m l : ℕ} {src tgt : Fin l → Fin m}
    {I : Finset (Fin l)} {τ lam : ℝ} (hd : 0 < (commGraph src tgt I).maxDegree) :
    MultiAgentStepsizeCond src tgt I τ lam ↔
      lam ∈ Set.Icc τ
        ((1 / 2 : ℝ) * Real.sqrt ((1 - τ) / ((commGraph src tgt I).maxDegree : ℝ))) := by
  have hd_pos : (0 : ℝ) < ((commGraph src tgt I).maxDegree : ℝ) := Nat.cast_pos.mpr hd
  have hden : 0 < 2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) := by positivity
  rw [multiAgentStepsizeCond_iff, Set.mem_Icc, Real.sqrt_div' (1 - τ) hd_pos.le]
  have hdiv : (1 / 2 : ℝ) * (Real.sqrt (1 - τ) / Real.sqrt ((commGraph src tgt I).maxDegree : ℝ)) =
      Real.sqrt (1 - τ) / (2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ)) := by
    ring
  rw [hdiv, le_div_iff₀' hden]

/-- Under a complete orientation and nonnegative $\lambda$, `MultiAgentStepsizeCond` implies the
general `StepsizeCond` for `multiAgentMatrix`. -/
theorem MultiAgentStepsizeCond.stepsizeCond {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hOrient : IsCompleteOrientation src tgt) {I : Finset (Fin l)} {τ lam : ℝ} (hlam : 0 ≤ lam)
    (h : MultiAgentStepsizeCond src tgt I τ lam) :
    StepsizeCond (multiAgentMatrix src tgt n) I τ lam := by
  refine ⟨h.1, le_trans ?_ h.2⟩
  have hbound := norm_submatCLM_multiAgentMatrix_le (n := n) hOrient I
  have hmul : Real.sqrt 2 * ‖submatCLM (multiAgentMatrix src tgt n) I‖ ≤
      2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) := by
    calc Real.sqrt 2 * ‖submatCLM (multiAgentMatrix src tgt n) I‖
        ≤ Real.sqrt 2 * Real.sqrt (2 * ((commGraph src tgt I).maxDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hbound (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (2 * ((commGraph src tgt I).maxDegree : ℝ))) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = Real.sqrt (2 ^ 2 * ((commGraph src tgt I).maxDegree : ℝ)) := by ring_nf
      _ = 2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  exact mul_le_mul_of_nonneg_right hmul hlam

/-- A constant stepsize $\lambda = \tfrac{1}{2}\sqrt{(1 - \tau) / v}$ built from a uniform
maximum-degree upper bound `v` satisfies `MultiAgentStepsizeCond`. -/
theorem multiAgentStepsizeCond_const_of_maxDegree_le {m l : ℕ} {src tgt : Fin l → Fin m}
    {I : Finset (Fin l)} {τ : ℝ} {v : ℕ} (hv : 0 < v)
    (hdeg : (commGraph src tgt I).maxDegree ≤ v)
    (hτ : τ ≤ (1 / 2 : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ))) :
    MultiAgentStepsizeCond src tgt I τ ((1 / 2 : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ))) := by
  refine ⟨hτ, ?_⟩
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  have hdeg_real : ((commGraph src tgt I).maxDegree : ℝ) ≤ (v : ℝ) := by exact_mod_cast hdeg
  have hsqrt : Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) ≤ Real.sqrt (v : ℝ) :=
    Real.sqrt_le_sqrt hdeg_real
  calc 2 * Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) *
        ((1 / 2 : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ)))
      = Real.sqrt ((commGraph src tgt I).maxDegree : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ)) := by
          ring
    _ ≤ Real.sqrt (v : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)
    _ = Real.sqrt ((v : ℝ) * ((1 - τ) / (v : ℝ))) :=
        (Real.sqrt_mul hv_pos.le _).symm
    _ = Real.sqrt (1 - τ) := by rw [mul_div_cancel₀ _ hv_pos.ne']

/-- For any positive uniform degree bound `v`, there exists $\tau \in (0, 1)$ satisfying
$\tau \le \tfrac{1}{2}\sqrt{(1 - \tau) / v}$. -/
theorem exists_tau_le_half_sqrt_div {v : ℕ} (hv : 0 < v) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ τ ≤ (1 / 2 : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr hv
  let τ : ℝ := 1 / (4 * (v : ℝ) + 2)
  have hden : 2 < 4 * (v : ℝ) + 2 := by linarith
  refine ⟨τ, by positivity, ?_, ?_⟩
  · exact (div_lt_one (by linarith)).mpr (by linarith)
  · have hpoly : 4 * (v : ℝ) ≤ (4 * (v : ℝ) + 1) * (4 * (v : ℝ) + 2) := by nlinarith
    have hsq : τ ^ 2 ≤ ((1 / 2 : ℝ) * Real.sqrt ((1 - τ) / (v : ℝ))) ^ 2 := by
      have h1τ : 0 ≤ 1 - τ := by
        have : τ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      rw [mul_pow, Real.sq_sqrt (div_nonneg h1τ hv_pos.le)]
      have hsub : 1 - τ = (4 * (v : ℝ) + 1) / (4 * (v : ℝ) + 2) := by
        dsimp [τ]; field_simp; ring
      rw [hsub]
      have hlhs : τ ^ 2 = 1 / (4 * (v : ℝ) + 2) ^ 2 := by
        dsimp [τ]; rw [one_div, inv_pow, one_div]
      have hrhs : (1 / 2 : ℝ) ^ 2 * ((4 * (v : ℝ) + 1) / (4 * (v : ℝ) + 2) / (v : ℝ)) =
          (4 * (v : ℝ) + 1) / (4 * (v : ℝ) * (4 * (v : ℝ) + 2)) := by
        field_simp; ring
      rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

end KirchhoffAndStepsize

/-! ### Penalized feasibility problem -/

section PenalizedFeasibility

/-- Penalized feasibility objective $f_i(u) = \frac{1}{p}(\max\{h_i(u), 0\})^p$. -/
def feasibilityObj {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ) (i : Fin m)
    (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / p) * (max (h i u) 0) ^ p

/-- Definition of `feasibilityObj`. -/
theorem feasibilityObj_def {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (p : ℝ)
    (i : Fin m) (u : EuclideanSpace ℝ (Fin n)) :
    feasibilityObj h p i u = (1 / p) * (max (h i u) 0) ^ p :=
  rfl

/-- Target feasibility set $\tilde{V} = \{u \in \mathbb{R}^n \mid \forall i, h_i(u) \le 0\}$. -/
def feasibilitySet {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {u | ∀ i : Fin m, h i u ≤ 0}

/-- Definition of `feasibilitySet`. -/
theorem feasibilitySet_def {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    feasibilitySet h = {u | ∀ i : Fin m, h i u ≤ 0} :=
  rfl

/-- Membership characterization for `feasibilitySet`. -/
@[simp, grind =]
theorem mem_feasibilitySet_iff {m n : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ feasibilitySet h ↔ ∀ i : Fin m, h i u ≤ 0 :=
  Iff.rfl

/-- `feasibilityObj` is everywhere nonnegative for `1 ≤ p`. -/
theorem feasibilityObj_nonneg {m n : ℕ} (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) {p : ℝ}
    (hp : 1 ≤ p) (i : Fin m) (u : EuclideanSpace ℝ (Fin n)) :
    0 ≤ feasibilityObj h p i u := by
  rw [feasibilityObj_def]
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (le_max_right _ _) _)

/-- `feasibilityObj` vanishes at every feasible point for `1 ≤ p`. -/
theorem feasibilityObj_eq_zero_of_le {m n : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {p : ℝ} (hp : 1 ≤ p) {i : Fin m} {u : EuclideanSpace ℝ (Fin n)} (hiu : h i u ≤ 0) :
    feasibilityObj h p i u = 0 := by
  rw [feasibilityObj_def, max_eq_right hiu, Real.zero_rpow (by linarith), mul_zero]

/-- For `1 ≤ p` and convex `h i`, the penalized feasibility term `feasibilityObj h p i` is
convex on `Set.univ`. -/
theorem convexOn_feasibilityObj {m n : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) {i : Fin m} (hh : ConvexOn ℝ Set.univ (h i)) :
    ConvexOn ℝ Set.univ (feasibilityObj h p i) := by
  have hmax : ConvexOn ℝ Set.univ (fun u ↦ max (h i u) 0) :=
    hh.sup (convexOn_const 0 convex_univ)
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hconv_max : max (h i (a • u + b • v)) 0 ≤
      a * max (h i u) 0 + b * max (h i v) 0 := by
    simpa only [smul_eq_mul] using hmax.2 (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  have hpow_mono : (max (h i (a • u + b • v)) 0) ^ p ≤
      (a * max (h i u) 0 + b * max (h i v) 0) ^ p :=
    Real.rpow_le_rpow (le_max_right _ _) hconv_max (by linarith)
  have hpow_conv := (convexOn_rpow hp).2 (le_max_right (h i u) 0) (le_max_right (h i v) 0)
    ha hb hab
  simp only [smul_eq_mul] at hpow_conv ⊢
  calc feasibilityObj h p i (a • u + b • v)
      = (1 / p) * (max (h i (a • u + b • v)) 0) ^ p := rfl
    _ ≤ (1 / p) * (a * (max (h i u) 0) ^ p + b * (max (h i v) 0) ^ p) :=
        mul_le_mul_of_nonneg_left (hpow_mono.trans hpow_conv) (by positivity)
    _ = a * feasibilityObj h p i u + b * feasibilityObj h p i v := by
        simp only [feasibilityObj_def]; ring

/-- The penalized feasibility problem satisfies standing assumption (B1) when `1 ≤ p` and all
`h i` are convex. -/
theorem assumptionB1_feasibility {m n : ℕ} {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hh : ∀ i : Fin m, ConvexOn ℝ Set.univ (h i)) :
    AssumptionB1 (fun _ ↦ Set.univ) (feasibilityObj h p) :=
  fun i ↦ ⟨convex_univ, isClosed_univ, convexOn_feasibilityObj hp (hh i)⟩

/-- When `feasibilitySet h` is nonempty, `1 ≤ p`, and arcs are loopless, the intersection
$F^* \cap F_L$ is nonempty for the penalized feasibility problem. -/
theorem nonempty_unconstrainedSolSet_inter_feasibility {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne_st : ∀ i : Fin l, src i ≠ tgt i) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hne : (feasibilitySet h).Nonempty) :
    (unconstrainedSolSet (multiAgentSet fun _ ↦ Set.univ) (multiAgentObj (feasibilityObj h p)) ∩
      fullAffineSet (multiAgentMatrix src tgt n) 0).Nonempty := by
  obtain ⟨u, hu⟩ := hne
  refine ⟨diagPrimal m u, ?_, diagPrimal_mem_fullAffineSet hne_st u⟩
  rw [mem_unconstrainedSolSet_iff]
  refine ⟨by simp, fun x _ ↦ ?_⟩
  change multiAgentObj (feasibilityObj h p) (diagPrimal m u) ≤
    multiAgentObj (feasibilityObj h p) x
  rw [multiAgentObj_diagPrimal, multiAgentObj_def]
  have hzero : (∑ j : Fin m, feasibilityObj h p j u) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ feasibilityObj_eq_zero_of_le hp (hu j)
  rw [hzero]
  exact Finset.sum_nonneg fun j _ ↦ feasibilityObj_nonneg h hp j _

/-- When `feasibilitySet h` is nonempty, `1 ≤ p`, and arcs are loopless, standing assumption (B2)
holds for the penalized feasibility problem. -/
theorem assumptionB2_feasibility {m l n : ℕ} {src tgt : Fin l → Fin m}
    (hne_st : ∀ i : Fin l, src i ≠ tgt i) {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hne : (feasibilitySet h).Nonempty) :
    AssumptionB2 src tgt (fun _ ↦ Set.univ) (feasibilityObj h p) := by
  rw [assumptionB2_iff, fullSolSet_def,
    ← (unconstrainedOptVal_eq_and_inter_eq_solSet
      (nonempty_unconstrainedSolSet_inter_feasibility hne_st hp hne)).2]
  exact nonempty_unconstrainedSolSet_inter_feasibility hne_st hp hne

end PenalizedFeasibility

end Papers.arxiv_2201_00334

end

end
