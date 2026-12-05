module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Chudnovsky, Paul Seymour, "Proof of a
   conjecture of Plummer and Zha", arXiv:2201.11505, https://arxiv.org/abs/2201.11505, DOI:
   https://doi.org/10.1002/jgt.22926. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11505.PentagonJumps
public import Papers.arxiv_2201_11505.PetersenTwo

/-!
# Structural Decomposition of Pentagraphs (`decompthm` / `decompthm2`)

Formalization of Theorems `decompthm` and `decompthm2` from Maria Chudnovsky and Paul Seymour,
*Proof of a conjecture of Plummer and Zha* (`arXiv:2201.11505`, `main.tex` lines 132–140 &
993–1004), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2201_11505.IsPentagraph.decomp`: every finite pentagraph is bipartite,
  isomorphic to the Petersen graph, has a vertex of degree at most $2$, or admits a $P_3$-cutset
  or a strong parity star-cutset.
- `Papers.arxiv_2201_11505.IsPentagraph.decomp_degree`: `SimpleGraph.degree` formulation for
  finite decidable graphs.
-/

public section

namespace Papers.arxiv_2201_11505

open SimpleGraph

section Helpers

/-- Graph isomorphisms preserve neighborhood cardinalities. -/
lemma ncard_neighborSet_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (v : V) :
    (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, mem_neighborSet]
    constructor
    · rintro ⟨u, huv, rfl⟩
      exact e.map_adj_iff.mpr huv
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have : H.Adj (e v) (e (e.symm w)) := by simpa using hw
      exact e.map_adj_iff.mp this
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private lemma ncard_neighborSet_eq_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (v : V) : (G.neighborSet v).ncard = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]

private lemma exists_ncard_neighborSet_le_two_of_iso {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] (e : G ≃g H)
    (h : ∃ w : W, H.degree w ≤ 2) : ∃ v : V, (G.neighborSet v).ncard ≤ 2 := by
  obtain ⟨w, hw⟩ := h
  refine ⟨e.symm w, ?_⟩
  rw [ncard_neighborSet_eq_of_iso e (e.symm w), e.apply_symm_apply, ncard_neighborSet_eq_degree]
  exact hw

end Helpers

/-- **Theorem `decompthm` / `decompthm2`** (`arXiv:2201.11505`, lines 132–140 & 993–1004):
Every finite pentagraph `G` is bipartite, isomorphic to the Petersen graph, has a vertex of degree
at most $2$, or admits a $P_3$-cutset or a strong parity star-cutset. -/
theorem IsPentagraph.decomp {V : Type*} [Finite V] {G : SimpleGraph V} (hG : IsPentagraph G) :
    G.IsBipartite ∨ Nonempty (G ≃g petersenGraph) ∨
      (∃ v : V, (G.neighborSet v).ncard ≤ 2) ∨
      HasP3Cutset G ∨ HasStrongParityStarCutset G := by
  by_cases hP2 : Nonempty (petersenTwo ↪g G)
  · rcases hG.iso_petersen_le_two_or_cutset hP2 with
      hP | h0 | h1 | h2 | hp3 | hstar
    · exact Or.inr (Or.inl hP)
    · obtain ⟨e0⟩ := h0
      exact Or.inr (Or.inr (Or.inl
        (exists_ncard_neighborSet_le_two_of_iso e0 exists_degree_le_two_petersenZero)))
    · obtain ⟨e1⟩ := h1
      exact Or.inr (Or.inr (Or.inl
        (exists_ncard_neighborSet_le_two_of_iso e1 exists_degree_le_two_petersenOne)))
    · obtain ⟨e2⟩ := h2
      exact Or.inr (Or.inr (Or.inl
        (exists_ncard_neighborSet_le_two_of_iso e2 exists_degree_le_two_petersenTwo)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hp3)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hstar)))
  · by_cases hbip : G.IsBipartite
    · exact Or.inl hbip
    · have hnoP2 : IsEmpty (petersenTwo ↪g G) := not_nonempty_iff.mp hP2
      obtain ⟨C, hC⟩ := hG.exists_fiveHole_of_not_isBipartite hbip
      rcases hG.exists_degree_two_or_cutset_of_fiveHole hnoP2 hC with
        ⟨c, _, hc2⟩ | hp3 | hstar
      · exact Or.inr (Or.inr (Or.inl ⟨c, hc2.le⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hstar)))

/-- Degree-formulation of `IsPentagraph.decomp` for finite decidable graphs (`G.degree v ≤ 2`). -/
theorem IsPentagraph.decomp_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsPentagraph G) :
    G.IsBipartite ∨ Nonempty (G ≃g petersenGraph) ∨ (∃ v : V, G.degree v ≤ 2) ∨
      HasP3Cutset G ∨ HasStrongParityStarCutset G := by
  simpa only [ncard_neighborSet_eq_degree] using hG.decomp

end Papers.arxiv_2201_11505
