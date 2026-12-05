module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162,
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.LowerBound

import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Blow-Up Embedding from Decomposition Vertex Covers for `arXiv:2206.05162`

This module formalizes the structural blow-up embedding lemma
`edgeBlowUp_isContained_of_copy_induce_vertexCover` used in Section 3 of Cheng Chi and Long-Tu
Yuan's paper (`arXiv:2206.05162`), proved under standard Lean axioms: embedding
`T.edgeBlowUp (p + 1)` into `G` from a subgraph copy of `P.2.induce A` inside `E` (for a member
`P ∈ treeBlowUpDecompFamily T p` and vertex cover `A`) joined to `p` pairwise-complete disjoint
parts `B i` of size at least `2 * |V(T^{p+1})|`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-- Embedding `T.edgeBlowUp (p + 1)` into `G` from a subgraph copy of `P.2.induce A` inside `E`
(for a member `P ∈ treeBlowUpDecompFamily T p` and vertex cover `A`) together with `p` pairwise
disjoint parts `B i` of size at least `2 * |V(T^{p+1})|` that are pairwise complete and complete
to `E`. -/
theorem edgeBlowUp_isContained_of_copy_induce_vertexCover
    {W : Type*} [Fintype W] {T : SimpleGraph W} [Fintype T.edgeSet]
    (hT : T.IsBipartite) (hT_ne : T ≠ ⊥) {p : ℕ} (hp : 3 ≤ p)
    {V : Type*} {G : SimpleGraph V}
    {P : Σ m : ℕ, SimpleGraph (Fin m)} (hP : P ∈ treeBlowUpDecompFamily T p)
    {A : Set (Fin P.1)} (hA : P.2.IsVertexCover A)
    (E : Finset V) (hEA : P.2.induce A ⊑ G.induce (E : Set V))
    (B : Fin p → Finset V)
    (hB_card : ∀ i, 2 * Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2))) ≤ (B i).card)
    (hEB : ∀ i, ∀ x ∈ E, ∀ y ∈ B i, G.Adj x y)
    (hBB : ∀ i j : Fin p, i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, G.Adj x y)
    (hdisj_EB : ∀ i, Disjoint E (B i))
    (hdisj_BB : Pairwise fun i j ↦ Disjoint (B i) (B j)) :
    T.edgeBlowUp (p + 1) ⊑ G := by
  classical
  let V_H : ℕ := Fintype.card (W ⊕ (T.edgeSet × Fin (p + 1 - 2)))
  have hmin :
      (familyChromaticNumber (singletonFamily (T.edgeBlowUp (p + 1)))).toNat = (p - 1) + 2 := by
    rw [familyChromaticNumber_edgeBlowUp hT hT_ne hp, ENat.toNat_natCast]
    omega
  have hbound := mem_simonovitsDecompFamily_bound (r := p - 1) (by omega) hmin hP
  have hP_le : P.1 ≤ V_H := hbound.1
  have hL_emb := hbound.2
  obtain ⟨f⟩ := hEA
  let Ac : Set (Fin P.1) := {x : Fin P.1 | x ∉ A}
  have hAc_le : Fintype.card (Ac ⊕ Fin V_H) ≤ Fintype.card (B ⟨0, by omega⟩) := by
    have h1 : Fintype.card Ac ≤ P.1 :=
      (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq
        (Fintype.card_fin P.1)
    have h2 : Fintype.card (Ac ⊕ Fin V_H) = Fintype.card Ac + V_H := by
      rw [Fintype.card_sum, Fintype.card_fin]
    have h3 := hB_card ⟨0, by omega⟩
    change 2 * V_H ≤ (B ⟨0, by omega⟩).card at h3
    rw [Fintype.card_coe]
    omega
  let g₀ : Ac ⊕ Fin V_H ↪ B ⟨0, by omega⟩ :=
    (Fintype.equivFin _).toEmbedding.trans
      ((Fin.castLEEmb hAc_le).trans (Fintype.equivFin (B ⟨0, by omega⟩)).symm.toEmbedding)
  have hrest_le : ∀ k : Fin (p - 1), V_H ≤ Fintype.card (B ⟨k.1 + 1, by omega⟩) := by
    intro k
    have h3 := hB_card ⟨k.1 + 1, by omega⟩
    change 2 * V_H ≤ (B ⟨k.1 + 1, by omega⟩).card at h3
    rw [Fintype.card_coe]
    omega
  let g_rest : ∀ k : Fin (p - 1), Fin V_H ↪ B ⟨k.1 + 1, by omega⟩ := fun k ↦
    (Fin.castLEEmb (hrest_le k)).trans
      (Fintype.equivFin (B ⟨k.1 + 1, by omega⟩)).symm.toEmbedding
  let isoT := (completeEquipartiteGraph.turanGraph (r := p - 1) (t := V_H)).symm
  let θ : (Fin P.1 ⊕ Fin V_H) ⊕ Fin ((p - 1) * V_H) → V := fun z ↦
    match z with
    | .inl (.inl x) => if hx : x ∈ A then (f ⟨x, hx⟩).1 else (g₀ (.inl ⟨x, hx⟩)).1
    | .inl (.inr y) => (g₀ (.inr y)).1
    | .inr w =>
      let ku := isoT w
      (g_rest ku.1 ku.2).1
  have hne0 : ∀ k : Fin (p - 1), (⟨0, by omega⟩ : Fin p) ≠ ⟨k.1 + 1, by omega⟩ := by
    intro k heq
    have hval : 0 = k.1 + 1 := congrArg Fin.val heq
    omega
  have hne_succ : ∀ {k₁ k₂ : Fin (p - 1)}, k₁ ≠ k₂ →
      (⟨k₁.1 + 1, by omega⟩ : Fin p) ≠ ⟨k₂.1 + 1, by omega⟩ := by
    intro k₁ k₂ hk heq
    have hval : k₁.1 + 1 = k₂.1 + 1 := congrArg Fin.val heq
    exact hk (Fin.ext (by omega))
  have hθ_inj : Function.Injective θ := by
    intro z₁ z₂ hz
    rcases z₁ with (x₁ | y₁) | w₁ <;> rcases z₂ with (x₂ | y₂) | w₂
    · dsimp only [θ] at hz
      by_cases h1 : x₁ ∈ A <;> by_cases h2 : x₂ ∈ A <;> simp only [h1, h2, ↓reduceDIte] at hz
      · have hfx := Subtype.ext hz
        exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.mk.inj (f.injective hfx))
      · exact False.elim (Finset.disjoint_left.mp (hdisj_EB ⟨0, by omega⟩)
          (Finset.mem_coe.mp (f ⟨x₁, h1⟩).2)
          (hz ▸ Finset.mem_coe.mp (g₀ (.inl ⟨x₂, h2⟩)).2))
      · exact False.elim (Finset.disjoint_left.mp (hdisj_EB ⟨0, by omega⟩)
          (Finset.mem_coe.mp (f ⟨x₂, h2⟩).2)
          (hz.symm ▸ Finset.mem_coe.mp (g₀ (.inl ⟨x₁, h1⟩)).2))
      · have hgx := Subtype.ext hz
        exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.mk.inj (Sum.inl.inj (g₀.injective hgx)))
    · dsimp only [θ] at hz
      by_cases h1 : x₁ ∈ A <;> simp only [h1, ↓reduceDIte] at hz
      · exact False.elim (Finset.disjoint_left.mp (hdisj_EB ⟨0, by omega⟩)
          (Finset.mem_coe.mp (f ⟨x₁, h1⟩).2) (hz ▸ Finset.mem_coe.mp (g₀ (.inr y₂)).2))
      · cases g₀.injective (Subtype.ext hz)
    · dsimp only [θ] at hz
      by_cases h1 : x₁ ∈ A <;> simp only [h1, ↓reduceDIte] at hz
      · exact False.elim (Finset.disjoint_left.mp
          (hdisj_EB ⟨(isoT w₂).1.1 + 1, by omega⟩)
          (Finset.mem_coe.mp (f ⟨x₁, h1⟩).2)
          (hz ▸ Finset.mem_coe.mp (g_rest (isoT w₂).1 (isoT w₂).2).2))
      · exact False.elim (Finset.disjoint_left.mp (hdisj_BB (hne0 (isoT w₂).1))
          (Finset.mem_coe.mp (g₀ (.inl ⟨x₁, h1⟩)).2)
          (hz ▸ Finset.mem_coe.mp (g_rest (isoT w₂).1 (isoT w₂).2).2))
    · dsimp only [θ] at hz
      by_cases h2 : x₂ ∈ A <;> simp only [h2, ↓reduceDIte] at hz
      · exact False.elim (Finset.disjoint_left.mp (hdisj_EB ⟨0, by omega⟩)
          (Finset.mem_coe.mp (f ⟨x₂, h2⟩).2)
          (hz.symm ▸ Finset.mem_coe.mp (g₀ (.inr y₁)).2))
      · cases g₀.injective (Subtype.ext hz)
    · dsimp only [θ] at hz
      exact congrArg (Sum.inl ∘ Sum.inr) (Sum.inr.inj (g₀.injective (Subtype.ext hz)))
    · dsimp only [θ] at hz
      exact False.elim (Finset.disjoint_left.mp (hdisj_BB (hne0 (isoT w₂).1))
        (Finset.mem_coe.mp (g₀ (.inr y₁)).2)
        (hz ▸ Finset.mem_coe.mp (g_rest (isoT w₂).1 (isoT w₂).2).2))
    · dsimp only [θ] at hz
      by_cases h2 : x₂ ∈ A <;> simp only [h2, ↓reduceDIte] at hz
      · exact False.elim (Finset.disjoint_left.mp
          (hdisj_EB ⟨(isoT w₁).1.1 + 1, by omega⟩)
          (Finset.mem_coe.mp (f ⟨x₂, h2⟩).2)
          (hz.symm ▸ Finset.mem_coe.mp (g_rest (isoT w₁).1 (isoT w₁).2).2))
      · exact False.elim (Finset.disjoint_left.mp (hdisj_BB (hne0 (isoT w₁).1))
          (Finset.mem_coe.mp (g₀ (.inl ⟨x₂, h2⟩)).2)
          (hz.symm ▸ Finset.mem_coe.mp (g_rest (isoT w₁).1 (isoT w₁).2).2))
    · dsimp only [θ] at hz
      exact False.elim (Finset.disjoint_left.mp (hdisj_BB (hne0 (isoT w₁).1))
        (Finset.mem_coe.mp (g₀ (.inr y₂)).2)
        (hz.symm ▸ Finset.mem_coe.mp (g_rest (isoT w₁).1 (isoT w₁).2).2))
    · dsimp only [θ] at hz
      have hk : (isoT w₁).1 = (isoT w₂).1 := by
        by_contra hne_k
        exact Finset.disjoint_left.mp (hdisj_BB (hne_succ hne_k))
          (Finset.mem_coe.mp (g_rest (isoT w₁).1 (isoT w₁).2).2)
          (hz ▸ Finset.mem_coe.mp (g_rest (isoT w₂).1 (isoT w₂).2).2)
      have hu : (isoT w₁).2 = (isoT w₂).2 := by
        have h1 : (g_rest (isoT w₁).1 (isoT w₁).2).1 =
            (g_rest (isoT w₁).1 (isoT w₂).2).1 := by
          rw [hz]
          exact congrArg (fun k ↦ (g_rest k (isoT w₂).2).1) hk.symm
        exact (g_rest (isoT w₁).1).injective (Subtype.ext h1)
      exact congrArg Sum.inr (isoT.injective (Prod.ext hk hu))
  have hcopy : Copy
      ((P.2 ⊕g (⊥ : SimpleGraph (Fin V_H))).join (turanGraph ((p - 1) * V_H) (p - 1))) G :=
    { toHom :=
        { toFun := θ
          map_rel' := by
            intro z₁ z₂ hadj
            rcases z₁ with (x₁ | y₁) | w₁ <;> rcases z₂ with (x₂ | y₂) | w₂
            · rw [join_adj_inl, sum_adj_inl] at hadj
              dsimp only [θ]
              by_cases h1 : x₁ ∈ A <;> by_cases h2 : x₂ ∈ A <;>
                simp only [h1, h2, ↓reduceDIte]
              · exact f.toHom.map_rel hadj
              · exact hEB ⟨0, by omega⟩ _ (Finset.mem_coe.mp (f ⟨x₁, h1⟩).2) _
                  (g₀ (.inl ⟨x₂, h2⟩)).2
              · exact (hEB ⟨0, by omega⟩ _ (Finset.mem_coe.mp (f ⟨x₂, h2⟩).2) _
                  (g₀ (.inl ⟨x₁, h1⟩)).2).symm
              · rcases hA hadj with hx1 | hx2
                · exact False.elim (h1 hx1)
                · exact False.elim (h2 hx2)
            · rw [join_adj_inl] at hadj
              simp at hadj
            · dsimp only [θ]
              by_cases h1 : x₁ ∈ A <;> simp only [h1, ↓reduceDIte]
              · exact hEB _ _ (Finset.mem_coe.mp (f ⟨x₁, h1⟩).2) _
                  (g_rest (isoT w₂).1 (isoT w₂).2).2
              · exact hBB _ _ (hne0 (isoT w₂).1) _ (g₀ (.inl ⟨x₁, h1⟩)).2 _
                  (g_rest (isoT w₂).1 (isoT w₂).2).2
            · rw [join_adj_inl] at hadj
              simp at hadj
            · rw [join_adj_inl] at hadj
              simp at hadj
            · dsimp only [θ]
              exact hBB _ _ (hne0 (isoT w₂).1) _ (g₀ (.inr y₁)).2 _
                (g_rest (isoT w₂).1 (isoT w₂).2).2
            · dsimp only [θ]
              by_cases h2 : x₂ ∈ A <;> simp only [h2, ↓reduceDIte]
              · exact (hEB _ _ (Finset.mem_coe.mp (f ⟨x₂, h2⟩).2) _
                  (g_rest (isoT w₁).1 (isoT w₁).2).2).symm
              · exact hBB _ _ (hne0 (isoT w₁).1).symm _ (g_rest (isoT w₁).1 (isoT w₁).2).2 _
                  (g₀ (.inl ⟨x₂, h2⟩)).2
            · dsimp only [θ]
              exact hBB _ _ (hne0 (isoT w₁).1).symm _ (g_rest (isoT w₁).1 (isoT w₁).2).2 _
                (g₀ (.inr y₂)).2
            · rw [join_adj_inr] at hadj
              have hadj' : (completeEquipartiteGraph (p - 1) V_H).Adj (isoT w₁) (isoT w₂) :=
                isoT.map_rel_iff.mpr hadj
              rw [completeEquipartiteGraph_adj] at hadj'
              dsimp only [θ]
              exact hBB _ _ (hne_succ hadj') _ (g_rest (isoT w₁).1 (isoT w₁).2).2 _
                (g_rest (isoT w₂).1 (isoT w₂).2).2 }
      injective' := hθ_inj }
  exact hL_emb.trans hcopy.isContained

end Papers.arxiv_2206_05162
