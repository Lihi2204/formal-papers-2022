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

public import Papers.arxiv_2206_05162.DecompProperties

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge Splitting and Turán Counting Identities for `arXiv:2206.05162`

This module formalizes the edge-splitting decomposition, Turán upper bound over an apex set
and independent parts, and Turán edge-count increment identities used in Section 3 of Cheng Chi
and Long-Tu Yuan's paper (`arXiv:2206.05162`), proved under standard Lean axioms:

1. **Edge splitting (`card_edgeFinset_split`)**: decomposing `#G.edgeFinset` into edges inside
   a vertex subset `S`, edges inside `Finset.univ \ S`, and crossing edges.
2. **Turán bound with independent parts (`card_edgeFinset_le_extremal_of_indepSet_parts`)**:
   bounding `#G.edgeFinset` by
   `turanIndepEdgeCount n p (treeBlowUpParamQ T p) +`
   `familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p)` when `V` is covered by a
   `boundaryFamily T p`-free apex set `E` of size `q - 1` and `p` independent sets.
3. **Turán counting identities (`turanNumber_add_mul`, `turanIndepEdgeCount_sub_mul`)**: exact
   edge-count increments upon adding or removing `k * p` vertices.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-! ### Edge Splitting and Turán Counting Identities -/

private theorem colorable_cliqueFree_succ_aux {V : Type*} {G : SimpleGraph V} {r : ℕ}
    (h : G.Colorable r) : G.CliqueFree (r + 1) := by
  intro s hs
  obtain ⟨c⟩ := h
  have hinj : Set.InjOn c (s : Set V) := fun u hu v hv hc ↦ by
    by_contra huv
    exact c.valid (hs.isClique hu hv huv) hc
  have hle := Finset.card_le_card_of_injOn c (fun _ _ ↦ Finset.mem_univ _) hinj
  simp only [hs.card_eq, Finset.card_univ, Fintype.card_fin] at hle
  omega

private theorem card_edgeFinset_induce_eq_card_filter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    #(G.induce (T : Set V)).edgeFinset =
      #(G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ T)) := by
  refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
  · intro e he
    rw [mem_edgeFinset] at he
    refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr ?_, ?_⟩
    · induction e using Sym2.ind with
      | _ a b => exact he
    · intro v hv
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl <;> exact Subtype.coe_prop _
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective Subtype.val_injective h
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heG, heT⟩
    rw [mem_edgeFinset] at heG
    induction e using Sym2.ind with
    | _ u v =>
      have hu : u ∈ T := heT u (Sym2.mem_mk_left u v)
      have hv : v ∈ T := heT v (Sym2.mem_mk_right u v)
      refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), mem_edgeFinset.mpr heG, rfl⟩

/-- Decomposition of `#G.edgeFinset` across a vertex subset `S` and its complement `univ \ S`. -/
theorem card_edgeFinset_split {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    #G.edgeFinset =
      #(G.induce (S : Set V)).edgeFinset +
        #(G.induce ((Finset.univ \ S : Finset V) : Set V)).edgeFinset +
        ∑ v ∈ Finset.univ \ S, #(G.neighborFinset v ∩ S) := by
  let E₁ := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ S)
  let E₂ := G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, v ∈ Finset.univ \ S)
  let E₃ := G.edgeFinset.filter (fun e ↦ (∃ u ∈ e, u ∈ S) ∧ (∃ v ∈ e, v ∉ S))
  have h12 : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_filter.mp he1 with ⟨_, hS⟩
    rcases Finset.mem_filter.mp he2 with ⟨_, hC⟩
    induction e using Sym2.ind with
    | _ a b =>
      have ha1 := hS a (Sym2.mem_mk_left a b)
      have ha2 := (Finset.mem_sdiff.mp (hC a (Sym2.mem_mk_left a b))).2
      exact ha2 ha1
  have h13 : Disjoint E₁ E₃ := by
    rw [Finset.disjoint_left]
    intro e he1 he3
    rcases Finset.mem_filter.mp he1 with ⟨_, hS⟩
    rcases Finset.mem_filter.mp he3 with ⟨_, _, ⟨v, hv, hvnot⟩⟩
    exact hvnot (hS v hv)
  have h23 : Disjoint E₂ E₃ := by
    rw [Finset.disjoint_left]
    intro e he2 he3
    rcases Finset.mem_filter.mp he2 with ⟨_, hC⟩
    rcases Finset.mem_filter.mp he3 with ⟨_, ⟨u, hu, huS⟩, _⟩
    exact (Finset.mem_sdiff.mp (hC u hu)).2 huS
  have hunion : G.edgeFinset = E₁ ∪ (E₂ ∪ E₃) := by
    ext e
    constructor
    · intro he
      by_cases hS : ∀ v ∈ e, v ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hS⟩)
      · by_cases hC : ∀ v ∈ e, v ∈ Finset.univ \ S
        · exact Finset.mem_union_right _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨he, hC⟩))
        · push Not at hS hC
          rcases hS with ⟨v, hv, hvnot⟩
          rcases hC with ⟨u, hu, hunot⟩
          have huS : u ∈ S := by
            by_contra hu'
            exact hunot (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu'⟩)
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨he, ⟨u, hu, huS⟩, ⟨v, hv, hvnot⟩⟩))
    · intro he
      rcases Finset.mem_union.mp he with h1 | h23'
      · exact (Finset.mem_filter.mp h1).1
      · rcases Finset.mem_union.mp h23' with h2 | h3
        · exact (Finset.mem_filter.mp h2).1
        · exact (Finset.mem_filter.mp h3).1
  have hE₃_card : #E₃ = ∑ v ∈ Finset.univ \ S, #(G.neighborFinset v ∩ S) := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
    · rintro ⟨v, u⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hv, hu⟩
      have hv_not : v ∉ S := (Finset.mem_sdiff.mp hv).2
      rcases Finset.mem_inter.mp hu with ⟨hun, huS⟩
      have hadj : G.Adj v u := (mem_neighborFinset G v u).mp hun
      refine Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hadj,
        ⟨u, Sym2.mem_mk_right v u, huS⟩, ⟨v, Sym2.mem_mk_left v u, hv_not⟩⟩
    · rintro ⟨v₁, u₁⟩ hp₁ ⟨v₂, u₂⟩ hp₂ h
      rcases Finset.mem_sigma.mp hp₁ with ⟨hv₁, _⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hu₂⟩
      have hv₁_not : v₁ ∉ S := (Finset.mem_sdiff.mp hv₁).2
      have hu₂_S : u₂ ∈ S := (Finset.mem_inter.mp hu₂).2
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · rfl
      · exact False.elim (hv₁_not hu₂_S)
    · intro e he
      rcases Finset.mem_filter.mp he with ⟨heG, ⟨u, hu, huS⟩, ⟨v, hv, hvnot⟩⟩
      rw [mem_edgeFinset] at heG
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hu with hua | hub
        · rcases Sym2.mem_iff.mp hv with hva | hvb
          · exact False.elim (hvnot ((hua.trans hva.symm) ▸ huS))
          · subst hua; subst hvb
            exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ v, hvnot⟩, Finset.mem_inter.mpr
              ⟨(mem_neighborFinset G v u).mpr heG.symm, huS⟩⟩, Sym2.eq_swap⟩
        · rcases Sym2.mem_iff.mp hv with hva | hvb
          · subst hub; subst hva
            exact ⟨⟨v, u⟩, Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr
              ⟨Finset.mem_univ v, hvnot⟩, Finset.mem_inter.mpr
              ⟨(mem_neighborFinset G v u).mpr heG, huS⟩⟩, rfl⟩
          · exact False.elim (hvnot ((hub.trans hvb.symm) ▸ huS))
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨h12, h13⟩),
    Finset.card_union_of_disjoint h23, card_edgeFinset_induce_eq_card_filter G S,
    card_edgeFinset_induce_eq_card_filter G (Finset.univ \ S), hE₃_card, Nat.add_assoc]

/-- If `V` of cardinality `n` is partitioned into a `boundaryFamily T p`-free apex set `E` of
size `q - 1` and `p` independent sets `parts i`, then `#G.edgeFinset` is bounded above by
`turanIndepEdgeCount n p q + familyExtremalNum (q - 1) (boundaryFamily T p)`. -/
theorem card_edgeFinset_le_extremal_of_indepSet_parts {W : Type*}
    (T : SimpleGraph W) {p n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = n) (E : Finset V)
    (hE_card : #E = treeBlowUpParamQ T p - 1)
    (hE_free : FamilyFree (boundaryFamily T p) (G.induce (E : Set V)))
    (parts : Fin p → Finset V)
    (hcover : E ∪ Finset.univ.biUnion parts = Finset.univ)
    (hparts_indep : ∀ i, G.IsIndepSet (parts i : Set V)) :
    #G.edgeFinset ≤
      turanIndepEdgeCount n p (treeBlowUpParamQ T p) +
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) := by
  have hsplit := card_edgeFinset_split G E
  have hE_edges :
      #(G.induce (E : Set V)).edgeFinset ≤
        familyExtremalNum (treeBlowUpParamQ T p - 1) (boundaryFamily T p) := by
    have hcardE : Fintype.card (E : Set V) = treeBlowUpParamQ T p - 1 := by
      simpa using hE_card
    rw [← hcardE]
    exact card_edgeFinset_le_familyExtremalNum hE_free
  have hcard_compl : #(Finset.univ \ E) = n - (treeBlowUpParamQ T p - 1) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ E), Finset.card_univ, hV, hE_card]
  have hcross : ∑ v ∈ Finset.univ \ E, #(G.neighborFinset v ∩ E) ≤
      (treeBlowUpParamQ T p - 1) * (n - (treeBlowUpParamQ T p - 1)) := by
    calc
      ∑ v ∈ Finset.univ \ E, #(G.neighborFinset v ∩ E)
        ≤ ∑ _v ∈ Finset.univ \ E, #E :=
          Finset.sum_le_sum fun v _ ↦ Finset.card_le_card Finset.inter_subset_right
      _ = #(Finset.univ \ E) * #E := by rw [Finset.sum_const, smul_eq_mul]
      _ = (treeBlowUpParamQ T p - 1) * (n - (treeBlowUpParamQ T p - 1)) := by
          rw [hcard_compl, hE_card, Nat.mul_comm]
  have hrem_mem : ∀ v ∈ Finset.univ \ E, ∃ i : Fin p, v ∈ parts i := by
    intro v hv
    have hmem : v ∈ E ∪ Finset.univ.biUnion parts := by
      rw [hcover]; exact Finset.mem_univ v
    rcases Finset.mem_union.mp hmem with hvE | hvP
    · exact False.elim ((Finset.mem_sdiff.mp hv).2 hvE)
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP
      exact ⟨i, hvi⟩
  have hrem_col : (G.induce ((Finset.univ \ E : Finset V) : Set V)).Colorable p := by
    refine ⟨Coloring.mk (fun v ↦ Classical.choose (hrem_mem v.1 v.2)) ?_⟩
    intro v₁ v₂ hadj heq
    have h1 := Classical.choose_spec (hrem_mem v₁.1 v₁.2)
    have h2 := Classical.choose_spec (hrem_mem v₂.1 v₂.2)
    rw [heq] at h1
    exact hparts_indep _ h1 h2 (Subtype.coe_injective.ne hadj.ne) hadj
  have hrem_cf := colorable_cliqueFree_succ_aux hrem_col
  have hrem_edges :
      #(G.induce ((Finset.univ \ E : Finset V) : Set V)).edgeFinset ≤
        turanNumber (n - (treeBlowUpParamQ T p - 1)) p := by
    have hle := hrem_cf.card_edgeFinset_le
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      hcard_compl] at hle
    exact hle
  rw [hsplit, turanIndepEdgeCount_def]
  omega

/-- Turán number increment upon adding `k * p` vertices. -/
theorem turanNumber_add_mul (m k p : ℕ) :
    turanNumber (m + k * p) p =
      turanNumber m p + m * (k * (p - 1)) + p.choose 2 * k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hadd : m + (k + 1) * p = (m + k * p) + p := by ring
    have hch : p * (p - 1) = 2 * p.choose 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self p).two_dvd).symm
    rw [hadd, turanNumber_add, ih]
    have halg : (m + k * p) * (p - 1) = m * (p - 1) + k * (p * (p - 1)) := by ring
    rw [halg, hch]
    ring

/-- Turán apex-independent join edge increment upon removing `n₄ * p` vertices. -/
theorem turanIndepEdgeCount_sub_mul {n n₄ p q : ℕ} (hp : 1 ≤ p) (hle : q - 1 + n₄ * p ≤ n) :
    turanIndepEdgeCount n p q =
      turanIndepEdgeCount (n - n₄ * p) p q + p.choose 2 * n₄ ^ 2 +
        ((q - 1) * n₄ + (n - n₄ * p) * (n₄ * (p - 1))) := by
  rw [turanIndepEdgeCount_def, turanIndepEdgeCount_def]
  have hm : n - (q - 1) = (n - n₄ * p - (q - 1)) + n₄ * p := by omega
  rw [hm, turanNumber_add_mul]
  have hmul : (q - 1) * (n - n₄ * p - (q - 1) + n₄ * p) =
      (q - 1) * (n - n₄ * p - (q - 1)) + (q - 1) * (n₄ * p) := by ring
  rw [hmul]
  have hp_eq : (q - 1) * (n₄ * p) + (n - n₄ * p - (q - 1)) * (n₄ * (p - 1)) =
      (q - 1) * n₄ + (n - n₄ * p) * (n₄ * (p - 1)) := by
    zify [show q - 1 ≤ n - n₄ * p by omega, hp]
    ring
  omega

end Papers.arxiv_2206_05162
