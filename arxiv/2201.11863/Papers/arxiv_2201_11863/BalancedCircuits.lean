module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Baker, Bhumika Mittal, Haran Mouli,
   Eric Tang, "On the existence of balanced generalized de Bruijn sequences", arXiv:2201.11863,
   https://arxiv.org/abs/2201.11863, DOI: https://doi.org/10.1016/j.disc.2023.113487. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11863.GraphLemmas

import PaperLib.Combinatorics.Digraph.Components

/-!
# Existence of Balanced and Almost-Balanced Circuits in Binary de Bruijn Digraphs

This module proves the core graph-theoretic existence lemma for balanced and almost-balanced
directed circuits of every admissible length `0 < n ≤ 2 ^ l` in the binary de Bruijn digraph
`deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`), by induction on `l` using line-graph lifting,
complement subdigraphs `D \ ofCyclePairs H`, and component-merging arc switches:

1. **Complement and switching arithmetic**: additive `arcCount`, `outDegree`, `inDegree`,
   `redArcCount`, and `blueArcCount` decompositions under subdigraph subtraction `D \ H`, plus
   degree, arc-count, and red/blue preservation under the component-merging 2-arc switch
   `switchDigraph R v₁ u₁ u₂ v₂`.
2. **Connected realization**: `exists_circuit_of_balanced_outDegree_pos`, reducing any balanced
   spanning subdigraph `R ≤ deBruijnDigraph (Fin 2) k` (`2 ≤ k`) with positive outdegrees
   everywhere to a single weakly connected component by strong induction on `Nat.card R.WCC`, then
   extracting an Eulerian circuit via `Digraph.exists_circuit_of_isBalanced_of_active_reachable`.
3. **Circuit existence and sharpness**: `exists_almostBalancedCircuit` (all `0 < n ≤ 2 ^ l`),
   `exists_balancedCircuit` (even `0 < n ≤ 2 ^ l`), and `exists_balancedCircuit_sharpness_witness`
   separating balanced from almost-balanced lengths and witnessing `0 < C.length ≤ 2 ^ l`.

## Main declarations

* `exists_almostBalancedCircuit`: existence of an almost-balanced directed circuit of any length
  `0 < n ≤ 2 ^ l` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`).
* `exists_balancedCircuit`: existence of a balanced directed circuit of any even length
  `0 < n ≤ 2 ^ l` in `deBruijnDigraph (Fin 2) (l - 1)` (`2 ≤ l`).
* `exists_balancedCircuit_sharpness_witness`: witnesses for length-`2` balanced circuits across
  `2 ≤ l`, odd-length `3` almost-balanced vs. non-balanced separation at `l = 2`, and the sharp
  length bounds `0 < C.length ≤ 2 ^ l` for every circuit.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2201.11863v1`, Section 2,
lines 198–212 and the almost-balanced extension in lines 233–240 supporting
):

* : `exists_balancedCircuit`, `exists_almostBalancedCircuit`,
  `exists_balancedCircuit_sharpness_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2201_11863

open _root_.Digraph

/-! ### Base case `l = 2` for directed circuits in `deBruijnDigraph (Fin 2) 1` -/

section BaseCaseTwo

private lemma deBruijnAdj_one (u v : DeBruijnVertex (Fin 2) 1) :
    (deBruijnDigraph (Fin 2) 1).Adj u v := by
  rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take (le_refl 1),
    List.drop_eq_nil_iff.mpr (by simp [u.length_val]), List.take_zero]

private lemma exists_almostBalancedCircuit_two {n : ℕ} (hn0 : 0 < n) (hn : n ≤ 2 ^ 2) :
    ∃ C : Cycle (DeBruijnVertex (Fin 2) (2 - 1)),
      Cycle.IsAlmostBalancedCircuit (le_refl 2) C ∧ C.length = n := by
  let v₀ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk ([0] : List (Fin 2)) rfl
  let v₁ : DeBruijnVertex (Fin 2) 1 := DeBruijnVertex.mk ([1] : List (Fin 2)) rfl
  have hv01 : v₀ ≠ v₁ := by simp [v₀, v₁, DeBruijnVertex.ext_iff]
  have hbit0 : deBruijnVertexLastBit (le_refl 2) v₀ = 0 := rfl
  have hbit1 : deBruijnVertexLastBit (le_refl 2) v₁ = 1 := rfl
  rcases n with _ | _ | _ | _ | _ | n
  · omega
  · refine ⟨↑[v₀], (Cycle.isAlmostBalancedCircuit_iff (le_refl 2)).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl⟩
    · simp [Cycle.coe_eq_nil]
    · rw [Cycle.chain_coe_cons]
      exact .cons_cons (deBruijnAdj_one v₀ v₀) (.singleton _)
    · rw [Cycle.pairs_coe, Cycle.nodup_coe_iff]
      simp
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [hbit0]
  · refine ⟨↑[v₀, v₁], (Cycle.isAlmostBalancedCircuit_iff (le_refl 2)).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩,
      rfl⟩
    · simp [Cycle.coe_eq_nil]
    · rw [Cycle.chain_coe_cons]
      exact .cons_cons (deBruijnAdj_one v₀ v₁) (.cons_cons (deBruijnAdj_one v₁ v₀) (.singleton _))
    · rw [Cycle.pairs_coe, Cycle.nodup_coe_iff]
      simp [List.rotate, hv01, hv01.symm]
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [hbit0, hbit1, Fin.zero_ne_one.symm]
  · refine ⟨↑[v₀, v₀, v₁],
      (Cycle.isAlmostBalancedCircuit_iff (le_refl 2)).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl⟩
    · simp [Cycle.coe_eq_nil]
    · rw [Cycle.chain_coe_cons]
      exact .cons_cons (deBruijnAdj_one v₀ v₀)
        (.cons_cons (deBruijnAdj_one v₀ v₁) (.cons_cons (deBruijnAdj_one v₁ v₀) (.singleton _)))
    · rw [Cycle.pairs_coe, Cycle.nodup_coe_iff]
      simp [List.rotate, hv01, hv01.symm]
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [hbit0, hbit1, Fin.zero_ne_one.symm]
  · refine ⟨↑[v₀, v₀, v₁, v₁],
      (Cycle.isAlmostBalancedCircuit_iff (le_refl 2)).mpr ⟨⟨?_, ?_, ?_⟩, ?_⟩, rfl⟩
    · simp [Cycle.coe_eq_nil]
    · rw [Cycle.chain_coe_cons]
      exact .cons_cons (deBruijnAdj_one v₀ v₀)
        (.cons_cons (deBruijnAdj_one v₀ v₁)
          (.cons_cons (deBruijnAdj_one v₁ v₁) (.cons_cons (deBruijnAdj_one v₁ v₀) (.singleton _))))
    · rw [Cycle.pairs_coe, Cycle.nodup_coe_iff]
      simp [List.rotate, hv01, hv01.symm]
    · rw [Cycle.redCount_eq_count_map, Cycle.blueCount_eq_count_map]
      simp [hbit0, hbit1, Fin.zero_ne_one.symm]
  · omega

end BaseCaseTwo

/-! ### Subdigraph subtraction, indegree sums, and component-merging switches -/

section SubdigraphDifference

private lemma card_filter_sdiff_add {V : Type*} [Fintype V]
    {D₁ D₂ : Digraph V} [DecidableRel D₁.Adj] [DecidableRel D₂.Adj] [DecidableRel (D₁ \ D₂).Adj]
    (hle : D₂ ≤ D₁) (P : V × V → Prop) [DecidablePred P] :
    (Finset.univ.filter fun p : V × V ↦ (D₁ \ D₂).Adj p.1 p.2 ∧ P p).card +
      (Finset.univ.filter fun p : V × V ↦ D₂.Adj p.1 p.2 ∧ P p).card =
      (Finset.univ.filter fun p : V × V ↦ D₁.Adj p.1 p.2 ∧ P p).card := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter fun p : V × V ↦ (D₁ \ D₂).Adj p.1 p.2 ∧ P p)
      (Finset.univ.filter fun p : V × V ↦ D₂.Adj p.1 p.2 ∧ P p) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.1.2 h₂.1
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Digraph.sdiff_adj]
  constructor
  · rintro (⟨⟨h1, _⟩, hp⟩ | ⟨h2, hp⟩)
    exacts [⟨h1, hp⟩, ⟨hle h2, hp⟩]
  · rintro ⟨h1, hp⟩
    by_cases h2 : D₂.Adj p.1 p.2
    exacts [.inr ⟨h2, hp⟩, .inl ⟨⟨h1, h2⟩, hp⟩]

private lemma arcCount_sdiff_add {V : Type*} [Fintype V]
    {D₁ D₂ : Digraph V} (hle : D₂ ≤ D₁) :
    (D₁ \ D₂).arcCount + D₂.arcCount = D₁.arcCount := by
  classical
  simp only [Digraph.arcCount_eq_card_filter]
  simpa using card_filter_sdiff_add hle (fun _ : V × V ↦ True)

private lemma outDegree_sdiff_add {V : Type*} [Fintype V]
    {D₁ D₂ : Digraph V} (hle : D₂ ≤ D₁) (v : V) :
    (D₁ \ D₂).outDegree v + D₂.outDegree v = D₁.outDegree v := by
  classical
  simp only [Digraph.outDegree_eq_card_filter]
  have hdisj : Disjoint
      (Finset.univ.filter fun w : V ↦ (D₁ \ D₂).Adj v w)
      (Finset.univ.filter fun w : V ↦ D₂.Adj v w) :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₁.2 h₂
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext w
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Digraph.sdiff_adj]
  constructor
  · rintro (⟨h1, _⟩ | h2)
    exacts [h1, hle h2]
  · intro h1
    by_cases h2 : D₂.Adj v w
    exacts [.inr h2, .inl ⟨h1, h2⟩]

private lemma inDegree_sdiff_add {V : Type*} [Fintype V]
    {D₁ D₂ : Digraph V} (hle : D₂ ≤ D₁) (v : V) :
    (D₁ \ D₂).inDegree v + D₂.inDegree v = D₁.inDegree v := by
  rw [← Digraph.outDegree_reverse, ← Digraph.outDegree_reverse, ← Digraph.outDegree_reverse,
    Digraph.reverse_sdiff]
  exact outDegree_sdiff_add (Digraph.reverse_mono hle) v

private lemma redArcCount_sdiff_add {l : ℕ} (hl : 2 ≤ l)
    {D₁ D₂ : Digraph (DeBruijnVertex (Fin 2) (l - 1))} (hle : D₂ ≤ D₁) :
    Digraph.redArcCount hl (D₁ \ D₂) + Digraph.redArcCount hl D₂ =
      Digraph.redArcCount hl D₁ := by
  classical
  simp only [Digraph.redArcCount_eq_card_filter]
  exact card_filter_sdiff_add hle (fun p ↦ deBruijnVertexLastBit hl p.2 = 0)

private lemma blueArcCount_sdiff_add {l : ℕ} (hl : 2 ≤ l)
    {D₁ D₂ : Digraph (DeBruijnVertex (Fin 2) (l - 1))} (hle : D₂ ≤ D₁) :
    Digraph.blueArcCount hl (D₁ \ D₂) + Digraph.blueArcCount hl D₂ =
      Digraph.blueArcCount hl D₁ := by
  classical
  simp only [Digraph.blueArcCount_eq_card_filter]
  exact card_filter_sdiff_add hle (fun p ↦ deBruijnVertexLastBit hl p.2 = 1)

private lemma card_arcs_lastBit_eq_sum_inDegree {l : ℕ} (hl : 2 ≤ l)
    (H : Digraph (DeBruijnVertex (Fin 2) (l - 1))) [DecidableRel H.Adj] (c : Fin 2) :
    (Finset.univ.filter fun p : DeBruijnVertex (Fin 2) (l - 1) ×
        DeBruijnVertex (Fin 2) (l - 1) ↦
        H.Adj p.1 p.2 ∧ deBruijnVertexLastBit hl p.2 = c).card =
      ∑ v ∈ Finset.univ.filter (fun v ↦ deBruijnVertexLastBit hl v = c), H.inDegree v := by
  simp_rw [Digraph.inDegree_eq_card_filter]
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [hp.1, hp.2]
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ h
    cases h
    rfl
  · rintro ⟨v, u⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact ⟨(u, v), by simp [h.1, h.2], rfl⟩

end SubdigraphDifference

section ComponentSwitching

private def switchDigraph {V : Type*} (R : Digraph V) (v₁ u₁ u₂ v₂ : V) : Digraph V where
  Adj x y :=
    (R.Adj x y ∧ ¬ (x = v₁ ∧ y = u₁) ∧ ¬ (x = u₂ ∧ y = v₂)) ∨
      (x = v₁ ∧ y = v₂) ∨ (x = u₂ ∧ y = u₁)

private lemma switchDigraph_adj {V : Type*} (R : Digraph V) (v₁ u₁ u₂ v₂ x y : V) :
    (switchDigraph R v₁ u₁ u₂ v₂).Adj x y ↔
      (R.Adj x y ∧ ¬ (x = v₁ ∧ y = u₁) ∧ ¬ (x = u₂ ∧ y = v₂)) ∨
        (x = v₁ ∧ y = v₂) ∨ (x = u₂ ∧ y = u₁) := Iff.rfl

private lemma switchDigraph_reverse {V : Type*} (R : Digraph V) (v₁ u₁ u₂ v₂ : V) :
    (switchDigraph R v₁ u₁ u₂ v₂).reverse = switchDigraph R.reverse u₁ v₁ v₂ u₂ := by
  ext x y
  simp only [Digraph.reverse_adj, switchDigraph_adj]
  tauto

private lemma card_insert_erase_eq {V : Type*} [DecidableEq V]
    (S : Finset V) {a b : V} (ha : a ∈ S) (hb : b ∉ S) :
    (insert b (S.erase a)).card = S.card := by
  have hb_ne : b ∉ S.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨a, ha⟩
  rw [Finset.card_insert_of_notMem hb_ne, Finset.card_erase_of_mem ha]
  omega

private lemma switchDigraph_outDegree {V : Type*} [Fintype V] {R : Digraph V}
    {v₁ u₁ u₂ v₂ : V} (hv1u1 : R.Adj v₁ u₁) (hu2v2 : R.Adj u₂ v₂)
    (hv1u2 : v₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hn12 : ¬ R.Adj v₁ v₂) (hn21 : ¬ R.Adj u₂ u₁)
    (a : V) :
    (switchDigraph R v₁ u₁ u₂ v₂).outDegree a = R.outDegree a := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  by_cases ha1 : a = v₁
  · subst a
    have hset : (Finset.univ.filter fun w : V ↦ (switchDigraph R v₁ u₁ u₂ v₂).Adj v₁ w) =
        insert v₂ ((Finset.univ.filter fun w : V ↦ R.Adj v₁ w).erase u₁) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_erase, switchDigraph_adj]
      constructor
      · rintro (⟨hw, hnu1, _⟩ | rfl | ⟨h12, _⟩)
        · exact .inr ⟨hnu1, hw⟩
        · exact .inl rfl
        · exact absurd h12 hv1u2
      · rintro (rfl | ⟨hne, hw⟩)
        · exact .inr (.inl rfl)
        · exact .inl ⟨hw, hne, fun ⟨h12, _⟩ ↦ hv1u2 h12⟩
    rw [hset]
    exact card_insert_erase_eq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1u1⟩)
      (by simp [hn12])
  · by_cases ha2 : a = u₂
    · subst a
      have hset : (Finset.univ.filter fun w : V ↦ (switchDigraph R v₁ u₁ u₂ v₂).Adj u₂ w) =
          insert u₁ ((Finset.univ.filter fun w : V ↦ R.Adj u₂ w).erase v₂) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, switchDigraph_adj]
        constructor
        · rintro (⟨hw, _, hnv2⟩ | ⟨h21, _⟩ | rfl)
          · exact .inr ⟨hnv2, hw⟩
          · exact absurd h21.symm hv1u2
          · exact .inl rfl
        · rintro (rfl | ⟨hne, hw⟩)
          · exact .inr (.inr rfl)
          · exact .inl ⟨hw, fun ⟨h21, _⟩ ↦ hv1u2 h21.symm, hne⟩
      rw [hset]
      exact card_insert_erase_eq _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2v2⟩)
        (by simp [hn21])
    · congr 1; ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, switchDigraph_adj]
      constructor
      · rintro (⟨hw, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
        exacts [hw, absurd h1 ha1, absurd h2 ha2]
      · intro hw
        exact .inl ⟨hw, fun ⟨h1, _⟩ ↦ ha1 h1, fun ⟨h2, _⟩ ↦ ha2 h2⟩

private lemma switchDigraph_inDegree {V : Type*} [Fintype V] {R : Digraph V}
    {v₁ u₁ u₂ v₂ : V} (hv1u1 : R.Adj v₁ u₁) (hu2v2 : R.Adj u₂ v₂)
    (hv1u2 : v₁ ≠ u₂) (hu1v2 : u₁ ≠ v₂) (hn12 : ¬ R.Adj v₁ v₂) (hn21 : ¬ R.Adj u₂ u₁)
    (b : V) :
    (switchDigraph R v₁ u₁ u₂ v₂).inDegree b = R.inDegree b := by
  rw [← Digraph.outDegree_reverse, ← Digraph.outDegree_reverse, switchDigraph_reverse]
  exact switchDigraph_outDegree (R := R.reverse) hv1u1 hu2v2 hu1v2 hv1u2 hn21 hn12 b

private lemma reflTransGen_of_arrowWalk {V : Type*} {D₁ D₂ : Digraph V} {s t : V}
    (q : TauCeti.ArrowWalk D₁.AdjHom s t)
    (hq : ∀ a ∈ q.arrows, D₂.Adj a.1 a.2.1) :
    Relation.ReflTransGen D₂.Adj s t := by
  induction q with
  | nil => exact .refl
  | @cons x y p e ih =>
    let p' : TauCeti.ArrowWalk D₁.AdjHom s x := p
    let e' : D₁.AdjHom x y := e
    have h₁ : ∀ a ∈ p'.arrows, D₂.Adj a.1 a.2.1 := fun a ha ↦
      hq a (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_left _ ha)
    have h₂ : D₂.Adj x y := hq ⟨x, y, e'⟩
      (by rw [TauCeti.ArrowWalk.arrows_cons]; exact List.mem_append_right _ (by simp [e']))
    exact (ih h₁).tail h₂

private lemma toWCC_fst_eq_of_mem_arrows {V : Type*} {R : Digraph V} {s t : V}
    {q : TauCeti.ArrowWalk R.AdjHom s t} {a : Σ x y, R.AdjHom x y} (ha : a ∈ q.arrows) :
    R.toWCC s = R.toWCC a.1 := by
  rcases a with ⟨x, y, e⟩
  obtain ⟨p₁, _, _⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
  exact Digraph.toWCC_eq_of_reflTransGen (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨p₁⟩)

private lemma toWCC_switchDigraph_of_adj {V : Type*} [Fintype V] {R : Digraph V}
    (hbal : R.IsBalanced) {v₁ u₁ u₂ v₂ x y : V} (hv1u1 : R.Adj v₁ u₁) (hu2v2 : R.Adj u₂ v₂)
    (hdiff₁ : R.toWCC v₁ ≠ R.toWCC u₂) (hxy : R.Adj x y) :
    (switchDigraph R v₁ u₁ u₂ v₂).toWCC x = (switchDigraph R v₁ u₁ u₂ v₂).toWCC y := by
  let R' := switchDigraph R v₁ u₁ u₂ v₂
  by_cases h1 : x = v₁ ∧ y = u₁
  · rcases h1 with ⟨hx, hy⟩
    rw [hx, hy]
    obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hbal.reflTransGen_of_adj hv1u1)
    obtain ⟨q, hq_path, -⟩ := w.exists_isPath_arrows_subset
    have hreach : Relation.ReflTransGen R'.Adj u₁ v₁ := by
      refine reflTransGen_of_arrowWalk q fun a ha ↦ ?_
      have hne_v1 : a.1 ≠ v₁ := hq_path.fst_ne_of_mem_arrows ha
      have hwcc_a : R.toWCC u₁ = R.toWCC a.1 := toWCC_fst_eq_of_mem_arrows ha
      have hne_u2 : a.1 ≠ u₂ := by
        intro heq
        apply hdiff₁
        exact (Digraph.toWCC_eq_of_adj hv1u1).trans (hwcc_a.trans (congrArg R.toWCC heq))
      exact .inl ⟨a.2.2.down, fun h ↦ hne_v1 h.1, fun h ↦ hne_u2 h.1⟩
    exact (Digraph.toWCC_eq_of_reflTransGen hreach).symm
  · by_cases h2 : x = u₂ ∧ y = v₂
    · rcases h2 with ⟨hx, hy⟩
      rw [hx, hy]
      obtain ⟨w⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hbal.reflTransGen_of_adj hu2v2)
      obtain ⟨q, hq_path, -⟩ := w.exists_isPath_arrows_subset
      have hreach : Relation.ReflTransGen R'.Adj v₂ u₂ := by
        refine reflTransGen_of_arrowWalk q fun a ha ↦ ?_
        have hne_u2 : a.1 ≠ u₂ := hq_path.fst_ne_of_mem_arrows ha
        have hwcc_a : R.toWCC v₂ = R.toWCC a.1 := toWCC_fst_eq_of_mem_arrows ha
        have hne_v1 : a.1 ≠ v₁ := by
          intro heq
          apply hdiff₁
          exact (congrArg R.toWCC heq.symm).trans
            (hwcc_a.symm.trans (Digraph.toWCC_eq_of_adj hu2v2).symm)
        exact .inl ⟨a.2.2.down, fun h ↦ hne_v1 h.1, fun h ↦ hne_u2 h.1⟩
      exact (Digraph.toWCC_eq_of_reflTransGen hreach).symm
    · exact Digraph.toWCC_eq_of_adj (.inl ⟨hxy, h1, h2⟩)

private lemma deBruijnAdj_diag_switch {k : ℕ} (hk : 2 ≤ k)
    {v₁ u₁ u₂ v₂ : DeBruijnVertex (Fin 2) k}
    (hv1v2 : (deBruijnDigraph (Fin 2) k).Adj v₁ v₂)
    (hv1u1 : (deBruijnDigraph (Fin 2) k).Adj v₁ u₁)
    (hu2v2 : (deBruijnDigraph (Fin 2) k).Adj u₂ v₂) :
    (deBruijnDigraph (Fin 2) k).Adj u₂ u₁ := by
  have hk1 : 1 ≤ k := by omega
  rw [deBruijnDigraph_adj, deBruijnAdj_iff_drop_eq_take hk1] at hv1v2 hv1u1 hu2v2 ⊢
  exact hu2v2.trans (hv1v2.symm.trans hv1u1)

private theorem exists_circuit_of_balanced_outDegree_pos {k : ℕ} (hk : 2 ≤ k) :
    ∀ (c : ℕ) (R : Digraph (DeBruijnVertex (Fin 2) k)),
      R ≤ deBruijnDigraph (Fin 2) k →
      R.IsBalanced →
      (∀ v, 1 ≤ R.outDegree v) →
      Nat.card R.WCC = c →
      ∃ C : Cycle (DeBruijnVertex (Fin 2) k),
        (deBruijnDigraph (Fin 2) k).IsCircuit C ∧
          C.length = R.arcCount ∧
          Cycle.redCount (by omega : 2 ≤ k + 1) C =
            Digraph.redArcCount (by omega : 2 ≤ k + 1) R ∧
          Cycle.blueCount (by omega : 2 ≤ k + 1) C =
            Digraph.blueArcCount (by omega : 2 ≤ k + 1) R := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro R hR_le hR_bal hR_deg hc
    let hl' : 2 ≤ k + 1 := by omega
    by_cases hconn : ∀ u v : DeBruijnVertex (Fin 2) k, R.toWCC u = R.toWCC v
    · have hR_pos : 0 < R.arcCount := by
        let v₀ : DeBruijnVertex (Fin 2) k :=
          DeBruijnVertex.mk (List.replicate k 0) List.length_replicate
        obtain ⟨w, hw⟩ := Digraph.outDegree_pos_iff.mp (hR_deg v₀)
        exact Digraph.arcCount_pos_iff.mpr ⟨v₀, w, hw⟩
      exact Digraph.exists_circuit_of_isBalanced_of_active_reachable hl' hR_le hR_pos hR_bal
        fun u v _ _ ↦ Digraph.toWCC_eq_iff_reachable.mp (hconn u v)
    · push Not at hconn
      obtain ⟨x₀, y₀, hx0y0⟩ := hconn
      let S : Set (DeBruijnVertex (Fin 2) k) := (R.toWCC x₀).carrier
      have hSne : S.Nonempty := ⟨x₀, rfl⟩
      have hSnu : S ≠ Set.univ := by
        intro huniv
        have hyS : y₀ ∈ S := huniv ▸ Set.mem_univ y₀
        exact hx0y0 hyS.symm
      obtain ⟨v₁, hv1, v₂, hv2, hv1v2⟩ :=
        (_root_.Digraph.isStronglyConnected_iff_quiver.mpr
          (_root_.Digraph.isStronglyConnected_deBruijnDigraph (Fin 2) k)).exists_adj_mem_notMem
          hSne hSnu
      obtain ⟨u₁, hv1u1⟩ := Digraph.outDegree_pos_iff.mp (hR_deg v₁)
      have hu1 : u₁ ∈ S := Digraph.WCC.mem_carrier_of_adj_left hv1 hv1u1
      have hv2_in : 1 ≤ R.inDegree v₂ := by rw [hR_bal.inDegree_eq_outDegree]; exact hR_deg v₂
      obtain ⟨u₂, hu2v2⟩ := Digraph.inDegree_pos_iff.mp hv2_in
      have hu2 : u₂ ∉ S := fun h ↦ hv2 (Digraph.WCC.mem_carrier_of_adj_left h hu2v2)
      have hv1u2 : v₁ ≠ u₂ := fun h ↦ hu2 (h ▸ hv1)
      have hu1v2 : u₁ ≠ v₂ := fun h ↦ hv2 (h ▸ hu1)
      have hn12 : ¬ R.Adj v₁ v₂ := fun h ↦ hv2 (Digraph.WCC.mem_carrier_of_adj_left hv1 h)
      have hn21 : ¬ R.Adj u₂ u₁ := fun h ↦ hu2 (Digraph.WCC.mem_carrier_of_adj_right hu1 h)
      have hdiff12 : R.toWCC v₁ ≠ R.toWCC u₂ := by
        intro heq
        have hv1S : R.toWCC v₁ = R.toWCC x₀ := hv1
        have hu2S : R.toWCC u₂ = R.toWCC x₀ := heq.symm.trans hv1S
        exact hu2 hu2S
      let R' := switchDigraph R v₁ u₁ u₂ v₂
      have hR'_le : R' ≤ deBruijnDigraph (Fin 2) k := by
        intro x y hxy
        rcases hxy with ⟨hRxy, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hR_le hRxy
        · exact hv1v2
        · exact deBruijnAdj_diag_switch hk hv1v2 (hR_le hv1u1) (hR_le hu2v2)
      have hR'_out : ∀ a, R'.outDegree a = R.outDegree a :=
        switchDigraph_outDegree hv1u1 hu2v2 hv1u2 hu1v2 hn12 hn21
      have hR'_in : ∀ b, R'.inDegree b = R.inDegree b :=
        switchDigraph_inDegree hv1u1 hu2v2 hv1u2 hu1v2 hn12 hn21
      have hR'_bal : R'.IsBalanced := fun v ↦ by rw [hR'_in v, hR'_out v, hR_bal v]
      have hR'_deg : ∀ v, 1 ≤ R'.outDegree v := fun v ↦ by rw [hR'_out v]; exact hR_deg v
      have hR'_arc : R'.arcCount = R.arcCount := by
        rw [← Digraph.sum_inDegree_eq_arcCount, ← Digraph.sum_inDegree_eq_arcCount]
        exact Finset.sum_congr rfl fun v _ ↦ hR'_in v
      have hR'_red : Digraph.redArcCount hl' R' = Digraph.redArcCount hl' R := by
        classical
        rw [Digraph.redArcCount_eq_card_filter, Digraph.redArcCount_eq_card_filter,
          card_arcs_lastBit_eq_sum_inDegree hl' R' 0,
          card_arcs_lastBit_eq_sum_inDegree hl' R 0]
        exact Finset.sum_congr rfl fun v _ ↦ hR'_in v
      have hR'_blue : Digraph.blueArcCount hl' R' = Digraph.blueArcCount hl' R := by
        classical
        rw [Digraph.blueArcCount_eq_card_filter, Digraph.blueArcCount_eq_card_filter,
          card_arcs_lastBit_eq_sum_inDegree hl' R' 1,
          card_arcs_lastBit_eq_sum_inDegree hl' R 1]
        exact Finset.sum_congr rfl fun v _ ↦ hR'_in v
      have hstep : ∀ {x y : DeBruijnVertex (Fin 2) k}, R.Adj x y → R'.toWCC x = R'.toWCC y :=
        fun hxy ↦ toWCC_switchDigraph_of_adj hR_bal hv1u1 hu2v2 hdiff12 hxy
      have hφ_well : ∀ {a b : DeBruijnVertex (Fin 2) k},
          R.toSimpleGraphInclusive.Walk a b → R'.toWCC a = R'.toWCC b := by
        intro a b p
        induction p with
        | nil => rfl
        | @cons x y z hadj _ ihw =>
          exact (hadj.2.elim hstep fun h ↦ (hstep h).symm).trans ihw
      let φ : R.WCC → R'.WCC := fun W ↦ W.lift R'.toWCC fun _ _ p _ ↦ hφ_well p
      have hφ_surj : Function.Surjective φ := fun W' ↦ by
        obtain ⟨v, rfl⟩ := R'.toWCC_surjective W'
        exact ⟨R.toWCC v, rfl⟩
      have hφ_not_inj : ¬ Function.Injective φ := by
        intro hinj
        have heq_img : φ (R.toWCC v₁) = φ (R.toWCC v₂) :=
          Digraph.toWCC_eq_of_adj (show R'.Adj v₁ v₂ from .inr (.inl ⟨rfl, rfl⟩))
        have heq_dom : R.toWCC v₁ = R.toWCC v₂ := hinj heq_img
        exact hv2 (heq_dom.symm.trans hv1)
      have hfinR : Finite R.WCC := Finite.of_surjective R.toWCC R.toWCC_surjective
      have hfinR' : Finite R'.WCC := Finite.of_surjective R'.toWCC R'.toWCC_surjective
      let _ : Fintype R.WCC := Fintype.ofFinite R.WCC
      let _ : Fintype R'.WCC := Fintype.ofFinite R'.WCC
      have hlt_card : Nat.card R'.WCC < Nat.card R.WCC := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_lt_of_surjective_not_injective φ hφ_surj hφ_not_inj
      obtain ⟨C, hC_circ, hC_len, hC_red, hC_blue⟩ :=
        ih (Nat.card R'.WCC) (hc ▸ hlt_card) R' hR'_le hR'_bal hR'_deg rfl
      exact ⟨C, hC_circ, hC_len.trans hR'_arc, hC_red.trans hR'_red, hC_blue.trans hR'_blue⟩

end ComponentSwitching

/-! ### Existence of balanced and almost-balanced circuits in binary de Bruijn digraphs -/

section BalancedCircuitsExistence

/-- For every `l ≥ 2` and `0 < n ≤ 2 ^ l`, `deBruijnDigraph (Fin 2) (l - 1)` contains an
almost-balanced directed circuit of length `n`. -/
theorem exists_almostBalancedCircuit {l n : ℕ} (hl : 2 ≤ l) (hn0 : 0 < n) (hn : n ≤ 2 ^ l) :
    ∃ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)),
      Cycle.IsAlmostBalancedCircuit hl C ∧ C.length = n := by
  induction l, hl using Nat.le_induction generalizing n with
  | base => exact exists_almostBalancedCircuit_two hn0 hn
  | succ k hk ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    by_cases hle : n ≤ 2 ^ k
    · obtain ⟨C', hC'_alm, hC'_len⟩ :=
        exists_almostBalancedCycle_of_almostBalancedCircuit hk (ih hn0 hle)
      exact ⟨C', Cycle.IsAlmostBalancedCycle.isAlmostBalancedCircuit hC'_alm, hC'_len⟩
    · by_cases heq : n = 2 ^ (k + 1)
      · subst heq
        let hl' : 2 ≤ k + 1 := Nat.le_succ_of_le hk
        let D := deBruijnDigraph (Fin 2) k
        have hD_pos : 0 < D.arcCount := by
          change 0 < (deBruijnDigraph (Fin 2) ((k + 1) - 1)).arcCount
          rw [deBruijnGraph_arcCount_eq hl']
          exact pow_pos (by decide) (k + 1)
        obtain ⟨C, hC_circ, hC_len, hC_red, hC_blue⟩ :=
          Digraph.exists_circuit_of_isBalanced_of_active_reachable hl' le_rfl hD_pos
            (deBruijnGraph_isBalanced hl') fun u v _ _ ↦
              (_root_.Digraph.isStronglyConnected_iff_quiver.mpr
                (_root_.Digraph.isStronglyConnected_deBruijnDigraph (Fin 2) k)).preconnected u v
        have hD_col := (Digraph.isColorBalancedSubgraph_iff hl').mp
          (deBruijnGraph_isColorBalancedSubgraph hl')
        have hC_bal : Cycle.IsAlmostBalancedCircuit hl' C := by
          rw [Cycle.isAlmostBalancedCircuit_iff]
          exact ⟨hC_circ, by rw [hC_red, hC_blue, hD_col.2]; simp⟩
        exact ⟨C, hC_bal, hC_len.trans (deBruijnGraph_arcCount_eq hl')⟩
      · have hm0 : 0 < 2 ^ (k + 1) - n := by omega
        have hmn : 2 ^ (k + 1) - n ≤ 2 ^ k := by omega
        obtain ⟨H, hH_alm, hH_len⟩ :=
          exists_almostBalancedCycle_of_almostBalancedCircuit hk (ih hm0 hmn)
        let hl' : 2 ≤ k + 1 := Nat.le_succ_of_le hk
        rw [Cycle.isAlmostBalancedCycle_iff] at hH_alm
        rcases hH_alm with ⟨hH_simp, hH_col⟩
        let Hdg := Digraph.ofCyclePairs H
        let D := deBruijnDigraph (Fin 2) k
        let R₀ := D \ Hdg
        have hHdg_le : Hdg ≤ D := Digraph.ofCyclePairs_le_of_chain hH_simp.chain
        have hH_nd : H.pairs.Nodup := hH_simp.isCircuit.nodup_pairs
        have hR₀_deg : ∀ v, 1 ≤ R₀.outDegree v := fun v ↦ by
          have hsum : R₀.outDegree v + Hdg.outDegree v = D.outDegree v :=
            outDegree_sdiff_add hHdg_le v
          have hD2 : D.outDegree v = 2 := by simpa [D] using deBruijnGraph_outDegree_eq_two hl' v
          have hH1 : Hdg.outDegree v ≤ 1 := Digraph.outDegree_ofCyclePairs_le_one hH_simp.nodup v
          omega
        have hR₀_bal : R₀.IsBalanced := fun v ↦ by
          have hin : R₀.inDegree v + Hdg.inDegree v = D.inDegree v :=
            inDegree_sdiff_add hHdg_le v
          have hout : R₀.outDegree v + Hdg.outDegree v = D.outDegree v :=
            outDegree_sdiff_add hHdg_le v
          have hDbal : D.inDegree v = D.outDegree v := by
            simpa [D] using deBruijnGraph_isBalanced hl' v
          have hHbal : Hdg.inDegree v = Hdg.outDegree v :=
            Digraph.isBalanced_ofCyclePairs_of_nodup hH_nd v
          omega
        have hR₀_arc : R₀.arcCount = n := by
          have harc : R₀.arcCount + Hdg.arcCount = D.arcCount := arcCount_sdiff_add hHdg_le
          have hDarc : D.arcCount = 2 ^ (k + 1) := by
            simpa [D] using deBruijnGraph_arcCount_eq hl'
          have hHarc : Hdg.arcCount = H.length := Digraph.arcCount_ofCyclePairs_of_nodup hH_nd
          omega
        have hR₀_col :
            Int.natAbs ((Digraph.redArcCount hl' R₀ : ℤ) - (Digraph.blueArcCount hl' R₀ : ℤ)) ≤
              1 := by
          have hred_s : Digraph.redArcCount hl' R₀ + Digraph.redArcCount hl' Hdg =
              Digraph.redArcCount hl' D :=
            redArcCount_sdiff_add hl' hHdg_le
          have hblue_s : Digraph.blueArcCount hl' R₀ + Digraph.blueArcCount hl' Hdg =
              Digraph.blueArcCount hl' D :=
            blueArcCount_sdiff_add hl' hHdg_le
          have hDred : Digraph.redArcCount hl' D = 2 ^ k := deBruijnGraph_redArcCount_eq hl'
          have hDblue : Digraph.blueArcCount hl' D = 2 ^ k := deBruijnGraph_blueArcCount_eq hl'
          have hHred : Digraph.redArcCount hl' Hdg = Cycle.redCount hl' H :=
            Digraph.redArcCount_ofCyclePairs hl' hH_nd
          have hHblue : Digraph.blueArcCount hl' Hdg = Cycle.blueCount hl' H :=
            Digraph.blueArcCount_ofCyclePairs hl' hH_nd
          omega
        obtain ⟨C, hC_circ, hC_len, hC_red, hC_blue⟩ :=
          exists_circuit_of_balanced_outDegree_pos hk (Nat.card R₀.WCC) R₀ sdiff_le hR₀_bal
            hR₀_deg rfl
        exact ⟨C, (Cycle.isAlmostBalancedCircuit_iff hl').mpr
          ⟨hC_circ, by rw [hC_red, hC_blue]; exact hR₀_col⟩, hC_len.trans hR₀_arc⟩

/-- For every `l ≥ 2` and every even positive integer `n ≤ 2 ^ l`,
`deBruijnDigraph (Fin 2) (l - 1)` contains a balanced directed circuit of length `n`. -/
theorem exists_balancedCircuit {l n : ℕ} (hl : 2 ≤ l) (hn0 : 0 < n) (hn : n ≤ 2 ^ l)
    (heven : Even n) :
    ∃ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)),
      Cycle.IsBalancedCircuit hl C ∧ C.length = n := by
  obtain ⟨C, hC_alm, hC_len⟩ := exists_almostBalancedCircuit hl hn0 hn
  exact ⟨C, Cycle.isBalancedCircuit_of_almost_of_even hC_alm (hC_len ▸ heven), hC_len⟩

/-- Sharpness and separation witness for balanced and almost-balanced circuits in binary de Bruijn
digraphs: length-`2` balanced circuits exist for all `l ≥ 2`, `l = 2` separates odd-length
almost-balanced circuits (`n = 3`) from balanced ones, and every directed circuit in
`deBruijnDigraph (Fin 2) (l - 1)` has `0 < C.length ≤ 2 ^ l`. -/
theorem exists_balancedCircuit_sharpness_witness {l : ℕ} (hl : 2 ≤ l) :
    (∃ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)), Cycle.IsBalancedCircuit hl C ∧ C.length = 2) ∧
      (∃ C : Cycle (DeBruijnVertex (Fin 2) 1),
        Cycle.IsAlmostBalancedCircuit (le_refl 2) C ∧ C.length = 3) ∧
      (¬ ∃ C : Cycle (DeBruijnVertex (Fin 2) 1),
        Cycle.IsBalancedCircuit (le_refl 2) C ∧ C.length = 3) ∧
      ∀ C : Cycle (DeBruijnVertex (Fin 2) (l - 1)),
        (deBruijnDigraph (Fin 2) (l - 1)).IsCircuit C → 0 < C.length ∧ C.length ≤ 2 ^ l := by
  have h2_le : 2 ≤ 2 ^ l := by
    have : (2 : ℕ) ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by decide) hl
    omega
  refine ⟨exists_balancedCircuit hl (by decide) h2_le even_two,
    exists_almostBalancedCircuit (le_refl 2) (by decide) (by decide), ?_, ?_⟩
  · rintro ⟨C, hC_bal, hC_len⟩
    have hsum := Cycle.redCount_add_blueCount (le_refl 2) C
    rw [Cycle.isBalancedCircuit_iff] at hC_bal
    omega
  · intro C hC
    refine ⟨?_, ?_⟩
    · by_contra hzero
      have hlen0 : C.length = 0 := by omega
      have hnil : C = Cycle.nil := Quotient.inductionOn' C
        (fun w hw ↦ by simpa [Cycle.mk''_eq_coe, Cycle.coe_eq_nil] using hw) hlen0
      exact hC.ne_nil hnil
    · have hle : Digraph.ofCyclePairs C ≤ deBruijnDigraph (Fin 2) (l - 1) :=
        Digraph.ofCyclePairs_le_of_chain hC.chain
      have harc : C.length = (Digraph.ofCyclePairs C).arcCount :=
        (Digraph.arcCount_ofCyclePairs_of_nodup hC.nodup_pairs).symm
      rw [harc, ← deBruijnGraph_arcCount_eq hl]
      exact Digraph.arcCount_mono hle

end BalancedCircuitsExistence

end Papers.arxiv_2201_11863
