module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v2),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_02664.InducedHypergraph
public import Papers.arxiv_2207_02664.NodalDomains

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spanning Hyperforests, Support Strong Subhypergraph, and Lemma 3.5

This module formalizes tree-likeness of vertices in Berge-acyclic hypergraphs with `2 ≤ |e|`,
greedy spanning hyperforest existence for `2`-uniform signed hypergraphs, the support strong
subhypergraph `supportStrongSubhypergraph`, agreement of `strongCyclomaticNum` with its cyclomatic
number, and `2`-uniform Lemma 3.5 (`S(f) = |V| - z - ∑_{e ∈ T_S} (|e| - 1)`) together with a
rank-`3` counterexample on `singleThreeEdgePos` (Zhang–Hou, `arXiv:2207.02664v2`).

## Main declarations

- `SignedHypergraph.isTreeLikeVertex_of_isAcyclic`: every vertex of a Berge-acyclic signed
  hypergraph with `2 ≤ |e|` is tree-like.
- `SignedHypergraph.vertReachable_iff_of_edges_subset_of_componentCount_eq`: spanning subhypergraph
  reachability equivalence.
- `SignedHypergraph.exists_spanningHyperforest_of_twoUniform`: existence of a spanning hyperforest
  preserving component count and reachability for `2`-uniform signed hypergraphs.
- `SignedHypergraph.supportStrongSubhypergraph`,
  `SignedHypergraph.strongCyclomaticNum_eq_supportStrongSubhypergraph_cyclomaticNum`,
  `SignedHypergraph.twoUniform_supportStrongSubhypergraph_componentCount_eq`,
  `SignedHypergraph.twoUniform_strongDomainCount_eq_sub_sum_card_sub_one`,
  `SignedHypergraph.twoUniform_strongDomainCount_eq_card_sub_zeros_sub_sum`,
  `SignedHypergraph.strongDomainCount_lemma35_rank3_counterexample`: `2`-uniform Lemma 3.5 and
  rank-`3` counterexample.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v2`):
  - Observation (`111.tex:640`): `SignedHypergraph.isTreeLikeVertex_of_isAcyclic`.
  - Lemma 3.5: `SignedHypergraph.supportStrongSubhypergraph`,
    `SignedHypergraph.twoUniform_strongDomainCount_eq_card_sub_zeros_sub_sum`,
    `SignedHypergraph.strongDomainCount_lemma35_rank3_counterexample`.
-/

public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset

namespace SignedHypergraph

section Helpers

private lemma image_val_subtype_eq {V : Type*} [DecidableEq V] {p : V → Prop}
    [DecidablePred p] {e : Finset V} (hp : ∀ x ∈ e, p x) :
    (e.subtype p).image Subtype.val = e := by
  ext z
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hp z hz, hz⟩⟩

private lemma subtype_image_val_eq {V : Type*} [DecidableEq V] {p : V → Prop}
    [DecidablePred p] (e' : Finset {v : V // p v}) :
    (e'.image Subtype.val).subtype p = e' := by
  ext ⟨x, hx⟩; simp [hx]

private lemma componentCount_eq_of_vertReachable_iff {V : Type*} {H₁ H₂ : Hypergraph V}
    (hV : H₁.vertexSet = H₂.vertexSet)
    (hreach : ∀ u v : V, H₁.VertReachable u v ↔ H₂.VertReachable u v) :
    H₁.componentCount = H₂.componentCount := by
  have hcomps : H₁.components = H₂.components := by
    ext C; simp only [Hypergraph.mem_components_iff, hV]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hc : H₁.componentOf u = H₂.componentOf u := by
      ext w; simp only [Hypergraph.mem_componentOf_iff]; exact hreach u w
    rw [hc]
  rw [Hypergraph.componentCount_def, Hypergraph.componentCount_def, hcomps]

end Helpers

/-! ### 1. Tree-Like Vertices in Acyclic Hypergraphs -/

section TreeLikeAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every vertex of a finite Berge-acyclic signed hypergraph whose hyperedges have size `≥ 2`
is tree-like (`111.tex:640`). -/
theorem isTreeLikeVertex_of_isAcyclic (Γ : SignedHypergraph V)
    (hcard : ∀ e ∈ Γ.edges, 2 ≤ e.card) (hacyc : Γ.toHypergraph.IsAcyclic) (x : V) :
    Γ.IsTreeLikeVertex x := by
  rw [Γ.isTreeLikeVertex_iff x]
  refine ⟨fun e he hxe ↦
      Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxe]; have := hcard e he; omega),
    fun e₁ he₁ e₂ he₂ hx₁ hx₂ hne u hu v hv hr ↦ ?_⟩
  have hux : u ≠ x := (Finset.mem_erase.mp hu).1
  have hue₁ : u ∈ e₁ := (Finset.mem_erase.mp hu).2
  have hvx : v ≠ x := (Finset.mem_erase.mp hv).1
  have hve₂ : v ∈ e₂ := (Finset.mem_erase.mp hv).2
  have huv : u ≠ v := fun hEq ↦ by
    subst hEq
    exact hux (hacyc.isLinear.inter_subsingleton ((Γ.coe_mem_toHypergraph_edgeSet_iff e₁).mpr he₁)
      ((Γ.coe_mem_toHypergraph_edgeSet_iff e₂).mpr he₂) (fun h ↦ hne (Finset.coe_injective h))
      ⟨hue₁, hve₂⟩ ⟨hx₁, hx₂⟩)
  let q : Γ.toHypergraph.Walk u v :=
    Hypergraph.Walk.cons (e₁ : Set V) ((Γ.coe_mem_toHypergraph_edgeSet_iff e₁).mpr he₁)
      hue₁ hx₁ hux (Hypergraph.Walk.single (e₂ : Set V)
        ((Γ.coe_mem_toHypergraph_edgeSet_iff e₂).mpr he₂) hx₂ hve₂ hvx.symm)
  have hq_path : q.IsPath := by
    rw [Hypergraph.Walk.isPath_iff]
    refine ⟨by simp [q, Hypergraph.Walk.vertices_cons, Hypergraph.Walk.vertices_single,
        hux, huv, hvx.symm], ?_⟩
    dsimp only [q]
    rw [Hypergraph.Walk.edges_cons, Hypergraph.Walk.edges_single, List.nodup_cons,
      List.mem_singleton]
    exact ⟨fun h ↦ hne (Finset.coe_injective h), List.nodup_singleton _⟩
  have hp₀ : ∃ w : Γ.toHypergraph.Walk u v, x ∉ w.vertices := by
    suffices key : ∀ {a b : V},
        Relation.ReflTransGen (Γ.induceHypergraph (Finset.univ.erase x)).Adj a b →
        a ≠ x → ∃ w : Γ.toHypergraph.Walk a b, x ∉ w.vertices from key hr.2.2 hux
    intro a b hrel
    induction hrel with
    | refl =>
      intro hax
      have haV : a ∈ Γ.toHypergraph.vertexSet := by simp [toHypergraph_vertexSet]
      exact ⟨Hypergraph.Walk.nil haV, by
        rw [Hypergraph.Walk.vertices_nil, List.mem_singleton]; exact hax.symm⟩
    | @tail b c _ hadj ih =>
      intro hax; obtain ⟨w, hwx⟩ := ih hax
      obtain ⟨_, ⟨e', he', rfl⟩, hb, hc⟩ := hadj
      rw [induceEdges_def, Finset.mem_filter, Finset.mem_image] at he'
      obtain ⟨⟨e, he, rfl⟩, -⟩ := he'
      simp only [Finset.mem_coe, Finset.mem_inter, Finset.mem_erase, Finset.mem_univ,
        and_true] at hb hc
      by_cases hbc : b = c
      · subst hbc; exact ⟨w, hwx⟩
      · refine ⟨w.append (Hypergraph.Walk.single (e : Set V)
          ((Γ.coe_mem_toHypergraph_edgeSet_iff e).mpr he) hb.1 hc.1 hbc), ?_⟩
        rw [Hypergraph.Walk.mem_vertices_append, Hypergraph.Walk.vertices_single]
        rintro (hxw | hxs)
        · exact hwx hxw
        · simp [hb.2.symm, hc.2.symm] at hxs
  obtain ⟨w, hwx⟩ := hp₀
  obtain ⟨p, hp_path, -, -, hp_sub⟩ := w.exists_isPath_le
  exact hwx (hp_sub x ((hacyc.unique_isPath hp_path hq_path) ▸
    (by simp [q, Hypergraph.Walk.vertices_cons, Hypergraph.Walk.vertices_single])))

end TreeLikeAcyclic

/-! ### 2. Spanning Hyperforest Existence for `2`-Uniform Signed Hypergraphs -/

section SpanningHyperforest

/-- If `T.edges ⊆ Γ.edges` and `T` has the same component count as `Γ`, then `T` and `Γ` have the
exact same vertex reachability relation. -/
theorem vertReachable_iff_of_edges_subset_of_componentCount_eq {V : Type*} [Finite V]
    {T Γ : SignedHypergraph V} (hsub : T.edges ⊆ Γ.edges)
    (hcc : T.componentCount = Γ.componentCount) (u v : V) :
    T.toHypergraph.VertReachable u v ↔ Γ.toHypergraph.VertReachable u v := by
  classical
  have hmono : ∀ {a b : V},
      T.toHypergraph.VertReachable a b → Γ.toHypergraph.VertReachable a b :=
    fun h ↦ h.mono_edgeSet (by simp [toHypergraph_vertexSet]) fun _ hs ↦ by
      obtain ⟨e, he, rfl⟩ := hs; exact ⟨e, hsub he, rfl⟩
  refine ⟨hmono, fun hΓ ↦ ?_⟩
  let g : Set V → Set V := fun C ↦
    if hC : C ∈ T.toHypergraph.components then
      Γ.toHypergraph.componentOf (T.toHypergraph.nonempty_of_mem_components hC).choose
    else ∅
  have hg_eq : ∀ x : V,
      g (T.toHypergraph.componentOf x) = Γ.toHypergraph.componentOf x := fun x ↦ by
    have hCx : T.toHypergraph.componentOf x ∈ T.toHypergraph.components :=
      T.toHypergraph.componentOf_mem_components (by simp [toHypergraph_vertexSet])
    simp only [g, hCx, ↓reduceDIte]
    exact (Γ.toHypergraph.componentOf_eq_componentOf_iff (by simp [toHypergraph_vertexSet])).mpr
      (hmono (Hypergraph.mem_componentOf_iff.mp
        (T.toHypergraph.nonempty_of_mem_components hCx).choose_spec)).symm
  have hg_img : g '' T.toHypergraph.components = Γ.toHypergraph.components := by
    ext D; simp only [Set.mem_image, Hypergraph.mem_components_iff, toHypergraph_vertexSet,
      Set.mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨x, rfl⟩, hD⟩ ↦ ⟨x, by rw [← hD, hg_eq x]⟩,
      fun ⟨x, hD⟩ ↦ ⟨T.toHypergraph.componentOf x, ⟨x, rfl⟩, by rw [hg_eq x, hD]⟩⟩
  have hg_inj : Set.InjOn g T.toHypergraph.components := Set.injOn_of_ncard_image_eq
    (by simpa [hg_img, componentCount_def, Hypergraph.componentCount_def] using hcc.symm)
    (Hypergraph.finite_components (by simp [toHypergraph_vertexSet]))
  have hT_eq : T.toHypergraph.componentOf u = T.toHypergraph.componentOf v :=
    hg_inj (T.toHypergraph.componentOf_mem_components (by simp [toHypergraph_vertexSet]))
      (T.toHypergraph.componentOf_mem_components (by simp [toHypergraph_vertexSet]))
      (by rw [hg_eq u, hg_eq v]; exact
        (Γ.toHypergraph.componentOf_eq_componentOf_iff (by simp [toHypergraph_vertexSet])).mpr hΓ)
  exact (T.toHypergraph.componentOf_eq_componentOf_iff (by simp [toHypergraph_vertexSet])).mp hT_eq

private lemma spanningSub_reach_insert_of_endpoints {V : Type*} [DecidableEq V] (H : Hypergraph V)
    (hV : H.vertexSet = Set.univ) {E₀ F' : Finset (Finset V)} {a b : V}
    (hE₀ : ∀ f ∈ E₀, (f : Set V) ∈ H.edgeSet) (hF'_sub : F' ⊆ insert ({a, b} : Finset V) E₀)
    (hF'_mono : ∀ {u v : V},
      (H.spanningSub ((↑) '' (E₀ : Set (Finset V)))).VertReachable u v →
      (H.spanningSub ((↑) '' (F' : Set (Finset V)))).VertReachable u v)
    (hab_reach : (H.spanningSub ((↑) '' (F' : Set (Finset V)))).VertReachable a b) (u v : V) :
    (H.spanningSub ((↑) '' (F' : Set (Finset V)))).VertReachable u v ↔
      (H.spanningSub ((↑) '' ((insert ({a, b} : Finset V) E₀ : Finset (Finset V)) :
        Set (Finset V)))).VertReachable u v := by
  refine ⟨fun h ↦ h.mono_edgeSet (by simp) fun _ hs ↦ by
      rw [Hypergraph.mem_spanningSub_edgeSet_iff] at hs ⊢
      obtain ⟨⟨f, hf, rfl⟩, hfH⟩ := hs; exact ⟨⟨f, hF'_sub hf, rfl⟩, hfH⟩, ?_⟩
  rintro ⟨huV, -, hrel⟩
  induction hrel with
  | refl => exact Hypergraph.VertReachable.refl (by simpa using huV)
  | @tail c d _ hadj ih =>
    obtain ⟨s, hs, hcs, hds⟩ := hadj
    rw [Hypergraph.mem_spanningSub_edgeSet_iff] at hs
    obtain ⟨f, hf, rfl⟩ := hs.1; rw [Finset.mem_coe, Finset.mem_insert] at hf
    have hcd : (H.spanningSub ((↑) '' (F' : Set (Finset V)))).VertReachable c d := by
      rcases hf with rfl | hfE₀
      · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hcs hds
        rcases hcs with rfl | rfl <;> rcases hds with rfl | rfl
        · exact Hypergraph.VertReachable.refl (by simp [hV])
        · exact hab_reach
        · exact hab_reach.symm
        · exact Hypergraph.VertReachable.refl (by simp [hV])
      · have hfe : (f : Set V) ∈ (H.spanningSub ((↑) '' (E₀ : Set (Finset V)))).edgeSet :=
          Hypergraph.mem_spanningSub_edgeSet_iff.mpr ⟨Set.mem_image_of_mem _ hfE₀, hE₀ f hfE₀⟩
        exact hF'_mono (Hypergraph.VertReachable.of_mem_edgeSet hfe hcs hds)
    exact ih.trans hcd

private lemma greedy_spanning_forest_aux {V : Type*} [Fintype V] (H : Hypergraph V)
    (hV : H.vertexSet = Set.univ) (hE : ∀ s ∈ H.edgeSet, s.Finite ∧ s.ncard = 2) :
    ∀ E₀ : Finset (Finset V), (∀ e ∈ E₀, (e : Set V) ∈ H.edgeSet) →
      ∃ F : Finset (Finset V), F ⊆ E₀ ∧
        ((F.card : ℤ) - (Fintype.card V : ℤ) +
          ((H.spanningSub ((↑) '' (F : Set (Finset V)))).componentCount : ℤ) = 0) ∧
        ∀ u v : V,
          (H.spanningSub ((↑) '' (F : Set (Finset V)))).VertReachable u v ↔
          (H.spanningSub ((↑) '' (E₀ : Set (Finset V)))).VertReachable u v := by
  classical
  intro E₀
  induction E₀ using Finset.induction_on with
  | empty =>
    intro _; refine ⟨∅, Finset.Subset.refl _, ?_, fun _ _ ↦ Iff.rfl⟩
    simp only [Finset.coe_empty, Set.image_empty, Finset.card_empty, CharP.cast_eq_zero, zero_sub]
    rw [H.componentCount_spanningSub_empty, Hypergraph.order_def, hV, Set.ncard_univ,
      Nat.card_eq_fintype_card]; ring
  | @insert e E₀ he_not ih =>
    intro hsub
    have hE₀ : ∀ f ∈ E₀, (f : Set V) ∈ H.edgeSet := fun f hf ↦ hsub f (Finset.mem_insert_of_mem hf)
    obtain ⟨F, hFE₀, hF_cyc, hF_reach⟩ := ih hE₀
    have heH : (e : Set V) ∈ H.edgeSet := hsub e (Finset.mem_insert_self _ _)
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (by simpa using (hE (e : Set V) heH).2)
    let SF : Set (Set V) := (↑) '' (F : Set (Finset V))
    have hmono : ∀ {S₁ S₂ : Set (Set V)}, S₁ ⊆ S₂ → ∀ {u v : V},
        (H.spanningSub S₁).VertReachable u v → (H.spanningSub S₂).VertReachable u v :=
      fun hS _ _ hr ↦ hr.mono_edgeSet (by simp) fun _ hs ↦ by
        rw [Hypergraph.mem_spanningSub_edgeSet_iff] at hs ⊢; exact ⟨hS hs.1, hs.2⟩
    by_cases hab_reach : (H.spanningSub SF).VertReachable a b
    · exact ⟨F, hFE₀.trans (Finset.subset_insert _ _), hF_cyc,
        spanningSub_reach_insert_of_endpoints H hV hE₀ (hFE₀.trans (Finset.subset_insert _ _))
          (fun h ↦ (hF_reach _ _).mpr h) hab_reach⟩
    · let F' := insert {a, b} F
      let SF' : Set (Set V) := (↑) '' (F' : Set (Finset V))
      have hSF'_eq : SF' = SF ∪ {(({a, b} : Finset V) : Set V)} := by
        ext s; simp only [SF', SF, F', Set.mem_union, Set.mem_image, Finset.mem_coe,
          Finset.mem_insert, Set.mem_singleton_iff]
        exact ⟨fun ⟨f, hf, h⟩ ↦ hf.elim (fun h1 ↦ Or.inr (h ▸ congrArg _ h1))
            (fun h2 ↦ Or.inl ⟨f, h2, h⟩),
          fun h ↦ h.elim (fun ⟨f, hf, h⟩ ↦ ⟨f, Or.inr hf, h⟩)
            (fun h ↦ ⟨{a, b}, Or.inl rfl, h.symm⟩)⟩
      have hmerge := H.componentCount_spanningSub_union_singleton_add_ncard
        (by rw [hV]; exact Set.finite_univ) SF heH (by simp)
      have himg : {C ∈ (H.spanningSub SF).components |
          (C ∩ (({a, b} : Finset V) : Set V)).Nonempty} =
          {(H.spanningSub SF).componentOf a, (H.spanningSub SF).componentOf b} := by
        ext C
        simp only [Set.mem_ofPred_eq, Hypergraph.mem_components_iff,
          Hypergraph.spanningSub_vertexSet, hV, Set.mem_univ, true_and, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨w, rfl⟩, z, hzC, hze⟩
          rw [((H.spanningSub SF).componentOf_eq_componentOf_iff (by simp [hV])).mpr
            (Hypergraph.mem_componentOf_iff.mp hzC)]
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hze
          exact hze.elim (fun h ↦ Or.inl (h ▸ rfl)) (fun h ↦ Or.inr (h ▸ rfl))
        · rintro (rfl | rfl)
          · exact ⟨⟨a, rfl⟩, a, (H.spanningSub SF).mem_componentOf_self (by simp [hV]), by simp⟩
          · exact ⟨⟨b, rfl⟩, b, (H.spanningSub SF).mem_componentOf_self (by simp [hV]), by simp⟩
      have hcomp_ne : (H.spanningSub SF).componentOf a ≠ (H.spanningSub SF).componentOf b :=
        fun hEq ↦ hab_reach (((H.spanningSub SF).componentOf_eq_componentOf_iff
          (by simp [hV])).mp hEq)
      rw [himg, Set.ncard_pair hcomp_ne, ← hSF'_eq] at hmerge
      dsimp only [SF] at hmerge
      have he_not_F : ({a, b} : Finset V) ∉ F := fun h ↦ he_not (hFE₀ h)
      have hmem_ab : (({a, b} : Finset V) : Set V) ∈ (H.spanningSub SF').edgeSet :=
        Hypergraph.mem_spanningSub_edgeSet_iff.mpr
          ⟨Set.mem_image_of_mem _ (Finset.mem_insert_self _ _), heH⟩
      refine ⟨F', Finset.insert_subset_insert _ hFE₀, ?_,
        spanningSub_reach_insert_of_endpoints H hV hE₀ (Finset.insert_subset_insert _ hFE₀)
          (fun h ↦ hmono (Set.image_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
            ((hF_reach _ _).mpr h))
          (Hypergraph.VertReachable.of_mem_edgeSet hmem_ab (by simp) (by simp))⟩
      change (F'.card : ℤ) - (Fintype.card V : ℤ) + ((H.spanningSub SF').componentCount : ℤ) = 0
      rw [Finset.card_insert_of_notMem he_not_F, Nat.cast_add, Nat.cast_one]; omega

/-- **Spanning hyperforest existence (`2`-uniform)**: every finite `2`-uniform signed hypergraph
`Γ` admits a sub-edge-set signed hypergraph `T` (`T.edges ⊆ Γ.edges`) agreeing with `Γ` on
`T.edges`'s incidence signs and satisfying `T.componentCount = Γ.componentCount`,
`T.toHypergraph.IsAcyclic`, `T.cyclomaticNum = 0`, and identical vertex reachability. -/
theorem exists_spanningHyperforest_of_twoUniform {V : Type*} [Fintype V] (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) :
    ∃ T : SignedHypergraph V,
      T.edges ⊆ Γ.edges ∧
      (∀ e ∈ T.edges, ∀ v : V, T.incidenceSign v e = Γ.incidenceSign v e) ∧
      T.componentCount = Γ.componentCount ∧
      T.toHypergraph.IsAcyclic ∧
      T.cyclomaticNum = 0 ∧
      (∀ u v : V, T.toHypergraph.VertReachable u v ↔ Γ.toHypergraph.VertReachable u v) := by
  classical
  have hE : ∀ s ∈ Γ.toHypergraph.edgeSet, s.Finite ∧ s.ncard = 2 := by
    rintro _ ⟨e, he, rfl⟩; exact ⟨Finset.finite_toSet e, by simpa using h2 e he⟩
  obtain ⟨F, hF_sub, hF_cyc, hF_reach⟩ := greedy_spanning_forest_aux Γ.toHypergraph
    (by simp [toHypergraph_vertexSet]) hE Γ.edges
    (fun e he ↦ (Γ.coe_mem_toHypergraph_edgeSet_iff e).mpr he)
  let T := Γ.restrictEdges F
  have hT_edges : T.edges = F := by
    ext e; simp only [T, mem_restrictEdges_edges_iff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hF_sub h, h⟩⟩
  have hT_toH : T.toHypergraph = Γ.toHypergraph.spanningSub ((↑) '' (F : Set (Finset V))) := by
    ext x
    · simp [toHypergraph_vertexSet]
    · simp only [toHypergraph_def, hT_edges, Set.mem_ofPred_eq,
        Hypergraph.mem_spanningSub_edgeSet_iff, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨e, he, h⟩ ↦ ⟨⟨e, he, h⟩, ⟨e, hF_sub he, h⟩⟩, fun ⟨h, _⟩ ↦ h⟩
  have hΓ_toH : Γ.toHypergraph =
      Γ.toHypergraph.spanningSub ((↑) '' (Γ.edges : Set (Finset V))) := by
    ext x
    · simp [toHypergraph_vertexSet]
    · simp only [toHypergraph_def, Set.mem_ofPred_eq, Hypergraph.mem_spanningSub_edgeSet_iff,
        Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨e, he, h⟩ ↦ ⟨⟨e, he, h⟩, ⟨e, he, h⟩⟩, fun ⟨h, _⟩ ↦ h⟩
  have hT_reach : ∀ u v : V,
      T.toHypergraph.VertReachable u v ↔ Γ.toHypergraph.VertReachable u v := fun u v ↦ by
    rw [hT_toH]; (conv_rhs => rw [hΓ_toH]); exact hF_reach u v
  have hT_cc : T.componentCount = Γ.componentCount := by
    rw [componentCount_def, componentCount_def]
    exact componentCount_eq_of_vertReachable_iff (by simp [toHypergraph_vertexSet]) hT_reach
  have hT_sum : ∑ e ∈ T.edges, ((e.card : ℤ) - 1) = (F.card : ℤ) := by
    rw [hT_edges]
    have hc : ∀ e ∈ F, ((e.card : ℤ) - 1) = 1 := fun e he ↦ by rw [h2 e (hF_sub he)]; norm_num
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hT_cyc : T.cyclomaticNum = 0 := by
    rw [cyclomaticNum_def, hT_sum, componentCount_def, hT_toH]; exact hF_cyc
  have hT_ne : ∀ e ∈ T.edges, e.Nonempty := fun e he ↦ by
    rw [← Finset.card_pos, h2 e (hF_sub (hT_edges ▸ he))]; decide
  exact ⟨T, hT_edges ▸ hF_sub, fun e he v ↦ Γ.restrictEdges_incidenceSign_of_mem F he v,
    hT_cc, (T.isAcyclic_iff_cyclomaticNum_eq_zero hT_ne).mpr hT_cyc, hT_cyc, hT_reach⟩

end SpanningHyperforest

/-! ### 3. Support Strong Subhypergraph, Lemma 3.5, and Rank-3 Counterexample -/

section Lemma35

private lemma card_eq_support_add_zero {V : Type*} [Fintype V] (f : V → ℝ) :
    Fintype.card V = Fintype.card {v : V // f v ≠ 0} + Fintype.card {v : V // f v = 0} := by
  classical
  let eV : V ≃ {v : V // f v ≠ 0} ⊕ {v : V // f v = 0} :=
    { toFun := fun v ↦ if hv : f v = 0 then Sum.inr ⟨v, hv⟩ else Sum.inl ⟨v, hv⟩
      invFun := fun x ↦ x.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : f v = 0 <;> simp [hv]
      right_inv := by rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> simp [hv] }
  rw [Fintype.card_congr eV, Fintype.card_sum]

variable {V : Type*} [DecidableEq V]

/-- The strong subhypergraph `S = (Ω, E(S))` on the nonzero support `Ω = {v : V // f v ≠ 0}`
(`111.tex:799-801`). -/
noncomputable def supportStrongSubhypergraph (Γ : SignedHypergraph V) (f : V → ℝ) :
    SignedHypergraph {v : V // f v ≠ 0} := by
  classical
  let E₁ := ((Γ.strongSubhypergraph f).edges.filter (fun e ↦ ∀ v ∈ e, f v ≠ 0)).image
    (Finset.subtype (fun v ↦ f v ≠ 0))
  exact
    { edges := E₁
      incidenceSign := fun x e' ↦
        if e' ∈ E₁ ∧ x ∈ e' then Γ.incidenceSign x.1 (e'.image Subtype.val) else 0
      incidenceSign_mem := fun e' he' x hx ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨he', hx⟩).elim)]
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
        rw [Finset.mem_filter, mem_strongSubhypergraph_edges_iff] at he
        rw [image_val_subtype_eq he.2]
        exact Γ.incidenceSign_mem he.1.1 (by simpa [Finset.mem_subtype] using hx)
      incidenceSign_eq_zero_of_notMem := fun _ _ h ↦
        ite_eq_right_iff.mpr (fun h' ↦ (h h').elim) }

lemma supportStrongSubhypergraph_edges_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    (Γ.supportStrongSubhypergraph f).edges =
      ((Γ.strongSubhypergraph f).edges.filter (fun e ↦ ∀ v ∈ e, f v ≠ 0)).image
        (Finset.subtype (fun v ↦ f v ≠ 0)) := by rfl

@[simp]
theorem mem_supportStrongSubhypergraph_edges_iff (Γ : SignedHypergraph V) (f : V → ℝ)
    {e' : Finset {v : V // f v ≠ 0}} :
    e' ∈ (Γ.supportStrongSubhypergraph f).edges ↔
      e'.image Subtype.val ∈ (Γ.strongSubhypergraph f).edges := by
  classical
  rw [supportStrongSubhypergraph_edges_def, Finset.mem_image]
  exact ⟨fun ⟨_, he, h⟩ ↦ by
      rw [Finset.mem_filter] at he; rw [← h, image_val_subtype_eq he.2]; exact he.1,
    fun he ↦ ⟨e'.image Subtype.val, Finset.mem_filter.mpr ⟨he, fun z hz ↦ by
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz; exact w.2⟩, subtype_image_val_eq e'⟩⟩

theorem supportStrongSubhypergraph_edgeSign_of_mem (Γ : SignedHypergraph V) (f : V → ℝ)
    {e' : Finset {v : V // f v ≠ 0}} (he' : e' ∈ (Γ.supportStrongSubhypergraph f).edges) :
    (Γ.supportStrongSubhypergraph f).edgeSign e' = Γ.edgeSign (e'.image Subtype.val) := by
  classical
  have heΓ := ((mem_strongSubhypergraph_edges_iff Γ f).mp
    ((mem_supportStrongSubhypergraph_edges_iff Γ f).mp he')).1
  rw [edgeSign_def, edgeSign_def, ite_eq_left_iff.mpr (fun h ↦ (h he').elim),
    ite_eq_left_iff.mpr (fun h ↦ (h heΓ).elim),
    Finset.card_image_of_injective _ Subtype.val_injective,
    Finset.prod_image (fun _ _ _ _ h ↦ Subtype.ext h)]
  refine congrArg _ (Finset.prod_congr rfl fun x hx ↦ congrArg Int.cast ?_)
  change (if e' ∈ (Γ.supportStrongSubhypergraph f).edges ∧ x ∈ e' then
    Γ.incidenceSign x.1 (e'.image Subtype.val) else 0) = _
  rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨he', hx⟩).elim)]

/-- The strong cyclomatic number `l_+(H, σ, f)` agrees unconditionally with the cyclomatic number
of `Γ.supportStrongSubhypergraph f`. -/
theorem strongCyclomaticNum_eq_supportStrongSubhypergraph_cyclomaticNum [Fintype V]
    (Γ : SignedHypergraph V) (f : V → ℝ) :
    (Γ.strongCyclomaticNum f : ℤ) = (Γ.supportStrongSubhypergraph f).cyclomaticNum := by
  classical
  have hsum : ∑ e ∈ (Γ.strongSubhypergraph f).edges, ((e.card : ℤ) - 1) =
      ∑ e' ∈ (Γ.supportStrongSubhypergraph f).edges, ((e'.card : ℤ) - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Γ.strongSubhypergraph f).edges
      (fun e ↦ ∀ v ∈ e, f v ≠ 0)]
    have hzero : ∑ e ∈ (Γ.strongSubhypergraph f).edges.filter
        (fun e ↦ ¬ ∀ v ∈ e, f v ≠ 0), ((e.card : ℤ) - 1) = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_filter] at he; obtain ⟨v, hv, hfv⟩ := by simpa using he.2
      have hsing : e.card = 1 := Finset.card_eq_one.mpr
        ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦ by
          by_contra hne
          have hpos := ((mem_strongSubhypergraph_edges_iff Γ f).mp he.1).2 v hv w hw (Ne.symm hne)
          simp [hfv] at hpos⟩⟩
      simp [hsing]
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun e _ ↦ e.subtype (fun v ↦ f v ≠ 0))
      (fun e he ↦ by
        rw [mem_supportStrongSubhypergraph_edges_iff,
          image_val_subtype_eq (Finset.mem_filter.mp he).2]
        exact (Finset.mem_filter.mp he).1)
      (fun e₁ he₁ e₂ he₂ heq ↦ by
        rw [← image_val_subtype_eq (Finset.mem_filter.mp he₁).2,
          ← image_val_subtype_eq (Finset.mem_filter.mp he₂).2, heq])
      (fun e' he' ↦ ⟨e'.image Subtype.val, Finset.mem_filter.mpr
          ⟨(mem_supportStrongSubhypergraph_edges_iff Γ f).mp he', fun z hz ↦ by
            obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hz; exact w.2⟩,
        subtype_image_val_eq e'⟩)
      (fun e he ↦ by
        rw [← Finset.card_image_of_injective _ Subtype.val_injective,
          image_val_subtype_eq (Finset.mem_filter.mp he).2])
  have hreach_nz : ∀ {u v : {v : V // f v ≠ 0}},
      (Γ.supportStrongSubhypergraph f).toHypergraph.VertReachable u v ↔
        (Γ.strongSubhypergraph f).toHypergraph.VertReachable u.1 v.1 := fun {u v} ↦ by
    constructor
    · rintro ⟨-, -, hrel⟩
      refine ⟨by simp [toHypergraph_vertexSet], by simp [toHypergraph_vertexSet], ?_⟩
      induction hrel with
      | refl => exact .refl
      | @tail a b _ hadj ih =>
        obtain ⟨e', he', ha, hb⟩ := (Γ.supportStrongSubhypergraph f).toHypergraph_adj_iff.mp hadj
        exact ih.tail ((Γ.strongSubhypergraph f).toHypergraph_adj_iff.mpr ⟨e'.image Subtype.val,
          (mem_supportStrongSubhypergraph_edges_iff Γ f).mp he',
          Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩)
    · rintro ⟨-, -, hrel⟩
      refine ⟨by simp [toHypergraph_vertexSet], by simp [toHypergraph_vertexSet], ?_⟩
      suffices key : ∀ {a b : V},
          Relation.ReflTransGen (Γ.strongSubhypergraph f).toHypergraph.Adj a b →
          ∀ (ha : f a ≠ 0) (hb : f b ≠ 0),
          Relation.ReflTransGen (Γ.supportStrongSubhypergraph f).toHypergraph.Adj
            ⟨a, ha⟩ ⟨b, hb⟩ from key hrel u.2 v.2
      intro a b hr; induction hr with
      | refl => exact fun _ _ ↦ .refl
      | @tail b c _ hadj ih =>
        intro ha hc
        obtain ⟨e, he, hb_e, hc_e⟩ := (Γ.strongSubhypergraph f).toHypergraph_adj_iff.mp hadj
        by_cases hbc : b = c
        · subst hbc; exact ih ha hc
        · have hb_nz : f b ≠ 0 := fun hb0 ↦ by
            have := ((mem_strongSubhypergraph_edges_iff Γ f).mp he).2 b hb_e c hc_e hbc
            simp [hb0] at this
          have hall : ∀ z ∈ e, f z ≠ 0 := fun z hz ↦ by
            by_cases hzb : z = b
            · exact hzb ▸ hb_nz
            · have := ((mem_strongSubhypergraph_edges_iff Γ f).mp he).2 z hz b hb_e hzb
              exact fun hz0 ↦ by simp [hz0] at this
          have he' : e.subtype (fun z ↦ f z ≠ 0) ∈ (Γ.supportStrongSubhypergraph f).edges := by
            rw [mem_supportStrongSubhypergraph_edges_iff, image_val_subtype_eq hall]; exact he
          exact (ih ha hb_nz).tail ((Γ.supportStrongSubhypergraph f).toHypergraph_adj_iff.mpr
            ⟨e.subtype (fun z ↦ f z ≠ 0), he', Finset.mem_subtype.mpr hb_e,
              Finset.mem_subtype.mpr hc_e⟩)
  have hcomp_zero : ∀ z : V, f z = 0 →
      (Γ.strongSubhypergraph f).toHypergraph.componentOf z = {z} := fun z hz ↦ by
    ext w; simp only [Hypergraph.mem_componentOf_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨_, _, hrel⟩ ↦ ?_,
      fun h ↦ h ▸ Hypergraph.VertReachable.refl (by simp [toHypergraph_vertexSet])⟩
    suffices key : ∀ {a b : V},
        Relation.ReflTransGen (Γ.strongSubhypergraph f).toHypergraph.Adj a b →
        a = z → b = z from key hrel rfl
    intro a b hr; induction hr with
    | refl => exact id
    | @tail b c _ hadj ih =>
      intro haz; have hbz := ih haz; subst hbz
      obtain ⟨e, he, hb_e, hc_e⟩ := (Γ.strongSubhypergraph f).toHypergraph_adj_iff.mp hadj
      by_contra hcb
      have := ((mem_strongSubhypergraph_edges_iff Γ f).mp he).2 b hb_e c hc_e (Ne.symm hcb)
      simp [hz] at this
  have hcomp_nz : ∀ (u : V) (hu : f u ≠ 0),
      (Γ.strongSubhypergraph f).toHypergraph.componentOf u =
      Subtype.val '' (Γ.supportStrongSubhypergraph f).toHypergraph.componentOf ⟨u, hu⟩ := by
    intro u hu; ext w
    simp only [Set.mem_image, Hypergraph.mem_componentOf_iff, Subtype.exists]
    refine ⟨fun huw ↦ ?_, fun ⟨v, hv, huv, hvw⟩ ↦ hvw ▸ hreach_nz.mp huv⟩
    by_cases hw : f w = 0
    · have hu_mem : u ∈ (Γ.strongSubhypergraph f).toHypergraph.componentOf w := by
        rw [← ((Γ.strongSubhypergraph f).toHypergraph.componentOf_eq_componentOf_iff
          (by simp [toHypergraph_vertexSet])).mpr huw]
        exact (Γ.strongSubhypergraph f).toHypergraph.mem_componentOf_self
          (by simp [toHypergraph_vertexSet])
      rw [hcomp_zero w hw] at hu_mem
      exact absurd ((Set.mem_singleton_iff.mp hu_mem) ▸ hw) hu
    · exact ⟨w, hw, hreach_nz.mpr huw, rfl⟩
  let Z : Set (Set V) := (fun z : {v : V // f v = 0} ↦ ({z.1} : Set V)) '' Set.univ
  let NZ : Set (Set V) := (fun C : Set {v : V // f v ≠ 0} ↦ Subtype.val '' C) ''
    (Γ.supportStrongSubhypergraph f).toHypergraph.components
  have hparts : (Γ.strongSubhypergraph f).toHypergraph.components = Z ∪ NZ := by
    ext C; simp only [Hypergraph.mem_components_iff, toHypergraph_vertexSet, Set.mem_union,
      Set.mem_image, Set.mem_univ, true_and, Z, NZ]
    constructor
    · rintro ⟨u, rfl⟩
      by_cases hu : f u = 0
      · exact Or.inl ⟨⟨u, hu⟩, (hcomp_zero u hu).symm⟩
      · exact Or.inr ⟨_, ⟨⟨u, hu⟩, rfl⟩, (hcomp_nz u hu).symm⟩
    · rintro (⟨⟨u, hu⟩, rfl⟩ | ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩)
      · exact ⟨u, hcomp_zero u hu⟩
      · exact ⟨u, hcomp_nz u hu⟩
  have hdisj : Disjoint Z NZ := Set.disjoint_left.mpr fun C ⟨⟨z, hz⟩, _, h1⟩ ⟨D, _, h2⟩ ↦ by
    dsimp only at h1 h2
    have hmem : z ∈ Subtype.val '' D := by rw [h2, ← h1]; exact Set.mem_singleton z
    obtain ⟨w, -, hwz⟩ := hmem; exact w.2 (hwz ▸ hz)
  have hZ_card : Z.ncard = Fintype.card {v : V // f v = 0} := by
    rw [Set.ncard_image_of_injective _ fun a b hab ↦ by
        have hmem : a.1 ∈ ({b.1} : Set V) := by
          rw [← hab]; exact Set.mem_singleton a.1
        exact Subtype.ext (Set.mem_singleton_iff.mp hmem),
      Set.ncard_univ, Nat.card_eq_fintype_card]
  have hNZ_card : NZ.ncard = (Γ.supportStrongSubhypergraph f).componentCount := by
    rw [componentCount_def, Hypergraph.componentCount_def, Set.ncard_image_of_injective]
    intro D₁ D₂ h; ext ⟨x, hx⟩
    have himg : ∀ D : Set {v : V // f v ≠ 0}, x ∈ Subtype.val '' D ↔ ⟨x, hx⟩ ∈ D := fun D ↦
      ⟨fun ⟨⟨_, _⟩, hy, hyx⟩ ↦ by subst hyx; exact hy, fun hxD ↦ ⟨_, hxD, rfl⟩⟩
    rw [← himg D₁, ← himg D₂]; exact iff_of_eq (congrArg (x ∈ ·) h)
  have hcc : (Γ.strongSubhypergraph f).componentCount =
      Fintype.card {v : V // f v = 0} + (Γ.supportStrongSubhypergraph f).componentCount := by
    rw [componentCount_def, Hypergraph.componentCount_def, hparts,
      Set.ncard_union_eq hdisj (Set.toFinite Z) (Set.toFinite NZ), hZ_card, hNZ_card]
  rw [strongCyclomaticNum_def, cyclomaticNum_def, cyclomaticNum_def, hsum, hcc,
    card_eq_support_add_zero f]
  omega

theorem twoUniform_supportStrongSubhypergraph_vertReachable_iff (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (f : V → ℝ) (u v : {v : V // f v ≠ 0}) :
    (Γ.supportStrongSubhypergraph f).toHypergraph.VertReachable u v ↔ Γ.SPath f u.1 v.1 := by
  let S := Γ.supportStrongSubhypergraph f
  constructor
  · rintro ⟨-, -, hrel⟩; refine ⟨u.2, v.2, ?_⟩
    induction hrel with
    | refl => exact .refl
    | @tail a b _ hadj ih =>
      obtain ⟨e', he', ha, hb⟩ := S.toHypergraph_adj_iff.mp hadj
      by_cases hab : a = b
      · subst hab; exact ih
      · have he1 := (mem_strongSubhypergraph_edges_iff Γ f).mp
          ((mem_supportStrongSubhypergraph_edges_iff Γ f).mp he')
        exact ih.tail ⟨e'.image Subtype.val, he1.1, Finset.mem_image_of_mem _ ha,
          Finset.mem_image_of_mem _ hb,
          he1.2 a.1 (Finset.mem_image_of_mem _ ha) b.1 (Finset.mem_image_of_mem _ hb)
            (fun h ↦ hab (Subtype.ext h))⟩
  · rintro ⟨_, _, hrel⟩
    refine ⟨by simp [toHypergraph_vertexSet], by simp [toHypergraph_vertexSet], ?_⟩
    suffices key : ∀ {a b : V}, Relation.ReflTransGen (Γ.SAdj f) a b →
        ∀ (ha : f a ≠ 0) (hb : f b ≠ 0),
        Relation.ReflTransGen S.toHypergraph.Adj ⟨a, ha⟩ ⟨b, hb⟩ from key hrel u.2 v.2
    intro a b hr; induction hr with
    | refl => exact fun _ _ ↦ .refl
    | @tail b c _ hadj ih =>
      intro ha hc; by_cases hbc : b = c
      · subst hbc; exact ih ha hc
      · have hb_nz : f b ≠ 0 := SAdj.ne_zero_left hadj
        obtain ⟨e, heΓ, hb_e, hc_e, hpos⟩ := hadj
        have he_pair : e = {b, c} := (Finset.eq_of_subset_of_card_le
          (Finset.insert_subset_iff.mpr ⟨hb_e, Finset.singleton_subset_iff.mpr hc_e⟩)
          (by rw [h2 e heΓ, Finset.card_pair hbc])).symm
        have he_strong : e ∈ (Γ.strongSubhypergraph f).edges := by
          rw [mem_strongSubhypergraph_edges_iff]
          refine ⟨heΓ, fun x hx y hy hxy ↦ ?_⟩
          rw [he_pair] at hx hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact hpos
          · linarith
          · exact absurd rfl hxy
        have hall : ∀ z ∈ e, f z ≠ 0 := fun z hz ↦ by
          rw [he_pair] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          exact hz.elim (fun h ↦ h ▸ hb_nz) (fun h ↦ h ▸ hc)
        have he' : e.subtype (fun z ↦ f z ≠ 0) ∈ S.edges := by
          rw [mem_supportStrongSubhypergraph_edges_iff, image_val_subtype_eq hall]; exact he_strong
        exact (ih ha hb_nz).tail (S.toHypergraph_adj_iff.mpr ⟨e.subtype (fun z ↦ f z ≠ 0), he',
          Finset.mem_subtype.mpr hb_e, Finset.mem_subtype.mpr hc_e⟩)

theorem twoUniform_supportStrongSubhypergraph_componentCount_eq (Γ : SignedHypergraph V)
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) (f : V → ℝ) :
    (Γ.supportStrongSubhypergraph f).componentCount = Γ.strongDomainCount f := by
  let S := Γ.supportStrongSubhypergraph f
  let lift : Set {v : V // f v ≠ 0} → Set V := fun C ↦ Subtype.val '' C
  have himg : lift '' S.toHypergraph.components = Γ.strongDomains f := by
    ext D; simp only [Set.mem_image, Hypergraph.mem_components_iff, toHypergraph_vertexSet,
      mem_strongDomains_iff]
    constructor
    · rintro ⟨_, ⟨u, -, rfl⟩, rfl⟩; refine ⟨u.1, u.2, ?_⟩
      ext w; simp only [mem_strongDomainOf_iff, lift, Set.mem_image,
        Hypergraph.mem_componentOf_iff, Subtype.exists]
      exact ⟨fun hsp ↦ ⟨w, hsp.2.1,
          (Γ.twoUniform_supportStrongSubhypergraph_vertReachable_iff h2 f u ⟨w, hsp.2.1⟩).mpr hsp,
          rfl⟩,
        fun ⟨v, hv, huv, hvw⟩ ↦ hvw ▸
          (Γ.twoUniform_supportStrongSubhypergraph_vertReachable_iff h2 f u ⟨v, hv⟩).mp huv⟩
    · rintro ⟨u, hu, rfl⟩
      refine ⟨S.toHypergraph.componentOf ⟨u, hu⟩, ⟨⟨u, hu⟩, trivial, rfl⟩, ?_⟩
      ext w; simp only [lift, Set.mem_image, Hypergraph.mem_componentOf_iff, mem_strongDomainOf_iff,
        Subtype.exists]
      exact ⟨fun ⟨v, hv, huv, hvw⟩ ↦ hvw ▸
          (Γ.twoUniform_supportStrongSubhypergraph_vertReachable_iff h2 f ⟨u, hu⟩ ⟨v, hv⟩).mp huv,
        fun hsp ↦ ⟨w, hsp.2.1,
          (Γ.twoUniform_supportStrongSubhypergraph_vertReachable_iff h2 f ⟨u, hu⟩
            ⟨w, hsp.2.1⟩).mpr hsp, rfl⟩⟩
  have hinj : Function.Injective lift := fun C₁ C₂ h ↦ by
    ext ⟨x, hx⟩
    have himg_iff : ∀ D : Set {v : V // f v ≠ 0}, x ∈ lift D ↔ ⟨x, hx⟩ ∈ D := fun D ↦
      ⟨fun ⟨⟨_, _⟩, hy, hyx⟩ ↦ by subst hyx; exact hy, fun hxD ↦ ⟨_, hxD, rfl⟩⟩
    rw [← himg_iff C₁, ← himg_iff C₂]; exact iff_of_eq (congrArg (x ∈ ·) h)
  rw [componentCount_def, Hypergraph.componentCount_def, strongDomainCount_def, ← himg,
    Set.ncard_image_of_injective _ hinj]

/-- **Lemma 3.5 (`2`-uniform, support form)**: for any spanning hyperforest `T_S` of
`Γ.supportStrongSubhypergraph f`, `S(f) = |Ω| - ∑_{e ∈ T_S} (|e| - 1)`. -/
theorem twoUniform_strongDomainCount_eq_sub_sum_card_sub_one [Fintype V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) (f : V → ℝ)
    (T_S : SignedHypergraph {v : V // f v ≠ 0})
    (hsub : T_S.edges ⊆ (Γ.supportStrongSubhypergraph f).edges)
    (hcc : T_S.componentCount = (Γ.supportStrongSubhypergraph f).componentCount)
    (hacyc : T_S.toHypergraph.IsAcyclic) :
    (Γ.strongDomainCount f : ℤ) =
      (Fintype.card {v : V // f v ≠ 0} : ℤ) - ∑ e ∈ T_S.edges, ((e.card : ℤ) - 1) := by
  have hne : ∀ e ∈ T_S.edges, e.Nonempty := fun e he ↦ by
    have heΓ := ((mem_strongSubhypergraph_edges_iff Γ f).mp
      ((mem_supportStrongSubhypergraph_edges_iff Γ f).mp (hsub he))).1
    rw [← Finset.card_pos, ← Finset.card_image_of_injective _ Subtype.val_injective, h2 _ heΓ]
    decide
  have hcyc : T_S.cyclomaticNum = 0 := (T_S.isAcyclic_iff_cyclomaticNum_eq_zero hne).mp hacyc
  rw [cyclomaticNum_def, hcc,
    Γ.twoUniform_supportStrongSubhypergraph_componentCount_eq h2 f] at hcyc
  omega

/-- **Lemma 3.5 (`2`-uniform, full-vertex form)**: for any spanning hyperforest `T_S` of
`Γ.supportStrongSubhypergraph f`, `S(f) = |V| - z - ∑_{e ∈ T_S} (|e| - 1)`. -/
theorem twoUniform_strongDomainCount_eq_card_sub_zeros_sub_sum [Fintype V]
    (Γ : SignedHypergraph V) (h2 : ∀ e ∈ Γ.edges, e.card = 2) (f : V → ℝ)
    (T_S : SignedHypergraph {v : V // f v ≠ 0})
    (hsub : T_S.edges ⊆ (Γ.supportStrongSubhypergraph f).edges)
    (hcc : T_S.componentCount = (Γ.supportStrongSubhypergraph f).componentCount)
    (hacyc : T_S.toHypergraph.IsAcyclic) :
    (Γ.strongDomainCount f : ℤ) =
      (Fintype.card V : ℤ) - (Fintype.card {v : V // f v = 0} : ℤ) -
        ∑ e ∈ T_S.edges, ((e.card : ℤ) - 1) := by
  rw [Γ.twoUniform_strongDomainCount_eq_sub_sum_card_sub_one h2 f T_S hsub hcc hacyc,
    card_eq_support_add_zero f]; omega

/-- **Lemma 3.5 rank-3 counterexample**: on `singleThreeEdgePos` with `f = ![1, 1, -1]`
(`0` zeros), `S(f) = 2`, whereas `E(supportStrongSubhypergraph f) = ∅` so every `T_S` gives
`|V| - z - ∑_{e ∈ T_S} (|e| - 1) = 3 ≠ 2`. -/
theorem strongDomainCount_lemma35_rank3_counterexample :
    let f : Fin 3 → ℝ := ![1, 1, -1]
    (∀ v : Fin 3, f v ≠ 0) ∧
    singleThreeEdgePos.strongDomainCount f = 2 ∧
    (singleThreeEdgePos.supportStrongSubhypergraph f).edges = ∅ ∧
    ∀ T_S : SignedHypergraph {v : Fin 3 // f v ≠ 0},
      T_S.edges ⊆ (singleThreeEdgePos.supportStrongSubhypergraph f).edges →
      (Fintype.card (Fin 3) : ℤ) - (Fintype.card {v : Fin 3 // f v = 0} : ℤ) -
          ∑ e ∈ T_S.edges, ((e.card : ℤ) - 1) ≠
        (singleThreeEdgePos.strongDomainCount f : ℤ) := by
  intro f
  have hnz : ∀ v : Fin 3, f v ≠ 0 := fun v ↦ by fin_cases v <;> norm_num [f]
  have hS_empty : (singleThreeEdgePos.supportStrongSubhypergraph f).edges = ∅ := by
    ext e'; simp only [mem_supportStrongSubhypergraph_edges_iff, mem_strongSubhypergraph_edges_iff,
      singleThreeEdgePos_edges, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro he' hall
    have hpos := hall 0 (he' ▸ Finset.mem_univ 0) 2 (he' ▸ Finset.mem_univ 2) (by decide)
    rw [he', singleThreeEdgePos_edgeSign_univ] at hpos; norm_num [f] at hpos
  have h01 : singleThreeEdgePos.SAdj f 0 1 := by
    refine ⟨Finset.univ, by simp, Finset.mem_univ _, Finset.mem_univ _, ?_⟩
    rw [singleThreeEdgePos_edgeSign_univ]; norm_num [f]
  have hnot2 : ∀ x : Fin 3, singleThreeEdgePos.SAdj f 2 x → x = 2 := by
    rintro x ⟨e, he, -, -, hpos⟩
    have heu : e = Finset.univ := Finset.mem_singleton.mp (by simpa using he)
    subst heu; rw [singleThreeEdgePos_edgeSign_univ] at hpos
    fin_cases x
    · dsimp [f] at hpos; norm_num at hpos
    · dsimp [f] at hpos; norm_num at hpos
    · rfl
  have hreach_le2 : ∀ {a b : Fin 3}, Relation.ReflTransGen (singleThreeEdgePos.SAdj f) a b →
      (a = 2 ↔ b = 2) := fun hr ↦ by
    induction hr with
    | refl => exact Iff.rfl
    | @tail c d _ hadj ih =>
      refine ih.trans ⟨fun hc2 ↦ hnot2 d (hc2 ▸ hadj), fun hd2 ↦ ?_⟩
      by_contra hc2; exact hc2 (hnot2 c (hd2 ▸ hadj.symm))
  have hdom0 : singleThreeEdgePos.strongDomainOf f 0 = {0, 1} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ by
      have hne2 : x ≠ 2 := fun h2 ↦ absurd ((hreach_le2 h.2.2).mpr h2) (by decide)
      fin_cases x <;> simp_all, ?_⟩
    rintro (rfl | rfl)
    · exact SPath.refl (hnz 0)
    · exact SPath.of_sAdj h01
  have hdom2 : singleThreeEdgePos.strongDomainOf f 2 = {2} := by
    ext x; simp only [mem_strongDomainOf_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ (hreach_le2 h.2.2).mp rfl, fun hx ↦ by subst hx; exact SPath.refl (hnz 2)⟩
  have hdoms : singleThreeEdgePos.strongDomains f = {{0, 1}, {2}} := by
    ext D; simp only [mem_strongDomains_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, -, rfl⟩; fin_cases u
      · exact Or.inl hdom0
      · exact Or.inl
          (((strongDomainOf_eq_iff (hnz 1)).mpr (SPath.of_sAdj h01.symm)).trans hdom0)
      · exact Or.inr hdom2
    · rintro (rfl | rfl)
      · exact ⟨0, hnz 0, hdom0⟩
      · exact ⟨2, hnz 2, hdom2⟩
  have hcount : singleThreeEdgePos.strongDomainCount f = 2 := by
    rw [strongDomainCount_def, hdoms, Set.ncard_pair]
    intro hEq; have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := hEq ▸ (by simp); simp at this
  refine ⟨hnz, hcount, hS_empty, fun T_S hT ↦ ?_⟩
  have hT_empty : T_S.edges = ∅ := Finset.subset_empty.mp (hS_empty ▸ hT)
  have hz_card : Fintype.card {v : Fin 3 // f v = 0} = 0 :=
    Fintype.card_eq_zero_iff.mpr ⟨fun ⟨v, hv⟩ ↦ hnz v hv⟩
  rw [hT_empty, Finset.sum_empty, hz_card, Fintype.card_fin, hcount]; norm_num

end Lemma35

end SignedHypergraph

end Papers.arxiv_2207_02664
