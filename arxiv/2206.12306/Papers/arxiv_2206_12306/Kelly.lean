module

/- Source paper attribution (adapted work):
   Adapted from: Hossein Teimoori Faal, "Maximum Independent Set of Cliques and The Generalized
   Mantel's Theorem", arXiv:2206.12306 (2022-06-24), https://arxiv.org/abs/2206.12306.
   Copyright (c) 2022 Hossein Teimoori Faal, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author is implied.
-/
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kelly's Lemma for Subgraph Copies

Formalization of Kelly's Lemma for unlabelled subgraph copy counts (`SimpleGraph.copyCount`) on
finite simple graphs: for any finite simple graphs `G` on `V` and `H` on `W`,
`(|V| - |W|) * s(H, G) = ∑ v ∈ V, s(H, G - v)`, where `G - v` is represented both as the induced
subgraph `G.induce ({v}ᶜ : Set V)` and as the vertex-deleted subgraph
`((⊤ : G.Subgraph).deleteVerts {v}).coe`.

## Main declarations

* `Papers.arxiv_2206_12306.Iso.copyCount_eq`: invariance of `SimpleGraph.copyCount` under graph
  isomorphism.
* `Papers.arxiv_2206_12306.copyCount_eq_zero_of_card_lt`: vanishing of `SimpleGraph.copyCount`
  when the host graph has fewer vertices than the pattern graph.
* `Papers.arxiv_2206_12306.copyCount_induce_eq`: subgraph copies of `H` in `G.induce s`
  correspond to subgraphs of `G` isomorphic to `H` whose vertices lie in `s`.
* `Papers.arxiv_2206_12306.copyCount_induce_compl_singleton_eq`: subgraph copies of `H` in
  `G.induce {v}ᶜ` correspond to subgraphs of `G` isomorphic to `H` avoiding `v`.
* `Papers.arxiv_2206_12306.induceComplSingletonIsoDeleteVerts`: canonical graph isomorphism
  `G.induce ({v}ᶜ : Set V) ≃g ((⊤ : G.Subgraph).deleteVerts {v}).coe`.
* `Papers.arxiv_2206_12306.instFintypeVertsDeleteVertsTop`: finite vertex instance on
  `((⊤ : G.Subgraph).deleteVerts s).verts`.
* `Papers.arxiv_2206_12306.copyCount_deleteVerts_singleton_eq`: copy-count equality between
  `((⊤ : G.Subgraph).deleteVerts {v}).coe` and `G.induce ({v}ᶜ : Set V)`.
* `Papers.arxiv_2206_12306.kelly_lemma`: Kelly's Lemma in `ℕ` for `G.induce ({v}ᶜ : Set V)`.
* `Papers.arxiv_2206_12306.kelly_lemma_int`: Kelly's Lemma in `ℤ`, valid unconditionally
  including when `Fintype.card V < Fintype.card W`.
* `Papers.arxiv_2206_12306.kelly_lemma_deleteVerts`: Kelly's Lemma phrased using
  `Subgraph.deleteVerts`.
* `Papers.arxiv_2206_12306.copyCount_completeGraph_fin`: `G.copyCount (⊤ : SimpleGraph (Fin k))`
  equals `#(G.cliqueFinset k)`.
* `Papers.arxiv_2206_12306.kelly_lemma_clique`: specialization of Kelly's Lemma to `k`-cliques.

## Source correspondence

* Proposition 4.1 (Kelly's Lemma, `MaximumIndepCliqueMantelJune2022.tex`):
  formalized by `Papers.arxiv_2206_12306.kelly_lemma` (and
  `Papers.arxiv_2206_12306.kelly_lemma_int`, `Papers.arxiv_2206_12306.kelly_lemma_deleteVerts`),
  generalizing the source statement by omitting its unused no-isolated-vertices hypothesis and
  covering `Fintype.card V < Fintype.card W`, with `k`-clique specialization
  `Papers.arxiv_2206_12306.kelly_lemma_clique`.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2206_12306

variable {V W : Type*}

/-- Isomorphic host graphs have the same number of unlabelled copies of any graph `H`. -/
theorem Iso.copyCount_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (H : SimpleGraph W) :
    G₁.copyCount H = G₂.copyCount H := by
  classical
  simp only [copyCount]
  refine Finset.card_nbij' (fun G' ↦ G'.map e.toHom) (fun G'' ↦ G''.map e.symm.toHom)
    ?_ ?_ ?_ ?_
  · intro G' hG'
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hG' ⊢
    exact hG'.elim fun iso ↦ ⟨(e.toCopy.isoSubgraphMap G').comp iso⟩
  · intro G'' hG''
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hG'' ⊢
    exact hG''.elim fun iso ↦ ⟨(e.symm.toCopy.isoSubgraphMap G'').comp iso⟩
  · intro G' _
    dsimp only
    rw [← Subgraph.map_comp, SimpleGraph.Iso.symm_toHom_comp_toHom, Subgraph.map_id]
  · intro G'' _
    dsimp only
    rw [← Subgraph.map_comp, SimpleGraph.Iso.toHom_comp_symm_toHom, Subgraph.map_id]

/-- If `G` has strictly fewer vertices than `H`, then `G` contains no copies of `H`. -/
theorem copyCount_eq_zero_of_card_lt [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (h : Fintype.card V < Fintype.card W) :
    G.copyCount H = 0 := by
  rw [copyCount_eq_zero]
  rintro ⟨f⟩
  exact h.not_ge (Fintype.card_le_of_embedding f.toEmbedding)

/-- Canonical graph isomorphism between the single-vertex-deleted induced graph
`G.induce ({v}ᶜ : Set V)` and the coercion of `(⊤ : G.Subgraph).deleteVerts {v}`. -/
def induceComplSingletonIsoDeleteVerts (G : SimpleGraph V) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g ((⊤ : G.Subgraph).deleteVerts {v}).coe where
  toFun x := ⟨x.1, Set.mem_univ _, x.2⟩
  invFun x := ⟨x.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro a b
    simp only [Subgraph.coe_adj, Subgraph.deleteVerts_adj, Subgraph.verts_top, Set.mem_univ,
      Set.mem_singleton_iff, true_and, Subgraph.top_adj, induce_adj]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨a.2, b.2, h⟩⟩

@[simp]
theorem induceComplSingletonIsoDeleteVerts_apply (G : SimpleGraph V) (v : V)
    (x : ({v}ᶜ : Set V)) : (induceComplSingletonIsoDeleteVerts G v x : V) = x.1 :=
  rfl

@[simp]
theorem induceComplSingletonIsoDeleteVerts_symm_apply (G : SimpleGraph V) (v : V)
    (x : ((⊤ : G.Subgraph).deleteVerts {v}).verts) :
    ((induceComplSingletonIsoDeleteVerts G v).symm x : V) = x.1 :=
  rfl

/-- The vertex type of `(⊤ : G.Subgraph).deleteVerts s` is finite whenever `V` is finite and
membership in `s` is decidable. -/
instance instFintypeVertsDeleteVertsTop [Fintype V] (G : SimpleGraph V) (s : Set V)
    [DecidablePred (· ∈ s)] :
    Fintype ((⊤ : G.Subgraph).deleteVerts s).verts :=
  Fintype.ofFinset (Finset.univ.filter (· ∉ s)) <| by
    simp

/-- Deleting a single vertex `v` via `Subgraph.deleteVerts` leaves the same number of copies of `H`
as inducing on `{v}ᶜ`. -/
theorem copyCount_deleteVerts_singleton_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) :
    ((⊤ : G.Subgraph).deleteVerts {v}).coe.copyCount H =
      (G.induce ({v}ᶜ : Set V)).copyCount H :=
  Iso.copyCount_eq (induceComplSingletonIsoDeleteVerts G v).symm H

/-- The unlabelled copies of `H` in `G.induce s` correspond bijectively to the subgraphs of `G`
isomorphic to `H` whose vertex sets are contained in `s`. -/
theorem copyCount_induce_eq (G : SimpleGraph V) (H : SimpleGraph W)
    (s : Set V) [Fintype s] [Fintype G.Subgraph]
    [DecidablePred fun G' : G.Subgraph ↦ Nonempty (H ≃g G'.coe) ∧ G'.verts ⊆ s] :
    (G.induce s).copyCount H =
      #{G' : G.Subgraph | Nonempty (H ≃g G'.coe) ∧ G'.verts ⊆ s} := by
  classical
  rw [copyCount]
  let f : (G.induce s).Copy G := Copy.induce G s
  refine Finset.card_nbij' (fun A ↦ A.map f.toHom) (fun G' ↦ G'.comap f.toHom) ?_ ?_ ?_ ?_
  · intro A hA
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hA ⊢
    refine ⟨hA.elim fun iso ↦ ⟨(f.isoSubgraphMap A).comp iso⟩, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  · intro G' hG'
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hG' ⊢
    obtain ⟨⟨iso⟩, hsub⟩ := hG'
    refine ⟨{
      toEquiv := iso.toEquiv.trans
        { toFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩
          invFun := fun x ↦ ⟨x.1.1, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := by
        intro a b
        have hadj : G'.coe.Adj (iso a) (iso b) ↔
            (G'.comap f.toHom).coe.Adj ⟨⟨(iso a).1, hsub (iso a).2⟩, (iso a).2⟩
              ⟨⟨(iso b).1, hsub (iso b).2⟩, (iso b).2⟩ := by
          simp only [f, Subgraph.coe_adj, Subgraph.comap_adj, Copy.induce, Embedding.toCopy,
            Hom.toCopy, RelEmbedding.coe_toRelHom, Embedding.induce, Embedding.comap_apply,
            Function.Embedding.coe_subtype, induce_adj]
          exact ⟨fun h ↦ ⟨G'.adj_sub h, h⟩, And.right⟩
        rw [← iso.map_adj_iff]
        exact hadj.symm }⟩
  · intro A _
    refine Subgraph.ext (Set.ext fun x ↦ ?_) ?_
    · simp only [f, Subgraph.comap_verts, Subgraph.map_verts, Set.mem_preimage, Set.mem_image,
        Copy.induce, Embedding.toCopy, Hom.toCopy, RelEmbedding.coe_toRelHom, Embedding.induce,
        Embedding.comap_apply, Function.Embedding.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ Subtype.ext hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    · funext x y
      apply propext
      simp only [f, Subgraph.comap_adj, Subgraph.map_adj, Relation.Map, Copy.induce,
        Embedding.toCopy, Hom.toCopy, RelEmbedding.coe_toRelHom, Embedding.induce]
      constructor
      · rintro ⟨_, a, b, hab, hax, hby⟩
        have ha : a = x := Subtype.ext hax
        have hb : b = y := Subtype.ext hby
        exact ha ▸ hb ▸ hab
      · intro hab
        exact ⟨A.adj_sub hab, x, y, hab, rfl, rfl⟩
  · intro G' hG'
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hG'
    have hsub : G'.verts ⊆ s := hG'.2
    refine Subgraph.ext ?_ ?_
    · ext u
      simp only [f, Subgraph.map_verts, Subgraph.comap_verts, Copy.induce, Embedding.toCopy,
        Hom.toCopy, RelEmbedding.coe_toRelHom, Embedding.induce, Set.mem_image,
        Set.mem_preimage]
      exact ⟨fun ⟨x, hx, hxu⟩ ↦ hxu ▸ hx, fun hu ↦ ⟨⟨u, hsub hu⟩, hu, rfl⟩⟩
    · funext u v
      apply propext
      simp only [f, Subgraph.map_adj, Subgraph.comap_adj, Relation.Map, Copy.induce,
        Embedding.toCopy, Hom.toCopy, RelEmbedding.coe_toRelHom, Embedding.induce]
      constructor
      · rintro ⟨a, b, ⟨_, hab⟩, rfl, rfl⟩
        exact hab
      · intro hab
        exact ⟨⟨u, hsub hab.fst_mem⟩, ⟨v, hsub hab.snd_mem⟩, ⟨G'.adj_sub hab, hab⟩, rfl, rfl⟩

/-- The unlabelled copies of `H` in `G.induce ({v}ᶜ : Set V)` correspond bijectively to the
subgraphs of `G` isomorphic to `H` that do not contain `v`. -/
theorem copyCount_induce_compl_singleton_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W) (v : V) [Fintype G.Subgraph]
    [DecidablePred fun G' : G.Subgraph ↦ Nonempty (H ≃g G'.coe) ∧ v ∉ G'.verts] :
    (G.induce ({v}ᶜ : Set V)).copyCount H =
      #{G' : G.Subgraph | Nonempty (H ≃g G'.coe) ∧ v ∉ G'.verts} := by
  classical
  rw [copyCount_induce_eq G H ({v}ᶜ : Set V)]
  refine congrArg Finset.card (Finset.ext fun G' ↦ ?_)
  simp [Set.subset_compl_singleton_iff]

/-- **Kelly's Lemma** (Proposition 4.1): for finite simple graphs `G` on `V` and `H` on `W`,
`(|V| - |W|) * s(H, G) = ∑ v, s(H, G - v)` in `ℕ`. Holds without assuming `G` has no isolated
vertices and without assuming `Fintype.card W ≤ Fintype.card V`. -/
theorem kelly_lemma [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (Fintype.card V - Fintype.card W) * G.copyCount H =
      ∑ v : V, (G.induce ({v}ᶜ : Set V)).copyCount H := by
  classical
  simp_rw [copyCount_induce_compl_singleton_eq]
  let S : Finset G.Subgraph :=
    Finset.univ.filter fun G' : G.Subgraph ↦ Nonempty (H ≃g G'.coe)
  have hS : G.copyCount H = #S := by
    rw [copyCount]
    refine congrArg Finset.card (Finset.ext fun G' ↦ ?_)
    simp [S]
  have hfilter : ∀ v : V,
      #{G' : G.Subgraph | Nonempty (H ≃g G'.coe) ∧ v ∉ G'.verts} =
        ∑ G' ∈ S, if v ∉ G'.verts then 1 else 0 := by
    intro v
    rw [← Finset.sum_filter, Finset.card_eq_sum_ones]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext G'
    simp [S, and_comm]
  simp_rw [hfilter]
  rw [Finset.sum_comm]
  have hterm : ∀ G' ∈ S,
      (∑ v : V, if v ∉ G'.verts then 1 else 0) = Fintype.card V - Fintype.card W := by
    intro G' hG'
    rw [Finset.mem_filter] at hG'
    obtain ⟨e⟩ := hG'.2
    have hcard_verts : Fintype.card G'.verts = Fintype.card W := e.symm.card_eq
    rw [← Finset.card_filter, ← Fintype.card_subtype, Fintype.card_subtype_compl, hcard_verts]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, hS]

/-- Integer-valued version of **Kelly's Lemma**, valid unconditionally including when
`Fintype.card V < Fintype.card W`. -/
theorem kelly_lemma_int [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    ((Fintype.card V : ℤ) - Fintype.card W) * G.copyCount H =
      ∑ v : V, ((G.induce ({v}ᶜ : Set V)).copyCount H : ℤ) := by
  by_cases h : Fintype.card W ≤ Fintype.card V
  · have hnat := congrArg (Nat.cast (R := ℤ)) (kelly_lemma G H)
    simp only [Nat.cast_mul, Int.ofNat_sub h, Nat.cast_sum] at hnat
    exact hnat
  · have hlt : Fintype.card V < Fintype.card W := Nat.lt_of_not_le h
    have hG : G.copyCount H = 0 := copyCount_eq_zero_of_card_lt G H hlt
    have hGv : ∀ v : V, (G.induce ({v}ᶜ : Set V)).copyCount H = 0 := fun v ↦
      copyCount_eq_zero_of_card_lt _ H ((Fintype.card_subtype_le _).trans_lt hlt)
    simp [hG, hGv]

/-- **Kelly's Lemma** phrased using `Subgraph.deleteVerts` for single-vertex deletion. -/
theorem kelly_lemma_deleteVerts [Fintype V] [DecidableEq V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (Fintype.card V - Fintype.card W) * G.copyCount H =
      ∑ v : V, ((⊤ : G.Subgraph).deleteVerts {v}).coe.copyCount H := by
  simp_rw [copyCount_deleteVerts_singleton_eq]
  exact kelly_lemma G H

/-- The number of unlabelled copies of the complete graph `⊤ : SimpleGraph (Fin k)` in `G` equals
the number of `k`-cliques of `G`. -/
theorem copyCount_completeGraph_fin [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    G.copyCount (⊤ : SimpleGraph (Fin k)) = #(G.cliqueFinset k) := by
  classical
  rw [copyCount]
  refine Finset.card_bij'
    (fun G' _ ↦ G'.verts.toFinset)
    (fun s _ ↦ (⊤ : G.Subgraph).induce (s : Set V)) ?_ ?_ ?_ ?_
  · intro G' hG'
    simp only [mem_filter, mem_univ, true_and] at hG'
    obtain ⟨e⟩ := hG'
    rw [mem_cliqueFinset_iff]
    exact
      { isClique := fun a ha b hb hab ↦ by
          rw [Finset.mem_coe, Set.mem_toFinset] at ha hb
          have hne : e.symm ⟨a, ha⟩ ≠ e.symm ⟨b, hb⟩ := fun heq ↦
            hab (congrArg Subtype.val (e.symm.injective heq))
          have hadj : G'.coe.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
            simpa using (e.map_adj_iff (v := e.symm ⟨a, ha⟩) (w := e.symm ⟨b, hb⟩)).mpr hne
          exact G'.adj_sub hadj
        card_eq := by
          rw [Set.toFinset_card, e.symm.card_eq, Fintype.card_fin] }
  · intro s hs
    rw [mem_cliqueFinset_iff] at hs
    simp only [mem_filter, mem_univ, true_and]
    have e₀ : Fin k ≃ (s : Set V) :=
      (Fintype.equivFinOfCardEq (by simp [hs.card_eq])).symm
    refine ⟨⟨e₀, fun {i j} ↦ ?_⟩⟩
    simp only [top_adj, Subgraph.coe_adj, Subgraph.induce_adj, Subgraph.top_adj,
      Finset.mem_coe, ne_eq]
    exact ⟨fun ⟨_, _, hadj⟩ h ↦ hadj.ne (congrArg Subtype.val (congrArg e₀ h)),
      fun hij ↦ ⟨(e₀ i).2, (e₀ j).2,
        hs.isClique (e₀ i).2 (e₀ j).2 (fun h ↦ hij (e₀.injective (Subtype.ext h)))⟩⟩
  · intro G' hG'
    simp only [mem_filter, mem_univ, true_and] at hG'
    obtain ⟨e⟩ := hG'
    have hind : G'.IsInduced := fun u hu v hv hadj ↦ by
      have hne : e.symm ⟨u, hu⟩ ≠ e.symm ⟨v, hv⟩ := fun heq ↦
        hadj.ne (congrArg Subtype.val (e.symm.injective heq))
      simpa using (e.map_adj_iff (v := e.symm ⟨u, hu⟩) (w := e.symm ⟨v, hv⟩)).mpr hne
    simp [Set.coe_toFinset, hind.induce_top_verts]
  · intro s _
    simp

/-- **Kelly's Lemma for `k`-cliques**: in any finite simple graph `G` on `V`,
`(|V| - k) * #(G.cliqueFinset k) = ∑ v : V, #((G.induce ({v}ᶜ : Set V)).cliqueFinset k)`. -/
theorem kelly_lemma_clique [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Fintype.card V - k) * #(G.cliqueFinset k) =
      ∑ v : V, #((G.induce ({v}ᶜ : Set V)).cliqueFinset k) := by
  simpa only [Fintype.card_fin, copyCount_completeGraph_fin] using
    kelly_lemma G (⊤ : SimpleGraph (Fin k))

end Papers.arxiv_2206_12306
