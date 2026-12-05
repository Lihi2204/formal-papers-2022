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

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedMultipartite.DeltaSet

/-!
# Clique Values and the Clique Handshaking Lemma

Formalization of Section 2 of Hossein Teimoori Faal, *Maximum Independent Set of Cliques and
The Generalized Mantel's Theorem*
(`MaximumIndepCliqueMantelJune2022.tex`, `arXiv:2206.12306v1`),
defining edge values and clique values on finite simple graphs and proving the clique handshaking
lemma via double counting in `namespace Papers.arxiv_2206_12306`.

## Main declarations

- **Common neighbors and edge values**:
  `Papers.arxiv_2206_12306.commonNeighborsFinset`,
  `Papers.arxiv_2206_12306.mem_commonNeighborsFinset`,
  `Papers.arxiv_2206_12306.edgeValue`, `Papers.arxiv_2206_12306.edgeValue_def`,
  `Papers.arxiv_2206_12306.edgeValue_mk`,
  `Papers.arxiv_2206_12306.edgeValue_eq_card_commonNeighbors`,
  `Papers.arxiv_2206_12306.edgeValue_eq_cliqueValue`,
  `Papers.arxiv_2206_12306.Iso.edgeValue_eq`.
- **Example graph $G_1$**:
  `Papers.arxiv_2206_12306.exampleGraphG1`,
  `Papers.arxiv_2206_12306.instDecidableRelExampleGraphG1Adj`,
  `Papers.arxiv_2206_12306.exampleGraphG1_adj_iff`,
  `Papers.arxiv_2206_12306.exampleGraphG1_edgeFinset_mem`,
  `Papers.arxiv_2206_12306.exampleGraphG1_edgeFinset_eq`,
  `Papers.arxiv_2206_12306.exampleGraphG1_edgeValues`.
- **Clique values**:
  `Papers.arxiv_2206_12306.cliqueValue`, `Papers.arxiv_2206_12306.cliqueValue_def`,
  `Papers.arxiv_2206_12306.cliqueValue_eq_card_biInter`,
  `Papers.arxiv_2206_12306.cliqueValue_empty`,
  `Papers.arxiv_2206_12306.cliqueValue_singleton`,
  `Papers.arxiv_2206_12306.cliqueValue_pair`,
  `Papers.arxiv_2206_12306.Iso.cliqueValue_eq`.
- **Clique handshaking lemma**:
  `Papers.arxiv_2206_12306.sum_cliqueValue_eq_mul_card_cliqueFinset`,
  `Papers.arxiv_2206_12306.card_cliqueFinset_two_eq_card_edgeFinset`,
  `Papers.arxiv_2206_12306.sum_cliqueValue_one_eq_sum_degrees`,
  `Papers.arxiv_2206_12306.sum_cliqueValue_one_eq_twice_edges`,
  `Papers.arxiv_2206_12306.sum_edgeValue_eq_sum_cliqueValue_two`,
  `Papers.arxiv_2206_12306.sum_edgeValue_eq_three_mul_card_cliqueFinset_three`.

## Source correspondence

Corresponds to Section 2 (lines 157–330) of
`MaximumIndepCliqueMantelJune2022.tex`:
- **Definition 2.1** (lines 184–193, edge value $\mathrm{val}_G(e) = |N_G(u) \cap N_G(v)|$) and
  **Remark 2.2** (lines 195–201, co-degree for arbitrary pairs):
  `Papers.arxiv_2206_12306.edgeValue`, `Papers.arxiv_2206_12306.edgeValue_def`,
  `Papers.arxiv_2206_12306.edgeValue_mk`,
  `Papers.arxiv_2206_12306.edgeValue_eq_card_commonNeighbors`,
  `Papers.arxiv_2206_12306.Iso.edgeValue_eq`.
- **Example 2.3** and **Figure 1** (lines 203–231, $G_1$ and its edge values):
  `Papers.arxiv_2206_12306.exampleGraphG1`,
  `Papers.arxiv_2206_12306.instDecidableRelExampleGraphG1Adj`,
  `Papers.arxiv_2206_12306.exampleGraphG1_adj_iff`,
  `Papers.arxiv_2206_12306.exampleGraphG1_edgeFinset_mem`,
  `Papers.arxiv_2206_12306.exampleGraphG1_edgeFinset_eq`,
  `Papers.arxiv_2206_12306.exampleGraphG1_edgeValues`.
- **Definition 2.4** (lines 239–250, clique value
  $\mathrm{val}_G(q_k) = |\bigcap_{v \in V(q_k)} N_G(v)|$):
  `Papers.arxiv_2206_12306.cliqueValue`, `Papers.arxiv_2206_12306.cliqueValue_def`,
  `Papers.arxiv_2206_12306.cliqueValue_eq_card_biInter`,
  `Papers.arxiv_2206_12306.cliqueValue_empty`,
  `Papers.arxiv_2206_12306.cliqueValue_singleton`,
  `Papers.arxiv_2206_12306.cliqueValue_pair`,
  `Papers.arxiv_2206_12306.edgeValue_eq_cliqueValue`,
  `Papers.arxiv_2206_12306.Iso.cliqueValue_eq`.
- **Lemma 2.5** and **Eq. (2.3)** (lines 255–310, Clique Handshaking Lemma and double-counting
  proof on $I_k(G)$): `Papers.arxiv_2206_12306.sum_cliqueValue_eq_mul_card_cliqueFinset`
  (generalizing the assumption $k \ge 1$ to all $k \in \mathbb{N}$),
  `Papers.arxiv_2206_12306.card_cliqueFinset_two_eq_card_edgeFinset`,
  `Papers.arxiv_2206_12306.sum_cliqueValue_one_eq_sum_degrees`,
  `Papers.arxiv_2206_12306.sum_cliqueValue_one_eq_twice_edges`,
  `Papers.arxiv_2206_12306.sum_edgeValue_eq_sum_cliqueValue_two`,
  `Papers.arxiv_2206_12306.sum_edgeValue_eq_three_mul_card_cliqueFinset_three`.
-/

@[expose] public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2206_12306

section CliqueAndEdgeValue

variable {V W : Type*}

/-! ### Edge values and clique values -/

/-- The finset of vertices adjacent to every vertex in `q`. -/
def commonNeighborsFinset [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : Finset V) : Finset V :=
  Finset.univ.filter fun u ↦ ∀ v ∈ q, G.Adj v u

/-- Membership characterization of `commonNeighborsFinset`. -/
@[simp]
theorem mem_commonNeighborsFinset [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : Finset V} {u : V} :
    u ∈ commonNeighborsFinset G q ↔ ∀ v ∈ q, G.Adj v u := by
  simp [commonNeighborsFinset]

/-- The value of a vertex pair `e : Sym2 V` in a finite simple graph `G` with decidable adjacency,
defined as the number of common neighbors of the vertices in `e`. -/
def edgeValue [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) : ℕ :=
  #(commonNeighborsFinset G e.toFinset)

/-- Definitional expansion of `edgeValue`. -/
lemma edgeValue_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Sym2 V) :
    edgeValue G e = #(commonNeighborsFinset G e.toFinset) := rfl

/-- The edge value of `s(u, v)` equals the cardinality of the intersection of the neighbor
finsets of `u` and `v`. -/
@[simp, grind =]
theorem edgeValue_mk [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    edgeValue G s(u, v) = #(G.neighborFinset u ∩ G.neighborFinset v) := by
  rw [edgeValue_def]
  congr 1
  ext w
  simp [Sym2.toFinset_mk_eq]

/-- The edge value of `s(u, v)` equals `Fintype.card (G.commonNeighbors u v)`. -/
theorem edgeValue_eq_card_commonNeighbors [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u v : V) :
    edgeValue G s(u, v) = Fintype.card (G.commonNeighbors u v) := by
  rw [edgeValue_mk, ← Set.toFinset_card]
  congr 1
  ext w
  simp [mem_commonNeighbors]

/-- The value of a finite vertex subset `q : Finset V` in a finite simple graph `G` with decidable
adjacency, defined as the number of vertices adjacent to every vertex in `q`. -/
def cliqueValue [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : Finset V) : ℕ :=
  #(commonNeighborsFinset G q)

/-- Definitional expansion of `cliqueValue`. -/
lemma cliqueValue_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (q : Finset V) :
    cliqueValue G q = #(commonNeighborsFinset G q) := rfl

/-- On any nonempty vertex subset `q`, `cliqueValue G q` equals the cardinality of the bounded
intersection of the neighbor finsets `G.neighborFinset v` for `v ∈ q`. -/
theorem cliqueValue_eq_card_biInter [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {q : Finset V} (hq : q.Nonempty) :
    cliqueValue G q = #(q.inf' hq (fun v ↦ G.neighborFinset v)) := by
  rw [cliqueValue_def]
  congr 1
  ext u
  simp

/-- The clique value of the empty vertex set `∅` equals `Fintype.card V`. -/
@[simp]
theorem cliqueValue_empty [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueValue G ∅ = Fintype.card V := by
  rw [cliqueValue_def]
  have huniv : commonNeighborsFinset G ∅ = Finset.univ := by
    ext u
    simp
  rw [huniv, Finset.card_univ]

/-- The clique value of a singleton `{v}` equals the degree of `v`. -/
@[simp]
theorem cliqueValue_singleton [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    cliqueValue G {v} = G.degree v := by
  rw [cliqueValue_def, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext u
  simp

/-- The edge value of `e : Sym2 V` equals the clique value of `e.toFinset`. -/
theorem edgeValue_eq_cliqueValue [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (e : Sym2 V) :
    edgeValue G e = cliqueValue G e.toFinset := rfl

/-- The clique value of a pair `{u, v}` equals `edgeValue G s(u, v)`. -/
theorem cliqueValue_pair [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    cliqueValue G {u, v} = edgeValue G s(u, v) := by
  rw [edgeValue_eq_cliqueValue, Sym2.toFinset_mk_eq]

/-- Graph isomorphisms preserve `cliqueValue` under finset image. -/
theorem Iso.cliqueValue_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (φ : G ≃g H) (q : Finset V) :
    cliqueValue H (q.map φ.toEquiv.toEmbedding) = cliqueValue G q := by
  have hmap : commonNeighborsFinset H (q.map φ.toEquiv.toEmbedding) =
      (commonNeighborsFinset G q).map φ.toEquiv.toEmbedding := by
    ext w
    simp only [mem_commonNeighborsFinset, Finset.mem_map, Equiv.coe_toEmbedding,
      RelIso.coe_fn_toEquiv, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine ⟨fun hw ↦ ⟨φ.symm w, fun v hv ↦ ?_, φ.apply_symm_apply w⟩, ?_⟩
    · exact φ.map_adj_iff.mp (by simpa only [φ.apply_symm_apply] using hw v hv)
    · rintro ⟨u, hu, rfl⟩ v hv
      exact φ.map_adj_iff.mpr (hu v hv)
  rw [cliqueValue_def, cliqueValue_def, hmap, Finset.card_map]

/-- Graph isomorphisms preserve `edgeValue`. -/
theorem Iso.edgeValue_eq [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (φ : G ≃g H) (e : Sym2 V) :
    edgeValue H (e.map φ) = edgeValue G e := by
  have hto : (e.map φ).toFinset = e.toFinset.map φ.toEquiv.toEmbedding := by
    ext w
    simp only [Sym2.mem_toFinset, Sym2.mem_map, Finset.mem_map, Equiv.coe_toEmbedding]
    rfl
  rw [edgeValue_eq_cliqueValue, hto, Iso.cliqueValue_eq φ, ← edgeValue_eq_cliqueValue]

end CliqueAndEdgeValue

section ExampleGraph

/-! ### Four-vertex paw graph example -/

/-- The four-vertex simple graph on `Fin 4` consisting of the triangle `{0, 1, 2}` together with
the pendant edge `{2, 3}` (vertices `0, 1, 2, 3` corresponding to `1, 2, 3, 4`). -/
def exampleGraphG1 : SimpleGraph (Fin 4) where
  Adj u v :=
    s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3)
  symm := ⟨fun u v h ↦ by simpa only [Sym2.eq_swap] using h⟩
  loopless := ⟨fun u h ↦ by
    revert u h
    decide⟩

/-- Decidable adjacency for `exampleGraphG1`. -/
instance instDecidableRelExampleGraphG1Adj : DecidableRel exampleGraphG1.Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    (s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3))

/-- Adjacency characterization for `exampleGraphG1`. -/
theorem exampleGraphG1_adj_iff (u v : Fin 4) :
    exampleGraphG1.Adj u v ↔
      s(u, v) = s(0, 1) ∨ s(u, v) = s(0, 2) ∨ s(u, v) = s(1, 2) ∨ s(u, v) = s(2, 3) :=
  Iff.rfl

/-- All four defining pairs belong to `exampleGraphG1.edgeFinset`. -/
theorem exampleGraphG1_edgeFinset_mem :
    s(0, 1) ∈ exampleGraphG1.edgeFinset ∧
      s(0, 2) ∈ exampleGraphG1.edgeFinset ∧
      s(1, 2) ∈ exampleGraphG1.edgeFinset ∧
      s(2, 3) ∈ exampleGraphG1.edgeFinset := by
  decide

/-- Exact edge finset of `exampleGraphG1`. -/
theorem exampleGraphG1_edgeFinset_eq :
    exampleGraphG1.edgeFinset = {s(0, 1), s(0, 2), s(1, 2), s(2, 3)} := by
  decide

/-- The edge values of the four edges in `exampleGraphG1` are `1, 1, 1, 0`. -/
theorem exampleGraphG1_edgeValues :
    edgeValue exampleGraphG1 s(0, 1) = 1 ∧
      edgeValue exampleGraphG1 s(0, 2) = 1 ∧
      edgeValue exampleGraphG1 s(1, 2) = 1 ∧
      edgeValue exampleGraphG1 s(2, 3) = 0 := by
  simp only [edgeValue_mk]
  decide

end ExampleGraph

section CliqueHandshaking

variable {V : Type*}

private lemma exists_unique_sdiff_of_subset_card [DecidableEq V] {q q' : Finset V} {k : ℕ}
    (hsub : q ⊆ q') (hq : #q = k) (hq' : #q' = k + 1) :
    ∃ v ∈ q', v ∉ q ∧ insert v q = q' ∧ q'.erase v = q := by
  have hcard : #(q' \ q) = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hq', hq]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
  have hvmem : v ∈ q' \ q := hv ▸ Finset.mem_singleton_self v
  rw [Finset.mem_sdiff] at hvmem
  refine ⟨v, hvmem.1, hvmem.2, ?_, ?_⟩
  · ext x
    simp only [Finset.mem_insert]
    refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ hvmem.1) (fun h ↦ hsub h), fun hx ↦ ?_⟩
    by_cases hxq : x ∈ q
    · exact Or.inr hxq
    · have hxsdiff : x ∈ q' \ q := Finset.mem_sdiff.mpr ⟨hx, hxq⟩
      rw [hv, Finset.mem_singleton] at hxsdiff
      exact Or.inl hxsdiff
  · ext x
    simp only [Finset.mem_erase]
    refine ⟨fun ⟨hxne, hxq'⟩ ↦ ?_, fun hxq ↦ ⟨fun h ↦ hvmem.2 (h ▸ hxq), hsub hxq⟩⟩
    by_contra hxq
    have hxsdiff : x ∈ q' \ q := Finset.mem_sdiff.mpr ⟨hxq', hxq⟩
    rw [hv, Finset.mem_singleton] at hxsdiff
    exact hxne hxsdiff

private lemma sym2_toFinset_inj [DecidableEq V] {e₁ e₂ : Sym2 V}
    (h : e₁.toFinset = e₂.toFinset) : e₁ = e₂ :=
  Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

private lemma toFinset_mem_cliqueFinset_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e.toFinset ∈ G.cliqueFinset 2 := by
  rw [mem_edgeFinset] at he
  rw [mem_cliqueFinset_iff, isNClique_iff]
  refine ⟨?_, G.card_toFinset_mem_edgeFinset ⟨e, mem_edgeFinset.mpr he⟩⟩
  induction e with
  | h u v =>
    rw [mem_edgeSet] at he
    simpa [Sym2.toFinset_mk_eq, isClique_pair] using fun _ ↦ he

private lemma exists_edge_toFinset_eq_of_mem_cliqueFinset_two [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {q : Finset V} (hq : q ∈ G.cliqueFinset 2) :
    ∃ e ∈ G.edgeFinset, e.toFinset = q := by
  rw [mem_cliqueFinset_iff, isNClique_iff] at hq
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hq.2
  have hcl : G.IsClique ({u, v} : Set V) := by simpa only [Finset.coe_pair] using hq.1
  have hadj : G.Adj u v := (isClique_pair.mp hcl) huv
  exact ⟨s(u, v), mem_edgeFinset.mpr hadj, Sym2.toFinset_mk_eq⟩

/-! ### The clique handshaking lemma -/

/-- Clique handshaking lemma: in any finite simple graph `G`, the sum of `cliqueValue G q` over
all `k`-cliques `q` equals `(k + 1)` times the number of `(k + 1)`-cliques of `G`. -/
theorem sum_cliqueValue_eq_mul_card_cliqueFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) :
    ∑ q ∈ G.cliqueFinset k, cliqueValue G q = (k + 1) * #(G.cliqueFinset (k + 1)) := by
  let I : Finset (Finset V × Finset V) :=
    ((G.cliqueFinset k) ×ˢ (G.cliqueFinset (k + 1))).filter (fun p ↦ p.1 ⊆ p.2)
  have hI {a b : Finset V} :
      (a, b) ∈ I ↔ a ∈ G.cliqueFinset k ∧ b ∈ G.cliqueFinset (k + 1) ∧ a ⊆ b := by
    simp only [I, Finset.mem_filter, Finset.mem_product, and_assoc]
  have hleft : ∑ q ∈ G.cliqueFinset k, cliqueValue G q = #I := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := G.cliqueFinset k)
      fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqn : G.IsNClique k q := mem_cliqueFinset_iff.mp hq
    rw [cliqueValue_def]
    refine Finset.card_bij (fun v _ ↦ (q, insert v q)) ?_ ?_ ?_
    · intro v hv
      have hvadj : ∀ u ∈ q, G.Adj v u := fun u hu ↦
        (mem_commonNeighborsFinset.mp hv u hu).symm
      have hq' : insert v q ∈ G.cliqueFinset (k + 1) :=
        mem_cliqueFinset_iff.mpr (hqn.insert hvadj)
      exact Finset.mem_filter.mpr ⟨hI.mpr ⟨hq, hq', Finset.subset_insert v q⟩, rfl⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 : v₁ ∉ q := fun h ↦ G.irrefl (mem_commonNeighborsFinset.mp hv₁ v₁ h)
      have hins : insert v₁ q = insert v₂ q := congrArg Prod.snd heq
      have hmem : v₁ ∈ insert v₂ q := hins ▸ Finset.mem_insert_self v₁ q
      exact (Finset.mem_insert.mp hmem).resolve_right h1
    · rintro ⟨q₁, q'⟩ hp
      rw [Finset.mem_filter] at hp
      obtain ⟨hmem, rfl⟩ := hp
      obtain ⟨-, hq', hsub⟩ := hI.mp hmem
      have hq'n : G.IsNClique (k + 1) q' := mem_cliqueFinset_iff.mp hq'
      obtain ⟨v, hvq', hvq, hins, -⟩ :=
        exists_unique_sdiff_of_subset_card hsub hqn.card_eq hq'n.card_eq
      refine ⟨v, mem_commonNeighborsFinset.mpr fun u hu ↦ ?_, Prod.ext rfl hins⟩
      exact hq'n.isClique (hsub hu) hvq' (fun h ↦ hvq (h ▸ hu))
  have hright : #I = (k + 1) * #(G.cliqueFinset (k + 1)) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := G.cliqueFinset (k + 1))
      fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2]
    have hterm : ∀ q' ∈ G.cliqueFinset (k + 1),
        #{p ∈ I | p.2 = q'} = k + 1 := by
      intro q' hq'
      have hq'n : G.IsNClique (k + 1) q' := mem_cliqueFinset_iff.mp hq'
      rw [← hq'n.card_eq]
      symm
      refine Finset.card_bij (fun v _ ↦ (q'.erase v, q')) ?_ ?_ ?_
      · intro v hv
        have herase : G.IsNClique k (q'.erase v) := by
          simpa only [Nat.add_sub_cancel] using hq'n.erase_of_mem hv
        exact Finset.mem_filter.mpr
          ⟨hI.mpr ⟨mem_cliqueFinset_iff.mpr herase, hq', Finset.erase_subset v q'⟩, rfl⟩
      · intro v₁ hv₁ _ _ heq
        have her : q'.erase v₁ = q'.erase _ := congrArg Prod.fst heq
        have hnot : v₁ ∉ q'.erase _ := her ▸ Finset.notMem_erase v₁ q'
        by_contra hne
        exact hnot (Finset.mem_erase.mpr ⟨hne, hv₁⟩)
      · rintro ⟨q, q₂⟩ hp
        rw [Finset.mem_filter] at hp
        obtain ⟨hmem, rfl⟩ := hp
        obtain ⟨hq, -, hsub⟩ := hI.mp hmem
        have hqn : G.IsNClique k q := mem_cliqueFinset_iff.mp hq
        obtain ⟨v, hvq', -, -, herase⟩ :=
          exists_unique_sdiff_of_subset_card hsub hqn.card_eq hq'n.card_eq
        exact ⟨v, hvq', Prod.ext herase rfl⟩
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hleft.trans hright

/-- The number of `2`-cliques of a finite simple graph equals its number of edges. -/
theorem card_cliqueFinset_two_eq_card_edgeFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #(G.cliqueFinset 2) = #G.edgeFinset := by
  symm
  exact Finset.card_bij (fun e _ ↦ e.toFinset)
    (fun _ he ↦ toFinset_mem_cliqueFinset_two he)
    (fun _ _ _ _ h ↦ sym2_toFinset_inj h)
    (fun _ hq ↦ by
      obtain ⟨e, he, heq⟩ := exists_edge_toFinset_eq_of_mem_cliqueFinset_two hq
      exact ⟨e, he, heq⟩)

/-- The sum of `cliqueValue G q` over all `1`-cliques `q` equals the sum of vertex degrees
`∑ v : V, G.degree v`. -/
theorem sum_cliqueValue_one_eq_sum_degrees [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ q ∈ G.cliqueFinset 1, cliqueValue G q = ∑ v : V, G.degree v := by
  symm
  refine Finset.sum_bij (fun v _ ↦ ({v} : Finset V))
    (fun v _ ↦ mem_cliqueFinset_iff.mpr (isNClique_singleton.mpr rfl))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun q hq ↦ by
      obtain ⟨v, rfl⟩ := isNClique_one.mp (mem_cliqueFinset_iff.mp hq)
      exact ⟨v, Finset.mem_univ v, rfl⟩)
    (fun v _ ↦ (cliqueValue_singleton G v).symm)

/-- The sum of `cliqueValue G q` over all `1`-cliques `q` equals twice the number of edges. -/
theorem sum_cliqueValue_one_eq_twice_edges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ q ∈ G.cliqueFinset 1, cliqueValue G q = 2 * #G.edgeFinset := by
  rw [sum_cliqueValue_eq_mul_card_cliqueFinset, card_cliqueFinset_two_eq_card_edgeFinset]

/-- The sum of `edgeValue G e` over all edges equals the sum of `cliqueValue G q` over all
`2`-cliques. -/
theorem sum_edgeValue_eq_sum_cliqueValue_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeValue G e = ∑ q ∈ G.cliqueFinset 2, cliqueValue G q :=
  Finset.sum_bij (fun e _ ↦ e.toFinset)
    (fun _ he ↦ toFinset_mem_cliqueFinset_two he)
    (fun _ _ _ _ h ↦ sym2_toFinset_inj h)
    (fun _ hq ↦ by
      obtain ⟨e, he, heq⟩ := exists_edge_toFinset_eq_of_mem_cliqueFinset_two hq
      exact ⟨e, he, heq⟩)
    (fun e _ ↦ edgeValue_eq_cliqueValue G e)

/-- The sum of `edgeValue G e` over all edges equals three times the number of triangles
(`3`-cliques) of `G`. -/
theorem sum_edgeValue_eq_three_mul_card_cliqueFinset_three [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, edgeValue G e = 3 * #(G.cliqueFinset 3) := by
  rw [sum_edgeValue_eq_sum_cliqueValue_two, sum_cliqueValue_eq_mul_card_cliqueFinset]

end CliqueHandshaking

end Papers.arxiv_2206_12306
