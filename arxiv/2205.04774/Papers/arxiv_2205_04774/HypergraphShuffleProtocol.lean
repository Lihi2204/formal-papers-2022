module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazumasa Shinagawa, Kengo Miyamoto,
   "Automorphism Shuffles for Graphs and Hypergraphs and Its Applications", arXiv:2205.04774
   (v1), https://arxiv.org/abs/2205.04774, DOI: https://doi.org/10.1587/transfun.2022CIP0020.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.MultiHypergraph
public import PaperLib.Combinatorics.Hypergraph.Cut
public import Mathlib.Combinatorics.Hypergraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2205_04774.ShufflesAndDigraphs

/-!
# Hypergraph Shuffle Protocol

Formalization of Section 5 (Subsections 5.1–5.4) of Shinagawa and Miyamoto (2022) on canonical
`MultiHypergraph V E`:
1. Hypergraph isomorphisms, automorphisms, and hypergraph shuffles (Subsection 5.1).
2. Canonical carrier bridges to `Hypergraph V` and `SimpleGraph V` (Remark 5.3, Table 1).
3. Hypergraph shuffle protocol Steps (1)–(8), resource counts (Remark 5.2), and selector API.
4. Correctness and security under trace-equivariant right actions (Subsection 5.4).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2205_04774

/-! ### 1. Hypergraphs, isomorphisms, automorphisms, and hypergraph shuffles -/

section HypergraphBasics

/-- Vertex-level hypergraph isomorphisms `Iso(H, H')`. -/
def MultiHypergraphIso₀ {V V' E E' : Type*}
    (H : MultiHypergraph V E) (H' : MultiHypergraph V' E') : Set (H.verts ≃ H'.verts) :=
  {f : H.verts ≃ H'.verts | ∃ σ : H.edges ≃ H'.edges,
    ∀ (e : H.edges) (v : H.verts), v.1 ∈ H.inc e.1 ↔ (f v).1 ∈ H'.inc (σ e).1}

@[simp, grind =] theorem mem_multiHypergraphIso₀_iff {V V' E E' : Type*}
    (H : MultiHypergraph V E) (H' : MultiHypergraph V' E') (f : H.verts ≃ H'.verts) :
    f ∈ MultiHypergraphIso₀ H H' ↔ ∃ σ : H.edges ≃ H'.edges,
      ∀ (e : H.edges) (v : H.verts), v.1 ∈ H.inc e.1 ↔ (f v).1 ∈ H'.inc (σ e).1 := Iff.rfl

theorem mem_multiHypergraphIso₀_iff_image {V V' E E' : Type*} [DecidableEq V']
    (H : MultiHypergraph V E) (H' : MultiHypergraph V' E') (f : H.verts ≃ H'.verts) :
    f ∈ MultiHypergraphIso₀ H H' ↔ ∃ σ : H.edges ≃ H'.edges, ∀ e : H.edges,
      (H.inc e.1).attach.image (fun v ↦ (f ⟨v.1, H.inc_subset_verts e.2 v.2⟩).1) =
        H'.inc (σ e).1 := by
  rw [mem_multiHypergraphIso₀_iff]
  refine exists_congr fun σ ↦ forall_congr' fun e ↦ ?_
  simp only [Finset.ext_iff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  refine ⟨fun h v' ↦ ⟨fun ⟨v, hv, hfv⟩ ↦ hfv ▸ (h ⟨v, H.inc_subset_verts e.2 hv⟩).mp hv, fun hv' ↦
    let w : H'.verts := ⟨v', H'.inc_subset_verts (σ e).2 hv'⟩
    ⟨(f.symm w).1, (h _).mpr (by simpa [w] using hv'),
      congrArg Subtype.val (f.apply_symm_apply w)⟩⟩,
    fun h v ↦ ⟨fun hv ↦ (h (f v).1).mp ⟨v.1, hv, rfl⟩, fun hv' ↦ by
      rcases (h (f v).1).mpr hv' with ⟨u, hu, huw⟩
      exact (f.injective (Subtype.ext huw) : (⟨u, H.inc_subset_verts e.2 hu⟩ : H.verts) = v) ▸ hu⟩⟩

theorem multiHypergraphIso₀_symm {V V' E E' : Type*}
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} {f : H.verts ≃ H'.verts}
    (hf : f ∈ MultiHypergraphIso₀ H H') : f.symm ∈ MultiHypergraphIso₀ H' H :=
  let ⟨σ, hσ⟩ := hf
  ⟨σ.symm, fun e' v' ↦ by simpa using (hσ (σ.symm e') (f.symm v')).symm⟩

theorem multiHypergraphIso₀_trans {V V' V'' E E' E'' : Type*}
    {H : MultiHypergraph V E} {H' : MultiHypergraph V' E'} {H'' : MultiHypergraph V'' E''}
    {f : H.verts ≃ H'.verts} {g : H'.verts ≃ H''.verts}
    (hf : f ∈ MultiHypergraphIso₀ H H') (hg : g ∈ MultiHypergraphIso₀ H' H'') :
    f.trans g ∈ MultiHypergraphIso₀ H H'' :=
  let ⟨σ₁, hσ₁⟩ := hf; let ⟨σ₂, hσ₂⟩ := hg
  ⟨σ₁.trans σ₂, fun e v ↦ (hσ₁ e v).trans (hσ₂ (σ₁ e) (f v))⟩

/-- Automorphism group `Aut(H) ≤ Equiv.Perm H.verts` of `H : MultiHypergraph V E`. -/
def MultiHypergraphAut₀ {V E : Type*} (H : MultiHypergraph V E) :
    Subgroup (Equiv.Perm H.verts) where
  carrier := MultiHypergraphIso₀ H H
  mul_mem' h₁ h₂ := multiHypergraphIso₀_trans h₂ h₁
  one_mem' := ⟨Equiv.refl H.edges, fun _ _ ↦ Iff.rfl⟩
  inv_mem' h := multiHypergraphIso₀_symm h

@[simp, grind =] theorem mem_multiHypergraphAut₀_iff {V E : Type*}
    (H : MultiHypergraph V E) (π : Equiv.Perm H.verts) :
    π ∈ MultiHypergraphAut₀ H ↔ ∃ σ : Equiv.Perm H.edges,
      ∀ (e : H.edges) (v : H.verts), v.1 ∈ H.inc e.1 ↔ (π v).1 ∈ H.inc (σ e).1 := Iff.rfl

/-- Subgroup `S_H ≤ Equiv.Perm H.verts` of vertex permutations preserving incidence degrees. -/
def hgDegreeSubgroup {V E : Type*} (H : MultiHypergraph V E) : Subgroup (Equiv.Perm H.verts) :=
  fiberPermSubgroup (fun v : H.verts ↦ H.degree v.1)

/-- Subgroup of hyperedge permutations preserving hyperedge cardinalities. -/
def hgEdgeSizeSubgroup {V E : Type*} (H : MultiHypergraph V E) : Subgroup (Equiv.Perm H.edges) :=
  fiberPermSubgroup (fun e : H.edges ↦ (H.inc e.1).card)

@[simp] theorem mem_hgDegreeSubgroup {V E : Type*}
    (H : MultiHypergraph V E) (π : Equiv.Perm H.verts) :
    π ∈ hgDegreeSubgroup H ↔ ∀ v : H.verts, H.degree (π v).1 = H.degree v.1 := Iff.rfl

@[simp] theorem mem_hgEdgeSizeSubgroup {V E : Type*}
    (H : MultiHypergraph V E) (σ : Equiv.Perm H.edges) :
    σ ∈ hgEdgeSizeSubgroup H ↔ ∀ e : H.edges, (H.inc (σ e).1).card = (H.inc e.1).card := Iff.rfl

/-- Incident-edge bijection `H.incEdges v.1 ≃ H.incEdges (π v).1` induced by `(π, σ)`. -/
def incEdgesEquivOfPerm {V E : Type*} (H : MultiHypergraph V E)
    (π : Equiv.Perm H.verts) (σ : Equiv.Perm H.edges)
    (hσ : ∀ (e : H.edges) (v : H.verts), v.1 ∈ H.inc e.1 ↔ (π v).1 ∈ H.inc (σ e).1)
    (v : H.verts) : H.incEdges v.1 ≃ H.incEdges (π v).1 where
  toFun e := ⟨(σ ⟨e.1, (H.mem_incEdges_iff.mp e.2).1⟩).1, H.mem_incEdges_iff.mpr
    ⟨(σ _).2, (hσ ⟨e.1, (H.mem_incEdges_iff.mp e.2).1⟩ v).mp (H.mem_incEdges_iff.mp e.2).2⟩⟩
  invFun e' := ⟨(σ.symm ⟨e'.1, (H.mem_incEdges_iff.mp e'.2).1⟩).1, H.mem_incEdges_iff.mpr
    ⟨(σ.symm _).2, (hσ (σ.symm ⟨e'.1, (H.mem_incEdges_iff.mp e'.2).1⟩) v).mpr
      (by simpa using (H.mem_incEdges_iff.mp e'.2).2)⟩⟩
  left_inv e := Subtype.ext <| by simp
  right_inv e' := Subtype.ext <| by simp

/-- Every hypergraph automorphism preserves vertex incidence degrees: `Aut(H) ≤ S_H`. -/
theorem multiHypergraphAut₀_le_hgDegreeSubgroup {V E : Type*} (H : MultiHypergraph V E) :
    MultiHypergraphAut₀ H ≤ hgDegreeSubgroup H := by
  rintro π ⟨σ, hσ⟩ v; change H.degree (π v).1 = H.degree v.1
  rw [H.degree_def, H.degree_def, ← Fintype.card_coe, ← Fintype.card_coe]
  exact (Fintype.card_congr (incEdgesEquivOfPerm H π σ hσ v)).symm

/-- Hypergraph shuffle associated with `H` (Definition 5.1): uniform shuffle on `Aut(H)`. -/
def hypergraphShufflePMF {V E : Type*} (H : MultiHypergraph V E) : PMF (Equiv.Perm H.verts) :=
  uniformSubgroupPMF (MultiHypergraphAut₀ H)

lemma hypergraphShufflePMF_def {V E : Type*} (H : MultiHypergraph V E) :
    hypergraphShufflePMF H = uniformSubgroupPMF (MultiHypergraphAut₀ H) := rfl

theorem isUniformClosedShuffle_hypergraphShufflePMF {V E : Type*} (H : MultiHypergraph V E) :
    IsUniformClosedShuffle (hypergraphShufflePMF H) (MultiHypergraphAut₀ H) := rfl

end HypergraphBasics

/-! ### 2. Canonical carrier bridges (`Hypergraph` and `SimpleGraph`, Remark 5.3) -/

section CarrierBridges

/-- View a canonical `MultiHypergraph V E` as a Mathlib `Hypergraph V`. -/
def multiHypergraphToHypergraph {V E : Type*} (H : MultiHypergraph V E) : Hypergraph V where
  vertexSet := (H.verts : Set V)
  edgeSet := (fun e : H.edges ↦ (H.inc e.1 : Set V)) '' Set.univ
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨e, _, he⟩ ↦
    he ▸ Finset.coe_subset.mpr (H.inc_subset_verts e.2)

@[simp] theorem multiHypergraphToHypergraph_vertexSet {V E : Type*} (H : MultiHypergraph V E) :
    (multiHypergraphToHypergraph H).vertexSet = (H.verts : Set V) := rfl

@[simp] theorem multiHypergraphToHypergraph_edgeSet {V E : Type*} (H : MultiHypergraph V E) :
    (multiHypergraphToHypergraph H).edgeSet =
      (fun e : H.edges ↦ (H.inc e.1 : Set V)) '' Set.univ := rfl

/-- Automorphism group of a Mathlib set-hypergraph `H : Hypergraph V`. -/
def SetHypergraphAut {V : Type*} (H : Hypergraph V) : Subgroup (Equiv.Perm V) where
  carrier := {f : Equiv.Perm V |
    (∀ v : V, v ∈ H.vertexSet ↔ f v ∈ H.vertexSet) ∧
      (∀ s : Set V, s ∈ H.edgeSet ↔ f '' s ∈ H.edgeSet)}
  mul_mem' hf hg :=
    ⟨fun v ↦ (hg.1 v).trans (hf.1 _),
     fun s ↦ by rw [Equiv.Perm.coe_mul, Set.image_comp]; exact (hg.2 s).trans (hf.2 _)⟩
  one_mem' := ⟨fun _ ↦ Iff.rfl, fun s ↦ by simp⟩
  inv_mem' {f} hf :=
    ⟨fun v ↦ by simpa [Equiv.Perm.inv_def] using (hf.1 (f.symm v)).symm,
     fun s ↦ by
       have h := hf.2 (f.symm '' s)
       rw [show f '' (f.symm '' s) = s by ext x; simp] at h
       exact h.symm⟩

@[simp] theorem mem_setHypergraphAut_iff {V : Type*} (H : Hypergraph V) (π : Equiv.Perm V) :
    π ∈ SetHypergraphAut H ↔
      (∀ v : V, v ∈ H.vertexSet ↔ π v ∈ H.vertexSet) ∧
        (∀ s : Set V, s ∈ H.edgeSet ↔ π '' s ∈ H.edgeSet) := Iff.rfl

private lemma mem_map_permCongr_subtypeUnivEquiv {V : Type*} {s : Finset V}
    (hs : ∀ v : V, v ∈ s) (K : Subgroup (Equiv.Perm s)) (π : Equiv.Perm V) :
    π ∈ K.map (Equiv.permCongrHom (Equiv.subtypeUnivEquiv hs)).toMonoidHom ↔
      (Equiv.permCongrHom (Equiv.subtypeUnivEquiv hs)).symm π ∈ K := by
  let φ := Equiv.permCongrHom (Equiv.subtypeUnivEquiv hs)
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ h ▸ (φ.symm_apply_apply σ).symm ▸ hσ,
    fun h ↦ ⟨φ.symm π, h, φ.apply_symm_apply π⟩⟩

/-- For a simple hypergraph (`Set.InjOn H.inc H.edges`) on `H.verts = Finset.univ`,
`MultiHypergraphAut₀ H` coincides with `SetHypergraphAut (multiHypergraphToHypergraph H)`. -/
theorem multiHypergraphAut₀_eq_setHypergraphAut {V E : Type*} [Fintype V]
    (H : MultiHypergraph V E) (hverts : H.verts = Finset.univ) (hinj : Set.InjOn H.inc H.edges) :
    (MultiHypergraphAut₀ H).map (Equiv.permCongrHom
        (Equiv.subtypeUnivEquiv fun v ↦ hverts ▸ Finset.mem_univ v)).toMonoidHom =
      SetHypergraphAut (multiHypergraphToHypergraph H) := by
  classical
  let hmem : ∀ v : V, v ∈ H.verts := fun v ↦ hverts ▸ Finset.mem_univ v
  ext π; rw [mem_map_permCongr_subtypeUnivEquiv (s := H.verts) hmem, mem_multiHypergraphAut₀_iff,
    mem_setHypergraphAut_iff, multiHypergraphToHypergraph_vertexSet,
    multiHypergraphToHypergraph_edgeSet]
  simp only [Set.mem_image, Set.mem_univ, true_and]; constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v ↦ iff_of_true (Finset.mem_coe.mpr (hmem v))
      (Finset.mem_coe.mpr (hmem (π v))), fun s ↦ ?_⟩
    have himg : ∀ e : H.edges, π '' (H.inc e.1 : Set V) = (H.inc (σ e).1 : Set V) := fun e ↦ by
      ext x; simp only [Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ (hσ e ⟨u, hmem u⟩).mp hu,
        fun hx ↦ ⟨π.symm x, (hσ e ⟨π.symm x, hmem _⟩).mpr (by simpa using hx),
          π.apply_symm_apply x⟩⟩
    exact ⟨fun ⟨e, he⟩ ↦ ⟨σ e, he ▸ (himg e).symm⟩, fun ⟨e', he'⟩ ↦ ⟨σ.symm e',
      Set.image_injective.mpr π.injective (by rw [himg (σ.symm e'), Equiv.apply_symm_apply, he'])⟩⟩
  · rintro ⟨_, hπ⟩
    have hex₁ : ∀ e : H.edges, ∃ e' : H.edges, (H.inc e'.1 : Set V) = π '' (H.inc e.1 : Set V) :=
      fun e ↦ (hπ _).mp ⟨e, rfl⟩
    have hex₂ : ∀ e' : H.edges,
        ∃ e : H.edges, (H.inc e.1 : Set V) = π.symm '' (H.inc e'.1 : Set V) :=
      fun e' ↦ (hπ _).mpr ⟨e', by ext x; simp⟩
    refine ⟨{ toFun := fun e ↦ Classical.choose (hex₁ e)
              invFun := fun e' ↦ Classical.choose (hex₂ e')
              left_inv := fun e ↦ Subtype.ext <| hinj (Classical.choose (hex₂ _)).2 e.2 <|
                Finset.coe_injective <| by
                  rw [Classical.choose_spec (hex₂ _), Classical.choose_spec (hex₁ _)]; ext x; simp
              right_inv := fun e' ↦ Subtype.ext <| hinj (Classical.choose (hex₁ _)).2 e'.2 <|
                Finset.coe_injective <| by
                  rw [Classical.choose_spec (hex₁ _), Classical.choose_spec (hex₂ _)]
                  ext x; simp },
      fun e v ↦ by simpa [Set.mem_image, Finset.mem_coe] using
        (Set.ext_iff.mp (Classical.choose_spec (hex₁ e)) (π v.1)).symm⟩

/-- View an undirected `SimpleGraph V` as a symmetric `Quiver V` (Remark 5.3). -/
@[instance_reducible] def simpleGraphToSymmQuiver {V : Type*} (G : SimpleGraph V) : Quiver V where
  Hom u v := PLift (G.Adj u v)

/-- Sum of hyperedge sizes in `G.toMultiHypergraph` equals `2 * G.edgeFinset.card`. -/
theorem sum_card_toMultiHypergraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.toMultiHypergraph.edges, (G.toMultiHypergraph.inc e).card = 2 * G.edgeFinset.card := by
  rw [Finset.sum_congr rfl fun e he ↦ G.isUniform_toMultiHypergraph e he,
    Finset.sum_const, G.toMultiHypergraph_edges, smul_eq_mul, mul_comm]

/-- Vertex degrees in `G.toMultiHypergraph` match `G.degree` on a `SimpleGraph V`. -/
theorem toMultiHypergraph_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.toMultiHypergraph.degree v = G.degree v := by
  classical
  rw [MultiHypergraph.degree_def, ← SimpleGraph.card_neighborFinset_eq_degree]; symm
  refine Finset.card_bij (fun w _ ↦ s(v, w)) ?_ ?_ ?_
  · intro w hw
    have he : s(v, w) ∈ G.edgeFinset :=
      G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v w).mp hw))
    rw [MultiHypergraph.mem_incEdges_iff, G.toMultiHypergraph_edges,
      G.toMultiHypergraph_inc_of_mem he, Sym2.mem_toFinset]
    exact ⟨he, Sym2.mem_mk_left v w⟩
  · intro w₁ hw₁ w₂ _ heq
    exact (Sym2.eq_iff.mp heq).elim (fun h ↦ h.2)
      (fun h ↦ absurd h.2.symm (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v w₁).mp hw₁)))
  · intro e he; rw [MultiHypergraph.mem_incEdges_iff, G.toMultiHypergraph_edges] at he
    rw [G.toMultiHypergraph_inc_of_mem he.1, Sym2.mem_toFinset] at he
    induction e using Sym2.ind with | _ a b =>
      have hadj : G.Adj a b := G.mem_edgeFinset.mp he.1
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr hadj, rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr hadj.symm, Sym2.eq_swap⟩

/-- Directed edge count of `simpleGraphToSymmQuiver G` equals `2 * G.edgeFinset.card`. -/
theorem edgeCount_simpleGraphToSymmQuiver {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    @edgeCount V (simpleGraphToSymmQuiver G) _
      (fun u v ↦ inferInstanceAs (Fintype (PLift (G.Adj u v)))) = 2 * G.edgeFinset.card := by
  classical
  let instHom : ∀ u v : V, Fintype (@Quiver.Hom V (simpleGraphToSymmQuiver G) u v) :=
    fun u v ↦ inferInstanceAs (Fintype (PLift (G.Adj u v)))
  rw [← @sum_outDegree_eq_edgeCount V (simpleGraphToSymmQuiver G) _ instHom,
    ← G.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [@outDegree_eq_sum V (simpleGraphToSymmQuiver G) _ instHom v,
    ← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset,
    Set.toFinset_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs with h
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨h⟩, fun ⟨_⟩ ↦ rfl⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨h'⟩ ↦ h h'⟩

private lemma mem_map_multiHypergraphAut₀_simpleGraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (π : Equiv.Perm V) :
    π ∈ (MultiHypergraphAut₀ G.toMultiHypergraph).map (Equiv.permCongrHom
        (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v)).toMonoidHom ↔
      ∀ u v : V, G.Adj (π u) (π v) ↔ G.Adj u v := by
  refine (mem_map_permCongr_subtypeUnivEquiv (s := G.toMultiHypergraph.verts)
    (fun v ↦ Finset.mem_univ v) (MultiHypergraphAut₀ G.toMultiHypergraph) π).trans ?_
  rw [mem_multiHypergraphAut₀_iff]; constructor
  · rintro ⟨σ, hσ⟩
    have hfwd : ∀ (f : Equiv.Perm V) (τ : Equiv.Perm G.toMultiHypergraph.edges),
        (∀ (e : G.toMultiHypergraph.edges) (v : G.toMultiHypergraph.verts),
          v.1 ∈ G.toMultiHypergraph.inc e.1 ↔ f v.1 ∈ G.toMultiHypergraph.inc (τ e).1) →
        ∀ u v : V, G.Adj u v → G.Adj (f u) (f v) := by
      intro f τ hτ u v huv
      let e : G.toMultiHypergraph.edges := ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
      rcases hτe : τ e with ⟨e', he'⟩; have he'set : e' ∈ G.edgeSet := G.mem_edgeFinset.mp he'
      induction e' using Sym2.ind with | _ a b =>
        have hmem : ∀ x, x ∈ s(u, v) → f x ∈ (s(a, b) : Sym2 V).toFinset := fun x hx ↦ by
          have h := (hτ e ⟨x, Finset.mem_univ x⟩).mp
            (by rwa [G.toMultiHypergraph_inc_of_mem e.2, Sym2.mem_toFinset])
          rwa [hτe, G.toMultiHypergraph_inc_of_mem he'] at h
        have hu := hmem u (Sym2.mem_mk_left u v)
        have hv := hmem v (Sym2.mem_mk_right u v)
        simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with h | h <;>
          first | exact absurd h.symm (f.injective.ne (G.ne_of_adj huv))
                | (rw [h]; exact he'set) | (rw [h]; exact he'set.symm)
    have hinv : ∀ (e : G.toMultiHypergraph.edges) (v : G.toMultiHypergraph.verts),
        v.1 ∈ G.toMultiHypergraph.inc e.1 ↔ π.symm v.1 ∈ G.toMultiHypergraph.inc (σ.symm e).1 := by
      intro e v
      have h : π.symm v.1 ∈ G.toMultiHypergraph.inc (σ.symm e).1 ↔
          π (π.symm v.1) ∈ G.toMultiHypergraph.inc (σ (σ.symm e)).1 :=
        hσ (σ.symm e) ⟨π.symm v.1, Finset.mem_univ _⟩
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
      exact h.symm
    exact fun u v ↦ ⟨fun h ↦ by simpa using hfwd π.symm σ.symm hinv (π u) (π v) h, hfwd π σ hσ u v⟩
  · intro hadj
    refine ⟨
      { toFun := fun e ↦ ⟨e.1.map π, G.mem_edgeFinset.mpr <|
          Sym2.ind (fun u v h ↦ (hadj u v).mpr h) e.1 (G.mem_edgeFinset.mp e.2)⟩
        invFun := fun e ↦ ⟨e.1.map π.symm, G.mem_edgeFinset.mpr <|
          Sym2.ind (fun u v h ↦ (hadj (π.symm u) (π.symm v)).mp (by simpa using h))
            e.1 (G.mem_edgeFinset.mp e.2)⟩
        left_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| by induction e using Sym2.ind with | _ u v => simp
        right_inv := fun ⟨e, _⟩ ↦ Subtype.ext <| by
          induction e using Sym2.ind with | _ u v => simp },
      fun ⟨e, he⟩ ⟨v, _⟩ ↦ ?_⟩
    have he' : e.map π ∈ G.edgeFinset :=
      G.mem_edgeFinset.mpr (Sym2.ind (fun u v h ↦ (hadj u v).mpr h) e (G.mem_edgeFinset.mp he))
    change v ∈ G.toMultiHypergraph.inc e ↔ π v ∈ G.toMultiHypergraph.inc (e.map π)
    rw [G.toMultiHypergraph_inc_of_mem he, G.toMultiHypergraph_inc_of_mem he']
    induction e using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (congrArg π h)) (fun h ↦ Or.inr (congrArg π h)),
        fun h ↦ h.elim (fun h ↦ Or.inl (π.injective h)) (fun h ↦ Or.inr (π.injective h))⟩

/-- Remark 5.3: for any finite simple graph `G`, its hypergraph automorphism group coincides with
the quiver automorphism group of its symmetric directed multigraph. -/
theorem multiHypergraphAut₀_simpleGraph_eq_quiverAut₀ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (MultiHypergraphAut₀ G.toMultiHypergraph).map (Equiv.permCongrHom
        (Equiv.subtypeUnivEquiv fun v ↦ Finset.mem_univ v)).toMonoidHom =
      @QuiverAut₀ V (simpleGraphToSymmQuiver G) := by
  ext π; rw [mem_map_multiHypergraphAut₀_simpleGraph_iff,
    @mem_quiverAut₀_iff_homEquiv V (simpleGraphToSymmQuiver G)]
  exact ⟨fun hadj u v ↦ ⟨⟨fun h ↦ ⟨(hadj u v).mpr h.down⟩, fun h ↦ ⟨(hadj u v).mp h.down⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩⟩,
    fun he u v ↦ let ⟨e⟩ := he u v; ⟨fun h ↦ (e.symm ⟨h⟩).down, fun h ↦ (e ⟨h⟩).down⟩⟩

end CarrierBridges

/-! ### 3. Hypergraph shuffle protocol steps (1)–(8) and Remarks 5.2–5.3 -/

section ProtocolSteps

/-- Total number of cards required by the hypergraph shuffle protocol (Remark 5.2). -/
def hgProtocolCardCount {V E : Type*} (H : MultiHypergraph V E) : ℕ :=
  H.verts.card + ∑ e ∈ H.edges, (H.inc e).card

lemma hgProtocolCardCount_def {V E : Type*} (H : MultiHypergraph V E) :
    hgProtocolCardCount H = H.verts.card + ∑ e ∈ H.edges, (H.inc e).card := rfl

/-- Handshaking expression for `hgProtocolCardCount`: `|V| + ∑_{v ∈ V} deg(v)`. -/
theorem hgProtocolCardCount_eq_sum_degree {V E : Type*} (H : MultiHypergraph V E) :
    hgProtocolCardCount H = H.verts.card + ∑ v ∈ H.verts, H.degree v := by
  rw [hgProtocolCardCount, H.sum_degree_eq_sum_card_inc]

/-- Remark 5.3 / Table 1 card comparison: `|V| + 2|E|` cards on a `SimpleGraph V`. -/
theorem hgProtocolCardCount_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    hgProtocolCardCount G.toMultiHypergraph = Fintype.card V + 2 * G.edgeFinset.card := by
  rw [hgProtocolCardCount, G.toMultiHypergraph_verts, Finset.card_univ, sum_card_toMultiHypergraph]

/-- Raw number of pile-scramble shuffles (PSSs) in Remark 5.2: `ℓ + d' + n`. -/
def hgProtocolRawPSSCount {V E : Type*} (H : MultiHypergraph V E) : ℕ :=
  genPileScrambleClassCount (fun e : H.edges ↦ (H.inc e.1).card) +
    genPileScrambleClassCount (fun v : H.verts ↦ H.degree v.1) + H.verts.card

lemma hgProtocolRawPSSCount_def {V E : Type*} (H : MultiHypergraph V E) :
    hgProtocolRawPSSCount H =
      genPileScrambleClassCount (fun e : H.edges ↦ (H.inc e.1).card) +
        genPileScrambleClassCount (fun v : H.verts ↦ H.degree v.1) + H.verts.card := rfl

/-- Table 1 raw PSS count for an undirected graph `G` with at least one edge: `1 + d + |V|`. -/
theorem hgProtocolRawPSSCount_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    hgProtocolRawPSSCount G.toMultiHypergraph =
      1 + genPileScrambleClassCount (fun v ↦ G.degree v) + Fintype.card V := by
  rcases hne with ⟨e₀, he₀⟩
  have h1 : genPileScrambleClassCount
      (fun e : G.toMultiHypergraph.edges ↦ (G.toMultiHypergraph.inc e.1).card) = 1 := by
    rw [genPileScrambleClassCount_def, show (Finset.univ.image
        fun e : G.toMultiHypergraph.edges ↦ (G.toMultiHypergraph.inc e.1).card) = {2} by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨e, he⟩ ↦ he ▸ G.isUniform_toMultiHypergraph e.1 e.2,
        fun hx ↦ ⟨⟨e₀, he₀⟩, hx ▸ G.isUniform_toMultiHypergraph e₀ he₀⟩⟩, Finset.card_singleton]
  have h2 : genPileScrambleClassCount
      (fun v : G.toMultiHypergraph.verts ↦ G.toMultiHypergraph.degree v.1) =
      genPileScrambleClassCount (fun v ↦ G.degree v) := by
    rw [genPileScrambleClassCount_def, genPileScrambleClassCount_def, show (Finset.univ.image
        fun v : G.toMultiHypergraph.verts ↦ G.toMultiHypergraph.degree v.1) =
        Finset.univ.image (fun v ↦ G.degree v) by
      ext d; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.1, (toMultiHypergraph_degree_eq G v.1).symm.trans hv⟩,
        fun ⟨v, hv⟩ ↦ ⟨⟨v, Finset.mem_univ v⟩, (toMultiHypergraph_degree_eq G v).trans hv⟩⟩]
  rw [hgProtocolRawPSSCount, h1, h2, G.toMultiHypergraph_verts, Finset.card_univ]

/-- Number of nontrivial PSSs when skipping 1-pile classes and degree `≤ 1` vertices. -/
def hgProtocolNontrivialPSSCount {V E : Type*} (H : MultiHypergraph V E) : ℕ :=
  genPileScrambleNontrivialCount (fun e : H.edges ↦ (H.inc e.1).card) +
    genPileScrambleNontrivialCount (fun v : H.verts ↦ H.degree v.1) +
    (Finset.univ.filter fun v : H.verts ↦ 2 ≤ H.degree v.1).card

lemma hgProtocolNontrivialPSSCount_def {V E : Type*} (H : MultiHypergraph V E) :
    hgProtocolNontrivialPSSCount H =
      genPileScrambleNontrivialCount (fun e : H.edges ↦ (H.inc e.1).card) +
        genPileScrambleNontrivialCount (fun v : H.verts ↦ H.degree v.1) +
        (Finset.univ.filter fun v : H.verts ↦ 2 ≤ H.degree v.1).card := rfl

theorem hgProtocolNontrivialPSSCount_le_raw {V E : Type*} (H : MultiHypergraph V E) :
    hgProtocolNontrivialPSSCount H ≤ hgProtocolRawPSSCount H :=
  Nat.add_le_add (Nat.add_le_add (genPileScrambleNontrivialCount_le_classCount _)
    (genPileScrambleNontrivialCount_le_classCount _))
    (by simpa using Finset.card_filter_le (Finset.univ : Finset H.verts) fun v ↦ 2 ≤ H.degree v.1)

private theorem hg_uniformFintypePMF_map_fst {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] : (uniformFintypePMF (α × β)).map Prod.fst = uniformFintypePMF α := by
  classical
  ext a; rw [uniformFintypePMF_map_apply, uniformFintypePMF_apply, Fintype.card_prod]
  have hfilt : (Finset.univ.filter fun p : α × β ↦ p.1 = a) =
      ({a} : Finset α) ×ˢ (Finset.univ : Finset β) := by ext ⟨a', b'⟩; simp [eq_comm]
  have hb0 : (Fintype.card β : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [hfilt, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ, Nat.cast_mul,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
      (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc, mul_right_comm,
    ENNReal.mul_inv_cancel hb0 (ENNReal.natCast_ne_top _), one_mul]

private theorem hg_uniformFintypePMF_map_snd {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] : (uniformFintypePMF (α × β)).map Prod.snd = uniformFintypePMF β := by
  rw [show (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β from rfl,
    ← PMF.map_comp, uniformFintypePMF_map_equiv]
  exact hg_uniformFintypePMF_map_fst

instance instFintypeHgEdgeSizeSubgroup {V E : Type*} (H : MultiHypergraph V E) :
    Fintype (hgEdgeSizeSubgroup H) := Fintype.ofFinite _

instance instFintypeHgDegreeSubgroup {V E : Type*} (H : MultiHypergraph V E) :
    Fintype (hgDegreeSubgroup H) := Fintype.ofFinite _

/-- Joint randomness space of the hypergraph shuffle protocol. -/
abbrev HgProtocolRand {V E : Type*} (H : MultiHypergraph V E) :=
  hgEdgeSizeSubgroup H × (∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1))) × hgDegreeSubgroup H

/-- Joint uniform randomness distribution on `HgProtocolRand H`. -/
def hgProtocolPMF {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) :
    PMF (HgProtocolRand H) :=
  have _ : Nonempty (HgProtocolRand H) := ⟨⟨1, fun _ ↦ 1, 1⟩⟩
  uniformFintypePMF (HgProtocolRand H)

/-- Step (2) marginal distribution of `hgProtocolPMF H`. -/
theorem hgProtocolPMF_map_alpha {V E : Type*} [DecidableEq V] [DecidableEq E]
    (H : MultiHypergraph V E) :
    (hgProtocolPMF H).map (fun ω ↦ ω.1.1) =
      genPileScramblePMF (fun e : H.edges ↦ (H.inc e.1).card) := by
  have _ : Nonempty (hgEdgeSizeSubgroup H) := ⟨1⟩; have _ : Nonempty (hgDegreeSubgroup H) := ⟨1⟩
  rw [hgProtocolPMF, show (fun ω : HgProtocolRand H ↦ ω.1.1) = Subtype.val ∘ Prod.fst from rfl,
    ← PMF.map_comp, hg_uniformFintypePMF_map_fst, map_subtype_uniformFintypePMF]
  exact (genPileScramblePMF_eq_uniformSubgroupPMF (fun e : H.edges ↦ (H.inc e.1).card)).symm

/-- Step (4) marginal distribution of `hgProtocolPMF H`. -/
theorem hgProtocolPMF_map_rho {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) :
    (hgProtocolPMF H).map (fun ω ↦ ω.2.1) =
      piPMF fun v : H.verts ↦ uniformFintypePMF (Equiv.Perm (Fin (H.degree v.1))) := by
  have _ : Nonempty (hgEdgeSizeSubgroup H) := ⟨1⟩; have _ : Nonempty (hgDegreeSubgroup H) := ⟨1⟩
  rw [hgProtocolPMF, show (fun ω : HgProtocolRand H ↦ ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
    ← PMF.map_comp, hg_uniformFintypePMF_map_snd, hg_uniformFintypePMF_map_fst,
    piPMF_uniformFintypePMF]

/-- Step (5) marginal distribution of `hgProtocolPMF H`. -/
theorem hgProtocolPMF_map_beta {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) :
    (hgProtocolPMF H).map (fun ω ↦ ω.2.2.1) =
      genPileScramblePMF (fun v : H.verts ↦ H.degree v.1) := by
  have _ : Nonempty (hgEdgeSizeSubgroup H) := ⟨1⟩; have _ : Nonempty (hgDegreeSubgroup H) := ⟨1⟩
  rw [hgProtocolPMF,
    show (fun ω : HgProtocolRand H ↦ ω.2.2.1) = Subtype.val ∘ (Prod.snd ∘ Prod.snd) from rfl,
    ← PMF.map_comp, ← PMF.map_comp, hg_uniformFintypePMF_map_snd, hg_uniformFintypePMF_map_snd,
    map_subtype_uniformFintypePMF]
  exact (genPileScramblePMF_eq_uniformSubgroupPMF (fun v : H.verts ↦ H.degree v.1)).symm

/-- Canonical equivalence between incident hyperedges `H.incEdges v.1` and `Fin (H.degree v.1)`. -/
def incEdgeEquivFin {V E : Type*} (H : MultiHypergraph V E) (v : H.verts) :
    H.incEdges v.1 ≃ Fin (H.degree v.1) :=
  Fintype.equivFinOfCardEq ((Fintype.card_coe (H.incEdges v.1)).trans (H.degree_def v.1).symm)

/-- Incident hyperedge symbols in `vertex'[v]` after Steps (3)–(4). -/
def incEdgeSymbols {V E : Type*} (H : MultiHypergraph V E)
    (α : hgEdgeSizeSubgroup H) (ρ : ∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1)))
    (v : H.verts) (r : Fin (H.degree v.1)) : H.edges :=
  let e := (incEdgeEquivFin H v).symm (ρ v r)
  α.1 ⟨e.1, (MultiHypergraph.mem_incEdges_iff.mp e.2).1⟩

lemma incEdgeSymbols_def {V E : Type*} (H : MultiHypergraph V E)
    (α : hgEdgeSizeSubgroup H) (ρ : ∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1)))
    (v : H.verts) (r : Fin (H.degree v.1)) :
    incEdgeSymbols H α ρ v r =
      α.1 ⟨((incEdgeEquivFin H v).symm (ρ v r)).1,
        (MultiHypergraph.mem_incEdges_iff.mp
          ((incEdgeEquivFin H v).symm (ρ v r)).2).1⟩ := rfl

/-- Visible opened-card trace in Steps (5)–(6). -/
def hgProtocolTrace {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (w : H.verts) : Fin (H.degree w.1) → H.edges :=
  fun r ↦ incEdgeSymbols H ω.1 ω.2.1 (ω.2.2.1 w) (Fin.cast (ω.2.2.2 w).symm r)

@[simp] theorem hgProtocolTrace_apply {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (w : H.verts) (r : Fin (H.degree w.1)) :
    hgProtocolTrace H ω w r =
      incEdgeSymbols H ω.1 ω.2.1 (ω.2.2.1 w) (Fin.cast (ω.2.2.2 w).symm r) := rfl

/-- Reconstructed hypergraph `H'` defined in Step (7) from a visible opened-card trace `tr`. -/
def openedMultiHypergraphOfTrace {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) : MultiHypergraph V E := by
  classical
  refine
    { verts := H.verts, edges := H.edges
      inc := fun j ↦ if hj : j ∈ H.edges then
        (H.verts.attach.filter fun w : H.verts ↦
          ∃ r : Fin (H.degree w.1), tr w r = ⟨j, hj⟩).image Subtype.val else ∅
      inc_subset_verts := fun j hj v hv ↦ by
        simp only [hj, ↓reduceDIte, Finset.mem_image] at hv
        rcases hv with ⟨w, _, rfl⟩
        exact w.2
      inc_eq_empty_of_notMem := fun j hj ↦ dite_eq_right hj }

@[simp] theorem openedMultiHypergraphOfTrace_verts {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) :
    (openedMultiHypergraphOfTrace H tr).verts = H.verts := rfl

@[simp] theorem openedMultiHypergraphOfTrace_edges {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) :
    (openedMultiHypergraphOfTrace H tr).edges = H.edges := rfl

theorem mem_openedMultiHypergraphOfTrace_inc {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) (j : E) (v : V) :
    v ∈ (openedMultiHypergraphOfTrace H tr).inc j ↔
      ∃ (hv : v ∈ H.verts) (hj : j ∈ H.edges) (r : Fin (H.degree v)),
        tr ⟨v, hv⟩ r = ⟨j, hj⟩ := by
  classical
  change v ∈ (if hj : j ∈ H.edges then (H.verts.attach.filter fun w : H.verts ↦
    ∃ r : Fin (H.degree w.1), tr w r = ⟨j, hj⟩).image Subtype.val else ∅) ↔ _
  split_ifs with hj
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨fun ⟨⟨w, hw⟩, ⟨r, hr⟩, h⟩ ↦ h ▸ ⟨hw, hj, r, hr⟩,
      fun ⟨hv, _, r, hr⟩ ↦ ⟨⟨v, hv⟩, ⟨r, hr⟩, rfl⟩⟩
  · simp [hj]

@[simp] theorem mem_openedMultiHypergraphOfTrace_inc_coe {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) (j : H.edges) (w : H.verts) :
    w.1 ∈ (openedMultiHypergraphOfTrace H tr).inc j.1 ↔ ∃ r : Fin (H.degree w.1), tr w r = j :=
  (mem_openedMultiHypergraphOfTrace_inc H tr j.1 w.1).trans
    ⟨fun ⟨_, _, r, hr⟩ ↦ ⟨r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨w.2, j.2, r, hr⟩⟩

/-- Reconstructed hypergraph `H'` at Step (7) for randomness `ω`. -/
def openedMultiHypergraph {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) : MultiHypergraph V E :=
  openedMultiHypergraphOfTrace H (hgProtocolTrace H ω)

@[simp] theorem openedMultiHypergraph_verts {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) : (openedMultiHypergraph H ω).verts = H.verts := rfl

@[simp] theorem openedMultiHypergraph_edges {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) : (openedMultiHypergraph H ω).edges = H.edges := rfl

theorem mem_openedMultiHypergraph_inc {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (j : H.edges) (w : H.verts) :
    w.1 ∈ (openedMultiHypergraph H ω).inc j.1 ↔ (ω.2.2.1 w).1 ∈ H.inc (ω.1.1.symm j).1 := by
  rw [openedMultiHypergraph, mem_openedMultiHypergraphOfTrace_inc_coe]
  simp only [hgProtocolTrace_apply, incEdgeSymbols]; constructor
  · rintro ⟨r, hr⟩
    let eSub := (incEdgeEquivFin H (ω.2.2.1 w)).symm
      (ω.2.1 (ω.2.2.1 w) (Fin.cast (ω.2.2.2 w).symm r))
    exact (congrArg Subtype.val ((ω.1.1.symm_apply_eq.mpr hr.symm).symm) :
      eSub.1 = (ω.1.1.symm j).1) ▸ (MultiHypergraph.mem_incEdges_iff.mp eSub.2).2
  · intro hv
    let eSub : H.incEdges (ω.2.2.1 w).1 :=
      ⟨(ω.1.1.symm j).1, MultiHypergraph.mem_incEdges_iff.mpr ⟨(ω.1.1.symm j).2, hv⟩⟩
    let k : Fin (H.degree (ω.2.2.1 w).1) :=
      (ω.2.1 (ω.2.2.1 w)).symm (incEdgeEquivFin H (ω.2.2.1 w) eSub)
    refine ⟨k.cast (ω.2.2.2 w), ?_⟩
    have h1 : (incEdgeEquivFin H (ω.2.2.1 w)).symm
        (ω.2.1 (ω.2.2.1 w) (Fin.cast (ω.2.2.2 w).symm (k.cast (ω.2.2.2 w)))) = eSub := by
      simp [k]
    have h2 : (⟨((incEdgeEquivFin H (ω.2.2.1 w)).symm
        (ω.2.1 (ω.2.2.1 w) (Fin.cast (ω.2.2.2 w).symm (k.cast (ω.2.2.2 w))))).1,
        (MultiHypergraph.mem_incEdges_iff.mp ((incEdgeEquivFin H (ω.2.2.1 w)).symm
          (ω.2.1 (ω.2.2.1 w) (Fin.cast (ω.2.2.2 w).symm (k.cast (ω.2.2.2 w))))).2).1⟩ :
        H.edges) = ω.1.1.symm j :=
      Subtype.ext (congrArg (fun s : H.incEdges (ω.2.2.1 w).1 ↦ s.1) h1)
    rw [h2, ω.1.1.apply_symm_apply]

/-- Explicit characterization of the reconstructed hyperedges at Step (7):
`\widetilde{e_j} = β⁻¹(e_{α⁻¹(j)})`. -/
theorem openedMultiHypergraph_inc_eq {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (j : H.edges) :
    (openedMultiHypergraph H ω).inc j.1 =
      H.toVertFinset ((H.toSubFinset (H.inc (ω.1.1.symm j).1)).map ω.2.2.1.symm.toEmbedding) := by
  ext w; simp only [H.mem_toVertFinset_iff, Finset.mem_map, H.mem_toSubFinset_iff,
    Equiv.coe_toEmbedding]
  exact ⟨fun hw ↦ let hwV := (openedMultiHypergraph H ω).inc_subset_verts j.2 hw
      ⟨hwV, ω.2.2.1 ⟨w, hwV⟩, (mem_openedMultiHypergraph_inc H ω j ⟨w, hwV⟩).mp hw,
        ω.2.2.1.symm_apply_apply ⟨w, hwV⟩⟩,
    fun ⟨hwV, _, hv, hvw⟩ ↦ (mem_openedMultiHypergraph_inc H ω j ⟨w, hwV⟩).mpr
      (((Equiv.symm_apply_eq ω.2.2.1).mp hvw) ▸ hv)⟩

/-- At Step (7), `β⁻¹` (`ω.2.2.1.symm`) is a hypergraph isomorphism `H → H'` witnessed by `α`. -/
theorem step7_hg_mem_iso₀ {V E : Type*} (H : MultiHypergraph V E) (ω : HgProtocolRand H) :
    ω.2.2.1.symm ∈ MultiHypergraphIso₀ H (openedMultiHypergraph H ω) :=
  ⟨ω.1.1, fun e v ↦ ((mem_openedMultiHypergraph_inc H ω (ω.1.1 e) (ω.2.2.1.symm v)).trans
    (by simp)).symm⟩

/-- Set of hypergraph isomorphisms `ψ : H → H'` from `H` to `openedMultiHypergraphOfTrace H tr`. -/
def step8HgIsoSet {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) : Set (Equiv.Perm H.verts) :=
  MultiHypergraphIso₀ H (openedMultiHypergraphOfTrace H tr)

/-- Deterministic Step (8) choice of a hypergraph isomorphism `ψ₀ : H → H'`. -/
def chooseStep8HgIso {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) : Equiv.Perm H.verts := by
  classical
  exact if h : (step8HgIsoSet H tr).Nonempty then Classical.choose h else 1

theorem chooseStep8HgIso_mem_step8HgIsoSet {V E : Type*} (H : MultiHypergraph V E)
    (tr : ∀ w : H.verts, Fin (H.degree w.1) → H.edges) (hne : (step8HgIsoSet H tr).Nonempty) :
    chooseStep8HgIso H tr ∈ step8HgIsoSet H tr := by
  classical
  change (if h : (step8HgIsoSet H tr).Nonempty then Classical.choose h else 1) ∈ step8HgIsoSet H tr
  rw [dite_eq_left hne]; exact Classical.choose_spec hne

theorem chooseStep8HgIso_mem_iso₀ {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) :
    chooseStep8HgIso H (hgProtocolTrace H ω) ∈ MultiHypergraphIso₀ H (openedMultiHypergraph H ω) :=
  chooseStep8HgIso_mem_step8HgIsoSet H (hgProtocolTrace H ω) ⟨ω.2.2.1.symm, step7_hg_mem_iso₀ H ω⟩

/-- Net hypergraph automorphism `ψ₀⁻¹ * β⁻¹ ∈ Aut(H)` for a Step (8) selector `sel`. -/
def hgProtocolOutPermOf {V E : Type*} (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr)
    (ω : HgProtocolRand H) : MultiHypergraphAut₀ H :=
  ⟨(sel (hgProtocolTrace H ω)).symm * ω.2.2.1.symm,
    have h7 : ω.2.2.1.symm ∈ step8HgIsoSet H (hgProtocolTrace H ω) := step7_hg_mem_iso₀ H ω
    multiHypergraphIso₀_trans (H' := openedMultiHypergraphOfTrace H (hgProtocolTrace H ω))
      h7 (multiHypergraphIso₀_symm (hsel (hgProtocolTrace H ω) ⟨ω.2.2.1.symm, h7⟩))⟩

@[simp] theorem coe_hgProtocolOutPermOf {V E : Type*} (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr)
    (ω : HgProtocolRand H) :
    (hgProtocolOutPermOf H sel hsel ω).1 = (sel (hgProtocolTrace H ω)).symm * ω.2.2.1.symm := rfl

/-- Output card sequence `z` produced in Step (8) for a deterministic selector `sel`. -/
def hgProtocolOutCardOf {Card V E : Type*} (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (ω : HgProtocolRand H) (x : H.verts → Card) : H.verts → Card :=
  permAction (sel (hgProtocolTrace H ω)).symm (permAction ω.2.2.1.symm x)

lemma hgProtocolOutCardOf_def {Card V E : Type*} (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (ω : HgProtocolRand H) (x : H.verts → Card) :
    hgProtocolOutCardOf H sel ω x =
      permAction (sel (hgProtocolTrace H ω)).symm (permAction ω.2.2.1.symm x) := rfl

theorem hgProtocolOutCardOf_eq_permAction {Card V E : Type*} (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr)
    (ω : HgProtocolRand H) (x : H.verts → Card) :
    hgProtocolOutCardOf H sel ω x = permAction (hgProtocolOutPermOf H sel hsel ω).1 x := by
  rw [hgProtocolOutCardOf, hgProtocolOutPermOf, permAction_mul]

/-- Net hypergraph automorphism `ψ₀⁻¹ * β⁻¹ ∈ Aut(H)` using `chooseStep8HgIso H`. -/
def hgProtocolOutPerm {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) : MultiHypergraphAut₀ H :=
  hgProtocolOutPermOf H (chooseStep8HgIso H) (chooseStep8HgIso_mem_step8HgIsoSet H) ω

@[simp] theorem coe_hgProtocolOutPerm {V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) :
    (hgProtocolOutPerm H ω).1 = (chooseStep8HgIso H (hgProtocolTrace H ω)).symm * ω.2.2.1.symm :=
  rfl

/-- Output card sequence `z` produced in Step (8) using `chooseStep8HgIso H`. -/
def hgProtocolOutCard {Card V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (x : H.verts → Card) : H.verts → Card :=
  hgProtocolOutCardOf H (chooseStep8HgIso H) ω x

lemma hgProtocolOutCard_def {Card V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (x : H.verts → Card) :
    hgProtocolOutCard H ω x = hgProtocolOutCardOf H (chooseStep8HgIso H) ω x := rfl

theorem hgProtocolOutCard_eq_permAction {Card V E : Type*} (H : MultiHypergraph V E)
    (ω : HgProtocolRand H) (x : H.verts → Card) :
    hgProtocolOutCard H ω x = permAction (hgProtocolOutPerm H ω).1 x :=
  hgProtocolOutCardOf_eq_permAction H _ (chooseStep8HgIso_mem_step8HgIsoSet H) ω x

end ProtocolSteps

/-! ### 4. Correctness and security (Subsection 5.4) -/

section CorrectnessAndSecurity

/-- Witness hyperedge permutation `σ_g : Equiv.Perm H.edges` accompanying `g`. -/
def autHyperedgePerm {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) : Equiv.Perm H.edges := Classical.choose g.2

lemma autHyperedgePerm_spec {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (e : H.edges) (v : H.verts) :
    v.1 ∈ H.inc e.1 ↔ (g.1 v).1 ∈ H.inc (autHyperedgePerm H g e).1 :=
  Classical.choose_spec g.2 e v

lemma autHyperedgePerm_mem_hgEdgeSizeSubgroup {V E : Type*}
    (H : MultiHypergraph V E) (g : MultiHypergraphAut₀ H) :
    autHyperedgePerm H g ∈ hgEdgeSizeSubgroup H := by
  intro e; dsimp only; symm
  rw [← Fintype.card_coe (H.inc e.1), ← Fintype.card_coe (H.inc (autHyperedgePerm H g e).1)]
  exact Fintype.card_congr
    { toFun := fun v ↦ ⟨(g.1 ⟨v.1, H.inc_subset_verts e.2 v.2⟩).1,
        (autHyperedgePerm_spec H g e ⟨v.1, H.inc_subset_verts e.2 v.2⟩).mp v.2⟩
      invFun := fun v' ↦
        ⟨(g.1.symm ⟨v'.1, H.inc_subset_verts (autHyperedgePerm H g e).2 v'.2⟩).1,
          (autHyperedgePerm_spec H g e
            (g.1.symm ⟨v'.1, H.inc_subset_verts (autHyperedgePerm H g e).2 v'.2⟩)).mpr (by simp)⟩
      left_inv := fun v ↦ Subtype.ext <| by simp
      right_inv := fun v' ↦ Subtype.ext <| by simp }

/-- Bijection between incident hyperedges at `v` and at `g v` induced by `g`. -/
def incEdgeEquiv {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (v : H.verts) : H.incEdges v.1 ≃ H.incEdges (g.1 v).1 :=
  incEdgesEquivOfPerm H g.1 (autHyperedgePerm H g) (autHyperedgePerm_spec H g) v

/-- Bijection between incident-hyperedge indices at `v` and at `g v` induced by `g`. -/
def incEdgeFinEquiv {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (v : H.verts) :
    Fin (H.degree v.1) ≃ Fin (H.degree (g.1 v).1) :=
  (incEdgeEquivFin H v).symm.trans ((incEdgeEquiv H g v).trans (incEdgeEquivFin H (g.1 v)))

private lemma incEdgeFinEquiv_edge {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (v : H.verts) (r : Fin (H.degree v.1)) :
    ((incEdgeEquivFin H (g.1 v)).symm (incEdgeFinEquiv H g v r)).1 =
      (autHyperedgePerm H g ⟨((incEdgeEquivFin H v).symm r).1,
        (MultiHypergraph.mem_incEdges_iff.mp ((incEdgeEquivFin H v).symm r).2).1⟩).1 := by
  dsimp only [incEdgeFinEquiv, Equiv.trans_apply]; rw [Equiv.symm_apply_apply]; rfl

/-- Bijection between incident-hyperedge indices at `g⁻¹ u` and at `u`. -/
def incEdgeFinEquivAt {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (u : H.verts) :
    Fin (H.degree (g.1.symm u).1) ≃ Fin (H.degree u.1) :=
  (incEdgeFinEquiv H g (g.1.symm u)).trans
    (finCongr (congrArg (fun x : H.verts ↦ H.degree x.1) (g.1.apply_symm_apply u)))

lemma hgDegree_apply_aut {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (v : H.verts) : H.degree (g.1 v).1 = H.degree v.1 :=
  multiHypergraphAut₀_le_hgDegreeSubgroup H g.2 v

lemma hgDegree_symm_apply {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (u : H.verts) : H.degree u.1 = H.degree (g.1.symm u).1 :=
  (congrArg (fun x : H.verts ↦ H.degree x.1) (g.1.apply_symm_apply u)).symm.trans
    (hgDegree_apply_aut H g (g.1.symm u))

private lemma incEdgeFinEquiv_congr_left {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (ρ : ∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1)))
    {x v : H.verts} (hx : x = v) (hfx : g.1 x = g.1 v)
    (hd₁ : H.degree (g.1 v).1 = H.degree x.1) (hd₂ : H.degree v.1 = H.degree (g.1 v).1) :
    (finCongr hd₂).trans (((finCongr hd₁).trans ((ρ x).trans ((incEdgeFinEquiv H g x).trans
      (finCongr (congrArg (fun y : H.verts ↦ H.degree y.1) hfx))))).trans
      (incEdgeFinEquiv H g v).symm) = ρ v := by
  subst hx; ext k; simp [Equiv.trans_apply, finCongr_apply, Fin.cast_cast]

private lemma incEdgeFinEquiv_congr_right {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (ρ' : ∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1)))
    {x u : H.verts} (hx : g.1 x = u)
    (hd₁ : H.degree u.1 = H.degree x.1) (hd₂ : H.degree x.1 = H.degree (g.1 x).1) :
    (finCongr hd₁).trans (((finCongr hd₂).trans
      ((ρ' (g.1 x)).trans (incEdgeFinEquiv H g x).symm)).trans ((incEdgeFinEquiv H g x).trans
        (finCongr (congrArg (fun y : H.verts ↦ H.degree y.1) hx)))) = ρ' u := by
  subst hx; ext k; simp [Equiv.trans_apply, finCongr_apply, Fin.cast_cast]

/-- Right action of `MultiHypergraphAut₀ H` on `HgProtocolRand H`. -/
def hgProtocolAct {V E : Type*} (H : MultiHypergraph V E) (g : MultiHypergraphAut₀ H) :
    HgProtocolRand H ≃ HgProtocolRand H where
  toFun ω := ⟨ω.1 * ⟨(autHyperedgePerm H g)⁻¹,
      (hgEdgeSizeSubgroup H).inv_mem (autHyperedgePerm_mem_hgEdgeSizeSubgroup H g)⟩,
    fun u ↦ (finCongr (hgDegree_symm_apply H g u)).trans
      ((ω.2.1 (g.1.symm u)).trans (incEdgeFinEquivAt H g u)),
    ⟨g.1, multiHypergraphAut₀_le_hgDegreeSubgroup H g.2⟩ * ω.2.2⟩
  invFun ω' := ⟨ω'.1 * ⟨autHyperedgePerm H g, autHyperedgePerm_mem_hgEdgeSizeSubgroup H g⟩,
    fun v ↦ (finCongr (hgDegree_apply_aut H g v).symm).trans
      ((ω'.2.1 (g.1 v)).trans (incEdgeFinEquiv H g v).symm),
    ⟨g.1⁻¹, (hgDegreeSubgroup H).inv_mem
      (multiHypergraphAut₀_le_hgDegreeSubgroup H g.2)⟩ * ω'.2.2⟩
  left_inv := fun ⟨α, ρ, β⟩ ↦ by
    exact Prod.ext (Subtype.ext (inv_mul_cancel_right α.1 _))
      (Prod.ext (funext fun v ↦ incEdgeFinEquiv_congr_left H g ρ (g.1.symm_apply_apply v)
        (g.1.apply_symm_apply (g.1 v)) _ _) (Subtype.ext (inv_mul_cancel_left g.1 β.1)))
  right_inv := fun ⟨α', ρ', β'⟩ ↦ by
    exact Prod.ext (Subtype.ext (mul_inv_cancel_right α'.1 _))
      (Prod.ext (funext fun u ↦ incEdgeFinEquiv_congr_right H g ρ' (g.1.apply_symm_apply u) _ _)
        (Subtype.ext (mul_inv_cancel_left g.1 β'.1)))

private lemma incEdgeFinEquivAt_trans_apply {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (ρ : ∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1)))
    {x v : H.verts} (hx : x = v) (hfx : g.1 x = g.1 v)
    (hd₁ : H.degree (g.1 v).1 = H.degree x.1) (hd₂ : H.degree (g.1 v).1 = H.degree v.1)
    (r : Fin (H.degree v.1)) :
    ((finCongr hd₁).trans ((ρ x).trans ((incEdgeFinEquiv H g x).trans
      (finCongr (congrArg (fun y : H.verts ↦ H.degree y.1) hfx))))) (r.cast hd₂.symm) =
    incEdgeFinEquiv H g v (ρ v r) := by
  subst hx; simp [Equiv.trans_apply, finCongr_apply, Fin.cast_cast]

private lemma incEdgeSymbols_act {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (α : hgEdgeSizeSubgroup H)
    (ρ : ∀ v : H.verts, Equiv.Perm (Fin (H.degree v.1))) (v : H.verts)
    (hd : H.degree (g.1 v).1 = H.degree v.1) (r : Fin (H.degree v.1)) :
    incEdgeSymbols H (α * ⟨(autHyperedgePerm H g)⁻¹,
        (hgEdgeSizeSubgroup H).inv_mem (autHyperedgePerm_mem_hgEdgeSizeSubgroup H g)⟩)
      (fun u ↦ (finCongr (hgDegree_symm_apply H g u)).trans
        ((ρ (g.1.symm u)).trans (incEdgeFinEquivAt H g u)))
      (g.1 v) (r.cast hd.symm) = incEdgeSymbols H α ρ v r := by
  simp only [incEdgeSymbols, Subgroup.coe_mul, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.Perm.inv_def]; congr 1
  have hinner : ((incEdgeEquivFin H (g.1 v)).symm
      (((finCongr (hgDegree_symm_apply H g (g.1 v))).trans
        ((ρ (g.1.symm (g.1 v))).trans (incEdgeFinEquivAt H g (g.1 v)))) (r.cast hd.symm))).1 =
      (autHyperedgePerm H g ⟨((incEdgeEquivFin H v).symm (ρ v r)).1,
        (MultiHypergraph.mem_incEdges_iff.mp ((incEdgeEquivFin H v).symm (ρ v r)).2).1⟩).1 := by
    dsimp only [incEdgeFinEquivAt]
    rw [incEdgeFinEquivAt_trans_apply H g ρ (g.1.symm_apply_apply v)
      (g.1.apply_symm_apply (g.1 v)) _ hd r]
    exact incEdgeFinEquiv_edge H g v (ρ v r)
  rw [show (⟨_, _⟩ : H.edges) = autHyperedgePerm H g ⟨((incEdgeEquivFin H v).symm (ρ v r)).1,
    (MultiHypergraph.mem_incEdges_iff.mp ((incEdgeEquivFin H v).symm (ρ v r)).2).1⟩ from
    Subtype.ext hinner, Equiv.symm_apply_apply]

/-- The visible opened-card trace at Step (6) is invariant under `hgProtocolAct`. -/
theorem hgProtocolTrace_act {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (ω : HgProtocolRand H) :
    hgProtocolTrace H (hgProtocolAct H g ω) = hgProtocolTrace H ω := by
  funext w r; rcases ω with ⟨α, ρ, β⟩; dsimp only [hgProtocolTrace, hgProtocolAct]
  have hd : H.degree (g.1 (β.1 w)).1 = H.degree (β.1 w).1 :=
    multiHypergraphAut₀_le_hgDegreeSubgroup H g.2 (β.1 w)
  rw [show (r.cast ((hgDegreeSubgroup H).mul_mem
      (multiHypergraphAut₀_le_hgDegreeSubgroup H g.2) β.2 w).symm) =
      (r.cast (β.2 w).symm).cast hd.symm by simp [Fin.cast_cast]]
  exact incEdgeSymbols_act H g α ρ (β.1 w) hd (r.cast (β.2 w).symm)

/-- The output hypergraph automorphism is right-equivariant under `hgProtocolAct` for any
deterministic Step (8) selector `sel`. -/
theorem hgProtocolOutPermOf_act {V E : Type*} (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr)
    (g : MultiHypergraphAut₀ H) (ω : HgProtocolRand H) :
    hgProtocolOutPermOf H sel hsel (hgProtocolAct H g ω) =
      hgProtocolOutPermOf H sel hsel ω * g⁻¹ := by
  apply Subtype.ext
  change (sel (hgProtocolTrace H (hgProtocolAct H g ω))).symm * (g.1 * ω.2.2.1).symm =
    ((sel (hgProtocolTrace H ω)).symm * ω.2.2.1.symm) * g.1⁻¹
  rw [hgProtocolTrace_act]; simp only [← Equiv.Perm.inv_def, mul_inv_rev, mul_assoc]

/-- The default output hypergraph automorphism is right-equivariant under `hgProtocolAct`. -/
theorem hgProtocolOutPerm_act {V E : Type*} (H : MultiHypergraph V E)
    (g : MultiHypergraphAut₀ H) (ω : HgProtocolRand H) :
    hgProtocolOutPerm H (hgProtocolAct H g ω) = hgProtocolOutPerm H ω * g⁻¹ :=
  hgProtocolOutPermOf_act H (chooseStep8HgIso H) (chooseStep8HgIso_mem_step8HgIsoSet H) g ω

/-- Correctness of the hypergraph shuffle protocol (Subsection 5.4) for any selector `sel`. -/
theorem hgProtocol_isCorrect_of_selector {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr) :
    (hgProtocolPMF H).map (fun ω ↦ (hgProtocolOutPermOf H sel hsel ω).1) =
      hypergraphShufflePMF H := by
  classical
  let _ := Fintype.ofFinite (MultiHypergraphAut₀ H)
  have _ : Nonempty (HgProtocolRand H) := ⟨⟨1, fun _ ↦ 1, 1⟩⟩
  obtain ⟨hmap, _⟩ := uniform_and_areIndependentPMF_of_trace_equivariant
    (hgProtocolTrace H) (hgProtocolOutPermOf H sel hsel) (hgProtocolAct H)
    (hgProtocolTrace_act H) (hgProtocolOutPermOf_act H sel hsel)
  rw [hgProtocolPMF, show (fun ω : HgProtocolRand H ↦ (hgProtocolOutPermOf H sel hsel ω).1) =
    Subtype.val ∘ hgProtocolOutPermOf H sel hsel from rfl, ← PMF.map_comp, hmap,
    hypergraphShufflePMF]
  exact map_subtype_uniformFintypePMF (MultiHypergraphAut₀ H)

/-- Security of the hypergraph shuffle protocol (Subsection 5.4) for any selector `sel`. -/
theorem hgProtocol_isSecure_of_selector {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr) :
    AreIndependentPMF (hgProtocolPMF H)
      (fun ω ↦ (hgProtocolOutPermOf H sel hsel ω).1) (hgProtocolTrace H) := by
  classical
  let _ := Fintype.ofFinite (MultiHypergraphAut₀ H)
  have _ : Nonempty (HgProtocolRand H) := ⟨⟨1, fun _ ↦ 1, 1⟩⟩
  exact (uniform_and_areIndependentPMF_of_trace_equivariant
    (hgProtocolTrace H) (hgProtocolOutPermOf H sel hsel) (hgProtocolAct H)
    (hgProtocolTrace_act H) (hgProtocolOutPermOf_act H sel hsel)).2.comp Subtype.val id

/-- Measure-theoretic `ProbabilityTheory.IndepFun` security corollary for any selector `sel`. -/
theorem hgProtocol_indepFun_of_selector {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    (sel : (∀ w : H.verts, Fin (H.degree w.1) → H.edges) → Equiv.Perm H.verts)
    (hsel : ∀ tr, (step8HgIsoSet H tr).Nonempty → sel tr ∈ step8HgIsoSet H tr)
    [MeasurableSpace (HgProtocolRand H)] [MeasurableSingletonClass (HgProtocolRand H)]
    [MeasurableSpace (Equiv.Perm H.verts)] [MeasurableSingletonClass (Equiv.Perm H.verts)]
    [MeasurableSpace (∀ w : H.verts, Fin (H.degree w.1) → H.edges)]
    [MeasurableSingletonClass (∀ w : H.verts, Fin (H.degree w.1) → H.edges)] :
    ProbabilityTheory.IndepFun (fun ω ↦ (hgProtocolOutPermOf H sel hsel ω).1)
      (hgProtocolTrace H) (hgProtocolPMF H).toMeasure :=
  (areIndependentPMF_iff_indepFun _ _ _).mp (hgProtocol_isSecure_of_selector H sel hsel)

/-- Correctness of the hypergraph shuffle protocol (Subsection 5.4). -/
theorem hgProtocol_isCorrect {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) :
    (hgProtocolPMF H).map (fun ω ↦ (hgProtocolOutPerm H ω).1) = hypergraphShufflePMF H :=
  hgProtocol_isCorrect_of_selector H (chooseStep8HgIso H) (chooseStep8HgIso_mem_step8HgIsoSet H)

/-- Security of the hypergraph shuffle protocol (Subsection 5.4). -/
theorem hgProtocol_isSecure {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E) :
    AreIndependentPMF (hgProtocolPMF H)
      (fun ω ↦ (hgProtocolOutPerm H ω).1) (hgProtocolTrace H) :=
  hgProtocol_isSecure_of_selector H (chooseStep8HgIso H) (chooseStep8HgIso_mem_step8HgIsoSet H)

/-- Measure-theoretic `ProbabilityTheory.IndepFun` security corollary for the hypergraph shuffle
protocol. -/
theorem hgProtocol_indepFun {V E : Type*} [DecidableEq V] (H : MultiHypergraph V E)
    [MeasurableSpace (HgProtocolRand H)] [MeasurableSingletonClass (HgProtocolRand H)]
    [MeasurableSpace (Equiv.Perm H.verts)] [MeasurableSingletonClass (Equiv.Perm H.verts)]
    [MeasurableSpace (∀ w : H.verts, Fin (H.degree w.1) → H.edges)]
    [MeasurableSingletonClass (∀ w : H.verts, Fin (H.degree w.1) → H.edges)] :
    ProbabilityTheory.IndepFun (fun ω ↦ (hgProtocolOutPerm H ω).1)
      (hgProtocolTrace H) (hgProtocolPMF H).toMeasure :=
  hgProtocol_indepFun_of_selector H (chooseStep8HgIso H) (chooseStep8HgIso_mem_step8HgIsoSet H)

end CorrectnessAndSecurity

end Papers.arxiv_2205_04774
