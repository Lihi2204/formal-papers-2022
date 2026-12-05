module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.OnePointUnion
public import Papers.arxiv_2205_02477.RLA

import Mathlib.Tactic.FinCases

/-!
# Uniformly-$k^*$ Bases, LARVC Graphic Lattices, and Vertex-Coinciding Homomorphisms

Formalization of Sections 4.1.1–4.1.2 (`rem:333333`, `rem:55555555555`) of `arXiv:2205.02477`.

## Main declarations

* **Compound odd-edge magic predicates**: `IsUniformCompoundOddEdgeWMagic`,
  `IsCompoundMultipleMagicColoring`, `IsCompoundMultipleMagicColoring.reindex`,
  `IsCompoundMultipleMagicColoring.pullback_iso`,
  `IsUniformCompoundOddEdgeWMagic.to_multipleMagic`,
  `isCompoundMultipleMagicColoring_unit_iff`,
  `isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec`,
  `isUniformCompoundOddEdgeWMagic_onePointUnion`,
  `isUniformCompoundOddEdgeWMagic_onePointUnionPair`,
  `isCompoundMultipleMagicColoring_onePointUnionPair`.
* **Uniformly-$k^*$ bases & LARVC lattices**: `UniformWMagicBase`, `UniformWMagicSpecBase`,
  `IsSeqOnePointGluedPrefix`, `InLARVCLatticeFor`, `InLARVCLattice`,
  `isUniformCompoundOddEdgeWMagic_of_isSeqOnePointGluedPrefix`,
  `connected_and_isBipartite_of_isSeqOnePointGluedPrefix`, `exists_isSeqOnePointGluedPrefix`,
  `larvc_step_preserving_kStar`, `larvc_uniform_exists`, `larvc_uniform_shifted_exists`,
  `two_mul_ncard_sub_one_le_of_edgeMagic`, `two_mul_ncard_sub_one_le_of_edgeDifference`,
  `not_exists_fixed_kStar_leaf_extension_K2`.
* **Vertex-coinciding quotients**: `NoLoop`, `NoEdgeCollision`, `vertexCoincideGraph`,
  `vertexCoincideHom`, `connected_vertexCoincideGraph`,
  `isBipartitePartition_vertexCoincideGraph`, `vertexCoincideEdgeEquiv`,
  `ncard_edgeSet_vertexCoincideGraph`, `vertexCoincideTotalColoring`,
  `isUniformCompoundOddEdgeWMagic_vertexCoincide`, `isOddEdgeWMagicTotalSpec_vertexCoincide`,
  `injective_vertexCoincideTotalColoring_of_ker`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

section UniformLARVC

universe u

variable {V : Type*}

/-- Uniformly-$k^*$ compound odd-edge $W$-magic total coloring condition on a graph `G`:
vertex colors lie in `[0, 2q - 1]` (if `twin = false`) or `[1, 2q]` (if `twin = true`), every
edge color lies in `[1, 2q - 1]^o`, and every edge satisfies `WMagicEq kind kStar`. -/
def IsUniformCompoundOddEdgeWMagic (kind : WMagicKind) (kStar : ℕ) (twin : Bool)
    (G : SimpleGraph V) (F : TotalColoring G) : Prop :=
  1 ≤ G.edgeSet.ncard ∧
    (if twin then ∀ v : V, 1 ≤ F.vertex v ∧ F.vertex v ≤ 2 * G.edgeSet.ncard
     else ∀ v : V, F.vertex v < 2 * G.edgeSet.ncard) ∧
    (∀ e : G.edgeSet, F.edge e ∈ oddInterval G.edgeSet.ncard) ∧
    (∀ u v (h : G.Adj u v), WMagicEq kind kStar (F.vertex u) (F.vertex v) (F.edgeVal u v h))

lemma isUniformCompoundOddEdgeWMagic_def (kind : WMagicKind) (kStar : ℕ) (twin : Bool)
    (G : SimpleGraph V) (F : TotalColoring G) :
    IsUniformCompoundOddEdgeWMagic kind kStar twin G F ↔
      1 ≤ G.edgeSet.ncard ∧
        (if twin then ∀ v : V, 1 ≤ F.vertex v ∧ F.vertex v ≤ 2 * G.edgeSet.ncard
         else ∀ v : V, F.vertex v < 2 * G.edgeSet.ncard) ∧
        (∀ e : G.edgeSet, F.edge e ∈ oddInterval G.edgeSet.ncard) ∧
        (∀ u v (h : G.Adj u v),
          WMagicEq kind kStar (F.vertex u) (F.vertex v) (F.edgeVal u v h)) := Iff.rfl

/-- Odd-edge compound multiple-magic total coloring condition (`Fact (I-1)` and `Fact (II-1)`):
`G` is edge-covered by embedded constituents `emb j : Hs j ↪g G`, vertex colors satisfy the
primary or twin range, every edge has an odd color in `[1, 2q - 1]^o`, and each constituent
`Hs j` satisfies `WMagicEq` uniformly for some `(kind, c)`. -/
def IsCompoundMultipleMagicColoring {ι : Type*} {Vs : ι → Type*}
    {Hs : ∀ j, SimpleGraph (Vs j)} (twin : Bool) (G : SimpleGraph V)
    (emb : ∀ j, Hs j ↪g G) (F : TotalColoring G) : Prop :=
  1 ≤ G.edgeSet.ncard ∧
    (if twin then ∀ v : V, 1 ≤ F.vertex v ∧ F.vertex v ≤ 2 * G.edgeSet.ncard
     else ∀ v : V, F.vertex v < 2 * G.edgeSet.ncard) ∧
    (∀ e : G.edgeSet, F.edge e ∈ oddInterval G.edgeSet.ncard) ∧
    (∀ u v, G.Adj u v → ∃ j a b, (Hs j).Adj a b ∧ emb j a = u ∧ emb j b = v) ∧
    (∀ j : ι, ∃ kind : WMagicKind, ∃ c : ℕ,
      ∀ a b (h : (Hs j).Adj a b),
        WMagicEq kind c (F.vertex (emb j a)) (F.vertex (emb j b))
          (F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr h)))

/-- Reindexing the constituent family of an `IsCompoundMultipleMagicColoring` along `e : ι' ≃ ι`.
-/
lemma IsCompoundMultipleMagicColoring.reindex
    {ι ι' : Type*} {Vs : ι → Type*} {Hs : ∀ j, SimpleGraph (Vs j)}
    {twin : Bool} {G : SimpleGraph V} {emb : ∀ j, Hs j ↪g G} {F : TotalColoring G}
    (e : ι' ≃ ι) (h : IsCompoundMultipleMagicColoring twin G emb F) :
    IsCompoundMultipleMagicColoring twin G (fun j ↦ emb (e j)) F := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, fun j' ↦ h.2.2.2.2 (e j')⟩
  intro u v huv
  obtain ⟨j, a, b, hab, ha, hb⟩ := h.2.2.2.1 u v huv
  obtain ⟨j', rfl⟩ := e.surjective j
  exact ⟨j', a, b, hab, ha, hb⟩

/-- Pulling back an `IsCompoundMultipleMagicColoring` along a graph isomorphism `φ : H ≃g G`. -/
lemma IsCompoundMultipleMagicColoring.pullback_iso
    {ι : Type*} {Vs : ι → Type*} {Hs : ∀ j, SimpleGraph (Vs j)}
    {twin : Bool} {G : SimpleGraph V} {emb : ∀ j, Hs j ↪g G} {F : TotalColoring G}
    {W : Type*} [Finite V] [Finite W] {H : SimpleGraph W} (φ : H ≃g G)
    (h : IsCompoundMultipleMagicColoring twin G emb F) :
    IsCompoundMultipleMagicColoring twin H (fun j ↦ φ.symm.toEmbedding.comp (emb j))
      (F.pullback φ.toEmbedding) := by
  classical
  have h1 : Fintype V := Fintype.ofFinite V
  have h2 : Fintype W := Fintype.ofFinite W
  have hE1 : Fintype H.edgeSet := Fintype.ofFinite _
  have hE2 : Fintype G.edgeSet := Fintype.ofFinite _
  have hncard : H.edgeSet.ncard = G.edgeSet.ncard := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact Fintype.card_congr φ.mapEdgeSet
  refine ⟨by rw [hncard]; exact h.1, ?_, ?_, ?_, ?_⟩
  · cases twin with
    | false =>
      intro w
      rw [hncard, TotalColoring.pullback_vertex]
      exact h.2.1 (φ w)
    | true =>
      intro w
      rw [hncard, TotalColoring.pullback_vertex]
      exact h.2.1 (φ w)
  · intro e
    rw [hncard]
    change (F.edge.pullback φ.toEmbedding.toHom) e ∈ oddInterval G.edgeSet.ncard
    rw [SimpleGraph.EdgeLabeling.pullback_apply]
    exact h.2.2.1 _
  · intro u v huv
    obtain ⟨j, a, b, hab, ha, hb⟩ := h.2.2.2.1 (φ u) (φ v) (φ.map_adj_iff.mpr huv)
    exact ⟨j, a, b, hab, by simp [ha], by simp [hb]⟩
  · intro j
    obtain ⟨kind, c, hw⟩ := h.2.2.2.2 j
    refine ⟨kind, c, fun a b hab ↦ ?_⟩
    have hx : φ (φ.symm (emb j a)) = emb j a := φ.apply_symm_apply _
    have hy : φ (φ.symm (emb j b)) = emb j b := φ.apply_symm_apply _
    have he :
        (F.pullback φ.toEmbedding).edgeVal
            ((φ.symm.toEmbedding.comp (emb j)) a) ((φ.symm.toEmbedding.comp (emb j)) b)
            ((φ.symm.toEmbedding.comp (emb j)).map_adj_iff.mpr hab) =
          F.edgeVal (emb j a) (emb j b) ((emb j).map_adj_iff.mpr hab) := by
      rw [TotalColoring.pullback_edgeVal]
      congr 2
    rw [TotalColoring.pullback_vertex, TotalColoring.pullback_vertex]
    change WMagicEq kind c (F.vertex (φ (φ.symm (emb j a))))
      (F.vertex (φ (φ.symm (emb j b)))) _
    rw [hx, hy, he]
    exact hw a b hab

lemma IsUniformCompoundOddEdgeWMagic.to_multipleMagic {kind : WMagicKind}
    {kStar : ℕ} {twin : Bool} {G : SimpleGraph V} {F : TotalColoring G}
    (h : IsUniformCompoundOddEdgeWMagic kind kStar twin G F) :
    IsCompoundMultipleMagicColoring twin G (fun _ : Unit ↦ SimpleGraph.Embedding.refl) F :=
  ⟨h.1, h.2.1, h.2.2.1, fun u v hadj ↦ ⟨(), u, v, hadj, rfl, rfl⟩,
    fun _ ↦ ⟨kind, kStar, fun a b hab ↦ h.2.2.2 a b hab⟩⟩

/-- Compound multiple-magic coloring with a single `Unit`-indexed identity constituent is
equivalent to admitting some uniform `(kind, kStar)` odd-edge $W$-magic coloring. -/
lemma isCompoundMultipleMagicColoring_unit_iff {twin : Bool} {G : SimpleGraph V}
    {F : TotalColoring G} :
    IsCompoundMultipleMagicColoring twin G (fun _ : Unit ↦ SimpleGraph.Embedding.refl) F ↔
      ∃ kind kStar, IsUniformCompoundOddEdgeWMagic kind kStar twin G F := by
  constructor
  · intro h
    obtain ⟨kind, kStar, hmag⟩ := h.2.2.2.2 ()
    exact ⟨kind, kStar, h.1, h.2.1, h.2.2.1, fun a b hab ↦ hmag a b hab⟩
  · rintro ⟨kind, kStar, h⟩
    exact h.to_multipleMagic

/-- Any genuine `IsOddEdgeWMagicTotalSpec` with `1 ≤ q` induces `IsUniformCompoundOddEdgeWMagic`
(`twin = false`). -/
theorem isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec
    {kind : WMagicKind} {kStar : ℕ} {G : SimpleGraph V} {f : TotalColoring G}
    (hq : 1 ≤ G.edgeSet.ncard) (hSpec : IsOddEdgeWMagicTotalSpec kind G f kStar) :
    IsUniformCompoundOddEdgeWMagic kind kStar false G f :=
  ⟨hq, hSpec.1, fun e ↦ by rw [← hSpec.2.1]; exact ⟨e, rfl⟩, hSpec.2.2⟩

private lemma oddInterval_mono {q₁ q₂ n : ℕ} (hle : q₁ ≤ q₂) (hn : n ∈ oddInterval q₁) :
    n ∈ oddInterval q₂ := by
  rw [mem_oddInterval_iff] at hn ⊢
  exact ⟨hn.1, by omega⟩

/-- Generalized one-point union preserves `IsUniformCompoundOddEdgeWMagic`. -/
theorem isUniformCompoundOddEdgeWMagic_onePointUnion {ι : Type*} [Nonempty ι] [Finite ι]
    {V : ι → Type*} [∀ i, Finite (V i)] {G : ∀ i, SimpleGraph (V i)} {x : ∀ i, V i}
    {kind : WMagicKind} {kStar : ℕ} {twin : Bool} {f : ∀ i, TotalColoring (G i)} {c₀ : ℕ}
    (hbase : ∀ i, (f i).vertex (x i) = c₀)
    (hmag : ∀ i, IsUniformCompoundOddEdgeWMagic kind kStar twin (G i) (f i)) :
    IsUniformCompoundOddEdgeWMagic kind kStar twin (onePointUnion G x)
      (onePointUnionTotalColoring f c₀ hbase) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hsum : (onePointUnion G x).edgeSet.ncard = ∑ i : ι, (G i).edgeSet.ncard :=
    ncard_edgeSet_onePointUnion G x
  have hle : ∀ i, (G i).edgeSet.ncard ≤ (onePointUnion G x).edgeSet.ncard := fun i ↦ by
    rw [hsum]
    exact Finset.single_le_sum (f := fun j ↦ (G j).edgeSet.ncard) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  have hq : 1 ≤ (onePointUnion G x).edgeSet.ncard := le_trans (hmag i₀).1 (hle i₀)
  refine ⟨hq, ?_, ?_, ?_⟩
  · cases twin with
    | false =>
      intro u
      obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk x u
      rw [onePointUnionTotalColoring_vertex_mk]
      exact lt_of_lt_of_le ((hmag i).2.1 a) (by have := hle i; omega)
    | true =>
      intro u
      obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk x u
      rw [onePointUnionTotalColoring_vertex_mk]
      exact ⟨((hmag i).2.1 a).1, le_trans ((hmag i).2.1 a).2 (by have := hle i; omega)⟩
  · intro e
    obtain ⟨⟨i, eᵢ⟩, rfl⟩ := (onePointUnionEdgeEquiv G x).surjective e
    rw [onePointUnionTotalColoring_edge_mk]
    exact oddInterval_mono (hle i) ((hmag i).2.2.1 eᵢ)
  · intro u v huv
    rcases huv with ⟨i, a, b, rfl, rfl, hab⟩
    change WMagicEq kind kStar ((f i).vertex a) ((f i).vertex b)
      ((onePointUnionTotalColoring f c₀ hbase).edgeVal _ _ _)
    rw [onePointUnionTotalColoring_edgeVal_mk]
    exact (hmag i).2.2.2 a b hab

/-- Binary one-point union preserves `IsUniformCompoundOddEdgeWMagic`. -/
theorem isUniformCompoundOddEdgeWMagic_onePointUnionPair {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    {kind : WMagicKind} {kStar : ℕ} {twin : Bool}
    {f₁ : TotalColoring G₁} {f₂ : TotalColoring G₂} (hbase : f₁.vertex x₁ = f₂.vertex x₂)
    (h₁ : IsUniformCompoundOddEdgeWMagic kind kStar twin G₁ f₁)
    (h₂ : IsUniformCompoundOddEdgeWMagic kind kStar twin G₂ f₂) :
    IsUniformCompoundOddEdgeWMagic kind kStar twin (onePointUnionPair G₁ G₂ x₁ x₂)
      (onePointUnionPairTotalColoring f₁ f₂ hbase) := by
  have hsum := ncard_edgeSet_onePointUnionPair G₁ G₂ x₁ x₂
  have hq : 1 ≤ (onePointUnionPair G₁ G₂ x₁ x₂).edgeSet.ncard := by
    have := h₁.1; omega
  refine ⟨hq, ?_, ?_, ?_⟩
  · cases twin with
    | false =>
      intro u
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ u
      · rw [onePointUnionPairTotalColoring_vertex_inl]; have := h₁.2.1 a; omega
      · rw [onePointUnionPairTotalColoring_vertex_inr]; have := h₂.2.1 b; omega
    | true =>
      intro u
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ u
      · rw [onePointUnionPairTotalColoring_vertex_inl]; have := h₁.2.1 a; omega
      · rw [onePointUnionPairTotalColoring_vertex_inr]; have := h₂.2.1 b; omega
  · intro e
    obtain ⟨e' | e', rfl⟩ := (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂).surjective e
    · rw [onePointUnionPairTotalColoring_edge_inl]
      exact oddInterval_mono (by omega) (h₁.2.2.1 e')
    · rw [onePointUnionPairTotalColoring_edge_inr]
      exact oddInterval_mono (by omega) (h₂.2.2.1 e')
  · intro u v huv
    rcases (glue_adj_def _ u v).mp huv with
      ⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb⟩
    · rw [onePointUnionPairTotalColoring_vertex_inl, onePointUnionPairTotalColoring_vertex_inl,
        onePointUnionPairTotalColoring_edgeVal_inl]
      exact h₁.2.2.2 a₁ a₂ ha
    · rw [onePointUnionPairTotalColoring_vertex_inr, onePointUnionPairTotalColoring_vertex_inr,
        onePointUnionPairTotalColoring_edgeVal_inr]
      exact h₂.2.2.2 b₁ b₂ hb

/-- Binary one-point union preserves `IsCompoundMultipleMagicColoring`, taking the `Sum` of the
two constituent families embedded via `gluingInlEmb` and `gluingInrEmb`. -/
theorem isCompoundMultipleMagicColoring_onePointUnionPair {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}
    {ι₁ ι₂ : Type*} {Vs₁ : ι₁ → Type u} {Vs₂ : ι₂ → Type u}
    {Hs₁ : ∀ j, SimpleGraph (Vs₁ j)} {Hs₂ : ∀ j, SimpleGraph (Vs₂ j)}
    {emb₁ : ∀ j, Hs₁ j ↪g G₁} {emb₂ : ∀ j, Hs₂ j ↪g G₂} {twin : Bool}
    {f₁ : TotalColoring G₁} {f₂ : TotalColoring G₂} (hbase : f₁.vertex x₁ = f₂.vertex x₂)
    (h₁ : IsCompoundMultipleMagicColoring twin G₁ emb₁ f₁)
    (h₂ : IsCompoundMultipleMagicColoring twin G₂ emb₂ f₂) :
    IsCompoundMultipleMagicColoring twin (onePointUnionPair G₁ G₂ x₁ x₂)
      (Vs := fun j : ι₁ ⊕ ι₂ ↦ match j with
        | .inl j₁ => Vs₁ j₁
        | .inr j₂ => Vs₂ j₂)
      (Hs := fun j : ι₁ ⊕ ι₂ ↦ match j with
        | .inl j₁ => Hs₁ j₁
        | .inr j₂ => Hs₂ j₂)
      (fun j ↦ match j with
        | .inl j₁ => (gluingInlEmb (onePointUnionPairIso G₁ G₂ x₁ x₂)).comp (emb₁ j₁)
        | .inr j₂ => (gluingInrEmb (onePointUnionPairIso G₁ G₂ x₁ x₂)).comp (emb₂ j₂))
      (onePointUnionPairTotalColoring f₁ f₂ hbase) := by
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  have hsum := ncard_edgeSet_onePointUnionPair G₁ G₂ x₁ x₂
  have hq : 1 ≤ (onePointUnionPair G₁ G₂ x₁ x₂).edgeSet.ncard := by
    have := h₁.1; omega
  refine ⟨hq, ?_, ?_, ?_, ?_⟩
  · cases twin with
    | false =>
      intro u
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ u
      · rw [onePointUnionPairTotalColoring_vertex_inl]; have := h₁.2.1 a; omega
      · rw [onePointUnionPairTotalColoring_vertex_inr]; have := h₂.2.1 b; omega
    | true =>
      intro u
      obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr _ u
      · rw [onePointUnionPairTotalColoring_vertex_inl]; have := h₁.2.1 a; omega
      · rw [onePointUnionPairTotalColoring_vertex_inr]; have := h₂.2.1 b; omega
  · intro e
    obtain ⟨e' | e', rfl⟩ := (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂).surjective e
    · rw [onePointUnionPairTotalColoring_edge_inl]
      exact oddInterval_mono (by omega) (h₁.2.2.1 e')
    · rw [onePointUnionPairTotalColoring_edge_inr]
      exact oddInterval_mono (by omega) (h₂.2.2.1 e')
  · intro u v huv
    rcases (glue_adj_def φ u v).mp huv with
      ⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb⟩
    · obtain ⟨j₁, c₁, c₂, hc, hc₁, hc₂⟩ := h₁.2.2.2.1 a₁ a₂ ha
      exact ⟨.inl j₁, c₁, c₂, hc, congrArg (gluingInl φ) hc₁, congrArg (gluingInl φ) hc₂⟩
    · obtain ⟨j₂, d₁, d₂, hd, hd₁, hd₂⟩ := h₂.2.2.2.1 b₁ b₂ hb
      exact ⟨.inr j₂, d₁, d₂, hd, congrArg (gluingInr φ) hd₁, congrArg (gluingInr φ) hd₂⟩
  · rintro (j₁ | j₂)
    · obtain ⟨kind, c, hw⟩ := h₁.2.2.2.2 j₁
      refine ⟨kind, c, fun a b hab ↦ ?_⟩
      change WMagicEq kind c
        ((onePointUnionPairTotalColoring f₁ f₂ hbase).vertex (gluingInl φ (emb₁ j₁ a)))
        ((onePointUnionPairTotalColoring f₁ f₂ hbase).vertex (gluingInl φ (emb₁ j₁ b)))
        ((onePointUnionPairTotalColoring f₁ f₂ hbase).edgeVal
          (gluingInl φ (emb₁ j₁ a)) (gluingInl φ (emb₁ j₁ b))
          ((glue_adj_inl_inl φ (emb₁ j₁ a) (emb₁ j₁ b)).mpr ((emb₁ j₁).map_adj_iff.mpr hab)))
      rw [onePointUnionPairTotalColoring_vertex_inl, onePointUnionPairTotalColoring_vertex_inl,
        onePointUnionPairTotalColoring_edgeVal_inl]
      exact hw a b hab
    · obtain ⟨kind, c, hw⟩ := h₂.2.2.2.2 j₂
      refine ⟨kind, c, fun a b hab ↦ ?_⟩
      change WMagicEq kind c
        ((onePointUnionPairTotalColoring f₁ f₂ hbase).vertex (gluingInr φ (emb₂ j₂ a)))
        ((onePointUnionPairTotalColoring f₁ f₂ hbase).vertex (gluingInr φ (emb₂ j₂ b)))
        ((onePointUnionPairTotalColoring f₁ f₂ hbase).edgeVal
          (gluingInr φ (emb₂ j₂ a)) (gluingInr φ (emb₂ j₂ b))
          ((glue_adj_inr_inr φ (emb₂ j₂ a) (emb₂ j₂ b)).mpr ((emb₂ j₂).map_adj_iff.mpr hab)))
      rw [onePointUnionPairTotalColoring_vertex_inr, onePointUnionPairTotalColoring_vertex_inr,
        onePointUnionPairTotalColoring_edgeVal_inr]
      exact hw a b hab

/-- A uniformly-$k^*$ $W$-magic graphic base `{G_0, ..., G_{m-1}}` with shared vertex color `c₀`
(`c₀ = 0` in primary bases and `c₀ = 1` in twin bases). -/
structure UniformWMagicBase (m : ℕ) (kind : WMagicKind) (kStar : ℕ) (twin : Bool) (c₀ : ℕ) where
  /-- Vertex types of the base graphs. -/
  V : Fin m → Type u
  /-- Finiteness of each vertex type. -/
  finV : ∀ i, Finite (V i)
  /-- Underlying simple graphs. -/
  graph : ∀ i, SimpleGraph (V i)
  /-- Each base graph is connected. -/
  conn : ∀ i, (graph i).Connected
  /-- Each base graph is bipartite. -/
  bip : ∀ i, (graph i).IsBipartite
  /-- Total colorings on the base graphs. -/
  coloring : ∀ i, TotalColoring (graph i)
  /-- Uniformly-$k^*$ odd-edge $W$-magic total coloring condition. -/
  magic : ∀ i, IsUniformCompoundOddEdgeWMagic kind kStar twin (graph i) (coloring i)
  /-- Each base graph achieves the shared vertex color `c₀`. -/
  hasSharedColor : ∀ i, ∃ v : V i, (coloring i).vertex v = c₀
  /-- Pairwise non-isomorphism of base graphs. -/
  pairwiseNonIso : ∀ i j, i ≠ j → IsEmpty (graph i ≃g graph j)

/-- A uniformly-$k^*$ base equipped with full `[1, 2q - 1]^o` `IsOddEdgeWMagicTotalSpec` on each
base graph (`c₀ = 0`). -/
structure UniformWMagicSpecBase (m : ℕ) (kind : WMagicKind) (kStar : ℕ) where
  /-- Underlying `UniformWMagicBase`. -/
  toBase : UniformWMagicBase.{u} m kind kStar false 0
  /-- Exact `[1, 2q - 1]^o` odd-edge $W$-magic total specification on each base graph. -/
  spec : ∀ i, IsOddEdgeWMagicTotalSpec kind (toBase.graph i) (toBase.coloring i) kStar

/-- Non-circular inductive predicate characterizing `(V, G, F)` built by sequential binary
one-point gluing (`onePointUnionPair`) over the prefix `0, ..., k` (`k < M`) of a family of
graphs `(Vs j, Hs j, fs j)` along vertex-color matches `c₀`. No global
`IsUniformCompoundOddEdgeWMagic` conclusion is assumed on the glued result. -/
inductive IsSeqOnePointGluedPrefix (c₀ : ℕ) {M : ℕ}
    (Vs : Fin M → Type u) (Hs : ∀ j, SimpleGraph (Vs j))
    (fs : ∀ j, TotalColoring (Hs j)) :
    ∀ (k : ℕ), k < M → ∀ (V : Type u) (G : SimpleGraph V), TotalColoring G → Prop
  | base (h0 : 0 < M) :
      IsSeqOnePointGluedPrefix c₀ Vs Hs fs 0 h0
        (Vs ⟨0, h0⟩) (Hs ⟨0, h0⟩) (fs ⟨0, h0⟩)
  | step {k : ℕ} (hk : k < M) (hk1 : k + 1 < M)
      {V : Type u} {G : SimpleGraph V} {F : TotalColoring G}
      (prev : IsSeqOnePointGluedPrefix c₀ Vs Hs fs k hk V G F)
      (u : V) (v : Vs ⟨k + 1, hk1⟩)
      (hu : F.vertex u = c₀) (hv : (fs ⟨k + 1, hk1⟩).vertex v = c₀) :
      IsSeqOnePointGluedPrefix c₀ Vs Hs fs (k + 1) hk1
        (GluingVertex (onePointUnionPairIso G (Hs ⟨k + 1, hk1⟩) u v))
        (onePointUnionPair G (Hs ⟨k + 1, hk1⟩) u v)
        (onePointUnionPairTotalColoring F (fs ⟨k + 1, hk1⟩) (hu.trans hv.symm))

/-- Fixed-schedule membership predicate in the uniformly-`k*` LARVC graphic lattice for an
explicit component count `M ≥ 1`, index selection `idx : Fin M → Fin m`, and per-component leaf
profile `nLeaves`: `G` is isomorphic to `⊙_{j=0}^{M-1} H j` glued along shared color `c₀`, where
each `H j` is `(B.graph (idx j)).attachPendants (nLeaves j)` with positive leaf count and induced
uniformly-`k*` coloring `fLeaf j`. -/
def InLARVCLatticeFor {m : ℕ} {kind : WMagicKind} {kStar : ℕ} {twin : Bool} {c₀ : ℕ}
    (B : UniformWMagicBase.{u} m kind kStar twin c₀)
    (M : ℕ) (hM : 1 ≤ M) (idx : Fin M → Fin m)
    (nLeaves : ∀ j : Fin M, B.V (idx j) → ℕ) {W : Type*} (G : SimpleGraph W) : Prop :=
  (∀ j : Fin M, ∃ v : B.V (idx j), 1 ≤ nLeaves j v) ∧
  ∃ (fLeaf : ∀ j : Fin M, TotalColoring ((B.graph (idx j)).attachPendants (nLeaves j))),
    (∀ j : Fin M, IsUniformCompoundOddEdgeWMagic kind kStar twin _ (fLeaf j)) ∧
    ∃ (Vres : Type u) (Gres : SimpleGraph Vres) (Fres : TotalColoring Gres),
      IsSeqOnePointGluedPrefix c₀
        (fun j ↦ B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v))
        (fun j ↦ (B.graph (idx j)).attachPendants (nLeaves j))
        fLeaf (M - 1) (Nat.sub_lt hM Nat.one_pos) Vres Gres Fres ∧ Nonempty (G ≃g Gres)

/-- Membership in the uniformly-`k*` LARVC graphic lattice `L_W(Z^0[⊙_v]<⊖_e> B)` (`L2012`):
there exists a schedule `(M, hM, idx, nLeaves)` such that `InLARVCLatticeFor B M hM idx nLeaves G`.
Notice that `IsUniformCompoundOddEdgeWMagic kind kStar twin G F` is NOT assumed on `G`; it is
proved as `larvc_uniformCompound_closure`. -/
def InLARVCLattice {m : ℕ} {kind : WMagicKind} {kStar : ℕ} {twin : Bool} {c₀ : ℕ}
    (B : UniformWMagicBase.{u} m kind kStar twin c₀) {W : Type*} (G : SimpleGraph W) : Prop :=
  ∃ (M : ℕ) (hM : 1 ≤ M) (idx : Fin M → Fin m) (nLeaves : ∀ j : Fin M, B.V (idx j) → ℕ),
    InLARVCLatticeFor B M hM idx nLeaves G

lemma inLARVCLattice_of_for {m : ℕ} {kind : WMagicKind} {kStar : ℕ} {twin : Bool} {c₀ : ℕ}
    {B : UniformWMagicBase.{u} m kind kStar twin c₀}
    {M : ℕ} {hM : 1 ≤ M} {idx : Fin M → Fin m}
    {nLeaves : ∀ j : Fin M, B.V (idx j) → ℕ} {W : Type*} {G : SimpleGraph W}
    (h : InLARVCLatticeFor B M hM idx nLeaves G) : InLARVCLattice B G :=
  ⟨M, hM, idx, nLeaves, h⟩

/-- Non-circular closure over `IsSeqOnePointGluedPrefix`: sequential `onePointUnionPair` gluing
preserves `Finite` and `IsUniformCompoundOddEdgeWMagic`. -/
theorem isUniformCompoundOddEdgeWMagic_of_isSeqOnePointGluedPrefix
    {kind : WMagicKind} {kStar : ℕ} {twin : Bool} {c₀ : ℕ}
    {M : ℕ} {Vs : Fin M → Type u} {Hs : ∀ j, SimpleGraph (Vs j)}
    {fs : ∀ j, TotalColoring (Hs j)} {k : ℕ} {hk : k < M}
    {V : Type u} {G : SimpleGraph V} {F : TotalColoring G}
    (hSeq : IsSeqOnePointGluedPrefix c₀ Vs Hs fs k hk V G F)
    (hfin : ∀ j, Finite (Vs j))
    (hmag : ∀ j, IsUniformCompoundOddEdgeWMagic kind kStar twin (Hs j) (fs j)) :
    Finite V ∧ IsUniformCompoundOddEdgeWMagic kind kStar twin G F := by
  induction hSeq with
  | base h0 => exact ⟨hfin ⟨0, h0⟩, hmag ⟨0, h0⟩⟩
  | @step k hk hk1 Vprev Gprev Fprev _ u v hu hv ih =>
    obtain ⟨hfinG, hmagG⟩ := ih
    have _ : Finite Vprev := hfinG
    have _ : Finite (Vs ⟨k + 1, hk1⟩) := hfin ⟨k + 1, hk1⟩
    exact ⟨inferInstance,
      isUniformCompoundOddEdgeWMagic_onePointUnionPair (hu.trans hv.symm)
        hmagG (hmag ⟨k + 1, hk1⟩)⟩

/-- Non-circular preservation of connectedness and bipartiteness across `IsSeqOnePointGluedPrefix`.
-/
theorem connected_and_isBipartite_of_isSeqOnePointGluedPrefix {c₀ : ℕ}
    {M : ℕ} {Vs : Fin M → Type u} {Hs : ∀ j, SimpleGraph (Vs j)}
    {fs : ∀ j, TotalColoring (Hs j)} {k : ℕ} {hk : k < M}
    {V : Type u} {G : SimpleGraph V} {F : TotalColoring G}
    (hSeq : IsSeqOnePointGluedPrefix c₀ Vs Hs fs k hk V G F)
    (hConn : ∀ j, (Hs j).Connected) (hBip : ∀ j, (Hs j).IsBipartite) :
    G.Connected ∧ G.IsBipartite := by
  induction hSeq with
  | base h0 => exact ⟨hConn ⟨0, h0⟩, hBip ⟨0, h0⟩⟩
  | @step k hk hk1 Vprev Gprev Fprev _ u v hu hv ih =>
    obtain ⟨hcG, hbG⟩ := ih
    exact ⟨connected_onePointUnionPair hcG (hConn ⟨k + 1, hk1⟩),
      isBipartite_onePointUnionPair hbG (hBip ⟨k + 1, hk1⟩)⟩

/-- Sequential `IsSeqOnePointGluedPrefix` builder over any finite family `(Vs, Hs, fs)` whose
pieces hit `c₀`. -/
theorem exists_isSeqOnePointGluedPrefix (c₀ : ℕ) {M : ℕ} (Vs : Fin M → Type u)
    (Hs : ∀ j, SimpleGraph (Vs j)) (fs : ∀ j, TotalColoring (Hs j))
    (xs : ∀ j, Vs j) (hxs : ∀ j, (fs j).vertex (xs j) = c₀) :
    ∀ (k : ℕ) (hk : k < M),
      ∃ (V : Type u) (G : SimpleGraph V) (F : TotalColoring G) (xRes : V),
        IsSeqOnePointGluedPrefix c₀ Vs Hs fs k hk V G F ∧ F.vertex xRes = c₀ := by
  intro k
  induction k with
  | zero =>
    intro h0
    exact ⟨Vs ⟨0, h0⟩, Hs ⟨0, h0⟩, fs ⟨0, h0⟩, xs ⟨0, h0⟩,
      IsSeqOnePointGluedPrefix.base h0, hxs ⟨0, h0⟩⟩
  | succ k' ih =>
    intro hk1
    have hk : k' < M := Nat.lt_of_succ_lt hk1
    obtain ⟨Vprev, Gprev, Fprev, xPrev, hPrev, hxPrev⟩ := ih hk
    let j : Fin M := ⟨k' + 1, hk1⟩
    exact ⟨GluingVertex (onePointUnionPairIso Gprev (Hs j) xPrev (xs j)),
      onePointUnionPair Gprev (Hs j) xPrev (xs j),
      onePointUnionPairTotalColoring Fprev (fs j) (hxPrev.trans (hxs j).symm),
      gluingInl (onePointUnionPairIso Gprev (Hs j) xPrev (xs j)) xPrev,
      IsSeqOnePointGluedPrefix.step hk hk1 hPrev xPrev (xs j) hxPrev (hxs j),
      by rw [onePointUnionPairTotalColoring_vertex_inl, hxPrev]⟩

/-- One-step fixed-`k*` leaf-adding preservation for `.gracefulDifference` and
`.felicitousDifference`: `nextMagicConst kind kStar m = kStar`, preserving `[1, 2(q + m) - 1]^o`,
shared vertex color `0`, and `m ≥ 1` pendant leaves. -/
theorem larvc_step_preserving_kStar {V : Type u} [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) {kind : WMagicKind}
    (hk : kind = .gracefulDifference ∨ kind = .felicitousDifference)
    {f : TotalColoring G} {kStar : ℕ} (hSpec : IsOddEdgeWMagicTotalSpec kind G f kStar)
    (hZero : ∃ v : V, f.vertex v = 0) (m : ℕ) :
    ∃ (u₀ : V) (dec : DecidableEq V)
      (f₁ : TotalColoring (G.attachPendants (@singleVertexCount V dec u₀ m))),
      IsOddEdgeWMagicTotalSpec kind (G.attachPendants (@singleVertexCount V dec u₀ m)) f₁ kStar ∧
      (∃ w, f₁.vertex w = 0) := by
  classical
  let dec : DecidableEq V := Classical.decEq V
  obtain ⟨u₀, f₁, hSpec₁, hOrig, -⟩ :=
    @step_wMagic V _ dec G hConn kind f kStar hSpec m (Equiv.refl _)
  have hnext : nextMagicConst kind kStar m = kStar := by
    rcases hk with rfl | rfl <;> rfl
  rw [hnext] at hSpec₁
  obtain ⟨v₀, hv₀⟩ := hZero
  exact ⟨u₀, dec, f₁, hSpec₁, ⟨Sum.inl v₀, by rw [hOrig v₀, hv₀]⟩⟩

/-- Existence of the fixed-`k*` LARVC graphic lattice for `.gracefulDifference` and
`.felicitousDifference` (`Larvc-Step-1..3`, `L1993–2013`): for any multiplicity vector `α` with
`M = ∑ k, α k ≥ 1`, index selection `idx`, and positive leaf counts `∀ j, 1 ≤ mLeaf j`, gluing
sequentially produces a connected bipartite graph `T` built from the exact schedule `(α, idx)` with
`mLeaf j` leaves attached at a vertex `u₀ j` of each piece `j`, certifying
`InLARVCLatticeFor B.toBase (∑ k, α k) hM idx nLeaves T` (and hence `InLARVCLattice B.toBase T`)
and a uniformly-`k*` odd-edge $W$-magic total coloring `F`. -/
theorem larvc_uniform_exists {m : ℕ} {kind : WMagicKind} {kStar : ℕ}
    (hk : kind = .gracefulDifference ∨ kind = .felicitousDifference)
    (B : UniformWMagicSpecBase.{u} m kind kStar)
    (α : Fin m → ℕ) (hM : 1 ≤ ∑ k : Fin m, α k)
    (idx : Fin (∑ k : Fin m, α k) → Fin m)
    (mLeaf : Fin (∑ k : Fin m, α k) → ℕ) (hmLeaf : ∀ j, 1 ≤ mLeaf j) :
    ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (F : TotalColoring T)
      (u₀ : ∀ j, B.toBase.V (idx j)) (dec : ∀ j, DecidableEq (B.toBase.V (idx j))),
      InLARVCLatticeFor B.toBase (∑ k : Fin m, α k) hM idx
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) T ∧
      InLARVCLattice B.toBase T ∧ T.Connected ∧ T.IsBipartite ∧
      IsUniformCompoundOddEdgeWMagic kind kStar false T F := by
  classical
  have hstep : ∀ j : Fin (∑ k : Fin m, α k),
      ∃ (u₀ : B.toBase.V (idx j)) (dec : DecidableEq (B.toBase.V (idx j)))
        (f₁ : TotalColoring ((B.toBase.graph (idx j)).attachPendants
          (@singleVertexCount _ dec u₀ (mLeaf j)))),
        IsUniformCompoundOddEdgeWMagic kind kStar false _ f₁ ∧
        (∃ w, f₁.vertex w = 0) := by
    intro j
    have _ : Finite (B.toBase.V (idx j)) := B.toBase.finV (idx j)
    obtain ⟨u₀, dec, f₁, hSpec₁, hZero₁⟩ :=
      larvc_step_preserving_kStar (B.toBase.conn (idx j)) hk (B.spec (idx j))
        (B.toBase.hasSharedColor (idx j)) (mLeaf j)
    have hq₁ : 1 ≤ ((B.toBase.graph (idx j)).attachPendants
        (@singleVertexCount _ dec u₀ (mLeaf j))).edgeSet.ncard :=
      one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec
        (connected_attachPendants (B.toBase.conn (idx j)) _) hSpec₁
    exact ⟨u₀, dec, f₁, isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec hq₁ hSpec₁,
      hZero₁⟩
  choose u₀ dec fLeaf hComp hZero using hstep
  let nLeaves : ∀ j : Fin (∑ k : Fin m, α k), B.toBase.V (idx j) → ℕ :=
    fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)
  let Vj : Fin (∑ k : Fin m, α k) → Type u :=
    fun j ↦ B.toBase.V (idx j) ⊕ Σ v : B.toBase.V (idx j), Fin (nLeaves j v)
  let Gj : ∀ j, SimpleGraph (Vj j) := fun j ↦ (B.toBase.graph (idx j)).attachPendants (nLeaves j)
  let xj : ∀ j, Vj j := fun j ↦ Classical.choose (hZero j)
  have hxj : ∀ j, (fLeaf j).vertex (xj j) = 0 := fun j ↦ Classical.choose_spec (hZero j)
  obtain ⟨W, T, F, _, hSeq, _⟩ :=
    exists_isSeqOnePointGluedPrefix 0 Vj Gj fLeaf xj hxj
      ((∑ k : Fin m, α k) - 1) (Nat.sub_lt hM Nat.one_pos)
  have hfinVj : ∀ j, Finite (Vj j) := fun j ↦ by
    have _ := B.toBase.finV (idx j)
    infer_instance
  obtain ⟨hfinW, hmagW⟩ :=
    isUniformCompoundOddEdgeWMagic_of_isSeqOnePointGluedPrefix hSeq hfinVj hComp
  obtain ⟨hConnW, hBipW⟩ := connected_and_isBipartite_of_isSeqOnePointGluedPrefix hSeq
    (fun j ↦ connected_attachPendants (B.toBase.conn (idx j)) (nLeaves j))
    (fun j ↦ isBipartite_attachPendants (B.toBase.bip (idx j)) (nLeaves j))
  have hPosLeaf : ∀ j : Fin (∑ k : Fin m, α k), ∃ v : B.toBase.V (idx j), 1 ≤ nLeaves j v :=
    fun j ↦ ⟨u₀ j, by
      dsimp only [nLeaves]
      rw [singleVertexCount_self]
      exact hmLeaf j⟩
  have hFor : InLARVCLatticeFor B.toBase (∑ k : Fin m, α k) hM idx nLeaves T :=
    ⟨hPosLeaf, fLeaf, hComp, W, T, F, hSeq, ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨W, hfinW, T, F, u₀, dec, hFor, inLARVCLattice_of_for hFor, hConnW, hBipW, hmagW⟩

/-- Shifted-constant LARVC existence across ALL four `WMagicKind`s (`rem:55555555555`): attaching
a positive uniform leaf count `m₀ ≥ 1` to every copy gives shifted constant
`nextMagicConst kind kStar m₀`, producing `T` connected, bipartite, admitting
`IsUniformCompoundOddEdgeWMagic kind (nextMagicConst kind kStar m₀) false T F`, and built
explicitly via `IsSeqOnePointGluedPrefix` over the `m₀`-leaf-added pieces of `B` at `idx`. -/
theorem larvc_uniform_shifted_exists {m : ℕ} {kind : WMagicKind} {kStar : ℕ}
    (B : UniformWMagicSpecBase.{u} m kind kStar)
    (α : Fin m → ℕ) (hM : 1 ≤ ∑ k : Fin m, α k)
    (idx : Fin (∑ k : Fin m, α k) → Fin m) (m₀ : ℕ) (hm₀ : 1 ≤ m₀) :
    ∃ (W : Type u) (_ : Finite W) (T : SimpleGraph W) (F : TotalColoring T),
      T.Connected ∧ T.IsBipartite ∧
      IsUniformCompoundOddEdgeWMagic kind (nextMagicConst kind kStar m₀) false T F ∧
      ∃ (u₀ : ∀ j, B.toBase.V (idx j)) (dec : ∀ j, DecidableEq (B.toBase.V (idx j)))
        (fLeaf : ∀ j, TotalColoring ((B.toBase.graph (idx j)).attachPendants
          (@singleVertexCount _ (dec j) (u₀ j) m₀))),
        (∀ j, 1 ≤ @singleVertexCount _ (dec j) (u₀ j) m₀ (u₀ j)) ∧
        (∀ j, IsUniformCompoundOddEdgeWMagic kind (nextMagicConst kind kStar m₀) false _
          (fLeaf j)) ∧
        IsSeqOnePointGluedPrefix 0 _ _ fLeaf ((∑ k : Fin m, α k) - 1)
          (Nat.sub_lt hM Nat.one_pos) W T F := by
  classical
  have hstep : ∀ j : Fin (∑ k : Fin m, α k),
      ∃ (u₀ : B.toBase.V (idx j)) (dec : DecidableEq (B.toBase.V (idx j)))
        (f₁ : TotalColoring ((B.toBase.graph (idx j)).attachPendants
          (@singleVertexCount _ dec u₀ m₀))),
        IsUniformCompoundOddEdgeWMagic kind (nextMagicConst kind kStar m₀) false _ f₁ ∧
        (∃ w, f₁.vertex w = 0) := by
    intro j
    have _ : Finite (B.toBase.V (idx j)) := B.toBase.finV (idx j)
    let dec : DecidableEq (B.toBase.V (idx j)) := Classical.decEq _
    obtain ⟨u₀, f₁, hSpec₁, hOrig, -⟩ :=
      @step_wMagic _ _ dec (B.toBase.graph (idx j)) (B.toBase.conn (idx j))
        kind (B.toBase.coloring (idx j)) kStar (B.spec (idx j)) m₀ (Equiv.refl _)
    have hq₁ : 1 ≤ ((B.toBase.graph (idx j)).attachPendants
        (@singleVertexCount _ dec u₀ m₀)).edgeSet.ncard := by
      have _ := B.toBase.finV (idx j)
      have _ : Fintype (B.toBase.V (idx j)) := Fintype.ofFinite _
      rw [ncard_edgeSet_attachPendants, sum_singleVertexCount]
      omega
    obtain ⟨v₀, hv₀⟩ := B.toBase.hasSharedColor (idx j)
    exact ⟨u₀, dec, f₁, isUniformCompoundOddEdgeWMagic_of_isOddEdgeWMagicTotalSpec hq₁ hSpec₁,
      ⟨Sum.inl v₀, by rw [hOrig v₀, hv₀]⟩⟩
  choose u₀ dec fLeaf hComp hZero using hstep
  let nLeaves : ∀ j : Fin (∑ k : Fin m, α k), B.toBase.V (idx j) → ℕ :=
    fun j ↦ @singleVertexCount _ (dec j) (u₀ j) m₀
  let Vj : Fin (∑ k : Fin m, α k) → Type u :=
    fun j ↦ B.toBase.V (idx j) ⊕ Σ v : B.toBase.V (idx j), Fin (nLeaves j v)
  let Gj : ∀ j, SimpleGraph (Vj j) := fun j ↦ (B.toBase.graph (idx j)).attachPendants (nLeaves j)
  let xj : ∀ j, Vj j := fun j ↦ Classical.choose (hZero j)
  have hxj : ∀ j, (fLeaf j).vertex (xj j) = 0 := fun j ↦ Classical.choose_spec (hZero j)
  obtain ⟨W, T, F, _, hSeq, _⟩ :=
    exists_isSeqOnePointGluedPrefix 0 Vj Gj fLeaf xj hxj
      ((∑ k : Fin m, α k) - 1) (Nat.sub_lt hM Nat.one_pos)
  have hfinVj : ∀ j, Finite (Vj j) := fun j ↦ by
    have _ := B.toBase.finV (idx j)
    infer_instance
  obtain ⟨hfinW, hmagW⟩ :=
    isUniformCompoundOddEdgeWMagic_of_isSeqOnePointGluedPrefix hSeq hfinVj hComp
  obtain ⟨hConnW, hBipW⟩ := connected_and_isBipartite_of_isSeqOnePointGluedPrefix hSeq
    (fun j ↦ connected_attachPendants (B.toBase.conn (idx j)) (nLeaves j))
    (fun j ↦ isBipartite_attachPendants (B.toBase.bip (idx j)) (nLeaves j))
  exact ⟨W, hfinW, T, F, hConnW, hBipW, hmagW, u₀, dec, fLeaf,
    fun j ↦ by rw [singleVertexCount_self]; exact hm₀, hComp, hSeq⟩

/-- Lower bound `2 * q - 1 ≤ k` for every odd-edge edge-magic total coloring (`1 ≤ q`). -/
theorem two_mul_ncard_sub_one_le_of_edgeMagic {G : SimpleGraph V}
    {f : TotalColoring G} {k : ℕ} (hq : 1 ≤ G.edgeSet.ncard)
    (hSpec : IsOddEdgeWMagicTotalSpec .edgeMagic G f k) :
    2 * G.edgeSet.ncard - 1 ≤ k := by
  have hmem : 2 * G.edgeSet.ncard - 1 ∈ Set.range f.edge := by
    rw [hSpec.2.1, mem_oddInterval_iff]
    exact ⟨⟨G.edgeSet.ncard - 1, by omega⟩, by omega⟩
  obtain ⟨⟨e, he⟩, hfe⟩ := hmem
  induction e using Sym2.inductionOn with | _ u v =>
  have hadj : G.Adj u v := he
  have hEq := (wMagicEq_edgeMagic.mp (hSpec.2.2 u v hadj)).2
  have hval : f.edgeVal u v hadj = 2 * G.edgeSet.ncard - 1 := hfe
  omega

/-- Lower bound `2 * q - 1 ≤ k` for every odd-edge edge-difference total coloring (`1 ≤ q`). -/
theorem two_mul_ncard_sub_one_le_of_edgeDifference {G : SimpleGraph V}
    {f : TotalColoring G} {k : ℕ} (hq : 1 ≤ G.edgeSet.ncard)
    (hSpec : IsOddEdgeWMagicTotalSpec .edgeDifference G f k) :
    2 * G.edgeSet.ncard - 1 ≤ k := by
  have hmem : 2 * G.edgeSet.ncard - 1 ∈ Set.range f.edge := by
    rw [hSpec.2.1, mem_oddInterval_iff]
    exact ⟨⟨G.edgeSet.ncard - 1, by omega⟩, by omega⟩
  obtain ⟨⟨e, he⟩, hfe⟩ := hmem
  induction e using Sym2.inductionOn with | _ u v =>
  have hadj : G.Adj u v := he
  have hEq := (wMagicEq_edgeDifference.mp (hSpec.2.2 u v hadj)).2
  have hval : f.edgeVal u v hadj = 2 * G.edgeSet.ncard - 1 := hfe
  omega

/-- Sharp obstruction for `rem:55555555555` (`L2089`): `K_2` (`pathGraph 2`) admits an odd-edge
edge-magic / edge-difference total coloring with `k* = 1`, yet attaching `m ≥ 1` leaves makes it
impossible to satisfy `IsOddEdgeWMagicTotalSpec` with fixed constant `k* = 1`. -/
theorem not_exists_fixed_kStar_leaf_extension_K2 (kind : WMagicKind)
    (hk : kind = .edgeMagic ∨ kind = .edgeDifference)
    (nLeaves : Fin 2 → ℕ) (hm : 1 ≤ ∑ v : Fin 2, nLeaves v) :
    ¬ ∃ f : TotalColoring ((pathGraph 2).attachPendants nLeaves),
        IsOddEdgeWMagicTotalSpec kind ((pathGraph 2).attachPendants nLeaves) f 1 := by
  rintro ⟨f, hf⟩
  have hq2 : (pathGraph 2).edgeSet.ncard = 1 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    have h := (isTree_pathGraph.mpr (by decide : (2 : ℕ) ≠ 0)).card_edgeFinset
    simpa using h
  have hq : ((pathGraph 2).attachPendants nLeaves).edgeSet.ncard = 1 + ∑ v : Fin 2, nLeaves v := by
    rw [ncard_edgeSet_attachPendants, hq2]
  rcases hk with rfl | rfl
  · have hle := two_mul_ncard_sub_one_le_of_edgeMagic (by omega) hf
    omega
  · have hle := two_mul_ncard_sub_one_le_of_edgeDifference (by omega) hf
    omega

end UniformLARVC

section VertexCoincide

variable {V : Type*}

/-- Loop-avoidance condition for quotienting a graph `G` by an equivalence relation `R`: no two
adjacent vertices are identified. -/
def NoLoop (G : SimpleGraph V) (R : Setoid V) : Prop :=
  ∀ u v : V, G.Adj u v → ¬ R.r u v

/-- Multiple-edge avoidance condition for quotienting `G` by `R`: distinct edges of `G` do not
collapse onto the same pair of equivalence classes. -/
def NoEdgeCollision (G : SimpleGraph V) (R : Setoid V) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : V⦄, G.Adj u₁ v₁ → G.Adj u₂ v₂ →
    s(Quotient.mk R u₁, Quotient.mk R v₁) = s(Quotient.mk R u₂, Quotient.mk R v₂) →
    s(u₁, v₁) = s(u₂, v₂)

/-- The vertex-coincided quotient graph `G_{v-coin}` on `Quotient R` (`rem:333333`). -/
def vertexCoincideGraph (G : SimpleGraph V) (R : Setoid V) : SimpleGraph (Quotient R) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ u v : V, Quotient.mk R u = q₁ ∧ Quotient.mk R v = q₂ ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma vertexCoincideGraph_adj_iff (G : SimpleGraph V) (R : Setoid V) (q₁ q₂ : Quotient R) :
    (vertexCoincideGraph G R).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ u v : V, Quotient.mk R u = q₁ ∧ Quotient.mk R v = q₂ ∧ G.Adj u v := Iff.rfl

/-- Canonical graph homomorphism `G →g vertexCoincideGraph G R` under `NoLoop G R`. -/
def vertexCoincideHom (G : SimpleGraph V) (R : Setoid V) (hNoLoop : NoLoop G R) :
    G →g vertexCoincideGraph G R where
  toFun := Quotient.mk R
  map_rel' {u v} hadj :=
    ⟨fun h ↦ hNoLoop u v hadj (Quotient.exact h), u, v, rfl, rfl, hadj⟩

@[simp, grind =]
lemma vertexCoincideHom_apply (G : SimpleGraph V) (R : Setoid V) (hNoLoop : NoLoop G R) (v : V) :
    vertexCoincideHom G R hNoLoop v = Quotient.mk R v := rfl

/-- Vertex-coinciding preserves connectedness. -/
theorem connected_vertexCoincideGraph {G : SimpleGraph V} (R : Setoid V)
    (hNoLoop : NoLoop G R) (hConn : G.Connected) :
    (vertexCoincideGraph G R).Connected :=
  hConn.map (vertexCoincideHom G R hNoLoop) Quotient.mk_surjective

/-- When `R` respects a bipartition `(X, Y)` of `G`, `vertexCoincideGraph G R` remains bipartite. -/
theorem isBipartitePartition_vertexCoincideGraph {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) (R : Setoid V)
    (hResp : ∀ u v : V, R.r u v → (u ∈ X ↔ v ∈ X)) :
    IsBipartitePartition (vertexCoincideGraph G R)
      (Quotient.mk R '' X) (Quotient.mk R '' Y) := by
  refine ⟨⟨Set.disjoint_left.mpr ?_, ?_⟩, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    have huv : u ∈ X ↔ v ∈ X := hResp u v (Quotient.exact hEq.symm)
    exact hPart.notMem_right_of_mem (huv.mp hu) hv
  · rintro q₁ q₂ ⟨_, u, v, rfl, rfl, hadj⟩
    rcases hPart.bipartite.mem_of_adj hadj with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact Or.inl ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · exact Or.inr ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  · ext q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    rcases hPart.mem_or_mem v with hv | hv
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩

/-- Explicit edge bijection `G.edgeSet ≃ (vertexCoincideGraph G R).edgeSet` when `R` avoids
both loops and multiple-edge collisions. -/
noncomputable def vertexCoincideEdgeEquiv (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R) :
    G.edgeSet ≃ (vertexCoincideGraph G R).edgeSet :=
  Equiv.ofBijective
    (fun e ↦ (vertexCoincideHom G R hNoLoop).mapEdgeSet e)
    ⟨by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
      induction e₁ using Sym2.inductionOn with | _ u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with | _ u₂ v₂ =>
      exact Subtype.ext (hNoColl he₁ he₂ (congrArg Subtype.val h)),
    by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with | _ q₁ q₂ =>
      rcases (vertexCoincideGraph_adj_iff G R q₁ q₂).mp he with ⟨_, u, v, rfl, rfl, hadj⟩
      exact ⟨⟨s(u, v), hadj⟩, rfl⟩⟩

/-- Edge-count preservation under loop-free, collision-free vertex-coinciding. -/
theorem ncard_edgeSet_vertexCoincideGraph [Finite V] (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R) :
    (vertexCoincideGraph G R).edgeSet.ncard = G.edgeSet.ncard := by
  classical
  have h1 : Fintype V := Fintype.ofFinite V
  have hQ : Fintype (Quotient R) := Fintype.ofFinite (Quotient R)
  have hE1 : Fintype G.edgeSet := Fintype.ofFinite _
  have hE2 : Fintype (vertexCoincideGraph G R).edgeSet := Fintype.ofFinite _
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    ← Fintype.card_congr (vertexCoincideEdgeEquiv G R hNoLoop hNoColl),
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Descend a `TotalColoring` `f` on `G` to `vertexCoincideGraph G R` when `R` identifies only
same-colored vertices and avoids loops and edge collisions. -/
noncomputable def vertexCoincideTotalColoring (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R)
    (f : TotalColoring G) (hCol : ∀ u v : V, R.r u v → f.vertex u = f.vertex v) :
    TotalColoring (vertexCoincideGraph G R) where
  vertex := Quotient.lift f.vertex hCol
  edge e := f.edge ((vertexCoincideEdgeEquiv G R hNoLoop hNoColl).symm e)

@[simp, grind =]
lemma vertexCoincideTotalColoring_vertex (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R)
    (f : TotalColoring G) (hCol : ∀ u v : V, R.r u v → f.vertex u = f.vertex v) (v : V) :
    (vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol).vertex (Quotient.mk R v) =
      f.vertex v := rfl

@[simp, grind =]
lemma vertexCoincideTotalColoring_edge (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R)
    (f : TotalColoring G) (hCol : ∀ u v : V, R.r u v → f.vertex u = f.vertex v)
    (e₀ : G.edgeSet) :
    (vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol).edge
        (vertexCoincideEdgeEquiv G R hNoLoop hNoColl e₀) = f.edge e₀ := by
  dsimp only [vertexCoincideTotalColoring]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma vertexCoincideTotalColoring_edgeVal (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R)
    (f : TotalColoring G) (hCol : ∀ u v : V, R.r u v → f.vertex u = f.vertex v)
    (u v : V) (h : G.Adj u v) :
    (vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol).edgeVal
        (Quotient.mk R u) (Quotient.mk R v) ((vertexCoincideHom G R hNoLoop).map_adj h) =
      f.edgeVal u v h :=
  vertexCoincideTotalColoring_edge G R hNoLoop hNoColl f hCol ⟨s(u, v), h⟩

/-- Loop-free, collision-free vertex-coinciding preserves `IsUniformCompoundOddEdgeWMagic`. -/
theorem isUniformCompoundOddEdgeWMagic_vertexCoincide [Finite V] {kind : WMagicKind}
    {kStar : ℕ} {twin : Bool} (G : SimpleGraph V) (R : Setoid V)
    (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R)
    (f : TotalColoring G) (hCol : ∀ u v : V, R.r u v → f.vertex u = f.vertex v)
    (hmag : IsUniformCompoundOddEdgeWMagic kind kStar twin G f) :
    IsUniformCompoundOddEdgeWMagic kind kStar twin (vertexCoincideGraph G R)
      (vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol) := by
  have hncard := ncard_edgeSet_vertexCoincideGraph G R hNoLoop hNoColl
  refine ⟨by rw [hncard]; exact hmag.1, ?_, ?_, ?_⟩
  · cases twin with
    | false =>
      intro q
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      rw [vertexCoincideTotalColoring_vertex, hncard]
      exact hmag.2.1 v
    | true =>
      intro q
      obtain ⟨v, rfl⟩ := Quotient.exists_rep q
      rw [vertexCoincideTotalColoring_vertex, hncard]
      exact hmag.2.1 v
  · intro e
    obtain ⟨e₀, rfl⟩ := (vertexCoincideEdgeEquiv G R hNoLoop hNoColl).surjective e
    rw [vertexCoincideTotalColoring_edge, hncard]
    exact hmag.2.2.1 e₀
  · intro q₁ q₂ hq
    rcases (vertexCoincideGraph_adj_iff G R q₁ q₂).mp hq with ⟨_, u, v, rfl, rfl, huv⟩
    change WMagicEq kind kStar (f.vertex u) (f.vertex v)
      ((vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol).edgeVal _ _ _)
    rw [vertexCoincideTotalColoring_edgeVal G R hNoLoop hNoColl f hCol u v huv]
    exact hmag.2.2.2 u v huv

/-- Loop-free, collision-free vertex-coinciding preserves full `IsOddEdgeWMagicTotalSpec`. -/
theorem isOddEdgeWMagicTotalSpec_vertexCoincide [Finite V] {kind : WMagicKind} {kStar : ℕ}
    (G : SimpleGraph V) (R : Setoid V) (hNoLoop : NoLoop G R) (hNoColl : NoEdgeCollision G R)
    (f : TotalColoring G) (hCol : ∀ u v : V, R.r u v → f.vertex u = f.vertex v)
    (hSpec : IsOddEdgeWMagicTotalSpec kind G f kStar) :
    IsOddEdgeWMagicTotalSpec kind (vertexCoincideGraph G R)
      (vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol) kStar := by
  have hncard := ncard_edgeSet_vertexCoincideGraph G R hNoLoop hNoColl
  refine ⟨?_, ?_, ?_⟩
  · intro q
    obtain ⟨v, rfl⟩ := Quotient.exists_rep q
    rw [vertexCoincideTotalColoring_vertex, hncard]
    exact hSpec.1 v
  · rw [hncard, ← hSpec.2.1]
    ext n
    constructor
    · rintro ⟨e, rfl⟩
      obtain ⟨e₀, rfl⟩ := (vertexCoincideEdgeEquiv G R hNoLoop hNoColl).surjective e
      exact ⟨e₀, (vertexCoincideTotalColoring_edge G R hNoLoop hNoColl f hCol e₀).symm⟩
    · rintro ⟨e₀, rfl⟩
      exact ⟨vertexCoincideEdgeEquiv G R hNoLoop hNoColl e₀,
        vertexCoincideTotalColoring_edge G R hNoLoop hNoColl f hCol e₀⟩
  · intro q₁ q₂ hq
    rcases (vertexCoincideGraph_adj_iff G R q₁ q₂).mp hq with ⟨_, u, v, rfl, rfl, huv⟩
    change WMagicEq kind kStar (f.vertex u) (f.vertex v)
      ((vertexCoincideTotalColoring G R hNoLoop hNoColl f hCol).edgeVal _ _ _)
    rw [vertexCoincideTotalColoring_edgeVal G R hNoLoop hNoColl f hCol u v huv]
    exact hSpec.2.2 u v huv

/-- Identifying ALL same-colored vertices via `Setoid.ker f.vertex` turns a non-injective total
coloring into an injective vertex labeling on the quotient graph. -/
theorem injective_vertexCoincideTotalColoring_of_ker (G : SimpleGraph V) (f : TotalColoring G)
    (hNoLoop : NoLoop G (Setoid.ker f.vertex))
    (hNoColl : NoEdgeCollision G (Setoid.ker f.vertex)) :
    Function.Injective
      (vertexCoincideTotalColoring G (Setoid.ker f.vertex) hNoLoop hNoColl f
        (fun _ _ h ↦ h)).vertex := by
  intro q₁ q₂ h
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨v, rfl⟩ := Quotient.exists_rep q₂
  exact Quotient.sound h

end VertexCoincide

end Papers.arxiv_2205_02477
