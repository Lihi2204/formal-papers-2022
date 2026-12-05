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

public import PaperLib.Combinatorics.SimpleGraph.OnePointUnion.Basic
public import Papers.arxiv_2205_02477.Defs

/-!
# One-Point Union and Pendant-Tree Structural API

Structural graph and total-coloring results for generalized one-point unions `onePointUnion G x`,
binary one-point unions `onePointUnionPair G₁ G₂ x₁ x₂`, and pendant-leaf extensions
`G.attachPendants count` used across Sections 4–6 of `arXiv:2205.02477`.

## Main declarations

* **Generalized one-point union**: `connected_onePointUnion`, `isAcyclic_onePointUnion`,
  `isTree_onePointUnion`, `isBipartitePartition_onePointUnion`, `isBipartite_onePointUnion`,
  `onePointUnionEdgeEquiv`, `ncard_edgeSet_onePointUnion`, `onePointUnionTotalColoring`,
  `onePointUnionTotalColoring_pullback`.
* **Binary one-point union**: `connected_onePointUnionPair`, `isAcyclic_onePointUnionPair`,
  `isTree_onePointUnionPair`, `isBipartite_onePointUnionPair`, `onePointUnionPairEdgeEquiv`,
  `ncard_edgeSet_onePointUnionPair`, `onePointUnionPairTotalColoring`.
* **Pendant trees**: `isAcyclic_attachPendants`, `isTree_attachPendants`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

section Generalized

variable {ι : Type*} {V : ι → Type*} {G : ∀ i, SimpleGraph (V i)} {x : ∀ i, V i}

/-- A generalized one-point union of connected graphs over a nonempty index type is connected. -/
theorem connected_onePointUnion [Nonempty ι] (hConn : ∀ i, (G i).Connected) :
    (onePointUnion G x).Connected := by
  have hne : Nonempty (OnePointUnionVertex x) := ⟨onePointUnionCenter x⟩
  have hreach : ∀ u : OnePointUnionVertex x,
      (onePointUnion G x).Reachable (onePointUnionCenter x) u := by
    intro u
    obtain ⟨i, v, rfl⟩ := exists_onePointUnionMk x u
    rw [← onePointUnionMk_eq_onePointUnionCenter x i]
    exact ((hConn i) (x i) v).map (onePointUnionEmb G x i).toHom
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private def onePointUnionProj [DecidableEq ι] (x : ∀ i, V i) (i₀ : ι) :
    OnePointUnionVertex x → V i₀ :=
  Quotient.lift
    (fun a : Σ i, V i ↦ if h : a.1 = i₀ then h ▸ a.2 else x i₀)
    (fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
      rcases (onePointUnionSetoid_r_mk x i j u v).mp h with ⟨rfl, he⟩ | ⟨rfl, rfl⟩
      · obtain rfl := eq_of_heq he; rfl
      · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
        · subst hi; subst hj; rfl
        · subst hi; simp [hj]
        · subst hj; simp [hi]
        · simp [hi, hj])

private lemma onePointUnionProj_mk_self [DecidableEq ι] (x : ∀ i, V i) (i₀ : ι) (v : V i₀) :
    onePointUnionProj x i₀ (onePointUnionMk x i₀ v) = v := by
  rw [onePointUnionMk_def]
  change (if h : i₀ = i₀ then h ▸ v else x i₀) = v
  simp

private lemma onePointUnionProj_mk_of_ne [DecidableEq ι] (x : ∀ i, V i) {i i₀ : ι} (h : i ≠ i₀)
    (v : V i) : onePointUnionProj x i₀ (onePointUnionMk x i v) = x i₀ := by
  rw [onePointUnionMk_def]
  change (if hi : i = i₀ then hi ▸ v else x i₀) = x i₀
  simp [h]

/-- A generalized one-point union of acyclic graphs is acyclic. -/
theorem isAcyclic_onePointUnion (hAcyc : ∀ i, (G i).IsAcyclic) :
    (onePointUnion G x).IsAcyclic := by
  classical
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rcases huv with ⟨i₀, a₀, b₀, rfl, rfl, hadj₀⟩
  have hbr := isAcyclic_iff_forall_adj_isBridge.mp (hAcyc i₀) hadj₀
  rw [isBridge_iff] at hbr ⊢
  rintro ⟨p⟩
  apply hbr
  suffices hwalk : ∀ {c d : OnePointUnionVertex x},
      ((onePointUnion G x).deleteEdges
        {s(onePointUnionMk x i₀ a₀, onePointUnionMk x i₀ b₀)}).Walk c d →
      ((G i₀).deleteEdges {s(a₀, b₀)}).Reachable
        (onePointUnionProj x i₀ c) (onePointUnionProj x i₀ d) by
    simpa [onePointUnionProj_mk_self] using hwalk p
  intro c d q
  induction q with
  | nil => exact Reachable.refl _
  | @cons c e _ hce _ ih =>
    rw [deleteEdges_adj] at hce
    rcases hce.1 with ⟨j, a, b, hca, heb, hadj⟩
    subst hca; subst heb
    by_cases hj : j = i₀
    · subst hj
      have hne : s(a, b) ∉ ({s(a₀, b₀)} : Set (Sym2 (V j))) := fun hmem ↦ hce.2 <| by
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at hmem ⊢
        rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      refine Reachable.trans ?_ ih
      rw [onePointUnionProj_mk_self, onePointUnionProj_mk_self]
      exact Adj.reachable (deleteEdges_adj.mpr ⟨hadj, hne⟩)
    · rw [onePointUnionProj_mk_of_ne x hj] at ih ⊢
      exact ih

/-- A generalized one-point union of trees over a nonempty index type is a tree. -/
theorem isTree_onePointUnion [Nonempty ι] (hTree : ∀ i, (G i).IsTree) :
    (onePointUnion G x).IsTree :=
  ⟨connected_onePointUnion (fun i ↦ (hTree i).connected),
    isAcyclic_onePointUnion (fun i ↦ (hTree i).isAcyclic)⟩

/-- Canonical `IsBipartitePartition` on `onePointUnion G x` when every basepoint `x i` lies in the
left part `X i`. -/
theorem isBipartitePartition_onePointUnion
    {X Y : ∀ i, Set (V i)} (hPart : ∀ i, IsBipartitePartition (G i) (X i) (Y i))
    (hx : ∀ i, x i ∈ X i) :
    IsBipartitePartition (onePointUnion G x)
      {u | ∃ i a, a ∈ X i ∧ onePointUnionMk x i a = u}
      {u | ∃ i b, b ∈ Y i ∧ onePointUnionMk x i b = u} := by
  classical
  let col : OnePointUnionVertex x → Bool :=
    Quotient.lift (fun ⟨i, v⟩ ↦ decide (v ∈ Y i)) fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
      rcases (onePointUnionSetoid_r_mk x i j u v).mp h with ⟨rfl, he⟩ | ⟨rfl, rfl⟩
      · obtain rfl := eq_of_heq he; rfl
      · simp [(hPart i).notMem_right_of_mem (hx i), (hPart j).notMem_right_of_mem (hx j)]
  have hcol_adj : ∀ {u v : OnePointUnionVertex x},
      (onePointUnion G x).Adj u v → col u ≠ col v := by
    rintro u v ⟨i, a, b, rfl, rfl, hab⟩
    change decide (a ∈ Y i) ≠ decide (b ∈ Y i)
    rcases (hPart i).bipartite.mem_of_adj hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [(hPart i).notMem_right_of_mem ha, hb]
    · simp [ha, (hPart i).notMem_right_of_mem hb]
  have hmemX : ∀ u, u ∈ {u | ∃ i a, a ∈ X i ∧ onePointUnionMk x i a = u} ↔ col u = false := by
    intro u
    constructor
    · rintro ⟨i, a, ha, rfl⟩
      change decide (a ∈ Y i) = false
      simp [(hPart i).notMem_right_of_mem ha]
    · intro h
      obtain ⟨i, a, rfl⟩ := exists_onePointUnionMk x u
      change decide (a ∈ Y i) = false at h
      simp only [decide_eq_false_iff_not] at h
      rcases (hPart i).mem_or_mem a with ha | ha
      · exact ⟨i, a, ha, rfl⟩
      · exact absurd ha h
  have hmemY : ∀ u, u ∈ {u | ∃ i b, b ∈ Y i ∧ onePointUnionMk x i b = u} ↔ col u = true := by
    intro u
    constructor
    · rintro ⟨i, b, hb, rfl⟩
      change decide (b ∈ Y i) = true
      simp [hb]
    · intro h
      obtain ⟨i, b, rfl⟩ := exists_onePointUnionMk x u
      change decide (b ∈ Y i) = true at h
      simp only [decide_eq_true_eq] at h
      exact ⟨i, b, h, rfl⟩
  refine ⟨⟨Set.disjoint_left.mpr fun u h1 h2 ↦ ?_, fun {u v} huv ↦ ?_⟩, ?_⟩
  · rw [hmemX] at h1; rw [hmemY] at h2; simp [h1] at h2
  · have hne := hcol_adj huv
    rw [hmemX, hmemY, hmemX, hmemY]
    cases hcu : col u <;> cases hcv : col v <;> simp_all
  · ext u
    simp only [Set.mem_union, hmemX, hmemY, Set.mem_univ, iff_true]
    cases col u <;> simp

/-- A generalized one-point union of bipartite graphs is bipartite. -/
theorem isBipartite_onePointUnion (hBip : ∀ i, (G i).IsBipartite) :
    (onePointUnion G x).IsBipartite := by
  classical
  have hP : ∀ i, ∃ X Y, IsBipartitePartition (G i) X Y ∧ x i ∈ X := fun i ↦ by
    obtain ⟨X, Y, hXY⟩ := exists_isBipartitePartition_iff.mpr (hBip i)
    rcases hXY.mem_or_mem (x i) with hx | hx
    · exact ⟨X, Y, hXY, hx⟩
    · exact ⟨Y, X, hXY.symm, hx⟩
  choose X Y hXY hx using hP
  exact exists_isBipartitePartition_iff.mp
    ⟨_, _, isBipartitePartition_onePointUnion hXY hx⟩

/-- Explicit edge bijection `(Σ i, (G i).edgeSet) ≃ (onePointUnion G x).edgeSet`. -/
noncomputable def onePointUnionEdgeEquiv (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    (Σ i, (G i).edgeSet) ≃ (onePointUnion G x).edgeSet :=
  Equiv.ofBijective
    (fun ⟨i, e⟩ ↦ (onePointUnionEmb G x i).mapEdgeSet e)
    ⟨by
      rintro ⟨i, ⟨e₁, he₁⟩⟩ ⟨j, ⟨e₂, he₂⟩⟩ h
      induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
      induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
      have h1 : (G i).Adj a₁ b₁ := he₁
      have heq : s(onePointUnionMk x i a₁, onePointUnionMk x i b₁) =
          s(onePointUnionMk x j a₂, onePointUnionMk x j b₂) := congrArg Subtype.val h
      have hij : i = j := by
        by_contra hne
        have hmem1 : onePointUnionMk x i a₁ = onePointUnionMk x j a₂ ∨
            onePointUnionMk x i a₁ = onePointUnionMk x j b₂ :=
          Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ (onePointUnionMk x i b₁))
        have ha1 : a₁ = x i := by
          rcases hmem1 with hm | hm <;>
            exact ((onePointUnionMk_eq_of_ne_iff x hne).mp hm).1
        have hmem2 : onePointUnionMk x i b₁ = onePointUnionMk x j a₂ ∨
            onePointUnionMk x i b₁ = onePointUnionMk x j b₂ :=
          Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right (onePointUnionMk x i a₁) _)
        have hb1 : b₁ = x i := by
          rcases hmem2 with hm | hm <;>
            exact ((onePointUnionMk_eq_of_ne_iff x hne).mp hm).1
        exact h1.ne (ha1.trans hb1.symm)
      subst hij
      congr 1
      exact Subtype.ext (Sym2.map.injective (onePointUnionMk_injective x i) heq),
    by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with | _ u v =>
      rcases he with ⟨i, a, b, ha, hb, hab⟩
      have ha' : onePointUnionMk x i a = u := ha
      have hb' : onePointUnionMk x i b = v := hb
      exact ⟨⟨i, ⟨s(a, b), hab⟩⟩, Subtype.ext <| by
        change s(onePointUnionMk x i a, onePointUnionMk x i b) = s(u, v)
        rw [ha', hb']⟩⟩

@[simp, grind =]
lemma onePointUnionEdgeEquiv_apply (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i)
    (i : ι) (e : (G i).edgeSet) :
    (onePointUnionEdgeEquiv G x ⟨i, e⟩).1 = Sym2.map (onePointUnionMk x i) e.1 := rfl

/-- Exact edge-count identity `(onePointUnion G x).edgeSet.ncard = ∑ i, (G i).edgeSet.ncard`. -/
theorem ncard_edgeSet_onePointUnion [Fintype ι] [∀ i, Finite (V i)]
    (G : ∀ i, SimpleGraph (V i)) (x : ∀ i, V i) :
    (onePointUnion G x).edgeSet.ncard = ∑ i : ι, (G i).edgeSet.ncard := by
  classical
  have hfinV : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  have hfinE : ∀ i, Fintype (G i).edgeSet := fun i ↦ Fintype.ofFinite _
  have hfinU : Fintype (onePointUnion G x).edgeSet :=
    Fintype.ofEquiv _ (onePointUnionEdgeEquiv G x)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    ← Fintype.card_congr (onePointUnionEdgeEquiv G x), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Descend a family of `TotalColoring`s agreeing on the basepoints `x i` to `onePointUnion G x`. -/
noncomputable def onePointUnionTotalColoring {G : ∀ i, SimpleGraph (V i)} {x : ∀ i, V i}
    (f : ∀ i, TotalColoring (G i)) (c₀ : ℕ) (hbase : ∀ i, (f i).vertex (x i) = c₀) :
    TotalColoring (onePointUnion G x) where
  vertex := Quotient.lift (fun ⟨i, v⟩ ↦ (f i).vertex v) fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
    rcases (onePointUnionSetoid_r_mk x i j u v).mp h with ⟨rfl, he⟩ | ⟨rfl, rfl⟩
    · obtain rfl := eq_of_heq he; rfl
    · exact (hbase i).trans (hbase j).symm
  edge e :=
    let p := (onePointUnionEdgeEquiv G x).symm e
    (f p.1).edge p.2

@[simp, grind =]
lemma onePointUnionTotalColoring_vertex_mk (f : ∀ i, TotalColoring (G i)) (c₀ : ℕ)
    (hbase : ∀ i, (f i).vertex (x i) = c₀) (i : ι) (v : V i) :
    (onePointUnionTotalColoring f c₀ hbase).vertex (onePointUnionMk x i v) = (f i).vertex v := rfl

@[simp, grind =]
lemma onePointUnionTotalColoring_edge_mk (f : ∀ i, TotalColoring (G i)) (c₀ : ℕ)
    (hbase : ∀ i, (f i).vertex (x i) = c₀) (i : ι) (eᵢ : (G i).edgeSet) :
    (onePointUnionTotalColoring f c₀ hbase).edge (onePointUnionEdgeEquiv G x ⟨i, eᵢ⟩) =
      (f i).edge eᵢ := by
  dsimp only [onePointUnionTotalColoring]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma onePointUnionTotalColoring_edgeVal_mk (f : ∀ i, TotalColoring (G i)) (c₀ : ℕ)
    (hbase : ∀ i, (f i).vertex (x i) = c₀) (i : ι) (u v : V i) (h : (G i).Adj u v) :
    (onePointUnionTotalColoring f c₀ hbase).edgeVal
        (onePointUnionMk x i u) (onePointUnionMk x i v)
        ((onePointUnion_adj_mk_mk G x i u v).mpr h) =
      (f i).edgeVal u v h :=
  onePointUnionTotalColoring_edge_mk f c₀ hbase i ⟨s(u, v), h⟩

theorem onePointUnionTotalColoring_pullback (f : ∀ i, TotalColoring (G i)) (c₀ : ℕ)
    (hbase : ∀ i, (f i).vertex (x i) = c₀) (i : ι) :
    (onePointUnionTotalColoring f c₀ hbase).pullback (onePointUnionEmb G x i) = f i := by
  refine TotalColoring.ext (funext fun _ ↦ rfl) (EdgeLabeling.ext_get fun a b h ↦ ?_)
  exact onePointUnionTotalColoring_edgeVal_mk f c₀ hbase i a b h

end Generalized

section Binary

variable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {x₁ : V₁} {x₂ : V₂}

/-- Binary one-point union of connected graphs is connected. -/
theorem connected_onePointUnionPair (h₁ : G₁.Connected) (h₂ : G₂.Connected) :
    (onePointUnionPair G₁ G₂ x₁ x₂).Connected := by
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  have hne : Nonempty (GluingVertex φ) := ⟨gluingInl φ x₁⟩
  have hreach : ∀ u : GluingVertex φ,
      (onePointUnionPair G₁ G₂ x₁ x₂).Reachable (gluingInl φ x₁) u := by
    intro u
    obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := gluingVertex_eq_inl_or_inr φ u
    · exact (h₁ x₁ a).map (gluingInlEmb φ).toHom
    · rw [gluingInl_onePointUnionPair_basepoint]
      exact (h₂ x₂ b).map (gluingInrEmb φ).toHom
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

/-- Binary one-point union of acyclic graphs is acyclic. -/
theorem isAcyclic_onePointUnionPair (h₁ : G₁.IsAcyclic) (h₂ : G₂.IsAcyclic) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsAcyclic := by
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let p₁ : GluingVertex φ → V₁ := onePointUnionPairLift id (fun _ ↦ x₁) rfl
  let p₂ : GluingVertex φ → V₂ := onePointUnionPairLift (fun _ ↦ x₂) id rfl
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [glue_adj_def] at huv
  rcases huv with ⟨a₁, a₂, rfl, rfl, hadj⟩ | ⟨b₁, b₂, rfl, rfl, hadj⟩
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp h₁ hadj
    rw [isBridge_iff] at hbr ⊢
    rintro ⟨q⟩
    apply hbr
    suffices hw : ∀ {c d : GluingVertex φ},
        ((onePointUnionPair G₁ G₂ x₁ x₂).deleteEdges
          {s(gluingInl φ a₁, gluingInl φ a₂)}).Walk c d →
        (G₁.deleteEdges {s(a₁, a₂)}).Reachable (p₁ c) (p₁ d) by
      simpa [p₁] using hw q
    intro c d q'
    induction q' with
    | nil => exact Reachable.refl _
    | @cons c e _ hce _ ih =>
      rw [deleteEdges_adj] at hce
      rcases (glue_adj_def φ c e).mp hce.1 with
        ⟨u₁, u₂, hc, he, hu⟩ | ⟨v₁, v₂, hc, he, _⟩
      · subst hc; subst he
        have hne : s(u₁, u₂) ∉ ({s(a₁, a₂)} : Set (Sym2 V₁)) := fun hm ↦ hce.2 <| by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        refine Reachable.trans ?_ ih
        exact Adj.reachable (deleteEdges_adj.mpr ⟨hu, hne⟩)
      · subst hc; subst he
        have h1 : p₁ (gluingInr φ v₁) = x₁ := rfl
        have h2 : p₁ (gluingInr φ v₂) = x₁ := rfl
        simpa [p₁, h1, h2] using ih
  · have hbr := isAcyclic_iff_forall_adj_isBridge.mp h₂ hadj
    rw [isBridge_iff] at hbr ⊢
    rintro ⟨q⟩
    apply hbr
    suffices hw : ∀ {c d : GluingVertex φ},
        ((onePointUnionPair G₁ G₂ x₁ x₂).deleteEdges
          {s(gluingInr φ b₁, gluingInr φ b₂)}).Walk c d →
        (G₂.deleteEdges {s(b₁, b₂)}).Reachable (p₂ c) (p₂ d) by
      simpa [p₂] using hw q
    intro c d q'
    induction q' with
    | nil => exact Reachable.refl _
    | @cons c e _ hce _ ih =>
      rw [deleteEdges_adj] at hce
      rcases (glue_adj_def φ c e).mp hce.1 with
        ⟨u₁, u₂, hc, he, _⟩ | ⟨v₁, v₂, hc, he, hv⟩
      · subst hc; subst he
        have h1 : p₂ (gluingInl φ u₁) = x₂ := rfl
        have h2 : p₂ (gluingInl φ u₂) = x₂ := rfl
        simpa [p₂, h1, h2] using ih
      · subst hc; subst he
        have hne : s(v₁, v₂) ∉ ({s(b₁, b₂)} : Set (Sym2 V₂)) := fun hm ↦ hce.2 <| by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        refine Reachable.trans ?_ ih
        exact Adj.reachable (deleteEdges_adj.mpr ⟨hv, hne⟩)

/-- Binary one-point union of trees is a tree. -/
theorem isTree_onePointUnionPair (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsTree :=
  ⟨connected_onePointUnionPair h₁.connected h₂.connected,
    isAcyclic_onePointUnionPair h₁.isAcyclic h₂.isAcyclic⟩

/-- Binary one-point union of bipartite graphs is bipartite. -/
theorem isBipartite_onePointUnionPair (h₁ : G₁.IsBipartite) (h₂ : G₂.IsBipartite) :
    (onePointUnionPair G₁ G₂ x₁ x₂).IsBipartite := by
  classical
  obtain ⟨X₁, Y₁, hP₁⟩ := exists_isBipartitePartition_iff.mpr h₁
  obtain ⟨X₂, Y₂, hP₂⟩ := exists_isBipartitePartition_iff.mpr h₂
  have h1 : ∃ X₁' Y₁', IsBipartitePartition G₁ X₁' Y₁' ∧ x₁ ∈ X₁' := by
    rcases hP₁.mem_or_mem x₁ with hx | hx
    · exact ⟨X₁, Y₁, hP₁, hx⟩
    · exact ⟨Y₁, X₁, hP₁.symm, hx⟩
  have h2 : ∃ X₂' Y₂', IsBipartitePartition G₂ X₂' Y₂' ∧ x₂ ∈ X₂' := by
    rcases hP₂.mem_or_mem x₂ with hx | hx
    · exact ⟨X₂, Y₂, hP₂, hx⟩
    · exact ⟨Y₂, X₂, hP₂.symm, hx⟩
  rcases h1 with ⟨A₁, B₁, hAB₁, hx₁⟩
  rcases h2 with ⟨A₂, B₂, hAB₂, hx₂⟩
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  let col : GluingVertex φ → Fin 2 :=
    onePointUnionPairLift (fun a ↦ if a ∈ B₁ then 1 else 0) (fun b ↦ if b ∈ B₂ then 1 else 0)
      (by simp [hAB₁.notMem_right_of_mem hx₁, hAB₂.notMem_right_of_mem hx₂])
  refine ⟨Coloring.mk col ?_⟩
  intro u v huv
  rw [glue_adj_def] at huv
  rcases huv with ⟨a₁, a₂, rfl, rfl, ha⟩ | ⟨b₁, b₂, rfl, rfl, hb⟩
  · change (if a₁ ∈ B₁ then (1 : Fin 2) else 0) ≠ (if a₂ ∈ B₁ then 1 else 0)
    rcases hAB₁.bipartite.mem_of_adj ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hAB₁.notMem_right_of_mem h1, h2]
    · simp [h1, hAB₁.notMem_right_of_mem h2]
  · change (if b₁ ∈ B₂ then (1 : Fin 2) else 0) ≠ (if b₂ ∈ B₂ then 1 else 0)
    rcases hAB₂.bipartite.mem_of_adj hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hAB₂.notMem_right_of_mem h1, h2]
    · simp [h1, hAB₂.notMem_right_of_mem h2]

/-- Explicit edge bijection `G₁.edgeSet ⊕ G₂.edgeSet ≃ (onePointUnionPair G₁ G₂ x₁ x₂).edgeSet`. -/
noncomputable def onePointUnionPairEdgeEquiv (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (x₁ : V₁) (x₂ : V₂) :
    G₁.edgeSet ⊕ G₂.edgeSet ≃ (onePointUnionPair G₁ G₂ x₁ x₂).edgeSet :=
  let φ := onePointUnionPairIso G₁ G₂ x₁ x₂
  Equiv.ofBijective
    (fun
      | .inl e => (gluingInlEmb φ).mapEdgeSet e
      | .inr e => (gluingInrEmb φ).mapEdgeSet e)
    ⟨by
      rintro (⟨e₁, he₁⟩ | ⟨e₁, he₁⟩) (⟨e₂, he₂⟩ | ⟨e₂, he₂⟩) h
      · induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
        have heq : s(gluingInl φ a₁, gluingInl φ b₁) = s(gluingInl φ a₂, gluingInl φ b₂) :=
          congrArg Subtype.val h
        exact congrArg Sum.inl (Subtype.ext (Sym2.map.injective (gluingInl_injective φ) heq))
      · exfalso
        induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
        have h1 : G₁.Adj a₁ b₁ := he₁
        have heq : s(gluingInl φ a₁, gluingInl φ b₁) = s(gluingInr φ a₂, gluingInr φ b₂) :=
          congrArg Subtype.val h
        have ha₁ : a₁ = x₁ := by
          have hm := Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left _ (gluingInl φ b₁))
          rcases hm with hm | hm <;>
            exact ((gluingInl_onePointUnionPair_eq_gluingInr_iff G₁ G₂ x₁ x₂ _ _).mp hm).1
        have hb₁ : b₁ = x₁ := by
          have hm := Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_right (gluingInl φ a₁) _)
          rcases hm with hm | hm <;>
            exact ((gluingInl_onePointUnionPair_eq_gluingInr_iff G₁ G₂ x₁ x₂ _ _).mp hm).1
        exact h1.ne (ha₁.trans hb₁.symm)
      · exfalso
        induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
        have h2 : G₁.Adj a₂ b₂ := he₂
        have heq : s(gluingInr φ a₁, gluingInr φ b₁) = s(gluingInl φ a₂, gluingInl φ b₂) :=
          congrArg Subtype.val h
        have ha₂ : a₂ = x₁ := by
          have hm := Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_left _ (gluingInl φ b₂))
          rcases hm with hm | hm <;>
            exact ((gluingInl_onePointUnionPair_eq_gluingInr_iff G₁ G₂ x₁ x₂ _ _).mp hm).1
        have hb₂ : b₂ = x₁ := by
          have hm := Sym2.mem_iff.mp (heq.symm ▸ Sym2.mem_mk_right (gluingInl φ a₂) _)
          rcases hm with hm | hm <;>
            exact ((gluingInl_onePointUnionPair_eq_gluingInr_iff G₁ G₂ x₁ x₂ _ _).mp hm).1
        exact h2.ne (ha₂.trans hb₂.symm)
      · induction e₁ using Sym2.inductionOn with | _ a₁ b₁ =>
        induction e₂ using Sym2.inductionOn with | _ a₂ b₂ =>
        have heq : s(gluingInr φ a₁, gluingInr φ b₁) = s(gluingInr φ a₂, gluingInr φ b₂) :=
          congrArg Subtype.val h
        exact congrArg Sum.inr (Subtype.ext (Sym2.map.injective (gluingInr_injective φ) heq)),
    by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with | _ u v =>
      rcases (glue_adj_def φ u v).mp he with
        ⟨a₁, a₂, ha₁, ha₂, ha⟩ | ⟨b₁, b₂, hb₁, hb₂, hb⟩
      · subst ha₁; subst ha₂; exact ⟨.inl ⟨s(a₁, a₂), ha⟩, rfl⟩
      · subst hb₁; subst hb₂; exact ⟨.inr ⟨s(b₁, b₂), hb⟩, rfl⟩⟩

/-- Exact edge-count identity for binary one-point union. -/
theorem ncard_edgeSet_onePointUnionPair [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (x₁ : V₁) (x₂ : V₂) :
    (onePointUnionPair G₁ G₂ x₁ x₂).edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard := by
  classical
  have h1 : Fintype V₁ := Fintype.ofFinite V₁
  have h2 : Fintype V₂ := Fintype.ofFinite V₂
  have hE1 : Fintype G₁.edgeSet := Fintype.ofFinite _
  have hE2 : Fintype G₂.edgeSet := Fintype.ofFinite _
  have hEU : Fintype (onePointUnionPair G₁ G₂ x₁ x₂).edgeSet :=
    Fintype.ofEquiv _ (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂)
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
    ← Fintype.card_congr (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂), Fintype.card_sum,
    Set.ncard_eq_toFinset_card', Set.toFinset_card,
    Set.ncard_eq_toFinset_card', Set.toFinset_card]

/-- Descend two `TotalColoring`s agreeing on the glued basepoints to `onePointUnionPair`. -/
noncomputable def onePointUnionPairTotalColoring (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) :
    TotalColoring (onePointUnionPair G₁ G₂ x₁ x₂) where
  vertex := onePointUnionPairLift f₁.vertex f₂.vertex hbase
  edge e :=
    match (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂).symm e with
    | .inl e₁ => f₁.edge e₁
    | .inr e₂ => f₂.edge e₂

@[simp, grind =]
lemma onePointUnionPairTotalColoring_vertex_inl (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) (a : V₁) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).vertex
        (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a) = f₁.vertex a := rfl

@[simp, grind =]
lemma onePointUnionPairTotalColoring_vertex_inr (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) (b : V₂) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).vertex
        (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b) = f₂.vertex b := rfl

@[simp, grind =]
lemma onePointUnionPairTotalColoring_edge_inl (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) (e₁ : G₁.edgeSet) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).edge
        (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂ (.inl e₁)) = f₁.edge e₁ := by
  dsimp only [onePointUnionPairTotalColoring]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma onePointUnionPairTotalColoring_edge_inr (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) (e₂ : G₂.edgeSet) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).edge
        (onePointUnionPairEdgeEquiv G₁ G₂ x₁ x₂ (.inr e₂)) = f₂.edge e₂ := by
  dsimp only [onePointUnionPairTotalColoring]
  rw [Equiv.symm_apply_apply]

@[simp, grind =]
lemma onePointUnionPairTotalColoring_edgeVal_inl (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) (a₁ a₂ : V₁) (h : G₁.Adj a₁ a₂) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).edgeVal
        (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a₁)
        (gluingInl (onePointUnionPairIso G₁ G₂ x₁ x₂) a₂)
        ((glue_adj_inl_inl _ a₁ a₂).mpr h) =
      f₁.edgeVal a₁ a₂ h :=
  onePointUnionPairTotalColoring_edge_inl f₁ f₂ hbase ⟨s(a₁, a₂), h⟩

@[simp, grind =]
lemma onePointUnionPairTotalColoring_edgeVal_inr (f₁ : TotalColoring G₁) (f₂ : TotalColoring G₂)
    (hbase : f₁.vertex x₁ = f₂.vertex x₂) (b₁ b₂ : V₂) (h : G₂.Adj b₁ b₂) :
    (onePointUnionPairTotalColoring f₁ f₂ hbase).edgeVal
        (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b₁)
        (gluingInr (onePointUnionPairIso G₁ G₂ x₁ x₂) b₂)
        ((glue_adj_inr_inr _ b₁ b₂).mpr h) =
      f₂.edgeVal b₁ b₂ h :=
  onePointUnionPairTotalColoring_edge_inr f₁ f₂ hbase ⟨s(b₁, b₂), h⟩

end Binary

section PendantTree

/-- Attaching pendant leaves preserves acyclicity. -/
theorem isAcyclic_attachPendants {V : Type*} {G : SimpleGraph V} (hAcyc : G.IsAcyclic)
    (count : V → ℕ) : (G.attachPendants count).IsAcyclic := by
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro (u | ⟨u, i⟩) (v | ⟨v, j⟩) huv
  · rw [attachPendants_adj_inl_inl] at huv
    have hbr := isAcyclic_iff_forall_adj_isBridge.mp hAcyc huv
    rw [isBridge_iff] at hbr ⊢
    rintro ⟨q⟩
    apply hbr
    let proj : (V ⊕ Σ w : V, Fin (count w)) → V := Sum.elim id Sigma.fst
    suffices hw : ∀ {c d : V ⊕ Σ w : V, Fin (count w)},
        ((G.attachPendants count).deleteEdges {s(Sum.inl u, Sum.inl v)}).Walk c d →
        (G.deleteEdges {s(u, v)}).Reachable (proj c) (proj d) by
      simpa [proj] using hw q
    intro c d q'
    induction q' with
    | nil => exact Reachable.rfl
    | @cons c e' _ hce _ ih =>
      rw [deleteEdges_adj] at hce
      rcases c with c₀ | ⟨c₀, ic⟩ <;> rcases e' with e₀ | ⟨e₀, ie⟩
      · have hne : s(c₀, e₀) ∉ ({s(u, v)} : Set _) := fun hm ↦ hce.2 <| by
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm ⊢
          rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        exact Reachable.trans (Adj.reachable (deleteEdges_adj.mpr ⟨hce.1, hne⟩)) ih
      · have heq : c₀ = e₀ := hce.1
        simpa [proj, heq] using ih
      · have heq : e₀ = c₀ := hce.1
        simpa [proj, heq] using ih
      · exact absurd hce.1 not_false
  · have hadj : u = v := huv
    subst hadj
    rw [isBridge_iff]
    rintro ⟨q⟩
    have hnot : ∀ {c d : V ⊕ Σ w : V, Fin (count w)},
        ((G.attachPendants count).deleteEdges {s(Sum.inl u, Sum.inr ⟨u, j⟩)}).Walk c d →
        (c = Sum.inr ⟨u, j⟩ ↔ d = Sum.inr ⟨u, j⟩) := by
      intro c d q'
      induction q' with
      | nil => exact Iff.rfl
      | @cons c e' _ hce _ ih =>
        rw [deleteEdges_adj] at hce
        refine Iff.trans ?_ ih
        rcases c with c₀ | ⟨c₀, ic⟩ <;> rcases e' with e₀ | ⟨e₀, ie⟩
        · simp
        · have hce' : c₀ = e₀ := hce.1
          subst hce'
          constructor
          · intro h; cases h
          · intro h
            obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
            obtain rfl : ie = j := eq_of_heq hij
            exact absurd (Set.mem_singleton_iff.mpr rfl) hce.2
        · have hce' : e₀ = c₀ := hce.1
          subst hce'
          constructor
          · intro h
            obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
            obtain rfl : ic = j := eq_of_heq hij
            exact absurd (Set.mem_singleton_iff.mpr Sym2.eq_swap) hce.2
          · intro h; cases h
        · exact absurd hce.1 not_false
    exact absurd ((hnot q).mpr rfl) (by simp)
  · have hadj : v = u := huv
    subst hadj
    rw [isBridge_iff]
    rintro ⟨q⟩
    have hnot : ∀ {c d : V ⊕ Σ w : V, Fin (count w)},
        ((G.attachPendants count).deleteEdges {s(Sum.inr ⟨v, i⟩, Sum.inl v)}).Walk c d →
        (c = Sum.inr ⟨v, i⟩ ↔ d = Sum.inr ⟨v, i⟩) := by
      intro c d q'
      induction q' with
      | nil => exact Iff.rfl
      | @cons c e' _ hce _ ih =>
        rw [deleteEdges_adj] at hce
        refine Iff.trans ?_ ih
        rcases c with c₀ | ⟨c₀, ic⟩ <;> rcases e' with e₀ | ⟨e₀, ie⟩
        · simp
        · have hce' : c₀ = e₀ := hce.1
          subst hce'
          constructor
          · intro h; cases h
          · intro h
            obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
            obtain rfl : ie = i := eq_of_heq hij
            exact absurd (Set.mem_singleton_iff.mpr Sym2.eq_swap) hce.2
        · have hce' : e₀ = c₀ := hce.1
          subst hce'
          constructor
          · intro h
            obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.mp (Sum.inr.inj h)
            obtain rfl : ic = i := eq_of_heq hij
            exact absurd (Set.mem_singleton_iff.mpr rfl) hce.2
          · intro h; cases h
        · exact absurd hce.1 not_false
    exact absurd ((hnot q).mp rfl) (by simp)
  · exact absurd huv not_false

/-- Attaching pendant leaves to a tree yields a tree. -/
theorem isTree_attachPendants {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (count : V → ℕ) :
    (G.attachPendants count).IsTree :=
  ⟨(connected_attachPendants_iff G count).mpr hT.connected,
    isAcyclic_attachPendants hT.isAcyclic count⟩

end PendantTree

end Papers.arxiv_2205_02477
