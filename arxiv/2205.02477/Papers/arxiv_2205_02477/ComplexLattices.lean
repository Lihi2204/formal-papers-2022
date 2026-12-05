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

public import Papers.arxiv_2205_02477.Equivalence
public import Papers.arxiv_2205_02477.TreeColoring
public import Papers.arxiv_2205_02477.UniformLattices

/-!
# Twin LARVC Lattices, Complex-Graph Lattices, and Caterpillar Closure

Formalization of Sections 4.1.3 and 4.2 (`them:twin-w-type-total-colorings`, `thm:666666`) of
`arXiv:2205.02477`.

## Main declarations

* **Twin LARVC lattices (`4.1.3`)**: `TwinUniformWMagicBase`, `twinUniformWMagicBase_of_shift`,
  `twinUniformWMagicBase_of_difference`, `step_twin_gracefulDifference`,
  `twin_larvc_lattice_exists`.
* **Complex-graph & caterpillar lattices (`4.2`)**: `complexCoincideSimpleGraph`,
  `connected_complexCoincideSimpleGraph`, `degree_complexCoincideSimpleGraph`,
  `complexCoincideGraph`, `signedDegree_complexCoincideGraph`,
  `complexCoincideDegreeSum_mem_lattice`, `complementComplexGraphicLattice`,
  `mem_complementComplexGraphicLattice_ofInt_iff`, `complexGraph_signedDegree_necessary`,
  `IsLobster`, `isLobster_caterpillarGraph_attachPendants`,
  `isLobster_caterpillarGraph_attachPendants_coloring`, `exists_nonCaterpillar_isLobster_witness`,
  `caterpillarAppend`, `caterpillarAppend_isCaterpillar_and_wMagic`, `leafTopVectorLattice`,
  `IsMultiComplementSeq`, `CaterpillarFiveTupleColoring`, `larvc_uniformCompound_closure`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

/-! ### 1. Twin Uniformly-`⟨k*, n*⟩` Graphic Lattices (`Section 4.1.3`) -/

section TwinLattices

universe u

/-- Twin uniformly-`⟨k*, n*⟩` $W$-magic graphic base (`Section 4.1.3`, `L2103–2109`): pairs a
primary base `B` (vertices `< 2q`, achieving `0`) with a twin base `twinBase` (vertices in
`[1, 2q]`, achieving `1`), connected via `IsTwinOddEdgeWMagicTotalSpec` with full edge set
`[1, 2q - 1]^o`. -/
structure TwinUniformWMagicBase (m : ℕ) (kind : WMagicKind) (kStar nStar : ℕ) where
  /-- Primary uniformly-`k*` base (`c₀ = 0`). -/
  primary : UniformWMagicSpecBase.{u} m kind kStar
  /-- Twin uniformly-`n*` base (`c₀ = 1`). -/
  twinBase : UniformWMagicBase.{u} m kind nStar true 1
  /-- Vertex types agree with the primary base. -/
  vertexEq : ∀ i, twinBase.V i = primary.toBase.V i
  /-- Twin graphs are isomorphic to the primary base graphs. -/
  graphIso : ∀ i, Nonempty (twinBase.graph i ≃g primary.toBase.graph i)
  /-- Full `[1, 2q - 1]^o` edge color set on each twin base graph. -/
  twinEdgeRange : ∀ i,
    Set.range (twinBase.coloring i).edge =
      oddInterval (@SimpleGraph.edgeSet _ (twinBase.graph i) |>.ncard)

/-- Construct a `TwinUniformWMagicBase` from `m` pairwise non-isomorphic graphs carrying
odd-edge $W$-magic total colorings satisfying `hnStar` under `+1` vertex shift. -/
noncomputable def twinUniformWMagicBase_of_shift {m : ℕ} {kind : WMagicKind} {kStar nStar : ℕ}
    (B : UniformWMagicSpecBase.{u} m kind kStar)
    (hnStar : ∀ i u v (h : (B.toBase.graph i).Adj u v),
      WMagicEq kind nStar
        ((shiftOneColoring (B.toBase.graph i) (B.toBase.coloring i)).vertex u)
        ((shiftOneColoring (B.toBase.graph i) (B.toBase.coloring i)).vertex v)
        ((B.toBase.coloring i).edgeVal u v h)) :
    TwinUniformWMagicBase.{u} m kind kStar nStar where
  primary := B
  twinBase :=
    { V := B.toBase.V
      finV := B.toBase.finV
      graph := B.toBase.graph
      conn := B.toBase.conn
      bip := B.toBase.bip
      coloring := fun i ↦ shiftOneColoring (B.toBase.graph i) (B.toBase.coloring i)
      magic := fun i ↦ by
        have _ : Finite (B.toBase.V i) := B.toBase.finV i
        have hq : 1 ≤ (B.toBase.graph i).edgeSet.ncard :=
          one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec (B.toBase.conn i) (B.spec i)
        refine ⟨hq, fun v ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt ((B.spec i).1 v)⟩, fun e ↦ ?_,
          fun u v h ↦ hnStar i u v h⟩
        rw [← (B.spec i).2.1]
        exact ⟨e, rfl⟩
      hasSharedColor := fun i ↦ by
        obtain ⟨v, hv⟩ := B.toBase.hasSharedColor i
        exact ⟨v, by simp [hv]⟩
      pairwiseNonIso := B.toBase.pairwiseNonIso }
  vertexEq := fun _ ↦ rfl
  graphIso := fun _ ↦ ⟨SimpleGraph.Iso.refl⟩
  twinEdgeRange := fun i ↦ (B.spec i).2.1

/-- Canonical specialization of `twinUniformWMagicBase_of_shift` for `.gracefulDifference` and
`.edgeDifference`, where `+1` vertex shift automatically preserves `kStar`. -/
noncomputable def twinUniformWMagicBase_of_difference {m : ℕ} {kind : WMagicKind} {kStar : ℕ}
    (hk : kind = .gracefulDifference ∨ kind = .edgeDifference)
    (B : UniformWMagicSpecBase.{u} m kind kStar) :
    TwinUniformWMagicBase.{u} m kind kStar kStar :=
  twinUniformWMagicBase_of_shift B fun i u v hadj ↦ by
    have hwu := (B.spec i).2.2 u v hadj
    have hsub : (((B.toBase.coloring i).vertex u + 1 : ℕ) : ℤ) -
        (((B.toBase.coloring i).vertex v + 1 : ℕ) : ℤ) =
        ((B.toBase.coloring i).vertex u : ℤ) - ((B.toBase.coloring i).vertex v : ℤ) := by omega
    rcases hk with rfl | rfl
    · rw [wMagicEq_gracefulDifference] at hwu ⊢
      simpa only [shiftOneColoring_vertex, shiftOneColoring_edgeVal, hsub] using hwu
    · rw [wMagicEq_edgeDifference] at hwu ⊢
      simpa only [shiftOneColoring_vertex, shiftOneColoring_edgeVal, hsub] using hwu

/-- One-step twin leaf-adding theorem for `.gracefulDifference`: shifting any `[1, 2q]` twin
graceful-difference base coloring down by `-1` into `[0, 2q - 1]`, applying `step_wMagic`, and
shifting back by `+1` preserves `[1, 2(q + m)]`, shared vertex color `1`, `oddInterval (q + m)`,
and constant `nStar` (`L2104–2116`). -/
theorem step_twin_gracefulDifference {V : Type u} [Finite V] {G : SimpleGraph V}
    (hConn : G.Connected) {f : TotalColoring G} {nStar : ℕ}
    (hMag : IsUniformCompoundOddEdgeWMagic .gracefulDifference nStar true G f)
    (hRange : Set.range f.edge = oddInterval G.edgeSet.ncard)
    (hOne : ∃ v : V, f.vertex v = 1) (m : ℕ) :
    ∃ (u₀ : V) (dec : DecidableEq V)
      (f₁ : TotalColoring (G.attachPendants (@singleVertexCount V dec u₀ m))),
      IsUniformCompoundOddEdgeWMagic .gracefulDifference nStar true
        (G.attachPendants (@singleVertexCount V dec u₀ m)) f₁ ∧
      (∃ w, f₁.vertex w = 1) := by
  classical
  let dec : DecidableEq V := Classical.decEq V
  let fDown : TotalColoring G := ⟨fun v ↦ f.vertex v - 1, f.edge⟩
  have hSpecDown : IsOddEdgeWMagicTotalSpec .gracefulDifference G fDown nStar := by
    refine ⟨fun v ↦ ?_, hRange, fun u v huv ↦ ?_⟩
    · have hv := hMag.2.1 v
      change f.vertex v - 1 < 2 * G.edgeSet.ncard
      omega
    · have hwu := hMag.2.2.2 u v huv
      rw [wMagicEq_gracefulDifference] at hwu ⊢
      have hu := (hMag.2.1 u).1
      have hv := (hMag.2.1 v).1
      have hsub : ((fDown.vertex u : ℕ) : ℤ) - (fDown.vertex v : ℕ) =
          (f.vertex u : ℤ) - (f.vertex v : ℤ) := by
        change ((f.vertex u - 1 : ℕ) : ℤ) - ((f.vertex v - 1 : ℕ) : ℤ) = _
        omega
      have heval : fDown.edgeVal u v huv = f.edgeVal u v huv := rfl
      change Int.natAbs ((Int.natAbs ((fDown.vertex u : ℤ) - fDown.vertex v) : ℤ) -
        (fDown.edgeVal u v huv : ℤ)) = nStar
      rw [heval, hsub]
      exact hwu
  obtain ⟨u₀, f₁, hSpec₁, hOrig, -⟩ :=
    @step_wMagic V _ dec G hConn .gracefulDifference fDown nStar hSpecDown m (Equiv.refl _)
  rw [nextMagicConst_gracefulDifference] at hSpec₁
  have hq : 1 ≤ (G.attachPendants (@singleVertexCount V dec u₀ m)).edgeSet.ncard :=
    one_le_ncard_edgeSet_of_isOddEdgeWMagicTotalSpec (connected_attachPendants hConn _) hSpec₁
  obtain ⟨v₀, hv₀⟩ := hOne
  refine ⟨u₀, dec, shiftOneColoring _ f₁,
    ⟨hq, fun w ↦ ⟨Nat.succ_pos _, Nat.succ_le_of_lt (hSpec₁.1 w)⟩, fun e ↦ ?_,
      fun a b hab ↦ ?_⟩,
    ⟨Sum.inl v₀, by simp [hOrig v₀, fDown, hv₀]⟩⟩
  · rw [← hSpec₁.2.1]; exact ⟨e, rfl⟩
  · have hwu := hSpec₁.2.2 a b hab
    rw [wMagicEq_gracefulDifference] at hwu ⊢
    have hsub : ((f₁.vertex a + 1 : ℕ) : ℤ) - ((f₁.vertex b + 1 : ℕ) : ℤ) =
        (f₁.vertex a : ℤ) - (f₁.vertex b : ℤ) := by omega
    simpa only [shiftOneColoring_vertex, shiftOneColoring_edgeVal, hsub] using hwu

/-- Existence of the twin uniformly-`n*` LARVC graphic lattice (`Section 4.1.3`, `L2112–2117`):
for arbitrary `kStar` and `nStar`, multiplicity vector `β : Fin m → ℕ` with `M = ∑ k, β k ≥ 1`,
index selection `idx`, and positive leaf counts `mLeaf` (`∀ j, 1 ≤ mLeaf j`), constructing
sequentially from `B.twinBase` produces a connected bipartite graph `J` realizing the exact
schedule `(β, idx)` with `mLeaf j` leaves attached at `u₀ j` (`InLARVCLatticeFor`), belonging to
`InLARVCLattice B.twinBase J`, and admitting a twin uniformly-`n*` compound odd-edge
graceful-difference total coloring (`[1, 2q]`). -/
theorem twin_larvc_lattice_exists {m kStar nStar : ℕ}
    (B : TwinUniformWMagicBase.{u} m .gracefulDifference kStar nStar)
    (β : Fin m → ℕ) (hM : 1 ≤ ∑ k : Fin m, β k)
    (idx : Fin (∑ k : Fin m, β k) → Fin m)
    (mLeaf : Fin (∑ k : Fin m, β k) → ℕ) (hmLeaf : ∀ j, 1 ≤ mLeaf j) :
    ∃ (W : Type u) (_ : Finite W) (J : SimpleGraph W) (F : TotalColoring J)
      (u₀ : ∀ j, B.twinBase.V (idx j)) (dec : ∀ j, DecidableEq (B.twinBase.V (idx j))),
      InLARVCLatticeFor B.twinBase (∑ k : Fin m, β k) hM idx
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)) J ∧
      InLARVCLattice B.twinBase J ∧ J.Connected ∧ J.IsBipartite ∧
      IsUniformCompoundOddEdgeWMagic .gracefulDifference nStar true J F := by
  classical
  have hstep : ∀ j : Fin (∑ k : Fin m, β k),
      ∃ (u₀ : B.twinBase.V (idx j)) (dec : DecidableEq (B.twinBase.V (idx j)))
        (f₁ : TotalColoring ((B.twinBase.graph (idx j)).attachPendants
          (@singleVertexCount _ dec u₀ (mLeaf j)))),
        IsUniformCompoundOddEdgeWMagic .gracefulDifference nStar true _ f₁ ∧
        (∃ w, f₁.vertex w = 1) := by
    intro j
    have _ : Finite (B.twinBase.V (idx j)) := B.twinBase.finV (idx j)
    exact step_twin_gracefulDifference (B.twinBase.conn (idx j)) (B.twinBase.magic (idx j))
      (B.twinEdgeRange (idx j)) (B.twinBase.hasSharedColor (idx j)) (mLeaf j)
  choose u₀ dec fLeaf hCompTwin hOneTwin using hstep
  let nLeaves : ∀ j : Fin (∑ k : Fin m, β k), B.twinBase.V (idx j) → ℕ :=
    fun j ↦ @singleVertexCount _ (dec j) (u₀ j) (mLeaf j)
  let Vj : Fin (∑ k : Fin m, β k) → Type u :=
    fun j ↦ B.twinBase.V (idx j) ⊕ Σ v : B.twinBase.V (idx j), Fin (nLeaves j v)
  let Gj : ∀ j, SimpleGraph (Vj j) :=
    fun j ↦ (B.twinBase.graph (idx j)).attachPendants (nLeaves j)
  let xj : ∀ j, Vj j := fun j ↦ Classical.choose (hOneTwin j)
  have hxj : ∀ j, (fLeaf j).vertex (xj j) = 1 := fun j ↦ Classical.choose_spec (hOneTwin j)
  obtain ⟨W, J, F, _, hSeq, _⟩ :=
    exists_isSeqOnePointGluedPrefix 1 Vj Gj fLeaf xj hxj
      ((∑ k : Fin m, β k) - 1) (Nat.sub_lt hM Nat.one_pos)
  have hfinVj : ∀ j, Finite (Vj j) := fun j ↦ by
    have _ := B.twinBase.finV (idx j)
    infer_instance
  obtain ⟨hfinW, hmagW⟩ :=
    isUniformCompoundOddEdgeWMagic_of_isSeqOnePointGluedPrefix hSeq hfinVj hCompTwin
  obtain ⟨hConnW, hBipW⟩ := connected_and_isBipartite_of_isSeqOnePointGluedPrefix hSeq
    (fun j ↦ connected_attachPendants (B.twinBase.conn (idx j)) (nLeaves j))
    (fun j ↦ isBipartite_attachPendants (B.twinBase.bip (idx j)) (nLeaves j))
  have hPosLeaf : ∀ j : Fin (∑ k : Fin m, β k),
      ∃ v : B.twinBase.V (idx j), 1 ≤ nLeaves j v := fun j ↦
    ⟨u₀ j, by
      dsimp only [nLeaves]
      rw [singleVertexCount_self]
      exact hmLeaf j⟩
  have hFor : InLARVCLatticeFor B.twinBase (∑ k : Fin m, β k) hM idx nLeaves J :=
    ⟨hPosLeaf, fLeaf, hCompTwin, W, J, F, hSeq, ⟨SimpleGraph.Iso.refl⟩⟩
  exact ⟨W, hfinW, J, F, u₀, dec, hFor, inLARVCLattice_of_for hFor, hConnW, hBipW, hmagW⟩

end TwinLattices

/-! ### 2. Complex-Graph Lattices, Caterpillars, Lobsters, and Coloring Closure (`Section 4.2`) -/

section ComplexCaterpillarsAndIntegerLattices

section ComplexGraphLattice

/-- Simple graph obtained by vertex-coinciding each vertex `k : Fin n` of `F` with vertex `j k`
of the `k`-th disjoint `m`-vertex graph `H k` (`Section 4.2.1`, `L2126`). -/
def complexCoincideSimpleGraph {n m : ℕ} (F : SimpleGraph (Fin n))
    (H : Fin n → SimpleGraph (Fin m)) (j : Fin n → Fin m) :
    SimpleGraph (Fin n × Fin m) where
  Adj p q := (p.1 = q.1 ∧ (H p.1).Adj p.2 q.2) ∨
    (p.2 = j p.1 ∧ q.2 = j q.1 ∧ F.Adj p.1 q.1)
  symm := ⟨by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ (⟨rfl, h⟩ | ⟨h1, h2, h⟩)
    · exact Or.inl ⟨rfl, h.symm⟩
    · exact Or.inr ⟨h2, h1, h.symm⟩⟩
  loopless := ⟨by
    rintro ⟨k, i⟩ (⟨_, h⟩ | ⟨_, _, h⟩)
    · exact (H k).loopless.irrefl i h
    · exact F.loopless.irrefl k h⟩

lemma complexCoincideSimpleGraph_adj_iff {n m : ℕ} (F : SimpleGraph (Fin n))
    (H : Fin n → SimpleGraph (Fin m)) (j : Fin n → Fin m) (p q : Fin n × Fin m) :
    (complexCoincideSimpleGraph F H j).Adj p q ↔
      (p.1 = q.1 ∧ (H p.1).Adj p.2 q.2) ∨ (p.2 = j p.1 ∧ q.2 = j q.1 ∧ F.Adj p.1 q.1) := Iff.rfl

/-- Scoped decidable adjacency for `complexCoincideSimpleGraph`. -/
scoped instance instDecidableRelComplexCoincideAdj {n m : ℕ} (F : SimpleGraph (Fin n))
    (H : Fin n → SimpleGraph (Fin m)) [DecidableRel F.Adj] [∀ k, DecidableRel (H k).Adj]
    (j : Fin n → Fin m) : DecidableRel (complexCoincideSimpleGraph F H j).Adj :=
  fun p q ↦ inferInstanceAs (Decidable ((p.1 = q.1 ∧ (H p.1).Adj p.2 q.2) ∨
    (p.2 = j p.1 ∧ q.2 = j q.1 ∧ F.Adj p.1 q.1)))

/-- Connectedness of `complexCoincideSimpleGraph F H j` when `F` and every `H k` are connected. -/
theorem connected_complexCoincideSimpleGraph {n m : ℕ} (F : SimpleGraph (Fin n))
    (H : Fin n → SimpleGraph (Fin m)) (j : Fin n → Fin m)
    (hF : F.Connected) (hH : ∀ k, (H k).Connected) :
    (complexCoincideSimpleGraph F H j).Connected := by
  have hn : Nonempty (Fin n) := hF.nonempty
  have hm : Nonempty (Fin m) := (hH (Classical.arbitrary (Fin n))).nonempty
  have hVert : ∀ k (i₁ i₂ : Fin m),
      (complexCoincideSimpleGraph F H j).Reachable (k, i₁) (k, i₂) := fun k i₁ i₂ ↦
    ((hH k) i₁ i₂).map ⟨fun i ↦ (k, i), fun {a b} hab ↦ Or.inl ⟨rfl, hab⟩⟩
  have hBase : ∀ k₁ k₂ : Fin n,
      (complexCoincideSimpleGraph F H j).Reachable (k₁, j k₁) (k₂, j k₂) := fun k₁ k₂ ↦
    (hF k₁ k₂).map ⟨fun k ↦ (k, j k), fun {a b} hab ↦ Or.inr ⟨rfl, rfl, hab⟩⟩
  refine ⟨fun p q ↦ ?_⟩
  exact (hVert p.1 p.2 (j p.1)).trans ((hBase p.1 q.1).trans (hVert q.1 (j q.1) q.2))

/-- Exact vertex-degree formula in `complexCoincideSimpleGraph`: only `(k, j k)` acquires the
additional degree `F.degree k` (`L2126`). -/
theorem degree_complexCoincideSimpleGraph {n m : ℕ} (F : SimpleGraph (Fin n))
    (H : Fin n → SimpleGraph (Fin m)) [DecidableRel F.Adj] [∀ k, DecidableRel (H k).Adj]
    (j : Fin n → Fin m) (k : Fin n) (i : Fin m) :
    (complexCoincideSimpleGraph F H j).degree (k, i) =
      (H k).degree i + if i = j k then F.degree k else 0 := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  let f₁ : Fin m ↪ Fin n × Fin m := ⟨fun i' ↦ (k, i'), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  let f₂ : Fin n ↪ Fin n × Fin m := ⟨fun k' ↦ (k', j k'), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  let S₁ : Finset (Fin n × Fin m) := ((H k).neighborFinset i).map f₁
  let S₂ : Finset (Fin n × Fin m) := if i = j k then (F.neighborFinset k).map f₂ else ∅
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro ⟨k', i'⟩ h1 h2
    simp only [S₁, f₁, Finset.mem_map, mem_neighborFinset] at h1
    rcases h1 with ⟨a, _, hpair⟩
    have hk' : k = k' := (Prod.ext_iff.mp hpair).1
    subst hk'
    dsimp only [S₂] at h2
    split_ifs at h2 with hij
    · simp only [f₂, Finset.mem_map, mem_neighborFinset] at h2
      rcases h2 with ⟨b, hb, hbpair⟩
      have hbk : b = k := (Prod.ext_iff.mp hbpair).1
      subst hbk
      exact F.loopless.irrefl b hb
    · exact absurd h2 (Finset.notMem_empty _)
  have hunion : (complexCoincideSimpleGraph F H j).neighborFinset (k, i) = S₁ ∪ S₂ := by
    ext ⟨k', i'⟩
    simp only [mem_neighborFinset, complexCoincideSimpleGraph_adj_iff, Finset.mem_union]
    constructor
    · rintro (⟨hk, hadj⟩ | ⟨hi, hi', hadj⟩)
      · left
        refine Finset.mem_map.mpr ⟨i', (mem_neighborFinset _ _ _).mpr ?_, ?_⟩
        · exact hk ▸ hadj
        · exact Prod.ext hk rfl
      · right
        have hi0 : i = j k := hi
        have hi'0 : i' = j k' := hi'
        simp only [S₂, hi0, ↓reduceIte, Finset.mem_map, f₂, mem_neighborFinset]
        exact ⟨k', hadj, Prod.ext rfl hi'0.symm⟩
    · rintro (h1 | h2)
      · rcases Finset.mem_map.mp h1 with ⟨a, ha, hpair⟩
        rw [mem_neighborFinset] at ha
        obtain ⟨hk, ha'⟩ := Prod.ext_iff.mp hpair
        change k = k' at hk
        change a = i' at ha'
        subst hk; subst ha'
        exact Or.inl ⟨rfl, ha⟩
      · dsimp only [S₂] at h2
        split_ifs at h2 with hij
        · rcases Finset.mem_map.mp h2 with ⟨b, hb, hpair⟩
          rw [mem_neighborFinset] at hb
          obtain ⟨hb', hi'⟩ := Prod.ext_iff.mp hpair
          change b = k' at hb'
          change j b = i' at hi'
          subst hb'
          exact Or.inr ⟨hij, hi'.symm, hb⟩
        · exact absurd h2 (Finset.notMem_empty _)
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  split_ifs with hij
  · simp [S₂, hij]
  · simp [S₂, hij]

/-- Coinciding complex graphs `F` and `H k` into a genuine `ComplexGraph (Fin n × Fin m)`. -/
def complexCoincideGraph {n m : ℕ} (F : ComplexGraph (Fin n))
    (H : Fin n → ComplexGraph (Fin m)) (j : Fin n → Fin m) (hn : Nonempty (Fin n)) :
    ComplexGraph (Fin n × Fin m) where
  graph := complexCoincideSimpleGraph F.graph (fun k ↦ (H k).graph) j
  realSet := {p | p.2 ∈ (H p.1).realSet}
  imagSet := {p | p.2 ∈ (H p.1).imagSet}
  disjoint := Set.disjoint_left.mpr fun p h1 h2 ↦
    Set.disjoint_left.mp (H p.1).disjoint h1 h2
  union_univ := by
    ext ⟨k, i⟩
    simpa [Set.mem_union] using
      ((H k).union_univ ▸ Set.mem_univ i : i ∈ (H k).realSet ∪ (H k).imagSet)
  real_nonempty := by
    obtain ⟨k⟩ := hn
    obtain ⟨i, hi⟩ := (H k).real_nonempty
    exact ⟨(k, i), hi⟩
  imag_nonempty := by
    obtain ⟨k⟩ := hn
    obtain ⟨i, hi⟩ := (H k).imag_nonempty
    exact ⟨(k, i), hi⟩
  imag_degree_pos := by
    rintro ⟨k, i⟩ hi
    obtain ⟨i', hi'⟩ := (H k).imag_degree_pos i hi
    exact ⟨(k, i'), Or.inl ⟨rfl, hi'⟩⟩

/-- Exact signed-degree identity for `complexCoincideGraph` (`L2128`). -/
theorem signedDegree_complexCoincideGraph {n m : ℕ} (F : ComplexGraph (Fin n))
    (H : Fin n → ComplexGraph (Fin m)) (j : Fin n → Fin m)
    (hSign : ∀ k, k ∈ F.realSet ↔ j k ∈ (H k).realSet) (hn : Nonempty (Fin n))
    (k : Fin n) (i : Fin m) :
    (complexCoincideGraph F H j hn).signedDegree (k, i) =
      (H k).signedDegree i + if i = j k then F.signedDegree k else 0 := by
  classical
  let _ : DecidableRel F.graph.Adj := Classical.decRel _
  let _ : ∀ l, DecidableRel (H l).graph.Adj := fun l ↦ Classical.decRel _
  have hdeg := degree_complexCoincideSimpleGraph F.graph (fun k ↦ (H k).graph) j k i
  have hncG : ((complexCoincideGraph F H j hn).graph.neighborSet (k, i)).ncard =
      (complexCoincideSimpleGraph F.graph (fun k ↦ (H k).graph) j).degree (k, i) :=
    ncard_neighborSet (complexCoincideSimpleGraph F.graph (fun k ↦ (H k).graph) j) (k, i)
  have hncH : ((H k).graph.neighborSet i).ncard = (H k).graph.degree i :=
    ncard_neighborSet (H k).graph i
  have hncF : (F.graph.neighborSet k).ncard = F.graph.degree k :=
    ncard_neighborSet F.graph k
  by_cases hi : i ∈ (H k).realSet
  · rw [(complexCoincideGraph F H j hn).signedDegree_of_mem_real hi,
      (H k).signedDegree_of_mem_real hi, hncG, hncH]
    split_ifs at hdeg ⊢ with hij
    · have hkF : k ∈ F.realSet := (hSign k).mpr (hij ▸ hi)
      rw [F.signedDegree_of_mem_real hkF, hncF]; omega
    · omega
  · have hi_im : i ∈ (H k).imagSet := by
      have hmem : i ∈ (H k).realSet ∪ (H k).imagSet := (H k).union_univ ▸ Set.mem_univ i
      exact hmem.resolve_left hi
    rw [(complexCoincideGraph F H j hn).signedDegree_of_mem_imag hi_im,
      (H k).signedDegree_of_mem_imag hi_im, hncG, hncH]
    split_ifs at hdeg ⊢ with hij
    · have hk_not : k ∉ F.realSet := fun hkr ↦ hi (hij ▸ ((hSign k).mp hkr))
      have hk_im : k ∈ F.imagSet := by
        have hmem : k ∈ F.realSet ∪ F.imagSet := F.union_univ ▸ Set.mem_univ k
        exact hmem.resolve_left hk_not
      rw [F.signedDegree_of_mem_imag hk_im, hncF]; omega
    · omega

/-- The column-summed signed-degree vector `∑ k, d'_k` of `L = F ⊙_{k} H_k` computed directly on
`complexCoincideGraph F H j hn` lies inside the integer lattice spanned by its component
signed-degree vectors `k ↦ (fun i ↦ (complexCoincideGraph F H j hn).signedDegree (k, i))`
(`L2128–2131`). -/
theorem complexCoincideDegreeSum_mem_lattice {n m : ℕ} (F : ComplexGraph (Fin n))
    (H : Fin n → ComplexGraph (Fin m)) (j : Fin n → Fin m)
    (hSign : ∀ k, k ∈ F.realSet ↔ j k ∈ (H k).realSet) (hn : Nonempty (Fin n)) :
    let d' : Fin n → Fin m → ℤ := fun k i ↦
      (H k).signedDegree i + if i = j k then F.signedDegree k else 0
    intVecToEuclidean m (fun i ↦ ∑ k : Fin n, (complexCoincideGraph F H j hn).signedDegree (k, i))
      ∈ Submodule.span ℤ (Set.range (fun k : Fin n ↦ intVecToEuclidean m (d' k))) := by
  intro d'
  have hsum : intVecToEuclidean m
      (fun i ↦ ∑ k : Fin n, (complexCoincideGraph F H j hn).signedDegree (k, i)) =
      ∑ k : Fin n, intVecToEuclidean m (d' k) := by
    ext i
    simp only [intVecToEuclidean_apply, WithLp.ofLp_sum, Finset.sum_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact_mod_cast signedDegree_complexCoincideGraph F H j hSign hn k i
  rw [hsum]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.subset_span ⟨k, rfl⟩

/-- The complement complex-graphic lattice `A_{ccom}(L(ℤB) → C_{gra})` (`L2139`):
all `m`-vertex `ComplexGraph`s whose signed degree vector lies in `L.toSubmodule`, for a genuine
`TraditionalLattice r m` with linearly independent generators. -/
def complementComplexGraphicLattice {r m : ℕ} (L : TraditionalLattice r m) :
    Set (ComplexGraph (Fin m)) :=
  {G : ComplexGraph (Fin m) | intVecToEuclidean m G.signedDegree ∈ L.toSubmodule}

lemma mem_complementComplexGraphicLattice_iff {r m : ℕ} (L : TraditionalLattice r m)
    (G : ComplexGraph (Fin m)) :
    G ∈ complementComplexGraphicLattice L ↔
      intVecToEuclidean m G.signedDegree ∈ L.toSubmodule := Iff.rfl

lemma mem_complementComplexGraphicLattice_ofInt_iff {r m : ℕ} (hle : r ≤ m)
    (b : Fin r → Fin m → ℤ)
    (hb : LinearIndependent ℝ (fun i ↦ intVecToEuclidean m (b i)))
    (G : ComplexGraph (Fin m)) :
    G ∈ complementComplexGraphicLattice (TraditionalLattice.ofInt hle b hb) ↔
      ∃ x : Fin r → ℤ, G.signedDegree = fun j ↦ ∑ i : Fin r, x i * b i j := by
  rw [mem_complementComplexGraphicLattice_iff, TraditionalLattice.toSubmodule_def]
  constructor
  · intro hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, funext fun j ↦ ?_⟩
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) hx
    have hsum : (∑ i : Fin r, x i • (TraditionalLattice.ofInt hle b hb).generators i) j =
        ∑ i : Fin r, ((x i * b i j : ℤ) : ℝ) := by
      simp [Finset.sum_apply]
    rw [hsum, intVecToEuclidean_apply] at hj
    exact_mod_cast hj.symm
  · rintro ⟨x, hx⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨x, ?_⟩
    ext j
    simp [hx, Finset.sum_apply]

/-- Necessary graphic-realizability constraints on any `ComplexGraph (Fin m)`: every signed degree
has absolute value `< m`, the sum of absolute degrees is even, every imaginary vertex has strictly
negative signed degree `< 0`, and at least one real (`≥ 0`) vertex occurs. -/
theorem complexGraph_signedDegree_necessary {m : ℕ} (G : ComplexGraph (Fin m)) :
    (∀ i : Fin m, (G.signedDegree i).natAbs < m) ∧
    Even (∑ i : Fin m, (G.signedDegree i).natAbs) ∧
    (∃ i : Fin m, 0 ≤ G.signedDegree i) ∧ (∃ j : Fin m, G.signedDegree j < 0) := by
  classical
  have hdeg_lt : ∀ i : Fin m, G.graph.degree i < m := fun i ↦ by
    have hlt := G.graph.degree_lt_card_verts i
    simpa using hlt
  have hnat : ∀ i : Fin m, (G.signedDegree i).natAbs = G.graph.degree i := fun i ↦ by
    rcases (G.union_univ ▸ Set.mem_univ i : i ∈ G.realSet ∪ G.imagSet) with hi | hi
    · rw [G.signedDegree_eq_degree_of_mem_real hi]; exact Int.natAbs_natCast _
    · rw [G.signedDegree_eq_neg_degree_of_mem_imag hi, Int.natAbs_neg]; exact Int.natAbs_natCast _
  refine ⟨fun i ↦ by rw [hnat]; exact hdeg_lt i, ?_, ?_, ?_⟩
  · simp_rw [hnat, G.graph.sum_degrees_eq_twice_card_edges]
    exact ⟨G.graph.edgeFinset.card, two_mul _⟩
  · obtain ⟨i, hi⟩ := G.real_nonempty
    exact ⟨i, by rw [G.signedDegree_eq_degree_of_mem_real hi]; exact Int.natCast_nonneg _⟩
  · obtain ⟨j, hj⟩ := G.imag_nonempty
    exact ⟨j, G.signedDegree_neg_of_mem_imag hj⟩

end ComplexGraphLattice

section CaterpillarLatticeAndClosure

universe u

/-- A tree `G` is a **lobster** if removing some subset `L ⊆ G.leafSet` leaves a caterpillar
(`Section 1.5` `L308`, `Example 16` `L2211–2213`). -/
def IsLobster {V : Type*} (G : SimpleGraph V) : Prop :=
  G.IsTree ∧ ∃ L : Set V, L ⊆ G.leafSet ∧ (G.induce Lᶜ).IsCaterpillar

lemma isLobster_def {V : Type*} (G : SimpleGraph V) :
    IsLobster G ↔ G.IsTree ∧ ∃ L : Set V, L ⊆ G.leafSet ∧ (G.induce Lᶜ).IsCaterpillar := Iff.rfl

lemma isLobster_of_isCaterpillar {V : Type*} {G : SimpleGraph V} (h : G.IsCaterpillar) :
    IsLobster G := by
  refine ⟨h.1, ∅, Set.empty_subset _, ?_⟩
  have he : G.induce (∅ : Set V)ᶜ ≃g G :=
    ⟨⟨Subtype.val, fun v ↦ ⟨v, (Set.mem_compl_iff _ _).mpr (Set.notMem_empty v)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  exact he.isCaterpillar_iff.mpr h

private lemma isLobster_attachPendants_caterpillar {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (count : (Fin r ⊕ Σ i : Fin r, Fin (p i)) → ℕ) :
    IsLobster ((caterpillarGraph p).attachPendants count) := by
  let L : Set ((Fin r ⊕ Σ i : Fin r, Fin (p i)) ⊕
      Σ v : (Fin r ⊕ Σ i : Fin r, Fin (p i)), Fin (count v)) := Set.range Sum.inr
  have hLsub : L ⊆ ((caterpillarGraph p).attachPendants count).leafSet := by
    rintro z ⟨⟨w, i⟩, rfl⟩
    rw [mem_leafSet_iff, isLeaf_iff]
    refine ⟨Sum.inl w, rfl, fun u hu ↦ ?_⟩
    rcases u with u' | p'
    · rw [attachPendants_adj_inr_inl] at hu; rw [hu]
    · simp at hu
  let e : (((caterpillarGraph p).attachPendants count).induce Lᶜ) ≃g caterpillarGraph p :=
    { toFun := fun ⟨z, hz⟩ ↦ match z with
        | .inl v => v
        | .inr p' => False.elim (hz ⟨p', rfl⟩)
      invFun := fun v ↦ ⟨.inl v, by rintro ⟨_, h⟩; cases h⟩
      left_inv := fun ⟨z, hz⟩ ↦ by
        rcases z with v | p'
        · rfl
        · exact False.elim (hz ⟨p', rfl⟩)
      right_inv := fun _ ↦ rfl
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨va | pa, ha⟩ <;> rcases b with ⟨vb | pb, hb⟩
        · exact Iff.rfl
        · exact False.elim (hb ⟨pb, rfl⟩)
        · exact False.elim (ha ⟨pa, rfl⟩)
        · exact False.elim (ha ⟨pa, rfl⟩) }
  have hcat : (((caterpillarGraph p).attachPendants count).induce Lᶜ).IsCaterpillar :=
    e.isCaterpillar_iff.mpr (isCaterpillar_caterpillarGraph p hr)
  exact ⟨isTree_attachPendants (isTree_caterpillarGraph p hr) count, L, hLsub, hcat⟩

private noncomputable def edgeSumLabeling {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) (a b : V → ℕ) : G.EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun u v _ ↦ @ite _ (u ∈ X) (Classical.propDecidable _) (a u + b v) (a v + b u))
    (fun u v h ↦ by
      rcases hPart.bipartite.mem_of_adj h with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · have hnv := hPart.notMem_left_of_mem hv; simp [hu, hnv]
      · have hnu := hPart.notMem_left_of_mem hu; simp [hv, hnu])

private lemma edgeSumLabeling_apply_left {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) (a b : V → ℕ) {x y : V} (hx : x ∈ X)
    (h : G.Adj x y) : edgeSumLabeling hPart a b ⟨s(x, y), h⟩ = a x + b y := by
  rw [← (edgeSumLabeling hPart a b).get_eq x y h]
  dsimp only [edgeSumLabeling]; rw [EdgeLabeling.get_mk]
  split_ifs; rfl

private lemma edgeSumLabeling_apply_right {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (hPart : IsBipartitePartition G X Y) (a b : V → ℕ) {x y : V} (hx : x ∈ Y)
    (h : G.Adj x y) : edgeSumLabeling hPart a b ⟨s(x, y), h⟩ = a y + b x := by
  rw [← (edgeSumLabeling hPart a b).get_eq x y h]
  dsimp only [edgeSumLabeling]; rw [EdgeLabeling.get_mk]
  split_ifs with h'
  · exact absurd h' (hPart.notMem_left_of_mem hx)
  · rfl

private lemma range_edgeLabeling_eq_oddInterval {V : Type*} {G : SimpleGraph V}
    (e : G.EdgeLabeling ℕ) (g : G.edgeSet → ℕ) (q : ℕ)
    (hg : Set.range g = Set.Iio q)
    (he : (∀ ed, e ed = 2 * g ed + 1) ∨ (∀ ed, e ed = 2 * q - 1 - 2 * g ed)) :
    Set.range e = oddInterval q := by
  ext n
  simp only [mem_oddInterval_iff]
  constructor
  · rintro ⟨ed, rfl⟩
    have hlt : g ed < q := by rw [← Set.mem_Iio, ← hg]; exact ⟨ed, rfl⟩
    rcases he with h | h <;> rw [h ed]
    · exact ⟨⟨g ed, rfl⟩, by omega⟩
    · exact ⟨⟨q - 1 - g ed, by omega⟩, by omega⟩
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    rcases he with h | h
    · obtain ⟨ed, hed⟩ := show k ∈ Set.range g by rw [hg]; exact show k < q by omega
      exact ⟨ed, by rw [h ed, hed]⟩
    · obtain ⟨ed, hed⟩ := show q - 1 - k ∈ Set.range g by rw [hg]; exact show q - 1 - k < q by omega
      exact ⟨ed, by rw [h ed, hed]; omega⟩

private structure OddHarmoniousPair {V : Type*} (G : SimpleGraph V) (X Y : Set V) : Type _ where
  hPart : IsBipartitePartition G X Y
  hq : 1 ≤ G.edgeSet.ncard
  a : V → ℕ
  b : V → ℕ
  injX : Set.InjOn a X
  injY : Set.InjOn b Y
  ltX : ∀ x ∈ X, a x < G.edgeSet.ncard
  ltY : ∀ y ∈ Y, b y < G.edgeSet.ncard
  rangeSum : Set.range (edgeSumLabeling hPart a b) = Set.Iio G.edgeSet.ncard

private lemma OddHarmoniousPair.edgeSum_lt {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) (e : G.edgeSet) :
    edgeSumLabeling P.hPart P.a P.b e < G.edgeSet.ncard := by
  rw [← Set.mem_Iio, ← P.rangeSum]; exact ⟨e, rfl⟩

private lemma OddHarmoniousPair.add_lt_of_adj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {x y : V} (hx : x ∈ X) (hadj : G.Adj x y) :
    P.a x + P.b y < G.edgeSet.ncard := by
  have h := P.edgeSum_lt ⟨s(x, y), hadj⟩
  rwa [edgeSumLabeling_apply_left P.hPart P.a P.b hx hadj] at h

private noncomputable def OddHarmoniousPair.theta {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) (v : V) : ℕ :=
  @ite _ (v ∈ X) (Classical.propDecidable _) (2 * P.a v) (2 * G.edgeSet.ncard - 1 - 2 * P.b v)

private lemma OddHarmoniousPair.theta_left {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {x : V} (hx : x ∈ X) : P.theta x = 2 * P.a x := by
  dsimp only [OddHarmoniousPair.theta]; split_ifs; rfl

private lemma OddHarmoniousPair.theta_right {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {y : V} (hy : y ∈ Y) :
    P.theta y = 2 * G.edgeSet.ncard - 1 - 2 * P.b y := by
  dsimp only [OddHarmoniousPair.theta]; split_ifs with h
  · exact absurd h (P.hPart.notMem_left_of_mem hy)
  · rfl

private lemma OddHarmoniousPair.theta_edgeDiff {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {u v : V} (h : G.Adj u v) :
    Int.natAbs ((P.theta u : ℤ) - P.theta v) =
      2 * G.edgeSet.ncard - 1 - 2 * edgeSumLabeling P.hPart P.a P.b ⟨s(u, v), h⟩ := by
  have hq := P.hq
  rcases P.hPart.bipartite.mem_of_adj h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [edgeSumLabeling_apply_left P.hPart P.a P.b hu h, P.theta_left hu, P.theta_right hv]
    have := P.add_lt_of_adj hu h; omega
  · rw [edgeSumLabeling_apply_right P.hPart P.a P.b hu h, P.theta_right hu, P.theta_left hv]
    have := P.add_lt_of_adj hv h.symm; omega

private lemma OddHarmoniousPair.isOddGracefulLabeling {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (P : OddHarmoniousPair G X Y) :
    IsOddGracefulLabeling G P.theta := by
  set q := G.edgeSet.ncard
  have hq := P.hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v heq
    rcases P.hPart.mem_or_mem u with hu | hu <;> rcases P.hPart.mem_or_mem v with hv | hv
    · rw [P.theta_left hu, P.theta_left hv] at heq; exact P.injX hu hv (by omega)
    · rw [P.theta_left hu, P.theta_right hv] at heq; have := P.ltY v hv; omega
    · rw [P.theta_right hu, P.theta_left hv] at heq; have := P.ltY u hu; omega
    · rw [P.theta_right hu, P.theta_right hv] at heq
      have := P.ltY u hu; have := P.ltY v hv; exact P.injY hu hv (by omega)
  · intro v
    rcases P.hPart.mem_or_mem v with hv | hv
    · rw [P.theta_left hv]; have := P.ltX v hv; omega
    · rw [P.theta_right hv]; omega
  · obtain ⟨⟨e, he⟩, hfe⟩ := show (0 : ℕ) ∈ Set.range (edgeSumLabeling P.hPart P.a P.b) by
      rw [P.rangeSum]; exact hq
    induction e using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := he
    rcases P.hPart.bipartite.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [edgeSumLabeling_apply_left P.hPart P.a P.b hu huv] at hfe
      exact ⟨u, by rw [P.theta_left hu]; omega⟩
    · rw [edgeSumLabeling_apply_right P.hPart P.a P.b hu huv] at hfe
      exact ⟨v, by rw [P.theta_left hv]; omega⟩
  · refine range_edgeLabeling_eq_oddInterval _ (edgeSumLabeling P.hPart P.a P.b) q P.rangeSum
      (Or.inr ?_)
    rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := he
    rw [← (edgeDiffLabeling G P.theta).get_eq u v huv, edgeDiffLabeling_get]
    exact P.theta_edgeDiff huv

private noncomputable def OddHarmoniousPair.fv {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) (v : V) : ℕ :=
  @ite _ (v ∈ X) (Classical.propDecidable _) (2 * P.a v) (2 * P.b v + 1)

private lemma OddHarmoniousPair.fv_left {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {x : V} (hx : x ∈ X) : P.fv x = 2 * P.a x := by
  dsimp only [OddHarmoniousPair.fv]; split_ifs; rfl

private lemma OddHarmoniousPair.fv_right {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {y : V} (hy : y ∈ Y) : P.fv y = 2 * P.b y + 1 := by
  dsimp only [OddHarmoniousPair.fv]; split_ifs with h
  · exact absurd h (P.hPart.notMem_left_of_mem hy)
  · rfl

private lemma OddHarmoniousPair.fv_inj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) : Function.Injective P.fv := by
  intro u v heq
  rcases P.hPart.mem_or_mem u with hu | hu <;> rcases P.hPart.mem_or_mem v with hv | hv
  · rw [P.fv_left hu, P.fv_left hv] at heq; exact P.injX hu hv (by omega)
  · rw [P.fv_left hu, P.fv_right hv] at heq; omega
  · rw [P.fv_right hu, P.fv_left hv] at heq; omega
  · rw [P.fv_right hu, P.fv_right hv] at heq; exact P.injY hu hv (by omega)

private lemma OddHarmoniousPair.fv_lt {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) (v : V) : P.fv v < 2 * G.edgeSet.ncard := by
  rcases P.hPart.mem_or_mem v with hv | hv
  · rw [P.fv_left hv]; have := P.ltX v hv; omega
  · rw [P.fv_right hv]; have := P.ltY v hv; omega

private lemma OddHarmoniousPair.fv_add_of_adj {V : Type*} {G : SimpleGraph V} {X Y : Set V}
    (P : OddHarmoniousPair G X Y) {u v : V} (h : G.Adj u v) :
    P.fv u + P.fv v = 2 * edgeSumLabeling P.hPart P.a P.b ⟨s(u, v), h⟩ + 1 := by
  rcases P.hPart.bipartite.mem_of_adj h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [edgeSumLabeling_apply_left P.hPart P.a P.b hu h, P.fv_left hu, P.fv_right hv]; omega
  · rw [edgeSumLabeling_apply_right P.hPart P.a P.b hu h, P.fv_right hu, P.fv_left hv]; omega

private lemma OddHarmoniousPair.isOddEdgeWMagicTotalLabeling {V : Type*} {G : SimpleGraph V}
    {X Y : Set V} (P : OddHarmoniousPair G X Y) (kind : WMagicKind) :
    ∃ f : TotalColoring G, ∃ k : ℕ, IsOddEdgeWMagicTotalLabeling kind G f k := by
  set q := G.edgeSet.ncard
  have hq := P.hq
  have hGrace := P.isOddGracefulLabeling
  cases kind with
  | gracefulDifference =>
    exact ⟨TotalColoring.ofVertex G P.theta, 0,
      ⟨hGrace.2.1, hGrace.2.2.2, fun _ _ _ ↦ by rw [wMagicEq_gracefulDifference]; simp⟩, hGrace.1⟩
  | edgeDifference =>
    let f : TotalColoring G := TotalColoring.mk' P.theta
      (fun u v _ ↦ 2 * q - Int.natAbs ((P.theta u : ℤ) - P.theta v))
      (fun u v _ ↦ by rw [← Int.natAbs_neg, neg_sub])
    refine ⟨f, 2 * q, ⟨hGrace.2.1, ?_, fun u v h ↦ ?_⟩, hGrace.1⟩
    · refine range_edgeLabeling_eq_oddInterval f.edge (edgeSumLabeling P.hPart P.a P.b) q
        P.rangeSum (Or.inl ?_)
      rintro ⟨e, he⟩; induction e using Sym2.inductionOn with | _ u v =>
      have huv : G.Adj u v := he
      rw [← f.edge.get_eq u v huv, ← TotalColoring.edgeVal_def, TotalColoring.mk'_edgeVal,
        P.theta_edgeDiff huv]
      have hlt := P.edgeSum_lt ⟨s(u, v), huv⟩; omega
    · rw [wMagicEq_edgeDifference]
      have hdiff := P.theta_edgeDiff h
      have hlt := P.edgeSum_lt ⟨s(u, v), h⟩
      refine ⟨by omega, ?_⟩
      change (2 * q - Int.natAbs ((P.theta u : ℤ) - P.theta v)) +
        Int.natAbs ((P.theta u : ℤ) - P.theta v) = 2 * q
      omega
  | felicitousDifference =>
    let f : TotalColoring G := TotalColoring.mk' P.fv (fun u v _ ↦ P.fv u + P.fv v)
      (fun u v _ ↦ add_comm _ _)
    refine ⟨f, 0, ⟨P.fv_lt, ?_, fun _ _ _ ↦ by
      rw [wMagicEq_felicitousDifference]; simp [f]⟩, P.fv_inj⟩
    refine range_edgeLabeling_eq_oddInterval f.edge (edgeSumLabeling P.hPart P.a P.b) q
      P.rangeSum (Or.inl ?_)
    rintro ⟨e, he⟩; induction e using Sym2.inductionOn with | _ u v =>
    have huv : G.Adj u v := he
    rw [← f.edge.get_eq u v huv, ← TotalColoring.edgeVal_def, TotalColoring.mk'_edgeVal,
      P.fv_add_of_adj huv]
  | edgeMagic =>
    let f : TotalColoring G := TotalColoring.mk' P.fv (fun u v _ ↦ 2 * q - (P.fv u + P.fv v))
      (fun u v _ ↦ by rw [add_comm])
    refine ⟨f, 2 * q, ⟨P.fv_lt, ?_, fun u v h ↦ ?_⟩, P.fv_inj⟩
    · refine range_edgeLabeling_eq_oddInterval f.edge (edgeSumLabeling P.hPart P.a P.b) q
        P.rangeSum (Or.inr ?_)
      rintro ⟨e, he⟩; induction e using Sym2.inductionOn with | _ u v =>
      have huv : G.Adj u v := he
      rw [← f.edge.get_eq u v huv, ← TotalColoring.edgeVal_def, TotalColoring.mk'_edgeVal,
        P.fv_add_of_adj huv]
      have hlt := P.edgeSum_lt ⟨s(u, v), huv⟩; omega
    · rw [wMagicEq_edgeMagic]
      have hadd := P.fv_add_of_adj h
      have hlt := P.edgeSum_lt ⟨s(u, v), h⟩
      refine ⟨by omega, ?_⟩
      change P.fv u + (2 * q - (P.fv u + P.fv v)) + P.fv v = 2 * q
      omega

private lemma parity_of_isSetOrderedOddGracefulLabeling
    {V : Type*} {G : SimpleGraph V} {X Y : Set V} {θ : V → ℕ}
    (hConn : G.Connected) (hq : 1 ≤ G.edgeSet.ncard)
    (hθ : IsSetOrderedOddGracefulLabeling G X Y θ) :
    ∀ v : V, (v ∈ X → Even (θ v)) ∧ (v ∈ Y → Odd (θ v)) := by
  rcases hθ with ⟨hPart, ⟨_, _, ⟨v₀, hv₀⟩, hRange⟩, hOrd⟩
  obtain ⟨⟨x₀, hx₀⟩, _⟩ := hPart.nonempty_parts_of_pos hq
  have hv₀X : v₀ ∈ X := by
    rcases hPart.mem_or_mem v₀ with hv₀X | hv₀Y
    · exact hv₀X
    · exact absurd (hOrd x₀ hx₀ v₀ hv₀Y) (by omega)
  have hEdgeParity : ∀ u w : V, G.Adj u w → θ u % 2 ≠ θ w % 2 := fun u w hadj ↦ by
    have hmem : Int.natAbs ((θ u : ℤ) - θ w) ∈ oddInterval G.edgeSet.ncard := by
      rw [← hRange]; exact ⟨⟨s(u, w), hadj⟩, rfl⟩
    obtain ⟨⟨k, hk⟩, _⟩ := mem_oddInterval_iff.mp hmem; omega
  have hwalk : ∀ {a b : V}, G.Walk a b →
      ((a ∈ X → θ a % 2 = 0) ∧ (a ∈ Y → θ a % 2 = 1)) →
      ((b ∈ X → θ b % 2 = 0) ∧ (b ∈ Y → θ b % 2 = 1)) := by
    intro a b p; induction p with
    | nil => exact id
    | @cons a m b hadj _ ih =>
      intro ha; apply ih; have hpar := hEdgeParity a m hadj
      rcases hPart.bipartite.mem_of_adj hadj with ⟨haX, hmY⟩ | ⟨haY, hmX⟩
      · have h0 := ha.1 haX
        exact ⟨fun h ↦ absurd h (hPart.notMem_left_of_mem hmY), fun _ ↦ by omega⟩
      · have h1 := ha.2 haY
        exact ⟨fun _ ↦ by omega, fun h ↦ absurd h (hPart.notMem_right_of_mem hmX)⟩
  intro v; obtain ⟨p⟩ := hConn v₀ v
  have hmod := hwalk p ⟨fun _ ↦ by simp [hv₀], fun h ↦ absurd h (hPart.notMem_right_of_mem hv₀X)⟩
  exact ⟨fun hv ↦ Nat.even_iff.mpr (hmod.1 hv), fun hv ↦ Nat.odd_iff.mpr (hmod.2 hv)⟩

private noncomputable def oddHarmoniousPair_of_setOrderedOddGraceful
    {V : Type*} {G : SimpleGraph V} {X Y : Set V} {θ : V → ℕ}
    (hConn : G.Connected) (hq : 1 ≤ G.edgeSet.ncard)
    (hθ : IsSetOrderedOddGracefulLabeling G X Y θ) :
    Σ' P : OddHarmoniousPair G X Y, ∀ x ∈ X, ∀ y ∈ Y, P.a x + P.b y < G.edgeSet.ncard := by
  have hPar := parity_of_isSetOrderedOddGracefulLabeling hConn hq hθ
  rcases hθ with ⟨hPart, ⟨hInj, hLt, _, hRange⟩, hOrd⟩
  set q := G.edgeSet.ncard
  let a : V → ℕ := fun v ↦ θ v / 2
  let b : V → ℕ := fun v ↦ (2 * q - 1 - θ v) / 2
  have ha_eq : ∀ x ∈ X, 2 * a x = θ x := fun x hx ↦ by
    obtain ⟨k, hk⟩ := (hPar x).1 hx; dsimp only [a]; omega
  have hb_eq : ∀ y ∈ Y, 2 * b y = 2 * q - 1 - θ y := fun y hy ↦ by
    obtain ⟨k, hk⟩ := (hPar y).2 hy; have := hLt y; dsimp only [b]; omega
  have hCross : ∀ x ∈ X, ∀ y ∈ Y, a x + b y < q := fun x hx y hy ↦ by
    have := hOrd x hx y hy; have := ha_eq x hx; have := hb_eq y hy; have := hLt y; omega
  have hdiff : ∀ (u v : V) (huv : G.Adj u v),
      edgeSumLabeling hPart a b ⟨s(u, v), huv⟩ < q ∧
      Int.natAbs ((θ u : ℤ) - θ v) = 2 * q - 1 - 2 * edgeSumLabeling hPart a b ⟨s(u, v), huv⟩ := by
    intro u v huv
    rcases hPart.bipartite.mem_of_adj huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [edgeSumLabeling_apply_left hPart a b hu huv]
      have := ha_eq u hu; have := hb_eq v hv; have := hCross u hu v hv; have := hLt v
      exact ⟨by omega, by omega⟩
    · rw [edgeSumLabeling_apply_right hPart a b hu huv]
      have := ha_eq v hv; have := hb_eq u hu; have := hCross v hv u hu; have := hLt u
      exact ⟨by omega, by omega⟩
  refine ⟨⟨hPart, hq, a, b, ?_, ?_, ?_, ?_, ?_⟩, hCross⟩
  · intro x₁ hx₁ x₂ hx₂ heq; apply hInj
    have := ha_eq x₁ hx₁; have := ha_eq x₂ hx₂; omega
  · intro y₁ hy₁ y₂ hy₂ heq; apply hInj
    have := hb_eq y₁ hy₁; have := hb_eq y₂ hy₂; have := hLt y₁; have := hLt y₂; omega
  · intro x hx; have := ha_eq x hx; have := hLt x; omega
  · intro y hy; have := hb_eq y hy; have := hLt y; omega
  · ext k; simp only [Set.mem_Iio]; constructor
    · rintro ⟨⟨e, he⟩,
      rfl⟩; induction e using Sym2.inductionOn with | _ u v => exact (hdiff u v he).1
    · intro hk
      obtain ⟨⟨e, he⟩, hfe⟩ := show 2 * (q - 1 - k) + 1 ∈ Set.range (edgeDiffLabeling G θ) by
        rw [hRange, mem_oddInterval_iff]; exact ⟨⟨q - 1 - k, rfl⟩, by omega⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have huv : G.Adj u v := he
      refine ⟨⟨s(u, v), huv⟩, ?_⟩
      change Int.natAbs ((θ u : ℤ) - θ v) = 2 * (q - 1 - k) + 1 at hfe
      obtain ⟨hlt, heq⟩ := hdiff u v huv; omega

private lemma prefix_add_lt_sum {α : Type*} (F : Finset α)
    (f w : α → ℕ) {z : α} (hz : z ∈ F) {j : ℕ} (hj : j < w z) :
    (∑ z' ∈ F.filter (fun z' ↦ f z < f z'), w z') + j < ∑ z' ∈ F, w z' := by
  classical
  have hsub : F.filter (fun z' ↦ f z < f z') ⊆ F.erase z := fun u hu ↦ by
    rw [Finset.mem_filter] at hu
    exact Finset.mem_erase.mpr ⟨by rintro rfl; exact lt_irrefl _ hu.2, hu.1⟩
  have hle : ∑ z' ∈ F.filter (fun z' ↦ f z < f z'), w z' ≤ ∑ z' ∈ F.erase z, w z' :=
    Finset.sum_le_sum_of_subset (f := w) hsub
  have hsum := Finset.sum_erase_add F w hz
  omega

private lemma prefix_add_le_prefix_of_lt {α : Type*} (F : Finset α)
    (f w : α → ℕ) {z₁ z₂ : α} (hz₂ : z₂ ∈ F) (hlt : f z₁ < f z₂) :
    (∑ z' ∈ F.filter (fun z' ↦ f z₂ < f z'), w z') + w z₂ ≤
      ∑ z' ∈ F.filter (fun z' ↦ f z₁ < f z'), w z' := by
  classical
  have hnot : z₂ ∉ F.filter (fun z' ↦ f z₂ < f z') := by simp
  have hsub : insert z₂ (F.filter (fun z' ↦ f z₂ < f z')) ⊆
      F.filter (fun z' ↦ f z₁ < f z') := fun u hu ↦ by
    rw [Finset.mem_insert] at hu; rw [Finset.mem_filter]
    rcases hu with rfl | hu
    · exact ⟨hz₂, hlt⟩
    · rw [Finset.mem_filter] at hu; exact ⟨hu.1, lt_trans hlt hu.2⟩
  have hle := Finset.sum_le_sum_of_subset (f := w) hsub
  rw [Finset.sum_insert hnot] at hle
  omega

private lemma exists_prefix_slot {α : Type*} (F : Finset α)
    (f w : α → ℕ) (hf : Set.InjOn f F) {k : ℕ} (hk : k < ∑ z ∈ F, w z) :
    ∃ z ∈ F,
      (∑ z' ∈ F.filter (fun z' ↦ f z < f z'), w z') ≤ k ∧
      k - (∑ z' ∈ F.filter (fun z' ↦ f z < f z'), w z') < w z := by
  classical
  have hFne : F.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; subst h; simp at hk
  let pref : α → ℕ := fun z ↦ ∑ z' ∈ F.filter (fun z' ↦ f z < f z'), w z'
  obtain ⟨zmax, hzmax, hmax⟩ := F.exists_mem_eq_sup' hFne f
  have hpref_max : pref zmax = 0 := by
    have hempty : F.filter (fun z' ↦ f zmax < f z') = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z' hz'; have := Finset.le_sup' f hz'; omega
    simp [pref, hempty]
  let S : Finset α := F.filter (fun z ↦ pref z ≤ k)
  have hSne : S.Nonempty := ⟨zmax, Finset.mem_filter.mpr ⟨hzmax, by omega⟩⟩
  obtain ⟨z, hzS, hmin⟩ := S.exists_mem_eq_inf' hSne f
  have hzF : z ∈ F := (Finset.mem_filter.mp hzS).1
  have hz_le : pref z ≤ k := (Finset.mem_filter.mp hzS).2
  refine ⟨z, hzF, hz_le, ?_⟩
  by_contra hge
  have hsum_le : pref z + w z ≤ k := by dsimp only [pref] at hz_le ⊢; omega
  let T : Finset α := F.filter (fun z' ↦ f z' < f z)
  by_cases hT : T.Nonempty
  · obtain ⟨zprev, hzprevT, hmaxT⟩ := T.exists_mem_eq_sup' hT f
    have hzprevF : zprev ∈ F := (Finset.mem_filter.mp hzprevT).1
    have hlt_prev : f zprev < f z := (Finset.mem_filter.mp hzprevT).2
    have hfilt : F.filter (fun u ↦ f zprev < f u) = insert z (F.filter (fun u ↦ f z < f u)) := by
      ext u; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨huF, hlt1⟩
        by_cases hlt2 : f u < f z
        · have huT : u ∈ T := Finset.mem_filter.mpr ⟨huF, hlt2⟩
          have := Finset.le_sup' f huT; omega
        · by_cases heq : f u = f z
          · exact Or.inl (hf huF hzF heq)
          · exact Or.inr ⟨huF, by omega⟩
      · rintro (rfl | ⟨huF, hlt2⟩)
        · exact ⟨hzF, hlt_prev⟩
        · exact ⟨huF, lt_trans hlt_prev hlt2⟩
    have hpref_prev : pref zprev = w z + pref z := by
      dsimp only [pref]; rw [hfilt, Finset.sum_insert (by simp)]
    have hle_min : S.inf' hSne f ≤ f zprev :=
      Finset.inf'_le f (Finset.mem_filter.mpr ⟨hzprevF, by omega⟩)
    rw [hmin] at hle_min
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hfilt : F = insert z (F.filter (fun u ↦ f z < f u)) := by
      ext u; simp only [Finset.mem_insert, Finset.mem_filter]; constructor
      · intro huF
        by_cases heq : u = z
        · exact Or.inl heq
        · have hnotT : u ∉ T := fun h ↦ by rw [hT] at h; exact Finset.notMem_empty u h
          simp only [T, Finset.mem_filter, not_and] at hnotT
          have := hnotT huF; have : f u ≠ f z :=
            fun h ↦ heq (hf huF hzF h); exact Or.inr ⟨huF, by omega⟩
      · rintro (rfl | ⟨huF, _⟩)
        · exact hzF
        · exact huF
    have hsum_eq : ∑ z' ∈ F, w z' = w z + pref z := by
      conv_lhs => rw [hfilt]
      rw [Finset.sum_insert (by simp)]
    omega

private def prefixSum {V₀ : Type*} (F : Finset V₀) (f w : V₀ → ℕ) (v : V₀) : ℕ :=
  ∑ v' ∈ F.filter (fun v' ↦ f v < f v'), w v'

private def attachA {V₀ : Type*} (Y₀Fin : Finset V₀) (q₀ : ℕ) (a₀ b₀ count : V₀ → ℕ) :
    (V₀ ⊕ Σ v : V₀, Fin (count v)) → ℕ
  | .inl v => a₀ v
  | .inr ⟨y, j⟩ => (q₀ + prefixSum Y₀Fin b₀ count y + j.val) - b₀ y

private def attachB {V₀ : Type*} (X₀Fin Y₀Fin : Finset V₀) (q₀ : ℕ) (a₀ b₀ count : V₀ → ℕ) :
    (V₀ ⊕ Σ v : V₀, Fin (count v)) → ℕ
  | .inl v => b₀ v
  | .inr ⟨x, j⟩ =>
    (q₀ + (∑ y ∈ Y₀Fin, count y) + prefixSum X₀Fin a₀ count x + j.val) - a₀ x

private lemma attachShift_inj {V₀ : Type*} (F : Finset V₀) (S : Set V₀)
    (hFS : ∀ z, z ∈ F ↔ z ∈ S) (f count : V₀ → ℕ) (C : ℕ)
    (hfInj : Set.InjOn f S) (hfLt : ∀ z ∈ S, f z < C)
    {z₁ z₂ : V₀} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S) {j₁ : Fin (count z₁)} {j₂ : Fin (count z₂)}
    (heq : (C + prefixSum F f count z₁ + j₁.val) - f z₁ =
      (C + prefixSum F f count z₂ + j₂.val) - f z₂) :
    (⟨z₁, j₁⟩ : Σ z : V₀, Fin (count z)) = ⟨z₂, j₂⟩ := by
  have hmk : ∀ {a b : V₀} (h : a = b) (ja : Fin (count a)) (jb : Fin (count b)),
      ja.val = jb.val → (⟨a, ja⟩ : Σ z : V₀, Fin (count z)) = ⟨b, jb⟩ := by
    rintro a _ rfl ja jb h; exact congrArg (Sigma.mk a) (Fin.ext h)
  by_cases hz : z₁ = z₂
  · have hlt := hfLt z₁ hz₁
    have hfeq : f z₁ = f z₂ := congrArg f hz
    have hpeq : prefixSum F f count z₁ = prefixSum F f count z₂ := congrArg (prefixSum F f count) hz
    exact hmk hz j₁ j₂ (by omega)
  · have hne : f z₁ ≠ f z₂ := fun h ↦ hz (hfInj hz₁ hz₂ h)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := prefix_add_le_prefix_of_lt F f count ((hFS z₂).mpr hz₂) hlt
      have := j₂.isLt; have := hfLt z₂ hz₂; dsimp only [prefixSum] at *; omega
    · have := prefix_add_le_prefix_of_lt F f count ((hFS z₁).mpr hz₁) hlt
      have := j₁.isLt; have := hfLt z₁ hz₁; dsimp only [prefixSum] at *; omega

private noncomputable def attachPendants_oddHarmoniousPair
    {V₀ : Type*} [Finite V₀] {G₀ : SimpleGraph V₀} {X₀ Y₀ : Set V₀}
    (P₀ : OddHarmoniousPair G₀ X₀ Y₀)
    (hCross : ∀ x ∈ X₀, ∀ y ∈ Y₀, P₀.a x + P₀.b y < G₀.edgeSet.ncard)
    (count : V₀ → ℕ) :
    OddHarmoniousPair (G₀.attachPendants count)
      (bipartiteLeft X₀ Y₀ count) (bipartiteRight X₀ Y₀ count) := by
  classical
  let _ : Fintype V₀ := Fintype.ofFinite V₀
  set q₀ := G₀.edgeSet.ncard
  let X₀Fin : Finset V₀ := Finset.univ.filter (· ∈ X₀)
  let Y₀Fin : Finset V₀ := Finset.univ.filter (· ∈ Y₀)
  have hXFin : ∀ x, x ∈ X₀Fin ↔ x ∈ X₀ := fun x ↦ by simp [X₀Fin]
  have hYFin : ∀ y, y ∈ Y₀Fin ↔ y ∈ Y₀ := fun y ↦ by simp [Y₀Fin]
  let S_Y : ℕ := ∑ y ∈ Y₀Fin, count y
  let S_X : ℕ := ∑ x ∈ X₀Fin, count x
  have hsum_split : ∑ v : V₀, count v = S_Y + S_X := by
    have h1 := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset V₀) (· ∈ X₀) count
    have hnot : (Finset.univ.filter (· ∉ X₀) : Finset V₀) = Y₀Fin := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Y₀Fin]
      exact ⟨fun h ↦ (P₀.hPart.mem_or_mem v).resolve_left h, P₀.hPart.notMem_left_of_mem⟩
    rw [hnot] at h1; change S_X + S_Y = ∑ v : V₀, count v at h1; omega
  have hq_eq : (G₀.attachPendants count).edgeSet.ncard = q₀ + S_Y + S_X := by
    rw [ncard_edgeSet_attachPendants, hsum_split]; omega
  have hPart := isBipartitePartition_attachPendants P₀.hPart count
  have hq : 1 ≤ (G₀.attachPendants count).edgeSet.ncard := by have := P₀.hq; omega
  let a := attachA Y₀Fin q₀ P₀.a P₀.b count
  let b := attachB X₀Fin Y₀Fin q₀ P₀.a P₀.b count
  have ha_inr_gt : ∀ x ∈ X₀, ∀ y ∈ Y₀, ∀ j : Fin (count y), a (.inl x) < a (.inr ⟨y, j⟩) :=
    fun x hx y hy j ↦ by
      have := hCross x hx y hy; have := P₀.ltY y hy
      change P₀.a x < (q₀ + prefixSum Y₀Fin P₀.b count y + j.val) - P₀.b y; omega
  have hb_inr_gt : ∀ y ∈ Y₀, ∀ x ∈ X₀, ∀ j : Fin (count x), b (.inl y) < b (.inr ⟨x, j⟩) :=
    fun y hy x hx j ↦ by
      have := hCross x hx y hy; have := P₀.ltX x hx
      change P₀.b y < (q₀ + S_Y + prefixSum X₀Fin P₀.a count x + j.val) - P₀.a x; omega
  refine ⟨hPart, hq, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (x₁ | ⟨y₁, j₁⟩) hu (x₂ | ⟨y₂, j₂⟩) hv heq
    · exact congrArg Sum.inl (P₀.injX hu hv heq)
    · exact absurd heq (ne_of_lt (ha_inr_gt x₁ hu y₂ hv j₂))
    · exact absurd heq.symm (ne_of_lt (ha_inr_gt x₂ hv y₁ hu j₁))
    · exact congrArg Sum.inr (attachShift_inj Y₀Fin Y₀ hYFin P₀.b count q₀ P₀.injY P₀.ltY
        hu hv heq)
  · rintro (y₁ | ⟨x₁, j₁⟩) hu (y₂ | ⟨x₂, j₂⟩) hv heq
    · exact congrArg Sum.inl (P₀.injY hu hv heq)
    · exact absurd heq (ne_of_lt (hb_inr_gt y₁ hu x₂ hv j₂))
    · exact absurd heq.symm (ne_of_lt (hb_inr_gt y₂ hv x₁ hu j₁))
    · exact congrArg Sum.inr (attachShift_inj X₀Fin X₀ hXFin P₀.a count (q₀ + S_Y) P₀.injX
        (fun x hx ↦ by have := P₀.ltX x hx; omega) hu hv heq)
  · rintro (x | ⟨y, j⟩) hz
    · have := P₀.ltX x hz; change P₀.a x < _; omega
    · have hlt := prefix_add_lt_sum Y₀Fin P₀.b count ((hYFin y).mpr hz) j.isLt
      change (q₀ + prefixSum Y₀Fin P₀.b count y + j.val) - P₀.b y < _
      change prefixSum Y₀Fin P₀.b count y + j.val < S_Y at hlt; omega
  · rintro (y | ⟨x, j⟩) hz
    · have := P₀.ltY y hz; change P₀.b y < _; omega
    · have hlt := prefix_add_lt_sum X₀Fin P₀.a count ((hXFin x).mpr hz) j.isLt
      change (q₀ + S_Y + prefixSum X₀Fin P₀.a count x + j.val) - P₀.a x < _
      change prefixSum X₀Fin P₀.a count x + j.val < S_X at hlt; omega
  · have hSum_inl : ∀ (u v : V₀) (h : G₀.Adj u v),
        edgeSumLabeling hPart a b ⟨s(.inl u, .inl v), h⟩ =
          edgeSumLabeling P₀.hPart P₀.a P₀.b ⟨s(u, v), h⟩ := fun u v h ↦ by
      rcases P₀.hPart.bipartite.mem_of_adj h with ⟨hu, _⟩ | ⟨hu, _⟩
      · rw [edgeSumLabeling_apply_left hPart a b (mem_bipartiteLeft_inl.mpr hu)
            (show (G₀.attachPendants count).Adj (.inl u) (.inl v) from h),
          edgeSumLabeling_apply_left P₀.hPart P₀.a P₀.b hu h]; rfl
      · rw [edgeSumLabeling_apply_right hPart a b (mem_bipartiteRight_inl.mpr hu)
            (show (G₀.attachPendants count).Adj (.inl u) (.inl v) from h),
          edgeSumLabeling_apply_right P₀.hPart P₀.a P₀.b hu h]; rfl
    have hSum_leafY : ∀ (y : V₀) (hy : y ∈ Y₀) (j : Fin (count y)),
        edgeSumLabeling hPart a b ⟨s(.inl y, .inr ⟨y, j⟩), rfl⟩ =
          q₀ + prefixSum Y₀Fin P₀.b count y + j.val := fun y hy j ↦ by
      rw [edgeSumLabeling_apply_right hPart a b (mem_bipartiteRight_inl.mpr hy)
          (show (G₀.attachPendants count).Adj (.inl y) (.inr ⟨y, j⟩) from rfl)]
      have := P₀.ltY y hy
      change (q₀ + prefixSum Y₀Fin P₀.b count y + j.val) - P₀.b y + P₀.b y = _; omega
    have hSum_leafX : ∀ (x : V₀) (hx : x ∈ X₀) (j : Fin (count x)),
        edgeSumLabeling hPart a b ⟨s(.inl x, .inr ⟨x, j⟩), rfl⟩ =
          q₀ + S_Y + prefixSum X₀Fin P₀.a count x + j.val := fun x hx j ↦ by
      rw [edgeSumLabeling_apply_left hPart a b (mem_bipartiteLeft_inl.mpr hx)
          (show (G₀.attachPendants count).Adj (.inl x) (.inr ⟨x, j⟩) from rfl)]
      have := P₀.ltX x hx
      change P₀.a x + ((q₀ + S_Y + prefixSum X₀Fin P₀.a count x + j.val) - P₀.a x) = _; omega
    have hLeaf_lt : ∀ (w : V₀) (j : Fin (count w)),
        edgeSumLabeling hPart a b ⟨s(.inl w, .inr ⟨w, j⟩), rfl⟩ < q₀ + S_Y + S_X := fun w j ↦ by
      rcases P₀.hPart.mem_or_mem w with hw | hw
      · rw [hSum_leafX w hw j]
        have := prefix_add_lt_sum X₀Fin P₀.a count ((hXFin w).mpr hw) j.isLt
        change prefixSum X₀Fin P₀.a count w + j.val < S_X at this; omega
      · rw [hSum_leafY w hw j]
        have := prefix_add_lt_sum Y₀Fin P₀.b count ((hYFin w).mpr hw) j.isLt
        change prefixSum Y₀Fin P₀.b count w + j.val < S_Y at this; omega
    ext m; simp only [Set.mem_Iio]; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have huv : (G₀.attachPendants count).Adj u v := he
      rcases u with u₀ | ⟨w, j⟩ <;> rcases v with v₀ | ⟨w', j'⟩
      · have huv₀ : G₀.Adj u₀ v₀ := huv
        rw [hSum_inl u₀ v₀ huv₀]; have := P₀.edgeSum_lt ⟨s(u₀, v₀), huv₀⟩; omega
      · obtain rfl : u₀ = w' := huv; have := hLeaf_lt u₀ j'; omega
      · obtain rfl : v₀ = w := huv
        have heq : (⟨s(.inr ⟨v₀, j⟩, .inl v₀), he⟩ : (G₀.attachPendants count).edgeSet) =
            ⟨s(.inl v₀, .inr ⟨v₀, j⟩), rfl⟩ := Subtype.ext Sym2.eq_swap
        rw [heq]; have := hLeaf_lt v₀ j; omega
      · exact False.elim huv
    · intro hm
      by_cases hm0 : m < q₀
      · obtain ⟨⟨e₀, he₀⟩, hfe₀⟩ := show m ∈ Set.range (edgeSumLabeling P₀.hPart P₀.a P₀.b) by
          rw [P₀.rangeSum]; exact hm0
        induction e₀ using Sym2.inductionOn with | _ u₀ v₀ =>
        exact ⟨⟨s(.inl u₀, .inl v₀), he₀⟩, by rw [hSum_inl u₀ v₀ he₀]; exact hfe₀⟩
      · by_cases hmY : m < q₀ + S_Y
        · have hk : m - q₀ < ∑ z ∈ Y₀Fin, count z := by change m - q₀ < S_Y; omega
          obtain ⟨y, hyFin, hle, hlt⟩ := exists_prefix_slot Y₀Fin P₀.b count
            (P₀.injY.mono fun z hz ↦ (hYFin z).mp hz) hk
          let j : Fin (count y) := ⟨m - q₀ - prefixSum Y₀Fin P₀.b count y, hlt⟩
          refine ⟨⟨s(.inl y, .inr ⟨y, j⟩), rfl⟩, ?_⟩
          rw [hSum_leafY y ((hYFin y).mp hyFin) j]
          change prefixSum Y₀Fin P₀.b count y ≤ m - q₀ at hle
          change q₀ + prefixSum Y₀Fin P₀.b count y + (m - q₀ - prefixSum Y₀Fin P₀.b count y) = m
          omega
        · have hk : m - (q₀ + S_Y) < ∑ z ∈ X₀Fin, count z := by change m - (q₀ + S_Y) < S_X; omega
          obtain ⟨x, hxFin, hle, hlt⟩ := exists_prefix_slot X₀Fin P₀.a count
            (P₀.injX.mono fun z hz ↦ (hXFin z).mp hz) hk
          let j : Fin (count x) := ⟨m - (q₀ + S_Y) - prefixSum X₀Fin P₀.a count x, hlt⟩
          refine ⟨⟨s(.inl x, .inr ⟨x, j⟩), rfl⟩, ?_⟩
          rw [hSum_leafX x ((hXFin x).mp hxFin) j]
          change prefixSum X₀Fin P₀.a count x ≤ m - (q₀ + S_Y) at hle
          change q₀ + S_Y + prefixSum X₀Fin P₀.a count x +
            (m - (q₀ + S_Y) - prefixSum X₀Fin P₀.a count x) = m
          omega

private noncomputable def attachPendants_oddHarmoniousPair_of_catZero {r : ℕ} (hr : 1 ≤ r)
    (p : Fin r → ℕ) (hq0 : (caterpillarGraph p).edgeSet.ncard = 0)
    (count : (Fin r ⊕ Σ i : Fin r, Fin (p i)) → ℕ)
    (hq : 1 ≤ ((caterpillarGraph p).attachPendants count).edgeSet.ncard) :
    OddHarmoniousPair ((caterpillarGraph p).attachPendants count)
      (bipartiteLeft (catX p) (catY p) count)
      (bipartiteRight (catX p) (catY p) count) := by
  let V₀ := Fin r ⊕ Σ i : Fin r, Fin (p i)
  let v₀ : V₀ := .inl ⟨0, hr⟩
  have hcard0 := ncard_edgeSet_caterpillarGraph p hr
  have hp0 : ∀ i : Fin r, p i = 0 := fun i ↦ by
    have := Finset.single_le_sum (f := p) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  have hv_eq : ∀ v : V₀, v = v₀ := fun v ↦ by
    rcases v with i | ⟨i, k⟩
    · exact congrArg Sum.inl (Fin.ext (by have := i.isLt; omega))
    · exact Fin.elim0 (Fin.cast (by rw [hp0 i]) k)
  have hv₀X : v₀ ∈ catX p := show Sum.inl (⟨0, hr⟩ : Fin r) ∈ catX p by simp
  have hv₀nY : v₀ ∉ catY p := (caterpillarGraph_isBipartitePartition p).notMem_right_of_mem hv₀X
  have hno_adj : ∀ u v : V₀, ¬ (caterpillarGraph p).Adj u v := fun u v huv ↦ by
    have := (Set.ncard_pos (s := (caterpillarGraph p).edgeSet)).mpr ⟨s(u, v), huv⟩; omega
  have hq_eq : ((caterpillarGraph p).attachPendants count).edgeSet.ncard = count v₀ := by
    rw [ncard_edgeSet_attachPendants, hq0, zero_add]
    exact Fintype.sum_eq_single v₀ fun v hv ↦ absurd (hv_eq v) hv
  have hPart := isBipartitePartition_attachPendants (caterpillarGraph_isBipartitePartition p) count
  let a : (V₀ ⊕ Σ v : V₀, Fin (count v)) → ℕ := fun _ ↦ 0
  let b : (V₀ ⊕ Σ v : V₀, Fin (count v)) → ℕ := fun z ↦ match z with
    | .inl _ => 0
    | .inr ⟨_, j⟩ => j.val
  refine ⟨hPart, hq, a, b, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (u | ⟨w, _⟩) hu (u' | ⟨w', _⟩) hu' _
    · exact congrArg Sum.inl ((hv_eq u).trans (hv_eq u').symm)
    · exact absurd (hv_eq w' ▸ hu') hv₀nY
    · exact absurd (hv_eq w ▸ hu) hv₀nY
    · exact absurd (hv_eq w ▸ hu) hv₀nY
  · rintro (u | ⟨w, j⟩) hy (u' | ⟨w', j'⟩) hy' heq
    · exact absurd (hv_eq u ▸ hy) hv₀nY
    · exact absurd (hv_eq u ▸ hy) hv₀nY
    · exact absurd (hv_eq u' ▸ hy') hv₀nY
    · obtain rfl : w = v₀ := hv_eq w; obtain rfl : w' = v₀ := hv_eq w'
      exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext heq)))
  · intro _ _; change 0 < ((caterpillarGraph p).attachPendants count).edgeSet.ncard; omega
  · rintro (u | ⟨w, j⟩) hy
    · exact absurd (hv_eq u ▸ hy) hv₀nY
    · obtain rfl : w = v₀ := hv_eq w
      change j.val < ((caterpillarGraph p).attachPendants count).edgeSet.ncard
      rw [hq_eq]; exact j.isLt
  · ext m; simp only [Set.mem_Iio]; constructor
    · rintro ⟨⟨e, he⟩, rfl⟩
      induction e using Sym2.inductionOn with | _ u v =>
      have huv : ((caterpillarGraph p).attachPendants count).Adj u v := he
      rcases u with u₀ | ⟨w, j⟩ <;> rcases v with v₀' | ⟨w', j'⟩
      · exact False.elim (hno_adj u₀ v₀' huv)
      · obtain rfl : u₀ = w' := huv; obtain rfl : u₀ = v₀ := hv_eq u₀
        rw [edgeSumLabeling_apply_left hPart a b (mem_bipartiteLeft_inl.mpr hv₀X)
          (show ((caterpillarGraph p).attachPendants count).Adj (.inl v₀) (.inr ⟨v₀, j'⟩) from rfl)]
        have := j'.isLt; change 0 + j'.val < _; omega
      · obtain rfl : v₀' = w := huv; obtain rfl : v₀' = v₀ := hv_eq v₀'
        have heq : (⟨s(.inr ⟨v₀, j⟩, .inl v₀), he⟩ :
            ((caterpillarGraph p).attachPendants count).edgeSet) =
            ⟨s(.inl v₀, .inr ⟨v₀, j⟩), rfl⟩ := Subtype.ext Sym2.eq_swap
        rw [heq, edgeSumLabeling_apply_left hPart a b (mem_bipartiteLeft_inl.mpr hv₀X)
          (show ((caterpillarGraph p).attachPendants count).Adj (.inl v₀) (.inr ⟨v₀, j⟩) from rfl)]
        have := j.isLt; change 0 + j.val < _; omega
      · exact False.elim huv
    · intro hm
      let j : Fin (count v₀) := ⟨m, by omega⟩
      refine ⟨⟨s(.inl v₀, .inr ⟨v₀, j⟩), rfl⟩, ?_⟩
      rw [edgeSumLabeling_apply_left hPart a b (mem_bipartiteLeft_inl.mpr hv₀X)
        (show ((caterpillarGraph p).attachPendants count).Adj (.inl v₀) (.inr ⟨v₀, j⟩) from rfl)]
      dsimp only [a, b, j]; omega

/-- Attaching pendant leaves to any parameterized caterpillar yields a lobster, which admits
an odd-graceful labeling and an odd-edge $W$-magic total labeling for every `kind : WMagicKind`
whenever `q ≥ 1` (`Example 16`). -/
theorem isLobster_caterpillarGraph_attachPendants {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (count : (Fin r ⊕ Σ i : Fin r, Fin (p i)) → ℕ) :
    IsLobster ((caterpillarGraph p).attachPendants count) ∧
    (1 ≤ ((caterpillarGraph p).attachPendants count).edgeSet.ncard →
      (∃ θ, IsOddGracefulLabeling ((caterpillarGraph p).attachPendants count) θ) ∧
      ∀ kind : WMagicKind, ∃ f k,
        IsOddEdgeWMagicTotalLabeling kind ((caterpillarGraph p).attachPendants count) f k) := by
  refine ⟨isLobster_attachPendants_caterpillar hr p count, fun hq ↦ ?_⟩
  by_cases hq0 : (caterpillarGraph p).edgeSet.ncard = 0
  · let P := attachPendants_oddHarmoniousPair_of_catZero hr p hq0 count hq
    exact ⟨⟨P.theta, P.isOddGracefulLabeling⟩, fun kind ↦ P.isOddEdgeWMagicTotalLabeling kind⟩
  · have hq₀ : 1 ≤ (caterpillarGraph p).edgeSet.ncard := Nat.one_le_iff_ne_zero.mpr hq0
    have hPair := oddHarmoniousPair_of_setOrderedOddGraceful (connected_caterpillarGraph p hr) hq₀
      (caterpillarGraph_isSetOrderedOddGracefulLabeling p hr hq₀)
    let P := attachPendants_oddHarmoniousPair hPair.1 hPair.2 count
    exact ⟨⟨P.theta, P.isOddGracefulLabeling⟩, fun kind ↦ P.isOddEdgeWMagicTotalLabeling kind⟩

/-- Companion coloring theorem for `Example 16`: attaching pendant leaves to any parameterized
caterpillar yields a lobster admitting a non-injective odd-edge $W$-magic total coloring for every
`kind : WMagicKind` whenever `q ≥ 1`. -/
theorem isLobster_caterpillarGraph_attachPendants_coloring {r : ℕ} (hr : 1 ≤ r) (p : Fin r → ℕ)
    (count : (Fin r ⊕ Σ i : Fin r, Fin (p i)) → ℕ) :
    IsLobster ((caterpillarGraph p).attachPendants count) ∧
    (1 ≤ ((caterpillarGraph p).attachPendants count).edgeSet.ncard →
      ∀ kind : WMagicKind, ∃ f k,
        IsOddEdgeWMagicTotalColoring kind ((caterpillarGraph p).attachPendants count) f k) :=
  ⟨isLobster_attachPendants_caterpillar hr p count, fun hq kind ↦
    tree_exists_oddEdgeWMagicTotalColoring
      (isTree_attachPendants (isTree_caterpillarGraph p hr) count) hq kind⟩

/-- Concrete non-caterpillar lobster `S(K_{1,3})` obtained by attaching one pendant leaf to each of
the three leaves of `K_{1,3} = caterpillarGraph ![0, 1, 0]`: it is a lobster that is NOT a
caterpillar, yet admits both an odd-graceful labeling and odd-edge $W$-magic total labelings for
all four `WMagicKind`s. -/
theorem exists_nonCaterpillar_isLobster_witness :
    let p : Fin 3 → ℕ := ![0, 1, 0]
    let count : (Fin 3 ⊕ Σ i : Fin 3, Fin (p i)) → ℕ := fun v ↦ match v with
      | .inl 1 => 0
      | _ => 1
    let G := (caterpillarGraph p).attachPendants count
    IsLobster G ∧ ¬ G.IsCaterpillar ∧
      (∃ θ, IsOddGracefulLabeling G θ) ∧
      (∀ kind : WMagicKind, ∃ f k, IsOddEdgeWMagicTotalLabeling kind G f k) := by
  intro p count G
  have hadj01 : G.Adj (.inl (.inl 0)) (.inl (.inl 1)) := by simp [G, pathGraph_adj]
  have hq : 1 ≤ G.edgeSet.ncard :=
    (Set.ncard_pos (s := G.edgeSet)).mpr ⟨s(.inl (.inl 0), .inl (.inl 1)), hadj01⟩
  obtain ⟨hLob, hLab⟩ := isLobster_caterpillarGraph_attachPendants (by decide : 1 ≤ 3) p count
  obtain ⟨hGrace, hMagic⟩ := hLab hq
  refine ⟨hLob, ?_, hGrace, hMagic⟩
  intro hCat
  rw [isCaterpillar_iff, isCaterpillarForest_iff] at hCat
  let V₀ := Fin 3 ⊕ Σ i : Fin 3, Fin (p i)
  let v : V₀ ⊕ Σ w : V₀, Fin (count w) := .inl (.inl 1)
  let u₁ : V₀ ⊕ Σ w : V₀, Fin (count w) := .inl (.inl 0)
  let u₂ : V₀ ⊕ Σ w : V₀, Fin (count w) := .inl (.inl 2)
  let u₃ : V₀ ⊕ Σ w : V₀, Fin (count w) := .inl (.inr ⟨1, ⟨0, by decide⟩⟩)
  have hvu₁ : G.Adj v u₁ := by simp [G, v, u₁, pathGraph_adj]
  have hvu₂ : G.Adj v u₂ := by simp [G, v, u₂, pathGraph_adj]
  have hvu₃ : G.Adj v u₃ := rfl
  have hn₁ : (G.neighborSet u₁).Nontrivial :=
    ⟨v, hvu₁.symm, .inr ⟨.inl 0, ⟨0, by decide⟩⟩, rfl, by simp [v]⟩
  have hn₂ : (G.neighborSet u₂).Nontrivial :=
    ⟨v, hvu₂.symm, .inr ⟨.inl 2, ⟨0, by decide⟩⟩, rfl, by simp [v]⟩
  have hn₃ : (G.neighborSet u₃).Nontrivial :=
    ⟨v, hvu₃.symm, .inr ⟨.inr ⟨1, ⟨0, by decide⟩⟩, ⟨0, by decide⟩⟩, rfl, by simp [v]⟩
  rcases hCat.2.2 v u₁ u₂ u₃ hvu₁ hvu₂ hvu₃ hn₁ hn₂ hn₃ with h | h | h
  · exact absurd (Sum.inl.inj (Sum.inl.inj h)) (by decide)
  · cases Sum.inl.inj h
  · cases Sum.inl.inj h

/-- End-to-end spine concatenation of two leaf-count profiles (`Example 17`). -/
def caterpillarAppend {r₁ r₂ : ℕ} (p₁ : Fin r₁ → ℕ) (p₂ : Fin r₂ → ℕ) : Fin (r₁ + r₂) → ℕ :=
  Fin.append p₁ p₂

lemma caterpillarAppend_def {r₁ r₂ : ℕ} (p₁ : Fin r₁ → ℕ) (p₂ : Fin r₂ → ℕ) :
    caterpillarAppend p₁ p₂ = Fin.append p₁ p₂ := rfl

/-- End-to-end spine concatenation preserves `IsCaterpillar` and induces all four set-ordered
odd-edge $W$-magic total labelings when `1 ≤ r₁ + r₂` and `1 ≤ q`. -/
theorem caterpillarAppend_isCaterpillar_and_wMagic {r₁ r₂ : ℕ} (p₁ : Fin r₁ → ℕ) (p₂ : Fin r₂ → ℕ)
    (hr : 1 ≤ r₁ + r₂) (hq : 1 ≤ (caterpillarGraph (caterpillarAppend p₁ p₂)).edgeSet.ncard) :
    (caterpillarGraph (caterpillarAppend p₁ p₂)).IsCaterpillar ∧
    (∀ kind : WMagicKind, ∃ f k,
      IsSetOrderedOddEdgeWMagicTotalLabeling kind (caterpillarGraph (caterpillarAppend p₁ p₂))
        (catX (caterpillarAppend p₁ p₂)) (catY (caterpillarAppend p₁ p₂)) f k) :=
  ⟨isCaterpillar_caterpillarGraph _ hr,
    caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling _ hr hq⟩

/-- Uniform `M`-leaf complementarity is preserved under spine concatenation (`Section 4.2.2`). -/
theorem uniformLeafComplement_append {r₁ r₂ : ℕ} {a₁ b₁ : Fin r₁ → ℕ} {a₂ b₂ : Fin r₂ → ℕ}
    {M : ℕ} (h₁ : UniformLeafComplement a₁ b₁ M) (h₂ : UniformLeafComplement a₂ b₂ M) :
    UniformLeafComplement (caterpillarAppend a₁ a₂) (caterpillarAppend b₁ b₂) M := by
  intro i
  induction i using Fin.addCases with
  | left j => simpa [caterpillarAppend] using h₁ j
  | right k => simpa [caterpillarAppend] using h₂ k

/-- Universal caterpillar compatibility is preserved under spine concatenation. -/
theorem universalCaterpillar_append {r₁ r₂ : ℕ} {a₁ b₁ c₁ : Fin r₁ → ℕ}
    {a₂ b₂ c₂ : Fin r₂ → ℕ} (h₁ : UniversalCaterpillar a₁ b₁ c₁)
    (h₂ : UniversalCaterpillar a₂ b₂ c₂) :
    UniversalCaterpillar (caterpillarAppend a₁ a₂) (caterpillarAppend b₁ b₂)
      (caterpillarAppend c₁ c₂) := by
  intro i
  induction i using Fin.addCases with
  | left j => simpa [caterpillarAppend] using h₁ j
  | right k => simpa [caterpillarAppend] using h₂ k

/-- Integer lattice `L(ℤ(∑) V_ec(T))` generated by the leaf topological vectors of a complex
caterpillar base (`L2196`). -/
noncomputable def leafTopVectorLattice {m r : ℕ} (p : Fin m → Fin r → ℕ)
    (T : ∀ k : Fin m, ComplexGraph (Fin r ⊕ (Σ i : Fin r, Fin (p k i)))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin r)) :=
  Submodule.span ℤ
    (Set.range (fun k : Fin m ↦ intVecToEuclidean r (ComplexGraph.signedLeafDegree (p k) (T k))))

/-- Integer-coefficient linear combination `∑ k, λ_k V_ec(T_k)` (`L2197`) belongs to
`leafTopVectorLattice`. -/
theorem leafTopVectorSum_mem_lattice {m r : ℕ} (p : Fin m → Fin r → ℕ)
    (T : ∀ k : Fin m, ComplexGraph (Fin r ⊕ (Σ i : Fin r, Fin (p k i))))
    (coeff : Fin m → ℤ) :
    (∑ k : Fin m, coeff k • intVecToEuclidean r (ComplexGraph.signedLeafDegree (p k) (T k))) ∈
      leafTopVectorLattice p T :=
  Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- Uniformly `M`-complement `p`-tuple of length-`n` sequences (`Problem 10`, `L2205–2207`):
`∑ i : Fin p, a i j = M` for every `j : Fin n`. -/
def IsMultiComplementSeq {p n : ℕ} (a : Fin p → Fin n → ℕ) (M : ℕ) : Prop :=
  ∀ j : Fin n, ∑ i : Fin p, a i j = M

lemma isMultiComplementSeq_def {p n : ℕ} (a : Fin p → Fin n → ℕ) (M : ℕ) :
    IsMultiComplementSeq a M ↔ ∀ j : Fin n, ∑ i : Fin p, a i j = M := Iff.rfl

theorem sum_isMultiComplementSeq {p n : ℕ} {a : Fin p → Fin n → ℕ} {M : ℕ}
    (h : IsMultiComplementSeq a M) :
    ∑ i : Fin p, ∑ j : Fin n, a i j = n * M := by
  rw [Finset.sum_comm]
  calc
    ∑ j : Fin n, ∑ i : Fin p, a i j = ∑ _j : Fin n, M :=
      Finset.sum_congr rfl fun j _ ↦ h j
    _ = n * M := by simp

/-- Simultaneous 5-tuple set-coloring `(f₁, f₂, f₃, f₄, f₅)` on any parameterized caterpillar
with `1 ≤ r` and `1 ≤ q` (`Example 18`, `L2219–2226`): set-ordered odd-graceful labeling plus
all four set-ordered odd-edge $W$-magic total labelings. -/
def CaterpillarFiveTupleColoring {r : ℕ} (p : Fin r → ℕ) : Type :=
  {f₁ : (Fin r ⊕ Σ i : Fin r, Fin (p i)) → ℕ //
    IsSetOrderedOddGracefulLabeling (caterpillarGraph p) (catX p) (catY p) f₁} ×
  {f₂ : TotalColoring (caterpillarGraph p) //
    ∃ k₂, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeMagic (caterpillarGraph p)
      (catX p) (catY p) f₂ k₂} ×
  {f₃ : TotalColoring (caterpillarGraph p) //
    ∃ k₃, IsSetOrderedOddEdgeWMagicTotalLabeling .edgeDifference (caterpillarGraph p)
      (catX p) (catY p) f₃ k₃} ×
  {f₄ : TotalColoring (caterpillarGraph p) //
    ∃ k₄, IsSetOrderedOddEdgeWMagicTotalLabeling .felicitousDifference (caterpillarGraph p)
      (catX p) (catY p) f₄ k₄} ×
  {f₅ : TotalColoring (caterpillarGraph p) //
    ∃ k₅, IsSetOrderedOddEdgeWMagicTotalLabeling .gracefulDifference (caterpillarGraph p)
      (catX p) (catY p) f₅ k₅}

/-- Nonempty witness of `CaterpillarFiveTupleColoring p` for every parameterized caterpillar
(`1 ≤ r`, `1 ≤ q`). -/
theorem nonempty_caterpillarFiveTupleColoring {r : ℕ} {p : Fin r → ℕ}
    (hr : 1 ≤ r) (hq : 1 ≤ (caterpillarGraph p).edgeSet.ncard) :
    Nonempty (CaterpillarFiveTupleColoring p) := by
  classical
  have h1 := caterpillarGraph_isSetOrderedOddGracefulLabeling p hr hq
  have h2 := caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling p hr hq .edgeMagic
  have h3 := caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling p hr hq .edgeDifference
  have h4 := caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling p hr hq
    .felicitousDifference
  have h5 := caterpillarGraph_exists_setOrderedOddEdgeWMagicTotalLabeling p hr hq
    .gracefulDifference
  exact ⟨⟨⟨oddGracefulCatLabeling p, h1⟩, ⟨h2.choose, h2.choose_spec⟩,
    ⟨h3.choose, h3.choose_spec⟩, ⟨h4.choose, h4.choose_spec⟩, ⟨h5.choose, h5.choose_spec⟩⟩⟩

/-- Non-circular closure of LARVC lattices (`thm:666666`): by induction on the gluing chain in
`InLARVCLattice B G`, every graph `G` in a uniformly-`k*` LARVC lattice admits a uniformly-`k*`
compound odd-edge $W$-magic total coloring `F` (constructed from the component colorings
without assuming it on `G`). -/
theorem larvc_uniformCompound_closure {m : ℕ} {kind : WMagicKind} {kStar : ℕ} {twin : Bool}
    {c₀ : ℕ} {B : UniformWMagicBase.{u} m kind kStar twin c₀} {W : Type*} [Finite W]
    {G : SimpleGraph W} (hMem : InLARVCLattice B G) :
    G.Connected ∧ G.IsBipartite ∧
      ∃ F : TotalColoring G, IsUniformCompoundOddEdgeWMagic kind kStar twin G F := by
  rcases hMem with ⟨M, hM, idx, nLeaves, _, fLeaf, hComp, Vres, Gres, Fres, hSeq, ⟨e⟩⟩
  have hfinVj : ∀ j : Fin M,
      Finite (B.V (idx j) ⊕ Σ v : B.V (idx j), Fin (nLeaves j v)) := fun j ↦ by
    have _ := B.finV (idx j)
    infer_instance
  obtain ⟨hfinRes, hmagRes⟩ :=
    isUniformCompoundOddEdgeWMagic_of_isSeqOnePointGluedPrefix hSeq hfinVj hComp
  obtain ⟨hConnRes, hBipRes⟩ := connected_and_isBipartite_of_isSeqOnePointGluedPrefix hSeq
    (fun j ↦ connected_attachPendants (B.conn (idx j)) (nLeaves j))
    (fun j ↦ isBipartite_attachPendants (B.bip (idx j)) (nLeaves j))
  let _ : Finite Vres := hfinRes
  let F : TotalColoring G := Fres.pullback e.toEmbedding
  have hq : G.edgeSet.ncard = Gres.edgeSet.ncard := by
    classical
    have h1 : Fintype W := Fintype.ofFinite W
    have h2 : Fintype Vres := Fintype.ofFinite Vres
    have hE1 : Fintype G.edgeSet := Fintype.ofFinite _
    have hE2 : Fintype Gres.edgeSet := Fintype.ofFinite _
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card,
      Set.ncard_eq_toFinset_card', Set.toFinset_card]
    exact Fintype.card_congr e.mapEdgeSet
  have hBipG : G.IsBipartite := by
    obtain ⟨X, Y, hXY⟩ := exists_isBipartitePartition_iff.mpr hBipRes
    exact exists_isBipartitePartition_iff.mp ⟨_, _, hXY.comap_iso e⟩
  refine ⟨e.connected_iff.mpr hConnRes, hBipG, F,
    by rw [hq]; exact hmagRes.1, ?_, ?_, ?_⟩
  · cases twin with
    | false => intro v; rw [hq]; exact hmagRes.2.1 (e v)
    | true => intro v; rw [hq]; exact hmagRes.2.1 (e v)
  · intro ed
    rw [hq]
    exact hmagRes.2.2.1 (e.mapEdgeSet ed)
  · intro u v hadj
    change WMagicEq kind kStar (Fres.vertex (e u)) (Fres.vertex (e v))
      (Fres.edgeVal (e u) (e v) (e.map_adj_iff.mpr hadj))
    exact hmagRes.2.2.2 (e u) (e v) (e.map_adj_iff.mpr hadj)

end CaterpillarLatticeAndClosure

end ComplexCaterpillarsAndIntegerLattices

end Papers.arxiv_2205_02477
