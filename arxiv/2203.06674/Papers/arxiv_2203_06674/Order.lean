module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Papers.arxiv_2203_06674.QuasiSemilattice

/-!
# Order Relations and Local Extrema on Tensor Chains

Formalization of Section 4 (partial order and local extrema) of
Yanhui Wang and Dazhi Meng, *Quasi-semilattices on networks* (`arXiv:2203.06674v1`).

The reducing operation `*` on `NetworkChain Γ` induces a partial order `l₁ ≤ l₂ ↔ l₁ * l₂ = l₂`
on tensor chains, which on non-empty chains coincides with subgraph inclusion `H₁ ≤ H₂`. Within
each $\delta$-class (chains sharing the same tensor set `P`), the induced subgraph on `P` is the
unique local maximum element, while local minimum elements exist in every $\delta$-class and are
characterized as spanning trees of `H.coe` (see `Papers.arxiv_2203_06674.MatrixTree` for the
bijection with spanning trees of `Γ.chainGraph.induce P` and Kirchhoff's Matrix-Tree formula).

## Main declarations

* `Papers.arxiv_2203_06674.NetworkChain.instPartialOrderNetworkChain`: partial order
  `l₁ ≤ l₂ ↔ l₁ * l₂ = l₂` with `le_iff_mul_eq_right`, `le_empty`, `empty_le_iff`,
  `ofSubgraph_le_ofSubgraph_iff`, `ofSubgraph_le_ofSubgraph_iff_subset`, and
  `le_iff_twoChainSet_subset_of_tensorSet_eq`.
* `Papers.arxiv_2203_06674.IsLocalMax`, `Papers.arxiv_2203_06674.IsLocalMin`,
  `Papers.arxiv_2203_06674.not_exists_ne_empty_tensorSet_eq_empty`: local maximum and local
  minimum elements in a $\delta$-class.
* `Papers.arxiv_2203_06674.GeneralNetwork.inducedChainOf`,
  `Papers.arxiv_2203_06674.isLocalMax_inducedChainOf`,
  `Papers.arxiv_2203_06674.existsUnique_isLocalMax_in_deltaClass`: unique local maximum
  $\oplus(P \mid S_P)$ in each $\delta$-class.
* `Papers.arxiv_2203_06674.isLocalMin_iff_isTree`,
  `Papers.arxiv_2203_06674.exists_isLocalMin_in_deltaClass`,
  `Papers.arxiv_2203_06674.twoChainSet_ncard_add_one_of_isLocalMin`,
  `Papers.arxiv_2203_06674.twoChainSet_ncard_add_one_of_isKChain_of_isLocalMin`: spanning-tree
  characterization, existence of local minima in every $\delta$-class, and finite $2$-chain count
  `|S| + 1 = k`.

## Source correspondence

* `main.tex` (`arXiv:2203.06674v1`), Section 4:
  * Partial order $\preceq$ and Proposition 4.1 (lines 420–432):
    `NetworkChain.instPartialOrderNetworkChain`, `NetworkChain.le_iff_mul_eq_right`,
    `NetworkChain.le_empty`, `NetworkChain.empty_le_iff`,
    `NetworkChain.ofSubgraph_le_ofSubgraph_iff`, `NetworkChain.ofSubgraph_le_ofSubgraph_iff_subset`.
  * Definition 4.2 (lines 436–438): `IsLocalMax`, `IsLocalMin`.
  * Proposition 4.3 (lines 440–447): `GeneralNetwork.inducedChainOf`,
    `isLocalMax_inducedChainOf`, `existsUnique_isLocalMax_in_deltaClass`.
  * Proposition 4.4 (lines 451–456): `isLocalMin_iff_isTree`,
    `exists_isLocalMin_in_deltaClass`, `twoChainSet_ncard_add_one_of_isLocalMin`.

## Formalization Notes

* In `main.tex` (`arXiv:2203.06674v1`, Section 4), Definition 4.2 (lines 436–438) phrases local
  maximum and local minimum elements for a "non-empty element $l \in \mathcal{L}(\Gamma)$",
  whereas Propositions 4.3 and 4.4 (lines 440–456) state that *each* $\delta$-class contains a
  unique local maximum element and local minimum elements, and their proofs explicitly treat
  $\emptyset$ as the unique local maximum and unique local minimum element of $\emptyset\delta$
  (lines 444 and 454). Because `.empty`'s $\delta$-class contains no non-empty chains
  (`not_exists_ne_empty_tensorSet_eq_empty`), `IsLocalMax` and `IsLocalMin` permit `.empty`
  (`isLocalMax_empty`, `isLocalMin_empty`) so that Propositions 4.3–4.4 hold across all
  $\delta$-classes while agreeing with Definition 4.2 on all non-empty chains. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2203_06674

universe u v

/-! ### Section 4A: Partial Order Induced by Reducing -/

namespace NetworkChain

variable {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}

private theorem ofSubgraph_mul_ofSubgraph_eq_right_iff {H₁ H₂ : Γ.chainGraph.Subgraph}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected) :
    NetworkChain.ofSubgraph H₁ h₁ * NetworkChain.ofSubgraph H₂ h₂ =
      NetworkChain.ofSubgraph H₂ h₂ ↔ H₁ ≤ H₂ := by
  constructor
  · intro hmul
    by_cases hne : (H₁.verts ∩ H₂.verts).Nonempty
    · rw [mul_ofSubgraph_ofSubgraph_of_nonempty h₁ h₂ hne] at hmul
      have hv : H₁.verts ∪ H₂.verts = H₂.verts := by
        have hts := congrArg tensorSet hmul
        simpa using hts
      have he : H₁.edgeSet ∪ H₂.edgeSet = H₂.edgeSet := by
        have hcs := congrArg twoChainSet hmul
        simpa using hcs
      refine ⟨Set.union_eq_right.mp hv, fun u v huv ↦ ?_⟩
      have hmem : s(u, v) ∈ H₂.edgeSet :=
        (Set.union_eq_right.mp he) (SimpleGraph.Subgraph.mem_edgeSet.mpr huv)
      exact SimpleGraph.Subgraph.mem_edgeSet.mp hmem
    · have hd : Disjoint H₁.verts H₂.verts :=
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
      rw [mul_ofSubgraph_ofSubgraph_of_disjoint h₁ h₂ hd] at hmul
      cases hmul
  · intro hle
    obtain ⟨t, ht⟩ := h₁.nonempty
    have hne : (H₁.verts ∩ H₂.verts).Nonempty := ⟨t, ht, hle.1 ht⟩
    rw [mul_ofSubgraph_ofSubgraph_of_nonempty h₁ h₂ hne]
    refine NetworkChain.ext ?_ ?_
    · simp [Set.union_eq_right.mpr hle.1]
    · simp [Set.union_eq_right.mpr (SimpleGraph.Subgraph.edgeSet_mono hle)]

/-- The partial order $\preceq$ on `NetworkChain Γ` induced by reducing: `l₁ ≤ l₂` if and only if
`l₁ * l₂ = l₂`. -/
instance instPartialOrderNetworkChain : PartialOrder (NetworkChain Γ) where
  le l₁ l₂ := l₁ * l₂ = l₂
  le_refl l := mul_self l
  le_antisymm l₁ l₂ h₁₂ h₂₁ := by
    rw [← h₂₁, mul_comm, h₁₂]
  le_trans l₁ l₂ l₃ h₁₂ h₂₃ := by
    cases l₃ with
    | empty => exact mul_empty l₁
    | ofSubgraph H₃ h₃ =>
      cases l₂ with
      | empty =>
        rw [empty_mul] at h₂₃
        cases h₂₃
      | ofSubgraph H₂ h₂ =>
        cases l₁ with
        | empty =>
          rw [empty_mul] at h₁₂
          cases h₁₂
        | ofSubgraph H₁ h₁ =>
          rw [ofSubgraph_mul_ofSubgraph_eq_right_iff] at h₁₂ h₂₃ ⊢
          exact h₁₂.trans h₂₃

/-- Definitional characterization of the partial order on `NetworkChain Γ`:
`l₁ ≤ l₂ ↔ l₁ * l₂ = l₂`. -/
theorem le_iff_mul_eq_right {l₁ l₂ : NetworkChain Γ} : l₁ ≤ l₂ ↔ l₁ * l₂ = l₂ :=
  Iff.rfl

@[simp]
theorem le_empty (l : NetworkChain Γ) : l ≤ .empty :=
  mul_empty l

@[simp]
theorem empty_le_iff {l : NetworkChain Γ} : (.empty : NetworkChain Γ) ≤ l ↔ l = .empty := by
  rw [le_iff_mul_eq_right, empty_mul, eq_comm]

@[simp]
theorem ofSubgraph_le_ofSubgraph_iff {H₁ H₂ : Γ.chainGraph.Subgraph}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected) :
    NetworkChain.ofSubgraph H₁ h₁ ≤ NetworkChain.ofSubgraph H₂ h₂ ↔ H₁ ≤ H₂ :=
  ofSubgraph_mul_ofSubgraph_eq_right_iff h₁ h₂

/-- Subgraph inclusion `H₁ ≤ H₂` expressed in terms of tensor sets and $2$-chain sets. -/
theorem ofSubgraph_le_ofSubgraph_iff_subset {H₁ H₂ : Γ.chainGraph.Subgraph}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected) :
    NetworkChain.ofSubgraph H₁ h₁ ≤ NetworkChain.ofSubgraph H₂ h₂ ↔
      H₁.verts ⊆ H₂.verts ∧ H₁.edgeSet ⊆ H₂.edgeSet := by
  rw [ofSubgraph_le_ofSubgraph_iff]
  refine ⟨fun h ↦ ⟨h.1, SimpleGraph.Subgraph.edgeSet_mono h⟩,
    fun ⟨hv, he⟩ ↦ ⟨hv, fun u v huv ↦ ?_⟩⟩
  exact SimpleGraph.Subgraph.mem_edgeSet.mp (he (SimpleGraph.Subgraph.mem_edgeSet.mpr huv))

/-- If `l₁ ≤ l₂` and `l₂` is non-empty, then `l₁` is non-empty and has smaller tensor and $2$-chain
sets. -/
theorem subset_of_le_ne_empty {l₁ l₂ : NetworkChain Γ} (hle : l₁ ≤ l₂) (hl₂ : l₂ ≠ .empty) :
    l₁ ≠ .empty ∧ l₁.tensorSet ⊆ l₂.tensorSet ∧ l₁.twoChainSet ⊆ l₂.twoChainSet := by
  cases l₂ with
  | empty => exact absurd rfl hl₂
  | ofSubgraph H₂ h₂ =>
    cases l₁ with
    | empty =>
      simp only [empty_le_iff] at hle
      cases hle
    | ofSubgraph H₁ h₁ =>
      refine ⟨(by intro h; cases h), ?_⟩
      simpa using (ofSubgraph_le_ofSubgraph_iff_subset h₁ h₂).mp hle

/-- Within a $\delta$-class (`l₁.tensorSet = l₂.tensorSet`), `l₁ ≤ l₂` is equivalent to
$2$-chain set inclusion `l₁.twoChainSet ⊆ l₂.twoChainSet`. -/
theorem le_iff_twoChainSet_subset_of_tensorSet_eq {l₁ l₂ : NetworkChain Γ}
    (hδ : l₁.tensorSet = l₂.tensorSet) :
    l₁ ≤ l₂ ↔ l₁.twoChainSet ⊆ l₂.twoChainSet := by
  cases l₁ with
  | empty =>
    rw [tensorSet_empty, eq_comm, tensorSet_eq_empty_iff] at hδ
    subst hδ
    simp
  | ofSubgraph H₁ h₁ =>
    cases l₂ with
    | empty =>
      exfalso
      obtain ⟨t, ht⟩ := h₁.nonempty
      rw [tensorSet_ofSubgraph, tensorSet_empty] at hδ
      exact (hδ ▸ ht : t ∈ (∅ : Set T))
    | ofSubgraph H₂ h₂ =>
      simp only [tensorSet_ofSubgraph] at hδ
      rw [ofSubgraph_le_ofSubgraph_iff_subset h₁ h₂, twoChainSet_ofSubgraph,
        twoChainSet_ofSubgraph]
      exact ⟨And.right, fun he ↦ ⟨hδ.subset, he⟩⟩

/-- Order comparison between two `reduceSet` chains in terms of their $2$-chain sets. -/
theorem reduceSet_le_reduceSet_iff {S₁ S₂ : Set (Sym2 T)}
    (h₁ : S₁ ⊆ Γ.chainGraph.edgeSet) (h₂ : S₂ ⊆ Γ.chainGraph.edgeSet)
    (hc₁ : (Γ.subgraphOfTwoChains S₁ h₁).Connected)
    (hc₂ : (Γ.subgraphOfTwoChains S₂ h₂).Connected) :
    Γ.reduceSet S₁ h₁ hc₁ ≤ Γ.reduceSet S₂ h₂ hc₂ ↔ S₁ ⊆ S₂ := by
  change NetworkChain.ofSubgraph (Γ.subgraphOfTwoChains S₁ h₁) hc₁ ≤
    NetworkChain.ofSubgraph (Γ.subgraphOfTwoChains S₂ h₂) hc₂ ↔ S₁ ⊆ S₂
  rw [ofSubgraph_le_ofSubgraph_iff_subset, GeneralNetwork.subgraphOfTwoChains_verts,
    GeneralNetwork.subgraphOfTwoChains_verts, GeneralNetwork.subgraphOfTwoChains_edgeSet,
    GeneralNetwork.subgraphOfTwoChains_edgeSet]
  refine ⟨And.right, fun hS ↦ ⟨?_, hS⟩⟩
  rintro t ⟨e, he, ht⟩
  exact ⟨e, hS he, ht⟩

end NetworkChain

/-! ### Section 4B: Local Maximum and Minimum Elements in $\delta$-Classes -/

section LocalExtrema

variable {V : Type u} {T : Type v} (Γ : GeneralNetwork V T)

/-- A tensor chain `l` is a *local maximum element* of its $\delta$-class if `l' ≤ l` for every
chain `l'` sharing `l`'s tensor set. (Permits `.empty` to align Definition 4.2 with Propositions
4.3–4.4 in `main.tex`, lines 436–456; agrees with Definition 4.2 on all non-empty chains.) -/
@[expose] def IsLocalMax (l : NetworkChain Γ) : Prop :=
  ∀ l' : NetworkChain Γ, l'.tensorSet = l.tensorSet → l' ≤ l

/-- A tensor chain `l` is a *local minimum element* of its $\delta$-class if `l'` equals `l`
whenever `l'` shares `l`'s tensor set and `l' ≤ l`. (Permits `.empty` to align Definition 4.2
with Propositions 4.3–4.4 in `main.tex`, lines 436–456; agrees with Definition 4.2 on all
non-empty chains.) -/
@[expose] def IsLocalMin (l : NetworkChain Γ) : Prop :=
  ∀ l' : NetworkChain Γ, l'.tensorSet = l.tensorSet → l' ≤ l → l' = l

/-- Definitional expansion of `IsLocalMax`. -/
theorem isLocalMax_def (l : NetworkChain Γ) :
    IsLocalMax Γ l ↔ ∀ l' : NetworkChain Γ, l'.tensorSet = l.tensorSet → l' ≤ l :=
  Iff.rfl

/-- Definitional expansion of `IsLocalMin`. -/
theorem isLocalMin_def (l : NetworkChain Γ) :
    IsLocalMin Γ l ↔ ∀ l' : NetworkChain Γ, l'.tensorSet = l.tensorSet → l' ≤ l → l' = l :=
  Iff.rfl

variable {Γ}

@[simp]
theorem isLocalMax_empty : IsLocalMax Γ (.empty : NetworkChain Γ) :=
  fun _ _ ↦ NetworkChain.le_empty _

@[simp]
theorem isLocalMin_empty : IsLocalMin Γ (.empty : NetworkChain Γ) :=
  fun _ hl' _ ↦ NetworkChain.tensorSet_eq_empty_iff.mp hl'

/-- No non-empty chain lies in the $\delta$-class of `.empty`, so restricting `IsLocalMax` or
`IsLocalMin` to non-empty chains would leave `.empty`'s $\delta$-class with no local extrema,
contrary to Propositions 4.3–4.4 (`main.tex`, lines 440–456). -/
theorem not_exists_ne_empty_tensorSet_eq_empty :
    ¬ ∃ l : NetworkChain Γ, l.tensorSet = (NetworkChain.empty : NetworkChain Γ).tensorSet ∧
      l ≠ .empty := by
  rintro ⟨l, hl, hne⟩
  exact hne (NetworkChain.tensorSet_eq_empty_iff.mp hl)

end LocalExtrema

/-! ### Section 4C: Unique Local Maximum Element -/

namespace GeneralNetwork

variable {V : Type u} {T : Type v} (Γ : GeneralNetwork V T)

/-- The induced tensor chain $\oplus(P \mid S_P)$ on a subset `P : Set T` whose induced subgraph
in `Γ.chainGraph` is connected. -/
@[expose] def inducedChainOf {P : Set T}
    (hconn : ((⊤ : Γ.chainGraph.Subgraph).induce P).Connected) : NetworkChain Γ :=
  .ofSubgraph ((⊤ : Γ.chainGraph.Subgraph).induce P) hconn

@[simp]
theorem inducedChainOf_ne_empty {P : Set T}
    (hconn : ((⊤ : Γ.chainGraph.Subgraph).induce P).Connected) :
    Γ.inducedChainOf hconn ≠ .empty := by
  intro h
  cases h

@[simp]
theorem tensorSet_inducedChainOf {P : Set T}
    (hconn : ((⊤ : Γ.chainGraph.Subgraph).induce P).Connected) :
    (Γ.inducedChainOf hconn).tensorSet = P :=
  rfl

@[simp]
theorem twoChainSet_inducedChainOf {P : Set T}
    (hconn : ((⊤ : Γ.chainGraph.Subgraph).induce P).Connected) :
    (Γ.inducedChainOf hconn).twoChainSet =
      ((⊤ : Γ.chainGraph.Subgraph).induce P).edgeSet :=
  rfl

end GeneralNetwork

section LocalMaxProp

variable {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}

/-- The induced tensor chain `Γ.inducedChainOf hconn` is a local maximum element of its
$\delta$-class. -/
theorem isLocalMax_inducedChainOf {P : Set T}
    (hconn : ((⊤ : Γ.chainGraph.Subgraph).induce P).Connected) :
    IsLocalMax Γ (Γ.inducedChainOf hconn) := by
  intro l' hl'
  cases l' with
  | empty =>
    exfalso
    obtain ⟨t, ht⟩ := hconn.nonempty
    rw [NetworkChain.tensorSet_empty, GeneralNetwork.tensorSet_inducedChainOf] at hl'
    exact (hl' ▸ ht : t ∈ (∅ : Set T))
  | ofSubgraph H' h' =>
    have hverts : H'.verts = P := hl'
    change NetworkChain.ofSubgraph H' h' ≤
      NetworkChain.ofSubgraph ((⊤ : Γ.chainGraph.Subgraph).induce P) hconn
    rw [NetworkChain.ofSubgraph_le_ofSubgraph_iff, ← hverts]
    exact SimpleGraph.Subgraph.le_induce_top_verts

/-- A non-empty tensor chain `.ofSubgraph H hconn` is a local maximum of its $\delta$-class if and
only if `H` is the induced subgraph of `Γ.chainGraph` on `H.verts`. -/
theorem isLocalMax_ofSubgraph_iff {H : Γ.chainGraph.Subgraph} (hconn : H.Connected) :
    IsLocalMax Γ (.ofSubgraph H hconn) ↔ H = (⊤ : Γ.chainGraph.Subgraph).induce H.verts := by
  have hind : ((⊤ : Γ.chainGraph.Subgraph).induce H.verts).Connected :=
    hconn.mono SimpleGraph.Subgraph.le_induce_top_verts rfl
  constructor
  · intro hmax
    have hle : Γ.inducedChainOf hind ≤ .ofSubgraph H hconn :=
      hmax (Γ.inducedChainOf hind) rfl
    change NetworkChain.ofSubgraph ((⊤ : Γ.chainGraph.Subgraph).induce H.verts) hind ≤
      NetworkChain.ofSubgraph H hconn at hle
    rw [NetworkChain.ofSubgraph_le_ofSubgraph_iff] at hle
    exact le_antisymm SimpleGraph.Subgraph.le_induce_top_verts hle
  · intro heq
    have hchain : NetworkChain.ofSubgraph H hconn = Γ.inducedChainOf hind := by
      refine NetworkChain.ext ?_ ?_
      · simp
      · simp [← heq]
    rw [hchain]
    exact isLocalMax_inducedChainOf hind

/-- Every $\delta$-class of `NetworkChain Γ` contains a unique local maximum element. -/
theorem existsUnique_isLocalMax_in_deltaClass (l : NetworkChain Γ) :
    ∃! m : NetworkChain Γ, m.tensorSet = l.tensorSet ∧ IsLocalMax Γ m := by
  cases l with
  | empty =>
    refine ⟨.empty, ⟨rfl, isLocalMax_empty⟩, fun m ⟨hm, _⟩ ↦ ?_⟩
    exact NetworkChain.tensorSet_eq_empty_iff.mp hm
  | ofSubgraph H hconn =>
    have hind : ((⊤ : Γ.chainGraph.Subgraph).induce H.verts).Connected :=
      hconn.mono SimpleGraph.Subgraph.le_induce_top_verts rfl
    refine ⟨Γ.inducedChainOf hind, ⟨rfl, isLocalMax_inducedChainOf hind⟩,
      fun m ⟨hmset, hmmax⟩ ↦ ?_⟩
    exact le_antisymm (isLocalMax_inducedChainOf hind m hmset)
      (hmmax (Γ.inducedChainOf hind) hmset.symm)

end LocalMaxProp

/-! ### Section 4D: Spanning-Tree Characterization and Local Minimum Elements -/

section LocalMinProp

variable {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}

private def toSimpleGraphOn (H : Γ.chainGraph.Subgraph) (P : Set T) : SimpleGraph P where
  Adj u v := H.Adj u.1 v.1
  symm.symm _ _ h := h.symm
  loopless.irrefl _ h := H.loopless.irrefl _ h

private def toSimpleGraphOnIso (H : Γ.chainGraph.Subgraph) {P : Set T} (hP : H.verts = P) :
    toSimpleGraphOn H P ≃g H.coe where
  toFun u := ⟨u.1, hP ▸ u.2⟩
  invFun u := ⟨u.1, hP.symm ▸ u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private def subgraphOfLeInduce {P : Set T} {K : SimpleGraph P}
    (hK : K ≤ Γ.chainGraph.induce P) : Γ.chainGraph.Subgraph where
  verts := P
  Adj u v := ∃ hu : u ∈ P, ∃ hv : v ∈ P, K.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := fun ⟨_, _, h⟩ ↦ hK h
  edge_vert := fun ⟨hu, _, _⟩ ↦ hu
  symm.symm _ _ := fun ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩

private def subgraphOfLeInduceIso {P : Set T} {K : SimpleGraph P}
    (hK : K ≤ Γ.chainGraph.induce P) :
    (subgraphOfLeInduce hK).coe ≃g K where
  toFun u := u
  invFun u := u
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h ↦ ⟨_, _, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

private theorem subgraphOfLeInduce_connected {P : Set T} {K : SimpleGraph P}
    (hK : K ≤ Γ.chainGraph.induce P) (hc : K.Connected) :
    (subgraphOfLeInduce hK).Connected :=
  ⟨(subgraphOfLeInduceIso hK).symm.connected_iff.mp hc⟩

/-- **Spanning-Tree Characterization of Local Minima**: a non-empty tensor chain
`.ofSubgraph H hconn` is a local minimum element of its $\delta$-class if and only if `H.coe` is
a tree. -/
theorem isLocalMin_iff_isTree {H : Γ.chainGraph.Subgraph} (hconn : H.Connected) :
    IsLocalMin Γ (.ofSubgraph H hconn) ↔ H.coe.IsTree := by
  rw [SimpleGraph.isTree_iff_minimal_connected]
  constructor
  · intro hmin
    refine ⟨hconn.coe, fun K hKconn hKH u v huv ↦ ?_⟩
    have hKInd : K ≤ Γ.chainGraph.induce H.verts := fun a b hab ↦ H.adj_sub (hKH hab)
    let H' : Γ.chainGraph.Subgraph := subgraphOfLeInduce hKInd
    have h'conn : H'.Connected := subgraphOfLeInduce_connected hKInd hKconn
    have hle : NetworkChain.ofSubgraph H' h'conn ≤ .ofSubgraph H hconn := by
      rw [NetworkChain.ofSubgraph_le_ofSubgraph_iff]
      refine ⟨subset_rfl, fun a b ⟨ha, hb, hab⟩ ↦ hKH hab⟩
    have heq : NetworkChain.ofSubgraph H' h'conn = .ofSubgraph H hconn :=
      hmin (.ofSubgraph H' h'conn) rfl hle
    have hH'eq : H' = H := by
      ext a b
      · exact Set.ext_iff.mp (congrArg NetworkChain.tensorSet heq) a
      · have he := Set.ext_iff.mp (congrArg NetworkChain.twoChainSet heq) s(a, b)
        simpa [SimpleGraph.Subgraph.mem_edgeSet] using he
    have hadj : H'.Adj u.1 v.1 := by
      rw [hH'eq]
      exact huv
    exact hadj.2.2
  · intro hmin l' hl' hle
    cases l' with
    | empty =>
      obtain ⟨t, ht⟩ := hconn.nonempty
      rw [NetworkChain.tensorSet_empty, NetworkChain.tensorSet_ofSubgraph] at hl'
      exact False.elim (hl'.symm ▸ ht : t ∈ (∅ : Set T))
    | ofSubgraph H' h' =>
      have hv : H'.verts = H.verts := hl'
      have hsub : H' ≤ H := (NetworkChain.ofSubgraph_le_ofSubgraph_iff h' hconn).mp hle
      let K : SimpleGraph H.verts := toSimpleGraphOn H' H.verts
      have hKconn : K.Connected := (toSimpleGraphOnIso H' hv).symm.connected_iff.mp h'.coe
      have hKH : K ≤ H.coe := fun _ _ hab ↦ hsub.2 hab
      have hHK : H.coe ≤ K := hmin.2 hKconn hKH
      refine NetworkChain.ext hl' ?_
      ext e
      induction e using Sym2.ind with | h a b =>
      simp only [NetworkChain.twoChainSet_ofSubgraph, SimpleGraph.Subgraph.mem_edgeSet]
      refine ⟨fun hab ↦ hsub.2 hab, fun hab ↦ ?_⟩
      exact hHK hab.coe

/-- Every $\delta$-class of `NetworkChain Γ` contains at least one local minimum element. -/
theorem exists_isLocalMin_in_deltaClass (l : NetworkChain Γ) :
    ∃ m : NetworkChain Γ, m.tensorSet = l.tensorSet ∧ IsLocalMin Γ m := by
  cases l with
  | empty => exact ⟨.empty, rfl, isLocalMin_empty⟩
  | ofSubgraph H hconn =>
    obtain ⟨K, hKH, hKtree⟩ := hconn.coe.exists_isTree_le
    have hKInd : K ≤ Γ.chainGraph.induce H.verts := fun _ _ hab ↦ H.adj_sub (hKH hab)
    let H' : Γ.chainGraph.Subgraph := subgraphOfLeInduce hKInd
    have h'conn : H'.Connected := subgraphOfLeInduce_connected hKInd hKtree.connected
    refine ⟨.ofSubgraph H' h'conn, rfl, (isLocalMin_iff_isTree h'conn).mpr ?_⟩
    exact (subgraphOfLeInduceIso hKInd).symm.isTree_iff.mp hKtree

/-- Any finite non-empty local minimum tensor chain satisfies `|S| + 1 = |P|`. -/
theorem twoChainSet_ncard_add_one_of_isLocalMin {l : NetworkChain Γ} (hl : l ≠ .empty)
    (hfin : l.tensorSet.Finite) (hmin : IsLocalMin Γ l) :
    l.twoChainSet.ncard + 1 = l.tensorSet.ncard := by
  cases l with
  | empty => exact absurd rfl hl
  | ofSubgraph H hconn =>
    have htree : H.coe.IsTree := (isLocalMin_iff_isTree hconn).mp hmin
    have hfinSub : Finite H.verts := hfin.to_subtype
    have himg : Sym2.map (Subtype.val : H.verts → T) '' H.coe.edgeSet = H.edgeSet :=
      SimpleGraph.Subgraph.image_coe_edgeSet_coe H
    have hinj : Function.Injective (Sym2.map (Subtype.val : H.verts → T)) :=
      Sym2.map.injective Subtype.val_injective
    rw [NetworkChain.twoChainSet_ofSubgraph, ← himg, Set.ncard_image_of_injective _ hinj,
      htree.ncard_edgeSet_add_one, NetworkChain.tensorSet_ofSubgraph, Nat.card_coe_set_eq]

/-- Any $k$-chain that is a local minimum element has `k - 1` $2$-chains (`|S| + 1 = k`). -/
theorem twoChainSet_ncard_add_one_of_isKChain_of_isLocalMin {k : ℕ} {l : NetworkChain Γ}
    (hl : l.IsKChain k) (hmin : IsLocalMin Γ l) :
    l.twoChainSet.ncard + 1 = k := by
  rw [← hl.2.2]
  exact twoChainSet_ncard_add_one_of_isLocalMin hl.1 hl.finite_tensorSet hmin

end LocalMinProp

end Papers.arxiv_2203_06674
