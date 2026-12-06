module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

import Mathlib.Tactic.FinCases

/-!
# Tensor Representation of General Networks and Tensor Chains

Formalization of Section 1 and Section 2 (chain addition and $2$-chain reduction) of Yanhui Wang
and Dazhi Meng, *Quasi-semilattices on networks* (`arXiv:2203.06674v1`).

A general network $\Gamma$ is modeled by a vertex type $V$, a tensor (primitive) type $T$, and
covariant and contravariant index maps $\psi, \varphi : T \to \mathcal{P}(V)$ with
$\psi(t) \neq \emptyset$ for every tensor $t$. The index set of $t$ is
$I(t) = \psi(t) \cup \varphi(t)$, and two distinct tensors form a non-empty $2$-chain whenever
their index sets intersect (`GeneralNetwork.chainGraph`). Connected subnetworks of this chain
graph, together with the empty relation $\emptyset$, form the carrier `NetworkChain Γ` endowed
with tensor chain addition (`GeneralNetwork.chainAdd`).

## Main declarations

* `Papers.arxiv_2203_06674.GeneralNetwork`: general network structure (`cov`, `contra`,
  `cov_nonempty`) with `indexSet`, `ofSimpleGraph`, and `ofQuiver`.
* `Papers.arxiv_2203_06674.GeneralNetwork.chainGraph`: simple graph of non-empty $2$-chains,
  together with `ofSimpleGraph_chainGraph_adj` and `ofQuiver_chainGraph_adj`.
* `Papers.arxiv_2203_06674.NetworkChain`: connected subnetworks of `chainGraph` plus `.empty`,
  with `tensorSet`, `twoChainSet`, `tensorEncard`, `tensorCard`, `IsKChain`, `ofTensor`,
  `ofTwoChain`, `subgraphOfTwoChains`, and `reduceSet`.
* `Papers.arxiv_2203_06674.GeneralNetwork.chainAdd`: chain addition on `Option T` with all
  branch laws (`chainAdd_none_left`, `chainAdd_none_right`, `chainAdd_self`, `chainAdd_of_adj`,
  `chainAdd_of_not_adj`, `chainAdd_comm`).

## Source correspondence

* `main.tex` (`arXiv:2203.06674v1`):
  * Section 1 (lines 79–108): `GeneralNetwork`,
    `GeneralNetwork.indexSet`, `GeneralNetwork.ofSimpleGraph`, `GeneralNetwork.ofQuiver`.
  * Definition 2.1 (lines 113–124): `GeneralNetwork.chainAdd` and branch lemmas; categories of
    $2$-chains in correlation and first-order logic networks: `ofSimpleGraph_chainGraph_adj` and
    `ofQuiver_chainGraph_adj`.
  * Definition 2.2 (lines 216–239) and line 240: `subgraphOfTwoChains`, `reduceSet`,
    `eq_reduceSet_of_twoChainSet_nonempty`.
  * Definition 2.4 (lines 257–260) and $k$-chains: `NetworkChain`, `NetworkChain.IsKChain`,
    `connected_subgraphOfTwoChains_iff`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the quasi-semilattice
non-associativity condition formalized in `Papers.arxiv_2203_06674.QuasiSemilattice`.
-/

public section

namespace Papers.arxiv_2203_06674

universe u v

/-! ### Section 1: Tensor Representation of General Networks -/

/-- A general network over vertex type `V` and tensor (primitive) type `T`, specifying the
covariant index set `cov t` ($\psi(t) \neq \emptyset$) and contravariant index set `contra t`
($\varphi(t)$) for each tensor `t : T`. -/
@[ext]
structure GeneralNetwork (V : Type u) (T : Type v) where
  /-- Covariant index set $\psi(t) \subseteq V$ of a tensor `t`. -/
  cov : T → Set V
  /-- Contravariant index set $\varphi(t) \subseteq V$ of a tensor `t`. -/
  contra : T → Set V
  /-- Every tensor has a non-empty covariant index set. -/
  cov_nonempty : ∀ t : T, (cov t).Nonempty

namespace GeneralNetwork

variable {V : Type u} {T : Type v} (Γ : GeneralNetwork V T)

/-- The tensor index set $I(t) = \psi(t) \cup \varphi(t)$ of `t` in `Γ`. -/
@[expose] def indexSet (t : T) : Set V :=
  Γ.cov t ∪ Γ.contra t

/-- Definitional expansion of `GeneralNetwork.indexSet`. -/
theorem indexSet_def (t : T) : Γ.indexSet t = Γ.cov t ∪ Γ.contra t :=
  rfl

@[simp, grind =]
theorem mem_indexSet_iff (t : T) (x : V) :
    x ∈ Γ.indexSet t ↔ x ∈ Γ.cov t ∨ x ∈ Γ.contra t :=
  Iff.rfl

/-- Every tensor has a non-empty index set. -/
theorem indexSet_nonempty (t : T) : (Γ.indexSet t).Nonempty :=
  (Γ.cov_nonempty t).mono Set.subset_union_left

/-- A simple undirected graph `G` viewed as a correlation network whose tensors are the edges of
`G`, with each edge `e` assigned its two-element vertex set as covariant index set and empty
contravariant index set. -/
@[expose] def ofSimpleGraph (G : SimpleGraph V) : GeneralNetwork V G.edgeSet where
  cov e := (e.1 : Set V)
  contra _ := ∅
  cov_nonempty e := e.1.ind (fun a _ ↦ ⟨a, Sym2.mem_mk_left a _⟩)

@[simp]
theorem ofSimpleGraph_cov (G : SimpleGraph V) (e : G.edgeSet) :
    (ofSimpleGraph G).cov e = (e.1 : Set V) :=
  rfl

@[simp]
theorem ofSimpleGraph_contra (G : SimpleGraph V) (e : G.edgeSet) :
    (ofSimpleGraph G).contra e = ∅ :=
  rfl

@[simp]
theorem ofSimpleGraph_indexSet (G : SimpleGraph V) (e : G.edgeSet) :
    (ofSimpleGraph G).indexSet e = (e.1 : Set V) :=
  Set.union_empty _

/-- A quiver on vertex type `V` viewed as a first-order logic network whose tensors are directed
arrows `Σ u w : V, u ⟶ w`, with covariant index `{u}` (source) and contravariant index `{w}`
(target). -/
@[expose] def ofQuiver (V : Type u) [Quiver.{v} V] : GeneralNetwork V (Σ u w : V, u ⟶ w) where
  cov e := {e.1}
  contra e := {e.2.1}
  cov_nonempty e := Set.singleton_nonempty e.1

@[simp]
theorem ofQuiver_cov (V : Type u) [Quiver.{v} V] (e : Σ u w : V, u ⟶ w) :
    (ofQuiver V).cov e = {e.1} :=
  rfl

@[simp]
theorem ofQuiver_contra (V : Type u) [Quiver.{v} V] (e : Σ u w : V, u ⟶ w) :
    (ofQuiver V).contra e = {e.2.1} :=
  rfl

@[simp]
theorem ofQuiver_indexSet (V : Type u) [Quiver.{v} V] (e : Σ u w : V, u ⟶ w) :
    (ofQuiver V).indexSet e = {e.1, e.2.1} :=
  Set.singleton_union

/-! ### Section 2A: The 2-Chain Graph and Tensor Chains -/

/-- The simple graph on tensors of `Γ` whose edges are the non-empty $2$-chains: distinct tensors
`t₁ ≠ t₂` whose index sets intersect (`¬ Disjoint (Γ.indexSet t₁) (Γ.indexSet t₂)`). Its edge
set `Γ.chainGraph.edgeSet` is the set $T_{n2}$ of all non-empty $2$-chains. -/
@[expose] def chainGraph : SimpleGraph T where
  Adj t₁ t₂ := t₁ ≠ t₂ ∧ ¬ Disjoint (Γ.indexSet t₁) (Γ.indexSet t₂)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
theorem chainGraph_adj (t₁ t₂ : T) :
    Γ.chainGraph.Adj t₁ t₂ ↔ t₁ ≠ t₂ ∧ ¬ Disjoint (Γ.indexSet t₁) (Γ.indexSet t₂) :=
  Iff.rfl

/-- Two distinct tensors are adjacent in `chainGraph` if and only if their index sets share a
vertex. -/
theorem chainGraph_adj_iff_exists_mem (t₁ t₂ : T) :
    Γ.chainGraph.Adj t₁ t₂ ↔ t₁ ≠ t₂ ∧ ∃ x : V, x ∈ Γ.indexSet t₁ ∧ x ∈ Γ.indexSet t₂ := by
  simp only [chainGraph_adj, Set.not_disjoint_iff]

/-- In a simple correlation network `ofSimpleGraph G`, two distinct edges form a $2$-chain if and
only if they share a common vertex. -/
theorem ofSimpleGraph_chainGraph_adj (G : SimpleGraph V) (e₁ e₂ : G.edgeSet) :
    (ofSimpleGraph G).chainGraph.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ ∃ x : V, x ∈ e₁.1 ∧ x ∈ e₂.1 := by
  rw [chainGraph_adj_iff_exists_mem]
  simp

/-- In a first-order logic network `ofQuiver V`, two distinct arrows $T_{i_1}^{k_1}$ and
$T_{i_2}^{k_2}$ form a $2$-chain if and only if they share an index in one of the three
categories ($k_1 = i_2$ or $k_2 = i_1$, $i_1 = i_2$, or $k_1 = k_2$). -/
theorem ofQuiver_chainGraph_adj (V : Type u) [Quiver.{v} V] (e₁ e₂ : Σ a b : V, a ⟶ b) :
    (ofQuiver V).chainGraph.Adj e₁ e₂ ↔
      e₁ ≠ e₂ ∧ (e₁.1 = e₂.1 ∨ e₁.1 = e₂.2.1 ∨ e₁.2.1 = e₂.1 ∨ e₁.2.1 = e₂.2.1) := by
  rw [chainGraph_adj_iff_exists_mem]
  simp only [ofQuiver_indexSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hne, x, (hx₁ | hx₁), (hx₂ | hx₂)⟩
    · exact ⟨hne, Or.inl (hx₁.symm.trans hx₂)⟩
    · exact ⟨hne, Or.inr (Or.inl (hx₁.symm.trans hx₂))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inl (hx₁.symm.trans hx₂)))⟩
    · exact ⟨hne, Or.inr (Or.inr (Or.inr (hx₁.symm.trans hx₂)))⟩
  · rintro ⟨hne, h | h | h | h⟩
    · exact ⟨hne, e₁.1, Or.inl rfl, Or.inl h⟩
    · exact ⟨hne, e₁.1, Or.inl rfl, Or.inr h⟩
    · exact ⟨hne, e₁.2.1, Or.inr rfl, Or.inl h⟩
    · exact ⟨hne, e₁.2.1, Or.inr rfl, Or.inr h⟩

end GeneralNetwork

/-- A tensor chain of a general network `Γ`: either the empty relation `.empty` ($\emptyset$), or
a connected subgraph of `Γ.chainGraph` (representing a connected subnetwork $\oplus(P \mid S)$).
-/
inductive NetworkChain {V : Type u} {T : Type v} (Γ : GeneralNetwork V T) : Type v where
  /-- The empty tensor chain $\emptyset$. -/
  | empty : NetworkChain Γ
  /-- A non-empty connected subnetwork of `Γ.chainGraph`. -/
  | ofSubgraph (toSubgraph : Γ.chainGraph.Subgraph) (connected : toSubgraph.Connected) :
      NetworkChain Γ

namespace NetworkChain

variable {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}

/-- The set $P$ of tensors generating a tensor chain (`∅` for `.empty`). -/
@[expose] def tensorSet : NetworkChain Γ → Set T
  | .empty => ∅
  | .ofSubgraph H _ => H.verts

/-- The set $S$ of $2$-chains forming a tensor chain (`∅` for `.empty`). -/
@[expose] def twoChainSet : NetworkChain Γ → Set (Sym2 T)
  | .empty => ∅
  | .ofSubgraph H _ => H.edgeSet

@[simp]
theorem tensorSet_empty : (.empty : NetworkChain Γ).tensorSet = ∅ :=
  rfl

@[simp]
theorem tensorSet_ofSubgraph (H : Γ.chainGraph.Subgraph) (h : H.Connected) :
    (NetworkChain.ofSubgraph H h).tensorSet = H.verts :=
  rfl

@[simp]
theorem twoChainSet_empty : (.empty : NetworkChain Γ).twoChainSet = ∅ :=
  rfl

@[simp]
theorem twoChainSet_ofSubgraph (H : Γ.chainGraph.Subgraph) (h : H.Connected) :
    (NetworkChain.ofSubgraph H h).twoChainSet = H.edgeSet :=
  rfl

/-- Two tensor chains are equal if and only if they have the same tensor sets and $2$-chain sets. -/
@[ext]
theorem ext {x y : NetworkChain Γ} (hv : x.tensorSet = y.tensorSet)
    (he : x.twoChainSet = y.twoChainSet) : x = y := by
  cases x with
  | empty =>
    cases y with
    | empty => rfl
    | ofSubgraph H h =>
      exfalso
      obtain ⟨t, ht⟩ := h.nonempty
      rw [tensorSet_empty, tensorSet_ofSubgraph] at hv
      exact (hv ▸ ht : t ∈ (∅ : Set T))
  | ofSubgraph H₁ h₁ =>
    cases y with
    | empty =>
      exfalso
      obtain ⟨t, ht⟩ := h₁.nonempty
      rw [tensorSet_ofSubgraph, tensorSet_empty] at hv
      exact (hv.symm ▸ ht : t ∈ (∅ : Set T))
    | ofSubgraph H₂ h₂ =>
      simp only [tensorSet_ofSubgraph] at hv
      simp only [twoChainSet_ofSubgraph] at he
      congr 1
      ext u v
      · exact Set.ext_iff.mp hv u
      · simpa [SimpleGraph.Subgraph.mem_edgeSet] using Set.ext_iff.mp he s(u, v)

/-- A tensor chain is non-empty if and only if its tensor set is non-empty. -/
theorem tensorSet_nonempty_iff {x : NetworkChain Γ} : x.tensorSet.Nonempty ↔ x ≠ .empty := by
  cases x with
  | empty => simp
  | ofSubgraph H h => simpa using h.nonempty

/-- A tensor chain is `.empty` if and only if its tensor set is empty. -/
theorem tensorSet_eq_empty_iff {x : NetworkChain Γ} : x.tensorSet = ∅ ↔ x = .empty := by
  rw [← Set.not_nonempty_iff_eq_empty, tensorSet_nonempty_iff, not_not]

/-- Every $2$-chain in `x.twoChainSet` belongs to `Γ.chainGraph.edgeSet`. -/
theorem twoChainSet_subset_edgeSet (x : NetworkChain Γ) :
    x.twoChainSet ⊆ Γ.chainGraph.edgeSet := by
  cases x with
  | empty => exact Set.empty_subset _
  | ofSubgraph H _ => exact H.edgeSet_subset

/-- Any tensor belonging to a $2$-chain of `x` belongs to `x.tensorSet`. -/
theorem mem_tensorSet_of_mem_twoChainSet {x : NetworkChain Γ} {e : Sym2 T} {t : T}
    (he : e ∈ x.twoChainSet) (ht : t ∈ e) : t ∈ x.tensorSet := by
  cases x with
  | empty => simp at he
  | ofSubgraph H _ => exact H.mem_verts_of_mem_edge he ht

/-- Extended cardinality (`ℕ∞`) of the generating tensor set of a tensor chain. -/
@[expose] noncomputable def tensorEncard (l : NetworkChain Γ) : ℕ∞ :=
  l.tensorSet.encard

/-- Definitional expansion of `NetworkChain.tensorEncard`. -/
theorem tensorEncard_def (l : NetworkChain Γ) : l.tensorEncard = l.tensorSet.encard :=
  rfl

@[simp]
theorem tensorEncard_empty : (.empty : NetworkChain Γ).tensorEncard = 0 := by
  simp [tensorEncard]

@[simp]
theorem tensorEncard_eq_zero_iff {l : NetworkChain Γ} : l.tensorEncard = 0 ↔ l = .empty := by
  rw [tensorEncard_def, Set.encard_eq_zero, tensorSet_eq_empty_iff]

/-- The number of tensors generating a tensor chain (`l.tensorSet.ncard`, returning `0` when
infinite unless `[Finite T]` or `l.tensorSet.Finite` holds; use `tensorEncard` in general). -/
@[expose] noncomputable def tensorCard (l : NetworkChain Γ) : ℕ :=
  l.tensorSet.ncard

/-- Definitional expansion of `NetworkChain.tensorCard`. -/
theorem tensorCard_def (l : NetworkChain Γ) : l.tensorCard = l.tensorSet.ncard :=
  rfl

@[simp]
theorem tensorCard_empty : (.empty : NetworkChain Γ).tensorCard = 0 := by
  simp [tensorCard]

@[simp]
theorem cast_tensorCard [Finite T] (l : NetworkChain Γ) :
    (l.tensorCard : ℕ∞) = l.tensorEncard :=
  (Set.toFinite l.tensorSet).cast_ncard_eq

/-- A tensor chain `l` is a $k$-chain if it is non-empty, has a finite generating tensor set, and
is generated by $k$ tensors. -/
@[expose] def IsKChain (k : ℕ) (l : NetworkChain Γ) : Prop :=
  l ≠ .empty ∧ l.tensorSet.Finite ∧ l.tensorSet.ncard = k

/-- Unfolding characterization of `NetworkChain.IsKChain`. -/
@[simp, grind =]
theorem isKChain_iff (k : ℕ) (l : NetworkChain Γ) :
    l.IsKChain k ↔ l ≠ .empty ∧ l.tensorSet.Finite ∧ l.tensorSet.ncard = k :=
  Iff.rfl

/-- Characterization of `NetworkChain.IsKChain` via `tensorEncard`. -/
theorem isKChain_iff_tensorEncard (k : ℕ) (l : NetworkChain Γ) :
    l.IsKChain k ↔ l ≠ .empty ∧ l.tensorEncard = k := by
  rw [isKChain_iff, tensorEncard_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hf, hk⟩ ↦ hk ▸ hf.cast_ncard_eq.symm, fun h ↦ ?_⟩
  have hf : l.tensorSet.Finite := Set.encard_lt_top_iff.mp (h ▸ WithTop.coe_lt_top k)
  exact ⟨hf, ENat.natCast_inj.mp (hf.cast_ncard_eq.trans h)⟩

/-- Characterization of `NetworkChain.IsKChain` on `[Finite T]` via `tensorCard`. -/
theorem isKChain_iff_tensorCard [Finite T] (k : ℕ) (l : NetworkChain Γ) :
    l.IsKChain k ↔ l ≠ .empty ∧ l.tensorCard = k := by
  rw [isKChain_iff, tensorCard_def]
  exact and_congr_right fun _ ↦ ⟨And.right, fun hk ↦ ⟨Set.toFinite _, hk⟩⟩

/-- Every $k$-chain has a finite generating tensor set. -/
theorem IsKChain.finite_tensorSet {k : ℕ} {l : NetworkChain Γ} (hl : l.IsKChain k) :
    l.tensorSet.Finite :=
  hl.2.1

/-- Every $k$-chain has `0 < k` (since non-empty finite sets have positive cardinality). -/
theorem IsKChain.pos {k : ℕ} {l : NetworkChain Γ} (hl : l.IsKChain k) : 0 < k := by
  rw [← hl.2.2, Set.ncard_pos hl.2.1]
  exact tensorSet_nonempty_iff.mpr hl.1

/-- The $1$-chain $l_{ii} = \oplus(t, t)$ generated by a single tensor `t`. -/
@[expose] def ofTensor (t : T) : NetworkChain Γ :=
  .ofSubgraph (Γ.chainGraph.singletonSubgraph t) SimpleGraph.Subgraph.singletonSubgraph_connected

@[simp]
theorem ofTensor_ne_empty (t : T) : (ofTensor t : NetworkChain Γ) ≠ .empty := by
  intro h
  cases h

@[simp]
theorem tensorSet_ofTensor (t : T) : (ofTensor t : NetworkChain Γ).tensorSet = {t} :=
  rfl

@[simp]
theorem twoChainSet_ofTensor (t : T) : (ofTensor t : NetworkChain Γ).twoChainSet = ∅ := by
  simp [ofTensor]

@[simp]
theorem tensorEncard_ofTensor (t : T) : (ofTensor t : NetworkChain Γ).tensorEncard = 1 := by
  simp [tensorEncard]

@[simp]
theorem tensorCard_ofTensor (t : T) : (ofTensor t : NetworkChain Γ).tensorCard = 1 := by
  simp [tensorCard]

/-- Every single-tensor chain `ofTensor t` is a $1$-chain. -/
theorem isKChain_one_ofTensor (t : T) : (ofTensor t : NetworkChain Γ).IsKChain 1 :=
  ⟨ofTensor_ne_empty t, Set.finite_singleton t, Set.ncard_singleton t⟩

@[simp]
theorem ofTensor_inj {t₁ t₂ : T} :
    (ofTensor t₁ : NetworkChain Γ) = ofTensor t₂ ↔ t₁ = t₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hv := congrArg tensorSet h
  simpa using hv

/-- The $2$-chain $\oplus(t_1, t_2)$ formed by two adjacent tensors in `Γ.chainGraph`. -/
@[expose] def ofTwoChain {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) : NetworkChain Γ :=
  .ofSubgraph (Γ.chainGraph.subgraphOfAdj h) (SimpleGraph.Subgraph.subgraphOfAdj_connected h)

@[simp]
theorem ofTwoChain_ne_empty {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    ofTwoChain h ≠ .empty := by
  intro heq
  cases heq

@[simp]
theorem tensorSet_ofTwoChain {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    (ofTwoChain h).tensorSet = {t₁, t₂} :=
  rfl

@[simp]
theorem twoChainSet_ofTwoChain {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    (ofTwoChain h).twoChainSet = {s(t₁, t₂)} := by
  simp [ofTwoChain]

@[simp]
theorem tensorEncard_ofTwoChain {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    (ofTwoChain h).tensorEncard = 2 := by
  simp [tensorEncard, Set.encard_pair h.ne]

@[simp]
theorem tensorCard_ofTwoChain {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    (ofTwoChain h).tensorCard = 2 := by
  simp [tensorCard, Set.ncard_pair h.ne]

/-- Every $2$-chain `ofTwoChain h` is a $2$-chain in the sense of `IsKChain 2`. -/
theorem isKChain_two_ofTwoChain {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    (ofTwoChain h).IsKChain 2 :=
  ⟨ofTwoChain_ne_empty h, (Set.finite_singleton t₂).insert t₁, Set.ncard_pair h.ne⟩

/-- Symmetry of $2$-chains: $\oplus(t_1, t_2) = \oplus(t_2, t_1)$. -/
theorem ofTwoChain_symm {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    ofTwoChain h = ofTwoChain h.symm := by
  ext <;> simp [Set.pair_comm, Sym2.eq_swap]

/-- Two `ofTwoChain` chains are equal if and only if their unordered tensor pairs coincide. -/
theorem ofTwoChain_eq_iff {t₁ t₂ t₃ t₄ : T} (h₁ : Γ.chainGraph.Adj t₁ t₂)
    (h₂ : Γ.chainGraph.Adj t₃ t₄) :
    ofTwoChain h₁ = ofTwoChain h₂ ↔ s(t₁, t₂) = s(t₃, t₄) := by
  constructor
  · intro h
    have he := congrArg twoChainSet h
    simpa using he
  · intro h
    have hpair : ({t₁, t₂} : Set T) = {t₃, t₄} := by
      simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact Set.pair_comm _ _
    refine NetworkChain.ext ?_ ?_
    · rw [tensorSet_ofTwoChain, tensorSet_ofTwoChain, hpair]
    · simp [h]

end NetworkChain

namespace GeneralNetwork

variable {V : Type u} {T : Type v} (Γ : GeneralNetwork V T)

/-- The subnetwork $\oplus(P \mid S)$ of `Γ.chainGraph` determined by a subset
$S \subseteq T_{n2}$ of $2$-chains, with vertex set $P = \{t \mid \exists e \in S,\, t \in e\}$
and adjacency $u \sim v \iff s(u, v) \in S$. -/
@[expose] def subgraphOfTwoChains (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet) :
    Γ.chainGraph.Subgraph where
  verts := {t | ∃ e ∈ S, t ∈ e}
  Adj u v := s(u, v) ∈ S
  adj_sub h := Γ.chainGraph.mem_edgeSet.mp (hS h)
  edge_vert h := ⟨s(_, _), h, Sym2.mem_mk_left _ _⟩
  symm.symm _ _ h := by rwa [Sym2.eq_swap]

@[simp]
theorem subgraphOfTwoChains_verts (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet) :
    (Γ.subgraphOfTwoChains S hS).verts = {t | ∃ e ∈ S, t ∈ e} :=
  rfl

@[simp]
theorem subgraphOfTwoChains_adj (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet) (u v : T) :
    (Γ.subgraphOfTwoChains S hS).Adj u v ↔ s(u, v) ∈ S :=
  Iff.rfl

@[simp]
theorem subgraphOfTwoChains_edgeSet (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet) :
    (Γ.subgraphOfTwoChains S hS).edgeSet = S := by
  ext e
  induction e using Sym2.ind
  simp

/-- A subnetwork $\oplus(P \mid S)$ is connected if and only if $S$ is non-empty and any two
tensors in $P$ are joined by a walk whose consecutive edges all lie in $S$. -/
theorem connected_subgraphOfTwoChains_iff (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet) :
    (Γ.subgraphOfTwoChains S hS).Connected ↔
      S.Nonempty ∧
        ∀ u v, (∃ e ∈ S, u ∈ e) → (∃ e ∈ S, v ∈ e) →
          ∃ p : Γ.chainGraph.Walk u v, ∀ e ∈ p.edges, e ∈ S := by
  rw [SimpleGraph.Subgraph.connected_iff,
    SimpleGraph.Subgraph.preconnected_iff_forall_exists_walk_subgraph]
  constructor
  · rintro ⟨hpre, ⟨t, e, he, _⟩⟩
    refine ⟨⟨e, he⟩, fun u v hu hv ↦ ?_⟩
    obtain ⟨p, hp⟩ := hpre hu hv
    refine ⟨p, fun e' he' ↦ ?_⟩
    have hmem : e' ∈ p.toSubgraph.edgeSet := p.mem_edges_toSubgraph.mpr he'
    have hsub := SimpleGraph.Subgraph.edgeSet_mono hp hmem
    simpa using hsub
  · rintro ⟨⟨e, he⟩, hwalk⟩
    refine ⟨fun {u v} hu hv ↦ ?_, ?_⟩
    · obtain ⟨p, hp⟩ := hwalk u v hu hv
      refine ⟨p, ?_⟩
      cases p with
      | nil => simpa using hu
      | cons hadj p' =>
        rw [SimpleGraph.Walk.toSubgraph_le_iff (SimpleGraph.Walk.not_nil_cons)]
        intro e' he'
        simpa using hp e' he'
    · induction e using Sym2.ind with | h a b =>
      exact ⟨a, s(a, b), he, Sym2.mem_mk_left a b⟩

/-- The tensor chain $\mathring{\cup} S = \oplus(P \mid S)$ obtained by reducing a connected
set $S \subseteq T_{n2}$ of $2$-chains. -/
@[expose] def reduceSet (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet)
    (hconn : (Γ.subgraphOfTwoChains S hS).Connected) : NetworkChain Γ :=
  .ofSubgraph (Γ.subgraphOfTwoChains S hS) hconn

@[simp]
theorem reduceSet_ne_empty (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet)
    (hconn : (Γ.subgraphOfTwoChains S hS).Connected) :
    Γ.reduceSet S hS hconn ≠ .empty := by
  intro h
  cases h

@[simp]
theorem tensorSet_reduceSet (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet)
    (hconn : (Γ.subgraphOfTwoChains S hS).Connected) :
    (Γ.reduceSet S hS hconn).tensorSet = {t | ∃ e ∈ S, t ∈ e} :=
  rfl

@[simp]
theorem twoChainSet_reduceSet (S : Set (Sym2 T)) (hS : S ⊆ Γ.chainGraph.edgeSet)
    (hconn : (Γ.subgraphOfTwoChains S hS).Connected) :
    (Γ.reduceSet S hS hconn).twoChainSet = S := by
  simp [reduceSet]

/-- Every $2$-chain `ofTwoChain h` equals `reduceSet {s(t₁, t₂)}`. -/
theorem ofTwoChain_eq_reduceSet {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂)
    (hS : ({s(t₁, t₂)} : Set (Sym2 T)) ⊆ Γ.chainGraph.edgeSet :=
      Set.singleton_subset_iff.mpr (Γ.chainGraph.mem_edgeSet.mpr h))
    (hconn : (Γ.subgraphOfTwoChains {s(t₁, t₂)} hS).Connected := by
      have heq : Γ.subgraphOfTwoChains {s(t₁, t₂)} hS = Γ.chainGraph.subgraphOfAdj h := by
        ext u v
        · simp
        · simp [eq_comm]
      rw [heq]
      exact SimpleGraph.Subgraph.subgraphOfAdj_connected h) :
    NetworkChain.ofTwoChain h = Γ.reduceSet {s(t₁, t₂)} hS hconn := by
  refine NetworkChain.ext ?_ ?_
  · ext x
    simp
  · simp

/-- The union of two connected $2$-chain subnetworks whose vertex sets intersect is connected. -/
theorem connected_subgraphOfTwoChains_union {S₁ S₂ : Set (Sym2 T)}
    (h₁ : S₁ ⊆ Γ.chainGraph.edgeSet) (h₂ : S₂ ⊆ Γ.chainGraph.edgeSet)
    (hc₁ : (Γ.subgraphOfTwoChains S₁ h₁).Connected)
    (hc₂ : (Γ.subgraphOfTwoChains S₂ h₂).Connected)
    (hinter : ((Γ.subgraphOfTwoChains S₁ h₁).verts ∩
      (Γ.subgraphOfTwoChains S₂ h₂).verts).Nonempty) :
    (Γ.subgraphOfTwoChains (S₁ ∪ S₂) (Set.union_subset h₁ h₂)).Connected := by
  have heq :
      Γ.subgraphOfTwoChains (S₁ ∪ S₂) (Set.union_subset h₁ h₂) =
        Γ.subgraphOfTwoChains S₁ h₁ ⊔ Γ.subgraphOfTwoChains S₂ h₂ := by
    ext u v
    · simp [exists_or, or_and_right]
    · simp
  rw [heq]
  exact SimpleGraph.Subgraph.connected_sup hc₁.preconnected hc₂.preconnected hinter

/-- Any tensor chain `l` with a non-empty $2$-chain set has `Γ.subgraphOfTwoChains l.twoChainSet`
connected and coincides with `Γ.reduceSet l.twoChainSet` ($\oplus(P \mid S) = \mathring{\cup} S$).
-/
theorem eq_reduceSet_of_twoChainSet_nonempty {l : NetworkChain Γ} (hne : l.twoChainSet.Nonempty)
    (hS : l.twoChainSet ⊆ Γ.chainGraph.edgeSet := l.twoChainSet_subset_edgeSet)
    (hconn : (Γ.subgraphOfTwoChains l.twoChainSet hS).Connected := by
      cases l with
      | empty => simp at hne
      | ofSubgraph H hc =>
        have heq : Γ.subgraphOfTwoChains H.edgeSet hS = H := by
          ext u v
          · simp only [subgraphOfTwoChains_verts, Set.mem_ofPred_eq,
              SimpleGraph.Subgraph.mem_edgeSet]
            refine ⟨fun ⟨e, he, hu⟩ ↦ ?_, fun hu ↦ ?_⟩
            · induction e using Sym2.ind with | h a b =>
              simp only [Sym2.mem_iff] at hu
              rcases hu with rfl | rfl <;> [exact H.edge_vert he; exact H.edge_vert he.symm]
            · obtain ⟨e, he⟩ := hne
              induction e using Sym2.ind with | h a b =>
              have ha : a ∈ H.verts := H.edge_vert he
              obtain ⟨p⟩ := hc ⟨u, hu⟩ ⟨a, ha⟩
              cases p with
              | nil => exact ⟨s(u, b), he, Sym2.mem_mk_left u b⟩
              | @cons _ w _ hadj _ => exact ⟨s(u, w), hadj, Sym2.mem_mk_left u w⟩
          · simp [SimpleGraph.Subgraph.mem_edgeSet]
        rw [heq]
        exact hc) :
    l = Γ.reduceSet l.twoChainSet hS hconn := by
  cases l with
  | empty => simp at hne
  | ofSubgraph H hc =>
    refine NetworkChain.ext ?_ (by simp)
    ext u
    simp only [NetworkChain.tensorSet_ofSubgraph, tensorSet_reduceSet,
      NetworkChain.twoChainSet_ofSubgraph, Set.mem_ofPred_eq]
    refine ⟨fun hu ↦ ?_, fun ⟨e, he, hu⟩ ↦ ?_⟩
    · obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | h a b =>
      have ha : a ∈ H.verts := H.edge_vert he
      obtain ⟨p⟩ := hc ⟨u, hu⟩ ⟨a, ha⟩
      cases p with
      | nil => exact ⟨s(u, b), he, Sym2.mem_mk_left u b⟩
      | @cons _ w _ hadj _ => exact ⟨s(u, w), hadj, Sym2.mem_mk_left u w⟩
    · induction e using Sym2.ind with | h a b =>
      simp only [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl <;> [exact H.edge_vert he; exact H.edge_vert he.symm]

/-! ### Section 2B: Chain Addition of Tensors -/

/-- Chain addition $\oplus$ on `Option T` (`none` represents $\emptyset$, `some t` represents
tensor `t`), combining two distinct tensors along common indices into a $2$-chain, returning `t`
when equal, and returning `.empty` otherwise. -/
@[expose] noncomputable def chainAdd : Option T → Option T → NetworkChain Γ
  | none, _ => .empty
  | _, none => .empty
  | some t₁, some t₂ => by
    classical
    exact if t₁ = t₂ then .ofTensor t₁
    else if h : Γ.chainGraph.Adj t₁ t₂ then .ofTwoChain h
    else .empty

/-- Definitional expansion of `GeneralNetwork.chainAdd` on `some t₁` and `some t₂`. -/
theorem chainAdd_def (t₁ t₂ : T) :
    Γ.chainAdd (some t₁) (some t₂) =
      @ite (NetworkChain Γ) (t₁ = t₂) (Classical.propDecidable _) (.ofTensor t₁)
        (@dite (NetworkChain Γ) (Γ.chainGraph.Adj t₁ t₂) (Classical.propDecidable _)
          (fun h ↦ .ofTwoChain h) (fun _ ↦ .empty)) :=
  rfl

/-- Chain addition with $\emptyset$ on the left returns $\emptyset$. -/
@[simp]
theorem chainAdd_none_left (x : Option T) : Γ.chainAdd none x = .empty :=
  rfl

/-- Chain addition with $\emptyset$ on the right returns $\emptyset$. -/
@[simp]
theorem chainAdd_none_right (x : Option T) : Γ.chainAdd x none = .empty := by
  cases x <;> rfl

/-- Chain addition of a tensor with itself yields the $1$-chain `ofTensor t`. -/
@[simp]
theorem chainAdd_self (t : T) : Γ.chainAdd (some t) (some t) = .ofTensor t := by
  classical
  simp [chainAdd]

/-- Chain addition of two adjacent tensors yields the $2$-chain `NetworkChain.ofTwoChain h`. -/
theorem chainAdd_of_adj {t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂) :
    Γ.chainAdd (some t₁) (some t₂) = .ofTwoChain h := by
  classical
  dsimp [chainAdd]
  split_ifs with heq
  · exact absurd heq h.ne
  · rfl

/-- Chain addition of two distinct non-adjacent tensors yields `.empty`. -/
theorem chainAdd_of_not_adj {t₁ t₂ : T} (hne : t₁ ≠ t₂) (h : ¬ Γ.chainGraph.Adj t₁ t₂) :
    Γ.chainAdd (some t₁) (some t₂) = .empty := by
  classical
  dsimp [chainAdd]
  split_ifs with heq
  · exact absurd heq hne
  · rfl

/-- Chain addition of two distinct tensors with disjoint index sets yields `.empty`. -/
theorem chainAdd_of_disjoint {t₁ t₂ : T} (hne : t₁ ≠ t₂)
    (hd : Disjoint (Γ.indexSet t₁) (Γ.indexSet t₂)) :
    Γ.chainAdd (some t₁) (some t₂) = .empty :=
  Γ.chainAdd_of_not_adj hne (fun hadj ↦ hadj.2 hd)

/-- Chain addition is commutative: $x \oplus y = y \oplus x$. -/
theorem chainAdd_comm (x y : Option T) : Γ.chainAdd x y = Γ.chainAdd y x := by
  cases x with
  | none => simp
  | some t₁ =>
    cases y with
    | none => simp
    | some t₂ =>
      by_cases hteq : t₁ = t₂
      · subst hteq; simp
      · by_cases hadj : Γ.chainGraph.Adj t₁ t₂
        · rw [Γ.chainAdd_of_adj hadj, Γ.chainAdd_of_adj hadj.symm,
            NetworkChain.ofTwoChain_symm hadj]
        · have hadj' : ¬ Γ.chainGraph.Adj t₂ t₁ := fun h ↦ hadj h.symm
          rw [Γ.chainAdd_of_not_adj hteq hadj, Γ.chainAdd_of_not_adj (Ne.symm hteq) hadj']

end GeneralNetwork

end Papers.arxiv_2203_06674
