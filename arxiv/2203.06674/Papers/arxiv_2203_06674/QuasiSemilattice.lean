module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yanhui Wang and Dazhi Meng, "Quasi-semilattices on networks", arXiv:2203.06674 (v1),
https://arxiv.org/abs/2203.06674. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2203_06674.Network

import Mathlib.Tactic.FinCases

/-!
# Reducing Operation and Network Quasi-Semilattices

Formalization of the reducing operation $\mathring{\cup}$, the four-tensor star chain example,
and the network quasi-semilattice theorem of Section 2 of
Yanhui Wang and Dazhi Meng, *Quasi-semilattices on networks* (`arXiv:2203.06674v1`).

## Main declarations

* `Papers.arxiv_2203_06674.NetworkChain.instMulNetworkChain`: reducing operation on
  `NetworkChain Γ`, together with characterization lemmas for $1$-chains, $2$-chains, and general
  connected subnetworks (`GeneralNetwork.reduceSet_mul_reduceSet`).
* `Papers.arxiv_2203_06674.starNetwork`, `Papers.arxiv_2203_06674.starChain`,
  `Papers.arxiv_2203_06674.starChain_isKChain`,
  `Papers.arxiv_2203_06674.starSubgraph_not_path`: four-tensor star chain showing a tensor
  chain need not be a path.
* `Papers.arxiv_2203_06674.IsCommIdempMagma`,
  `Papers.arxiv_2203_06674.IsQuasiSemilattice`,
  `Papers.arxiv_2203_06674.threeElemQuasiSemilattice`,
  `Papers.arxiv_2203_06674.instIsCommIdempMagmaNetworkChain`,
  `Papers.arxiv_2203_06674.isQuasiSemilattice_of_exists_adj`,
  `Papers.arxiv_2203_06674.isQuasiSemilattice_iff_exists_adj`: commutative idempotent magmas
  and strict quasi-semilattices.
* `Papers.arxiv_2203_06674.mul_assoc_of_no_adj`,
  `Papers.arxiv_2203_06674.singleEdgeNetwork`,
  `Papers.arxiv_2203_06674.twoDisjointEdgesNetwork`,
  `Papers.arxiv_2203_06674.not_isQuasiSemilattice_singleEdgeNetwork`,
  `Papers.arxiv_2203_06674.not_isQuasiSemilattice_twoDisjointEdgesNetwork`,
  `Papers.arxiv_2203_06674.not_isQuasiSemilattice_ofSimpleGraph_top_fin2`: sharpness of the
  non-associativity condition and finite non-empty counterexamples when no $2$-chain exists.

## Source correspondence

* `main.tex` (`arXiv:2203.06674v1`):
  * Definition 2.2 and line 240: `ofTensor_mul_ofTensor`,
    `ofTensor_mul_ofTwoChain`, `ofTwoChain_mul_ofTwoChain`,
    `GeneralNetwork.reduceSet_mul_reduceSet`.
  * Example 2.3: `starNetwork`, `starTwoChainSet`, `starChain`, `starChain_isKChain`,
    `starSubgraph_degree_one`, `starSubgraph_not_path`.
  * Definition 2.5: `instMulNetworkChain` and reducing lemmas.
  * Section 2, three-element table (lines 281–287), and Theorem 2.6 (lines 291–298):
    `IsCommIdempMagma`, `IsQuasiSemilattice`, `threeElemQuasiSemilattice`,
    `instIsCommIdempMagmaNetworkChain`, `isQuasiSemilattice_of_exists_adj`.

## Formalization Notes

* In `main.tex` (`arXiv:2203.06674v1`, Section 2, Theorem 2.6, line 291), the
  theorem asserts that $\mathcal{L}(\Gamma)$ forms a quasi-semilattice—explicitly defined at line
  278 to be idempotent, commutative, and *non-associative*—for *any* general network $\Gamma$.
  However, the proof assumes the existence of three non-empty chains $l_1, l_2, l_3$ with
  $P_1 \cap P_2 \neq \emptyset$, $P_1 \cap P_3 \neq \emptyset$, and $P_2 \cap P_3 = \emptyset$,
  which fails whenever $\Gamma$ has no non-empty $2$-chains. In fact, `NetworkChain Γ` is a
  quasi-semilattice if and only if `∃ t₁ t₂ : T, Γ.chainGraph.Adj t₁ t₂`
  (`isQuasiSemilattice_iff_exists_adj`). When no $2$-chain exists, reducing is associative
  (`mul_assoc_of_no_adj`), as witnessed by the finite non-empty general networks
  `singleEdgeNetwork` (`Fin 2`, `Fin 1`) and `twoDisjointEdgesNetwork` (`Fin 4`, `Fin 2`).
-/

public section

namespace Papers.arxiv_2203_06674

universe u v

/-! ### Section 2C: Reducing Operation on Tensor Chains -/

namespace NetworkChain

variable {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}

/-- The reducing binary operation $\mathring{\cup}$ on `NetworkChain Γ`, taking the union of two
non-empty connected subgraphs when they share at least one tensor and `.empty` otherwise. -/
noncomputable instance instMulNetworkChain (Γ : GeneralNetwork V T) : Mul (NetworkChain Γ) where
  mul x y :=
    match x, y with
    | .empty, _ => .empty
    | _, .empty => .empty
    | .ofSubgraph H₁ h₁, .ofSubgraph H₂ h₂ => by
      classical
      exact if h : (H₁ ⊓ H₂).verts.Nonempty then
        .ofSubgraph (H₁ ⊔ H₂)
          (SimpleGraph.Subgraph.connected_sup h₁.preconnected h₂.preconnected h)
      else
        .empty

@[simp]
theorem empty_mul (x : NetworkChain Γ) : (.empty : NetworkChain Γ) * x = .empty :=
  rfl

@[simp]
theorem mul_empty (x : NetworkChain Γ) : x * (.empty : NetworkChain Γ) = .empty := by
  cases x <;> rfl

/-- Reducing two non-empty subgraphs whose vertex sets intersect yields their subgraph union. -/
theorem mul_ofSubgraph_ofSubgraph_of_nonempty {H₁ H₂ : Γ.chainGraph.Subgraph}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected) (hne : (H₁.verts ∩ H₂.verts).Nonempty) :
    NetworkChain.ofSubgraph H₁ h₁ * NetworkChain.ofSubgraph H₂ h₂ =
      NetworkChain.ofSubgraph (H₁ ⊔ H₂)
        (SimpleGraph.Subgraph.connected_sup h₁.preconnected h₂.preconnected hne) := by
  classical
  change (if h : (H₁ ⊓ H₂).verts.Nonempty then
    NetworkChain.ofSubgraph (H₁ ⊔ H₂)
      (SimpleGraph.Subgraph.connected_sup h₁.preconnected h₂.preconnected h)
    else NetworkChain.empty) = _
  split_ifs with h
  · rfl
  · exact absurd hne h

/-- Reducing two non-empty subgraphs with disjoint vertex sets yields `.empty`. -/
theorem mul_ofSubgraph_ofSubgraph_of_disjoint {H₁ H₂ : Γ.chainGraph.Subgraph}
    (h₁ : H₁.Connected) (h₂ : H₂.Connected) (hd : Disjoint H₁.verts H₂.verts) :
    NetworkChain.ofSubgraph H₁ h₁ * NetworkChain.ofSubgraph H₂ h₂ = .empty := by
  classical
  change (if h : (H₁ ⊓ H₂).verts.Nonempty then
    NetworkChain.ofSubgraph (H₁ ⊔ H₂)
      (SimpleGraph.Subgraph.connected_sup h₁.preconnected h₂.preconnected h)
    else NetworkChain.empty) = NetworkChain.empty
  split_ifs with h
  · exfalso
    exact (Set.not_nonempty_iff_eq_empty.mpr (Set.disjoint_iff_inter_eq_empty.mp hd)) h
  · rfl

/-- Reducing two tensor chains is non-empty if and only if their tensor sets intersect. -/
theorem mul_ne_empty_iff {x y : NetworkChain Γ} :
    x * y ≠ .empty ↔ (x.tensorSet ∩ y.tensorSet).Nonempty := by
  cases x with
  | empty => simp
  | ofSubgraph H₁ h₁ =>
    cases y with
    | empty => simp
    | ofSubgraph H₂ h₂ =>
      by_cases hne : (H₁.verts ∩ H₂.verts).Nonempty
      · rw [mul_ofSubgraph_ofSubgraph_of_nonempty h₁ h₂ hne]
        simpa using hne
      · rw [mul_ofSubgraph_ofSubgraph_of_disjoint h₁ h₂
          (Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne))]
        simpa using hne

/-- Reducing two tensor chains equals `.empty` if and only if their tensor sets are disjoint. -/
theorem mul_eq_empty_iff {x y : NetworkChain Γ} :
    x * y = .empty ↔ Disjoint x.tensorSet y.tensorSet := by
  rw [← not_iff_not, Set.not_disjoint_iff_nonempty_inter]
  exact mul_ne_empty_iff

/-- Reducing two tensor chains with intersecting tensor sets produces the union of their tensor
sets. -/
theorem tensorSet_mul_of_nonempty {x y : NetworkChain Γ}
    (hne : (x.tensorSet ∩ y.tensorSet).Nonempty) :
    (x * y).tensorSet = x.tensorSet ∪ y.tensorSet := by
  cases x with
  | empty => simp at hne
  | ofSubgraph H₁ h₁ =>
    cases y with
    | empty => simp at hne
    | ofSubgraph H₂ h₂ =>
      rw [mul_ofSubgraph_ofSubgraph_of_nonempty h₁ h₂ hne]
      rfl

/-- Reducing two tensor chains with intersecting tensor sets produces the union of their $2$-chain
sets. -/
theorem twoChainSet_mul_of_nonempty {x y : NetworkChain Γ}
    (hne : (x.tensorSet ∩ y.tensorSet).Nonempty) :
    (x * y).twoChainSet = x.twoChainSet ∪ y.twoChainSet := by
  cases x with
  | empty => simp at hne
  | ofSubgraph H₁ h₁ =>
    cases y with
    | empty => simp at hne
    | ofSubgraph H₂ h₂ =>
      rw [mul_ofSubgraph_ofSubgraph_of_nonempty h₁ h₂ hne]
      simp

@[simp]
theorem mul_self (x : NetworkChain Γ) : x * x = x := by
  cases x with
  | empty => rfl
  | ofSubgraph H h =>
    have hne : (H.verts ∩ H.verts).Nonempty := by simpa using h.nonempty
    rw [mul_ofSubgraph_ofSubgraph_of_nonempty h h hne]
    ext <;> simp

/-- Reducing is commutative: $x \mathring{\cup} y = y \mathring{\cup} x$. -/
theorem mul_comm (x y : NetworkChain Γ) : x * y = y * x := by
  by_cases hne : (x.tensorSet ∩ y.tensorSet).Nonempty
  · have hne' : (y.tensorSet ∩ x.tensorSet).Nonempty := by rwa [Set.inter_comm]
    refine NetworkChain.ext ?_ ?_
    · rw [tensorSet_mul_of_nonempty hne, tensorSet_mul_of_nonempty hne', Set.union_comm]
    · rw [twoChainSet_mul_of_nonempty hne, twoChainSet_mul_of_nonempty hne', Set.union_comm]
  · have hd : Disjoint x.tensorSet y.tensorSet :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hne)
    rw [mul_eq_empty_iff.mpr hd, mul_eq_empty_iff.mpr hd.symm]

/-- Reducing two distinct $1$-chains yields `.empty`. -/
theorem ofTensor_mul_ofTensor_of_ne {t₁ t₂ : T} (h : t₁ ≠ t₂) :
    (ofTensor t₁ : NetworkChain Γ) * ofTensor t₂ = .empty := by
  rw [mul_eq_empty_iff]
  simp [h]

/-- Reducing two $1$-chains yields `ofTensor t₁` if `t₁ = t₂` and `.empty` otherwise. -/
theorem ofTensor_mul_ofTensor [DecidableEq T] (t₁ t₂ : T) :
    (ofTensor t₁ : NetworkChain Γ) * ofTensor t₂ =
      if t₁ = t₂ then ofTensor t₁ else .empty := by
  split_ifs with h
  · subst h; simp
  · exact ofTensor_mul_ofTensor_of_ne h

/-- Reducing a $1$-chain `ofTensor t` with a $2$-chain `ofTwoChain h` whose tensor pair contains
`t` yields `ofTwoChain h`. -/
theorem ofTensor_mul_ofTwoChain_of_mem {t t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂)
    (ht : t = t₁ ∨ t = t₂) :
    ofTensor t * ofTwoChain h = ofTwoChain h := by
  have hne : ((ofTensor t : NetworkChain Γ).tensorSet ∩ (ofTwoChain h).tensorSet).Nonempty :=
    ⟨t, Set.mem_singleton t, by rcases ht with rfl | rfl <;> simp⟩
  refine NetworkChain.ext ?_ ?_
  · rw [tensorSet_mul_of_nonempty hne]
    rcases ht with rfl | rfl <;> simp [Set.pair_comm]
  · rw [twoChainSet_mul_of_nonempty hne]
    simp

/-- Reducing a $1$-chain `ofTensor t` with a $2$-chain `ofTwoChain h` whose tensor pair avoids
`t` yields `.empty`. -/
theorem ofTensor_mul_ofTwoChain_of_notMem {t t₁ t₂ : T} (h : Γ.chainGraph.Adj t₁ t₂)
    (ht : t ≠ t₁ ∧ t ≠ t₂) :
    ofTensor t * ofTwoChain h = .empty := by
  rw [mul_eq_empty_iff]
  simp [ht.1, ht.2]

/-- Reducing a $1$-chain `ofTensor t` with a $2$-chain `ofTwoChain h` returns `ofTwoChain h` if
`t = t₁ ∨ t = t₂`, and `.empty` otherwise. -/
theorem ofTensor_mul_ofTwoChain [DecidableEq T] (t : T) {t₁ t₂ : T}
    (h : Γ.chainGraph.Adj t₁ t₂) :
    ofTensor t * ofTwoChain h = if t = t₁ ∨ t = t₂ then ofTwoChain h else .empty := by
  split_ifs with ht
  · exact ofTensor_mul_ofTwoChain_of_mem h ht
  · push Not at ht
    exact ofTensor_mul_ofTwoChain_of_notMem h ht

/-- Two intersecting $2$-chains form a connected subgraph on the pair `{s(t₁, t₂), s(t₃, t₄)}`. -/
theorem connected_subgraphOfTwoChains_pair {t₁ t₂ t₃ t₄ : T}
    (h₁ : Γ.chainGraph.Adj t₁ t₂) (h₂ : Γ.chainGraph.Adj t₃ t₄)
    (hinter : ({t₁, t₂} ∩ {t₃, t₄} : Set T).Nonempty) :
    (Γ.subgraphOfTwoChains {s(t₁, t₂), s(t₃, t₄)}
      (Set.pair_subset (Γ.chainGraph.mem_edgeSet.mpr h₁)
        (Γ.chainGraph.mem_edgeSet.mpr h₂))).Connected := by
  have heq :
      Γ.subgraphOfTwoChains {s(t₁, t₂), s(t₃, t₄)}
          (Set.pair_subset (Γ.chainGraph.mem_edgeSet.mpr h₁)
            (Γ.chainGraph.mem_edgeSet.mpr h₂)) =
        Γ.chainGraph.subgraphOfAdj h₁ ⊔ Γ.chainGraph.subgraphOfAdj h₂ := by
    ext u v
    · simp [or_comm, or_left_comm]
    · simp [eq_comm]
  rw [heq]
  exact SimpleGraph.Subgraph.connected_sup
    (SimpleGraph.Subgraph.subgraphOfAdj_connected h₁).preconnected
    (SimpleGraph.Subgraph.subgraphOfAdj_connected h₂).preconnected
    hinter

/-- Reducing two equal $2$-chains returns the same $2$-chain. -/
theorem ofTwoChain_mul_ofTwoChain_of_eq {t₁ t₂ t₃ t₄ : T}
    (h₁ : Γ.chainGraph.Adj t₁ t₂) (h₂ : Γ.chainGraph.Adj t₃ t₄)
    (heq : s(t₁, t₂) = s(t₃, t₄)) :
    ofTwoChain h₁ * ofTwoChain h₂ = ofTwoChain h₁ := by
  rw [(ofTwoChain_eq_iff h₁ h₂).mpr heq, mul_self]

/-- Reducing two $2$-chains that share a tensor yields the $3$-tensor (or $2$-tensor when equal)
chain reduced from `{s(t₁, t₂), s(t₃, t₄)}`. -/
theorem ofTwoChain_mul_ofTwoChain_of_not_disjoint {t₁ t₂ t₃ t₄ : T}
    (h₁ : Γ.chainGraph.Adj t₁ t₂) (h₂ : Γ.chainGraph.Adj t₃ t₄)
    (hinter : ({t₁, t₂} ∩ {t₃, t₄} : Set T).Nonempty) :
    ofTwoChain h₁ * ofTwoChain h₂ =
      Γ.reduceSet {s(t₁, t₂), s(t₃, t₄)}
        (Set.pair_subset (Γ.chainGraph.mem_edgeSet.mpr h₁)
          (Γ.chainGraph.mem_edgeSet.mpr h₂))
        (connected_subgraphOfTwoChains_pair h₁ h₂ hinter) := by
  have hinter' : ((ofTwoChain h₁).tensorSet ∩ (ofTwoChain h₂).tensorSet).Nonempty := hinter
  refine NetworkChain.ext ?_ ?_
  · rw [tensorSet_mul_of_nonempty hinter']
    ext x
    simp [or_comm, or_left_comm]
  · rw [twoChainSet_mul_of_nonempty hinter']
    simp [Set.pair_comm]

/-- Reducing two $2$-chains with disjoint tensor sets yields `.empty`. -/
theorem ofTwoChain_mul_ofTwoChain_of_disjoint {t₁ t₂ t₃ t₄ : T}
    (h₁ : Γ.chainGraph.Adj t₁ t₂) (h₂ : Γ.chainGraph.Adj t₃ t₄)
    (hd : Disjoint ({t₁, t₂} : Set T) {t₃, t₄}) :
    ofTwoChain h₁ * ofTwoChain h₂ = .empty :=
  mul_eq_empty_iff.mpr hd

/-- Reducing two $2$-chains returns `ofTwoChain h₁` if they coincide, `reduceSet {s(t₁, t₂),
s(t₃, t₄)}` if they are distinct and share a tensor, and `.empty` if their tensor sets are
disjoint. -/
theorem ofTwoChain_mul_ofTwoChain [DecidableEq T] {t₁ t₂ t₃ t₄ : T}
    (h₁ : Γ.chainGraph.Adj t₁ t₂) (h₂ : Γ.chainGraph.Adj t₃ t₄) :
    ofTwoChain h₁ * ofTwoChain h₂ =
      if s(t₁, t₂) = s(t₃, t₄) then ofTwoChain h₁
      else if h : t₁ = t₃ ∨ t₁ = t₄ ∨ t₂ = t₃ ∨ t₂ = t₄ then
        Γ.reduceSet {s(t₁, t₂), s(t₃, t₄)}
          (Set.pair_subset (Γ.chainGraph.mem_edgeSet.mpr h₁)
            (Γ.chainGraph.mem_edgeSet.mpr h₂))
          (connected_subgraphOfTwoChains_pair h₁ h₂ (by
            rcases h with rfl | rfl | rfl | rfl
            · exact ⟨t₁, by simp, by simp⟩
            · exact ⟨t₁, by simp, by simp⟩
            · exact ⟨t₂, by simp, by simp⟩
            · exact ⟨t₂, by simp, by simp⟩))
      else .empty := by
  split_ifs with heq hshare
  · exact ofTwoChain_mul_ofTwoChain_of_eq h₁ h₂ heq
  · refine ofTwoChain_mul_ofTwoChain_of_not_disjoint h₁ h₂ ?_
    rcases hshare with rfl | rfl | rfl | rfl
    · exact ⟨t₁, by simp, by simp⟩
    · exact ⟨t₁, by simp, by simp⟩
    · exact ⟨t₂, by simp, by simp⟩
    · exact ⟨t₂, by simp, by simp⟩
  · refine ofTwoChain_mul_ofTwoChain_of_disjoint h₁ h₂ ?_
    rw [Set.disjoint_iff_forall_ne]
    rintro a ha b hb rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb1 | hb2
    · exact hshare (Or.inl hb1)
    · exact hshare (Or.inr (Or.inl hb2))
    · exact hshare (Or.inr (Or.inr (Or.inl hb1)))
    · exact hshare (Or.inr (Or.inr (Or.inr hb2)))

/-- Reducing two distinct intersecting $2$-chains yields a $3$-chain. -/
theorem isKChain_three_ofTwoChain_mul_ofTwoChain {t₁ t₂ t₃ t₄ : T}
    (h₁ : Γ.chainGraph.Adj t₁ t₂) (h₂ : Γ.chainGraph.Adj t₃ t₄)
    (hne : s(t₁, t₂) ≠ s(t₃, t₄)) (hinter : ({t₁, t₂} ∩ {t₃, t₄} : Set T).Nonempty) :
    (ofTwoChain h₁ * ofTwoChain h₂).IsKChain 3 := by
  have hinter' : ((ofTwoChain h₁).tensorSet ∩ (ofTwoChain h₂).tensorSet).Nonempty := hinter
  have hdisj : ∃ a b c : T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      ({t₁, t₂} : Set T) ∪ {t₃, t₄} = {a, b, c} := by
    obtain ⟨x, hx₁, hx₂⟩ := hinter
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
    rcases hx₁ with hx₁ | hx₁ <;> rcases hx₂ with hx₂ | hx₂
    · have h13 : t₁ = t₃ := hx₁.symm.trans hx₂
      refine ⟨t₁, t₂, t₄, h₁.ne, h13 ▸ h₂.ne, fun heq ↦ hne (by rw [h13, heq]), ?_⟩
      ext z; simp [h13, or_comm, or_left_comm]
    · have h14 : t₁ = t₄ := hx₁.symm.trans hx₂
      refine ⟨t₁, t₂, t₃, h₁.ne, h14 ▸ h₂.ne.symm,
        fun heq ↦ hne (by rw [h14, heq, Sym2.eq_swap]), ?_⟩
      ext z; simp [h14, or_comm, or_left_comm]
    · have h23 : t₂ = t₃ := hx₁.symm.trans hx₂
      refine ⟨t₂, t₁, t₄, h₁.ne.symm, h23 ▸ h₂.ne,
        fun heq ↦ hne (by rw [h23, heq, Sym2.eq_swap]), ?_⟩
      ext z; simp [h23, or_comm, or_left_comm]
    · have h24 : t₂ = t₄ := hx₁.symm.trans hx₂
      refine ⟨t₂, t₁, t₃, h₁.ne.symm, h24 ▸ h₂.ne.symm,
        fun heq ↦ hne (by rw [h24, heq]), ?_⟩
      ext z; simp [h24, or_comm, or_left_comm]
  obtain ⟨a, b, c, hab, hac, hbc, hunion⟩ := hdisj
  have hts : (ofTwoChain h₁ * ofTwoChain h₂).tensorSet = {a, b, c} := by
    rw [tensorSet_mul_of_nonempty hinter', tensorSet_ofTwoChain, tensorSet_ofTwoChain, hunion]
  refine ⟨mul_ne_empty_iff.mpr hinter', ?_, ?_⟩
  · rw [hts]
    exact ((Set.finite_singleton c).insert b).insert a
  · rw [hts, Set.ncard_insert_of_notMem (by simp [hab, hac]),
      Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

end NetworkChain

namespace GeneralNetwork

variable {V : Type u} {T : Type v} (Γ : GeneralNetwork V T)

/-- Reducing two tensor chains constructed from $2$-chain sets $S_1$ and $S_2$ with intersecting
tensor sets yields `Γ.reduceSet (S₁ ∪ S₂)`. -/
theorem reduceSet_mul_reduceSet {S₁ S₂ : Set (Sym2 T)}
    (h₁ : S₁ ⊆ Γ.chainGraph.edgeSet) (h₂ : S₂ ⊆ Γ.chainGraph.edgeSet)
    (hc₁ : (Γ.subgraphOfTwoChains S₁ h₁).Connected)
    (hc₂ : (Γ.subgraphOfTwoChains S₂ h₂).Connected)
    (hinter : ((Γ.subgraphOfTwoChains S₁ h₁).verts ∩
      (Γ.subgraphOfTwoChains S₂ h₂).verts).Nonempty) :
    Γ.reduceSet S₁ h₁ hc₁ * Γ.reduceSet S₂ h₂ hc₂ =
      Γ.reduceSet (S₁ ∪ S₂) (Set.union_subset h₁ h₂)
        (Γ.connected_subgraphOfTwoChains_union h₁ h₂ hc₁ hc₂ hinter) := by
  have hinter' : ((Γ.reduceSet S₁ h₁ hc₁).tensorSet ∩
      (Γ.reduceSet S₂ h₂ hc₂).tensorSet).Nonempty := hinter
  refine NetworkChain.ext ?_ ?_
  · rw [NetworkChain.tensorSet_mul_of_nonempty hinter']
    ext t
    simp [exists_or, or_and_right]
  · rw [NetworkChain.twoChainSet_mul_of_nonempty hinter']
    simp

end GeneralNetwork

/-! ### Section 2D: Example of a Four-Tensor Star Chain -/

section StarExample

/-- Four-tensor star network on four vertices `Fin 4` (`0=t₁, 1=t₂, 2=t₃, 3=t₄`), with
$\psi(0) = \{0, 1\}$, $\psi(1) = \{0, 2, 3\}$, $\psi(2) = \{2\}$, $\psi(3) = \{3\}$ and empty
contravariant sets. Tensor `1` forms a $2$-chain with each of `0`, `2`, and `3`, while `0`, `2`,
and `3` are pairwise non-adjacent. -/
@[expose] def starNetwork : GeneralNetwork (Fin 4) (Fin 4) where
  cov t :=
    match t with
    | ⟨0, _⟩ => {0, 1}
    | ⟨1, _⟩ => {0, 2, 3}
    | ⟨2, _⟩ => {2}
    | ⟨3, _⟩ => {3}
  contra _ := ∅
  cov_nonempty t := by
    fin_cases t
    · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
    · exact ⟨2, by simp⟩
    · exact ⟨3, by simp⟩

/-- The set $S = \{s(0, 1), s(1, 2), s(1, 3)\}$ of all $2$-chains in `starNetwork`. -/
@[expose] def starTwoChainSet : Set (Sym2 (Fin 4)) :=
  {s(0, 1), s(1, 2), s(1, 3)}

/-- Decidability of membership in `starTwoChainSet`. -/
instance instDecidableMemStarTwoChainSet : DecidablePred (· ∈ starTwoChainSet) :=
  fun e ↦ inferInstanceAs (Decidable (e = s(0, 1) ∨ e = s(1, 2) ∨ e = s(1, 3)))

/-- The $2$-chain graph edges of `starNetwork` coincide with `starTwoChainSet`. -/
theorem starNetwork_chainGraph_edgeSet :
    starNetwork.chainGraph.edgeSet = starTwoChainSet := by
  ext e
  induction e using Sym2.ind with | h a b =>
  rw [SimpleGraph.mem_edgeSet, GeneralNetwork.chainGraph_adj_iff_exists_mem]
  simp only [GeneralNetwork.indexSet_def, starNetwork, starTwoChainSet, Set.union_empty,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases a <;> fin_cases b <;> decide

/-- Inclusion of `starTwoChainSet` in `starNetwork.chainGraph.edgeSet`. -/
theorem starTwoChainSet_subset_edgeSet :
    starTwoChainSet ⊆ starNetwork.chainGraph.edgeSet :=
  starNetwork_chainGraph_edgeSet.symm.subset

/-- The subnetwork $\oplus(\{0, 1, 2, 3\} \mid \{s(0, 1), s(1, 2), s(1, 3)\})$ of `starNetwork`. -/
@[expose] def starSubgraph : starNetwork.chainGraph.Subgraph :=
  starNetwork.subgraphOfTwoChains starTwoChainSet starTwoChainSet_subset_edgeSet

/-- Decidability of adjacency in `starSubgraph`. -/
instance instDecidableRelStarSubgraphAdj : DecidableRel starSubgraph.Adj :=
  fun u v ↦ instDecidableMemStarTwoChainSet s(u, v)

/-- The vertex set of `starSubgraph` is all of `Fin 4`. -/
@[simp]
theorem starSubgraph_verts : starSubgraph.verts = Set.univ := by
  ext t
  simp only [starSubgraph, GeneralNetwork.subgraphOfTwoChains_verts, starTwoChainSet,
    Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  fin_cases t
  · exact ⟨s(0, 1), Or.inl rfl, Sym2.mem_mk_left 0 1⟩
  · exact ⟨s(0, 1), Or.inl rfl, Sym2.mem_mk_right 0 1⟩
  · exact ⟨s(1, 2), Or.inr (Or.inl rfl), Sym2.mem_mk_right 1 2⟩
  · exact ⟨s(1, 3), Or.inr (Or.inr rfl), Sym2.mem_mk_right 1 3⟩

/-- `Fintype` instance on the vertex set of `starSubgraph`. -/
instance instFintypeStarSubgraphVerts : Fintype starSubgraph.verts :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun t ↦ ⟨t, by simp⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- `starSubgraph` is connected. -/
theorem starSubgraph_connected : starSubgraph.Connected := by
  rw [SimpleGraph.Subgraph.connected_iff', SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨1, by simp⟩, fun ⟨v, hv⟩ ↦ ?_⟩
  have hwalk : ∀ w : Fin 4, (hw : w ∈ starSubgraph.verts) →
      starSubgraph.coe.Reachable ⟨1, by simp⟩ ⟨w, hw⟩ := by
    intro w hw
    fin_cases w
    · refine SimpleGraph.Adj.reachable ?_
      change starSubgraph.Adj 1 0
      simp [starSubgraph, starTwoChainSet, Sym2.eq_swap]
    · rfl
    · refine SimpleGraph.Adj.reachable ?_
      change starSubgraph.Adj 1 2
      simp [starSubgraph, starTwoChainSet]
    · refine SimpleGraph.Adj.reachable ?_
      change starSubgraph.Adj 1 3
      simp [starSubgraph, starTwoChainSet]
  exact hwalk v hv

/-- The $4$-tensor star chain $\mathring{\cup} \{s(0, 1), s(1, 2), s(1, 3)\}$. -/
@[expose] def starChain : NetworkChain starNetwork :=
  starNetwork.reduceSet starTwoChainSet starTwoChainSet_subset_edgeSet starSubgraph_connected

/-- `starChain` is a $4$-chain. -/
theorem starChain_isKChain : starChain.IsKChain 4 := by
  rw [NetworkChain.isKChain_iff_tensorCard]
  refine ⟨GeneralNetwork.reduceSet_ne_empty _ _ _ _, ?_⟩
  have hverts : starChain.tensorSet = Set.univ := starSubgraph_verts
  rw [NetworkChain.tensorCard_def, hverts, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin]

/-- The neighbor set of the central tensor `1` in `starSubgraph` is `{0, 2, 3}`. -/
@[simp]
theorem starSubgraph_neighborSet_one : starSubgraph.neighborSet 1 = {0, 2, 3} := by
  ext w
  simp only [SimpleGraph.Subgraph.mem_neighborSet, starSubgraph,
    GeneralNetwork.subgraphOfTwoChains_adj, starTwoChainSet, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  fin_cases w <;> decide

/-- The central tensor `1` has three neighbors (`ncard = 3`) in `starSubgraph`. -/
theorem starSubgraph_ncard_neighborSet_one : (starSubgraph.neighborSet 1).ncard = 3 := by
  rw [starSubgraph_neighborSet_one]
  simp [Set.ncard_insert_of_notMem]

/-- The central tensor `1` has degree `3` in `starSubgraph`. -/
theorem starSubgraph_degree_one : starSubgraph.degree 1 = 3 := by
  rw [SimpleGraph.Subgraph.degree, Fintype.card_eq_nat_card, Nat.card_coe_set_eq,
    starSubgraph_ncard_neighborSet_one]

/-- Every vertex in a path subgraph has neighbor-set cardinality at most `2`, so `starSubgraph`
cannot arise as the subgraph of any simple path. -/
theorem starSubgraph_not_path :
    ¬ ∃ (u v : Fin 4) (p : starNetwork.chainGraph.Walk u v),
      p.IsPath ∧ p.toSubgraph = starSubgraph := by
  rintro ⟨u, v, p, hp, hsub⟩
  have hle : (p.toSubgraph.neighborSet 1).ncard ≤ 2 := by
    cases p with
    | nil =>
      simp only [SimpleGraph.Walk.toSubgraph, SimpleGraph.neighborSet_singletonSubgraph,
        Set.ncard_empty]
      decide
    | cons hadj p' =>
      set q := SimpleGraph.Walk.cons hadj p'
      have hnil : ¬ q.Nil := SimpleGraph.Walk.not_nil_cons
      by_cases hmem : (1 : Fin 4) ∈ q.support
      · rw [SimpleGraph.Walk.mem_support_iff_exists_getVert] at hmem
        obtain ⟨i, hi1, hi2⟩ := hmem
        by_cases hi0 : i = 0
        · have hu : u = 1 := by simpa [hi0] using hi1
          subst hu
          rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
          decide
        · by_cases hilen : i = q.length
          · have hv : v = 1 := by simpa [hilen] using hi1
            subst hv
            rw [hp.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
            decide
          · have hilt : i < q.length := lt_of_le_of_ne hi2 hilen
            rw [← hi1, hp.ncard_neighborSet_toSubgraph_internal_eq_two hi0 hilt]
      · have hnotmem : (1 : Fin 4) ∉ q.toSubgraph.verts := by
          simpa [SimpleGraph.Walk.mem_verts_toSubgraph] using hmem
        have hempty : q.toSubgraph.neighborSet 1 = ∅ := by
          ext w
          simp only [SimpleGraph.Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hadjw
          exact hnotmem hadjw.fst_mem
        rw [hempty, Set.ncard_empty]
        decide
  have hthree : (p.toSubgraph.neighborSet 1).ncard = 3 := by
    rw [hsub, starSubgraph_ncard_neighborSet_one]
  omega

end StarExample

/-! ### Section 2E: Quasi-Semilattices and Network Quasi-Semilattices -/

/-- A commutative idempotent magma: a type `Y` with a binary operation `*` satisfying
`a * a = a` and `a * b = b * a` for all `a, b : Y`. -/
class IsCommIdempMagma (Y : Type*) [Mul Y] : Prop where
  /-- Every element is idempotent under `*`. -/
  mul_idem : ∀ a : Y, a * a = a
  /-- Multiplication `*` is commutative. -/
  mul_comm : ∀ a b : Y, a * b = b * a

/-- A quasi-semilattice in the strict sense of Wang and Meng: a commutative idempotent magma
that is non-associative, i.e., admits `a, b, c : Y` with `(a * b) * c ≠ a * (b * c)`. -/
class IsQuasiSemilattice (Y : Type*) [Mul Y] : Prop extends IsCommIdempMagma Y where
  /-- Associativity fails for at least one triple. -/
  exists_not_mul_assoc : ∃ a b c : Y, (a * b) * c ≠ a * (b * c)

/-- The three-element commutative idempotent magma operation on `Fin 3` (`0 = a`, `1 = b`,
`2 = c`), sending `(x, y)` to `-(x + y) mod 3`. -/
@[expose, instance_reducible]
def threeElemQuasiSemilattice : Mul (Fin 3) where
  mul x y := ⟨(6 - (x.1 + y.1)) % 3, Nat.mod_lt _ (by decide)⟩

/-- Verification of the formula defining `threeElemQuasiSemilattice`. -/
theorem threeElemQuasiSemilattice_mul_apply (x y : Fin 3) :
    threeElemQuasiSemilattice.mul x y =
      ⟨(6 - (x.1 + y.1)) % 3, Nat.mod_lt _ (by decide)⟩ :=
  rfl

/-- The three-element commutative idempotent magma `threeElemQuasiSemilattice` on `Fin 3` is a
quasi-semilattice. -/
theorem isQuasiSemilattice_threeElemQuasiSemilattice :
    @IsQuasiSemilattice (Fin 3) threeElemQuasiSemilattice :=
  @IsQuasiSemilattice.mk (Fin 3) threeElemQuasiSemilattice
    (@IsCommIdempMagma.mk (Fin 3) threeElemQuasiSemilattice
      (fun a ↦ by fin_cases a <;> rfl)
      (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl))
    ⟨0, 1, 2, by decide⟩

/-- For any general network `Γ`, `(NetworkChain Γ, *)` is a commutative idempotent magma. -/
instance instIsCommIdempMagmaNetworkChain {V : Type u} {T : Type v}
    (Γ : GeneralNetwork V T) : IsCommIdempMagma (NetworkChain Γ) where
  mul_idem := NetworkChain.mul_self
  mul_comm := NetworkChain.mul_comm

/-- If a general network `Γ` contains at least one non-empty $2$-chain, then `NetworkChain Γ`
is a quasi-semilattice: taking $l_1 = \oplus(t_1, t_2)$, $l_2 = \oplus(t_1, t_1)$, and
$l_3 = \oplus(t_2, t_2)$ yields $(l_1 \mathring{\cup} l_2) \mathring{\cup} l_3 \neq
l_1 \mathring{\cup} (l_2 \mathring{\cup} l_3)$. -/
theorem isQuasiSemilattice_of_exists_adj {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}
    (h : ∃ t₁ t₂ : T, Γ.chainGraph.Adj t₁ t₂) :
    IsQuasiSemilattice (NetworkChain Γ) where
  mul_idem := NetworkChain.mul_self
  mul_comm := NetworkChain.mul_comm
  exists_not_mul_assoc := by
    obtain ⟨t₁, t₂, hadj⟩ := h
    refine ⟨.ofTwoChain hadj, .ofTensor t₁, .ofTensor t₂, ?_⟩
    rw [NetworkChain.mul_comm (.ofTwoChain hadj) (.ofTensor t₁),
      NetworkChain.ofTensor_mul_ofTwoChain_of_mem hadj (Or.inl rfl),
      NetworkChain.mul_comm (.ofTwoChain hadj) (.ofTensor t₂),
      NetworkChain.ofTensor_mul_ofTwoChain_of_mem hadj (Or.inr rfl),
      NetworkChain.ofTensor_mul_ofTensor_of_ne hadj.ne,
      NetworkChain.mul_empty]
    exact NetworkChain.ofTwoChain_ne_empty hadj

/-- The four-tensor star chain network `starNetwork` forms a quasi-semilattice. -/
theorem isQuasiSemilattice_starNetwork : IsQuasiSemilattice (NetworkChain starNetwork) :=
  isQuasiSemilattice_of_exists_adj ⟨0, 1, by
    rw [← SimpleGraph.mem_edgeSet, starNetwork_chainGraph_edgeSet]
    simp [starTwoChainSet]⟩

/-! ### Sharpness and Discrepancy Witnesses -/

/-- When a general network `Γ` has no $2$-chains (`¬ ∃ t₁ t₂, Γ.chainGraph.Adj t₁ t₂`), every
connected subgraph has at most one vertex, so reducing is associative on `NetworkChain Γ`. -/
theorem mul_assoc_of_no_adj {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}
    (h : ¬ ∃ t₁ t₂ : T, Γ.chainGraph.Adj t₁ t₂) :
    ∀ a b c : NetworkChain Γ, (a * b) * c = a * (b * c) := by
  have hsingle : ∀ x : NetworkChain Γ, x = .empty ∨ ∃ t : T, x = .ofTensor t := by
    intro x
    cases x with
    | empty => exact Or.inl rfl
    | ofSubgraph H hconn =>
      right
      obtain ⟨t, ht⟩ := hconn.nonempty
      refine ⟨t, NetworkChain.ext ?_ ?_⟩
      · ext u
        simp only [NetworkChain.tensorSet_ofSubgraph, NetworkChain.tensorSet_ofTensor,
          Set.mem_singleton_iff]
        refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ ht⟩
        obtain ⟨p⟩ := hconn ⟨u, hu⟩ ⟨t, ht⟩
        cases p with
        | nil => rfl
        | cons hadj _ => exact absurd ⟨_, _, H.adj_sub hadj⟩ h
      · ext e
        induction e using Sym2.ind with | h u v =>
        simp only [NetworkChain.twoChainSet_ofSubgraph, NetworkChain.twoChainSet_ofTensor,
          SimpleGraph.Subgraph.mem_edgeSet, Set.mem_empty_iff_false, iff_false]
        intro hadj
        exact h ⟨u, v, H.adj_sub hadj⟩
  intro a b c
  rcases hsingle a with rfl | ⟨t₁, rfl⟩
  · simp
  · rcases hsingle b with rfl | ⟨t₂, rfl⟩
    · simp
    · rcases hsingle c with rfl | ⟨t₃, rfl⟩
      · simp
      · by_cases h₁₂ : t₁ = t₂
        · subst h₁₂
          simp only [NetworkChain.mul_self]
          by_cases h₁₃ : t₁ = t₃
          · subst h₁₃; simp
          · simp [NetworkChain.ofTensor_mul_ofTensor_of_ne h₁₃]
        · rw [NetworkChain.ofTensor_mul_ofTensor_of_ne h₁₂, NetworkChain.empty_mul]
          by_cases h₂₃ : t₂ = t₃
          · subst h₂₃
            rw [NetworkChain.mul_self, NetworkChain.ofTensor_mul_ofTensor_of_ne h₁₂]
          · rw [NetworkChain.ofTensor_mul_ofTensor_of_ne h₂₃, NetworkChain.mul_empty]

/-- If `Γ` has no $2$-chains, `NetworkChain Γ` is not a quasi-semilattice because reducing is
associative. -/
theorem not_isQuasiSemilattice_of_no_adj {V : Type u} {T : Type v} {Γ : GeneralNetwork V T}
    (h : ¬ ∃ t₁ t₂ : T, Γ.chainGraph.Adj t₁ t₂) :
    ¬ IsQuasiSemilattice (NetworkChain Γ) := by
  intro hqs
  obtain ⟨a, b, c, hne⟩ := hqs.exists_not_mul_assoc
  exact hne (mul_assoc_of_no_adj h a b c)

/-- Exact characterization of when `NetworkChain Γ` is a strict quasi-semilattice: if and only if
`Γ` contains at least one non-empty $2$-chain. -/
theorem isQuasiSemilattice_iff_exists_adj {V : Type u} {T : Type v} (Γ : GeneralNetwork V T) :
    IsQuasiSemilattice (NetworkChain Γ) ↔ ∃ t₁ t₂ : T, Γ.chainGraph.Adj t₁ t₂ :=
  ⟨fun hqs ↦ by
    by_contra hno
    exact not_isQuasiSemilattice_of_no_adj hno hqs,
    isQuasiSemilattice_of_exists_adj⟩

/-- A finite non-empty correlation network with two vertices and a single tensor (`cov 0 = {0, 1}`,
`contra 0 = ∅`). -/
def singleEdgeNetwork : GeneralNetwork (Fin 2) (Fin 1) where
  cov _ := {0, 1}
  contra _ := ∅
  cov_nonempty _ := ⟨0, by simp⟩

/-- `singleEdgeNetwork` has no $2$-chains, so its tensor-chain algebra is associative and not a
quasi-semilattice. -/
theorem not_isQuasiSemilattice_singleEdgeNetwork :
    ¬ IsQuasiSemilattice (NetworkChain singleEdgeNetwork) := by
  refine not_isQuasiSemilattice_of_no_adj ?_
  rintro ⟨t₁, t₂, hadj⟩
  exact hadj.1 (Subsingleton.elim t₁ t₂)

/-- A finite non-empty correlation network with four vertices and two disjoint tensors
(`cov 0 = {0, 1}`, `cov 1 = {2, 3}`, `contra _ = ∅`). -/
def twoDisjointEdgesNetwork : GeneralNetwork (Fin 4) (Fin 2) where
  cov t := if t = 0 then {0, 1} else {2, 3}
  contra _ := ∅
  cov_nonempty t := by
    by_cases h : t = 0
    · exact ⟨0, by simp [h]⟩
    · exact ⟨2, by simp [h]⟩

/-- `twoDisjointEdgesNetwork` has two distinct tensors with disjoint index sets and hence no
$2$-chains, so its tensor-chain algebra is not a quasi-semilattice. -/
theorem not_isQuasiSemilattice_twoDisjointEdgesNetwork :
    ¬ IsQuasiSemilattice (NetworkChain twoDisjointEdgesNetwork) := by
  refine not_isQuasiSemilattice_of_no_adj ?_
  rintro ⟨t₁, t₂, hadj⟩
  rw [GeneralNetwork.chainGraph_adj_iff_exists_mem] at hadj
  obtain ⟨hne, x, hx₁, hx₂⟩ := hadj
  fin_cases t₁ <;> fin_cases t₂ <;>
    simp [twoDisjointEdgesNetwork, GeneralNetwork.indexSet_def] at hx₁ hx₂
  · exact hne rfl
  · fin_cases x <;> simp_all
  · fin_cases x <;> simp_all
  · exact hne rfl

/-- The simple-graph correlation network of the complete graph on `Fin 2` has a single tensor
and hence no $2$-chains, so its tensor-chain algebra is associative and not a quasi-semilattice. -/
theorem not_isQuasiSemilattice_ofSimpleGraph_top_fin2 :
    ¬ IsQuasiSemilattice
      (NetworkChain (GeneralNetwork.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)))) := by
  refine not_isQuasiSemilattice_of_no_adj ?_
  rintro ⟨e₁, e₂, hadj⟩
  have heq : e₁.1 = e₂.1 := by
    rcases e₁ with ⟨s1, hs1⟩
    rcases e₂ with ⟨s2, hs2⟩
    induction s1 using Sym2.ind with | h a₁ b₁ =>
    induction s2 using Sym2.ind with | h a₂ b₂ =>
    simp only [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj] at hs1 hs2
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      first | contradiction | exact rfl | exact Sym2.eq_swap
  exact hadj.1 (Subtype.ext heq)

end Papers.arxiv_2203_06674
