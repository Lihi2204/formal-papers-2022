module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Himadri Shekhar Chakraborty, Tsuyoshi
   Miezaki, Chong Zheng, "Weighted Tutte-Grothendieck polynomials of graphs", arXiv:2203.14366,
   https://arxiv.org/abs/2203.14366, DOI: https://doi.org/10.1007/s00373-023-02702-3. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14366.TutteCategorification
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Tactic.FinCases

/-!
# Tutte Categorification Cochain Complex, Homology, and Weighted Euler--Poincar\'e

Formalization of Section 7.2 of `arXiv:2203.14366` under standard Lean axioms, continuing
`Papers/arxiv-2203.14366/TutteCategorification.lean`:
1. Edge-vector subgraphs (`tutteSubgraph`), `cyclomaticNumber`, `edge_addition_dichotomy`.
2. Cochain groups, bidegrees (`tutteSummandBideg`, `tutteCochainBideg`), `Module.Finite ℤ`, ranks.
3. `tutteDiffA`, `tutteDiffB`, `tutteSubgraphDiff`, `tutteEdgeDiff`, `tutteDifferential`.
4. Complexes, cohomology, bigraded Euler--Poincar\'e.
5. `tutteCochainFQDim`, repaired `\label{Thm:TutteCate}`, and discrepancy #5 counterexamples.

## Source correspondence (`main.tex`)
- `\label{Sec:CateHarmTutte}` (`L2260`--`L2366`): cochains, differentials, complex, homology.
- `\label{Thm:TutteCate}` (`L2369`--`L2378`): weighted categorification and discrepancy #5 notes.

## Formalization notes
- `\label{Thm:TutteCate}` (`L2375`, `L2377`) omits $(x, y) \mapsto (-x, -y)$, prefactor
  $(1 - x)^{k(G)} (-1)^{\rho(E(G))}$, and prints $(-1)^{i+1}$ instead of $(-1)^i$. On
  `exampleGraphG44`, `L2375` at `(2, 3)` gives `-1 ≠ -33` (`tutteLinWeightFin4 1 (-1) 0 0`), and
  `L2377` at `(2, 3)` gives `432 ≠ 144` (`constOne (Fin 4)`).
-/

public section
namespace Papers.arxiv_2203_14366
open Finset Johnson CategoryTheory CategoryTheory.Limits
open scoped Graph Matroid TensorProduct DirectSum
/-- Local `AddCommGroup` shortcut on `TutteTensor κ n` avoiding repeated `AdjoinRoot` lookup. -/
noncomputable local instance instAddCommGroupTutteTensor {κ : Type*} {n : ℕ} :
    AddCommGroup (TutteTensor κ n) :=
  TensorProduct.addCommGroup
/-! ### 1. Edge-vector subgraphs, cyclomatic number, and edge-addition dichotomy -/
section SubgraphAndDichotomy
variable {α β : Type*}

/-- Edge subset of `E(G)` in `Set β` corresponding to `S : Finset ↥E(G)`. -/
def tutteEdgeSubset (G : Graph α β) (S : Finset ↥E(G)) : Set β := Subtype.val '' (S : Set ↥E(G))
theorem tutteEdgeSubset_def (G : Graph α β) (S : Finset ↥E(G)) :
    tutteEdgeSubset G S = Subtype.val '' (S : Set ↥E(G)) := by rfl
@[simp] theorem mem_tutteEdgeSubset_iff (G : Graph α β) (S : Finset ↥E(G)) (e : β) :
    e ∈ tutteEdgeSubset G S ↔ ∃ he : e ∈ E(G), ⟨e, he⟩ ∈ S := by
  simp only [tutteEdgeSubset_def, Set.mem_image, Finset.mem_coe, Subtype.exists]
  exact ⟨fun ⟨_, hx, hm, h⟩ ↦ h ▸ ⟨hx, hm⟩, fun ⟨he, hm⟩ ↦ ⟨e, he, hm, rfl⟩⟩
@[simp] theorem tutteEdgeSubset_subset_edgeSet (G : Graph α β) (S : Finset ↥E(G)) :
    tutteEdgeSubset G S ⊆ E(G) := fun _ ⟨x, _, h⟩ ↦ h ▸ x.2
@[simp] theorem ncard_tutteEdgeSubset (G : Graph α β) (S : Finset ↥E(G)) :
    (tutteEdgeSubset G S).ncard = S.card := by
  rw [tutteEdgeSubset_def, Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_coe_finset S
@[simp] theorem tutteEdgeSubset_insert (G : Graph α β) [DecidableEq ↥E(G)] (e : ↥E(G))
    (S : Finset ↥E(G)) : tutteEdgeSubset G (insert e S) = insert e.1 (tutteEdgeSubset G S) := by
  rw [tutteEdgeSubset_def, tutteEdgeSubset_def, Finset.coe_insert, Set.image_insert_eq]
/-- Spanning subgraph `G_S` of `G` restricted to `S : Finset ↥E(G)`. -/
def tutteSubgraph (G : Graph α β) (S : Finset ↥E(G)) : Graph α β :=
  G.restrict ((↑) '' (S : Set ↥E(G)))
theorem tutteSubgraph_def (G : Graph α β) (S : Finset ↥E(G)) :
    tutteSubgraph G S = G.restrict ((↑) '' (S : Set ↥E(G))) := by rfl
theorem tutteSubgraph_eq_restrict (G : Graph α β) (S : Finset ↥E(G)) :
    tutteSubgraph G S = G.restrict (tutteEdgeSubset G S) := by rfl
@[simp] theorem vertexSet_tutteSubgraph (G : Graph α β) (S : Finset ↥E(G)) :
    V(tutteSubgraph G S) = V(G) := by rw [tutteSubgraph_def, Graph.vertexSet_restrict]
@[simp] theorem edgeSet_tutteSubgraph (G : Graph α β) (S : Finset ↥E(G)) :
    E(tutteSubgraph G S) = Subtype.val '' (S : Set ↥E(G)) := by
  rw [tutteSubgraph_def, Graph.edgeSet_restrict, ← tutteEdgeSubset_def,
    Set.inter_eq_right.mpr (tutteEdgeSubset_subset_edgeSet G S)]
/-- Scoped finiteness of `V(tutteSubgraph G S)` when `V(G)` is finite. -/
scoped instance instFiniteTutteSubgraphVerts (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G)) :
    Finite V(tutteSubgraph G S) := by rw [vertexSet_tutteSubgraph]; infer_instance
/-- Scoped finiteness of `E(tutteSubgraph G S)`. -/
scoped instance instFiniteTutteSubgraphEdges (G : Graph α β) (S : Finset ↥E(G)) :
    Finite E(tutteSubgraph G S) := by
  rw [edgeSet_tutteSubgraph]; exact (S.finite_toSet.image Subtype.val).to_subtype
/-- Monotonicity of `tutteSubgraph` under `S₁ ⊆ S₂`. -/
theorem tutteSubgraph_mono (G : Graph α β) {S₁ S₂ : Finset ↥E(G)} (hS : S₁ ⊆ S₂) :
    tutteSubgraph G S₁ ≤ tutteSubgraph G S₂ :=
  G.restrict_mono_right (Set.image_mono (Finset.coe_subset.mpr hS))
/-- Deleting `e ∉ S` from `tutteSubgraph G (insert e S)` recovers `tutteSubgraph G S`. -/
theorem tutteSubgraph_insert_deleteEdges (G : Graph α β) [DecidableEq ↥E(G)] (S : Finset ↥E(G))
    {e : ↥E(G)} (he : e ∉ S) :
    (tutteSubgraph G (insert e S)).deleteEdges {e.1} = tutteSubgraph G S := by
  rw [tutteSubgraph_def, tutteSubgraph_def, Finset.coe_insert, Set.image_insert_eq]
  exact G.restrict_insert_deleteEdges_singleton fun ⟨_, hxS, hxe⟩ ↦ he (Subtype.ext hxe ▸ hxS)
/-- Cyclomatic number `E(G).ncard - G.cycleMatroid.rank` of `G`. -/
noncomputable def cyclomaticNumber (G : Graph α β) : ℕ := E(G).ncard - G.cycleMatroid.rank
theorem cyclomaticNumber_def (G : Graph α β) :
    cyclomaticNumber G = E(G).ncard - G.cycleMatroid.rank := by rfl
/-- On finite multigraphs, `cyclomaticNumber G` coincides with `Graph.cyclomaticNumber`. -/
theorem cyclomaticNumber_eq_graph_cyclomaticNumber (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    cyclomaticNumber G = G.cyclomaticNumber := by
  have := G.cycleMatroid_rank_add_componentCount
  have := G.ncard_vertexSet_le_ncard_edgeSet_add_componentCount
  rw [cyclomaticNumber_def, G.cyclomaticNumber_def]; omega
/-- Cyclomatic number of `tutteSubgraph G S` equals `S.card - G.cycleMatroid.rk S`. -/
theorem cyclomaticNumber_tutteSubgraph (G : Graph α β) (S : Finset ↥E(G)) :
    cyclomaticNumber (tutteSubgraph G S) =
      S.card - G.cycleMatroid.rk (Subtype.val '' (S : Set ↥E(G))) := by
  rw [cyclomaticNumber_def, edgeSet_tutteSubgraph, ← tutteEdgeSubset_def, ncard_tutteEdgeSubset,
    tutteSubgraph_eq_restrict, G.cycleMatroid_restrict (tutteEdgeSubset_subset_edgeSet G S),
    ← Matroid.rk_ground, Matroid.restrict_ground_eq, Matroid.restrict_rk_eq _ Set.Subset.rfl]
/-- Cyclomatic number of `tutteSubgraph G S` equals cycle-matroid nullity. -/
theorem cyclomaticNumber_restrict_eq_cycleMatroid_nullity (G : Graph α β) (S : Finset ↥E(G)) :
    cyclomaticNumber (tutteSubgraph G S) =
      G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G))) := by
  rw [cyclomaticNumber_tutteSubgraph, Matroid.nullity_def, G.cycleMatroid_ground,
    ← tutteEdgeSubset_def, Set.inter_eq_self_of_subset_left (tutteEdgeSubset_subset_edgeSet G S),
    ncard_tutteEdgeSubset]
/-- Explicit difference formula `S.card - G.cycleMatroid.rk (Subtype.val '' S) = nullity`. -/
theorem card_sub_cycleMatroid_rk_eq_nullity (G : Graph α β) (S : Finset ↥E(G)) :
    S.card - G.cycleMatroid.rk (Subtype.val '' (S : Set ↥E(G))) =
      G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G))) := by
  rw [← cyclomaticNumber_tutteSubgraph, cyclomaticNumber_restrict_eq_cycleMatroid_nullity]
private lemma rk_add_nullity_tutteEdgeSubset (G : Graph α β) (T : Finset ↥E(G)) :
    G.cycleMatroid.rk (tutteEdgeSubset G T) +
      G.cycleMatroid.nullity (tutteEdgeSubset G T) = T.card := by
  have h1 := Matroid.rk_le_ncard (M := G.cycleMatroid) (T.finite_toSet.image Subtype.val)
  have h2 := card_sub_cycleMatroid_rk_eq_nullity G T
  rw [← tutteEdgeSubset_def] at h1 h2; rw [ncard_tutteEdgeSubset] at h1; omega
/-- Monotonicity of cycle-matroid nullity on finite edge subsets `S₁ ⊆ S₂`. -/
theorem cycleMatroid_nullity_mono_finset (G : Graph α β) {S₁ S₂ : Finset ↥E(G)} (hS : S₁ ⊆ S₂) :
    G.cycleMatroid.nullity (Subtype.val '' (S₁ : Set ↥E(G))) ≤
      G.cycleMatroid.nullity (Subtype.val '' (S₂ : Set ↥E(G))) := by
  have hA : tutteEdgeSubset G S₁ ⊆ tutteEdgeSubset G S₂ :=
    Set.image_mono (Finset.coe_subset.mpr hS)
  have hf₁ : (tutteEdgeSubset G S₁).Finite := S₁.finite_toSet.image Subtype.val
  have hfd : (tutteEdgeSubset G S₂ \ tutteEdgeSubset G S₁).Finite :=
    (S₂.finite_toSet.image Subtype.val).sdiff
  have hsub := G.cycleMatroid.rk_inter_add_rk_union_le
    (G.cycleMatroid.isRkFinite_of_finite hf₁) (G.cycleMatroid.isRkFinite_of_finite hfd)
  rw [Set.inter_sdiff_self, Matroid.rk_empty, zero_add, Set.union_sdiff_cancel hA] at hsub
  have := Matroid.rk_le_ncard (M := G.cycleMatroid) hfd
  have := rk_add_nullity_tutteEdgeSubset G S₁; have := rk_add_nullity_tutteEdgeSubset G S₂
  have hc := Set.ncard_union_eq Set.disjoint_sdiff_right hf₁ hfd
  rw [Set.union_sdiff_cancel hA, ncard_tutteEdgeSubset, ncard_tutteEdgeSubset] at hc
  change G.cycleMatroid.nullity (tutteEdgeSubset G S₁) ≤
    G.cycleMatroid.nullity (tutteEdgeSubset G S₂); omega
/-- `e.1` is a bridge in `tutteSubgraph G (insert e S)` iff its endpoints are unreachable in
`tutteSubgraph G S`. -/
theorem isBridge_tutteSubgraph_insert_iff (G : Graph α β) [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) {e : ↥E(G)} (he : e ∉ S) {x y : α} (hlink : G.IsLink e.1 x y) :
    (tutteSubgraph G (insert e S)).IsBridge e.1 ↔ ¬ (tutteSubgraph G S).Reachable x y := by
  rw [(by rw [tutteSubgraph_def, Graph.restrict_isLink]; exact ⟨by simp, hlink⟩ :
      (tutteSubgraph G (insert e S)).IsLink e.1 x y).isBridge_iff_not_reachable_deleteEdges,
    tutteSubgraph_insert_deleteEdges G S he]
/-- Edge-addition dichotomy: inserting `e ∉ S` either bridges two components (`componentCount`
drops by `1`, nullity unchanged) or closes a cycle (`componentCount` unchanged, nullity `+ 1`). -/
theorem edge_addition_dichotomy (G : Graph α β) [Finite V(G)] [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) {e : ↥E(G)} (he : e ∉ S) :
    ((tutteSubgraph G (insert e S)).IsBridge e.1 ∧
      (tutteSubgraph G (insert e S)).componentCount + 1 = (tutteSubgraph G S).componentCount ∧
      G.cycleMatroid.nullity (Subtype.val '' (↑(insert e S) : Set ↥E(G))) =
        G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) ∨
    (¬ (tutteSubgraph G (insert e S)).IsBridge e.1 ∧
      (tutteSubgraph G (insert e S)).componentCount = (tutteSubgraph G S).componentCount ∧
      G.cycleMatroid.nullity (Subtype.val '' (↑(insert e S) : Set ↥E(G))) =
        G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G))) + 1) := by
  have hdel := tutteSubgraph_insert_deleteEdges G S he
  have hrk (T : Finset ↥E(G)) : G.cycleMatroid.rk (tutteEdgeSubset G T) +
      (tutteSubgraph G T).componentCount = V(G).ncard := by
    simpa [← tutteSubgraph_eq_restrict] using
      G.cycleMatroid_rk_add_componentCount_restrict (tutteEdgeSubset_subset_edgeSet G T)
  have := hrk S; have := hrk (insert e S); have := rk_add_nullity_tutteEdgeSubset G S
  have n2 := rk_add_nullity_tutteEdgeSubset G (insert e S)
  rw [card_insert_of_notMem he] at n2; rw [tutteEdgeSubset_def] at *
  by_cases hb : (tutteSubgraph G (insert e S)).IsBridge e.1
  · have hc := hb.componentCount_deleteEdges; rw [hdel] at hc
    exact Or.inl ⟨hb, hc.symm, by omega⟩
  · have hc := Graph.componentCount_deleteEdges_of_not_isBridge hb; rw [hdel] at hc
    exact Or.inr ⟨hb, hc.symm, by omega⟩

end SubgraphAndDichotomy

/-! ### 2. Tutte cochain groups and bidegree submodules -/

section CochainGroups
variable {α β : Type*}

/-- Summand module $A^{\otimes k(G_S)} \otimes_{\mathbb{Z}} B^{\otimes \beta_1(G_S)}$ at `S`. -/
abbrev tutteSummand (G : Graph α β) (S : Finset ↥E(G)) : Type _ :=
  TutteTensor (tutteSubgraph G S).ConnectedComponent
    (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G))))
/-- Bidegree `(#{c | ab.1 c = true}, #{t | ab.2 t = true})` of a basis pair `(a, b)`. -/
def tutteSummandPairBideg {κ : Type*} [Fintype κ] {n : ℕ}
    (ab : (κ → Bool) × (Fin n → Bool)) : ℕ × ℕ :=
  (#(univ.filter fun c ↦ ab.1 c = true), #(univ.filter fun t ↦ ab.2 t = true))
@[simp] theorem tutteSummandPairBideg_apply {κ : Type*} [Fintype κ] {n : ℕ}
    (a : κ → Bool) (b : Fin n → Bool) :
    tutteSummandPairBideg (a, b) =
      (#(univ.filter fun c ↦ a c = true), #(univ.filter fun t ↦ b t = true)) := by rfl
/-- Bidegree-`p` homogeneous submodule of `tutteSummand G S`. -/
noncomputable def tutteSummandBideg (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    (p : ℕ × ℕ) : Submodule ℤ (tutteSummand G S) :=
  let instF : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  (Finsupp.supported ℤ ℤ {ab | @tutteSummandPairBideg _ instF _ ab = p}).comap
    (tutteTensorEquivFinsupp (tutteSubgraph G S).ConnectedComponent _).toLinearMap
/-- Characterization of `tutteSummandBideg G S p` under any `Fintype` instance. -/
theorem tutteSummandBideg_eq_comap (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    [instF : Fintype (tutteSubgraph G S).ConnectedComponent] (p : ℕ × ℕ) :
    tutteSummandBideg G S p =
      (Finsupp.supported ℤ ℤ
        {ab : ((tutteSubgraph G S).ConnectedComponent → Bool) ×
          (Fin (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) → Bool) |
          tutteSummandPairBideg ab = p}).comap
        (tutteTensorEquivFinsupp (tutteSubgraph G S).ConnectedComponent _).toLinearMap := by
  let inst0 : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  change (Finsupp.supported ℤ ℤ {ab | @tutteSummandPairBideg _ inst0 _ ab = p}).comap _ = _
  rw [Subsingleton.elim inst0 instF]
@[simp] theorem mem_tutteSummandBideg_iff (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    [Fintype (tutteSubgraph G S).ConnectedComponent] {p : ℕ × ℕ} {x : tutteSummand G S} :
    x ∈ tutteSummandBideg G S p ↔
      ∀ ab, tutteSummandPairBideg ab ≠ p →
        (tutteTensorEquivFinsupp (tutteSubgraph G S).ConnectedComponent _ x) ab = 0 := by
  rw [tutteSummandBideg_eq_comap]
  change (tutteTensorEquivFinsupp (tutteSubgraph G S).ConnectedComponent _ x) ∈
    Finsupp.supported ℤ ℤ _ ↔ _
  exact Finsupp.mem_supported' ℤ _
/-- A basis tensor in `tutteSummand G S` lies in `tutteSummandBideg G S p` matching its degree. -/
theorem tprod_basis_mem_tutteSummandBideg (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    [Fintype (tutteSubgraph G S).ConnectedComponent]
    (a : (tutteSubgraph G S).ConnectedComponent → Bool)
    (b : Fin (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) → Bool)
    {p : ℕ × ℕ} (hp : tutteSummandPairBideg (a, b) = p) :
    ((⨂ₜ[ℤ] c, tutteAlgABasis (a c)) ⊗ₜ[ℤ] (⨂ₜ[ℤ] t, tutteAlgBBasis (b t)) :
      tutteSummand G S) ∈ tutteSummandBideg G S p := by
  rw [mem_tutteSummandBideg_iff, ← tutteTensorEquivFinsupp_symm_single,
    LinearEquiv.apply_symm_apply]
  exact fun _ hne ↦ Finsupp.single_eq_of_ne (fun h ↦ hne (h ▸ hp))
/-- Linear equivalence between `tutteSummandBideg G S p` and degree-`p` basis tensors. -/
noncomputable def tutteSummandBidegEquivFinsupp (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    [Fintype (tutteSubgraph G S).ConnectedComponent] (p : ℕ × ℕ) :
    ↥(tutteSummandBideg G S p) ≃ₗ[ℤ]
      ({ab : ((tutteSubgraph G S).ConnectedComponent → Bool) ×
        (Fin (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) → Bool) //
        tutteSummandPairBideg ab = p} →₀ ℤ) :=
  (LinearEquiv.ofEq _ _ (tutteSummandBideg_eq_comap G S p)).trans <|
    (LinearEquiv.ofSubmodule' (tutteTensorEquivFinsupp _ _) _).trans
      (Finsupp.supportedEquivFinsupp _)
instance instModuleFiniteTutteSummand (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G)) :
    Module.Finite ℤ (tutteSummand G S) :=
  let _ : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  Module.Finite.equiv (tutteTensorEquivFinsupp (tutteSubgraph G S).ConnectedComponent _).symm
instance instModuleFiniteTutteSummandBideg (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    (p : ℕ × ℕ) : Module.Finite ℤ ↥(tutteSummandBideg G S p) := inferInstance
private lemma card_boolFun_filter_true_eq (κ : Type*) [Fintype κ] [DecidableEq κ] (i : ℕ) :
    Fintype.card {a : κ → Bool // #(univ.filter fun c ↦ a c = true) = i} =
      (Fintype.card κ).choose i := by
  let eqv :
      {a : κ → Bool // #(univ.filter fun c ↦ a c = true) = i} ≃ {S : Finset κ // #S = i} :=
    { toFun := fun ⟨a, ha⟩ ↦ ⟨univ.filter fun c ↦ a c = true, ha⟩
      invFun := fun ⟨S, hS⟩ ↦ ⟨fun c ↦ decide (c ∈ S), by simpa [Finset.ext_iff] using hS⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| funext fun _ ↦ by simp
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext <| by ext _; simp }
  rw [Fintype.card_congr eqv, Fintype.card_subtype,
    show (univ.filter fun S : Finset κ ↦ #S = i) = univ.powersetCard i by ext; simp,
    card_powersetCard, card_univ]
/-- Rational rank of `tutteSummandBideg G S p`. -/
theorem tutteZRank_tutteSummandBideg (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G))
    (p : ℕ × ℕ) :
    tutteZRank ↥(tutteSummandBideg G S p) =
      (tutteSubgraph G S).componentCount.choose p.1 *
        (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))).choose p.2 := by
  classical
  let _ : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  rw [tutteZRank_congr (tutteSummandBidegEquivFinsupp G S p), tutteZRank_finsupp]
  let eqv : {ab // tutteSummandPairBideg ab = p} ≃
      {a : (tutteSubgraph G S).ConnectedComponent → Bool //
        #(univ.filter fun c ↦ a c = true) = p.1} ×
      {b : Fin (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) → Bool //
        #(univ.filter fun t ↦ b t = true) = p.2} :=
    { toFun := fun ⟨ab, hab⟩ ↦ (⟨ab.1, congrArg Prod.fst hab⟩, ⟨ab.2, congrArg Prod.snd hab⟩)
      invFun := fun ⟨a, b⟩ ↦ ⟨(a.1, b.1), Prod.ext a.2 b.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Fintype.card_congr eqv, Fintype.card_prod, card_boolFun_filter_true_eq,
    card_boolFun_filter_true_eq, Fintype.card_fin, Graph.componentCount_def,
    Nat.card_eq_fintype_card]
/-- Bigraded dimension of `tutteSummand G S` equals $(1 + x)^{k(G_S)} (1 + y)^{\beta_1(G_S)}$. -/
theorem bigradedQDim_tutteSummand (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G)) :
    bigradedQDim (fun p ↦ ↥(tutteSummandBideg G S p)) =
      (1 + MvPolynomial.X 0) ^ (tutteSubgraph G S).componentCount *
        (1 + MvPolynomial.X 1) ^ G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G))) := by
  let m := (tutteSubgraph G S).componentCount
  let n := G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))
  rw [bigradedQDim_eq_sum (S := range (m + 1) ×ˢ range (n + 1)) fun p hp ↦ by
    rw [tutteZRank_tutteSummandBideg]; simp only [mem_product, mem_range, not_and, not_lt] at hp
    by_cases hp1 : p.1 < m + 1
    · rw [Nat.choose_eq_zero_of_lt (Nat.succ_le_of_lt (hp hp1)), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]]
  simp_rw [tutteZRank_tutteSummandBideg, Nat.cast_mul, map_mul,
    add_comm (1 : MvPolynomial (Fin 2) ℝ), add_pow, Finset.sum_product, sum_mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    simp only [one_pow, mul_one, MvPolynomial.C_eq_algebraMap, map_natCast]; ring
/-- Vanishing of `tutteSummandBideg G S p` outside `p.1 ≤ V(G).ncard` and `p.2 ≤ E(G).ncard`. -/
theorem tutteSummandBideg_eq_bot_of_gt (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (S : Finset ↥E(G)) {p : ℕ × ℕ} (hp : V(G).ncard < p.1 ∨ E(G).ncard < p.2) :
    tutteSummandBideg G S p = ⊥ := by
  classical
  let _ : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  apply (tutteTensorEquivFinsupp (tutteSubgraph G S).ConnectedComponent _).injective
  rw [map_zero]; ext ab; rw [Finsupp.zero_apply]
  refine (mem_tutteSummandBideg_iff G S).mp hx ab fun hab ↦ ?_
  have hc : Fintype.card (tutteSubgraph G S).ConnectedComponent ≤ V(G).ncard := by
    rw [← Nat.card_eq_fintype_card, ← Graph.componentCount_def, ← vertexSet_tutteSubgraph G S]
    exact (tutteSubgraph G S).componentCount_le_ncard_vertexSet
  have hn : G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G))) ≤ E(G).ncard := by
    rw [← card_sub_cycleMatroid_rk_eq_nullity, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact (Nat.sub_le _ _).trans (card_le_univ S)
  have := (card_le_univ (univ.filter fun c ↦ ab.1 c = true)).trans hc
  have := le_trans (by simpa using card_le_univ (univ.filter fun t ↦ ab.2 t = true)) hn
  rcases Prod.mk.inj (hab.symm.trans (tutteSummandPairBideg_apply ab.1 ab.2)) with ⟨_, _⟩; omega
/-- The `q`-th Tutte cochain group $TC^q(G)$. -/
abbrev tutteCochainGroup (G : Graph α β) (q : ℕ) : Type _ :=
  ⨁ S : {S : Finset ↥E(G) // S.card = q}, tutteSummand G S.1
/-- The bidegree-`p` submodule `TC^{q, p}(G)` of `tutteCochainGroup G q`. -/
noncomputable def tutteCochainBideg (G : Graph α β) [Finite V(G)] (q : ℕ) (p : ℕ × ℕ) :
    Submodule ℤ (tutteCochainGroup G q) where
  carrier := {x | ∀ S, x S ∈ tutteSummandBideg G S.1 p}
  zero_mem' := fun _ ↦ zero_mem _
  add_mem' hx hy S := add_mem (hx S) (hy S)
  smul_mem' c _ hx S := Submodule.smul_mem _ c (hx S)
@[simp] theorem mem_tutteCochainBideg_iff (G : Graph α β) [Finite V(G)] (q : ℕ) (p : ℕ × ℕ)
    {x : tutteCochainGroup G q} :
    x ∈ tutteCochainBideg G q p ↔ ∀ S, x S ∈ tutteSummandBideg G S.1 p := Iff.rfl
/-- Inclusion of a bidegree-`p` summand element into `tutteCochainBideg G q p`. -/
theorem directSum_of_mem_tutteCochainBideg (G : Graph α β) [Finite V(G)] {q : ℕ} {p : ℕ × ℕ}
    [DecidableEq {T : Finset ↥E(G) // T.card = q}]
    (S : {S : Finset ↥E(G) // S.card = q}) {y : tutteSummand G S.1}
    (hy : y ∈ tutteSummandBideg G S.1 p) :
    DirectSum.of (fun T : {T : Finset ↥E(G) // T.card = q} ↦ tutteSummand G T.1) S y ∈
      tutteCochainBideg G q p := by
  intro T; by_cases h : S = T
  · subst h; simpa using hy
  · rw [DirectSum.of_eq_of_ne S T _ (Ne.symm h)]; exact zero_mem _
instance instModuleFiniteTutteCochainGroup (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (q : ℕ) : Module.Finite ℤ (tutteCochainGroup G q) := by
  classical let _ : Fintype {S : Finset ↥E(G) // S.card = q} := Fintype.ofFinite _
  exact Module.Finite.equiv (DirectSum.linearEquivFunOnFintype ℤ _ _).symm
instance instModuleFiniteTutteCochainBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (q : ℕ) (p : ℕ × ℕ) : Module.Finite ℤ ↥(tutteCochainBideg G q p) := inferInstance
/-- Rational rank of `tutteCochainBideg G q p` as the sum over `q`-element edge subsets. -/
theorem tutteZRank_tutteCochainBideg (G : Graph α β) [Finite V(G)]
    (q : ℕ) (p : ℕ × ℕ) [Fintype {S : Finset ↥E(G) // S.card = q}] :
    tutteZRank ↥(tutteCochainBideg G q p) =
      ∑ S : {S : Finset ↥E(G) // S.card = q}, tutteZRank ↥(tutteSummandBideg G S.1 p) := by
  classical
  let eEquiv := DFinsupp.equivFunOnFintype (ι := {S : Finset ↥E(G) // S.card = q})
    (β := fun S ↦ tutteSummand G S.1)
  let ePi : ↥(tutteCochainBideg G q p) ≃+
      Π S : {S : Finset ↥E(G) // S.card = q}, ↥(tutteSummandBideg G S.1 p) :=
    { toFun := fun x S ↦ ⟨x.1 S, x.2 S⟩
      invFun := fun y ↦ ⟨eEquiv.symm fun S ↦ (y S).1, fun S ↦ by
        have h : (eEquiv.symm fun S ↦ (y S).1) S = (y S).1 :=
          congr_fun (eEquiv.apply_symm_apply fun S ↦ (y S).1) S
        exact h ▸ (y S).2⟩
      left_inv := fun x ↦ Subtype.ext <| eEquiv.symm_apply_apply x.1
      right_inv := fun y ↦ funext fun S ↦ Subtype.ext <| by
        simpa [eEquiv] using congr_fun (eEquiv.apply_symm_apply fun S ↦ (y S).1) S
      map_add' := fun _ _ ↦ funext fun _ ↦ rfl }
  let eDS : (⨁ S : {S : Finset ↥E(G) // S.card = q}, ↥(tutteSummandBideg G S.1 p)) ≃+
      Π S : {S : Finset ↥E(G) // S.card = q}, ↥(tutteSummandBideg G S.1 p) :=
    { toEquiv := DFinsupp.equivFunOnFintype, map_add' := fun _ _ ↦ rfl }
  rw [tutteZRank_congr_addEquiv ePi]; symm; rw [← tutteZRank_directSum]
  exact @tutteZRank_congr_addEquiv _ _ _ (AddCommGroup.toIntModule _) _
    (AddCommGroup.toIntModule _) eDS
/-- `tutteCochainGroup G q` is `Subsingleton` when `q > E(G).ncard`. -/
theorem tutteCochainGroup_subsingleton_of_gt (G : Graph α β) [Finite E(G)] {q : ℕ}
    (hq : E(G).ncard < q) : Subsingleton (tutteCochainGroup G q) := by
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  have hEmpty : IsEmpty {S : Finset ↥E(G) // S.card = q} := ⟨fun S ↦ by
    have := card_le_univ S.1; rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] at this
    omega⟩
  exact ⟨fun _ _ ↦ DFinsupp.ext fun S ↦ hEmpty.elim S⟩
/-- `tutteCochainBideg G q p` is `⊥` when `q > E(G).ncard`, `p.1 > V(G).ncard`, or
`p.2 > E(G).ncard`. -/
theorem tutteCochainBideg_eq_bot_of_gt (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {q : ℕ} {p : ℕ × ℕ} (h : E(G).ncard < q ∨ V(G).ncard < p.1 ∨ E(G).ncard < p.2) :
    tutteCochainBideg G q p = ⊥ := by
  rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
  rcases h with hq | hp
  · have := tutteCochainGroup_subsingleton_of_gt G hq; exact Subsingleton.elim x 0
  · refine DFinsupp.ext fun S ↦ ?_
    have hxS := hx S; rwa [tutteSummandBideg_eq_bot_of_gt G S.1 hp, Submodule.mem_bot] at hxS

end CochainGroups

/-! ### 3. Tutte differentials `tutteDiffA`, `tutteDiffB`, and square-zero property -/

section TutteDifferentials
variable {α β : Type*}

private lemma prod_filter_update_tutteA {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁]
    [DecidableEq κ₂] (φ : κ₁ → κ₂) (a : κ₁ → TutteAlgA) (i : κ₁) (m : TutteAlgA) :
    (fun c₂ ↦ ∏ c₁ ∈ univ.filter (fun c₁ ↦ φ c₁ = c₂), Function.update a i m c₁) =
      Function.update (fun c₂ ↦ ∏ c₁ ∈ (univ.filter fun c₁ ↦ φ c₁ = c₂).erase i, a c₁)
        (φ i) (m * ∏ c₁ ∈ (univ.filter fun c₁ ↦ φ c₁ = φ i).erase i, a c₁) := by
  funext c₂; by_cases hc : c₂ = φ i
  · subst hc; rw [Function.update_self, ← Finset.mul_prod_erase
      (univ.filter fun c₁ ↦ φ c₁ = φ i) (Function.update a i m)
      (mem_filter.mpr ⟨mem_univ _, rfl⟩), Function.update_self]
    exact congrArg (m * ·) <| prod_congr rfl fun _ h ↦ Function.update_of_ne (ne_of_mem_erase h) _ a
  · rw [Function.update_of_ne hc]
    exact prod_congr (erase_eq_of_notMem fun h ↦ hc (mem_filter.mp h).2.symm).symm
      fun _ h ↦ Function.update_of_ne (ne_of_mem_erase h) _ a
/-- Canonical fiberwise-product merge on `⨂[ℤ] (_ : κ₁), TutteAlgA` along `φ : κ₁ → κ₂`. -/
noncomputable def tutteDiffA {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₂] (φ : κ₁ → κ₂) :
    (⨂[ℤ] (_ : κ₁), TutteAlgA) →ₗ[ℤ] (⨂[ℤ] (_ : κ₂), TutteAlgA) := by
  classical
  exact PiTensorProduct.lift
    { toFun := fun a ↦ ⨂ₜ[ℤ] c₂, ∏ c₁ ∈ univ.filter (fun c₁ ↦ φ c₁ = c₂), a c₁
      map_update_add' := fun a i x y ↦ by
        simp_rw [prod_filter_update_tutteA, add_mul]
        exact (PiTensorProduct.tprod ℤ (s := fun _ : κ₂ ↦ TutteAlgA)).map_update_add _ (φ i) _ _
      map_update_smul' := fun a i r x ↦ by
        simp_rw [prod_filter_update_tutteA, smul_mul_assoc]
        exact (PiTensorProduct.tprod ℤ (s := fun _ : κ₂ ↦ TutteAlgA)).map_update_smul
          _ (φ i) r _ }
@[simp] theorem tutteDiffA_tprod {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₂] (φ : κ₁ → κ₂)
    (a : κ₁ → TutteAlgA) :
    tutteDiffA φ (⨂ₜ[ℤ] c₁, a c₁) =
      ⨂ₜ[ℤ] c₂, ∏ c₁ ∈ univ.filter (fun c₁ ↦ φ c₁ = c₂), a c₁ := by
  unfold tutteDiffA; rw [PiTensorProduct.lift.tprod]; rfl
private lemma tutteDiffA_congr_inst {κ₁ κ₂ : Type*} {instF₁ instF₂ : Fintype κ₁}
    {instD₁ instD₂ : DecidableEq κ₂} (φ : κ₁ → κ₂) :
    @tutteDiffA κ₁ κ₂ instF₁ instD₁ φ = @tutteDiffA κ₁ κ₂ instF₂ instD₂ φ := by
  obtain rfl := Subsingleton.elim instF₁ instF₂; obtain rfl := Subsingleton.elim instD₁ instD₂; rfl
theorem tutteDiffA_id (κ : Type*) [Fintype κ] [DecidableEq κ] :
    tutteDiffA (id : κ → κ) = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun a ↦ ?_)
  change tutteDiffA id (⨂ₜ[ℤ] c, a c) = ⨂ₜ[ℤ] c, a c; rw [tutteDiffA_tprod]
  exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₂ ↦ by
    rw [show (univ.filter fun c₁ : κ ↦ id c₁ = c₂) = {c₂} by ext; simp [eq_comm], prod_singleton]
theorem tutteDiffA_comp {κ₁ κ₂ κ₃ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [DecidableEq κ₃] (φ : κ₁ → κ₂) (ψ : κ₂ → κ₃) :
    (tutteDiffA ψ).comp (tutteDiffA φ) = tutteDiffA (ψ ∘ φ) := by
  classical
  refine PiTensorProduct.ext (MultilinearMap.ext fun a ↦ ?_)
  change tutteDiffA ψ (tutteDiffA φ (⨂ₜ[ℤ] c₁, a c₁)) = tutteDiffA (ψ ∘ φ) (⨂ₜ[ℤ] c₁, a c₁)
  rw [tutteDiffA_tprod, tutteDiffA_tprod, tutteDiffA_tprod]
  refine congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₃ ↦ ?_
  rw [show (univ.filter fun c₁ : κ₁ ↦ (ψ ∘ φ) c₁ = c₃) =
      (univ.filter fun c₂ : κ₂ ↦ ψ c₂ = c₃).biUnion
        (fun c₂ ↦ univ.filter fun c₁ : κ₁ ↦ φ c₁ = c₂) by ext; simp, prod_biUnion]
  exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
theorem tutteDiffA_of_bijective {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₂] {φ : κ₁ → κ₂}
    (hφ : Function.Bijective φ) (a : κ₁ → TutteAlgA) :
    tutteDiffA φ (⨂ₜ[ℤ] c₁, a c₁) = ⨂ₜ[ℤ] c₂, a ((Equiv.ofBijective φ hφ).symm c₂) := by
  rw [tutteDiffA_tprod]; refine congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₂ ↦ ?_
  let e := Equiv.ofBijective φ hφ
  rw [show univ.filter (fun c₁ ↦ φ c₁ = c₂) = {e.symm c₂} by
    ext c₁; simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h ↦ e.injective (h.trans (e.apply_symm_apply c₂).symm),
      fun h ↦ h ▸ e.apply_symm_apply c₂⟩, prod_singleton]
theorem tutteDiffA_of_mergePair {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [DecidableEq κ₂]
    {φ : κ₁ → κ₂} {cₓ cᵧ : κ₁} {d₀ : κ₂} (hne : cₓ ≠ cᵧ)
    (h₀ : univ.filter (fun c₁ ↦ φ c₁ = d₀) = {cₓ, cᵧ})
    (hother : ∀ c₂ ≠ d₀, ∃! c₁, φ c₁ = c₂) (a : κ₁ → TutteAlgA) :
    tutteDiffA φ (⨂ₜ[ℤ] c₁, a c₁) =
      ⨂ₜ[ℤ] c₂, if h : c₂ = d₀ then a cₓ * a cᵧ else a (hother c₂ h).choose := by
  rw [tutteDiffA_tprod]; refine congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₂ ↦ ?_
  by_cases hc : c₂ = d₀
  · subst hc; simp only [↓reduceDIte, h₀, prod_pair hne]
  · simp only [hc, ↓reduceDIte]
    rw [show univ.filter (fun c₁ ↦ φ c₁ = c₂) = {(hother c₂ hc).choose} by
      ext c₁; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h ↦ (hother c₂ hc).choose_spec.2 c₁ h, fun h ↦ h ▸ (hother c₂ hc).choose_spec.1⟩,
      prod_singleton]
private theorem tutteAlgAX_pow_eq (n : ℕ) : (tutteAlgAX ^ n : TutteAlgA) =
    if n = 0 then tutteAlgABasis false else if n = 1 then tutteAlgABasis true else 0 := by
  rcases n with _ | _ | k
  · simp
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show k + 1 + 1 ≠ 1 by omega]
    have h2 : tutteAlgAX * tutteAlgAX = 0 := by simpa [sq] using tutteAlgAX_sq
    calc tutteAlgAX ^ (k + 1 + 1) = tutteAlgAX ^ k * (tutteAlgAX * tutteAlgAX) := by ring
      _ = 0 := by rw [h2, mul_zero]
theorem tutteDiffA_basis_tprod {κ₁ κ₂ : Type*} [Fintype κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (φ : κ₁ → κ₂) (a : κ₁ → Bool) :
    tutteDiffA φ (⨂ₜ[ℤ] c₁, tutteAlgABasis (a c₁)) = 0 ∨
      ∃ a' : κ₂ → Bool,
        tutteDiffA φ (⨂ₜ[ℤ] c₁, tutteAlgABasis (a c₁)) = (⨂ₜ[ℤ] c₂, tutteAlgABasis (a' c₂)) ∧
          #(univ.filter fun c₂ ↦ a' c₂ = true) = #(univ.filter fun c₁ ↦ a c₁ = true) := by
  classical
  rw [tutteDiffA_tprod]
  let F : κ₂ → Finset κ₁ := fun c₂ ↦ univ.filter fun c₁ ↦ φ c₁ = c₂ ∧ a c₁ = true
  have hprod (c₂ : κ₂) : (∏ c₁ ∈ univ.filter (fun c₁ ↦ φ c₁ = c₂), tutteAlgABasis (a c₁)) =
      tutteAlgAX ^ #(F c₂) := by
    rw [← prod_filter_mul_prod_filter_not (univ.filter fun c₁ ↦ φ c₁ = c₂) (fun c₁ ↦ a c₁ = true),
      show (univ.filter fun c₁ ↦ φ c₁ = c₂).filter (fun c₁ ↦ a c₁ = true) = F c₂ by ext; simp [F],
      show (∏ c₁ ∈ F c₂, tutteAlgABasis (a c₁)) = tutteAlgAX ^ #(F c₂) by
        rw [← prod_const (s := F c₂) tutteAlgAX]
        exact prod_congr rfl fun c₁ hc₁ ↦ by simp [(mem_filter.mp hc₁).2.2],
      prod_eq_one fun c₁ hc₁ ↦ by simp [(Bool.eq_false_iff.mpr (mem_filter.mp hc₁).2)], mul_one]
  simp_rw [hprod, tutteAlgAX_pow_eq]
  by_cases hle : ∀ c₂ : κ₂, #(F c₂) ≤ 1
  · refine Or.inr ⟨fun c₂ ↦ decide (#(F c₂) = 1),
      congrArg (PiTensorProduct.tprod ℤ) <| funext fun c₂ ↦ ?_, ?_⟩
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle c₂) with h0 | h1 <;> [simp [h0]; simp [h1]]
    · have hsum : ∑ c₂ : κ₂, #(F c₂) = #(univ.filter fun c₁ ↦ a c₁ = true) := by
        rw [← card_biUnion (fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
          hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1))]
        congr 1; ext; simp [F]
      rw [← hsum, card_filter]; refine sum_congr rfl fun c₂ _ ↦ ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hle c₂) with h0 | h1 <;> [simp [h0]; simp [h1]]
  · push Not at hle; obtain ⟨c₂, hc₂⟩ := hle
    exact Or.inl <| (PiTensorProduct.tprod ℤ).map_coord_zero c₂
      (by have h0 : #(F c₂) ≠ 0 := by omega
          have h1 : #(F c₂) ≠ 1 := by omega
          simp [h0, h1])
private lemma update_extendOne {n₁ n₂ : ℕ} [DecidableEq (Fin n₁)] (h : n₁ ≤ n₂)
    (b : Fin n₁ → TutteAlgB) (i : Fin n₁) (v : TutteAlgB) :
    (fun j : Fin n₂ ↦ if hj : j.1 < n₁ then Function.update b i v ⟨j.1, hj⟩ else 1) =
      Function.update (fun j : Fin n₂ ↦ if hj : j.1 < n₁ then b ⟨j.1, hj⟩ else 1)
        ⟨i.1, lt_of_lt_of_le i.2 h⟩ v := by
  funext j; by_cases hj0 : j = ⟨i.1, lt_of_lt_of_le i.2 h⟩
  · subst hj0; simp [i.2]
  · rw [Function.update_of_ne hj0]; split_ifs with hj
    · exact Function.update_of_ne
        (fun (e : (⟨j.1, hj⟩ : Fin n₁) = i) ↦ hj0 (Fin.ext (congrArg (Fin.val (n := n₁)) e))) v b
    · rfl
/-- Canonical extension map `(⨂[ℤ] (_ : Fin n₁), TutteAlgB) →ₗ[ℤ] (⨂[ℤ] (_ : Fin n₂), TutteAlgB)`
for `n₁ ≤ n₂`, padding new positions with `1 : TutteAlgB` of bidegree `(0, 0)`. -/
noncomputable def tutteDiffB {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (⨂[ℤ] (_ : Fin n₁), TutteAlgB) →ₗ[ℤ] (⨂[ℤ] (_ : Fin n₂), TutteAlgB) :=
  PiTensorProduct.lift
    { toFun := fun b ↦ ⨂ₜ[ℤ] j : Fin n₂, if hj : j.1 < n₁ then b ⟨j.1, hj⟩ else 1
      map_update_add' := fun b i x y ↦ by
        rw [update_extendOne h b i (x + y), update_extendOne h b i x, update_extendOne h b i y]
        exact (PiTensorProduct.tprod ℤ (s := fun _ : Fin n₂ ↦ TutteAlgB)).map_update_add
          _ ⟨i.1, lt_of_lt_of_le i.2 h⟩ x y
      map_update_smul' := fun b i r x ↦ by
        rw [update_extendOne h b i (r • x), update_extendOne h b i x]
        exact (PiTensorProduct.tprod ℤ (s := fun _ : Fin n₂ ↦ TutteAlgB)).map_update_smul
          _ ⟨i.1, lt_of_lt_of_le i.2 h⟩ r x }
@[simp] theorem tutteDiffB_tprod {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (b : Fin n₁ → TutteAlgB) :
    tutteDiffB h (⨂ₜ[ℤ] i, b i) = ⨂ₜ[ℤ] j : Fin n₂, if hj : j.1 < n₁ then b ⟨j.1, hj⟩ else 1 :=
  PiTensorProduct.lift.tprod b
theorem tutteDiffB_refl (n : ℕ) : tutteDiffB (le_refl n) = LinearMap.id := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)
  change tutteDiffB (le_refl n) (⨂ₜ[ℤ] i, b i) = ⨂ₜ[ℤ] i, b i; rw [tutteDiffB_tprod]
  exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun i ↦ by simp [i.2]
theorem tutteDiffB_comp {n₀ n₁ n₂ : ℕ} (h₀₁ : n₀ ≤ n₁) (h₁₂ : n₁ ≤ n₂) :
    (tutteDiffB h₁₂).comp (tutteDiffB h₀₁) = tutteDiffB (h₀₁.trans h₁₂) := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun b ↦ ?_)
  change tutteDiffB h₁₂ (tutteDiffB h₀₁ (⨂ₜ[ℤ] i, b i)) =
    tutteDiffB (h₀₁.trans h₁₂) (⨂ₜ[ℤ] i, b i)
  rw [tutteDiffB_tprod, tutteDiffB_tprod, tutteDiffB_tprod]
  refine congrArg (PiTensorProduct.tprod ℤ) <| funext fun k ↦ ?_
  by_cases hk₀ : k.1 < n₀
  · simp [hk₀, lt_of_lt_of_le hk₀ h₀₁]
  · by_cases hk₁ : k.1 < n₁ <;> simp [hk₀, hk₁]
theorem tutteDiffB_succ_tprod (n : ℕ) (b : Fin n → TutteAlgB) :
    tutteDiffB (Nat.le_succ n) (⨂ₜ[ℤ] i, b i) =
      ⨂ₜ[ℤ] j : Fin (n + 1), Fin.snoc (α := fun _ ↦ TutteAlgB) b 1 j := by
  rw [tutteDiffB_tprod]
  exact congrArg (PiTensorProduct.tprod ℤ)
    (funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp [i.2]) j)
theorem tutteDiffB_basis_tprod {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (b : Fin n₁ → Bool) :
    ∃ b' : Fin n₂ → Bool,
      tutteDiffB h (⨂ₜ[ℤ] i, tutteAlgBBasis (b i)) = (⨂ₜ[ℤ] j, tutteAlgBBasis (b' j)) ∧
        #(univ.filter fun j ↦ b' j = true) = #(univ.filter fun i ↦ b i = true) := by
  let b' : Fin n₂ → Bool := fun j ↦ if hj : j.1 < n₁ then b ⟨j.1, hj⟩ else false
  refine ⟨b', ?_, ?_⟩
  · rw [tutteDiffB_tprod]; exact congrArg (PiTensorProduct.tprod ℤ) <| funext fun j ↦ by
      by_cases hj : j.1 < n₁ <;> simp [b', hj]
  · rw [show (univ.filter fun j : Fin n₂ ↦ b' j = true) =
        (univ.filter fun i : Fin n₁ ↦ b i = true).map ⟨Fin.castLE h, Fin.castLE_injective h⟩ by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun hj ↦ if hlt : j.1 < n₁ then ⟨⟨j.1, hlt⟩, by simpa [b', hlt] using hj, rfl⟩
        else by simp [b', hlt] at hj, fun ⟨i, hi, he⟩ ↦ by rw [← he]; simp [b', i.2, hi]⟩,
      card_map]
private noncomputable def tutteTensorMap {κ₁ κ₂ : Type*} {n₁ n₂ : ℕ}
    (f : (⨂[ℤ] (_ : κ₁), TutteAlgA) →ₗ[ℤ] (⨂[ℤ] (_ : κ₂), TutteAlgA))
    (g : (⨂[ℤ] (_ : Fin n₁), TutteAlgB) →ₗ[ℤ] (⨂[ℤ] (_ : Fin n₂), TutteAlgB)) :
    TutteTensor κ₁ n₁ →ₗ[ℤ] TutteTensor κ₂ n₂ :=
  (TensorProduct.map f g).toAddMonoidHom.toIntLinearMap
@[simp] private lemma tutteTensorMap_tmul {κ₁ κ₂ : Type*} {n₁ n₂ : ℕ}
    (f : (⨂[ℤ] (_ : κ₁), TutteAlgA) →ₗ[ℤ] (⨂[ℤ] (_ : κ₂), TutteAlgA))
    (g : (⨂[ℤ] (_ : Fin n₁), TutteAlgB) →ₗ[ℤ] (⨂[ℤ] (_ : Fin n₂), TutteAlgB))
    (a : ⨂[ℤ] (_ : κ₁), TutteAlgA) (b : ⨂[ℤ] (_ : Fin n₁), TutteAlgB) :
    tutteTensorMap f g (a ⊗ₜ[ℤ] b) = f a ⊗ₜ[ℤ] g b := TensorProduct.map_tmul f g a b
private lemma tutteTensor_linearMap_ext {κ : Type*} {n : ℕ} {P : Type*} [AddCommMonoid P]
    [Module ℤ P] {g h : TutteTensor κ n →ₗ[ℤ] P}
    (hxy : ∀ a b, g (a ⊗ₜ[ℤ] b) = h (a ⊗ₜ[ℤ] b)) : g = h :=
  LinearMap.ext fun z ↦ by induction z using TensorProduct.inductionOn with
    | tmul a b => exact hxy a b | add _ _ hx hy => rw [map_add, map_add, hx, hy]
/-- Canonical `ℤ`-linear edge-inclusion map `tutteSummand G S₁ →ₗ[ℤ] tutteSummand G S₂`. -/
noncomputable def tutteSubgraphDiff (G : Graph α β) [Finite V(G)] {S₁ S₂ : Finset ↥E(G)}
    (hS : S₁ ⊆ S₂) : tutteSummand G S₁ →ₗ[ℤ] tutteSummand G S₂ :=
  let _ : Fintype (tutteSubgraph G S₁).ConnectedComponent := Fintype.ofFinite _
  let _ : DecidableEq (tutteSubgraph G S₂).ConnectedComponent := Classical.decEq _
  tutteTensorMap (tutteDiffA (Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G hS)))
    (tutteDiffB (cycleMatroid_nullity_mono_finset G hS))
@[simp] theorem tutteSubgraphDiff_tmul (G : Graph α β) [Finite V(G)] {S₁ S₂ : Finset ↥E(G)}
    [Fintype (tutteSubgraph G S₁).ConnectedComponent]
    [DecidableEq (tutteSubgraph G S₂).ConnectedComponent] (hS : S₁ ⊆ S₂)
    (a : ⨂[ℤ] (_ : (tutteSubgraph G S₁).ConnectedComponent), TutteAlgA)
    (b : ⨂[ℤ] (_ : Fin (G.cycleMatroid.nullity (Subtype.val '' (S₁ : Set ↥E(G))))), TutteAlgB) :
    tutteSubgraphDiff G hS (a ⊗ₜ[ℤ] b) =
      tutteDiffA (Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G hS)) a ⊗ₜ[ℤ]
        tutteDiffB (cycleMatroid_nullity_mono_finset G hS) b := by
  rw [tutteSubgraphDiff, tutteTensorMap_tmul, tutteDiffA_congr_inst]
theorem tutteSubgraphDiff_refl (G : Graph α β) [Finite V(G)] (S : Finset ↥E(G)) :
    tutteSubgraphDiff G (Subset.refl S) = LinearMap.id := by
  classical
  let _ : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  refine tutteTensor_linearMap_ext fun a b ↦ ?_
  rw [tutteSubgraphDiff_tmul, show Graph.ConnectedComponent.mapOfLE
      (tutteSubgraph_mono G (Subset.refl S)) = id from funext fun C ↦ by
        obtain ⟨x, hx⟩ := C.property.nonempty
        rw [C.eq_connectedComponentOf hx, Graph.ConnectedComponent.mapOfLE_connectedComponentOf]
        rfl, tutteDiffA_id, tutteDiffB_refl]; rfl
theorem tutteSubgraphDiff_comp (G : Graph α β) [Finite V(G)] {S₀ S₁ S₂ : Finset ↥E(G)}
    (h₀₁ : S₀ ⊆ S₁) (h₁₂ : S₁ ⊆ S₂) :
    (tutteSubgraphDiff G h₁₂).comp (tutteSubgraphDiff G h₀₁) =
      tutteSubgraphDiff G (h₀₁.trans h₁₂) := by
  classical
  let _ : Fintype (tutteSubgraph G S₀).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (tutteSubgraph G S₁).ConnectedComponent := Fintype.ofFinite _
  refine tutteTensor_linearMap_ext fun a b ↦ ?_
  simp only [LinearMap.comp_apply, tutteSubgraphDiff_tmul, ← LinearMap.comp_apply (tutteDiffA _),
    ← LinearMap.comp_apply (tutteDiffB _), tutteDiffA_comp, tutteDiffB_comp]
  rw [show Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G h₁₂) ∘
      Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G h₀₁) =
      Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G (h₀₁.trans h₁₂)) from funext fun C ↦
        by obtain ⟨x, hx⟩ := C.property.nonempty
           simp_rw [Function.comp_apply, C.eq_connectedComponentOf hx,
             Graph.ConnectedComponent.mapOfLE_connectedComponentOf]]
/-- `tutteSubgraphDiff` preserves bidegree submodules. -/
theorem tutteSubgraphDiff_mem_tutteSummandBideg (G : Graph α β) [Finite V(G)]
    {S₁ S₂ : Finset ↥E(G)} (hS : S₁ ⊆ S₂) {p : ℕ × ℕ} {x : tutteSummand G S₁}
    (hx : x ∈ tutteSummandBideg G S₁ p) :
    tutteSubgraphDiff G hS x ∈ tutteSummandBideg G S₂ p := by
  classical
  let _ : Fintype (tutteSubgraph G S₁).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (tutteSubgraph G S₂).ConnectedComponent := Fintype.ofFinite _
  let e := tutteTensorEquivFinsupp (tutteSubgraph G S₁).ConnectedComponent
    (G.cycleMatroid.nullity (Subtype.val '' (S₁ : Set ↥E(G))))
  have hx_repr : x = ∑ ab ∈ (e x).support, (e x) ab •
      ((⨂ₜ[ℤ] c, tutteAlgABasis (ab.1 c)) ⊗ₜ[ℤ] (⨂ₜ[ℤ] t, tutteAlgBBasis (ab.2 t))) := by
    conv_lhs => rw [← e.symm_apply_apply x, ← Finsupp.sum_single (e x), Finsupp.sum]
    rw [map_sum]; exact sum_congr rfl fun ab _ ↦ by
      rw [← mul_one ((e x) ab), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
        tutteTensorEquivFinsupp_symm_single, smul_eq_mul, mul_one]
  rw [hx_repr, map_sum]; refine Submodule.sum_mem _ fun ab hab ↦ ?_
  rw [map_smul]; refine Submodule.smul_mem _ _ ?_
  have hab_bideg : tutteSummandPairBideg ab = p := by
    by_contra hne
    exact Finsupp.mem_support_iff.mp hab ((mem_tutteSummandBideg_iff G S₁).mp hx ab hne)
  rw [tutteSubgraphDiff_tmul]
  rcases tutteDiffA_basis_tprod
      (Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G hS)) ab.1 with h0 | ⟨a', ha', hca⟩
  · rw [h0, TensorProduct.zero_tmul]; exact zero_mem _
  · obtain ⟨b', hb', hcb⟩ := tutteDiffB_basis_tprod (cycleMatroid_nullity_mono_finset G hS) ab.2
    rw [ha', hb']; exact tprod_basis_mem_tutteSummandBideg G S₂ a' b'
      (by rw [tutteSummandPairBideg_apply, hca, hcb]; exact hab_bideg)
/-- Elementary edge differential `td_S^e : tutteSummand G S →ₗ[ℤ] tutteSummand G (insert e S)`. -/
noncomputable def tutteEdgeDiff (G : Graph α β) [Finite V(G)] [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) (e : ↥E(G)) : tutteSummand G S →ₗ[ℤ] tutteSummand G (insert e S) :=
  tutteSubgraphDiff G (Finset.subset_insert e S)
theorem tutteEdgeDiff_def (G : Graph α β) [Finite V(G)] [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) (e : ↥E(G)) :
    tutteEdgeDiff G S e = tutteSubgraphDiff G (Finset.subset_insert e S) := by rfl
private lemma tutteEdgeDiff_comp_apply (G : Graph α β) [Finite V(G)] [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) (e₁ e₂ : ↥E(G)) (x : tutteSummand G S) :
    tutteEdgeDiff G (insert e₁ S) e₂ (tutteEdgeDiff G S e₁ x) =
      tutteSubgraphDiff G ((subset_insert e₁ S).trans (subset_insert e₂ (insert e₁ S))) x := by
  rw [tutteEdgeDiff_def, tutteEdgeDiff_def, ← LinearMap.comp_apply, tutteSubgraphDiff_comp]
/-- Bridge case: `tutteEdgeDiff` merges the two component factors of `TutteAlgA` and reindexes
`B^{\otimes n}`. -/
theorem tutteEdgeDiff_case_bridge (G : Graph α β) [Finite V(G)] [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) {e : ↥E(G)} (he : e ∉ S)
    (hb : (tutteSubgraph G (insert e S)).IsBridge e.1)
    [DecidableEq (tutteSubgraph G (insert e S)).ConnectedComponent]
    {x y : α} (hlink : G.IsLink e.1 x y) (a : (tutteSubgraph G S).ConnectedComponent → TutteAlgA)
    (b : Fin (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) → TutteAlgB) :
    ∃ (cₓ cᵧ : (tutteSubgraph G S).ConnectedComponent)
      (d₀ : (tutteSubgraph G (insert e S)).ConnectedComponent), cₓ ≠ cᵧ ∧
      ∃ (hother : ∀ d ≠ d₀, ∃! c,
        Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G (Finset.subset_insert e S)) c = d),
      tutteEdgeDiff G S e ((⨂ₜ[ℤ] c, a c) ⊗ₜ[ℤ] (⨂ₜ[ℤ] t, b t)) =
        (⨂ₜ[ℤ] d, if h : d = d₀ then a cₓ * a cᵧ else a (hother d h).choose) ⊗ₜ[ℤ]
          (tutteDiffB (cycleMatroid_nullity_mono_finset G (Finset.subset_insert e S))
            (⨂ₜ[ℤ] t, b t)) := by
  classical
  let _ : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  let H := tutteSubgraph G S; let H' := tutteSubgraph G (insert e S)
  let hle := tutteSubgraph_mono G (Finset.subset_insert e S)
  have hxH : x ∈ V(H) := vertexSet_tutteSubgraph G S ▸ hlink.left_mem
  have hyH : y ∈ V(H) := vertexSet_tutteSubgraph G S ▸ hlink.right_mem
  have hxH' : x ∈ V(H') := vertexSet_tutteSubgraph G (insert e S) ▸ hlink.left_mem
  let cₓ := H.connectedComponentOf x hxH; let cᵧ := H.connectedComponentOf y hyH
  let d₀ := H'.connectedComponentOf x hxH'
  have hlink' : H'.IsLink e.1 x y := by
    dsimp only [H']; rw [tutteSubgraph_def, Graph.restrict_isLink]; exact ⟨by simp, hlink⟩
  have hne : cₓ ≠ cᵧ := fun heq ↦ ((isBridge_tutteSubgraph_insert_iff G S he hlink).mp hb)
    ((H.connectedComponentOf_eq_connectedComponentOf_iff hxH hyH).mp heq)
  have hmap_x : Graph.ConnectedComponent.mapOfLE hle cₓ = d₀ :=
    Graph.ConnectedComponent.mapOfLE_connectedComponentOf hle _
  have hmap_y : Graph.ConnectedComponent.mapOfLE hle cᵧ = d₀ := by
    rw [Graph.ConnectedComponent.mapOfLE_connectedComponentOf hle]
    exact (H'.connectedComponentOf_eq_connectedComponentOf_iff
      (vertexSet_tutteSubgraph G (insert e S) ▸ hlink.right_mem) hxH').mpr hlink'.reachable.symm
  have hdel : H'.deleteEdges {e.1} = H := tutteSubgraph_insert_deleteEdges G S he
  have h₀ : univ.filter (fun c ↦ Graph.ConnectedComponent.mapOfLE hle c = d₀) = {cₓ, cᵧ} := by
    ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun hcd ↦ ?_, by rintro (rfl | rfl) <;> [exact hmap_x; exact hmap_y]⟩
    obtain ⟨z, hz⟩ := c.property.nonempty; have hzH : z ∈ V(H) := c.property.le.vertexSet_mono hz
    have hxz : H'.Reachable x z := by
      rw [← H'.mem_vertexSet_connectedComponentOf_iff hxH']; change z ∈ V(d₀.1); rw [← hcd]
      exact Graph.ConnectedComponent.mem_vertexSet_mapOfLE hle c hz
    rcases (by simpa [hdel] using hlink'.reachable_iff_reachable_deleteEdges_or.mp hxz :
        H.Reachable x z ∨ H.Reachable y z) with hxz' | hyz'
    · exact Or.inl ((c.eq_connectedComponentOf hz).trans
        ((H.connectedComponentOf_eq_connectedComponentOf_iff hzH hxH).mpr hxz'.symm))
    · exact Or.inr ((c.eq_connectedComponentOf hz).trans
        ((H.connectedComponentOf_eq_connectedComponentOf_iff hzH hyH).mpr hyz'.symm))
  have hother : ∀ d ≠ d₀, ∃! c, Graph.ConnectedComponent.mapOfLE hle c = d := by
    intro d hd; obtain ⟨z, hz⟩ := d.property.nonempty
    have hzH' : z ∈ V(H') := d.property.le.vertexSet_mono hz
    have hzH : z ∈ V(H) :=
      vertexSet_tutteSubgraph G S ▸ (vertexSet_tutteSubgraph G (insert e S) ▸ hzH')
    refine ⟨H.connectedComponentOf z hzH, ?_, fun c hc ↦ ?_⟩
    · dsimp only [H, H'] at hle ⊢; rw [Graph.ConnectedComponent.mapOfLE_connectedComponentOf hle]
      exact (d.eq_connectedComponentOf hz).symm
    · obtain ⟨w, hw⟩ := c.property.nonempty; have hwH := c.property.le.vertexSet_mono hw
      have hzw' : H'.Reachable z w := (H'.mem_vertexSet_connectedComponentOf_iff hzH').mp
        ((d.eq_connectedComponentOf hz) ▸
          (hc ▸ Graph.ConnectedComponent.mem_vertexSet_mapOfLE hle c hw))
      have hzx : ¬ H'.Reachable x z := fun hxz ↦ hd <| d.eq_connectedComponentOf hz ▸
        (H'.connectedComponentOf_eq_connectedComponentOf_iff hzH' hxH').mpr hxz.symm
      have hzw : H.Reachable z w := by
        have hor := hlink'.reachable_deleteEdges_or_reachable hzw'
        rw [hdel] at hor; exact hor.resolve_right fun hzx' ↦ hzx hzx'.symm
      exact (c.eq_connectedComponentOf hw).trans
        ((H.connectedComponentOf_eq_connectedComponentOf_iff hwH hzH).mpr hzw.symm)
  exact ⟨cₓ, cᵧ, d₀, hne, hother, by
    rw [tutteEdgeDiff_def, tutteSubgraphDiff_tmul, tutteDiffA_of_mergePair hne h₀ hother a]⟩
/-- Cycle case: `tutteEdgeDiff` acts as a bijection on `⨂ TutteAlgA` and extends `B^{\otimes n}`
by `1`. -/
theorem tutteEdgeDiff_case_cycle (G : Graph α β) [Finite V(G)] [DecidableEq ↥E(G)]
    (S : Finset ↥E(G)) {e : ↥E(G)} (he : e ∉ S)
    (hnb : ¬ (tutteSubgraph G (insert e S)).IsBridge e.1)
    (a : (tutteSubgraph G S).ConnectedComponent → TutteAlgA)
    (b : Fin (G.cycleMatroid.nullity (Subtype.val '' (S : Set ↥E(G)))) → TutteAlgB) :
    ∃ hbij : Function.Bijective
        (Graph.ConnectedComponent.mapOfLE (tutteSubgraph_mono G (Finset.subset_insert e S))),
      tutteEdgeDiff G S e ((⨂ₜ[ℤ] c, a c) ⊗ₜ[ℤ] (⨂ₜ[ℤ] t, b t)) =
        (⨂ₜ[ℤ] d, a ((Equiv.ofBijective _ hbij).symm d)) ⊗ₜ[ℤ]
          (tutteDiffB (cycleMatroid_nullity_mono_finset G (Finset.subset_insert e S))
            (⨂ₜ[ℤ] t, b t)) := by
  classical
  let _ : Fintype (tutteSubgraph G S).ConnectedComponent := Fintype.ofFinite _
  let H := tutteSubgraph G S; let H' := tutteSubgraph G (insert e S)
  let hle := tutteSubgraph_mono G (Finset.subset_insert e S)
  have hdel : H'.deleteEdges {e.1} = H := tutteSubgraph_insert_deleteEdges G S he
  have hbij : Function.Bijective (Graph.ConnectedComponent.mapOfLE hle) := by
    refine ⟨fun c₁ c₂ heq ↦ ?_, fun d ↦ ?_⟩
    · obtain ⟨x, hx⟩ := c₁.property.nonempty; obtain ⟨y, hy⟩ := c₂.property.nonempty
      have hxH := c₁.property.le.vertexSet_mono hx; have hyH := c₂.property.le.vertexSet_mono hy
      have hxH' : x ∈ V(H') :=
        vertexSet_tutteSubgraph G (insert e S) ▸ (vertexSet_tutteSubgraph G S ▸ hxH)
      have hxy' : H'.Reachable x y := by
        have hyD := heq ▸ Graph.ConnectedComponent.mem_vertexSet_mapOfLE hle c₂ hy
        rwa [(Graph.ConnectedComponent.mapOfLE hle c₁).eq_connectedComponentOf
          (Graph.ConnectedComponent.mem_vertexSet_mapOfLE hle c₁ hx),
          H'.mem_vertexSet_connectedComponentOf_iff hxH'] at hyD
      have hxy : H.Reachable x y :=
        hdel ▸ (Graph.reachable_deleteEdges_iff_of_not_isBridge hnb).mpr hxy'
      exact (c₁.eq_connectedComponentOf hx).trans
        (((H.connectedComponentOf_eq_connectedComponentOf_iff hxH hyH).mpr hxy).trans
          (c₂.eq_connectedComponentOf hy).symm)
    · obtain ⟨x, hx⟩ := d.property.nonempty
      have hxH : x ∈ V(H) := vertexSet_tutteSubgraph G S ▸
        (vertexSet_tutteSubgraph G (insert e S) ▸ d.property.le.vertexSet_mono hx)
      refine ⟨H.connectedComponentOf x hxH, ?_⟩
      dsimp only [H, H'] at hle ⊢; rw [Graph.ConnectedComponent.mapOfLE_connectedComponentOf hle]
      exact (d.eq_connectedComponentOf hx).symm
  exact ⟨hbij, by rw [tutteEdgeDiff_def, tutteSubgraphDiff_tmul, tutteDiffA_of_bijective hbij a]⟩
/-- Sign exponent $n(\epsilon) = \#\{e' \in S \mid s(e') < s(e)\}$ for adding edge `e` to `S`. -/
def tutteEdgeSignCount {Ω : Type*} [LinearOrder Ω] (G : Graph α β) (s : ↥E(G) ≃ Ω)
    (S : Finset ↥E(G)) (e : ↥E(G)) : ℕ := #(S.filter fun e' ↦ s e' < s e)
theorem tutteEdgeSignCount_def {Ω : Type*} [LinearOrder Ω] (G : Graph α β) (s : ↥E(G) ≃ Ω)
    (S : Finset ↥E(G)) (e : ↥E(G)) :
    tutteEdgeSignCount G s S e = #(S.filter fun e' ↦ s e' < s e) := by rfl
private lemma tutteEdgeSignCount_antidiag {Ω : Type*} [LinearOrder Ω] (G : Graph α β)
    [DecidableEq ↥E(G)] (s : ↥E(G) ≃ Ω) (S : Finset ↥E(G)) {e₁ e₂ : ↥E(G)}
    (he₁ : e₁ ∉ S) (hlt : s e₁ < s e₂) :
    (-1 : ℤ) ^ tutteEdgeSignCount G s S e₁ * (-1 : ℤ) ^ tutteEdgeSignCount G s (insert e₁ S) e₂ =
      -((-1 : ℤ) ^ tutteEdgeSignCount G s S e₂ *
        (-1 : ℤ) ^ tutteEdgeSignCount G s (insert e₂ S) e₁) := by
  have h1 : (insert e₁ S).filter (fun e' ↦ s e' < s e₂) =
      insert e₁ (S.filter (fun e' ↦ s e' < s e₂)) := by
    simp [filter_insert, hlt]
  have h2 : (insert e₂ S).filter (fun e' ↦ s e' < s e₁) = S.filter (fun e' ↦ s e' < s e₁) := by
    simp [filter_insert, not_lt_of_gt hlt]
  have hnot1 : e₁ ∉ S.filter (fun e' ↦ s e' < s e₂) := fun h ↦ he₁ (mem_filter.mp h).1
  simp only [tutteEdgeSignCount_def, h1, h2, Finset.card_insert_of_notMem hnot1, pow_succ]; ring
/-- The Tutte differential $td^q : TC^q(G(s)) \to TC^{q+1}(G(s))$. -/
noncomputable def tutteDifferential (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (q : ℕ) :
    tutteCochainGroup G q →ₗ[ℤ] tutteCochainGroup G (q + 1) := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  exact DirectSum.toModule ℤ _ _ fun S : {S : Finset ↥E(G) // S.card = q} ↦
    ∑ e : {e : ↥E(G) // e ∉ S.1}, (-1 : ℤ) ^ tutteEdgeSignCount G s S.1 e.1 •
      ((DirectSum.lof ℤ {T : Finset ↥E(G) // T.card = q + 1} (fun T ↦ tutteSummand G T.1)
        ⟨insert e.1 S.1, by rw [Finset.card_insert_of_notMem e.2, S.2]⟩).comp
        (tutteEdgeDiff G S.1 e.1))
private lemma tutteDifferential_lof (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (q : ℕ) [instDE : DecidableEq ↥E(G)]
    [instDq : DecidableEq {T : Finset ↥E(G) // T.card = q}]
    [instDq1 : DecidableEq {T : Finset ↥E(G) // T.card = q + 1}]
    [instFe : ∀ S : Finset ↥E(G), Fintype {e : ↥E(G) // e ∉ S}]
    (S : {S : Finset ↥E(G) // S.card = q}) (x : tutteSummand G S.1) :
    tutteDifferential G s q (DirectSum.lof ℤ {S : Finset ↥E(G) // S.card = q}
        (fun S ↦ tutteSummand G S.1) S x) =
      ∑ e : {e : ↥E(G) // e ∉ S.1}, (-1 : ℤ) ^ tutteEdgeSignCount G s S.1 e.1 •
        DirectSum.lof ℤ {T : Finset ↥E(G) // T.card = q + 1} (fun T ↦ tutteSummand G T.1)
          ⟨insert e.1 S.1, by rw [card_insert_of_notMem e.2, S.2]⟩ (tutteEdgeDiff G S.1 e.1 x) := by
  have hlof : ∀ d : DecidableEq {T : Finset ↥E(G) // T.card = q},
      @DirectSum.lof ℤ _ _ (fun T ↦ tutteSummand G T.1) _ _ instDq S x =
        @DirectSum.lof ℤ _ _ (fun T ↦ tutteSummand G T.1) _ _ d S x :=
    fun d ↦ Subsingleton.elim instDq d ▸ rfl
  unfold tutteDifferential; dsimp only; rw [hlof _, DirectSum.toModule_lof]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  have hcon : ∀ (dE : DecidableEq ↥E(G)) (dQ : DecidableEq {T : Finset ↥E(G) // T.card = q + 1})
      (fE : Fintype {e : ↥E(G) // e ∉ S.1}),
      (let _ := dE; let _ := fE; ∑ e : {e : ↥E(G) // e ∉ S.1},
        (-1 : ℤ) ^ tutteEdgeSignCount G s S.1 e.1 • @DirectSum.lof ℤ _ _
          (fun T : {T : Finset ↥E(G) // T.card = q + 1} ↦ tutteSummand G T.1) _ _ dQ
          ⟨insert e.1 S.1, by rw [card_insert_of_notMem e.2, S.2]⟩
          (tutteEdgeDiff G S.1 e.1 x)) = _ := fun dE dQ fE ↦ by
    obtain rfl := Subsingleton.elim dE instDE; obtain rfl := Subsingleton.elim dQ instDq1
    obtain rfl := Subsingleton.elim fE (instFe S.1); rfl
  exact hcon _ _ _
private lemma lof_tutteSubgraphDiff_congr (G : Graph α β) [Finite V(G)] {q : ℕ}
    [DecidableEq {T : Finset ↥E(G) // T.card = q}] {S T₁ T₂ : Finset ↥E(G)} (hT : T₁ = T₂)
    (hS₁ : S ⊆ T₁) (hS₂ : S ⊆ T₂) (hc₁ : T₁.card = q) (hc₂ : T₂.card = q) (x : tutteSummand G S) :
    DirectSum.lof ℤ _ (fun T : {T : Finset ↥E(G) // T.card = q} ↦ tutteSummand G T.1)
        ⟨T₁, hc₁⟩ (tutteSubgraphDiff G hS₁ x) =
      DirectSum.lof ℤ _ (fun T : {T : Finset ↥E(G) // T.card = q} ↦ tutteSummand G T.1)
        ⟨T₂, hc₂⟩ (tutteSubgraphDiff G hS₂ x) := by subst hT; rfl
/-- Square-zero property `td^{q+1} ∘ td^q = 0`. -/
theorem tutteDifferential_comp_tutteDifferential (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (q : ℕ) :
    (tutteDifferential G s (q + 1)).comp (tutteDifferential G s q) = 0 := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  refine DirectSum.linearMap_ext ℤ fun S ↦ LinearMap.ext fun x ↦ ?_
  change tutteDifferential G s (q + 1) (tutteDifferential G s q
    (DirectSum.lof ℤ _ (fun S : {S : Finset ↥E(G) // S.card = q} ↦ tutteSummand G S.1) S x)) = 0
  rw [tutteDifferential_lof, map_sum, Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, tutteDifferential_lof]]
  simp_rw [smul_sum, smul_smul]
  let P : Finset (↥E(G) × ↥E(G)) := univ.filter fun p ↦ p.1 ∉ S.1 ∧ p.2 ∉ S.1 ∧ p.1 ≠ p.2
  let term : ↥E(G) × ↥E(G) → tutteCochainGroup G (q + 2) := fun p ↦
    if hp : p.1 ∉ S.1 ∧ p.2 ∉ S.1 ∧ p.1 ≠ p.2 then
      ((-1 : ℤ) ^ tutteEdgeSignCount G s S.1 p.1 *
        (-1 : ℤ) ^ tutteEdgeSignCount G s (insert p.1 S.1) p.2) •
        DirectSum.lof ℤ _ (fun U : {U : Finset ↥E(G) // U.card = q + 2} ↦ tutteSummand G U.1)
          ⟨insert p.2 (insert p.1 S.1), by
            rw [card_insert_of_notMem (by simp [hp.2.1, hp.2.2.symm]),
              card_insert_of_notMem hp.1, S.2]⟩
          (tutteSubgraphDiff G
            ((subset_insert p.1 S.1).trans (subset_insert p.2 (insert p.1 S.1))) x)
    else 0
  rw [← Fintype.sum_sigma']
  refine (sum_bij (t := P) (g := term) (fun p _ ↦ (p.1.1, p.2.1))
    (fun p _ ↦ mem_filter.mpr ⟨mem_univ _, p.1.2, fun h ↦ p.2.2 (mem_insert_of_mem h),
      fun h ↦ p.2.2 (mem_insert.mpr (Or.inl h.symm))⟩)
    (by rintro ⟨⟨a₁, _⟩, ⟨a₂, _⟩⟩ _ ⟨⟨b₁, _⟩, ⟨b₂, _⟩⟩ _ h
        rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
    (fun ⟨e₁, e₂⟩ hp ↦ by
      rw [mem_filter] at hp
      exact ⟨⟨⟨e₁, hp.2.1⟩, ⟨e₂, by simp [hp.2.2.1, hp.2.2.2.symm]⟩⟩, mem_univ _, rfl⟩)
    (fun ⟨e₁, e₂⟩ _ ↦ by
      dsimp only [term]; split_ifs with hc
      · rw [tutteEdgeDiff_comp_apply]
      · exact absurd ⟨e₁.2, fun h ↦ e₂.2 (mem_insert_of_mem h),
          fun h ↦ e₂.2 (mem_insert.mpr (Or.inl h.symm))⟩ hc)).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ s p.1 < s p.2),
    show (∑ p ∈ P.filter (fun p ↦ ¬ s p.1 < s p.2), term p) =
      ∑ p ∈ P.filter (fun p ↦ s p.1 < s p.2), term p.swap from
    sum_bij (fun p _ ↦ p.swap)
      (fun p hp ↦ let h := (mem_filter.mp (mem_filter.mp hp).1).2
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.2.1, h.1, h.2.2.symm⟩,
          lt_of_le_of_ne (not_lt.mp (mem_filter.mp hp).2) fun e ↦ h.2.2 (s.injective e.symm)⟩)
      (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
      (fun p hp ↦ let h := (mem_filter.mp (mem_filter.mp hp).1).2
        ⟨p.swap, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h.2.1, h.1, h.2.2.symm⟩,
          not_lt_of_gt (mem_filter.mp hp).2⟩, Prod.swap_swap p⟩) (fun _ _ ↦ rfl),
    ← sum_add_distrib]
  refine sum_eq_zero fun p hp ↦ ?_
  have hpP := (mem_filter.mp (mem_filter.mp hp).1).2
  have hlt : s p.1 < s p.2 := (mem_filter.mp hp).2
  dsimp only [term]; simp only [Prod.fst_swap, Prod.snd_swap]; split_ifs
  all_goals first
    | exact absurd (And.intro hpP.2.1 (And.intro hpP.1 hpP.2.2.symm)) ‹_›
    | rw [lof_tutteSubgraphDiff_congr G (insert_comm p.2 p.1 S.1)
        ((subset_insert p.1 S.1).trans (subset_insert p.2 (insert p.1 S.1)))
        ((subset_insert p.2 S.1).trans (subset_insert p.1 (insert p.2 S.1))) _
        (by rw [card_insert_of_notMem (by simp [hpP.1, hpP.2.2]),
          card_insert_of_notMem hpP.2.1, S.2]) x,
        tutteEdgeSignCount_antidiag G s S.1 hpP.1 hlt, ← add_smul, neg_add_cancel, zero_smul]
/-- The Tutte differential preserves the bidegree submodules `tutteCochainBideg`. -/
theorem tutteDifferential_mem_tutteCochainBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (q : ℕ) (p : ℕ × ℕ) {x : tutteCochainGroup G q}
    (hx : x ∈ tutteCochainBideg G q p) :
    tutteDifferential G s q x ∈ tutteCochainBideg G (q + 1) p := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  have hx_eq : x = ∑ S ∈ x.support,
      DirectSum.lof ℤ {T : Finset ↥E(G) // T.card = q} (fun T ↦ tutteSummand G T.1) S (x S) :=
    (DFinsupp.sum_single (f := x)).symm
  rw [hx_eq, map_sum]; refine Submodule.sum_mem _ fun S _ ↦ ?_; rw [tutteDifferential_lof]
  exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ <|
    directSum_of_mem_tutteCochainBideg G _
      (tutteSubgraphDiff_mem_tutteSummandBideg G (Finset.subset_insert e.1 S.1) (hx S))
/-- Bidegree-`p` restriction of `tutteDifferential G s q`. -/
noncomputable def tutteDifferentialBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) (q : ℕ) :
    ↥(tutteCochainBideg G q p) →ₗ[ℤ] ↥(tutteCochainBideg G (q + 1) p) :=
  (tutteDifferential G s q).restrict fun _ hx ↦ tutteDifferential_mem_tutteCochainBideg G s q p hx
@[simp] theorem coe_tutteDifferentialBideg_apply (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) (q : ℕ)
    (x : ↥(tutteCochainBideg G q p)) :
    (tutteDifferentialBideg G s p q x : tutteCochainGroup G (q + 1)) =
      tutteDifferential G s q x.1 := by unfold tutteDifferentialBideg; rfl
/-- Square-zero property on each bidegree piece: `td^{q+1} ∘ td^q = 0`. -/
theorem tutteDifferentialBideg_comp_tutteDifferentialBideg (G : Graph α β) [Finite V(G)]
    [Finite E(G)] {Ω : Type*} [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) (q : ℕ) :
    (tutteDifferentialBideg G s p (q + 1)).comp (tutteDifferentialBideg G s p q) = 0 :=
  LinearMap.ext fun x ↦ Subtype.ext <|
    LinearMap.congr_fun (tutteDifferential_comp_tutteDifferential G s q) x.1

end TutteDifferentials

/-! ### 4. Tutte cochain complex, cohomology, and bigraded Euler--Poincar\'e -/

section CohomologyAndEulerPoincare
variable {α β Ω : Type*}

/-- `ℕ`-indexed Tutte cochain complex in `ModuleCat ℤ`. -/
noncomputable def tutteCochainComplexNat (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of ℤ (tutteCochainGroup G q))
    (fun q ↦ ModuleCat.ofHom (tutteDifferential G s q))
    (fun q ↦ ModuleCat.hom_ext (tutteDifferential_comp_tutteDifferential G s q))
/-- `ℤ`-indexed Tutte cochain complex $TC^\bullet(G(s))$ in `ModuleCat ℤ`. -/
noncomputable def tutteCochainComplex (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) : CochainComplex (ModuleCat ℤ) ℤ :=
  (tutteCochainComplexNat G s).extend ComplexShape.embeddingUpNat
/-- `ℕ`-indexed bidegree-`p` subcomplex of `tutteCochainComplexNat`. -/
noncomputable def tutteCochainComplexBidegNat (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun q ↦ ModuleCat.of ℤ ↥(tutteCochainBideg G q p))
    (fun q ↦ ModuleCat.ofHom (tutteDifferentialBideg G s p q))
    (fun q ↦ ModuleCat.hom_ext (tutteDifferentialBideg_comp_tutteDifferentialBideg G s p q))
/-- `ℤ`-indexed bidegree-`p` Tutte cochain complex $TC^{\bullet, p}(G(s))$ in `ModuleCat ℤ`. -/
noncomputable def tutteCochainComplexBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) : CochainComplex (ModuleCat ℤ) ℤ :=
  (tutteCochainComplexBidegNat G s p).extend ComplexShape.embeddingUpNat
/-- The `q`-th Tutte cohomology group $TH^q(G)$. -/
noncomputable abbrev tutteCohomology (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (q : ℕ) : ModuleCat ℤ :=
  (tutteCochainComplex G s).homology (q : ℤ)
/-- The bidegree-`(p.1, p.2)` Tutte cohomology group $TH^{q, p}(G)$ in degree `q`. -/
noncomputable abbrev tutteCohomologyBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) (q : ℕ) : ModuleCat ℤ :=
  (tutteCochainComplexBideg G s p).homology (q : ℤ)
private lemma tutteCochainComplexBideg_isZero_of_gt (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) {n : ℤ} (hn : (E(G).ncard : ℤ) < n) :
    IsZero ((tutteCochainComplexBideg G s p).X n) := by
  lift n to ℕ using (by omega)
  have : Subsingleton ↥(tutteCochainBideg G n p) := by
    rw [tutteCochainBideg_eq_bot_of_gt G (Or.inl (by omega))]; infer_instance
  exact (ModuleCat.isZero_iff_subsingleton.mpr this).of_iso
    ((tutteCochainComplexBidegNat G s p).extendXIso ComplexShape.embeddingUpNat
      (by simp : ComplexShape.embeddingUpNat.f n = n))
instance instIsStrictlyGETutteCochainComplexBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) :
    (tutteCochainComplexBideg G s p).IsStrictlyGE 0 := by
  unfold tutteCochainComplexBideg; infer_instance
instance instIsStrictlyLETutteCochainComplexBideg (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) :
    (tutteCochainComplexBideg G s p).IsStrictlyLE (E(G).ncard : ℤ) :=
  (CochainComplex.isStrictlyLE_iff _ _).mpr fun _ hi ↦
    tutteCochainComplexBideg_isZero_of_gt G s p hi
theorem moduleFinite_tutteCochainComplexBideg_X (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) (n : ℤ) :
    Module.Finite ℤ ((tutteCochainComplexBideg G s p).X n) := by
  rcases lt_or_ge n 0 with hn | hn
  · have : Subsingleton ((tutteCochainComplexBideg G s p).X n) :=
      ModuleCat.isZero_iff_subsingleton.mp
        ((tutteCochainComplexBideg G s p).isZero_of_isStrictlyGE 0 n hn)
    infer_instance
  · lift n to ℕ using hn
    have : Module.Finite ℤ ((tutteCochainComplexBidegNat G s p).X n) :=
      inferInstanceAs (Module.Finite ℤ ↥(tutteCochainBideg G n p))
    exact Module.Finite.equiv ((tutteCochainComplexBidegNat G s p).extendXIso
      ComplexShape.embeddingUpNat
      (by simp : ComplexShape.embeddingUpNat.f n = (n : ℤ))).toLinearEquiv.symm
theorem tutteCohomologyBideg_isZero_of_gt (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) {q : ℕ} {p : ℕ × ℕ}
    (h : E(G).ncard < q ∨ V(G).ncard < p.1 ∨ E(G).ncard < p.2) :
    IsZero (tutteCohomologyBideg G s p q) := by
  have : Subsingleton ↥(tutteCochainBideg G q p) := by
    rw [tutteCochainBideg_eq_bot_of_gt G h]; infer_instance
  exact ((tutteCochainComplexBideg G s p).sc (q : ℤ)).isZero_homology_of_isZero_X₂ <|
    (ModuleCat.isZero_iff_subsingleton.mpr this).of_iso
      ((tutteCochainComplexBidegNat G s p).extendXIso ComplexShape.embeddingUpNat
        (by simp : ComplexShape.embeddingUpNat.f q = (q : ℤ)))
/-- Euler--Poincar\'e identity in Mathlib's `eulerChar` / `homologyEulerChar` API. -/
theorem tutteCochainComplexBideg_eulerChar_eq_homologyEulerChar (G : Graph α β) [Finite V(G)]
    [Finite E(G)] [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) :
    (tutteCochainComplexBideg G s p).eulerChar =
      (tutteCochainComplexBideg G s p).homologyEulerChar :=
  CochainComplex.eulerChar_eq_homologyEulerChar (tutteCochainComplexBideg G s p)
    (moduleFinite_tutteCochainComplexBideg_X G s p) 0 (E(G).ncard : ℤ)
/-- Explicit finite alternating-sum Euler--Poincar\'e identity for each bidegree `(p.1, p.2)`. -/
theorem tutteCochainComplexBideg_eulerPoincare (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [LinearOrder Ω] (s : ↥E(G) ≃ Ω) (p : ℕ × ℕ) :
    ∑ q ∈ range (E(G).ncard + 1), (-1 : ℤ) ^ q * (tutteZRank ↥(tutteCochainBideg G q p) : ℤ) =
      ∑ q ∈ range (E(G).ncard + 1),
        (-1 : ℤ) ^ q * (tutteZRank (tutteCohomologyBideg G s p q) : ℤ) := by
  have hep := tutteCochainComplexBideg_eulerChar_eq_homologyEulerChar G s p
  rw [HomologicalComplex.eulerChar_eq_sum_finSet_of_finrankSupport_subset _ _
      (HomologicalComplex.finrankSupport_X_subset_Icc _ 0 (E(G).ncard : ℤ)),
    HomologicalComplex.homologyEulerChar_eq_sum_finSet_of_finrankSupport_subset _ _
      (HomologicalComplex.finrankSupport_homology_subset_Icc _ 0 (E(G).ncard : ℤ))] at hep
  simp_rw [ComplexShape.eulerCharSignsUpInt_χ] at hep
  have hbij (g : ℤ → ℤ) : (∑ n ∈ Finset.Icc (0 : ℤ) (E(G).ncard : ℤ), (n.negOnePow : ℤ) * g n) =
      ∑ q ∈ range (E(G).ncard + 1), (-1 : ℤ) ^ q * g (q : ℤ) :=
    (sum_bij (fun (q : ℕ) _ ↦ (q : ℤ))
      (fun _ hq ↦ Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by simp at hq; omega⟩)
      (fun _ _ _ _ h ↦ Int.ofNat.inj h) (fun n hn ↦ let ⟨h0, _⟩ := Finset.mem_Icc.mp hn
        ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h0⟩)
      (fun _ _ ↦ by simp [Int.negOnePow_def])).symm
  have hX (q : ℕ) : Module.finrank ℤ ((tutteCochainComplexBideg G s p).X (q : ℤ)) =
      tutteZRank ↥(tutteCochainBideg G q p) := by
    rw [tutteZRank_eq_finrank]
    exact ((tutteCochainComplexBidegNat G s p).extendXIso ComplexShape.embeddingUpNat
      (by simp : ComplexShape.embeddingUpNat.f q = (q : ℤ))).toLinearEquiv.finrank_eq
  rw [hbij, hbij] at hep
  simpa only [hX, fun q : ℕ ↦ (tutteZRank_eq_finrank (tutteCohomologyBideg G s p q)).symm] using hep
/-- Bigraded Euler--Poincar\'e polynomial identity equating the alternating sum of cochain
`bigradedQDim`s and cohomology `bigradedQDim`s. -/
theorem sum_neg_one_pow_bigradedQDim_tutteCochain_eq_cohomology (G : Graph α β) [Finite V(G)]
    [Finite E(G)] [LinearOrder Ω] (s : ↥E(G) ≃ Ω) :
    (∑ q ∈ range (E(G).ncard + 1),
        (-1 : MvPolynomial (Fin 2) ℝ) ^ q * bigradedQDim (fun p ↦ ↥(tutteCochainBideg G q p))) =
      ∑ q ∈ range (E(G).ncard + 1),
        (-1 : MvPolynomial (Fin 2) ℝ) ^ q *
          bigradedQDim (fun p ↦ tutteCohomologyBideg G s p q) := by
  let S₀ : Finset (ℕ × ℕ) := range (V(G).ncard + 1) ×ˢ range (E(G).ncard + 1)
  have hbound : ∀ p ∉ S₀, V(G).ncard < p.1 ∨ E(G).ncard < p.2 := fun p hp ↦ by
    simp only [S₀, mem_product, mem_range, not_and, not_lt] at hp; omega
  have hC q p (hp : p ∉ S₀) : tutteZRank ↥(tutteCochainBideg G q p) = 0 := by
    have : Subsingleton ↥(tutteCochainBideg G q p) := by
      rw [tutteCochainBideg_eq_bot_of_gt G (q := q) (Or.inr (hbound p hp))]; infer_instance
    exact tutteZRank_eq_zero_of_subsingleton _
  have hH q p (hp : p ∉ S₀) : tutteZRank (tutteCohomologyBideg G s p q) = 0 :=
    @tutteZRank_eq_zero_of_subsingleton _ _ _ (ModuleCat.isZero_iff_subsingleton.mp
      (tutteCohomologyBideg_isZero_of_gt G s (q := q) (Or.inr (hbound p hp))))
  simp_rw [fun q ↦ bigradedQDim_eq_sum (hC q), fun q ↦ bigradedQDim_eq_sum (hH q), Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := range (E(G).ncard + 1))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hep := congrArg (fun (k : ℤ) ↦ (k : ℝ)) (tutteCochainComplexBideg_eulerPoincare G s p)
  push_cast at hep
  have hsum (f : ℕ → ℕ) : (∑ q ∈ range (E(G).ncard + 1), (-1 : MvPolynomial (Fin 2) ℝ) ^ q *
      (MvPolynomial.C (f q : ℝ) * MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2)) =
      MvPolynomial.C (∑ q ∈ range (E(G).ncard + 1), (-1 : ℝ) ^ q * (f q : ℝ)) *
        MvPolynomial.X 0 ^ p.1 * MvPolynomial.X 1 ^ p.2 := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by simp only [map_mul, map_pow, map_neg, map_one]; ring
  rw [hsum (fun q ↦ tutteZRank ↥(tutteCochainBideg G q p)),
    hsum (fun q ↦ tutteZRank (tutteCohomologyBideg G s p q)), hep]

end CohomologyAndEulerPoincare

/-! ### 5. Weighted categorification of harmonic Tutte polynomials and counterexamples -/

section TutteCategorificationThm
variable {α β Ω : Type*} [Fintype Ω]

/-- Weighted bigraded dimension $fq\mathrm{dim}(TC^q(G(s)))$ with subset weight
$S \mapsto \widetilde{f}(s(S))$. -/
noncomputable def tutteCochainFQDim (G : Graph α β) [Finite V(G)] [Finite E(G)] {d : ℕ}
    (s : ↥E(G) → Ω) (f : Space Ω d) (q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let _ : Fintype {S : Finset ↥E(G) // S.card = q} := Fintype.ofFinite _
  bigradedFQDim (fun S : {S : Finset ↥E(G) // S.card = q} ↦ fun p ↦ ↥(tutteSummandBideg G S.1 p))
    (fun S ↦ upwardExt f (labelImage s (Subtype.val '' (S.1 : Set ↥E(G)))))
theorem tutteCochainFQDim_eq_bigradedFQDim (G : Graph α β) [Finite V(G)] [Finite E(G)] {d : ℕ}
    (s : ↥E(G) → Ω) (f : Space Ω d) (q : ℕ) [instF : Fintype {S : Finset ↥E(G) // S.card = q}] :
    tutteCochainFQDim G s f q = bigradedFQDim
        (fun S : {S : Finset ↥E(G) // S.card = q} ↦ fun p ↦ ↥(tutteSummandBideg G S.1 p))
        (fun S ↦ upwardExt f (labelImage s (Subtype.val '' (S.1 : Set ↥E(G))))) := by
  rw [tutteCochainFQDim]; congr 1; exact Subsingleton.elim _ instF
private lemma tutteCochainFQDim_with_eq_sum (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (w : Finset ↥E(G) → ℝ) (q : ℕ) [Fintype {S : Finset ↥E(G) // S.card = q}] :
    bigradedFQDim (fun S : {S : Finset ↥E(G) // S.card = q} ↦ fun p ↦
        ↥(tutteSummandBideg G S.1 p)) (fun S ↦ w S.1) =
      ∑ S : {S : Finset ↥E(G) // S.card = q}, MvPolynomial.C (w S.1) *
        (1 + MvPolynomial.X 0) ^ (tutteSubgraph G S.1).componentCount *
          (1 + MvPolynomial.X 1) ^ G.cycleMatroid.nullity (Subtype.val '' (S.1 : Set ↥E(G))) :=
  Eq.trans (@bigradedFQDim_eq_sum _ _ _ _ _ _ (range (V(G).ncard + 1) ×ˢ range (E(G).ncard + 1))
    fun S p hp ↦ by
      simp only [mem_product, mem_range, not_and, not_lt] at hp
      rw [tutteSummandBideg_eq_bot_of_gt G S.1 (by omega)]
      exact tutteZRank_eq_zero_of_subsingleton _)
    (Finset.sum_congr rfl fun _ _ ↦ by rw [bigradedQDim_tutteSummand, mul_assoc])
/-- Explicit finite-sum expansion of `tutteCochainFQDim G s f q`. -/
theorem tutteCochainFQDim_eq_sum (G : Graph α β) [Finite V(G)] [Finite E(G)] {d : ℕ}
    (s : ↥E(G) → Ω) (f : Space Ω d) (q : ℕ) [Fintype {S : Finset ↥E(G) // S.card = q}] :
    tutteCochainFQDim G s f q = ∑ S : {S : Finset ↥E(G) // S.card = q},
      MvPolynomial.C (upwardExt f (labelImage s (Subtype.val '' (S.1 : Set ↥E(G))))) *
        (1 + MvPolynomial.X 0) ^ (tutteSubgraph G S.1).componentCount *
          (1 + MvPolynomial.X 1) ^ G.cycleMatroid.nullity (Subtype.val '' (S.1 : Set ↥E(G))) :=
  (tutteCochainFQDim_eq_bigradedFQDim G s f q).trans
    (tutteCochainFQDim_with_eq_sum G
      (fun S ↦ upwardExt f (labelImage s (Subtype.val '' (S : Set ↥E(G))))) q)
private noncomputable def finsetSubtypeEdgeEquiv (G : Graph α β) [Fintype ↥E(G)] :
    (Σ q : Fin (Fintype.card ↥E(G) + 1), {S : Finset ↥E(G) // S.card = q.1}) ≃
      {B : Set β // B ⊆ G.cycleMatroid.E} where
  toFun p := ⟨Subtype.val '' (p.2.1 : Set ↥E(G)), by
    rw [G.cycleMatroid_ground, ← tutteEdgeSubset_def]; exact tutteEdgeSubset_subset_edgeSet G _⟩
  invFun B := by
    classical
    let S : Finset ↥E(G) := univ.filter fun e ↦ e.1 ∈ B.1
    exact ⟨⟨S.card, Nat.lt_succ_of_le (card_le_univ S)⟩, ⟨S, rfl⟩⟩
  left_inv := by
    classical
    rintro ⟨⟨q, hq⟩, ⟨S, hS⟩⟩; dsimp only at hS; subst hS
    exact (fun (T : Finset ↥E(G)) (hT : T.card < Fintype.card ↥E(G) + 1) (h : T = S) ↦ by
      subst h; rfl : ∀ T hT, T = S → (⟨⟨T.card, hT⟩, ⟨T, rfl⟩⟩ :
        Σ q : Fin (Fintype.card ↥E(G) + 1), {U : Finset ↥E(G) // U.card = q.1}) = _)
      _ _ (by ext; simp)
  right_inv B := Subtype.ext <| by
    classical
    ext b; simp only [Set.mem_image, Finset.mem_coe, mem_filter, mem_univ, true_and, Subtype.exists]
    exact ⟨by rintro ⟨_, _, hb, rfl⟩; exact hb,
      fun hb ↦ ⟨b, G.cycleMatroid_ground ▸ B.2 hb, hb, rfl⟩⟩
/-- Alternating sum of `tutteCochainFQDim` evaluated at `(-x, -y)` recovers
`(1 - x)^{k(G)} (-1)^{\rho(E)} T_f(M_G(s); x, y)`. -/
theorem sum_neg_one_pow_tutteCochainFQDim (G : Graph α β) [Finite V(G)] [Finite E(G)] {d : ℕ}
    (s : ↥E(G) → Ω) (f : Space Ω d) :
    MvPolynomial.aeval ![(-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), -MvPolynomial.X 1]
      (∑ q ∈ range (E(G).ncard + 1),
        (-1 : MvPolynomial (Fin 2) ℝ) ^ q * tutteCochainFQDim G s f q) =
      (1 - MvPolynomial.X 0) ^ G.componentCount * (-1) ^ G.cycleMatroid.rank *
        weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel s) := by
  classical
  let _ : Fintype ↥E(G) := Fintype.ofFinite _
  let _ : ∀ q, Fintype {S : Finset ↥E(G) // S.card = q} := fun _ ↦ Fintype.ofFinite _
  let _ : Fintype {A : Set β // A ⊆ G.cycleMatroid.E} :=
    @Fintype.ofFinite _ G.cycleMatroid.ground_finite.powerset.to_subtype
  simp_rw [tutteCochainFQDim_eq_sum]
  rw [show E(G).ncard = Fintype.card ↥E(G) by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq],
    ← Fin.sum_univ_eq_sum_range, map_sum]
  simp only [map_mul, map_pow, map_neg, map_one, map_sum, map_add, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Finset.mul_sum, ← sub_eq_add_neg (1 : MvPolynomial (Fin 2) ℝ)]
  rw [← Fintype.sum_sigma', weightedTuttePoly_eq_finsum, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Fintype.sum_equiv (finsetSubtypeEdgeEquiv G) _ _ fun ⟨⟨q, _⟩, ⟨S, hS⟩⟩ ↦ ?_
  dsimp only [finsetSubtypeEdgeEquiv, Equiv.coe_fn_mk] at hS ⊢
  rw [← tutteEdgeSubset_def]; set A := tutteEdgeSubset G S
  have hA := tutteEdgeSubset_subset_edgeSet G S
  have hA_ncard : A.ncard = q := by rw [← hS, ncard_tutteEdgeSubset G S]
  have hcc : (tutteSubgraph G S).componentCount = G.componentCount + G.cycleMatroid.corank A := by
    rw [tutteSubgraph_def, ← tutteEdgeSubset_def]
    exact G.componentCount_restrict_eq_add_cycleMatroid_corank hA
  have hrk := G.cycleMatroid.rk_add_corank A
  have hnul : G.cycleMatroid.rk A + G.cycleMatroid.nullity A = A.ncard := by
    have h := G.cycleMatroid.rk_add_nullity (X := A)
      (by rw [G.cycleMatroid_ground, Set.inter_eq_self_of_subset_left hA]
          exact S.finite_toSet.image _)
    rwa [G.cycleMatroid_ground, Set.inter_eq_self_of_subset_left hA] at h
  have hsign : (-1 : MvPolynomial (Fin 2) ℝ) ^ q = (-1 : MvPolynomial (Fin 2) ℝ) ^
      G.cycleMatroid.rank * (-1 : MvPolynomial (Fin 2) ℝ) ^ G.cycleMatroid.corank A *
        (-1 : MvPolynomial (Fin 2) ℝ) ^ G.cycleMatroid.nullity A := by
    rw [← pow_add, ← pow_add, show G.cycleMatroid.rank + G.cycleMatroid.corank A +
      G.cycleMatroid.nullity A = q + 2 * G.cycleMatroid.corank A by omega, pow_add, pow_mul]
    norm_num
  have hX (i : Fin 2) (k : ℕ) : (MvPolynomial.X i - 1 : MvPolynomial (Fin 2) ℝ) ^ k =
      (-1 : MvPolynomial (Fin 2) ℝ) ^ k * (1 - MvPolynomial.X i) ^ k := by
    rw [← mul_pow]; congr 1; ring
  rw [labelImage_cycleMatroidLabel, hcc, pow_add (1 - MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ),
    hsign, hX 0, hX 1]; simp only [MvPolynomial.C_eq_algebraMap]; ring
/-- Repaired polynomial identity relating the weighted Tutte polynomial to `tutteCochainFQDim`. -/
theorem weightedTuttePoly_eq_aeval_tutteCochainFQDim (G : Graph α β) [Finite V(G)] [Finite E(G)]
    {d : ℕ} (s : ↥E(G) → Ω) (f : Space Ω d) :
    (1 - MvPolynomial.X 0) ^ G.componentCount *
        weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel s) =
      (-1 : MvPolynomial (Fin 2) ℝ) ^ G.cycleMatroid.rank *
        MvPolynomial.aeval ![(-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), -MvPolynomial.X 1]
          (∑ q ∈ range (E(G).ncard + 1),
            (-1 : MvPolynomial (Fin 2) ℝ) ^ q * tutteCochainFQDim G s f q) := by
  rw [sum_neg_one_pow_tutteCochainFQDim]
  have hsq : ((-1 : MvPolynomial (Fin 2) ℝ) ^ G.cycleMatroid.rank) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  linear_combination -((1 - MvPolynomial.X 0) ^ G.componentCount *
    weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel s)) * hsq
/-- Pointwise evaluation quotient form of the repaired weighted Tutte categorification identity
for any `x ≠ 1`. -/
theorem eval_weightedTuttePoly_eq_eval_tutteCochainFQDim (G : Graph α β) [Finite V(G)]
    [Finite E(G)] {d : ℕ} (s : ↥E(G) → Ω) (f : Space Ω d) {x y : ℝ} (hx : x ≠ 1) :
    MvPolynomial.eval ![x, y] (weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel s)) =
      ((-1 : ℝ) ^ G.cycleMatroid.rank / (1 - x) ^ G.componentCount) *
        ∑ q ∈ range (E(G).ncard + 1),
          (-1 : ℝ) ^ q * MvPolynomial.eval ![-x, -y] (tutteCochainFQDim G s f q) := by
  have hev := congrArg (MvPolynomial.eval ![x, y])
    (weightedTuttePoly_eq_aeval_tutteCochainFQDim G s f)
  have hcomp (p : MvPolynomial (Fin 2) ℝ) : MvPolynomial.eval ![x, y] (MvPolynomial.aeval
      ![(-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), -MvPolynomial.X 1] p) =
      MvPolynomial.eval ![-x, -y] p := by
    rw [← MvPolynomial.aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun i : Fin 2 ↦ MvPolynomial.aeval ![x, y]
        (![(-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), -MvPolynomial.X 1] i)) = ![-x, -y] by
        ext i; fin_cases i <;> simp, MvPolynomial.aeval_eq_eval]
  simp only [map_mul, map_pow, map_sub, map_one, map_neg, MvPolynomial.eval_X,
    Matrix.cons_val_zero, map_sum, hcomp] at hev
  rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hx.symm))]
  linear_combination (norm := ring) hev
/-- Repaired weighted Tutte invariant identity summed over all bijective labelings. -/
theorem weightedTutteInv_eq_sum_aeval_tutteCochainFQDim (G : Graph α β) [Finite V(G)]
    [Finite E(G)] {d : ℕ} (f : Space Ω d) :
    (1 - MvPolynomial.X 0) ^ G.componentCount * weightedTutteInv f G.cycleMatroid =
      (-1 : MvPolynomial (Fin 2) ℝ) ^ G.cycleMatroid.rank *
        ∑ᶠ s : ↥E(G) ≃ Ω,
          MvPolynomial.aeval ![(-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), -MvPolynomial.X 1]
            (∑ q ∈ range (E(G).ncard + 1),
              (-1 : MvPolynomial (Fin 2) ℝ) ^ q * tutteCochainFQDim G (⇑s) f q) := by
  classical
  let _ : Fintype (↥E(G) ≃ Ω) := Fintype.ofFinite _
  let _ : Fintype (↥G.cycleMatroid.E ≃ Ω) := Fintype.ofFinite _
  rw [weightedTutteInv_def, ← finsum_comp_equiv (cycleMatroidLabelEquivOfGraph G),
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [cycleMatroidLabelEquivOfGraph_apply, coe_cycleMatroidLabelEquiv,
      weightedTuttePoly_eq_aeval_tutteCochainFQDim G (⇑s) f]
/-- Weighted bigraded dimension of `TC^q(G(s))` with complement weight
$S \mapsto \widetilde{f}(s(E(G) \setminus S))$. -/
noncomputable def tutteCochainComplFQDim (G : Graph α β) [Finite V(G)] [Finite E(G)] {d : ℕ}
    (s : ↥E(G) → Ω) (f : Space Ω d) (q : ℕ) : MvPolynomial (Fin 2) ℝ :=
  let _ : Fintype {S : Finset ↥E(G) // S.card = q} := Fintype.ofFinite _
  bigradedFQDim (fun S : {S : Finset ↥E(G) // S.card = q} ↦ fun p ↦ ↥(tutteSummandBideg G S.1 p))
    (fun S ↦ upwardExt f (labelImage s (E(G) \ (Subtype.val '' (S.1 : Set ↥E(G))))))
/-- For `f ∈ harmonicSpace Ω d` and a bijective labeling `s : ↥E(G) ≃ Ω`, complement weights scale
`tutteCochainFQDim` by `(-1)^d`. -/
theorem tutteCochainComplFQDim_eq_neg_one_pow_mul (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [DecidableEq Ω] {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (s : ↥E(G) ≃ Ω)
    (q : ℕ) :
    tutteCochainComplFQDim G (⇑s) f q =
      MvPolynomial.C ((-1 : ℝ) ^ d) * tutteCochainFQDim G (⇑s) f q := by
  classical
  let _ : Fintype {S : Finset ↥E(G) // S.card = q} := Fintype.ofFinite _
  rw [tutteCochainComplFQDim, show (fun S : {S : Finset ↥E(G) // S.card = q} ↦
      upwardExt f (labelImage (⇑s) (E(G) \ (Subtype.val '' (S.1 : Set ↥E(G)))))) = fun S ↦
      (-1 : ℝ) ^ d * upwardExt f (labelImage (⇑s) (Subtype.val '' (S.1 : Set ↥E(G)))) from
    funext fun S ↦ by rw [labelImage_sdiff_of_equiv s, upwardExt_compl_of_mem_harmonicSpace hf],
    tutteCochainFQDim_with_eq_sum G (fun S ↦
      (-1 : ℝ) ^ d * upwardExt f (labelImage (⇑s) (Subtype.val '' (S : Set ↥E(G))))) q,
    tutteCochainFQDim_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp only [map_mul]; ring
/-- Harmonic complement-weight variant of `sum_neg_one_pow_tutteCochainFQDim`. -/
theorem sum_neg_one_pow_tutteCochainComplFQDim (G : Graph α β) [Finite V(G)] [Finite E(G)]
    [DecidableEq Ω] {d : ℕ} {f : Space Ω d} (hf : f ∈ harmonicSpace Ω d) (s : ↥E(G) ≃ Ω) :
    MvPolynomial.aeval ![(-MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ), -MvPolynomial.X 1]
      (∑ q ∈ range (E(G).ncard + 1),
        (-1 : MvPolynomial (Fin 2) ℝ) ^ q * tutteCochainComplFQDim G (⇑s) f q) =
      (-1 : MvPolynomial (Fin 2) ℝ) ^ d * (1 - MvPolynomial.X 0) ^ G.componentCount *
        (-1) ^ G.cycleMatroid.rank *
        weightedTuttePoly f G.cycleMatroid (cycleMatroidLabel (⇑s)) := by
  simp_rw [tutteCochainComplFQDim_eq_neg_one_pow_mul G hf s,
    mul_left_comm ((-1 : MvPolynomial (Fin 2) ℝ) ^ _)]
  rw [← Finset.mul_sum, map_mul, MvPolynomial.aeval_C, ← MvPolynomial.C_eq_algebraMap,
    show MvPolynomial.C ((-1 : ℝ) ^ d) = (-1 : MvPolynomial (Fin 2) ℝ) ^ d by simp,
    sum_neg_one_pow_tutteCochainFQDim]; ring
private lemma harmonic_tutteLinWeightFin4_1_neg1_0_0 :
    tutteLinWeightFin4 1 (-1) 0 0 ∈ harmonicSpace (Fin 4) 1 := by
  rw [mem_harmonicSpace_succ_iff]; ext Y; rw [diffOp_apply]
  simp only [card_eq_zero.mp Y.2, empty_subset, ↓reduceIte, WithLp.ofLp_zero, Pi.zero_apply]
  rw [show (∑ Z : Slice (Fin 4) 1, tutteLinWeightFin4 1 (-1) 0 0 Z) =
      ∑ x : Fin 4, tutteLinWeightFin4 1 (-1) 0 0 ⟨{x}, card_singleton x⟩ from
    (Finset.sum_bij (fun x _ ↦ ⟨{x}, card_singleton x⟩) (fun _ _ ↦ mem_univ _)
      (fun _ _ _ _ h ↦ singleton_injective (congrArg Subtype.val h))
      (fun Z _ ↦ by
        obtain ⟨x, hx⟩ := card_eq_one.mp Z.2; exact ⟨x, mem_univ x, Subtype.ext hx.symm⟩)
      (fun _ _ ↦ rfl)).symm, Fin.sum_univ_four]; norm_num
private lemma componentCount_exampleGraphG44 : exampleGraphG44.componentCount = 1 := by
  rw [Graph.componentCount_eq_one_iff, Graph.connected_iff_forall_reachable]
  refine ⟨⟨0, by simp⟩, fun x y _ _ ↦ ?_⟩
  have h01 : exampleGraphG44.Reachable 0 1 := Graph.IsLink.reachable (e := 3) (by simp)
  have h12 : exampleGraphG44.Reachable 1 2 := Graph.IsLink.reachable (e := 0) (by simp)
  have h13 : exampleGraphG44.Reachable 1 3 := Graph.IsLink.reachable (e := 1) (by simp)
  have h0 : ∀ v : Fin 4, exampleGraphG44.Reachable 0 v := fun v ↦ by
    fin_cases v <;> [exact Graph.Reachable.refl (by simp); exact h01; exact h01.trans h12;
      exact h01.trans h13]
  exact (h0 x).symm.trans (h0 y)
private lemma rank_exampleGraphG44_tutte : exampleGraphG44.cycleMatroid.rank = 3 := by
  have h := exampleGraphG44.cycleMatroid_rank_add_componentCount
  rw [componentCount_exampleGraphG44, vertexSet_exampleGraphG44, Set.ncard_univ, Nat.card_fin]
    at h; omega
private lemma ncard_edgeSet_exampleGraphG44 : E(exampleGraphG44).ncard = 4 := by
  rw [edgeSet_exampleGraphG44, Set.ncard_univ, Nat.card_fin]
private def bool4ToFinsetTutte (b : Bool × Bool × Bool × Bool) : Finset (Fin 4) :=
  (if b.1 then {0} else ∅) ∪ (if b.2.1 then {1} else ∅) ∪
    (if b.2.2.1 then {2} else ∅) ∪ (if b.2.2.2 then {3} else ∅)
private noncomputable def bool4SubtypeEquivTutte :
    (Bool × Bool × Bool × Bool) ≃ {A : Set (Fin 4) // A ⊆ exampleGraphG44.cycleMatroid.E} :=
  ({ toFun := bool4ToFinsetTutte
     invFun := fun S ↦ (decide ((0 : Fin 4) ∈ S), decide ((1 : Fin 4) ∈ S),
       decide ((2 : Fin 4) ∈ S), decide ((3 : Fin 4) ∈ S))
     left_inv := fun ⟨b₀, b₁, b₂, b₃⟩ ↦ by cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl
     right_inv := fun S ↦ by
       ext x; fin_cases x <;> by_cases h0 : (0 : Fin 4) ∈ S <;> by_cases h1 : (1 : Fin 4) ∈ S <;>
         by_cases h2 : (2 : Fin 4) ∈ S <;> by_cases h3 : (3 : Fin 4) ∈ S <;>
         simp [bool4ToFinsetTutte, h0, h1, h2, h3] } : (Bool × Bool × Bool × Bool) ≃
      Finset (Fin 4)).trans
    { toFun := fun S ↦ ⟨(S : Set (Fin 4)), by rw [exampleGraphG44.cycleMatroid_ground]; simp⟩
      invFun := fun A ↦ by classical exact A.1.toFinset
      left_inv := fun _ ↦ by classical ext x; simp
      right_inv := fun _ ↦ by classical ext x; simp }
private def monoBool4Tutte (S : Finset (Fin 4)) (v : Bool × Bool × Bool × Bool) : Bool :=
  (!decide ((0 : Fin 4) ∈ S) || (v.2.1 == v.2.2.1)) &&
    (!decide ((1 : Fin 4) ∈ S) || (v.2.1 == v.2.2.2)) &&
    (!decide ((2 : Fin 4) ∈ S) || (v.1 == v.2.2.2)) &&
    (!decide ((3 : Fin 4) ∈ S) || (v.1 == v.2.1))
private def coloringBool4EquivTutte (S : Finset (Fin 4)) :
    {c : V(exampleGraphG44) → Bool // exampleGraphG44.IsMonochromaticOn (S : Set (Fin 4)) c} ≃
      {v : Bool × Bool × Bool × Bool // monoBool4Tutte S v = true} :=
  let vG (i : Fin 4) : V(exampleGraphG44) := ⟨i, by simp⟩
  Equiv.subtypeEquiv
    { toFun := fun c ↦ (c (vG 0), c (vG 1), c (vG 2), c (vG 3))
      invFun := fun v x ↦ match x.1 with | 0 => v.1 | 1 => v.2.1 | 2 => v.2.2.1 | 3 => v.2.2.2
      left_inv := fun _ ↦ by ext ⟨x, _⟩; fin_cases x <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    (fun _ ↦ by
      rw [Graph.isMonochromaticOn_iff]
      simp only [monoBool4Tutte, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, beq_iff_eq, Finset.mem_coe, and_assoc, ← imp_iff_not_or]
      refine ⟨fun hc ↦ ⟨fun h ↦ hc h (by simp [vG]), fun h ↦ hc h (by simp [vG]),
        fun h ↦ hc h (by simp [vG]), fun h ↦ hc h (by simp [vG])⟩,
        fun ⟨h0, h1, h2, h3⟩ e ⟨_, _⟩ ⟨_, _⟩ he hl ↦ ?_⟩
      fin_cases e <;> rcases (exampleGraphG44_isLink _ _ _).mp hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | exact h0 he | exact (h0 he).symm | exact h1 he | exact (h1 he).symm |
          exact h2 he | exact (h2 he).symm | exact h3 he | exact (h3 he).symm)
private lemma rk_bool4ToFinsetTutte (b₀ b₁ b₂ b₃ : Bool) :
    let c := (if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
      (if b₂ then 1 else 0) + (if b₃ then 1 else 0)
    exampleGraphG44.cycleMatroid.rk ((bool4ToFinsetTutte (b₀, b₁, b₂, b₃) : Finset (Fin 4)) :
        Set (Fin 4)) = if b₁ && b₂ && b₃ then c - 1 else c := by
  intro c; set S := bool4ToFinsetTutte (b₀, b₁, b₂, b₃)
  set r := if b₁ && b₂ && b₃ then c - 1 else c
  have hle : r ≤ 4 := by dsimp [r, c]; cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  have hpow : #(univ.filter fun v ↦ monoBool4Tutte S v = true) = 2 ^ (4 - r) := by
    dsimp [S, r, c]; cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
  have hcard := exampleGraphG44.natCard_isMonochromaticOn (S : Set (Fin 4)) Bool
  rw [Nat.card_congr (coloringBool4EquivTutte S), Nat.card_eq_fintype_card, Fintype.card_subtype,
    Nat.card_eq_fintype_card, Fintype.card_bool, hpow] at hcard
  have hrk := exampleGraphG44.cycleMatroid_rk_add_componentCount_restrict (A := (S : Set (Fin 4)))
    (by simp)
  rw [vertexSet_exampleGraphG44, Set.ncard_univ, Nat.card_fin,
    Nat.pow_right_injective (by decide : 2 ≤ 2) hcard.symm] at hrk; omega
private lemma weightedTuttePoly_constOne_exampleGraphG44 (s : ↥E(exampleGraphG44) → Fin 4) :
    weightedTuttePoly (constOne (Fin 4)) exampleGraphG44.cycleMatroid (cycleMatroidLabel s) =
      MvPolynomial.X 0 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 0 + MvPolynomial.X 1) := by
  let M := exampleGraphG44.cycleMatroid
  let _ : Fintype {A : Set (Fin 4) // A ⊆ M.E} := Fintype.ofFinite _
  rw [weightedTuttePoly_eq_finsum_rk, finsum_eq_sum_of_fintype]
  refine (Fintype.sum_equiv bool4SubtypeEquivTutte (fun b : Bool × Bool × Bool × Bool ↦
      let c := (if b.1 then 1 else 0) + (if b.2.1 then 1 else 0) +
        (if b.2.2.1 then 1 else 0) + (if b.2.2.2 then 1 else 0)
      let r := if b.2.1 && b.2.2.1 && b.2.2.2 then c - 1 else c
      (MvPolynomial.X (0 : Fin 2) - 1) ^ (3 - r) * (MvPolynomial.X (1 : Fin 2) - 1) ^ (c - r))
    (fun A ↦ MvPolynomial.C (upwardExt (constOne (Fin 4))
        (labelImage (cycleMatroidLabel s) A.1)) *
      (MvPolynomial.X (0 : Fin 2) - 1) ^ (M.rank - M.rk A.1) *
      (MvPolynomial.X (1 : Fin 2) - 1) ^ (A.1.ncard - M.rk A.1))
    fun ⟨b₀, b₁, b₂, b₃⟩ ↦ ?_).symm.trans ?_
  · dsimp only [M, bool4SubtypeEquivTutte, Equiv.trans_apply, Equiv.coe_fn_mk]
    have hcard : #(bool4ToFinsetTutte (b₀, b₁, b₂, b₃)) = (if b₀ then 1 else 0) +
        (if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) := by
      cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> decide
    rw [upwardExt_constOne, map_one, one_mul, rank_exampleGraphG44_tutte,
      rk_bool4ToFinsetTutte, Set.ncard_coe_finset, hcard]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.and_true,
      Bool.and_false, ↓reduceIte]; ring
private lemma eval_23_literal_eq {d : ℕ} (s : ↥E(exampleGraphG44) → Fin 4) (f : Space (Fin 4) d)
    {val : ℝ} (hval : MvPolynomial.eval ![-2, -3]
      (weightedTuttePoly f exampleGraphG44.cycleMatroid (cycleMatroidLabel s)) = val) :
    MvPolynomial.eval ![2, 3] (∑ q ∈ range (E(exampleGraphG44).ncard + 1),
      (-1 : MvPolynomial (Fin 2) ℝ) ^ (q + 1) * tutteCochainFQDim exampleGraphG44 s f q) =
      3 * val := by
  have hev := eval_weightedTuttePoly_eq_eval_tutteCochainFQDim exampleGraphG44 s f (x := -2)
    (y := -3) (by norm_num)
  rw [hval, rank_exampleGraphG44_tutte, componentCount_exampleGraphG44] at hev
  norm_num at hev; rw [ncard_edgeSet_exampleGraphG44]; simp only [map_sum, map_mul, map_pow,
    map_neg, map_one, pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]; linarith
/-- Concrete counterexample refuting the literal weighted Tutte categorification identity on
`exampleGraphG44` with `f = tutteLinWeightFin4 1 (-1) 0 0 ∈ harmonicSpace (Fin 4) 1`: evaluating
at `(2, 3)` gives `-1` on the LHS versus `-33` on the literal RHS. -/
theorem exampleGraphG44_tutteCate_counterexample :
    let f := tutteLinWeightFin4 1 (-1) 0 0
    let literalRHS : MvPolynomial (Fin 2) ℝ :=
      ∑ q ∈ range (E(exampleGraphG44).ncard + 1), (-1 : MvPolynomial (Fin 2) ℝ) ^ (q + 1) *
        tutteCochainFQDim exampleGraphG44 (⇑exampleLabelG44) f q
    f ∈ harmonicSpace (Fin 4) 1 ∧ MvPolynomial.eval ![2, 3] (weightedTuttePoly f
        exampleGraphG44.cycleMatroid (cycleMatroidLabel (⇑exampleLabelG44))) = -1 ∧
      MvPolynomial.eval ![2, 3] literalRHS = -33 ∧ weightedTuttePoly f
        exampleGraphG44.cycleMatroid (cycleMatroidLabel (⇑exampleLabelG44)) ≠ literalRHS := by
  have hpoly := weightedTuttePoly_exampleGraphG44_of_mem_harmonicSpace
    harmonic_tutteLinWeightFin4_1_neg1_0_0
  rw [coe_cycleMatroidLabelEquiv] at hpoly
  have heval (x y : ℝ) : MvPolynomial.eval ![x, y] (weightedTuttePoly
      (tutteLinWeightFin4 1 (-1) 0 0) exampleGraphG44.cycleMatroid
      (cycleMatroidLabel (⇑exampleLabelG44))) = -(x - 1) * (y - 1) + 1 := by
    rw [hpoly]; simp only [tutteLinWeightFin4_singleton, map_add, map_mul, map_sub, map_one,
      MvPolynomial.eval_C, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]; ring
  have hm := eval_23_literal_eq (⇑exampleLabelG44) (tutteLinWeightFin4 1 (-1) 0 0)
    (by rw [heval]; norm_num : _ = (-11 : ℝ))
  exact ⟨harmonic_tutteLinWeightFin4_1_neg1_0_0, by rw [heval]; norm_num, by linarith,
    fun heq ↦ by have := congrArg (MvPolynomial.eval ![2, 3]) heq; rw [heval] at this; linarith⟩
/-- Concrete counterexample refuting the literal weighted Tutte invariant identity on
`exampleGraphG44` with `f = constOne (Fin 4) ∈ harmonicSpace (Fin 4) 0`: at `(2, 3)`, the LHS
evaluates to `432` while the literal RHS evaluates to `144`. -/
theorem exampleGraphG44_tutteCate_inv_counterexample :
    let f := constOne (Fin 4)
    let literalInvRHS : MvPolynomial (Fin 2) ℝ :=
      ∑ᶠ s : ↥E(exampleGraphG44) ≃ Fin 4, ∑ q ∈ range (E(exampleGraphG44).ncard + 1),
        (-1 : MvPolynomial (Fin 2) ℝ) ^ (q + 1) * tutteCochainFQDim exampleGraphG44 (⇑s) f q
    f ∈ harmonicSpace (Fin 4) 0 ∧
      MvPolynomial.eval ![2, 3] (weightedTutteInv f exampleGraphG44.cycleMatroid) = 432 ∧
      MvPolynomial.eval ![2, 3] literalInvRHS = 144 ∧
      weightedTutteInv f exampleGraphG44.cycleMatroid ≠ literalInvRHS := by
  classical
  let _ : Fintype (↥E(exampleGraphG44) ≃ Fin 4) := Fintype.ofFinite _
  let _ : Fintype (↥exampleGraphG44.cycleMatroid.E ≃ Fin 4) := Fintype.ofFinite _
  have hcard : Fintype.card (↥E(exampleGraphG44) ≃ Fin 4) = 24 := by
    rw [Fintype.card_congr (Equiv.equivCongr exampleLabelG44 (Equiv.refl (Fin 4))),
      Fintype.card_perm, Fintype.card_fin]; decide
  have heval_c (x y : ℝ) (s : ↥E(exampleGraphG44) ≃ Fin 4) : MvPolynomial.eval ![x, y]
      (weightedTuttePoly (constOne (Fin 4)) exampleGraphG44.cycleMatroid
        (cycleMatroidLabel (⇑s))) = x * (x ^ 2 + x + y) := by
    rw [weightedTuttePoly_constOne_exampleGraphG44]
    simp only [map_mul, map_add, map_pow, MvPolynomial.eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hL : MvPolynomial.eval ![2, 3]
      (weightedTutteInv (constOne (Fin 4)) exampleGraphG44.cycleMatroid) = 432 := by
    rw [weightedTutteInv_def, ← finsum_comp_equiv (cycleMatroidLabelEquivOfGraph exampleGraphG44),
      finsum_eq_sum_of_fintype, map_sum]
    simp only [cycleMatroidLabelEquivOfGraph_apply, coe_cycleMatroidLabelEquiv, heval_c,
      Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
  have hR : MvPolynomial.eval ![2, 3]
      (∑ᶠ s : ↥E(exampleGraphG44) ≃ Fin 4, ∑ q ∈ range (E(exampleGraphG44).ncard + 1),
        (-1 : MvPolynomial (Fin 2) ℝ) ^ (q + 1) *
          tutteCochainFQDim exampleGraphG44 (⇑s) (constOne (Fin 4)) q) = 144 := by
    rw [finsum_eq_sum_of_fintype, map_sum]
    have hterm (s : ↥E(exampleGraphG44) ≃ Fin 4) : MvPolynomial.eval ![2, 3]
        (∑ q ∈ range (E(exampleGraphG44).ncard + 1), (-1 : MvPolynomial (Fin 2) ℝ) ^ (q + 1) *
          tutteCochainFQDim exampleGraphG44 (⇑s) (constOne (Fin 4)) q) = 6 := by
      rw [eval_23_literal_eq (⇑s) (constOne (Fin 4)) (val := 2) (by rw [heval_c]; norm_num)]
      norm_num
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul]; norm_num
  exact ⟨constOne_mem_harmonicSpace, hL, hR, fun heq ↦ by
    have := congrArg (MvPolynomial.eval ![2, 3]) heq; linarith⟩
end TutteCategorificationThm
end Papers.arxiv_2203_14366
