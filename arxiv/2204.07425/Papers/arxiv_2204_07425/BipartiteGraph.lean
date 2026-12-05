module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koyo Hayashi, Hiroshi Hirai, Keiya Sakabe,
   "Finding Hall Blockers by Matrix Scaling", arXiv:2204.07425 (v2),
   https://arxiv.org/abs/2204.07425, DOI: https://doi.org/10.1287/moor.2022.0198. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2204_07425.Defs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import TauCeti.Combinatorics.Hall.Deficiency
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bipartite Graph Bridge, Hall Theorem, König–Egerváry, and Sorted Prefix API

Formalizes the Section 4 bipartite biadjacency bridge, balanced Hall marriage theorem
(`|U| = |V|`), König–Egerváry maximum matching theorem, and monotone-ordering prefix machinery
from `matrixscaling_rev.tex` (`arXiv:2204.07425v2`, lines
1151–1184, 1280–1283) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_07425

open Matrix

/-! ### Bipartite graph, biadjacency matrix, Hall, and König–Egerváry -/

section BipartiteBridge
variable {U V : Type*}

/-- Neighborhood in `V` of a left vertex `u : U` in a bipartite graph on `U ⊕ V`. -/
noncomputable def bipartiteNeighborFinset [Fintype V] (G : SimpleGraph (U ⊕ V)) (u : U) :
    Finset V := by
  classical exact Finset.univ.filter fun v ↦ G.Adj (Sum.inl u) (Sum.inr v)

/-- Definitional equality for `bipartiteNeighborFinset`. -/
theorem bipartiteNeighborFinset_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (u : U) :
    bipartiteNeighborFinset G u =
      (by classical exact Finset.univ.filter fun v ↦ G.Adj (Sum.inl u) (Sum.inr v)) := by
  rfl

/-- Membership characterization for `bipartiteNeighborFinset`. -/
@[simp, grind =] theorem mem_bipartiteNeighborFinset_iff [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {u : U} {v : V} : v ∈ bipartiteNeighborFinset G u ↔ G.Adj (Sum.inl u) (Sum.inr v) := by
  rw [bipartiteNeighborFinset_def]; simp

/-- Right neighborhood `Γ(X) ⊆ V` of a subset `X ⊆ U` in a bipartite graph on `U ⊕ V`. -/
noncomputable def bipartiteBiUnion [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    Finset V := by
  classical exact X.biUnion (bipartiteNeighborFinset G)

/-- Definitional equality for `bipartiteBiUnion`. -/
theorem bipartiteBiUnion_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    bipartiteBiUnion G X = (by classical exact X.biUnion (bipartiteNeighborFinset G)) := by
  rfl

/-- Membership characterization for `bipartiteBiUnion`. -/
@[simp, grind =] theorem mem_bipartiteBiUnion_iff [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {X : Finset U} {v : V} :
    v ∈ bipartiteBiUnion G X ↔ ∃ u ∈ X, G.Adj (Sum.inl u) (Sum.inr v) := by
  classical
  rw [bipartiteBiUnion_def, Finset.mem_biUnion]; simp

/-- The bipartite neighborhood of the empty set is empty. -/
theorem bipartiteBiUnion_empty [Fintype V] (G : SimpleGraph (U ⊕ V)) :
    bipartiteBiUnion G ∅ = ∅ := by
  classical
  ext v; simp

/-- `bipartiteBiUnion G X` agrees with `X.biUnion (bipartiteNeighborFinset G)` for any
`DecidableEq V`. -/
theorem bipartiteBiUnion_eq_biUnion [Fintype V] [DecidableEq V] (G : SimpleGraph (U ⊕ V))
    (X : Finset U) : bipartiteBiUnion G X = X.biUnion (bipartiteNeighborFinset G) := by
  ext v; simp

/-- Biadjacency matrix `A_G` of a graph on `U ⊕ V`, with `(A_G)_{u, v} = 1` iff `u ~ v`. -/
noncomputable def biadjMatrix (G : SimpleGraph (U ⊕ V)) : Matrix U V ℝ := by
  classical exact Matrix.of fun u v ↦ if G.Adj (Sum.inl u) (Sum.inr v) then 1 else 0

/-- Definitional equality for `biadjMatrix`. -/
theorem biadjMatrix_def (G : SimpleGraph (U ⊕ V)) :
    biadjMatrix G =
      (by classical exact Matrix.of fun u v ↦ if G.Adj (Sum.inl u) (Sum.inr v) then 1 else 0) := by
  rfl

/-- Entry evaluation of `biadjMatrix G` on an adjacent pair. -/
theorem biadjMatrix_apply_of_adj {G : SimpleGraph (U ⊕ V)} {u : U} {v : V}
    (h : G.Adj (Sum.inl u) (Sum.inr v)) : biadjMatrix G u v = 1 := by
  rw [biadjMatrix_def, of_apply]; simp [h]

/-- Entry evaluation of `biadjMatrix G` on a non-adjacent pair. -/
theorem biadjMatrix_apply_of_not_adj {G : SimpleGraph (U ⊕ V)} {u : U} {v : V}
    (h : ¬ G.Adj (Sum.inl u) (Sum.inr v)) : biadjMatrix G u v = 0 := by
  rw [biadjMatrix_def, of_apply]; simp [h]

/-- Nonzero entries of `biadjMatrix G` correspond to edges between `U` and `V`. -/
@[grind =] theorem biadjMatrix_ne_zero_iff {G : SimpleGraph (U ⊕ V)} {u : U} {v : V} :
    biadjMatrix G u v ≠ 0 ↔ G.Adj (Sum.inl u) (Sum.inr v) := by
  rw [biadjMatrix_def, of_apply]; split_ifs <;> simp_all

/-- Zero entries of `biadjMatrix G` correspond to non-edges between `U` and `V`. -/
@[simp, grind =] theorem biadjMatrix_eq_zero_iff {G : SimpleGraph (U ⊕ V)} {u : U} {v : V} :
    biadjMatrix G u v = 0 ↔ ¬ G.Adj (Sum.inl u) (Sum.inr v) := by
  rw [← not_iff_not, not_not]; exact biadjMatrix_ne_zero_iff

/-- Every entry of `biadjMatrix G` is nonnegative. -/
theorem biadjMatrix_nonneg (G : SimpleGraph (U ⊕ V)) (u : U) (v : V) :
    0 ≤ biadjMatrix G u v := by
  rw [biadjMatrix_def, of_apply]; split_ifs <;> norm_num

/-- Every entry of `biadjMatrix G` is at most `1`. -/
theorem biadjMatrix_le_one (G : SimpleGraph (U ⊕ V)) (u : U) (v : V) :
    biadjMatrix G u v ≤ 1 := by
  rw [biadjMatrix_def, of_apply]; split_ifs <;> norm_num

/-- Every row of `biadjMatrix G` has positive sum when `G` is bipartite with no isolated node. -/
theorem biadjMatrix_row_pos [Fintype V] {G : SimpleGraph (U ⊕ V)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (u : U) : 0 < ∑ v : V, biadjMatrix G u v := by
  obtain ⟨y, hy⟩ := hiso (Sum.inl u)
  obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj (Set.mem_range_self u) hy
  exact lt_of_lt_of_le (by rw [biadjMatrix_apply_of_adj hy]; exact zero_lt_one)
    (Finset.single_le_sum (fun v' _ ↦ biadjMatrix_nonneg G u v') (Finset.mem_univ v))

/-- Every column of `biadjMatrix G` has positive sum when `G` is bipartite with no isolated
node. -/
theorem biadjMatrix_col_pos [Fintype U] {G : SimpleGraph (U ⊕ V)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hiso : ∀ x : U ⊕ V, ∃ y, G.Adj x y) (v : V) : 0 < ∑ u : U, biadjMatrix G u v := by
  obtain ⟨y, hy⟩ := hiso (Sum.inr v)
  obtain ⟨u, rfl⟩ := hbip.mem_of_mem_adj' (Set.mem_range_self v) hy.symm
  exact lt_of_lt_of_le (by rw [biadjMatrix_apply_of_adj hy.symm]; exact zero_lt_one)
    (Finset.single_le_sum (fun u' _ ↦ biadjMatrix_nonneg G u' v) (Finset.mem_univ u))

/-- Support-graph column neighborhood of `biadjMatrix G` equals `bipartiteBiUnion G`. -/
theorem neighborColFinset_biadjMatrix [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    neighborColFinset (biadjMatrix G) X = bipartiteBiUnion G X := by
  ext v; simp

/-- All-ones column weight of `neighborColFinset (biadjMatrix G) X` equals `|Γ(X)|`. -/
theorem neighborColWeight_biadjMatrix_ones [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    neighborColWeight (biadjMatrix G) (fun _ ↦ 1) X = ((bipartiteBiUnion G X).card : ℝ) := by
  rw [neighborColWeight_apply, neighborColFinset_biadjMatrix, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- A subset `X ⊆ U` is a Hall blocker if `|Γ(X)| < |X|`. -/
def IsHallBlocker [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) : Prop :=
  (bipartiteBiUnion G X).card < X.card

/-- Definitional equality for `IsHallBlocker`. -/
theorem isHallBlocker_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    IsHallBlocker G X = ((bipartiteBiUnion G X).card < X.card) := by
  rfl

/-- Characterization of `IsHallBlocker`. -/
@[simp, grind =] theorem isHallBlocker_iff [Fintype V] {G : SimpleGraph (U ⊕ V)} {X : Finset U} :
    IsHallBlocker G X ↔ (bipartiteBiUnion G X).card < X.card :=
  Iff.rfl

/-- A subset `X ⊆ U` has maximum deficiency if it maximizes `|X| - |Γ(X)|` over `X ⊆ U`. -/
def IsMaxDeficiencySet [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) : Prop :=
  ∀ X' : Finset U, (X'.card : ℤ) - ((bipartiteBiUnion G X').card : ℤ) ≤
    (X.card : ℤ) - ((bipartiteBiUnion G X).card : ℤ)

/-- Definitional equality for `IsMaxDeficiencySet`. -/
theorem isMaxDeficiencySet_def [Fintype V] (G : SimpleGraph (U ⊕ V)) (X : Finset U) :
    IsMaxDeficiencySet G X = (∀ X' : Finset U, (X'.card : ℤ) - ((bipartiteBiUnion G X').card : ℤ) ≤
      (X.card : ℤ) - ((bipartiteBiUnion G X).card : ℤ)) := by
  rfl

/-- Characterization of `IsMaxDeficiencySet`. -/
@[simp, grind =] theorem isMaxDeficiencySet_iff [Fintype V] {G : SimpleGraph (U ⊕ V)}
    {X : Finset U} : IsMaxDeficiencySet G X ↔
      ∀ X' : Finset U, (X'.card : ℤ) - ((bipartiteBiUnion G X').card : ℤ) ≤
        (X.card : ℤ) - ((bipartiteBiUnion G X).card : ℤ) :=
  Iff.rfl

/-- Every maximum-deficiency set has nonnegative deficiency `|Γ(X)| ≤ |X|`. -/
theorem IsMaxDeficiencySet.card_biUnion_le [Fintype V] {G : SimpleGraph (U ⊕ V)} {X : Finset U}
    (hX : IsMaxDeficiencySet G X) : (bipartiteBiUnion G X).card ≤ X.card := by
  have h0 := hX ∅; rw [bipartiteBiUnion_empty] at h0; simp only [Finset.card_empty, Nat.cast_zero,
    sub_self] at h0; omega

/-- A subset `X ⊆ U` maximizes `|X| - |Γ(X)|` iff its integer deficiency equals
`Finset.hallDeficiency (bipartiteNeighborFinset G)`. -/
theorem isMaxDeficiencySet_iff_int_sub_eq_hallDeficiency [Fintype U] [Fintype V] [DecidableEq V]
    {G : SimpleGraph (U ⊕ V)} {X : Finset U} :
    IsMaxDeficiencySet G X ↔
      (X.card : ℤ) - ((bipartiteBiUnion G X).card : ℤ) =
        (Finset.hallDeficiency (bipartiteNeighborFinset G) : ℤ) := by
  refine ⟨fun hX ↦ ?_, fun hX X' ↦ ?_⟩
  · have hle : (bipartiteBiUnion G X).card ≤ X.card := hX.card_biUnion_le
    have hupper := Finset.card_sub_card_biUnion_le_hallDeficiency (bipartiteNeighborFinset G) X
    rw [← bipartiteBiUnion_eq_biUnion] at hupper
    obtain ⟨S, hS⟩ := Finset.exists_card_sub_card_biUnion_eq_hallDeficiency
      (bipartiteNeighborFinset G)
    rw [← bipartiteBiUnion_eq_biUnion] at hS
    have hlower : (Finset.hallDeficiency (bipartiteNeighborFinset G) : ℤ) ≤
        (X.card : ℤ) - ((bipartiteBiUnion G X).card : ℤ) := by
      rcases Nat.eq_zero_or_pos (Finset.hallDeficiency (bipartiteNeighborFinset G)) with hd | hd
      · rw [hd]; omega
      · have hSlt : (bipartiteBiUnion G S).card < S.card := by omega
        have hXS := hX S; omega
    omega
  · have hupper := Finset.card_sub_card_biUnion_le_hallDeficiency (bipartiteNeighborFinset G) X'
    rw [← bipartiteBiUnion_eq_biUnion] at hupper; omega

/-- Natural-number characterization of `IsMaxDeficiencySet` via `Finset.hallDeficiency`. -/
theorem isMaxDeficiencySet_iff_sub_eq_hallDeficiency [Fintype U] [Fintype V] [DecidableEq V]
    {G : SimpleGraph (U ⊕ V)} {X : Finset U} :
    IsMaxDeficiencySet G X ↔
      (bipartiteBiUnion G X).card ≤ X.card ∧
        X.card - (bipartiteBiUnion G X).card =
          Finset.hallDeficiency (bipartiteNeighborFinset G) := by
  rw [isMaxDeficiencySet_iff_int_sub_eq_hallDeficiency]; omega

private lemma card_edgeSet_ncard_eq_card_leftVerts [Fintype U]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : M.IsMatching) [DecidablePred fun u : U ↦ Sum.inl u ∈ M.verts] :
    M.edgeSet.ncard = (Finset.univ.filter fun u : U ↦ Sum.inl u ∈ M.verts).card := by
  let D := Finset.univ.filter fun u : U ↦ Sum.inl u ∈ M.verts
  have hex : ∀ u : D, ∃ v : V, M.Adj (Sum.inl u.1) (Sum.inr v) := fun u ↦ by
    obtain ⟨w, hw, _⟩ := hM (Finset.mem_filter.mp u.2).2
    obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj (Set.mem_range_self u.1) (M.adj_sub hw)
    exact ⟨v, hw⟩
  choose f hf using hex
  let φ : D → M.edgeSet := fun u ↦ ⟨s(Sum.inl u.1, Sum.inr (f u)), hf u⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun u₁ u₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Sum.inl.inj h1)
      · exact absurd h1 Sum.inl_ne_inr
    · induction e using Sym2.ind with
      | _ x y =>
        have hxy : M.Adj x y := he
        rcases hbip.mem_of_adj (M.adj_sub hxy) with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ | ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
        · have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu ▸ hxy.fst_mem⟩
          have hfv : f ⟨u, huD⟩ = v :=
            Sum.inr.inj (hM.eq_of_adj_left (hf ⟨u, huD⟩) (hu ▸ hv ▸ hxy))
          refine ⟨⟨u, huD⟩, Subtype.ext ?_⟩
          apply Sym2.eq_iff.mpr; left
          exact ⟨hu, (congrArg Sum.inr hfv).trans hv⟩
        · have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu ▸ hxy.snd_mem⟩
          have hfv : f ⟨u, huD⟩ = v :=
            Sum.inr.inj (hM.eq_of_adj_left (hf ⟨u, huD⟩) (hu ▸ hv ▸ hxy.symm))
          refine ⟨⟨u, huD⟩, Subtype.ext ?_⟩
          apply Sym2.eq_iff.mpr; right
          exact ⟨hu, (congrArg Sum.inr hfv).trans hv⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective φ hφ_bij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma matching_to_partialInjective [Fintype U] [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    {M : G.Subgraph} (hM : M.IsMatching) [DecidablePred fun u : U ↦ Sum.inl u ∈ M.verts] :
    let D := Finset.univ.filter fun u : U ↦ Sum.inl u ∈ M.verts
    ∃ f : D → V, Function.Injective f ∧ ∀ u : D, f u ∈ bipartiteNeighborFinset G u.1 := by
  intro D
  have hex : ∀ u : D, ∃ v : V, M.Adj (Sum.inl u.1) (Sum.inr v) := fun u ↦ by
    obtain ⟨w, hw, _⟩ := hM (Finset.mem_filter.mp u.2).2
    obtain ⟨v, rfl⟩ := hbip.mem_of_mem_adj (Set.mem_range_self u.1) (M.adj_sub hw)
    exact ⟨v, hw⟩
  choose f hf using hex
  refine ⟨f, fun u₁ u₂ hfeq ↦ Subtype.ext <| Sum.inl.inj <|
    hM.eq_of_adj_right (hf u₁) (hfeq ▸ hf u₂), fun u ↦
    mem_bipartiteNeighborFinset_iff.mpr (M.adj_sub (hf u))⟩

private lemma partialInjective_to_matching [Fintype V]
    {G : SimpleGraph (U ⊕ V)} (D : Finset U) (f : D → V) (hf : Function.Injective f)
    (hft : ∀ u : D, f u ∈ bipartiteNeighborFinset G u.1) :
    ∃ M : G.Subgraph, M.IsMatching ∧
      M.verts = (Sum.inl '' (D : Set U)) ∪ (Sum.inr '' Set.range f) := by
  let s : Set (U ⊕ V) := Sum.inl '' (D : Set U)
  let t : Set (U ⊕ V) := Sum.inr '' Set.range f
  have hdisj : Disjoint s t := Set.disjoint_left.mpr fun _ hs ht ↦ by
    rcases hs with ⟨_, _, rfl⟩; rcases ht with ⟨_, _, h⟩; exact Sum.inl_ne_inr h.symm
  let e1 : D ≃ s :=
    { toFun := fun u ↦ ⟨Sum.inl u.1, u.1, u.2, rfl⟩
      invFun := fun x ↦ ⟨x.2.choose, x.2.choose_spec.1⟩
      left_inv := fun u ↦ Subtype.ext <| Sum.inl.inj
        (⟨u.1, u.2, rfl⟩ : Sum.inl u.1 ∈ s).choose_spec.2
      right_inv := fun x ↦ Subtype.ext x.2.choose_spec.2 }
  let e2 : D ≃ t :=
    { toFun := fun u ↦ ⟨Sum.inr (f u), f u, ⟨u, rfl⟩, rfl⟩
      invFun := fun y ↦ y.2.choose_spec.1.choose
      left_inv := fun u ↦ hf <| Sum.inr.inj <| by
        have h1 := (⟨f u, ⟨u, rfl⟩, rfl⟩ : Sum.inr (f u) ∈ t).choose_spec
        exact (congrArg Sum.inr h1.1.choose_spec).trans h1.2
      right_inv := fun y ↦ Subtype.ext <| by
        have h1 := y.2.choose_spec
        exact (congrArg Sum.inr h1.1.choose_spec).trans h1.2 }
  let e : s ≃ t := e1.symm.trans e2
  have hadj : ∀ x : s, G.Adj x.1 (e x).1 := fun x ↦ by
    have h1 : Sum.inl (e1.symm x).1 = x.1 := x.2.choose_spec.2
    rw [← h1]
    exact mem_bipartiteNeighborFinset_iff.mp (hft (e1.symm x))
  obtain ⟨M, hMv, hM⟩ := SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    hdisj e hadj
  exact ⟨M, hM, hMv⟩

/-- Hall's marriage theorem for a balanced bipartite graph `(|U| = |V|)` on `U ⊕ V`. -/
theorem hall_perfectMatching_iff [Fintype U] [Fintype V] {G : SimpleGraph (U ⊕ V)}
    (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr))
    (hcard : Fintype.card U = Fintype.card V) :
    (∃ M : G.Subgraph, M.IsPerfectMatching) ↔
      ∀ X : Finset U, X.card ≤ (bipartiteBiUnion G X).card := by
  classical
  refine ⟨fun ⟨M, hM⟩ X ↦ ?_, fun hHall ↦ ?_⟩
  · obtain ⟨f, hf, hft⟩ := matching_to_partialInjective hbip hM.1
    have hD : (Finset.univ.filter fun u : U ↦ Sum.inl u ∈ M.verts) = Finset.univ := by
      ext u; simp [hM.2 (Sum.inl u)]
    have hle := Finset.card_add_card_le_card_add_card_biUnion_of_partialInjective
      (bipartiteNeighborFinset G) _ X f hf hft
    rw [hD, Finset.card_univ, ← bipartiteBiUnion_eq_biUnion] at hle; omega
  · have hdef : Finset.hallDeficiency (bipartiteNeighborFinset G) = 0 :=
      (Finset.hallDeficiency_eq_zero_iff (bipartiteNeighborFinset G)).mpr fun S ↦ by
        rw [← bipartiteBiUnion_eq_biUnion]; exact hHall S
    obtain ⟨f, hf, hft⟩ := (Finset.hallDeficiency_eq_zero_iff_existsInjective
      (bipartiteNeighborFinset G)).mp hdef
    let f' : ↥(Finset.univ : Finset U) → V := fun u ↦ f u.1
    have hf' : Function.Injective f' := fun _ _ h ↦ Subtype.ext (hf h)
    obtain ⟨M, hM, hMv⟩ := partialInjective_to_matching Finset.univ f' hf' fun u ↦ hft u.1
    have hsurj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩ |>.2
    refine ⟨M, hM, fun x ↦ ?_⟩
    rw [hMv]
    rcases x with u | v
    · exact Or.inl ⟨u, Finset.mem_univ u, rfl⟩
    · obtain ⟨u, rfl⟩ := hsurj v
      exact Or.inr ⟨f u, ⟨⟨u, Finset.mem_univ u⟩, rfl⟩, rfl⟩

/-- König–Egerváry theorem: the maximum matching cardinality in a bipartite graph equals
`|U| - hallDeficiency`. -/
theorem konig_egervary_maxMatching [Fintype U] [Fintype V] [DecidableEq V]
    {G : SimpleGraph (U ⊕ V)} (hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)) :
    IsGreatest {m : ℕ | ∃ M : G.Subgraph, M.IsMatching ∧ M.edgeSet.ncard = m}
      (Fintype.card U - Finset.hallDeficiency (bipartiteNeighborFinset G)) := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨D, f, hf, hft, hDcard⟩ :=
      Finset.exists_partialInjective_card_eq_card_sub_hallDeficiency (bipartiteNeighborFinset G)
    obtain ⟨M, hM, hMv⟩ := partialInjective_to_matching D f hf hft
    refine ⟨M, hM, ?_⟩
    rw [card_edgeSet_ncard_eq_card_leftVerts hbip hM]
    have hfilt : (Finset.univ.filter fun u : U ↦ Sum.inl u ∈ M.verts) = D := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMv, Set.mem_union,
        Set.mem_image, Finset.mem_coe]
      exact ⟨fun h ↦ h.elim (fun ⟨_, ha, h⟩ ↦ Sum.inl.inj h ▸ ha)
        (fun ⟨_, _, h⟩ ↦ absurd h Sum.inr_ne_inl), fun hu ↦ Or.inl ⟨u, hu, rfl⟩⟩
    rw [hfilt, hDcard]
  · rintro m ⟨M, hM, rfl⟩
    rw [card_edgeSet_ncard_eq_card_leftVerts hbip hM]
    obtain ⟨f, hf, hft⟩ := matching_to_partialInjective hbip hM
    exact Finset.card_le_card_sub_hallDeficiency_of_partialInjective
      (bipartiteNeighborFinset G) _ f hf hft

/-- Maximum matching cardinality expressed via any maximum-deficiency subset `X ⊆ U`. -/
theorem card_sub_hallDeficiency_eq_of_isMaxDeficiencySet [Fintype U] [Fintype V] [DecidableEq V]
    {G : SimpleGraph (U ⊕ V)} {X : Finset U} (hX : IsMaxDeficiencySet G X) :
    Fintype.card U - Finset.hallDeficiency (bipartiteNeighborFinset G) =
      Fintype.card U - X.card + (bipartiteBiUnion G X).card := by
  obtain ⟨hle, heq⟩ := isMaxDeficiencySet_iff_sub_eq_hallDeficiency.mp hX
  have hXU : X.card ≤ Fintype.card U := Finset.card_le_univ X
  omega
end BipartiteBridge

/-! ### Sinkhorn & Sorting algorithm and monotone ordering prefixes -/

section SinkhornSorting
variable {U V : Type*}

/-- Row-marginal vector `p = N_ℓ 1` after `ℓ` iterations of Sinkhorn scaling on `biadjMatrix G`. -/
noncomputable def sinkhornRowMarginal [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V)) (ℓ : ℕ)
    (u : U) : ℝ :=
  ∑ v : V, (sinkhornPair (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 u v

/-- Unapplied definitional equality for `sinkhornRowMarginal`. -/
theorem sinkhornRowMarginal_def [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V)) (ℓ : ℕ) :
    sinkhornRowMarginal G ℓ =
      fun u ↦ ∑ v : V, (sinkhornPair (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 u v := by
  rfl

/-- Evaluation of `sinkhornRowMarginal G ℓ u`. -/
@[simp, grind =] theorem sinkhornRowMarginal_apply [Fintype U] [Fintype V]
    (G : SimpleGraph (U ⊕ V)) (ℓ : ℕ) (u : U) :
    sinkhornRowMarginal G ℓ u =
      ∑ v : V, (sinkhornPair (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 u v := by
  rfl

/-- Equivalence between `sinkhornPair`'s second component and `ℓ`-fold `(C ∘ R)` iteration from
`C(A_G)`. -/
theorem sinkhornRowMarginal_eq_iterate [Fintype U] [Fintype V] (G : SimpleGraph (U ⊕ V)) (ℓ : ℕ) :
    (sinkhornPair (biadjMatrix G) (fun _ ↦ 1) (fun _ ↦ 1) ℓ).2 =
      (colMargScale (fun _ ↦ 1) ∘ rowMargScale (fun _ ↦ 1))^[ℓ]
        (colMargScale (fun _ ↦ 1) (biadjMatrix G)) := by
  induction ℓ with
  | zero => exact sinkhornPair_zero_snd _ _ _
  | succ k ih =>
    rw [sinkhornPair_succ_snd, sinkhornPair_fst, ih, Function.iterate_succ_apply']
    rfl

/-- A subset `S ⊆ U` is a sorted prefix for `p : U → ℝ` if every element of `S` has value at most
every element outside `S`. -/
def IsSortedPrefix (p : U → ℝ) (S : Finset U) : Prop :=
  ∀ u ∈ S, ∀ v ∉ S, p u ≤ p v

/-- Definitional equality for `IsSortedPrefix`. -/
theorem isSortedPrefix_def (p : U → ℝ) (S : Finset U) :
    IsSortedPrefix p S = (∀ u ∈ S, ∀ v ∉ S, p u ≤ p v) := by
  rfl

/-- Characterization of `IsSortedPrefix`. -/
@[simp, grind =] theorem isSortedPrefix_iff {p : U → ℝ} {S : Finset U} :
    IsSortedPrefix p S ↔ ∀ u ∈ S, ∀ v ∉ S, p u ≤ p v :=
  Iff.rfl

/-- Prefix `{σ(0), ..., σ(k - 1)}` of an ordering `σ : Fin (Fintype.card U) ≃ U`. -/
noncomputable def monotoneOrderingPrefix [Fintype U] (σ : Fin (Fintype.card U) ≃ U) (k : ℕ) :
    Finset U := by
  classical exact (Finset.univ.filter fun m : Fin (Fintype.card U) ↦ m.1 < k).image σ

/-- Definitional equality for `monotoneOrderingPrefix`. -/
theorem monotoneOrderingPrefix_def [Fintype U] (σ : Fin (Fintype.card U) ≃ U) (k : ℕ) :
    monotoneOrderingPrefix σ k =
      (by classical exact (Finset.univ.filter fun m : Fin (Fintype.card U) ↦ m.1 < k).image σ) := by
  rfl

/-- Membership characterization for `monotoneOrderingPrefix`. -/
@[simp, grind =] theorem mem_monotoneOrderingPrefix_iff [Fintype U]
    {σ : Fin (Fintype.card U) ≃ U} {k : ℕ} {u : U} :
    u ∈ monotoneOrderingPrefix σ k ↔ (σ.symm u).1 < k := by
  classical
  rw [monotoneOrderingPrefix_def, Finset.mem_image]
  refine ⟨fun ⟨m, hm, hmu⟩ ↦ ?_, fun hu ↦ ⟨σ.symm u, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hu⟩, σ.apply_symm_apply u⟩⟩
  rw [← hmu, σ.symm_apply_apply]; exact (Finset.mem_filter.mp hm).2

/-- Cardinality of `monotoneOrderingPrefix σ k` equals `k` for `k ≤ Fintype.card U`. -/
theorem card_monotoneOrderingPrefix [Fintype U] (σ : Fin (Fintype.card U) ≃ U) {k : ℕ}
    (hk : k ≤ Fintype.card U) : (monotoneOrderingPrefix σ k).card = k := by
  classical
  rw [monotoneOrderingPrefix_def, Finset.card_image_of_injective _ σ.injective]
  have hbij : (Finset.univ.filter fun m : Fin (Fintype.card U) ↦ m.1 < k) =
      Finset.univ.image
        (fun i : Fin k ↦ (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin (Fintype.card U))) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hm ↦ ⟨⟨m.1, hm⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.2⟩
  rw [hbij, Finset.card_image_of_injective _ fun i j h ↦ Fin.ext (Fin.mk.inj h), Finset.card_fin]

/-- Every real-valued function on a finite type admits a monotone ordering. -/
theorem exists_monotone_ordering [Fintype U] (p : U → ℝ) :
    ∃ σ : Fin (Fintype.card U) ≃ U, Monotone (p ∘ σ) := by
  let e : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  refine ⟨(Tuple.sort (p ∘ e)).trans e, ?_⟩
  simpa [Function.comp_assoc] using Tuple.monotone_sort (p ∘ e)

/-- Every prefix of a monotone ordering is a sorted prefix. -/
theorem isSortedPrefix_monotoneOrderingPrefix [Fintype U] {p : U → ℝ}
    {σ : Fin (Fintype.card U) ≃ U} (hσ : Monotone (p ∘ σ)) (k : ℕ) :
    IsSortedPrefix p (monotoneOrderingPrefix σ k) := by
  intro u hu v hv
  rw [mem_monotoneOrderingPrefix_iff] at hu hv
  have hle : σ.symm u ≤ σ.symm v := Fin.le_def.mpr (by omega)
  simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hσ hle

/-- Strict separation of `S` from its complement forces `S` to appear as a prefix of every
monotone ordering. -/
theorem eq_monotoneOrderingPrefix_of_strict_sep [Fintype U] {p : U → ℝ} {S : Finset U}
    (hsep : ∀ u ∈ S, ∀ v ∉ S, p u < p v) {σ : Fin (Fintype.card U) ≃ U}
    (hσ : Monotone (p ∘ σ)) : S = monotoneOrderingPrefix σ S.card := by
  have hcard : (monotoneOrderingPrefix σ S.card).card = S.card :=
    card_monotoneOrderingPrefix σ (Finset.card_le_univ S)
  refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) hcard.le
  by_contra huT
  have hnotSub : ¬ monotoneOrderingPrefix σ S.card ⊆ S := fun hsub ↦ by
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [heq] at huT
    exact huT hu
  obtain ⟨v, hvT, hvS⟩ := Finset.not_subset.mp hnotSub
  rw [mem_monotoneOrderingPrefix_iff] at huT hvT
  have hle : p v ≤ p u := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      hσ (Fin.le_def.mpr (by omega : (σ.symm v).1 ≤ (σ.symm u).1))
  exact (hsep u hu v hvS).not_ge hle
end SinkhornSorting


end Papers.arxiv_2204_07425
