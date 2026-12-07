module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v6,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Tiered Trees, Branch Decomposition, and Weight Definitions

This module defines tiered trees (`TieredTree`), fully-tiered trees (`FullyTieredTree`), induced
branch decompositions (`branchVerts`), the recursive weight function (`subWeight`,
`FullyTieredTree.weight`), and upper-diagonal FTTs (`UpperDiagonalFTT`) inside
`Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.TieredTree`, `TieredTree.IsFullyTiered`: tiered trees on `Fin n` and
  the bijectivity condition defining fully-tiered trees.
- `Papers.arxiv_2210_11117.FullyTieredTree`, `fullyTieredEquiv`: bundled fully-tiered trees with
  `Equiv.Perm (Fin n)` tiering, `DecidableEq`, `Fintype`, and equivalence with
  `{T : TieredTree n // T.IsFullyTiered}`.
- `Papers.arxiv_2210_11117.branchVerts`, `isTree_induce_branchVerts`, `branchLocalWeight`,
  `subWeight`, `FullyTieredTree.weight`: branch decomposition and recursive weight (Definition 4.5).
- `Papers.arxiv_2210_11117.FullyTieredTree.IsUpperDiagonal`, `UpperDiagonalFTT`: upper-diagonal
  FTTs (Definition 4.9).

## Source correspondence

- Definition of tiered trees, fully-tiered trees, recursive weight, and
  upper-diagonal FTTs: Chen and Ohlig, `arXiv:2210.11117v6`, Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

open SimpleGraph

public section

/-! ### Tiered trees and fully-tiered trees -/

/-- A tiered tree on `n` vertices is a tree on `Fin n` equipped with a tiering function
`tier : Fin n → Fin n` strictly increasing along edges from smaller to larger labels. -/
@[ext]
structure TieredTree (n : ℕ) where
  /-- The underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- The underlying graph is a tree. -/
  isTree : graph.IsTree
  /-- The tiering function assigning a tier to each vertex. -/
  tier : Fin n → Fin n
  /-- Adjacent vertices satisfy `u < v → tier u < tier v`. -/
  tier_mono : ∀ ⦃u v : Fin n⦄, graph.Adj u v → u < v → tier u < tier v

/-- A tiered tree is fully-tiered if its tiering function is bijective. -/
def TieredTree.IsFullyTiered {n : ℕ} (T : TieredTree n) : Prop :=
  Function.Bijective T.tier

theorem TieredTree.isFullyTiered_def {n : ℕ} (T : TieredTree n) :
    T.IsFullyTiered ↔ Function.Bijective T.tier := by
  let _ := T.tier; rw [TieredTree.IsFullyTiered]

/-- A fully-tiered tree (FTT) on `n` vertices is a tree on `Fin n` equipped with a bijective
tiering `tier : Equiv.Perm (Fin n)` strictly increasing along edges from smaller to larger
labels. -/
@[ext]
structure FullyTieredTree (n : ℕ) where
  /-- The underlying simple graph on `Fin n`. -/
  graph : SimpleGraph (Fin n)
  /-- The underlying graph is a tree. -/
  isTree : graph.IsTree
  /-- The bijective tiering function. -/
  tier : Equiv.Perm (Fin n)
  /-- Adjacent vertices satisfy `u < v → tier u < tier v`. -/
  tier_mono : ∀ ⦃u v : Fin n⦄, graph.Adj u v → u < v → tier u < tier v

end

public section

/-- Forget the bundled equivalence structure to view a `FullyTieredTree n` as a `TieredTree n`. -/
def FullyTieredTree.toTieredTree {n : ℕ} (T : FullyTieredTree n) : TieredTree n :=
  ⟨T.graph, T.isTree, T.tier, T.tier_mono⟩

@[simp]
theorem FullyTieredTree.toTieredTree_graph {n : ℕ} (T : FullyTieredTree n) :
    T.toTieredTree.graph = T.graph := by
  let _ := T.graph; rw [FullyTieredTree.toTieredTree]

@[simp]
theorem FullyTieredTree.toTieredTree_tier {n : ℕ} (T : FullyTieredTree n) :
    T.toTieredTree.tier = T.tier := by
  let _ := T.tier; rw [FullyTieredTree.toTieredTree]

theorem FullyTieredTree.isFullyTiered_toTieredTree {n : ℕ} (T : FullyTieredTree n) :
    T.toTieredTree.IsFullyTiered :=
  T.tier.bijective

/-- Equivalence between fully-tiered `TieredTree n` values and `FullyTieredTree n`. -/
noncomputable def fullyTieredEquiv (n : ℕ) :
    {T : TieredTree n // T.IsFullyTiered} ≃ FullyTieredTree n where
  toFun T := ⟨T.1.graph, T.1.isTree, Equiv.ofBijective T.1.tier T.2, T.1.tier_mono⟩
  invFun T := ⟨T.toTieredTree, T.isFullyTiered_toTieredTree⟩
  left_inv T := by ext x <;> rfl
  right_inv T := by ext x <;> rfl

@[simp]
theorem fullyTieredEquiv_symm_apply_val {n : ℕ} (T : FullyTieredTree n) :
    ((fullyTieredEquiv n).symm T).1 = T.toTieredTree := by
  let _ := T.graph; rw [fullyTieredEquiv]; rfl

noncomputable instance instDecidableEqFullyTieredTree (n : ℕ) :
    DecidableEq (FullyTieredTree n) :=
  Classical.decEq _

noncomputable instance instFintypeFullyTieredTree (n : ℕ) : Fintype (FullyTieredTree n) := by
  classical
  refine Fintype.ofInjective (fun T : FullyTieredTree n ↦ (T.graph, T.tier)) fun T₁ T₂ h ↦ ?_
  rcases Prod.mk.inj h with ⟨hg, ht⟩
  exact FullyTieredTree.ext hg ht

/-! ### Component decomposition and recursive weight definitions -/

section SubtreeDecomposition

variable {V : Type*} [DecidableEq V]

/-- Vertices in `S \ {v}` reachable from `u` in `G.induce (S \ {v})`. -/
noncomputable def branchVerts (G : SimpleGraph V) (S : Finset V) (v u : V) : Finset V := by
  classical
  exact (S.erase v).filter fun w ↦
    ∃ hu : u ∈ ((S.erase v : Finset V) : Set V),
      ∃ hw : w ∈ ((S.erase v : Finset V) : Set V),
        (G.induce ((S.erase v : Finset V) : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩

theorem mem_branchVerts_iff {G : SimpleGraph V} {S : Finset V} {v u w : V} :
    w ∈ branchVerts G S v u ↔
      w ∈ S ∧ w ≠ v ∧
        ∃ hu : u ∈ ((S.erase v : Finset V) : Set V),
          ∃ hw : w ∈ ((S.erase v : Finset V) : Set V),
            (G.induce ((S.erase v : Finset V) : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  classical
  simp only [branchVerts, Finset.mem_filter, Finset.mem_erase]
  tauto

theorem branchVerts_subset_erase (G : SimpleGraph V) (S : Finset V) (v u : V) :
    branchVerts G S v u ⊆ S.erase v := by
  classical
  exact Finset.filter_subset _ _

theorem branchVerts_subset (G : SimpleGraph V) (S : Finset V) (v u : V) :
    branchVerts G S v u ⊆ S :=
  (branchVerts_subset_erase G S v u).trans (Finset.erase_subset v S)

theorem mem_branchVerts_self {G : SimpleGraph V} {S : Finset V} {v u : V}
    (hu : u ∈ S) (huv : u ≠ v) : u ∈ branchVerts G S v u := by
  have hu' : u ∈ ((S.erase v : Finset V) : Set V) := by simp [huv, hu]
  exact mem_branchVerts_iff.mpr ⟨hu, huv, hu', hu', SimpleGraph.Reachable.rfl⟩

theorem card_branchVerts_lt {G : SimpleGraph V} {S : Finset V} {v u : V} (hv : v ∈ S) :
    (branchVerts G S v u).card < S.card :=
  (Finset.card_le_card (branchVerts_subset_erase ..)).trans_lt (Finset.card_erase_lt_of_mem hv)

private theorem reachable_induce_branchVerts {G : SimpleGraph V} {S : Finset V} {v u : V}
    {x y : ((S.erase v : Finset V) : Set V)} (hx : x.1 ∈ branchVerts G S v u)
    (hxy : (G.induce ((S.erase v : Finset V) : Set V)).Reachable x y) :
    ∃ hx' : x.1 ∈ ((branchVerts G S v u : Finset V) : Set V),
      ∃ hy' : y.1 ∈ ((branchVerts G S v u : Finset V) : Set V),
        (G.induce ((branchVerts G S v u : Finset V) : Set V)).Reachable ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := by
  obtain ⟨p⟩ := hxy
  induction p with
  | nil => exact ⟨hx, hx, SimpleGraph.Reachable.rfl⟩
  | @cons a b c hadj p ih =>
    have hb : b.1 ∈ branchVerts G S v u := by
      rw [mem_branchVerts_iff] at hx ⊢
      rcases hx with ⟨_, _, hu', _, hua⟩
      have hbm := Finset.mem_erase.mp b.2
      exact ⟨hbm.2, hbm.1, hu', b.2, hua.trans (SimpleGraph.Adj.reachable hadj)⟩
    obtain ⟨hb', hc', hbc⟩ := ih hb
    exact ⟨hx, hc', (SimpleGraph.Adj.reachable (show (G.induce _).Adj ⟨a.1, hx⟩ ⟨b.1, hb'⟩ from
      hadj)).trans hbc⟩

/-- Every branch `branchVerts G S v u` (for `u ∈ S`, `u ≠ v`) induces a tree when `G.induce S` is
a tree. -/
theorem isTree_induce_branchVerts {G : SimpleGraph V} {S : Finset V}
    (hTree : (G.induce (S : Set V)).IsTree) {v u : V} (hu : u ∈ S) (huv : u ≠ v) :
    (G.induce ((branchVerts G S v u : Finset V) : Set V)).IsTree := by
  have : Nonempty ((branchVerts G S v u : Finset V) : Set V) := ⟨⟨u, mem_branchVerts_self hu huv⟩⟩
  let incl : (G.induce ((branchVerts G S v u : Finset V) : Set V)) →g (G.induce (S : Set V)) :=
    { toFun := fun x ↦ ⟨x.1, branchVerts_subset G S v u x.2⟩, map_rel' := fun h ↦ h }
  refine ⟨⟨fun x y ↦ ?_⟩, hTree.isAcyclic.comap incl fun a b h ↦ by cases a; cases b; cases h; rfl⟩
  obtain ⟨_, _, _, _, hux⟩ := mem_branchVerts_iff.mp x.2
  obtain ⟨_, _, _, _, huy⟩ := mem_branchVerts_iff.mp y.2
  exact (reachable_induce_branchVerts x.2 (hux.symm.trans huy)).2.2

end SubtreeDecomposition

section WeightDefs

variable {V : Type*} [LinearOrder V]

/-- Local weight contribution `ω(S, v, u)`: vertices `w ∈ branchVerts G S v u` with
`tier v < tier w` and `w < u`. -/
noncomputable def branchLocalWeight {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V) (v u : V) : ℕ := by
  classical
  exact ((branchVerts G S v u).filter fun w ↦ tier v < tier w ∧ w < u).card

theorem branchLocalWeight_eq_filter_card {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V) (v u : V)
    [DecidablePred fun w ↦ tier v < tier w ∧ w < u] :
    branchLocalWeight G tier S v u =
      ((branchVerts G S v u).filter fun w ↦ tier v < tier w ∧ w < u).card := by
  classical
  dsimp only [branchLocalWeight]
  congr 1
  ext w
  simp only [Finset.mem_filter]

theorem branchLocalWeight_eq_zero_iff {W : Type*} [Preorder W]
    {G : SimpleGraph V} {tier : V → W} {S : Finset V} {v u : V} :
    branchLocalWeight G tier S v u = 0 ↔
      ∀ w ∈ branchVerts G S v u, ¬(tier v < tier w ∧ w < u) := by
  classical
  simp only [branchLocalWeight, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem,
    Finset.mem_filter, not_and]

theorem branchLocalWeight_pos_iff {W : Type*} [Preorder W]
    {G : SimpleGraph V} {tier : V → W} {S : Finset V} {v u : V} :
    0 < branchLocalWeight G tier S v u ↔
      ∃ w ∈ branchVerts G S v u, tier v < tier w ∧ w < u := by
  classical
  simp only [branchLocalWeight, Finset.card_pos, Finset.Nonempty, Finset.mem_filter]

/-- Recursive weight of a nonempty induced subtree `S`. -/
noncomputable def subWeight {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V)
    (hTree : (G.induce (S : Set V)).IsTree) : ℕ := by
  classical
  have hne : S.Nonempty := by obtain ⟨x⟩ := hTree.connected.nonempty; exact ⟨x.1, x.2⟩
  let v : V := S.min' hne
  have hv : v ∈ S := Finset.min'_mem S hne
  exact (S.filter (G.Adj v)).attach.sum fun u ↦
    branchLocalWeight G tier S v u.1 +
      subWeight G tier (branchVerts G S v u.1)
        (isTree_induce_branchVerts hTree (Finset.mem_filter.mp u.2).1
          (Finset.mem_filter.mp u.2).2.ne')
termination_by S.card
decreasing_by
  exact card_branchVerts_lt hv

/-- Unfolding equation for `subWeight` in terms of an explicit minimal vertex `v ∈ S`. -/
theorem subWeight_eq_sum_of_min {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V)
    (hTree : (G.induce (S : Set V)).IsTree) {v : V} (hv : ∀ x ∈ S, v ≤ x) (hvS : v ∈ S)
    [DecidablePred (G.Adj v)] :
    subWeight G tier S hTree =
      ∑ u : {u // u ∈ S.filter (G.Adj v)},
        (branchLocalWeight G tier S v u.1 +
          subWeight G tier (branchVerts G S v u.1)
            (isTree_induce_branchVerts hTree (Finset.mem_filter.mp u.2).1
              (Finset.mem_filter.mp u.2).2.ne')) := by
  classical
  have hne : S.Nonempty := ⟨v, hvS⟩
  have hv_eq : S.min' hne = v :=
    le_antisymm (Finset.min'_le S v hvS) (Finset.le_min' S hne v hv)
  conv_lhs => rw [subWeight]
  simp only [Finset.sum_coe_sort_eq_attach]
  subst hv_eq
  congr!

/-- Unfolding equation for `subWeight` in terms of `S.min'`. -/
theorem subWeight_eq_sum {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V)
    (hTree : (G.induce (S : Set V)).IsTree) (hne : S.Nonempty)
    [DecidablePred (G.Adj (S.min' hne))] :
    subWeight G tier S hTree =
      let v := S.min' hne
      ∑ u : {u // u ∈ S.filter (G.Adj v)},
        (branchLocalWeight G tier S v u.1 +
          subWeight G tier (branchVerts G S v u.1)
            (isTree_induce_branchVerts hTree (Finset.mem_filter.mp u.2).1
              (Finset.mem_filter.mp u.2).2.ne')) :=
  subWeight_eq_sum_of_min G tier S hTree (fun x hx ↦ Finset.min'_le S x hx) (Finset.min'_mem S hne)

/-- A single-vertex induced subtree has weight `0`. -/
@[simp]
theorem subWeight_singleton {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (v : V)
    (hTree : (G.induce (({v} : Finset V) : Set V)).IsTree) :
    subWeight G tier {v} hTree = 0 := by
  classical
  rw [subWeight_eq_sum_of_min G tier {v} hTree (v := v)
    (fun x hx ↦ (Finset.mem_singleton.mp hx).symm.le) (Finset.mem_singleton_self v)]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have h := Finset.mem_filter.mp u.2
  have huv : u.1 = v := Finset.mem_singleton.mp h.1
  rw [huv] at h
  exact absurd h.2 (G.loopless.irrefl v)

/-- Any induced subtree of cardinality `1` has weight `0`. -/
theorem subWeight_eq_zero_of_card_eq_one {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V)
    (hTree : (G.induce (S : Set V)).IsTree) (hcard : S.card = 1) :
    subWeight G tier S hTree = 0 := by
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
  exact subWeight_singleton G tier v hTree

/-- A tree `G` on `V` induces a tree on `Finset.univ : Finset V`. -/
theorem isTree_induce_univ {V : Type*} [Fintype V] {G : SimpleGraph V} (hTree : G.IsTree) :
    (G.induce ((Finset.univ : Finset V) : Set V)).IsTree :=
  SimpleGraph.Iso.isTree_iff
    { toFun := fun x ↦ ⟨x, Finset.mem_univ x⟩, invFun := Subtype.val
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl } |>.mp hTree

/-- The weight `ω(T)` of a fully-tiered tree `T`. -/
noncomputable def FullyTieredTree.weight {n : ℕ} (T : FullyTieredTree n) : ℕ :=
  subWeight T.graph T.tier Finset.univ (isTree_induce_univ T.isTree)

theorem FullyTieredTree.weight_def {n : ℕ} (T : FullyTieredTree n) :
    T.weight = subWeight T.graph T.tier Finset.univ (isTree_induce_univ T.isTree) := by
  let _ := T.graph; rw [FullyTieredTree.weight]

/-- The unfolding equation for the weight of a fully-tiered tree `T`. -/
theorem FullyTieredTree.weight_eq_sum {n : ℕ} (T : FullyTieredTree n) (hn : 0 < n)
    [DecidablePred (T.graph.Adj ⟨0, hn⟩)] :
    T.weight =
      ∑ u : {u // u ∈ (Finset.univ : Finset (Fin n)).filter (T.graph.Adj ⟨0, hn⟩)},
        (branchLocalWeight T.graph T.tier Finset.univ ⟨0, hn⟩ u.1 +
          subWeight T.graph T.tier (branchVerts T.graph Finset.univ ⟨0, hn⟩ u.1)
            (isTree_induce_branchVerts (isTree_induce_univ T.isTree)
              (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2.ne')) :=
  subWeight_eq_sum_of_min T.graph T.tier Finset.univ (isTree_induce_univ T.isTree)
    (v := ⟨0, hn⟩) (fun x _ ↦ Nat.zero_le x.val) (Finset.mem_univ _)

/-- Any fully-tiered tree on `1` vertex has weight `0`. -/
@[simp]
theorem FullyTieredTree.weight_one (T : FullyTieredTree 1) : T.weight = 0 :=
  subWeight_eq_zero_of_card_eq_one T.graph T.tier Finset.univ (isTree_induce_univ T.isTree)
    (by simp)

/-- A fully-tiered tree `T` is upper-diagonal if its weight is `0` and its tiering permutation is
the identity. -/
def FullyTieredTree.IsUpperDiagonal {n : ℕ} (T : FullyTieredTree n) : Prop :=
  T.weight = 0 ∧ T.tier = 1

theorem FullyTieredTree.isUpperDiagonal_def {n : ℕ} (T : FullyTieredTree n) :
    T.IsUpperDiagonal ↔ T.weight = 0 ∧ T.tier = 1 := by
  let _ := T.tier; rw [FullyTieredTree.IsUpperDiagonal]

theorem FullyTieredTree.isUpperDiagonal_iff {n : ℕ} (T : FullyTieredTree n) :
    T.IsUpperDiagonal ↔ T.weight = 0 ∧ ∀ v : Fin n, T.tier v = v :=
  ⟨fun ⟨hw, ht⟩ ↦ ⟨hw, fun v ↦ by simp [ht]⟩, fun ⟨hw, ht⟩ ↦ ⟨hw, Equiv.ext fun v ↦ ht v⟩⟩

/-- The subtype of upper-diagonal fully-tiered trees on `n` vertices. -/
abbrev UpperDiagonalFTT (n : ℕ) :=
  {T : FullyTieredTree n // T.IsUpperDiagonal}

noncomputable instance instDecidableEqUpperDiagonalFTT (n : ℕ) :
    DecidableEq (UpperDiagonalFTT n) :=
  Classical.decEq _

noncomputable instance instFintypeUpperDiagonalFTT (n : ℕ) : Fintype (UpperDiagonalFTT n) := by
  classical
  infer_instance

end WeightDefs

end

end Papers.arxiv_2210_11117
