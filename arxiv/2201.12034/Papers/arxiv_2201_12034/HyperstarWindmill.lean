module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory J. Clark, Felipe Thomaz, Andrew
   Stephen, "On the Effect of Data Dimensionality on Eigenvector Centrality", arXiv:2201.12034,
   https://arxiv.org/abs/2201.12034. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.CliqueShadow
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperstars, Windmill Graphs, and Isomorphism Invariance of Chebyshev Centrality Distance

Defines the `k`-uniform hyperstar `S(η, k)` (`hyperstar η k`) and windmill graph `W(η, m)`
(`windmillGraph η m`) from Section 6 of Clark, Thomaz, and Stephen, *"On the Effect of Data
Dimensionality on Eigenvector Centrality"* (`arXiv:2201.12034v1`), establishes `k`-uniformity,
connectivity, `k`-partiteness (`k`-cylinder structure), center centrality `y .center ^ k = 1 / k`,
the clique-shadow isomorphism `∂* S(η, k) ≃ W(η, k - 1)`, leaf-orbit symmetries, and transport
invariance `chebyshevCentralityDist_congr` along vertex bijections, under standard Lean axioms.

## Main declarations

- **Hyperstar `S(η, k)`**: `HyperstarVert`, `HyperstarVert.castSuccSub`, `hyperstarEdge`,
  `hyperstar`, `hyperstar_isUniform`, `hyperstar_isConnected`, `hyperstar_isPartite`,
  `hyperstar_center_principalEigenvec_pow`, `sum_hyperstarVert`, `hyperstar_pair_ncard_eq_one`.
- **Windmill graph `W(η, m)` & clique-shadow**: `windmillGraph`, `cliqueShadow_hyperstar_adj_iff`,
  `cliqueShadow_hyperstar_succ_adj_iff`, `hyperstar_cooccurrenceMatrix_eq`,
  `hyperstar_succ_cooccurrenceMatrix_eq`.
- **Symmetries & bijection transport**: `hyperstar_principalEigenvec_leaf_eq`,
  `hyperstar_shadowPrincipalVec_leaf_eq`, `perm_mem_edgeSet_of_involutive`,
  `cooccurrenceMatrix_comp_perm`, `mapEquiv`, `isoMapEquiv`, `chebyshevCentralityDist_congr`.

## Source correspondence

Corresponds to the hyperstar and windmill setup in Section  of
`main.tex` (`arXiv:2201.12034v1`):
- Hyperstar `S(η, k)` and `k`-cylinder center weight `1 / k`: `HyperstarVert`, `hyperstar`,
  `hyperstar_isUniform`, `hyperstar_isConnected`, `hyperstar_isPartite`,
  `hyperstar_center_principalEigenvec_pow`.
- Windmill graph `W(η, k - 1)` as `∂* S(η, k)`: `windmillGraph`, `cliqueShadow_hyperstar_adj_iff`,
  `hyperstar_cooccurrenceMatrix_eq`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Finset Matrix
open Hypergraph

namespace Papers.arxiv_2201_12034

/-! ### Section 6.1: Hyperstars, windmill graphs, and leaf symmetries -/

section HyperstarWindmillDefs

/-- Vertex type of the `k`-uniform hyperstar `S(η, k)` with `η` petals of size `k` sharing a
single center vertex `.center`. -/
inductive HyperstarVert (η k : ℕ) : Type
  | center : HyperstarVert η k
  | leaf : Fin η → Fin (k - 1) → HyperstarVert η k
  deriving DecidableEq, Fintype

/-- Equivalence between `HyperstarVert η k` and `HyperstarVert η ((k - 1) + 1)` when `2 ≤ k`. -/
def HyperstarVert.castSuccSub {η k : ℕ} (hk : 2 ≤ k) :
    HyperstarVert η k ≃ HyperstarVert η ((k - 1) + 1) where
  toFun | .center => .center | .leaf j r => .leaf j (Fin.cast (by omega) r)
  invFun | .center => .center | .leaf j r => .leaf j (Fin.cast (by omega) r)
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

@[simp] theorem HyperstarVert.castSuccSub_center {η k : ℕ} (hk : 2 ≤ k) :
    HyperstarVert.castSuccSub (η := η) hk .center = .center := rfl

@[simp] theorem HyperstarVert.castSuccSub_leaf {η k : ℕ} (hk : 2 ≤ k)
    (j : Fin η) (r : Fin (k - 1)) :
    HyperstarVert.castSuccSub hk (.leaf j r) = .leaf j (Fin.cast (by omega) r) := rfl

instance instNonemptyHyperstarVert (η k : ℕ) : Nonempty (HyperstarVert η k) := ⟨.center⟩

theorem hyperstarVert_nontrivial {η k : ℕ} (hη : 1 ≤ η) (hk : 2 ≤ k) :
    Nontrivial (HyperstarVert η k) :=
  ⟨⟨.center, .leaf ⟨0, hη⟩ ⟨0, by omega⟩, fun h ↦ by cases h⟩⟩

/-- The `j`-th hyperedge `{.center} ∪ {.leaf j r | r : Fin (k - 1)}` of `hyperstar η k`. -/
def hyperstarEdge (η k : ℕ) (j : Fin η) : Set (HyperstarVert η k) :=
  insert HyperstarVert.center
    ((Finset.univ.image (HyperstarVert.leaf j) : Finset (HyperstarVert η k)) :
      Set (HyperstarVert η k))

lemma hyperstarEdge_def (η k : ℕ) (j : Fin η) :
    hyperstarEdge η k j = insert HyperstarVert.center
      ((Finset.univ.image (HyperstarVert.leaf j) : Finset (HyperstarVert η k)) :
        Set (HyperstarVert η k)) := rfl

@[simp, grind =] theorem mem_hyperstarEdge_iff (η k : ℕ) (j : Fin η) (v : HyperstarVert η k) :
    v ∈ hyperstarEdge η k j ↔ v = .center ∨ ∃ r : Fin (k - 1), v = .leaf j r := by
  simp [hyperstarEdge_def, eq_comm]

/-- The `k`-uniform hyperstar `S(η, k)` consisting of `η` hyperedges of size `k` sharing `.center`
on `HyperstarVert η k`. -/
def hyperstar (η k : ℕ) : Hypergraph (HyperstarVert η k) where
  vertexSet := Set.univ
  edgeSet := Set.range (hyperstarEdge η k)
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma hyperstar_def (η k : ℕ) : hyperstar η k =
    { vertexSet := Set.univ, edgeSet := Set.range (hyperstarEdge η k),
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := rfl

@[simp] theorem hyperstar_vertexSet (η k : ℕ) : V(hyperstar η k) = Set.univ := rfl

@[simp, grind =] theorem mem_hyperstar_edgeSet_iff (η k : ℕ) (e : Set (HyperstarVert η k)) :
    e ∈ E(hyperstar η k) ↔ ∃ j : Fin η, e = hyperstarEdge η k j := by
  rw [hyperstar_def]; exact Set.mem_range.trans (exists_congr fun _ ↦ eq_comm)

theorem hyperstarEdge_injective {η k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (hyperstarEdge η k) := by
  intro j₁ j₂ h
  have hmem : HyperstarVert.leaf j₁ ⟨0, by omega⟩ ∈ hyperstarEdge η k j₂ :=
    h ▸ (mem_hyperstarEdge_iff η k j₁ _).mpr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
  rcases (mem_hyperstarEdge_iff η k j₂ _).mp hmem with h1 | ⟨_, h2⟩ <;> [cases h1; (cases h2; rfl)]

/-- For `2 ≤ k`, `hyperstar η k` is `k`-uniform. -/
theorem hyperstar_isUniform {η k : ℕ} (hk : 2 ≤ k) : (hyperstar η k).IsUniform k := by
  intro e he; obtain ⟨j, rfl⟩ := (mem_hyperstar_edgeSet_iff η k e).mp he
  refine ⟨Set.toFinite _, ?_⟩
  rw [hyperstarEdge_def, Set.ncard_insert_of_notMem (by simp), Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by cases h; rfl),
    Finset.card_univ, Fintype.card_fin]; omega

/-- For `1 ≤ η` and `2 ≤ k`, `hyperstar η k` is connected. -/
theorem hyperstar_isConnected {η k : ℕ} (hη : 1 ≤ η) (hk : 2 ≤ k) :
    (hyperstar η k).IsConnected := by
  have _ := hyperstarVert_nontrivial hη hk; rw [Hypergraph.isConnected_iff_exists_walk]
  refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
  have hto : ∀ x : HyperstarVert η k, Nonempty ((hyperstar η k).Walk x .center) := fun x ↦ by
    cases x with
    | center => exact ⟨Hypergraph.Walk.nil (Set.mem_univ _)⟩
    | leaf j r =>
      exact ⟨Hypergraph.Walk.single (hyperstarEdge η k j)
        ((mem_hyperstar_edgeSet_iff η k _).mpr ⟨j, rfl⟩)
        ((mem_hyperstarEdge_iff η k j _).mpr (Or.inr ⟨r, rfl⟩))
        ((mem_hyperstarEdge_iff η k j _).mpr (Or.inl rfl)) (fun h ↦ by cases h)⟩
  obtain ⟨w₁⟩ := hto u; obtain ⟨w₂⟩ := hto v; exact ⟨w₁.append w₂.reverse⟩

/-- For `2 ≤ k`, `hyperstar η k` is `k`-partite (`k`-cylinder), with `.center` forming color class
`0` and `.leaf j r` having color `r.val + 1`. -/
theorem hyperstar_isPartite {η k : ℕ} (hk : 2 ≤ k) : (hyperstar η k).IsPartite k := by
  rw [Hypergraph.isPartite_iff_exists_coloring]
  refine ⟨fun v ↦ match v.1 with
    | .center => ⟨0, by omega⟩
    | .leaf _ r => ⟨r.val + 1, by omega⟩, fun e he i ↦ ?_⟩
  obtain ⟨j, rfl⟩ := (mem_hyperstar_edgeSet_iff η k e).mp he
  by_cases hi : i.val = 0
  · refine ⟨⟨.center, Set.mem_univ _⟩, ⟨by simp, Fin.ext hi.symm⟩, fun ⟨x, _⟩ ⟨_, hwc⟩ ↦ ?_⟩
    cases x with
    | center => rfl
    | leaf _ r' => have : r'.val + 1 = i.val := congrArg Fin.val hwc; omega
  · let r : Fin (k - 1) := ⟨i.val - 1, by omega⟩
    refine ⟨⟨.leaf j r, Set.mem_univ _⟩, ⟨by simp, Fin.ext (by simp [r]; omega)⟩,
      fun ⟨x, _⟩ ⟨hwmem, hwc⟩ ↦ ?_⟩
    cases x with
    | center => have : 0 = i.val := congrArg Fin.val hwc; omega
    | leaf j' r' =>
      rcases (mem_hyperstarEdge_iff η k j _).mp hwmem with h1 | ⟨_, h2⟩ <;> [cases h1; cases h2]
      have : r'.val + 1 = i.val := congrArg Fin.val hwc
      exact Subtype.ext (congrArg (HyperstarVert.leaf j) (Fin.ext (by simp [r]; omega)))

/-- For `1 ≤ η` and `2 ≤ k`, the hypergraph principal eigenvector satisfies
`y .center ^ k = 1 / (k : ℝ)`. -/
theorem hyperstar_center_principalEigenvec_pow {η k : ℕ} (hη : 1 ≤ η) (hk : 2 ≤ k) :
    (hyperstar η k).principalEigenvec k .center ^ k = 1 / (k : ℝ) := by
  let _ := hyperstarVert_nontrivial hη hk
  let c : Fin k → Set (HyperstarVert η k) := fun i ↦ match i with
    | ⟨0, _⟩ => {.center}
    | ⟨m + 1, _⟩ => {v | ∃ j : Fin η, v = .leaf j ⟨m, by omega⟩}
  have hPartC : ∀ e ∈ E(hyperstar η k), ∀ i : Fin k,
      ∃! v : HyperstarVert η k, v ∈ e ∧ v ∈ c i := by
    intro e he ⟨ival, hival⟩; obtain ⟨j, rfl⟩ := (mem_hyperstar_edgeSet_iff η k e).mp he
    cases ival with
    | zero => exact ⟨.center, ⟨by simp, by simp [c]⟩, fun w ⟨_, hwc⟩ ↦ by simpa [c] using hwc⟩
    | succ m =>
      refine ⟨.leaf j ⟨m, by omega⟩, ⟨by simp, ⟨j, rfl⟩⟩, ?_⟩
      rintro w ⟨hwmem, j', rfl⟩
      rcases (mem_hyperstarEdge_iff η k j _).mp hwmem with h1 | ⟨_, h2⟩ <;>
        [cases h1; (cases h2; rfl)]
  simpa using ((hyperstar η k).sum_pow_principalEigenvec_eq_inv_of_isPartite
    hk (hyperstar_vertexSet η k) (hyperstar_isUniform hk) (hyperstar_isConnected hη hk)
    c hPartC ⟨0, by omega⟩ (S := {.center}) (by simp [c])).2

/-- The windmill graph `W(η, m)` consisting of `η` copies of `K_{m + 1}` sharing `.center` on
`HyperstarVert η (m + 1)`. -/
def windmillGraph (η m : ℕ) : SimpleGraph (HyperstarVert η (m + 1)) where
  Adj u v := u ≠ v ∧ ∃ j : Fin η,
    (u = .center ∨ ∃ r : Fin m, u = .leaf j r) ∧ (v = .center ∨ ∃ r : Fin m, v = .leaf j r)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨j, hu, hv⟩ := h.2; ⟨j, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma windmillGraph_def (η m : ℕ) : windmillGraph η m =
    { Adj := fun u v ↦ u ≠ v ∧ ∃ j : Fin η,
        (u = .center ∨ ∃ r : Fin m, u = .leaf j r) ∧ (v = .center ∨ ∃ r : Fin m, v = .leaf j r)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨j, hu, hv⟩ := h.2; ⟨j, hv, hu⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =] theorem windmillGraph_adj (η m : ℕ) (u v : HyperstarVert η (m + 1)) :
    (windmillGraph η m).Adj u v ↔
      u ≠ v ∧ ∃ j : Fin η,
        (u = .center ∨ ∃ r : Fin m, u = .leaf j r) ∧
        (v = .center ∨ ∃ r : Fin m, v = .leaf j r) := Iff.rfl

instance instDecidableRelWindmillGraphAdj (η m : ℕ) :
    DecidableRel (windmillGraph η m).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ j : Fin η,
    (u = .center ∨ ∃ r : Fin m, u = .leaf j r) ∧
    (v = .center ∨ ∃ r : Fin m, v = .leaf j r)))

/-- Two vertices of `hyperstar η (m + 1)` are adjacent in `∂* S(η, m + 1)` if and only if they
are adjacent in the windmill graph `W(η, m)`. -/
theorem cliqueShadow_hyperstar_succ_adj_iff (η m : ℕ) (u v : HyperstarVert η (m + 1)) :
    (hyperstar η (m + 1)).cliqueShadow.Adj u v ↔ (windmillGraph η m).Adj u v := by
  rw [Hypergraph.cliqueShadow_adj_iff, windmillGraph_adj]
  refine and_congr_right fun _ ↦ ?_; simp only [mem_hyperstar_edgeSet_iff]
  exact ⟨fun ⟨_, ⟨j, he⟩, hu, hv⟩ ↦ ⟨j, (mem_hyperstarEdge_iff η (m + 1) j u).mp (he ▸ hu),
      (mem_hyperstarEdge_iff η (m + 1) j v).mp (he ▸ hv)⟩,
    fun ⟨j, hu, hv⟩ ↦ ⟨hyperstarEdge η (m + 1) j, ⟨j, rfl⟩,
      (mem_hyperstarEdge_iff η (m + 1) j u).mpr hu,
      (mem_hyperstarEdge_iff η (m + 1) j v).mpr hv⟩⟩

/-- General `k ≥ 2` characterization of adjacency in `∂* S(η, k)` via `windmillGraph η (k - 1)`. -/
theorem cliqueShadow_hyperstar_adj_iff {η k : ℕ} (hk : 2 ≤ k) (u v : HyperstarVert η k) :
    (hyperstar η k).cliqueShadow.Adj u v ↔
      (windmillGraph η (k - 1)).Adj
        (HyperstarVert.castSuccSub hk u) (HyperstarVert.castSuccSub hk v) := by
  rw [Hypergraph.cliqueShadow_adj_iff, windmillGraph_adj]; constructor
  · rintro ⟨huv, e, he, hu, hv⟩; obtain ⟨j, rfl⟩ := (mem_hyperstar_edgeSet_iff η k e).mp he
    refine ⟨fun h ↦ huv ((HyperstarVert.castSuccSub hk).injective h), j, ?_, ?_⟩
    · rcases (mem_hyperstarEdge_iff η k j u).mp hu with hu_eq | ⟨r, hu_eq⟩ <;>
        [exact Or.inl (by rw [hu_eq]; rfl);
         exact Or.inr ⟨Fin.cast (by omega) r, by rw [hu_eq]; rfl⟩]
    · rcases (mem_hyperstarEdge_iff η k j v).mp hv with hv_eq | ⟨r, hv_eq⟩ <;>
        [exact Or.inl (by rw [hv_eq]; rfl);
         exact Or.inr ⟨Fin.cast (by omega) r, by rw [hv_eq]; rfl⟩]
  · rintro ⟨huv, j, hu, hv⟩
    refine ⟨fun h ↦ huv (congrArg _ h), hyperstarEdge η k j,
      (mem_hyperstar_edgeSet_iff η k _).mpr ⟨j, rfl⟩, ?_, ?_⟩
    · rw [mem_hyperstarEdge_iff]; rcases hu with h | ⟨r, h⟩
      · exact Or.inl ((HyperstarVert.castSuccSub hk).injective h)
      · exact Or.inr ⟨Fin.cast (by omega) r,
          (HyperstarVert.castSuccSub hk).injective (by simpa using h)⟩
    · rw [mem_hyperstarEdge_iff]; rcases hv with h | ⟨r, h⟩
      · exact Or.inl ((HyperstarVert.castSuccSub hk).injective h)
      · exact Or.inr ⟨Fin.cast (by omega) r,
          (HyperstarVert.castSuccSub hk).injective (by simpa using h)⟩

lemma hyperstar_pair_ncard_eq_one {η k : ℕ} {u v : HyperstarVert η k}
    (huv : u ≠ v) {j₀ : Fin η} (hu : u ∈ hyperstarEdge η k j₀) (hv : v ∈ hyperstarEdge η k j₀) :
    {e ∈ E(hyperstar η k) | u ∈ e ∧ v ∈ e}.ncard = 1 := by
  have heq : {e ∈ E(hyperstar η k) | u ∈ e ∧ v ∈ e} = {hyperstarEdge η k j₀} := by
    ext e; simp only [mem_hyperstar_edgeSet_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨j₀, rfl⟩, hu, hv⟩⟩
    rintro ⟨⟨j, rfl⟩, huj, hvj⟩; congr 1; rw [mem_hyperstarEdge_iff] at hu hv huj hvj
    rcases hu with rfl | ⟨_, rfl⟩
    · rcases hv with rfl | ⟨_, rfl⟩
      · exact (huv rfl).elim
      · rcases hvj with h1 | ⟨_, h2⟩ <;> [cases h1; (cases h2; rfl)]
    · rcases huj with h1 | ⟨_, h2⟩ <;> [cases h1; (cases h2; rfl)]
  rw [heq, Set.ncard_singleton]

/-- General `k ≥ 2` formula for the co-occurrence matrix of `hyperstar η k` as the reindexed
adjacency matrix of `windmillGraph η (k - 1)`. -/
theorem hyperstar_cooccurrenceMatrix_eq {η k : ℕ} (hk : 2 ≤ k) :
    (hyperstar η k).cooccurrenceMatrix =
      Matrix.reindex (HyperstarVert.castSuccSub hk).symm (HyperstarVert.castSuccSub hk).symm
        ((windmillGraph η (k - 1)).adjMatrix ℝ) := by
  ext u v
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
    SimpleGraph.adjMatrix_apply]
  by_cases huv : u = v
  · subst huv; simp
  · rw [(hyperstar η k).cooccurrenceMatrix_apply_of_ne huv]
    split_ifs with hadj
    · obtain ⟨_, j, hu, hv⟩ := (windmillGraph_adj η (k - 1) _ _).mp hadj
      have hmem : ∀ w : HyperstarVert η k,
          (HyperstarVert.castSuccSub hk w = .center ∨
            ∃ r : Fin (k - 1), HyperstarVert.castSuccSub hk w = .leaf j r) →
          w ∈ hyperstarEdge η k j := fun w hw ↦ by
        rw [mem_hyperstarEdge_iff]; rcases hw with hw | ⟨r, hw⟩
        · exact Or.inl ((HyperstarVert.castSuccSub hk).injective hw)
        · exact Or.inr ⟨Fin.cast (by omega) r,
            (HyperstarVert.castSuccSub hk).injective (by simpa using hw)⟩
      rw [hyperstar_pair_ncard_eq_one huv (hmem u hu) (hmem v hv), Nat.cast_one]
    · have hempty : {e ∈ E(hyperstar η k) | u ∈ e ∧ v ∈ e} = ∅ := by
        ext e; simp only [mem_hyperstar_edgeSet_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨j, rfl⟩, hu, hv⟩; rw [mem_hyperstarEdge_iff] at hu hv
        apply hadj; rw [windmillGraph_adj]
        refine ⟨fun h ↦ huv ((HyperstarVert.castSuccSub hk).injective h), j, ?_, ?_⟩
        · rcases hu with hu_eq | ⟨r, hu_eq⟩ <;>
            [exact Or.inl (by rw [hu_eq]; rfl);
             exact Or.inr ⟨Fin.cast (by omega) r, by rw [hu_eq]; rfl⟩]
        · rcases hv with hv_eq | ⟨r, hv_eq⟩ <;>
            [exact Or.inl (by rw [hv_eq]; rfl);
             exact Or.inr ⟨Fin.cast (by omega) r, by rw [hv_eq]; rfl⟩]
      rw [hempty, Set.ncard_empty, Nat.cast_zero]

/-- The co-occurrence matrix of `hyperstar η (m + 1)` equals the adjacency matrix of
`windmillGraph η m`. -/
theorem hyperstar_succ_cooccurrenceMatrix_eq (η m : ℕ) :
    (hyperstar η (m + 1)).cooccurrenceMatrix = (windmillGraph η m).adjMatrix ℝ := by
  ext u v; by_cases huv : u = v
  · subst huv; simp [SimpleGraph.adjMatrix_apply]
  · rw [(hyperstar η (m + 1)).cooccurrenceMatrix_apply_of_ne huv, SimpleGraph.adjMatrix_apply]
    split_ifs with hadj
    · obtain ⟨_, j, hu, hv⟩ := (windmillGraph_adj η m u v).mp hadj
      rw [hyperstar_pair_ncard_eq_one huv ((mem_hyperstarEdge_iff _ _ _ _).mpr hu)
        ((mem_hyperstarEdge_iff _ _ _ _).mpr hv), Nat.cast_one]
    · have hempty : {e ∈ E(hyperstar η (m + 1)) | u ∈ e ∧ v ∈ e} = ∅ := by
        ext e; simp only [mem_hyperstar_edgeSet_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨j, rfl⟩, hu, hv⟩
        exact hadj ((windmillGraph_adj η m u v).mpr ⟨huv, j,
          (mem_hyperstarEdge_iff _ _ _ _).mp hu, (mem_hyperstarEdge_iff _ _ _ _).mp hv⟩)
      rw [hempty, Set.ncard_empty, Nat.cast_zero]

lemma image_eq_of_involution {V : Type*} (σ : V → V) (hinv : ∀ x, σ (σ x) = x)
    {A B : Set V} (hAB : ∀ x ∈ A, σ x ∈ B) (hBA : ∀ y ∈ B, σ y ∈ A) : σ '' A = B := by
  ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hAB x hx, fun hy ↦ ⟨σ y, hBA y hy, hinv y⟩⟩

lemma perm_mem_edgeSet_of_involutive {V : Type*} {H : Hypergraph V}
    (σ : Equiv.Perm V) (hinv : ∀ x, σ (σ x) = x)
    (hfwd : ∀ f : Set V, f ∈ E(H) → σ '' f ∈ E(H)) (e : Set V) :
    σ '' e ∈ E(H) ↔ e ∈ E(H) := by
  refine ⟨fun h ↦ ?_, hfwd e⟩
  have h2 := hfwd _ h
  rwa [Set.image_image, show (fun x ↦ σ (σ x)) = id from funext hinv, Set.image_id] at h2

lemma cooccurrenceMatrix_comp_perm {V : Type*} {H : Hypergraph V}
    (σ : Equiv.Perm V) (hσ : ∀ e : Set V, σ '' e ∈ E(H) ↔ e ∈ E(H)) (u v : V) :
    H.cooccurrenceMatrix (σ u) (σ v) = H.cooccurrenceMatrix u v := by
  by_cases huv : u = v
  · subst huv; simp
  · rw [H.cooccurrenceMatrix_apply_of_ne (fun h ↦ huv (σ.injective h)),
      H.cooccurrenceMatrix_apply_of_ne huv]
    congr 1
    have himg : Set.image (fun e₀ : Set V ↦ σ '' e₀) {e ∈ E(H) | u ∈ e ∧ v ∈ e} =
        {e ∈ E(H) | σ u ∈ e ∧ σ v ∈ e} := by
      ext e; simp only [Set.mem_image, Set.mem_sep_iff]
      refine ⟨fun ⟨e₀, ⟨he₀, hu, hv⟩, h⟩ ↦ h ▸ ⟨(hσ e₀).mpr he₀,
          Set.mem_image_of_mem σ hu, Set.mem_image_of_mem σ hv⟩,
        fun ⟨he, hsu, hsv⟩ ↦ ⟨σ.symm '' e, ⟨(hσ _).mp (by simpa [Set.image_image] using he),
          ⟨σ u, hsu, σ.symm_apply_apply u⟩, ⟨σ v, hsv, σ.symm_apply_apply v⟩⟩,
          by simp [Set.image_image]⟩⟩
    rw [← himg]; exact Set.ncard_image_of_injective _ σ.injective.image_injective

private def petalSwap {η k : ℕ} (a b : Fin η) : Equiv.Perm (HyperstarVert η k) where
  toFun | .center => .center | .leaf j r => .leaf (Equiv.swap a b j) r
  invFun | .center => .center | .leaf j r => .leaf (Equiv.swap a b j) r
  left_inv x := by cases x with | center => rfl | leaf _ _ => simp
  right_inv x := by cases x with | center => rfl | leaf _ _ => simp

private def leafSwap {η k : ℕ} (j : Fin η) (a b : Fin (k - 1)) :
    Equiv.Perm (HyperstarVert η k) where
  toFun | .center => .center
        | .leaf j' r => if j' = j then .leaf j' (Equiv.swap a b r) else .leaf j' r
  invFun | .center => .center
         | .leaf j' r => if j' = j then .leaf j' (Equiv.swap a b r) else .leaf j' r
  left_inv x := by cases x with | center => rfl | leaf j' r => by_cases h : j' = j <;> simp [h]
  right_inv x := by cases x with | center => rfl | leaf j' r => by_cases h : j' = j <;> simp [h]

private lemma petalSwap_mem_edgeSet {η k : ℕ} (a b : Fin η) (e : Set (HyperstarVert η k)) :
    (petalSwap a b) '' e ∈ E(hyperstar η k) ↔ e ∈ E(hyperstar η k) := by
  have hinv : ∀ x : HyperstarVert η k, petalSwap a b (petalSwap a b x) = x := fun x ↦ by
    cases x with | center => rfl | leaf _ _ => dsimp [petalSwap]; simp
  refine perm_mem_edgeSet_of_involutive (petalSwap a b) hinv ?_ e
  intro f hf; obtain ⟨j, rfl⟩ := (mem_hyperstar_edgeSet_iff η k f).mp hf
  refine (mem_hyperstar_edgeSet_iff η k _).mpr ⟨Equiv.swap a b j,
    image_eq_of_involution _ hinv
      (fun x hx ↦ by
        rcases (mem_hyperstarEdge_iff η k j x).mp hx with rfl | ⟨r, rfl⟩ <;> simp [petalSwap])
      (fun y hy ↦ by
        rcases (mem_hyperstarEdge_iff η k (Equiv.swap a b j) y).mp hy with rfl | ⟨r, rfl⟩ <;>
          simp [petalSwap])⟩

private lemma leafSwap_mem_edgeSet {η k : ℕ} (j₀ : Fin η) (a b : Fin (k - 1))
    (e : Set (HyperstarVert η k)) :
    (leafSwap j₀ a b) '' e ∈ E(hyperstar η k) ↔ e ∈ E(hyperstar η k) := by
  have hinv : ∀ x : HyperstarVert η k, leafSwap j₀ a b (leafSwap j₀ a b x) = x := fun x ↦ by
    cases x with | center => rfl | leaf j r => dsimp [leafSwap]; by_cases h : j = j₀ <;> simp [h]
  refine perm_mem_edgeSet_of_involutive (leafSwap j₀ a b) hinv ?_ e
  intro f hf; obtain ⟨j, rfl⟩ := (mem_hyperstar_edgeSet_iff η k f).mp hf
  refine (mem_hyperstar_edgeSet_iff η k _).mpr ⟨j, image_eq_of_involution _ hinv ?_ ?_⟩ <;>
    · intro x hx; rcases (mem_hyperstarEdge_iff η k j x).mp hx with rfl | ⟨r, rfl⟩
      · simp [leafSwap]
      · dsimp [leafSwap]; split_ifs <;> simp

/-- All leaf vertices of `hyperstar η k` have equal hypergraph principal eigenvector entry. -/
theorem hyperstar_principalEigenvec_leaf_eq {η k : ℕ} (hη : 1 ≤ η) (hk : 2 ≤ k)
    (j : Fin η) (r : Fin (k - 1)) :
    (hyperstar η k).principalEigenvec k (.leaf j r) =
      (hyperstar η k).principalEigenvec k (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη hk
  have h1 := (hyperstar η k).principalEigenvec_comp_perm hk (hyperstar_vertexSet η k)
    (hyperstar_isUniform hk) (hyperstar_isConnected hη hk) (leafSwap j ⟨0, by omega⟩ r)
    (leafSwap_mem_edgeSet j ⟨0, by omega⟩ r) (.leaf j ⟨0, by omega⟩)
  have h2 := (hyperstar η k).principalEigenvec_comp_perm hk (hyperstar_vertexSet η k)
    (hyperstar_isUniform hk) (hyperstar_isConnected hη hk) (petalSwap ⟨0, hη⟩ j)
    (petalSwap_mem_edgeSet ⟨0, hη⟩ j) (.leaf ⟨0, hη⟩ ⟨0, by omega⟩)
  exact (by simpa [leafSwap] using h1 : (hyperstar η k).principalEigenvec k (.leaf j r) =
    (hyperstar η k).principalEigenvec k (.leaf j ⟨0, by omega⟩)).trans
    (by simpa [petalSwap] using h2)

/-- All leaf vertices of `hyperstar η k` have equal clique-shadow principal eigenvector entry. -/
theorem hyperstar_shadowPrincipalVec_leaf_eq {η k : ℕ} (hη : 1 ≤ η) (hk : 2 ≤ k)
    (j : Fin η) (r : Fin (k - 1)) :
    (hyperstar η k).shadowPrincipalVec (.leaf j r) =
      (hyperstar η k).shadowPrincipalVec (.leaf ⟨0, hη⟩ ⟨0, by omega⟩) := by
  let _ := hyperstarVert_nontrivial (η := η) (k := k) hη hk
  have hConn := hyperstar_isConnected hη hk
  have h1 := (hyperstar η k).shadowPrincipalVec_comp_perm (hyperstar_vertexSet η k)
    hConn (leafSwap j ⟨0, by omega⟩ r)
    (cooccurrenceMatrix_comp_perm _ (leafSwap_mem_edgeSet j ⟨0, by omega⟩ r))
    (.leaf j ⟨0, by omega⟩)
  have h2 := (hyperstar η k).shadowPrincipalVec_comp_perm (hyperstar_vertexSet η k)
    hConn (petalSwap ⟨0, hη⟩ j)
    (cooccurrenceMatrix_comp_perm _ (petalSwap_mem_edgeSet ⟨0, hη⟩ j))
    (.leaf ⟨0, hη⟩ ⟨0, by omega⟩)
  exact (by simpa [leafSwap] using h1 : (hyperstar η k).shadowPrincipalVec (.leaf j r) =
    (hyperstar η k).shadowPrincipalVec (.leaf j ⟨0, by omega⟩)).trans
    (by simpa [petalSwap] using h2)

private def hyperstarVertEquivOption (η k : ℕ) :
    HyperstarVert η k ≃ Option (Fin η × Fin (k - 1)) where
  toFun | .center => none | .leaf j r => some (j, r)
  invFun | none => .center | some p => .leaf p.1 p.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ <;> rfl

lemma sum_hyperstarVert {α : Type*} [AddCommMonoid α] (η k : ℕ)
    (f : HyperstarVert η k → α) :
    ∑ v : HyperstarVert η k, f v =
      f .center + ∑ j : Fin η, ∑ r : Fin (k - 1), f (.leaf j r) := by
  rw [← Equiv.sum_comp (hyperstarVertEquivOption η k).symm, Fintype.sum_option,
    Fintype.sum_prod_type]; rfl

/-- Transport of a hypergraph `H` along a bijection `e : V ≃ W` on vertex types. -/
def mapEquiv {V W : Type*} (e : V ≃ W) (H : Hypergraph V) : Hypergraph W where
  vertexSet := e '' V(H)
  edgeSet := (fun s : Set V ↦ e '' s) '' E(H)
  subset_vertexSet_of_mem_edgeSet' := by
    rintro _ ⟨s, hs, rfl⟩; exact Set.image_mono (H.subset_vertexSet_of_mem_edgeSet hs)

lemma mapEquiv_def {V W : Type*} (e : V ≃ W) (H : Hypergraph V) : mapEquiv e H =
    { vertexSet := e '' V(H), edgeSet := (fun s : Set V ↦ e '' s) '' E(H),
      subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, hs, h⟩ ↦
        h ▸ Set.image_mono (H.subset_vertexSet_of_mem_edgeSet hs) } := rfl

@[simp] theorem mapEquiv_vertexSet {V W : Type*} (e : V ≃ W) (H : Hypergraph V) :
    V(mapEquiv e H) = e '' V(H) := rfl

@[simp, grind =] theorem mem_mapEquiv_edgeSet_iff {V W : Type*} (e : V ≃ W) (H : Hypergraph V)
    (f : Set W) : f ∈ E(mapEquiv e H) ↔ e.symm '' f ∈ E(H) := by
  rw [mapEquiv_def]; simp only [Set.mem_image]
  exact ⟨fun ⟨s, hs, h⟩ ↦ h ▸ (by simpa [Set.image_image] using hs),
    fun hf ↦ ⟨e.symm '' f, hf, by simp [Set.image_image]⟩⟩

/-- Hypergraph isomorphism between `H` and `mapEquiv e H`. -/
def isoMapEquiv {V W : Type*} (e : V ≃ W) (H : Hypergraph V) : H.Iso (mapEquiv e H) :=
  let eqv : V(H) ≃ V(mapEquiv e H) :=
    { toFun := fun x ↦ ⟨e x.1, Set.mem_image_of_mem e x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        obtain ⟨x, hx, hxy⟩ := y.2; exact (e.symm_apply_eq.mpr hxy.symm) ▸ hx⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  { toEquiv := eqv
    map_edgeSet' := by
      ext f; simp only [Set.mem_image]; rw [mem_mapEquiv_edgeSet_iff]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have himg : Hypergraph.mapSet eqv s = e '' s := by
          ext w; rw [Hypergraph.mem_mapSet_iff]
          simp only [eqv, Equiv.coe_fn_mk, Subtype.exists, Set.mem_image]
          exact ⟨fun ⟨x, _, hxs, hxw⟩ ↦ ⟨x, hxs, hxw⟩,
            fun ⟨x, hxs, hxw⟩ ↦ ⟨x, H.mem_vertexSet_of_mem_edgeSet hs hxs, hxs, hxw⟩⟩
        rw [himg]; simpa [Set.image_image] using hs
      · intro hf; refine ⟨e.symm '' f, hf, ?_⟩
        ext w; rw [Hypergraph.mem_mapSet_iff]
        simp only [eqv, Equiv.coe_fn_mk, Subtype.exists, Set.mem_image]
        exact ⟨fun ⟨x, _, ⟨y, hyf, hyx⟩, hxw⟩ ↦ by subst hyx hxw; simpa using hyf,
          fun hwf ↦ ⟨e.symm w,
            H.mem_vertexSet_of_mem_edgeSet hf (Set.mem_image_of_mem e.symm hwf),
            ⟨w, hwf, rfl⟩, e.apply_symm_apply w⟩⟩ }

/-- Transporting a finite connected `k`-uniform hypergraph along a bijection `e : V ≃ W` preserves
`V(H) = Set.univ`, `IsUniform k`, `IsConnected`, and `chebyshevCentralityDist k`. -/
theorem chebyshevCentralityDist_congr {V W : Type*} [Fintype V] [Nontrivial V]
    [Fintype W] [Nontrivial W] (e : V ≃ W) {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hV : V(H) = Set.univ) (hU : H.IsUniform k) (hConn : H.IsConnected) :
    V(mapEquiv e H) = Set.univ ∧ (mapEquiv e H).IsUniform k ∧ (mapEquiv e H).IsConnected ∧
      (mapEquiv e H).chebyshevCentralityDist k = H.chebyshevCentralityDist k := by
  have hV' : V(mapEquiv e H) = Set.univ := by
    rw [mapEquiv_vertexSet, hV, Set.image_univ, e.range_eq_univ]
  have hU' : (mapEquiv e H).IsUniform k := (isoMapEquiv e H).isUniform hU
  have hConn' : (mapEquiv e H).IsConnected := (isoMapEquiv e H).isConnected hConn
  let y : V → ℝ := H.principalEigenvec k; let y' : W → ℝ := fun w ↦ y (e.symm w)
  have hy_sph := H.principalEigenvec_mem_unitSphereNonneg hk
  have hy'_sph : y' ∈ Hypermatrix.unitSphereNonneg k W :=
    ⟨fun w ↦ hy_sph.1 (e.symm w), (Equiv.sum_comp e.symm fun v ↦ y v ^ k).trans hy_sph.2⟩
  have hy'_pos : y' ∈ Hypermatrix.posOrthant W :=
    fun w ↦ H.principalEigenvec_pos hk hV hU hConn (e.symm w)
  have hadj : ∀ m : Fin k → W, (mapEquiv e H).adjTensor k m = H.adjTensor k (e.symm ∘ m) := by
    intro m; classical
    simp only [Hypergraph.adjTensor_apply, mem_mapEquiv_edgeSet_iff, Set.range_comp]
  have hy'_eig : ((mapEquiv e H).adjTensor k).IsEigenvector (H.spectralRadius k) y' := by
    refine ⟨fun h0 ↦ (H.isEigenvector_principalEigenvec hk).1
      (funext fun v ↦ by simpa [y'] using congrFun h0 (e v)), funext fun w ↦ ?_⟩
    have hcon := congrFun (H.isEigenvector_principalEigenvec hk).2 (e.symm w)
    simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.powVec_apply] at hcon ⊢
    cases k with
    | zero => omega
    | succ m =>
      simp only [Hypermatrix.contract_apply_succ] at hcon ⊢
      refine (Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ e.symm)
        (fun t ↦ (mapEquiv e H).adjTensor (m + 1) (Fin.cons w t) * ∏ j : Fin m, y' (t j))
        (fun t ↦ H.adjTensor (m + 1) (Fin.cons (e.symm w) t) * ∏ j : Fin m, y (t j))
        fun t ↦ ?_).trans hcon
      have hcons : e.symm ∘ Fin.cons w t =
          Fin.cons (e.symm w) ((Equiv.piCongrRight fun _ ↦ e.symm) t) := by
        ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
      rw [hadj, hcons]; rfl
  have hy_eq : (mapEquiv e H).principalEigenvec k = y' :=
    ((mapEquiv e H).eq_principalEigenvec_of_isEigenvector hk hV' hU' hConn'
      hy'_sph hy'_pos hy'_eig).symm
  have hco : ∀ u w : W,
      (mapEquiv e H).cooccurrenceMatrix u w = H.cooccurrenceMatrix (e.symm u) (e.symm w) := by
    intro u w; by_cases huw : u = w
    · subst huw; simp
    · rw [(mapEquiv e H).cooccurrenceMatrix_apply_of_ne huw,
        H.cooccurrenceMatrix_apply_of_ne (fun h ↦ huw (e.symm.injective h))]
      congr 1
      have himg : Set.image (fun s : Set V ↦ e '' s)
          {s ∈ E(H) | e.symm u ∈ s ∧ e.symm w ∈ s} =
          {f ∈ E(mapEquiv e H) | u ∈ f ∧ w ∈ f} := by
        ext f; simp only [Set.mem_image, Set.mem_sep_iff, mem_mapEquiv_edgeSet_iff]
        refine ⟨fun ⟨s, ⟨hs, hu, hv⟩, h⟩ ↦ h ▸ ⟨by simpa [Set.image_image] using hs,
            ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm w, hv, e.apply_symm_apply w⟩⟩,
          fun ⟨hf, hu, hw⟩ ↦ ⟨e.symm '' f, ⟨hf, Set.mem_image_of_mem e.symm hu,
            Set.mem_image_of_mem e.symm hw⟩, by simp [Set.image_image]⟩⟩
      rw [← himg]; exact Set.ncard_image_of_injective _ e.injective.image_injective
  let x : V → ℝ := H.shadowPrincipalVec; let x' : W → ℝ := fun w ↦ x (e.symm w)
  have hx'_nn : ∀ w, 0 ≤ x' w := fun w ↦ (H.shadowPrincipalVec_pos hV hConn (e.symm w)).le
  have hx'_norm : x' ⬝ᵥ x' = 1 :=
    (Equiv.sum_comp e.symm fun v ↦ x v * x v).trans (H.shadowPrincipalVec_dotProduct_self hV hConn)
  have hx'_eig : (mapEquiv e H).cooccurrenceMatrix *ᵥ x' = H.shadowSpectralRadius • x' := by
    funext u
    have hmul := congrFun (H.cooccurrenceMatrix_mulVec_shadowPrincipalVec hV hConn) (e.symm u)
    change (∑ v : V, H.cooccurrenceMatrix (e.symm u) v * x v) =
      H.shadowSpectralRadius * x' u at hmul
    change (∑ w : W, (mapEquiv e H).cooccurrenceMatrix u w * x' w) =
      H.shadowSpectralRadius * x' u
    refine (Equiv.sum_comp e.symm
      (fun v ↦ H.cooccurrenceMatrix (e.symm u) v * x v)).trans hmul |>.symm ▸
      Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hco u w]
  have hx_eq : (mapEquiv e H).shadowPrincipalVec = x' :=
    ((mapEquiv e H).eq_shadowPrincipalVec_of_mulVec_eq hV' hConn' hx'_nn hx'_norm hx'_eig).symm
  refine ⟨hV', hU', hConn', ?_⟩
  rw [Hypergraph.chebyshevCentralityDist_def, Hypergraph.chebyshevCentralityDist_def, hy_eq, hx_eq]
  refine le_antisymm
    (Finset.sup'_le _ _ fun w _ ↦
      Finset.le_sup' (fun v : V ↦ |y v ^ k - x v ^ 2|) (Finset.mem_univ (e.symm w)))
    (Finset.sup'_le _ _ fun v _ ↦ by
      refine le_trans ?_
        (Finset.le_sup' (fun w : W ↦ |y' w ^ k - x' w ^ 2|) (Finset.mem_univ (e v)))
      simp [y', x']; rfl)

end HyperstarWindmillDefs

end Papers.arxiv_2201_12034
