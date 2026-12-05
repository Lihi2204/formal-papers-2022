module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Edge-Colored Copy Packing and Graph Stringiness `σ(T)`

This module defines constant edge-labelings (`constEdgeLabeling`), edge-colored subgraph copies
(`IsColoredCopy`), vertex-disjoint colored copy families (`HasDisjointColoredCopies`), maximum
disjoint packing counts (`maxDisjointColoredCopies`), and graph stringiness `stringiness`
(`(d₁ + 1) * ∏_{i=2}^m d_i`), together with their structural and isomorphism-invariance APIs.

## Main declarations

* `Papers.arxiv_2208_04399.constEdgeLabeling`, `constEdgeLabeling_def`,
  `constEdgeLabeling_get`, `constEdgeLabeling_labelGraph_self`: constant edge-labelings.
* `Papers.arxiv_2208_04399.IsColoredCopy`, `isColoredCopy_def`, `isColoredCopy_iff`,
  `IsColoredCopy.mono`, `isColoredCopy_pullback_iso_iff`: colored graph copies.
* `Papers.arxiv_2208_04399.HasDisjointColoredCopies`, `hasDisjointColoredCopies_def`,
  `hasDisjointColoredCopies_iff`, `hasDisjointColoredCopies_zero`,
  `HasDisjointColoredCopies.mono_right`, `HasDisjointColoredCopies.mono_finset`,
  `HasDisjointColoredCopies.le_card`, `HasDisjointColoredCopies.mul_card_le`,
  `hasDisjointColoredCopies_pullback_iso_iff`: disjoint colored copy packings.
* `Papers.arxiv_2208_04399.maxDisjointColoredCopies`, `maxDisjointColoredCopies_def`,
  `hasDisjointColoredCopies_maxDisjointColoredCopies`, `le_maxDisjointColoredCopies_iff`,
  `not_hasDisjointColoredCopies_maxDisjointColoredCopies_succ`,
  `maxDisjointColoredCopies_mono_finset`, `maxDisjointColoredCopies_pullback_iso`,
  `maxDisjointColoredCopies_of_subsingleton`, `maxDisjointColoredCopies_mul_card_le`:
  maximum disjoint copy count API.
* `Papers.arxiv_2208_04399.stringiness`, `stringiness_def`,
  `stringiness_eq_of_degree_eq_maxDegree`, `stringiness_eq_of_antitone_equiv`,
  `stringiness_of_subsingleton`, `stringiness_pos_of_isTree`, `stringiness_starGraph_center`,
  `stringiness_starGraph`, `iso_stringiness_eq`, `stringiness_pathGraph_four`,
  `not_exists_pathGraph_four_eq_starGraph`: graph stringiness `σ(T)` API.

## Source correspondence

* `main.tex`:
  * Line 189: `stringiness`, `stringiness_eq_of_antitone_equiv`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph

/-! ### 1. Monochromatic Labelings, Colored Copies, and Disjoint Copy Packing -/

section ConstantLabeling

variable {W D : Type*}

/-- The constant edge-labeling assigning color `c : D` to every edge of `H`. -/
def constEdgeLabeling (H : SimpleGraph W) (c : D) : H.EdgeLabeling D := fun _ ↦ c

/-- Definitional expansion of `constEdgeLabeling`. -/
theorem constEdgeLabeling_def (H : SimpleGraph W) (c : D) :
    constEdgeLabeling H c = fun _ ↦ c := by rfl

@[simp, grind =] theorem constEdgeLabeling_get (H : SimpleGraph W) (c : D) {x y : W}
    (h : H.Adj x y) :
    (constEdgeLabeling H c).get x y h = c := by rfl

@[simp, grind =] theorem constEdgeLabeling_labelGraph_self (H : SimpleGraph W) (c : D) :
    (constEdgeLabeling H c).labelGraph c = H := by
  ext x y; rw [EdgeLabeling.labelGraph_adj]; simp [constEdgeLabeling_def]

end ConstantLabeling

section ColoredCopies

variable {V W W' D : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {H' : SimpleGraph W'}

private lemma edgeLabeling_get_pullback (cH : H.EdgeLabeling D) (f : H' →g H) {x y : W'}
    (h : H'.Adj x y) :
    (cH.pullback f).get x y h = cH.get (f x) (f y) (f.map_rel h) := by rfl

/-- An embedding `φ : W ↪ V` is a colored copy of `(H, cH)` inside `U : Finset V` with respect to
`C : G.EdgeLabeling D` if every image lies in `U` and every `H`-edge maps to a same-color edge. -/
def IsColoredCopy (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V) (φ : W ↪ V) :
    Prop :=
  (∀ w : W, φ w ∈ U) ∧
    ∀ ⦃x y : W⦄ (h : H.Adj x y), (C.labelGraph (cH.get x y h)).Adj (φ x) (φ y)

/-- Definitional expansion of `IsColoredCopy`. -/
theorem isColoredCopy_def (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V)
    (φ : W ↪ V) : IsColoredCopy C cH U φ = ((∀ w : W, φ w ∈ U) ∧
      ∀ ⦃x y : W⦄ (h : H.Adj x y), (C.labelGraph (cH.get x y h)).Adj (φ x) (φ y)) := by rfl

@[simp, grind =] theorem isColoredCopy_iff {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D}
    {U : Finset V} {φ : W ↪ V} : IsColoredCopy C cH U φ ↔ (∀ w : W, φ w ∈ U) ∧
      ∀ ⦃x y : W⦄ (h : H.Adj x y), (C.labelGraph (cH.get x y h)).Adj (φ x) (φ y) := by rfl

/-- Every vertex image of a colored copy in `U` belongs to `U`. -/
theorem IsColoredCopy.mem {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D} {U : Finset V}
    {φ : W ↪ V} (hφ : IsColoredCopy C cH U φ) (w : W) : φ w ∈ U := hφ.1 w

/-- Every edge of `H` maps to an edge of matching color under `IsColoredCopy`. -/
theorem IsColoredCopy.adj {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D} {U : Finset V}
    {φ : W ↪ V} (hφ : IsColoredCopy C cH U φ) {x y : W} (h : H.Adj x y) :
    (C.labelGraph (cH.get x y h)).Adj (φ x) (φ y) := hφ.2 h

/-- Monotonicity of `IsColoredCopy` in the ambient vertex subset `U`. -/
theorem IsColoredCopy.mono {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D} {U U' : Finset V}
    {φ : W ↪ V} (hU : U ⊆ U') (hφ : IsColoredCopy C cH U φ) : IsColoredCopy C cH U' φ :=
  ⟨fun w ↦ hU (hφ.1 w), hφ.2⟩

/-- Graph isomorphisms transport `IsColoredCopy` via pullback edge-labelings. -/
theorem isColoredCopy_pullback_iso_iff {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D}
    {U : Finset V} (e : H' ≃g H) {φ : W ↪ V} :
    IsColoredCopy C (cH.pullback e.toHom) U (e.toEquiv.toEmbedding.trans φ) ↔
      IsColoredCopy C cH U φ := by
  refine ⟨fun ⟨hmem, hadj⟩ ↦ ⟨fun w ↦ by simpa using hmem (e.symm w), fun x y h ↦ ?_⟩,
    fun ⟨hmem, hadj⟩ ↦ ⟨fun w' ↦ hmem (e w'), fun x' y' h' ↦ ?_⟩⟩
  · have h1 := hadj (e.symm.map_rel_iff.mpr h); rw [edgeLabeling_get_pullback] at h1
    simpa using h1
  · rw [edgeLabeling_get_pullback]; exact hadj (e.map_rel_iff.mpr h')

/-- Existence of `k` pairwise vertex-disjoint colored copies of `(H, cH)` inside `U`. -/
def HasDisjointColoredCopies (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V)
    (k : ℕ) : Prop :=
  ∃ f : Fin k → (W ↪ V), (∀ i : Fin k, IsColoredCopy C cH U (f i)) ∧
    Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))

/-- Definitional expansion of `HasDisjointColoredCopies`. -/
theorem hasDisjointColoredCopies_def (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V)
    (k : ℕ) : HasDisjointColoredCopies C cH U k =
      (∃ f : Fin k → (W ↪ V), (∀ i : Fin k, IsColoredCopy C cH U (f i)) ∧
        Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) := by rfl

@[simp, grind =] theorem hasDisjointColoredCopies_iff {C : G.EdgeLabeling D}
    {cH : H.EdgeLabeling D} {U : Finset V} {k : ℕ} : HasDisjointColoredCopies C cH U k ↔
      ∃ f : Fin k → (W ↪ V), (∀ i : Fin k, IsColoredCopy C cH U (f i)) ∧
        Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)) := by rfl

/-- Zero vertex-disjoint colored copies always exist. -/
theorem hasDisjointColoredCopies_zero (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D)
    (U : Finset V) : HasDisjointColoredCopies C cH U 0 :=
  ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Downward monotonicity of `HasDisjointColoredCopies` in the copy count `k`. -/
theorem HasDisjointColoredCopies.mono_right {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D}
    {U : Finset V} {k' k : ℕ} (hk : k' ≤ k) (h : HasDisjointColoredCopies C cH U k) :
    HasDisjointColoredCopies C cH U k' := by
  rcases h with ⟨f, hcopy, hdisj⟩
  exact ⟨fun i ↦ f (Fin.castLE hk i), fun i ↦ hcopy _,
    fun _ _ hij ↦ hdisj fun heq ↦ hij (Fin.castLE_injective hk heq)⟩

/-- Monotonicity of `HasDisjointColoredCopies` in the ambient subset `U`. -/
theorem HasDisjointColoredCopies.mono_finset {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D}
    {U U' : Finset V} {k : ℕ} (hU : U ⊆ U') (h : HasDisjointColoredCopies C cH U k) :
    HasDisjointColoredCopies C cH U' k := by
  rcases h with ⟨f, hcopy, hdisj⟩; exact ⟨f, fun i ↦ (hcopy i).mono hU, hdisj⟩

/-- Pointwise evaluation across a vertex-disjoint family of embeddings is injective. -/
theorem injective_eval_of_disjoint_range {k : ℕ} {f : Fin k → (W ↪ V)}
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) (w : W) :
    Function.Injective fun i : Fin k ↦ f i w := fun _ _ hij ↦ by
  by_contra hne; exact Set.disjoint_left.mp (hdisj hne) ⟨w, rfl⟩ ⟨w, hij.symm⟩

/-- The union of images of colored copies inside `U` is a subset of `U`. -/
theorem biUnion_image_subset_of_isColoredCopy [Fintype W] [DecidableEq V]
    {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D} {U : Finset V} {k : ℕ} {f : Fin k → (W ↪ V)}
    (hcopy : ∀ i : Fin k, IsColoredCopy C cH U (f i)) :
    (Finset.univ.biUnion fun i : Fin k ↦ Finset.univ.image (f i)) ⊆ U := fun _ hv ↦ by
  rcases Finset.mem_biUnion.mp hv with ⟨i, -, hvi⟩
  rcases Finset.mem_image.mp hvi with ⟨w, -, rfl⟩; exact (hcopy i).1 w

/-- Cardinality of the disjoint union of images of `k` disjoint embeddings `W ↪ V`. -/
theorem card_biUnion_image_of_disjoint_range [Fintype W] [DecidableEq V] {k : ℕ}
    {f : Fin k → (W ↪ V)}
    (hdisj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) :
    #(Finset.univ.biUnion fun i : Fin k ↦ Finset.univ.image (f i)) = k * Fintype.card W := by
  have hpw : Set.PairwiseDisjoint (Finset.univ : Finset (Fin k))
      (fun i : Fin k ↦ Finset.univ.image (f i)) := fun i _ j _ hij ↦ by
    change Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j))
    rw [Finset.disjoint_left]; intro _ hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨w₁, -, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨w₂, -, hw₂⟩
    exact Set.disjoint_left.mp (hdisj hij) ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
  rw [Finset.card_biUnion hpw]
  calc ∑ i : Fin k, #(Finset.univ.image (f i))
      = ∑ _i : Fin k, Fintype.card W := Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.card_image_of_injective _ (f i).injective, Finset.card_univ]
    _ = k * Fintype.card W := by simp

/-- Each copy of a nonempty graph consumes at least one distinct vertex of `U`. -/
theorem HasDisjointColoredCopies.le_card [Nonempty W] {C : G.EdgeLabeling D}
    {cH : H.EdgeLabeling D} {U : Finset V} {k : ℕ} (h : HasDisjointColoredCopies C cH U k) :
    k ≤ #U := by
  classical
  obtain ⟨w₀⟩ := ‹Nonempty W›; rcases h with ⟨f, hcopy, hdisj⟩
  calc k = #((Finset.univ : Finset (Fin k)).image fun i ↦ f i w₀) := by
        rw [Finset.card_image_of_injective _ (injective_eval_of_disjoint_range hdisj w₀),
          Finset.card_univ, Fintype.card_fin]
    _ ≤ #U := Finset.card_le_card fun _ hv ↦ by
        rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩; exact (hcopy i).1 w₀

/-- Vertex packing inequality: `k` disjoint colored copies occupy `k * |W| ≤ #U` vertices. -/
theorem HasDisjointColoredCopies.mul_card_le [Fintype W] {C : G.EdgeLabeling D}
    {cH : H.EdgeLabeling D} {U : Finset V} {k : ℕ} (h : HasDisjointColoredCopies C cH U k) :
    k * Fintype.card W ≤ #U := by
  classical
  rcases h with ⟨f, hcopy, hdisj⟩
  rw [← card_biUnion_image_of_disjoint_range hdisj]
  exact Finset.card_le_card (biUnion_image_subset_of_isColoredCopy hcopy)

private lemma hasDisjointColoredCopies_pullback_iso {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D}
    {U : Finset V} (e : H' ≃g H) {k : ℕ} (h : HasDisjointColoredCopies C cH U k) :
    HasDisjointColoredCopies C (cH.pullback e.toHom) U k := by
  rcases h with ⟨f, hcopy, hdisj⟩
  refine ⟨fun i ↦ e.toEquiv.toEmbedding.trans (f i),
    fun i ↦ (isColoredCopy_pullback_iso_iff (C := C) (cH := cH) (U := U) e).mpr (hcopy i),
    fun i j hij ↦ ?_⟩
  have hrange : ∀ a : Fin k, Set.range (e.toEquiv.toEmbedding.trans (f a)) = Set.range (f a) :=
    fun a ↦ Set.ext fun _ ↦ ⟨fun ⟨w', h⟩ ↦ ⟨e w', h⟩, fun ⟨w, h⟩ ↦ ⟨e.symm w, by simpa using h⟩⟩
  change Disjoint _ _; rw [hrange i, hrange j]; exact hdisj hij

/-- Graph isomorphisms preserve `HasDisjointColoredCopies` via pullback edge-labelings. -/
theorem hasDisjointColoredCopies_pullback_iso_iff {C : G.EdgeLabeling D} {cH : H.EdgeLabeling D}
    {U : Finset V} (e : H' ≃g H) {k : ℕ} :
    HasDisjointColoredCopies C (cH.pullback e.toHom) U k ↔ HasDisjointColoredCopies C cH U k := by
  refine ⟨fun h ↦ ?_, fun h ↦ hasDisjointColoredCopies_pullback_iso e h⟩
  have h1 := hasDisjointColoredCopies_pullback_iso e.symm h
  have heq : (cH.pullback e.toHom).pullback e.symm.toHom = cH := by
    ext x y hxy; rw [edgeLabeling_get_pullback, edgeLabeling_get_pullback]; simp
  rwa [heq] at h1

/-- Maximum number of pairwise vertex-disjoint colored copies of `(H, cH)` inside `U : Finset V`
(bounded above by `#U`, exact whenever `W` is nonempty). -/
noncomputable def maxDisjointColoredCopies (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D)
    (U : Finset V) : ℕ := by
  classical exact Nat.findGreatest (HasDisjointColoredCopies C cH U) #U

/-- Definitional expansion of `maxDisjointColoredCopies`. -/
theorem maxDisjointColoredCopies_def (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V)
    [DecidablePred (HasDisjointColoredCopies C cH U)] :
    maxDisjointColoredCopies C cH U = Nat.findGreatest (HasDisjointColoredCopies C cH U) #U := by
  classical exact congrArg (fun dec ↦ @Nat.findGreatest _ dec #U) (Subsingleton.elim _ _)

/-- The maximum count `maxDisjointColoredCopies C cH U` is always attained by a disjoint family. -/
theorem hasDisjointColoredCopies_maxDisjointColoredCopies (C : G.EdgeLabeling D)
    (cH : H.EdgeLabeling D) (U : Finset V) :
    HasDisjointColoredCopies C cH U (maxDisjointColoredCopies C cH U) := by
  classical
  rw [maxDisjointColoredCopies_def]
  exact Nat.findGreatest_spec (Nat.zero_le #U) (hasDisjointColoredCopies_zero C cH U)

/-- For nonempty `W`, `k ≤ maxDisjointColoredCopies C cH U` iff `U` contains `k` disjoint
copies. -/
@[simp, grind =] theorem le_maxDisjointColoredCopies_iff [Nonempty W] {C : G.EdgeLabeling D}
    {cH : H.EdgeLabeling D} {U : Finset V} {k : ℕ} :
    k ≤ maxDisjointColoredCopies C cH U ↔ HasDisjointColoredCopies C cH U k := by
  classical
  exact ⟨fun hk ↦ (hasDisjointColoredCopies_maxDisjointColoredCopies C cH U).mono_right hk,
    fun h ↦ by rw [maxDisjointColoredCopies_def]; exact Nat.le_findGreatest h.le_card h⟩

/-- No family of `maxDisjointColoredCopies C cH U + 1` disjoint copies exists in `U`. -/
theorem not_hasDisjointColoredCopies_maxDisjointColoredCopies_succ [Nonempty W]
    (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V) :
    ¬ HasDisjointColoredCopies C cH U (maxDisjointColoredCopies C cH U + 1) := fun h ↦ by
  have := (le_maxDisjointColoredCopies_iff (C := C) (cH := cH) (U := U)).mpr h; omega

/-- Monotonicity of `maxDisjointColoredCopies` in `U : Finset V`. -/
theorem maxDisjointColoredCopies_mono_finset [Nonempty W] {C : G.EdgeLabeling D}
    {cH : H.EdgeLabeling D} {U U' : Finset V} (hU : U ⊆ U') :
    maxDisjointColoredCopies C cH U ≤ maxDisjointColoredCopies C cH U' :=
  le_maxDisjointColoredCopies_iff.mpr
    ((hasDisjointColoredCopies_maxDisjointColoredCopies C cH U).mono_finset hU)

/-- Graph isomorphisms preserve `maxDisjointColoredCopies` under pullback edge-labelings. -/
theorem maxDisjointColoredCopies_pullback_iso [Nonempty W] (C : G.EdgeLabeling D)
    (cH : H.EdgeLabeling D) (U : Finset V) (e : H' ≃g H) :
    maxDisjointColoredCopies C (cH.pullback e.toHom) U = maxDisjointColoredCopies C cH U := by
  have : Nonempty W' := ⟨e.symm (Classical.arbitrary W)⟩
  exact le_antisymm
    (le_maxDisjointColoredCopies_iff.mpr ((hasDisjointColoredCopies_pullback_iso_iff e).mp
      (hasDisjointColoredCopies_maxDisjointColoredCopies C (cH.pullback e.toHom) U)))
    (le_maxDisjointColoredCopies_iff.mpr ((hasDisjointColoredCopies_pullback_iso_iff e).mpr
      (hasDisjointColoredCopies_maxDisjointColoredCopies C cH U)))

/-- For a one-vertex graph (`[Nonempty W] [Subsingleton W]`), `maxDisjointColoredCopies` equals
`#U`. -/
theorem maxDisjointColoredCopies_of_subsingleton [Nonempty W] [Subsingleton W]
    (C : G.EdgeLabeling D) (cH : H.EdgeLabeling D) (U : Finset V) :
    maxDisjointColoredCopies C cH U = #U := by
  refine le_antisymm (hasDisjointColoredCopies_maxDisjointColoredCopies C cH U).le_card ?_
  rw [le_maxDisjointColoredCopies_iff]
  let e : Fin #U ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let f : Fin #U → (W ↪ V) := fun i ↦ ⟨fun _ ↦ (e i).1, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  refine ⟨f, fun i ↦ ⟨fun _ ↦ (e i).2, fun x y h ↦ absurd (Subsingleton.elim x y) h.ne⟩,
    fun i j hij ↦ ?_⟩
  change Disjoint (Set.range (f i)) (Set.range (f j))
  rw [Set.disjoint_left]; rintro _ ⟨_, rfl⟩ ⟨_, hw⟩; exact hij (e.injective (Subtype.ext hw.symm))

/-- Vertex packing bound for `maxDisjointColoredCopies`. -/
theorem maxDisjointColoredCopies_mul_card_le [Fintype W] (C : G.EdgeLabeling D)
    (cH : H.EdgeLabeling D) (U : Finset V) :
    maxDisjointColoredCopies C cH U * Fintype.card W ≤ #U :=
  (hasDisjointColoredCopies_maxDisjointColoredCopies C cH U).mul_card_le

end ColoredCopies

/-! ### 2. Graph Stringiness `σ(T)` -/

section Stringiness

/-- The stringiness `σ(T)` of a finite graph `T`, equal to `(d₁ + 1) * ∏_{i=2}^m d_i` where
`d₁ ≥ d₂ ≥ ... ≥ d_m` is the degree sequence of `T` in nonincreasing order (`1` on empty `W`). -/
noncomputable def stringiness {W : Type*} [Fintype W] (T : SimpleGraph W) : ℕ :=
  have := Classical.decRel T.Adj
  if T.maxDegree = 0 then (if Fintype.card W ≤ 1 then 1 else 0)
  else (T.maxDegree + 1) * (∏ v : W, T.degree v) / T.maxDegree

/-- Definitional expansion of `stringiness` under any `[DecidableRel T.Adj]`. -/
theorem stringiness_def {W : Type*} [Fintype W] (T : SimpleGraph W) [r : DecidableRel T.Adj] :
    stringiness T =
      if T.maxDegree = 0 then (if Fintype.card W ≤ 1 then 1 else 0)
      else (T.maxDegree + 1) * (∏ v : W, T.degree v) / T.maxDegree := by
  dsimp only [stringiness]; generalize Classical.decRel T.Adj = r'
  cases Subsingleton.elim r' r; rfl

/-- For any vertex `v₀` achieving `T.maxDegree`, `stringiness T` equals
`(T.degree v₀ + 1) * ∏ v ∈ univ.erase v₀, T.degree v`. -/
theorem stringiness_eq_of_degree_eq_maxDegree {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] {v₀ : W} (hv₀ : T.degree v₀ = T.maxDegree) :
    stringiness T = (T.degree v₀ + 1) * ∏ v ∈ Finset.univ.erase v₀, T.degree v := by
  rw [stringiness_def]
  split_ifs with h0 h1
  · have hsub : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp h1
    have herase : Finset.univ.erase v₀ = ∅ := by ext v; simp [Subsingleton.elim v v₀]
    rw [hv₀, h0, herase]; simp
  · have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨v₁, hv₁⟩ := exists_ne v₀
    have hdeg1 : T.degree v₁ = 0 := Nat.eq_zero_of_le_zero (h0 ▸ T.degree_le_maxDegree v₁)
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hv₁, Finset.mem_univ v₁⟩) hdeg1, mul_zero]
  · rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ T.degree v) (Finset.mem_univ v₀), hv₀,
      show (T.maxDegree + 1) * (T.maxDegree * ∏ v ∈ Finset.univ.erase v₀, T.degree v) =
        T.maxDegree * ((T.maxDegree + 1) * ∏ v ∈ Finset.univ.erase v₀, T.degree v) by ring,
      Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h0)]

/-- Verbatim degree-sequence characterization of `stringiness`: for any bijection
`e : Fin (m + 1) ≃ W` ordering vertex degrees nonincreasingly (`d₁ ≥ d₂ ≥ ... ≥ d_{m+1}`),
`stringiness T = (d₁ + 1) * ∏_{i=2}^{m+1} d_i`. -/
theorem stringiness_eq_of_antitone_equiv {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] {m : ℕ} (e : Fin (m + 1) ≃ W)
    (hanti : Antitone fun i : Fin (m + 1) ↦ T.degree (e i)) :
    stringiness T = (T.degree (e 0) + 1) * ∏ i : Fin m, T.degree (e i.succ) := by
  classical
  have hv₀ : T.degree (e 0) = T.maxDegree :=
    le_antisymm (T.degree_le_maxDegree (e 0)) (T.maxDegree_le_of_forall_degree_le _ fun v ↦ by
      rw [← e.apply_symm_apply v]; exact hanti (Fin.zero_le (e.symm v)))
  rw [stringiness_eq_of_degree_eq_maxDegree hv₀]; congr 1
  refine (Finset.prod_bij (fun (i : Fin m) _ ↦ e i.succ)
    (fun i _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero i (e.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ hij ↦ Fin.succ_injective _ (e.injective hij))
    (fun v hv ↦ ⟨(e.symm v).pred fun h0 ↦ (Finset.mem_erase.mp hv).1 (by simpa using congrArg e h0),
      Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)).symm

/-- Any graph on a subsingleton vertex type (empty or one-vertex) has stringiness `1`. -/
@[simp, grind =] theorem stringiness_of_subsingleton {W : Type*} [Fintype W] [Subsingleton W]
    (T : SimpleGraph W) : stringiness T = 1 := by
  classical rw [stringiness_def]; simp [Fintype.card_le_one_iff_subsingleton.mpr ‹Subsingleton W›]

/-- Every finite tree has strictly positive stringiness. -/
theorem stringiness_pos_of_isTree {W : Type*} [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) :
    0 < stringiness T := by
  classical
  by_cases hsub : Subsingleton W
  · simp
  · have : Nontrivial W := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨v₀, hv₀⟩ := T.exists_maximal_degree_vertex
    rw [stringiness_eq_of_degree_eq_maxDegree hv₀.symm]
    exact Nat.mul_pos (Nat.succ_pos _) (Finset.prod_pos fun v _ ↦
      lt_of_lt_of_le hT.preconnected.minDegree_pos_of_nontrivial (T.minDegree_le_degree v))

/-- The star graph centered at `r : W` has stringiness `Fintype.card W`. -/
theorem stringiness_starGraph_center {W : Type*} [Fintype W] (r : W) :
    stringiness (starGraph r) = Fintype.card W := by
  classical
  by_cases hsub : Subsingleton W
  · rw [stringiness_of_subsingleton, Fintype.card_eq_one_iff.mpr ⟨r, fun w ↦ Subsingleton.elim w r⟩]
  · have hcard_ge : 2 ≤ Fintype.card W :=
      Fintype.one_lt_card_iff_nontrivial.mpr (not_subsingleton_iff_nontrivial.mp hsub)
    have hmax : (starGraph r).degree r = (starGraph r).maxDegree :=
      le_antisymm ((starGraph r).degree_le_maxDegree r)
        ((starGraph r).maxDegree_le_of_forall_degree_le _ fun v ↦ by
          by_cases hvr : v = r
          · subst hvr; rfl
          · rw [degree_starGraph_of_ne_center hvr, degree_starGraph_center]; omega)
    rw [stringiness_eq_of_degree_eq_maxDegree hmax, degree_starGraph_center,
      Finset.prod_eq_one (fun v hv ↦ degree_starGraph_of_ne_center (Finset.mem_erase.mp hv).1),
      mul_one]; omega

/-- The canonical star graph `K_{1, m}` on `Fin (m + 1)` has stringiness `m + 1`. -/
@[simp] theorem stringiness_starGraph (m : ℕ) :
    stringiness (starGraph (0 : Fin (m + 1))) = m + 1 := by
  rw [stringiness_starGraph_center, Fintype.card_fin]

/-- Graph isomorphisms preserve stringiness. -/
theorem iso_stringiness_eq {W W' : Type*} [Fintype W] [Fintype W']
    {T : SimpleGraph W} {T' : SimpleGraph W'} (e : T ≃g T') :
    stringiness T = stringiness T' := by
  classical
  rcases isEmpty_or_nonempty W with hW | hW
  · have : IsEmpty W' := e.symm.toEquiv.isEmpty; simp
  · obtain ⟨v₀, hv₀⟩ := T.exists_maximal_degree_vertex
    have hdeg_eq : ∀ v : W, T'.degree (e v) = T.degree v := fun v ↦ e.degree_eq v
    have hv₀' : T'.degree (e v₀) = T'.maxDegree :=
      le_antisymm (T'.degree_le_maxDegree (e v₀))
        (T'.maxDegree_le_of_forall_degree_le _ fun w ↦ by
          rw [hdeg_eq v₀, (e.symm.degree_eq w).symm, ← hv₀]; exact T.degree_le_maxDegree (e.symm w))
    rw [stringiness_eq_of_degree_eq_maxDegree hv₀.symm,
      stringiness_eq_of_degree_eq_maxDegree hv₀', hdeg_eq v₀]; congr 1
    refine Finset.prod_bij (fun v _ ↦ e v)
      (fun v hv ↦ Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hv).1 (e.injective h),
        Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hw).1
        (by simpa using congrArg e h), Finset.mem_univ _⟩, e.apply_symm_apply w⟩)
      (fun v _ ↦ (hdeg_eq v).symm)

/-- The path graph `P_4` on `Fin 4` has stringiness `6`. -/
theorem stringiness_pathGraph_four : stringiness (pathGraph 4) = 6 := by
  rw [stringiness_def]
  have hmax : (pathGraph 4).maxDegree = 2 := by decide
  have hprod : (∏ v : Fin 4, (pathGraph 4).degree v) = 4 := by decide
  simp [hmax, hprod]

/-- The path graph `P_4` on `Fin 4` is not equal to any star graph. -/
theorem not_exists_pathGraph_four_eq_starGraph : ¬ ∃ r : Fin 4, pathGraph 4 = starGraph r := by
  rintro ⟨r, hr⟩; have h1 := congrArg stringiness hr
  rw [stringiness_pathGraph_four, stringiness_starGraph_center, Fintype.card_fin] at h1; omega

end Stringiness

end Papers.arxiv_2208_04399
