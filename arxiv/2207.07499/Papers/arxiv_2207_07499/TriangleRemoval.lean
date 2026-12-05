module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chelsea Edmonds, Angeliki
   Koutsoukou-Argyraki, Lawrence C. Paulson, "Formalising Szemerédi's Regularity Lemma and
   Roth's Theorem on Arithmetic Progressions in Isabelle/HOL", arXiv:2207.07499,
   https://arxiv.org/abs/2207.07499. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07499.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2207_07499.Regularity
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Triangle Counting Lemma and Triangle Removal Lemma

This module formalizes Section 3 (`sec:triangle`) of Edmonds, Koutsoukou-Argyraki, and Paulson
(`arXiv:2207.07499`), following Zhao's Partition–Clean–Count proof architecture built directly on
the non-equitable Szemerédi Regularity Lemma (`szemeredi_regularity_lemma`).

## Main results

* `regular_pair_neighbor_bound` (`main.tex:557-564`): fewer than `ε * |X|` vertices in `X` have
  fewer than `(d(X, Y) - ε) * |Y|` neighbors in `Y`.
* `all_edges_between_neighbor_sets_lower_bound` (`main.tex:572-585`): lower bound on edges between
  the `Y`- and `Z`-neighborhoods of a typical vertex `x ∈ X`.
* `triangle_counting_lemma` (`main.tex:543-545, 593-603`): exact lower bound
  `(1 - 2 * ε) * (d(X, Y) - ε) * (d(X, Z) - ε) * (d(Y, Z) - ε) * |X| * |Y| * |Z|` on ordered
  triangle triples across three `ε`-regular `2 * ε`-dense pairs.
* `card_convert_triangle_rep` (`main.tex:652-657`): `(1 / 6) * |triangleTriples| ≤ |triangleSet|`.
* `triangle_removal_lemma` (`main.tex:610-611, 662-670`): any graph on `N` vertices with at most
  `δ * N ^ 3` triangles can be made triangle-free by deleting at most `ε * N ^ 2` edges.
-/

public section

namespace Papers.arxiv_2207_07499

open Finset SimpleGraph

/-! ### Triangle Counting Lemma (Section 3.2) -/

section TriangleCounting

variable {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The number of interedges between `A` and `Y` equals the sum of `Y`-neighborhood sizes over
`x ∈ A`. -/
private lemma card_interedges_eq_sum_neighbors (A Y : Finset V) :
    #(G.interedges A Y) = ∑ x ∈ A, #{y ∈ Y | G.Adj x y} := by
  classical
  have h : G.interedges A Y =
      A.biUnion fun x ↦ {y ∈ Y | G.Adj x y}.map ⟨(x, ·), Prod.mk_right_injective x⟩ :=
    Rel.interedges_eq_biUnion G.Adj
  rw [h, card_biUnion]
  · refine sum_congr rfl fun x _ ↦ card_map _
  · intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_map] at hp₁ hp₂
    obtain ⟨y₁, _, rfl⟩ := hp₁
    obtain ⟨y₂, _, h2⟩ := hp₂
    exact hne (congrArg Prod.fst h2).symm

/-- `regular_pair_neighbor_bound` (`main.tex:557-564`): in an `ε`-regular pair `(X, Y)` with
`d(X, Y) ≥ 2 * ε` and `X` nonempty, strictly fewer than `ε * |X|` vertices `x ∈ X` have fewer than
`(d(X, Y) - ε) * |Y|` neighbors in `Y`. -/
theorem regular_pair_neighbor_bound {X Y : Finset V} {ε : ℝ}
    (hX : X.Nonempty) (hε : 0 < ε) (hreg : IsRegularPair G ε X Y)
    (hdens : 2 * ε ≤ (G.edgeDensity X Y : ℝ)) :
    (#{x ∈ X | (#{y ∈ Y | G.Adj x y} : ℝ) < ((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)} : ℝ) <
      ε * (#X : ℝ) := by
  let A : Finset V :=
    {x ∈ X | (#{y ∈ Y | G.Adj x y} : ℝ) < ((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)}
  change (#A : ℝ) < ε * (#X : ℝ)
  by_contra hge
  push Not at hge
  have hXpos : (0 : ℝ) < #X := Nat.cast_pos.mpr hX.card_pos
  have hApos : (0 : ℝ) < #A := (mul_pos hε hXpos).trans_le hge
  have hAne : A.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hApos)
  have hYne : Y.Nonempty := by
    by_contra hY
    rw [Finset.not_nonempty_iff_eq_empty] at hY
    subst hY
    simp only [SimpleGraph.edgeDensity_empty_right, Rat.cast_zero] at hdens
    linarith
  have hYpos : (0 : ℝ) < #Y := Nat.cast_pos.mpr hYne.card_pos
  have hε_le_one : ε ≤ 1 := by
    have hd1 : (G.edgeDensity X Y : ℝ) ≤ 1 := by exact_mod_cast G.edgeDensity_le_one X Y
    linarith
  have hYcard : ε * (#Y : ℝ) ≤ (#Y : ℝ) := by nlinarith
  have hsum_lt :
      (#(G.interedges A Y) : ℝ) < (#A : ℝ) * (((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)) := by
    rw [card_interedges_eq_sum_neighbors, Nat.cast_sum]
    calc ∑ x ∈ A, (#{y ∈ Y | G.Adj x y} : ℝ)
        < ∑ _x ∈ A, (((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty hAne fun x hx ↦ (mem_filter.mp hx).2
      _ = (#A : ℝ) * (((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
  have hd_lt : (G.edgeDensity A Y : ℝ) < (G.edgeDensity X Y : ℝ) - ε := by
    have hmul := G.card_mul_card_mul_edgeDensity_real A Y
    have hAYpos : (0 : ℝ) < (#A : ℝ) * (#Y : ℝ) := mul_pos hApos hYpos
    nlinarith
  have hreg_apply := (isRegularPair_iff G).mp hreg (filter_subset _ X) Subset.rfl hge hYcard
  rw [abs_le] at hreg_apply
  linarith

/-- `all_edges_between_neighbor_sets_lower_bound` (`main.tex:572-585`): if `(Y, Z)` is `ε`-regular
and a vertex `x` has sufficiently large neighborhoods in `Y` and `Z`, then there are at least
`(d(Y, Z) - ε) * |N_Y(x)| * |N_Z(x)|` edges between those neighborhoods. -/
theorem all_edges_between_neighbor_sets_lower_bound {X Y Z : Finset V} {ε : ℝ} {x : V}
    (hregYZ : IsRegularPair G ε Y Z)
    (hdXY : 2 * ε ≤ (G.edgeDensity X Y : ℝ))
    (hdXZ : 2 * ε ≤ (G.edgeDensity X Z : ℝ))
    (hNY : ((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ) ≤ (#{y ∈ Y | G.Adj x y} : ℝ))
    (hNZ : ((G.edgeDensity X Z : ℝ) - ε) * (#Z : ℝ) ≤ (#{z ∈ Z | G.Adj x z} : ℝ)) :
    ((G.edgeDensity Y Z : ℝ) - ε) * (#{y ∈ Y | G.Adj x y} : ℝ) * (#{z ∈ Z | G.Adj x z} : ℝ) ≤
      (#(G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}) : ℝ) := by
  have hY : ε * (#Y : ℝ) ≤ (#{y ∈ Y | G.Adj x y} : ℝ) := by
    calc ε * (#Y : ℝ) ≤ ((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ) := by
          gcongr; linarith
      _ ≤ (#{y ∈ Y | G.Adj x y} : ℝ) := hNY
  have hZ : ε * (#Z : ℝ) ≤ (#{z ∈ Z | G.Adj x z} : ℝ) := by
    calc ε * (#Z : ℝ) ≤ ((G.edgeDensity X Z : ℝ) - ε) * (#Z : ℝ) := by
          gcongr; linarith
      _ ≤ (#{z ∈ Z | G.Adj x z} : ℝ) := hNZ
  have hreg_apply :=
    (isRegularPair_iff G).mp hregYZ (filter_subset _ Y) (filter_subset _ Z) hY hZ
  rw [abs_le] at hreg_apply
  have hd_ge : (G.edgeDensity Y Z : ℝ) - ε ≤ (G.edgeDensity {y ∈ Y | G.Adj x y}
      {z ∈ Z | G.Adj x z} : ℝ) := by linarith
  have hmul := G.card_mul_card_mul_edgeDensity_real {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}
  calc ((G.edgeDensity Y Z : ℝ) - ε) * (#{y ∈ Y | G.Adj x y} : ℝ) * (#{z ∈ Z | G.Adj x z} : ℝ)
      = ((#{y ∈ Y | G.Adj x y} : ℝ) * (#{z ∈ Z | G.Adj x z} : ℝ)) *
          ((G.edgeDensity Y Z : ℝ) - ε) := by ring
    _ ≤ ((#{y ∈ Y | G.Adj x y} : ℝ) * (#{z ∈ Z | G.Adj x z} : ℝ)) *
          (G.edgeDensity {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z} : ℝ) := by
          exact mul_le_mul_of_nonneg_left hd_ge (by positivity)
    _ = (#(G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}) : ℝ) := hmul

/-- **Triangle Counting Lemma** (`main.tex:543-545, 593-603`): if `(X, Y)`, `(Y, Z)`, `(X, Z)` are
`ε`-regular pairs with edge densities at least `2 * ε`, then there are at least
`(1 - 2 * ε) * (d(X, Y) - ε) * (d(X, Z) - ε) * (d(Y, Z) - ε) * |X| * |Y| * |Z|` ordered triangle
triples in `X × Y × Z`. -/
theorem triangle_counting_lemma {X Y Z : Finset V} {ε : ℝ} (hε : 0 < ε)
    (hXY : IsRegularPair G ε X Y) (hYZ : IsRegularPair G ε Y Z) (hXZ : IsRegularPair G ε X Z)
    (hdXY : 2 * ε ≤ (G.edgeDensity X Y : ℝ))
    (hdXZ : 2 * ε ≤ (G.edgeDensity X Z : ℝ))
    (hdYZ : 2 * ε ≤ (G.edgeDensity Y Z : ℝ)) :
    (1 - 2 * ε) * ((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
        ((G.edgeDensity Y Z : ℝ) - ε) * (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) ≤
      (#(triangleTriples G X Y Z) : ℝ) := by
  classical
  have hXne : X.Nonempty := by
    by_contra hX
    rw [Finset.not_nonempty_iff_eq_empty] at hX
    subst hX
    simp only [SimpleGraph.edgeDensity_empty_left, Rat.cast_zero] at hdXY
    linarith
  let badY : Finset V :=
    {x ∈ X | (#{y ∈ Y | G.Adj x y} : ℝ) < ((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)}
  let badZ : Finset V :=
    {x ∈ X | (#{z ∈ Z | G.Adj x z} : ℝ) < ((G.edgeDensity X Z : ℝ) - ε) * (#Z : ℝ)}
  have hbadY : (#badY : ℝ) < ε * (#X : ℝ) := regular_pair_neighbor_bound G hXne hε hXY hdXY
  have hbadZ : (#badZ : ℝ) < ε * (#X : ℝ) := regular_pair_neighbor_bound G hXne hε hXZ hdXZ
  let goodX : Finset V := X \ (badY ∪ badZ)
  have hgood_card : (1 - 2 * ε) * (#X : ℝ) ≤ (#goodX : ℝ) := by
    have hunion : #(badY ∪ badZ) ≤ #badY + #badZ := card_union_le badY badZ
    have hsdiff : #X ≤ #goodX + #(badY ∪ badZ) := by
      have hsub : X ⊆ goodX ∪ (badY ∪ badZ) := fun x hx ↦ by
        by_cases h : x ∈ badY ∪ badZ
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    have hunionR : (#(badY ∪ badZ) : ℝ) ≤ (#badY : ℝ) + (#badZ : ℝ) := by exact_mod_cast hunion
    have hsdiffR : (#X : ℝ) ≤ (#goodX : ℝ) + (#(badY ∪ badZ) : ℝ) := by exact_mod_cast hsdiff
    linarith
  have hsub :
      goodX.biUnion (fun x ↦ (G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}).image (x, ·)) ⊆
        triangleTriples G X Y Z := by
    rintro ⟨x, y, z⟩ hmem
    rw [mem_biUnion] at hmem
    obtain ⟨x', hx', himg⟩ := hmem
    rw [mem_image] at himg
    obtain ⟨⟨y', z'⟩, he, hpair⟩ := himg
    rcases Prod.mk.inj hpair with ⟨rfl, h2⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    rw [SimpleGraph.mk_mem_interedges_iff] at he
    obtain ⟨hy, hz, hyz⟩ := he
    rw [mem_filter] at hy hz
    rw [mem_triangleTriples_iff, isTriangle_iff]
    exact ⟨(mem_sdiff.mp hx').1, hy.1, hz.1, hy.2, hyz, hz.2⟩
  have hdisj :
      (goodX : Set V).PairwiseDisjoint
        (fun x ↦ (G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}).image (x, ·)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [mem_image] at hp₁ hp₂
    obtain ⟨_, _, rfl⟩ := hp₁
    obtain ⟨_, _, h2⟩ := hp₂
    exact hne (congrArg Prod.fst h2).symm
  have hper_x : ∀ x ∈ goodX,
      ((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
          ((G.edgeDensity Y Z : ℝ) - ε) * (#Y : ℝ) * (#Z : ℝ) ≤
        (#((G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}).image (x, ·)) : ℝ) := by
    intro x hx
    rw [card_image_of_injective _ (Prod.mk_right_injective x)]
    have hx_not : x ∉ badY ∪ badZ := (mem_sdiff.mp hx).2
    have hxX : x ∈ X := (mem_sdiff.mp hx).1
    have hNY : ((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ) ≤ (#{y ∈ Y | G.Adj x y} : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact hx_not (mem_union_left _ (mem_filter.mpr ⟨hxX, hlt⟩))
    have hNZ : ((G.edgeDensity X Z : ℝ) - ε) * (#Z : ℝ) ≤ (#{z ∈ Z | G.Adj x z} : ℝ) := by
      by_contra hlt
      push Not at hlt
      exact hx_not (mem_union_right _ (mem_filter.mpr ⟨hxX, hlt⟩))
    have hlb := all_edges_between_neighbor_sets_lower_bound G hYZ hdXY hdXZ hNY hNZ
    have hdXY_pos : 0 ≤ (G.edgeDensity X Y : ℝ) - ε := by linarith
    have hdXZ_pos : 0 ≤ (G.edgeDensity X Z : ℝ) - ε := by linarith
    have hdYZ_pos : 0 ≤ (G.edgeDensity Y Z : ℝ) - ε := by linarith
    calc ((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
            ((G.edgeDensity Y Z : ℝ) - ε) * (#Y : ℝ) * (#Z : ℝ)
        = ((G.edgeDensity Y Z : ℝ) - ε) *
            (((G.edgeDensity X Y : ℝ) - ε) * (#Y : ℝ)) *
            (((G.edgeDensity X Z : ℝ) - ε) * (#Z : ℝ)) := by ring
      _ ≤ ((G.edgeDensity Y Z : ℝ) - ε) * (#{y ∈ Y | G.Adj x y} : ℝ) *
            (#{z ∈ Z | G.Adj x z} : ℝ) := by
          gcongr
      _ ≤ (#(G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}) : ℝ) := hlb
  have hcard_le :
      (#(goodX.biUnion fun x ↦
          (G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}).image (x, ·)) : ℝ) ≤
        (#(triangleTriples G X Y Z) : ℝ) := by
    exact_mod_cast card_le_card hsub
  have hdXY_nonneg : 0 ≤ (G.edgeDensity X Y : ℝ) - ε := by linarith
  have hdXZ_nonneg : 0 ≤ (G.edgeDensity X Z : ℝ) - ε := by linarith
  have hdYZ_nonneg : 0 ≤ (G.edgeDensity Y Z : ℝ) - ε := by linarith
  calc (1 - 2 * ε) * ((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
          ((G.edgeDensity Y Z : ℝ) - ε) * (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ)
      = ((1 - 2 * ε) * (#X : ℝ)) *
          (((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
            ((G.edgeDensity Y Z : ℝ) - ε) * (#Y : ℝ) * (#Z : ℝ)) := by ring
    _ ≤ (#goodX : ℝ) *
          (((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
            ((G.edgeDensity Y Z : ℝ) - ε) * (#Y : ℝ) * (#Z : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hgood_card (by positivity)
    _ = ∑ _x ∈ goodX,
          (((G.edgeDensity X Y : ℝ) - ε) * ((G.edgeDensity X Z : ℝ) - ε) *
            ((G.edgeDensity Y Z : ℝ) - ε) * (#Y : ℝ) * (#Z : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ goodX,
          (#((G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}).image (x, ·)) : ℝ) :=
        sum_le_sum hper_x
    _ = (#(goodX.biUnion fun x ↦
          (G.interedges {y ∈ Y | G.Adj x y} {z ∈ Z | G.Adj x z}).image (x, ·)) : ℝ) := by
        rw [card_biUnion hdisj, Nat.cast_sum]
    _ ≤ (#(triangleTriples G X Y Z) : ℝ) := hcard_le

/-! ### Conversion between ordered and unordered triangles (Section 3.3) -/

/-- `card_convert_triangle_rep` (`main.tex:652-657`): each unordered triangle `{x, y, z}` is
counted by at most `6` ordered triangle triples `(x, y, z) ∈ X × Y × Z`. -/
theorem card_convert_triangle_rep [Fintype V] [DecidableEq V] (X Y Z : Finset V) :
    (1 / 6 : ℝ) * (#(triangleTriples G X Y Z) : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := by
  let f : V × V × V → Finset V := fun t ↦ {t.1, t.2.1, t.2.2}
  have hmaps : ∀ t ∈ triangleTriples G X Y Z, f t ∈ G.cliqueFinset 3 := by
    rintro ⟨x, y, z⟩ ht
    rw [mem_triangleTriples_iff, isTriangle_iff] at ht
    rw [mem_cliqueFinset_iff, SimpleGraph.is3Clique_triple_iff]
    exact ⟨ht.2.2.2.1, ht.2.2.2.2.2, ht.2.2.2.2.1⟩
  have hfiber : ∀ s ∈ G.cliqueFinset 3,
      #((triangleTriples G X Y Z).filter fun t ↦ f t = s) ≤ 6 := by
    intro s hs
    rw [mem_cliqueFinset_iff] at hs
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
    have hsub :
        (triangleTriples G X Y Z).filter (fun t ↦ f t = {a, b, c}) ⊆
          ({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
            Finset (V × V × V)) := by
      rintro ⟨x, y, z⟩ hmem
      rw [mem_filter, mem_triangleTriples_iff, isTriangle_iff] at hmem
      obtain ⟨⟨_, _, _, hxy, hyz, hxz⟩, hfeq⟩ := hmem
      have hne_xy : x ≠ y := G.ne_of_adj hxy
      have hne_yz : y ≠ z := G.ne_of_adj hyz
      have hne_xz : x ≠ z := G.ne_of_adj hxz
      have hx : x ∈ ({a, b, c} : Finset V) := hfeq ▸ by simp [f]
      have hy : y ∈ ({a, b, c} : Finset V) := hfeq ▸ by simp [f]
      have hz : z ∈ ({a, b, c} : Finset V) := hfeq ▸ by simp [f]
      simp only [mem_insert, mem_singleton] at hx hy hz ⊢
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;> simp_all
    calc #((triangleTriples G X Y Z).filter fun t ↦ f t = {a, b, c})
        ≤ #({(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)} :
              Finset (V × V × V)) := card_le_card hsub
      _ ≤ 6 := by
          repeat refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
          exact le_rfl
  have hnat : #(triangleTriples G X Y Z) ≤ 6 * #(G.cliqueFinset 3) := by
    calc #(triangleTriples G X Y Z)
        = ∑ s ∈ G.cliqueFinset 3, #((triangleTriples G X Y Z).filter fun t ↦ f t = s) :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _s ∈ G.cliqueFinset 3, 6 := sum_le_sum hfiber
      _ = 6 * #(G.cliqueFinset 3) := by rw [sum_const, smul_eq_mul, mul_comm]
  have hreal : (#(triangleTriples G X Y Z) : ℝ) ≤ 6 * (#(G.cliqueFinset 3) : ℝ) := by
    exact_mod_cast hnat
  linarith

end TriangleCounting

/-! ### Triangle Removal Lemma (Section 3.3) -/

/-- **Triangle Removal Lemma** (`main.tex:610-611, 662-670`): for every `ε > 0`, there exists
`δ > 0` such that any finite simple graph `G` on `N` vertices with at most `δ * N ^ 3` triangles
can be made triangle-free by removing at most `ε * N ^ 2` edges. Proved via the paper's
Partition–Clean–Count strategy using `szemeredi_regularity_lemma`, `IsRegularGraph`,
`IsDenseGraph`, `IsDecentGraph`, `triangle_counting_lemma`, and `card_convert_triangle_rep`. -/
theorem triangle_removal_lemma {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (#(G.cliqueFinset 3) : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3 →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          G'.CliqueFree 3 ∧
          (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  by_cases hε1 : 1 ≤ ε
  · -- Trivial case `ε ≥ 1`: remove all edges (`G' = ⊥`).
    refine ⟨1, zero_lt_one, fun {V} _ _ G _ _ ↦ ?_⟩
    refine ⟨⊥, bot_le, inferInstance, ?_, ?_⟩
    · rw [cliqueFree_three_iff_not_isTriangle]
      intro x y z htri
      exact ((isTriangle_iff ⊥).mp htri).1
    · have hle : #G.edgeFinset ≤ (Fintype.card V) ^ 2 := by
        calc #G.edgeFinset
            ≤ (Fintype.card V).choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
          _ ≤ (Fintype.card V) ^ 2 := by
              rw [Nat.choose_two_right, sq]
              exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      refine le_trans ?_ (le_mul_of_one_le_left (sq_nonneg (Fintype.card V : ℝ)) hε1)
      have hcard : #(G.edgeFinset \ @edgeFinset V ⊥ (⊥ : SimpleGraph V).fintypeEdgeSet) ≤
          #G.edgeFinset := card_le_card sdiff_subset
      exact_mod_cast hcard.trans hle
  · push Not at hε1
    -- Step 1 (Partition): obtain `M` from `szemeredi_regularity_lemma` at accuracy `ε / 4`.
    obtain ⟨M, hM⟩ := szemeredi_regularity_lemma (show (0 : ℝ) < ε / 4 by positivity)
    let M₀ : ℕ := max M 1
    have hM₀_pos : (0 : ℝ) < M₀ :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
    let δ : ℝ := (1 / 12) * (1 - ε / 2) * (ε / 4) ^ 3 * (ε / (4 * (M₀ : ℝ))) ^ 3
    have hδ_pos : 0 < δ := by
      have h1 : 0 < 1 - ε / 2 := by linarith
      dsimp only [δ]
      positivity
    refine ⟨δ, hδ_pos, fun {V} _ _ G _ htri_le ↦ ?_⟩
    classical
    rcases isEmpty_or_nonempty V with hV | hV
    · refine ⟨⊥, bot_le, inferInstance, ?_, ?_⟩
      · rw [cliqueFree_three_iff_not_isTriangle]
        intro x; exact hV.elim x
      · simp [Fintype.card_eq_zero]
    have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    obtain ⟨P, hPreg, hPcard⟩ := hM G
    have hPcardM₀ : (#P.parts : ℝ) ≤ (M₀ : ℝ) := by
      exact_mod_cast hPcard.trans (le_max_left M 1)
    let η : ℝ := (ε / (4 * (M₀ : ℝ))) * (Fintype.card V : ℝ)
    -- Step 2 (Clean): keep only edges between regular, dense, decent pairs of parts.
    let goodPair (R S : Finset V) : Prop :=
      IsRegularPair G (ε / 4) R S ∧
      ε / 2 ≤ (G.edgeDensity R S : ℝ) ∧
      η ≤ (#R : ℝ) ∧ η ≤ (#S : ℝ)
    have hgoodPair_symm : ∀ R S, goodPair R S → goodPair S R := by
      rintro R S ⟨h1, h2, h3, h4⟩
      exact ⟨(isRegularPair_comm G).mp h1, by rwa [edgeDensity_comm G S R], h4, h3⟩
    let G' : SimpleGraph V :=
      { Adj := fun u v ↦ G.Adj u v ∧ goodPair (P.part u) (P.part v)
        symm := ⟨fun _ _ ⟨hadj, hgp⟩ ↦ ⟨hadj.symm, hgoodPair_symm _ _ hgp⟩⟩
        loopless := ⟨fun u ⟨hadj, _⟩ ↦ G.ne_of_adj hadj rfl⟩ }
    have hG'le : G' ≤ G := fun _ _ h ↦ h.1
    -- For any parts `R, S ∈ P.parts`, either all edges between them survive or none do.
    have hinter_of_good : ∀ {R S : Finset V}, R ∈ P.parts → S ∈ P.parts → goodPair R S →
        ∀ {A B : Finset V}, A ⊆ R → B ⊆ S → G'.interedges A B = G.interedges A B := by
      intro R S hR hS hgp A B hAR hBS
      ext ⟨u, v⟩
      simp only [SimpleGraph.mk_mem_interedges_iff]
      constructor
      · rintro ⟨hu, hv, hadj⟩
        exact ⟨hu, hv, hadj.1⟩
      · rintro ⟨hu, hv, hadj⟩
        have hpu : P.part u = R := P.part_eq_of_mem hR (hAR hu)
        have hpv : P.part v = S := P.part_eq_of_mem hS (hBS hv)
        exact ⟨hu, hv, hadj, by rwa [hpu, hpv]⟩
    have hinter_of_not_good : ∀ {R S : Finset V}, R ∈ P.parts → S ∈ P.parts → ¬ goodPair R S →
        G'.interedges R S = ∅ := by
      intro R S hR hS hngp
      rw [eq_empty_iff_forall_notMem]
      rintro ⟨u, v⟩ huv
      rw [SimpleGraph.mk_mem_interedges_iff] at huv
      have hpu : P.part u = R := P.part_eq_of_mem hR huv.1
      have hpv : P.part v = S := P.part_eq_of_mem hS huv.2.1
      have hgp : goodPair (P.part u) (P.part v) := huv.2.2.2
      rw [hpu, hpv] at hgp
      exact hngp hgp
    -- Establish that the cleaned graph `G'` is regular, dense, and decent.
    have hG'_reg : IsRegularGraph G' P (ε / 4) := by
      rw [isRegularGraph_iff]
      intro R hR S hS
      by_cases hgp : goodPair R S
      · rw [isRegularPair_iff]
        intro A hA B hB hAc hBc
        have hdAB : G'.edgeDensity A B = G.edgeDensity A B := by
          simp only [SimpleGraph.edgeDensity_def, hinter_of_good hR hS hgp hA hB]
        have hdRS : G'.edgeDensity R S = G.edgeDensity R S := by
          simp only [SimpleGraph.edgeDensity_def, hinter_of_good hR hS hgp Subset.rfl Subset.rfl]
        rw [hdAB, hdRS]
        exact (isRegularPair_iff G).mp hgp.1 hA hB hAc hBc
      · exact isRegularPair_of_interedges_empty G' (by positivity)
          (hinter_of_not_good hR hS hgp)
    have hG'_dense : IsDenseGraph G' P (ε / 2) := by
      rw [isDenseGraph_iff]
      intro R hR S hS
      rw [isEdgeDense_iff]
      by_cases hgp : goodPair R S
      · right
        have hdRS : G'.edgeDensity R S = G.edgeDensity R S := by
          simp only [SimpleGraph.edgeDensity_def, hinter_of_good hR hS hgp Subset.rfl Subset.rfl]
        rw [hdRS]
        exact hgp.2.1
      · exact Or.inl (hinter_of_not_good hR hS hgp)
    have hG'_decent : IsDecentGraph G' P η := by
      rw [isDecentGraph_iff]
      intro R hR S hS
      rw [isDecentPair_iff]
      by_cases hgp : goodPair R S
      · exact Or.inr hgp.2.2
      · exact Or.inl (hinter_of_not_good hR hS hgp)
    -- Bound the number of deleted edges by `ε * |V| ^ 2`.
    have hremoved_le :
        (#(G.edgeFinset \ G'.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
      have hcard_sdiff :
          2 * (#(G.edgeFinset \ G'.edgeFinset) : ℝ) =
            (#((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) :
              ℝ) := by
        have hsubE : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
        have hnat1 : 2 * #(G.edgeFinset \ G'.edgeFinset) + 2 * #G'.edgeFinset = 2 * #G.edgeFinset :=
          by
          have := Finset.card_sdiff_add_card_eq_card hsubE
          omega
        have hnat2 : 2 * #G.edgeFinset = #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
            G.Adj p.1 p.2) := by
          simpa [SimpleGraph.interedges_def] using
            (SimpleGraph.two_mul_card_edgeFinset G : _)
        have hnat3 : 2 * #G'.edgeFinset = #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦
            G'.Adj p.1 p.2) := by
          simpa [SimpleGraph.interedges_def] using
            (SimpleGraph.two_mul_card_edgeFinset G' : _)
        have hsubA :
            ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G'.Adj p.1 p.2) ⊆
              ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2) :=
          fun p hp ↦ mem_filter.mpr ⟨(mem_filter.mp hp).1, hG'le (mem_filter.mp hp).2⟩
        have hsdiffA :
            ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2) \
                ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G'.Adj p.1 p.2) =
              ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) :=
          by
          ext p
          simp only [mem_sdiff, mem_filter, mem_product, mem_univ, true_and]
        have hnat4 :
            #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) +
                #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G'.Adj p.1 p.2) =
              #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2) := by
          rw [← hsdiffA]
          exact Finset.card_sdiff_add_card_eq_card hsubA
        have heq : 2 * #(G.edgeFinset \ G'.edgeFinset) =
            #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) :=
          by omega
        exact_mod_cast heq
      -- Partition deleted ordered edges by part pairs `(R, S) ∈ P.parts × P.parts`.
      have hpart_removed :
          (#((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) :
              ℝ) =
            ∑ R ∈ P.parts, ∑ S ∈ P.parts,
              (#(G.interedges R S \ G'.interedges R S) : ℝ) := by
        have hnat :
            #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) =
              ∑ p ∈ P.parts ×ˢ P.parts, #(G.interedges p.1 p.2 \ G'.interedges p.1 p.2) := by
          have h1 :
              #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2) =
                #(G.interedges univ univ) := rfl
          have h2 :
              #((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G'.Adj p.1 p.2) =
                #(G'.interedges univ univ) := rfl
          have hsub_all : ∀ R S : Finset V, G'.interedges R S ⊆ G.interedges R S :=
            fun R S p hp ↦ by
              rw [SimpleGraph.mem_interedges_iff] at hp ⊢
              exact ⟨hp.1, hp.2.1, hG'le hp.2.2⟩
          have hsdiff_sum :
              (∑ p ∈ P.parts ×ˢ P.parts, #(G.interedges p.1 p.2 \ G'.interedges p.1 p.2)) +
                  ∑ p ∈ P.parts ×ˢ P.parts, #(G'.interedges p.1 p.2) =
                ∑ p ∈ P.parts ×ˢ P.parts, #(G.interedges p.1 p.2) := by
            rw [← sum_add_distrib]
            exact sum_congr rfl fun p _ ↦
              Finset.card_sdiff_add_card_eq_card (hsub_all p.1 p.2)
          have htotG : #(G.interedges univ univ) =
              ∑ p ∈ P.parts ×ˢ P.parts, #(G.interedges p.1 p.2) :=
            Rel.card_interedges_finpartition G.Adj P P
          have htotG' : #(G'.interedges univ univ) =
              ∑ p ∈ P.parts ×ˢ P.parts, #(G'.interedges p.1 p.2) :=
            Rel.card_interedges_finpartition G'.Adj P P
          have hsubA : G'.interedges univ univ ⊆ G.interedges univ univ := hsub_all univ univ
          have hsdiff_univ :
              #(G.interedges univ univ \ G'.interedges univ univ) + #(G'.interedges univ univ) =
                #(G.interedges univ univ) :=
            Finset.card_sdiff_add_card_eq_card hsubA
          have hset_eq :
              ((univ ×ˢ univ : Finset (V × V)).filter fun p ↦ G.Adj p.1 p.2 ∧ ¬ G'.Adj p.1 p.2) =
                G.interedges univ univ \ G'.interedges univ univ := by
            ext ⟨u, v⟩
            simp only [mem_filter, mem_product, mem_univ, true_and, mem_sdiff,
              SimpleGraph.mk_mem_interedges_iff]
          rw [hset_eq]
          omega
        rw [Finset.sum_product] at hnat
        exact_mod_cast hnat
      -- Bound each part pair `(R, S)` by the sum of the 4 bad-pair indicators.
      have hpair_bd : ∀ R ∈ P.parts, ∀ S ∈ P.parts,
          (#(G.interedges R S \ G'.interedges R S) : ℝ) ≤
            (if (R, S) ∈ irregularPairs G (ε / 4) P then (#R : ℝ) * (#S : ℝ) else 0) +
            (if (G.edgeDensity R S : ℝ) < ε / 2 then (ε / 2) * ((#R : ℝ) * (#S : ℝ)) else 0) +
            (if (#R : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0) +
            (if (#S : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0) := by
        intro R hR S hS
        have h1 : 0 ≤ if (R, S) ∈ irregularPairs G (ε / 4) P then (#R : ℝ) * (#S : ℝ) else 0 := by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · exact le_rfl
        have h2 : 0 ≤ if (G.edgeDensity R S : ℝ) < ε / 2 then
            (ε / 2) * ((#R : ℝ) * (#S : ℝ)) else 0 := by
          split_ifs
          · exact mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          · exact le_rfl
        have h3 : 0 ≤ if (#R : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0 := by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · exact le_rfl
        have h4 : 0 ≤ if (#S : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0 := by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          · exact le_rfl
        by_cases hgp : goodPair R S
        · have heq : G.interedges R S \ G'.interedges R S = ∅ := by
            rw [hinter_of_good hR hS hgp Subset.rfl Subset.rfl, Finset.sdiff_self]
          rw [heq, card_empty, Nat.cast_zero]
          linarith
        · have hle_inter : (#(G.interedges R S \ G'.interedges R S) : ℝ) ≤
              (#(G.interedges R S) : ℝ) := by
            exact_mod_cast card_le_card sdiff_subset
          have hle_prod : (#(G.interedges R S) : ℝ) ≤ (#R : ℝ) * (#S : ℝ) := by
            exact_mod_cast G.card_interedges_le_mul R S
          have hfail : ¬ IsRegularPair G (ε / 4) R S ∨ (G.edgeDensity R S : ℝ) < ε / 2 ∨
              (#R : ℝ) < η ∨ (#S : ℝ) < η := by
            by_contra hall
            push Not at hall
            exact hgp ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
          rcases hfail with hirr | hsparse | hsmallR | hsmallS
          · have hmem : (R, S) ∈ irregularPairs G (ε / 4) P :=
              (mem_irregularPairs_iff G).mpr ⟨hR, hS, hirr⟩
            rw [ite_eq_left hmem]
            linarith
          · rw [ite_eq_left hsparse]
            have hdens_le : (#(G.interedges R S) : ℝ) ≤ (ε / 2) * ((#R : ℝ) * (#S : ℝ)) := by
              rw [← G.card_mul_card_mul_edgeDensity_real R S]
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) #R) (Nat.cast_nonneg (α := ℝ) #S)]
            linarith
          · rw [ite_eq_left hsmallR]
            linarith
          · rw [ite_eq_left hsmallS]
            linarith
      have hsum_bd :
          ∑ R ∈ P.parts, ∑ S ∈ P.parts, (#(G.interedges R S \ G'.interedges R S) : ℝ) ≤
            (5 / 4) * ε * (Fintype.card V : ℝ) ^ 2 := by
        have hsum1 :
            ∑ R ∈ P.parts, ∑ S ∈ P.parts,
              (if (R, S) ∈ irregularPairs G (ε / 4) P then (#R : ℝ) * (#S : ℝ) else 0) ≤
              (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
          have hprod :
              ∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (R, S) ∈ irregularPairs G (ε / 4) P then (#R : ℝ) * (#S : ℝ) else 0) =
                ∑ p ∈ irregularPairs G (ε / 4) P, (#p.1 : ℝ) * (#p.2 : ℝ) := by
            rw [← sum_product', ← sum_filter]
            congr 1
            ext ⟨R, S⟩
            simp only [mem_filter, mem_product, mem_irregularPairs_iff]
            tauto
          rw [hprod]
          exact (isRegularPartition_iff G).mp hPreg
        have hsum2 :
            ∑ R ∈ P.parts, ∑ S ∈ P.parts,
              (if (G.edgeDensity R S : ℝ) < ε / 2 then (ε / 2) * ((#R : ℝ) * (#S : ℝ)) else 0) ≤
              (ε / 2) * (Fintype.card V : ℝ) ^ 2 := by
          calc ∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (G.edgeDensity R S : ℝ) < ε / 2 then
                  (ε / 2) * ((#R : ℝ) * (#S : ℝ)) else 0)
              ≤ ∑ R ∈ P.parts, ∑ S ∈ P.parts, (ε / 2) * ((#R : ℝ) * (#S : ℝ)) := by
                refine sum_le_sum fun R _ ↦ sum_le_sum fun S _ ↦ ?_
                split_ifs
                · exact le_rfl
                · positivity
            _ = (ε / 2) * ∑ R ∈ P.parts, ∑ S ∈ P.parts, (#R : ℝ) * (#S : ℝ) := by
                simp_rw [← mul_sum]
            _ = (ε / 2) * (Fintype.card V : ℝ) ^ 2 := by
                rw [sum_partition_eq P, card_univ]
        have hsum_small :
            (∑ R ∈ P.parts, if (#R : ℝ) < η then (#R : ℝ) else 0) ≤
              (ε / 4) * (Fintype.card V : ℝ) := by
          calc (∑ R ∈ P.parts, if (#R : ℝ) < η then (#R : ℝ) else 0)
              ≤ ∑ _R ∈ P.parts, η := by
                refine sum_le_sum fun R _ ↦ ?_
                split_ifs with hlt
                · exact hlt.le
                · positivity
            _ = (#P.parts : ℝ) * η := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (M₀ : ℝ) * η := mul_le_mul_of_nonneg_right hPcardM₀ (by positivity)
            _ = (ε / 4) * (Fintype.card V : ℝ) := by dsimp only [η]; field_simp
        have hsum_parts : (∑ S ∈ P.parts, (#S : ℝ)) = (Fintype.card V : ℝ) := by
          simpa [card_univ] using (Nat.cast_sum (R := ℝ) P.parts Finset.card).symm.trans
            (congrArg (Nat.cast (R := ℝ)) P.sum_card_parts)
        have hsum3 :
            ∑ R ∈ P.parts, ∑ S ∈ P.parts,
              (if (#R : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0) ≤
              (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
          have heq :
              ∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (#R : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0) =
                (∑ R ∈ P.parts, if (#R : ℝ) < η then (#R : ℝ) else 0) *
                  (∑ S ∈ P.parts, (#S : ℝ)) := by
            rw [sum_mul]
            refine sum_congr rfl fun R _ ↦ ?_
            split_ifs
            · rw [mul_sum]
            · simp
          rw [heq, hsum_parts, sq]
          calc (∑ R ∈ P.parts, if (#R : ℝ) < η then (#R : ℝ) else 0) * (Fintype.card V : ℝ)
              ≤ (ε / 4) * (Fintype.card V : ℝ) * (Fintype.card V : ℝ) :=
                mul_le_mul_of_nonneg_right hsum_small hn_pos.le
            _ = (ε / 4) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by ring
        have hsum4 :
            ∑ R ∈ P.parts, ∑ S ∈ P.parts,
              (if (#S : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0) ≤
              (ε / 4) * (Fintype.card V : ℝ) ^ 2 := by
          have heq :
              ∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (#S : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0) =
                (∑ R ∈ P.parts, (#R : ℝ)) *
                  (∑ S ∈ P.parts, if (#S : ℝ) < η then (#S : ℝ) else 0) := by
            rw [sum_mul]
            refine sum_congr rfl fun R _ ↦ ?_
            rw [mul_sum]
            refine sum_congr rfl fun S _ ↦ ?_
            split_ifs <;> ring
          rw [heq, hsum_parts, sq]
          calc (Fintype.card V : ℝ) * (∑ S ∈ P.parts, if (#S : ℝ) < η then (#S : ℝ) else 0)
              ≤ (Fintype.card V : ℝ) * ((ε / 4) * (Fintype.card V : ℝ)) :=
                mul_le_mul_of_nonneg_left hsum_small hn_pos.le
            _ = (ε / 4) * ((Fintype.card V : ℝ) * (Fintype.card V : ℝ)) := by ring
        have htot :
            ∑ R ∈ P.parts, ∑ S ∈ P.parts, (#(G.interedges R S \ G'.interedges R S) : ℝ) ≤
              (∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (R, S) ∈ irregularPairs G (ε / 4) P then (#R : ℝ) * (#S : ℝ) else 0)) +
              (∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (G.edgeDensity R S : ℝ) < ε / 2 then
                  (ε / 2) * ((#R : ℝ) * (#S : ℝ)) else 0)) +
              (∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (#R : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0)) +
              (∑ R ∈ P.parts, ∑ S ∈ P.parts,
                (if (#S : ℝ) < η then (#R : ℝ) * (#S : ℝ) else 0)) := by
          have h := sum_le_sum fun R hR ↦ sum_le_sum fun S hS ↦ hpair_bd R hR S hS
          simpa only [sum_add_distrib] using h
        linarith
      linarith
    -- Step 3 (Count): prove `G'.CliqueFree 3` by contradiction using `triangle_counting_lemma`.
    refine ⟨G', hG'le, inferInstance, ?_, hremoved_le⟩
    rw [cliqueFree_three_iff_not_isTriangle]
    intro x y z htri
    rw [isTriangle_iff] at htri
    obtain ⟨hxy, hyz, hxz⟩ := htri
    let R := P.part x
    let S := P.part y
    let T := P.part z
    have hR : R ∈ P.parts := P.part_mem.mpr (mem_univ x)
    have hS : S ∈ P.parts := P.part_mem.mpr (mem_univ y)
    have hT : T ∈ P.parts := P.part_mem.mpr (mem_univ z)
    have hRS_ne : G'.interedges R S ≠ ∅ :=
      Finset.Nonempty.ne_empty ⟨(x, y),
        (SimpleGraph.mk_mem_interedges_iff G').mpr
          ⟨P.mem_part (mem_univ x), P.mem_part (mem_univ y), hxy⟩⟩
    have hST_ne : G'.interedges S T ≠ ∅ :=
      Finset.Nonempty.ne_empty ⟨(y, z),
        (SimpleGraph.mk_mem_interedges_iff G').mpr
          ⟨P.mem_part (mem_univ y), P.mem_part (mem_univ z), hyz⟩⟩
    have hRT_ne : G'.interedges R T ≠ ∅ :=
      Finset.Nonempty.ne_empty ⟨(x, z),
        (SimpleGraph.mk_mem_interedges_iff G').mpr
          ⟨P.mem_part (mem_univ x), P.mem_part (mem_univ z), hxz⟩⟩
    have hregRS : IsRegularPair G' (ε / 4) R S := (isRegularGraph_iff G').mp hG'_reg R hR S hS
    have hregST : IsRegularPair G' (ε / 4) S T := (isRegularGraph_iff G').mp hG'_reg S hS T hT
    have hregRT : IsRegularPair G' (ε / 4) R T := (isRegularGraph_iff G').mp hG'_reg R hR T hT
    have hdRS : 2 * (ε / 4) ≤ (G'.edgeDensity R S : ℝ) := by
      have h :=
        ((isEdgeDense_iff G').mp ((isDenseGraph_iff G').mp hG'_dense R hR S hS)).resolve_left
          hRS_ne
      linarith
    have hdST : 2 * (ε / 4) ≤ (G'.edgeDensity S T : ℝ) := by
      have h :=
        ((isEdgeDense_iff G').mp ((isDenseGraph_iff G').mp hG'_dense S hS T hT)).resolve_left
          hST_ne
      linarith
    have hdRT : 2 * (ε / 4) ≤ (G'.edgeDensity R T : ℝ) := by
      have h :=
        ((isEdgeDense_iff G').mp ((isDenseGraph_iff G').mp hG'_dense R hR T hT)).resolve_left
          hRT_ne
      linarith
    have hdecRS :=
      ((isDecentPair_iff G').mp ((isDecentGraph_iff G').mp hG'_decent R hR S hS)).resolve_left
        hRS_ne
    have hdecST :=
      ((isDecentPair_iff G').mp ((isDecentGraph_iff G').mp hG'_decent S hS T hT)).resolve_left
        hST_ne
    have hcnt :=
      triangle_counting_lemma G' (show (0 : ℝ) < ε / 4 by positivity)
        hregRS hregST hregRT hdRS hdRT hdST
    have hconv := card_convert_triangle_rep G' R S T
    have hclique_mono : (#(G'.cliqueFinset 3) : ℝ) ≤ (#(G.cliqueFinset 3) : ℝ) := by
      have hsub : G'.cliqueFinset 3 ⊆ G.cliqueFinset 3 := fun s hs ↦
        mem_cliqueFinset_iff.mpr ((mem_cliqueFinset_iff.mp hs).mono hG'le)
      exact_mod_cast card_le_card hsub
    have h1 : 0 ≤ 1 - 2 * (ε / 4) := by linarith
    have hprod_lb :
        (1 - 2 * (ε / 4)) * (ε / 4) * (ε / 4) * (ε / 4) * η * η * η ≤
          (#(triangleTriples G' R S T) : ℝ) := by
      refine le_trans ?_ hcnt
      have hRS' : ε / 4 ≤ (G'.edgeDensity R S : ℝ) - ε / 4 := by linarith
      have hRT' : ε / 4 ≤ (G'.edgeDensity R T : ℝ) - ε / 4 := by linarith
      have hST' : ε / 4 ≤ (G'.edgeDensity S T : ℝ) - ε / 4 := by linarith
      have hη0 : 0 ≤ η := by positivity
      have hRS0 : 0 ≤ (G'.edgeDensity R S : ℝ) - ε / 4 := by linarith
      have hRT0 : 0 ≤ (G'.edgeDensity R T : ℝ) - ε / 4 := by linarith
      have hST0 : 0 ≤ (G'.edgeDensity S T : ℝ) - ε / 4 := by linarith
      gcongr
      · exact hdecRS.1
      · exact hdecRS.2
      · exact hdecST.2
    have h12 :
        (1 - 2 * (ε / 4)) * (ε / 4) * (ε / 4) * (ε / 4) * η * η * η =
          12 * (δ * (Fintype.card V : ℝ) ^ 3) := by
      dsimp only [δ, η]
      ring
    have hgt : δ * (Fintype.card V : ℝ) ^ 3 < (#(G.cliqueFinset 3) : ℝ) := by
      have hpos : 0 < δ * (Fintype.card V : ℝ) ^ 3 := by positivity
      linarith
    linarith

end Papers.arxiv_2207_07499
