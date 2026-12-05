module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, R. Prabha, Sandi Klavzar,
   "Generalization of edge general position problem", arXiv:2207.07357,
   https://arxiv.org/abs/2207.07357. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PartialCube.CutMethod
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2207_07357.Defs

import Papers.arxiv_2207_07357.PreliminaryBounds

/-!
# Edge $k$-General Position Sets in Partial Cubes and Hypercubes

This module formalizes Section 4 of `Generalization_of_edge_general_position_problem.tex`
(`arXiv:2207.07357`), establishing $\Theta$-class geodesic exclusion, the union of $k - 1$
$\Theta$-classes as an edge $k$-general position set in partial cubes, explicit $2^{d-1}$-path
edge geodesic partitions of hypercubes $Q_d$, and the exact edge $k$-general position number of
$Q_d$:

1. **Djoković–Winkler $\Theta$-class geodesic exclusion (`[HIK-2011, Lemma 11.1]`)**: in any
   partial cube `G`, no geodesic walk contains two distinct edges from the same $\Theta$-class.
2. **Union of $k - 1$ $\Theta$-classes**: for any partial cube `G`,
   the union of at most `k - 1` $\Theta$-classes of `G` is an edge `k`-general position set of `G`.
3. **Coordinate $\Theta$-classes and hypercube geodesic partition (`[MaPr21, Theorem 3.2]`)**:
   explicit identification of the `d` coordinate $\Theta$-classes of `hypercubeGraph d` (each of
   cardinality `2 ^ (d - 1)` and pairwise disjoint) and inductive construction of an explicit
   edge geodesic partition of `hypercubeGraph d` of cardinality `2 ^ (d - 1)` for all `1 ≤ d`,
   yielding `edgeGeodesicCoverNum (hypercubeGraph d) = 2 ^ (d - 1)` and
   `edgeGeodesicPartitionNum (hypercubeGraph d) = 2 ^ (d - 1)`.
4. **Hypercube main theorem**: for `3 ≤ k` and `k ≤ d + 1`,
   `edgeKGeneralPositionNum (hypercubeGraph d) k = (k - 1) * 2 ^ (d - 1) =`
   `(k - 1) * edgeGeodesicCoverNum (hypercubeGraph d) =`
   `(k - 1) * edgeGeodesicPartitionNum (hypercubeGraph d)`.

## Main declarations

* `Papers.arxiv_2207_07357.eq_of_mem_thetaClassEdgeSet_of_isGeodesic`
* `Papers.arxiv_2207_07357.isEdgeKGeneralPositionSet_biUnion_thetaClass`
* `Papers.arxiv_2207_07357.isEdgeKGeneralPositionSet_iUnion_thetaClass`
* `Papers.arxiv_2207_07357.coordThetaClass`
* `Papers.arxiv_2207_07357.mem_thetaClassEdgeSet_coordThetaClass_iff`
* `Papers.arxiv_2207_07357.coordThetaClass_injective`
* `Papers.arxiv_2207_07357.coordThetaClass_bijective`
* `Papers.arxiv_2207_07357.disjoint_thetaClassEdgeSet_coordThetaClass`
* `Papers.arxiv_2207_07357.ncard_thetaClassEdgeSet_coordThetaClass`
* `Papers.arxiv_2207_07357.diam_hypercubeGraph`
* `Papers.arxiv_2207_07357.exists_finset_isEdgeGeodesicPartition_hypercubeGraph`
* `Papers.arxiv_2207_07357.edgeGeodesicCoverNum_hypercubeGraph`
* `Papers.arxiv_2207_07357.edgeGeodesicPartitionNum_hypercubeGraph`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_hypercubeGraph`
* `Papers.arxiv_2207_07357.edgeKGeneralPositionNum_hypercubeGraph_chain`

## Source correspondence

Corresponds to Section 4 (`\label{sec:pc}`, `lem:k-1-classes`, `thm:hypecubes`) of
`Generalization_of_edge_general_position_problem.tex` (`arXiv:2207.07357`), with cited
background `[HIK-2011, Lemma 11.1]` and `[MaPr21, Theorem 3.2]`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_07357

open SimpleGraph PaperLib.SimpleGraph

/-! ### 1. $\Theta$-Class Geodesic Exclusion and Lemma `lem:k-1-classes` -/

section ThetaClassGeodesic

private def flipsAt {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : V → (Fin n → Bool)) (j : Fin n) : ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p' => (if f u j ≠ f w j then 1 else 0) + flipsAt f j p'

private lemma sum_flipsAt_eq_length {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    {u v : V} (p : G.Walk u v) :
    ∑ j : Fin n, flipsAt f j p = p.length := by
  induction p with
  | nil => simp [flipsAt]
  | @cons a b c hadj p' ih =>
    have hstep : ∑ j : Fin n, (if f a j ≠ f b j then 1 else 0) = 1 := by
      have hadj' : hammingDist (f a) (f b) = 1 :=
        hypercubeGraph_adj_iff_hammingDist_eq_one.mp (hf.adj_iff.mp hadj)
      simpa [hammingDist, Finset.card_filter] using hadj'
    simp only [flipsAt, Finset.sum_add_distrib, hstep, ih, Walk.length_cons]
    omega

private lemma ite_ne_le_flipsAt {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (f : V → (Fin n → Bool)) (j : Fin n) {u v : V} (p : G.Walk u v) :
    (if f u j ≠ f v j then 1 else 0) ≤ flipsAt f j p := by
  induction p with
  | nil => simp [flipsAt]
  | @cons a b c _ p' ih =>
    simp only [flipsAt]
    by_cases hac : f a j ≠ f c j
    · by_cases hab : f a j ≠ f b j
      · simp [hac, hab]
      · have hbc : f b j ≠ f c j := fun h ↦ hac ((not_not.mp hab).trans h)
        have ih' : 1 ≤ flipsAt f j p' := by simpa [hbc] using ih
        have h1 : (if f a j ≠ f c j then 1 else 0) = 1 := by simp [hac]
        have h2 : (if f a j ≠ f b j then 1 else 0) = 0 := by simp [hab]
        omega
    · simp [hac]

private lemma one_le_flipsAt_of_mem_thetaClassEdgeSet {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    (F : ThetaClass G) {e : Sym2 V} (he : e ∈ thetaClassEdgeSet G F)
    {u v : V} (p : G.Walk u v) (hp : e ∈ p.edges) :
    1 ≤ flipsAt f (hf.thetaClassCoord F) p := by
  induction p with
  | nil => simp at hp
  | @cons a b c _ p' ih =>
    rw [Walk.edges_cons, List.mem_cons] at hp
    simp only [flipsAt]
    rcases hp with rfl | hp'
    · have hne : f a (hf.thetaClassCoord F) ≠ f b (hf.thetaClassCoord F) :=
        ((hf.mem_thetaClassEdgeSet_iff F).mp he).2
      simp [hne]
    · have := ih hp'
      omega

private lemma two_le_flipsAt_of_mem_thetaClassEdgeSet {V : Type*} {G : SimpleGraph V} {n : ℕ}
    {f : V → (Fin n → Bool)} (hf : IsIsometricEmbedding G (hypercubeGraph n) f)
    (F : ThetaClass G) {e₁ e₂ : Sym2 V} (hne : e₁ ≠ e₂)
    (he₁ : e₁ ∈ thetaClassEdgeSet G F) (he₂ : e₂ ∈ thetaClassEdgeSet G F)
    {u v : V} (p : G.Walk u v) (hp₁ : e₁ ∈ p.edges) (hp₂ : e₂ ∈ p.edges) :
    2 ≤ flipsAt f (hf.thetaClassCoord F) p := by
  induction p with
  | nil => simp at hp₁
  | @cons a b c _ p' ih =>
    rw [Walk.edges_cons, List.mem_cons] at hp₁ hp₂
    simp only [flipsAt]
    rcases hp₁ with rfl | hp₁' <;> rcases hp₂ with rfl | hp₂'
    · exact (hne rfl).elim
    · have hdiff : f a (hf.thetaClassCoord F) ≠ f b (hf.thetaClassCoord F) :=
        ((hf.mem_thetaClassEdgeSet_iff F).mp he₁).2
      have htail := one_le_flipsAt_of_mem_thetaClassEdgeSet hf F he₂ p' hp₂'
      simp [hdiff]
      omega
    · have hdiff : f a (hf.thetaClassCoord F) ≠ f b (hf.thetaClassCoord F) :=
        ((hf.mem_thetaClassEdgeSet_iff F).mp he₂).2
      have htail := one_le_flipsAt_of_mem_thetaClassEdgeSet hf F he₁ p' hp₁'
      simp [hdiff]
      omega
    · have htail := ih hp₁' hp₂'
      omega

/-- **Djoković–Winkler $\Theta$-class geodesic exclusion (`[HIK-2011, Lemma 11.1]`)**: in any
partial cube `G`, no geodesic walk contains two distinct edges belonging to the same $\Theta$-class
`F : G.ThetaClass`. -/
theorem eq_of_mem_thetaClassEdgeSet_of_isGeodesic {V : Type*} {G : SimpleGraph V}
    (hG : IsPartialCube G) (F : ThetaClass G) {u v : V} {p : G.Walk u v}
    (hp : p.IsGeodesic) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ thetaClassEdgeSet G F) (he₂ : e₂ ∈ thetaClassEdgeSet G F)
    (hp₁ : e₁ ∈ p.edges) (hp₂ : e₂ ∈ p.edges) :
    e₁ = e₂ := by
  by_contra hne
  obtain ⟨n, f, hf⟩ := hG
  have hsum_eq : ∑ j : Fin n, (if f u j ≠ f v j then 1 else 0) =
      ∑ j : Fin n, flipsAt f j p := by
    have hhd : ∑ j : Fin n, (if f u j ≠ f v j then 1 else 0) = hammingDist (f u) (f v) := by
      simp [hammingDist, Finset.card_filter]
    rw [hhd, ← dist_hypercubeGraph, ← hf.dist_eq, ← Walk.isGeodesic_iff.mp hp,
      sum_flipsAt_eq_length hf p]
  have hle : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (if f u j ≠ f v j then 1 else 0) ≤ flipsAt f j p :=
    fun j _ ↦ ite_ne_le_flipsAt f j p
  have hj := (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq
    (hf.thetaClassCoord F) (Finset.mem_univ _)
  have h2 := two_le_flipsAt_of_mem_thetaClassEdgeSet hf F hne he₁ he₂ p hp₁ hp₂
  split_ifs at hj <;> omega

/-- **Lemma (`lem:k-1-classes`, `Finset` form)**: in any partial cube `G`, the union of a finite
family `C` of at most `k - 1` $\Theta$-classes is an edge `k`-general position set of `G`. -/
theorem isEdgeKGeneralPositionSet_biUnion_thetaClass {V : Type*} {G : SimpleGraph V}
    (hG : IsPartialCube G) (k : ℕ) {C : Finset (ThetaClass G)} (hC : C.card ≤ k - 1) :
    IsEdgeKGeneralPositionSet G k (⋃ F ∈ C, thetaClassEdgeSet G F) := by
  classical
  rw [isEdgeKGeneralPositionSet_iff]
  have hsub : (⋃ F ∈ C, thetaClassEdgeSet G F) ⊆ G.edgeSet :=
    Set.iUnion₂_subset fun F _ ↦ thetaClassEdgeSet_subset_edgeSet G F
  refine ⟨hsub, fun u v p hp T hT hTp ↦ ?_⟩
  let g : {e // e ∈ T} → ThetaClass G := fun x ↦ ⟦⟨x.1, hsub (hT x.2)⟩⟧
  have hmap : ∀ x ∈ T.attach, g x ∈ C := by
    intro x _
    have hxmem : x.1 ∈ ⋃ F ∈ C, thetaClassEdgeSet G F := hT x.2
    rw [Set.mem_iUnion₂] at hxmem
    obtain ⟨F, hFC, hxF⟩ := hxmem
    rw [thetaClassEdgeSet_def] at hxF
    obtain ⟨_, hEq⟩ := hxF
    simpa [g, hEq] using hFC
  have hinj : Set.InjOn g (T.attach : Set {e // e ∈ T}) := by
    intro x _ y _ hxy
    let F : ThetaClass G := g x
    have hxF : x.1 ∈ thetaClassEdgeSet G F := by
      rw [thetaClassEdgeSet_def]
      exact ⟨hsub (hT x.2), rfl⟩
    have hyF : y.1 ∈ thetaClassEdgeSet G F := by
      rw [thetaClassEdgeSet_def]
      exact ⟨hsub (hT y.2), hxy.symm⟩
    exact Subtype.ext (eq_of_mem_thetaClassEdgeSet_of_isGeodesic hG F hp hxF hyF
      (hTp x.1 x.2) (hTp y.1 y.2))
  calc
    T.card = T.attach.card := Finset.card_attach.symm
    _ ≤ C.card := Finset.card_le_card_of_injOn g hmap hinj
    _ ≤ k - 1 := hC

/-- **Lemma (`lem:k-1-classes`, indexed form)**: in any partial cube `G`, for any `k : ℕ` (in
particular `3 ≤ k`) and `F : Fin (k - 1) → G.ThetaClass`, `⋃ i, G.thetaClassEdgeSet (F i)` is an
edge `k`-general position set of `G`. -/
theorem isEdgeKGeneralPositionSet_iUnion_thetaClass {V : Type*} {G : SimpleGraph V}
    (hG : IsPartialCube G) (k : ℕ) (F : Fin (k - 1) → ThetaClass G) :
    IsEdgeKGeneralPositionSet G k (⋃ i : Fin (k - 1), thetaClassEdgeSet G (F i)) := by
  classical
  let C : Finset (ThetaClass G) := Finset.univ.image F
  have hC : C.card ≤ k - 1 := by
    calc
      C.card ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
      _ = k - 1 := Finset.card_fin (k - 1)
  have heq : (⋃ i : Fin (k - 1), thetaClassEdgeSet G (F i)) =
      ⋃ F' ∈ C, thetaClassEdgeSet G F' := by
    ext e
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, C]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨F i, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  rw [heq]
  exact isEdgeKGeneralPositionSet_biUnion_thetaClass hG k hC

end ThetaClassGeodesic

/-! ### 2. Coordinate $\Theta$-Classes of `hypercubeGraph d` -/

section HypercubeThetaClasses

/-- The `i`-th coordinate $\Theta$-class of `hypercubeGraph d`, represented by the edge flipping
coordinate `i` from `fun _ ↦ false`. -/
def coordThetaClass (d : ℕ) (i : Fin d) : ThetaClass (hypercubeGraph d) :=
  ⟦⟨s(fun _ ↦ false, Function.update (fun _ ↦ false) i true),
    (hypercubeGraph d).mem_edgeSet.mpr (adj_hypercubeGraph_update _ i (by decide))⟩⟧

theorem coordThetaClass_def (d : ℕ) (i : Fin d) :
    coordThetaClass d i =
      ⟦⟨s(fun _ ↦ false, Function.update (fun _ ↦ false) i true),
        (hypercubeGraph d).mem_edgeSet.mpr (adj_hypercubeGraph_update _ i (by decide))⟩⟧ := by
  rfl

private lemma thetaClassCoord_id_coordThetaClass (d : ℕ) (i : Fin d) :
    (isIsometricEmbedding_id (hypercubeGraph d)).thetaClassCoord (coordThetaClass d i) = i := by
  rw [coordThetaClass_def, IsIsometricEmbedding.thetaClassCoord_mk,
    IsIsometricEmbedding.hypercubeEdgeCoord_eq_iff]
  simp

/-- Membership in the `i`-th coordinate $\Theta$-class of `hypercubeGraph d`: an edge `s(u, v)`
belongs to `(hypercubeGraph d).thetaClassEdgeSet (coordThetaClass d i)` if and only if `u` and `v`
are adjacent and differ at coordinate `i`. -/
theorem mem_thetaClassEdgeSet_coordThetaClass_iff {d : ℕ} {i : Fin d} {u v : Fin d → Bool} :
    s(u, v) ∈ thetaClassEdgeSet (hypercubeGraph d) (coordThetaClass d i) ↔
      (hypercubeGraph d).Adj u v ∧ u i ≠ v i := by
  rw [(isIsometricEmbedding_id (hypercubeGraph d)).mem_thetaClassEdgeSet_iff,
    thetaClassCoord_id_coordThetaClass]
  rfl

/-- Distinct coordinates define distinct $\Theta$-classes in `hypercubeGraph d`. -/
theorem coordThetaClass_injective (d : ℕ) : Function.Injective (coordThetaClass d) := by
  intro i j hij
  have := congrArg (isIsometricEmbedding_id (hypercubeGraph d)).thetaClassCoord hij
  simpa [thetaClassCoord_id_coordThetaClass] using this

/-- Every $\Theta$-class of `hypercubeGraph d` is a coordinate $\Theta$-class. -/
theorem coordThetaClass_surjective (d : ℕ) : Function.Surjective (coordThetaClass d) := by
  intro F
  let hf := isIsometricEmbedding_id (hypercubeGraph d)
  refine ⟨hf.thetaClassCoord F, hf.thetaClassCoord_injective ?_⟩
  rw [thetaClassCoord_id_coordThetaClass]

/-- `coordThetaClass d : Fin d → (hypercubeGraph d).ThetaClass` is a bijection. -/
theorem coordThetaClass_bijective (d : ℕ) : Function.Bijective (coordThetaClass d) :=
  ⟨coordThetaClass_injective d, coordThetaClass_surjective d⟩

/-- Distinct coordinate $\Theta$-classes of `hypercubeGraph d` have disjoint edge sets. -/
theorem disjoint_thetaClassEdgeSet_coordThetaClass {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    Disjoint (thetaClassEdgeSet (hypercubeGraph d) (coordThetaClass d i))
      (thetaClassEdgeSet (hypercubeGraph d) (coordThetaClass d j)) := by
  rw [Set.disjoint_left]
  intro e hei hej
  induction e using Sym2.ind with | _ u v =>
  rw [mem_thetaClassEdgeSet_coordThetaClass_iff] at hei hej
  obtain ⟨k, _, huniq⟩ := hypercubeGraph_adj_iff_existsUnique.mp hei.1
  exact hij ((huniq i hei.2).trans (huniq j hej.2).symm)

/-- Each coordinate $\Theta$-class of `hypercubeGraph d` contains exactly `2 ^ (d - 1)` edges. -/
theorem ncard_thetaClassEdgeSet_coordThetaClass {d : ℕ} (i : Fin d) :
    (thetaClassEdgeSet (hypercubeGraph d) (coordThetaClass d i)).ncard = 2 ^ (d - 1) := by
  classical
  let S := thetaClassEdgeSet (hypercubeGraph d) (coordThetaClass d i)
  let Sf : Finset (Sym2 (Fin d → Bool)) := S.toFinite.toFinset
  let Af : Finset (Fin d → Bool) := Finset.univ.filter fun u ↦ u i = false
  let Bf : Finset (Fin d → Bool) := Finset.univ.filter fun u ↦ u i = true
  have hbij : Sf.card = Af.card := by
    symm
    refine Finset.card_bij (fun u _ ↦ s(u, Function.update u i true)) ?_ ?_ ?_
    · intro u hu
      have hui : u i = false := (Finset.mem_filter.mp hu).2
      rw [Set.Finite.mem_toFinset]
      refine mem_thetaClassEdgeSet_coordThetaClass_iff.mpr
        ⟨adj_hypercubeGraph_update u i (by simp [hui]), ?_⟩
      simp [hui]
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ i = false := (Finset.mem_filter.mp hu₁).2
      have h2 : u₂ i = false := (Finset.mem_filter.mp hu₂).2
      rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨huv, _⟩
      · exact huv
      · have hi := congrFun huv i
        simp [h1] at hi
    · intro e he
      rw [Set.Finite.mem_toFinset] at he
      induction e using Sym2.ind with | _ u v =>
      obtain ⟨hadj, hne⟩ := mem_thetaClassEdgeSet_coordThetaClass_iff.mp he
      obtain ⟨j, hv⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj
      have hji : j = i := by
        by_contra hne'
        exact hne (by simp [hv, Function.update_of_ne (Ne.symm hne')])
      rw [hji] at hv
      cases hui : u i
      · refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hui⟩, ?_⟩
        simp [hv, hui]
      · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [hv, hui]⟩, ?_⟩
        have hupd : Function.update v i true = u := by
          funext k
          by_cases hk : k = i
          · subst hk; simp [hui]
          · simp [hv, hk]
        rw [hupd, Sym2.eq_swap]
  have hAB : Af.card = Bf.card := by
    refine Finset.card_bij (fun u _ ↦ Function.update u i true) ?_ ?_ ?_
    · intro u _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    · intro u₁ hu₁ u₂ hu₂ heq
      have h1 : u₁ i = false := (Finset.mem_filter.mp hu₁).2
      have h2 : u₂ i = false := (Finset.mem_filter.mp hu₂).2
      funext k
      by_cases hk : k = i
      · subst hk; exact h1.trans h2.symm
      · simpa [hk] using congrFun heq k
    · intro v hv
      have hvi : v i = true := (Finset.mem_filter.mp hv).2
      refine ⟨Function.update v i false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, ?_⟩
      funext k
      by_cases hk : k = i
      · subst hk; simp [hvi]
      · simp [hk]
  have hsum : Af.card + Bf.card = 2 ^ d := by
    have hunion : Af ∪ Bf = Finset.univ := by
      ext u
      simp only [Af, Bf, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases u i <;> simp
    have hdisj : Disjoint Af Bf := by
      rw [Finset.disjoint_left]
      intro u huA huB
      have h1 := (Finset.mem_filter.mp huA).2
      have h2 := (Finset.mem_filter.mp huB).2
      exact Bool.false_ne_true (h1.symm.trans h2)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hd : 1 ≤ d := Nat.succ_le_of_lt i.pos
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  rw [Set.ncard_eq_toFinset_card S S.toFinite]
  change Sf.card = 2 ^ (d - 1)
  omega

end HypercubeThetaClasses

/-! ### 3. Explicit Edge Geodesic Partition of `hypercubeGraph d` (`[MaPr21, Theorem 3.2]`) -/

section HypercubePartition

private lemma walk_map_edges {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G →g H) {u v : V} (w : G.Walk u v) :
    (w.map φ).edges = w.edges.map (Sym2.map φ) := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [Walk.edges_cons, ih]

private lemma mem_edges_map_iso_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {u v : V} (w : G.Walk u v) (e : Sym2 W) :
    e ∈ (w.map φ.toHom).edges ↔ Sym2.map φ.symm e ∈ w.edges := by
  rw [walk_map_edges, List.mem_map]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    induction e₀ using Sym2.ind with | _ a b =>
    simpa using he₀
  · intro he
    refine ⟨Sym2.map φ.symm e, he, ?_⟩
    induction e using Sym2.ind with | _ a b =>
    simp

private lemma edges_boxProdLeft {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    (b : β) {a₁ a₂ : α} (w : G.Walk a₁ a₂) :
    (w.boxProdLeft H b).edges = w.edges.map (Sym2.map fun a ↦ (a, b)) :=
  walk_map_edges (G.boxProdLeft H b).toHom w

private lemma mem_edges_boxProdLeft_iff {α β : Type*} {G : SimpleGraph α} {H : SimpleGraph β}
    {b : β} {a₁ a₂ : α} (w : G.Walk a₁ a₂) (e : Sym2 (α × β)) :
    e ∈ (w.boxProdLeft H b).edges ↔
      ∃ e₀ ∈ w.edges, e = Sym2.map (fun a ↦ (a, b)) e₀ := by
  rw [edges_boxProdLeft, List.mem_map]
  exact ⟨fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, h1, h2.symm⟩, fun ⟨e₀, h1, h2⟩ ↦ ⟨e₀, h1, h2.symm⟩⟩

private lemma pair_mem_edges_boxProdLeft_horiz {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} {b y : β} {u v a₁ a₂ : α} (w : G.Walk a₁ a₂) :
    s((u, y), (v, y)) ∈ (w.boxProdLeft H b).edges ↔ y = b ∧ s(u, v) ∈ w.edges := by
  rw [mem_edges_boxProdLeft_iff]
  constructor
  · rintro ⟨e₀, he₀, heq⟩
    induction e₀ using Sym2.ind with | _ x₁ x₂ =>
    change s((u, y), (v, y)) = s((x₁, b), (x₂, b)) at heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hyb : y = b := congrArg Prod.snd h1
      have hux : u = x₁ := congrArg Prod.fst h1
      have hvx : v = x₂ := congrArg Prod.fst h2
      subst hux hvx
      exact ⟨hyb, he₀⟩
    · have hyb : y = b := congrArg Prod.snd h1
      have hux : u = x₂ := congrArg Prod.fst h1
      have hvx : v = x₁ := congrArg Prod.fst h2
      subst hux hvx
      exact ⟨hyb, by simpa [Sym2.eq_swap] using he₀⟩
  · rintro ⟨rfl, huv⟩
    exact ⟨s(u, v), huv, rfl⟩

private lemma pair_not_mem_edges_boxProdLeft_vert {α β : Type*} {G : SimpleGraph α}
    {H : SimpleGraph β} {b y₁ y₂ : β} (hne : y₁ ≠ y₂) {u a₁ a₂ : α} (w : G.Walk a₁ a₂) :
    s((u, y₁), (u, y₂)) ∉ (w.boxProdLeft H b).edges := by
  intro h
  rw [mem_edges_boxProdLeft_iff] at h
  obtain ⟨e₀, _, heq⟩ := h
  induction e₀ using Sym2.ind with | _ x₁ x₂ =>
  change s((u, y₁), (u, y₂)) = s((x₁, b), (x₂, b)) at heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact hne ((congrArg Prod.snd h1).trans (congrArg Prod.snd h2).symm)

private lemma exists_finset_isEdgeGeodesicPartition_map_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {P : Finset (Σ u v : V, G.Walk u v)} (hP : IsEdgeGeodesicPartition G (P : Set _)) :
    ∃ Q : Finset (Σ x y : W, H.Walk x y),
      Q.card ≤ P.card ∧ IsEdgeGeodesicPartition H (Q : Set _) := by
  classical
  let f : (Σ u v : V, G.Walk u v) → (Σ x y : W, H.Walk x y) :=
    fun p ↦ ⟨φ p.1, φ p.2.1, p.2.2.map φ.toHom⟩
  let Q := P.image f
  refine ⟨Q, Finset.card_image_le, ?_⟩
  rw [isEdgeGeodesicPartition_iff] at hP ⊢
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact (hP.1 p hp).map_iso φ
  · intro e he
    have he' : Sym2.map φ.symm e ∈ G.edgeSet := φ.symm.map_mem_edgeSet_iff.mpr he
    obtain ⟨p, ⟨hpP, hpe⟩, huniq⟩ := hP.2 _ he'
    refine ⟨f p, ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem f hpP), ?_⟩, ?_⟩
    · exact (mem_edges_map_iso_iff φ p.2.2 e).mpr hpe
    · rintro q ⟨hqQ, hqe⟩
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqQ)
      have hp'e : Sym2.map φ.symm e ∈ p'.2.2.edges := (mem_edges_map_iso_iff φ p'.2.2 e).mp hqe
      exact congrArg f (huniq p' ⟨hp', hp'e⟩)

private structure OddPartition (d : ℕ) where
  ι : Type
  fintype : Fintype ι
  card_ι : Fintype.card ι = 2 ^ (d - 1)
  startV : ι → (Fin d → Bool)
  endV : ι → (Fin d → Bool)
  walk : ∀ i : ι, (hypercubeGraph d).Walk (startV i) (endV i)
  isGeodesic : ∀ i : ι, (walk i).IsGeodesic
  partition : ∀ e ∈ (hypercubeGraph d).edgeSet, ∃! i : ι, e ∈ (walk i).edges
  endptEquiv : ι × Bool ≃ (Fin d → Bool)
  endpt_false : ∀ i : ι, endptEquiv (i, false) = startV i
  endpt_true : ∀ i : ι, endptEquiv (i, true) = endV i

private lemma oddPartition_endpt_ne {d : ℕ} (P : OddPartition d) (i j : P.ι) :
    P.startV i ≠ P.endV j := by
  intro h
  rw [← P.endpt_false i, ← P.endpt_true j] at h
  have := P.endptEquiv.injective h
  simp at this

private lemma oddPartition_startV_inj {d : ℕ} (P : OddPartition d) :
    Function.Injective P.startV := by
  intro i j h
  rw [← P.endpt_false i, ← P.endpt_false j] at h
  exact congrArg Prod.fst (P.endptEquiv.injective h)

private lemma oddPartition_endV_inj {d : ℕ} (P : OddPartition d) :
    Function.Injective P.endV := by
  intro i j h
  rw [← P.endpt_true i, ← P.endpt_true j] at h
  exact congrArg Prod.fst (P.endptEquiv.injective h)

private lemma hypercube1_adj_false_true :
    (hypercubeGraph 1).Adj (fun _ ↦ false) (fun _ ↦ true) := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
  decide

private def oddPartitionOne : OddPartition 1 where
  ι := Fin 1
  fintype := inferInstance
  card_ι := by simp
  startV _ _ := false
  endV _ _ := true
  walk _ := Walk.cons hypercube1_adj_false_true Walk.nil
  isGeodesic _ := Walk.isGeodesic_cons_nil hypercube1_adj_false_true
  partition e he := by
    refine ⟨0, ?_, fun j _ ↦ Subsingleton.elim j 0⟩
    induction e using Sym2.ind with | _ u v =>
    have hadj : (hypercubeGraph 1).Adj u v := (hypercubeGraph 1).mem_edgeSet.mp he
    obtain ⟨k, hne, _⟩ := hadj
    have hk0 : k = 0 := Subsingleton.elim k 0
    subst hk0
    have h1 : ∀ x : Fin 1 → Bool, (x 0 = false → x = fun _ ↦ false) ∧
        (x 0 = true → x = fun _ ↦ true) := fun x ↦
      ⟨fun hx ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hx],
        fun hx ↦ funext fun i ↦ by rw [Subsingleton.elim i 0, hx]⟩
    change s(u, v) ∈ (Walk.cons hypercube1_adj_false_true Walk.nil).edges
    rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
    cases hu : u 0 <;> cases hv : v 0
    · exact (hne (hu.trans hv.symm)).elim
    · rw [(h1 u).1 hu, (h1 v).2 hv]
    · rw [(h1 u).2 hu, (h1 v).1 hv, Sym2.eq_swap]
    · exact (hne (hu.trans hv.symm)).elim
  endptEquiv :=
    { toFun := fun p _ ↦ p.2
      invFun := fun x ↦ (0, x 0)
      left_inv := fun ⟨i, b⟩ ↦ by rw [Subsingleton.elim i 0]
      right_inv := fun x ↦ funext fun i ↦ by rw [Subsingleton.elim i 0] }
  endpt_false _ := rfl
  endpt_true _ := rfl

private def q2Cycle : Fin 4 → (Fin 2 → Bool)
  | 0 => fun _ ↦ false
  | 1 => fun j ↦ decide (j = 0)
  | 2 => fun _ ↦ true
  | 3 => fun j ↦ decide (j = 1)

private def q2CycleEquiv : Fin 4 ≃ (Fin 2 → Bool) where
  toFun := q2Cycle
  invFun y := if y 1 then (if y 0 then 2 else 3) else (if y 0 then 1 else 0)
  left_inv k := by
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · rfl
    · rfl
    · rfl
    · rfl
    · omega
  right_inv y := by
    funext j
    rcases j with ⟨_ | _ | j, hj⟩
    · cases h0 : y 0 <;> cases h1 : y 1 <;> simp [h0, h1, q2Cycle]
    · cases h0 : y 0 <;> cases h1 : y 1 <;> simp [h0, h1, q2Cycle]
    · omega

private lemma adj_q2Cycle (k : Fin 4) :
    (hypercubeGraph 2).Adj (q2Cycle k) (q2Cycle (k + 1)) := by
  revert k
  decide

private lemma dist_q2Cycle_sub_one_add_one (k : Fin 4) :
    (hypercubeGraph 2).dist (q2Cycle (k - 1)) (q2Cycle (k + 1)) = 2 := by
  rw [dist_hypercubeGraph]
  revert k
  decide

private lemma q2Cycle_edge_existsUnique (y₁ y₂ : Fin 2 → Bool)
    (hadj : (hypercubeGraph 2).Adj y₁ y₂) :
    ∃! k : Fin 4, s(y₁, y₂) = s(q2Cycle k, q2Cycle (k + 1)) := by
  classical
  have hall : ∀ a b : Fin 2 → Bool, (hypercubeGraph 2).Adj a b →
      ∃ k : Fin 4, s(a, b) = s(q2Cycle k, q2Cycle (k + 1)) := by
    decide
  have hunq : ∀ k₁ k₂ : Fin 4,
      s(q2Cycle k₁, q2Cycle (k₁ + 1)) = s(q2Cycle k₂, q2Cycle (k₂ + 1)) → k₁ = k₂ := by
    decide
  obtain ⟨k, hk⟩ := hall y₁ y₂ hadj
  exact ⟨k, hk, fun k' hk' ↦ hunq k' k (hk'.symm.trans hk)⟩

private def boxProdTwoWalk {d : ℕ} (P : OddPartition d) (ir : P.ι × Fin 4) :
    (hypercubeGraph d □ hypercubeGraph 2).Walk
      (P.startV ir.1, q2Cycle (ir.2 - 1)) (P.endV ir.1, q2Cycle (ir.2 + 1)) :=
  have h1 : (hypercubeGraph d □ hypercubeGraph 2).Adj
      (P.startV ir.1, q2Cycle (ir.2 - 1)) (P.startV ir.1, q2Cycle ir.2) :=
    boxProd_adj_right.mpr (by simpa [sub_add_cancel] using adj_q2Cycle (ir.2 - 1))
  have h2 : (hypercubeGraph d □ hypercubeGraph 2).Adj
      (P.endV ir.1, q2Cycle ir.2) (P.endV ir.1, q2Cycle (ir.2 + 1)) :=
    boxProd_adj_right.mpr (adj_q2Cycle ir.2)
  Walk.cons h1 (((P.walk ir.1).boxProdLeft (hypercubeGraph 2) (q2Cycle ir.2)).concat h2)

private lemma boxProdTwoWalk_isGeodesic {d : ℕ} (P : OddPartition d) (ir : P.ι × Fin 4) :
    (boxProdTwoWalk P ir).IsGeodesic := by
  rw [Walk.isGeodesic_iff]
  have hlen : (boxProdTwoWalk P ir).length = (P.walk ir.1).length + 2 := by
    rw [boxProdTwoWalk, Walk.length_cons, Walk.length_concat]
    have hm : ((P.walk ir.1).boxProdLeft (hypercubeGraph 2) (q2Cycle ir.2)).length =
        (P.walk ir.1).length := (P.walk ir.1).length_map _
    omega
  rw [hlen, Connected.dist_boxProd (connected_hypercubeGraph d) (connected_hypercubeGraph 2),
    Walk.isGeodesic_iff.mp (P.isGeodesic ir.1), dist_q2Cycle_sub_one_add_one ir.2]

private lemma mem_edges_boxProdTwoWalk_iff {d : ℕ} (P : OddPartition d) (ir : P.ι × Fin 4)
    (e : Sym2 ((Fin d → Bool) × (Fin 2 → Bool))) :
    e ∈ (boxProdTwoWalk P ir).edges ↔
      e = s((P.startV ir.1, q2Cycle (ir.2 - 1)), (P.startV ir.1, q2Cycle ir.2)) ∨
        e ∈ ((P.walk ir.1).boxProdLeft (hypercubeGraph 2) (q2Cycle ir.2)).edges ∨
        e = s((P.endV ir.1, q2Cycle ir.2), (P.endV ir.1, q2Cycle (ir.2 + 1))) := by
  simp only [boxProdTwoWalk, Walk.edges_cons, List.mem_cons, Walk.edges_concat,
    List.concat_eq_append, List.mem_append]
  tauto

private lemma boxProdTwoWalk_partition {d : ℕ} (P : OddPartition d)
    (e : Sym2 ((Fin d → Bool) × (Fin 2 → Bool)))
    (he : e ∈ (hypercubeGraph d □ hypercubeGraph 2).edgeSet) :
    ∃! ir : P.ι × Fin 4, e ∈ (boxProdTwoWalk P ir).edges := by
  induction e using Sym2.ind with | _ x y =>
  rcases x with ⟨u, y₁⟩; rcases y with ⟨v, y₂⟩
  rcases (hypercubeGraph d □ hypercubeGraph 2).mem_edgeSet.mp he with ⟨hadjG, hy⟩ | ⟨hadjH, hx⟩
  · dsimp only at hy
    subst hy
    have huv : u ≠ v := hadjG.ne
    obtain ⟨i₀, hi₀, hi₀_unq⟩ := P.partition s(u, v) ((hypercubeGraph d).mem_edgeSet.mpr hadjG)
    let r₀ : Fin 4 := q2CycleEquiv.symm y₁
    have hr₀ : q2Cycle r₀ = y₁ := q2CycleEquiv.apply_symm_apply y₁
    have hmem : ∀ ir : P.ι × Fin 4,
        s((u, y₁), (v, y₁)) ∈ (boxProdTwoWalk P ir).edges ↔ ir = (i₀, r₀) := by
      intro ⟨i, r⟩
      rw [mem_edges_boxProdTwoWalk_iff]
      have hne1 : s((u, y₁), (v, y₁)) ≠
          s((P.startV i, q2Cycle (r - 1)), (P.startV i, q2Cycle r)) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact huv ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      have hne2 : s((u, y₁), (v, y₁)) ≠
          s((P.endV i, q2Cycle r), (P.endV i, q2Cycle (r + 1))) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact huv ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
      simp only [hne1, hne2, false_or, or_false, pair_mem_edges_boxProdLeft_horiz]
      constructor
      · rintro ⟨hyq, hmemp⟩
        have hr : r = r₀ := q2CycleEquiv.injective (hyq.symm.trans hr₀.symm)
        have hi : i = i₀ := hi₀_unq i hmemp
        exact Prod.ext hi hr
      · rintro heq
        have hi : i = i₀ := congrArg Prod.fst heq
        have hr : r = r₀ := congrArg Prod.snd heq
        rw [hi, hr]
        exact ⟨hr₀.symm, hi₀⟩
    exact ⟨(i₀, r₀), (hmem (i₀, r₀)).mpr rfl, fun ir hir ↦ (hmem ir).mp hir⟩
  · dsimp only at hx
    subst hx
    have hyne : y₁ ≠ y₂ := hadjH.ne
    obtain ⟨k₀, hk₀, hk₀_unq⟩ := q2Cycle_edge_existsUnique y₁ y₂ hadjH
    have hex_endpt : (∃! i₀, u = P.startV i₀) ∧ (∀ i, u ≠ P.endV i) ∨
        (∃! i₀, u = P.endV i₀) ∧ (∀ i, u ≠ P.startV i) := by
      obtain ⟨⟨i₀, b⟩, hb⟩ := P.endptEquiv.surjective u
      cases b
      · left
        have hstart : u = P.startV i₀ := by simpa [P.endpt_false] using hb.symm
        exact ⟨⟨i₀, hstart, fun i hi ↦ oddPartition_startV_inj P (hi.symm.trans hstart)⟩,
          fun i hi ↦ oddPartition_endpt_ne P i₀ i (hstart.symm.trans hi)⟩
      · right
        have hend : u = P.endV i₀ := by simpa [P.endpt_true] using hb.symm
        exact ⟨⟨i₀, hend, fun i hi ↦ oddPartition_endV_inj P (hi.symm.trans hend)⟩,
          fun i hi ↦ oddPartition_endpt_ne P i i₀ (hi.symm.trans hend)⟩
    have hvert_left : ∀ i r,
        s((u, y₁), (u, y₂)) = s((P.startV i, q2Cycle (r - 1)), (P.startV i, q2Cycle r)) ↔
          u = P.startV i ∧ r - 1 = k₀ := by
      intro i r
      constructor
      · intro heq
        have hu : u = P.startV i := by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Prod.fst h1
        have hpair : s(y₁, y₂) = s(q2Cycle (r - 1), q2Cycle r) := by
          have := congrArg (Sym2.map Prod.snd) heq
          simpa using this
        have hpair' : s(y₁, y₂) = s(q2Cycle (r - 1), q2Cycle ((r - 1) + 1)) := by
          simpa [sub_add_cancel] using hpair
        exact ⟨hu, hk₀_unq (r - 1) hpair'⟩
      · rintro ⟨rfl, hr⟩
        have hr' : r = k₀ + 1 := eq_add_of_sub_eq hr
        subst hr'
        have hkpair : s(y₁, y₂) = s(q2Cycle k₀, q2Cycle (k₀ + 1)) := hk₀
        have hkpair' : s(y₁, y₂) = s(q2Cycle (k₀ + 1 - 1), q2Cycle (k₀ + 1)) := by
          simpa using hkpair
        rcases Sym2.eq_iff.mp hkpair' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
    have hvert_right : ∀ i r,
        s((u, y₁), (u, y₂)) = s((P.endV i, q2Cycle r), (P.endV i, q2Cycle (r + 1))) ↔
          u = P.endV i ∧ r = k₀ := by
      intro i r
      constructor
      · intro heq
        have hu : u = P.endV i := by
          rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Prod.fst h1
        have hpair : s(y₁, y₂) = s(q2Cycle r, q2Cycle (r + 1)) := by
          have := congrArg (Sym2.map Prod.snd) heq
          simpa using this
        exact ⟨hu, hk₀_unq r hpair⟩
      · rintro ⟨rfl, rfl⟩
        rcases Sym2.eq_iff.mp hk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
    rcases hex_endpt with ⟨⟨i₀, hi₀, hi₀_unq⟩, hnoend⟩ | ⟨⟨i₀, hi₀, hi₀_unq⟩, hnostart⟩
    · refine ⟨(i₀, k₀ + 1), ?_, ?_⟩
      · dsimp only
        rw [mem_edges_boxProdTwoWalk_iff]
        left
        exact (hvert_left i₀ (k₀ + 1)).mpr ⟨hi₀, by simp⟩
      · rintro ⟨i, r⟩ hir
        dsimp only at hir
        rw [mem_edges_boxProdTwoWalk_iff] at hir
        rcases hir with h1 | h2 | h3
        · obtain ⟨hui, hr⟩ := (hvert_left i r).mp h1
          exact Prod.ext (hi₀_unq i hui) (eq_add_of_sub_eq hr)
        · exact (pair_not_mem_edges_boxProdLeft_vert hyne (P.walk i) h2).elim
        · obtain ⟨hui, _⟩ := (hvert_right i r).mp h3
          exact (hnoend i hui).elim
    · refine ⟨(i₀, k₀), ?_, ?_⟩
      · dsimp only
        rw [mem_edges_boxProdTwoWalk_iff]
        right; right
        exact (hvert_right i₀ k₀).mpr ⟨hi₀, rfl⟩
      · rintro ⟨i, r⟩ hir
        dsimp only at hir
        rw [mem_edges_boxProdTwoWalk_iff] at hir
        rcases hir with h1 | h2 | h3
        · obtain ⟨hui, _⟩ := (hvert_left i r).mp h1
          exact (hnostart i hui).elim
        · exact (pair_not_mem_edges_boxProdLeft_vert hyne (P.walk i) h2).elim
        · obtain ⟨hui, rfl⟩ := (hvert_right i r).mp h3
          exact Prod.ext (hi₀_unq i hui) rfl

private def oddPartitionAddTwo {d : ℕ} (hd : 1 ≤ d) (P : OddPartition d) :
    OddPartition (d + 2) :=
  let ψ : hypercubeGraph d □ hypercubeGraph 2 ≃g hypercubeGraph (d + 2) :=
    (hypercubeGraphAddIsoBoxProd d 2).symm
  let endptBox : (P.ι × Fin 4) × Bool ≃ (Fin d → Bool) × (Fin 2 → Bool) :=
    { toFun := fun ⟨⟨i, r⟩, b⟩ ↦
        if b then (P.endV i, q2Cycle (r + 1)) else (P.startV i, q2Cycle (r - 1))
      invFun := fun ⟨x, y⟩ ↦
        let p := P.endptEquiv.symm x
        let k := q2CycleEquiv.symm y
        ((p.1, if p.2 then k - 1 else k + 1), p.2)
      left_inv := fun ⟨⟨i, r⟩, b⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, ← P.endpt_false i, Equiv.symm_apply_apply]
          change ((i, q2CycleEquiv.symm (q2CycleEquiv (r - 1)) + 1), false) = _
          simp
        · simp only [↓reduceIte, ← P.endpt_true i, Equiv.symm_apply_apply]
          change ((i, q2CycleEquiv.symm (q2CycleEquiv (r + 1)) - 1), true) = _
          simp
      right_inv := fun ⟨x, y⟩ ↦ by
        rcases hpx : P.endptEquiv.symm x with ⟨i, b⟩
        have hx : P.endptEquiv (i, b) = x := ((Equiv.symm_apply_eq P.endptEquiv).mp hpx).symm
        cases b
        · simp only [hpx, Bool.false_eq_true, ↓reduceIte]
          rw [← P.endpt_false i, hx]
          change (x, q2CycleEquiv (q2CycleEquiv.symm y + 1 - 1)) = (x, y)
          simp
        · simp only [hpx, ↓reduceIte]
          rw [← P.endpt_true i, hx]
          change (x, q2CycleEquiv (q2CycleEquiv.symm y - 1 + 1)) = (x, y)
          simp }
  { ι := P.ι × Fin 4
    fintype := @instFintypeProd P.ι (Fin 4) P.fintype inferInstance
    card_ι := by
      let _ : Fintype P.ι := P.fintype
      rw [Fintype.card_prod, P.card_ι, Fintype.card_fin,
        show d + 2 - 1 = (d - 1) + 2 by omega, pow_add]
      ring
    startV := fun ir ↦ ψ (P.startV ir.1, q2Cycle (ir.2 - 1))
    endV := fun ir ↦ ψ (P.endV ir.1, q2Cycle (ir.2 + 1))
    walk := fun ir ↦ (boxProdTwoWalk P ir).map ψ.toHom
    isGeodesic := fun ir ↦ (boxProdTwoWalk_isGeodesic P ir).map_iso ψ
    partition := fun e he ↦ by
      have he' := ψ.symm.map_mem_edgeSet_iff.mpr he
      obtain ⟨ir₀, hir₀, huniq⟩ := boxProdTwoWalk_partition P _ he'
      refine ⟨ir₀, (mem_edges_map_iso_iff ψ _ e).mpr hir₀, fun ir hir ↦ ?_⟩
      exact huniq ir ((mem_edges_map_iso_iff ψ _ e).mp hir)
    endptEquiv := endptBox.trans ψ.toEquiv
    endpt_false := fun ir ↦ rfl
    endpt_true := fun ir ↦ rfl }

private def oddPartitionOfNat : ∀ m : ℕ, OddPartition (2 * m + 1)
  | 0 => oddPartitionOne
  | m + 1 => oddPartitionAddTwo (by omega) (oddPartitionOfNat m)

private lemma exists_finset_partition_of_oddPartition {d : ℕ} (P : OddPartition d) :
    ∃ Q : Finset (Σ u v : Fin d → Bool, (hypercubeGraph d).Walk u v),
      Q.card ≤ 2 ^ (d - 1) ∧ IsEdgeGeodesicPartition (hypercubeGraph d) (Q : Set _) := by
  classical
  let _ : Fintype P.ι := P.fintype
  let f : P.ι → (Σ u v : Fin d → Bool, (hypercubeGraph d).Walk u v) :=
    fun i ↦ ⟨P.startV i, P.endV i, P.walk i⟩
  let Q := Finset.univ.image f
  refine ⟨Q, ?_, ?_⟩
  · calc
      Q.card ≤ (Finset.univ : Finset P.ι).card := Finset.card_image_le
      _ = Fintype.card P.ι := Finset.card_univ
      _ = 2 ^ (d - 1) := P.card_ι
  · rw [isEdgeGeodesicPartition_iff]
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      exact P.isGeodesic i
    · intro e he
      obtain ⟨i₀, hi₀, huniq⟩ := P.partition e he
      refine ⟨f i₀, ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ i₀)), hi₀⟩,
        ?_⟩
      rintro q ⟨hqQ, hqe⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqQ)
      exact congrArg f (huniq i hqe)

private def q1F : Fin 1 → Bool := fun _ ↦ false
private def q1T : Fin 1 → Bool := fun _ ↦ true

private lemma q1_adj : (hypercubeGraph 1).Adj q1F q1T := by
  rw [hypercubeGraph_adj_iff_hammingDist_eq_one]
  decide

private lemma q1_dist : (hypercubeGraph 1).dist q1F q1T = 1 :=
  dist_eq_one_iff_adj.mpr q1_adj

private lemma q1_eq_or_eq (y : Fin 1 → Bool) : y = q1F ∨ y = q1T := by
  cases hy : y 0
  · left; funext i; rw [Subsingleton.elim i 0, hy]; rfl
  · right; funext i; rw [Subsingleton.elim i 0, hy]; rfl

private lemma q1_edge_eq {y₁ y₂ : Fin 1 → Bool} (hadj : (hypercubeGraph 1).Adj y₁ y₂) :
    s(y₁, y₂) = s(q1F, q1T) := by
  have hne : y₁ ≠ y₂ := hadj.ne
  rcases q1_eq_or_eq y₁ with rfl | rfl <;> rcases q1_eq_or_eq y₂ with rfl | rfl
  · exact (hne rfl).elim
  · rfl
  · rw [Sym2.eq_swap]
  · exact (hne rfl).elim

private def boxProdOneWalk {d : ℕ} (P : OddPartition d) :
    P.ι × Bool → Σ u v : (Fin d → Bool) × (Fin 1 → Bool),
      (hypercubeGraph d □ hypercubeGraph 1).Walk u v
  | (i, false) =>
    ⟨(P.startV i, q1F), (P.endV i, q1T),
      ((P.walk i).boxProdLeft (hypercubeGraph 1) q1F).concat (boxProd_adj_right.mpr q1_adj)⟩
  | (i, true) =>
    ⟨(P.startV i, q1F), (P.endV i, q1T),
      Walk.cons (boxProd_adj_right.mpr q1_adj) ((P.walk i).boxProdLeft (hypercubeGraph 1) q1T)⟩

private lemma boxProdOneWalk_isGeodesic {d : ℕ} (P : OddPartition d) (ib : P.ι × Bool) :
    (boxProdOneWalk P ib).2.2.IsGeodesic := by
  rcases ib with ⟨i, b⟩
  cases b <;> rw [Walk.isGeodesic_iff] <;> dsimp only [boxProdOneWalk]
  · have hlen :
        (((P.walk i).boxProdLeft (hypercubeGraph 1) q1F).concat
          (boxProd_adj_right.mpr q1_adj)).length = (P.walk i).length + 1 := by
      rw [Walk.length_concat]
      have hm : ((P.walk i).boxProdLeft (hypercubeGraph 1) q1F).length = (P.walk i).length :=
        (P.walk i).length_map _
      omega
    rw [hlen, Connected.dist_boxProd (connected_hypercubeGraph d) (connected_hypercubeGraph 1),
      Walk.isGeodesic_iff.mp (P.isGeodesic i), q1_dist]
  · have hlen :
        (Walk.cons (boxProd_adj_right.mpr q1_adj)
          ((P.walk i).boxProdLeft (hypercubeGraph 1) q1T)).length = (P.walk i).length + 1 := by
      rw [Walk.length_cons]
      have hm : ((P.walk i).boxProdLeft (hypercubeGraph 1) q1T).length = (P.walk i).length :=
        (P.walk i).length_map _
      omega
    rw [hlen, Connected.dist_boxProd (connected_hypercubeGraph d) (connected_hypercubeGraph 1),
      Walk.isGeodesic_iff.mp (P.isGeodesic i), q1_dist]

private lemma mem_edges_boxProdOneWalk_false_iff {d : ℕ} (P : OddPartition d) (i : P.ι)
    (e : Sym2 ((Fin d → Bool) × (Fin 1 → Bool))) :
    e ∈ (boxProdOneWalk P (i, false)).2.2.edges ↔
      e ∈ ((P.walk i).boxProdLeft (hypercubeGraph 1) q1F).edges ∨
        e = s((P.endV i, q1F), (P.endV i, q1T)) := by
  simp [boxProdOneWalk]

private lemma mem_edges_boxProdOneWalk_true_iff {d : ℕ} (P : OddPartition d) (i : P.ι)
    (e : Sym2 ((Fin d → Bool) × (Fin 1 → Bool))) :
    e ∈ (boxProdOneWalk P (i, true)).2.2.edges ↔
      e = s((P.startV i, q1F), (P.startV i, q1T)) ∨
        e ∈ ((P.walk i).boxProdLeft (hypercubeGraph 1) q1T).edges := by
  simp [boxProdOneWalk]

private lemma exists_finset_partition_succ_of_oddPartition {d : ℕ} (hd : 1 ≤ d)
    (P : OddPartition d) :
    ∃ Q : Finset (Σ u v : Fin (d + 1) → Bool, (hypercubeGraph (d + 1)).Walk u v),
      Q.card ≤ 2 ^ d ∧ IsEdgeGeodesicPartition (hypercubeGraph (d + 1)) (Q : Set _) := by
  classical
  let _ : Fintype P.ι := P.fintype
  let Qbox : Finset (Σ u v : (Fin d → Bool) × (Fin 1 → Bool),
      (hypercubeGraph d □ hypercubeGraph 1).Walk u v) :=
    Finset.univ.image (boxProdOneWalk P)
  have hQbox_card : Qbox.card ≤ 2 ^ d := by
    calc
      Qbox.card ≤ (Finset.univ : Finset (P.ι × Bool)).card := Finset.card_image_le
      _ = Fintype.card P.ι * 2 := by simp [Fintype.card_prod]
      _ = 2 ^ (d - 1) * 2 := by rw [P.card_ι]
      _ = 2 ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hQbox_part :
      IsEdgeGeodesicPartition (hypercubeGraph d □ hypercubeGraph 1) (Qbox : Set _) := by
    rw [isEdgeGeodesicPartition_iff]
    refine ⟨?_, ?_⟩
    · intro q hq
      obtain ⟨ib, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      exact boxProdOneWalk_isGeodesic P ib
    · intro e he
      have hpart : ∃! ib : P.ι × Bool, e ∈ (boxProdOneWalk P ib).2.2.edges := by
        induction e using Sym2.ind with | _ x y =>
        rcases x with ⟨u, y₁⟩; rcases y with ⟨v, y₂⟩
        rcases (hypercubeGraph d □ hypercubeGraph 1).mem_edgeSet.mp he with
            ⟨hadjG, hy⟩ | ⟨hadjH, hx⟩
        · dsimp only at hy
          subst hy
          have huv : u ≠ v := hadjG.ne
          obtain ⟨i₀, hi₀, hi₀_unq⟩ :=
            P.partition s(u, v) ((hypercubeGraph d).mem_edgeSet.mpr hadjG)
          have hneF : ∀ i, s((u, y₁), (v, y₁)) ≠ s((P.endV i, q1F), (P.endV i, q1T)) := by
            intro i heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact huv ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
          have hneT : ∀ i, s((u, y₁), (v, y₁)) ≠ s((P.startV i, q1F), (P.startV i, q1T)) := by
            intro i heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact huv ((congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm)
          have hqFT : q1F ≠ q1T := q1_adj.ne
          rcases q1_eq_or_eq y₁ with rfl | rfl
          · refine ⟨(i₀, false), ?_, ?_⟩
            · dsimp only
              rw [mem_edges_boxProdOneWalk_false_iff, pair_mem_edges_boxProdLeft_horiz]
              exact Or.inl ⟨rfl, hi₀⟩
            · rintro ⟨i, b⟩ hib
              cases b
              · rw [mem_edges_boxProdOneWalk_false_iff, pair_mem_edges_boxProdLeft_horiz] at hib
                rcases hib with ⟨_, hi⟩ | hbad
                · exact Prod.ext (hi₀_unq i hi) rfl
                · exact (hneF i hbad).elim
              · rw [mem_edges_boxProdOneWalk_true_iff, pair_mem_edges_boxProdLeft_horiz] at hib
                rcases hib with hbad | ⟨hFT, _⟩
                · exact (hneT i hbad).elim
                · exact (hqFT hFT).elim
          · refine ⟨(i₀, true), ?_, ?_⟩
            · dsimp only
              rw [mem_edges_boxProdOneWalk_true_iff, pair_mem_edges_boxProdLeft_horiz]
              exact Or.inr ⟨rfl, hi₀⟩
            · rintro ⟨i, b⟩ hib
              cases b
              · rw [mem_edges_boxProdOneWalk_false_iff, pair_mem_edges_boxProdLeft_horiz] at hib
                rcases hib with ⟨hTF, _⟩ | hbad
                · exact (hqFT hTF.symm).elim
                · exact (hneF i hbad).elim
              · rw [mem_edges_boxProdOneWalk_true_iff, pair_mem_edges_boxProdLeft_horiz] at hib
                rcases hib with hbad | ⟨_, hi⟩
                · exact (hneT i hbad).elim
                · exact Prod.ext (hi₀_unq i hi) rfl
        · dsimp only at hx
          subst hx
          have hyne : y₁ ≠ y₂ := hadjH.ne
          have hpair : s(y₁, y₂) = s(q1F, q1T) := q1_edge_eq hadjH
          have hedge_eq : ∀ z : Fin d → Bool,
              s((u, y₁), (u, y₂)) = s((z, q1F), (z, q1T)) ↔ u = z := fun z ↦ by
            constructor
            · intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact congrArg Prod.fst h1
            · rintro rfl
              rcases Sym2.eq_iff.mp hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]
              · rw [h1, h2, Sym2.eq_swap]
          obtain ⟨⟨i₀, b₀⟩, hb₀⟩ := P.endptEquiv.surjective u
          cases b₀
          · have hstart : u = P.startV i₀ := by simpa [P.endpt_false] using hb₀.symm
            refine ⟨(i₀, true), ?_, ?_⟩
            · dsimp only
              rw [mem_edges_boxProdOneWalk_true_iff]
              exact Or.inl ((hedge_eq (P.startV i₀)).mpr hstart)
            · rintro ⟨i, b⟩ hib
              cases b
              · rw [mem_edges_boxProdOneWalk_false_iff] at hib
                rcases hib with hmid | hend
                · exact (pair_not_mem_edges_boxProdLeft_vert hyne (P.walk i) hmid).elim
                · have huend := (hedge_eq (P.endV i)).mp hend
                  exact (oddPartition_endpt_ne P i₀ i (hstart.symm.trans huend)).elim
              · rw [mem_edges_boxProdOneWalk_true_iff] at hib
                rcases hib with hst | hmid
                · have hust := (hedge_eq (P.startV i)).mp hst
                  exact Prod.ext (oddPartition_startV_inj P (hust.symm.trans hstart)) rfl
                · exact (pair_not_mem_edges_boxProdLeft_vert hyne (P.walk i) hmid).elim
          · have hend : u = P.endV i₀ := by simpa [P.endpt_true] using hb₀.symm
            refine ⟨(i₀, false), ?_, ?_⟩
            · dsimp only
              rw [mem_edges_boxProdOneWalk_false_iff]
              exact Or.inr ((hedge_eq (P.endV i₀)).mpr hend)
            · rintro ⟨i, b⟩ hib
              cases b
              · rw [mem_edges_boxProdOneWalk_false_iff] at hib
                rcases hib with hmid | hend'
                · exact (pair_not_mem_edges_boxProdLeft_vert hyne (P.walk i) hmid).elim
                · have huend := (hedge_eq (P.endV i)).mp hend'
                  exact Prod.ext (oddPartition_endV_inj P (huend.symm.trans hend)) rfl
              · rw [mem_edges_boxProdOneWalk_true_iff] at hib
                rcases hib with hst | hmid
                · have hust := (hedge_eq (P.startV i)).mp hst
                  exact (oddPartition_endpt_ne P i i₀ (hust.symm.trans hend)).elim
                · exact (pair_not_mem_edges_boxProdLeft_vert hyne (P.walk i) hmid).elim
      obtain ⟨ib₀, hib₀, huniq⟩ := hpart
      refine ⟨boxProdOneWalk P ib₀,
        ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hib₀⟩, ?_⟩
      rintro q ⟨hqQ, hqe⟩
      obtain ⟨ib, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hqQ)
      exact congrArg (boxProdOneWalk P) (huniq ib hqe)
  obtain ⟨Q, hQcard, hQpart⟩ :=
    exists_finset_isEdgeGeodesicPartition_map_iso (hypercubeGraphAddIsoBoxProd d 1).symm hQbox_part
  exact ⟨Q, hQcard.trans hQbox_card, hQpart⟩

private lemma exists_finset_isEdgeGeodesicPartition_hypercubeGraph_le {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : Finset (Σ u v : Fin d → Bool, (hypercubeGraph d).Walk u v),
      P.card ≤ 2 ^ (d - 1) ∧ IsEdgeGeodesicPartition (hypercubeGraph d) (P : Set _) := by
  by_cases hodd : d % 2 = 1
  · obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
    exact exists_finset_partition_of_oddPartition (oddPartitionOfNat m)
  · obtain ⟨m, rfl⟩ : ∃ m, d = (2 * m + 1) + 1 := ⟨d / 2 - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact exists_finset_partition_succ_of_oddPartition (by omega) (oddPartitionOfNat m)

/-- Upper bound $\mathrm{gpart}_e(Q_d) \le 2^{d-1}$ for all `1 ≤ d` (`[MaPr21, Theorem 3.2]`). -/
theorem edgeGeodesicPartitionNum_hypercubeGraph_le {d : ℕ} (hd : 1 ≤ d) :
    edgeGeodesicPartitionNum (hypercubeGraph d) ≤ 2 ^ (d - 1) := by
  obtain ⟨P, hPcard, hP⟩ := exists_finset_isEdgeGeodesicPartition_hypercubeGraph_le hd
  exact (edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition hP).trans hPcard

/-- Exact diameter of the `d`-dimensional hypercube graph: `(hypercubeGraph d).diam = d`. -/
theorem diam_hypercubeGraph (d : ℕ) : (hypercubeGraph d).diam = d := by
  have hed : (hypercubeGraph d).ediam ≤ d := by
    refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [edist_hypercubeGraph, Nat.cast_le]
    simpa using hammingDist_le_card_fintype (x := u) (y := v)
  have hle : (hypercubeGraph d).diam ≤ d := by
    rw [diam]
    exact ENat.toNat_le_of_le_natCast hed
  have hge : d ≤ (hypercubeGraph d).diam := by
    have hne_top : (hypercubeGraph d).ediam ≠ ⊤ :=
      connected_iff_ediam_ne_top.mp (connected_hypercubeGraph d)
    have hdist : (hypercubeGraph d).dist (fun _ ↦ false) (fun _ ↦ true) = d := by
      rw [dist_hypercubeGraph, hammingDist]
      have hf : (Finset.univ.filter fun i : Fin d ↦ (false : Bool) ≠ true) = Finset.univ := by
        ext i; simp
      rw [hf, Finset.card_univ, Fintype.card_fin]
    calc
      d = (hypercubeGraph d).dist (fun _ ↦ false) (fun _ ↦ true) := hdist.symm
      _ ≤ (hypercubeGraph d).diam := dist_le_diam hne_top
  exact le_antisymm hle hge

/-- Exact edge geodesic cover number of `hypercubeGraph d`:
`edgeGeodesicCoverNum (hypercubeGraph d) = 2 ^ (d - 1)` for all `1 ≤ d`. -/
theorem edgeGeodesicCoverNum_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    edgeGeodesicCoverNum (hypercubeGraph d) = 2 ^ (d - 1) := by
  have hlow : 2 ^ (d - 1) ≤ edgeGeodesicCoverNum (hypercubeGraph d) := by
    have hcov := card_edgeFinset_le_diam_mul_edgeGeodesicCoverNum (connected_hypercubeGraph d)
    rw [card_edgeFinset_hypercubeGraph, diam_hypercubeGraph] at hcov
    exact Nat.le_of_mul_le_mul_left hcov hd
  have hup : edgeGeodesicCoverNum (hypercubeGraph d) ≤ 2 ^ (d - 1) :=
    (edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum (hypercubeGraph d)).trans
      (edgeGeodesicPartitionNum_hypercubeGraph_le hd)
  exact le_antisymm hup hlow

/-- Exact edge geodesic partition number of `hypercubeGraph d` (`[MaPr21, Theorem 3.2]`):
`edgeGeodesicPartitionNum (hypercubeGraph d) = 2 ^ (d - 1)` for all `1 ≤ d`. -/
theorem edgeGeodesicPartitionNum_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    edgeGeodesicPartitionNum (hypercubeGraph d) = 2 ^ (d - 1) := by
  have hlow : 2 ^ (d - 1) ≤ edgeGeodesicPartitionNum (hypercubeGraph d) := by
    rw [← edgeGeodesicCoverNum_hypercubeGraph hd]
    exact edgeGeodesicCoverNum_le_edgeGeodesicPartitionNum (hypercubeGraph d)
  exact le_antisymm (edgeGeodesicPartitionNum_hypercubeGraph_le hd) hlow

/-- Explicit minimum-cardinality edge geodesic partition of `hypercubeGraph d` for `1 ≤ d`,
achieving exact cardinality `2 ^ (d - 1)`. -/
theorem exists_finset_isEdgeGeodesicPartition_hypercubeGraph {d : ℕ} (hd : 1 ≤ d) :
    ∃ P : Finset (Σ u v : Fin d → Bool, (hypercubeGraph d).Walk u v),
      P.card = 2 ^ (d - 1) ∧ IsEdgeGeodesicPartition (hypercubeGraph d) (P : Set _) := by
  obtain ⟨P, hPle, hP⟩ := exists_finset_isEdgeGeodesicPartition_hypercubeGraph_le hd
  have hge : 2 ^ (d - 1) ≤ P.card := by
    rw [← edgeGeodesicPartitionNum_hypercubeGraph hd]
    exact edgeGeodesicPartitionNum_le_of_isEdgeGeodesicPartition hP
  exact ⟨P, le_antisymm hPle hge, hP⟩

end HypercubePartition

/-! ### 4. Main Hypercube Theorem -/

section HypercubeMainTheorem

/-- **Theorem (`thm:hypecubes`)**: If `3 ≤ k` and `k ≤ d + 1`, then
`edgeKGeneralPositionNum (hypercubeGraph d) k = (k - 1) * 2 ^ (d - 1)`. -/
theorem edgeKGeneralPositionNum_hypercubeGraph {d k : ℕ} (hk : 3 ≤ k) (hkd : k ≤ d + 1) :
    edgeKGeneralPositionNum (hypercubeGraph d) k = (k - 1) * 2 ^ (d - 1) := by
  classical
  have hd : 1 ≤ d := by omega
  have hup : edgeKGeneralPositionNum (hypercubeGraph d) k ≤ (k - 1) * 2 ^ (d - 1) := by
    calc
      edgeKGeneralPositionNum (hypercubeGraph d) k
          ≤ (k - 1) * edgeGeodesicCoverNum (hypercubeGraph d) :=
        edgeKGeneralPositionNum_le_mul_edgeGeodesicCoverNum (hypercubeGraph d) k
      _ = (k - 1) * 2 ^ (d - 1) := by rw [edgeGeodesicCoverNum_hypercubeGraph hd]
  have hlow : (k - 1) * 2 ^ (d - 1) ≤ edgeKGeneralPositionNum (hypercubeGraph d) k := by
    let F : Fin (k - 1) → ThetaClass (hypercubeGraph d) :=
      fun i ↦ coordThetaClass d ⟨i.val, by omega⟩
    let E : Fin (k - 1) → Finset (Sym2 (Fin d → Bool)) :=
      fun i ↦ (thetaClassEdgeSet (hypercubeGraph d) (F i)).toFinite.toFinset
    let S : Finset (Sym2 (Fin d → Bool)) := Finset.univ.biUnion E
    have hSset : (S : Set (Sym2 (Fin d → Bool))) =
        ⋃ i : Fin (k - 1), thetaClassEdgeSet (hypercubeGraph d) (F i) := by
      ext e
      simp [S, E]
    have hSgp : IsEdgeKGeneralPositionSet (hypercubeGraph d) k
        (S : Set (Sym2 (Fin d → Bool))) := by
      rw [hSset]
      exact isEdgeKGeneralPositionSet_iUnion_thetaClass (isPartialCube_hypercubeGraph d) k F
    have hdisj :
        (↑(Finset.univ : Finset (Fin (k - 1))) : Set (Fin (k - 1))).PairwiseDisjoint E := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [E, Set.Finite.mem_toFinset] at he1 he2
      have hij' : (⟨i.val, by omega⟩ : Fin d) ≠ ⟨j.val, by omega⟩ := fun heq ↦
        hij (Fin.ext (congrArg (Fin.val (n := d)) heq))
      exact Set.disjoint_left.mp (disjoint_thetaClassEdgeSet_coordThetaClass hij') he1 he2
    have hScard : S.card = (k - 1) * 2 ^ (d - 1) := by
      rw [Finset.card_biUnion hdisj]
      have hEi : ∀ i ∈ (Finset.univ : Finset (Fin (k - 1))), (E i).card = 2 ^ (d - 1) := by
        intro i _
        rw [← Set.ncard_eq_toFinset_card]
        exact ncard_thetaClassEdgeSet_coordThetaClass ⟨i.val, by omega⟩
      rw [Finset.sum_congr rfl hEi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    exact hScard ▸ hSgp.card_le_edgeKGeneralPositionNum
  exact le_antisymm hup hlow

/-- **Theorem (`thm:hypecubes`, full equality chain)**: If `3 ≤ k` and `k ≤ d + 1`, then
`edgeKGeneralPositionNum (hypercubeGraph d) k = (k - 1) * 2 ^ (d - 1) =`
`(k - 1) * edgeGeodesicCoverNum (hypercubeGraph d) =`
`(k - 1) * edgeGeodesicPartitionNum (hypercubeGraph d)`. -/
theorem edgeKGeneralPositionNum_hypercubeGraph_chain {d k : ℕ} (hk : 3 ≤ k) (hkd : k ≤ d + 1) :
    edgeKGeneralPositionNum (hypercubeGraph d) k = (k - 1) * 2 ^ (d - 1) ∧
      (k - 1) * 2 ^ (d - 1) = (k - 1) * edgeGeodesicCoverNum (hypercubeGraph d) ∧
      (k - 1) * edgeGeodesicCoverNum (hypercubeGraph d) =
        (k - 1) * edgeGeodesicPartitionNum (hypercubeGraph d) := by
  have hd : 1 ≤ d := by omega
  refine ⟨edgeKGeneralPositionNum_hypercubeGraph hk hkd, ?_, ?_⟩
  · rw [edgeGeodesicCoverNum_hypercubeGraph hd]
  · rw [edgeGeodesicCoverNum_hypercubeGraph hd, edgeGeodesicPartitionNum_hypercubeGraph hd]

end HypercubeMainTheorem

end Papers.arxiv_2207_07357
