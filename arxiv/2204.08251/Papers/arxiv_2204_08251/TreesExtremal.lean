module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro, "Extremal
   entropy for graphs with given size", arXiv:2204.08251, https://arxiv.org/abs/2204.08251.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08251.EntropyAndMajorization
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Extremal Entropy for Trees: Stars, Paths, and Convex Degree Sums

This module formalizes the star and path extremality statements in Proposition 7 and the general
convex degree-sum observation on line 150 of
Cambie and Mazzamurro (`arXiv:2204.08251`), together with uniqueness of the extremal trees:
1. Generalized degree functional `generalDegreeSum g G = ∑ v, g(d(v))` alongside explicit formulas
   `degreeEntropySum_starGraph` and `degreeEntropySum_pathGraph`.
2. Star maximality (`majorizedBy_starGraph`, `degreeEntropySum_le_starGraph`,
   `generalDegreeSum_le_starGraph`, `degreeEntropySum_eq_starGraph_iff`,
   `starGraph_le_degreeEntropy`) among trees of a given order.
3. Leaf-count infrastructure (`leafCount`, `leafCount_def`, `isTreeSortedDeg_leaf_split`) and
   path minimality (`majorizedBy_pathGraph`, `pathGraph_le_degreeEntropySum`,
   `pathGraph_le_generalDegreeSum`, `degreeEntropySum_eq_pathGraph_iff`,
   `degreeEntropy_le_pathGraph`) among trees of a given order.

## Main declarations

* `Papers.arxiv_2204_08251.generalDegreeSum`,
  `Papers.arxiv_2204_08251.generalDegreeSum_congr_iso`,
  `Papers.arxiv_2204_08251.sum_comp_paddedDegreeTuple_card`
* `Papers.arxiv_2204_08251.degreeEntropySum_starGraph`,
  `Papers.arxiv_2204_08251.degreeEntropySum_pathGraph`
* `Papers.arxiv_2204_08251.majorizedBy_starGraph`,
  `Papers.arxiv_2204_08251.degreeEntropySum_le_starGraph`,
  `Papers.arxiv_2204_08251.generalDegreeSum_le_starGraph`,
  `Papers.arxiv_2204_08251.degreeEntropySum_eq_starGraph_iff`,
  `Papers.arxiv_2204_08251.starGraph_le_degreeEntropy`
* `Papers.arxiv_2204_08251.leafCount`, `Papers.arxiv_2204_08251.isTreeSortedDeg`,
  `Papers.arxiv_2204_08251.isTreeSortedDeg_leaf_split`
* `Papers.arxiv_2204_08251.majorizedBy_pathGraph`,
  `Papers.arxiv_2204_08251.pathGraph_le_degreeEntropySum`,
  `Papers.arxiv_2204_08251.pathGraph_le_generalDegreeSum`,
  `Papers.arxiv_2204_08251.degreeEntropySum_eq_pathGraph_iff`,
  `Papers.arxiv_2204_08251.degreeEntropy_le_pathGraph`

## Source correspondence

In `EntropyPaper1_update.tex` (`arXiv:2204.08251`):
* **Proposition 7 (, lines 137–149, star and path cases)**:
  `majorizedBy_starGraph`, `degreeEntropySum_le_starGraph`, `degreeEntropySum_eq_starGraph_iff`,
  `starGraph_le_degreeEntropy`, `majorizedBy_pathGraph`, `pathGraph_le_degreeEntropySum`,
  `degreeEntropySum_eq_pathGraph_iff`, `degreeEntropy_le_pathGraph`.
* **Line 150 (general convex degree sum `h_g(G) = ∑_i g(d_i)`)**: `generalDegreeSum`,
  `generalDegreeSum_le_starGraph`, `pathGraph_le_generalDegreeSum`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset SimpleGraph

namespace Papers.arxiv_2204_08251

section TreeStarAndPath

/-- Generalized degree functional `h_g(G) = ∑ v, g(d(v))` of a finite simple graph for
`g : ℝ → ℝ`. -/
noncomputable def generalDegreeSum {V : Type*} [Fintype V] (g : ℝ → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  ∑ v : V, g (G.degree v)

/-- Unfolding identity for `generalDegreeSum`. -/
theorem generalDegreeSum_def {V : Type*} [Fintype V] (g : ℝ → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    generalDegreeSum g G = ∑ v : V, g (G.degree v) := rfl

@[simp, grind =]
theorem generalDegreeSum_eq_sum {V : Type*} [Fintype V] (g : ℝ → ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    generalDegreeSum g G = ∑ v : V, g (G.degree v) := rfl

/-- Graph isomorphisms preserve `generalDegreeSum`. -/
theorem generalDegreeSum_congr_iso {V W : Type*} [Fintype V] [Fintype W] (g : ℝ → ℝ)
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) :
    generalDegreeSum g G = generalDegreeSum g H := by
  simp only [generalDegreeSum_eq_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  change g (G.degree v) = g (H.degree (e v))
  rw [e.degree_eq v]

/-- Summing `g` over the unpadded degree tuple of `G` recovers `generalDegreeSum g G`. -/
theorem sum_comp_paddedDegreeTuple_card {V : Type*} [Fintype V] (g : ℝ → ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), g (paddedDegreeTuple G (Fintype.card V) le_rfl i) =
      generalDegreeSum g G := by
  rw [sum_comp_paddedDegreeTuple, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    generalDegreeSum_eq_sum]

/-- Summing `g` over a degree tuple of exact length `N = Fintype.card V` recovers
`generalDegreeSum g G`. -/
lemma sum_comp_paddedDegreeTuple_of_card_eq {V : Type*} [Fintype V] (g : ℝ → ℝ)
    (G : SimpleGraph V) [DecidableRel G.Adj] {N : ℕ} (hN : Fintype.card V ≤ N)
    (hcard : Fintype.card V = N) :
    ∑ i : Fin N, g (paddedDegreeTuple G N hN i) = generalDegreeSum g G := by
  rw [sum_comp_paddedDegreeTuple, hcard, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero,
    generalDegreeSum_eq_sum]

/-- Every vertex of a finite tree on at least `2` vertices has degree at least `1`. -/
lemma isTree_minDegree_pos {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hn : 2 ≤ Fintype.card V) (v : V) :
    1 ≤ G.degree v := by
  obtain ⟨w, hne⟩ := Fintype.exists_ne_of_one_lt_card hn v
  obtain ⟨p⟩ := hG.connected v w
  have hadj : G.Adj v p.snd := p.adj_snd (SimpleGraph.Walk.not_nil_of_ne hne.symm)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨p.snd, (G.mem_neighborFinset v p.snd).mpr hadj⟩

/-- The sum of vertex degrees of a finite tree on `n` vertices equals `2(n - 1)`. -/
lemma isTree_sum_degrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) :
    ∑ v : V, G.degree v = 2 * (Fintype.card V - 1) := by
  have h1 := G.sum_degrees_eq_twice_card_edges
  have h2 := hG.card_edgeFinset
  omega

private lemma sum_paddedDegreeTuple_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {N : ℕ} (hN : Fintype.card V ≤ N) :
    ∑ i : Fin N, paddedDegreeTuple G N hN i = ((2 * #G.edgeFinset : ℕ) : ℝ) := by
  have h := sum_comp_paddedDegreeTuple G N hN id
  simp only [id_eq] at h
  rw [h]
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

/-- Sum of the zero-padded degree tuple of a finite tree on `n` vertices. -/
lemma sum_paddedDegreeTuple_isTree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) {N : ℕ} (hN : Fintype.card V ≤ N) :
    ∑ i : Fin N, paddedDegreeTuple G N hN i = ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
  have hcard := hG.card_edgeFinset
  rw [sum_paddedDegreeTuple_eq G hN, (by omega : #G.edgeFinset = Fintype.card V - 1)]

/-- Any two simple graphs on `1`-element vertex types are isomorphic. -/
lemma nonempty_iso_of_card_eq_one {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hV : Fintype.card V = 1)
    (hW : Fintype.card W = 1) : Nonempty (G ≃g H) := by
  have hsubV : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV.le
  have hsubW : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp hW.le
  let e : V ≃ W := Fintype.equivOfCardEq (hV.trans hW.symm)
  refine ⟨⟨e, fun {u v} ↦ ?_⟩⟩
  obtain rfl : u = v := Subsingleton.elim u v
  simp

private lemma isUniversal_of_degree_eq_card_sub_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = Fintype.card V - 1) :
    G.IsUniversal v := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun u hu ↦
    Finset.mem_erase.mpr ⟨(G.mem_neighborFinset v u).mp hu |>.ne', Finset.mem_univ u⟩
  have hcard : (Finset.univ.erase v).card ≤ (G.neighborFinset v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; exact hv.ge
  have heq : G.neighborFinset v = Finset.univ.erase v :=
    Finset.eq_of_subset_of_card_le hsub hcard
  intro u huv
  rw [← G.mem_neighborFinset v u, heq]
  exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ u⟩

private lemma iso_starGraph_of_eq_starGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    {v : V} (hv : G = starGraph v) (r : Fin (Fintype.card V)) :
    Nonempty (G ≃g starGraph r) := by
  classical
  subst hv
  let e0 : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let e : V ≃ Fin (Fintype.card V) := e0.trans (Equiv.swap (e0 v) r)
  have hev : e v = r := by simp [e]
  refine ⟨⟨e, fun {x y} ↦ ?_⟩⟩
  simp only [starGraph_adj, e.injective.ne_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← hev, e.injective.eq_iff, e.injective.eq_iff]

/-- Degree-entropy sum of the star graph `starGraph r` on `n ≥ 1` vertices:
`h(S_n) = (n - 1) \log (n - 1)`. -/
theorem degreeEntropySum_starGraph (n : ℕ) (hn : 1 ≤ n) (r : Fin n) :
    degreeEntropySum (starGraph r) = entropyTerm (n - 1) := by
  rw [degreeEntropySum_eq_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  have hr : (starGraph r).degree r = n - 1 := by
    rw [SimpleGraph.degree_starGraph_center, Fintype.card_fin]
  have hrest : ∑ v ∈ Finset.univ.erase r, entropyTerm ((starGraph r).degree v) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [SimpleGraph.degree_starGraph_of_ne_center (Finset.ne_of_mem_erase hv),
        Nat.cast_one, entropyTerm_one]
  rw [hr, hrest, add_zero, Nat.cast_sub hn, Nat.cast_one]

private lemma neighborFinset_pathGraph_one (v : Fin 1) :
    (pathGraph 1).neighborFinset v = ∅ := by
  ext u; fin_cases v; fin_cases u; simp

private lemma neighborFinset_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma neighborFinset_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma neighborFinset_pathGraph_mid {n : ℕ} (v : Fin n)
    (hv0 : 0 < v.1) (hvn : v.1 < n - 1) :
    (pathGraph n).neighborFinset v = {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
  ext u
  simp only [SimpleGraph.mem_neighborFinset, pathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

private lemma degree_pathGraph_eq_two {n : ℕ} (v : Fin n)
    (hv0 : 0 < v.1) (hvn : v.1 < n - 1) :
    (pathGraph n).degree v = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_pathGraph_mid v hv0 hvn,
    Finset.card_pair (fun h ↦ by have := Fin.mk.inj h; omega)]

private lemma degree_pathGraph_eq_one_of_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_pathGraph_zero hn,
    Finset.card_singleton]

private lemma degree_pathGraph_eq_one_of_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_pathGraph_last hn,
    Finset.card_singleton]

/-- Degree-entropy sum of the path graph `pathGraph n` on `n ≥ 1` vertices:
`h(P_n) = (n - 2) f(2)`. -/
theorem degreeEntropySum_pathGraph (n : ℕ) (hn : 1 ≤ n) :
    degreeEntropySum (pathGraph n) = ((n - 2 : ℕ) : ℝ) * entropyTerm 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hdeg : (pathGraph 1).degree 0 = 0 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_pathGraph_one 0,
        Finset.card_empty]
    simp [degreeEntropySum_eq_sum]
  · rw [degreeEntropySum_eq_sum]
    set S : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 0 < v.1 ∧ v.1 < n - 1
    have hsum_ite : ∑ v : Fin n, entropyTerm ((pathGraph n).degree v) =
        ∑ v : Fin n, (if v ∈ S then entropyTerm 2 else 0) :=
      Finset.sum_congr rfl fun v _ ↦ by
        by_cases hv : v ∈ S
        · rw [ite_eq_left hv]
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hv).2
          rw [degree_pathGraph_eq_two v h1 h2, Nat.cast_ofNat]
        · rw [ite_eq_right hv]
          have hnot := mt (fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩) hv
          rcases not_and_or.mp hnot with h1 | h2
          · rw [show v = ⟨0, by omega⟩ from Fin.ext (Nat.eq_zero_of_not_pos h1),
              degree_pathGraph_eq_one_of_zero hn2, Nat.cast_one, entropyTerm_one]
          · have hvn : v.1 = n - 1 := by omega
            rw [show v = ⟨n - 1, by omega⟩ from Fin.ext hvn,
              degree_pathGraph_eq_one_of_last hn2, Nat.cast_one, entropyTerm_one]
    have hScard : S.card = n - 2 := by
      have h := Finset.card_bij
        (fun (v : Fin n) (hv : v ∈ S) ↦
          (⟨v.1 - 1, by have := (Finset.mem_filter.mp hv).2; omega⟩ : Fin (n - 2)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun u hu v hv heq ↦ Fin.ext (by
          have := (Finset.mem_filter.mp hu).2.1; have := (Finset.mem_filter.mp hv).2.1
          have := Fin.mk.inj heq; omega))
        (fun k _ ↦ ⟨⟨k.1 + 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext rfl⟩)
      rwa [Finset.card_univ, Fintype.card_fin] at h
    rw [hsum_ite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hScard, nsmul_eq_mul]

private lemma card_filter_fin_lt_local {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ i.1 < m) = m := by
  have h := Finset.card_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter fun i : Fin n ↦ i.1 < m) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ Fin.ext (Fin.mk.inj heq))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.isLt hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at h

private lemma card_filter_fin_ge_local {n m : ℕ} (hm : m ≤ n) :
    #(Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m) = n - m := by
  have hAB := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i : Fin n ↦ i.1 < m)
  rw [card_filter_fin_lt_local hm, Finset.card_univ, Fintype.card_fin] at hAB; omega

private lemma prefixSum_decSort_eq_sub {n : ℕ} (z : Fin n → ℝ) (m : ℕ) :
    TauCeti.prefixSum m (TauCeti.decSort z) =
      ∑ i : Fin n, z i -
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < m), TauCeti.decSort z i := by
  have h := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i : Fin n ↦ i.1 < m) (TauCeti.decSort z)).symm
  rw [TauCeti.sum_decSort, ← TauCeti.prefixSum_def] at h; linarith

private lemma decSort_paddedDegreeTuple_starGraph {n : ℕ} (hn : 2 ≤ n) (r : Fin n) :
    TauCeti.decSort (paddedDegreeTuple (starGraph r) n (Fintype.card_fin n).le) =
      fun i : Fin n ↦ if i.1 = 0 then ((n - 1 : ℕ) : ℝ) else 1 := by
  let y := paddedDegreeTuple (starGraph r) n (Fintype.card_fin n).le
  let σ₀ : Fin n ≃ Fin n := Equiv.swap ⟨0, by omega⟩ r
  let e := Fintype.equivFin (Fin n)
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := Fin.castOrderIso (Fintype.card_fin n)
  let τ : Fin n ≃ Fin n := σ₀.trans (e.trans c)
  let z : Fin n → ℝ := fun i : Fin n ↦ if i.1 = 0 then ((n - 1 : ℕ) : ℝ) else (1 : ℝ)
  have hyz : y ∘ τ = z := by
    ext i
    simp only [Function.comp_apply, y, paddedDegreeTuple_apply, Fintype.card_fin, Fin.isLt,
      ↓reduceDIte, z]
    have hcast_eq : (⟨(τ i).1, (Fintype.card_fin n).symm ▸ (τ i).isLt⟩ :
        Fin (Fintype.card (Fin n))) = e (σ₀ i) := by ext; simp [τ, c]
    rw [hcast_eq, e.symm_apply_apply]
    split_ifs with hi0
    · have hswap : σ₀ i = r := by
        rw [show i = ⟨0, by omega⟩ from Fin.ext hi0]; exact Equiv.swap_apply_left _ _
      rw [hswap, SimpleGraph.degree_starGraph_center, Fintype.card_fin]
    · have hner : σ₀ i ≠ r := fun heq ↦
        (Fin.ne_of_val_ne hi0) (σ₀.injective (heq.trans (Equiv.swap_apply_left _ _).symm))
      rw [SimpleGraph.degree_starGraph_of_ne_center hner, Nat.cast_one]
  have hz_anti : Antitone z := fun i j hij ↦ by
    simp only [z]
    by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
    · rw [ite_eq_left hi, ite_eq_left hj]
    · rw [ite_eq_left hi, ite_eq_right hj]
      have h1 : (1 : ℕ) ≤ n - 1 := by omega
      simpa using (Nat.cast_le (α := ℝ)).mpr h1
    · exfalso; exact hi (Nat.eq_zero_of_le_zero (hj ▸ Fin.le_def.mp hij))
    · rw [ite_eq_right hi, ite_eq_right hj]
  rw [← TauCeti.decSort_comp_perm y τ, hyz, TauCeti.decSort_eq_self_of_antitone hz_anti]

/-- For any tree `G` on `n ≥ 2` vertices, its degree sequence is majorized by the degree
sequence of the star graph `starGraph r`. -/
lemma majorizedBy_starGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (r : Fin (Fintype.card V)) :
    TauCeti.MajorizedBy
      (paddedDegreeTuple G (Fintype.card V) le_rfl)
      (paddedDegreeTuple (starGraph r) (Fintype.card V) (Fintype.card_fin _).le) := by
  have hsum_x := sum_paddedDegreeTuple_isTree G hG le_rfl
  have hsum_y : ∑ i : Fin (Fintype.card V),
      paddedDegreeTuple (starGraph r) (Fintype.card V) (Fintype.card_fin _).le i =
      ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
    rw [sum_paddedDegreeTuple_isTree (starGraph r) (SimpleGraph.isTree_starGraph r) _,
      Fintype.card_fin]
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_x.trans hsum_y.symm⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k]
  set m := min k (Fintype.card V)
  have hm_le : m ≤ Fintype.card V := min_le_right k (Fintype.card V)
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · simp [hm0]
  · have hy_pref : TauCeti.prefixSum m (TauCeti.decSort
        (paddedDegreeTuple (starGraph r) (Fintype.card V) (Fintype.card_fin _).le)) =
        ((Fintype.card V + m - 2 : ℕ) : ℝ) := by
      rw [decSort_paddedDegreeTuple_starGraph hn r, TauCeti.prefixSum_def]
      set S : Finset (Fin (Fintype.card V)) :=
        Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < m
      have h0mem : (⟨0, by omega⟩ : Fin (Fintype.card V)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_pos⟩
      rw [← Finset.add_sum_erase S _ h0mem]; simp only [↓reduceIte]
      have hrest : ∑ i ∈ S.erase ⟨0, by omega⟩,
          (if i.1 = 0 then ((Fintype.card V - 1 : ℕ) : ℝ) else 1) = ((m - 1 : ℕ) : ℝ) := by
        have hc : ∑ i ∈ S.erase ⟨0, by omega⟩,
            (if i.1 = 0 then ((Fintype.card V - 1 : ℕ) : ℝ) else 1) =
            ∑ _i ∈ S.erase ⟨0, by omega⟩, (1 : ℝ) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)]
        rw [hc, Finset.sum_const, Finset.card_erase_of_mem h0mem,
          card_filter_fin_lt_local hm_le, nsmul_eq_mul, mul_one]
      rw [hrest, ← Nat.cast_add]; congr 1; omega
    rw [prefixSum_decSort_eq_sub, hsum_x, hy_pref]
    have hB_ge : ((Fintype.card V - m : ℕ) : ℝ) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m),
          TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i := by
      have h1 := Finset.card_nsmul_le_sum
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m)
        (TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl)) (1 : ℝ) fun i _ ↦ by
          rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, paddedDegreeTuple_apply]
          simp only [Fin.isLt, ↓reduceDIte]; exact_mod_cast isTree_minDegree_pos G hG hn _
      rw [card_filter_fin_ge_local hm_le, nsmul_eq_mul, mul_one] at h1; exact h1
    rw [(by omega : Fintype.card V + m - 2 = 2 * (Fintype.card V - 1) - (Fintype.card V - m)),
      Nat.cast_sub (by omega)]; linarith

/-- Among all trees `G` of a given order, the star graph maximizes `generalDegreeSum g` for any
function `g : ℝ → ℝ` convex on `[0, ∞)`. -/
theorem generalDegreeSum_le_starGraph {V : Type*} [Fintype V] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici 0) g) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) (r : Fin (Fintype.card V)) :
    generalDegreeSum g G ≤ generalDegreeSum g (starGraph r) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · obtain ⟨e⟩ := nonempty_iso_of_card_eq_one G (starGraph r) h1.symm
      ((Fintype.card_fin _).trans h1.symm)
    exact (generalDegreeSum_congr_iso g e).le
  · have hkar := (majorizedBy_starGraph G hG hn2 r).sum_comp_le_of_convexOn hg
      (paddedDegreeTuple_nonneg (starGraph r) (Fintype.card V) (Fintype.card_fin _).le)
    rwa [sum_comp_paddedDegreeTuple_card,
      sum_comp_paddedDegreeTuple_of_card_eq g (starGraph r) (Fintype.card_fin _).le
        (Fintype.card_fin _)] at hkar

/-- Among all trees `G` of a given order, the star graph maximizes `degreeEntropySum`. -/
theorem degreeEntropySum_le_starGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (r : Fin (Fintype.card V)) :
    degreeEntropySum G ≤ degreeEntropySum (starGraph r) := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · obtain ⟨e⟩ := nonempty_iso_of_card_eq_one G (starGraph r) h1.symm
      ((Fintype.card_fin _).trans h1.symm)
    exact (degreeEntropySum_congr_iso e).le
  · exact degreeEntropySum_le_of_majorizedBy (majorizedBy_starGraph G hG hn2 r)

/-- Among all trees `G` of order `n ≥ 2`, the star graph minimizes `degreeEntropy`. -/
theorem starGraph_le_degreeEntropy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hn : 2 ≤ Fintype.card V)
    (r : Fin (Fintype.card V)) :
    degreeEntropy (starGraph r) ≤ degreeEntropy G := by
  have hS := Nat.eq_sub_of_add_eq (SimpleGraph.isTree_starGraph r).card_edgeFinset
  rw [Fintype.card_fin] at hS
  exact (degreeEntropy_le_iff_degreeEntropySum_le hS
    (Nat.eq_sub_of_add_eq hG.card_edgeFinset) (by omega)).mpr
    (degreeEntropySum_le_starGraph G hG r)

/-- Among all trees `G` of a given order, `h(G) = h(starGraph r)` iff `G ≃g starGraph r`. -/
theorem degreeEntropySum_eq_starGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (r : Fin (Fintype.card V)) :
    degreeEntropySum G = degreeEntropySum (starGraph r) ↔ Nonempty (G ≃g starGraph r) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ degreeEntropySum_congr_iso e⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · exact nonempty_iso_of_card_eq_one G (starGraph r) h1.symm ((Fintype.card_fin _).trans h1.symm)
  · have hmaj := majorizedBy_starGraph G hG hn2 r
    have hdec : TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) =
        TauCeti.decSort
          (paddedDegreeTuple (starGraph r) (Fintype.card V) (Fintype.card_fin _).le) := by
      by_contra hne
      exact (degreeEntropySum_lt_of_majorizedBy hmaj hne).ne heq
    have h0 := congr_fun hdec ⟨0, by omega⟩
    rw [decSort_paddedDegreeTuple_starGraph hn2 r] at h0
    simp only [↓reduceIte, TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply,
      paddedDegreeTuple_apply, Fin.isLt, ↓reduceDIte] at h0
    set v₀ : V := (Fintype.equivFin V).symm
      (Tuple.sortDesc (paddedDegreeTuple G (Fintype.card V) le_rfl) ⟨0, by omega⟩)
    have hdeg_v0 : G.degree v₀ = Fintype.card V - 1 := Nat.cast_injective h0
    have huniv : G.IsUniversal v₀ := isUniversal_of_degree_eq_card_sub_one G hdeg_v0
    exact iso_starGraph_of_eq_starGraph
      (SimpleGraph.eq_starGraph_of_isUniversal_of_cliqueFree_three huniv
        hG.isAcyclic.cliqueFree_three) r

/-- Number of leaves (degree-`1` vertices) of a finite simple graph `G`. -/
def leafCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  #(Finset.univ.filter fun v : V ↦ G.degree v = 1)

/-- Unfolding identity for `leafCount`. -/
theorem leafCount_def {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    leafCount G = #(Finset.univ.filter fun v : V ↦ G.degree v = 1) :=
  rfl

/-- Degree sequence of `G` sorted in non-increasing order, valued in `ℕ`. -/
noncomputable def isTreeSortedDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Fin (Fintype.card V) → ℕ :=
  fun i ↦ G.degree ((Fintype.equivFin V).symm
    (Tuple.sortDesc (paddedDegreeTuple G (Fintype.card V) le_rfl) i))

/-- Casting `isTreeSortedDeg G i` to `ℝ` recovers `TauCeti.decSort` of `paddedDegreeTuple`. -/
lemma decSort_paddedDegreeTuple_eq_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i =
      (isTreeSortedDeg G i : ℝ) := by
  rw [TauCeti.decSort_eq_comp_sortDesc, Function.comp_apply, paddedDegreeTuple_apply]
  simp [isTreeSortedDeg]

/-- `isTreeSortedDeg G` is antitone. -/
lemma isTreeSortedDeg_antitone {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Antitone (isTreeSortedDeg G) := fun i j hij ↦ by
  have h := TauCeti.decSort_antitone (paddedDegreeTuple G (Fintype.card V) le_rfl) hij
  rw [decSort_paddedDegreeTuple_eq_nat, decSort_paddedDegreeTuple_eq_nat] at h
  exact Nat.cast_le.mp h

/-- Sum of `isTreeSortedDeg G` over all vertices of a tree equals `2(n - 1)`. -/
lemma sum_isTreeSortedDeg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) :
    ∑ i : Fin (Fintype.card V), isTreeSortedDeg G i = 2 * (Fintype.card V - 1) := by
  have hreal : ∑ i : Fin (Fintype.card V),
      TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i =
      ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
    rw [TauCeti.sum_decSort, sum_paddedDegreeTuple_isTree G hG le_rfl]
  simp_rw [decSort_paddedDegreeTuple_eq_nat] at hreal
  exact_mod_cast hreal

/-- Tail sum of `TauCeti.decSort` when the last `n - m` sorted degrees equal `1`. -/
lemma sum_decSort_const_tail {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ} (hm : m ≤ Fintype.card V)
    (h1 : ∀ i : Fin (Fintype.card V), ¬ i.1 < m → isTreeSortedDeg G i = 1) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m),
      TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i =
      ((Fintype.card V - m : ℕ) : ℝ) := by
  have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m),
      TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m), (1 : ℝ) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [decSort_paddedDegreeTuple_eq_nat, h1 i (Finset.mem_filter.mp hi).2, Nat.cast_one]
  rw [hc, Finset.sum_const, card_filter_fin_ge_local hm, nsmul_eq_mul, mul_one]

/-- Leaf-splitting characterization of `isTreeSortedDeg G` for a tree `G` on `n ≥ 2` vertices. -/
lemma isTreeSortedDeg_leaf_split {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    (∀ i : Fin (Fintype.card V), Fintype.card V - leafCount G ≤ i.1 →
      isTreeSortedDeg G i = 1) ∧
    (∀ i : Fin (Fintype.card V), i.1 < Fintype.card V - leafCount G →
      2 ≤ isTreeSortedDeg G i) := by
  classical
  let σ := Tuple.sortDesc (paddedDegreeTuple G (Fintype.card V) le_rfl)
  let L : Finset V := Finset.univ.filter fun v : V ↦ G.degree v = 1
  let S : Finset (Fin (Fintype.card V)) :=
    L.map ((Fintype.equivFin V).toEmbedding.trans σ.symm.toEmbedding)
  have hScard : S.card = leafCount G := by rw [Finset.card_map]; rfl
  have hS_deg : ∀ j ∈ S, isTreeSortedDeg G j = 1 := fun j hj ↦ by
    rcases Finset.mem_map.mp hj with ⟨v, hvL, rfl⟩
    change G.degree ((Fintype.equivFin V).symm (σ (σ.symm (Fintype.equivFin V v)))) = 1
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hvL).2
  have hge1 : ∀ i : Fin (Fintype.card V), 1 ≤ isTreeSortedDeg G i := fun i ↦
    isTree_minDegree_pos G hG hn _
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · by_contra hne1
    have hge2 : 2 ≤ isTreeSortedDeg G i := by have := hge1 i; omega
    have hsub : S ⊆ Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ ¬ j.1 < i.1 + 1) :=
      fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hlt ↦ by
        have h1 := hS_deg j hj
        have h2 := isTreeSortedDeg_antitone G (Fin.le_def.mpr (by omega : j.1 ≤ i.1)); omega⟩
    have hcard_le := Finset.card_le_card hsub
    rw [hScard, card_filter_fin_ge_local (by omega : i.1 + 1 ≤ Fintype.card V)] at hcard_le; omega
  · by_contra hlt2
    have hi1 : isTreeSortedDeg G i = 1 := by have := hge1 i; omega
    have hsub : Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ ¬ j.1 < i.1) ⊆ S :=
      fun j hj ↦ by
        have hij : i ≤ j := Fin.le_def.mpr (by have := (Finset.mem_filter.mp hj).2; omega)
        have hj1 : isTreeSortedDeg G j = 1 := by
          have := hge1 j; have := isTreeSortedDeg_antitone G hij; omega
        let v : V := (Fintype.equivFin V).symm (σ j)
        exact Finset.mem_map.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩, by simp [v]⟩
    have hcard_le := Finset.card_le_card hsub
    rw [hScard, card_filter_fin_ge_local i.isLt.le] at hcard_le; omega

private def pathPermToFun (n : ℕ) (i : Fin n) : Fin n :=
  if h1 : i.1 < n - 2 then ⟨i.1 + 1, by omega⟩
  else if h2 : i.1 = n - 2 then ⟨0, by omega⟩
  else ⟨n - 1, by omega⟩

private def pathPermInvFun (n : ℕ) (j : Fin n) : Fin n :=
  if h0 : j.1 = 0 then ⟨n - 2, by omega⟩
  else if hlast : j.1 = n - 1 then ⟨n - 1, by omega⟩
  else ⟨j.1 - 1, by omega⟩

private lemma pathPerm_left_inv {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    pathPermInvFun n (pathPermToFun n i) = i := by
  ext
  rcases lt_trichotomy i.1 (n - 2) with h1 | h2 | h3
  · rw [pathPermToFun, dite_eq_left h1, pathPermInvFun,
      dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]; dsimp
  · rw [pathPermToFun, dite_eq_right (by omega), dite_eq_left h2, pathPermInvFun,
      dite_eq_left rfl]; dsimp; exact h2.symm
  · have h3' : i.1 = n - 1 := by omega
    rw [pathPermToFun, dite_eq_right (by omega), dite_eq_right (by omega), pathPermInvFun,
      dite_eq_right (by dsimp; omega), dite_eq_left rfl]; dsimp; exact h3'.symm

private lemma pathPerm_right_inv {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    pathPermToFun n (pathPermInvFun n j) = j := by
  ext
  rcases eq_or_ne j.1 0 with h0 | hn0
  · rw [pathPermInvFun, dite_eq_left h0, pathPermToFun,
      dite_eq_right (by dsimp; omega), dite_eq_left rfl]; dsimp; exact h0.symm
  · rcases eq_or_ne j.1 (n - 1) with hlast | hnlast
    · rw [pathPermInvFun, dite_eq_right hn0, dite_eq_left hlast, pathPermToFun,
        dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega)]; dsimp; exact hlast.symm
    · have hlt : j.1 - 1 < n - 2 := by omega
      rw [pathPermInvFun, dite_eq_right hn0, dite_eq_right hnlast, pathPermToFun,
        dite_eq_left hlt]; dsimp; omega

/-- Non-increasing sorted degree sequence of `pathGraph n` for `n ≥ 2`. -/
lemma decSort_paddedDegreeTuple_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.decSort (paddedDegreeTuple (pathGraph n) n (Fintype.card_fin n).le) =
      fun i : Fin n ↦ if i.1 < n - 2 then 2 else 1 := by
  let y := paddedDegreeTuple (pathGraph n) n (Fintype.card_fin n).le
  let σ₀ : Fin n ≃ Fin n :=
    { toFun := pathPermToFun n, invFun := pathPermInvFun n
      left_inv := pathPerm_left_inv hn, right_inv := pathPerm_right_inv hn }
  let e := Fintype.equivFin (Fin n)
  let c : Fin (Fintype.card (Fin n)) ≃ Fin n := Fin.castOrderIso (Fintype.card_fin n)
  let τ : Fin n ≃ Fin n := σ₀.trans (e.trans c)
  let z : Fin n → ℝ := fun i : Fin n ↦ if i.1 < n - 2 then 2 else 1
  have hyz : y ∘ τ = z := by
    ext i
    simp only [Function.comp_apply, y, paddedDegreeTuple_apply, Fintype.card_fin, Fin.isLt,
      ↓reduceDIte, z]
    have hcast_eq : (⟨(τ i).1, (Fintype.card_fin n).symm ▸ (τ i).isLt⟩ :
        Fin (Fintype.card (Fin n))) = e (σ₀ i) := by ext; simp [τ, c]
    rw [hcast_eq, e.symm_apply_apply]
    change ((pathGraph n).degree (pathPermToFun n i) : ℝ) = if i.1 < n - 2 then 2 else 1
    rcases lt_trichotomy i.1 (n - 2) with h1 | h2 | h3
    · have hto : pathPermToFun n i = ⟨i.1 + 1, by omega⟩ := dite_eq_left h1
      rw [hto, degree_pathGraph_eq_two ⟨i.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)]
      simp [h1]
    · have hto : pathPermToFun n i = ⟨0, by omega⟩ := by
        rw [pathPermToFun, dite_eq_right (by omega), dite_eq_left h2]
      rw [hto, degree_pathGraph_eq_one_of_zero hn, Nat.cast_one]; simp [h2]
    · have hnot1 : ¬ i.1 < n - 2 := by omega
      have hnot2 : i.1 ≠ n - 2 := by omega
      have hto : pathPermToFun n i = ⟨n - 1, by omega⟩ := by
        rw [pathPermToFun, dite_eq_right hnot1, dite_eq_right hnot2]
      rw [hto, degree_pathGraph_eq_one_of_last hn, Nat.cast_one]; simp [hnot1]
  have hz_anti : Antitone z := fun i j hij ↦ by
    have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
    simp only [z]
    by_cases hi : i.1 < n - 2 <;> by_cases hj : j.1 < n - 2 <;> simp [hi, hj]; omega
  rw [← TauCeti.decSort_comp_perm y τ, hyz, TauCeti.decSort_eq_self_of_antitone hz_anti]

/-- For any tree `G` on `n ≥ 2` vertices, its degree sequence majorizes the degree sequence of
the path graph `pathGraph n`. -/
lemma majorizedBy_pathGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    TauCeti.MajorizedBy
      (paddedDegreeTuple (pathGraph (Fintype.card V)) (Fintype.card V) (Fintype.card_fin _).le)
      (paddedDegreeTuple G (Fintype.card V) le_rfl) := by
  classical
  have hsum_x : ∑ i : Fin (Fintype.card V),
      paddedDegreeTuple (pathGraph (Fintype.card V)) (Fintype.card V) (Fintype.card_fin _).le i =
      ((2 * (Fintype.card V - 1) : ℕ) : ℝ) := by
    rw [sum_paddedDegreeTuple_isTree (pathGraph (Fintype.card V))
      (SimpleGraph.isTree_pathGraph.mpr (by omega)) _, Fintype.card_fin]
  have hsum_y := sum_paddedDegreeTuple_isTree G hG le_rfl
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨u₁, u₂, hne12, hu₁, hu₂⟩ := hG.exists_ne_and_degree_eq_one
  have htwo_leaves : 2 ≤ leafCount G := by
    have hsub : ({u₁, u₂} : Finset V) ⊆ Finset.univ.filter (fun v : V ↦ G.degree v = 1) :=
      fun v hv ↦ by
        rcases Finset.mem_insert.mp hv with rfl | hv2
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
        · rw [Finset.mem_singleton.mp hv2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩
    have hcard := Finset.card_le_card hsub; rw [Finset.card_pair hne12] at hcard; exact hcard
  obtain ⟨hleaf_eq1, _⟩ := isTreeSortedDeg_leaf_split G hG hn
  have htail1 : ∀ i : Fin (Fintype.card V), Fintype.card V - 2 ≤ i.1 →
      isTreeSortedDeg G i = 1 := fun i hi ↦ hleaf_eq1 i (by omega)
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq]
  refine ⟨TauCeti.weaklySubmajorizedBy_def.mpr fun k ↦ ?_, hsum_x.trans hsum_y.symm⟩
  rw [← TauCeti.prefixSum_min k, ← TauCeti.prefixSum_min k]
  set m := min k (Fintype.card V)
  have hm_le : m ≤ Fintype.card V := min_le_right k (Fintype.card V)
  rcases le_or_gt m (Fintype.card V - 2) with hm_n2 | hm_gt
  · have hx_pref : TauCeti.prefixSum m (TauCeti.decSort (paddedDegreeTuple
        (pathGraph (Fintype.card V)) (Fintype.card V) (Fintype.card_fin _).le)) =
        ((2 * m : ℕ) : ℝ) := by
      rw [decSort_paddedDegreeTuple_pathGraph hn, TauCeti.prefixSum_def]
      have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m),
          (if i.1 < Fintype.card V - 2 then (2 : ℝ) else 1) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ i.1 < m), (2 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦
          ite_eq_left (lt_of_lt_of_le (Finset.mem_filter.mp hi).2 hm_n2)
      rw [hc, Finset.sum_const, card_filter_fin_lt_local hm_le, nsmul_eq_mul]; push_cast; ring
    rw [hx_pref]
    by_cases h2 : ∀ i : Fin (Fintype.card V), i.1 < m → 2 ≤ isTreeSortedDeg G i
    · rw [TauCeti.prefixSum_def]
      have h1 := Finset.card_nsmul_le_sum
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ i.1 < m)
        (TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl)) (2 : ℝ) fun i hi ↦ by
          rw [decSort_paddedDegreeTuple_eq_nat]
          exact_mod_cast h2 i (Finset.mem_filter.mp hi).2
      rw [card_filter_fin_lt_local hm_le, nsmul_eq_mul, mul_comm] at h1
      simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
    · push Not at h2
      obtain ⟨i₀, hi₀, hi₀2⟩ := h2
      have htail_m : ∀ i : Fin (Fintype.card V), ¬ i.1 < m → isTreeSortedDeg G i = 1 :=
        fun i hi ↦ le_antisymm
          ((isTreeSortedDeg_antitone G (Fin.le_def.mpr (by omega : i₀.1 ≤ i.1))).trans (by omega))
          (isTree_minDegree_pos G hG hn _)
      rw [prefixSum_decSort_eq_sub, hsum_y, sum_decSort_const_tail G hm_le htail_m]
      have hcast : ((2 * m : ℕ) : ℝ) ≤
          ((2 * (Fintype.card V - 1) : ℕ) : ℝ) - ((Fintype.card V - m : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega)]
        exact_mod_cast (by omega : 2 * m ≤ 2 * (Fintype.card V - 1) - (Fintype.card V - m))
      exact hcast
  · rw [prefixSum_decSort_eq_sub, prefixSum_decSort_eq_sub, hsum_x, hsum_y]
    have htail_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m),
        TauCeti.decSort (paddedDegreeTuple (pathGraph (Fintype.card V))
          (Fintype.card V) (Fintype.card_fin _).le) i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ ¬ i.1 < m),
        TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i :=
      Finset.sum_congr rfl fun i hi ↦ by
        have him : Fintype.card V - 2 ≤ i.1 := by have := (Finset.mem_filter.mp hi).2; omega
        rw [decSort_paddedDegreeTuple_pathGraph hn]; dsimp only
        rw [ite_eq_right (by omega), decSort_paddedDegreeTuple_eq_nat, htail1 i him, Nat.cast_one]
    rw [htail_eq]

/-- Among all trees `G` of a given order, the path graph minimizes `generalDegreeSum g` for any
function `g : ℝ → ℝ` convex on `[0, ∞)`. -/
theorem pathGraph_le_generalDegreeSum {V : Type*} [Fintype V] {g : ℝ → ℝ}
    (hg : ConvexOn ℝ (Set.Ici 0) g) (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) :
    generalDegreeSum g (pathGraph (Fintype.card V)) ≤ generalDegreeSum g G := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · obtain ⟨e⟩ := nonempty_iso_of_card_eq_one (pathGraph (Fintype.card V)) G
      ((Fintype.card_fin _).trans h1.symm) h1.symm
    exact (generalDegreeSum_congr_iso g e).le
  · have hkar := (majorizedBy_pathGraph G hG hn2).sum_comp_le_of_convexOn hg
      (paddedDegreeTuple_nonneg G (Fintype.card V) le_rfl)
    rwa [sum_comp_paddedDegreeTuple_of_card_eq g (pathGraph (Fintype.card V))
        (Fintype.card_fin _).le (Fintype.card_fin _),
      sum_comp_paddedDegreeTuple_card] at hkar

/-- Among all trees `G` of a given order, the path graph minimizes `degreeEntropySum`. -/
theorem pathGraph_le_degreeEntropySum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) :
    degreeEntropySum (pathGraph (Fintype.card V)) ≤ degreeEntropySum G := by
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · obtain ⟨e⟩ := nonempty_iso_of_card_eq_one (pathGraph (Fintype.card V)) G
      ((Fintype.card_fin _).trans h1.symm) h1.symm
    exact (degreeEntropySum_congr_iso e).le
  · exact degreeEntropySum_le_of_majorizedBy (majorizedBy_pathGraph G hG hn2)

/-- Among all trees `G` of order `n ≥ 2`, the path graph maximizes `degreeEntropy`. -/
theorem degreeEntropy_le_pathGraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) (hn : 2 ≤ Fintype.card V) :
    degreeEntropy G ≤ degreeEntropy (pathGraph (Fintype.card V)) := by
  have hP := Nat.eq_sub_of_add_eq
    (SimpleGraph.isTree_pathGraph.mpr (by omega : Fintype.card V ≠ 0)).card_edgeFinset
  rw [Fintype.card_fin] at hP
  exact (degreeEntropy_le_iff_degreeEntropySum_le
    (Nat.eq_sub_of_add_eq hG.card_edgeFinset) hP (by omega)).mpr
    (pathGraph_le_degreeEntropySum G hG)

/-- Among all trees `G` of a given order, `h(G) = h(pathGraph n)` iff `G ≃g pathGraph n`. -/
theorem degreeEntropySum_eq_pathGraph_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) :
    degreeEntropySum G = degreeEntropySum (pathGraph (Fintype.card V)) ↔
      Nonempty (G ≃g pathGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ degreeEntropySum_congr_iso e⟩
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hG.connected.nonempty
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hn2
  · exact nonempty_iso_of_card_eq_one G (pathGraph (Fintype.card V)) h1.symm
      ((Fintype.card_fin _).trans h1.symm)
  · have hmaj := majorizedBy_pathGraph G hG hn2
    have hdec : TauCeti.decSort
        (paddedDegreeTuple (pathGraph (Fintype.card V)) (Fintype.card V) (Fintype.card_fin _).le) =
        TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) := by
      by_contra hne
      exact (degreeEntropySum_lt_of_majorizedBy hmaj hne).ne heq.symm
    have hdeg_le : ∀ v : V, G.degree v ≤ 2 := fun v ↦ by
      let σ := Tuple.sortDesc (paddedDegreeTuple G (Fintype.card V) le_rfl)
      let i : Fin (Fintype.card V) := σ.symm (Fintype.equivFin V v)
      have hvi : v = (Fintype.equivFin V).symm (σ i) := by simp [i]
      have hi_eq : (G.degree v : ℝ) =
          TauCeti.decSort (paddedDegreeTuple G (Fintype.card V) le_rfl) i := by
        rw [hvi, decSort_paddedDegreeTuple_eq_nat]; rfl
      rw [← hdec, decSort_paddedDegreeTuple_pathGraph hn2] at hi_eq
      dsimp only at hi_eq
      have hle2 : (G.degree v : ℝ) ≤ 2 := by rw [hi_eq]; split_ifs <;> norm_num
      exact Nat.cast_le.mp hle2
    exact SimpleGraph.IsTree.nonempty_iso_pathGraph_of_degree_le_two hG hdeg_le

end TreeStarAndPath

end Papers.arxiv_2204_08251
