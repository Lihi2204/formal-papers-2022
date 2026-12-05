/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Scott, Paul Seymour, "Polynomial
   bounds for chromatic number. V. Excluding a tree of radius two and a complete multipartite
   graph", arXiv:2202.05557v1, https://arxiv.org/abs/2202.05557, DOI:
   https://doi.org/10.1016/j.jctb.2023.10.004. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Ramsey Bounds and Clique Trimming

This module establishes the power-type Ramsey bound, a sharpened binomial Ramsey bound for
`((d + 1) * t)`-clique-free graphs on sets of size at least `(d * t) ^ s`, and the clique-trimming
lemma yielding a large subset with linear-fraction non-neighborhoods (`arXiv:2202.05557v1`).

## Main declarations

- `choose_add_sub_one_le_pow`: binomial upper bound `(x + y - 1).choose (y - 1) ≤ x ^ y`
  for `2 ≤ x` and `1 ≤ y`.
- `exists_clique_or_indepSet_of_pow`, `exists_clique_or_indepSet_subset_of_pow`,
  `exists_indepSet_subset_of_cliqueFree_of_pow`: power-type Ramsey theorem on finite graphs and
  finite vertex subsets.
- `choose_mul_add_sub_two_add_le_pow`, `exists_indepSet_subset_of_cliqueFree_succ_mul`,
  `exists_indepSet_subset_of_cliqueFree_mul_pow`: sharpened Erdős–Szekeres binomial bound and
  independent-set extraction in `((d + 1) * t)`-clique-free graphs.
- `exists_subset_many_nonneighbors_of_cliqueFree`: clique-trimming lemma extracting `N ⊆ A` with
  `p ≤ 2 * N.card` in which every vertex has more than `p / (2 * m)` non-neighbors in `N`.

## Source correspondence

Corresponds to `main.tex`:
- : `choose_add_sub_one_le_pow`, `exists_clique_or_indepSet_of_pow`,
  `exists_clique_or_indepSet_subset_of_pow`, `exists_indepSet_subset_of_cliqueFree_of_pow`.
-  (Claim (2)): `exists_subset_many_nonneighbors_of_cliqueFree`.
- , ,  (sharpened Ramsey step under
  `K_{(d+1)t}`-freeness): `choose_mul_add_sub_two_add_le_pow`,
  `exists_indepSet_subset_of_cliqueFree_succ_mul`,
  `exists_indepSet_subset_of_cliqueFree_mul_pow`.
-/

public section

namespace Papers.arxiv_2202_05557

private lemma isNIndepSet_induce_iff {V : Type*} (G : SimpleGraph V) (s : Set V) (t : Finset s)
    (n : ℕ) : (G.induce s).IsNIndepSet n t ↔ G.IsNIndepSet n (t.map (.subtype _)) := by
  have hcompl : (G.induce s)ᶜ = Gᶜ.induce s := by ext u v; simp [Subtype.ext_iff]
  rw [← SimpleGraph.isNClique_compl, hcompl, SimpleGraph.isNClique_induce_iff,
    SimpleGraph.isNClique_compl]

/-! ### 1. Power-Type Ramsey Bound -/

section PowerRamsey

/-- For `2 ≤ x` and `1 ≤ y`, the binomial coefficient `(x + y - 1).choose (y - 1)` is bounded
above by `x ^ y`. -/
theorem choose_add_sub_one_le_pow {x y : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) :
    (x + y - 1).choose (y - 1) ≤ x ^ y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hy
  clear hy
  rw [show x + (k + 1) - 1 = x + k by omega, Nat.add_sub_cancel]
  induction k with
  | zero =>
    simp only [add_zero, Nat.choose_zero_right, zero_add, pow_one]
    omega
  | succ k ih =>
    rcases k with _ | k
    · simp only [zero_add, Nat.choose_one_right, show (1 : ℕ) + 1 = 2 from rfl, sq]
      calc x + 1 ≤ x + x := Nat.add_le_add_left (by omega) x
        _ = 2 * x := (two_mul x).symm
        _ ≤ x * x := Nat.mul_le_mul_right x hx
    · have hmul : (k + 2) * (x + (k + 2)).choose (k + 2) ≤ (k + 2) * x ^ (k + 3) := by
        have hstep : (x + (k + 2)) * (x + (k + 1)).choose (k + 1) =
            (x + (k + 2)).choose (k + 2) * (k + 2) :=
          Nat.add_one_mul_choose_eq (x + (k + 1)) (k + 1)
        have hlin : x + (k + 2) ≤ (k + 2) * x := by
          calc x + (k + 2) = x + (k + 1) + 1 := by omega
            _ ≤ x + (k + 1) * 2 := by omega
            _ ≤ x + (k + 1) * x := Nat.add_le_add_left (Nat.mul_le_mul_left (k + 1) hx) x
            _ = (k + 2) * x := by rw [Nat.add_comm, ← Nat.succ_mul]
        calc (k + 2) * (x + (k + 2)).choose (k + 2)
            = (x + (k + 2)) * (x + (k + 1)).choose (k + 1) := by rw [Nat.mul_comm, ← hstep]
          _ ≤ ((k + 2) * x) * (x + (k + 1)).choose (k + 1) := Nat.mul_le_mul_right _ hlin
          _ ≤ ((k + 2) * x) * x ^ (k + 2) := Nat.mul_le_mul_left _ ih
          _ = (k + 2) * (x * x ^ (k + 2)) := Nat.mul_assoc _ _ _
          _ = (k + 2) * x ^ (k + 3) := by rw [← pow_succ']
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos (k + 1))

/-- Every finite simple graph `G` on at least `x ^ y` vertices (with `2 ≤ x` and `1 ≤ y`)
contains either an `(x + 1)`-clique or a `y`-independent set. -/
theorem exists_clique_or_indepSet_of_pow {V : Type*} [Finite V] (G : SimpleGraph V)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hcard : x ^ y ≤ Nat.card V) :
    (∃ S : Finset V, G.IsNClique (x + 1) S) ∨ (∃ S : Finset V, G.IsNIndepSet y S) := by
  have hsymm : (x + 1 + y - 2).choose (x + 1 - 1) = (x + y - 1).choose (y - 1) := by
    have h1 : x + 1 + y - 2 = x + y - 1 := by omega
    have h2 : x + 1 - 1 = x + y - 1 - (y - 1) := by omega
    rw [h1, h2, Nat.choose_symm (by omega)]
  have hch : (x + 1 + y - 2).choose (x + 1 - 1) ≤ Nat.card V := by
    rw [hsymm]
    exact (choose_add_sub_one_le_pow hx hy).trans hcard
  exact SimpleGraph.exists_isNClique_or_isNIndepSet G (by omega) hy hch

/-- Finset-subset power-type Ramsey theorem: for any finite vertex subset `A` of cardinality at
least `x ^ y` (`2 ≤ x`, `1 ≤ y`), `A` contains either an `(x + 1)`-clique or a `y`-independent set
in `G`. -/
theorem exists_clique_or_indepSet_subset_of_pow {V : Type*} (G : SimpleGraph V) (A : Finset V)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hcard : x ^ y ≤ A.card) :
    (∃ S ⊆ A, G.IsNClique (x + 1) S) ∨ (∃ S ⊆ A, G.IsNIndepSet y S) := by
  have hcard' : x ^ y ≤ Nat.card (A : Set V) := by
    simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hcard
  rcases exists_clique_or_indepSet_of_pow (G.induce (A : Set V)) hx hy hcard' with
    ⟨S', hS'⟩ | ⟨S', hS'⟩
  · refine Or.inl ⟨S'.map (.subtype _), ?_, (G.isNClique_induce_iff _ _ _).mp hS'⟩
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
    exact u.2
  · refine Or.inr ⟨S'.map (.subtype _), ?_, (isNIndepSet_induce_iff G _ _ _).mp hS'⟩
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
    exact u.2

/-- If `G` is `(x + 1)`-clique-free and `A : Finset V` satisfies `x ^ y ≤ A.card` (`2 ≤ x`,
`1 ≤ y`), then `A` contains a `y`-independent set in `G`. -/
theorem exists_indepSet_subset_of_cliqueFree_of_pow {V : Type*} (G : SimpleGraph V) (A : Finset V)
    {x y : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hcf : G.CliqueFree (x + 1)) (hcard : x ^ y ≤ A.card) :
    ∃ S ⊆ A, G.IsNIndepSet y S := by
  rcases exists_clique_or_indepSet_subset_of_pow G A hx hy hcard with ⟨S, -, hS⟩ | hI
  · exact (hcf S hS).elim
  · exact hI

end PowerRamsey

/-! ### 2. Sharpened Binomial Ramsey Bound for `K_{(d+1)t}`-Free Graphs -/

section SharpBinomialRamsey

/-- Sharpened binomial inequality: for `2 ≤ d`, `1 ≤ t`, and `2 ≤ s`,
`((d + 1) * t + s - 2).choose (s - 1) + (s - 1) ≤ (d * t) ^ s`. -/
theorem choose_mul_add_sub_two_add_le_pow {d t s : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t) (hs : 2 ≤ s) :
    ((d + 1) * t + s - 2).choose (s - 1) + (s - 1) ≤ (d * t) ^ s := by
  induction s, hs using Nat.le_induction with
  | base =>
    simp only [Nat.add_sub_cancel, show (2 : ℕ) - 1 = 1 from rfl, Nat.choose_one_right, sq]
    have hd2 : d + 2 ≤ d * d := by
      calc d + 2 ≤ d + d := Nat.add_le_add_left hd d
        _ = 2 * d := (two_mul d).symm
        _ ≤ d * d := Nat.mul_le_mul_right d hd
    have ht2 : t ≤ t * t := Nat.le_mul_self t
    calc (d + 1) * t + 1 ≤ (d + 1) * t + t := Nat.add_le_add_left ht _
      _ = (d + 2) * t := (Nat.succ_mul (d + 1) t).symm
      _ ≤ (d * d) * (t * t) := Nat.mul_le_mul hd2 ht2
      _ = d * t * (d * t) := by ac_rfl
  | succ s hs ih =>
    set k := s - 1
    have hk : 1 ≤ k := by omega
    have h1 : (d + 1) * t + (s + 1) - 2 = (d + 1) * t + k := by omega
    have h2 : (d + 1) * t + s - 2 = (d + 1) * t + k - 1 := by omega
    have h3 : s + 1 - 1 = k + 1 := by omega
    rw [h1, h3]
    rw [h2] at ih
    have hch : ((d + 1) * t + k).choose (k + 1) ≤
        (d * t) * ((d + 1) * t + k - 1).choose k := by
      have hpos : 1 ≤ (d + 1) * t + k := by omega
      have hmul : (k + 1) * ((d + 1) * t + k).choose (k + 1) ≤
          (k + 1) * ((d * t) * ((d + 1) * t + k - 1).choose k) := by
        have hstep : ((d + 1) * t + k) * ((d + 1) * t + k - 1).choose k =
            ((d + 1) * t + k).choose (k + 1) * (k + 1) := by
          have heq := Nat.add_one_mul_choose_eq ((d + 1) * t + k - 1) k
          rwa [Nat.sub_add_cancel hpos] at heq
        have hlin : (d + 1) * t + k ≤ (k + 1) * (d * t) := by
          have hkt : t ≤ k * t := Nat.le_mul_of_pos_left t (by omega)
          have htk : k ≤ k * t := Nat.le_mul_of_pos_right k ht
          have h2kt : 2 * (k * t) ≤ k * (d * t) := by
            calc 2 * (k * t) = k * (2 * t) := by ac_rfl
              _ ≤ k * (d * t) := Nat.mul_le_mul_left k (Nat.mul_le_mul_right t hd)
          calc (d + 1) * t + k = d * t + (t + k) := by rw [Nat.add_mul, one_mul, Nat.add_assoc]
            _ ≤ d * t + (k * t + k * t) := Nat.add_le_add_left (Nat.add_le_add hkt htk) _
            _ = d * t + 2 * (k * t) := by rw [two_mul]
            _ ≤ d * t + k * (d * t) := Nat.add_le_add_left h2kt _
            _ = (k + 1) * (d * t) := by rw [Nat.succ_mul, Nat.add_comm]
        calc (k + 1) * ((d + 1) * t + k).choose (k + 1)
            = ((d + 1) * t + k) * ((d + 1) * t + k - 1).choose k := by rw [Nat.mul_comm, ← hstep]
          _ ≤ ((k + 1) * (d * t)) * ((d + 1) * t + k - 1).choose k :=
                Nat.mul_le_mul_right _ hlin
          _ = (k + 1) * ((d * t) * ((d + 1) * t + k - 1).choose k) := Nat.mul_assoc _ _ _
      exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos k)
    have hdt2 : 2 ≤ d * t := le_trans hd (Nat.le_mul_of_pos_right d (by omega))
    have hk_le : k + 1 ≤ (d * t) * k := by
      calc k + 1 ≤ k + k := Nat.add_le_add_left hk k
        _ = 2 * k := (two_mul k).symm
        _ ≤ (d * t) * k := Nat.mul_le_mul_right k hdt2
    calc ((d + 1) * t + k).choose (k + 1) + (k + 1)
        ≤ (d * t) * ((d + 1) * t + k - 1).choose k + (d * t) * k := Nat.add_le_add hch hk_le
      _ = (d * t) * (((d + 1) * t + k - 1).choose k + k) := (Nat.mul_add _ _ _).symm
      _ ≤ (d * t) * (d * t) ^ s := Nat.mul_le_mul_left _ ih
      _ = (d * t) ^ (s + 1) := (pow_succ' (d * t) s).symm

/-- If `G` is `((d + 1) * t)`-clique-free (`2 ≤ d`, `1 ≤ t`, `2 ≤ s`) and `A : Finset V` satisfies
`(d * t) ^ s ≤ A.card + (s - 1)`, then `A` contains an `s`-independent set in `G`. -/
theorem exists_indepSet_subset_of_cliqueFree_succ_mul {V : Type*} (G : SimpleGraph V)
    (A : Finset V) {d t s : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t) (hs : 2 ≤ s)
    (hcf : G.CliqueFree ((d + 1) * t)) (hcard : (d * t) ^ s ≤ A.card + (s - 1)) :
    ∃ S ⊆ A, G.IsNIndepSet s S := by
  have hdt_pos : 1 ≤ (d + 1) * t :=
    le_trans (by omega : 1 ≤ 3 * 1) (Nat.mul_le_mul (by omega) ht)
  have hch_le : ((d + 1) * t + s - 2).choose (s - 1) ≤ A.card := by
    have hbin := choose_mul_add_sub_two_add_le_pow hd ht hs
    omega
  have hsymm :
      ((d + 1) * t + s - 2).choose ((d + 1) * t - 1) = ((d + 1) * t + s - 2).choose (s - 1) := by
    have hsub : (d + 1) * t - 1 = (d + 1) * t + s - 2 - (s - 1) := by omega
    rw [hsub, Nat.choose_symm (by omega)]
  have hcard' : ((d + 1) * t + s - 2).choose ((d + 1) * t - 1) ≤ Nat.card (A : Set V) := by
    rw [hsymm]
    simpa [Nat.card_coe_set_eq, Set.ncard_coe_finset] using hch_le
  rcases SimpleGraph.exists_isNClique_or_isNIndepSet (G.induce (A : Set V)) hdt_pos (by omega)
      hcard' with ⟨S', hS'⟩ | ⟨S', hS'⟩
  · exact (hcf (S'.map (.subtype _)) ((G.isNClique_induce_iff _ _ _).mp hS')).elim
  · refine ⟨S'.map (.subtype _), ?_, (isNIndepSet_induce_iff G _ _ _).mp hS'⟩
    intro v hv
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hv
    exact u.2

/-- If `G` is `((d + 1) * t)`-clique-free (`2 ≤ d`, `1 ≤ t`) and `A : Finset V` satisfies
`(d * t) ^ s ≤ A.card`, then `A` contains an `s`-independent set in `G`. -/
theorem exists_indepSet_subset_of_cliqueFree_mul_pow {V : Type*} (G : SimpleGraph V)
    (A : Finset V) {d t s : ℕ} (hd : 2 ≤ d) (ht : 1 ≤ t)
    (hcf : G.CliqueFree ((d + 1) * t)) (hcard : (d * t) ^ s ≤ A.card) :
    ∃ S ⊆ A, G.IsNIndepSet s S := by
  rcases s with _ | _ | s
  · exact ⟨∅, Finset.empty_subset A, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · have hpos : 0 < A.card := by
      have h2 : 2 ≤ d * t := le_trans hd (Nat.le_mul_of_pos_right d (by omega))
      rw [pow_one] at hcard
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, by simp [SimpleGraph.isNIndepSet_iff]⟩
  · exact exists_indepSet_subset_of_cliqueFree_succ_mul G A hd ht (by omega) hcf (by omega)

end SharpBinomialRamsey

/-! ### 3. Clique Trimming with Linear-Fraction Non-Neighborhoods -/

section CliqueTrimming

/-- Clique-trimming lemma: if `G` is `m`-clique-free (`1 ≤ m`) and `A : Finset V` satisfies
`p ≤ A.card` with `2 * m ^ 2 ≤ p`, then there exists `N ⊆ A` with `p ≤ 2 * N.card` such that
every `v ∈ N` has strictly more than `p / (2 * m)` non-neighbors in `N`, expressed in integer form
as `p < 2 * m * ({u : V | u ∈ N ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard`. -/
theorem exists_subset_many_nonneighbors_of_cliqueFree {V : Type*}
    (G : SimpleGraph V) (A : Finset V) {m p : ℕ}
    (hm : 1 ≤ m) (hcf : G.CliqueFree m) (hpA : p ≤ A.card) (hmp : 2 * m ^ 2 ≤ p) :
    ∃ N ⊆ A, p ≤ 2 * N.card ∧
      ∀ v ∈ N, p < 2 * m * ({u : V | u ∈ N ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard := by
  classical
  let bad (Y : Finset V) : Finset V :=
    A.filter (fun u ↦ u ∉ Y ∧ ∃ y ∈ Y, ¬ G.Adj u y)
  let ℱ : Finset (Finset V) :=
    A.powerset.filter (fun Y ↦ G.IsClique (Y : Set V) ∧ 2 * m * (bad Y).card ≤ Y.card * p)
  have hEmpty : (∅ : Finset V) ∈ ℱ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset A), ?_, ?_⟩
    · simp
    · have hbad0 : bad ∅ = ∅ := by
        ext u
        simp [bad]
      simp [hbad0]
  obtain ⟨Y, hYℱ, hYmax⟩ := Finset.exists_max_image ℱ Finset.card ⟨∅, hEmpty⟩
  have hYmem := Finset.mem_filter.mp hYℱ
  have hYA : Y ⊆ A := Finset.mem_powerset.mp hYmem.1
  have hYcl : G.IsClique (Y : Set V) := hYmem.2.1
  have hYbad : 2 * m * (bad Y).card ≤ Y.card * p := hYmem.2.2
  have hYlt : Y.card < m := by
    by_contra hge
    push Not at hge
    obtain ⟨Y₀, hY₀Y, hY₀card⟩ := Finset.exists_subset_card_eq hge
    exact hcf Y₀ ⟨hYcl.subset (Finset.coe_subset.mpr hY₀Y), hY₀card⟩
  let N : Finset V := A.filter (fun u ↦ u ∉ Y ∧ ∀ y ∈ Y, G.Adj u y)
  have hNA : N ⊆ A := Finset.filter_subset _ A
  have hcard_part : A.card = N.card + Y.card + (bad Y).card := by
    have hdisjNY : Disjoint N Y := Finset.disjoint_left.mpr fun u huN huY ↦
      (Finset.mem_filter.mp huN).2.1 huY
    have hdisjNYM : Disjoint (N ∪ Y) (bad Y) := by
      refine Finset.disjoint_left.mpr fun u huNY huM ↦ ?_
      have huM' := (Finset.mem_filter.mp huM).2
      rcases Finset.mem_union.mp huNY with huN | huY
      · obtain ⟨y, hyY, hnot⟩ := huM'.2
        exact hnot ((Finset.mem_filter.mp huN).2.2 y hyY)
      · exact huM'.1 huY
    have hunion : (N ∪ Y) ∪ bad Y = A := by
      ext u
      simp only [Finset.mem_union]
      constructor
      · rintro ((huN | huY) | huM)
        · exact hNA huN
        · exact hYA huY
        · exact (Finset.mem_filter.mp huM).1
      · intro huA
        by_cases huY : u ∈ Y
        · exact Or.inl (Or.inr huY)
        · by_cases hall : ∀ y ∈ Y, G.Adj u y
          · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨huA, huY, hall⟩))
          · push Not at hall
            exact Or.inr (Finset.mem_filter.mpr ⟨huA, huY, hall⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisjNYM, Finset.card_union_of_disjoint hdisjNY]
  have hYM_le : 2 * (Y.card + (bad Y).card) ≤ p := by
    have hYle : Y.card ≤ m - 1 := by omega
    have h2m : 2 * m * (Y.card + (bad Y).card) ≤ m * p := by
      have hstep1 : 2 * m * (Y.card + (bad Y).card) ≤ Y.card * (2 * m + p) := by
        calc 2 * m * (Y.card + (bad Y).card)
            = 2 * m * Y.card + 2 * m * (bad Y).card := Nat.mul_add _ _ _
          _ ≤ 2 * m * Y.card + Y.card * p := Nat.add_le_add_left hYbad _
          _ = Y.card * (2 * m + p) := by rw [Nat.mul_add, Nat.mul_comm (2 * m)]
      have hstep2 : (m - 1) * (2 * m + p) ≤ m * p := by
        have hsum : (m - 1) * (2 * m + p) + (2 * m + p) = 2 * m ^ 2 + m * p := by
          calc (m - 1) * (2 * m + p) + (2 * m + p)
              = (m - 1 + 1) * (2 * m + p) := (Nat.succ_mul (m - 1) (2 * m + p)).symm
            _ = m * (2 * m + p) := by rw [Nat.sub_add_cancel hm]
            _ = 2 * m ^ 2 + m * p := by rw [Nat.mul_add, sq]; ac_rfl
        omega
      exact hstep1.trans ((Nat.mul_le_mul_right _ hYle).trans hstep2)
    have hmul : m * (2 * (Y.card + (bad Y).card)) ≤ m * p := by
      calc m * (2 * (Y.card + (bad Y).card))
          = 2 * m * (Y.card + (bad Y).card) := by ac_rfl
        _ ≤ m * p := h2m
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  refine ⟨N, hNA, by omega, fun v hvN ↦ ?_⟩
  have hvN' := Finset.mem_filter.mp hvN
  have hvA : v ∈ A := hvN'.1
  have hvY : v ∉ Y := hvN'.2.1
  have hvAdj : ∀ y ∈ Y, G.Adj v y := hvN'.2.2
  let Y' : Finset V := insert v Y
  have hY'A : Y' ⊆ A := Finset.insert_subset_iff.mpr ⟨hvA, hYA⟩
  have hY'cl : G.IsClique (Y' : Set V) := by
    rw [Finset.coe_insert]
    exact hYcl.insert fun y hy _ ↦ hvAdj y hy
  have hY'card : Y'.card = Y.card + 1 := Finset.card_insert_of_notMem hvY
  have hY'not : Y' ∉ ℱ := fun hmem ↦ by
    have hle := hYmax Y' hmem
    omega
  have hY'gt : Y'.card * p < 2 * m * (bad Y').card := by
    by_contra hle
    push Not at hle
    exact hY'not (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY'A, hY'cl, hle⟩)
  have hbad_sub : bad Y' ⊆ bad Y ∪ N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u) := by
    intro u hu
    have hu' := Finset.mem_filter.mp hu
    have huA : u ∈ A := hu'.1
    have huY' : u ∉ Y' := hu'.2.1
    have huv : u ≠ v := fun h ↦ huY' (h ▸ Finset.mem_insert_self v Y)
    have huY : u ∉ Y := fun h ↦ huY' (Finset.mem_insert_of_mem h)
    obtain ⟨y, hyY', hnotAdj⟩ := hu'.2.2
    rw [Finset.mem_union]
    by_cases hall : ∀ y' ∈ Y, G.Adj u y'
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨huA, huY, hall⟩, huv, ?_⟩
      rcases Finset.mem_insert.mp hyY' with rfl | hyY
      · exact fun hadj ↦ hnotAdj hadj.symm
      · exact (hnotAdj (hall y hyY)).elim
    · left
      push Not at hall
      exact Finset.mem_filter.mpr ⟨huA, huY, hall⟩
  have hbad_card :
      (bad Y').card ≤ (bad Y).card + (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card :=
    (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
  have hchain : Y.card * p + p <
      Y.card * p + 2 * m * (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card := by
    calc Y.card * p + p = (Y.card + 1) * p := (Nat.succ_mul Y.card p).symm
      _ = Y'.card * p := by rw [hY'card]
      _ < 2 * m * (bad Y').card := hY'gt
      _ ≤ 2 * m * ((bad Y).card + (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card) :=
          Nat.mul_le_mul_left _ hbad_card
      _ = 2 * m * (bad Y).card +
          2 * m * (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card := Nat.mul_add _ _ _
      _ ≤ Y.card * p + 2 * m * (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card :=
          Nat.add_le_add_right hYbad _
  have hnc : ({u : V | u ∈ N ∧ u ≠ v ∧ ¬ G.Adj v u} : Set V).ncard =
      (N.filter (fun u ↦ u ≠ v ∧ ¬ G.Adj v u)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext u
    simp
  rw [hnc]
  omega

end CliqueTrimming

end Papers.arxiv_2202_05557
