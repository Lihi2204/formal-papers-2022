module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Łuczak, Joanna Polcyn, Zahra Rahimi,
   "On the restricted size Ramsey number for a pair of cycles", arXiv:2208.08350,
   https://arxiv.org/abs/2208.08350, DOI: https://doi.org/10.1016/j.disc.2024.113891. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08350.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Papers.arxiv_2208_08350.FitRandom

/-!
# Construction of `n`-Fit Graphs via Two-Stage Degree Adjustment

This module completes the Section 3 construction of `n`-fit pseudorandom graphs `\tilde{G}_n` on
`2 * n - 1` vertices for all sufficiently large `n`. Starting from a binomial seed graph `\hat{G}`
satisfying `IsPreFit n \hat{G}`, we adjust vertex degrees in two stages while keeping the maximum
edit degree bounded by `136 * n ^ 0.6`:

1. **Stage 1 (`stage1_prune`)**: Greedily delete surplus edges incident to vertices of degree
   exceeding `n + 1`, always choosing a neighbor of low edit degree (`≤ 6 * n ^ 0.6`), producing
   `\hat{G}_1 = \hat{G} \setminus E'_1` with maximum degree at most `n + 1`, minimum degree at
   least `n - 8 * n ^ 0.6`, and Stage-1 edit degree at most `7 * n ^ 0.6`.
2. **Stage 2 (`stage2_switch`)**: Repeatedly perform 2-for-1 edge switches (deleting an edge
   `w'w''` between low-edit-degree non-neighbors and adding `v'w', v''w''`), reducing the even
   total degree deficit by `2` per step until every vertex attains its exact target degree (`n + 1`
   when `n` is odd, and `n + 1` on `2 * n - 2` vertices plus `n + 2` on one vertex when `n` is
   even), while bounding Stage-2 edit degree so total edit degree never exceeds `136 * n ^ 0.6`.

## Main declarations

- `Papers.arxiv_2208_08350.exists_isNFit`: existence of an `n`-fit graph on `Fin (2 * n - 1)` for
  all sufficiently large `n`, proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2208.08350v1`):
  - Section 3, Lemma 3.2 and Figure 3.1 (lines 305–403): `exists_isNFit`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2208_08350

open Finset SimpleGraph

/-! ### 1. Single-Edge Subgraph Algebra and Heavy-Vertex Counting -/

section EdgeAlgebra

private def edgeGraph {V : Type*} (u v : V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun p ↦ Or.inr ⟨p.2, p.1⟩)
    (fun p ↦ Or.inl ⟨p.2, p.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
private lemma edgeGraph_adj {V : Type*} (u v a b : V) :
    (edgeGraph u v).Adj a b ↔ a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) :=
  Iff.rfl

private instance instDecidableRelEdgeGraph {V : Type*} [DecidableEq V] (u v : V) :
    DecidableRel (edgeGraph u v).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))))

private lemma edgeGraph_le_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    edgeGraph u v ≤ G := by
  rintro a b ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact h
  · exact h.symm

private lemma degree_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂) (x : V)
    [Fintype (G₁.neighborSet x)] [Fintype (G₂.neighborSet x)] :
    G₁.degree x = G₂.degree x := by
  subst h; congr 1; exact Subsingleton.elim _ _

private lemma card_edgeFinset_eq_of_eq {V : Type*} {G₁ G₂ : SimpleGraph V} (h : G₁ = G₂)
    [Fintype G₁.edgeSet] [Fintype G₂.edgeSet] :
    #G₁.edgeFinset = #G₂.edgeFinset := by
  subst h
  exact congrArg Finset.card (Finset.ext fun e ↦ by simp [mem_edgeFinset])

private lemma degree_sup_le {V : Type*} [Fintype V] (G₁ G₂ : SimpleGraph V)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] [DecidableRel (G₁ ⊔ G₂).Adj] (x : V) :
    (G₁ ⊔ G₂).degree x ≤ G₁.degree x + G₂.degree x := by
  classical
  have heq : (G₁ ⊔ G₂).neighborFinset x = G₁.neighborFinset x ∪ G₂.neighborFinset x := by
    ext y; simp [mem_neighborFinset]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, heq]
  exact card_union_le _ _

private lemma degree_sdiff_add_degree {V : Type*} [Fintype V]
    {G D : SimpleGraph V} (hDG : D ≤ G) [DecidableRel G.Adj] [DecidableRel D.Adj]
    [DecidableRel (G \ D).Adj] (x : V) :
    (G \ D).degree x + D.degree x = G.degree x := by
  classical
  have hunion : (G \ D).neighborFinset x ∪ D.neighborFinset x = G.neighborFinset x := by
    ext y; simp only [mem_union, mem_neighborFinset, sdiff_adj]
    exact ⟨fun h ↦ h.elim And.left fun hy ↦ hDG hy, fun hy ↦ by by_cases hd : D.Adj x y <;> tauto⟩
  have hdisj : Disjoint ((G \ D).neighborFinset x) (D.neighborFinset x) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    rw [mem_neighborFinset, sdiff_adj] at h1
    rw [mem_neighborFinset] at h2
    exact h1.2 h2
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← card_union_of_disjoint hdisj, hunion]

private lemma card_edgeSet_sup_edgeGraph_eq {V : Type*} [Finite V]
    {D : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ D.Adj u v) :
    (D ⊔ edgeGraph u v).edgeSet.ncard = D.edgeSet.ncard + 1 := by
  have heq : (D ⊔ edgeGraph u v).edgeSet = insert s(u, v) D.edgeSet := by
    ext e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, Set.mem_insert_iff, sup_adj, edgeGraph_adj, Sym2.eq_iff]
      refine ⟨fun h ↦ h.elim Or.inr fun ⟨_, hpair⟩ ↦ Or.inl hpair, fun h ↦ ?_⟩
      rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | hd
      · exact Or.inr ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl hd
  have hnot : s(u, v) ∉ D.edgeSet := by simpa [mem_edgeSet] using hnadj
  rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]

private lemma card_edgeSet_sup_edgeGraph_le {V : Type*} [Finite V]
    (M : SimpleGraph V) (u v : V) :
    (M ⊔ edgeGraph u v).edgeSet.ncard ≤ M.edgeSet.ncard + 1 := by
  have hsub : (M ⊔ edgeGraph u v).edgeSet ⊆ insert s(u, v) M.edgeSet := by
    intro e; induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_edgeSet, Set.mem_insert_iff, sup_adj, edgeGraph_adj, Sym2.eq_iff]
      exact fun h ↦ h.elim Or.inr fun ⟨_, hp⟩ ↦ Or.inl hp
  exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_insert_le _ _)

private lemma degree_sdiff_edgeGraph {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (hadj : H.Adj u v) [DecidableRel H.Adj]
    [DecidableRel (H \ edgeGraph u v).Adj] (x : V) :
    (H \ edgeGraph u v).degree x = if x = u ∨ x = v then H.degree x - 1 else H.degree x := by
  have huv : u ≠ v := H.ne_of_adj hadj
  by_cases hxu : x = u
  · subst hxu
    have hnb : (H \ edgeGraph x v).neighborFinset x = (H.neighborFinset x).erase v := by
      ext y; simp only [mem_neighborFinset, sdiff_adj, edgeGraph_adj, mem_erase]
      refine ⟨fun ⟨hy, hn⟩ ↦ ⟨fun hyv ↦ hn ⟨hyv ▸ huv, Or.inl ⟨trivial, hyv⟩⟩, hy⟩,
        fun ⟨hyv, hy⟩ ↦ ⟨hy, ?_⟩⟩
      rintro ⟨_, ⟨_, rfl⟩ | ⟨hxv, rfl⟩⟩
      · exact hyv rfl
      · exact huv hxv
    simp only [true_or, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb,
      card_erase_of_mem ((mem_neighborFinset H x v).mpr hadj)]
  · by_cases hxv : x = v
    · subst hxv
      have hnb : (H \ edgeGraph u x).neighborFinset x = (H.neighborFinset x).erase u := by
        ext y; simp only [mem_neighborFinset, sdiff_adj, edgeGraph_adj, mem_erase]
        refine ⟨fun ⟨hy, hn⟩ ↦ ⟨fun hyu ↦ hn ⟨hyu ▸ huv.symm, Or.inr ⟨trivial, hyu⟩⟩, hy⟩,
          fun ⟨hyu, hy⟩ ↦ ⟨hy, ?_⟩⟩
        rintro ⟨_, ⟨hvu, _⟩ | ⟨_, rfl⟩⟩
        · exact huv hvu.symm
        · exact hyu rfl
      simp only [hxu, or_true, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb,
        card_erase_of_mem ((mem_neighborFinset H x u).mpr hadj.symm)]
    · have hnb : (H \ edgeGraph u v).neighborFinset x = H.neighborFinset x := by
        ext y; simp only [mem_neighborFinset, sdiff_adj, edgeGraph_adj]
        exact ⟨And.left, fun hy ↦ ⟨hy, fun ⟨_, hp⟩ ↦ hp.elim (fun h ↦ hxu h.1) (fun h ↦ hxv h.1)⟩⟩
      simp only [hxu, hxv, or_self, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb]

private lemma degree_sup_edgeGraph_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {u v : V} (huv : u ≠ v) (hnadj : ¬ H.Adj u v)
    [DecidableRel H.Adj] [DecidableRel (H ⊔ edgeGraph u v).Adj] (x : V) :
    (H ⊔ edgeGraph u v).degree x = if x = u ∨ x = v then H.degree x + 1 else H.degree x := by
  by_cases hxu : x = u
  · subst hxu
    have hnb : (H ⊔ edgeGraph x v).neighborFinset x = insert v (H.neighborFinset x) := by
      ext y; simp only [mem_neighborFinset, sup_adj, edgeGraph_adj, mem_insert]
      refine ⟨fun h ↦ h.elim Or.inr fun ⟨_, hp⟩ ↦ ?_, fun h ↦ ?_⟩
      · rcases hp with ⟨_, rfl⟩ | ⟨hxv, _⟩
        · exact Or.inl rfl
        · exact (huv hxv).elim
      · rcases h with rfl | hy
        · exact Or.inr ⟨huv, Or.inl ⟨trivial, rfl⟩⟩
        · exact Or.inl hy
    have hnot : v ∉ H.neighborFinset x := by rwa [mem_neighborFinset]
    simp only [true_or, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb,
      card_insert_of_notMem hnot]
  · by_cases hxv : x = v
    · subst hxv
      have hnb : (H ⊔ edgeGraph u x).neighborFinset x = insert u (H.neighborFinset x) := by
        ext y; simp only [mem_neighborFinset, sup_adj, edgeGraph_adj, mem_insert]
        refine ⟨fun h ↦ h.elim Or.inr fun ⟨_, hp⟩ ↦ ?_, fun h ↦ ?_⟩
        · rcases hp with ⟨hvu, _⟩ | ⟨_, rfl⟩
          · exact (huv hvu.symm).elim
          · exact Or.inl rfl
        · rcases h with rfl | hy
          · exact Or.inr ⟨huv.symm, Or.inr ⟨trivial, rfl⟩⟩
          · exact Or.inl hy
      have hnot : u ∉ H.neighborFinset x := by
        rw [mem_neighborFinset]; exact fun h ↦ hnadj h.symm
      simp only [hxu, or_true, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb,
        card_insert_of_notMem hnot]
    · have hnb : (H ⊔ edgeGraph u v).neighborFinset x = H.neighborFinset x := by
        ext y; simp only [mem_neighborFinset, sup_adj, edgeGraph_adj]
        exact ⟨fun h ↦ h.elim id fun ⟨_, hp⟩ ↦ hp.elim (fun h ↦ (hxu h.1).elim)
          (fun h ↦ (hxv h.1).elim), Or.inl⟩
      simp only [hxu, hxv, or_self, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb]

private lemma degree_sup_edgeGraph_le {V : Type*} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V) (u v : V) [DecidableRel M.Adj] [DecidableRel (M ⊔ edgeGraph u v).Adj]
    (x : V) :
    (M ⊔ edgeGraph u v).degree x ≤ if x = u ∨ x = v then M.degree x + 1 else M.degree x := by
  by_cases hxu : x = u
  · subst hxu
    have hsub : (M ⊔ edgeGraph x v).neighborFinset x ⊆ insert v (M.neighborFinset x) := by
      intro y; simp only [mem_neighborFinset, sup_adj, edgeGraph_adj, mem_insert]
      rintro (hm | ⟨hne, ⟨_, rfl⟩ | ⟨hxv, rfl⟩⟩)
      · exact Or.inr hm
      · exact Or.inl rfl
      · exact (hne rfl).elim
    simp only [true_or, ↓reduceIte, ← card_neighborFinset_eq_degree]
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · by_cases hxv : x = v
    · subst hxv
      have hsub : (M ⊔ edgeGraph u x).neighborFinset x ⊆ insert u (M.neighborFinset x) := by
        intro y; simp only [mem_neighborFinset, sup_adj, edgeGraph_adj, mem_insert]
        rintro (hm | ⟨hne, ⟨hvu, rfl⟩ | ⟨_, rfl⟩⟩)
        · exact Or.inr hm
        · exact (hne rfl).elim
        · exact Or.inl rfl
      simp only [hxu, or_true, ↓reduceIte, ← card_neighborFinset_eq_degree]
      exact (card_le_card hsub).trans (card_insert_le _ _)
    · have hnb : (M ⊔ edgeGraph u v).neighborFinset x = M.neighborFinset x := by
        ext y; simp only [mem_neighborFinset, sup_adj, edgeGraph_adj]
        exact ⟨fun h ↦ h.elim id fun ⟨_, hp⟩ ↦ hp.elim (fun h ↦ (hxu h.1).elim)
          (fun h ↦ (hxv h.1).elim), Or.inl⟩
      simp only [hxu, hxv, or_self, ↓reduceIte, ← card_neighborFinset_eq_degree, hnb, le_rfl]

private lemma card_heavy_le {V : Type*} [Fintype V] (D : SimpleGraph V) [DecidableRel D.Adj]
    {B E : ℝ} (hB : 0 < B) (hE : (#D.edgeFinset : ℝ) ≤ E) :
    (#(univ.filter fun x : V ↦ B < (D.degree x : ℝ)) : ℝ) ≤ 2 * E / B := by
  let Heavy := univ.filter fun x : V ↦ B < (D.degree x : ℝ)
  rw [le_div_iff₀ hB]
  have h1 : (#Heavy : ℝ) * B ≤ ∑ x ∈ Heavy, (D.degree x : ℝ) := by
    calc (#Heavy : ℝ) * B = ∑ _x ∈ Heavy, B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ Heavy, (D.degree x : ℝ) := sum_le_sum fun x hx ↦ (mem_filter.mp hx).2.le
  have h2 : ∑ x ∈ Heavy, (D.degree x : ℝ) ≤ ∑ x : V, (D.degree x : ℝ) :=
    sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
  have h3 : ∑ x : V, (D.degree x : ℝ) = 2 * (#D.edgeFinset : ℝ) := by
    exact_mod_cast D.sum_degrees_eq_twice_card_edges
  linarith

end EdgeAlgebra

/-! ### 2. Perturbation Bounds via an Edit Graph `Δ` -/

section Perturbation

private def AdjDiffLe {V : Type*} (G H Δ : SimpleGraph V) : Prop :=
  ∀ ⦃x y : V⦄, (G.Adj x y ↔ H.Adj x y) ∨ Δ.Adj x y

private lemma adjDiffLe_refl {V : Type*} (G : SimpleGraph V) : AdjDiffLe G G ⊥ :=
  fun _ _ ↦ Or.inl Iff.rfl

private lemma adjDiffLe_sdiff {V : Type*} (G D : SimpleGraph V) : AdjDiffLe G (G \ D) D := by
  intro x y
  by_cases hd : D.Adj x y
  · exact Or.inr hd
  · exact Or.inl ⟨fun hg ↦ by rw [sdiff_adj]; exact ⟨hg, hd⟩,
      fun h ↦ by rw [sdiff_adj] at h; exact h.1⟩

private lemma adjDiffLe_trans {V : Type*} {G H₁ H₂ Δ₁ Δ₂ : SimpleGraph V}
    (h1 : AdjDiffLe G H₁ Δ₁) (h2 : AdjDiffLe H₁ H₂ Δ₂) :
    AdjDiffLe G H₂ (Δ₁ ⊔ Δ₂) := by
  intro x y
  rcases h1 (x := x) (y := y) with heq1 | hd1
  · rcases h2 (x := x) (y := y) with heq2 | hd2
    · exact Or.inl (heq1.trans heq2)
    · exact Or.inr (Or.inr hd2)
  · exact Or.inr (Or.inl hd1)

private lemma adjDiffLe_sdiff_edgeGraph {V : Type*} {G H M : SimpleGraph V}
    (h : AdjDiffLe G H M) (u v : V) :
    AdjDiffLe G (H \ edgeGraph u v) (M ⊔ edgeGraph u v) :=
  adjDiffLe_trans h (adjDiffLe_sdiff H (edgeGraph u v))

private lemma adjDiffLe_sup_edgeGraph {V : Type*} {G H M : SimpleGraph V}
    (h : AdjDiffLe G H M) (u v : V) :
    AdjDiffLe G (H ⊔ edgeGraph u v) (M ⊔ edgeGraph u v) := by
  refine adjDiffLe_trans h fun x y ↦ ?_
  by_cases he : (edgeGraph u v).Adj x y
  · exact Or.inr he
  · exact Or.inl ⟨Or.inl, fun hsup ↦ hsup.elim id fun h' ↦ (he h').elim⟩

private lemma card_sdiff_common_neighbors_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H Δ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel Δ.Adj]
    (hdiff : AdjDiffLe G H Δ) (v w : V) :
    #(H.neighborFinset v ∩ H.neighborFinset w) ≤
      #(G.neighborFinset v ∩ G.neighborFinset w) + Δ.degree v + Δ.degree w := by
  let A := H.neighborFinset v ∩ H.neighborFinset w
  let C := G.neighborFinset v ∩ G.neighborFinset w
  have hsub : A \ C ⊆ Δ.neighborFinset v ∪ Δ.neighborFinset w := by
    intro x hx
    simp only [A, C, mem_sdiff, mem_inter, mem_neighborFinset, mem_union] at hx ⊢
    rcases hdiff (x := v) (y := x) with hvx | hdv
    · rcases hdiff (x := w) (y := x) with hwx | hdw
      · exact (hx.2 ⟨hvx.mpr hx.1.1, hwx.mpr hx.1.2⟩).elim
      · exact Or.inr hdw
    · exact Or.inl hdv
  have hpart : #A = #(A ∩ C) + #(A \ C) := (card_inter_add_card_sdiff A C).symm
  have h1 : #(A ∩ C) ≤ #C := card_le_card inter_subset_right
  have h2 : #(A \ C) ≤ Δ.degree v + Δ.degree w := by
    calc #(A \ C) ≤ #(Δ.neighborFinset v ∪ Δ.neighborFinset w) := card_le_card hsub
      _ ≤ #(Δ.neighborFinset v) + #(Δ.neighborFinset w) := card_union_le _ _
      _ = Δ.degree v + Δ.degree w := by
          rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
  dsimp only [A, C] at hpart h1 h2
  omega

private lemma abs_common_neighbors_sub_le {V : Type*} [Fintype V] [DecidableEq V]
    {G H Δ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel Δ.Adj]
    (hdiff : AdjDiffLe G H Δ) {v w : V} {B : ℝ}
    (hv : (Δ.degree v : ℝ) ≤ B) (hw : (Δ.degree w : ℝ) ≤ B) :
    |(#(H.neighborFinset v ∩ H.neighborFinset w) : ℝ) -
      (#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ)| ≤ 2 * B := by
  have hsym : AdjDiffLe H G Δ := fun x y ↦ (hdiff (x := x) (y := y)).elim (Or.inl ∘ Iff.symm) Or.inr
  have h1 : (#(H.neighborFinset v ∩ H.neighborFinset w) : ℝ) ≤
      (#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) + (Δ.degree v : ℝ) + (Δ.degree w : ℝ) := by
    exact_mod_cast card_sdiff_common_neighbors_le hdiff v w
  have h2 : (#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) ≤
      (#(H.neighborFinset v ∩ H.neighborFinset w) : ℝ) + (Δ.degree v : ℝ) + (Δ.degree w : ℝ) := by
    exact_mod_cast card_sdiff_common_neighbors_le hsym v w
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma card_interedges_le_sum_degree {V : Type*} [Fintype V]
    (Δ : SimpleGraph V) [DecidableRel Δ.Adj] (S T : Finset V) :
    #(Δ.interedges S T) ≤ ∑ x ∈ S, Δ.degree x := by
  classical
  let f : V → V ↪ V × V := fun x ↦ ⟨fun y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : Δ.interedges S T ⊆ S.biUnion fun x ↦ (Δ.neighborFinset x).map (f x) := by
    rintro ⟨x, y⟩ hp
    rw [mem_interedges_iff] at hp
    exact mem_biUnion.mpr ⟨x, hp.1, mem_map.mpr ⟨y, (mem_neighborFinset Δ x y).mpr hp.2.2, rfl⟩⟩
  have hdisj : (S : Set V).PairwiseDisjoint (fun x ↦ (Δ.neighborFinset x).map (f x)) := by
    intro x _ x' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    obtain ⟨_, _, hp1⟩ := mem_map.mp h1
    obtain ⟨_, _, hp2⟩ := mem_map.mp h2
    exact hne ((Prod.mk.inj hp1).1.trans (Prod.mk.inj hp2).1.symm)
  calc #(Δ.interedges S T)
      ≤ #(S.biUnion fun x ↦ (Δ.neighborFinset x).map (f x)) := card_le_card hsub
    _ = ∑ x ∈ S, #((Δ.neighborFinset x).map (f x)) := card_biUnion hdisj
    _ = ∑ x ∈ S, Δ.degree x :=
        sum_congr rfl fun x _ ↦ by rw [card_map, card_neighborFinset_eq_degree]

private lemma abs_interedges_sub_le {V : Type*} [Fintype V]
    {G H Δ : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel Δ.Adj]
    (hdiff : AdjDiffLe G H Δ) {S T : Finset V} {B : ℝ}
    (hdeg : ∀ x ∈ S, (Δ.degree x : ℝ) ≤ B) :
    |(#(H.interedges S T) : ℝ) - (#(G.interedges S T) : ℝ)| ≤ (#S : ℝ) * B := by
  classical
  have hsdiff1 : H.interedges S T \ G.interedges S T ⊆ Δ.interedges S T := by
    rintro ⟨x, y⟩ hp
    simp only [mem_sdiff, mem_interedges_iff] at hp ⊢
    rcases hdiff (x := x) (y := y) with heq | hd
    · exact (hp.2 ⟨hp.1.1, hp.1.2.1, heq.mpr hp.1.2.2⟩).elim
    · exact ⟨hp.1.1, hp.1.2.1, hd⟩
  have hsdiff2 : G.interedges S T \ H.interedges S T ⊆ Δ.interedges S T := by
    rintro ⟨x, y⟩ hp
    simp only [mem_sdiff, mem_interedges_iff] at hp ⊢
    rcases hdiff (x := x) (y := y) with heq | hd
    · exact (hp.2 ⟨hp.1.1, hp.1.2.1, heq.mp hp.1.2.2⟩).elim
    · exact ⟨hp.1.1, hp.1.2.1, hd⟩
  have hΔ_le : (#(Δ.interedges S T) : ℝ) ≤ (#S : ℝ) * B := by
    have hnat : (#(Δ.interedges S T) : ℝ) ≤ ∑ x ∈ S, (Δ.degree x : ℝ) := by
      exact_mod_cast card_interedges_le_sum_degree Δ S T
    calc (#(Δ.interedges S T) : ℝ) ≤ ∑ x ∈ S, (Δ.degree x : ℝ) := hnat
      _ ≤ ∑ _x ∈ S, B := sum_le_sum hdeg
      _ = (#S : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
  have h1 : #(H.interedges S T) ≤ #(G.interedges S T) + #(Δ.interedges S T) := by
    have hp := (card_inter_add_card_sdiff (H.interedges S T) (G.interedges S T)).symm
    have hi := card_le_card (inter_subset_right (s₁ := H.interedges S T) (s₂ := G.interedges S T))
    have hs := card_le_card hsdiff1
    omega
  have h2 : #(G.interedges S T) ≤ #(H.interedges S T) + #(Δ.interedges S T) := by
    have hp := (card_inter_add_card_sdiff (G.interedges S T) (H.interedges S T)).symm
    have hi := card_le_card (inter_subset_right (s₁ := G.interedges S T) (s₂ := H.interedges S T))
    have hs := card_le_card hsdiff2
    omega
  have h1r : (#(H.interedges S T) : ℝ) ≤ (#(G.interedges S T) : ℝ) + (#(Δ.interedges S T) : ℝ) := by
    exact_mod_cast h1
  have h2r : (#(G.interedges S T) : ℝ) ≤ (#(H.interedges S T) : ℝ) + (#(Δ.interedges S T) : ℝ) := by
    exact_mod_cast h2
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

end Perturbation

/-! ### 3. Stage 1: Surplus-Edge Deletion (`E'_1`) -/

section Stage1

private def degSurplus (n : ℕ) (H : SimpleGraph (Fin (2 * n - 1))) [DecidableRel H.Adj] : ℕ :=
  ∑ x : Fin (2 * n - 1), (H.degree x - (n + 1))

private lemma degSurplus_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (2 * n - 1))} (h : G₁ = G₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    degSurplus n G₁ = degSurplus n G₂ :=
  sum_congr rfl fun x _ ↦ congrArg (· - (n + 1)) (degree_eq_of_eq h x)

private lemma stage1_prune {n : ℕ} (hn : 2 ≤ n) (hn6 : 2 ≤ (n : ℝ) ^ (0.6 : ℝ))
    (G₀ : SimpleGraph (Fin (2 * n - 1))) [DecidableRel G₀.Adj] (hpre : IsPreFit n G₀) :
    ∃ (G₁ D₁ : SimpleGraph (Fin (2 * n - 1))) (_ : DecidableRel G₁.Adj) (_ : DecidableRel D₁.Adj),
      D₁ ≤ G₀ ∧ G₁ = G₀ \ D₁ ∧
      (#D₁.edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) ∧
      (∀ x, (D₁.degree x : ℝ) ≤ 7 * (n : ℝ) ^ (0.6 : ℝ)) ∧
      (∀ x, G₁.degree x ≤ n + 1) ∧
      (∀ x, (n : ℝ) - 8 * (n : ℝ) ^ (0.6 : ℝ) ≤ (G₁.degree x : ℝ)) := by
  let V := Fin (2 * n - 1)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr16 : (n : ℝ) ^ (1.6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (0.6 : ℝ) := by
    rw [show (1.6 : ℝ) = (1 : ℝ) + (0.6 : ℝ) by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
  let rec loop (S : ℕ) :
      ∀ (H D : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel D.Adj],
        degSurplus n H = S →
        D ≤ G₀ → H = G₀ \ D →
        (D.edgeSet.ncard : ℝ) + (S : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) →
        (∀ x : V, (D.degree x : ℝ) ≤ 7 * (n : ℝ) ^ (0.6 : ℝ)) →
        ∃ (G₁ D₁ : SimpleGraph V) (_ : DecidableRel G₁.Adj) (_ : DecidableRel D₁.Adj),
          D₁ ≤ G₀ ∧ G₁ = G₀ \ D₁ ∧
          (#D₁.edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) ∧
          (∀ x, (D₁.degree x : ℝ) ≤ 7 * (n : ℝ) ^ (0.6 : ℝ)) ∧
          (∀ x, G₁.degree x ≤ n + 1) := by
    refine Nat.strongRecOn S fun s ih H D _ _ hs hDG hHG hbud hDdeg ↦ ?_
    have hD_nc : D.edgeSet.ncard = #D.edgeFinset := by
      rw [← coe_edgeFinset, Set.ncard_coe_finset]
    by_cases hs0 : s = 0
    · subst hs0
      refine ⟨H, D, inferInstance, inferInstance, hDG, hHG, ?_, hDdeg, fun x ↦ ?_⟩
      · have : (#D.edgeFinset : ℝ) = D.edgeSet.ncard := by exact_mod_cast hD_nc.symm
        linarith
      · have hzero : H.degree x - (n + 1) = 0 :=
          Nat.eq_zero_of_le_zero
            ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans hs.le)
        omega
    · have hex_v : ∃ v : V, n + 1 < H.degree v := by
        by_contra hall; push Not at hall
        have : degSurplus n H = 0 := sum_eq_zero fun x _ ↦ Nat.sub_eq_zero_of_le (hall x)
        exact hs0 (hs ▸ this)
      obtain ⟨v, hv⟩ := hex_v
      have hD_le : (#D.edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) s, show (D.edgeSet.ncard : ℝ) = #D.edgeFinset from by
          exact_mod_cast hD_nc]
      let Heavy := univ.filter fun x : V ↦ 6 * (n : ℝ) ^ (0.6 : ℝ) < (D.degree x : ℝ)
      have hHeavy : (#Heavy : ℝ) ≤ (2 / 3 : ℝ) * (n : ℝ) := by
        have hb := card_heavy_le D (B := 6 * (n : ℝ) ^ (0.6 : ℝ)) (E := 2 * (n : ℝ) ^ (1.6 : ℝ))
          (by positivity) hD_le
        refine hb.trans ?_
        rw [hr16, div_le_iff₀ (by positivity)]
        ring_nf; linarith [Real.rpow_nonneg hn_pos.le (0.6 : ℝ)]
      have hex_u : ∃ u ∈ H.neighborFinset v, u ∉ Heavy := by
        by_contra hsub_all; push Not at hsub_all
        have hcard_le : #(H.neighborFinset v) ≤ #Heavy := card_le_card hsub_all
        have h1 : (H.degree v : ℝ) ≤ (#Heavy : ℝ) := by
          rw [← card_neighborFinset_eq_degree]; exact_mod_cast hcard_le
        have h2 : (n : ℝ) + 2 ≤ (H.degree v : ℝ) := by
          exact_mod_cast (by omega : n + 2 ≤ H.degree v)
        linarith
      obtain ⟨u, hu_nb, hu_light⟩ := hex_u
      have hvu_adj : H.Adj v u := (mem_neighborFinset H v u).mp hu_nb
      have hvu_ne : v ≠ u := H.ne_of_adj hvu_adj
      have hvu_G₀ : G₀.Adj v u := by rw [hHG, sdiff_adj] at hvu_adj; exact hvu_adj.1
      have hvu_nD : ¬ D.Adj v u := by rw [hHG, sdiff_adj] at hvu_adj; exact hvu_adj.2
      have hu_deg : (D.degree u : ℝ) ≤ 6 * (n : ℝ) ^ (0.6 : ℝ) := by
        simp only [Heavy, mem_filter, mem_univ, true_and, not_lt] at hu_light
        exact hu_light
      have hv_deg : (D.degree v : ℝ) ≤ (n : ℝ) ^ (0.6 : ℝ) - 2 := by
        have hsum_deg : H.degree v + D.degree v = G₀.degree v := by
          have h0 := degree_sdiff_add_degree hDG v
          rwa [← degree_eq_of_eq hHG v] at h0
        have hG₀_ub : (G₀.degree v : ℝ) ≤ (n : ℝ) + (n : ℝ) ^ (0.6 : ℝ) := by
          linarith [(abs_sub_le_iff.mp (hpre.degree_bound v)).1]
        have hH_lb : (n : ℝ) + 2 ≤ (H.degree v : ℝ) := by
          exact_mod_cast (by omega : n + 2 ≤ H.degree v)
        have hsum_r : (H.degree v : ℝ) + (D.degree v : ℝ) = (G₀.degree v : ℝ) := by
          exact_mod_cast hsum_deg
        linarith
      let D' := D ⊔ edgeGraph v u
      let H' := G₀ \ D'
      have hH'_eq : H' = H \ edgeGraph v u := by
        ext a b; simp only [H', D', hHG, sdiff_adj, sup_adj]; tauto
      have hD'G : D' ≤ G₀ := sup_le hDG (edgeGraph_le_of_adj hvu_G₀)
      have hD'_card : D'.edgeSet.ncard = D.edgeSet.ncard + 1 :=
        card_edgeSet_sup_edgeGraph_eq hvu_ne hvu_nD
      have hH'_deg_step : ∀ x : V,
          H'.degree x = if x = v ∨ x = u then H.degree x - 1 else H.degree x := fun x ↦ by
        rw [degree_eq_of_eq hH'_eq x]
        exact degree_sdiff_edgeGraph hvu_adj x
      have hsurp_lt : degSurplus n H' + 1 ≤ s := by
        rw [← hs]
        dsimp only [degSurplus]
        rw [← add_sum_erase univ _ (mem_univ v),
          ← add_sum_erase univ (fun x ↦ H.degree x - (n + 1)) (mem_univ v)]
        have hv_dec : (H'.degree v - (n + 1)) + 1 = H.degree v - (n + 1) := by
          rw [hH'_deg_step v]; simp only [true_or, ↓reduceIte]; omega
        have hrest_le : ∑ x ∈ univ.erase v, (H'.degree x - (n + 1)) ≤
            ∑ x ∈ univ.erase v, (H.degree x - (n + 1)) := by
          refine sum_le_sum fun x _ ↦ Nat.sub_le_sub_right ?_ _
          rw [hH'_deg_step x]; split_ifs <;> omega
        omega
      have hD'deg : ∀ x : V, (D'.degree x : ℝ) ≤ 7 * (n : ℝ) ^ (0.6 : ℝ) := fun x ↦ by
        have hstep := degree_sup_edgeGraph_of_not_adj hvu_ne hvu_nD x
        change (D ⊔ edgeGraph v u).degree x = _ at hstep
        have heq := degree_eq_of_eq (G₁ := D') (G₂ := D ⊔ edgeGraph v u) rfl x
        rw [heq, hstep]
        by_cases hxv : x = v
        · subst hxv; simp only [true_or, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
        · by_cases hxu : x = u
          · subst hxu; simp only [hxv, or_true, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
          · simp only [hxv, hxu, or_self, ↓reduceIte]; exact hDdeg x
      have hbud' : (D'.edgeSet.ncard : ℝ) + (degSurplus n H' : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) := by
        have hs_r : (degSurplus n H' : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hsurp_lt
        rw [hD'_card, Nat.cast_add, Nat.cast_one]; linarith
      exact ih (degSurplus n H') (by omega) H' D' rfl hD'G rfl hbud' hD'deg
  have hinit_surp : (degSurplus n G₀ : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) := by
    dsimp only [degSurplus]; rw [Nat.cast_sum]
    calc ∑ x : V, ((G₀.degree x - (n + 1) : ℕ) : ℝ)
        ≤ ∑ _x : V, (n : ℝ) ^ (0.6 : ℝ) := by
          refine sum_le_sum fun x _ ↦ ?_
          by_cases hle : G₀.degree x ≤ n + 1
          · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; positivity
          · rw [Nat.cast_sub (by omega : n + 1 ≤ G₀.degree x), Nat.cast_add, Nat.cast_one]
            linarith [(abs_sub_le_iff.mp (hpre.degree_bound x)).1]
      _ = ((2 * n - 1 : ℕ) : ℝ) * (n : ℝ) ^ (0.6 : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (2 * (n : ℝ)) * (n : ℝ) ^ (0.6 : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (2 * n) 1) (by positivity)
      _ = 2 * (n : ℝ) ^ (1.6 : ℝ) := by rw [hr16]; ring
  have hbot_card : ((⊥ : SimpleGraph V).edgeSet.ncard : ℝ) = 0 := by simp
  have hbot_deg : ∀ x : V, ((⊥ : SimpleGraph V).degree x : ℝ) ≤ 7 * (n : ℝ) ^ (0.6 : ℝ) := by
    intro x; simp only [IsIsolated.bot, IsIsolated.degree_eq_zero, CharP.cast_eq_zero]; positivity
  obtain ⟨G₁, D₁, instG₁, instD₁, hDG, hG₁, hcard, hD₁deg, hmax⟩ :=
    loop (degSurplus n G₀) G₀ ⊥ rfl bot_le sdiff_bot.symm (by linarith [hbot_card]) hbot_deg
  refine ⟨G₁, D₁, instG₁, instD₁, hDG, hG₁, hcard, hD₁deg, hmax, fun x ↦ ?_⟩
  have hsum : G₁.degree x + D₁.degree x = G₀.degree x := by
    have h0 := degree_sdiff_add_degree hDG x
    rwa [← degree_eq_of_eq hG₁ x] at h0
  have hsum_r : (G₁.degree x : ℝ) + (D₁.degree x : ℝ) = (G₀.degree x : ℝ) := by exact_mod_cast hsum
  have hG₀_lb : (n : ℝ) - (n : ℝ) ^ (0.6 : ℝ) ≤ (G₀.degree x : ℝ) := by
    linarith [(abs_sub_le_iff.mp (hpre.degree_bound x)).2]
  linarith [hD₁deg x]

end Stage1

/-! ### 4. Stage 2: Target Degree Sequence and 2-for-1 Edge Switching (`E''_1, E_2`) -/

section Stage2

private def targetDeg (n : ℕ) (x : Fin (2 * n - 1)) : ℕ :=
  if Even n ∧ x.1 = 0 then n + 2 else n + 1

private lemma targetDeg_bounds {n : ℕ} (x : Fin (2 * n - 1)) :
    n + 1 ≤ targetDeg n x ∧ targetDeg n x ≤ n + 2 := by
  dsimp only [targetDeg]; split_ifs <;> omega

private lemma sum_targetDeg_eq {n : ℕ} (hn : 1 ≤ n) :
    ∑ x : Fin (2 * n - 1), targetDeg n x =
      2 * ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ := by
  rw [ceil_fitEdgeCount_eq hn]
  rcases Nat.even_or_odd n with hev | ⟨k, rfl⟩
  · let v₀ : Fin (2 * n - 1) := ⟨0, by omega⟩
    rw [← add_sum_erase univ _ (mem_univ v₀)]
    have hv₀ : targetDeg n v₀ = n + 2 := by simp [targetDeg, hev, v₀]
    have hrest : ∀ x ∈ univ.erase v₀, targetDeg n x = n + 1 := fun x hx ↦ by
      have hne : x.1 ≠ 0 := fun h0 ↦ (mem_erase.mp hx).1 (Fin.ext h0)
      simp [targetDeg, hne]
    rw [hv₀, sum_congr rfl hrest, sum_const, smul_eq_mul, card_erase_of_mem (mem_univ v₀),
      card_univ, Fintype.card_fin]
    obtain ⟨k, rfl⟩ := hev
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 : 2 * (m + 1 + (m + 1)) - 1 - 1 = 4 * m + 2 := by omega
    have h2 : 2 * (m + 1 + (m + 1)) - 1 = 4 * m + 3 := by omega
    rw [h1, h2]
    have hmul : (m + 1 + (m + 1) + 1) * (4 * m + 3) + 1 = 2 * (4 * m ^ 2 + 9 * m + 5) := by ring
    have hadd : m + 1 + (m + 1) + 2 + (4 * m + 2) * (m + 1 + (m + 1) + 1) =
        2 * (4 * m ^ 2 + 9 * m + 5) := by ring
    rw [hmul, hadd]; omega
  · have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
    have hall : ∀ x : Fin (2 * (2 * k + 1) - 1), targetDeg (2 * k + 1) x = 2 * k + 2 :=
      fun x ↦ by simp [targetDeg, hodd]
    rw [sum_congr rfl fun x _ ↦ hall x, sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    have h1 : 2 * (2 * k + 1) - 1 = 4 * k + 1 := by omega
    rw [h1]
    have hmul : (2 * k + 1 + 1) * (4 * k + 1) = 2 * ((k + 1) * (4 * k + 1)) := by ring
    have hmul2 : (4 * k + 1) * (2 * k + 2) = 2 * ((k + 1) * (4 * k + 1)) := by ring
    rw [hmul, hmul2]; omega

private def degDeficit (n : ℕ) (H : SimpleGraph (Fin (2 * n - 1))) [DecidableRel H.Adj] : ℕ :=
  ∑ x : Fin (2 * n - 1), (targetDeg n x - H.degree x)

private lemma degDeficit_eq {n : ℕ} {G₁ G₂ : SimpleGraph (Fin (2 * n - 1))} (h : G₁ = G₂)
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] :
    degDeficit n G₁ = degDeficit n G₂ :=
  sum_congr rfl fun x _ ↦ congrArg (targetDeg n x - ·) (degree_eq_of_eq h x)

private lemma even_degDeficit {n : ℕ} (hn : 1 ≤ n) (H : SimpleGraph (Fin (2 * n - 1)))
    [DecidableRel H.Adj] (hle : ∀ x, H.degree x ≤ targetDeg n x) :
    Even (degDeficit n H) := by
  have hadd : degDeficit n H + ∑ x : Fin (2 * n - 1), H.degree x =
      ∑ x : Fin (2 * n - 1), targetDeg n x := by
    dsimp only [degDeficit]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hle x)
  rw [H.sum_degrees_eq_twice_card_edges, sum_targetDeg_eq hn] at hadd
  refine ⟨⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ - #H.edgeFinset, ?_⟩
  omega

private lemma switch_step_algebra {V : Type*} [Fintype V] [DecidableEq V]
    {G₁ H M : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel M.Adj]
    (hdiff : AdjDiffLe G₁ H M) {v' v'' w' w'' : V}
    (hw : H.Adj w' w'') (hn1 : ¬ H.Adj v' w') (hn2 : ¬ H.Adj v'' w'')
    (hv'w' : v' ≠ w') (hv'w'' : v' ≠ w'') (hv''w' : v'' ≠ w') (hv''w'' : v'' ≠ w'') :
    let H' := ((H \ edgeGraph w' w'') ⊔ edgeGraph v' w') ⊔ edgeGraph v'' w''
    let M' := ((M ⊔ edgeGraph w' w'') ⊔ edgeGraph v' w') ⊔ edgeGraph v'' w''
    ∀ [DecidableRel H'.Adj] [DecidableRel M'.Adj],
      AdjDiffLe G₁ H' M' ∧
      M'.edgeSet.ncard ≤ M.edgeSet.ncard + 3 ∧
      (∀ x : V, H'.degree x =
        H.degree x + (if x = v' then 1 else 0) + (if x = v'' then 1 else 0)) ∧
      (∀ x : V, M'.degree x ≤ M.degree x +
        if x = w' ∨ x = w'' then 2
        else (if x = v' then 1 else 0) + (if x = v'' then 1 else 0)) := by
  intro H' M' instH' instM'
  have hw_ne : w' ≠ w'' := H.ne_of_adj hw
  have hH'deg_cl : ∀ x : V, H'.degree x =
      H.degree x + (if x = v' then 1 else 0) + (if x = v'' then 1 else 0) := by
    intro x
    let H₁ := H \ edgeGraph w' w''
    let H₂ := H₁ ⊔ edgeGraph v' w'
    have hn1_H₁ : ¬ H₁.Adj v' w' := fun h ↦ by rw [sdiff_adj] at h; exact hn1 h.1
    have hn2_H₂ : ¬ H₂.Adj v'' w'' := by
      rintro (h1 | ⟨_, ⟨h1, h2⟩ | ⟨h1, _⟩⟩)
      · rw [sdiff_adj] at h1; exact hn2 h1.1
      · exact hw_ne h2.symm
      · exact hv''w' h1
    have hd1 := degree_sdiff_edgeGraph (H := H) hw x
    have hd2 := degree_sup_edgeGraph_of_not_adj (H := H₁) hv'w' hn1_H₁ x
    have hd3 := degree_sup_edgeGraph_of_not_adj (H := H₂) hv''w'' hn2_H₂ x
    have hw'_pos : 1 ≤ H.degree w' := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w'', (mem_neighborFinset H w' w'').mpr hw⟩
    have hw''_pos : 1 ≤ H.degree w'' := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨w', (mem_neighborFinset H w'' w').mpr hw.symm⟩
    have hH'eq : H'.degree x = (H₂ ⊔ edgeGraph v'' w'').degree x := degree_eq_of_eq rfl x
    have hd2_eq : H₂.degree x = (H₁ ⊔ edgeGraph v' w').degree x := degree_eq_of_eq rfl x
    have hd1_eq : H₁.degree x = (H \ edgeGraph w' w'').degree x := degree_eq_of_eq rfl x
    rw [hH'eq, hd3, hd2_eq, hd2, hd1_eq, hd1]
    by_cases hxw' : x = w'
    · subst hxw'
      simp only [hv'w'.symm, hv''w'.symm, hw_ne, or_true, or_false, ↓reduceIte]
      omega
    · by_cases hxw'' : x = w''
      · subst hxw''
        simp only [hxw', hv'w''.symm, hv''w''.symm, or_true, or_false, ↓reduceIte]
        omega
      · by_cases hxv' : x = v'
        · subst hxv'
          by_cases hxv'' : x = v''
          · subst hxv''
            simp only [hxw', hxw'', or_false, ↓reduceIte]
          · simp only [hxw', hxw'', hxv'', or_false, ↓reduceIte]
        · by_cases hxv'' : x = v''
          · subst hxv''
            simp only [hxw', hxw'', hxv', or_false, ↓reduceIte]
          · simp only [hxw', hxw'', hxv', hxv'', or_false, ↓reduceIte]; omega
  have hM'deg_cl : ∀ x : V, M'.degree x ≤ M.degree x +
      if x = w' ∨ x = w'' then 2
      else (if x = v' then 1 else 0) + (if x = v'' then 1 else 0) := by
    intro x
    let M₁ := M ⊔ edgeGraph w' w''
    let M₂ := M₁ ⊔ edgeGraph v' w'
    have hm1 := degree_sup_edgeGraph_le M w' w'' x
    have hm2 := degree_sup_edgeGraph_le M₁ v' w' x
    have hm3 := degree_sup_edgeGraph_le M₂ v'' w'' x
    have hM'eq : M'.degree x = (M₂ ⊔ edgeGraph v'' w'').degree x := degree_eq_of_eq rfl x
    have hm21 : M₂.degree x = (M₁ ⊔ edgeGraph v' w').degree x := degree_eq_of_eq rfl x
    have hm10 : M₁.degree x = (M ⊔ edgeGraph w' w'').degree x := degree_eq_of_eq rfl x
    rw [hM'eq]; rw [hm21] at hm3; rw [hm10] at hm2
    have h32 : (M₂ ⊔ edgeGraph v'' w'').degree x ≤
        if x = v'' ∨ x = w'' then (M₁ ⊔ edgeGraph v' w').degree x + 1
        else (M₁ ⊔ edgeGraph v' w').degree x := hm3
    have h21 : (M₁ ⊔ edgeGraph v' w').degree x ≤
        if x = v' ∨ x = w' then (M ⊔ edgeGraph w' w'').degree x + 1
        else (M ⊔ edgeGraph w' w'').degree x := hm2
    by_cases hxw' : x = w'
    · subst hxw'
      simp only [hv'w'.symm, hv''w'.symm, hw_ne, or_true, or_false, ↓reduceIte] at hm1 h21 h32 ⊢
      omega
    · by_cases hxw'' : x = w''
      · subst hxw''
        simp only [hxw', hv'w''.symm, hv''w''.symm, or_true, or_false, ↓reduceIte]
          at hm1 h21 h32 ⊢
        omega
      · by_cases hxv' : x = v'
        · subst hxv'
          by_cases hxv'' : x = v''
          · subst hxv''
            simp only [hxw', hxw'', or_false, ↓reduceIte] at hm1 h21 h32 ⊢
            omega
          · simp only [hxw', hxw'', hxv'', or_false, ↓reduceIte] at hm1 h21 h32 ⊢
            omega
        · by_cases hxv'' : x = v''
          · subst hxv''
            simp only [hxw', hxw'', hxv', or_false, ↓reduceIte] at hm1 h21 h32 ⊢
            omega
          · simp only [hxw', hxw'', hxv', hxv'', or_false, ↓reduceIte] at hm1 h21 h32 ⊢
            omega
  have hM'card_cl : M'.edgeSet.ncard ≤ M.edgeSet.ncard + 3 := by
    have hc1 := card_edgeSet_sup_edgeGraph_le M w' w''
    have hc2 := card_edgeSet_sup_edgeGraph_le (M ⊔ edgeGraph w' w'') v' w'
    have hc3 := card_edgeSet_sup_edgeGraph_le ((M ⊔ edgeGraph w' w'') ⊔ edgeGraph v' w') v'' w''
    change (((M ⊔ edgeGraph w' w'') ⊔ edgeGraph v' w') ⊔ edgeGraph v'' w'').edgeSet.ncard ≤
      M.edgeSet.ncard + 3
    omega
  exact ⟨adjDiffLe_sup_edgeGraph (adjDiffLe_sup_edgeGraph
    (adjDiffLe_sdiff_edgeGraph hdiff w' w'') v' w') v'' w'', hM'card_cl, hH'deg_cl, hM'deg_cl⟩

private lemma nonempty_interedges_of_card_div_ten {n : ℕ} (hn : 2 ≤ n)
    (hn4 : 5000 ≤ (n : ℝ) ^ (0.4 : ℝ))
    {G₀ H Δ : SimpleGraph (Fin (2 * n - 1))} [DecidableRel G₀.Adj] [DecidableRel H.Adj]
    [DecidableRel Δ.Adj] (hpre : IsPreFit n G₀) (hdiff : AdjDiffLe G₀ H Δ)
    (hΔ : ∀ x, (Δ.degree x : ℝ) ≤ 136 * (n : ℝ) ^ (0.6 : ℝ))
    {W' W'' : Finset (Fin (2 * n - 1))} (hW' : #W' = n / 10) (hW'' : #W'' = n / 10) :
    (H.interedges W' W'').Nonempty := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hr16 : (n : ℝ) ^ (1.6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (0.6 : ℝ) := by
    rw [show (1.6 : ℝ) = (1 : ℝ) + (0.6 : ℝ) by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
  have hr2 : (n : ℝ) ^ 2 = (n : ℝ) ^ (1.6 : ℝ) * (n : ℝ) ^ (0.4 : ℝ) := by
    rw [← Real.rpow_add hn_pos, show (1.6 : ℝ) + (0.4 : ℝ) = (2 : ℝ) by norm_num,
      Real.rpow_ofNat (n : ℝ) 2]
  have hn_ge : (5000 : ℝ) ≤ n := by
    calc (5000 : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) := hn4
      _ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      _ = (n : ℝ) := Real.rpow_one _
  have hn9 : 9 ≤ n := by exact_mod_cast (by linarith : (9 : ℝ) ≤ n)
  have hw_lb : (n : ℝ) / 12 ≤ ((n / 10 : ℕ) : ℝ) := by
    have hdiv : n - 9 ≤ 10 * (n / 10) := by omega
    have hdiv_r : ((n - 9 : ℕ) : ℝ) ≤ 10 * ((n / 10 : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hn9] at hdiv_r; push_cast at hdiv_r; linarith
  have hw_ub : ((n / 10 : ℕ) : ℝ) ≤ (n : ℝ) / 10 := by
    have hdiv : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
    have hdiv_r : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast hdiv
    linarith
  have hG₀_lb : (#W' : ℝ) * (#W'' : ℝ) / 2 - (n : ℝ) ^ (1.6 : ℝ) ≤
      (#(G₀.interedges W' W'') : ℝ) := by
    linarith [(abs_sub_le_iff.mp (hpre.interedges_bound W' W'')).2]
  have hpert := abs_interedges_sub_le hdiff (S := W') (T := W'')
    (B := 136 * (n : ℝ) ^ (0.6 : ℝ)) (fun x _ ↦ hΔ x)
  have hH_lb : (#(G₀.interedges W' W'') : ℝ) - (#W' : ℝ) * (136 * (n : ℝ) ^ (0.6 : ℝ)) ≤
      (#(H.interedges W' W'') : ℝ) := by linarith [(abs_sub_le_iff.mp hpert).2]
  have hpos_card : (0 : ℝ) < (#(H.interedges W' W'') : ℝ) := by
    rw [hW', hW''] at hG₀_lb
    rw [hW'] at hH_lb
    have hprod : (n : ℝ) ^ 2 / 288 ≤ ((n / 10 : ℕ) : ℝ) * ((n / 10 : ℕ) : ℝ) / 2 := by nlinarith
    have herr : ((n / 10 : ℕ) : ℝ) * (136 * (n : ℝ) ^ (0.6 : ℝ)) ≤
        (13.6 : ℝ) * (n : ℝ) ^ (1.6 : ℝ) := by
      rw [hr16]; nlinarith [Real.rpow_nonneg hn_pos.le (0.6 : ℝ)]
    have hgap : (15 : ℝ) * (n : ℝ) ^ (1.6 : ℝ) < (n : ℝ) ^ 2 / 288 := by
      rw [hr2]; have : 0 < (n : ℝ) ^ (1.6 : ℝ) := by positivity
      nlinarith
    linarith
  have hpos_nat : 0 < #(H.interedges W' W'') := by exact_mod_cast hpos_card
  exact Finset.card_pos.mp hpos_nat

private lemma stage2_switch {n : ℕ} (hn : 2 ≤ n) (hn4 : 5000 ≤ (n : ℝ) ^ (0.4 : ℝ))
    (hn6 : 4 ≤ (n : ℝ) ^ (0.6 : ℝ))
    {G₀ G₁ D₁ : SimpleGraph (Fin (2 * n - 1))} [DecidableRel G₀.Adj] [DecidableRel G₁.Adj]
    [DecidableRel D₁.Adj] (hpre : IsPreFit n G₀)
    (hDG : D₁ ≤ G₀) (hG₁ : G₁ = G₀ \ D₁)
    (hD₁card : (#D₁.edgeFinset : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ))
    (hD₁deg : ∀ x, (D₁.degree x : ℝ) ≤ 7 * (n : ℝ) ^ (0.6 : ℝ))
    (hG₁max : ∀ x, G₁.degree x ≤ n + 1)
    (hG₁min : ∀ x, (n : ℝ) - 8 * (n : ℝ) ^ (0.6 : ℝ) ≤ (G₁.degree x : ℝ)) :
    ∃ (G M₂ : SimpleGraph (Fin (2 * n - 1))) (_ : DecidableRel G.Adj) (_ : DecidableRel M₂.Adj),
      AdjDiffLe G₁ G M₂ ∧
      (∀ x, G.degree x = targetDeg n x) ∧
      (∀ x, (M₂.degree x : ℝ) ≤ 128 * (n : ℝ) ^ (0.6 : ℝ) + 4) := by
  let V := Fin (2 * n - 1)
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hr16 : (n : ℝ) ^ (1.6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (0.6 : ℝ) := by
    rw [show (1.6 : ℝ) = (1 : ℝ) + (0.6 : ℝ) by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
  have hr1 : (n : ℝ) = (n : ℝ) ^ (0.6 : ℝ) * (n : ℝ) ^ (0.4 : ℝ) := by
    rw [← Real.rpow_add hn_pos, show (0.6 : ℝ) + (0.4 : ℝ) = (1 : ℝ) by norm_num, Real.rpow_one]
  let rec loop (K : ℕ) :
      ∀ (H M₂ : SimpleGraph V) [DecidableRel H.Adj] [DecidableRel M₂.Adj],
        degDeficit n H = K →
        AdjDiffLe G₁ H M₂ →
        (∀ x : V, G₁.degree x ≤ H.degree x ∧ H.degree x ≤ targetDeg n x) →
        (M₂.edgeSet.ncard : ℝ) + (3 / 2 : ℝ) * (K : ℝ) ≤ 12 * (n : ℝ) ^ (1.6 : ℝ) →
        (∀ x : V, (M₂.degree x : ℝ) ≤
          120 * (n : ℝ) ^ (0.6 : ℝ) + 2 + ((H.degree x - G₁.degree x : ℕ) : ℝ)) →
        ∃ (G M_out : SimpleGraph V) (_ : DecidableRel G.Adj) (_ : DecidableRel M_out.Adj),
          AdjDiffLe G₁ G M_out ∧
          (∀ x : V, G.degree x = targetDeg n x) ∧
          (∀ x : V, (M_out.degree x : ℝ) ≤ 128 * (n : ℝ) ^ (0.6 : ℝ) + 4) := by
    refine Nat.strongRecOn K fun k ih H M₂ _ _ hk hdiff hdeg_rng hbud hMdeg ↦ ?_
    have hMdeg_ub : ∀ x : V, (M₂.degree x : ℝ) ≤ 128 * (n : ℝ) ^ (0.6 : ℝ) + 4 := fun x ↦ by
      have hinc : ((H.degree x - G₁.degree x : ℕ) : ℝ) ≤ 8 * (n : ℝ) ^ (0.6 : ℝ) + 2 := by
        rw [Nat.cast_sub (hdeg_rng x).1]
        have htub : (H.degree x : ℝ) ≤ (n : ℝ) + 2 := by
          exact_mod_cast (hdeg_rng x).2.trans (targetDeg_bounds x).2
        linarith [hG₁min x]
      linarith [hMdeg x]
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨H, M₂, inferInstance, inferInstance, hdiff, fun x ↦ ?_, hMdeg_ub⟩
      have hsub0 : targetDeg n x - H.degree x = 0 :=
        Nat.eq_zero_of_le_zero ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ x)).trans hk.le)
      have := (hdeg_rng x).2; omega
    · have hev : Even k := hk ▸ even_degDeficit hn1 H (fun x ↦ (hdeg_rng x).2)
      have hk2 : 2 ≤ k := by obtain ⟨q, rfl⟩ := hev; omega
      let Δ := D₁ ⊔ M₂
      have hdiff_G₀ : AdjDiffLe G₀ H Δ := by
        rw [hG₁] at hdiff; exact adjDiffLe_trans (adjDiffLe_sdiff G₀ D₁) hdiff
      have hΔdeg : ∀ x : V, (Δ.degree x : ℝ) ≤ 136 * (n : ℝ) ^ (0.6 : ℝ) := fun x ↦ by
        have hsup : (Δ.degree x : ℝ) ≤ (D₁.degree x : ℝ) + (M₂.degree x : ℝ) :=
          mod_cast degree_sup_le D₁ M₂ x
        linarith [hD₁deg x, hMdeg_ub x]
      have hMcard_le : (#M₂.edgeFinset : ℝ) ≤ 12 * (n : ℝ) ^ (1.6 : ℝ) := by
        have hnc : M₂.edgeSet.ncard = #M₂.edgeFinset := by
          rw [← coe_edgeFinset, Set.ncard_coe_finset]
        linarith [Nat.cast_nonneg (α := ℝ) k, show (M₂.edgeSet.ncard : ℝ) = #M₂.edgeFinset from by
          exact_mod_cast hnc]
      let Heavy := univ.filter fun x : V ↦ 120 * (n : ℝ) ^ (0.6 : ℝ) < (M₂.degree x : ℝ)
      have hHeavy : (#Heavy : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
        have hb := card_heavy_le M₂ (B := 120 * (n : ℝ) ^ (0.6 : ℝ))
          (E := 12 * (n : ℝ) ^ (1.6 : ℝ)) (by positivity) hMcard_le
        refine hb.trans ?_
        rw [hr16, div_le_iff₀ (by positivity)]
        ring_nf; linarith [Real.rpow_nonneg hn_pos.le (0.6 : ℝ)]
      have hpair_or_double :
          (∃ v' : V, H.degree v' + 2 ≤ targetDeg n v') ∨
          (∃ v' v'' : V, v' ≠ v'' ∧ H.degree v' < targetDeg n v' ∧
            H.degree v'' < targetDeg n v'') := by
        by_cases hdbl : ∃ v' : V, H.degree v' + 2 ≤ targetDeg n v'
        · exact Or.inl hdbl
        · push Not at hdbl
          right
          let DefSet := univ.filter fun x : V ↦ H.degree x < targetDeg n x
          have hcard_def : #DefSet = k := by
            rw [← hk]; dsimp only [degDeficit]
            rw [← sum_filter_add_sum_filter_not (s := univ)
              (p := fun x ↦ H.degree x < targetDeg n x)]
            have h0 : ∑ x ∈ univ.filter (fun x ↦ ¬ H.degree x < targetDeg n x),
                (targetDeg n x - H.degree x) = 0 :=
              sum_eq_zero fun x hx ↦ by simp only [mem_filter, not_lt] at hx; omega
            rw [h0, add_zero, card_eq_sum_ones]
            exact (sum_congr rfl fun x hx ↦ by
              have hxlt := (mem_filter.mp hx).2; have := hdbl x; omega).symm
          obtain ⟨v', hv', v'', hv'', hne⟩ := one_lt_card.mp (by omega : 1 < #DefSet)
          exact ⟨v', v'', hne, (mem_filter.mp hv').2, (mem_filter.mp hv'').2⟩
      have hex_switch : ∃ v' v'' w' w'' : V,
          (v' = v'' → H.degree v' + 2 ≤ targetDeg n v') ∧
          (v' ≠ v'' → H.degree v' < targetDeg n v' ∧ H.degree v'' < targetDeg n v'') ∧
          H.Adj w' w'' ∧ ¬ H.Adj v' w' ∧ ¬ H.Adj v'' w'' ∧
          v' ≠ w' ∧ v' ≠ w'' ∧ v'' ≠ w' ∧ v'' ≠ w'' ∧
          (M₂.degree w' : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) ∧
          (M₂.degree w'' : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) := by
        rcases hpair_or_double with ⟨v', hv'2⟩ | ⟨v', v'', hv'v'', hv'1, hv''1⟩
        · let NonNbr := ((univ.erase v') \ H.neighborFinset v') \ Heavy
          have hNN_card : 2 * (n / 10) ≤ #NonNbr := by
            have hdeg_ub : H.degree v' ≤ n := by have := (targetDeg_bounds v').2; omega
            have h1 : #(univ.erase v') = 2 * n - 2 := by
              rw [card_erase_of_mem (mem_univ v'), card_univ, Fintype.card_fin]; omega
            have h2 : #(H.neighborFinset v') ≤ n := by rwa [card_neighborFinset_eq_degree]
            have h3 : 2 * n - 2 - n ≤ #(univ.erase v' \ H.neighborFinset v') := by
              have := le_card_sdiff (H.neighborFinset v') (univ.erase v'); omega
            have h4 : (#NonNbr : ℝ) ≥ ((2 * n - 2 - n : ℕ) : ℝ) - (1 / 5 : ℝ) * (n : ℝ) := by
              have hs := le_card_sdiff Heavy (univ.erase v' \ H.neighborFinset v')
              have hsr : ((#(univ.erase v' \ H.neighborFinset v') - #Heavy : ℕ) : ℝ) ≤ #NonNbr := by
                exact_mod_cast hs
              by_cases hcmp : #Heavy ≤ #(univ.erase v' \ H.neighborFinset v')
              · rw [Nat.cast_sub hcmp] at hsr
                have h3r : ((2 * n - 2 - n : ℕ) : ℝ) ≤ #(univ.erase v' \ H.neighborFinset v') := by
                  exact_mod_cast h3
                linarith
              · have h3r : ((2 * n - 2 - n : ℕ) : ℝ) ≤ #Heavy := by exact_mod_cast (by omega)
                linarith [Nat.cast_nonneg (α := ℝ) #NonNbr]
            have hn_r : (5000 : ℝ) ≤ n := by
              have h04 : (n : ℝ) ^ (0.4 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
              rw [Real.rpow_one] at h04; linarith
            have hdiv : ((2 * (n / 10) : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * (n : ℝ) := by
              have : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
              have hr : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
              push_cast; linarith
            have hsub_cast : ((2 * n - 2 - n : ℕ) : ℝ) = (n : ℝ) - 2 := by
              rw [show 2 * n - 2 - n = n - 2 by omega, Nat.cast_sub (by omega : 2 ≤ n)]
              push_cast; rfl
            rw [hsub_cast] at h4
            exact_mod_cast (by linarith : ((2 * (n / 10) : ℕ) : ℝ) ≤ #NonNbr)
          obtain ⟨W', hW'sub, hW'card⟩ := exists_subset_card_eq (by omega : n / 10 ≤ #NonNbr)
          have hrem : n / 10 ≤ #(NonNbr \ W') := by
            rw [card_sdiff, inter_eq_left.mpr hW'sub, hW'card]; omega
          obtain ⟨W'', hW''sub, hW''card⟩ := exists_subset_card_eq hrem
          obtain ⟨⟨w', w''⟩, hw_mem⟩ :=
            nonempty_interedges_of_card_div_ten hn hn4 hpre hdiff_G₀ hΔdeg hW'card hW''card
          rw [mem_interedges_iff] at hw_mem
          have hw'NN : w' ∈ NonNbr := hW'sub hw_mem.1
          have hw''NN : w'' ∈ NonNbr := sdiff_subset (hW''sub hw_mem.2.1)
          have hw'_heavy : (M₂.degree w' : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) :=
            not_lt.mp fun h ↦ (mem_sdiff.mp hw'NN).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hw''_heavy : (M₂.degree w'' : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) :=
            not_lt.mp fun h ↦ (mem_sdiff.mp hw''NN).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hw'1 := mem_sdiff.mp (mem_sdiff.mp hw'NN).1
          have hw''1 := mem_sdiff.mp (mem_sdiff.mp hw''NN).1
          simp only [mem_erase, mem_neighborFinset] at hw'1 hw''1
          exact ⟨v', v', w', w'', fun _ ↦ hv'2, fun h ↦ (h rfl).elim, hw_mem.2.2,
            hw'1.2, hw''1.2, hw'1.1.1.symm, hw''1.1.1.symm, hw'1.1.1.symm, hw''1.1.1.symm,
            hw'_heavy, hw''_heavy⟩
        · have hcod_G₀ := hpre.common_neighbors_bound hv'v''
          have hcod_pert := abs_common_neighbors_sub_le hdiff_G₀ (v := v') (w := v'')
            (B := 136 * (n : ℝ) ^ (0.6 : ℝ)) (hΔdeg v') (hΔdeg v'')
          have hcod_ub : (#(H.neighborFinset v' ∩ H.neighborFinset v'') : ℝ) ≤
              (n : ℝ) / 2 + 273 * (n : ℝ) ^ (0.6 : ℝ) := by
            linarith [(abs_sub_le_iff.mp hcod_G₀).1, (abs_sub_le_iff.mp hcod_pert).1]
          let Cand' := ((H.neighborFinset v'' \ H.neighborFinset v').erase v') \ Heavy
          let Cand'' := ((H.neighborFinset v' \ H.neighborFinset v'').erase v'') \ Heavy
          have hcand_size : ∀ (a b : V), a ≠ b →
              (#(H.neighborFinset b ∩ H.neighborFinset a) : ℝ) ≤
                (n : ℝ) / 2 + 273 * (n : ℝ) ^ (0.6 : ℝ) →
              n / 10 ≤ #(((H.neighborFinset b \ H.neighborFinset a).erase a) \ Heavy) := by
            intro a b _ hcod_ab
            have hdeg_b : (n : ℝ) - 8 * (n : ℝ) ^ (0.6 : ℝ) ≤ #(H.neighborFinset b) := by
              rw [card_neighborFinset_eq_degree]
              have hle : G₁.degree b ≤ H.degree b := (hdeg_rng b).1
              have hle_r : (G₁.degree b : ℝ) ≤ H.degree b := by exact_mod_cast hle
              linarith [hG₁min b]
            have hsdiff_eq : #(H.neighborFinset b \ H.neighborFinset a) +
                #(H.neighborFinset b ∩ H.neighborFinset a) = #(H.neighborFinset b) := by
              rw [add_comm]; exact card_inter_add_card_sdiff _ _
            have hsdiff_r : (n : ℝ) / 2 - 281 * (n : ℝ) ^ (0.6 : ℝ) ≤
                #(H.neighborFinset b \ H.neighborFinset a) := by
              have hsr : (#(H.neighborFinset b \ H.neighborFinset a) : ℝ) +
                  #(H.neighborFinset b ∩ H.neighborFinset a) = #(H.neighborFinset b) := by
                exact_mod_cast hsdiff_eq
              linarith
            let S₁ := (H.neighborFinset b \ H.neighborFinset a).erase a
            have hS₁ : (#(H.neighborFinset b \ H.neighborFinset a) : ℝ) - 1 ≤ #S₁ := by
              have hle1 : #(H.neighborFinset b \ H.neighborFinset a) ≤ #S₁ + 1 := by
                by_cases ha : a ∈ H.neighborFinset b \ H.neighborFinset a
                · rw [show #S₁ = #(H.neighborFinset b \ H.neighborFinset a) - 1 from
                    card_erase_of_mem ha]
                  omega
                · rw [show #S₁ = #(H.neighborFinset b \ H.neighborFinset a) from
                    by dsimp [S₁]; rw [erase_eq_of_notMem ha]]
                  omega
              have hr1' : (#(H.neighborFinset b \ H.neighborFinset a) : ℝ) ≤ (#S₁ : ℝ) + 1 := by
                exact_mod_cast hle1
              linarith
            have hfinal : (n : ℝ) / 2 - 281 * (n : ℝ) ^ (0.6 : ℝ) - 1 - (1 / 5 : ℝ) * (n : ℝ) ≤
                #(S₁ \ Heavy) := by
              have hs := le_card_sdiff Heavy S₁
              by_cases hcmp : #Heavy ≤ #S₁
              · have hsr : (#S₁ : ℝ) - (#Heavy : ℝ) ≤ #(S₁ \ Heavy) := by
                  rw [← Nat.cast_sub hcmp]; exact_mod_cast hs
                linarith
              · have hlt : (#S₁ : ℝ) ≤ (#Heavy : ℝ) := by exact_mod_cast (by omega : #S₁ ≤ #Heavy)
                linarith [Nat.cast_nonneg (α := ℝ) #(S₁ \ Heavy)]
            have hdiv : ((n / 10 : ℕ) : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
              have : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
              have hr : (10 : ℝ) * ((n / 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
              linarith
            have h5000_n : 5000 * (n : ℝ) ^ (0.6 : ℝ) ≤ (n : ℝ) := by
              have hn_r : (n : ℝ) = (n : ℝ) ^ (0.6 : ℝ) * (n : ℝ) ^ (0.4 : ℝ) := hr1
              have h6nn : 0 ≤ (n : ℝ) ^ (0.6 : ℝ) := Real.rpow_nonneg hn_pos.le (0.6 : ℝ)
              calc 5000 * (n : ℝ) ^ (0.6 : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) * (n : ℝ) ^ (0.6 : ℝ) :=
                    mul_le_mul_of_nonneg_right hn4 h6nn
                _ = (n : ℝ) := by rw [mul_comm, ← hn_r]
            have hsmall : 281 * (n : ℝ) ^ (0.6 : ℝ) + 1 ≤ (1 / 10 : ℝ) * (n : ℝ) := by linarith
            exact_mod_cast (by linarith : ((n / 10 : ℕ) : ℝ) ≤ #(S₁ \ Heavy))
          have hC' : n / 10 ≤ #Cand' :=
            hcand_size v' v'' hv'v'' (by rwa [inter_comm])
          have hC'' : n / 10 ≤ #Cand'' :=
            hcand_size v'' v' hv'v''.symm hcod_ub
          obtain ⟨W', hW'sub, hW'card⟩ := exists_subset_card_eq hC'
          obtain ⟨W'', hW''sub, hW''card⟩ := exists_subset_card_eq hC''
          obtain ⟨⟨w', w''⟩, hw_mem⟩ :=
            nonempty_interedges_of_card_div_ten hn hn4 hpre hdiff_G₀ hΔdeg hW'card hW''card
          rw [mem_interedges_iff] at hw_mem
          have hw'C : w' ∈ Cand' := hW'sub hw_mem.1
          have hw''C : w'' ∈ Cand'' := hW''sub hw_mem.2.1
          have hw'_heavy : (M₂.degree w' : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) :=
            not_lt.mp fun h ↦ (mem_sdiff.mp hw'C).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hw''_heavy : (M₂.degree w'' : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) :=
            not_lt.mp fun h ↦ (mem_sdiff.mp hw''C).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hw'1 := mem_erase.mp (mem_sdiff.mp hw'C).1
          have hw''1 := mem_erase.mp (mem_sdiff.mp hw''C).1
          have hw'2 := mem_sdiff.mp hw'1.2
          have hw''2 := mem_sdiff.mp hw''1.2
          simp only [mem_neighborFinset] at hw'2 hw''2
          exact ⟨v', v'', w', w'', fun h ↦ (hv'v'' h).elim, fun _ ↦ ⟨hv'1, hv''1⟩,
            hw_mem.2.2, hw'2.2, hw''2.2, hw'1.1.symm,
            H.ne_of_adj hw''2.1, H.ne_of_adj hw'2.1, hw''1.1.symm,
            hw'_heavy, hw''_heavy⟩
      obtain ⟨v', v'', w', w'', hcase_eq, hcase_ne, hw_adj, hn1_adj, hn2_adj,
        hv'w', hv'w'', hv''w', hv''w'', hw'_light, hw''_light⟩ := hex_switch
      let H' := ((H \ edgeGraph w' w'') ⊔ edgeGraph v' w') ⊔ edgeGraph v'' w''
      let M₂' := ((M₂ ⊔ edgeGraph w' w'') ⊔ edgeGraph v' w') ⊔ edgeGraph v'' w''
      obtain ⟨hdiff', hM'card, hH'deg, hM'deg_step⟩ :=
        switch_step_algebra hdiff hw_adj hn1_adj hn2_adj hv'w' hv'w'' hv''w' hv''w''
      have hdeg_rng' : ∀ x : V, G₁.degree x ≤ H'.degree x ∧ H'.degree x ≤ targetDeg n x := by
        intro x
        rw [hH'deg x]
        refine ⟨by have := (hdeg_rng x).1; omega, ?_⟩
        by_cases heq : v' = v''
        · subst heq
          by_cases hxv' : x = v'
          · subst hxv'; simp only [↓reduceIte]; exact hcase_eq rfl
          · simp only [hxv', ↓reduceIte, add_zero]; exact (hdeg_rng x).2
        · obtain ⟨hl1, hl2⟩ := hcase_ne heq
          by_cases hxv' : x = v'
          · subst hxv'; simp only [↓reduceIte, heq, add_zero]; omega
          · by_cases hxv'' : x = v''
            · subst hxv''; simp only [hxv', ↓reduceIte]; omega
            · simp only [hxv', hxv'', ↓reduceIte, add_zero]; exact (hdeg_rng x).2
      have hdef_dec : degDeficit n H' + 2 = k := by
        have hsum_H' : ∑ x : V, H'.degree x = (∑ x : V, H.degree x) + 2 := by
          rw [sum_congr rfl fun x _ ↦ hH'deg x]
          simp only [sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]; ring
        have hadd1 : degDeficit n H' + ∑ x : V, H'.degree x = ∑ x : V, targetDeg n x := by
          dsimp only [degDeficit]; rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hdeg_rng' x).2
        have hadd2 : degDeficit n H + ∑ x : V, H.degree x = ∑ x : V, targetDeg n x := by
          dsimp only [degDeficit]; rw [← sum_add_distrib]
          exact sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hdeg_rng x).2
        omega
      have hbud' : (M₂'.edgeSet.ncard : ℝ) + (3 / 2 : ℝ) * (degDeficit n H' : ℝ) ≤
          12 * (n : ℝ) ^ (1.6 : ℝ) := by
        have hm_r : (M₂'.edgeSet.ncard : ℝ) ≤ (M₂.edgeSet.ncard : ℝ) + 3 := by
          exact_mod_cast hM'card
        have hd_r : (degDeficit n H' : ℝ) + 2 = (k : ℝ) := by exact_mod_cast hdef_dec
        linarith
      have hMdeg' : ∀ x : V, (M₂'.degree x : ℝ) ≤
          120 * (n : ℝ) ^ (0.6 : ℝ) + 2 + ((H'.degree x - G₁.degree x : ℕ) : ℝ) := fun x ↦ by
        have hstep_r : (M₂'.degree x : ℝ) ≤ (M₂.degree x : ℝ) +
            ((if x = w' ∨ x = w'' then 2
              else (if x = v' then 1 else 0) + (if x = v'' then 1 else 0) : ℕ) : ℝ) := by
          exact_mod_cast hM'deg_step x
        by_cases hxw : x = w' ∨ x = w''
        · simp only [hxw, ↓reduceIte, Nat.cast_ofNat] at hstep_r
          have hw_le : (M₂.degree x : ℝ) ≤ 120 * (n : ℝ) ^ (0.6 : ℝ) := by
            rcases hxw with rfl | rfl <;> assumption
          linarith [Nat.cast_nonneg (α := ℝ) (H'.degree x - G₁.degree x)]
        · simp only [hxw, ↓reduceIte] at hstep_r
          have hinc_eq : H'.degree x - G₁.degree x = (H.degree x - G₁.degree x) +
              ((if x = v' then 1 else 0) + (if x = v'' then 1 else 0)) := by
            have := (hdeg_rng x).1; rw [hH'deg x]; omega
          rw [hinc_eq, Nat.cast_add]
          linarith [hMdeg x]
      exact ih (degDeficit n H') (by omega) H' M₂' rfl hdiff' hdeg_rng' hbud' hMdeg'
  have hinit_def : (degDeficit n G₁ : ℝ) ≤ 8 * (n : ℝ) ^ (1.6 : ℝ) := by
    have hadd : degDeficit n G₁ + ∑ x : V, G₁.degree x = ∑ x : V, targetDeg n x := by
      dsimp only [degDeficit]; rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ Nat.sub_add_cancel ((hG₁max x).trans (targetDeg_bounds x).1)
    have ht_ub : ((∑ x : V, targetDeg n x : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ 2 + (n : ℝ) := by
      rw [sum_targetDeg_eq hn1, ceil_fitEdgeCount_eq hn1, Nat.cast_mul, Nat.cast_ofNat]
      have hdiv : 2 * (((n + 1) * (2 * n - 1) + 1) / 2) ≤ (n + 1) * (2 * n - 1) + 1 :=
        Nat.mul_div_le _ 2
      have hdiv_r : (2 : ℝ) * ((((n + 1) * (2 * n - 1) + 1) / 2 : ℕ) : ℝ) ≤
          ((n : ℝ) + 1) * (2 * (n : ℝ) - 1) + 1 := by
        calc (2 : ℝ) * ((((n + 1) * (2 * n - 1) + 1) / 2 : ℕ) : ℝ)
            = ((2 * (((n + 1) * (2 * n - 1) + 1) / 2) : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ (((n + 1) * (2 * n - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast hdiv
          _ = ((n : ℝ) + 1) * (2 * (n : ℝ) - 1) + 1 := by
              rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
                Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      nlinarith
    have hG₁_sum : ((∑ x : V, G₁.degree x : ℕ) : ℝ) ≥
        2 * (n : ℝ) ^ 2 - (n : ℝ) - 6 * (n : ℝ) ^ (1.6 : ℝ) := by
      have hsum_eq : ∑ x : V, G₁.degree x + ∑ x : V, D₁.degree x = ∑ x : V, G₀.degree x := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        have h0 := degree_sdiff_add_degree hDG x
        rwa [← degree_eq_of_eq hG₁ x] at h0
      have hD₁_sum : ((∑ x : V, D₁.degree x : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ (1.6 : ℝ) := by
        have hd : ((∑ x : V, D₁.degree x : ℕ) : ℝ) = 2 * (#D₁.edgeFinset : ℝ) := by
          exact_mod_cast D₁.sum_degrees_eq_twice_card_edges
        linarith
      have hG₀_sum : ((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) - (n : ℝ) ^ (0.6 : ℝ)) ≤
          ((∑ x : V, G₀.degree x : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        calc ((2 * n - 1 : ℕ) : ℝ) * ((n : ℝ) - (n : ℝ) ^ (0.6 : ℝ))
            = ∑ _x : V, ((n : ℝ) - (n : ℝ) ^ (0.6 : ℝ)) := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ ∑ x : V, (G₀.degree x : ℝ) :=
              sum_le_sum fun x _ ↦ by linarith [(abs_sub_le_iff.mp (hpre.degree_bound x)).2]
      have hcast_2n : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hcast_2n] at hG₀_sum
      have hsum_r : ((∑ x : V, G₁.degree x : ℕ) : ℝ) + ((∑ x : V, D₁.degree x : ℕ) : ℝ) =
          ((∑ x : V, G₀.degree x : ℕ) : ℝ) := by exact_mod_cast hsum_eq
      rw [hr16]; nlinarith [Real.rpow_nonneg hn_pos.le (0.6 : ℝ)]
    have hadd_r : (degDeficit n G₁ : ℝ) + ((∑ x : V, G₁.degree x : ℕ) : ℝ) =
        ((∑ x : V, targetDeg n x : ℕ) : ℝ) := by exact_mod_cast hadd
    have hn_le_16 : 2 * (n : ℝ) ≤ 2 * (n : ℝ) ^ (1.6 : ℝ) := by rw [hr16]; nlinarith
    linarith
  have hbot_card : ((⊥ : SimpleGraph V).edgeSet.ncard : ℝ) = 0 := by simp
  have hbot_deg : ∀ x : V, ((⊥ : SimpleGraph V).degree x : ℝ) ≤
      120 * (n : ℝ) ^ (0.6 : ℝ) + 2 + ((G₁.degree x - G₁.degree x : ℕ) : ℝ) := by
    intro x; simp only [IsIsolated.bot, IsIsolated.degree_eq_zero, CharP.cast_eq_zero, Nat.sub_self,
      add_zero]; positivity
  exact loop (degDeficit n G₁) G₁ ⊥ rfl (adjDiffLe_refl G₁)
    (fun x ↦ ⟨le_rfl, (hG₁max x).trans (targetDeg_bounds x).1⟩)
    (by linarith [hbot_card]) hbot_deg

end Stage2

/-! ### 5. Main Existence Theorem for `n`-Fit Graphs -/

section MainTheorem

/-- For every sufficiently large natural number `n`, there exists a finite simple graph `G` on
`Fin (2 * n - 1)` with decidable adjacency satisfying `IsNFit n G`. -/
theorem exists_isNFit :
    ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
      ∃ (G : SimpleGraph (Fin (2 * n - 1))) (_ : DecidableRel G.Adj), IsNFit n G := by
  obtain ⟨n_rand, hrand⟩ := exists_isPreFit
  set M : ℕ := 5000 ^ 10
  refine ⟨max n_rand M, fun {n} hn ↦ ?_⟩
  have hn_rand : n_rand ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M ≤ n := le_trans (le_max_right _ _) hn
  have hM_pos : 5000 ≤ M := le_self_pow₀ (by omega : 1 ≤ 5000) (by omega : 10 ≠ 0)
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hr01 : (5000 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
    have hn_r : ((5000 : ℝ) ^ (10 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hnM
    calc (5000 : ℝ) = (5000 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = ((5000 : ℝ) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ (n : ℝ) ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) hn_r (by norm_num)
  have hr04 : (5000 : ℝ) ≤ (n : ℝ) ^ (0.4 : ℝ) :=
    hr01.trans (Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num))
  have hr06 : (4 : ℝ) ≤ (n : ℝ) ^ (0.6 : ℝ) :=
    (by norm_num : (4 : ℝ) ≤ 5000).trans
      (hr01.trans (Real.rpow_le_rpow_of_exponent_le hn1_r (by norm_num)))
  obtain ⟨G₀, instG₀, hpre⟩ := hrand hn_rand
  obtain ⟨G₁, D₁, instG₁, instD₁, hDG, hG₁, hD₁card, hD₁deg, hG₁max, hG₁min⟩ :=
    stage1_prune hn2 (by linarith) G₀ hpre
  obtain ⟨G, M₂, instG, instM₂, hdiff₂, hGdeg, hM₂deg⟩ :=
    stage2_switch hn2 hr04 hr06 hpre hDG hG₁ hD₁card hD₁deg hG₁max hG₁min
  let Δ := D₁ ⊔ M₂
  let instΔ : DecidableRel Δ.Adj := Classical.decRel _
  have hdiff_all : AdjDiffLe G₀ G Δ := by
    rw [hG₁] at hdiff₂; exact adjDiffLe_trans (adjDiffLe_sdiff G₀ D₁) hdiff₂
  have hΔdeg : ∀ x : Fin (2 * n - 1), (Δ.degree x : ℝ) ≤ 136 * (n : ℝ) ^ (0.6 : ℝ) := fun x ↦ by
    have hsup : (Δ.degree x : ℝ) ≤ (D₁.degree x : ℝ) + (M₂.degree x : ℝ) := by
      exact_mod_cast degree_sup_le D₁ M₂ x
    linarith [hD₁deg x, hM₂deg x]
  refine ⟨G, instG, isNFit_iff.mpr ⟨hn1, Fintype.card_fin _, ?_, ?_, ?_, ?_⟩⟩
  · have hsum_deg : 2 * #G.edgeFinset = 2 * ⌈((n + 1 : ℝ) * (2 * (n : ℝ) - 1)) / 2⌉₊ := by
      rw [← G.sum_degrees_eq_twice_card_edges, sum_congr rfl fun x _ ↦ hGdeg x,
        sum_targetDeg_eq hn1]
    omega
  · intro v
    rw [hGdeg v]
    exact (targetDeg_bounds v).1
  · intro v w hvw
    have hcod_G₀ := hpre.common_neighbors_bound hvw
    have hcod_pert := abs_common_neighbors_sub_le hdiff_all (v := v) (w := w)
      (B := 136 * (n : ℝ) ^ (0.6 : ℝ)) (hΔdeg v) (hΔdeg w)
    have htri : |(#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ) - (n : ℝ) / 2| ≤
        273 * (n : ℝ) ^ (0.6 : ℝ) := by
      linarith [(abs_sub_le_iff.mp hcod_G₀).1, (abs_sub_le_iff.mp hcod_G₀).2,
        (abs_sub_le_iff.mp hcod_pert).1, (abs_sub_le_iff.mp hcod_pert).2,
        abs_sub_le (#(G.neighborFinset v ∩ G.neighborFinset w) : ℝ)
          (#(G₀.neighborFinset v ∩ G₀.neighborFinset w) : ℝ) ((n : ℝ) / 2)]
    refine htri.trans ?_
    rw [show (0.7 : ℝ) = (0.6 : ℝ) + (0.1 : ℝ) by norm_num, Real.rpow_add hn_pos]
    nlinarith [Real.rpow_nonneg hn_pos.le (0.6 : ℝ)]
  · intro S T
    have hint_G₀ := hpre.interedges_bound S T
    have hint_pert := abs_interedges_sub_le hdiff_all (S := S) (T := T)
      (B := 136 * (n : ℝ) ^ (0.6 : ℝ)) (fun x _ ↦ hΔdeg x)
    have hS_le : (#S : ℝ) ≤ 2 * (n : ℝ) := by
      have h1 : #S ≤ 2 * n := (card_le_univ S).trans (by simp)
      exact_mod_cast h1
    have hr16 : (n : ℝ) ^ (1.6 : ℝ) = (n : ℝ) * (n : ℝ) ^ (0.6 : ℝ) := by
      rw [show (1.6 : ℝ) = (1 : ℝ) + (0.6 : ℝ) by norm_num, Real.rpow_add hn_pos, Real.rpow_one]
    have htri : |(#(G.interedges S T) : ℝ) - (#S : ℝ) * (#T : ℝ) / 2| ≤
        273 * (n : ℝ) ^ (1.6 : ℝ) := by
      have hp_ub : (#S : ℝ) * (136 * (n : ℝ) ^ (0.6 : ℝ)) ≤ 272 * (n : ℝ) ^ (1.6 : ℝ) := by
        rw [hr16]; nlinarith [Real.rpow_nonneg hn_pos.le (0.6 : ℝ)]
      have habs := abs_sub_le (#(G.interedges S T) : ℝ)
        (#(G₀.interedges S T) : ℝ) ((#S : ℝ) * (#T : ℝ) / 2)
      linarith
    refine htri.trans ?_
    rw [show (1.7 : ℝ) = (1.6 : ℝ) + (0.1 : ℝ) by norm_num, Real.rpow_add hn_pos]
    nlinarith [Real.rpow_nonneg hn_pos.le (1.6 : ℝ)]

end MainTheorem

end Papers.arxiv_2208_08350
