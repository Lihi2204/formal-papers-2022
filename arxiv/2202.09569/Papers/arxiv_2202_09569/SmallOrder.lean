/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanting Zhang, Zhenzhen Lou, "Maxima of the
   Q-index: Graphs with no K1,t-minor", arXiv:2202.09569, https://arxiv.org/abs/2202.09569, DOI:
   https://doi.org/10.1016/j.laa.2022.08.004. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09569.ExtremalBase

import Mathlib.Topology.Order.IntermediateValue

/-!
# Small-Order Extremal Graphs (`n = t + 1`): Lemma 3.4 and Theorem 1.5

This module proves **Lemma 3.4** (`lem::3.4`) and the `n = t + 1` case of **Theorem 1.5**
(`thm::1.5`) in Zhang–Lou (`arXiv:2202.09569`), characterizing the unique `K_{1,t}`-minor-free
connected graphs of order `n = t + 1` maximizing the signless Laplacian spectral radius `q₁(G)`:

- For even `n = t + 1 ≥ 4`, the unique maximizer is `K_n \ (n/2) K_{1,1}`
  (`completeMinusMatching n`).
- For odd `n = t + 1 ≥ 5`, as corrected in `README.md#formalization-notes`, the unique maximizer is
  `K_n \ (K_{1,2} ⊔ ((n - 3)/2) K_{1,1})` (`completeMinusStarAndMatching n`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.09569`):
- `lem::3.4` (`main.tex:261-288`): `outer_singleton_of_card_add_one`,
  `neighborFinset_outer_eq_nearApexA1_of_small`,
  `card_filter_adj_eq_sub_three_of_mem_nearApexA1_of_small`.
- `thm::1.5` (`n = t + 1` even, `main.tex:293-296`):
  `exists_iso_completeMinusMatching_of_extremal_even`.
- `thm::1.5` (`n = t + 1` odd, `main.tex:297-344`, repaired):
  `exists_iso_completeMinusStarAndMatching_of_extremal_odd`.

## Formalization Notes

See `README.md#formalization-notes`: in `main.tex:342`, the odd `n = t + 1` case states
`K_n \ ((n-1)/2) K_{1,1}` (`completeMinusMatching n`), which contains a vertex of degree `t` and
is not `K_{1,t}`-minor free; the proof here establishes `|A₁| = t - 2` (`|A₀| = 1`) and deduces
uniqueness of the repaired extremal graph `completeMinusStarAndMatching n`.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2202_09569

open SimpleGraph

/-! ### 1. Lemma 3.4: Structural Properties when `n = t + 1` -/

section Lemma34

private def addEdge {V : Type*} (G : SimpleGraph V) (a b : V) : SimpleGraph V where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ ((x = a ∧ y = b) ∨ (x = b ∧ y = a)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl h.symm
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl x h
    · exact hne rfl⟩

private lemma le_addEdge {V : Type*} (G : SimpleGraph V) (a b : V) : G ≤ addEdge G a b :=
  fun _ _ h ↦ Or.inl h

private lemma lt_addEdge {V : Type*} {G : SimpleGraph V} {a b : V} (hab : a ≠ b)
    (hnadj : ¬ G.Adj a b) : G < addEdge G a b := by
  refine lt_of_le_of_ne (le_addEdge G a b) fun heq ↦ hnadj ?_
  have hadj : (addEdge G a b).Adj a b := Or.inr ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
  rwa [← heq] at hadj

private lemma degree_addEdge_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b : V} [DecidableRel (addEdge G a b).Adj] (z : V) :
    (addEdge G a b).degree z ≤
      if z = a ∨ z = b then G.degree z + 1 else G.degree z := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  split_ifs with hz
  · have hsub : (addEdge G a b).neighborFinset z ⊆
        insert (if z = a then b else a) (G.neighborFinset z) := by
      intro y hy
      rw [mem_neighborFinset] at hy
      rw [Finset.mem_insert, mem_neighborFinset]
      rcases hy with hy | ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Or.inr hy
      · exact Or.inl (by simp [h1, h2])
      · refine Or.inl ?_
        rw [h1, h2]
        split_ifs with h
        · exact h.symm
        · rfl
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  · have hsub : (addEdge G a b).neighborFinset z ⊆ G.neighborFinset z := by
      intro y hy
      rw [mem_neighborFinset] at hy ⊢
      rcases hy with hy | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hy
      · exact absurd (Or.inl rfl) hz
      · exact absurd (Or.inr rfl) hz
    exact Finset.card_le_card hsub

private lemma isStarMinorFree_addEdge_of_deg_le {V : Type*} [Fintype V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 2 ≤ t)
    (hcard : Fintype.card V = t + 1) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree t H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {a b : V} (hab : a ≠ b) (hnadj : ¬ G.Adj a b)
    (ha : G.degree a ≤ t - 2) (hb : G.degree b ≤ t - 2) : False := by
  classical
  let G' := addEdge G a b
  have hlt : G < G' := lt_addEdge hab hnadj
  have hconn' : G'.Connected := hconn.mono hlt.le
  have hdeg' : ∀ z : V, G'.degree z < t := fun z ↦ by
    have hdz := degree_addEdge_le (G := G) (a := a) (b := b) z
    split_ifs at hdz with hz
    · rcases hz with hza | hzb
      · rw [hza] at hdz ⊢; change (addEdge G a b).degree a < t; omega
      · rw [hzb] at hdz ⊢; change (addEdge G a b).degree b < t; omega
    · exact hdz.trans_lt (hfree.degree_lt z)
  have hfree' := isStarMinorFree_of_card_eq_add_one_of_forall_degree_lt G' hcard hdeg'
  exact absurd (hconn'.signlessLapSpectralRadius_lt_of_lt_right hlt)
    (not_lt.mpr (hmax G' hconn' hfree'))

/-- When `n = t + 1` and `|N_G(u)| = t - 1`, `outerVerts G u` is a singleton `{w}`. -/
theorem outer_singleton_of_card_add_one {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} (ht : 3 ≤ t)
    (hcard : Fintype.card V = t + 1) (hdeg : (G.neighborFinset u).card = t - 1) :
    ∃ w : V, outerVerts G u = {w} := by
  have h1 : (outerVerts G u).card = 1 := by
    rw [card_outerVerts_eq hcard hdeg (by omega)]
    omega
  exact Finset.card_eq_one.mp h1

private lemma mem_neighborFinset_or_eq_of_outer_singleton {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hout : outerVerts G u = {w}) (z : V) :
    z = u ∨ z = w ∨ z ∈ G.neighborFinset u := by
  by_cases hzu : z = u
  · exact Or.inl hzu
  · by_cases hzA : z ∈ G.neighborFinset u
    · exact Or.inr (Or.inr hzA)
    · have hz_out : z ∈ outerVerts G u := mem_outerVerts.mpr ⟨hzu, by simpa using hzA⟩
      rw [hout, Finset.mem_singleton] at hz_out
      exact Or.inr (Or.inl hz_out)

private lemma degree_le_add_two_filter {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (hout : outerVerts G u = {w}) (v : V) :
    G.degree v ≤ ((G.neighborFinset u).filter (G.Adj v)).card + 2 := by
  have hsub : G.neighborFinset v ⊆
      insert u (insert w ((G.neighborFinset u).filter (G.Adj v))) := by
    intro z hz
    rw [mem_neighborFinset] at hz
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_filter]
    rcases mem_neighborFinset_or_eq_of_outer_singleton hout z with rfl | rfl | hzA
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨hzA, hz⟩)
  rw [← card_neighborFinset_eq_degree]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_insert_le u (insert w ((G.neighborFinset u).filter (G.Adj v)))
  have h3 := Finset.card_insert_le w ((G.neighborFinset u).filter (G.Adj v))
  omega

/-- **Lemma 3.4(i)** (`lem::3.4`, `main.tex:264, 270-273`): if `n = t + 1`, `|N_G(u)| = t - 1`,
and `w ∈ outerVerts G u`, then `N_G(w) = A₁`. -/
theorem neighborFinset_outer_eq_nearApexA1_of_small {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hcard : Fintype.card V = t + 1) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree t H → H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {u w : V} (huA : (G.neighborFinset u).card = t - 1) (hw : w ∈ outerVerts G u) :
    G.neighborFinset w = nearApexA1 G t u := by
  obtain ⟨w', hw'_eq⟩ := outer_singleton_of_card_add_one ht hcard huA
  have hww' : w = w' := by simpa [hw'_eq] using hw
  rw [← hww'] at hw'_eq
  ext v
  constructor
  · intro hv
    rw [mem_neighborFinset] at hv
    have hvA : v ∈ G.neighborFinset u := by
      rcases mem_neighborFinset_or_eq_of_outer_singleton hw'_eq v with rfl | rfl | hvA
      · exact absurd hv.symm (mem_outerVerts.mp hw).2
      · exact absurd hv (G.loopless.irrefl _)
      · exact hvA
    exact secondNbr_adj_mem_nearApexA1 hfree hvA hw hv.symm
  · intro hvA1
    rw [mem_neighborFinset]
    by_contra hnadj
    have hvA : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hvA1).1
    have hvw : v ≠ w := ne_of_mem_outerVerts_of_mem_neighborFinset hvA hw
    have hdeg_v : G.degree v ≤ t - 2 := by
      have hsub : G.neighborFinset v ⊆ insert u ((G.neighborFinset u).filter (G.Adj v)) := by
        intro z hz
        rw [mem_neighborFinset] at hz
        rw [Finset.mem_insert, Finset.mem_filter]
        rcases mem_neighborFinset_or_eq_of_outer_singleton hw'_eq z with rfl | rfl | hzA
        · exact Or.inl rfl
        · exact absurd hz.symm hnadj
        · exact Or.inr ⟨hzA, hz⟩
      have hcard_flt := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hvA1
      rw [← card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
    have hdeg_w : G.degree w ≤ t - 2 := by
      have hsub : G.neighborFinset w ⊆ (G.neighborFinset u).erase v := by
        intro z hz
        rw [mem_neighborFinset] at hz
        refine Finset.mem_erase.mpr ⟨fun h ↦ hnadj (h ▸ hz), ?_⟩
        rcases mem_neighborFinset_or_eq_of_outer_singleton hw'_eq z with rfl | rfl | hzA
        · exact absurd hz.symm (mem_outerVerts.mp hw).2
        · exact absurd hz (G.loopless.irrefl _)
        · exact hzA
      rw [← card_neighborFinset_eq_degree]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hvA, huA] at hle
      exact hle
    exact isStarMinorFree_addEdge_of_deg_le (by omega) hcard hconn hfree hmax
      hvw (fun h ↦ hnadj h.symm) hdeg_v hdeg_w

private lemma exists_nonadj_nearApexA1 {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    {u v₀ : V} (huA : (G.neighborFinset u).card = t - 1) (hv₀ : v₀ ∈ nearApexA1 G t u) :
    ∃ v₁ ∈ nearApexA1 G t u, v₁ ≠ v₀ ∧ ¬ G.Adj v₀ v₁ := by
  have hv₀A : v₀ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₀).mpr (mem_nearApexA1.mp hv₀).1
  have hle := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hv₀
  have hsub : (G.neighborFinset u).filter (G.Adj v₀) ⊆ (G.neighborFinset u).erase v₀ :=
    fun z hz ↦ Finset.mem_erase.mpr
      ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm, (Finset.mem_filter.mp hz).1⟩
  have hne : (((G.neighborFinset u).erase v₀) \
      (G.neighborFinset u).filter (G.Adj v₀)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem hv₀A, huA]
    omega
  obtain ⟨v₁, hv₁⟩ := hne
  rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hv₁
  refine ⟨v₁, ?_, hv₁.1.1, fun h ↦ hv₁.2 ⟨hv₁.1.2, h⟩⟩
  rw [mem_nearApexA1, ← mem_neighborFinset]
  refine ⟨hv₁.1.2, fun h0 ↦ hv₁.2 ⟨hv₁.1.2, ?_⟩⟩
  have hv₁A0 : v₁ ∈ nearApexA0 G t u := by
    rw [mem_nearApexA0, ← mem_neighborFinset]
    exact ⟨hv₁.1.2, h0⟩
  exact (adj_of_mem_nearApexA0 huA hv₁A0 hv₀A hv₁.1.1.symm).symm

private lemma rotateEdges_singleton_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₀ w v₁ : V}
    (hwv₁ : G.Adj w v₁) (hv₁v₀ : v₁ ≠ v₀) (hnv₀v₁ : ¬ G.Adj v₀ v₁)
    [DecidableRel (G.rotateEdges v₀ w {v₁}).Adj] :
    (G.rotateEdges v₀ w {v₁}).degree v₀ ≤ G.degree v₀ + 1 ∧
      (G.rotateEdges v₀ w {v₁}).degree w ≤ G.degree w ∧
      ∀ z : V, z ≠ v₀ → z ≠ w → (G.rotateEdges v₀ w {v₁}).degree z = G.degree z := by
  classical
  let G' := G.rotateEdges v₀ w {v₁}
  have hv₀_deg : G'.degree v₀ ≤ G.degree v₀ + 1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hsub : G'.neighborFinset v₀ ⊆ insert v₁ (G.neighborFinset v₀) := by
      intro z hz
      rw [mem_neighborFinset, rotateEdges_adj] at hz
      rw [Finset.mem_insert, mem_neighborFinset]
      rcases hz with ⟨hz, _⟩ | ⟨_, hzS, _, _⟩ | ⟨_, _, hadj⟩
      · exact Or.inr hz
      · exact Or.inl hzS
      · exact absurd rfl hadj.2.1
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hw_deg : G'.degree w ≤ G.degree w := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    have hsub : G'.neighborFinset w ⊆ G.neighborFinset w := by
      intro z hz
      rw [mem_neighborFinset, rotateEdges_adj] at hz
      rw [mem_neighborFinset]
      rcases hz with ⟨hz, _⟩ | ⟨hwv₀, hzS, _, _⟩ | ⟨_, hzS, _, _⟩
      · exact hz
      · exact absurd (hwv₀ ▸ hzS ▸ hwv₁) hnv₀v₁
      · exact absurd hzS (G.ne_of_adj hwv₁)
    exact Finset.card_le_card hsub
  refine ⟨hv₀_deg, hw_deg, fun z hzv₀ hzw ↦ ?_⟩
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases hzv₁ : z = v₁
  · subst hzv₁
    have heq : G'.neighborFinset z = insert v₀ ((G.neighborFinset z).erase w) := by
      ext y
      simp only [G', mem_neighborFinset, rotateEdges_adj, Finset.mem_insert, Finset.mem_erase,
        Set.mem_singleton_iff]
      constructor
      · rintro (⟨hy, hnd⟩ | ⟨hyv₀, _⟩ | ⟨hyv₀, _⟩)
        · by_cases hyw : y = w
          · exact absurd (Or.inr ⟨hyw, trivial, hwv₁, hv₁v₀, hnv₀v₁⟩) hnd
          · exact Or.inr ⟨hyw, hy⟩
        · exact absurd hyv₀ hzv₀
        · exact Or.inl hyv₀
      · rintro (rfl | ⟨hyw, hy⟩)
        · exact Or.inr (Or.inr ⟨rfl, trivial, hwv₁, hv₁v₀, hnv₀v₁⟩)
        · refine Or.inl ⟨hy, ?_⟩
          rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> [exact hzw h1; exact hyw h1]
    have hw_mem : w ∈ G.neighborFinset z := (G.mem_neighborFinset z w).mpr hwv₁.symm
    have hv₀_notMem : v₀ ∉ (G.neighborFinset z).erase w := fun h ↦
      hnv₀v₁ ((G.mem_neighborFinset z v₀).mp (Finset.mem_erase.mp h).2).symm
    rw [heq, Finset.card_insert_of_notMem hv₀_notMem, Finset.card_erase_of_mem hw_mem]
    have hpos : 1 ≤ (G.neighborFinset z).card := Finset.card_pos.mpr ⟨w, hw_mem⟩
    omega
  · have heq : G'.neighborFinset z = G.neighborFinset z := by
      ext y
      simp only [G', mem_neighborFinset, rotateEdges_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hy, _⟩ | ⟨hzv₀', _⟩ | ⟨_, hzS, _⟩)
        · exact hy
        · exact absurd hzv₀' hzv₀
        · exact absurd hzS hzv₁
      · intro hy
        refine Or.inl ⟨hy, ?_⟩
        rintro (⟨h1, _⟩ | ⟨_, hyS, _⟩) <;> [exact hzw h1; exact hzv₁ hyS]
    rw [heq]

/-- **Lemma 3.4(ii)** (`lem::3.4`, `main.tex:266, 275-288`): if `n = t + 1`, `u` attains the
maximum entry of a positive Perron eigenvector, and `v₀ ∈ A₁`, then `d_A(v₀) = t - 3`. -/
theorem card_filter_adj_eq_sub_three_of_mem_nearApexA1_of_small {V : Type*} [Fintype V]
    [DecidableEq V] {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hcard : Fintype.card V = t + 1) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree t H → H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ z, x z ≤ x u) {v₀ : V} (hv₀ : v₀ ∈ nearApexA1 G t u) :
    ((G.neighborFinset u).filter (G.Adj v₀)).card = t - 3 := by
  have huA : (G.neighborFinset u).card = t - 1 :=
    card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  have hle := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hv₀
  by_contra hne
  have hlt : ((G.neighborFinset u).filter (G.Adj v₀)).card ≤ t - 4 := by omega
  have ht4 : 4 ≤ t := by omega
  obtain ⟨w, hw_eq⟩ := outer_singleton_of_card_add_one ht hcard huA
  have hw : w ∈ outerVerts G u := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hNw : G.neighborFinset w = nearApexA1 G t u :=
    neighborFinset_outer_eq_nearApexA1_of_small ht hcard hconn hfree hmax huA hw
  obtain ⟨v₁, hv₁A1, hv₁_ne_v₀, hnv₀v₁⟩ := exists_nonadj_nearApexA1 ht huA hv₀
  have hv₀A : v₀ ∈ G.neighborFinset u := (G.mem_neighborFinset u v₀).mpr (mem_nearApexA1.mp hv₀).1
  have hv₁A : v₁ ∈ G.neighborFinset u :=
    (G.mem_neighborFinset u v₁).mpr (mem_nearApexA1.mp hv₁A1).1
  have hwv₁ : G.Adj w v₁ := by rw [← mem_neighborFinset, hNw]; exact hv₁A1
  have hwv₀ : G.Adj w v₀ := by rw [← mem_neighborFinset, hNw]; exact hv₀
  have hdeg_v₀ : G.degree v₀ ≤ t - 2 := by
    have := degree_le_add_two_filter hw_eq v₀; omega
  have hv₁_degA : ((G.neighborFinset u).filter (G.Adj v₁)).card = t - 3 := by
    have hle1 := card_filter_adj_le_sub_three_of_mem_nearApexA1 huA hv₁A1
    by_contra hne1
    have hlt1 : ((G.neighborFinset u).filter (G.Adj v₁)).card ≤ t - 4 := by omega
    have hdeg_v₁ : G.degree v₁ ≤ t - 2 := by
      have := degree_le_add_two_filter hw_eq v₁; omega
    exact isStarMinorFree_addEdge_of_deg_le (by omega) hcard hconn hfree hmax
      hv₁_ne_v₀.symm hnv₀v₁ hdeg_v₀ hdeg_v₁
  let S : Finset V := ((G.neighborFinset u).erase v₀).erase v₁
  have hv₁_in_erase : v₁ ∈ (G.neighborFinset u).erase v₀ :=
    Finset.mem_erase.mpr ⟨hv₁_ne_v₀, hv₁A⟩
  have hS_card : S.card = t - 3 := by
    rw [Finset.card_erase_of_mem hv₁_in_erase, Finset.card_erase_of_mem hv₀A, huA]
    omega
  have hv₁_flt_eq : (G.neighborFinset u).filter (G.Adj v₁) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hv₁_degA, hS_card])
    intro z hz
    rw [Finset.mem_filter] at hz
    exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hz.2).symm, Finset.mem_erase.mpr
      ⟨fun h ↦ hnv₀v₁ (h ▸ hz.2.symm), hz.1⟩⟩
  have hNu_eq : G.neighborFinset u = insert v₀ (insert v₁ S) := by
    ext z
    simp only [S, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun hz ↦ by by_cases h0 : z = v₀ <;> by_cases h1 : z = v₁ <;> tauto,
      by rintro (rfl | rfl | ⟨_, _, hz⟩) <;> assumption⟩
  have hNv₁_eq : G.neighborFinset v₁ = insert u (insert w S) := by
    ext z
    have hmem_S : z ∈ S ↔ z ∈ (G.neighborFinset u).filter (G.Adj v₁) := by rw [hv₁_flt_eq]
    rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, hmem_S, Finset.mem_filter]
    constructor
    · intro hz
      rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq z with rfl | rfl | hzA
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hzA, hz⟩)
    · rintro (hzu | hzw | ⟨_, hz⟩)
      · rw [hzu]; exact ((G.mem_neighborFinset u v₁).mp hv₁A).symm
      · rw [hzw]; exact hwv₁.symm
      · exact hz
  have hv₀_not_v₁S : v₀ ∉ insert v₁ S := by
    simp only [S, Finset.mem_insert, Finset.mem_erase]; tauto
  have hv₁_not_S : v₁ ∉ S := Finset.notMem_erase _ _
  have hu_not_wS : u ∉ insert w S := by
    simp only [S, Finset.mem_insert, Finset.mem_erase]
    rintro (rfl | ⟨_, _, huA'⟩)
    · exact (mem_outerVerts.mp hw).1.symm rfl
    · exact G.notMem_neighborFinset_self u huA'
  have hw_not_S : w ∉ S := by
    simp only [S, Finset.mem_erase]
    rintro ⟨_, _, hwA⟩
    exact (mem_outerVerts.mp hw).2 ((G.mem_neighborFinset u w).mp hwA)
  have hdeg_v₁ : G.degree v₁ = t - 1 := by
    rw [← card_neighborFinset_eq_degree, hNv₁_eq, Finset.card_insert_of_notMem hu_not_wS,
      Finset.card_insert_of_notMem hw_not_S, hS_card]
    omega
  have hrow_u := congrFun hx_eig u
  have hrow_v₁ := congrFun hx_eig v₁
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
    ← card_neighborFinset_eq_degree, huA, hNu_eq,
    Finset.sum_insert hv₀_not_v₁S, Finset.sum_insert hv₁_not_S] at hrow_u
  rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hdeg_v₁, hNv₁_eq,
    Finset.sum_insert hu_not_wS, Finset.sum_insert hw_not_S] at hrow_v₁
  have hq_gt := two_mul_sub_three_lt_signlessLapSpectralRadius ht (by omega) hcard hmax
  have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast] at hrow_u hrow_v₁
  have hxw_le : x w ≤ x v₀ := by
    have ht4' : (4 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht4
    have hqt_pos : 0 < G.signlessLapSpectralRadius - (t : ℝ) + 2 := by linarith
    have hid : (G.signlessLapSpectralRadius - (t : ℝ) + 2) * (x u - x v₁) = x v₀ - x w := by
      linarith
    have hnn : 0 ≤ (G.signlessLapSpectralRadius - (t : ℝ) + 2) * (x u - x v₁) :=
      mul_nonneg hqt_pos.le (sub_nonneg.mpr (hu_max v₁))
    linarith
  let G' := G.rotateEdges v₀ w ({v₁} : Set V)
  let _ : DecidableRel G'.Adj := Classical.decRel _
  have hS_sub : ({v₁} : Set V) ⊆ G.neighborSet w \ insert v₀ (G.neighborSet v₀) := by
    rintro z rfl
    exact ⟨hwv₁, fun h ↦ by rcases h with rfl | h <;> [exact hv₁_ne_v₀ rfl; exact hnv₀v₁ h]⟩
  have hconn' : G'.Connected := by
    rw [connected_iff]
    refine ⟨?_, ⟨u⟩⟩
    have hto_u : ∀ z : V, G'.Reachable z u := fun z ↦ by
      rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq z with hzu | hzw | hzA
      · rw [hzu]
      · have hwv₀' : G'.Adj w v₀ := by
          refine Or.inl ⟨hwv₀, ?_⟩
          rintro (⟨_, hv₀S, _⟩ | ⟨_, hwS, _⟩)
          · exact hv₁_ne_v₀ hv₀S.symm
          · exact (mem_outerVerts.mp hw).2 ((G.mem_neighborFinset u w).mp (hwS ▸ hv₁A))
        have hv₀u' : G'.Adj v₀ u := by
          refine Or.inl ⟨((G.mem_neighborFinset u v₀).mp hv₀A).symm, ?_⟩
          rintro (⟨_, huS, _⟩ | ⟨huw, _⟩)
          · exact (G.ne_of_adj ((G.mem_neighborFinset u v₁).mp hv₁A)) huS
          · exact (mem_outerVerts.mp hw).1 huw.symm
        rw [hzw]
        exact hwv₀'.reachable.trans hv₀u'.reachable
      · have hzu' : G'.Adj z u := by
          refine Or.inl ⟨((G.mem_neighborFinset u z).mp hzA).symm, ?_⟩
          rintro (⟨hzw', _⟩ | ⟨huw, _⟩)
          · exact (mem_outerVerts.mp hw).2 (hzw' ▸ ((G.mem_neighborFinset u z).mp hzA))
          · exact (mem_outerVerts.mp hw).1 huw.symm
        exact hzu'.reachable
    exact fun a b ↦ (hto_u a).trans (hto_u b).symm
  have hrot_deg := rotateEdges_singleton_neighborFinset hwv₁ hv₁_ne_v₀ hnv₀v₁
  have hdeg' : ∀ z : V, G'.degree z < t := fun z ↦ by
    by_cases hzv₀ : z = v₀
    · rw [hzv₀]; have := hrot_deg.1; change (G.rotateEdges v₀ w {v₁}).degree v₀ < t; omega
    · by_cases hzw : z = w
      · rw [hzw]; exact hrot_deg.2.1.trans_lt (hfree.degree_lt w)
      · rw [hrot_deg.2.2 z hzv₀ hzw]; exact hfree.degree_lt z
  have hfree' := isStarMinorFree_of_card_eq_add_one_of_forall_degree_lt G' hcard hdeg'
  have hq_lt := hconn.signlessLapSpectralRadius_lt_rotateEdges
    (fun z ↦ (hx_pos z).le) (fun h0 ↦ (hx_pos u).ne' (congrFun h0 u))
    hx_eig hxw_le hS_sub ⟨v₁, rfl⟩
  exact absurd hq_lt (not_lt.mpr (hmax G' hconn' hfree'))

end Lemma34

/-! ### 2. Even-Order Extremal Graph (`n = t + 1` Even) -/

section EvenCase

private lemma regularOne_pair_data {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [H.LocallyFinite] (hreg : H.IsRegularOfDegree 1) (a : V) :
    ∃ b : V, a ≠ b ∧ H.Adj a b ∧ (∀ z, H.Adj a z ↔ z = b) ∧ (∀ z, H.Adj b z ↔ z = a) ∧
      (∀ {n'}, Fintype.card V = n' + 2 → Fintype.card {x : V // x ≠ a ∧ x ≠ b} = n') ∧
      (∀ [DecidableRel (H.induce {x : V | x ≠ a ∧ x ≠ b}).Adj],
        (H.induce {x : V | x ≠ a ∧ x ≠ b}).IsRegularOfDegree 1) := by
  have hnb : ∃ b, H.neighborFinset a = {b} := by
    have := hreg a
    rw [← card_neighborFinset_eq_degree] at this
    exact Finset.card_eq_one.mp this
  obtain ⟨b, hb_eq⟩ := hnb
  have hab : a ≠ b :=
    H.ne_of_adj ((H.mem_neighborFinset a b).mp (by rw [hb_eq]; exact Finset.mem_singleton_self b))
  have hadj_ab : H.Adj a b := (H.mem_neighborFinset a b).mp (by rw [hb_eq]; simp)
  have hadj_a : ∀ z, H.Adj a z ↔ z = b := fun z ↦ by
    rw [← H.mem_neighborFinset, hb_eq, Finset.mem_singleton]
  have hb_eq' : H.neighborFinset b = {a} := by
    refine (Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr ((H.mem_neighborFinset b a).mpr hadj_ab.symm)) ?_).symm
    rw [card_neighborFinset_eq_degree, hreg b, Finset.card_singleton]
  have hadj_b : ∀ z, H.Adj b z ↔ z = a := fun z ↦ by
    rw [← H.mem_neighborFinset, hb_eq', Finset.mem_singleton]
  refine ⟨b, hab, hadj_ab, hadj_a, hadj_b, ?_, ?_⟩
  · intro n' hcard
    have hsub := Fintype.card_subtype_compl (fun x : V ↦ x = a ∨ x = b)
    have h1 : Fintype.card {x : V // x ≠ a ∧ x ≠ b} = Fintype.card {x : V // ¬ (x = a ∨ x = b)} :=
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by tauto)
    have h2 : Fintype.card {x : V // x = a ∨ x = b} = 2 := by
      rw [← Finset.card_pair hab, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
    omega
  · intro _ x
    let H' := H.induce {x : V | x ≠ a ∧ x ≠ b}
    rw [← card_neighborFinset_eq_degree]
    have heq : (H'.neighborFinset x).map ⟨Subtype.val, Subtype.val_injective⟩ =
        H.neighborFinset x.1 := by
      ext z
      simp only [H', Finset.mem_map, Function.Embedding.coeFn_mk, mem_neighborFinset,
        induce_adj, Subtype.exists, Set.mem_ofPred_eq, exists_and_right, exists_eq_right]
      refine ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨⟨fun hza ↦ ?_, fun hzb ↦ ?_⟩, hz⟩⟩
      · exact x.2.2 ((hadj_a x.1).mp (hza ▸ hz.symm))
      · exact x.2.1 ((hadj_b x.1).mp (hzb ▸ hz.symm))
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, heq,
      card_neighborFinset_eq_degree, hreg x.1]

private lemma iso_of_isRegularOfDegree_one :
    ∀ (n : ℕ) {V W : Type*} [Fintype V] [Fintype W] {H₁ : SimpleGraph V} {H₂ : SimpleGraph W}
      [H₁.LocallyFinite] [H₂.LocallyFinite],
      Fintype.card V = n → Fintype.card W = n →
      H₁.IsRegularOfDegree 1 → H₂.IsRegularOfDegree 1 → Nonempty (H₁ ≃g H₂) := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V W _ _ H₁ H₂ _ _ hV hW hreg₁ hreg₂
    rcases n with _ | _ | n'
    · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hV
      have : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
      exact ⟨{ toEquiv := Equiv.equivOfIsEmpty V W, map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩
    · exfalso
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨b, hab, _, _, _, _, _⟩ := regularOne_pair_data hreg₁ a
      have hle := Finset.card_le_univ ({a, b} : Finset V)
      rw [Finset.card_pair hab, hV] at hle
      omega
    · obtain ⟨a₁⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      obtain ⟨a₂⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card W)
      obtain ⟨b₁, hne₁, ha₁b₁, hadj_a₁, hadj_b₁, hcard₁, hreg₁'⟩ := regularOne_pair_data hreg₁ a₁
      obtain ⟨b₂, hne₂, ha₂b₂, hadj_a₂, hadj_b₂, hcard₂, hreg₂'⟩ := regularOne_pair_data hreg₂ a₂
      let _ : DecidableRel (H₁.induce {x : V | x ≠ a₁ ∧ x ≠ b₁}).Adj := Classical.decRel _
      let _ : DecidableRel (H₂.induce {y : W | y ≠ a₂ ∧ y ≠ b₂}).Adj := Classical.decRel _
      obtain ⟨e'⟩ := ih n' (by omega)
        (H₁ := H₁.induce {x : V | x ≠ a₁ ∧ x ≠ b₁})
        (H₂ := H₂.induce {y : W | y ≠ a₂ ∧ y ≠ b₂})
        (hcard₁ hV) (hcard₂ hW) hreg₁' hreg₂'
      let toF : V → W := fun x ↦
        if hx1 : x = a₁ then a₂ else if hx2 : x = b₁ then b₂ else (e' ⟨x, hx1, hx2⟩).1
      let invF : W → V := fun y ↦
        if hy1 : y = a₂ then a₁ else if hy2 : y = b₂ then b₁ else (e'.symm ⟨y, hy1, hy2⟩).1
      have hleft : Function.LeftInverse invF toF := fun x ↦ by
        dsimp only [toF, invF]
        by_cases hx1 : x = a₁
        · simp [hx1]
        · by_cases hx2 : x = b₁
          · simp [hx2, hne₁.symm, hne₂.symm]
          · simp [hx1, hx2, (e' ⟨x, hx1, hx2⟩).2.1, (e' ⟨x, hx1, hx2⟩).2.2]
      have hright : Function.RightInverse invF toF := fun y ↦ by
        dsimp only [toF, invF]
        by_cases hy1 : y = a₂
        · simp [hy1]
        · by_cases hy2 : y = b₂
          · simp [hy2, hne₂.symm, hne₁.symm]
          · simp [hy1, hy2, (e'.symm ⟨y, hy1, hy2⟩).2.1, (e'.symm ⟨y, hy1, hy2⟩).2.2]
      refine ⟨{ toEquiv := ⟨toF, invF, hleft, hright⟩, map_rel_iff' := fun {x y} ↦ ?_ }⟩
      dsimp only [Equiv.coe_fn_mk, toF]
      by_cases hx1 : x = a₁ <;> by_cases hy1 : y = a₁
      · simp [hx1, hy1]
      · by_cases hy2 : y = b₁
        · simp [hx1, hy2, hne₁.symm, ha₂b₂, ha₁b₁]
        · simp [hx1, hy1, hy2, hadj_a₂, hadj_a₁, (e' ⟨y, hy1, hy2⟩).2.2]
      · by_cases hx2 : x = b₁
        · simp [hx2, hy1, hne₁.symm, ha₂b₂.symm, ha₁b₁.symm]
        · simp [hx1, hx2, hy1, H₂.adj_comm, H₁.adj_comm, hadj_a₂, hadj_a₁,
            (e' ⟨x, hx1, hx2⟩).2.2]
      · by_cases hx2 : x = b₁ <;> by_cases hy2 : y = b₁
        · simp [hx2, hy2, hne₁.symm]
        · simp [hx2, hy1, hy2, hne₁.symm, hadj_b₂, hadj_b₁, (e' ⟨y, hy1, hy2⟩).2.1]
        · simp [hx1, hx2, hy2, hne₁.symm, H₂.adj_comm, H₁.adj_comm, hadj_b₂, hadj_b₁,
            (e' ⟨x, hx1, hx2⟩).2.1]
        · simp only [hx1, hx2, hy1, hy2, ↓reduceDIte]
          exact e'.map_rel_iff

/-- Two finite graphs of equal order whose complements are `1`-regular are isomorphic. -/
theorem iso_of_compl_isRegularOfDegree_one {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} [G₁ᶜ.LocallyFinite] [G₂ᶜ.LocallyFinite]
    (hcard : Fintype.card V = Fintype.card W)
    (hreg₁ : G₁ᶜ.IsRegularOfDegree 1) (hreg₂ : G₂ᶜ.IsRegularOfDegree 1) :
    Nonempty (G₁ ≃g G₂) := by
  obtain ⟨e⟩ := iso_of_isRegularOfDegree_one (Fintype.card V) rfl hcard.symm hreg₁ hreg₂
  refine ⟨{ toEquiv := e.toEquiv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  by_cases hab : a = b
  · subst hab
    simp
  · have heab : e a ≠ e b := e.injective.ne hab
    have hcomp := e.map_rel_iff (a := a) (b := b)
    simp only [compl_adj, heab, hab, ne_eq, not_false_eq_true, true_and] at hcomp
    tauto

/-- **Theorem 1.5 (`n = t + 1` even)** (`thm::1.5`, `main.tex:293-296`): every connected
`K_{1,t}`-minor-free graph on `n = t + 1` even vertices (`n ≥ 4`) maximizing `q₁` is isomorphic to
`K_n \ (n/2) K_{1,1}` (`completeMinusMatching n`). -/
theorem exists_iso_completeMinusMatching_of_extremal_even {V : Type*} [Fintype V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 4 ≤ n) (heven : Even n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree (n - 1) G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree (n - 1) H →
        H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    Nonempty (G ≃g completeMinusMatching n) := by
  classical
  have : Nonempty V := hconn.nonempty
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hreg_ext : (completeMinusMatching n).IsRegularOfDegree (n - 2) :=
    isRegularOfDegree_completeMinusMatching (by omega) heven
  have hq_ext : (completeMinusMatching n).signlessLapSpectralRadius = 2 * ((n - 2 : ℕ) : ℝ) :=
    hreg_ext.signlessLapSpectralRadius_eq
  have hq_le : (completeMinusMatching n).signlessLapSpectralRadius ≤
      G.signlessLapSpectralRadius :=
    completeMinusMatching_signlessLapSpectralRadius_le hn heven hcard hmax
  have hmaxdeg_le : G.maxDegree ≤ n - 2 := by
    have := hfree.maxDegree_lt
    omega
  have hq_upper : G.signlessLapSpectralRadius ≤ 2 * (G.maxDegree : ℝ) :=
    G.signlessLapSpectralRadius_le_two_mul_maxDegree
  have hcast : (G.maxDegree : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hmaxdeg_le
  have hq_eq : G.signlessLapSpectralRadius = 2 * (G.maxDegree : ℝ) := by linarith
  have hmaxdeg_eq : G.maxDegree = n - 2 := by
    have hcast_eq : (G.maxDegree : ℝ) = ((n - 2 : ℕ) : ℝ) := by linarith
    exact Nat.cast_injective hcast_eq
  have hregG : G.IsRegular := hconn.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff.mp hq_eq
  obtain ⟨d, hd⟩ := hregG
  have hd_eq : d = n - 2 := by
    have h1 := hd.maxDegree_eq
    rw [hmaxdeg_eq] at h1
    exact h1.symm
  have hregG_compl : Gᶜ.IsRegularOfDegree 1 := fun v ↦ by
    rw [degree_compl, hcard, hd v, hd_eq]
    omega
  have hregM_compl : (completeMinusMatching n)ᶜ.IsRegularOfDegree 1 := fun v ↦ by
    rw [degree_compl, Fintype.card_fin, hreg_ext v]
    omega
  exact iso_of_compl_isRegularOfDegree_one (by simp [hcard]) hregG_compl hregM_compl

end EvenCase

/-! ### 3. Odd-Order Extremal Graph (`n = t + 1` Odd, Repaired) -/

section OddCase

private noncomputable def oddQuotMatrix (t k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(k : ℝ), 0, (k : ℝ);
     0, 2 * (t : ℝ) - (k : ℝ) - 2, (k : ℝ);
     1, (t : ℝ) - (k : ℝ), (t : ℝ) + (k : ℝ) - 3]

private noncomputable def oddQuotCharpoly (t k : ℕ) : ℝ[X] :=
  Polynomial.X ^ 3 + Polynomial.C (5 - 3 * (t : ℝ) - (k : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C (3 * (k : ℝ) * (t : ℝ) - 8 * (t : ℝ) - 5 * (k : ℝ) +
      2 * (t : ℝ) ^ 2 + 6) * Polynomial.X -
    Polynomial.C (2 * (k : ℝ) ^ 2 + (2 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 8) * (k : ℝ))

private lemma oddQuotMatrix_charpoly (t k : ℕ) :
    (oddQuotMatrix t k).charpoly = oddQuotCharpoly t k := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, oddQuotMatrix, oddQuotCharpoly, map_ofNat]
  ring

private lemma eval_oddQuotCharpoly (t k : ℕ) (q : ℝ) :
    (oddQuotCharpoly t k).eval q =
      q ^ 3 + (5 - 3 * (t : ℝ) - (k : ℝ)) * q ^ 2 +
        (3 * (k : ℝ) * (t : ℝ) - 8 * (t : ℝ) - 5 * (k : ℝ) + 2 * (t : ℝ) ^ 2 + 6) * q -
        (2 * (k : ℝ) ^ 2 + (2 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 8) * (k : ℝ)) := by
  simp [oddQuotCharpoly]

private lemma card_filter_nearApexA1_adj_eq {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hcard : Fintype.card V = t + 1) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree t H → H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ z, x z ≤ x u) {v : V} (hv : v ∈ nearApexA1 G t u) :
    ((nearApexA1 G t u).filter (G.Adj v)).card = (nearApexA1 G t u).card - 2 := by
  have huA : (G.neighborFinset u).card = t - 1 :=
    card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  have hsum_A := card_nearApexA0_add_card_nearApexA1 G t u
  rw [← card_neighborFinset_eq_degree, huA] at hsum_A
  have hv_degA := card_filter_adj_eq_sub_three_of_mem_nearApexA1_of_small ht hcard hconn hfree
    hmax hx_pos hx_eig hu_max hv
  have hflt_eq : (G.neighborFinset u).filter (G.Adj v) =
      nearApexA0 G t u ∪ (nearApexA1 G t u).filter (G.Adj v) := by
    ext z
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ⟨hzA, hvz⟩
      by_cases hz0 : z ∈ nearApexA0 G t u
      · exact Or.inl hz0
      · refine Or.inr ⟨mem_nearApexA1.mpr ⟨(G.mem_neighborFinset u z).mp hzA, fun h0 ↦ ?_⟩, hvz⟩
        exact hz0 (mem_nearApexA0.mpr ⟨(G.mem_neighborFinset u z).mp hzA, h0⟩)
    · rintro (hz0 | ⟨hz1, hvz⟩)
      · have hzA : z ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u z).mpr (mem_nearApexA0.mp hz0).1
        have hne : v ≠ z := fun h ↦
          Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) (h ▸ hz0) hv
        exact ⟨hzA, (adj_of_mem_nearApexA0 huA hz0
          ((G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv).1) hne).symm⟩
      · exact ⟨(G.mem_neighborFinset u z).mpr (mem_nearApexA1.mp hz1).1, hvz⟩
  have hdisj : Disjoint (nearApexA0 G t u) ((nearApexA1 G t u).filter (G.Adj v)) :=
    (disjoint_nearApexA0_nearApexA1 G t u).mono_right (Finset.filter_subset _ _)
  rw [hflt_eq, Finset.card_union_of_disjoint hdisj] at hv_degA
  omega

private lemma induce_nearApexA1_compl_isRegularOfDegree_one {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hcard : Fintype.card V = t + 1) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree t H → H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u : V} (hu_max : ∀ z, x z ≤ x u) (hnonempty : (nearApexA1 G t u).Nonempty) :
    2 ≤ (nearApexA1 G t u).card ∧ Even (nearApexA1 G t u).card ∧
      ((G.induce (nearApexA1 G t u : Set V))ᶜ).IsRegularOfDegree 1 := by
  classical
  have huA : (G.neighborFinset u).card = t - 1 :=
    card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  obtain ⟨v₀, hv₀⟩ := hnonempty
  obtain ⟨v₁, hv₁A1, hv₁_ne_v₀, _⟩ := exists_nonadj_nearApexA1 ht huA hv₀
  have hge2 : 2 ≤ (nearApexA1 G t u).card := by
    have hsub : {v₀, v₁} ⊆ nearApexA1 G t u := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz1
      · exact hv₀
      · rw [Finset.mem_singleton.mp hz1]; exact hv₁A1
    exact (Finset.card_pair hv₁_ne_v₀.symm) ▸ Finset.card_le_card hsub
  let H₁ := G.induce (nearApexA1 G t u : Set V)
  have hH₁_deg : ∀ v : (nearApexA1 G t u : Set V),
      H₁.degree v = (nearApexA1 G t u).card - 2 := fun v ↦ by
    have hcard_flt := card_filter_nearApexA1_adj_eq ht hcard hconn hfree hmax hx_pos hx_eig
      hu_max v.2
    rw [← card_neighborFinset_eq_degree]
    have hdeg_bij : (H₁.neighborFinset v).card = ((nearApexA1 G t u).filter (G.Adj v.1)).card :=
      Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, (H₁.mem_neighborFinset v y).mp hy⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun z hz ↦ by
          rw [Finset.mem_filter] at hz
          exact ⟨⟨z, hz.1⟩, (H₁.mem_neighborFinset v ⟨z, hz.1⟩).mpr hz.2, rfl⟩)
    rw [hdeg_bij, hcard_flt]
  have hcard_coe : Fintype.card (nearApexA1 G t u : Set V) = (nearApexA1 G t u).card := by
    simp only [Finset.coe_sort_coe, Fintype.card_coe]
  have hreg_compl : H₁ᶜ.IsRegularOfDegree 1 := fun v ↦ by
    rw [degree_compl, hcard_coe, hH₁_deg v]; omega
  have heven : Even (nearApexA1 G t u).card := by
    have hsum := H₁ᶜ.sum_degrees_eq_twice_card_edges
    have hconst : ∑ _v : (nearApexA1 G t u : Set V), H₁ᶜ.degree _v =
        (nearApexA1 G t u).card := by simp [hreg_compl _]
    rw [hconst] at hsum
    exact ⟨H₁ᶜ.edgeFinset.card, by omega⟩
  exact ⟨hge2, heven, hreg_compl⟩

private lemma sum_signlessLapMatrix_of_forall_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} {S : Finset V} (hz : z ∉ S)
    (hadj : ∀ y ∈ S, G.Adj z y) :
    ∑ y ∈ S, G.signlessLapMatrix ℝ z y = (S.card : ℝ) := by
  have hterm : ∀ y ∈ S, G.signlessLapMatrix ℝ z y = 1 := fun y hy ↦ by
    rw [G.signlessLapMatrix_apply_ne ℝ (show z ≠ y from fun h ↦ hz (h ▸ hy))]; simp [hadj y hy]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma sum_signlessLapMatrix_of_forall_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {z : V} {S : Finset V} (hz : z ∉ S)
    (hnadj : ∀ y ∈ S, ¬ G.Adj z y) :
    ∑ y ∈ S, G.signlessLapMatrix ℝ z y = 0 := by
  have hterm : ∀ y ∈ S, G.signlessLapMatrix ℝ z y = 0 := fun y hy ↦ by
    rw [G.signlessLapMatrix_apply_ne ℝ (show z ≠ y from fun h ↦ hz (h ▸ hy))]; simp [hnadj y hy]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]

private lemma nearApexA1_nonempty_of_small {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {u w : V}
    (hw : w ∈ outerVerts G u) (hNw : G.neighborFinset w = nearApexA1 G t u) :
    (nearApexA1 G t u).Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  rw [hne] at hNw
  obtain ⟨p⟩ := hconn w u
  cases p with
  | nil => exact (mem_outerVerts.mp hw).1 rfl
  | @cons _ z _ hwz _ =>
    have hz_mem : z ∈ G.neighborFinset w := (G.mem_neighborFinset w z).mpr hwz
    rw [hNw] at hz_mem
    exact Finset.notMem_empty z hz_mem

private lemma isEquitablePartition_small_odd {V : Type*} [Fintype V] [DecidableEq V]
    {t : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (ht : 3 ≤ t)
    (hcard : Fintype.card V = t + 1) (hconn : G.Connected) (hfree : IsStarMinorFree t G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree t H → H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u w : V} (hu_max : ∀ z, x z ≤ x u) (hw_eq : outerVerts G u = {w}) :
    let k := (nearApexA1 G t u).card
    let π : V → Fin 3 := fun z ↦ if z = w then 0 else if z ∈ nearApexA1 G t u then 2 else 1
    Function.Surjective π ∧
      Matrix.IsEquitablePartition π (oddQuotMatrix t k) (G.signlessLapMatrix ℝ) := by
  classical
  have huA : (G.neighborFinset u).card = t - 1 :=
    card_neighborFinset_perronMax_eq ht (by omega) hcard hfree hmax hx_pos hx_eig hu_max
  have hw : w ∈ outerVerts G u := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hNw : G.neighborFinset w = nearApexA1 G t u :=
    neighborFinset_outer_eq_nearApexA1_of_small ht hcard hconn hfree hmax huA hw
  have hA1_ne : (nearApexA1 G t u).Nonempty := nearApexA1_nonempty_of_small hconn hw hNw
  have hA1_reg := induce_nearApexA1_compl_isRegularOfDegree_one ht hcard hconn hfree hmax
    hx_pos hx_eig hu_max hA1_ne
  let k := (nearApexA1 G t u).card
  let π : V → Fin 3 := fun z ↦ if z = w then 0 else if z ∈ nearApexA1 G t u then 2 else 1
  have hu_ne_w : u ≠ w := (mem_outerVerts.mp hw).1.symm
  have hu_not_A1 : u ∉ nearApexA1 G t u := fun h ↦ G.loopless.irrefl u (mem_nearApexA1.mp h).1
  have hw_not_A1 : w ∉ nearApexA1 G t u := fun h ↦
    (mem_outerVerts.mp hw).2 (mem_nearApexA1.mp h).1
  have hsum_A := card_nearApexA0_add_card_nearApexA1 G t u
  rw [← card_neighborFinset_eq_degree, huA] at hsum_A
  have hu_not_A0 : u ∉ nearApexA0 G t u := fun h ↦ G.loopless.irrefl u (mem_nearApexA0.mp h).1
  have hw_not_A0 : w ∉ nearApexA0 G t u := fun h ↦ (mem_outerVerts.mp hw).2 (mem_nearApexA0.mp h).1
  have hA0_cast : ((nearApexA0 G t u).card : ℝ) = (t : ℝ) - 1 - (k : ℝ) := by
    have h1 : ((nearApexA0 G t u).card : ℝ) + (k : ℝ) = ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hsum_A
    rw [Nat.cast_sub (by omega), Nat.cast_one] at h1; linarith
  have hfib0 : Finset.univ.filter (fun z ↦ π z = 0) = {w} := by
    ext z; simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    split_ifs with h1 h2 <;> simp [h1]
  have hfib1 : Finset.univ.filter (fun z ↦ π z = 1) = insert u (nearApexA0 G t u) := by
    ext z; simp only [π, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq z with rfl | rfl | hzA
    · simp [hu_ne_w, hu_not_A1]
    · simp [hw_not_A0, hu_ne_w.symm]
    · have hz_ne_w : z ≠ w := ne_of_mem_outerVerts_of_mem_neighborFinset hzA hw
      have hz_ne_u : z ≠ u := fun h ↦ G.notMem_neighborFinset_self u (h ▸ hzA)
      by_cases hz1 : z ∈ nearApexA1 G t u
      · have hz0 := Finset.disjoint_right.mp (disjoint_nearApexA0_nearApexA1 G t u) hz1
        simp [hz_ne_w, hz1, hz_ne_u, hz0]
      · have hz0 : z ∈ nearApexA0 G t u := by
          rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at hzA
          exact hzA.resolve_right hz1
        simp [hz_ne_w, hz1, hz0]
  have hfib2 : Finset.univ.filter (fun z ↦ π z = 2) = nearApexA1 G t u := by
    ext z; simp only [π, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h1 h2 <;> simp [*]
  have hsurj : Function.Surjective π := fun
    | 0 => ⟨w, by simp [π]⟩
    | 1 => ⟨u, by simp only [π, hu_ne_w, hu_not_A1, ↓reduceIte]⟩
    | 2 => let ⟨v, hv⟩ := hA1_ne
      ⟨v, by simp only [π, ne_of_mem_outerVerts_of_mem_neighborFinset
        ((G.mem_neighborFinset u v).mpr (mem_nearApexA1.mp hv).1) hw, hv, ↓reduceIte]⟩
  have hdeg_A0 : ∀ z ∈ nearApexA0 G t u, G.degree z = t - 1 := fun z hz ↦ by
    have hzA : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr (mem_nearApexA0.mp hz).1
    have hsub : G.neighborFinset z = insert u ((G.neighborFinset u).erase z) := by
      ext y; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq y with rfl | rfl | hyA
        · exact Or.inl rfl
        · exact absurd hy (not_adj_of_mem_A0_of_mem_outerVerts hfree hz hw)
        · exact Or.inr ⟨(G.ne_of_adj hy).symm, hyA⟩
      · rintro (rfl | ⟨hyz, hyA⟩)
        · exact (mem_nearApexA0.mp hz).1.symm
        · exact adj_of_mem_nearApexA0 huA hz hyA hyz
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_insert_of_notMem
      (fun h ↦ G.notMem_neighborFinset_self u (Finset.mem_erase.mp h).2),
      Finset.card_erase_of_mem hzA, huA]; omega
  have hdeg_A1 : ∀ z ∈ nearApexA1 G t u, G.degree z = t - 1 := fun z hz ↦ by
    have hflt_card := card_filter_adj_eq_sub_three_of_mem_nearApexA1_of_small ht hcard hconn hfree
      hmax hx_pos hx_eig hu_max hz
    have hsub : G.neighborFinset z =
        insert u (insert w ((G.neighborFinset u).filter (G.Adj z))) := by
      ext y; rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_filter]
      refine ⟨fun hy ↦ ?_, ?_⟩
      · rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq y with rfl | rfl | hyA
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hyA, hy⟩)
      · rintro (hyu | hyw | ⟨_, hy⟩)
        · rw [hyu]; exact (mem_nearApexA1.mp hz).1.symm
        · rw [hyw]; exact ((G.mem_neighborFinset w z).mp (hNw ▸ hz)).symm
        · exact hy
    have hu_not : u ∉ insert w ((G.neighborFinset u).filter (G.Adj z)) := by
      simp only [Finset.mem_insert, Finset.mem_filter]
      rintro (rfl | ⟨huA', _⟩) <;> [exact hu_ne_w rfl; exact G.notMem_neighborFinset_self u huA']
    have hw_not : w ∉ (G.neighborFinset u).filter (G.Adj z) := by
      simp only [Finset.mem_filter]
      rintro ⟨hwA, _⟩; exact (mem_outerVerts.mp hw).2 ((G.mem_neighborFinset u w).mp hwA)
    rw [← card_neighborFinset_eq_degree, hsub, Finset.card_insert_of_notMem hu_not,
      Finset.card_insert_of_notMem hw_not, hflt_card]; omega
  refine ⟨hsurj, fun z b ↦ ?_⟩
  change ∑ j ∈ Finset.univ.filter (fun j ↦ π j = b), G.signlessLapMatrix ℝ z j =
    oddQuotMatrix t k (π z) b
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq z with hzu | hzw | hzA
  · have hπz : π z = 1 := by simp only [π, hzu, hu_ne_w, hu_not_A1, ↓reduceIte]
    rw [hπz]
    rcases hb with rfl | rfl | rfl
    · rw [hfib0, Finset.sum_singleton, hzu, signlessLapMatrix_apply_ne _ _ hu_ne_w]
      have hnadj : ¬ G.Adj u w := (mem_outerVerts.mp hw).2
      simp [hnadj, oddQuotMatrix]
    · rw [hfib1, Finset.sum_insert hu_not_A0, hzu, signlessLapMatrix_apply_eq,
        sum_signlessLapMatrix_of_forall_adj hu_not_A0 fun y hy ↦ (mem_nearApexA0.mp hy).1,
        ← card_neighborFinset_eq_degree, huA, Nat.cast_sub (by omega), Nat.cast_one]
      rw [show oddQuotMatrix t k 1 1 = 2 * (t : ℝ) - (k : ℝ) - 2 by simp [oddQuotMatrix]]; linarith
    · rw [hfib2, hzu,
        sum_signlessLapMatrix_of_forall_adj hu_not_A1 fun y hy ↦ (mem_nearApexA1.mp hy).1]
      simp [oddQuotMatrix, k]
  · have hπz : π z = 0 := by simp [π, hzw]
    rw [hπz]
    have hdeg_w : G.degree w = k := by rw [← card_neighborFinset_eq_degree, hNw]
    rcases hb with rfl | rfl | rfl
    · rw [hfib0, Finset.sum_singleton, hzw, signlessLapMatrix_apply_eq, hdeg_w]
      simp [oddQuotMatrix, k]
    · rw [hfib1, Finset.sum_insert hu_not_A0, hzw, signlessLapMatrix_apply_ne _ _ hu_ne_w.symm,
        sum_signlessLapMatrix_of_forall_not_adj hw_not_A0 fun y hy h ↦
          not_adj_of_mem_A0_of_mem_outerVerts hfree hy hw h.symm]
      have hnadj_u : ¬ G.Adj w u := fun h ↦ (mem_outerVerts.mp hw).2 h.symm
      simp [hnadj_u, oddQuotMatrix]
    · rw [hfib2, hzw, sum_signlessLapMatrix_of_forall_adj hw_not_A1
        fun y hy ↦ (G.mem_neighborFinset w y).mp (hNw ▸ hy)]
      simp [oddQuotMatrix, k]
  · have hz_ne_w : z ≠ w := ne_of_mem_outerVerts_of_mem_neighborFinset hzA hw
    have hz_ne_u : z ≠ u := fun h ↦ G.notMem_neighborFinset_self u (h ▸ hzA)
    by_cases hz1 : z ∈ nearApexA1 G t u
    · have hπz : π z = 2 := by simp only [π, hz_ne_w, hz1, ↓reduceIte]
      rw [hπz]
      rcases hb with rfl | rfl | rfl
      · rw [hfib0, Finset.sum_singleton, signlessLapMatrix_apply_ne _ _ hz_ne_w]
        have hzw' : G.Adj z w := ((G.mem_neighborFinset w z).mp (hNw ▸ hz1)).symm
        simp [hzw', oddQuotMatrix]
      · rw [hfib1, Finset.sum_insert hu_not_A0, signlessLapMatrix_apply_ne _ _ hz_ne_u,
          sum_signlessLapMatrix_of_forall_adj
            (fun h ↦ Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) h hz1)
            (fun y hy ↦ (adj_of_mem_nearApexA0 huA hy hzA fun h ↦
              Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u)
                (h ▸ hy) hz1).symm)]
        have hzu' : G.Adj z u := ((G.mem_neighborFinset u z).mp hzA).symm
        simp [hzu', oddQuotMatrix]; linarith
      · rw [hfib2, ← Finset.add_sum_erase _ _ hz1, signlessLapMatrix_apply_eq, hdeg_A1 z hz1]
        let S_adj := ((nearApexA1 G t u).erase z).filter (G.Adj z)
        have hS_eq : S_adj = (nearApexA1 G t u).filter (G.Adj z) := by
          ext y; simp only [S_adj, Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hy1⟩, hy2⟩ ↦ ⟨hy1, hy2⟩,
            fun ⟨hy1, hy2⟩ ↦ ⟨⟨(G.ne_of_adj hy2).symm, hy1⟩, hy2⟩⟩
        have hsum_adj : ∑ y ∈ (nearApexA1 G t u).erase z, G.signlessLapMatrix ℝ z y =
            (S_adj.card : ℝ) := by
          have hterm : ∀ y ∈ (nearApexA1 G t u).erase z,
              G.signlessLapMatrix ℝ z y = if y ∈ S_adj then (1 : ℝ) else 0 := fun y hy ↦ by
            rw [signlessLapMatrix_apply_ne _ _ (Finset.mem_erase.mp hy).1.symm]
            simp [S_adj, hy]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul,
            mul_one, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
        have hS_card : S_adj.card = k - 2 := hS_eq ▸
          card_filter_nearApexA1_adj_eq ht hcard hconn hfree hmax hx_pos hx_eig hu_max hz1
        have hS_cast : (S_adj.card : ℝ) = (k : ℝ) - 2 := by
          rw [hS_card, Nat.cast_sub hA1_reg.1, Nat.cast_ofNat]
        rw [hsum_adj, hS_cast, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one,
          show oddQuotMatrix t k 2 2 = (t : ℝ) + (k : ℝ) - 3 by simp [oddQuotMatrix]]; linarith
    · have hz0 : z ∈ nearApexA0 G t u := by
        rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at hzA
        exact hzA.resolve_right hz1
      have hπz : π z = 1 := by simp only [π, hz_ne_w, hz1, ↓reduceIte]
      rw [hπz]
      rcases hb with rfl | rfl | rfl
      · rw [hfib0, Finset.sum_singleton, signlessLapMatrix_apply_ne _ _ hz_ne_w]
        have hnadj : ¬ G.Adj z w := not_adj_of_mem_A0_of_mem_outerVerts hfree hz0 hw
        simp [hnadj, oddQuotMatrix]
      · rw [hfib1, Finset.sum_insert hu_not_A0, signlessLapMatrix_apply_ne _ _ hz_ne_u,
          ← Finset.add_sum_erase _ _ hz0, signlessLapMatrix_apply_eq, hdeg_A0 z hz0,
          sum_signlessLapMatrix_of_forall_adj (Finset.notMem_erase _ _) fun y hy ↦
            adj_of_mem_nearApexA0 huA hz0 ((G.mem_neighborFinset u y).mpr
              (mem_nearApexA0.mp (Finset.mem_erase.mp hy).2).1) (Finset.mem_erase.mp hy).1,
          Finset.card_erase_of_mem hz0]
        have hzu' : G.Adj z u := ((G.mem_neighborFinset u z).mp hzA).symm
        have hA0_pos : 1 ≤ (nearApexA0 G t u).card := Finset.card_pos.mpr ⟨z, hz0⟩
        have hA0_sub : (((nearApexA0 G t u).card - 1 : ℕ) : ℝ) = (t : ℝ) - 2 - (k : ℝ) := by
          have h2 : (((nearApexA0 G t u).card - 1 : ℕ) : ℝ) + (k : ℝ) = ((t - 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : (nearApexA0 G t u).card - 1 + k = t - 2)
          rw [Nat.cast_sub (by omega : 2 ≤ t), Nat.cast_ofNat] at h2; linarith
        rw [hA0_sub, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
        simp [hzu', oddQuotMatrix]; linarith
      · rw [hfib2, sum_signlessLapMatrix_of_forall_adj
            (fun h ↦ Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) hz0 h)
            fun y hy ↦ adj_of_mem_nearApexA0 huA hz0
              ((G.mem_neighborFinset u y).mpr (mem_nearApexA1.mp hy).1)
              (fun (h : y = z) ↦
                Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) hz0 (h ▸ hy))]
        simp [oddQuotMatrix, k]

private lemma isGreatest_isRoot_oddQuotCharpoly_completeMinusStarAndMatching {n : ℕ}
    (hn : 5 ≤ n) (hodd : Odd n) :
    IsGreatest {μ : ℝ | (oddQuotCharpoly (n - 1) (n - 3)).IsRoot μ}
      (completeMinusStarAndMatching n).signlessLapSpectralRadius := by
  let G₀ := completeMinusStarAndMatching n
  let π₀ : Fin n → Fin 3 := fun i ↦
    if i.val = n - 1 then 0 else if n - 3 ≤ i.val then 1 else 2
  let vw : Fin n := ⟨n - 1, by omega⟩
  let vu : Fin n := ⟨n - 2, by omega⟩
  let va : Fin n := ⟨n - 3, by omega⟩
  let S₂ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.val < n - 3
  have hS₂_card : S₂.card = n - 3 := by
    let f : Fin (n - 3) ↪ Fin n :=
      ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hmap : S₂ = Finset.univ.map f := by
      ext j; simp only [S₂, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Fin.ext_iff]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
    rw [hmap, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hfib0 : Finset.univ.filter (fun j ↦ π₀ j = 0) = {vw} := by
    ext j; simp only [π₀, vw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; split_ifs <;> simp <;> omega
  have hfib1 : Finset.univ.filter (fun j ↦ π₀ j = 1) = {vu, va} := by
    ext j; simp only [π₀, vu, va, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]; split_ifs <;> simp <;> omega
  have hfib2 : Finset.univ.filter (fun j ↦ π₀ j = 2) = S₂ := by
    ext j; simp only [π₀, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> simp <;> omega
  have hπ₀ : Function.Surjective π₀ := fun
    | 0 => ⟨vw, by simp [π₀, vw]⟩
    | 1 => ⟨vu, by simp only [π₀, vu]; split_ifs <;> first | rfl | omega⟩
    | 2 => ⟨⟨0, by omega⟩, by simp only [π₀]; split_ifs <;> first | rfl | omega⟩
  have hvu_ne_va : vu ≠ va := Fin.ext_iff.not.mpr (by dsimp [vu, va]; omega)
  have hG₀_adj_hi_lo : ∀ {a b : Fin n}, n - 3 ≤ a.val → b.val < n - 3 → G₀.Adj a b :=
    fun {a b} ha hb ↦ completeMinusStarAndMatching_adj.mpr
      ⟨Fin.ext_iff.not.mpr (by omega), by omega, by omega⟩
  have hEq : Matrix.IsEquitablePartition π₀ (oddQuotMatrix (n - 1) (n - 3))
      (G₀.signlessLapMatrix ℝ) := by
    intro i b
    have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
    have hi_lt := i.isLt
    have hi_not_S₂ : ¬ i.val < n - 3 → i ∉ S₂ := fun h hmem ↦ h (Finset.mem_filter.mp hmem).2
    by_cases hiw : i.val = n - 1
    · have hπi : π₀ i = 0 := by simp [π₀, hiw]
      rw [hπi]
      rcases hb with rfl | rfl | rfl
      · have hi_eq : i = vw := Fin.ext hiw
        rw [hfib0, Finset.sum_singleton, hi_eq, signlessLapMatrix_apply_eq,
          degree_completeMinusStarAndMatching hn hodd vw]; simp [vw, oddQuotMatrix]
      · rw [hfib1, Finset.sum_pair hvu_ne_va,
          signlessLapMatrix_apply_ne _ _ (Fin.ext_iff.not.mpr (by dsimp [vu]; omega)),
          signlessLapMatrix_apply_ne _ _ (Fin.ext_iff.not.mpr (by dsimp [va]; omega))]
        have h1 : ¬ G₀.Adj i vu := by simp [G₀, completeMinusStarAndMatching_adj, hiw, vu]
        have h2 : ¬ G₀.Adj i va := by simp [G₀, completeMinusStarAndMatching_adj, hiw, va]
        simp [h1, h2, oddQuotMatrix]
      · rw [hfib2, sum_signlessLapMatrix_of_forall_adj (hi_not_S₂ (by omega))
          (fun j hj ↦ hG₀_adj_hi_lo (by omega) (Finset.mem_filter.mp hj).2), hS₂_card]
        simp [oddQuotMatrix]
    · by_cases hiu : n - 3 ≤ i.val
      · have hπi : π₀ i = 1 := by simp only [π₀]; split_ifs; rfl
        rw [hπi]
        rcases hb with rfl | rfl | rfl
        · rw [hfib0, Finset.sum_singleton,
            signlessLapMatrix_apply_ne _ _ (Fin.ext_iff.not.mpr (by dsimp [vw]; omega))]
          have hnadj : ¬ G₀.Adj i vw := fun h ↦
            (completeMinusStarAndMatching_adj.mp h).2.1 (Or.inr ⟨rfl, by omega⟩)
          simp [hnadj, oddQuotMatrix]
        · let p : Fin n := ⟨(n - 2) + (n - 3) - i.val, by omega⟩
          have hip : i ≠ p := Fin.ext_iff.not.mpr (by dsimp [p]; omega)
          have hpair : ({vu, va} : Finset (Fin n)) = {i, p} := by
            ext j; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, vu, va, p]
            omega
          have hadj_ip : G₀.Adj i p := completeMinusStarAndMatching_adj.mpr
            ⟨hip, by dsimp [p]; omega, by dsimp [p]; omega⟩
          rw [hfib1, hpair, Finset.sum_pair hip, signlessLapMatrix_apply_eq,
            signlessLapMatrix_apply_ne _ _ hip, degree_completeMinusStarAndMatching hn hodd i,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiw,
            ite_eq_left_iff.mpr fun h ↦ absurd hadj_ip h]
          rw [show oddQuotMatrix (n - 1) (n - 3) 1 1 =
              2 * ((n - 1 : ℕ) : ℝ) - ((n - 3 : ℕ) : ℝ) - 2 by simp [oddQuotMatrix],
            Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_sub (by omega : 3 ≤ n)]
          norm_num; ring
        · rw [hfib2, sum_signlessLapMatrix_of_forall_adj (hi_not_S₂ (by omega))
            (fun j hj ↦ hG₀_adj_hi_lo hiu (Finset.mem_filter.mp hj).2), hS₂_card]
          simp [oddQuotMatrix]
      · have hπi : π₀ i = 2 := by simp only [π₀]; split_ifs; rfl
        rw [hπi]
        rcases hb with rfl | rfl | rfl
        · rw [hfib0, Finset.sum_singleton,
            signlessLapMatrix_apply_ne _ _ (Fin.ext_iff.not.mpr (by dsimp [vw]; omega))]
          have hadj : G₀.Adj i vw := (hG₀_adj_hi_lo (by dsimp [vw]; omega) (by omega)).symm
          simp [hadj, oddQuotMatrix]
        · rw [hfib1, Finset.sum_pair hvu_ne_va,
            signlessLapMatrix_apply_ne _ _ (Fin.ext_iff.not.mpr (by dsimp [vu]; omega)),
            signlessLapMatrix_apply_ne _ _ (Fin.ext_iff.not.mpr (by dsimp [va]; omega))]
          have h1 : G₀.Adj i vu := (hG₀_adj_hi_lo (by dsimp [vu]; omega) (by omega)).symm
          have h2 : G₀.Adj i va := (hG₀_adj_hi_lo (by dsimp [va]; omega) (by omega)).symm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
          rw [show oddQuotMatrix (n - 1) (n - 3) 2 1 =
              ((n - 1 : ℕ) : ℝ) - ((n - 3 : ℕ) : ℝ) by simp [oddQuotMatrix],
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]
          norm_num
        · have hiS₂ : i ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by omega⟩
          have ⟨m, hm⟩ := hodd
          let p : Fin n := if i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
          have hp_lt : p.val < n - 3 := by
            by_cases hi2 : i.val % 2 = 0 <;> simp [p, hi2] <;> omega
          have hip : i ≠ p := by
            by_cases hi2 : i.val % 2 = 0 <;> simp [Fin.ext_iff, p, hi2]; omega
          have hp_mem : p ∈ S₂.erase i := Finset.mem_erase.mpr
            ⟨hip.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_lt⟩⟩
          have hnadj_ip : ¬ G₀.Adj i p := by
            by_cases hi2 : i.val % 2 = 0 <;>
              simp [G₀, completeMinusStarAndMatching_adj, p, hi2] <;> omega
          have hadj_rest : ∀ j ∈ (S₂.erase i).erase p, G₀.Adj i j := fun j hj ↦ by
            simp only [S₂, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hjp : j.val ≠ p.val := fun h ↦ hj.1 (Fin.ext h)
            have hji : j.val ≠ i.val := fun h ↦ hj.2.1 (Fin.ext h)
            by_cases hi2 : i.val % 2 = 0 <;> simp only [p, hi2, ↓reduceIte] at hjp <;>
              exact completeMinusStarAndMatching_adj.mpr
                ⟨Fin.ext_iff.not.mpr hji.symm, by omega, by omega⟩
          have hi_not_erase : i ∉ (S₂.erase i).erase p :=
            fun h ↦ Finset.notMem_erase i S₂ (Finset.erase_subset _ _ h)
          rw [hfib2, ← Finset.add_sum_erase _ _ hiS₂, ← Finset.add_sum_erase _ _ hp_mem,
            signlessLapMatrix_apply_eq, degree_completeMinusStarAndMatching hn hodd i,
            signlessLapMatrix_apply_ne _ _ hip,
            sum_signlessLapMatrix_of_forall_adj hi_not_erase hadj_rest,
            Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem hiS₂, hS₂_card,
            ite_eq_right_iff.mpr fun h ↦ absurd h hiw,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnadj_ip]
          rw [show oddQuotMatrix (n - 1) (n - 3) 2 2 =
              ((n - 1 : ℕ) : ℝ) + ((n - 3 : ℕ) : ℝ) - 3 by simp [oddQuotMatrix],
            Nat.cast_sub (by omega : 1 ≤ n - 3 - 1), Nat.cast_sub (by omega : 1 ≤ n - 3),
            Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n),
            Nat.cast_sub (by omega : 3 ≤ n)]
          norm_num; ring
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hgreat := hEq.isGreatest_isRoot_charpoly_maxEigenvalue hπ₀
    (G₀.isHermitian_signlessLapMatrix ℝ) G₀.signlessLapMatrix_nonneg
  rw [← G₀.signlessLapSpectralRadius_eq_maxEigenvalue, oddQuotMatrix_charpoly] at hgreat
  exact hgreat

private lemma card_nearApexA1_eq_sub_two_of_small_odd {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 5 ≤ n) (hodd : Odd n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree (n - 1) G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj], H.Connected → IsStarMinorFree (n - 1) H →
      H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius)
    {x : V → ℝ} (hx_pos : ∀ z, 0 < x z)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    {u w : V} (hu_max : ∀ z, x z ≤ x u) (hw_eq : outerVerts G u = {w})
    (hk2 : 2 ≤ (nearApexA1 G (n - 1) u).card) (hk_even : Even (nearApexA1 G (n - 1) u).card) :
    (nearApexA1 G (n - 1) u).card = n - 3 := by
  let t := n - 1
  have ht4 : 4 ≤ t := by omega
  have hcard_t : Fintype.card V = t + 1 := by omega
  have huA : (G.neighborFinset u).card = t - 1 :=
    card_neighborFinset_perronMax_eq (by omega) (by omega) hcard_t hfree hmax hx_pos hx_eig hu_max
  let k := (nearApexA1 G t u).card
  have hsum_A := card_nearApexA0_add_card_nearApexA1 G t u
  rw [← card_neighborFinset_eq_degree, huA] at hsum_A
  have hk_le : k ≤ t - 2 := by
    have hne : k ≠ t - 1 := by
      rintro heq
      change Even k at hk_even; rw [heq] at hk_even
      obtain ⟨m, rfl⟩ := hodd; obtain ⟨r, hr⟩ := hk_even; omega
    omega
  obtain ⟨hsurj, hEq⟩ := isEquitablePartition_small_odd (by omega) hcard_t hconn hfree hmax
    hx_pos hx_eig hu_max hw_eq
  have : Nonempty V := hconn.nonempty
  have hq_great := hEq.isGreatest_isRoot_charpoly_maxEigenvalue hsurj
    (G.isHermitian_signlessLapMatrix ℝ) G.signlessLapMatrix_nonneg
  rw [← G.signlessLapSpectralRadius_eq_maxEigenvalue, oddQuotMatrix_charpoly] at hq_great
  have hq_root : (oddQuotCharpoly t k).eval G.signlessLapSpectralRadius = 0 := hq_great.1
  have hq₀_great := isGreatest_isRoot_oddQuotCharpoly_completeMinusStarAndMatching hn hodd
  change IsGreatest {μ : ℝ | (oddQuotCharpoly t (t - 2)).IsRoot μ}
    (completeMinusStarAndMatching n).signlessLapSpectralRadius at hq₀_great
  let q := G.signlessLapSpectralRadius
  let q₀ := (completeMinusStarAndMatching n).signlessLapSpectralRadius
  have hq₀_root : (oddQuotCharpoly t (t - 2)).eval q₀ = 0 := hq₀_great.1
  have hq₀_le_q : q₀ ≤ q :=
    completeMinusStarAndMatching_signlessLapSpectralRadius_le hn hodd hcard hmax
  have ht4_r : (4 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht4
  have ht2_c : ((t - 2 : ℕ) : ℝ) = (t : ℝ) - 2 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hq₀_gt : 2 * (t : ℝ) - 3 < q₀ := by
    let x₀ : ℝ := 2 * (t : ℝ) - 3
    let x₁ : ℝ := 2 * (t : ℝ) - 2
    have hx₀_eval : (oddQuotCharpoly t (t - 2)).eval x₀ < 0 := by
      rw [eval_oddQuotCharpoly, ht2_c]
      have hid : x₀ ^ 3 + (5 - 3 * (t : ℝ) - ((t : ℝ) - 2)) * x₀ ^ 2 +
          (3 * ((t : ℝ) - 2) * (t : ℝ) - 8 * (t : ℝ) - 5 * ((t : ℝ) - 2) +
            2 * (t : ℝ) ^ 2 + 6) * x₀ -
          (2 * ((t : ℝ) - 2) ^ 2 + (2 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 8) * ((t : ℝ) - 2)) =
          -((t : ℝ) ^ 2 - 3 * (t : ℝ) + 4) := by dsimp [x₀]; ring
      rw [hid]; nlinarith
    have hx₁_eval : 0 < (oddQuotCharpoly t (t - 2)).eval x₁ := by
      rw [eval_oddQuotCharpoly, ht2_c]
      have hid : x₁ ^ 3 + (5 - 3 * (t : ℝ) - ((t : ℝ) - 2)) * x₁ ^ 2 +
          (3 * ((t : ℝ) - 2) * (t : ℝ) - 8 * (t : ℝ) - 5 * ((t : ℝ) - 2) +
            2 * (t : ℝ) ^ 2 + 6) * x₁ -
          (2 * ((t : ℝ) - 2) ^ 2 + (2 * (t : ℝ) ^ 2 - 10 * (t : ℝ) + 8) * ((t : ℝ) - 2)) =
          2 * ((t : ℝ) - 2) := by dsimp [x₁]; ring
      rw [hid]; linarith
    have hcont : ContinuousOn (fun y : ℝ ↦ (oddQuotCharpoly t (t - 2)).eval y) (Set.Icc x₀ x₁) := by
      refine Continuous.continuousOn ?_; simp_rw [eval_oddQuotCharpoly]; fun_prop
    obtain ⟨r, ⟨hr0, _⟩, hr_root⟩ := intermediate_value_Ioo (by dsimp [x₀, x₁]; linarith) hcont
      ⟨hx₀_eval, hx₁_eval⟩
    exact hr0.trans_le (hq₀_great.2 hr_root)
  have heval_nonneg : 0 ≤ (oddQuotCharpoly t (t - 2)).eval q := by
    let a := q - (2 * (t : ℝ) - 3)
    let b := q₀ - (2 * (t : ℝ) - 3)
    have hid : (oddQuotCharpoly t (t - 2)).eval q - (oddQuotCharpoly t (t - 2)).eval q₀ =
        (q - q₀) * (a ^ 2 + a * b + b ^ 2 + (2 * (t : ℝ) - 2) * (a + b) +
          ((t : ℝ) ^ 2 - 3 * (t : ℝ) + 1)) := by
      simp only [eval_oddQuotCharpoly, ht2_c, a, b]; ring
    have hfac_pos : 0 < a ^ 2 + a * b + b ^ 2 + (2 * (t : ℝ) - 2) * (a + b) +
        ((t : ℝ) ^ 2 - 3 * (t : ℝ) + 1) := by
      have ha : 0 < a := by dsimp [a]; linarith
      have hb : 0 < b := by dsimp [b]; linarith
      nlinarith
    have hdiff_nn :
        0 ≤ (oddQuotCharpoly t (t - 2)).eval q - (oddQuotCharpoly t (t - 2)).eval q₀ := by
      rw [hid]; exact mul_nonneg (sub_nonneg.mpr hq₀_le_q) hfac_pos.le
    linarith [hq₀_root]
  have hQ_pos : 0 < q ^ 2 - (3 * (t : ℝ) - 5) * q + 2 * (t : ℝ) ^ 2 - 8 * (t : ℝ) +
      4 + 2 * (k : ℝ) := by
    have hid : (q - ((t : ℝ) - 2)) *
        (q ^ 2 - (3 * (t : ℝ) - 5) * q + 2 * (t : ℝ) ^ 2 - 8 * (t : ℝ) + 8) =
        (oddQuotCharpoly t (t - 2)).eval q + 2 * (q - 2 * (t : ℝ) + 4) := by
      rw [eval_oddQuotCharpoly, ht2_c]; ring
    have hpos1 : 0 < q - ((t : ℝ) - 2) := by linarith
    have hpos2 : 0 < (oddQuotCharpoly t (t - 2)).eval q + 2 * (q - 2 * (t : ℝ) + 4) := by linarith
    have hquad_pos : 0 < q ^ 2 - (3 * (t : ℝ) - 5) * q + 2 * (t : ℝ) ^ 2 - 8 * (t : ℝ) + 8 := by
      nlinarith
    have hk2_r : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk2
    linarith
  have hdiff : (oddQuotCharpoly t k).eval q - (oddQuotCharpoly t (t - 2)).eval q =
      (((t - 2 : ℕ) : ℝ) - (k : ℝ)) *
        (q ^ 2 - (3 * (t : ℝ) - 5) * q + 2 * (t : ℝ) ^ 2 - 8 * (t : ℝ) + 4 + 2 * (k : ℝ)) := by
    simp only [eval_oddQuotCharpoly, ht2_c]; ring
  have hk_le_r : (k : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hk_le
  exact Nat.cast_injective (by nlinarith [hq_root] : (k : ℝ) = ((t - 2 : ℕ) : ℝ))

/-- **Theorem 1.5 (`n = t + 1` odd, repaired)** (`thm::1.5`, `main.tex:297-344`,
`README.md#formalization-notes`):
every connected `K_{1,t}`-minor-free graph on `n = t + 1` odd vertices (`n ≥ 5`) maximizing `q₁`
is isomorphic to `K_n \ (K_{1,2} ⊔ ((n - 3) / 2) K_{1,1})` (`completeMinusStarAndMatching n`). -/
theorem exists_iso_completeMinusStarAndMatching_of_extremal_odd {V : Type*} [Fintype V]
    {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 5 ≤ n) (hodd : Odd n)
    (hcard : Fintype.card V = n) (hconn : G.Connected) (hfree : IsStarMinorFree (n - 1) G)
    (hmax : ∀ (H : SimpleGraph V) [DecidableRel H.Adj],
      H.Connected → IsStarMinorFree (n - 1) H →
        H.signlessLapSpectralRadius ≤ G.signlessLapSpectralRadius) :
    Nonempty (G ≃g completeMinusStarAndMatching n) := by
  classical
  let t := n - 1
  obtain ⟨x, hx_pos, hx_eig, u, hu_max⟩ := exists_pos_eigenvector_max_vertex hconn
  have hcard_t : Fintype.card V = t + 1 := by omega
  have huA : (G.neighborFinset u).card = t - 1 :=
    card_neighborFinset_perronMax_eq (by omega) (by omega) hcard_t hfree hmax hx_pos hx_eig hu_max
  obtain ⟨w, hw_eq⟩ := outer_singleton_of_card_add_one (by omega : 3 ≤ t) hcard_t huA
  have hw : w ∈ outerVerts G u := by rw [hw_eq]; exact Finset.mem_singleton_self w
  have hNw : G.neighborFinset w = nearApexA1 G t u :=
    neighborFinset_outer_eq_nearApexA1_of_small (by omega) hcard_t hconn hfree hmax huA hw
  have hA1_ne : (nearApexA1 G t u).Nonempty := nearApexA1_nonempty_of_small hconn hw hNw
  have hA1_reg := induce_nearApexA1_compl_isRegularOfDegree_one (by omega) hcard_t hconn hfree hmax
    hx_pos hx_eig hu_max hA1_ne
  have hA1_card : (nearApexA1 G t u).card = n - 3 :=
    card_nearApexA1_eq_sub_two_of_small_odd hn hodd hcard hconn hfree hmax hx_pos hx_eig hu_max
      hw_eq hA1_reg.1 hA1_reg.2.1
  have hsum_A := card_nearApexA0_add_card_nearApexA1 G t u
  rw [← card_neighborFinset_eq_degree, huA, hA1_card] at hsum_A
  have hA0_card : (nearApexA0 G t u).card = 1 := by omega
  obtain ⟨a₀, ha₀_eq⟩ := Finset.card_eq_one.mp hA0_card
  have ha₀ : a₀ ∈ nearApexA0 G t u := by rw [ha₀_eq]; exact Finset.mem_singleton_self a₀
  let G₀ := completeMinusStarAndMatching n
  let S₀ : Set (Fin n) := {i : Fin n | i.val < n - 3}
  have hreg_S₀ : (G₀.induce S₀)ᶜ.IsRegularOfDegree 1 := fun i ↦ by
    have ⟨m, hm⟩ := hodd
    have hi_lt : i.1.val < n - 3 := i.2
    let p : S₀ := if hi2 : i.1.val % 2 = 0
      then ⟨⟨i.1.val + 1, by omega⟩, show i.1.val + 1 < n - 3 by omega⟩
      else ⟨⟨i.1.val - 1, by omega⟩, show i.1.val - 1 < n - 3 by omega⟩
    have hnb : (G₀.induce S₀)ᶜ.neighborFinset i = {p} := by
      ext j
      simp only [mem_neighborFinset, compl_adj, induce_adj, G₀, completeMinusStarAndMatching_adj,
        Finset.mem_singleton, ne_eq, Subtype.ext_iff, Fin.ext_iff]
      have hj_lt : j.1.val < n - 3 := j.2
      dsimp only [p]; split_ifs <;> dsimp only <;> omega
    rw [← card_neighborFinset_eq_degree, hnb, Finset.card_singleton]
  have hcard_S₀ : Fintype.card (nearApexA1 G t u : Set V) = Fintype.card S₀ := by
    have h1 : Fintype.card (nearApexA1 G t u : Set V) = n - 3 :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_coe)).trans
        ((Fintype.card_coe _).trans hA1_card)
    have eS : S₀ ≃ Fin (n - 3) :=
      ⟨fun i ↦ ⟨i.1.val, i.2⟩, fun j ↦ ⟨⟨j.val, by omega⟩, j.isLt⟩,
        fun _ ↦ Subtype.ext (Fin.ext rfl), fun _ ↦ Fin.ext rfl⟩
    exact h1.trans (by rw [Fintype.card_congr eS, Fintype.card_fin])
  obtain ⟨eA₁⟩ := iso_of_compl_isRegularOfDegree_one hcard_S₀ hA1_reg.2.2 hreg_S₀
  let vw : Fin n := ⟨n - 1, by omega⟩
  let vu : Fin n := ⟨n - 2, by omega⟩
  let va₀ : Fin n := ⟨n - 3, by omega⟩
  have hu_ne_w : u ≠ w := (mem_outerVerts.mp hw).1.symm
  have ha₀_ne_u : a₀ ≠ u := fun h ↦ G.loopless.irrefl u (h ▸ (mem_nearApexA0.mp ha₀).1)
  have ha₀_ne_w : a₀ ≠ w := fun h ↦ (mem_outerVerts.mp hw).2 (h ▸ (mem_nearApexA0.mp ha₀).1)
  have hw_not_A1 : w ∉ nearApexA1 G t u := fun h ↦
    (mem_outerVerts.mp hw).2 (mem_nearApexA1.mp h).1
  have hu_not_A1 : u ∉ nearApexA1 G t u := fun h ↦ G.loopless.irrefl u (mem_nearApexA1.mp h).1
  have ha₀_not_A1 : a₀ ∉ nearApexA1 G t u :=
    Finset.disjoint_left.mp (disjoint_nearApexA0_nearApexA1 G t u) ha₀
  have hpart : ∀ z : V, z ∈ nearApexA1 G t u ∨ z = w ∨ z = u ∨ z = a₀ := fun z ↦ by
    rcases mem_neighborFinset_or_eq_of_outer_singleton hw_eq z with rfl | rfl | hzA
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · by_cases hz1 : z ∈ nearApexA1 G t u
      · exact Or.inl hz1
      · have hz0 : z ∈ nearApexA0 G t u := by
          rw [← nearApexA0_union_nearApexA1 G t u, Finset.mem_union] at hzA
          exact hzA.resolve_right hz1
        rw [ha₀_eq, Finset.mem_singleton] at hz0
        exact Or.inr (Or.inr (Or.inr hz0))
  let toF : V → Fin n := fun z ↦
    if hz : z ∈ nearApexA1 G t u then (eA₁ ⟨z, hz⟩).1
    else if z = w then vw else if z = u then vu else va₀
  let invF : Fin n → V := fun i ↦
    if hi : i.val < n - 3 then (eA₁.symm ⟨i, hi⟩).1
    else if i.val = n - 1 then w else if i.val = n - 2 then u else a₀
  have hto_w : toF w = vw := by dsimp only [toF]; rw [dite_eq_right hw_not_A1, ite_eq_left rfl]
  have hto_u : toF u = vu := by
    dsimp only [toF]; rw [dite_eq_right hu_not_A1, ite_eq_right hu_ne_w, ite_eq_left rfl]
  have hto_a₀ : toF a₀ = va₀ := by
    dsimp only [toF]; rw [dite_eq_right ha₀_not_A1, ite_eq_right ha₀_ne_w, ite_eq_right ha₀_ne_u]
  have hleft : Function.LeftInverse invF toF := fun z ↦ by
    rcases hpart z with hz1 | rfl | rfl | rfl
    · have hto : toF z = (eA₁ ⟨z, hz1⟩).1 := by dsimp only [toF]; rw [dite_eq_left hz1]
      have hlt : (eA₁ ⟨z, hz1⟩).1.val < n - 3 := (eA₁ ⟨z, hz1⟩).2
      rw [hto]; dsimp only [invF]; rw [dite_eq_left hlt]
      exact congrArg Subtype.val (eA₁.symm_apply_apply ⟨z, hz1⟩)
    · rw [hto_w]; dsimp only [invF, vw]; rw [dite_eq_right (by omega), ite_eq_left rfl]
    · rw [hto_u]; dsimp only [invF, vu]
      rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    · rw [hto_a₀]; dsimp only [invF, va₀]
      rw [dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hright : Function.RightInverse invF toF := fun i ↦ by
    by_cases hi : i.val < n - 3
    · have hinv : invF i = (eA₁.symm ⟨i, hi⟩).1 := by dsimp only [invF]; rw [dite_eq_left hi]
      have hmem : (eA₁.symm ⟨i, hi⟩).1 ∈ nearApexA1 G t u := (eA₁.symm ⟨i, hi⟩).2
      rw [hinv]; dsimp only [toF]; rw [dite_eq_left hmem]
      exact congrArg Subtype.val (eA₁.apply_symm_apply ⟨i, hi⟩)
    · have hi_lt := i.isLt
      by_cases hi1 : i.val = n - 1
      · have hinv : invF i = w := by dsimp only [invF]; rw [dite_eq_right hi, ite_eq_left hi1]
        rw [hinv, hto_w]; exact Fin.ext hi1.symm
      · by_cases hi2 : i.val = n - 2
        · have hinv : invF i = u := by
            dsimp only [invF]; rw [dite_eq_right hi, ite_eq_right hi1, ite_eq_left hi2]
          rw [hinv, hto_u]; exact Fin.ext hi2.symm
        · have hinv : invF i = a₀ := by
            dsimp only [invF]; rw [dite_eq_right hi, ite_eq_right hi1, ite_eq_right hi2]
          rw [hinv, hto_a₀]; exact Fin.ext (by dsimp only [va₀]; omega)
  let eqv : V ≃ Fin n := ⟨toF, invF, hleft, hright⟩
  have hadj_w : ∀ z : V, G.Adj w z ↔ z ∈ nearApexA1 G t u := fun z ↦ by
    rw [← G.mem_neighborFinset, hNw]
  have hadj_u : ∀ z : V, G.Adj u z ↔ z ∈ nearApexA1 G t u ∨ z = a₀ := fun z ↦ by
    rw [← G.mem_neighborFinset, ← nearApexA0_union_nearApexA1 G t u, Finset.mem_union,
      ha₀_eq, Finset.mem_singleton, or_comm]
  have hadj_a₀ : ∀ z : V, G.Adj a₀ z ↔ z ∈ nearApexA1 G t u ∨ z = u := fun z ↦ by
    constructor
    · intro hz
      rcases hpart z with hz1 | hzw | hzu | hza
      · exact Or.inl hz1
      · exact absurd (hzw ▸ hz) (not_adj_of_mem_A0_of_mem_outerVerts hfree ha₀ hw)
      · exact Or.inr hzu
      · exact absurd (hza ▸ hz) (G.loopless.irrefl a₀)
    · rintro (hz1 | hzu)
      · exact adj_of_mem_nearApexA0 huA ha₀ ((G.mem_neighborFinset u z).mpr
          (mem_nearApexA1.mp hz1).1) (fun h ↦ ha₀_not_A1 (h ▸ hz1))
      · exact hzu ▸ (mem_nearApexA0.mp ha₀).1.symm
  have hadj_vw : ∀ j : Fin n, G₀.Adj vw j ↔ j.val < n - 3 := fun j ↦ by
    have hj := j.isLt
    simp only [G₀, completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff]
    dsimp only [vw]; omega
  have hadj_vu : ∀ j : Fin n, G₀.Adj vu j ↔ j.val < n - 3 ∨ j = va₀ := fun j ↦ by
    have hj := j.isLt
    simp only [G₀, completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff]
    dsimp only [vu, va₀]; omega
  have hadj_va₀ : ∀ j : Fin n, G₀.Adj va₀ j ↔ j.val < n - 3 ∨ j = vu := fun j ↦ by
    have hj := j.isLt
    simp only [G₀, completeMinusStarAndMatching_adj, ne_eq, Fin.ext_iff]
    dsimp only [vu, va₀]; omega
  have hto_lt : ∀ y : V, (toF y).val < n - 3 ↔ y ∈ nearApexA1 G t u := fun y ↦ by
    dsimp only [toF]
    by_cases hy : y ∈ nearApexA1 G t u
    · rw [dite_eq_left hy]; exact iff_of_true (eA₁ ⟨y, hy⟩).2 hy
    · rw [dite_eq_right hy]; refine iff_of_false ?_ hy
      split_ifs <;> simp only [vw, vu, va₀] <;> omega
  have hto_vu : ∀ y : V, toF y = vu ↔ y = u := fun y ↦ by
    change eqv y = vu ↔ y = u; rw [← show eqv u = vu from hto_u]; exact eqv.apply_eq_iff_eq
  have hto_va₀ : ∀ y : V, toF y = va₀ ↔ y = a₀ := fun y ↦ by
    change eqv y = va₀ ↔ y = a₀; rw [← show eqv a₀ = va₀ from hto_a₀]; exact eqv.apply_eq_iff_eq
  refine ⟨{ toEquiv := eqv, map_rel_iff' := fun {x y} ↦ ?_ }⟩
  change G₀.Adj (toF x) (toF y) ↔ G.Adj x y
  rcases hpart x with hx1 | hxw | hxu | hxa
  · rcases hpart y with hy1 | hyw | hyu | hya
    · have h1 : toF x = (eA₁ ⟨x, hx1⟩).1 := by dsimp only [toF]; rw [dite_eq_left hx1]
      have h2 : toF y = (eA₁ ⟨y, hy1⟩).1 := by dsimp only [toF]; rw [dite_eq_left hy1]
      rw [h1, h2]; exact eA₁.map_rel_iff (a := ⟨x, hx1⟩) (b := ⟨y, hy1⟩)
    · rw [G₀.adj_comm, G.adj_comm, hyw, hto_w, hadj_vw, hadj_w, hto_lt]
    · rw [G₀.adj_comm, G.adj_comm, hyu, hto_u, hadj_vu, hadj_u, hto_lt, hto_va₀]
    · rw [G₀.adj_comm, G.adj_comm, hya, hto_a₀, hadj_va₀, hadj_a₀, hto_lt, hto_vu]
  · rw [hxw, hto_w, hadj_vw, hadj_w, hto_lt]
  · rw [hxu, hto_u, hadj_vu, hadj_u, hto_lt, hto_va₀]
  · rw [hxa, hto_a₀, hadj_va₀, hadj_a₀, hto_lt, hto_vu]

end OddCase

end Papers.arxiv_2202_09569
