/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Liu, Jianping Li, Zheng Xie, "The
   minimum spectral radius of graphs with a given domination number", arXiv:2212.01017,
   https://arxiv.org/abs/2212.01017, DOI: https://doi.org/10.1016/j.laa.2023.04.029. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01017.TreeAndDistance

import PaperLib.Combinatorics.Domination.Tree
import PaperLib.Combinatorics.SpectralGraph.MainEigenvalue
import PaperLib.Combinatorics.SpectralGraph.Nosal
import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.Combinatorics.SpectralGraph.Subdivision
import PaperLib.Combinatorics.SpectralGraph.TreeCharpoly

/-!
# Minimum Pairwise Distance in Dominating Sets of Spectral Minimizers (Theorem 2.13)

Formalization of Theorem 2.13 of Chang Liu, Jianping Li, and Zheng Xie,
*The minimum spectral radius of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 278–344):

- `exists_minDominatingSet_three_le_dist_of_isDominationSpectralMinimizer`: every spectral
  minimizer `G` in $\mathbb{G}_{n,\gamma}$ with `2 ≤ γ` and `3 * γ < n` admits a minimum
  dominating set `D₀` containing all support vertices whose distinct elements lie at pairwise
  distance at least `3`.
- `forall_three_le_dist_of_isDominationSpectralMinimizer` and
  `eq_and_forall_adj_degree_eq_one_of_isDominationSpectralMinimizer`: every minimum dominating
  set `D` of such a minimizer contains all support vertices, has pairwise distances `≥ 3`, and
  is unique.
- `minPairwiseDist_eq_three_of_isDominationSpectralMinimizer`: **Theorem 2.13**, establishing
  `G.minPairwiseDist D = 3` under the sharp hypotheses `2 ≤ γ` and `3 * γ < n`.
- `not_minPairwiseDist_eq_three_of_gamma_eq_one`: disproof of the literal `γ = 1` case via
  `starGraph (0 : Fin 4)` in $\mathbb{G}_{4,1}$.
- `exists_witness_minPairwiseDist_eq_three`: joint non-vacuity witness in $\mathbb{G}_{7,2}$.

All proofs rely solely on standard Lean axioms.

## Source correspondence

Corresponds to `Manuscript_radomin_0812.tex` (`arXiv:2212.01017`,
Section 2, Theorem 2.13, lines 278–344).

## Formalization Notes

- Theorem 2.13 (`\label{themdistance}`, line 279) states $1 \le \gamma < \lceil n/3 \rceil$ and
  concludes $\min_{\{u,v\} \subseteq D(G)} d_G(u,v) = 3$. At $\gamma = 1$ (e.g. $n = 4$,
  $S_4 \in \mathbb{G}_{4,1}$), the unique minimum dominating set is a singleton, so
  `minPairwiseDist D = 0 ≠ 3` (`not_minPairwiseDist_eq_three_of_gamma_eq_one`). Under the sharp
  hypotheses `2 ≤ γ` and `3 * γ < n`, the conclusion holds for every minimum dominating set.
-/

public section

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Branch-Internal Edges, Walk Slicing, and Pendant-Branch Reduction -/

section TreeStructureHelpers

private def IsBranchInternalEdge {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (x y : V) : Prop :=
  G.Adj x y ∧ (∃ b₁ ∈ hT.splitSide x y, 3 ≤ G.degree b₁) ∧
    (∃ b₂ ∈ hT.splitSide y x, 3 ≤ G.degree b₂)

private def walkSlice {V : Type*} {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    ∀ (i m : ℕ), i + m ≤ q.length → G.Walk (q.getVert i) (q.getVert (i + m))
  | _, 0, _ => .nil
  | i, m + 1, h => (Walk.cons (q.adj_getVert_succ (by omega))
      (walkSlice q (i + 1) m (by omega))).copy rfl (by congr 1; omega)

private lemma walkSlice_length {V : Type*} {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    ∀ (i m : ℕ) (h : i + m ≤ q.length), (walkSlice q i m h).length = m
  | _, 0, _ => rfl
  | i, m + 1, h => by simp [walkSlice, walkSlice_length q (i + 1) m (by omega)]

private lemma walkSlice_getVert {V : Type*} {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    ∀ (i m : ℕ) (h : i + m ≤ q.length) (t : ℕ), t ≤ m →
      (walkSlice q i m h).getVert t = q.getVert (i + t)
  | _, 0, _, 0, _ => by simp [walkSlice]
  | _, _ + 1, _, 0, _ => by simp [walkSlice]
  | i, m + 1, h, t + 1, ht => by
    simp only [walkSlice, Walk.getVert_copy, Walk.getVert_cons_succ]
    rw [walkSlice_getVert q (i + 1) m (by omega) t (by omega)]; congr 1; omega

private lemma walkSlice_mem_edges {V : Type*} {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    ∀ (i m : ℕ) (h : i + m ≤ q.length) (t : ℕ), t < m →
      s(q.getVert (i + t), q.getVert (i + t + 1)) ∈ (walkSlice q i m h).edges
  | _, 0, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | _, _ + 1, _, 0, _ => by simp [walkSlice]
  | i, m + 1, h, t + 1, ht => by
    simp only [walkSlice, Walk.edges_copy, Walk.edges_cons, List.mem_cons]
    exact Or.inr (by simpa [show i + 1 + t = i + (t + 1) by omega] using
      walkSlice_mem_edges q (i + 1) m (by omega) t (by omega))

private lemma isPath_getVert_inj {V : Type*} {G : SimpleGraph V} {a b : V} {q : G.Walk a b}
    (hq : q.IsPath) {i j : ℕ} (hi : i ≤ q.length) (hj : j ≤ q.length)
    (heq : q.getVert i = q.getVert j) : i = j := by
  have hnd := List.nodup_iff_injective_getElem.mp hq.support_nodup
  have h1 : i < q.support.length := by rw [Walk.length_support]; omega
  have h2 : j < q.support.length := by rw [Walk.length_support]; omega
  simpa using congrArg Fin.val (@hnd ⟨i, h1⟩ ⟨j, h2⟩ (by
    dsimp only
    rwa [← Walk.getVert_eq_support_getElem q hi, ← Walk.getVert_eq_support_getElem q hj]))

private lemma walkSlice_isPath {V : Type*} {G : SimpleGraph V} {a b : V} {q : G.Walk a b}
    (hq : q.IsPath) (i m : ℕ) (h : i + m ≤ q.length) : (walkSlice q i m h).IsPath := by
  rw [Walk.isPath_def, List.nodup_iff_injective_getElem]
  have hlen : (walkSlice q i m h).support.length = m + 1 := by
    rw [Walk.length_support, walkSlice_length]
  intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq; dsimp only at heq; rw [hlen] at ht₁ ht₂
  have hg : ∀ (t : ℕ) (ht : t ≤ m),
      (walkSlice q i m h).support[t]'(hlen ▸ Nat.lt_succ_of_le ht) = q.getVert (i + t) := by
    intro t ht; rw [← Walk.getVert_eq_support_getElem _ (by rw [walkSlice_length]; omega)]
    exact walkSlice_getVert q i m h t ht
  rw [hg t₁ (Nat.lt_succ_iff.mp ht₁), hg t₂ (Nat.lt_succ_iff.mp ht₂)] at heq
  exact Fin.ext (by have := isPath_getVert_inj hq (by omega) (by omega) heq; dsimp; omega)

private lemma exists_step_across_splitSide {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {x y : V} (hadj : T.Adj x y) :
    ∀ {a b : V} (q : T.Walk a b), a ∈ hT.splitSide x y → b ∈ hT.splitSide y x →
      ∃ k < q.length, q.getVert k = x ∧ q.getVert (k + 1) = y
  | _, _, .nil, ha, hb => False.elim (Set.disjoint_left.mp (hT.disjoint_splitSide hadj) ha hb)
  | _, _, .cons (v := w) haw q, ha, hb => by
    by_cases hw : w ∈ hT.splitSide x y
    · obtain ⟨k, hk, hkx, hky⟩ := exists_step_across_splitSide hT hadj q hw hb
      exact ⟨k + 1, Nat.succ_lt_succ hk, hkx, hky⟩
    · obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj haw ha
        (by rwa [← hT.compl_splitSide hadj])
      exact ⟨0, Nat.zero_lt_succ _, rfl, by simp⟩

/-- **Lemma A**: Every branch-internal edge in a tree lies on an internal path. -/
private lemma exists_isInternalPath_of_isBranchInternalEdge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {hT : G.IsTree} {x y : V}
    (hint : IsBranchInternalEdge hT x y) :
    ∃ (a b : V) (p : G.Walk a b), p.IsInternalPath ∧ s(x, y) ∈ p.edges := by
  classical
  obtain ⟨hxy, ⟨b₁, hb₁, hdeg₁⟩, ⟨b₂, hb₂, hdeg₂⟩⟩ := hint
  let q := hT.uniquePath b₁ b₂; have hq : q.IsPath := hT.uniquePath_isPath b₁ b₂
  obtain ⟨k, hk, hkx, hky⟩ := exists_step_across_splitSide hT hxy q hb₁ hb₂
  let S₁ := (Finset.range (k + 1)).filter fun i ↦ 3 ≤ G.degree (q.getVert i)
  have h0S₁ : 0 ∈ S₁ := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [Walk.getVert_zero]; exact hdeg₁⟩
  let i₀ := S₁.max' ⟨0, h0S₁⟩; have hi₀_m := Finset.max'_mem S₁ ⟨0, h0S₁⟩
  have hi₀_le : i₀ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hi₀_m).1)
  have hi₀_max : ∀ t, i₀ < t → t ≤ k → G.degree (q.getVert t) ≤ 2 := fun t h1 h2 ↦ by
    by_contra h3; have := Finset.le_max' S₁ t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩); omega
  let S₂ := (Finset.Icc (k + 1) q.length).filter fun j ↦ 3 ≤ G.degree (q.getVert j)
  have hlenS₂ : q.length ∈ S₂ := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by rw [Walk.getVert_length]; exact hdeg₂⟩
  let j₀ := S₂.min' ⟨q.length, hlenS₂⟩; have hj₀_m := Finset.min'_mem S₂ ⟨q.length, hlenS₂⟩
  obtain ⟨hj₀_lo, hj₀_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj₀_m).1
  have hj₀_min : ∀ t, k + 1 ≤ t → t < j₀ → G.degree (q.getVert t) ≤ 2 := fun t h1 h2 ↦ by
    by_contra h3; have := Finset.min'_le S₂ t
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, by omega⟩, by omega⟩); omega
  let m := j₀ - i₀; have hm_le : i₀ + m ≤ q.length := by omega
  refine ⟨q.getVert i₀, q.getVert (i₀ + m), walkSlice q i₀ m hm_le,
    (Walk.isInternalPath_def G _).mpr ⟨walkSlice_isPath hq i₀ m hm_le,
      by rw [walkSlice_length]; omega, (Finset.mem_filter.mp hi₀_m).2,
      by rw [show i₀ + m = j₀ by omega]; exact (Finset.mem_filter.mp hj₀_m).2, ?_⟩, ?_⟩
  · intro t ht0 htm; rw [walkSlice_length] at htm; rw [walkSlice_getVert q i₀ m hm_le t (by omega)]
    have hle2 : G.degree (q.getVert (i₀ + t)) ≤ 2 := by
      rcases le_or_gt (i₀ + t) k with hle | hgt
      · exact hi₀_max _ (by omega) hle
      · exact hj₀_min _ (by omega) (by omega)
    have hprev := q.adj_getVert_succ (i := i₀ + t - 1) (by omega)
    rw [show i₀ + t - 1 + 1 = i₀ + t by omega] at hprev
    have hne : q.getVert (i₀ + t - 1) ≠ q.getVert (i₀ + t + 1) := fun heq ↦ by
      have := isPath_getVert_inj hq (by omega) (by omega) heq; omega
    have hge2 := (Finset.card_pair hne).symm.trans_le ((Finset.card_le_card (fun z hz ↦ by
      rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact hprev.symm
      · rw [Finset.mem_singleton.mp hz']; exact q.adj_getVert_succ (by omega)
      : ({q.getVert (i₀ + t - 1), q.getVert (i₀ + t + 1)} : Finset V) ⊆
          G.neighborFinset (q.getVert (i₀ + t)))).trans_eq (G.card_neighborFinset_eq_degree _))
    omega
  · simpa [show i₀ + (k - i₀) = k by omega, hkx, hky] using
      walkSlice_mem_edges q i₀ m hm_le (k - i₀) (by omega)

/-- **Lemma B**: Every tree on at least `3` vertices has two distinct non-adjacent leaves. -/
private lemma exists_two_nonadj_leaves {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ∃ ℓ₁ ℓ₂ : V, ℓ₁ ≠ ℓ₂ ∧ G.degree ℓ₁ = 1 ∧ G.degree ℓ₂ = 1 ∧ ¬ G.Adj ℓ₁ ℓ₂ := by
  classical
  have h2 := hT.two_le_card_leaves (by omega)
  obtain ⟨ℓ₁, h1, ℓ₂, h2', hne⟩ := Finset.one_lt_card.mp (by omega : 1 < G.leaves.card)
  rw [mem_leaves_iff] at h1 h2'
  refine ⟨ℓ₁, ℓ₂, hne, h1, h2', fun hadj ↦ ?_⟩
  have hsub : (Finset.univ : Finset V) ⊆ ({ℓ₁, ℓ₂} : Finset V) := fun v _ ↦ by
    obtain ⟨p⟩ := hT.connected ℓ₁ v
    suffices ∀ {a b : V} (q : G.Walk a b), a = ℓ₁ ∨ a = ℓ₂ → b = ℓ₁ ∨ b = ℓ₂ by
      rcases this p (Or.inl rfl) with rfl | rfl <;> simp
    intro a b q; induction q with
    | nil => exact id
    | @cons x y _ hxy _ ih =>
      intro hx; apply ih; rcases hx with rfl | rfl
      · exact Or.inr ((degree_eq_one_iff_existsUnique_adj.mp h1).unique hxy hadj)
      · exact Or.inl ((degree_eq_one_iff_existsUnique_adj.mp h2').unique hxy hadj.symm)
  have hle := (Finset.card_le_card hsub).trans Finset.card_le_two
  rw [Finset.card_univ] at hle; omega

private lemma splitSide_subset_of_adj_ne {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u w v : V} (huw : T.Adj u w) (hwv : T.Adj w v) (huv : u ≠ v) :
    hT.splitSide v w ⊆ hT.splitSide w u := fun a ha ↦ by
  by_contra hnot
  have hw_on := (mem_support_of_splitSide_of_walk hT huw (by rwa [← hT.compl_splitSide huw.symm])
    (hT.mem_splitSide_of_adj_ne huw.symm hwv huv.symm) (hT.uniquePath a v)).2
  exact hT.notMem_splitSide_of_adj hwv.symm
    (uniquePath_mem_splitSide hT hwv.symm ha (hT.self_mem_splitSide v w) w hw_on)

private lemma mem_splitSide_of_deg_le_two_step {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {u v w a : V} (huv : G.Adj u v) (hvw : G.Adj v w)
    (huw : u ≠ w) (hdeg : G.degree v ≤ 2) (ha : a ∈ hT.splitSide v w) (hav : a ≠ v) :
    a ∈ hT.splitSide u v := by
  classical
  have hnb_eq : G.neighborFinset v = {u, w} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_)
      (by rw [G.card_neighborFinset_eq_degree, Finset.card_pair huw]; exact hdeg)).symm
    rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact huv.symm
    · rw [Finset.mem_singleton.mp hz']; exact hvw
  let q := hT.uniquePath v a
  have hq_pos : 0 < q.length := by
    by_contra h0; exact hav (Walk.eq_of_length_eq_zero (by omega : q.length = 0)).symm
  have hq1_adj : G.Adj v (q.getVert 1) := by
    have h := q.adj_getVert_succ (i := 0) hq_pos; rwa [Walk.getVert_zero] at h
  have hq1_ne : q.getVert 1 ≠ w := fun h ↦ hT.notMem_splitSide_of_adj hvw
    (h ▸ uniquePath_mem_splitSide hT hvw (hT.self_mem_splitSide v w) ha _ (q.getVert_mem_support 1))
  have hq1_eq : q.getVert 1 = u :=
    (Finset.mem_insert.mp (by rw [← hnb_eq, mem_neighborFinset]; exact hq1_adj)).resolve_right
      (fun h ↦ hq1_ne (Finset.mem_singleton.mp h))
  by_contra ha_not; exact hT.notMem_splitSide_of_adj huv.symm (hq1_eq ▸
    uniquePath_mem_splitSide hT huv.symm (hT.self_mem_splitSide v u)
      (by rwa [← hT.compl_splitSide huv]) _ (q.getVert_mem_support 1))

private structure PendantBranch {V : Type*} (G : SimpleGraph V) (b c : V) (L : ℕ) where
  bc : G.Adj b c
  hL : 1 ≤ L
  z : Fin L → V
  inj : Function.Injective z
  zero : z ⟨0, hL⟩ = c
  adj : ∀ i j : Fin L, G.Adj (z i) (z j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val
  nb : ∀ (i : Fin L) (y : V), G.Adj (z i) y →
    (i.val = 0 ∧ y = b) ∨ ∃ j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ y = z j

private lemma exists_pendantBranch_enum {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) {b c : V} (hbc : G.Adj b c)
    (hside : ∀ a ∈ hT.splitSide c b, G.degree a ≤ 2) :
    ∃ (L : ℕ) (P : PendantBranch G b c L), Set.range P.z = hT.splitSide c b := by
  obtain ⟨L, hL, z, inj, rng, zero, adj, nb⟩ := exists_pendantPath_enum hT hbc hside
  exact ⟨L, ⟨hbc, hL, z, inj, zero, adj, nb⟩, rng⟩

private lemma exists_pendantBranch_of_side_deg_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hT : G.IsTree) {x y r : V}
    (hxy : G.Adj x y) (hside : ∀ a ∈ hT.splitSide x y, G.degree a ≤ 2) (hr : 3 ≤ G.degree r) :
    ∃ b c : V, 3 ≤ G.degree b ∧ G.Adj b c ∧
      (∀ a ∈ hT.splitSide c b, G.degree a ≤ 2) ∧ x ∈ hT.splitSide c b := by
  classical
  have hr_yx : r ∈ hT.splitSide y x := by
    rw [← hT.compl_splitSide hxy]; exact fun h ↦ by have := hside r h; omega
  let p := hT.uniquePath y r; have hp : p.IsPath := hT.uniquePath_isPath y r
  let S := (Finset.range (p.length + 1)).filter fun k ↦ 3 ≤ G.degree (p.getVert k)
  have hlenS : p.length ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by rw [Walk.getVert_length]; exact hr⟩
  let k₀ := S.min' ⟨p.length, hlenS⟩; have hk₀_m := Finset.min'_mem S ⟨p.length, hlenS⟩
  have hk₀_le : k₀ ≤ p.length :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk₀_m).1)
  have hk₀_min : ∀ t < k₀, G.degree (p.getVert t) ≤ 2 := fun t ht ↦ by
    by_contra h3; have := Finset.min'_le S t
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩); omega
  by_cases hk0 : k₀ = 0
  · exact ⟨y, x, (by
        have h3 : 3 ≤ G.degree (p.getVert k₀) := (Finset.mem_filter.mp hk₀_m).2
        rwa [hk0, Walk.getVert_zero] at h3), hxy.symm, hside, hT.self_mem_splitSide x y⟩
  · have hp_yx : ∀ t ≤ p.length, p.getVert t ∈ hT.splitSide y x := fun t _ ↦
      uniquePath_mem_splitSide hT hxy.symm (hT.self_mem_splitSide y x) hr_yx
        (p.getVert t) (p.getVert_mem_support t)
    have hstep : ∀ t < k₀, x ∈ hT.splitSide (p.getVert t) (p.getVert (t + 1)) ∧
        ∀ a ∈ hT.splitSide (p.getVert t) (p.getVert (t + 1)),
          (∃ j ≤ t, a = p.getVert j) ∨ a ∈ hT.splitSide x y := fun t ↦ by
      induction t with
      | zero =>
        intro ht; have hp0 : p.getVert 0 = y := Walk.getVert_zero p
        have hadj01 : G.Adj y (p.getVert 1) := by
          have := p.adj_getVert_succ (i := 0) (by omega); rwa [hp0] at this
        have hne_x1 : x ≠ p.getVert 1 := fun h ↦ Set.disjoint_left.mp (hT.disjoint_splitSide hxy)
          (hT.self_mem_splitSide x y) (h ▸ hp_yx 1 (by omega))
        refine ⟨by rw [hp0]; exact hT.mem_splitSide_of_adj_ne hadj01 hxy.symm hne_x1, fun a ha ↦ ?_⟩
        rw [hp0] at ha; by_cases hay : a = y
        · exact Or.inl ⟨0, le_rfl, hay.trans hp0.symm⟩
        · exact Or.inr (mem_splitSide_of_deg_le_two_step hT hxy hadj01 hne_x1
            (by have := hk₀_min 0 ht; rwa [hp0] at this) ha hay)
      | succ t ih =>
        intro ht; obtain ⟨hx_prev, hsub_prev⟩ := ih (by omega)
        have h12 := p.adj_getVert_succ (i := t) (by omega)
        have h23 := p.adj_getVert_succ (i := t + 1) (by omega)
        have hne13 : p.getVert t ≠ p.getVert (t + 2) := fun heq ↦ by
          have := isPath_getVert_inj hp (by omega) (by omega) heq; omega
        refine ⟨splitSide_subset_of_adj_ne hT h23.symm h12.symm hne13.symm hx_prev, fun a ha ↦ ?_⟩
        by_cases ha_eq : a = p.getVert (t + 1)
        · exact Or.inl ⟨t + 1, le_rfl, ha_eq⟩
        · rcases hsub_prev a (mem_splitSide_of_deg_le_two_step hT h12 h23 hne13
            (hk₀_min (t + 1) ht) ha ha_eq) with ⟨j, hj, rfl⟩ | ha_xy
          · exact Or.inl ⟨j, by omega, rfl⟩
          · exact Or.inr ha_xy
    obtain ⟨hx_in, hsub⟩ := hstep (k₀ - 1) (by omega)
    have hsucc : k₀ - 1 + 1 = k₀ := by omega
    have hadj_last := p.adj_getVert_succ (i := k₀ - 1) (by omega)
    rw [hsucc] at hx_in hsub hadj_last
    refine ⟨p.getVert k₀, p.getVert (k₀ - 1), (Finset.mem_filter.mp hk₀_m).2,
      hadj_last.symm, fun a ha ↦ ?_, hx_in⟩
    rcases hsub a ha with ⟨j, hj, rfl⟩ | ha_xy <;> [exact hk₀_min j (by omega); exact hside a ha_xy]

end TreeStructureHelpers

/-! ### 2. Path-Interval Domination Lower Bound, Exact 3-Packing, and Potential Distance -/

section PathPacking

private lemma card_fin_interval {L a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L) :
    (Finset.univ.filter fun i : Fin L ↦ a ≤ i.val ∧ i.val < b).card = b - a := by
  let f : Fin (b - a) → Fin L := fun t ↦ ⟨a + t.val, by omega⟩
  have hf : Function.Injective f := fun _ _ h ↦ Fin.ext (by
    have := congrArg Fin.val h; dsimp only [f] at this; omega)
  have heq : (Finset.univ.filter fun i : Fin L ↦ a ≤ i.val ∧ i.val < b) = Finset.univ.image f := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨i.val - a, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩,
      fun ⟨t, ht⟩ ↦ ht ▸ ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩⟩
  rw [heq, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

private lemma card_cov_le_three {L : ℕ} (I : Finset (Fin L)) (j : Fin L) :
    (I.filter fun i ↦ j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1).card ≤ 3 := by
  have hsub : (I.filter fun i ↦ j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1).image Fin.val ⊆
      Finset.Icc (j.val - 1) (j.val + 1) := fun x hx ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

private lemma card_path_dom_ge {L a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L) {A : Finset (Fin L)}
    (hdom : ∀ i : Fin L, a ≤ i.val → i.val < b →
      ∃ j ∈ A, j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1) : b - a ≤ 3 * A.card := by
  classical
  let I : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ a ≤ i.val ∧ i.val < b
  let cov : Fin L → Finset (Fin L) := fun j ↦ I.filter fun i ↦ j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1
  have hI_sub : I ⊆ A.biUnion cov := fun i hi ↦ by
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2; obtain ⟨j, hjA, hji, hij⟩ := hdom i h1 h2
    exact Finset.mem_biUnion.mpr ⟨j, hjA, Finset.mem_filter.mpr ⟨hi, hji, hij⟩⟩
  calc b - a = I.card := (card_fin_interval hab hbL).symm
    _ ≤ (A.biUnion cov).card := Finset.card_le_card hI_sub
    _ ≤ ∑ j ∈ A, (cov j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ A, 3 := Finset.sum_le_sum fun j _ ↦ card_cov_le_three I j
    _ = 3 * A.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- **Lemma F (Exact 3-packing)**: If `A ⊆ Fin L` dominates `[a, b)` with `b - a = 3 * A.card`,
then `a + 1 ≤ j.val`, `j.val + 1 < b` for `j ∈ A`, and distinct elements of `A` differ by `≥ 3`. -/
private lemma exact_three_packing {L a b : ℕ} (hab : a ≤ b) (hbL : b ≤ L) {A : Finset (Fin L)}
    (hdom : ∀ i : Fin L, a ≤ i.val → i.val < b →
      ∃ j ∈ A, j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1) (heq : b - a = 3 * A.card) :
    (∀ j ∈ A, a + 1 ≤ j.val ∧ j.val + 1 < b) ∧
      ∀ j₁ ∈ A, ∀ j₂ ∈ A, j₁ ≠ j₂ → 3 ≤ Int.natAbs ((j₁.val : ℤ) - j₂.val) := by
  classical
  let I : Finset (Fin L) := Finset.univ.filter fun i : Fin L ↦ a ≤ i.val ∧ i.val < b
  let cov : Fin L → Finset (Fin L) := fun j ↦ I.filter fun i ↦ j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1
  have hI_card : I.card = b - a := card_fin_interval hab hbL
  have hI_eq_bi : I = A.biUnion cov := by
    ext i; simp only [Finset.mem_biUnion, cov, Finset.mem_filter]
    exact ⟨fun hi ↦ let ⟨h1, h2⟩ := (Finset.mem_filter.mp hi).2
      let ⟨j, hjA, hji, hij⟩ := hdom i h1 h2; ⟨j, hjA, hi, hji, hij⟩, fun ⟨_, _, hi, _, _⟩ ↦ hi⟩
  have hcov_le : ∀ j : Fin L, (cov j).card ≤ 3 := fun j ↦ card_cov_le_three I j
  have hbi_eq : (A.biUnion cov).card = ∑ j ∈ A, (cov j).card := by
    have h1 : 3 * A.card ≤ (A.biUnion cov).card := by rw [← hI_eq_bi, hI_card, heq]
    have h2 := Finset.card_biUnion_le (s := A) (t := cov)
    have h3 : ∑ j ∈ A, (cov j).card ≤ 3 * A.card := (Finset.sum_le_sum fun j _ ↦ hcov_le j).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul, mul_comm]); omega
  have hcov_eq3 : ∀ j ∈ A, (cov j).card = 3 := fun j hj ↦ by
    by_contra hne
    have h1 := Finset.sum_lt_sum (fun x _ ↦ hcov_le x) ⟨j, hj, lt_of_le_of_ne (hcov_le j) hne⟩
    rw [← hbi_eq, ← hI_eq_bi, hI_card, heq, Finset.sum_const, smul_eq_mul, mul_comm] at h1; omega
  have hcard_icc : ∀ (j : Fin L) (lo hi : ℕ), hi ≤ lo + 1 →
      ((cov j).image Fin.val ⊆ Finset.Icc lo hi) → (cov j).card ≤ 2 := fun j lo hi hle hsub ↦ by
    rw [← Finset.card_image_of_injective (cov j) Fin.val_injective]
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hbnd : ∀ j ∈ A, a + 1 ≤ j.val ∧ j.val + 1 < b := fun j hj ↦ by
    have h3 := hcov_eq3 j hj; refine ⟨?_, ?_⟩
    · by_contra hle; have := hcard_icc j a (a + 1) le_rfl (fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hiI, _, _⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hiI).2.1, by omega⟩); omega
    · by_contra hge; have := hcard_icc j (b - 2) (b - 1) (by omega) (fun x hx ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; obtain ⟨hiI, _⟩ := Finset.mem_filter.mp hi
        obtain ⟨_, _⟩ := (Finset.mem_filter.mp hiI).2; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      ); omega
  refine ⟨hbnd, fun j₁ hj₁ j₂ hj₂ hne ↦ ?_⟩
  have hdisj : Disjoint (cov j₁) (cov j₂) := by
    by_contra hnot; obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnot
    have hpos : 0 < (cov j₁ ∩ (A.erase j₁).biUnion cov).card := Finset.card_pos.mpr ⟨w,
      Finset.mem_inter.mpr ⟨hw1, Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩,
        hw2⟩⟩⟩
    have hunion := Finset.card_union_add_card_inter (cov j₁) ((A.erase j₁).biUnion cov)
    have hrest := Finset.card_biUnion_le (s := A.erase j₁) (t := cov)
    have hsplit := Finset.add_sum_erase A (fun j ↦ (cov j).card) hj₁
    rw [← Finset.biUnion_insert, Finset.insert_erase hj₁] at hunion; omega
  by_contra hlt3; obtain ⟨ha1, hb1⟩ := hbnd j₁ hj₁; obtain ⟨ha2, hb2⟩ := hbnd j₂ hj₂
  have hne_val : j₁.val ≠ j₂.val := fun h ↦ hne (Fin.ext h)
  let mid : Fin L := ⟨(j₁.val + j₂.val) / 2, by omega⟩
  have hmidI : mid ∈ I := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by dsimp [mid]; omega, by dsimp [mid]; omega⟩
  exact Finset.disjoint_left.mp hdisj
    (Finset.mem_filter.mpr ⟨hmidI, by dsimp [mid]; omega, by dsimp [mid]; omega⟩)
    (Finset.mem_filter.mpr ⟨hmidI, by dsimp [mid]; omega, by dsimp [mid]; omega⟩)

private lemma le_dist_of_potential {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (pot : V → ℤ) (hstep : ∀ x y : V, G.Adj x y → Int.natAbs (pot x - pot y) ≤ 1)
    (u v : V) : Int.natAbs (pot u - pot v) ≤ G.dist u v := by
  by_cases huv : u = v
  · subst huv; simp
  · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (mt hG.dist_eq_zero_iff.mp huv)
    rw [← hp]; clear hp huv; induction p with
    | nil => simp
    | @cons x y z hxy _ ih =>
      have h1 := hstep x y hxy
      have h2 : Int.natAbs (pot x - pot z) ≤
          Int.natAbs (pot x - pot y) + Int.natAbs (pot y - pot z) := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (pot x - pot y) (pot y - pot z)
      simp only [Walk.length_cons]; omega

private lemma pendantPath_dist_bounds {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {b c : V} {L : ℕ} (P : PendantBranch G b c L) (hb_not : b ∉ Set.range P.z) :
    (∀ i j : Fin L, Int.natAbs ((i.val : ℤ) - j.val) ≤ G.dist (P.z i) (P.z j)) ∧
      ∀ i : Fin L, i.val + 1 ≤ G.dist b (P.z i) := by
  classical
  let pot : V → ℤ := fun x ↦
    if hx : x ∈ Set.range P.z then ((Classical.choose hx).val : ℤ) + 1 else 0
  have hpz : ∀ i : Fin L, pot (P.z i) = (i.val : ℤ) + 1 := fun i ↦ by
    have hmem : P.z i ∈ Set.range P.z := ⟨i, rfl⟩
    simp only [pot, hmem, ↓reduceDIte, P.inj (Classical.choose_spec hmem)]
  have hpout : ∀ x : V, x ∉ Set.range P.z → pot x = 0 := fun x hx ↦ by
    simp only [pot, hx, ↓reduceDIte]
  have hstep : ∀ x y : V, G.Adj x y → Int.natAbs (pot x - pot y) ≤ 1 := fun x y hxy ↦ by
    by_cases hx : x ∈ Set.range P.z <;> by_cases hy : y ∈ Set.range P.z
    · obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
      rw [hpz i, hpz j]; have := (P.adj i j).mp hxy; omega
    · obtain ⟨i, rfl⟩ := hx; rw [hpz i, hpout y hy]
      rcases P.nb i y hxy with ⟨hi0, _⟩ | ⟨j, _, rfl⟩ <;> [omega; exact absurd ⟨j, rfl⟩ hy]
    · obtain ⟨j, rfl⟩ := hy; rw [hpout x hx, hpz j]
      rcases P.nb j x hxy.symm with ⟨hj0, _⟩ | ⟨i, _, rfl⟩ <;> [omega; exact absurd ⟨i, rfl⟩ hx]
    · rw [hpout x hx, hpout y hy]; simp
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · have h := le_dist_of_potential hG pot hstep (P.z i) (P.z j); rw [hpz i, hpz j] at h; omega
  · have h := le_dist_of_potential hG pot hstep b (P.z i); rw [hpout b hb_not, hpz i] at h; omega

end PathPacking

/-! ### 3. Spectral-Minimizer Obstructions (Lemmas C, D, E, and G) -/

section MinimizerObstructions

private lemma card_subtype_ne_add_one {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {x : V // x ≠ v} + 1 = Fintype.card V := by
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩; omega

private lemma degree_subdivideEdge_inl_of_notMem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {e : Sym2 V} [DecidableRel (G.subdivideEdge e).Adj]
    {l : V} (hl : l ∉ e) : (G.subdivideEdge e).degree (.inl l) = G.degree l := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : V ↪ V ⊕ Unit := ⟨Sum.inl, Sum.inl_injective⟩
  have hmap : (G.neighborFinset l).map f = (G.subdivideEdge e).neighborFinset (.inl l) := by
    ext x; simp only [Finset.mem_map, mem_neighborFinset, f, Function.Embedding.coeFn_mk]
    rcases x with y | ⟨⟩
    · simp only [Sum.inl.injEq, exists_eq_right, subdivideEdge_adj_inl_inl]
      exact ⟨fun h ↦ ⟨h, fun heq ↦ hl (heq ▸ Sym2.mem_mk_left l y)⟩, And.left⟩
    · simpa [subdivideEdge_adj_inl_inr] using hl
  rw [← hmap, Finset.card_map]

private lemma degree_twiceSubdivideEdge_inl_inl_of_notMem {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v l : V}
    [DecidableRel (G.twiceSubdivideEdge u v).Adj] (hlu : l ≠ u) (hlv : l ≠ v) :
    (G.twiceSubdivideEdge u v).degree (.inl (.inl l)) = G.degree l := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let f : V ↪ (V ⊕ Unit) ⊕ Unit := ⟨Sum.inl ∘ Sum.inl, Sum.inl_injective.comp Sum.inl_injective⟩
  have hmap : (G.neighborFinset l).map f =
      (G.twiceSubdivideEdge u v).neighborFinset (.inl (.inl l)) := by
    ext x; simp only [Finset.mem_map, mem_neighborFinset, f, Function.Embedding.coeFn_mk,
      Function.comp_apply]
    rcases x with (y | ⟨⟩) | ⟨⟩
    · simp only [Sum.inl.injEq, exists_eq_right, twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl]
      exact ⟨fun h ↦ ⟨⟨h, fun heq ↦ by
        have := heq ▸ Sym2.mem_mk_left l y; simp [Sym2.mem_iff, hlu, hlv] at this⟩, by simp⟩,
        fun h ↦ h.1.1⟩
    · simp only [reduceCtorEq, Sum.inl.injEq, and_false, exists_false, false_iff,
        twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inr]
      intro h; simp [Sym2.mem_iff, hlu, hlv] at h
    · simp [twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inr, Sym2.mem_iff, hlu]
  rw [← hmap, Finset.card_map]

private lemma adjSpectralRadius_deleteVertex_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (l : V) [Fintype {x : V // x ≠ l}]
    [DecidableRel (G.deleteVertex l).Adj] :
    (G.deleteVertex l).adjSpectralRadius ≤ G.adjSpectralRadius :=
  SimpleGraph.Hom.adjSpectralRadius_le_of_injective
    (⟨Subtype.val, fun h ↦ h⟩ : G.deleteVertex l →g G) Subtype.val_injective

private lemma pendant_dom_split_card {V : Type*} {D₀ : Finset V} {L : ℕ} {z : Fin L → V}
    (hz_inj : Function.Injective z) {D_out : Finset V} {D_z : Finset (Fin L)}
    (hDout : ∀ v, v ∈ D_out ↔ v ∈ D₀ ∧ v ∉ Set.range z)
    (hDz : ∀ i, i ∈ D_z ↔ z i ∈ D₀) : D_out.card + D_z.card = D₀.card := by
  classical
  have hdisj : Disjoint D_out (D_z.image z) := Finset.disjoint_left.mpr fun _ hv1 hv2 ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2; exact ((hDout _).mp hv1).2 ⟨i, rfl⟩
  have hunion : D_out ∪ D_z.image z = D₀ := by
    ext v; simp only [Finset.mem_union, Finset.mem_image, hDout, hDz]
    refine ⟨by rintro (⟨hv, _⟩ | ⟨_, hv, rfl⟩) <;> exact hv, fun hv ↦ ?_⟩
    by_cases h : v ∈ Set.range z
    · obtain ⟨i, rfl⟩ := h; exact Or.inr ⟨i, hv, rfl⟩
    · exact Or.inl ⟨hv, h⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hz_inj]

private lemma pendant_dom_lb_from_one {V : Type*} {G : SimpleGraph V} {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) {b c : V} {L : ℕ} (P : PendantBranch G b c L)
    {D_z : Finset (Fin L)} (hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀) :
    ∀ i : Fin L, 1 ≤ i.val → i.val < L → ∃ j ∈ D_z, j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 := by
  intro i hi1 _; by_cases hiD : P.z i ∈ D₀
  · exact ⟨i, (hDz i).mpr hiD, by omega, by omega⟩
  · obtain ⟨d, hdD, hadj⟩ := hD₀ (P.z i) hiD
    rcases P.nb i d hadj with ⟨_, _⟩ | ⟨j, _, rfl⟩ <;>
      [omega; exact ⟨j, (hDz j).mpr (Finset.mem_coe.mp hdD), by omega, by omega⟩]

private lemma pendant_dom_lb_from_zero {V : Type*} {G : SimpleGraph V} {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) {b c : V} (hbD : b ∉ D₀) {L : ℕ}
    (P : PendantBranch G b c L) {D_z : Finset (Fin L)} (hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀) :
    ∀ i : Fin L, 0 ≤ i.val → i.val < L → ∃ j ∈ D_z, j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 := by
  intro i _ _; by_cases hiD : P.z i ∈ D₀
  · exact ⟨i, (hDz i).mpr hiD, by omega, by omega⟩
  · obtain ⟨d, hdD, hadj⟩ := hD₀ (P.z i) hiD
    rcases P.nb i d hadj with ⟨_, rfl⟩ | ⟨j, _, rfl⟩
    · exact absurd (Finset.mem_coe.mp hdD) hbD
    · exact ⟨j, (hDz j).mpr (Finset.mem_coe.mp hdD), by omega, by omega⟩

private lemma pendant_dom_lb_shift {V : Type*} {G : SimpleGraph V} {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) {b c : V} (hbD : b ∉ D₀) {L : ℕ}
    (P : PendantBranch G b c L) {D_z : Finset (Fin L)} (hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀)
    (hb_not : b ∉ Set.range P.z) (hno_nb : ¬ ∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d) :
    ∀ i : Fin (L + 1), 0 ≤ i.val → i.val < L + 1 →
      ∃ j ∈ D_z.image (fun t : Fin L ↦ (⟨t.val + 1, by omega⟩ : Fin (L + 1))),
        j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1 := by
  intro i _ _; by_cases hi0 : i.val = 0
  · obtain ⟨d, hdD, hbd⟩ := hD₀ b hbD
    obtain ⟨j, rfl⟩ : d ∈ Set.range P.z :=
      by_contra fun hnot ↦ hno_nb ⟨d, Finset.mem_coe.mp hdD, hnot, hbd⟩
    have hj_lt := j.isLt; rcases P.nb j b hbd.symm with ⟨_, _⟩ | ⟨k, _, hk⟩
    · exact ⟨⟨j.val + 1, by omega⟩, Finset.mem_image_of_mem _ ((hDz j).mpr
        (Finset.mem_coe.mp hdD)), by dsimp; omega, by dsimp; omega⟩
    · exact absurd ⟨k, hk.symm⟩ hb_not
  · let i' : Fin L := ⟨i.val - 1, by omega⟩
    obtain ⟨j, hj, h1, h2⟩ := pendant_dom_lb_from_zero hD₀ hbD P hDz i' (Nat.zero_le _) i'.isLt
    have hj_lt := j.isLt; exact ⟨⟨j.val + 1, by omega⟩, Finset.mem_image_of_mem _ hj,
      by dsimp [i'] at h1 ⊢; omega, by dsimp [i'] at h2 ⊢; omega⟩

/-- Shared coverage helper for vertices outside the deleted tail of a pendant branch `P`. -/
private lemma pendant_outside_dom {V : Type*} {G : SimpleGraph V} {D₀ D_out : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) {b c : V} {L k : ℕ} (hkL : k ≤ L)
    (P : PendantBranch G b c L) (hb_not : b ∉ Set.range P.z)
    (hDout : ∀ v, v ∈ D_out ↔ v ∈ D₀ ∧ v ∉ Set.range P.z)
    {A : Finset (Fin (L - k))}
    (hAdom : ∀ i : Fin (L - k), (i.val = 0 ∧ b ∈ D₀) ∨
      ∃ a ∈ A, a = i ∨ (pathGraph (L - k)).Adj i a)
    (hb_cov : b ∈ D₀ ∨ (∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d) ∨
      ∃ h0 : 0 < L - k, ⟨0, h0⟩ ∈ A)
    {u : V} (hu_lt : ∀ i : Fin L, u = P.z i → i.val < L - k) :
    u ∈ D_out ∨ (∃ a ∈ A, u = P.z ⟨a.val, by omega⟩) ∨
      (∃ d ∈ D_out, G.Adj u d) ∨ (∃ a ∈ A, G.Adj u (P.z ⟨a.val, by omega⟩)) := by
  by_cases hu_rng : u ∈ Set.range P.z
  · obtain ⟨i, rfl⟩ := hu_rng; have hilt : i.val < L - k := hu_lt i rfl
    rcases hAdom ⟨i.val, hilt⟩ with ⟨hi0, hbD⟩ | ⟨a, haA, hai⟩
    · refine Or.inr (Or.inr (Or.inl ⟨b, (hDout b).mpr ⟨hbD, hb_not⟩, ?_⟩))
      rw [(congrArg P.z (Fin.ext hi0)).trans P.zero]; exact P.bc.symm
    · rcases hai with rfl | hadj
      · exact Or.inr (Or.inl ⟨⟨i.val, hilt⟩, haA, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨a, haA, (P.adj i ⟨a.val, by omega⟩).mpr
          (by simpa using pathGraph_adj.mp hadj)⟩))
  · by_cases huD : u ∈ D₀
    · exact Or.inl ((hDout u).mpr ⟨huD, hu_rng⟩)
    · by_cases hub : u = b
      · subst hub; rcases hb_cov with hbD | ⟨d, hdD, hd_not, hbd⟩ | ⟨h0, h0A⟩
        · exact absurd hbD huD
        · exact Or.inr (Or.inr (Or.inl ⟨d, (hDout d).mpr ⟨hdD, hd_not⟩, hbd⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨0, h0⟩, h0A,
            by rw [(congrArg P.z (Fin.ext rfl)).trans P.zero]; exact P.bc⟩))
      · obtain ⟨d, hdD, hud⟩ := hD₀ u huD
        exact Or.inr (Or.inr (Or.inl ⟨d, (hDout d).mpr ⟨Finset.mem_coe.mp hdD, fun ⟨j, hj⟩ ↦ by
          rcases P.nb j u (hj ▸ hud.symm) with ⟨_, h⟩ | ⟨m, _, h⟩ <;>
            [exact hub h; exact hu_rng (h ▸ ⟨m, rfl⟩)]⟩, hud⟩))

/-- Shared obstruction for subdividing branch-internal `s(u, w)` once and deleting a leaf. -/
private lemma absurd_of_subdivide_delete_leaf {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) (hW : ¬ G.IsWGraph) {u w l : V}
    (hint : IsBranchInternalEdge hT u w) (hlu : l ≠ u) (hlw : l ≠ w) (hdeg_l : G.degree l = 1)
    (D : Finset {x : V ⊕ Unit // x ≠ .inl l})
    (hD_dom : ((G.subdivideEdge s(u, w)).deleteVertex (.inl l)).IsDominatingSet (D : Set _))
    (hD_card : D.card ≤ γ) : False := by
  classical
  have hG₁_ρ : (G.subdivideEdge s(u, w)).adjSpectralRadius < G.adjSpectralRadius :=
    hT.connected.adjSpectralRadius_subdivideEdge_lt hW
      (Or.inl (exists_isInternalPath_of_isBranchInternalEdge hint))
  have hl_deg₁ : (G.subdivideEdge s(u, w)).degree (.inl l) = 1 :=
    (degree_subdivideEdge_inl_of_notMem (by simp [Sym2.mem_iff, hlu, hlw])).trans hdeg_l
  have hG₂_card : Fintype.card {x : V ⊕ Unit // x ≠ .inl l} = n := by
    have h1 := card_subtype_ne_add_one (.inl l : V ⊕ Unit)
    simp only [Fintype.card_sum, Fintype.card_unit, hmin.1.2.1] at h1; omega
  exact minimizer_absurd_of_tree_le hmin hγ_hi
    ((hT.subdivideEdge hint.1).isTree_deleteVertex_of_degree_eq_one hl_deg₁) hG₂_card
    ((((G.subdivideEdge s(u, w)).deleteVertex (.inl l)).dominationNumber_le_of_isDominatingSet
      hD_dom).trans hD_card)
    ((adjSpectralRadius_deleteVertex_le (G := G.subdivideEdge s(u, w)) (.inl l)).trans_lt hG₁_ρ)

/-- Shared obstruction for twice-subdividing branch-internal `s(x, y)` and deleting `l₁, l₂`. -/
private lemma absurd_of_twiceSubdivide_delete_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) (hW : ¬ G.IsWGraph) {x y l₁ l₂ : V}
    (hint : IsBranchInternalEdge hT x y) (h12 : l₁ ≠ l₂) (h1x : l₁ ≠ x) (h1y : l₁ ≠ y)
    (h2x : l₂ ≠ x) (h2y : l₂ ≠ y) (hdeg1 : G.degree l₁ = 1)
    (hdeg2 : (G.degree l₂ = 1 ∧ ¬ G.Adj l₁ l₂) ∨ (G.degree l₂ = 2 ∧ G.Adj l₁ l₂))
    (D : Finset {v : {w : (V ⊕ Unit) ⊕ Unit // w ≠ .inl (.inl l₁)} //
      v ≠ ⟨.inl (.inl l₂), fun h ↦ h12 (Sum.inl_injective (Sum.inl_injective h)).symm⟩})
    (hD_dom : (((G.twiceSubdivideEdge x y).deleteVertex (.inl (.inl l₁))).deleteVertex
      ⟨.inl (.inl l₂), fun h ↦ h12 (Sum.inl_injective (Sum.inl_injective h)).symm⟩).IsDominatingSet
      (D : Set _)) (hD_card : D.card ≤ γ) : False := by
  classical
  let l₁' : (V ⊕ Unit) ⊕ Unit := .inl (.inl l₁); let l₂' : (V ⊕ Unit) ⊕ Unit := .inl (.inl l₂)
  have hl12 : l₂' ≠ l₁' := fun h ↦ h12 (Sum.inl_injective (Sum.inl_injective h)).symm
  let l₂'' : {w : (V ⊕ Unit) ⊕ Unit // w ≠ l₁'} := ⟨l₂', hl12⟩
  have hG₁_ρ : (G.twiceSubdivideEdge x y).adjSpectralRadius < G.adjSpectralRadius :=
    hT.connected.adjSpectralRadius_twiceSubdivideEdge_lt hW
      (Or.inl (exists_isInternalPath_of_isBranchInternalEdge hint))
  have hl₁_deg₁ : (G.twiceSubdivideEdge x y).degree l₁' = 1 :=
    (degree_twiceSubdivideEdge_inl_inl_of_notMem h1x h1y).trans hdeg1
  have hl₂''_deg : ((G.twiceSubdivideEdge x y).deleteVertex l₁').degree l₂'' = 1 := by
    rcases hdeg2 with ⟨hd2, hnot⟩ | ⟨hd2, hadj⟩
    · have hnot' : ¬ (G.twiceSubdivideEdge x y).Adj l₁' l₂' := fun h ↦ by
        rw [twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inl] at h
        exact hnot h.1.1
      exact ((G.twiceSubdivideEdge x y).degree_deleteVertex_of_not_adj hl12 hnot').trans
        ((degree_twiceSubdivideEdge_inl_inl_of_notMem h2x h2y).trans hd2)
    · have hadj' : (G.twiceSubdivideEdge x y).Adj l₁' l₂' := by
        rw [twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inl]
        refine ⟨⟨hadj, fun heq ↦ ?_⟩, by simp⟩
        have : l₁ ∈ s(x, y) := heq ▸ Sym2.mem_mk_left l₁ l₂; simp [Sym2.mem_iff, h1x, h1y] at this
      rw [degree_deleteVertex_of_adj (G.twiceSubdivideEdge x y) hadj',
        degree_twiceSubdivideEdge_inl_inl_of_notMem h2x h2y, hd2]
  have hG₂_card : Fintype.card {v : {w : (V ⊕ Unit) ⊕ Unit // w ≠ l₁'} // v ≠ l₂''} = n := by
    have h1 := card_subtype_ne_add_one l₁'; have h2 := card_subtype_ne_add_one l₂''
    simp only [Fintype.card_sum, Fintype.card_unit, hmin.1.2.1] at h1 h2; omega
  exact minimizer_absurd_of_tree_le hmin hγ_hi
    (((hT.twiceSubdivideEdge hint.1).isTree_deleteVertex_of_degree_eq_one
      hl₁_deg₁).isTree_deleteVertex_of_degree_eq_one hl₂''_deg) hG₂_card
    (((((G.twiceSubdivideEdge x y).deleteVertex l₁').deleteVertex
      l₂'').dominationNumber_le_of_isDominatingSet hD_dom).trans hD_card)
    (((adjSpectralRadius_deleteVertex_le
        (G := (G.twiceSubdivideEdge x y).deleteVertex l₁') l₂'').trans
      (adjSpectralRadius_deleteVertex_le (G := G.twiceSubdivideEdge x y) l₁')).trans_lt hG₁_ρ)

/-- **Lemma C (Part 1)**: No two adjacent vertices of `D₀` can form a branch-internal edge. -/
private lemma not_isBranchInternalEdge_of_adj_mem_D₀ {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hmin : IsDominationSpectralMinimizer G n γ) (hγ_hi : γ ≤ (n + 2) / 3) (hn3 : 3 ≤ n)
    (hT : G.IsTree) (hW : ¬ G.IsWGraph) {D₀ : Finset V} (hD₀ : G.IsDominatingSet (D₀ : Set V))
    (hD₀_card : D₀.card = γ) (hnoLeaf : ∀ l : V, G.degree l = 1 → l ∉ D₀)
    {u v : V} (hu : u ∈ D₀) (hv : v ∈ D₀) (hint : IsBranchInternalEdge hT u v) : False := by
  classical
  obtain ⟨ℓ₁, ℓ₂, h12, hdeg1, hdeg2, hnot_adj⟩ :=
    exists_two_nonadj_leaves hT (hmin.1.2.1.symm ▸ hn3)
  have h1_notD : ℓ₁ ∉ D₀ := hnoLeaf ℓ₁ hdeg1; have h2_notD : ℓ₂ ∉ D₀ := hnoLeaf ℓ₂ hdeg2
  let l₁' : (V ⊕ Unit) ⊕ Unit := .inl (.inl ℓ₁); let V₁ := {z : (V ⊕ Unit) ⊕ Unit // z ≠ l₁'}
  let l₂'' : V₁ := ⟨.inl (.inl ℓ₂), fun h ↦ h12 (Sum.inl_injective (Sum.inl_injective h)).symm⟩
  let lift : V → {w : V₁ // w ≠ l₂''} := fun d ↦
    if hd1 : d = ℓ₁ then ⟨⟨.inr (), by simp [l₁']⟩, fun h ↦ by cases congrArg Subtype.val h⟩
    else if hd2 : d = ℓ₂ then ⟨⟨.inr (), by simp [l₁']⟩, fun h ↦ by cases congrArg Subtype.val h⟩
    else ⟨⟨.inl (.inl d), fun h ↦ hd1 (Sum.inl_injective (Sum.inl_injective h))⟩,
      fun h ↦ hd2 (Sum.inl_injective (Sum.inl_injective (congrArg Subtype.val h)))⟩
  have hlift_eq : ∀ d ∈ D₀, (lift d).1.1 = .inl (.inl d) := fun d hd ↦ by
    simp [lift, show d ≠ ℓ₁ from fun h ↦ h1_notD (h ▸ hd),
      show d ≠ ℓ₂ from fun h ↦ h2_notD (h ▸ hd)]
  have hmem : ∀ d ∈ D₀, lift d ∈ ((D₀.image lift : Finset _) : Set _) := fun d hd ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd)
  refine absurd_of_twiceSubdivide_delete_two hmin hγ_hi hT hW hint h12
    (fun h ↦ h1_notD (h ▸ hu)) (fun h ↦ h1_notD (h ▸ hv))
    (fun h ↦ h2_notD (h ▸ hu)) (fun h ↦ h2_notD (h ▸ hv)) hdeg1 (Or.inl ⟨hdeg2, hnot_adj⟩)
    (D₀.image lift) (fun x hx ↦ by
      rcases hx1 : x.1.1 with (y | ⟨⟩) | ⟨⟩
      · by_cases hyD : y ∈ D₀
        · exact absurd ((Subtype.ext (Subtype.ext ((hlift_eq y hyD).trans hx1.symm).symm)) ▸
            hmem y hyD) hx
        · obtain ⟨d, hdD, hyd⟩ := hD₀ y hyD; have hdD₀ := Finset.mem_coe.mp hdD
          refine ⟨lift d, hmem d hdD₀, show (G.twiceSubdivideEdge u v).Adj x.1.1 (lift d).1.1 by
            rw [hx1, hlift_eq d hdD₀, twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl,
              subdivideEdge_adj_inl_inl]
            exact ⟨⟨hyd, fun heq ↦ by rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left y d) with
              rfl | rfl <;> [exact hyD hu; exact hyD hv]⟩, by simp⟩⟩
      · refine ⟨lift v, hmem v hv, show (G.twiceSubdivideEdge u v).Adj x.1.1 (lift v).1.1 by
          rw [hx1, hlift_eq v hv, twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl,
            subdivideEdge_adj_inr_inl]
          exact ⟨by simp, fun heq ↦ by
            have : (.inl v : V ⊕ Unit) ∈ s(.inl u, .inr ()) := heq ▸ Sym2.mem_mk_right _ _
            simp [Sym2.mem_iff, hint.1.ne'] at this⟩⟩
      · exact ⟨lift u, hmem u hu, show (G.twiceSubdivideEdge u v).Adj x.1.1 (lift u).1.1 by
          rw [hx1, hlift_eq u hu, twiceSubdivideEdge_adj, subdivideEdge_adj_inr_inl]; simp⟩)
    (Finset.card_image_le.trans_eq hD₀_card)

/-- **Lemma C (Part 2)**: If `u, v ∈ D₀` (`u ≠ v`) share neighbor `w`, `s(u, w)` isn't internal. -/
private lemma not_isBranchInternalEdge_of_dist_two_mem_D₀ {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hmin : IsDominationSpectralMinimizer G n γ) (hγ_hi : γ ≤ (n + 2) / 3) (hn3 : 3 ≤ n)
    (hT : G.IsTree) (hW : ¬ G.IsWGraph) {D₀ : Finset V} (hD₀ : G.IsDominatingSet (D₀ : Set V))
    (hD₀_card : D₀.card = γ) (hnoLeaf : ∀ l : V, G.degree l = 1 → l ∉ D₀)
    {u v w : V} (hu : u ∈ D₀) (hv : v ∈ D₀) (huv : u ≠ v) (huw : G.Adj u w) (hwv : G.Adj w v)
    (hint : IsBranchInternalEdge hT u w) : False := by
  classical
  obtain ⟨ℓ, _, _, hdeg_l, _, _⟩ := exists_two_nonadj_leaves hT (hmin.1.2.1.symm ▸ hn3)
  have hl_notD : ℓ ∉ D₀ := hnoLeaf ℓ hdeg_l; have hlu : ℓ ≠ u := fun h ↦ hl_notD (h ▸ hu)
  have hlw : ℓ ≠ w := fun h ↦
    huv ((degree_eq_one_iff_existsUnique_adj.mp (h ▸ hdeg_l)).unique huw.symm hwv)
  let lift : V → {x : V ⊕ Unit // x ≠ .inl ℓ} := fun d ↦
    if hd : d = ℓ then ⟨.inr (), by simp⟩ else ⟨.inl d, fun h ↦ hd (Sum.inl_injective h)⟩
  have hlift_eq : ∀ d ∈ D₀, (lift d).1 = .inl d := fun d hd ↦ by
    simp [lift, show d ≠ ℓ from fun h ↦ hl_notD (h ▸ hd)]
  have hmem : ∀ d ∈ D₀, lift d ∈ ((D₀.image lift : Finset _) : Set _) := fun d hd ↦
    Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hd)
  refine absurd_of_subdivide_delete_leaf hmin hγ_hi hT hW hint hlu hlw hdeg_l (D₀.image lift)
    (fun x hx ↦ by
      rcases hx1 : x.1 with y | ⟨⟩
      · by_cases hyD : y ∈ D₀
        · exact absurd ((Subtype.ext ((hlift_eq y hyD).trans hx1.symm).symm) ▸ hmem y hyD) hx
        · by_cases hyw : y = w
          · refine ⟨lift v, hmem v hv, show (G.subdivideEdge s(u, w)).Adj x.1 (lift v).1 by
              rw [hx1, hyw, hlift_eq v hv, subdivideEdge_adj_inl_inl]; refine ⟨hwv, fun heq ↦ ?_⟩
              have : v ∈ s(u, w) := heq ▸ Sym2.mem_mk_right w v
              simp [Sym2.mem_iff, huv.symm, hwv.ne'] at this⟩
          · obtain ⟨d, hdD, hyd⟩ := hD₀ y hyD; have hdD₀ := Finset.mem_coe.mp hdD
            refine ⟨lift d, hmem d hdD₀, show (G.subdivideEdge s(u, w)).Adj x.1 (lift d).1 by
              rw [hx1, hlift_eq d hdD₀, subdivideEdge_adj_inl_inl]; refine ⟨hyd, fun heq ↦ ?_⟩
              rcases Sym2.mem_iff.mp (heq ▸ Sym2.mem_mk_left y d) with rfl | rfl <;>
                [exact hyD hu; exact hyw rfl]⟩
      · exact ⟨lift u, hmem u hu, show (G.subdivideEdge s(u, w)).Adj x.1 (lift u).1 by
          rw [hx1, hlift_eq u hu, subdivideEdge_adj_inr_inl]; simp⟩)
    (Finset.card_image_le.trans_eq hD₀_card)

/-- **Lemma D**: If `b ∈ D₀` is a branching vertex with pendant branches `P₁` (`L₁`) and `P₂`
(`L₂`), `1 ≤ L₁ ≤ L₂` and `2 ≤ L₂`, then `L₁ = 1` and `L₂ % 3 = 1`. -/
private lemma two_pendant_at_mem_D₀ {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) (hD₀_card : D₀.card = γ)
    {b c₁ c₂ : V} (hbD : b ∈ D₀) (hdeg_b : 3 ≤ G.degree b) (hc12 : c₁ ≠ c₂)
    {L₁ L₂ : ℕ} (hL₂ : 2 ≤ L₂) (h12 : L₁ ≤ L₂)
    (P₁ : PendantBranch G b c₁ L₁) (P₂ : PendantBranch G b c₂ L₂)
    (hP₁_rng : Set.range P₁.z = hT.splitSide c₁ b)
    (hP₂_rng : Set.range P₂.z = hT.splitSide c₂ b) : L₁ = 1 ∧ L₂ % 3 = 1 := by
  classical
  have hcard : Fintype.card V = n := hmin.1.2.1; have hL₁ : 1 ≤ L₁ := P₁.hL
  let S : Set V := {x : V | x ∉ hT.splitSide c₁ b ∧ x ∉ hT.splitSide c₂ b}
  obtain ⟨hbS, hH, _, ⟨ψ⟩⟩ := iso_attachTwoPaths_of_two_pendant hT P₁.bc P₂.bc hc12 hL₁
    P₂.hL P₁.inj hP₁_rng P₁.zero P₁.adj P₁.nb P₂.inj hP₂_rng P₂.zero P₂.adj P₂.nb hdeg_b
  let H := G.induce S; let b₀ : S := ⟨b, hbS⟩
  let D_H : Finset S := Finset.univ.filter fun x : S ↦ x.1 ∈ D₀
  let D₁ : Finset (Fin L₁) := Finset.univ.filter fun i ↦ P₁.z i ∈ D₀
  let D₂ : Finset (Fin L₂) := Finset.univ.filter fun j ↦ P₂.z j ∈ D₀
  have hdisj12 : Disjoint (hT.splitSide c₁ b) (hT.splitSide c₂ b) :=
    hT.disjoint_sector_of_isChild_ne ⟨P₁.bc, hT.isAncestor_root b c₁⟩
      ⟨P₂.bc, hT.isAncestor_root b c₂⟩ hc12
  have hcard_sum : D_H.card + D₁.card + D₂.card = γ := by
    have hpart : D₀ = D_H.image Subtype.val ∪ (D₁.image P₁.z ∪ D₂.image P₂.z) := by
      ext v; simp only [Finset.mem_union, Finset.mem_image, D_H, D₁, D₂, Finset.mem_filter,
        Finset.mem_univ, true_and, Subtype.exists, exists_and_right, exists_eq_right]
      refine ⟨fun hv ↦ ?_, by rintro (⟨_, hv⟩ | ⟨_, hv, rfl⟩ | ⟨_, hv, rfl⟩) <;> exact hv⟩
      by_cases h1 : v ∈ hT.splitSide c₁ b
      · obtain ⟨i, rfl⟩ := hP₁_rng.ge h1; exact Or.inr (Or.inl ⟨i, hv, rfl⟩)
      · by_cases h2 : v ∈ hT.splitSide c₂ b
        · obtain ⟨j, rfl⟩ := hP₂_rng.ge h2; exact Or.inr (Or.inr ⟨j, hv, rfl⟩)
        · exact Or.inl ⟨⟨h1, h2⟩, hv⟩
    have hd1 : Disjoint (D₁.image P₁.z) (D₂.image P₂.z) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
      let ⟨i, _, hi⟩ := Finset.mem_image.mp h1; let ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      Set.disjoint_left.mp hdisj12 (hi ▸ hP₁_rng.le ⟨i, rfl⟩) (hj ▸ hP₂_rng.le ⟨j, rfl⟩)
    have hdH : Disjoint (D_H.image Subtype.val) (D₁.image P₁.z ∪ D₂.image P₂.z) :=
      Finset.disjoint_left.mpr fun _ hvH hv12 ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hvH
        rcases Finset.mem_union.mp hv12 with hv' | hv'
        · obtain ⟨i, _, h⟩ := Finset.mem_image.mp hv'; exact x.2.1 (h ▸ hP₁_rng.le ⟨i, rfl⟩)
        · obtain ⟨i, _, h⟩ := Finset.mem_image.mp hv'; exact x.2.2 (h ▸ hP₂_rng.le ⟨i, rfl⟩)
    rw [← hD₀_card, hpart, Finset.card_union_of_disjoint hdH, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ P₁.inj, Finset.card_image_of_injective _ P₂.inj]; omega
  have hD₁_lb : L₁ - 1 ≤ 3 * D₁.card :=
    card_path_dom_ge hL₁ le_rfl (pendant_dom_lb_from_one hD₀ P₁ (by simp [D₁]))
  have hD₂_lb : L₂ - 1 ≤ 3 * D₂.card :=
    card_path_dom_ge P₂.hL le_rfl (pendant_dom_lb_from_one hD₀ P₂ (by simp [D₂]))
  have hmove_absurd : ∀ k : ℕ, 1 ≤ k → k ≤ L₁ → L₁ - k ≤ 1 →
      (L₂ + k - 1 + 2) / 3 ≤ D₁.card + D₂.card → False := fun k hk hkL₁ hsk hdom_le ↦ by
    let G₁ := H.attachTwoPaths b₀ (L₁ - k) (L₂ + k)
    have hG₁_card : Fintype.card (S ⊕ Fin (L₁ - k) ⊕ Fin (L₂ + k)) = n := by
      have h1 := Fintype.card_congr ψ.toEquiv
      simp only [Fintype.card_sum, Fintype.card_fin, hcard, S] at h1 ⊢; omega
    have hG₁_ρ : G₁.adjSpectralRadius < G.adjSpectralRadius := by
      rw [ψ.adjSpectralRadius_eq]
      exact adjSpectralRadius_attachTwoPaths_sub_add_lt hH.connected b₀ k hk hkL₁ h12
    obtain ⟨A, hAcard, _, hAdom⟩ :=
      exists_fin_interval_dominating (m := L₂ + k) (a := 1) (b := L₂ + k) (by omega) le_rfl
    let D' : Finset (S ⊕ Fin (L₁ - k) ⊕ Fin (L₂ + k)) :=
      D_H.image Sum.inl ∪ A.image (Sum.inr ∘ Sum.inr)
    have hmemH : ∀ s : S, s.1 ∈ D₀ → Sum.inl s ∈ (D' : Set (S ⊕ Fin (L₁ - k) ⊕ Fin (L₂ + k))) :=
      fun s hs ↦ Finset.mem_coe.mpr (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩))
    have hb₀D' := hmemH b₀ hbD
    have hD'_dom : G₁.IsDominatingSet (D' : Set _) := fun x hx ↦ by
      rcases x with s | (i | j)
      · have hsD : s.1 ∉ D₀ := fun h ↦ hx (hmemH s h)
        obtain ⟨d, hdD, hsd⟩ := hD₀ s.1 hsD
        have hdS_side : ∀ {c' L'} (P' : PendantBranch G b c' L'),
            Set.range P'.z = hT.splitSide c' b → s.1 ∉ hT.splitSide c' b →
            d ∉ hT.splitSide c' b := fun P' hPr hs' hd' ↦ by
          obtain ⟨i, rfl⟩ := hPr.ge hd'
          rcases P'.nb i s.1 hsd.symm with ⟨_, h⟩ | ⟨j, _, h⟩ <;>
            [exact hsD (h ▸ hbD); exact hs' (h ▸ hPr.le ⟨j, rfl⟩)]
        have hdS : d ∈ S := ⟨hdS_side P₁ hP₁_rng s.2.1, hdS_side P₂ hP₂_rng s.2.2⟩
        exact ⟨.inl ⟨d, hdS⟩, hmemH ⟨d, hdS⟩ (Finset.mem_coe.mp hdD),
          by rwa [attachTwoPaths_adj]⟩
      · have hi_lt := i.isLt
        exact ⟨.inl b₀, hb₀D', by rw [attachTwoPaths_adj]; exact ⟨rfl, by omega⟩⟩
      · by_cases hj0 : j.val = 0
        · exact ⟨.inl b₀, hb₀D', by rw [attachTwoPaths_adj]; exact ⟨rfl, hj0⟩⟩
        · obtain ⟨a, haA, haj⟩ := hAdom j (by omega) j.isLt
          have haD' : Sum.inr (Sum.inr a) ∈ (D' : Set (S ⊕ Fin (L₁ - k) ⊕ Fin (L₂ + k))) :=
            Finset.mem_coe.mpr
              (Finset.mem_union_right _ (Finset.mem_image_of_mem (Sum.inr ∘ Sum.inr) haA))
          rcases haj with rfl | hadj
          · exact absurd haD' hx
          · exact ⟨.inr (.inr a), haD', by rw [attachTwoPaths_adj]; exact hadj⟩
    have hD'_le : D'.card ≤ D_H.card + A.card := (Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    exact minimizer_absurd_of_tree_le hmin hγ_hi (hH.attachTwoPaths b₀ (L₁ - k) (L₂ + k))
      hG₁_card ((G₁.dominationNumber_le_of_isDominatingSet hD'_dom).trans (by omega)) hG₁_ρ
  have hL₁_eq : L₁ = 1 := by
    by_contra hne; exact hmove_absurd (L₁ - 1) (by omega) (by omega) (by omega) (by omega)
  refine ⟨hL₁_eq, ?_⟩; by_contra hmod; exact hmove_absurd 1 le_rfl hL₁ (by omega) (by omega)

private lemma pendant_last_deg_one {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {b c : V} {L : ℕ} (hL2 : 2 ≤ L) (P : PendantBranch G b c L) :
    G.degree (P.z ⟨L - 1, by omega⟩) = 1 := by
  rw [degree_eq_one_iff_existsUnique_adj]
  refine ⟨P.z ⟨L - 2, by omega⟩, (P.adj _ _).mpr (Or.inr (by dsimp; omega)), fun v hv ↦ ?_⟩
  rcases P.nb ⟨L - 1, by omega⟩ v hv with ⟨h0, _⟩ | ⟨j, hj, rfl⟩
  · dsimp at h0; omega
  · congr 1; exact Fin.ext (by dsimp at hj ⊢; omega)

/-- Surgery E1: subdividing branch-internal `s(x, y)` once and deleting `P.z (L - 1)`. -/
private lemma subdivide_delete_last_absurd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) (hW : ¬ G.IsWGraph) {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) (hD₀_card : D₀.card = γ) {x y : V}
    (hint : IsBranchInternalEdge hT x y) {b c : V} {L : ℕ} (hL2 : 2 ≤ L)
    (P : PendantBranch G b c L) (hxy_not : x ∉ Set.range P.z ∧ y ∉ Set.range P.z)
    (hb_not : b ∉ Set.range P.z) {D_z : Finset (Fin L)} (hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀)
    (A : Finset (Fin (L - 1))) (hAcard : A.card + 1 ≤ D_z.card)
    (hAdom : ∀ i : Fin (L - 1), (i.val = 0 ∧ b ∈ D₀) ∨
      ∃ a ∈ A, a = i ∨ (pathGraph (L - 1)).Adj i a)
    (hb_cov : b ∈ D₀ ∨ (∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d) ∨
      ∃ h0 : 0 < L - 1, ⟨0, h0⟩ ∈ A) : False := by
  classical
  let D_out : Finset V := D₀.filter fun v ↦ v ∉ Set.range P.z
  have hDout : ∀ v, v ∈ D_out ↔ v ∈ D₀ ∧ v ∉ Set.range P.z := by simp [D_out]
  have hsplit := pendant_dom_split_card P.inj hDout hDz; let l₁ : V := P.z ⟨L - 1, by omega⟩
  let liftOut : V → {v : V ⊕ Unit // v ≠ .inl l₁} := fun v ↦
    if hv : v = l₁ then ⟨.inr (), by simp⟩ else ⟨.inl v, fun h ↦ hv (Sum.inl_injective h)⟩
  let liftA : Fin (L - 1) → {v : V ⊕ Unit // v ≠ .inl l₁} := fun i ↦
    ⟨.inl (P.z ⟨i.val, by omega⟩), fun h ↦ by
      have := congrArg Fin.val (P.inj (Sum.inl_injective h)); dsimp at this; omega⟩
  let tip : {v : V ⊕ Unit // v ≠ .inl l₁} := ⟨.inr (), by simp⟩
  let D' : Finset {v : V ⊕ Unit // v ≠ .inl l₁} :=
    insert tip (D_out.image liftOut ∪ A.image liftA)
  have hliftOut_eq : ∀ v ∈ D_out, (liftOut v).1 = .inl v := fun v hv ↦ by
    simp [liftOut, show v ≠ l₁ from fun h ↦ ((hDout v).mp hv).2 ⟨⟨L - 1, by omega⟩, h.symm⟩]
  have hadj_inl : ∀ {u w : V}, u ≠ x → u ≠ y → G.Adj u w →
      (G.subdivideEdge s(x, y)).Adj (.inl u) (.inl w) := fun {u w} hux huy huw ↦
    (subdivideEdge_adj_inl_inl G s(x, y) u w).mpr ⟨huw, fun heq ↦ by
      have : u ∈ s(x, y) := heq ▸ Sym2.mem_mk_left u w; simp [Sym2.mem_iff, hux, huy] at this⟩
  have hD'_le : D'.card ≤ D_out.card + A.card + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) 1)
  refine absurd_of_subdivide_delete_leaf hmin hγ_hi hT hW hint
    (fun h ↦ hxy_not.1 ⟨⟨L - 1, by omega⟩, h⟩) (fun h ↦ hxy_not.2 ⟨⟨L - 1, by omega⟩, h⟩)
    (pendant_last_deg_one hL2 P) D' (fun v hv ↦ ?_) (by omega)
  have hmem_out : ∀ d ∈ D_out, liftOut d ∈ (D' : Set _) := fun d hd ↦ Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
  have hmem_A : ∀ a ∈ A, liftA a ∈ (D' : Set _) := fun a ha ↦ Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)))
  rcases hv1 : v.1 with u | ⟨⟩
  · by_cases hux : u = x ∨ u = y
    · exact ⟨tip, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
        show (G.subdivideEdge s(x, y)).Adj v.1 (.inr ()) by
          rw [hv1, subdivideEdge_adj_inl_inr]; rcases hux with rfl | rfl <;> simp⟩
    · push Not at hux
      have hu_lt : ∀ i : Fin L, u = P.z i → i.val < L - 1 := fun i hi ↦ by
        have : i.val ≠ L - 1 := fun h ↦ v.2 (hv1.trans
          (congrArg Sum.inl (hi.trans (congrArg P.z (Fin.ext h)))))
        omega
      rcases pendant_outside_dom hD₀ (by omega) P hb_not hDout hAdom hb_cov hu_lt with
        huOut | ⟨a, haA, rfl⟩ | ⟨d, hdOut, hud⟩ | ⟨a, haA, hua⟩
      · exact absurd ((Subtype.ext (hv1.trans (hliftOut_eq u huOut).symm)) ▸
          hmem_out u huOut) hv
      · exact absurd ((show v = liftA a from Subtype.ext hv1) ▸ hmem_A a haA) hv
      · exact ⟨liftOut d, hmem_out d hdOut, show (G.subdivideEdge s(x, y)).Adj v.1 (liftOut d).1
          by rw [hv1, hliftOut_eq d hdOut]; exact hadj_inl hux.1 hux.2 hud⟩
      · exact ⟨liftA a, hmem_A a haA, show (G.subdivideEdge s(x, y)).Adj v.1 (liftA a).1 by
          rw [hv1]; exact hadj_inl hux.1 hux.2 hua⟩
  · exact absurd ((show v = tip from Subtype.ext hv1) ▸
      Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) hv

/-- Surgery E2: twice-subdividing branch-internal `s(x, y)` and deleting `P.z (L-1), P.z (L-2)`. -/
private lemma twiceSubdivide_delete_two_absurd {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) (hW : ¬ G.IsWGraph) {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) (hD₀_card : D₀.card = γ) {x y : V}
    (hint : IsBranchInternalEdge hT x y) {b c : V} {L : ℕ} (hL2 : 2 ≤ L)
    (P : PendantBranch G b c L) (hxy_not : x ∉ Set.range P.z ∧ y ∉ Set.range P.z)
    (hb_not : b ∉ Set.range P.z) {D_z : Finset (Fin L)} (hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀)
    (A : Finset (Fin (L - 2))) (hAcard : A.card + 1 ≤ D_z.card)
    (hAdom : ∀ i : Fin (L - 2), (i.val = 0 ∧ b ∈ D₀) ∨
      ∃ a ∈ A, a = i ∨ (pathGraph (L - 2)).Adj i a)
    (hb_cov : b ∈ D₀ ∨ (∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d) ∨
      ∃ h0 : 0 < L - 2, ⟨0, h0⟩ ∈ A) : False := by
  classical
  have hxy : G.Adj x y := hint.1
  let D_out : Finset V := D₀.filter fun v ↦ v ∉ Set.range P.z
  have hDout : ∀ v, v ∈ D_out ↔ v ∈ D₀ ∧ v ∉ Set.range P.z := by simp [D_out]
  have hsplit := pendant_dom_split_card P.inj hDout hDz
  let l₁ : V := P.z ⟨L - 1, by omega⟩; let l₂ : V := P.z ⟨L - 2, by omega⟩
  have hl12_adj : G.Adj l₁ l₂ := (P.adj _ _).mpr (Or.inr (by dsimp [l₁, l₂]; omega))
  have hl₂_deg_G : G.degree l₂ = 2 := by
    let prev : V := if h2 : L = 2 then b else P.z ⟨L - 3, by omega⟩
    have hprev_adj : G.Adj l₂ prev := by
      dsimp only [prev]; split_ifs with h2
      · have hl₂c : l₂ = c := (congrArg P.z (Fin.ext (by dsimp [l₂]; omega))).trans P.zero
        rw [hl₂c]; exact P.bc.symm
      · exact (P.adj _ _).mpr (Or.inr (by dsimp [l₂]; omega))
    have hprev_ne : prev ≠ l₁ := by
      dsimp only [prev]; split_ifs with h2
      · exact fun h ↦ hb_not ⟨_, h.symm⟩
      · exact fun h ↦ by have := congrArg Fin.val (P.inj h); dsimp [l₁] at this; omega
    have hsub : G.neighborFinset l₂ = {prev, l₁} := by
      ext v; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hv ↦ ?_, by rintro (rfl | rfl) <;> [exact hprev_adj; exact hl12_adj.symm]⟩
      rcases P.nb ⟨L - 2, by omega⟩ v hv with ⟨h0, rfl⟩ | ⟨j, hj, rfl⟩
      · exact Or.inl (by simp [prev, show L = 2 by dsimp at h0; omega])
      · rcases hj with h1 | h2
        · exact Or.inr (congrArg P.z (Fin.ext (by dsimp [l₁] at h1 ⊢; omega)))
        · exact Or.inl (by
            dsimp only [prev]; split_ifs with hL
            · dsimp at h2; omega
            · exact congrArg P.z (Fin.ext (by dsimp at h2 ⊢; omega)))
    rw [← G.card_neighborFinset_eq_degree, hsub, Finset.card_pair hprev_ne]
  let l₁' : (V ⊕ Unit) ⊕ Unit := .inl (.inl l₁); let V₁ := {w : (V ⊕ Unit) ⊕ Unit // w ≠ l₁'}
  let l₂'' : V₁ :=
    ⟨.inl (.inl l₂), fun h ↦ hl12_adj.ne (Sum.inl_injective (Sum.inl_injective h)).symm⟩
  let V₂ := {v : V₁ // v ≠ l₂''}; let G₁ := G.twiceSubdivideEdge x y
  let w₁ : V₂ := ⟨⟨.inr (), by simp [l₁']⟩, fun h ↦ by cases congrArg Subtype.val h⟩
  let w₂ : V₂ := ⟨⟨.inl (.inr ()), by simp [l₁']⟩,
    fun h ↦ by have := congrArg Subtype.val h; simp [l₂''] at this⟩
  let w_new : V₂ := if x ∈ D₀ then w₂ else if y ∈ D₀ then w₁ else if y = b then w₂ else w₁
  let liftOut : V → V₂ := fun v ↦
    if hv1 : v = l₁ then w₁ else if hv2 : v = l₂ then w₁
    else ⟨⟨.inl (.inl v), fun h ↦ hv1 (Sum.inl_injective (Sum.inl_injective h))⟩,
      fun h ↦ hv2 (Sum.inl_injective (Sum.inl_injective (congrArg Subtype.val h)))⟩
  let liftA : Fin (L - 2) → V₂ := fun i ↦
    ⟨⟨.inl (.inl (P.z ⟨i.val, by omega⟩)), fun h ↦ by
      have := congrArg Fin.val (P.inj (Sum.inl_injective (Sum.inl_injective h)))
      dsimp at this; omega⟩, fun h ↦ by
      have := congrArg Fin.val (P.inj (Sum.inl_injective (Sum.inl_injective
        (congrArg Subtype.val h)))); dsimp at this; omega⟩
  let D' : Finset V₂ := insert w_new (D_out.image liftOut ∪ A.image liftA)
  have hliftOut_eq : ∀ v ∈ D_out, (liftOut v).1.1 = .inl (.inl v) := fun v hv ↦ by
    simp [liftOut, show v ≠ l₁ from fun h ↦ ((hDout v).mp hv).2 ⟨⟨L - 1, by omega⟩, h.symm⟩,
      show v ≠ l₂ from fun h ↦ ((hDout v).mp hv).2 ⟨⟨L - 2, by omega⟩, h.symm⟩]
  have hadj_inl2 : ∀ {u w : V}, s(u, w) ≠ s(x, y) → G.Adj u w →
      G₁.Adj (.inl (.inl u)) (.inl (.inl w)) := fun hne huw ↦ by
    rw [twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inl]
    exact ⟨⟨huw, hne⟩, by simp⟩
  have hw12 : G₁.Adj w₁.1.1 w₂.1.1 := by
    change G₁.Adj (.inr ()) (.inl (.inr ()))
    rw [twiceSubdivideEdge_adj, subdivideEdge_adj_inr_inl]; simp
  have hxw₁ : G₁.Adj (.inl (.inl x)) w₁.1.1 := by
    change G₁.Adj (.inl (.inl x)) (.inr ())
    rw [twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inr]; simp
  have hyw₂ : G₁.Adj (.inl (.inl y)) w₂.1.1 := by
    change G₁.Adj (.inl (.inl y)) (.inl (.inr ()))
    rw [twiceSubdivideEdge_adj, subdivideEdge_adj_inl_inl, subdivideEdge_adj_inl_inr]
    exact ⟨by simp, fun heq ↦ by
      have : (.inl y : V ⊕ Unit) ∈ s(.inl x, .inr ()) := heq ▸ Sym2.mem_mk_left _ _
      simp [Sym2.mem_iff, hxy.ne'] at this⟩
  have hD'_le : D'.card ≤ D_out.card + A.card + 1 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
      (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) 1)
  refine absurd_of_twiceSubdivide_delete_two hmin hγ_hi hT hW hint hl12_adj.ne
    (fun h ↦ hxy_not.1 ⟨⟨L - 1, by omega⟩, h⟩) (fun h ↦ hxy_not.2 ⟨⟨L - 1, by omega⟩, h⟩)
    (fun h ↦ hxy_not.1 ⟨⟨L - 2, by omega⟩, h⟩) (fun h ↦ hxy_not.2 ⟨⟨L - 2, by omega⟩, h⟩)
    (pendant_last_deg_one hL2 P) (Or.inr ⟨hl₂_deg_G, hl12_adj⟩) D' (fun v hv ↦ ?_) (by omega)
  have hmem_wn : w_new ∈ (D' : Set V₂) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hmem_out : ∀ d ∈ D_out, liftOut d ∈ (D' : Set V₂) := fun d hd ↦ Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd)))
  have hmem_A : ∀ a ∈ A, liftA a ∈ (D' : Set V₂) := fun a ha ↦ Finset.mem_coe.mpr
    (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)))
  have hwn_or : w_new = w₁ ∨ w_new = w₂ := by dsimp only [w_new]; split_ifs <;> simp
  have hnot_xy : ∀ {u₀ o : V}, (u₀ = x ∧ o = y ∨ u₀ = y ∧ o = x) → u₀ ∉ D₀ → o ∉ D₀ → u₀ ≠ b →
      v.1.1 = .inl (.inl u₀) → ∃ d ∈ (D' : Set V₂), G₁.Adj v.1.1 d.1.1 := by
    intro u₀ o hpair huD hoD hub hvu
    obtain ⟨d, hdD, hud⟩ := hD₀ u₀ huD
    have hdO := (hDout d).mpr ⟨Finset.mem_coe.mp hdD, fun ⟨j, hj⟩ ↦ by
      rcases P.nb j u₀ (hj ▸ hud.symm) with ⟨_, h⟩ | ⟨k, _, h⟩
      · exact hub h
      · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          [exact hxy_not.1 (h ▸ ⟨k, rfl⟩); exact hxy_not.2 (h ▸ ⟨k, rfl⟩)]⟩
    have hdo : d ≠ o := fun h ↦ hoD (h ▸ Finset.mem_coe.mp hdD)
    refine ⟨liftOut d, hmem_out d hdO, show G₁.Adj v.1.1 (liftOut d).1.1 by
      rw [hvu, hliftOut_eq d hdO]; refine hadj_inl2 (fun heq ↦ ?_) hud
      have : d ∈ s(x, y) := heq ▸ Sym2.mem_mk_right u₀ d
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Sym2.mem_iff, hud.ne', hdo] at this⟩
  have hmem_v : ∀ {u}, u ∈ D_out → v.1.1 = .inl (.inl u) → False := fun {u} huO hvu ↦
    hv (Subtype.ext (Subtype.ext (hvu.trans (hliftOut_eq u huO).symm)) ▸ hmem_out u huO)
  rcases hv1 : v.1.1 with (u | ⟨⟩) | ⟨⟩
  · by_cases hux : u = x
    · subst hux; by_cases hxD : u ∈ D₀
      · exact (hmem_v ((hDout u).mpr ⟨hxD, hxy_not.1⟩) hv1).elim
      · by_cases hyb : y ∈ D₀ ∨ y ≠ b
        · have hw : w_new = w₁ := by rcases hyb with h | h <;> simp [w_new, hxD, h]
          exact ⟨w_new, hmem_wn, show G₁.Adj v.1.1 w_new.1.1 by rw [hv1, hw]; exact hxw₁⟩
        · push Not at hyb
          exact hnot_xy (Or.inl ⟨rfl, rfl⟩) hxD hyb.1 (by rw [← hyb.2]; exact hxy.ne) hv1
    · by_cases huy : u = y
      · subst huy; by_cases hyD : u ∈ D₀
        · exact (hmem_v ((hDout u).mpr ⟨hyD, hxy_not.2⟩) hv1).elim
        · by_cases hxb : x ∈ D₀ ∨ u = b
          · have hw : w_new = w₂ := by
              dsimp only [w_new]; rcases hxb with h | h <;> [simp [h];
                (rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hyD)]; simp [h])]
            exact ⟨w_new, hmem_wn, show G₁.Adj v.1.1 w_new.1.1 by rw [hv1, hw]; exact hyw₂⟩
          · push Not at hxb
            exact hnot_xy (Or.inr ⟨rfl, rfl⟩) hyD hxb.1 hxb.2 hv1
      · have hadj_of_ne : ∀ {w : V}, G.Adj u w → G₁.Adj (.inl (.inl u)) (.inl (.inl w)) :=
          fun {w} huw ↦ hadj_inl2 (fun heq ↦ by
            have : u ∈ s(x, y) := heq ▸ Sym2.mem_mk_left u w
            simp [Sym2.mem_iff, hux, huy] at this) huw
        have hu_lt : ∀ i : Fin L, u = P.z i → i.val < L - 2 := fun i hi ↦ by
          have h1 : i.val ≠ L - 1 := fun h ↦ v.1.2 (hv1.trans
            (congrArg (Sum.inl ∘ Sum.inl) (hi.trans (congrArg P.z (Fin.ext h)))))
          have h2 : i.val ≠ L - 2 := fun h ↦ v.2 (Subtype.ext (hv1.trans
            (congrArg (Sum.inl ∘ Sum.inl) (hi.trans (congrArg P.z (Fin.ext h))))))
          omega
        rcases pendant_outside_dom hD₀ hL2 P hb_not hDout hAdom hb_cov hu_lt with
          huO | ⟨a, haA, rfl⟩ | ⟨d, hdO, hud⟩ | ⟨a, haA, hua⟩
        · exact (hmem_v huO hv1).elim
        · exact absurd ((show v = liftA a from Subtype.ext (Subtype.ext hv1)) ▸ hmem_A a haA) hv
        · exact ⟨liftOut d, hmem_out d hdO, show G₁.Adj v.1.1 (liftOut d).1.1 by
            rw [hv1, hliftOut_eq d hdO]; exact hadj_of_ne hud⟩
        · exact ⟨liftA a, hmem_A a haA, show G₁.Adj v.1.1 (liftA a).1.1 by
            rw [hv1]; exact hadj_of_ne hua⟩
  · rcases hwn_or with hw1 | hw2
    · exact ⟨w_new, hmem_wn, show G₁.Adj v.1.1 w_new.1.1 by rw [hv1, hw1]; exact hw12.symm⟩
    · exact absurd ((Subtype.ext (Subtype.ext hv1)).trans hw2.symm ▸ hmem_wn) hv
  · rcases hwn_or with hw1 | hw2
    · exact absurd ((Subtype.ext (Subtype.ext hv1)).trans hw1.symm ▸ hmem_wn) hv
    · exact ⟨w_new, hmem_wn, show G₁.Adj v.1.1 w_new.1.1 by rw [hv1, hw2]; exact hw12⟩

private lemma exists_dom_insert_zero {m : ℕ} (hm : 0 < m) (a : ℕ) (ha2 : a ≤ 2) (ham : a ≤ m) :
    ∃ A : Finset (Fin m), A.card ≤ 1 + (m - a + 2) / 3 ∧ ⟨0, hm⟩ ∈ A ∧
      ∀ i : Fin m, ∃ q ∈ A, q = i ∨ (pathGraph m).Adj i q := by
  obtain ⟨A₀, hA₀card, _, hA₀dom⟩ :=
    exists_fin_interval_dominating (m := m) (a := a) (b := m) ham le_rfl
  let z0 : Fin m := ⟨0, hm⟩
  refine ⟨insert z0 A₀, (Finset.card_insert_le _ _).trans (by omega),
    Finset.mem_insert_self _ _, fun i ↦ ?_⟩
  by_cases hi2 : i.val < a
  · refine ⟨z0, Finset.mem_insert_self _ _, ?_⟩
    by_cases hi0 : i.val = 0
    · exact Or.inl (Fin.ext (by simp [z0, hi0]))
    · exact Or.inr (pathGraph_adj.mpr (Or.inr (by simp [z0]; omega)))
  · obtain ⟨q, hq, hqi⟩ := hA₀dom i (by omega) i.isLt; exact ⟨q, Finset.mem_insert_of_mem hq, hqi⟩

/-- **Lemma E**: If a non-`W`-graph minimizer has a branch-internal edge `s(x, y)` and a pendant
branch `P` (`2 ≤ L`), then `L % 3` and `D_z.card` are uniquely determined. -/
private lemma pendant_residue_of_isBranchInternalEdge {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) (hW : ¬ G.IsWGraph) {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) (hD₀_card : D₀.card = γ) {x y : V}
    (hint : IsBranchInternalEdge hT x y) {b c : V}
    (hside_deg : ∀ a ∈ hT.splitSide c b, G.degree a ≤ 2) {L : ℕ} (hL2 : 2 ≤ L)
    (P : PendantBranch G b c L) (hP_rng : Set.range P.z = hT.splitSide c b)
    {D_z : Finset (Fin L)} (hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀) :
    (b ∈ D₀ → L % 3 = 1 ∧ D_z.card = L / 3) ∧
    (b ∉ D₀ → (∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d) → L % 3 = 0 ∧ D_z.card = L / 3) ∧
    (b ∉ D₀ → (¬ ∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d) →
      L % 3 = 2 ∧ D_z.card = L / 3 + 1) := by
  classical
  have hxy_not : x ∉ Set.range P.z ∧ y ∉ Set.range P.z := by
    obtain ⟨hxy, ⟨b₁, hb₁, hd₁⟩, ⟨b₂, hb₂, hd₂⟩⟩ := hint
    have hbc_s : ∀ {u}, 3 ≤ G.degree u → u ∈ hT.splitSide b c := fun {u} hu ↦ by
      rw [← hT.compl_splitSide P.bc.symm]; exact fun h ↦ by have := hside_deg u h; omega
    obtain ⟨hx_on, hy_on⟩ := mem_support_of_splitSide_of_walk hT hxy hb₁ hb₂ (hT.uniquePath b₁ b₂)
    rw [hP_rng]; exact ⟨Set.disjoint_left.mp (hT.disjoint_splitSide P.bc)
        (uniquePath_mem_splitSide hT P.bc (hbc_s hd₁) (hbc_s hd₂) x hx_on),
      Set.disjoint_left.mp (hT.disjoint_splitSide P.bc)
        (uniquePath_mem_splitSide hT P.bc (hbc_s hd₁) (hbc_s hd₂) y hy_on)⟩
  have hb_not : b ∉ Set.range P.z := by rw [hP_rng]; exact hT.notMem_splitSide_of_adj P.bc.symm
  have hE1 := subdivide_delete_last_absurd hmin hγ_hi hT hW hD₀ hD₀_card hint hL2 P
    hxy_not hb_not hDz
  have hE2 := twiceSubdivide_delete_two_absurd hmin hγ_hi hT hW hD₀ hD₀_card hint hL2 P
    hxy_not hb_not hDz
  have hdom1 : ∀ {m} (hm : 1 ≤ m) (hbD : b ∈ D₀), ∃ A : Finset (Fin m),
      A.card ≤ (m - 1 + 2) / 3 ∧ ∀ i : Fin m, (i.val = 0 ∧ b ∈ D₀) ∨
        ∃ a ∈ A, a = i ∨ (pathGraph m).Adj i a := fun {m} hm hbD ↦ by
    obtain ⟨A, hAc, _, hAd⟩ :=
      exists_fin_interval_dominating (m := m) (a := 1) (b := m) hm le_rfl
    exact ⟨A, hAc, fun i ↦
      if hi0 : i.val = 0 then Or.inl ⟨hi0, hbD⟩ else Or.inr (hAd i (by omega) i.isLt)⟩
  refine ⟨fun hbD ↦ ?_, fun hbD hnb ↦ ?_, fun hbD hno_nb ↦ ?_⟩
  · have hlb : L - 1 ≤ 3 * D_z.card :=
      card_path_dom_ge (by omega) le_rfl (pendant_dom_lb_from_one hD₀ P hDz)
    have hub : D_z.card ≤ L / 3 := by
      by_contra hgt; obtain ⟨A, hAcard, hAdom⟩ := hdom1 (m := L - 1) (by omega) hbD
      exact hE1 A (by omega) hAdom (Or.inl hbD)
    have hne0 : L % 3 ≠ 0 := fun h0 ↦ by
      obtain ⟨A, hAcard, hAdom⟩ := hdom1 (m := L - 2) (by omega) hbD
      exact hE2 A (by omega) hAdom (Or.inl hbD)
    omega
  · have hlb : L ≤ 3 * D_z.card :=
      card_path_dom_ge (Nat.zero_le _) le_rfl (pendant_dom_lb_from_zero hD₀ hbD P hDz)
    have hub : D_z.card ≤ (L + 1) / 3 := by
      by_contra hgt; obtain ⟨A, hAcard, _, hAdom⟩ :=
        exists_fin_interval_dominating (m := L - 1) (a := 0) (b := L - 1) (Nat.zero_le _) le_rfl
      exact hE1 A (by omega) (fun i ↦ Or.inr (hAdom i (Nat.zero_le _) i.isLt)) (Or.inr (Or.inl hnb))
    have hne2 : L % 3 ≠ 2 := fun h2 ↦ by
      obtain ⟨A, hAcard, _, hAdom⟩ :=
        exists_fin_interval_dominating (m := L - 2) (a := 0) (b := L - 2) (Nat.zero_le _) le_rfl
      exact hE2 A (by omega) (fun i ↦ Or.inr (hAdom i (Nat.zero_le _) i.isLt)) (Or.inr (Or.inl hnb))
    omega
  · let A_s : Finset (Fin (L + 1)) := D_z.image fun j ↦ ⟨j.val + 1, by omega⟩
    have hsc : A_s.card = D_z.card := Finset.card_image_of_injective _ fun _ _ h ↦
      Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
    have hlb : L + 1 ≤ 3 * D_z.card := hsc ▸ card_path_dom_ge (A := A_s) (Nat.zero_le _) le_rfl
      (pendant_dom_lb_shift hD₀ hbD P hDz hb_not hno_nb)
    have hub : D_z.card ≤ 1 + (L - 1) / 3 := by
      by_contra hgt; obtain ⟨A, hAcard, h0A, hAdom⟩ := exists_dom_insert_zero (m := L - 1)
        (by omega) (min 2 (L - 1)) (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      exact hE1 A (by omega) (fun i ↦ Or.inr (hAdom i)) (Or.inr (Or.inr ⟨by omega, h0A⟩))
    have hne1 : L % 3 ≠ 1 := fun h1 ↦ by
      obtain ⟨A, hAcard, h0A, hAdom⟩ :=
        exists_dom_insert_zero (m := L - 2) (by omega) 2 le_rfl (by omega)
      exact hE2 A (by omega) (fun i ↦ Or.inr (hAdom i)) (Or.inr (Or.inr ⟨by omega, h0A⟩))
    omega

/-- **Lemma G**: Every `D₀`-vertex on a pendant branch at `b` has distance `≥ 3` from other `D₀`.
-/
private lemma three_le_dist_of_mem_pendantBranch {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hγ_hi : γ ≤ (n + 2) / 3) (hT : G.IsTree) (hW : ¬ G.IsWGraph) {D₀ : Finset V}
    (hD₀ : G.IsDominatingSet (D₀ : Set V)) (hD₀_card : D₀.card = γ)
    (hnoLeaf : ∀ l : V, G.degree l = 1 → l ∉ D₀)
    {r : V} (hrD : r ∈ D₀) (hr_deg : 3 ≤ G.degree r)
    {b c : V} (hb_deg : 3 ≤ G.degree b) (hbc : G.Adj b c)
    (hside_deg : ∀ a ∈ hT.splitSide c b, G.degree a ≤ 2)
    {x y : V} (hxD : x ∈ D₀) (hyD : y ∈ D₀) (hxy_ne : x ≠ y) (hx_side : x ∈ hT.splitSide c b) :
    3 ≤ G.dist x y := by
  classical
  have hdom : G.dominationNumber = γ := hmin.1.2.2
  obtain ⟨L, P, hP_rng⟩ := exists_pendantBranch_enum hT hbc hside_deg
  have hb_not : b ∉ Set.range P.z := by rw [hP_rng]; exact hT.notMem_splitSide_of_adj P.bc.symm
  obtain ⟨i, rfl⟩ := hP_rng.ge hx_side
  have hL2 : 2 ≤ L := by
    by_contra hlt; have hzc : P.z i = c := (congrArg P.z (Fin.ext (by omega))).trans P.zero
    refine hnoLeaf (P.z i) (degree_eq_one_iff_existsUnique_adj.mpr
      ⟨b, by rw [hzc]; exact P.bc.symm, fun v hv ↦ ?_⟩) hxD
    rcases P.nb i v hv with ⟨_, rfl⟩ | ⟨j, _, _⟩ <;> [rfl; omega]
  obtain ⟨hdist_zz, hdist_bz⟩ := pendantPath_dist_bounds hT.connected P hb_not
  let D_z : Finset (Fin L) := Finset.univ.filter fun j ↦ P.z j ∈ D₀
  have hDz : ∀ t, t ∈ D_z ↔ P.z t ∈ D₀ := by simp [D_z]
  have hiDz : i ∈ D_z := (hDz i).mpr hxD
  have hdist_split : ∀ w : V, w ∉ Set.range P.z →
      G.dist (P.z i) w = G.dist (P.z i) b + G.dist b w := fun w hw ↦ by
    have hw_bc : w ∈ hT.splitSide b c := by
      rw [← hT.compl_splitSide P.bc.symm, ← hP_rng]; exact hw
    exact (hT.dist_add_dist_eq_of_mem_uniquePath_support (mem_support_of_splitSide_of_walk hT
      P.bc.symm (hP_rng.le ⟨i, rfl⟩) hw_bc (hT.uniquePath (P.z i) w)).2).symm
  have hcase_a : ∀ a ≤ 1, (a = 0 → b ∉ D₀) → L - a = 3 * D_z.card → (a = 0 → 1 ≤ G.dist b y) →
      3 ≤ G.dist (P.z i) y := by
    intro a ha01 h0 h3 hdy
    have hlb : ∀ t : Fin L, a ≤ t.val → t.val < L →
        ∃ j ∈ D_z, j.val ≤ t.val + 1 ∧ t.val ≤ j.val + 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha01 with rfl | rfl
      · exact pendant_dom_lb_from_zero hD₀ (h0 rfl) P hDz
      · exact pendant_dom_lb_from_one hD₀ P hDz
    obtain ⟨hbnd, hsep⟩ := exact_three_packing (A := D_z) (a := a) (b := L) (by omega) le_rfl hlb h3
    by_cases hy_rng : y ∈ Set.range P.z
    · obtain ⟨j, rfl⟩ := hy_rng
      exact (hsep i hiDz j ((hDz j).mpr hyD) (fun h ↦ hxy_ne (congrArg P.z h))).trans
        (hdist_zz i j)
    · rw [hdist_split y hy_rng, SimpleGraph.dist_comm (u := P.z i) (v := b)]
      have hbi := (hbnd i hiDz).1; have hbz := hdist_bz i
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha01 with rfl | rfl <;>
        [have := hdy rfl; skip] <;> omega
  by_cases hex_int : ∃ u' v' : V, IsBranchInternalEdge hT u' v'
  · obtain ⟨u', v', hint⟩ := hex_int
    obtain ⟨h1, h2, h3⟩ := pendant_residue_of_isBranchInternalEdge hmin hγ_hi hT hW hD₀ hD₀_card
      hint hside_deg hL2 P hP_rng hDz
    by_cases hbD : b ∈ D₀
    · obtain ⟨hmod, hcard_z⟩ := h1 hbD
      exact hcase_a 1 le_rfl (fun h ↦ by omega) (by omega) (fun h ↦ by omega)
    · by_cases hnb : ∃ d ∈ D₀, d ∉ Set.range P.z ∧ G.Adj b d
      · obtain ⟨hmod, hcard_z⟩ := h2 hbD hnb
        refine hcase_a 0 (Nat.zero_le _) (fun _ ↦ hbD) (by omega) (fun _ ↦ ?_)
        have := mt hT.connected.dist_eq_zero_iff.mp (fun h : b = y ↦ hbD (h ▸ hyD)); omega
      · obtain ⟨hmod, hcard_z⟩ := h3 hbD hnb
        by_cases hy_rng : y ∈ Set.range P.z
        · obtain ⟨j, rfl⟩ := hy_rng
          let A_s : Finset (Fin (L + 1)) := D_z.image fun t ↦ ⟨t.val + 1, by omega⟩
          have hsc : A_s.card = D_z.card := Finset.card_image_of_injective _ fun _ _ h ↦
            Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          obtain ⟨_, hsep⟩ := exact_three_packing (A := A_s) (a := 0) (b := L + 1)
            (Nat.zero_le _) le_rfl (pendant_dom_lb_shift hD₀ hbD P hDz hb_not hnb) (by omega)
          have h3' := hsep ⟨i.val + 1, by omega⟩ (Finset.mem_image_of_mem _ hiDz)
            ⟨j.val + 1, by omega⟩ (Finset.mem_image_of_mem _ ((hDz j).mpr hyD))
            (fun h ↦ hxy_ne (congrArg P.z (Fin.ext (Nat.succ.inj (congrArg Fin.val h)))))
          have hzz := hdist_zz i j; dsimp at h3'; omega
        · rw [hdist_split y hy_rng, SimpleGraph.dist_comm (u := P.z i) (v := b)]
          have h0 : G.dist b y ≠ 0 := mt hT.connected.dist_eq_zero_iff.mp (fun h ↦ hbD (h ▸ hyD))
          have h1' : G.dist b y ≠ 1 := mt dist_eq_one_iff_adj.mp (fun h ↦ hnb ⟨y, hyD, hy_rng, h⟩)
          have hbz := hdist_bz i; omega
  · have huniq_b : ∀ v : V, 3 ≤ G.degree v → v = b := fun v hv ↦ by
      by_contra hne; let p := hT.uniquePath b v
      have hadj0 : G.Adj b (p.getVert 1) := by
        simpa using p.adj_getVert_succ (i := 0)
          (Nat.pos_of_ne_zero fun h0 ↦ hne (Walk.eq_of_length_eq_zero h0).symm)
      have hv_side : v ∈ hT.splitSide (p.getVert 1) b := by
        by_contra hnot; exact hT.notMem_splitSide_of_adj hadj0
          (uniquePath_mem_splitSide hT hadj0 (hT.self_mem_splitSide b _)
            (by rwa [← hT.compl_splitSide hadj0.symm]) _ (p.getVert_mem_support 1))
      exact hex_int
        ⟨b, p.getVert 1, hadj0, ⟨b, hT.self_mem_splitSide _ _, hb_deg⟩, ⟨v, hv_side, hv⟩⟩
    have hbD : b ∈ D₀ := huniq_b r hr_deg ▸ hrD
    obtain ⟨c', hc'_mem, hc'_ne⟩ := Finset.exists_mem_ne
      (by rw [G.card_neighborFinset_eq_degree b]; omega : 1 < (G.neighborFinset b).card) c
    have hbc' : G.Adj b c' := (G.mem_neighborFinset b c').mp hc'_mem
    have hside_deg' : ∀ a ∈ hT.splitSide c' b, G.degree a ≤ 2 := fun a ha ↦ by
      by_contra h3; exact hT.notMem_splitSide_of_adj hbc'.symm (huniq_b a (by omega) ▸ ha)
    obtain ⟨L', P', hP'_rng⟩ := exists_pendantBranch_enum hT hbc' hside_deg'
    have hLmod : L % 3 = 1 := by
      rcases le_or_gt L' L with hle | hgt
      · exact (two_pendant_at_mem_D₀ hmin hγ_hi hT hD₀ hD₀_card hbD hb_deg hc'_ne hL2 hle
          P' P hP'_rng hP_rng).2
      · have := (two_pendant_at_mem_D₀ hmin hγ_hi hT hD₀ hD₀_card hbD hb_deg hc'_ne.symm
          (by omega) hgt.le P P' hP_rng hP'_rng).1; omega
    have hDz_lb : L - 1 ≤ 3 * D_z.card :=
      card_path_dom_ge (by omega) le_rfl (pendant_dom_lb_from_one hD₀ P hDz)
    have hDz_ub : D_z.card ≤ L / 3 := by
      let D_out : Finset V := D₀.filter fun v ↦ v ∉ Set.range P.z
      have hDout : ∀ v, v ∈ D_out ↔ v ∈ D₀ ∧ v ∉ Set.range P.z := by simp [D_out]
      have hsplit := pendant_dom_split_card P.inj hDout hDz
      obtain ⟨A, hAcard, _, hAdom⟩ :=
        exists_fin_interval_dominating (m := L) (a := 1) (b := L) (by omega) le_rfl
      let D' : Finset V := D_out ∪ A.image P.z
      have hD'_dom : G.IsDominatingSet (D' : Set V) := fun v hv ↦ by
        rcases pendant_outside_dom (u := v) hD₀ (k := 0) (Nat.zero_le _) P hb_not hDout
          (fun i ↦ if hi0 : i.val = 0 then Or.inl ⟨hi0, hbD⟩
            else Or.inr (hAdom i (by omega) i.isLt)) (Or.inl hbD) (fun i _ ↦ i.isLt)
          with hvO | ⟨a, haA, hveq⟩ | ⟨d, hdO, hvd⟩ | ⟨a, haA, hva⟩ <;>
          simp only [D', Finset.coe_union, Set.mem_union, Finset.mem_coe] at hv ⊢
        · exact absurd (Or.inl hvO) hv
        · exact absurd (Or.inr (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, by simpa using haA,
            hveq.symm⟩)) hv
        · exact ⟨d, Or.inl hdO, hvd⟩
        · exact ⟨_, Or.inr (Finset.mem_image.mpr ⟨⟨a.val, by omega⟩, by simpa using haA, rfl⟩),
            hva⟩
      have hge := hdom ▸ G.dominationNumber_le_of_isDominatingSet hD'_dom
      have hle : D'.card ≤ D_out.card + A.card := (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_image_le _); omega
    exact hcase_a 1 le_rfl (fun h ↦ by omega) (by omega) (fun h ↦ by omega)

end MinimizerObstructions

/-! ### 4. Main Theorem 2.13, `γ = 1` Disproof, and Joint Non-Vacuity Witness -/

section MainTheorem

/-- Every spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$ with `2 ≤ γ` and `3 * γ < n` admits a
minimum dominating set `D₀` containing all support vertices whose distinct elements lie at pairwise
distance at least `3`. -/
theorem exists_minDominatingSet_three_le_dist_of_isDominationSpectralMinimizer
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hmin : IsDominationSpectralMinimizer G n γ) (hγ : 2 ≤ γ) (hlt : 3 * γ < n) :
    ∃ D₀ : Finset V, G.IsDominatingSet (D₀ : Set V) ∧ D₀.card = γ ∧
      (∀ u v : V, G.degree v = 1 → G.Adj u v → u ∈ D₀) ∧
      ∀ u ∈ D₀, ∀ v ∈ D₀, u ≠ v → 3 ≤ G.dist u v := by
  classical
  by_cases hW : G.IsWGraph
  · exact wGraph_case_three_le_dist hmin hlt hW
  · have hT : G.IsTree := isTree_of_isDominationSpectralMinimizer hmin
    have hcard : Fintype.card V = n := hmin.1.2.1; have hdom : G.dominationNumber = γ := hmin.1.2.2
    have hγ_hi : γ ≤ (n + 2) / 3 := by omega
    have hn3 : 3 ≤ n := by omega
    obtain ⟨D₀, hD₀, hD₀_card', hsupp⟩ :=
      hT.exists_isDominatingSet_card_eq_and_forall_adj_degree_eq_one (by omega)
    have hD₀_card : D₀.card = γ := hD₀_card'.trans hdom
    have hnoLeaf : ∀ l : V, G.degree l = 1 → l ∉ D₀ := fun l hl hlD ↦ by
      obtain ⟨w, hlw, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
      have hwD : w ∈ D₀ := hsupp w l hl hlw.symm
      have hle := G.dominationNumber_le_of_isDominatingSet (S := D₀.erase l)
        fun x hx ↦ by
          by_cases hxl : x = l
          · exact ⟨w, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hlw.ne', hwD⟩), hxl ▸ hlw⟩
          · have hxD₀ : x ∉ D₀ := fun h ↦ hx (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxl, h⟩))
            obtain ⟨d, hdD, hxd⟩ := hD₀ x hxD₀
            exact ⟨d, Finset.mem_coe.mpr (Finset.mem_erase.mpr
              ⟨fun h ↦ hxD₀ (huniq x (h ▸ hxd.symm) ▸ hwD), Finset.mem_coe.mp hdD⟩), hxd⟩
      rw [Finset.card_erase_of_mem hlD, hD₀_card, hdom] at hle; omega
    obtain ⟨r, hrD, hr_nb⟩ := exists_three_le_card_neighborFinset_sdiff_of_three_mul_lt
      hD₀ hD₀_card' (by omega)
    have hr_deg : 3 ≤ G.degree r := by
      rw [← G.card_neighborFinset_eq_degree]
      exact hr_nb.trans (Finset.card_le_card Finset.sdiff_subset)
    have hpend1 : ∀ {x b y : V}, G.Adj x b → (∀ z ∈ hT.splitSide x b, G.degree z ≤ 2) →
        x ∈ D₀ → y ∈ D₀ → x ≠ y → G.dist x y ≤ 2 → False := fun hab hs hx hy hxy hle ↦ by
      obtain ⟨b', c', hbd, hbc', hcd, hx_in⟩ :=
        exists_pendantBranch_of_side_deg_le_two hT hab hs hr_deg
      have := three_le_dist_of_mem_pendantBranch hmin hγ_hi hT hW hD₀ hD₀_card hnoLeaf
        hrD hr_deg hbd hbc' hcd hx hy hxy hx_in; omega
    refine ⟨D₀, hD₀, hD₀_card, hsupp, fun u hu v hv huv ↦ ?_⟩
    by_contra hlt3
    have hpos : 0 < G.dist u v := Nat.pos_of_ne_zero (mt hT.connected.dist_eq_zero_iff.mp huv)
    rcases (by omega : G.dist u v = 1 ∨ G.dist u v = 2) with hd1 | hd2
    · have hadj : G.Adj u v := dist_eq_one_iff_adj.mp hd1
      by_cases hint : IsBranchInternalEdge hT u v
      · exact not_isBranchInternalEdge_of_adj_mem_D₀ hmin hγ_hi hn3 hT hW hD₀ hD₀_card hnoLeaf
          hu hv hint
      · have hor : (∀ a ∈ hT.splitSide u v, G.degree a ≤ 2) ∨
            (∀ a ∈ hT.splitSide v u, G.degree a ≤ 2) := by
          by_contra hnot; push Not at hnot; obtain ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩ := hnot
          exact hint ⟨hadj, ⟨b₁, hb₁, by omega⟩, ⟨b₂, hb₂, by omega⟩⟩
        rcases hor with hs | hs <;> [exact hpend1 hadj hs hu hv huv (by omega);
          exact hpend1 hadj.symm hs hv hu huv.symm (by rw [SimpleGraph.dist_comm]; omega)]
    · obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero (by omega : G.dist u v ≠ 0)
      rw [hd2] at hp; let w : V := p.getVert 1
      have huw : G.Adj u w := by simpa using p.adj_getVert_succ (i := 0) (by omega)
      have hwv : G.Adj w v := by
        have hlast : p.getVert 2 = v := by rw [← hp]; exact p.getVert_length
        simpa [w, hlast] using p.adj_getVert_succ (i := 1) (by omega)
      by_cases hint_u : IsBranchInternalEdge hT u w
      · exact not_isBranchInternalEdge_of_dist_two_mem_D₀ hmin hγ_hi hn3 hT hW hD₀ hD₀_card
          hnoLeaf hu hv huv huw hwv hint_u
      · by_cases hint_v : IsBranchInternalEdge hT v w
        · exact not_isBranchInternalEdge_of_dist_two_mem_D₀ hmin hγ_hi hn3 hT hW hD₀ hD₀_card
            hnoLeaf hv hu huv.symm hwv.symm huw.symm hint_v
        · have hor : (∀ a ∈ hT.splitSide u w, G.degree a ≤ 2) ∨
              (∀ a ∈ hT.splitSide v w, G.degree a ≤ 2) := by
            by_contra hnot; push Not at hnot; obtain ⟨⟨b₁, hb₁, h1⟩, ⟨b₂, hb₂, h2⟩⟩ := hnot
            exact hint_u ⟨huw, ⟨b₁, hb₁, by omega⟩,
              ⟨b₂, splitSide_subset_of_adj_ne hT huw hwv huv hb₂, by omega⟩⟩
          rcases hor with hs | hs <;> [exact hpend1 huw hs hu hv huv (by omega);
            exact hpend1 hwv.symm hs hv hu huv.symm (by rw [SimpleGraph.dist_comm]; omega)]

/-- Every minimum dominating set `D` of a spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$
(`2 ≤ γ`, `3 * γ < n`) contains all support vertices and has pairwise distances at least `3`. -/
theorem forall_three_le_dist_of_isDominationSpectralMinimizer
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hmin : IsDominationSpectralMinimizer G n γ) (hγ : 2 ≤ γ) (hlt : 3 * γ < n)
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hDcard : D.card = γ) :
    (∀ u v : V, G.degree v = 1 → G.Adj u v → u ∈ D) ∧
      ∀ u ∈ D, ∀ v ∈ D, u ≠ v → 3 ≤ G.dist u v := by
  have hT := isTree_of_isDominationSpectralMinimizer hmin
  obtain ⟨D₀, hD₀, hD₀card, hsupp, hdist⟩ :=
    exists_minDominatingSet_three_le_dist_of_isDominationSpectralMinimizer hmin hγ hlt
  have hEq : D = D₀ := eq_of_isDominatingSet_card_eq_of_support_of_three_le_dist hT hD₀ hsupp hdist
    hD (hDcard.trans hD₀card.symm) (hD₀card ▸ hγ)
  exact hEq ▸ ⟨hsupp, hdist⟩

/-- Every spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$ (`2 ≤ γ`, `3 * γ < n`) has a unique
minimum dominating set, which contains all support vertices and has pairwise distances `≥ 3`. -/
theorem eq_and_forall_adj_degree_eq_one_of_isDominationSpectralMinimizer
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hmin : IsDominationSpectralMinimizer G n γ) (hγ : 2 ≤ γ) (hlt : 3 * γ < n)
    {D₁ D₂ : Finset V} (hD₁ : G.IsDominatingSet (D₁ : Set V)) (hD₁card : D₁.card = γ)
    (hD₂ : G.IsDominatingSet (D₂ : Set V)) (hD₂card : D₂.card = γ) :
    D₁ = D₂ ∧ (∀ u v : V, G.degree v = 1 → G.Adj u v → u ∈ D₁) ∧
      ∀ u ∈ D₁, ∀ v ∈ D₁, u ≠ v → 3 ≤ G.dist u v := by
  have hT := isTree_of_isDominationSpectralMinimizer hmin
  obtain ⟨hsupp, hdist⟩ :=
    forall_three_le_dist_of_isDominationSpectralMinimizer hmin hγ hlt hD₁ hD₁card
  exact ⟨(eq_of_isDominatingSet_card_eq_of_support_of_three_le_dist hT hD₁ hsupp hdist hD₂
    (hD₂card.trans hD₁card.symm) (hD₁card ▸ hγ)).symm, hsupp, hdist⟩

/-- **Theorem 2.13**: For every spectral minimizer `G` in
$\mathbb{G}_{n,\gamma}$ with `2 ≤ γ` and `3 * γ < n` and every minimum dominating set `D` of `G`,
the minimum pairwise distance between distinct vertices of `D` equals `3`. -/
theorem minPairwiseDist_eq_three_of_isDominationSpectralMinimizer
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n γ : ℕ}
    (hmin : IsDominationSpectralMinimizer G n γ) (hγ : 2 ≤ γ) (hlt : 3 * γ < n)
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hDcard : D.card = γ) :
    G.minPairwiseDist D = 3 := by
  have h2 : 2 ≤ D.card := by omega
  exact le_antisymm (hmin.1.1.minPairwiseDist_le_three hD h2) ((le_minPairwiseDist_iff h2 3).mpr
    (forall_three_le_dist_of_isDominationSpectralMinimizer hmin hγ hlt hD hDcard).2)

/-- Disproof of the literal `γ = 1` case of Theorem 2.13: at `n = 4, γ = 1` (satisfying `1 ≤ γ`
and `3 * γ < n`), `starGraph (0 : Fin 4)` is a spectral minimizer in $\mathbb{G}_{4,1}$ whose
unique minimum dominating set `{0}` has `minPairwiseDist {0} = 0 ≠ 3`. -/
theorem not_minPairwiseDist_eq_three_of_gamma_eq_one :
    ¬ ∀ {n γ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (D : Finset (Fin n)),
      1 ≤ γ → 3 * γ < n → IsDominationSpectralMinimizer G n γ →
      G.IsDominatingSet (D : Set (Fin n)) → D.card = γ → G.minPairwiseDist D = 3 := by
  classical
  intro hall; let S₄ : SimpleGraph (Fin 4) := starGraph (0 : Fin 4)
  have hS₄_dom0 : S₄.IsDominatingSet (({0} : Finset (Fin 4)) : Set (Fin 4)) := fun _ hx ↦
    ⟨0, by simp, starGraph_adj.mpr ⟨by simpa using hx, Or.inr rfl⟩⟩
  have h0 : ∀ x : Fin 4, S₄.Reachable x 0 := fun x ↦ if hx : x = 0 then hx ▸ .refl _
    else Adj.reachable (starGraph_adj.mpr ⟨hx, Or.inr rfl⟩)
  have hS₄_conn : S₄.Connected := (connected_iff _).mpr ⟨fun x y ↦ (h0 x).trans (h0 y).symm, ⟨0⟩⟩
  have hS₄_dom : S₄.dominationNumber = 1 := le_antisymm
    ((S₄.dominationNumber_le_of_isDominatingSet hS₄_dom0).trans_eq (Finset.card_singleton 0)) <| by
    obtain ⟨D, hD, hDcard⟩ := S₄.exists_isDominatingSet_card_eq_dominationNumber
    rw [← hDcard]; by_contra hlt; have hD0 : D = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨_, hd, _⟩ := hD 0 (by simp [hD0]); simp [hD0] at hd
  have hS₄_min : IsDominationSpectralMinimizer S₄ 4 1 := by
    refine (isDominationSpectralMinimizer_iff_fin S₄ 4 1).mpr
      ⟨⟨hS₄_conn, Fintype.card_fin 4, hS₄_dom⟩, fun H _ hH ↦ ?_⟩
    obtain ⟨D, hD, hDcard⟩ := H.exists_isDominatingSet_card_eq_dominationNumber
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hDcard.trans hH.2.2)
    have hadj_v : ∀ x, x ≠ v → H.Adj x v := fun x hx ↦
      (by simpa using (hD x (by simpa using hx)).choose_spec.1 :
        (hD x (by simpa using hx)).choose = v) ▸ (hD x (by simpa using hx)).choose_spec.2
    have hle : starGraph v ≤ H := fun a b hab ↦ by
      obtain ⟨hne, rfl | rfl⟩ := starGraph_adj.mp hab <;>
        [exact (hadj_v b hne.symm).symm; exact hadj_v a hne]
    let e : S₄ ≃g starGraph v :=
      { toEquiv := Equiv.swap (0 : Fin 4) v
        map_rel_iff' := fun {a b} ↦ by
          simp only [starGraph_adj, S₄]
          have h0 : ∀ x : Fin 4, Equiv.swap (0 : Fin 4) v x = v ↔ x = 0 := fun x ↦ by
            simpa using ((Equiv.swap (0 : Fin 4) v).eq_symm_apply (x := v) (y := x)).symm
          simp only [h0, (Equiv.swap (0 : Fin 4) v).injective.ne_iff] }
    rw [e.adjSpectralRadius_eq]; exact adjSpectralRadius_mono hle
  have h3 := hall S₄ {0} le_rfl (by omega) hS₄_min hS₄_dom0 (Finset.card_singleton 0)
  have h0 : S₄.minPairwiseDist {0} = 0 := by
    rw [minPairwiseDist_def, show {d : ℕ | ∃ u ∈ ({0} : Finset (Fin 4)),
      ∃ v ∈ ({0} : Finset (Fin 4)), u ≠ v ∧ S₄.dist u v = d} = ∅ from by ext; simp, Nat.sInf_empty]
  omega

/-- Joint non-vacuity witness for Theorem 2.13 in $\mathbb{G}_{7,2}$. -/
theorem exists_witness_minPairwiseDist_eq_three :
    ∃ (G : SimpleGraph (Fin 7)) (_ : DecidableRel G.Adj) (D : Finset (Fin 7)),
      IsDominationSpectralMinimizer G 7 2 ∧ 2 ≤ 2 ∧ 3 * 2 < 7 ∧
        G.IsDominatingSet (D : Set (Fin 7)) ∧ D.card = 2 ∧ G.minPairwiseDist D = 3 := by
  classical
  have hH := inDominationClass_gammaTwoMinimizerGraph (n := 7) (by omega)
  let e := Fintype.equivFinOfCardEq hH.2.1
  let H₀ : SimpleGraph (Fin 7) := (gammaTwoMinimizerGraph 7).comap e.symm
  have hH₀ : InDominationClass H₀ 7 2 :=
    (inDominationClass_iff_of_iso ⟨e, fun {x y} ↦ by simp [H₀]⟩ 7 2).mp hH
  obtain ⟨G, dG, hmin⟩ := exists_isDominationSpectralMinimizer_of_nonempty 7 2 ⟨H₀, hH₀⟩
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  have hcard : D.card = 2 := hDcard.trans hmin.1.2.2
  exact ⟨G, dG, D, hmin, le_rfl, by omega, hD, hcard,
    minPairwiseDist_eq_three_of_isDominationSpectralMinimizer hmin le_rfl (by omega) hD hcard⟩

end MainTheorem

end Papers.arxiv_2212_01017
