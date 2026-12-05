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

public import PaperLib.Combinatorics.Domination.TreeDomination
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import Papers.arxiv_2212_01017.Families

import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Tree Structure, Domination Uniqueness, and Spectral Path Reduction

Formalization of Section 2 of Chang Liu, Jianping Li, and Zheng Xie, *The minimum spectral radius
of graphs with a given domination number* (`arXiv:2212.01017`,
`Manuscript_radomin_0812.tex`, lines 127–344) prior to the main
pairwise-distance theorem (completed in `Papers/arxiv_2212_01017/DistanceMin.lean`):

- **Theorem 2.3**: every spectral minimizer in $\mathbb{G}_{n,\gamma}$ is a
  tree (`isTree_of_isDominationSpectralMinimizer`).
- **Split-side subtree helpers**: `mem_support_of_splitSide_of_walk`, `uniquePath_mem_splitSide`,
  `isTree_induce_splitSide`, `mem_splitSide_of_adj_of_mem`.
- **Efficient tree-domination uniqueness**: in a tree, any minimum dominating set `D₀` containing
  all support vertices with pairwise distances `≥ 3` (`2 ≤ D₀.card`) is the unique minimum
  dominating set (`eq_of_isDominatingSet_card_eq_of_support_of_three_le_dist`).
- **Pendant-path enumeration and two-path transfer**: `exists_pendantPath_enum`,
  `iso_attachTwoPaths_of_two_pendant`, `adjSpectralRadius_attachTwoPaths_sub_add_lt`,
  `exists_fin_interval_dominating`.
- **Spectral-domination path lemma**: every tree on `n` vertices with `T.dominationNumber ≤ γ ≤
  (n + 2) / 3` can be transformed into a tree on `n` vertices with `dominationNumber = γ` and
  non-increasing spectral radius (`exists_isTree_dominationNumber_eq_and_adjSpectralRadius_le`),
  yielding the minimizer obstruction `minimizer_absurd_of_tree_le`.
- **Double-fork spine case (`wGraph`)**: `wGraph_case_three_le_dist` constructs the unique
  distance-`≥ 3` support-containing minimum dominating set when a spectral minimizer with
  `3 * γ < n` is isomorphic to `wGraph m`.

## Source correspondence

Corresponds to `Manuscript_radomin_0812.tex` (`arXiv:2212.01017`,
Section 2, lines 127–344):
- Theorem 2.3 (`\label{themtree}`, lines 139–141): `isTree_of_isDominationSpectralMinimizer`.
- Theorem 2.13 (`\label{themdistance}`, lines 278–343): prepared here via
  `eq_of_isDominatingSet_card_eq_of_support_of_three_le_dist`,
  `exists_isTree_dominationNumber_eq_and_adjSpectralRadius_le`, `minimizer_absurd_of_tree_le`, and
  `wGraph_case_three_le_dist`, and finished in `Papers/arxiv_2212_01017/DistanceMin.lean`
  (`minPairwiseDist_eq_three_of_isDominationSpectralMinimizer`,
  `eq_and_forall_adj_degree_eq_one_of_isDominationSpectralMinimizer`,
  `not_minPairwiseDist_eq_three_of_gamma_eq_one`, `exists_witness_minPairwiseDist_eq_three`).

## Formalization Notes

- Theorem 2.13 (`\label{themdistance}`, line 279) states $1 \le \gamma < \lceil n/3 \rceil$ and
  concludes $\min_{\{u,v\} \subseteq D(G)} d_G(u,v) = 3$. Since `γ < (n + 2) / 3 ↔ 3 * γ < n`
  is an exact equivalence for all `n, γ : ℕ`, the upper bound `< ⌈n/3⌉` needs no modification;
  the sole error in Theorem 2.13's hypotheses is allowing $\gamma = 1$, where $S_n \in
  \mathbb{G}_{n,1}$ has $|D| = 1$ so `minPairwiseDist D = 0 ≠ 3` (proved in
  `DistanceMin.lean`). Under the sharp hypotheses `2 ≤ γ` and `3 * γ < n`, the conclusion
  `G.minPairwiseDist D = 3` holds for every minimum dominating set `D`. (Also, line 340 of the
  source proof misprints $1 \le \gamma \le \lceil n/3 \rceil$ for $1 \le \gamma < \lceil n/3
  \rceil$.)
-/

public section

namespace Papers.arxiv_2212_01017

open SimpleGraph

/-! ### 1. Theorem 2.3 and Split-Side / Subtree Helpers -/

section TreeAndSplitSide

/-- **Theorem 2.3**: every spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$
is a tree. -/
theorem isTree_of_isDominationSpectralMinimizer {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ) : G.IsTree := by
  classical
  obtain ⟨hG_conn, hcard, hdom⟩ := (inDominationClass_iff G n γ).mp hmin.1
  obtain ⟨D, hD, hDcard⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  obtain ⟨T, hTG, hTtree, -, hTdom⟩ := hG_conn.exists_isTree_le_dominationNumber_eq hD hDcard
  let _ : DecidableRel T.Adj := Classical.decRel T.Adj
  have hT_in : InDominationClass T n γ := ⟨hTtree.connected, hcard, hTdom.trans hdom⟩
  have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin hT_in
  have hmono := adjSpectralRadius_mono hTG
  have hTG_eq : T = G :=
    (hG_conn.adjSpectralRadius_eq_iff_eq_of_le_right hTG).mp (le_antisymm hmono hle)
  exact hTG_eq ▸ hTtree

private lemma isTree_induce_of_uniquePath_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hSne : S.Nonempty)
    (hclosed : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ (hT.uniquePath x y).support, z ∈ S) :
    (T.induce S).IsTree := by
  refine ⟨(connected_iff _).mpr ⟨fun x y ↦ ?_, ⟨⟨hSne.some, hSne.some_mem⟩⟩⟩,
    hT.isAcyclic.induce S⟩
  exact ⟨(hT.uniquePath x.1 y.1).induce S (hclosed x.1 x.2 y.1 y.2)⟩

/-- Every walk from `hT.splitSide u v` to `hT.splitSide v u` across tree edge `T.Adj u v` passes
through both `u` and `v`. -/
theorem mem_support_of_splitSide_of_walk {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) :
    ∀ {a b : V}, a ∈ hT.splitSide u v → b ∈ hT.splitSide v u → ∀ p : T.Walk a b,
      u ∈ p.support ∧ v ∈ p.support
  | a, _, ha, hb, .nil =>
    False.elim (Set.disjoint_left.mp (hT.disjoint_splitSide hadj) ha hb)
  | a, b, ha, hb, .cons (v := w) haw q => by
    by_cases hw : w ∈ hT.splitSide u v
    · obtain ⟨hu, hv⟩ := mem_support_of_splitSide_of_walk hT hadj hw hb q
      exact ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv⟩
    · have hw' : w ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
      obtain ⟨rfl, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj haw ha hw'
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ q.start_mem_support⟩

/-- Every vertex on the unique path between two vertices in `hT.splitSide u v` stays in
`hT.splitSide u v`. -/
theorem uniquePath_mem_splitSide {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) {x y : V} (hx : x ∈ hT.splitSide u v)
    (hy : y ∈ hT.splitSide u v) : ∀ z ∈ (hT.uniquePath x y).support, z ∈ hT.splitSide u v := by
  classical
  intro z hz
  by_contra hnot
  have hz' : z ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
  have hzu : z ≠ u := fun h ↦ hnot (h ▸ hT.self_mem_splitSide u v)
  have hu1 : u ∈ (hT.uniquePath x z).support :=
    (mem_support_of_splitSide_of_walk hT hadj hx hz' (hT.uniquePath x z)).1
  have hu2 : u ∈ (hT.uniquePath z y).support :=
    (mem_support_of_splitSide_of_walk hT hadj hy hz' (hT.uniquePath y z)).1 |> fun h ↦ by
      rwa [← hT.uniquePath_reverse y z, Walk.support_reverse, List.mem_reverse]
  let p₁ := (hT.uniquePath x y).takeUntil z hz
  let p₂ := (hT.uniquePath x y).dropUntil z hz
  have hp₁ : p₁ = hT.uniquePath x z :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath x y).takeUntil hz)
  have hp₂ : p₂ = hT.uniquePath z y :=
    hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath x y).dropUntil hz)
  have hu_p₁ : u ∈ p₁.support := hp₁ ▸ hu1
  have hu_p₂ : u ∈ p₂.support := hp₂ ▸ hu2
  have happ := Walk.take_spec (hT.uniquePath x y) hz
  have hnd := (hT.uniquePath_isPath x y).support_nodup
  exact (happ ▸ hT.uniquePath_isPath x y).ne_of_mem_support_of_append hzu.symm hu_p₁ hu_p₂ rfl

/-- The subgraph induced on one side `hT.splitSide u v` of a tree edge `T.Adj u v` is a tree. -/
theorem isTree_induce_splitSide {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hadj : T.Adj u v) : (T.induce (hT.splitSide u v)).IsTree :=
  isTree_induce_of_uniquePath_mem hT ⟨u, hT.self_mem_splitSide u v⟩
    (fun _ hx _ hy ↦ uniquePath_mem_splitSide hT hadj hx hy)

/-- Any neighbor `y ≠ v` of a vertex `x ∈ hT.splitSide u v` also belongs to `hT.splitSide u v`. -/
theorem mem_splitSide_of_adj_of_mem {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (hadj : T.Adj u v) (hx : x ∈ hT.splitSide u v) (hxy : T.Adj x y)
    (hyv : y ≠ v) : y ∈ hT.splitSide u v := by
  by_contra hnot
  have hy' : y ∈ hT.splitSide v u := by rwa [← hT.compl_splitSide hadj]
  exact hyv (hT.eq_endpoints_of_adj_of_mem_splitSide hadj hxy hx hy').2

private lemma splitSide_ssubset_of_adj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u a v b : V} (hua : T.Adj u a) (hvb : T.Adj v b) (hv : v ∈ hT.splitSide u a)
    (_hb : b ∈ hT.splitSide u a) (ha : a ∈ hT.splitSide b v) (hbu : u ∈ hT.splitSide b v) :
    hT.splitSide v b ⊂ hT.splitSide u a := by
  refine ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · by_contra hx_not
    have hx' : x ∈ hT.splitSide a u := by rwa [← hT.compl_splitSide hua]
    have ha_on : a ∈ (hT.uniquePath v x).support :=
      (mem_support_of_splitSide_of_walk hT hua hv hx' (hT.uniquePath v x)).2
    have hv_on : v ∈ (hT.uniquePath a x).support :=
      (mem_support_of_splitSide_of_walk hT hvb.symm ha hx (hT.uniquePath a x)).2
    have hd1 := hT.dist_add_dist_eq_of_mem_uniquePath_support ha_on
    have hd2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hv_on
    rw [SimpleGraph.dist_comm (u := v) (v := a)] at hd1
    have hdist0 : T.dist a v = 0 := by omega
    have hav : a = v := hT.connected.dist_eq_zero_iff.mp hdist0
    exact hT.notMem_splitSide_of_adj hua (hav ▸ hv)
  · exact Set.disjoint_left.mp (hT.disjoint_splitSide hvb).symm hbu
      (hsub (hT.self_mem_splitSide u a))

end TreeAndSplitSide

/-! ### 2. Uniqueness of Efficient Tree Dominating Sets -/

section Uniqueness

private lemma exists_unique_in_closedNeighbor_of_card_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {D₀ D : Finset V}
    (hdist : ∀ u ∈ D₀, ∀ v ∈ D₀, u ≠ v → 3 ≤ T.dist u v)
    (hD : T.IsDominatingSet (D : Set V)) (hcard : D.card = D₀.card) :
    (∀ u ∈ D₀, (D ∩ T.closedNeighborFinset u).card = 1) ∧
      D = D₀.biUnion fun u ↦ D ∩ T.closedNeighborFinset u := by
  classical
  have hdisj : (D₀ : Set V).PairwiseDisjoint T.closedNeighborFinset :=
    hT.pairwise_disjoint_closedNeighborFinset_of_three_le_dist hdist
  have hdisj_inter : (D₀ : Set V).PairwiseDisjoint (fun u ↦ D ∩ T.closedNeighborFinset u) :=
    fun u hu v hv huv ↦ (hdisj hu hv huv).mono Finset.inter_subset_right Finset.inter_subset_right
  have hpos : ∀ u ∈ D₀, 1 ≤ (D ∩ T.closedNeighborFinset u).card := fun u _ ↦ by
    rw [Finset.one_le_card]
    by_cases huD : u ∈ D
    · exact ⟨u, Finset.mem_inter.mpr ⟨huD, (T.mem_closedNeighborFinset u u).mpr (Or.inl rfl)⟩⟩
    · obtain ⟨d, hdD, hud⟩ := hD u huD
      exact ⟨d, Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hdD,
        (T.mem_closedNeighborFinset u d).mpr (Or.inr hud)⟩⟩
  let U : Finset V := D₀.biUnion fun u ↦ D ∩ T.closedNeighborFinset u
  have hU_sub : U ⊆ D := Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_left
  have hU_card : U.card = ∑ u ∈ D₀, (D ∩ T.closedNeighborFinset u).card :=
    Finset.card_biUnion hdisj_inter
  have hsum_ge : D₀.card ≤ ∑ u ∈ D₀, (D ∩ T.closedNeighborFinset u).card :=
    (Finset.card_eq_sum_ones D₀).symm ▸ Finset.sum_le_sum hpos
  have hU_eq_D : U = D :=
    Finset.eq_of_subset_of_card_le hU_sub (by rw [hcard, hU_card]; exact hsum_ge)
  have hsum_eq : ∑ u ∈ D₀, (D ∩ T.closedNeighborFinset u).card = ∑ _u ∈ D₀, 1 := by
    rw [← hU_card, hU_eq_D, hcard, Finset.card_eq_sum_ones]
  have h1 : ∀ u ∈ D₀, (D ∩ T.closedNeighborFinset u).card = 1 := fun u hu ↦ by
    have hle : (D ∩ T.closedNeighborFinset u).card ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hrest := Finset.sum_le_sum (s := D₀.erase u)
        (fun w hw ↦ hpos w (Finset.mem_of_mem_erase hw))
      rw [Finset.sum_const, smul_eq_mul, mul_one,
        Finset.card_erase_of_mem hu] at hrest
      have hsplit := (Finset.add_sum_erase D₀ (fun w ↦ (D ∩ T.closedNeighborFinset w).card) hu)
      have hposD : 1 ≤ D₀.card := Finset.card_pos.mpr ⟨u, hu⟩
      rw [hsum_eq, Finset.sum_const, smul_eq_mul, mul_one] at hsplit
      omega
    exact le_antisymm hle (hpos u hu)
  exact ⟨h1, hU_eq_D.symm⟩

/-- **Unique efficient tree domination**: in a finite tree `T`, if `D₀` is a dominating set
containing all support vertices with pairwise distance at least `3` (`2 ≤ D₀.card`), then every
dominating set `D` of the same cardinality equals `D₀`. -/
theorem eq_of_isDominatingSet_card_eq_of_support_of_three_le_dist {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {D₀ D : Finset V}
    (hD₀ : T.IsDominatingSet (D₀ : Set V))
    (hsupp : ∀ u v : V, T.degree v = 1 → T.Adj u v → u ∈ D₀)
    (hdist : ∀ u ∈ D₀, ∀ v ∈ D₀, u ≠ v → 3 ≤ T.dist u v)
    (hD : T.IsDominatingSet (D : Set V)) (hcard : D.card = D₀.card) (h2 : 2 ≤ D₀.card) :
    D = D₀ := by
  classical
  let _ := hD₀
  have hV2 : 2 ≤ Fintype.card V := h2.trans (Finset.card_le_univ D₀)
  have hdeg2 : ∀ u ∈ D₀, 2 ≤ T.degree u := fun u hu ↦ by
    have h1 := hT.one_le_degree hV2 u
    by_contra hlt
    have hdeg1 : T.degree u = 1 := by omega
    obtain ⟨x, hux, _⟩ := degree_eq_one_iff_existsUnique_adj.mp hdeg1
    have hxD₀ : x ∈ D₀ := hsupp x u hdeg1 hux.symm
    have hdist1 : T.dist u x = 1 := dist_eq_one_iff_adj.mpr hux
    have := hdist u hu x hxD₀ hux.ne
    omega
  obtain ⟨hcard1, hD_union⟩ :=
    exists_unique_in_closedNeighbor_of_card_eq hT hdist hD hcard
  have hex_uniq : ∀ u ∈ D₀, ∃! d, d ∈ D ∩ T.closedNeighborFinset u := fun u hu ↦
    Finset.card_eq_one.mp (hcard1 u hu) |> fun ⟨d, hd⟩ ↦
      ⟨d, hd ▸ Finset.mem_singleton_self d, fun z hz ↦ Finset.mem_singleton.mp (hd ▸ hz)⟩
  let d : V → V := fun u ↦
    if hu : u ∈ D₀ then (hex_uniq u hu).choose else u
  have hd_mem : ∀ {u : V} (hu : u ∈ D₀),
      d u ∈ D ∩ T.closedNeighborFinset u := fun {u} hu ↦ by
    dsimp only [d]; simp only [hu, ↓reduceDIte]; exact (hex_uniq u hu).choose_spec.1
  have hd_eq : ∀ {u z : V} (hu : u ∈ D₀),
      z ∈ D ∩ T.closedNeighborFinset u → z = d u := fun {u z} hu hz ↦ by
    dsimp only [d]; simp only [hu, ↓reduceDIte]; exact (hex_uniq u hu).choose_spec.2 z hz
  have hno_diff : ∀ k : ℕ, ∀ u ∈ D₀, d u ≠ u →
      (Finset.univ.filter (· ∈ hT.splitSide u (d u))).card = k → False := by
    intro k
    induction k using Nat.strong_induction_on with | ind k ih =>
    intro u hu hdu hcard_eq
    have hmem_du := hd_mem hu
    rw [Finset.mem_inter, T.mem_closedNeighborFinset] at hmem_du
    have hadj_u : T.Adj u (d u) := hmem_du.2.resolve_left hdu
    have hdeg_u := hdeg2 u hu
    obtain ⟨p, hp_mem, hp_ne⟩ := Finset.exists_mem_ne
      (by rw [T.card_neighborFinset_eq_degree u]; omega : 1 < (T.neighborFinset u).card) (d u)
    have hup : T.Adj u p := (T.mem_neighborFinset u p).mp hp_mem
    have hp_notD : p ∉ D := fun hpD ↦ hp_ne (hd_eq hu (Finset.mem_inter.mpr
      ⟨hpD, (T.mem_closedNeighborFinset u p).mpr (Or.inr hup)⟩))
    obtain ⟨z, hzD, hpz⟩ := hD p hp_notD
    have hz_mem : z ∈ D₀.biUnion fun v ↦ D ∩ T.closedNeighborFinset v := by
      rw [← hD_union]; exact Finset.mem_coe.mp hzD
    obtain ⟨v, hvD₀, hzv⟩ := Finset.mem_biUnion.mp hz_mem
    obtain rfl : z = d v := hd_eq hvD₀ hzv
    have huv : u ≠ v := by
      rintro rfl
      exact hT.isAcyclic.cliqueFree_three ({u, p, d u} : Finset V) ⟨by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        exacts [absurd rfl hab, hup, hadj_u, hup.symm, absurd rfl hab, hpz,
          hadj_u.symm, hpz.symm, absurd rfl hab], by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hpz.ne]
        simp [hup.ne, hadj_u.ne]⟩
    have hdv_ne : d v ≠ v := by
      intro hdv_eq
      have hdist_le : T.dist u v ≤ 2 := by
        have h1 : T.dist u p = 1 := dist_eq_one_iff_adj.mpr hup
        have h2 : T.dist p v = 1 := dist_eq_one_iff_adj.mpr (hdv_eq ▸ hpz)
        have := hT.connected.dist_triangle (u := u) (v := p) (w := v)
        omega
      have := hdist u hu v hvD₀ huv
      omega
    have hmem_dv := hd_mem hvD₀
    have hdv_mem : d v ∈ T.closedNeighborFinset v := (Finset.mem_inter.mp hmem_dv).2
    have hdu_mem : d u ∈ T.closedNeighborFinset u := (Finset.mem_inter.mp (hd_mem hu)).2
    rw [Finset.mem_inter, T.mem_closedNeighborFinset] at hmem_dv
    have hadj_v : T.Adj v (d v) := hmem_dv.2.resolve_left hdv_ne
    have hdisj_uv := hT.pairwise_disjoint_closedNeighborFinset_of_three_le_dist hdist hu hvD₀ huv
    have hv_nedu : v ≠ d u := fun h ↦ Finset.disjoint_left.mp hdisj_uv
      (h ▸ hdu_mem) ((T.mem_closedNeighborFinset v v).mpr (Or.inl rfl))
    have hdu_nedv : d u ≠ d v := fun h ↦ Finset.disjoint_left.mp hdisj_uv hdu_mem (h ▸ hdv_mem)
    have hp_side : p ∈ hT.splitSide u (d u) := hT.mem_splitSide_of_adj_ne hadj_u hup hp_ne
    have hdv_side : d v ∈ hT.splitSide u (d u) :=
      mem_splitSide_of_adj_of_mem hT hadj_u hp_side hpz hdu_nedv.symm
    have hv_side : v ∈ hT.splitSide u (d u) :=
      mem_splitSide_of_adj_of_mem hT hadj_u hdv_side hadj_v.symm hv_nedu
    have hp_side_v : p ∈ hT.splitSide (d v) v :=
      hT.mem_splitSide_of_adj_ne hadj_v.symm hpz.symm (fun h ↦ by
        have : T.dist u v ≤ 1 := by rw [← h]; exact (dist_eq_one_iff_adj.mpr hup).le
        have := hdist u hu v hvD₀ huv
        omega)
    have hu_side_v : u ∈ hT.splitSide (d v) v :=
      mem_splitSide_of_adj_of_mem hT hadj_v.symm hp_side_v hup.symm huv
    have hdu_side_v : d u ∈ hT.splitSide (d v) v :=
      mem_splitSide_of_adj_of_mem hT hadj_v.symm hu_side_v hadj_u hv_nedu.symm
    have hssub : hT.splitSide v (d v) ⊂ hT.splitSide u (d u) :=
      splitSide_ssubset_of_adj hT hadj_u hadj_v hv_side hdv_side hdu_side_v hu_side_v
    have hflt_ssub : Finset.univ.filter (· ∈ hT.splitSide v (d v)) ⊂
        Finset.univ.filter (· ∈ hT.splitSide u (d u)) := by
      rw [Finset.ssubset_iff_of_subset (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hssub.1 hx)]
      obtain ⟨w, hw1, hw2⟩ := Set.not_subset.mp hssub.2
      exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1⟩,
        fun hw ↦ hw2 (Finset.mem_filter.mp hw).2⟩
    have hlt_k : (Finset.univ.filter (· ∈ hT.splitSide v (d v))).card < k := by
      rw [← hcard_eq]; exact Finset.card_lt_card hflt_ssub
    exact ih _ hlt_k v hvD₀ hdv_ne rfl
  have hD₀_sub_D : D₀ ⊆ D := fun u hu ↦ by
    have hdu_eq : d u = u := by
      by_contra hne
      exact hno_diff _ u hu hne rfl
    exact hdu_eq ▸ (Finset.mem_inter.mp (hd_mem hu)).1
  exact (Finset.eq_of_subset_of_card_le hD₀_sub_D hcard.le).symm

end Uniqueness

/-! ### 3. Pendant Paths, Path-Sprout Decomposition, and Spectral-Domination Path Lemma -/

section PendantAndSpectralPath

private lemma degree_pathGraph_le_one_iff {L : ℕ} (hL : 1 ≤ L) (k : Fin L) :
    (pathGraph L).degree k ≤ 1 ↔ k.val = 0 ∨ k.val = L - 1 := by
  constructor
  · intro hdeg
    by_contra hnot
    push Not at hnot
    have hk0 : 0 < k.val := Nat.pos_of_ne_zero hnot.1
    have hkl : k.val + 1 < L := by omega
    let a : Fin L := ⟨k.val - 1, by omega⟩
    let b : Fin L := ⟨k.val + 1, hkl⟩
    have hab : a ≠ b := fun h ↦ by simp [a, b, Fin.ext_iff] at h
    have ha : (pathGraph L).Adj k a := pathGraph_adj.mpr (Or.inr (by simp [a]; omega))
    have hb : (pathGraph L).Adj k b := pathGraph_adj.mpr (Or.inl (by simp [b]))
    have hsub : {a, b} ⊆ (pathGraph L).neighborFinset k := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact (mem_neighborFinset _ _ _).mpr ha
      · rw [Finset.mem_singleton.mp hx]; exact (mem_neighborFinset _ _ _).mpr hb
    have h2 := (Finset.card_pair hab).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq ((pathGraph L).card_neighborFinset_eq_degree k))
    omega
  · intro h
    have hsub : (pathGraph L).neighborFinset k ⊆
        Finset.univ.filter fun j : Fin L ↦
          if k.val = 0 then j.val = 1 else j.val = k.val - 1 := fun j hj ↦ by
      rw [mem_neighborFinset, pathGraph_adj] at hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      split_ifs with h0
      · rcases hj with hj1 | hj2 <;> omega
      · have hkl : k.val = L - 1 := h.resolve_left h0
        rcases hj with hj1 | hj2 <;> omega
    have hfilt_le : (Finset.univ.filter fun j : Fin L ↦
        if k.val = 0 then j.val = 1 else j.val = k.val - 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      split_ifs at ha hb <;> exact Fin.ext (by omega)
    rw [← (pathGraph L).card_neighborFinset_eq_degree k]
    exact (Finset.card_le_card hsub).trans hfilt_le

/-- Enumerate a pendant branch `hT.splitSide c b` (`T.Adj b c`) in which every vertex has degree
`≤ 2` as an injective path `z : Fin L → V` (`1 ≤ L`) starting at `c`. -/
theorem exists_pendantPath_enum {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {b c : V} (hadj : T.Adj b c)
    (hdeg : ∀ x ∈ hT.splitSide c b, T.degree x ≤ 2) :
    ∃ (L : ℕ) (hL : 1 ≤ L) (z : Fin L → V),
      Function.Injective z ∧ Set.range z = hT.splitSide c b ∧ z ⟨0, hL⟩ = c ∧
      (∀ i j : Fin L, T.Adj (z i) (z j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      (∀ (i : Fin L) (y : V), T.Adj (z i) y →
        (i.val = 0 ∧ y = b) ∨
        ∃ j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ y = z j) := by
  classical
  let P := T.induce (hT.splitSide c b)
  let L := Fintype.card (hT.splitSide c b)
  have hL : 1 ≤ L := Fintype.card_pos_iff.mpr ⟨⟨c, hT.self_mem_splitSide c b⟩⟩
  have hPT : P.IsTree := isTree_induce_splitSide hT hadj.symm
  have hPdeg : ∀ x : hT.splitSide c b, P.degree x ≤ 2 := fun x ↦ by
    have hinj : Function.Injective (Subtype.val : hT.splitSide c b → V) := Subtype.val_injective
    have hle : P.degree x ≤ T.degree x.1 := by
      rw [← P.card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree]
      have himg : (P.neighborFinset x).image Subtype.val ⊆ T.neighborFinset x.1 := fun y hy ↦ by
        obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
        exact (T.mem_neighborFinset _ _).mpr ((P.mem_neighborFinset _ _).mp hy')
      rw [← Finset.card_image_of_injective _ hinj]
      exact Finset.card_le_card himg
    exact hle.trans (hdeg x.1 x.2)
  obtain ⟨φ₀⟩ := hPT.nonempty_iso_pathGraph_of_degree_le_two hPdeg
  let c₀ : hT.splitSide c b := ⟨c, hT.self_mem_splitSide c b⟩
  have hc_deg : P.degree c₀ ≤ 1 := by
    have hsub : (P.neighborFinset c₀).image Subtype.val ⊆ (T.neighborFinset c).erase b :=
      fun y hy ↦ by
        obtain ⟨⟨y', hy'⟩, hy_nb, rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_erase.mpr ⟨fun h ↦ hT.notMem_splitSide_of_adj hadj.symm (h ▸ hy'), ?_⟩
        exact (T.mem_neighborFinset _ _).mpr ((P.mem_neighborFinset _ _).mp hy_nb)
    have hcard_le := (Finset.card_image_of_injective (P.neighborFinset c₀) Subtype.val_injective)
      ▸ Finset.card_le_card hsub
    rw [P.card_neighborFinset_eq_degree, Finset.card_erase_of_mem
      ((T.mem_neighborFinset c b).mpr hadj.symm), T.card_neighborFinset_eq_degree] at hcard_le
    have := hdeg c (hT.self_mem_splitSide c b)
    omega
  have hc_end : (φ₀ c₀).val = 0 ∨ (φ₀ c₀).val = L - 1 :=
    (degree_pathGraph_le_one_iff hL (φ₀ c₀)).mp (φ₀.degree_eq c₀ ▸ hc_deg)
  let φ : P ≃g pathGraph L :=
    if (φ₀ c₀).val = 0 then φ₀ else φ₀.trans (TauCeti.pathGraphRevIso L)
  have hφc : φ c₀ = ⟨0, hL⟩ := by
    dsimp only [φ]
    split_ifs with h0
    · exact Fin.ext h0
    · have hlast := hc_end.resolve_left h0
      simp only [RelIso.trans_apply, TauCeti.pathGraphRevIso_apply]
      refine Fin.ext ?_
      change (Fin.rev (φ₀ c₀)).val = 0
      rw [Fin.val_rev, hlast]
      dsimp only [L]
      omega
  let z : Fin L → V := fun i ↦ (φ.symm i).1
  refine ⟨L, hL, z, fun i j h ↦ φ.symm.injective (Subtype.ext h), ?_, ?_, ?_, ?_⟩
  · ext x
    refine ⟨?_, fun hx ↦ ⟨φ ⟨x, hx⟩, by simp [z]⟩⟩
    rintro ⟨i, rfl⟩
    exact (φ.symm i).2
  · simp [z, ← hφc, c₀]
  · intro i j
    change P.Adj (φ.symm i) (φ.symm j) ↔ _
    rw [φ.symm.map_rel_iff, pathGraph_adj]
  · intro i y hiy
    by_cases hy : y ∈ hT.splitSide c b
    · right
      refine ⟨φ ⟨y, hy⟩, ?_, by simp [z]⟩
      have hadjP : P.Adj (φ.symm i) ⟨y, hy⟩ := hiy
      have := φ.map_rel_iff.mpr hadjP
      rw [φ.apply_symm_apply, pathGraph_adj] at this
      exact this
    · left
      have hy' : y ∈ hT.splitSide b c := by rwa [← hT.compl_splitSide hadj.symm]
      obtain ⟨hzc, rfl⟩ := hT.eq_endpoints_of_adj_of_mem_splitSide hadj.symm hiy (φ.symm i).2 hy'
      refine ⟨?_, rfl⟩
      have hi0 : i = ⟨0, hL⟩ := by
        rw [← hφc]
        exact (φ.symm_apply_eq (x := i) (y := c₀)).mp (Subtype.ext hzc)
      simp [hi0]

private lemma degree_last_of_pendantPath {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {b : V} {L : ℕ} (hL : 1 ≤ L) {z : Fin L → V}
    (hnb : ∀ (i : Fin L) (y : V), T.Adj (z i) y →
      (i.val = 0 ∧ y = b) ∨ ∃ j : Fin L, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ y = z j)
    (hadj0 : T.Adj b (z ⟨0, hL⟩))
    (hadj_path : ∀ i j : Fin L, T.Adj (z i) (z j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    T.degree (z ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩) = 1 := by
  let l : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
  rw [degree_eq_one_iff_existsUnique_adj]
  by_cases hL1 : L = 1
  · have h0 : z l = z ⟨0, hL⟩ := by congr 1; exact Fin.ext (by simp [l, hL1])
    refine ⟨b, h0 ▸ hadj0.symm, fun y hy ↦ ?_⟩
    have hl0 : l.val = 0 := by simp [l, hL1]
    rcases hnb l y hy with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
    · rfl
    · omega
  · have h2 : 2 ≤ L := by omega
    let prev : Fin L := ⟨L - 2, by omega⟩
    have hadj_prev : T.Adj (z l) (z prev) :=
      (hadj_path l prev).mpr (Or.inr (by simp [l, prev]; omega))
    refine ⟨z prev, hadj_prev, fun y hy ↦ ?_⟩
    rcases hnb l y hy with ⟨hl0, rfl⟩ | ⟨j, hj, rfl⟩
    · simp [l] at hl0; omega
    · rcases hj with h1 | h2'
      · simp [l] at h1; omega
      · congr 1; exact Fin.ext (by simp [l, prev] at h2' ⊢; omega)

/-- Two distinct pendant paths attached to a branching vertex `b` (`3 ≤ T.degree b`) exhibit `T`
as `(T.induce S).attachTwoPaths ⟨b, hb⟩ s t` where `(T.induce S).IsTree` and `Nontrivial S`. -/
theorem iso_attachTwoPaths_of_two_pendant {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {b c₁ c₂ : V} (hc₁ : T.Adj b c₁) (hc₂ : T.Adj b c₂)
    (hc12 : c₁ ≠ c₂) {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {z₁ : Fin s → V} {z₂ : Fin t → V}
    (hz₁_inj : Function.Injective z₁) (hz₁_range : Set.range z₁ = hT.splitSide c₁ b)
    (hz₁_zero : z₁ ⟨0, hs⟩ = c₁)
    (hz₁_adj : ∀ i j : Fin s, T.Adj (z₁ i) (z₁ j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hz₁_nb : ∀ (i : Fin s) (y : V), T.Adj (z₁ i) y →
      (i.val = 0 ∧ y = b) ∨ ∃ j : Fin s, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ y = z₁ j)
    (hz₂_inj : Function.Injective z₂) (hz₂_range : Set.range z₂ = hT.splitSide c₂ b)
    (hz₂_zero : z₂ ⟨0, ht⟩ = c₂)
    (hz₂_adj : ∀ i j : Fin t, T.Adj (z₂ i) (z₂ j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (hz₂_nb : ∀ (i : Fin t) (y : V), T.Adj (z₂ i) y →
      (i.val = 0 ∧ y = b) ∨ ∃ j : Fin t, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ y = z₂ j)
    (hdeg_b : 3 ≤ T.degree b) :
    let S : Set V := {x : V | x ∉ hT.splitSide c₁ b ∧ x ∉ hT.splitSide c₂ b}
    ∃ (hb : b ∈ S), (T.induce S).IsTree ∧ Nontrivial S ∧
      Nonempty (T ≃g (T.induce S).attachTwoPaths ⟨b, hb⟩ s t) := by
  classical
  let S : Set V := {x : V | x ∉ hT.splitSide c₁ b ∧ x ∉ hT.splitSide c₂ b}
  have hbS : b ∈ S :=
    ⟨hT.notMem_splitSide_of_adj hc₁.symm, hT.notMem_splitSide_of_adj hc₂.symm⟩
  have hdisj12 : Disjoint (hT.splitSide c₁ b) (hT.splitSide c₂ b) := by
    have hch1 : hT.IsChild b b c₁ := ⟨hc₁, hT.isAncestor_root b c₁⟩
    have hch2 : hT.IsChild b b c₂ := ⟨hc₂, hT.isAncestor_root b c₂⟩
    exact hT.disjoint_sector_of_isChild_ne hch1 hch2 hc12
  have hH : (T.induce S).IsTree := isTree_induce_of_uniquePath_mem hT ⟨b, hbS⟩
    fun x hx y hy z hz ↦ by
      have hx1 : x ∈ hT.splitSide b c₁ := by rw [← hT.compl_splitSide hc₁.symm]; exact hx.1
      have hy1 : y ∈ hT.splitSide b c₁ := by rw [← hT.compl_splitSide hc₁.symm]; exact hy.1
      have hx2 : x ∈ hT.splitSide b c₂ := by rw [← hT.compl_splitSide hc₂.symm]; exact hx.2
      have hy2 : y ∈ hT.splitSide b c₂ := by rw [← hT.compl_splitSide hc₂.symm]; exact hy.2
      have hz1 := uniquePath_mem_splitSide hT hc₁ hx1 hy1 z hz
      have hz2 := uniquePath_mem_splitSide hT hc₂ hx2 hy2 z hz
      rw [← hT.compl_splitSide hc₁.symm] at hz1; rw [← hT.compl_splitSide hc₂.symm] at hz2
      exact ⟨hz1, hz2⟩
  have hS_nontriv : Nontrivial S := by
    have hlt : ({c₁, c₂} : Finset V).card < (T.neighborFinset b).card := by
      rw [Finset.card_pair hc12, T.card_neighborFinset_eq_degree b]; omega
    obtain ⟨w, hw_nb, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not
    have hbw : T.Adj b w := (T.mem_neighborFinset b w).mp hw_nb
    have hwS : w ∈ S :=
      ⟨fun hw1 ↦ hw_not.1 (hT.eq_endpoints_of_adj_of_mem_splitSide hc₁ hbw
          (hT.self_mem_splitSide b c₁) hw1).2,
       fun hw2 ↦ hw_not.2 (hT.eq_endpoints_of_adj_of_mem_splitSide hc₂ hbw
          (hT.self_mem_splitSide b c₂) hw2).2⟩
    exact ⟨⟨⟨b, hbS⟩, ⟨w, hwS⟩, fun h ↦ hbw.ne (congrArg Subtype.val h)⟩⟩
  let mkEquiv : ∀ {c : V} {k : ℕ} {z : Fin k → V}, Function.Injective z →
      Set.range z = hT.splitSide c b → Fin k ≃ hT.splitSide c b := fun {_ _ z} hinj hrng ↦
    Equiv.ofBijective (fun i ↦ ⟨z i, hrng.le ⟨i, rfl⟩⟩)
      ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
        fun ⟨x, hx⟩ ↦ let ⟨i, hi⟩ := hrng.ge hx; ⟨i, Subtype.ext hi⟩⟩
  let e1 := mkEquiv hz₁_inj hz₁_range
  let e2 := mkEquiv hz₂_inj hz₂_range
  let toFun : V → S ⊕ Fin s ⊕ Fin t := fun x ↦
    if hx1 : x ∈ hT.splitSide c₁ b then .inr (.inl (e1.symm ⟨x, hx1⟩))
    else if hx2 : x ∈ hT.splitSide c₂ b then .inr (.inr (e2.symm ⟨x, hx2⟩))
    else .inl ⟨x, hx1, hx2⟩
  let invFun : S ⊕ Fin s ⊕ Fin t → V := fun
    | .inl x => x.1 | .inr (.inl i) => z₁ i | .inr (.inr j) => z₂ j
  have hleft : ∀ x, invFun (toFun x) = x := fun x ↦ by
    dsimp only [toFun, invFun]; split_ifs with h1 h2
    · exact congrArg Subtype.val (e1.apply_symm_apply ⟨x, h1⟩)
    · exact congrArg Subtype.val (e2.apply_symm_apply ⟨x, h2⟩)
    · rfl
  have hright : ∀ y, toFun (invFun y) = y := by
    rintro (⟨x, hx1, hx2⟩ | i | j)
    · simp [toFun, invFun, hx1, hx2]
    · have hi1 : z₁ i ∈ hT.splitSide c₁ b := hz₁_range.le ⟨i, rfl⟩
      simp only [invFun, toFun, hi1, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inl) (e1.symm_apply_apply i)
    · have hj2 : z₂ j ∈ hT.splitSide c₂ b := hz₂_range.le ⟨j, rfl⟩
      have hj1 : z₂ j ∉ hT.splitSide c₁ b := Set.disjoint_left.mp hdisj12.symm hj2
      simp only [invFun, toFun, hj1, hj2, ↓reduceDIte]
      exact congrArg (Sum.inr ∘ Sum.inr) (e2.symm_apply_apply j)
  have hedge : ∀ {c : V} {k : ℕ} (hk : 1 ≤ k) {z : Fin k → V}, T.Adj b c →
      Set.range z = hT.splitSide c b → z ⟨0, hk⟩ = c →
      (∀ (i : Fin k) (y : V), T.Adj (z i) y → (i.val = 0 ∧ y = b) ∨
        ∃ j : Fin k, (i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧ y = z j) →
      ∀ (x : S) (j : Fin k), x.1 ∉ hT.splitSide c b →
        ((x.1 = b ∧ j.val = 0) ↔ T.Adj x.1 (z j)) := by
    intro c k hk z hc hrng h0 hnb x j hx_not
    refine ⟨fun ⟨hxb, hj0⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hxb, show j = ⟨0, hk⟩ from Fin.ext hj0, h0]; exact hc
    · rcases hnb j x.1 h.symm with ⟨hj0, hxb⟩ | ⟨r, _, hr⟩
      · exact ⟨hxb, hj0⟩
      · exact absurd (hr ▸ hrng.le ⟨r, rfl⟩) hx_not
  refine ⟨hbS, hH, hS_nontriv, ⟨{
    toEquiv := ⟨toFun, invFun, hleft, hright⟩
    map_rel_iff' := by
      intro a b'
      change ((T.induce S).attachTwoPaths ⟨b, hbS⟩ s t).Adj (toFun a) (toFun b') ↔ T.Adj a b'
      conv_rhs => rw [← hleft a, ← hleft b']
      rcases ha : toFun a with x | (i | i) <;> rcases hb' : toFun b' with y | (j | j)
      · simp [invFun]
      · simpa [invFun, attachTwoPaths_adj, Subtype.ext_iff] using
          hedge hs hc₁ hz₁_range hz₁_zero hz₁_nb x j x.2.1
      · simpa [invFun, attachTwoPaths_adj, Subtype.ext_iff] using
          hedge ht hc₂ hz₂_range hz₂_zero hz₂_nb x j x.2.2
      · simpa [invFun, attachTwoPaths_adj, Subtype.ext_iff, T.adj_comm] using
          hedge hs hc₁ hz₁_range hz₁_zero hz₁_nb y i y.2.1
      · simp only [invFun, attachTwoPaths_adj, pathGraph_adj, hz₁_adj]
      · simp only [invFun, attachTwoPaths_adj, false_iff]; intro h
        rcases hz₁_nb i (z₂ j) h with ⟨_, hzb⟩ | ⟨k, _, hk⟩
        · exact hT.notMem_splitSide_of_adj hc₂.symm (hzb ▸ hz₂_range.le ⟨j, rfl⟩)
        · exact Set.disjoint_left.mp hdisj12 (hk ▸ hz₁_range.le ⟨k, rfl⟩)
            (hz₂_range.le ⟨j, rfl⟩)
      · simpa [invFun, attachTwoPaths_adj, Subtype.ext_iff, T.adj_comm] using
          hedge ht hc₂ hz₂_range hz₂_zero hz₂_nb y i y.2.2
      · simp only [invFun, attachTwoPaths_adj, false_iff]; intro h
        rcases hz₂_nb i (z₁ j) h with ⟨_, hzb⟩ | ⟨k, _, hk⟩
        · exact hT.notMem_splitSide_of_adj hc₁.symm (hzb ▸ hz₁_range.le ⟨j, rfl⟩)
        · exact Set.disjoint_left.mp hdisj12 (hz₁_range.le ⟨j, rfl⟩)
            (hk ▸ hz₂_range.le ⟨k, rfl⟩)
      · simp only [invFun, attachTwoPaths_adj, pathGraph_adj, hz₂_adj] }⟩⟩

/-- Repeatedly moving `k` vertices (`1 ≤ k ≤ s ≤ t`) from the shorter pendant path to the
longer pendant path in `G.attachTwoPaths v s t` strictly decreases the spectral radius. -/
theorem adjSpectralRadius_attachTwoPaths_sub_add_lt {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (v : V) :
    ∀ (k : ℕ) {s t : ℕ}, 1 ≤ k → k ≤ s → s ≤ t →
      (G.attachTwoPaths v (s - k) (t + k)).adjSpectralRadius <
        (G.attachTwoPaths v s t).adjSpectralRadius
  | 0, _, _, hk, _, _ => absurd hk (by omega)
  | 1, s, t, _, hs, hst => by simpa using hG.adjSpectralRadius_attachTwoPaths_lt v hs hst
  | k + 2, s, t, _, hks, hst => by
    have ih := adjSpectralRadius_attachTwoPaths_sub_add_lt hG v (k + 1) (by omega) (by omega) hst
    have hstep := hG.adjSpectralRadius_attachTwoPaths_lt v (s := s - (k + 1)) (t := t + (k + 1))
      (by omega) (by omega)
    rw [show s - (k + 1) - 1 = s - (k + 2) by omega,
      show t + (k + 1) + 1 = t + (k + 2) by omega] at hstep
    exact hstep.trans ih

/-- Every half-open interval `[a, b)` in `pathGraph m` is dominated by a subset `A ⊆ [a, b)` of
cardinality at most `(b - a + 2) / 3`. -/
theorem exists_fin_interval_dominating {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    ∃ A : Finset (Fin m), A.card ≤ (b - a + 2) / 3 ∧
      (∀ x ∈ A, a ≤ x.val ∧ x.val < b) ∧
      ∀ j : Fin m, a ≤ j.val → j.val < b →
        ∃ x ∈ A, x = j ∨ (pathGraph m).Adj j x := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · refine ⟨∅, Nat.zero_le _, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx),
      fun j _ hj ↦ False.elim (Nat.not_lt_zero _ hj)⟩
  let A : Finset (Fin m) :=
    (Finset.range ((b - a + 2) / 3)).image fun i ↦ ⟨min (a + 3 * i + 1) (b - 1), by omega⟩
  refine ⟨A, Finset.card_image_le.trans_eq (Finset.card_range _), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range] at hi; dsimp only; omega
  · intro j hja hjb
    let x : Fin m := ⟨min (a + 3 * ((j.val - a) / 3) + 1) (b - 1), by omega⟩
    refine ⟨x, Finset.mem_image.mpr ⟨(j.val - a) / 3, Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    by_cases hxj : x = j
    · exact Or.inl hxj
    · right; rw [pathGraph_adj]
      have hne : j.val ≠ x.val := fun h ↦ hxj (Fin.ext h).symm
      dsimp only [x] at hne ⊢; omega

private lemma attachTwoPaths_move_leaf_dominationNumber_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (v : V) {s t : ℕ} (hs : 1 ≤ s) :
    (G.attachTwoPaths v (s - 1) (t + 1)).dominationNumber ≤
      (G.attachTwoPaths v s t).dominationNumber + 1 := by
  classical
  let G₀ := G.attachTwoPaths v s t
  let G₁ := G.attachTwoPaths v (s - 1) (t + 1)
  obtain ⟨D, hD, hcard⟩ := G₀.exists_isDominatingSet_card_eq_dominationNumber
  let mapV : V ⊕ Fin s ⊕ Fin t → V ⊕ Fin (s - 1) ⊕ Fin (t + 1) := fun
    | .inl w => .inl w
    | .inr (.inl i) =>
      if hi : i.val < s - 1 then .inr (.inl ⟨i.val, hi⟩)
      else if hs1 : s = 1 then .inl v else .inr (.inl ⟨s - 2, by omega⟩)
    | .inr (.inr j) => .inr (.inr ⟨j.val, by omega⟩)
  let tip : V ⊕ Fin (s - 1) ⊕ Fin (t + 1) := .inr (.inr ⟨t, Nat.lt_succ_self t⟩)
  let D' : Finset (V ⊕ Fin (s - 1) ⊕ Fin (t + 1)) := insert tip (D.image mapV)
  let preMap : V ⊕ Fin (s - 1) ⊕ Fin (t + 1) → V ⊕ Fin s ⊕ Fin t := fun
    | .inl u => .inl u
    | .inr (.inl i) => .inr (.inl ⟨i.val, by omega⟩)
    | .inr (.inr j) => if hj : j.val < t then .inr (.inr ⟨j.val, hj⟩) else .inl v
  have hD'_dom : G₁.IsDominatingSet (D' : Set (V ⊕ Fin (s - 1) ⊕ Fin (t + 1))) := fun w hw ↦ by
    have hmem_D' : ∀ y, y ∈ D → mapV y ∈ D' := fun y hy ↦
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
    have htip_ne : w ≠ tip := fun h ↦ hw (h ▸ Finset.mem_insert_self _ _)
    have hmap_pre : mapV (preMap w) = w := by
      rcases w with u | (i | j)
      · rfl
      · simp [preMap, mapV, i.isLt]
      · have hj : j.val < t := by
          have := j.isLt; have hjt : j.val ≠ t := fun h ↦ htip_ne (by congr 2; exact Fin.ext h)
          omega
        simp [preMap, mapV, hj]
    have hpre_notD : preMap w ∉ D := fun h ↦ hw (hmap_pre ▸ hmem_D' _ h)
    obtain ⟨d, hdD, hpre_d⟩ := hD (preMap w) hpre_notD
    have hdD' : mapV d ∈ (D' : Set _) := Finset.mem_coe.mpr (hmem_D' d (Finset.mem_coe.mp hdD))
    by_cases hd_eq : d = .inr (.inl ⟨s - 1, by omega⟩)
    · have hadj : G₀.Adj (preMap w) (.inr (.inl ⟨s - 1, by omega⟩)) := hd_eq ▸ hpre_d
      rcases w with u | (i | j)
      · simp only [preMap, G₀, attachTwoPaths_adj] at hadj
        obtain ⟨rfl, hs1⟩ := hadj
        exact (hw (by simpa [mapV, hd_eq, show s = 1 by omega] using hdD')).elim
      · simp only [preMap, G₀, attachTwoPaths_adj, pathGraph_adj] at hadj
        rcases hadj with h1 | h2
        · have hs1 : s ≠ 1 := by omega
          have hi : i = ⟨s - 2, by omega⟩ := Fin.ext (by change i.val = s - 2; omega)
          have hmap_d : mapV d = .inr (.inl ⟨s - 2, by omega⟩) := by simp [mapV, hd_eq, hs1]
          exact (hw (hi ▸ hmap_d ▸ hdD')).elim
        · have := i.isLt; omega
      · have hj : j.val < t := by
          have := j.isLt; have hjt : j.val ≠ t := fun h ↦ htip_ne (by congr 2; exact Fin.ext h)
          omega
        simp [preMap, hj, G₀] at hadj
    · refine ⟨mapV d, hdD', ?_⟩
      have hd_lt : ∀ i : Fin s, d = .inr (.inl i) → i.val < s - 1 := fun i hi ↦ by
        by_contra hge
        have : i = ⟨s - 1, by omega⟩ := Fin.ext (by change i.val = s - 1; have := i.isLt; omega)
        exact hd_eq (hi.trans (congrArg (Sum.inr ∘ Sum.inl) this))
      rcases w with u | (i | j) <;> rcases d with v' | (i' | j')
      · simpa [preMap, G₀, G₁, mapV] using hpre_d
      · simpa [preMap, G₀, G₁, mapV, hd_lt i' rfl] using hpre_d
      · simpa [preMap, G₀, G₁, mapV] using hpre_d
      · simpa [preMap, G₀, G₁, mapV, i.isLt] using hpre_d
      · simp only [preMap, G₀, attachTwoPaths_adj, pathGraph_adj] at hpre_d
        simp only [G₁, mapV, hd_lt i' rfl, ↓reduceDIte, attachTwoPaths_adj, pathGraph_adj]
        exact hpre_d
      · simp [preMap, G₀] at hpre_d
      · have hj : j.val < t := by
          have := j.isLt; have hjt : j.val ≠ t := fun h ↦ htip_ne (by congr 2; exact Fin.ext h)
          omega
        simpa [preMap, hj, G₀, G₁, mapV] using hpre_d
      · have hj : j.val < t := by
          have := j.isLt; have hjt : j.val ≠ t := fun h ↦ htip_ne (by congr 2; exact Fin.ext h)
          omega
        simp [preMap, hj, G₀] at hpre_d
      · have hj : j.val < t := by
          have := j.isLt; have hjt : j.val ≠ t := fun h ↦ htip_ne (by congr 2; exact Fin.ext h)
          omega
        simp only [preMap, hj, G₀, attachTwoPaths_adj, pathGraph_adj] at hpre_d
        simpa [G₁, mapV, pathGraph_adj] using hpre_d
  exact (G₁.dominationNumber_le_of_isDominatingSet hD'_dom).trans
    ((Finset.card_insert_le _ _).trans (by
      rw [← hcard]; exact Nat.add_le_add_right Finset.card_image_le 1))

/-- **Spectral-domination path lemma**: every tree `T` on `n` vertices with
`T.dominationNumber ≤ γ ≤ (n + 2) / 3` can be transformed into a tree `T'` on `Fin n` with
`T'.dominationNumber = γ` and `T'.adjSpectralRadius ≤ T.adjSpectralRadius`. -/
theorem exists_isTree_dominationNumber_eq_and_adjSpectralRadius_le {n γ : ℕ} {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : Fintype.card V = n)
    (hγ_lo : T.dominationNumber ≤ γ) (hγ_hi : γ ≤ (n + 2) / 3) :
    ∃ (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
      T'.IsTree ∧ T'.dominationNumber = γ ∧ T'.adjSpectralRadius ≤ T.adjSpectralRadius := by
  classical
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let T₀ : SimpleGraph (Fin n) := T.comap e.symm
  let iso : T ≃g T₀ := ⟨e, fun {x y} ↦ by simp [T₀]⟩
  suffices hfin : ∀ (m : ℕ) (S : SimpleGraph (Fin n)) [DecidableRel S.Adj], S.IsTree →
      S.dominationNumber ≤ γ →
      (Finset.univ.filter fun H : SimpleGraph (Fin n) ↦
        H.IsTree ∧ H.adjSpectralRadius < S.adjSpectralRadius).card = m →
      ∃ (T' : SimpleGraph (Fin n)) (_ : DecidableRel T'.Adj),
        T'.IsTree ∧ T'.dominationNumber = γ ∧ T'.adjSpectralRadius ≤ S.adjSpectralRadius by
    obtain ⟨T', dT', hT', hdom', hρ'⟩ :=
      hfin _ T₀ (iso.isTree_iff.mp hT) (iso.dominationNumber_eq ▸ hγ_lo) rfl
    exact ⟨T', dT', hT', hdom', hρ'.trans_eq iso.adjSpectralRadius_eq.symm⟩
  intro m
  induction m using Nat.strong_induction_on with | ind m ih =>
  intro S _ hS hSdom hfilt
  rcases eq_or_lt_of_le hSdom with hEq | hLt
  · exact ⟨S, inferInstance, hS, hEq, le_rfl⟩
  · have hlt_path : S.dominationNumber < (pathGraph n).dominationNumber := by
      rw [dominationNumber_pathGraph]; exact hLt.trans_le hγ_hi
    have hnot_path : ¬ Nonempty (S ≃g pathGraph n) := fun ⟨ψ⟩ ↦ hlt_path.ne ψ.dominationNumber_eq
    have hB_ex : ∃ r : Fin n, 3 ≤ S.degree r := by
      by_contra hno; push Not at hno
      have h_iso := hS.nonempty_iso_pathGraph_of_degree_le_two fun x ↦ by have := hno x; omega
      rw [Fintype.card_fin] at h_iso; exact hnot_path h_iso
    let B : Finset (Fin n) := Finset.univ.filter fun v ↦ 3 ≤ S.degree v
    obtain ⟨r, hr⟩ := hB_ex
    obtain ⟨b, hbB, hbmax⟩ := B.exists_max_image (fun v ↦ S.dist r v)
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    have hdeg_b : 3 ≤ S.degree b := (Finset.mem_filter.mp hbB).2
    let par : Fin n := hS.treeParent r b
    have hchild_pendant : ∀ c : Fin n, S.Adj b c → c ≠ par →
        ∀ x ∈ hS.splitSide c b, S.degree x ≤ 2 := fun c hbc hc_par x hx ↦ by
      have hc_child : hS.IsChild r b c := by
        rcases (hS.adj_iff_isChild_or_isChild (o := r)).mp hbc with h1 | h2
        · exact h1
        · exact absurd ((hS.treeParent_eq_iff h2.ne_root).mpr h2).symm hc_par
      have hr_side : r ∈ hS.splitSide b c := by
        by_contra hr_not
        have hrc : r ∈ hS.splitSide c b := by rwa [← hS.compl_splitSide hbc]
        have hd1 := hS.dist_add_dist_eq_of_mem_uniquePath_support hrc
        have hd2 := hS.isAncestor_iff_dist_add_dist_eq.mp hc_child.isAncestor
        rw [SimpleGraph.dist_comm (u := b) (v := r),
          SimpleGraph.dist_comm (u := c) (v := r), dist_eq_one_iff_adj.mpr hbc] at hd1
        rw [dist_eq_one_iff_adj.mpr hbc] at hd2; omega
      have hx_anc : hS.IsAncestor r c x :=
        (mem_support_of_splitSide_of_walk hS hbc hr_side hx (hS.uniquePath r x)).2
      have hdist_lt : S.dist r b < S.dist r x := by
        have := hS.isAncestor_iff_dist_add_dist_eq.mp hc_child.isAncestor
        have := hS.isAncestor_iff_dist_add_dist_eq.mp hx_anc
        have := dist_eq_one_iff_adj.mpr hbc; omega
      by_contra h3
      exact absurd (hbmax x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)) (by omega)
    have hnb_card : 2 ≤ ((S.neighborFinset b).erase par).card := by
      have hcard_le := Finset.pred_card_le_card_erase (s := S.neighborFinset b) (a := par)
      rw [S.card_neighborFinset_eq_degree b] at hcard_le; omega
    obtain ⟨c₁, hc₁_mem, c₂, hc₂_mem, hc12⟩ := Finset.one_lt_card.mp (by omega :
      1 < ((S.neighborFinset b).erase par).card)
    rw [Finset.mem_erase, S.mem_neighborFinset] at hc₁_mem hc₂_mem
    obtain ⟨L₁, hL₁, z₁, hz₁_inj, hz₁_range, hz₁_zero, hz₁_adj, hz₁_nb⟩ :=
      exists_pendantPath_enum hS hc₁_mem.2 (hchild_pendant c₁ hc₁_mem.2 hc₁_mem.1)
    obtain ⟨L₂, hL₂, z₂, hz₂_inj, hz₂_range, hz₂_zero, hz₂_adj, hz₂_nb⟩ :=
      exists_pendantPath_enum hS hc₂_mem.2 (hchild_pendant c₂ hc₂_mem.2 hc₂_mem.1)
    wlog h12 : L₁ ≤ L₂ generalizing c₁ c₂ L₁ L₂
    · exact this c₂ hc₂_mem c₁ hc₁_mem hc12.symm L₂ hL₂ z₂ hz₂_inj hz₂_range hz₂_zero hz₂_adj
        hz₂_nb L₁ hL₁ z₁ hz₁_inj hz₁_range hz₁_zero hz₁_adj hz₁_nb (by omega)
    obtain ⟨hbS, hH, hNontriv, ⟨ψ⟩⟩ := iso_attachTwoPaths_of_two_pendant hS hc₁_mem.2 hc₂_mem.2
      hc12 hL₁ hL₂ hz₁_inj hz₁_range hz₁_zero hz₁_adj hz₁_nb hz₂_inj hz₂_range hz₂_zero
      hz₂_adj hz₂_nb hdeg_b
    let b₀ : {x : Fin n | x ∉ hS.splitSide c₁ b ∧ x ∉ hS.splitSide c₂ b} := ⟨b, hbS⟩
    let H := S.induce {x : Fin n | x ∉ hS.splitSide c₁ b ∧ x ∉ hS.splitSide c₂ b}
    let G₁ := H.attachTwoPaths b₀ (L₁ - 1) (L₂ + 1)
    have hG₁_card : Fintype.card
        ({x : Fin n | x ∉ hS.splitSide c₁ b ∧ x ∉ hS.splitSide c₂ b} ⊕
          Fin (L₁ - 1) ⊕ Fin (L₂ + 1)) = n := by
      have h1 := Fintype.card_congr ψ.toEquiv
      simp only [Fintype.card_fin, Fintype.card_sum] at h1 ⊢; omega
    let e₁ := Fintype.equivFinOfCardEq hG₁_card
    let S₁ : SimpleGraph (Fin n) := G₁.comap e₁.symm
    let iso₁ : G₁ ≃g S₁ := ⟨e₁, fun {x y} ↦ by simp [S₁]⟩
    have hS₁_tree : S₁.IsTree := iso₁.isTree_iff.mp (hH.attachTwoPaths b₀ (L₁ - 1) (L₂ + 1))
    have hS₁_ρ : S₁.adjSpectralRadius < S.adjSpectralRadius := by
      rw [← iso₁.adjSpectralRadius_eq, ψ.adjSpectralRadius_eq]
      exact hH.connected.adjSpectralRadius_attachTwoPaths_lt b₀ hL₁ h12
    have hS₁_dom : S₁.dominationNumber ≤ γ := by
      rw [← iso₁.dominationNumber_eq]
      refine (attachTwoPaths_move_leaf_dominationNumber_le b₀ hL₁).trans ?_
      have hψ : (H.attachTwoPaths b₀ L₁ L₂).dominationNumber = S.dominationNumber :=
        ψ.dominationNumber_eq.symm
      rw [hψ]; exact hLt
    have hS₁_lt : ∀ d : DecidableRel S₁.Adj,
        @adjSpectralRadius _ _ S₁ d < S.adjSpectralRadius := fun d ↦ by
      rw [adjSpectralRadius_congr d _]; exact hS₁_ρ
    have hsub_filt :
        (Finset.univ.filter fun K : SimpleGraph (Fin n) ↦
          K.IsTree ∧ K.adjSpectralRadius < S₁.adjSpectralRadius) ⊂
        (Finset.univ.filter fun K : SimpleGraph (Fin n) ↦
          K.IsTree ∧ K.adjSpectralRadius < S.adjSpectralRadius) := by
      rw [Finset.ssubset_iff_of_subset fun K hK ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hK ⊢
        exact ⟨hK.1, hK.2.trans (hS₁_lt _)⟩]
      refine ⟨S₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS₁_tree, hS₁_lt _⟩,
        fun h ↦ lt_irrefl _ ((Finset.mem_filter.mp h).2.2.trans_eq (adjSpectralRadius_congr _ _))⟩
    obtain ⟨T', dT', hT', hdom', hρ'⟩ :=
      ih _ (hfilt ▸ Finset.card_lt_card hsub_filt) S₁ hS₁_tree hS₁_dom rfl
    exact ⟨T', dT', hT', hdom', hρ'.trans hS₁_ρ.le⟩

end PendantAndSpectralPath

/-! ### 4. Spectral-Minimizer Tree Reduction and $W_n$ Case -/

section Theorem213

/-- A spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$ (`γ ≤ (n + 2) / 3`) cannot admit a tree
`T` on `n` vertices with `T.dominationNumber ≤ γ` and strictly smaller spectral radius. -/
theorem minimizer_absurd_of_tree_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph W} [DecidableRel T.Adj]
    {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ) (hγ_hi : γ ≤ (n + 2) / 3)
    (hT : T.IsTree) (hWcard : Fintype.card W = n) (hTdom : T.dominationNumber ≤ γ)
    (hTρ : T.adjSpectralRadius < G.adjSpectralRadius) : False := by
  obtain ⟨T', _, hT'_tree, hT'_dom, hT'_ρ⟩ :=
    exists_isTree_dominationNumber_eq_and_adjSpectralRadius_le hT hWcard hTdom hγ_hi
  have hT'_in : InDominationClass T' n γ := ⟨hT'_tree.connected, Fintype.card_fin n, hT'_dom⟩
  have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin hT'_in
  linarith

private lemma le_dist_of_potential {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    (pot : V → ℤ) (hstep : ∀ x y : V, G.Adj x y → Int.natAbs (pot x - pot y) ≤ 1)
    (u v : V) : Int.natAbs (pot u - pot v) ≤ G.dist u v := by
  by_cases huv : u = v
  · subst huv; simp
  · have hne0 : G.dist u v ≠ 0 := mt hG.dist_eq_zero_iff.mp huv
    obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero hne0
    rw [← hp]
    clear hp hne0 huv
    induction p with
    | nil => simp
    | @cons x y z hxy q ih =>
      have h1 := hstep x y hxy
      have h2 : Int.natAbs (pot x - pot z) ≤ Int.natAbs (pot x - pot y) +
          Int.natAbs (pot y - pot z) := by
        simpa [sub_add_sub_cancel] using Int.natAbs_add_le (pot x - pot y) (pot y - pot z)
      simp only [Walk.length_cons]
      omega

private lemma card_le_of_isDominatingSet_of_pairwise_disjoint {V : Type*}
    {G : SimpleGraph V} {D : Finset V} (hD : G.IsDominatingSet (D : Set V))
    {m : ℕ} (f : Fin m → V)
    (hdisj : ∀ i j : Fin m, i ≠ j → ∀ x : V,
      ¬ ((x = f i ∨ G.Adj (f i) x) ∧ (x = f j ∨ G.Adj (f j) x))) :
    m ≤ D.card := by
  classical
  have hex : ∀ i : Fin m, ∃ d ∈ D, d = f i ∨ G.Adj (f i) d := fun i ↦ by
    by_cases hfi : f i ∈ D
    · exact ⟨f i, hfi, Or.inl rfl⟩
    · obtain ⟨d, hdD, hdadj⟩ := hD (f i) hfi
      exact ⟨d, Finset.mem_coe.mp hdD, Or.inr hdadj⟩
  choose g hgD hgN using hex
  have hinj : Function.Injective g := fun i j hij ↦ by
    by_contra hne
    exact hdisj i j hne (g i) ⟨hgN i, hij ▸ hgN j⟩
  calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
    _ ≤ D.card := Finset.card_le_card_of_injOn g (fun i _ ↦ hgD i) (fun i _ j _ h ↦ hinj h)

private lemma dominationNumber_wGraph (m : ℕ) : (wGraph m).dominationNumber = 2 + m / 3 := by
  refine le_antisymm ?_ ?_
  · let c0 : Fin (m + 6) := ⟨0, by omega⟩
    let cm : Fin (m + 6) := ⟨m + 1, by omega⟩
    by_cases hm3 : m < 3
    · let D : Finset (Fin (m + 6)) := {c0, cm}
      have hD : (wGraph m).IsDominatingSet (D : Set (Fin (m + 6))) := fun x hx ↦ by
        rcases le_or_gt x.val (m + 1) with hle | hgt
        · by_cases hx1 : x.val ≤ 1
          · refine ⟨c0, by simp [D], (wGraph_adj m x c0).mpr ?_⟩
            have hx0 : x.val ≠ 0 := fun h0 ↦ hx (by
              have : x = c0 := Fin.ext (by simp [c0, h0])
              simp [D, this])
            right; left; exact ⟨by dsimp [c0]; omega, by omega⟩
          · refine ⟨cm, by simp [D], (wGraph_adj m x cm).mpr ?_⟩
            have hxm : x.val ≠ m + 1 := fun h1 ↦ hx (by
              have : x = cm := Fin.ext (by simp [cm, h1])
              simp [D, this])
            left; exact ⟨by dsimp [cm]; omega, by dsimp [cm]; omega⟩
        · by_cases hx3 : x.val ≤ m + 3
          · refine ⟨c0, by simp [D], (wGraph_adj m x c0).mpr ?_⟩
            right; right; right; left; exact ⟨by simp [c0], by omega⟩
          · refine ⟨cm, by simp [D], (wGraph_adj m x cm).mpr ?_⟩
            right; right; right; right; right; exact ⟨by simp [cm], by omega⟩
      exact ((wGraph m).dominationNumber_le_of_isDominatingSet hD).trans
        (Finset.card_le_two.trans (by omega))
    · obtain ⟨A, hAcard, hAbnd, hAdom⟩ :=
        exists_fin_interval_dominating (m := m + 6) (a := 2) (b := m) (by omega) (by omega)
      let D : Finset (Fin (m + 6)) := insert c0 (insert cm A)
      have hD : (wGraph m).IsDominatingSet (D : Set (Fin (m + 6))) := fun x hx ↦ by
        rcases lt_or_ge x.val 2 with h2 | h2
        · refine ⟨c0, by simp [D], (wGraph_adj m x c0).mpr ?_⟩
          have hx0 : x.val ≠ 0 := fun h0 ↦ hx (by
            have : x = c0 := Fin.ext (by simp [c0, h0])
            simp [D, this])
          right; left; exact ⟨by dsimp [c0]; omega, by omega⟩
        · rcases lt_or_ge x.val m with hm | hm
          · obtain ⟨y, hyA, hyx⟩ := hAdom x h2 hm
            refine ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
              (Finset.mem_insert_of_mem hyA)), ?_⟩
            rcases hyx with rfl | hadj
            · exact absurd (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hyA)) hx
            · rw [pathGraph_adj] at hadj
              obtain ⟨hy2, hym⟩ := hAbnd y hyA
              rw [wGraph_adj]
              rcases hadj with h1 | h2'
              · left; exact ⟨h1, by omega⟩
              · right; left; exact ⟨h2', by omega⟩
          · rcases le_or_gt x.val (m + 1) with hle | hgt
            · refine ⟨cm, by simp [D], (wGraph_adj m x cm).mpr ?_⟩
              have hxne : x.val ≠ m + 1 := fun h1 ↦ hx (by
                have : x = cm := Fin.ext (by simp [cm, h1])
                simp [D, this])
              left; exact ⟨by dsimp [cm]; omega, by dsimp [cm]; omega⟩
            · by_cases hx3 : x.val ≤ m + 3
              · refine ⟨c0, by simp [D], (wGraph_adj m x c0).mpr ?_⟩
                right; right; right; left; exact ⟨by simp [c0], by omega⟩
              · refine ⟨cm, by simp [D], (wGraph_adj m x cm).mpr ?_⟩
                right; right; right; right; right; exact ⟨by simp [cm], by omega⟩
      have hcard_le : D.card ≤ 2 + m / 3 := by
        calc D.card ≤ (insert cm A).card + 1 := Finset.card_insert_le _ _
          _ ≤ (A.card + 1) + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ ≤ ((m - 2 + 2) / 3 + 1) + 1 := by omega
          _ = 2 + m / 3 := by omega
      exact ((wGraph m).dominationNumber_le_of_isDominatingSet hD).trans hcard_le
  · obtain ⟨D, hD, hcard⟩ := (wGraph m).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    let f : Fin (2 + m / 3) → Fin (m + 6) := fun i ↦
      if i.val = 0 then ⟨m + 2, by omega⟩
      else if i.val = 1 then ⟨m + 4, by omega⟩
      else ⟨3 * (i.val - 1) - 1, by omega⟩
    refine card_le_of_isDominatingSet_of_pairwise_disjoint hD f fun i j hij x ↦ ?_
    rintro ⟨hxi, hxj⟩
    have hmem : ∀ (t : Fin (2 + m / 3)) (z : Fin (m + 6)),
        z = f t ∨ (wGraph m).Adj (f t) z →
        (t.val = 0 ∧ (z.val = 0 ∨ z.val = m + 2)) ∨
        (t.val = 1 ∧ (z.val = m + 1 ∨ z.val = m + 4)) ∨
        (2 ≤ t.val ∧ (z.val + 2 = 3 * (t.val - 1) ∨ z.val + 1 = 3 * (t.val - 1) ∨
          z.val = 3 * (t.val - 1)) ∧ 1 ≤ z.val ∧ z.val ≤ m) := by
      intro t z htz
      have ht_lt : t.val < 2 + m / 3 := t.isLt
      rcases htz with rfl | hadj
      · dsimp only [f]
        split_ifs with h0 h1
        · left; exact ⟨h0, Or.inr rfl⟩
        · right; left; exact ⟨h1, Or.inr rfl⟩
        · right; right
          exact ⟨by omega, Or.inr (Or.inl (by dsimp; omega)), by dsimp; omega, by dsimp; omega⟩
      · by_cases h0 : t.val = 0
        · have hft : f t = ⟨m + 2, by omega⟩ := by
            dsimp only [f]; exact ite_eq_left_iff.mpr fun h ↦ absurd h0 h
          rw [hft, wGraph_adj] at hadj; dsimp only at hadj
          left; refine ⟨h0, Or.inl ?_⟩
          rcases hadj with h | h | h | h | h | h <;> omega
        · by_cases h1 : t.val = 1
          · have hft : f t = ⟨m + 4, by omega⟩ := by
              dsimp only [f]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
            rw [hft, wGraph_adj] at hadj; dsimp only at hadj
            right; left; refine ⟨h1, Or.inl ?_⟩
            rcases hadj with h | h | h | h | h | h <;> omega
          · have hft : f t = ⟨3 * (t.val - 1) - 1, by omega⟩ := by
              dsimp only [f]
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0,
                ite_eq_right_iff.mpr fun h ↦ absurd h h1]
            rw [hft, wGraph_adj] at hadj; dsimp only at hadj
            right; right
            have hlo : 2 ≤ 3 * (t.val - 1) - 1 := by omega
            have hhi : 3 * (t.val - 1) - 1 ≤ m - 1 := by omega
            rcases hadj with h | h | h | h | h | h <;>
              exact ⟨by omega, by omega, by omega, by omega⟩
    have h1 := hmem i x hxi
    have h2 := hmem j x hxj
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rcases h1 with ⟨hi0, hxi'⟩ | ⟨hi1, hxi'⟩ | ⟨hi2, hxi', hxi_lo, hxi_hi⟩ <;>
      rcases h2 with ⟨hj0, hxj'⟩ | ⟨hj1, hxj'⟩ | ⟨hj2, hxj', hxj_lo, hxj_hi⟩ <;>
      omega

/-- If a spectral minimizer `G` in $\mathbb{G}_{n,\gamma}$ (`3 * γ < n`) is isomorphic to
`wGraph m`, it admits a minimum dominating set `D₀` containing all support vertices whose distinct
elements lie at pairwise distance at least `3`. -/
theorem wGraph_case_three_le_dist {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {n γ : ℕ} (hmin : IsDominationSpectralMinimizer G n γ)
    (hlt : 3 * γ < n) (hW : G.IsWGraph) :
    ∃ D₀ : Finset V, G.IsDominatingSet (D₀ : Set V) ∧ D₀.card = γ ∧
      (∀ u v : V, G.degree v = 1 → G.Adj u v → u ∈ D₀) ∧
      ∀ u ∈ D₀, ∀ v ∈ D₀, u ≠ v → 3 ≤ G.dist u v := by
  classical
  obtain ⟨m, ⟨φ⟩⟩ := (isWGraph_iff G).mp hW
  have hn : n = m + 6 := by
    rw [← hmin.1.2.1, Fintype.card_congr φ.toEquiv, Fintype.card_fin]
  have hγ_eq : γ = 2 + m / 3 := by
    rw [← hmin.1.2.2, φ.dominationNumber_eq, dominationNumber_wGraph]
  have hm3 : m % 3 = 2 := by
    by_cases hm0 : m % 3 = 0
    · omega
    · by_cases hm1 : m % 3 = 1
      · exfalso
        have h_in : InDominationClass (dGraph (m + 2)) n γ := by
          have := inDominationClass_dGraph (m + 2)
          rwa [show m + 2 + 4 = n by omega, show (m + 2 + 5) / 3 = γ by omega] at this
        have hle := adjSpectralRadius_le_of_isDominationSpectralMinimizer hmin h_in
        have hlt2 := adjSpectralRadius_dGraph_lt_two (m + 2)
        have hρG : G.adjSpectralRadius = 2 := by
          rw [φ.adjSpectralRadius_eq, adjSpectralRadius_wGraph]
        linarith
      · omega
  let cm : Fin (m + 6) := ⟨m + 1, by omega⟩
  let Sw : Finset (Fin (m + 6)) :=
    insert cm ((Finset.univ : Finset (Fin (m / 3 + 1))).image fun j ↦ ⟨3 * j.val, by omega⟩)
  have hSw_card : Sw.card = γ := by
    have hnot : cm ∉ (Finset.univ : Finset (Fin (m / 3 + 1))).image
        fun j ↦ ⟨3 * j.val, by omega⟩ := by
      intro hmem
      obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hmem
      have := congrArg Fin.val hjeq
      dsimp only [cm] at this; have := j.isLt; omega
    rw [Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp only at this; omega)),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hSw_dom : (wGraph m).IsDominatingSet (Sw : Set (Fin (m + 6))) := fun x hx ↦ by
    rcases le_or_gt x.val (m + 1) with hle | hgt
    · by_cases hx1 : x.val ≤ 3 * (m / 3) + 1
      · let j : Fin (m / 3 + 1) := ⟨(x.val + 1) / 3, by omega⟩
        let y : Fin (m + 6) := ⟨3 * j.val, by omega⟩
        have hySw : y ∈ Sw := Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
        have hval : x.val ≠ y.val := fun h ↦ hx (Finset.mem_coe.mpr (Fin.ext h ▸ hySw))
        refine ⟨y, Finset.mem_coe.mpr hySw, (wGraph_adj m x y).mpr ?_⟩
        dsimp only [y, j] at hval ⊢
        rcases Nat.lt_trichotomy x.val (3 * ((x.val + 1) / 3)) with hlt' | heq | hgt'
        · left; exact ⟨by omega, by omega⟩
        · exact absurd heq hval
        · right; left; exact ⟨by omega, by omega⟩
      · refine ⟨cm, by simp [Sw], (wGraph_adj m x cm).mpr ?_⟩
        have hval : x.val ≠ cm.val := fun h ↦ hx (by simp [Sw, Fin.ext h])
        dsimp only [cm] at hval ⊢
        left; exact ⟨by omega, by omega⟩
    · by_cases hx3 : x.val ≤ m + 3
      · refine ⟨⟨0, by omega⟩, Finset.mem_coe.mpr (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)),
          (wGraph_adj m x ⟨0, by omega⟩).mpr ?_⟩
        right; right; right; left; exact ⟨rfl, by omega⟩
      · refine ⟨cm, by simp [Sw], (wGraph_adj m x cm).mpr ?_⟩
        right; right; right; right; right; exact ⟨rfl, by omega⟩
  have hSw_supp : ∀ u v : Fin (m + 6), (wGraph m).degree v = 1 → (wGraph m).Adj u v → u ∈ Sw := by
    intro u v hdeg huv
    have hv_leaf : v.val = m + 2 ∨ v.val = m + 3 ∨ v.val = m + 4 ∨ v.val = m + 5 := by
      by_contra hnot
      have hv_le : v.val ≤ m + 1 := by omega
      let a : Fin (m + 6) :=
        ⟨if v.val = 0 then m + 2 else if v.val = m + 1 then m + 4 else v.val - 1,
          by split_ifs <;> omega⟩
      let b : Fin (m + 6) :=
        ⟨if v.val = 0 then m + 3 else if v.val = m + 1 then m + 5 else v.val + 1,
          by split_ifs <;> omega⟩
      have hab : a ≠ b := fun h ↦ by
        have := congrArg Fin.val h; dsimp only [a, b] at this; split_ifs at this <;> omega
      have hadj_a : (wGraph m).Adj v a := by
        rw [wGraph_adj]; dsimp only [a]; split_ifs with h0 hm1 <;> omega
      have hadj_b : (wGraph m).Adj v b := by
        rw [wGraph_adj]; dsimp only [b]; split_ifs with h0 hm1 <;> omega
      have hsub : {a, b} ⊆ (wGraph m).neighborFinset v := fun z hz ↦ by
        rw [mem_neighborFinset]
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact hadj_a
        · rw [Finset.mem_singleton.mp hz']; exact hadj_b
      have h2 := (Finset.card_pair hab).symm.trans_le
        ((Finset.card_le_card hsub).trans_eq ((wGraph m).card_neighborFinset_eq_degree v))
      omega
    rw [wGraph_adj] at huv
    rcases hv_leaf with h | h | h | h
    · have hu0 : u = ⟨0, by omega⟩ := Fin.ext (by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      rw [hu0]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    · have hu0 : u = ⟨0, by omega⟩ := Fin.ext (by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      rw [hu0]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩)
    · have hum : u = cm := Fin.ext (by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      rw [hum]; exact Finset.mem_insert_self _ _
    · have hum : u = cm := Fin.ext (by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
      rw [hum]; exact Finset.mem_insert_self _ _
  let pot : Fin (m + 6) → ℤ := fun x ↦
    if x.val ≤ m + 1 then (x.val : ℤ)
    else if x.val ≤ m + 3 then -1 else ((m + 2 : ℕ) : ℤ)
  have hpot_step : ∀ x y : Fin (m + 6), (wGraph m).Adj x y → Int.natAbs (pot x - pot y) ≤ 1 := by
    intro x y hxy
    rw [wGraph_adj] at hxy
    dsimp only [pot]
    rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      · split_ifs <;> omega
  have hSw_dist : ∀ u ∈ Sw, ∀ v ∈ Sw, u ≠ v → 3 ≤ (wGraph m).dist u v := by
    intro u hu v hv huv
    have hpot_val : ∀ x ∈ Sw, ∃ t : ℕ, pot x = (3 * t : ℕ) ∧ (x = cm ↔ t = m / 3 + 1) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · refine ⟨m / 3 + 1, ?_, by simp⟩
        dsimp only [pot, cm]; split_ifs <;> omega
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
        have hj_lt := j.isLt
        refine ⟨j.val, ?_, ⟨fun h ↦ by
          have := congrArg Fin.val h; dsimp only [cm] at this; omega, fun h ↦ by omega⟩⟩
        dsimp only [pot]; split_ifs <;> omega
    obtain ⟨tu, hpu, hcu⟩ := hpot_val u hu
    obtain ⟨tv, hpv, hcv⟩ := hpot_val v hv
    have htne : tu ≠ tv := fun heq ↦ by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact huv (hcv.mpr (heq ▸ hcu.mp rfl)).symm
      · rcases Finset.mem_insert.mp hv with rfl | hv'
        · exact huv (hcu.mpr (heq.trans (hcv.mp rfl)))
        · obtain ⟨ju, _, rfl⟩ := Finset.mem_image.mp hu'
          obtain ⟨jv, _, rfl⟩ := Finset.mem_image.mp hv'
          have h1 : pot ⟨3 * ju.val, by omega⟩ = ((3 * ju.val : ℕ) : ℤ) := by
            have := ju.isLt; dsimp only [pot]; split_ifs <;> omega
          have h2 : pot ⟨3 * jv.val, by omega⟩ = ((3 * jv.val : ℕ) : ℤ) := by
            have := jv.isLt; dsimp only [pot]; split_ifs <;> omega
          exact huv (Fin.ext (by change 3 * ju.val = 3 * jv.val; omega))
    have hle := le_dist_of_potential (isTree_wGraph m).connected pot hpot_step u v
    omega
  let D₀ : Finset V := Sw.image φ.symm
  refine ⟨D₀, ?_, ?_, ?_, ?_⟩
  · have himg := (φ.symm.isDominatingSet_image_iff (Sw : Set (Fin (m + 6)))).mpr hSw_dom
    simpa [D₀, Finset.coe_image] using himg
  · rw [Finset.card_image_of_injective _ φ.symm.injective, hSw_card]
  · intro u v hdeg huv
    have hdeg' : (wGraph m).degree (φ v) = 1 := by rw [φ.degree_eq v]; exact hdeg
    have huv' : (wGraph m).Adj (φ u) (φ v) := φ.map_rel_iff.mpr huv
    have hmem : φ u ∈ Sw := hSw_supp (φ u) (φ v) hdeg' huv'
    exact Finset.mem_image.mpr ⟨φ u, hmem, φ.symm_apply_apply u⟩
  · intro u hu v hv huv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_image.mp hv
    have huv' : u' ≠ v' := fun h ↦ huv (congrArg φ.symm h)
    rw [φ.symm.dist_eq]
    exact hSw_dist u' hu' v' hv' huv'

end Theorem213

end Papers.arxiv_2212_01017
