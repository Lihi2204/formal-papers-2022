module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, John Haslegrave, Ross J.
   Kang, "When removing an independent set is optimal for reducing the chromatic number",
   arXiv:2203.13833, https://arxiv.org/abs/2203.13833, DOI:
   https://doi.org/10.1016/j.ejc.2023.103781. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.VertexStability.Defs
public import PaperLib.Combinatorics.SimpleGraph.BrooksStability.Defs
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

import Papers.arxiv_2203_13833.CriticalSubgraphs
import PaperLib.Combinatorics.SimpleGraph.BorodinKostochka

/-!
# Precise Upper Bound for the Chromatic Vertex Stability Threshold

Formalizes Haxell's independent transversal theorem for clique partitions and bounded external
degree (Theorem 8) together with the main chromatic vertex stability upper-bound theorem
(Theorem 3) of Section 2 (lines 134–140, 197–217) of Stijn Cambie, John Haslegrave, and Ross J.
Kang, *When removing an independent set is optimal for reducing the chromatic number*
(`arXiv:2203.13833v2`, *European J. Combin.* **115** (2024), 103781, source `ivs5.tex`).

Combining the critical-subgraph order, intersection, and small-component bounds from
`Papers.arxiv_2203_13833.CriticalSubgraphs` with Haxell's independent transversal theorem, we
prove that for every finite simple graph $G$ of sufficiently large maximum degree $\Delta$ and
chromatic number $\chi(G) = c + 1$ satisfying $c \ge \Delta + 1 - k_\Delta$
($k_\Delta = \lfloor \sqrt{\Delta + 1/4} - 3/2 \rfloor$), one has
$\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$. We also construct the explicit Brooks-boundary
witness $K_{c+2}^- \oplus_g K_{1,\Delta}$ demonstrating joint non-vacuity of all hypotheses above
the threshold.

All declarations live in `namespace Papers.arxiv_2203_13833`. Haxell's independent transversal
and clique-partition theorems depend only on standard Lean axioms, while the main upper-bound
theorem and witness rely on standard Lean axioms together with the Molloy–Reed Brooks-stability
megatheorem
`PaperLib.SimpleGraph.exists_colorable_iff_forall_induce_card_le_of_brooksThresholdK_fin`.

## Main declarations

- **Haxell's independent transversal bound (Theorem 8)**:
  `Papers.arxiv_2203_13833.exists_isNIndepSet_transversal_of_biUnion_sdiff_le`,
  `Papers.arxiv_2203_13833.exists_isNIndepSet_transversal_of_sdiff_le`,
  `Papers.arxiv_2203_13833.exists_isNIndepSet_of_clique_partition`.
- **Main upper-bound theorem (Theorem 3) and intended-domain non-vacuity witness**:
  `Papers.arxiv_2203_13833.exists_chromaticVertexStability_eq_indep_of_maxDegree_le`,
  `Papers.arxiv_2203_13833.exists_chromaticVertexStability_eq_indep_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.brooksBoundaryGraph`,
  `Papers.arxiv_2203_13833.brooksBoundaryGraph_def`,
  `Papers.arxiv_2203_13833.instDecidableRelBrooksBoundaryGraph`,
  `Papers.arxiv_2203_13833.exists_joint_nonvacuity_upper_bound`.

## Source correspondence

Corresponds to `ivs5.tex` (`arXiv:2203.13833v2`), Section 2 (lines 134–140, 197–217), building on
`Papers.arxiv_2203_13833.CriticalSubgraphs` (lines 142–195):
- Theorem 8 (lines 199–203):
  `Papers.arxiv_2203_13833.exists_isNIndepSet_of_clique_partition`,
  `Papers.arxiv_2203_13833.exists_isNIndepSet_transversal_of_biUnion_sdiff_le`,
  `Papers.arxiv_2203_13833.exists_isNIndepSet_transversal_of_sdiff_le`.
- Theorem 3 (lines 137–140, 206–217):
  `Papers.arxiv_2203_13833.exists_chromaticVertexStability_eq_indep_of_brooksThresholdK`,
  `Papers.arxiv_2203_13833.exists_chromaticVertexStability_eq_indep_of_maxDegree_le`,
  `Papers.arxiv_2203_13833.brooksBoundaryGraph`,
  `Papers.arxiv_2203_13833.exists_joint_nonvacuity_upper_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_13833

open SimpleGraph
open scoped Finset

/-! ### 1. Haxell's Independent Transversal Theorem for Bounded External Degree -/

section HaxellPartition

private lemma exists_nIndepSet_from_hit {V : Type*} [DecidableEq V] {G H : SimpleGraph V} {r : ℕ}
    (P : Fin r → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) {I₀ : Finset V}
    (hI0Ind : H.IsIndepSet (I₀ : Set V)) (hI0Hit : ∀ i, (I₀ ∩ P i).Nonempty)
    (hadj_lift : ∀ ⦃i j : Fin r⦄, i ≠ j → ∀ ⦃u v : V⦄, u ∈ P i → v ∈ P j →
      G.Adj u v → H.Adj u v) :
    ∃ I : Finset V, G.IsNIndepSet r I ∧ ∀ i, #(I ∩ P i) = 1 := by
  let pick : Fin r → V := fun i ↦ (hI0Hit i).choose
  have hpick_mem : ∀ i, pick i ∈ I₀ ∩ P i := fun i ↦ (hI0Hit i).choose_spec
  have hpick_inj : Function.Injective pick := fun i j hij ↦ by_contra fun hne_ij ↦
    Finset.disjoint_left.mp (hdisj hne_ij) (Finset.mem_inter.mp (hpick_mem i)).2
      (hij ▸ (Finset.mem_inter.mp (hpick_mem j)).2)
  let I : Finset V := Finset.univ.image pick
  refine ⟨I, ⟨fun a ha b hb hab hadj ↦ ?_, ?_⟩, fun i ↦ ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact hI0Ind (Finset.mem_inter.mp (hpick_mem i)).1 (Finset.mem_inter.mp (hpick_mem j)).1 hab
      (hadj_lift (fun h ↦ hab (congrArg pick h)) (Finset.mem_inter.mp (hpick_mem i)).2
        (Finset.mem_inter.mp (hpick_mem j)).2 hadj)
  · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_fin]
  · have heq : I ∩ P i = {pick i} := by
      ext x; simp only [I, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      refine ⟨fun ⟨⟨j, hjx⟩, hxP⟩ ↦ ?_, fun hx ↦
        ⟨⟨i, hx.symm⟩, hx ▸ (Finset.mem_inter.mp (hpick_mem i)).2⟩⟩
      subst hjx
      exact if hij : j = i then congrArg pick hij else
        (Finset.disjoint_left.mp (hdisj hij) (Finset.mem_inter.mp (hpick_mem j)).2 hxP).elim
    rw [heq, Finset.card_singleton]

/-- Transversal form of Haxell's theorem for pairwise disjoint vertex parts `P : Fin r → Finset V`
of size at least `2 * k` (`1 ≤ k`) where each vertex `v ∈ P i` has at most `k` neighbors in
`Finset.univ.biUnion P \ P i`: `G` contains an `r`-element independent set meeting every `P i` in
exactly one vertex. -/
theorem exists_isNIndepSet_transversal_of_biUnion_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k r : ℕ} (hk : 1 ≤ k) (P : Fin r → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hcard : ∀ i, 2 * k ≤ #(P i))
    (hdeg : ∀ i, ∀ v ∈ P i, #(G.neighborFinset v ∩ (Finset.univ.biUnion P \ P i)) ≤ k) :
    ∃ I : Finset V, G.IsNIndepSet r I ∧ ∀ i, #(I ∩ P i) = 1 := by
  let U : Finset V := Finset.univ.biUnion P
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ u ∈ U ∧ v ∈ U ∧ ∀ i, ¬ (u ∈ P i ∧ v ∈ P i)
      symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, fun i ⟨ha, hb⟩ ↦ h4 i ⟨hb, ha⟩⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩ }
  classical
  have hH_deg : ∀ v : V, H.degree v ≤ k := fun v ↦ by
    by_cases hvU : v ∈ U
    · obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvU
      have hsub : H.neighborFinset v ⊆ G.neighborFinset v ∩ (U \ P i) := fun w hw ↦ by
        obtain ⟨hvw, _, hwU, hno⟩ := (mem_neighborFinset H v w).mp hw
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G v w).mpr hvw,
          Finset.mem_sdiff.mpr ⟨hwU, fun hwi ↦ hno i ⟨hvi, hwi⟩⟩⟩
      rw [← card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans (hdeg i v hvi)
    · have hemp : H.neighborFinset v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        hvU ((mem_neighborFinset H v w).mp hw).2.1
      rw [← card_neighborFinset_eq_degree, hemp, Finset.card_empty]; exact Nat.zero_le k
  obtain ⟨I₀, hI₀_ind, hI₀_hit⟩ := exists_isIndepSet_inter_nonempty_of_two_mul_degree_le hH_deg P
    hdisj (fun i ↦ Finset.card_pos.mp (by have := hcard i; omega)) hcard
  exact exists_nIndepSet_from_hit P hdisj hI₀_ind hI₀_hit fun i j hij u v hu hv hadj ↦
    ⟨hadj, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hu⟩,
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩, fun l ⟨hl₁, hl₂⟩ ↦
        hij ((by_contra fun hne' ↦ Finset.disjoint_left.mp (hdisj hne') hu hl₁).trans
          (by_contra fun hne' ↦ Finset.disjoint_left.mp (hdisj hne') hv hl₂).symm)⟩

/-- Transversal form of Haxell's theorem when every vertex `v ∈ P i` has at most `k` neighbors
outside `P i` in `G`. -/
theorem exists_isNIndepSet_transversal_of_sdiff_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k r : ℕ} (hk : 1 ≤ k) (P : Fin r → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j)) (hcard : ∀ i, 2 * k ≤ #(P i))
    (hdeg : ∀ i, ∀ v ∈ P i, #(G.neighborFinset v \ P i) ≤ k) :
    ∃ I : Finset V, G.IsNIndepSet r I ∧ ∀ i, #(I ∩ P i) = 1 :=
  exists_isNIndepSet_transversal_of_biUnion_sdiff_le G hk P hdisj hcard fun i v hv ↦
    (Finset.card_le_card fun _ hw ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_inter.mp hw).1, (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).2).2⟩).trans
      (hdeg i v hv)

/-- **Haxell's independent set theorem for clique partitions**: for any positive integer `k`, if
the vertices of a finite simple graph `G` are partitioned into `r` cliques `P i` each of size at
least `2 * k` and every vertex has at most `k` neighbors outside its own clique, then `G` contains
an independent set of size `r`. -/
theorem exists_isNIndepSet_of_clique_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k r : ℕ} (hk : 1 ≤ k) (P : Fin r → Finset V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hpart : Finset.univ.biUnion P = Finset.univ) (hcl : ∀ i, G.IsClique (P i : Set V))
    (hcard : ∀ i, 2 * k ≤ #(P i)) (hdeg : ∀ i, ∀ v ∈ P i, #(G.neighborFinset v \ P i) ≤ k) :
    ∃ I : Finset V, G.IsNIndepSet r I := by
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧ ∀ i, ¬ (u ∈ P i ∧ v ∈ P i)
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun i ⟨ha, hb⟩ ↦ h2 i ⟨hb, ha⟩⟩⟩
      loopless := ⟨fun _ ⟨h1, _⟩ ↦ G.loopless.irrefl _ h1⟩ }
  classical
  have hH_deg : ∀ v : V, H.degree v ≤ k := fun v ↦ by
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp (hpart.symm ▸ Finset.mem_univ v)
    have hcl_sub : (P i).erase v ⊆ G.neighborFinset v := fun w hw ↦
      (mem_neighborFinset G v w).mpr (hcl i hvi (Finset.mem_of_mem_erase hw)
        (Finset.mem_erase.mp hw).1.symm)
    have hpart_G : G.neighborFinset v = (G.neighborFinset v \ P i) ∪ (P i).erase v := by
      ext w; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, mem_neighborFinset]
      refine ⟨fun hvw ↦ if hw : w ∈ P i then Or.inr ⟨hvw.ne', hw⟩ else Or.inl ⟨hvw, hw⟩,
        fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦
          (mem_neighborFinset G v w).mp (hcl_sub (Finset.mem_erase.mpr h2))⟩
    have hpart_H : H.neighborFinset v ∪ (P i).erase v = G.neighborFinset v := by
      ext w; simp only [Finset.mem_union, Finset.mem_erase, mem_neighborFinset, H]
      refine ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) fun h2 ↦
          (mem_neighborFinset G v w).mp (hcl_sub (Finset.mem_erase.mpr h2)),
        fun hvw ↦ if hw : w ∈ P i then Or.inr ⟨hvw.ne', hw⟩
          else Or.inl ⟨hvw, fun j ⟨hvj, hwj⟩ ↦ hw
            ((by_contra fun hne ↦ Finset.disjoint_left.mp (hdisj hne) hvi hvj) ▸ hwj)⟩⟩
    have hdisj_G : Disjoint (G.neighborFinset v \ P i) ((P i).erase v) :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ (Finset.mem_sdiff.mp hw₁).2
        (Finset.mem_of_mem_erase hw₂)
    have hdisj_H : Disjoint (H.neighborFinset v) ((P i).erase v) :=
      Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
        ((mem_neighborFinset H v w).mp hw₁).2 i ⟨hvi, Finset.mem_of_mem_erase hw₂⟩
    have hcard_G : #(G.neighborFinset v) = #(G.neighborFinset v \ P i) + #((P i).erase v) := by
      conv_lhs => rw [hpart_G]; exact Finset.card_union_of_disjoint hdisj_G
    have hcard_H : #(H.neighborFinset v) + #((P i).erase v) = #(G.neighborFinset v) := by
      rw [← Finset.card_union_of_disjoint hdisj_H, hpart_H]
    rw [← card_neighborFinset_eq_degree]; have := hdeg i v hvi; omega
  obtain ⟨I₀, hI₀_ind, hI₀_hit⟩ := exists_isIndepSet_inter_nonempty_of_two_mul_degree_le hH_deg P
    hdisj (fun i ↦ Finset.card_pos.mp (by have := hcard i; omega)) hcard
  obtain ⟨I, hI, _⟩ := exists_nIndepSet_from_hit P hdisj hI₀_ind hI₀_hit
    fun i j hij u v hu hv hadj ↦ ⟨hadj, fun l ⟨hl₁, hl₂⟩ ↦ hij
      ((by_contra fun hne' ↦ Finset.disjoint_left.mp (hdisj hne') hu hl₁).trans
        (by_contra fun hne' ↦ Finset.disjoint_left.mp (hdisj hne') hv hl₂).symm)⟩
  exact ⟨I, hI⟩

end HaxellPartition

/-! ### 2. Main Upper-Bound Theorem ($\mathrm{vs}_\chi(G) = \mathrm{ivs}_\chi(G)$) -/

section MainTheorem

private lemma maxDegree_induce_le {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree :=
  maxDegree_le_of_forall_degree_le _ _ fun v ↦
    (Finset.card_le_card_of_injOn Subtype.val
      (fun w hw ↦ Finset.mem_coe.mpr
        ((mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce S) v w).mp hw)))
      (fun _ _ _ _ h ↦ Subtype.ext h)).trans (G.degree_le_maxDegree v.1)

private lemma degree_induce_finset_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    [DecidableRel (G.induce (S : Set V)).Adj] (v : (S : Set V)) :
    (G.induce (S : Set V)).degree v = #(G.neighborFinset v.1 ∩ S) := by
  rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_inter.mpr
      ⟨(mem_neighborFinset G v.1 w.1).mpr ((mem_neighborFinset (G.induce (S : Set V)) v w).mp hw),
        w.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦
      ⟨⟨w, (Finset.mem_inter.mp hw).2⟩, (mem_neighborFinset (G.induce (S : Set V)) v _).mpr
        ((mem_neighborFinset G v.1 w).mp (Finset.mem_inter.mp hw).1), rfl⟩

private lemma exists_mem_color_eq_of_isVertexCritical {V : Type*} {G : SimpleGraph V}
    {S : Finset V} {c : ℕ} (hcrit : (G.induce (S : Set V)).IsVertexCritical (c + 1))
    (φ : G.Coloring (Fin (c + 1))) (γ : Fin (c + 1)) :
    ∃ v ∈ S, φ v = γ := by
  classical
  by_contra hno; push Not at hno
  let C₀ : (G.induce (S : Set V)).Coloring {δ : Fin (c + 1) // δ ≠ γ} :=
    Coloring.mk (fun x ↦ ⟨φ x.1, hno x.1 x.2⟩) fun hxy heq ↦ φ.valid hxy (congrArg Subtype.val heq)
  have hcard : Fintype.card {δ : Fin (c + 1) // δ ≠ γ} ≤ c := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]; omega
  exact (isVertexCritical_succ_iff_colorable.mp hcrit).1 (C₀.colorable.mono hcard)

private lemma card_unique_color_ge {V : Type*} {G : SimpleGraph V} {c : ℕ}
    (φ : G.Coloring (Fin (c + 1))) (U P : Finset V)
    (hP : ∀ v, v ∈ P ↔ v ∈ U ∧ ∀ w ∈ U, φ w = φ v → w = v)
    (hsurj : ∀ γ : Fin (c + 1), ∃ v ∈ U, φ v = γ) :
    2 * c + 2 ≤ #U + #P := by
  classical
  let Ucol : Finset (Fin (c + 1)) := P.image φ
  have hinj : Set.InjOn φ (P : Set V) := fun v₁ hv₁ v₂ hv₂ heq ↦
    (((hP v₁).mp hv₁).2 v₂ ((hP v₂).mp hv₂).1 heq.symm).symm
  have hUcol_card : #Ucol = #P := Finset.card_image_of_injOn hinj
  have hP_le : #P ≤ c + 1 := hUcol_card.symm ▸ (Finset.card_le_univ _).trans_eq (by simp)
  have hge₁ : ∀ γ ∈ Ucol, 1 ≤ #(U.filter (fun v ↦ φ v = γ)) := fun γ _ ↦ by
    obtain ⟨v, hvU, rfl⟩ := hsurj γ
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvU, rfl⟩⟩
  have hge₂ : ∀ γ ∈ Ucolᶜ, 2 ≤ #(U.filter (fun v ↦ φ v = γ)) := fun γ hγc ↦ by
    obtain ⟨v, hvU, hvγ⟩ := hsurj γ
    by_contra hlt
    have hle1 : #(U.filter (fun w ↦ φ w = γ)) ≤ 1 := by omega
    have hvP : v ∈ P := (hP v).mpr ⟨hvU, fun w hwU hwφ ↦
      Finset.card_le_one.mp hle1 w (Finset.mem_filter.mpr ⟨hwU, hwφ.trans hvγ⟩)
        v (Finset.mem_filter.mpr ⟨hvU, hvγ⟩)⟩
    exact (Finset.mem_compl.mp hγc) (hvγ ▸ Finset.mem_image_of_mem φ hvP)
  have hfib : #U = ∑ γ : Fin (c + 1), #(U.filter (fun v ↦ φ v = γ)) :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
  have hsplit : ∑ γ : Fin (c + 1), #(U.filter (fun v ↦ φ v = γ)) =
      (∑ γ ∈ Ucol, #(U.filter (fun v ↦ φ v = γ))) +
        ∑ γ ∈ Ucolᶜ, #(U.filter (fun v ↦ φ v = γ)) := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hs₁ : #Ucol ≤ ∑ γ ∈ Ucol, #(U.filter (fun v ↦ φ v = γ)) :=
    (by simp : #Ucol = ∑ _γ ∈ Ucol, 1).le.trans (Finset.sum_le_sum hge₁)
  have hs₂ : 2 * #Ucolᶜ ≤ ∑ γ ∈ Ucolᶜ, #(U.filter (fun v ↦ φ v = γ)) :=
    (by simp [Nat.mul_comm] : 2 * #Ucolᶜ = ∑ _γ ∈ Ucolᶜ, 2).le.trans (Finset.sum_le_sum hge₂)
  have hcompl_card : #Ucolᶜ = c + 1 - #P := by
    rw [Finset.card_compl, Fintype.card_fin, hUcol_card]
  omega

private lemma exists_critical_component_partition {Δ : ℕ} (hΔ : upperBoundThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c) :
    ∃ (r : ℕ) (U : Fin r → Finset V) (rep : Fin r → Finset V),
      (Pairwise fun i j ↦ Disjoint (U i) (U j)) ∧
      (∀ i, (#(U i) : ℤ) ≤ (Δ : ℤ) + brooksThresholdK Δ) ∧
      (∀ i, rep i ⊆ U i ∧ (G.induce (rep i : Set V)).IsVertexCritical (c + 1)) ∧
      (∀ i, ∀ v ∈ U i, ∃ S : Finset V, S ⊆ U i ∧ v ∈ S ∧
        (G.induce (S : Set V)).IsVertexCritical (c + 1)) ∧
      (∀ S : Finset V, #S ≤ Δ + 1 → (G.induce (S : Set V)).IsVertexCritical (c + 1) →
        ∃ i, S ⊆ U i) := by
  classical
  let ℋ : Finset (Finset V) := Finset.univ.filter
    (fun S : Finset V ↦ #S ≤ Δ + 1 ∧ (G.induce (S : Set V)).IsVertexCritical (c + 1))
  let sub : Finset V → G.Subgraph := fun S ↦ (⊤ : G.Subgraph).induce (S : Set V)
  have hsub_crit : ∀ {S : Finset V}, S ∈ ℋ → (sub S).coe.IsVertexCritical (c + 1) :=
    fun {S} hS ↦ G.induce_eq_coe_induce_top (S : Set V) ▸ (Finset.mem_filter.mp hS).2.2
  let ℋt := {S : Finset V // S ∈ ℋ}
  have hℋt_ne : ∀ A : ℋt, A.1.Nonempty := fun A ↦ by
    have hcard : c + 1 ≤ #(A.1) := by simpa using (Finset.mem_filter.mp A.2).2.2.le_card
    exact Finset.card_pos.mp (by omega)
  let st : Setoid ℋt :=
    { r := fun A B ↦ (A.1 ∩ B.1).Nonempty
      iseqv :=
        { refl := fun A ↦ by simpa using hℋt_ne A
          symm := fun {A B} h ↦ Finset.inter_comm A.1 B.1 ▸ h
          trans := fun {A B C} hAB hBC ↦ by
            have h₁₂ : ((sub A.1).verts ∩ (sub B.1).verts).Nonempty := by
              simpa [sub, Subgraph.induce_verts, ← Finset.coe_inter] using hAB
            have h₂₃ : ((sub B.1).verts ∩ (sub C.1).verts).Nonempty := by
              simpa [sub, Subgraph.induce_verts, ← Finset.coe_inter] using hBC
            have h₁₃ := inter_nonempty_trans_of_threshold hΔ G hdeg hc
              (hsub_crit A.2) (hsub_crit B.2) (hsub_crit C.2) h₁₂ h₂₃
            simpa [sub, Subgraph.induce_verts, ← Finset.coe_inter] using h₁₃ } }
  let r := Fintype.card (Quotient st)
  let eQ : Fin r ≃ Quotient st := (Fintype.equivFin (Quotient st)).symm
  let rep₀ : Fin r → ℋt := fun i ↦ (Quotient.exists_rep (eQ i)).choose
  have hrep₀ : ∀ i, Quotient.mk st (rep₀ i) = eQ i :=
    fun i ↦ (Quotient.exists_rep (eQ i)).choose_spec
  let cls : Fin r → Finset ℋt :=
    fun i ↦ Finset.univ.filter (fun A : ℋt ↦ Quotient.mk st A = eQ i)
  let U : Fin r → Finset V := fun i ↦ (cls i).biUnion (fun A ↦ A.1)
  have hrep_sub : ∀ i, (rep₀ i).1 ⊆ U i := fun i x hx ↦
    Finset.mem_biUnion.mpr ⟨rep₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep₀ i⟩, hx⟩
  refine ⟨r, U, fun i ↦ (rep₀ i).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    obtain ⟨A, hAi, hvA⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨B, hBj, hvB⟩ := Finset.mem_biUnion.mp hv₂
    have heqQ : Quotient.mk st A = Quotient.mk st B :=
      Quotient.sound ⟨v, Finset.mem_inter.mpr ⟨hvA, hvB⟩⟩
    exact hij (eQ.injective (((Finset.mem_filter.mp hAi).2).symm.trans
      (heqQ.trans (Finset.mem_filter.mp hBj).2)))
  · intro i
    let Hi : {A : ℋt // A ∈ cls i} → G.Subgraph := fun x ↦ sub x.1.1
    have hverts_eq : (⨆ x, Hi x).verts = (U i : Set V) := by
      ext v; simp [Subgraph.verts_iSup, Hi, sub, U]
    have hHi_conn : (⨆ x, Hi x).Connected := by
      let x₀ : {A : ℋt // A ∈ cls i} :=
        ⟨rep₀ i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrep₀ i⟩⟩
      obtain ⟨v₀, hv₀⟩ := hℋt_ne (rep₀ i)
      have hv₀_mem : v₀ ∈ (⨆ x, Hi x).verts := hverts_eq.symm ▸ hrep_sub i hv₀
      rw [Subgraph.connected_iff', connected_iff_exists_forall_reachable]
      refine ⟨⟨v₀, hv₀_mem⟩, fun ⟨w, hw⟩ ↦ ?_⟩
      obtain ⟨A, hAi, hwA⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp (hverts_eq ▸ hw))
      let xA : {B : ℋt // B ∈ cls i} := ⟨A, hAi⟩
      obtain ⟨u, hu⟩ := Quotient.exact ((hrep₀ i).trans (Finset.mem_filter.mp hAi).2.symm)
      obtain ⟨hu₀, huA⟩ := Finset.mem_inter.mp hu
      have hr₁ := Reachable.map (Subgraph.inclusion (le_iSup Hi x₀))
        ((isVertexCritical_connected (hsub_crit (rep₀ i).2)).preconnected ⟨v₀, hv₀⟩ ⟨u, hu₀⟩)
      have hr₂ := Reachable.map (Subgraph.inclusion (le_iSup Hi xA))
        ((isVertexCritical_connected (hsub_crit A.2)).preconnected ⟨u, huA⟩ ⟨w, hwA⟩)
      exact hr₁.trans hr₂
    have hlt := natCard_iSup_isVertexCritical_lt_of_threshold hΔ G hdeg hc Hi
      (fun x ↦ hsub_crit x.1.2) hHi_conn
    have hcard_eq : Nat.card (⨆ x, Hi x).verts = #(U i) := by rw [hverts_eq]; simp
    rw [hcard_eq] at hlt; omega
  · exact fun i ↦ ⟨hrep_sub i, (Finset.mem_filter.mp (rep₀ i).2).2.2⟩
  · intro i v hvU
    obtain ⟨A, hAi, hvA⟩ := Finset.mem_biUnion.mp hvU
    exact ⟨A.1, fun z hz ↦ Finset.mem_biUnion.mpr ⟨A, hAi, hz⟩, hvA,
      (Finset.mem_filter.mp A.2).2.2⟩
  · intro S hSle hScrit
    let AS : ℋt := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSle, hScrit⟩⟩
    let i : Fin r := eQ.symm (Quotient.mk st AS)
    exact ⟨i, fun x hx ↦ Finset.mem_biUnion.mpr
      ⟨AS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [i]⟩, hx⟩⟩

private lemma chromaticVertexStability_eq_of_threshold {Δ : ℕ} (hΔ : upperBoundThreshold ≤ Δ)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ}
    (hdeg : G.maxDegree ≤ Δ) (hc : (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c)
    (hchi : G.chromaticNumber = (c + 1 : ℕ)) :
    G.chromaticVertexStability = G.indepChromaticVertexStability := by
  classical
  have hMR : molloyReedThreshold ≤ Δ := molloyReedThreshold_le_upperBoundThreshold.trans hΔ
  obtain ⟨k, hk4, hk_cast, _, h8k⟩ :=
    brooksThresholdK_bounds_of_thirty_three_le (thirty_three_le_upperBoundThreshold.trans hΔ)
  have hc_nat : Δ + 1 ≤ c + k := by omega
  have hc_le : c ≤ Δ := le_of_chromaticNumber_eq_succ hdeg hchi
  obtain ⟨⟨φ⟩, _⟩ : G.Colorable (c + 1) ∧ ¬ G.Colorable c :=
    chromaticNumber_eq_iff_colorable_not_colorable.mp (by simpa using hchi)
  obtain ⟨r, U, rep, hU_disj, hU_card, hrep, hU_mem_crit, hU_cover⟩ :=
    exists_critical_component_partition hΔ G hdeg hc
  have hvs_ge : (r : ℕ∞) ≤ G.chromaticVertexStability := by
    refine natCast_le_chromaticVertexStability_iff.mpr fun T hTlt ↦ ?_
    have hTcol : (G.induce (T : Set V)ᶜ).Colorable c := by
      simpa using (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mp hTlt
    have hhit : ∀ i : Fin r, 1 ≤ #(T ∩ U i) := fun i ↦ Finset.card_pos.mpr <| by
      by_contra hdisjT; rw [Finset.not_nonempty_iff_eq_empty] at hdisjT
      have hsub_compl : ∀ x ∈ rep i, x ∈ (T : Set V)ᶜ := fun x hx hxT ↦
        Finset.notMem_empty x (hdisjT ▸ Finset.mem_inter.mpr ⟨hxT, (hrep i).1 hx⟩)
      exact (isVertexCritical_succ_iff_colorable.mp (hrep i).2).1
        (hTcol.of_hom { toFun := fun x ↦ ⟨x.1, hsub_compl x.1 x.2⟩, map_rel' := id })
    calc r = ∑ _i : Fin r, 1 := by simp
      _ ≤ ∑ i : Fin r, #(T ∩ U i) := Finset.sum_le_sum fun i _ ↦ hhit i
      _ = #(Finset.univ.biUnion fun i ↦ T ∩ U i) := (Finset.card_biUnion fun _ _ _ _ hij ↦
            (hU_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right).symm
      _ ≤ #T := Finset.card_le_card fun x hx ↦ by
            obtain ⟨_, _, hx'⟩ := Finset.mem_biUnion.mp hx; exact (Finset.mem_inter.mp hx').1
  let P : Fin r → Finset V := fun i ↦ (U i).filter (fun v ↦ ∀ w ∈ U i, φ w = φ v → w = v)
  have hP_disj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    (hU_disj hij).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hP_card : ∀ i : Fin r, 2 * k ≤ #(P i) := fun i ↦ by
    have hsurj : ∀ γ : Fin (c + 1), ∃ v ∈ U i, φ v = γ := fun γ ↦ by
      obtain ⟨v, hvS, hvγ⟩ := exists_mem_color_eq_of_isVertexCritical (hrep i).2 φ γ
      exact ⟨v, (hrep i).1 hvS, hvγ⟩
    have hge := card_unique_color_ge φ (U i) (P i) (fun v ↦ Finset.mem_filter) hsurj
    have hUi := hU_card i; rw [← hk_cast] at hUi; omega
  have hP_deg : ∀ i, ∀ v ∈ P i, #(G.neighborFinset v ∩ (Finset.univ.biUnion P \ P i)) ≤ k :=
    fun i v hvP ↦ by
      obtain ⟨S, hSU, hvS, hScrit⟩ := hU_mem_crit i v (Finset.mem_filter.mp hvP).1
      have hdeg_in : c ≤ #(G.neighborFinset v ∩ U i) := by
        have hd := hScrit.le_degree_of_succ ⟨v, hvS⟩
        rw [degree_induce_finset_eq G S ⟨v, hvS⟩] at hd
        exact hd.trans (Finset.card_le_card fun z hz ↦
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, hSU (Finset.mem_inter.mp hz).2⟩)
      have hdisj_in_out : Disjoint (G.neighborFinset v ∩ (Finset.univ.biUnion P \ P i))
          (G.neighborFinset v ∩ U i) :=
        Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
          obtain ⟨hw_bi, hw_notPi⟩ := Finset.mem_sdiff.mp (Finset.mem_inter.mp hw₁).2
          obtain ⟨j, _, hwPj⟩ := Finset.mem_biUnion.mp hw_bi
          exact Finset.disjoint_left.mp (hU_disj (fun heq : j = i ↦ hw_notPi (heq ▸ hwPj)))
            (Finset.mem_filter.mp hwPj).1 (Finset.mem_inter.mp hw₂).2
      have hsum : #(G.neighborFinset v ∩ (Finset.univ.biUnion P \ P i)) +
          #(G.neighborFinset v ∩ U i) ≤ Δ :=
        (Finset.card_union_of_disjoint hdisj_in_out).symm.le.trans
          ((Finset.card_le_card (Finset.union_subset Finset.inter_subset_left
            Finset.inter_subset_left)).trans
            ((card_neighborFinset_eq_degree G v).le.trans ((G.degree_le_maxDegree v).trans hdeg)))
      omega
  obtain ⟨I, ⟨hI_ind, hI_card⟩, hI_one⟩ :=
    exists_isNIndepSet_transversal_of_biUnion_sdiff_le G (by omega) P hP_disj hP_card hP_deg
  have hI_col : (G.induce (I : Set V)ᶜ).Colorable c := by
    by_contra hnc_I
    obtain ⟨S', hS'_le, hS'_crit⟩ :=
      exists_induce_card_le_isVertexCritical_of_threshold hMR (G.induce (I : Set V)ᶜ)
        ((maxDegree_induce_le (I : Set V)ᶜ).trans hdeg) hc hnc_I
    let embV : ((I : Set V)ᶜ : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let S : Finset V := S'.map embV
    have hS_iso : (G.induce (I : Set V)ᶜ).induce (S' : Set _) ≃g G.induce (S : Set V) :=
      { toFun := fun x ↦ ⟨x.1.1, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩)⟩
        invFun := fun y ↦ by
          refine ⟨⟨y.1, ?_⟩, ?_⟩
          · obtain ⟨z, _, hz_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
            exact (hz_eq : z.1 = y.1) ▸ z.2
          · obtain ⟨z, hz, hz_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp y.2)
            change z.1 = y.1 at hz_eq
            exact (Subtype.ext hz_eq : z = ⟨y.1, hz_eq ▸ z.2⟩) ▸ hz
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl
        map_rel_iff' := Iff.rfl }
    have hS_crit : (G.induce (S : Set V)).IsVertexCritical (c + 1) := hS'_crit.of_iso hS_iso
    obtain ⟨i, hSU⟩ := hU_cover S (by simpa [S] using hS'_le) hS_crit
    obtain ⟨vi, hvi⟩ := Finset.card_pos.mp (by rw [hI_one i]; omega)
    obtain ⟨hviI, hviP⟩ := Finset.mem_inter.mp hvi
    obtain ⟨w, hwS, hwφ⟩ := exists_mem_color_eq_of_isVertexCritical hS_crit φ (φ vi)
    have hw_eq : w = vi := (Finset.mem_filter.mp hviP).2 w (hSU hwS) hwφ
    obtain ⟨z, _, hz_eq⟩ := Finset.mem_map.mp (hw_eq ▸ hwS)
    have hz_val : z.1 = vi := hz_eq
    exact z.2 (hz_val.symm ▸ Finset.mem_coe.mpr hviI)
  have hlt_chi : (G.induce (I : Set V)ᶜ).chromaticNumber < G.chromaticNumber :=
    (chromaticNumber_induce_compl_lt_iff_colorable hchi (by omega)).mpr (by simpa using hI_col)
  have hivs_le : G.indepChromaticVertexStability ≤ (r : ℕ∞) :=
    hI_card ▸ G.indepChromaticVertexStability_le_card_of_lt hI_ind hlt_chi
  exact le_antisymm G.chromaticVertexStability_le_indepChromaticVertexStability
    (hivs_le.trans hvs_ge)

/-- **Strengthened `G.maxDegree ≤ Δ` chromatic vertex stability theorem**: for sufficiently large
`Δ`, every finite simple graph `G` with `G.maxDegree ≤ Δ`, `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`,
and `G.chromaticNumber = c + 1` satisfies
`G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
theorem exists_chromaticVertexStability_eq_indep_of_maxDegree_le :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree ≤ Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        G.chromaticVertexStability = G.indepChromaticVertexStability := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc hchi
  exact chromaticVertexStability_eq_of_threshold hΔ G hdeg hc hchi

/-- **Main upper-bound theorem**: for sufficiently large `Δ`, every finite simple graph `G` of
maximum degree `Δ` and chromatic number `c + 1` with `(Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c`
satisfies `G.chromaticVertexStability = G.indepChromaticVertexStability`. -/
theorem exists_chromaticVertexStability_eq_indep_of_brooksThresholdK :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree = Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        G.chromaticVertexStability = G.indepChromaticVertexStability := by
  refine ⟨upperBoundThreshold, ?_⟩
  intro Δ hΔ V instFV G instDec c hdeg hc hchi
  exact chromaticVertexStability_eq_of_threshold hΔ G hdeg.le hc hchi

end MainTheorem

/-! ### 3. Intended-Domain Joint Non-Vacuity Witness ($K_{c+2}^- \oplus_g K_{1, \Delta}$) -/

section NonVacuityWitness

/-- Explicit Brooks-boundary witness graph $G_{c,\Delta} = K_{c+2}^- \oplus_g K_{1,\Delta}$ on
`Fin (c + 2) ⊕ (Fin 1 ⊕ Fin Δ)`: the disjoint union of a `(c + 2)`-clique missing one edge and a
`Δ`-leaf star. -/
def brooksBoundaryGraph (c Δ : ℕ) : SimpleGraph (Fin (c + 2) ⊕ (Fin 1 ⊕ Fin Δ)) :=
  (⊤ : SimpleGraph (Fin (c + 2))).deleteEdges
    ({s(⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset (Sym2 (Fin (c + 2)))) ⊕g
  completeBipartiteGraph (Fin 1) (Fin Δ)

lemma brooksBoundaryGraph_def (c Δ : ℕ) :
    brooksBoundaryGraph c Δ =
      ((⊤ : SimpleGraph (Fin (c + 2))).deleteEdges
        ({s(⟨0, by omega⟩, ⟨1, by omega⟩)} : Finset (Sym2 (Fin (c + 2)))) ⊕g
      completeBipartiteGraph (Fin 1) (Fin Δ)) := by rfl

@[simp, grind =] theorem brooksBoundaryGraph_adj_inl_inl {c Δ : ℕ} {x y : Fin (c + 2)} :
    (brooksBoundaryGraph c Δ).Adj (.inl x) (.inl y) ↔
      x ≠ y ∧ s(x, y) ≠ s((⟨0, by omega⟩ : Fin (c + 2)), ⟨1, by omega⟩) := by
  simp [brooksBoundaryGraph_def]

@[simp] theorem not_brooksBoundaryGraph_adj_inl_inr (c Δ : ℕ) (x : Fin (c + 2))
    (y : Fin 1 ⊕ Fin Δ) : ¬ (brooksBoundaryGraph c Δ).Adj (.inl x) (.inr y) := by
  rw [brooksBoundaryGraph_def]
  exact not_adj_sum_inl_inr x y

@[simp] theorem not_brooksBoundaryGraph_adj_inr_inl (c Δ : ℕ) (x : Fin 1 ⊕ Fin Δ)
    (y : Fin (c + 2)) : ¬ (brooksBoundaryGraph c Δ).Adj (.inr x) (.inl y) :=
  fun h ↦ not_brooksBoundaryGraph_adj_inl_inr c Δ y x h.symm

@[simp] theorem brooksBoundaryGraph_adj_inr_inl_inr (c Δ : ℕ) (a : Fin 1) (b : Fin Δ) :
    (brooksBoundaryGraph c Δ).Adj (.inr (.inl a)) (.inr (.inr b)) := by
  simp [brooksBoundaryGraph_def]

@[simp] theorem brooksBoundaryGraph_adj_inr_inr_inl (c Δ : ℕ) (b : Fin Δ) (a : Fin 1) :
    (brooksBoundaryGraph c Δ).Adj (.inr (.inr b)) (.inr (.inl a)) := by
  simp [brooksBoundaryGraph_def]

@[simp] theorem not_brooksBoundaryGraph_adj_inr_inl_inl (c Δ : ℕ) (a₁ a₂ : Fin 1) :
    ¬ (brooksBoundaryGraph c Δ).Adj (.inr (.inl a₁)) (.inr (.inl a₂)) := by
  simp [brooksBoundaryGraph_def]

@[simp] theorem not_brooksBoundaryGraph_adj_inr_inr_inr (c Δ : ℕ) (b₁ b₂ : Fin Δ) :
    ¬ (brooksBoundaryGraph c Δ).Adj (.inr (.inr b₁)) (.inr (.inr b₂)) := by
  simp [brooksBoundaryGraph_def]

/-- Computable `DecidableRel` instance for `brooksBoundaryGraph`. -/
scoped instance instDecidableRelBrooksBoundaryGraph (c Δ : ℕ) :
    DecidableRel (brooksBoundaryGraph c Δ).Adj
  | .inl _, .inl _ => decidable_of_iff' _ brooksBoundaryGraph_adj_inl_inl
  | .inl x, .inr y => isFalse (not_brooksBoundaryGraph_adj_inl_inr c Δ x y)
  | .inr x, .inl y => isFalse (not_brooksBoundaryGraph_adj_inr_inl c Δ x y)
  | .inr (.inl a₁), .inr (.inl a₂) => isFalse (not_brooksBoundaryGraph_adj_inr_inl_inl c Δ a₁ a₂)
  | .inr (.inr b₁), .inr (.inr b₂) => isFalse (not_brooksBoundaryGraph_adj_inr_inr_inr c Δ b₁ b₂)
  | .inr (.inl a), .inr (.inr b) => isTrue (brooksBoundaryGraph_adj_inr_inl_inr c Δ a b)
  | .inr (.inr b), .inr (.inl a) => isTrue (brooksBoundaryGraph_adj_inr_inr_inl c Δ b a)

private lemma maxDegree_brooksBoundaryGraph {c Δ : ℕ} (hc_le : c + 1 ≤ Δ) :
    (brooksBoundaryGraph c Δ).maxDegree = Δ := by
  let G := brooksBoundaryGraph c Δ
  have hdeg_c : G.degree (.inr (.inl 0)) = Δ := by
    have heq : G.neighborFinset (.inr (.inl 0)) = Finset.univ.map ⟨fun b ↦ Sum.inr (Sum.inr b),
        Sum.inr_injective.comp Sum.inr_injective⟩ := by ext (x | (a | b)) <;> simp [G]
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  refine le_antisymm (G.maxDegree_le_of_forall_degree_le Δ ?_)
    (hdeg_c.ge.trans (G.degree_le_maxDegree (.inr (.inl 0))))
  rintro (u | (a | b))
  · have hsub : G.neighborFinset (.inl u) ⊆
        (Finset.univ.erase u).map ⟨Sum.inl, Sum.inl_injective⟩ := fun z hz ↦ by
      rcases z with u' | w
      · exact Finset.mem_map.mpr ⟨u', Finset.mem_erase.mpr
          ⟨(brooksBoundaryGraph_adj_inl_inl.mp ((mem_neighborFinset G _ _).mp hz)).1.symm,
            Finset.mem_univ _⟩, rfl⟩
      · exact (not_brooksBoundaryGraph_adj_inl_inr c Δ u w ((mem_neighborFinset G _ _).mp hz)).elim
    rw [← card_neighborFinset_eq_degree]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      Fintype.card_fin] at hcard; omega
  · rw [Fin.eq_zero a]; exact hdeg_c.le
  · have heq : G.neighborFinset (.inr (.inr b)) = {.inr (.inl 0)} := by
      ext (x | (a | b')) <;> simp [G, Fin.eq_zero]
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_singleton]; omega

private noncomputable def isoTopInduceInl {c Δ : ℕ} (g : Fin (c + 1) → Fin (c + 2))
    (hg : Function.Injective g)
    (hne : ∀ i j, s(g i, g j) ≠ s((⟨0, by omega⟩ : Fin (c + 2)), ⟨1, by omega⟩)) :
    (⊤ : SimpleGraph (Fin (c + 1))) ≃g
      (brooksBoundaryGraph c Δ).induce (Set.range (Sum.inl ∘ g)) where
  toEquiv := Equiv.ofInjective (Sum.inl ∘ g) (Sum.inl_injective.comp hg)
  map_rel_iff' {i j} := by
    change (brooksBoundaryGraph c Δ).Adj (.inl (g i)) (.inl (g j)) ↔ i ≠ j
    rw [brooksBoundaryGraph_adj_inl_inl]
    exact ⟨fun h hij ↦ h.1 (congrArg g hij), fun hij ↦ ⟨hg.ne hij, hne i j⟩⟩

/-- **Intended-domain joint non-vacuity witness**: there exists a uniform threshold `Δ₀ : ℕ` for
which the main upper-bound theorem holds and, simultaneously for every `Δ ≥ Δ₀`, the explicit
graph `brooksBoundaryGraph c Δ` ($K_{c+2}^- \oplus_g K_{1, \Delta}$) at the exact Brooks stability
boundary `c = Δ + 1 - k_Δ` satisfies `(brooksBoundaryGraph c Δ).maxDegree = Δ`,
`(Δ : ℤ) + 1 - brooksThresholdK Δ = c`, `(brooksBoundaryGraph c Δ).chromaticNumber = c + 1`,
`(brooksBoundaryGraph c Δ).chromaticVertexStability =`
`(brooksBoundaryGraph c Δ).indepChromaticVertexStability`, and contains two distinct intersecting
`(c + 1)`-vertex-critical subgraphs `H₁ ≠ H₂` with `(H₂.verts \ H₁.verts).Nonempty`. -/
theorem exists_joint_nonvacuity_upper_bound :
    ∃ Δ₀ : ℕ, ∀ {Δ : ℕ}, Δ₀ ≤ Δ →
      (∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℕ},
        G.maxDegree = Δ → (Δ : ℤ) + 1 - brooksThresholdK Δ ≤ c →
        G.chromaticNumber = (c + 1 : ℕ) →
        G.chromaticVertexStability = G.indepChromaticVertexStability) ∧
      ∃ (c : ℕ) (H₁ H₂ : (brooksBoundaryGraph c Δ).Subgraph),
        (brooksBoundaryGraph c Δ).maxDegree = Δ ∧
        (Δ : ℤ) + 1 - brooksThresholdK Δ = c ∧
        (brooksBoundaryGraph c Δ).chromaticNumber = (c + 1 : ℕ) ∧
        H₁ ≠ H₂ ∧ H₁.coe.IsVertexCritical (c + 1) ∧ H₂.coe.IsVertexCritical (c + 1) ∧
        (H₁.verts ∩ H₂.verts).Nonempty ∧ (H₂.verts \ H₁.verts).Nonempty ∧
        (brooksBoundaryGraph c Δ).chromaticVertexStability =
          (brooksBoundaryGraph c Δ).indepChromaticVertexStability := by
  refine ⟨upperBoundThreshold, fun {Δ} hΔ ↦ ⟨?_, ?_⟩⟩
  · intro V instFV G instDec c hdeg hc hchi
    exact chromaticVertexStability_eq_of_threshold hΔ G hdeg.le hc hchi
  · obtain ⟨k, hk4, hk_cast, _, h8k⟩ :=
      brooksThresholdK_bounds_of_thirty_three_le (thirty_three_le_upperBoundThreshold.trans hΔ)
    let c : ℕ := Δ + 1 - k
    have hc_eqZ : (Δ : ℤ) + 1 - brooksThresholdK Δ = c := by rw [← hk_cast]; omega
    let v₀ : Fin (c + 2) := ⟨0, by omega⟩
    let v₁ : Fin (c + 2) := ⟨1, by omega⟩
    let G := brooksBoundaryGraph c Δ
    have hG_deg : G.maxDegree = Δ := maxDegree_brooksBoundaryGraph (by omega)
    let H₁ : G.Subgraph := (⊤ : G.Subgraph).induce (Set.range (Sum.inl ∘ Fin.succAbove v₁))
    let H₂ : G.Subgraph := (⊤ : G.Subgraph).induce (Set.range (Sum.inl ∘ Fin.succ))
    have htop_crit : (⊤ : SimpleGraph (Fin (c + 1))).IsVertexCritical (c + 1) := by
      simpa using (isVertexCritical_top (V := Fin (c + 1)))
    have hH₁_crit : H₁.coe.IsVertexCritical (c + 1) := G.induce_eq_coe_induce_top _ ▸
      htop_crit.of_iso
        (isoTopInduceInl (Fin.succAbove v₁) (Fin.succAbove_right_injective (p := v₁))
          fun i j h ↦ (Sym2.eq_iff.mp h).elim (fun h1 ↦ Fin.succAbove_ne v₁ j h1.2)
            fun h2 ↦ Fin.succAbove_ne v₁ i h2.1)
    have hsucc_ne : ∀ i : Fin (c + 1), i.succ ≠ v₀ := fun i h ↦
      Nat.succ_ne_zero i.val (congrArg Fin.val h)
    have hH₂_crit : H₂.coe.IsVertexCritical (c + 1) := G.induce_eq_coe_induce_top _ ▸
      htop_crit.of_iso (isoTopInduceInl Fin.succ (Fin.succ_injective _) fun i j h ↦
        (Sym2.eq_iff.mp h).elim (fun h1 ↦ hsucc_ne i h1.1) fun h2 ↦ hsucc_ne j h2.2)
    have hG_col : G.Colorable (c + 1) := by
      let col : Fin (c + 2) ⊕ (Fin 1 ⊕ Fin Δ) → Fin (c + 1)
        | .inl u => ⟨u.val - 1, by omega⟩ | .inr (.inl _) => ⟨0, by omega⟩
        | .inr (.inr _) => ⟨1, by omega⟩
      refine ⟨Coloring.mk col fun {x y} hadj heq ↦ ?_⟩
      rcases x with u | (a | b) <;> rcases y with w | (a' | b')
      · obtain ⟨huw, hne_e⟩ := brooksBoundaryGraph_adj_inl_inl.mp hadj
        have hval : u.val - 1 = w.val - 1 := by simpa [col] using congrArg Fin.val heq
        have hne_val : u.val ≠ w.val := Fin.val_ne_of_ne huw
        exact hne_e (Sym2.eq_iff.mpr (if hu0 : u.val = 0 then
          Or.inl ⟨Fin.ext hu0, Fin.ext (show w.val = 1 by omega)⟩ else
          Or.inr ⟨Fin.ext (show u.val = 1 by omega), Fin.ext (show w.val = 0 by omega)⟩))
      · exact not_brooksBoundaryGraph_adj_inl_inr c Δ u (.inl a') hadj
      · exact not_brooksBoundaryGraph_adj_inl_inr c Δ u (.inr b') hadj
      · exact not_brooksBoundaryGraph_adj_inr_inl c Δ (.inl a) w hadj
      · exact not_brooksBoundaryGraph_adj_inr_inl_inl c Δ a a' hadj
      · exact absurd (congrArg Fin.val heq) (by simp [col])
      · exact not_brooksBoundaryGraph_adj_inr_inl c Δ (.inr b) w hadj
      · exact absurd (congrArg Fin.val heq) (by simp [col])
      · exact not_brooksBoundaryGraph_adj_inr_inr_inr c Δ b b' hadj
    have hG_chi : G.chromaticNumber = (c + 1 : ℕ) :=
      le_antisymm hG_col.chromaticNumber_le
        (hH₂_crit.chromaticNumber_eq ▸ chromaticNumber_mono_of_hom H₂.hom)
    have hinter_ne : (H₁.verts ∩ H₂.verts).Nonempty :=
      let idx₁ : Fin (c + 1) := ⟨1, by omega⟩
      ⟨.inl idx₁.succ, ⟨idx₁, congrArg Sum.inl
        (Fin.succAbove_of_le_castSucc v₁ idx₁ (by simp [v₁, idx₁]))⟩, ⟨idx₁, rfl⟩⟩
    have hsdiff_ne : (H₂.verts \ H₁.verts).Nonempty :=
      ⟨.inl (0 : Fin (c + 1)).succ, ⟨0, rfl⟩, fun ⟨i, hi⟩ ↦
        Fin.succAbove_ne v₁ i ((Sum.inl_injective hi).trans (Fin.ext (by simp [v₁])))⟩
    exact ⟨c, H₁, H₂, hG_deg, hc_eqZ, hG_chi,
      fun heq ↦ let ⟨_, hx₂, hx₁⟩ := hsdiff_ne; hx₁ (heq ▸ hx₂),
      hH₁_crit, hH₂_crit, hinter_ne, hsdiff_ne,
      chromaticVertexStability_eq_of_threshold hΔ G hG_deg.le hc_eqZ.le hG_chi⟩

end NonVacuityWitness

end Papers.arxiv_2203_13833
