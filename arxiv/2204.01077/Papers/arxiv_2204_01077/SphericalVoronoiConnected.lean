module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.SphericalVoronoiTrivalence

import PaperLib.Topology.Path.Arc
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Cell Frontier Cover and Connectedness of the Spherical Voronoi 1-Skeleton (`arXiv:2204.01077`)

Proves that every spherical order-$k$ Voronoi cell frontier is covered by the closed edge traces
(`frontier_subset_biUnion_closedEdgeSet`), and deduces connectedness of `sphericalVoronoiGraph`
from `isConnected_sphere` (`sphericalVoronoiGraph_connected`).

## Main declarations

- `frontier_subset_biUnion_closedEdgeSet`, `sphericalVoronoiGraph_connected`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Cell Frontier Decomposition and Graph Connectedness -/

section FrontierAndConnected

/-- The topological frontier in `S²` of any spherical order-$k$ Voronoi region `Q` lies in the
union of the closed edge traces of `sphericalVoronoiEdgePairs k A`. -/
theorem frontier_subset_biUnion_closedEdgeSet {k : ℕ}
    {A Q : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk1 : 1 ≤ k) (hkn : k ≤ A.card - 1) (hQ : Q ∈ sphericalVoronoiRegions k A) :
    sphericalVoronoiFrontier A Q ⊆
      ⋃ e ∈ sphericalVoronoiEdgePairs k A, closedEdgeSet A e.1 e.2 := by
  classical
  rcases mem_sphericalVoronoiRegions_iff.1 hQ with ⟨hQ_pow, _⟩
  rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
  have hQ_ne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hAQ_ne : (A \ Q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
  intro p hp
  rcases mem_sphericalVoronoiFrontier_iff_exists_eq.1 hp with ⟨hp_cell, q₀, hq₀, b₀, hb₀, heq₀⟩
  have hp_sp := (mem_sphericalVoronoiCell_iff.1 hp_cell).1
  let cmax := Q.sup' hQ_ne fun q ↦ inner ℝ p (siteLiftVec q)
  let cmin := (A \ Q).inf' hAQ_ne fun b ↦ inner ℝ p (siteLiftVec b)
  have hle_cmax : ∀ q ∈ Q, inner ℝ p (siteLiftVec q) ≤ cmax := fun q hq ↦
    Finset.le_sup' (fun q ↦ inner ℝ p (siteLiftVec q)) hq
  have hcmin_le : ∀ b ∈ A \ Q, cmin ≤ inner ℝ p (siteLiftVec b) := fun b hb ↦
    Finset.inf'_le (fun b ↦ inner ℝ p (siteLiftVec b)) hb
  have hcm_le : cmax ≤ cmin := by
    obtain ⟨q₁, hq₁, hq₁_eq⟩ := Finset.exists_mem_eq_sup' hQ_ne fun q ↦ inner ℝ p (siteLiftVec q)
    obtain ⟨b₁, hb₁, hb₁_eq⟩ := Finset.exists_mem_eq_inf' hAQ_ne fun b ↦ inner ℝ p (siteLiftVec b)
    dsimp only [cmax, cmin]; rw [hq₁_eq, hb₁_eq]
    exact (mem_sphericalVoronoiCell_iff.1 hp_cell).2 q₁ hq₁ b₁ hb₁
  have hcm_eq : cmax = cmin := by
    have h1 := hle_cmax q₀ hq₀
    have h2 := hcmin_le b₀ hb₀
    linarith
  let TQ := Q.filter fun q ↦ inner ℝ p (siteLiftVec q) = cmax
  let TB := (A \ Q).filter fun b ↦ inner ℝ p (siteLiftVec b) = cmax
  have hTQ_ne : TQ.Nonempty := ⟨q₀, Finset.mem_filter.2 ⟨hq₀, by
    have h1 := hle_cmax q₀ hq₀; have h2 := hcmin_le b₀ hb₀; linarith⟩⟩
  have hTB_ne : TB.Nonempty := ⟨b₀, Finset.mem_filter.2 ⟨hb₀, by
    have h1 := hle_cmax q₀ hq₀; have h2 := hcmin_le b₀ hb₀; linarith⟩⟩
  have hdisj : Disjoint TQ TB := Finset.disjoint_left.2 fun x h1 h2 ↦
    (Finset.mem_sdiff.1 (Finset.mem_filter.1 h2).1).2 (Finset.mem_filter.1 h1).1
  have hT_sub : TQ ∪ TB ⊆ A := Finset.union_subset
    ((Finset.filter_subset _ _).trans hQA) ((Finset.filter_subset _ _).trans Finset.sdiff_subset)
  have hT_card_le : (TQ ∪ TB).card ≤ 3 := by
    by_contra! hgt
    exact no_four_equal_score_of_generalPosition hgp hT_sub hgt hp_sp fun x hx ↦ by
      rcases Finset.mem_union.1 hx with h | h <;> exact (Finset.mem_filter.1 h).2
  rw [Finset.card_union_of_disjoint hdisj] at hT_card_le
  have hTQ_pos : 1 ≤ TQ.card := Finset.card_pos.2 hTQ_ne
  have hTB_pos : 1 ≤ TB.card := Finset.card_pos.2 hTB_ne
  have hcases : (TQ.card = 1 ∧ TB.card = 1) ∨ (TQ.card = 2 ∧ TB.card = 1) ∨
      (TQ.card = 1 ∧ TB.card = 2) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.1 h1
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.1 h2
    have hq_mem : q ∈ TQ := hq_eq ▸ Finset.mem_singleton_self q
    have hb_mem : b ∈ TB := hb_eq ▸ Finset.mem_singleton_self b
    have hqQ : q ∈ Q := (Finset.mem_filter.1 hq_mem).1
    have hbAQ : b ∈ A \ Q := (Finset.mem_filter.1 hb_mem).1
    have hqb : q ≠ b := fun heq ↦ (Finset.mem_sdiff.1 hbAQ).2 (heq ▸ hqQ)
    let S := Q.erase q
    let P := ({q, b} : Finset (EuclideanSpace ℝ (Fin 2)))
    have hS_pow : S ∈ A.powersetCard (k - 1) := Finset.mem_powersetCard.2
      ⟨(Finset.erase_subset q Q).trans hQA, by rw [Finset.card_erase_of_mem hqQ, hQc]⟩
    have hP_pow : P ∈ (A \ S).powersetCard 2 := Finset.mem_powersetCard.2 ⟨fun x hx ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hxq | hxb
      · rw [hxq]; exact Finset.mem_sdiff.2 ⟨hQA hqQ, Finset.notMem_erase q Q⟩
      · rw [hxb]; exact Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hbAQ).1,
          fun h ↦ (Finset.mem_sdiff.1 hbAQ).2 (Finset.erase_subset q Q h)⟩,
      Finset.card_pair hqb⟩
    have hp_open : p ∈ openEdgeSet A S P := by
      refine mem_openEdgeSet_iff.2 ⟨hp_sp, cmax, fun s hs ↦ ?_, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
      · have hsQ : s ∈ Q := Finset.erase_subset q Q hs
        have hsq : s ≠ q := (Finset.mem_erase.1 hs).1
        refine lt_of_le_of_ne (hle_cmax s hsQ) fun heq ↦ hsq ?_
        exact Finset.mem_singleton.1 (hq_eq ▸ Finset.mem_filter.2 ⟨hsQ, heq⟩)
      · rcases Finset.mem_insert.1 hx with hxq | hx'
        · rw [hxq]; exact (Finset.mem_filter.1 hq_mem).2
        · rw [Finset.mem_singleton.1 hx']; exact (Finset.mem_filter.1 hb_mem).2
      · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hy
        have hyQ : y ∉ Q := fun h ↦ hy.2.1 (Finset.mem_erase.2
          ⟨fun heq ↦ hy.2.2 (heq ▸ Finset.mem_insert_self q {b}), h⟩)
        have hyAQ : y ∈ A \ Q := Finset.mem_sdiff.2 ⟨hy.1, hyQ⟩
        have hyb : y ≠ b := fun heq ↦
          hy.2.2 (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        refine lt_of_le_of_ne (hcm_eq ▸ hcmin_le y hyAQ) fun heq ↦ hyb ?_
        exact Finset.mem_singleton.1 (hb_eq ▸ Finset.mem_filter.2 ⟨hyAQ, heq.symm⟩)
    exact Set.mem_iUnion₂.2 ⟨(S, P),
      mem_sphericalVoronoiEdgePairs_iff.2 ⟨hS_pow, hP_pow, ⟨p, hp_open⟩⟩,
      openEdgeSet_subset_closedEdgeSet A S P hp_open⟩
  · obtain ⟨q₁, q₂, _, _⟩ := Finset.card_eq_two.1 h1
    let T := TQ ∪ TB
    have hT_pow : T ∈ A.powersetCard 3 := Finset.mem_powersetCard.2
      ⟨hT_sub, by rw [Finset.card_union_of_disjoint hdisj, h1, h2]⟩
    have hcT : ∀ t ∈ T, inner ℝ p (siteLiftVec t) = cmax := fun t ht ↦ by
      rcases Finset.mem_union.1 ht with h | h <;> exact (Finset.mem_filter.1 h).2
    have hneT : ∀ y ∈ A \ T, inner ℝ p (siteLiftVec y) ≠ cmax := fun y hy heq ↦ by
      have hyA := (Finset.mem_sdiff.1 hy).1
      have hyT := (Finset.mem_sdiff.1 hy).2
      by_cases hyQ : y ∈ Q
      · exact hyT (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyQ, heq⟩))
      · exact hyT (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hyA, hyQ⟩, heq⟩))
    have hfilt_eq : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < cmax) = Q \ TQ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, TQ, not_and]
      constructor
      · rintro ⟨hxA, hlt⟩
        have hxQ : x ∈ Q := by
          by_contra hxQ
          have h1 := hcm_eq ▸ hcmin_le x (Finset.mem_sdiff.2 ⟨hxA, hxQ⟩)
          linarith
        exact ⟨hxQ, fun _ ↦ hlt.ne⟩
      · rintro ⟨hxQ, hne_x⟩
        exact ⟨hQA hxQ, lt_of_le_of_ne (hle_cmax x hxQ) (hne_x hxQ)⟩
    have hS₀_card : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < cmax).card =
        if true then k - 2 else k - 1 := by
      have hsub_TQ : TQ ⊆ Q := Finset.filter_subset _ _
      rw [hfilt_eq, Finset.card_sdiff_of_subset hsub_TQ, hQc, h1, ite_eq_left rfl]
    have hk2 : 2 ≤ k := by
      have hle : TQ.card ≤ Q.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hq₁_mem : q₁ ∈ T := Finset.mem_union_left _ (by rw [‹TQ = {q₁, q₂}›]; simp)
    obtain ⟨he, hp_cl⟩ := exists_edge_of_vertex_triple hp_sp hT_pow hcT hneT true
      hS₀_card (fun _ ↦ hk2) hq₁_mem
    exact Set.mem_biUnion he hp_cl
  · obtain ⟨b₁, b₂, _, _⟩ := Finset.card_eq_two.1 h2
    let T := TQ ∪ TB
    have hT_pow : T ∈ A.powersetCard 3 := Finset.mem_powersetCard.2
      ⟨hT_sub, by rw [Finset.card_union_of_disjoint hdisj, h1, h2]⟩
    have hcT : ∀ t ∈ T, inner ℝ p (siteLiftVec t) = cmax := fun t ht ↦ by
      rcases Finset.mem_union.1 ht with h | h <;> exact (Finset.mem_filter.1 h).2
    have hneT : ∀ y ∈ A \ T, inner ℝ p (siteLiftVec y) ≠ cmax := fun y hy heq ↦ by
      have hyA := (Finset.mem_sdiff.1 hy).1
      have hyT := (Finset.mem_sdiff.1 hy).2
      by_cases hyQ : y ∈ Q
      · exact hyT (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hyQ, heq⟩))
      · exact hyT (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hyA, hyQ⟩, heq⟩))
    have hfilt_eq : A.filter (fun b ↦ inner ℝ p (siteLiftVec b) < cmax) = Q \ TQ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_sdiff, TQ, not_and]
      constructor
      · rintro ⟨hxA, hlt⟩
        have hxQ : x ∈ Q := by
          by_contra hxQ
          have h1 := hcm_eq ▸ hcmin_le x (Finset.mem_sdiff.2 ⟨hxA, hxQ⟩)
          linarith
        exact ⟨hxQ, fun _ ↦ hlt.ne⟩
      · rintro ⟨hxQ, hne_x⟩
        exact ⟨hQA hxQ, lt_of_le_of_ne (hle_cmax x hxQ) (hne_x hxQ)⟩
    have hS₀_card : (A.filter fun b ↦ inner ℝ p (siteLiftVec b) < cmax).card =
        if false then k - 2 else k - 1 := by
      have hsub_TQ : TQ ⊆ Q := Finset.filter_subset _ _
      rw [hfilt_eq, Finset.card_sdiff_of_subset hsub_TQ, hQc, h1, ite_eq_right Bool.false_ne_true]
    have hb₁_mem : b₁ ∈ T := Finset.mem_union_right _ (by rw [‹TB = {b₁, b₂}›]; simp)
    obtain ⟨he, hp_cl⟩ := exists_edge_of_vertex_triple hp_sp hT_pow hcT hneT false
      hS₀_card (fun h ↦ Bool.noConfusion h) hb₁_mem
    exact Set.mem_biUnion he hp_cl

private lemma nonempty_sphericalVoronoiVertices {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk1 : 1 ≤ k) (hkn : k ≤ A.card - 1) :
    (sphericalVoronoiVertices k A).Nonempty := by
  classical
  have hp_sp : northernLift (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := northernLift_mem_sphere 0
  have hcov := sphere_eq_biUnion_sphericalVoronoiCell (A := A) (k := k) (by omega)
  have hp_mem : northernLift 0 ∈ ⋃ Q ∈ A.powersetCard k, sphericalVoronoiCell A Q :=
    hcov ▸ hp_sp
  rw [Set.mem_iUnion₂] at hp_mem
  obtain ⟨Q, hQ_pow, hp_cell⟩ := hp_mem
  rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
  have hQ_ne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hAQ_ne : (A \ Q).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
  obtain ⟨p₀, hp₀_open, -⟩ :=
    exists_openCell_near_of_mem_cell hgp hQA hQ_ne hAQ_ne hp_cell one_pos
  have hQ_reg : Q ∈ sphericalVoronoiRegions k A :=
    mem_sphericalVoronoiRegions_iff.2 ⟨hQ_pow, ⟨p₀, hp₀_open⟩⟩
  obtain ⟨q₀, hq₀⟩ := id hQ_ne
  obtain ⟨b₀, hb₀⟩ := id hAQ_ne
  obtain ⟨p_fr, hp_fr, -⟩ := exists_mem_sphericalVoronoiFrontier_inner_ne hA hgp hQA hQ_ne
    hAQ_ne ⟨northernLift 0, hp_cell⟩ hq₀ hb₀
  have hp_un := frontier_subset_biUnion_closedEdgeSet hA hgp hk1 hkn hQ_reg hp_fr
  rw [Set.mem_iUnion₂] at hp_un
  obtain ⟨⟨S, P⟩, he, -⟩ := hp_un
  obtain ⟨v₁, _, _, _, hv₁, -⟩ := exists_edgeArc_param hA hgp he
  exact ⟨v₁, hv₁⟩

/-- Connectedness of the spherical order-$k$ Voronoi 1-skeleton for `4 ≤ A.card` in general
position and `1 ≤ k ≤ A.card - 1`. -/
theorem sphericalVoronoiGraph_connected {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    (hk1 : 1 ≤ k) (hkn : k ≤ A.card - 1) :
    (sphericalVoronoiGraph k A).Connected := by
  classical
  have : Nonempty ↥(sphericalVoronoiVertices k A) :=
    (nonempty_sphericalVoronoiVertices hA hgp hk1 hkn).to_subtype
  by_contra hnot_conn
  obtain ⟨v₀⟩ := (inferInstance : Nonempty ↥(sphericalVoronoiVertices k A))
  let C : Set ↥(sphericalVoronoiVertices k A) :=
    {w | (sphericalVoronoiGraph k A).Reachable v₀ w}
  have hv₀C : v₀ ∈ C := SimpleGraph.Reachable.refl v₀
  have hCc_ne : Cᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    exact hnot_conn ((SimpleGraph.connected_iff_exists_forall_reachable
      (sphericalVoronoiGraph k A)).2 ⟨v₀, fun w ↦ by
        change w ∈ C; rw [hemp]; exact Set.mem_univ w⟩)
  obtain ⟨v₁, hv₁C⟩ := hCc_ne
  have hno_adj : ∀ u ∈ C, ∀ w ∈ Cᶜ, ¬ (sphericalVoronoiGraph k A).Adj u w := by
    intro u hu w hw hadj
    exact hw (hu.trans hadj.reachable)
  let EP := sphericalVoronoiEdgePairs k A
  let EP₁ := EP.filter fun e ↦ ∃ v ∈ C, v.1 ∈ closedEdgeSet A e.1 e.2
  let EP₂ := EP.filter fun e ↦ ∃ v ∈ Cᶜ, v.1 ∈ closedEdgeSet A e.1 e.2
  have hEP_part : ∀ e ∈ EP, e ∈ EP₁ ∨ e ∈ EP₂ := by
    intro e he
    obtain ⟨u₁, u₂, γ, hu₁₂, hu₁, hu₂, _, hrange, _, -⟩ := exists_edgeArc_param hA hgp he
    by_cases hu₁C : (⟨u₁, hu₁⟩ : ↥(sphericalVoronoiVertices k A)) ∈ C
    · exact Or.inl (Finset.mem_filter.2 ⟨he, ⟨u₁, hu₁⟩, hu₁C, hrange ▸ γ.source_mem_range⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨he, ⟨u₁, hu₁⟩, hu₁C, hrange ▸ γ.source_mem_range⟩)
  have hEP_disj : Disjoint EP₁ EP₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨S, P⟩ h1 h2
    obtain ⟨he, ⟨u, huC, hu_cl⟩⟩ := Finset.mem_filter.1 h1
    obtain ⟨_, ⟨w, hwC, hw_cl⟩⟩ := Finset.mem_filter.1 h2
    have huw : u ≠ w := fun heq ↦ hwC (heq ▸ huC)
    exact hno_adj u huC w hwC (sphericalVoronoiGraph_adj_iff.2 ⟨huw, S, P, he, hu_cl, hw_cl⟩)
  let E₁ : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ e ∈ EP₁, closedEdgeSet A e.1 e.2
  let E₂ : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ e ∈ EP₂, closedEdgeSet A e.1 e.2
  have hE_disj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rw [Set.mem_iUnion₂] at hp1 hp2
    rcases hp1 with ⟨e₁, he₁, hp_cl₁⟩
    rcases hp2 with ⟨e₂, he₂, hp_cl₂⟩
    have he₁' := (Finset.mem_filter.1 he₁).1
    have he₂' := (Finset.mem_filter.1 he₂).1
    have he₁₂ : e₁ ≠ e₂ := fun heq ↦ Finset.disjoint_left.1 hEP_disj he₁ (heq ▸ he₂)
    by_cases hpV : p ∈ sphericalVoronoiVertices k A
    · obtain ⟨u, huC, hu_cl⟩ := (Finset.mem_filter.1 he₁).2
      obtain ⟨w, hwC, hw_cl⟩ := (Finset.mem_filter.1 he₂).2
      let pv : ↥(sphericalVoronoiVertices k A) := ⟨p, hpV⟩
      by_cases hpu : p = u.1
      · have hpv_eq : pv = u := Subtype.ext hpu
        have hpw : p ≠ w.1 := fun h ↦ hwC (Subtype.ext (hpu.symm.trans h) ▸ huC)
        exact hno_adj pv (hpv_eq ▸ huC) w hwC
          (sphericalVoronoiGraph_adj_iff.2
            ⟨fun h ↦ hpw (congrArg Subtype.val h), e₂.1, e₂.2, he₂', hp_cl₂, hw_cl⟩)
      · exact hno_adj u huC pv (fun h ↦ by
          by_cases hpw : p = w.1
          · have hpv_eq : pv = w := Subtype.ext hpw
            exact hwC (hpv_eq ▸ h)
          · exact hno_adj pv h w hwC
              (sphericalVoronoiGraph_adj_iff.2
                ⟨fun heq ↦ hpw (congrArg Subtype.val heq), e₂.1, e₂.2, he₂', hp_cl₂, hw_cl⟩))
          (sphericalVoronoiGraph_adj_iff.2
            ⟨fun heq ↦ hpu (congrArg Subtype.val heq).symm, e₁.1, e₁.2, he₁', hu_cl, hp_cl₁⟩)
    · obtain ⟨v₁, v₂, γ₁, _, hv₁, hv₂, hγ₁, hr₁, hi₁, -⟩ := exists_edgeArc_param hA hgp he₁'
      obtain ⟨w₁, w₂, γ₂, _, hw₁, hw₂, hγ₂, hr₂, hi₂, -⟩ := exists_edgeArc_param hA hgp he₂'
      have hp_open₁ : p ∈ openEdgeSet A e₁.1 e₁.2 := by
        rw [← hi₁, ← Path.range_sdiff_endpoints_eq_image_Ioo hγ₁]
        exact ⟨hr₁.symm ▸ hp_cl₁, fun hm ↦ hpV (hm.elim (fun h ↦ h ▸ hv₁) (fun h ↦ h ▸ hv₂))⟩
      have hp_open₂ : p ∈ openEdgeSet A e₂.1 e₂.2 := by
        rw [← hi₂, ← Path.range_sdiff_endpoints_eq_image_Ioo hγ₂]
        exact ⟨hr₂.symm ▸ hp_cl₂, fun hm ↦ hpV (hm.elim (fun h ↦ h ▸ hw₁) (fun h ↦ h ▸ hw₂))⟩
      exact Set.disjoint_left.1 (disjoint_openEdgeSet he₁' he₂' he₁₂) hp_open₁ hp_open₂
  have hE₁_closed : IsClosed E₁ := EP₁.finite_toSet.isClosed_biUnion fun e he ↦ by
    rcases mem_sphericalVoronoiEdgePairs_iff.1 (Finset.mem_filter.1 he).1 with ⟨_, hP, -⟩
    have hP_ne : e.2.Nonempty :=
      Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
    exact isClosed_closedEdgeSet hP_ne
  have hE₂_closed : IsClosed E₂ := EP₂.finite_toSet.isClosed_biUnion fun e he ↦ by
    rcases mem_sphericalVoronoiEdgePairs_iff.1 (Finset.mem_filter.1 he).1 with ⟨_, hP, -⟩
    have hP_ne : e.2.Nonempty :=
      Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hP).2]; omega)
    exact isClosed_closedEdgeSet hP_ne
  let R := sphericalVoronoiRegions k A
  have hR_sub_E : ∀ Q ∈ R,
      sphericalVoronoiFrontier A Q ⊆ E₁ ∨ sphericalVoronoiFrontier A Q ⊆ E₂ := by
    intro Q hQ
    have hfr_sub := frontier_subset_biUnion_closedEdgeSet hA hgp hk1 hkn hQ
    have hfr_cov : sphericalVoronoiFrontier A Q ⊆ E₁ ∪ E₂ := fun p hp ↦ by
      obtain ⟨e, he, hp_cl⟩ := Set.mem_iUnion₂.1 (hfr_sub hp)
      rcases hEP_part e he with h1 | h2
      · exact Or.inl (Set.mem_biUnion h1 hp_cl)
      · exact Or.inr (Set.mem_biUnion h2 hp_cl)
    rcases mem_sphericalVoronoiRegions_iff.1 hQ with ⟨hQ_pow, ⟨p_op, hp_op⟩⟩
    rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
    have hQ_ne : Q.Nonempty := Finset.card_pos.1 (by omega)
    have hAQ_ne : (A \ Q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
    have hconn_fr := isConnected_sphericalVoronoiFrontier hA hgp hQA hQ_ne hAQ_ne
      ⟨p_op, sphericalVoronoiOpenCell_subset_cell A Q hp_op⟩
    by_contra hnot
    rw [not_or] at hnot
    obtain ⟨x₁, hx₁_fr, hx₁_not⟩ := Set.not_subset.1 hnot.1
    obtain ⟨x₂, hx₂_fr, hx₂_not⟩ := Set.not_subset.1 hnot.2
    have hx₁_E2 : x₁ ∈ E₂ := (hfr_cov hx₁_fr).resolve_left hx₁_not
    have hx₂_E1 : x₂ ∈ E₁ := (hfr_cov hx₂_fr).resolve_right hx₂_not
    obtain ⟨z, _, hz1, hz2⟩ := isPreconnected_closed_iff.1 hconn_fr.isPreconnected E₁ E₂
      hE₁_closed hE₂_closed hfr_cov ⟨x₂, hx₂_fr, hx₂_E1⟩ ⟨x₁, hx₁_fr, hx₁_E2⟩
    exact Set.disjoint_left.1 hE_disj hz1 hz2
  let R₁ := R.filter fun Q ↦ sphericalVoronoiFrontier A Q ⊆ E₁
  let R₂ := R.filter fun Q ↦ sphericalVoronoiFrontier A Q ⊆ E₂
  let F₁ : Set (EuclideanSpace ℝ (Fin 3)) := E₁ ∪ ⋃ Q ∈ R₁, sphericalVoronoiCell A Q
  let F₂ : Set (EuclideanSpace ℝ (Fin 3)) := E₂ ∪ ⋃ Q ∈ R₂, sphericalVoronoiCell A Q
  have hF₁_closed : IsClosed F₁ := hE₁_closed.union
    (R₁.finite_toSet.isClosed_biUnion fun Q _ ↦ isClosed_sphericalVoronoiCell A Q)
  have hF₂_closed : IsClosed F₂ := hE₂_closed.union
    (R₂.finite_toSet.isClosed_biUnion fun Q _ ↦ isClosed_sphericalVoronoiCell A Q)
  have hF₁_ne : F₁.Nonempty := by
    have hdeg := sphericalVoronoiGraph_degree_eq_three hA hgp v₀
    rw [← (sphericalVoronoiGraph k A).card_neighborFinset_eq_degree] at hdeg
    have hpos : 0 < ((sphericalVoronoiGraph k A).neighborFinset v₀).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
    rw [SimpleGraph.mem_neighborFinset, sphericalVoronoiGraph_adj_iff] at hw
    obtain ⟨_, S, P, he, hv₀_cl, _⟩ := hw
    exact ⟨v₀.1, Or.inl (Set.mem_biUnion (Finset.mem_filter.2 ⟨he, v₀, hv₀C, hv₀_cl⟩) hv₀_cl)⟩
  have hF₂_ne : F₂.Nonempty := by
    have hdeg := sphericalVoronoiGraph_degree_eq_three hA hgp v₁
    rw [← (sphericalVoronoiGraph k A).card_neighborFinset_eq_degree] at hdeg
    have hpos : 0 < ((sphericalVoronoiGraph k A).neighborFinset v₁).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
    rw [SimpleGraph.mem_neighborFinset, sphericalVoronoiGraph_adj_iff] at hw
    obtain ⟨_, S, P, he, hv₁_cl, _⟩ := hw
    exact ⟨v₁.1, Or.inl (Set.mem_biUnion (Finset.mem_filter.2 ⟨he, v₁, hv₁C, hv₁_cl⟩) hv₁_cl)⟩
  have hF_cov : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ F₁ ∪ F₂ := by
    intro p hp_sp
    have hcov := sphere_eq_biUnion_sphericalVoronoiCell (A := A) (k := k) (by omega)
    have hp_mem : p ∈ ⋃ Q ∈ A.powersetCard k, sphericalVoronoiCell A Q := hcov ▸ hp_sp
    obtain ⟨Q, hQ_pow, hp_cell⟩ := Set.mem_iUnion₂.1 hp_mem
    rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
    have hQ_ne : Q.Nonempty := Finset.card_pos.1 (by omega)
    have hAQ_ne : (A \ Q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
    obtain ⟨p_op, hp_op⟩ :=
      (nonempty_sphericalVoronoiOpenCell_iff hgp hQA hQ_ne hAQ_ne).2 ⟨p, hp_cell⟩
    have hQ_reg : Q ∈ R := mem_sphericalVoronoiRegions_iff.2 ⟨hQ_pow, ⟨p_op, hp_op⟩⟩
    rcases hR_sub_E Q hQ_reg with h1 | h2
    · exact Or.inl (Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨hQ_reg, h1⟩) hp_cell))
    · exact Or.inr (Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨hQ_reg, h2⟩) hp_cell))
  have hR_disj : Disjoint R₁ R₂ := by
    rw [Finset.disjoint_left]
    intro Q h1 h2
    obtain ⟨hQ_reg, hE1⟩ := Finset.mem_filter.1 h1
    obtain ⟨_, hE2⟩ := Finset.mem_filter.1 h2
    rcases mem_sphericalVoronoiRegions_iff.1 hQ_reg with ⟨hQ_pow, ⟨p_op, hp_op⟩⟩
    rcases Finset.mem_powersetCard.1 hQ_pow with ⟨hQA, hQc⟩
    have hQ_ne : Q.Nonempty := Finset.card_pos.1 (by omega)
    have hAQ_ne : (A \ Q).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hQA]; omega
    obtain ⟨q₀, hq₀⟩ := id hQ_ne
    obtain ⟨b₀, hb₀⟩ := id hAQ_ne
    obtain ⟨p_fr, hp_fr, -⟩ := exists_mem_sphericalVoronoiFrontier_inner_ne hA hgp hQA
      hQ_ne hAQ_ne ⟨p_op, sphericalVoronoiOpenCell_subset_cell A Q hp_op⟩ hq₀ hb₀
    exact Set.disjoint_left.1 hE_disj (hE1 hp_fr) (hE2 hp_fr)
  have hcell_open_disj : ∀ {Q₁ Q₂ : Finset (EuclideanSpace ℝ (Fin 2))},
      Q₁ ∈ A.powersetCard k → Q₂ ∈ A.powersetCard k → Q₁ ≠ Q₂ →
      Disjoint (sphericalVoronoiCell A Q₁) (sphericalVoronoiOpenCell A Q₂) := by
    intro Q₁ Q₂ hQ₁ hQ₂ hne
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hnot : ¬ Q₁ ⊆ Q₂ := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.1 hQ₁).2, (Finset.mem_powersetCard.1 hQ₂).2]))
    have hnot2 : ¬ Q₂ ⊆ Q₁ := fun hsub ↦ hne.symm (Finset.eq_of_subset_of_card_le hsub
      (by rw [(Finset.mem_powersetCard.1 hQ₁).2, (Finset.mem_powersetCard.1 hQ₂).2]))
    obtain ⟨q₁, hq₁, hq₁_not⟩ := Finset.not_subset.1 hnot
    obtain ⟨q₂, hq₂, hq₂_not⟩ := Finset.not_subset.1 hnot2
    have h1 := (mem_sphericalVoronoiCell_iff.1 hp₁).2 q₁ hq₁ q₂
      (Finset.mem_sdiff.2 ⟨(Finset.mem_powersetCard.1 hQ₂).1 hq₂, hq₂_not⟩)
    have h2 := (mem_sphericalVoronoiOpenCell_iff.1 hp₂).2 q₂ hq₂ q₁
      (Finset.mem_sdiff.2 ⟨(Finset.mem_powersetCard.1 hQ₁).1 hq₁, hq₁_not⟩)
    linarith
  have hF_disj : Disjoint F₁ F₂ := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    rcases hp1 with hpE1 | hpC1 <;> rcases hp2 with hpE2 | hpC2
    · exact Set.disjoint_left.1 hE_disj hpE1 hpE2
    · obtain ⟨e, he, hp_cl⟩ := Set.mem_iUnion₂.1 hpE1
      obtain ⟨Q, hQ, hp_cell⟩ := Set.mem_iUnion₂.1 hpC2
      obtain ⟨hQ_reg, hE2⟩ := Finset.mem_filter.1 hQ
      have hQ_pow := (mem_sphericalVoronoiRegions_iff.1 hQ_reg).1
      have hp_not_open : p ∉ sphericalVoronoiOpenCell A Q :=
        Set.disjoint_right.1 (disjoint_openCell_closedEdgeSet hk1 hQ_pow
          (Finset.mem_filter.1 he).1) hp_cl
      have hp_fr : p ∈ sphericalVoronoiFrontier A Q :=
        mem_sphericalVoronoiFrontier_iff.2 ⟨hp_cell, hp_not_open⟩
      exact Set.disjoint_left.1 hE_disj hpE1 (hE2 hp_fr)
    · obtain ⟨Q, hQ, hp_cell⟩ := Set.mem_iUnion₂.1 hpC1
      obtain ⟨e, he, hp_cl⟩ := Set.mem_iUnion₂.1 hpE2
      obtain ⟨hQ_reg, hE1⟩ := Finset.mem_filter.1 hQ
      have hQ_pow := (mem_sphericalVoronoiRegions_iff.1 hQ_reg).1
      have hp_not_open : p ∉ sphericalVoronoiOpenCell A Q :=
        Set.disjoint_right.1 (disjoint_openCell_closedEdgeSet hk1 hQ_pow
          (Finset.mem_filter.1 he).1) hp_cl
      have hp_fr : p ∈ sphericalVoronoiFrontier A Q :=
        mem_sphericalVoronoiFrontier_iff.2 ⟨hp_cell, hp_not_open⟩
      exact Set.disjoint_left.1 hE_disj (hE1 hp_fr) hpE2
    · obtain ⟨Q₁, hQ₁, hp_cell₁⟩ := Set.mem_iUnion₂.1 hpC1
      obtain ⟨Q₂, hQ₂, hp_cell₂⟩ := Set.mem_iUnion₂.1 hpC2
      obtain ⟨hQ₁_reg, hE1⟩ := Finset.mem_filter.1 hQ₁
      obtain ⟨hQ₂_reg, hE2⟩ := Finset.mem_filter.1 hQ₂
      have hne : Q₁ ≠ Q₂ := fun heq ↦ Finset.disjoint_left.1 hR_disj hQ₁ (heq ▸ hQ₂)
      have hQ₁_pow := (mem_sphericalVoronoiRegions_iff.1 hQ₁_reg).1
      have hQ₂_pow := (mem_sphericalVoronoiRegions_iff.1 hQ₂_reg).1
      have hp_not_open₁ : p ∉ sphericalVoronoiOpenCell A Q₁ :=
        Set.disjoint_left.1 (hcell_open_disj hQ₂_pow hQ₁_pow hne.symm) hp_cell₂
      have hp_not_open₂ : p ∉ sphericalVoronoiOpenCell A Q₂ :=
        Set.disjoint_left.1 (hcell_open_disj hQ₁_pow hQ₂_pow hne) hp_cell₁
      exact Set.disjoint_left.1 hE_disj
        (hE1 (mem_sphericalVoronoiFrontier_iff.2 ⟨hp_cell₁, hp_not_open₁⟩))
        (hE2 (mem_sphericalVoronoiFrontier_iff.2 ⟨hp_cell₂, hp_not_open₂⟩))
  have hF₁_meet : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ F₁).Nonempty := by
    obtain ⟨p, hp⟩ := hF₁_ne
    refine ⟨p, ?_, hp⟩
    rcases hp with hp | hp
    · obtain ⟨e, _, hp_cl⟩ := Set.mem_iUnion₂.1 hp
      exact (mem_closedEdgeSet_iff.1 hp_cl).1
    · obtain ⟨Q, _, hp_cell⟩ := Set.mem_iUnion₂.1 hp
      exact (mem_sphericalVoronoiCell_iff.1 hp_cell).1
  have hF₂_meet : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∩ F₂).Nonempty := by
    obtain ⟨p, hp⟩ := hF₂_ne
    refine ⟨p, ?_, hp⟩
    rcases hp with hp | hp
    · obtain ⟨e, _, hp_cl⟩ := Set.mem_iUnion₂.1 hp
      exact (mem_closedEdgeSet_iff.1 hp_cl).1
    · obtain ⟨Q, _, hp_cell⟩ := Set.mem_iUnion₂.1 hp
      exact (mem_sphericalVoronoiCell_iff.1 hp_cell).1
  have hsp_conn : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one
  obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 hsp_conn.isPreconnected F₁ F₂
    hF₁_closed hF₂_closed hF_cov hF₁_meet hF₂_meet
  exact Set.disjoint_left.1 hF_disj hp1 hp2

end FrontierAndConnected

end Papers.arxiv_2204_01077

end
