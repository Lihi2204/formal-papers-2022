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

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2204_01077.SphericalVoronoiCellTopology
public import Papers.arxiv_2204_01077.SphericalVoronoiEdgeArcs

import PaperLib.Topology.Path.Arc

/-!
# Spherical Order-$k$ Voronoi 1-Skeleton Graph (`arXiv:2204.01077`, §2.4)

Proves unique edge recovery from two closed-edge points (`eq_of_two_mem_closedEdgeSet`),
constructs the 1-skeleton simple graph `sphericalVoronoiGraph k A` on `sphericalVoronoiVertices`,
establishes oriented arc extraction (`exists_edgeArc_of_adj`), and proves
`card_edgeFinset_sphericalVoronoiGraph`.

## Main declarations

- `eq_of_two_mem_closedEdgeSet`, `sphericalVoronoiGraph`, `sphericalVoronoiGraph_adj_def`,
  `sphericalVoronoiGraph_adj_iff`
- `endpoints_mem_of_closedEdgeSet`, `exists_edgeArc_of_adj`,
  `ncard_edgeSet_sphericalVoronoiGraph`

## Source correspondence

- `Brillouin_20240318.tex`, Section 2.4 (lines 412–425).

## Formalization Notes

None.
-/

public section

open scoped Finset RealInnerProductSpace

namespace Papers.arxiv_2204_01077

/-! ### Edge Uniqueness and Skeleton Graph -/

section SkeletonGraph

private lemma midpoint_mem_openEdgeSet {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hS_sub : S ⊆ A) (hP_sub : P ⊆ A \ S) (hP_card : P.card = 2)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closedEdgeSet A S P) (hy : y ∈ closedEdgeSet A S P)
    (hxy : x ≠ y) (hne_neg : y ≠ -x) :
    ‖x + y‖⁻¹ • (x + y) ∈ openEdgeSet A S P := by
  classical
  rcases mem_closedEdgeSet_iff.1 hx with ⟨hx_sp, cx, hsx, hPx, hyx⟩
  rcases mem_closedEdgeSet_iff.1 hy with ⟨hy_sp, cy, hsy, hPy, hyy⟩
  have hm_ne : x + y ≠ 0 := fun h ↦ hne_neg (eq_neg_of_add_eq_zero_right h)
  have hm_pos : 0 < ‖x + y‖ := norm_pos_iff.2 hm_ne
  have hp_sp : ‖x + y‖⁻¹ • (x + y) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hm_pos, inv_mul_cancel₀ hm_pos.ne']
  have hpair_not_both : ∀ z ∈ A \ P,
      ¬ (inner ℝ x (siteLiftVec z) = cx ∧ inner ℝ y (siteLiftVec z) = cy) := by
    rintro z hz ⟨hzx, hzy⟩
    have hzP := (Finset.mem_sdiff.1 hz).2
    have hcard3 : (insert z P).card = 3 := by
      rw [Finset.card_insert_of_notMem hzP, hP_card]
    obtain ⟨p₀, -, htri⟩ := tripleEquidistantSet_eq_pair_of_card_three hcard3
    have hx_tri : x ∈ tripleEquidistantSet (insert z P) := by
      refine mem_tripleEquidistantSet_iff.2 ⟨hx_sp, fun u hu v hv ↦ ?_⟩
      have hu_eq : inner ℝ x (siteLiftVec u) = cx :=
        (Finset.mem_insert.1 hu).elim (fun h ↦ h ▸ hzx) (fun h ↦ hPx u h)
      have hv_eq : inner ℝ x (siteLiftVec v) = cx :=
        (Finset.mem_insert.1 hv).elim (fun h ↦ h ▸ hzx) (fun h ↦ hPx v h)
      rw [hu_eq, hv_eq]
    have hy_tri : y ∈ tripleEquidistantSet (insert z P) := by
      refine mem_tripleEquidistantSet_iff.2 ⟨hy_sp, fun u hu v hv ↦ ?_⟩
      have hu_eq : inner ℝ y (siteLiftVec u) = cy :=
        (Finset.mem_insert.1 hu).elim (fun h ↦ h ▸ hzy) (fun h ↦ hPy u h)
      have hv_eq : inner ℝ y (siteLiftVec v) = cy :=
        (Finset.mem_insert.1 hv).elim (fun h ↦ h ▸ hzy) (fun h ↦ hPy v h)
      rw [hu_eq, hv_eq]
    rw [htri] at hx_tri hy_tri
    rcases hx_tri with rfl | rfl <;> rcases hy_tri with h | h
    · exact hxy h.symm
    · exact hne_neg h
    · exact hne_neg (by rw [h, neg_neg])
    · exact hxy h.symm
  refine mem_openEdgeSet_iff.2 ⟨hp_sp, ‖x + y‖⁻¹ * (cx + cy), fun s hs ↦ ?_,
    fun u hu ↦ ?_, fun w hw ↦ ?_⟩
  · have hsP : s ∉ P := fun h ↦ (Finset.mem_sdiff.1 (hP_sub h)).2 hs
    have h1 := hsx s hs
    have h2 := hsy s hs
    have hnot := hpair_not_both s (Finset.mem_sdiff.2 ⟨hS_sub hs, hsP⟩)
    have hsum : inner ℝ x (siteLiftVec s) + inner ℝ y (siteLiftVec s) < cx + cy := by
      rcases h1.lt_or_eq with h1' | h1'
      · linarith
      · rcases h2.lt_or_eq with h2' | h2'
        · linarith
        · exact False.elim (hnot ⟨h1', h2'⟩)
    rw [real_inner_smul_left, inner_add_left]
    exact mul_lt_mul_of_pos_left hsum (inv_pos.2 hm_pos)
  · rw [real_inner_smul_left, inner_add_left, hPx u hu, hPy u hu]
  · rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hw
    have hw_diff : w ∈ A \ (S ∪ P) :=
      Finset.mem_sdiff.2 ⟨hw.1, Finset.mem_union.not.2 (not_or.2 hw.2)⟩
    have h1 := hyx w hw_diff
    have h2 := hyy w hw_diff
    have hnot := hpair_not_both w (Finset.mem_sdiff.2 ⟨hw.1, hw.2.2⟩)
    have hsum : cx + cy < inner ℝ x (siteLiftVec w) + inner ℝ y (siteLiftVec w) := by
      rcases h1.lt_or_eq with h1' | h1'
      · linarith
      · rcases h2.lt_or_eq with h2' | h2'
        · linarith
        · exact False.elim (hnot ⟨h1'.symm, h2'.symm⟩)
    rw [real_inner_smul_left, inner_add_left]
    exact mul_lt_mul_of_pos_left hsum (inv_pos.2 hm_pos)

/-- Uniquely recovers the edge index `(S, P)` from two distinct points on `closedEdgeSet`. -/
theorem eq_of_two_mem_closedEdgeSet {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {S₁ P₁ S₂ P₂ : Finset (EuclideanSpace ℝ (Fin 2))}
    (he₁ : (S₁, P₁) ∈ sphericalVoronoiEdgePairs k A)
    (he₂ : (S₂, P₂) ∈ sphericalVoronoiEdgePairs k A)
    {x y : EuclideanSpace ℝ (Fin 3)}
    (hx₁ : x ∈ closedEdgeSet A S₁ P₁) (hy₁ : y ∈ closedEdgeSet A S₁ P₁)
    (hx₂ : x ∈ closedEdgeSet A S₂ P₂) (hy₂ : y ∈ closedEdgeSet A S₂ P₂)
    (hxy : x ≠ y) : (S₁, P₁) = (S₂, P₂) := by
  by_contra hne
  obtain ⟨_, _, _, _, _, _, _, _, _, hanti⟩ := exists_edgeArc_param hA hgp he₁
  have hne_neg : y ≠ -x := hanti x hx₁ y hy₁
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he₁ with ⟨hS₁, hP₁, -⟩
  rcases mem_sphericalVoronoiEdgePairs_iff.1 he₂ with ⟨hS₂, hP₂, -⟩
  have hp₁ := midpoint_mem_openEdgeSet (Finset.mem_powersetCard.1 hS₁).1
    (Finset.mem_powersetCard.1 hP₁).1 (Finset.mem_powersetCard.1 hP₁).2
    hx₁ hy₁ hxy hne_neg
  have hp₂ := midpoint_mem_openEdgeSet (Finset.mem_powersetCard.1 hS₂).1
    (Finset.mem_powersetCard.1 hP₂).1 (Finset.mem_powersetCard.1 hP₂).2
    hx₂ hy₂ hxy hne_neg
  exact Set.disjoint_left.1 (disjoint_openEdgeSet he₁ he₂ hne) hp₁ hp₂

/-- 1-skeleton simple graph on `sphericalVoronoiVertices k A` whose edges connect vertices lying
on the same closed spherical Voronoi edge trace. -/
noncomputable def sphericalVoronoiGraph (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2))) :
    SimpleGraph ↥(sphericalVoronoiVertices k A) where
  Adj u v := u ≠ v ∧ ∃ (S P : Finset (EuclideanSpace ℝ (Fin 2))),
    (S, P) ∈ sphericalVoronoiEdgePairs k A ∧
      u.1 ∈ closedEdgeSet A S P ∧ v.1 ∈ closedEdgeSet A S P
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨S, P, he, hu, hv⟩ := h.2; ⟨S, P, he, hv, hu⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem sphericalVoronoiGraph_adj_def (k : ℕ) (A : Finset (EuclideanSpace ℝ (Fin 2)))
    (u v : ↥(sphericalVoronoiVertices k A)) :
    (sphericalVoronoiGraph k A).Adj u v =
      (u ≠ v ∧ ∃ (S P : Finset (EuclideanSpace ℝ (Fin 2))),
        (S, P) ∈ sphericalVoronoiEdgePairs k A ∧
          u.1 ∈ closedEdgeSet A S P ∧ v.1 ∈ closedEdgeSet A S P) := by
  rfl

@[simp, grind =]
theorem sphericalVoronoiGraph_adj_iff {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    {u v : ↥(sphericalVoronoiVertices k A)} :
    (sphericalVoronoiGraph k A).Adj u v ↔
      u ≠ v ∧ ∃ (S P : Finset (EuclideanSpace ℝ (Fin 2))),
        (S, P) ∈ sphericalVoronoiEdgePairs k A ∧
          u.1 ∈ closedEdgeSet A S P ∧ v.1 ∈ closedEdgeSet A S P :=
  Iff.rfl

/-- Any vertex lying on a parametrized closed edge arc equals one of its two endpoints. -/
theorem endpoints_mem_of_closedEdgeSet {k : ℕ}
    {A S P : Finset (EuclideanSpace ℝ (Fin 2))}
    (he : (S, P) ∈ sphericalVoronoiEdgePairs k A)
    {v₁ v₂ : EuclideanSpace ℝ (Fin 3)} {γ : Path v₁ v₂}
    (hγ : Function.Injective γ) (hrange : Set.range γ = closedEdgeSet A S P)
    (hioo : γ '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A S P)
    {u : ↥(sphericalVoronoiVertices k A)} (hu : u.1 ∈ closedEdgeSet A S P) :
    u.1 = v₁ ∨ u.1 = v₂ := by
  have hu_not : u.1 ∉ γ '' Set.Ioo (0 : unitInterval) 1 := by
    rw [hioo]
    exact Set.disjoint_left.1 (disjoint_sphericalVoronoiVertices_openEdgeSet he) u.2
  rw [← Path.range_sdiff_endpoints_eq_image_Ioo hγ, Set.mem_sdiff, not_and_or, not_not] at hu_not
  rcases hu_not with h | h
  · exact False.elim (h (hrange.symm ▸ hu))
  · exact h

/-- Extracts an injective edge arc `Path u.1 v.1` for every adjacency `u ~ v` in
`sphericalVoronoiGraph k A`. -/
theorem exists_edgeArc_of_adj {k : ℕ} {A : Finset (EuclideanSpace ℝ (Fin 2))}
    (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2))))
    {u v : ↥(sphericalVoronoiVertices k A)} (hadj : (sphericalVoronoiGraph k A).Adj u v) :
    ∃ (S P : Finset (EuclideanSpace ℝ (Fin 2))) (γ : Path u.1 v.1),
      (S, P) ∈ sphericalVoronoiEdgePairs k A ∧
      Function.Injective γ ∧
      Set.range γ = closedEdgeSet A S P ∧
      γ '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A S P := by
  obtain ⟨huv_ne, S, P, he, hu_cl, hv_cl⟩ := hadj
  have huv_val : u.1 ≠ v.1 := Subtype.val_injective.ne huv_ne
  obtain ⟨v₁, v₂, γ, _, _, _, hγ, hrange, hioo, -⟩ := exists_edgeArc_param hA hgp he
  have hu_end := endpoints_mem_of_closedEdgeSet he hγ hrange hioo hu_cl
  have hv_end := endpoints_mem_of_closedEdgeSet he hγ hrange hioo hv_cl
  rcases hu_end with hu₁ | hu₂ <;> rcases hv_end with hv₁ | hv₂
  · exact False.elim (huv_val (hu₁.trans hv₁.symm))
  · refine ⟨S, P, γ.cast hu₁ hv₂, he, hγ, ?_, ?_⟩
    · simpa using hrange
    · simpa using hioo
  · refine ⟨S, P, γ.symm.cast hu₂ hv₁, he, (Path.injective_symm_iff γ).2 hγ, ?_, ?_⟩
    · simpa [Path.symm_range] using hrange
    · have hsymm_inj := (Path.injective_symm_iff γ).2 hγ
      change γ.symm '' Set.Ioo (0 : unitInterval) 1 = openEdgeSet A S P
      rw [← Path.range_sdiff_endpoints_eq_image_Ioo hsymm_inj,
        Path.symm_range, Set.pair_comm, Path.range_sdiff_endpoints_eq_image_Ioo hγ]
      exact hioo
  · exact False.elim (huv_val (hu₂.trans hv₂.symm))

/-- The edge count of `sphericalVoronoiGraph k A` equals
`(sphericalVoronoiEdgePairs k A).card`. -/
theorem ncard_edgeSet_sphericalVoronoiGraph {k : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin 2))} (hA : 4 ≤ A.card)
    (hgp : EuclideanSpace.InCrescentGeneralPosition (A : Set (EuclideanSpace ℝ (Fin 2)))) :
    (sphericalVoronoiGraph k A).edgeSet.ncard = (sphericalVoronoiEdgePairs k A).card := by
  classical
  have hex : ∀ sp : Finset (EuclideanSpace ℝ (Fin 2)) × Finset (EuclideanSpace ℝ (Fin 2)),
      sp ∈ sphericalVoronoiEdgePairs k A →
      ∃ p : ↥(sphericalVoronoiVertices k A) × ↥(sphericalVoronoiVertices k A),
        p.1 ≠ p.2 ∧ p.1.1 ∈ closedEdgeSet A sp.1 sp.2 ∧ p.2.1 ∈ closedEdgeSet A sp.1 sp.2 := by
    intro sp hsp
    obtain ⟨v₁, v₂, γ, hv₁₂, hv₁, hv₂, _, hrange, _, -⟩ := exists_edgeArc_param hA hgp hsp
    exact ⟨(⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩), fun h ↦ hv₁₂ (congrArg Subtype.val h),
      hrange ▸ γ.source_mem_range, hrange ▸ γ.target_mem_range⟩
  let f : ∀ sp, sp ∈ sphericalVoronoiEdgePairs k A →
      Sym2 ↥(sphericalVoronoiVertices k A) := fun sp hsp ↦
    let p := Classical.choose (hex sp hsp)
    s(p.1, p.2)
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  symm
  refine Finset.card_bij f (fun sp hsp ↦ ?_) (fun sp₁ hsp₁ sp₂ hsp₂ hfeq ↦ ?_)
    (fun e he ↦ ?_)
  · dsimp [f]
    rw [SimpleGraph.mem_edgeFinset]
    have hp := Classical.choose_spec (hex sp hsp)
    exact ⟨hp.1, sp.1, sp.2, hsp, hp.2.1, hp.2.2⟩
  · dsimp [f] at hfeq
    have hp₁ := Classical.choose_spec (hex sp₁ hsp₁)
    have hp₂ := Classical.choose_spec (hex sp₂ hsp₂)
    set p₁ := Classical.choose (hex sp₁ hsp₁)
    set p₂ := Classical.choose (hex sp₂ hsp₂)
    have h12 : (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) ∨ (p₁.1 = p₂.2 ∧ p₁.2 = p₂.1) :=
      Sym2.eq_iff.1 hfeq
    have hp₁_sp₂ : p₁.1.1 ∈ closedEdgeSet A sp₂.1 sp₂.2 ∧
        p₁.2.1 ∈ closedEdgeSet A sp₂.1 sp₂.2 := by
      rcases h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1 ▸ hp₂.2.1, h2 ▸ hp₂.2.2⟩
      · exact ⟨h1 ▸ hp₂.2.2, h2 ▸ hp₂.2.1⟩
    exact eq_of_two_mem_closedEdgeSet hA hgp hsp₁ hsp₂ hp₁.2.1 hp₁.2.2
      hp₁_sp₂.1 hp₁_sp₂.2 (Subtype.val_injective.ne hp₁.1)
  · rw [SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with | _ u v =>
    have hadj : (sphericalVoronoiGraph k A).Adj u v := he
    obtain ⟨huv_ne, S, P, hsp, hu_cl, hv_cl⟩ := hadj
    obtain ⟨v₁, v₂, γ, hv₁₂, _, _, hγ, hrange, hioo, -⟩ := exists_edgeArc_param hA hgp hsp
    have hu_end := endpoints_mem_of_closedEdgeSet hsp hγ hrange hioo hu_cl
    have hv_end := endpoints_mem_of_closedEdgeSet hsp hγ hrange hioo hv_cl
    have hp := Classical.choose_spec (hex (S, P) hsp)
    set p := Classical.choose (hex (S, P) hsp)
    have hp1_end := endpoints_mem_of_closedEdgeSet hsp hγ hrange hioo hp.2.1
    have hp2_end := endpoints_mem_of_closedEdgeSet hsp hγ hrange hioo hp.2.2
    have hpair_eq : ∀ {a b : ↥(sphericalVoronoiVertices k A)}, a ≠ b →
        (a.1 = v₁ ∨ a.1 = v₂) → (b.1 = v₁ ∨ b.1 = v₂) →
        ({a.1, b.1} : Set (EuclideanSpace ℝ (Fin 3))) = {v₁, v₂} := by
      intro a b hab ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact False.elim (Subtype.val_injective.ne hab (ha.trans hb.symm))
      · rw [ha, hb]
      · rw [ha, hb, Set.pair_comm]
      · exact False.elim (Subtype.val_injective.ne hab (ha.trans hb.symm))
    have hset_eq : ({u.1, v.1} : Set (EuclideanSpace ℝ (Fin 3))) = {p.1.1, p.2.1} :=
      (hpair_eq huv_ne hu_end hv_end).trans (hpair_eq hp.1 hp1_end hp2_end).symm
    have h1m : u.1 ∈ ({p.1.1, p.2.1} : Set (EuclideanSpace ℝ (Fin 3))) :=
      hset_eq ▸ Set.mem_insert u.1 {v.1}
    have h2m : v.1 ∈ ({p.1.1, p.2.1} : Set (EuclideanSpace ℝ (Fin 3))) :=
      hset_eq ▸ Set.mem_insert_of_mem u.1 (Set.mem_singleton v.1)
    have h1 : u.1 = p.1.1 ∨ u.1 = p.2.1 := by simpa using h1m
    have h2 : v.1 = p.1.1 ∨ v.1 = p.2.1 := by simpa using h2m
    refine ⟨(S, P), hsp, ?_⟩
    dsimp [f]
    rw [Sym2.eq_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (Subtype.val_injective.ne huv_ne (h1.trans h2.symm))
    · exact Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩
    · exact Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩
    · exact False.elim (Subtype.val_injective.ne huv_ne (h1.trans h2.symm))

end SkeletonGraph

end Papers.arxiv_2204_01077

end
