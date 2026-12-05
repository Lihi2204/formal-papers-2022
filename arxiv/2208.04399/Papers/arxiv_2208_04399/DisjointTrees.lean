module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Steven Senger, Michael Tait, Vu
   Thi Huong Thu, "Geometric structures in pseudo-random graphs", arXiv:2208.04399,
   https://arxiv.org/abs/2208.04399, DOI: https://doi.org/10.4153/s0008414x24000245. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_04399.ColoredStars

/-!
# Disjoint Edge-Colored Trees via Stringiness

This module formalizes Section 1.3 and Section 4.2 of `arXiv:2208.04399`, proving the
stringiness-based vertex-disjoint tree packing bound `#U / σ(T) - λ n / d`
by decomposing non-star trees along leaf clusters of end-vertices of the interior tree and gluing
disjoint edge-colored stars.

## Main declarations

* `Papers.arxiv_2208_04399.IsNdlColored.le_maxDisjointColoredCopies_tree_stringiness`:
  stringiness-based lower bound `#U / σ(T) - λ n / d` for edge-colored trees.

## Source correspondence

* `main.tex`:
  *  (lines 194–198, 1114–1130):
    `IsNdlColored.le_maxDisjointColoredCopies_tree_stringiness`.

## Formalization Notes

None for this module.
-/

public section

namespace Papers.arxiv_2208_04399

open Finset SimpleGraph

/-! ### 1. Disjoint Colored Trees via Stringiness -/

section DisjointTreesStringiness

private lemma isAcyclic_induce {W : Type*} {T : SimpleGraph W} (hT : T.IsAcyclic) (S : Set W) :
    (T.induce S).IsAcyclic := fun _ p hp ↦
  hT (p.map (Embedding.induce S).toHom) (hp.map Subtype.val_injective)

private lemma two_le_degree_of_mem_support_of_isPath {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] {x y z : W} {p : T.Walk x y} (hp : p.IsPath)
    (hz : z ∈ p.support) (hzx : z ≠ x) (hzy : z ≠ y) : 2 ≤ T.degree z := by
  classical
  induction p with
  | nil => exact absurd (List.mem_singleton.mp hz) hzx
  | @cons u v w huv q ih =>
    rcases (Walk.cons_isPath_iff huv q).mp hp with ⟨hq, hu_not⟩
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact absurd rfl hzx
    · by_cases hzv : z = v
      · subst hzv; cases q with
        | nil => exact absurd rfl hzy
        | @cons _ w' _ hzw' q' =>
          have huw' : u ≠ w' := fun h ↦ hu_not (by simp [h])
          calc 2 = #({u, w'} : Finset W) := (Finset.card_pair huw').symm
            _ ≤ #(T.neighborFinset z) := Finset.card_le_card fun a ha ↦ by
                rcases Finset.mem_insert.mp ha with ha1 | ha2
                · rw [ha1]; exact (T.mem_neighborFinset z u).mpr huv.symm
                · rw [Finset.mem_singleton.mp ha2]; exact (T.mem_neighborFinset z w').mpr hzw'
            _ = T.degree z := T.card_neighborFinset_eq_degree z
      · exact ih hq hzq hzv hzy

private lemma isTree_induce_of_two_le_degree_subset {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) {S : Set W} [Nonempty S]
    (hS : ∀ u : W, 2 ≤ T.degree u → u ∈ S) : (T.induce S).IsTree := by
  refine ⟨⟨fun x y ↦ ?_⟩, isAcyclic_induce hT.isAcyclic S⟩
  obtain ⟨p, hp⟩ := hT.connected.exists_isPath x.1 y.1
  refine ⟨p.induce S fun z hz ↦ ?_⟩
  by_cases hzx : z = x.1; · exact hzx ▸ x.2
  by_cases hzy : z = y.1; · exact hzy ▸ y.2
  exact hS z (two_le_degree_of_mem_support_of_isPath hp hz hzx hzy)

private lemma exists_starGraph_or_nontrivial_nonleaves {W : Type*} [Fintype W] {T : SimpleGraph W}
    [DecidableRel T.Adj] [Nontrivial W] (hT : T.IsTree) :
    (∃ r : W, T = starGraph r) ∨ Nontrivial {u : W // 2 ≤ T.degree u} := by
  by_cases hnt : Nontrivial {u : W // 2 ≤ T.degree u}
  · exact Or.inr hnt
  · left
    have hsub : Subsingleton {u : W // 2 ≤ T.degree u} := not_nontrivial_iff_subsingleton.mp hnt
    have hstep : ∀ (r u : W), r ≠ u → (∀ z : W, 2 ≤ T.degree z → z = r) → T.Adj r u := by
      intro r u hru hall; obtain ⟨p, hp⟩ := hT.connected.exists_isPath r u
      cases p with
      | nil => exact absurd rfl hru
      | @cons _ w _ hrw q => cases q with
        | nil => exact hrw
        | @cons _ w' _ hww' q' =>
          have hne2 : w ≠ u := fun hwu ↦ by
            subst hwu; rcases (Walk.cons_isPath_iff hrw (Walk.cons hww' q')).mp hp with ⟨hq, -⟩
            exact ((Walk.cons_isPath_iff hww' q').mp hq).2 q'.end_mem_support
          exact absurd (hall w (two_le_degree_of_mem_support_of_isPath hp
            (by simp [Walk.support_cons]) hrw.ne' hne2)) hrw.ne'
    rcases isEmpty_or_nonempty {u : W // 2 ≤ T.degree u} with hemp | ⟨⟨r, hr⟩⟩
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty W)
      exact ⟨v₀, eq_starGraph_of_isUniversal_of_cliqueFree_three
        (fun u huv ↦ hstep v₀ u huv fun z hz ↦ (hemp.false ⟨z, hz⟩).elim)
        hT.isAcyclic.cliqueFree_three⟩
    · exact ⟨r, eq_starGraph_of_isUniversal_of_cliqueFree_three
        (fun u hur ↦ hstep r u hur fun z hz ↦
          congrArg Subtype.val (Subsingleton.elim (⟨z, hz⟩ : {u // 2 ≤ T.degree u}) ⟨r, hr⟩))
        hT.isAcyclic.cliqueFree_three⟩

private lemma exists_leaf_cluster_decomp {W : Type*} [Fintype W] [DecidableEq W]
    {T : SimpleGraph W} [DecidableRel T.Adj] [Nontrivial W] (hT : T.IsTree)
    (hnotStar : ¬ ∃ r : W, T = starGraph r) :
    ∃ (v : W) (L : Finset W),
      v ∉ L ∧ 1 ≤ #L ∧ (∀ u ∈ L, T.Adj v u ∧ T.degree u = 1) ∧
      (T.induce (L : Set W)ᶜ).IsTree ∧
      stringiness T = (#L + 1) * stringiness (T.induce (L : Set W)ᶜ) := by
  have : Nontrivial {u : W // 2 ≤ T.degree u} :=
    (exists_starGraph_or_nontrivial_nonleaves hT).resolve_left hnotStar
  let S_int : Set W := {u : W | 2 ≤ T.degree u}
  have hT'_tree : (T.induce S_int).IsTree := isTree_induce_of_two_le_degree_subset hT fun _ h ↦ h
  obtain ⟨a, b, hab, ha_deg, hb_deg⟩ := hT'_tree.exists_ne_and_degree_eq_one
  obtain ⟨v, w, hvw, hv'_deg, hv_le_w⟩ :
      ∃ v w : S_int, v ≠ w ∧ (T.induce S_int).degree v = 1 ∧ T.degree v.1 ≤ T.degree w.1 := by
    by_cases hle : T.degree a.1 ≤ T.degree b.1
    · exact ⟨a, b, hab, ha_deg, hle⟩
    · exact ⟨b, a, hab.symm, hb_deg, le_of_not_ge hle⟩
  have hv2 : 2 ≤ T.degree v.1 := v.2; have hw2 : 2 ≤ T.degree w.1 := w.2
  let L : Finset W := (T.neighborFinset v.1).filter fun u ↦ T.degree u = 1
  have hv_not_L : v.1 ∉ L := fun h ↦
    ((T.mem_neighborFinset v.1 v.1).mp (Finset.mem_filter.mp h).1).ne rfl
  have hL_adj : ∀ u ∈ L, T.Adj v.1 u ∧ T.degree u = 1 := fun u hu ↦
    ⟨(T.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hdeg_pos : ∀ u : W, 1 ≤ T.degree u := fun u ↦
    lt_of_lt_of_le hT.preconnected.minDegree_pos_of_nontrivial (T.minDegree_le_degree u)
  have hdeg_v : T.degree v.1 = #L + 1 := by
    let N_int : Finset W := (T.neighborFinset v.1).filter fun u ↦ 2 ≤ T.degree u
    have hdisj : Disjoint L N_int := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hunion : L ∪ N_int = T.neighborFinset v.1 := by
      ext u; simp only [Finset.mem_union, L, N_int, Finset.mem_filter]; have hu1 := hdeg_pos u
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by
        by_cases h1 : T.degree u = 1 <;> [exact Or.inl ⟨h, h1⟩; exact Or.inr ⟨h, by omega⟩]⟩
    have hN_card : #N_int = 1 := by
      have hbij : #((T.induce S_int).neighborFinset v) = #N_int :=
        Finset.card_bij (fun (x : S_int) _ ↦ x.1)
          (fun x hx ↦ Finset.mem_filter.mpr
            ⟨(T.mem_neighborFinset _ _).mpr (((T.induce S_int).mem_neighborFinset v x).mp hx), x.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun u hu ↦ ⟨⟨u, (Finset.mem_filter.mp hu).2⟩,
            ((T.induce S_int).mem_neighborFinset v _).mpr
              ((T.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hu).1), rfl⟩)
      rw [← hbij, SimpleGraph.card_neighborFinset_eq_degree, hv'_deg]
    rw [← T.card_neighborFinset_eq_degree, ← hunion, Finset.card_union_of_disjoint hdisj, hN_card]
  have hL_pos : 1 ≤ #L := by omega
  let S_star : Set W := (L : Set W)ᶜ
  have htwo_sub : ∀ u : W, 2 ≤ T.degree u → u ∈ S_star := fun u hu2 huL ↦ by
    have := (hL_adj u huL).2; omega
  have : Nonempty S_star := ⟨⟨v.1, hv_not_L⟩⟩
  have hTstar_tree : (T.induce S_star).IsTree := isTree_induce_of_two_le_degree_subset hT htwo_sub
  have hdeg_star_v : (T.induce S_star).degree ⟨v.1, hv_not_L⟩ = 1 := by
    have hbij : #((T.induce S_star).neighborFinset ⟨v.1, hv_not_L⟩) =
        #((T.induce S_int).neighborFinset v) := by
      refine Finset.card_bij (fun (x : S_star) hx ↦ ⟨x.1, ?_⟩)
        (fun x hx ↦ ((T.induce S_int).mem_neighborFinset v _).mpr
          (((T.induce S_star).mem_neighborFinset ⟨v.1, hv_not_L⟩ x).mp hx))
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun x hx ↦ ⟨⟨x.1, htwo_sub x.1 x.2⟩,
          ((T.induce S_star).mem_neighborFinset ⟨v.1, hv_not_L⟩ _).mpr
            (((T.induce S_int).mem_neighborFinset v x).mp hx), rfl⟩)
      have hadj : T.Adj v.1 x.1 := ((T.induce S_star).mem_neighborFinset ⟨v.1, hv_not_L⟩ x).mp hx
      have hx1 := hdeg_pos x.1; by_contra hlt; dsimp [S_int] at hlt
      exact x.2 (Finset.mem_filter.mpr ⟨(T.mem_neighborFinset _ _).mpr hadj, by omega⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
      SimpleGraph.card_neighborFinset_eq_degree, hv'_deg]
  have hdeg_star_ne : ∀ x : S_star, x.1 ≠ v.1 → (T.induce S_star).degree x = T.degree x.1 := by
    intro x hxv
    have hbij : #((T.induce S_star).neighborFinset x) = #(T.neighborFinset x.1) := by
      refine Finset.card_bij (fun (y : S_star) _ ↦ y.1)
        (fun y hy ↦ (T.mem_neighborFinset _ _).mpr
          (((T.induce S_star).mem_neighborFinset x y).mp hy))
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦ ?_)
      have hxy : T.Adj x.1 y := (T.mem_neighborFinset _ _).mp hy
      have hyS : y ∈ S_star := fun hyL ↦ by
        rcases hL_adj y hyL with ⟨hvy, hy1⟩
        obtain ⟨_, _, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hy1
        exact hxv ((hu_uniq x.1 hxy.symm).trans (hu_uniq v.1 hvy.symm).symm)
      exact ⟨⟨y, hyS⟩, ((T.induce S_star).mem_neighborFinset x _).mpr hxy, rfl⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij, T.card_neighborFinset_eq_degree]
  have hex_max : ∃ z₀ : S_star, z₀.1 ≠ v.1 ∧ T.degree z₀.1 = T.maxDegree := by
    obtain ⟨u₀, hu₀⟩ := T.exists_maximal_degree_vertex
    by_cases huv : u₀ = v.1
    · exact ⟨⟨w.1, htwo_sub w.1 hw2⟩, fun h ↦ hvw (Subtype.ext h.symm),
        le_antisymm (T.degree_le_maxDegree w.1) (by rw [hu₀, huv]; exact hv_le_w)⟩
    · exact ⟨⟨u₀, htwo_sub u₀ (by have := T.degree_le_maxDegree w.1; omega)⟩, huv, hu₀.symm⟩
  obtain ⟨z₀, hz₀_ne, hz₀_max⟩ := hex_max
  have hz₀_star_max : (T.induce S_star).degree z₀ = (T.induce S_star).maxDegree :=
    le_antisymm ((T.induce S_star).degree_le_maxDegree z₀)
      ((T.induce S_star).maxDegree_le_of_forall_degree_le _ fun x ↦ by
        rw [hdeg_star_ne z₀ hz₀_ne, hz₀_max]
        by_cases hxv : x.1 = v.1
        · rw [show x = ⟨v.1, hv_not_L⟩ from Subtype.ext hxv, hdeg_star_v]
          exact le_trans (hdeg_pos v.1) (T.degree_le_maxDegree v.1)
        · rw [hdeg_star_ne x hxv]; exact T.degree_le_maxDegree x.1)
  refine ⟨v.1, L, hv_not_L, hL_pos, hL_adj, hTstar_tree, ?_⟩
  let vs : S_star := ⟨v.1, hv_not_L⟩
  rw [stringiness_eq_of_degree_eq_maxDegree hz₀_max,
    stringiness_eq_of_degree_eq_maxDegree hz₀_star_max, hdeg_star_ne z₀ hz₀_ne,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hz₀_ne.symm, Finset.mem_univ v.1⟩), hdeg_v,
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr
      ⟨fun h ↦ hz₀_ne (congrArg Subtype.val h).symm, Finset.mem_univ vs⟩), hdeg_star_v, one_mul]
  let rest : Finset W := ((Finset.univ.erase z₀.1).erase v.1).filter fun u ↦ u ∉ L
  have hsplit : (Finset.univ.erase z₀.1).erase v.1 = L ∪ rest := by
    ext u; simp only [rest, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ by by_cases hu : u ∈ L <;> [exact Or.inl hu; exact Or.inr ⟨h, hu⟩],
      fun h ↦ h.elim (fun hu ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv_not_L (h ▸ hu),
        Finset.mem_erase.mpr ⟨fun h ↦ z₀.2 (h ▸ hu), Finset.mem_univ u⟩⟩) And.left⟩
  have hprod_eq : (∏ x ∈ (Finset.univ.erase z₀.1).erase v.1, T.degree x) =
      ∏ x ∈ ((Finset.univ : Finset S_star).erase z₀).erase vs, (T.induce S_star).degree x := by
    have hdisj_Lr : Disjoint L rest :=
      Finset.disjoint_right.mpr fun _ hu ↦ (Finset.mem_filter.mp hu).2
    rw [hsplit, Finset.prod_union hdisj_Lr,
      Finset.prod_eq_one (fun u hu ↦ (hL_adj u hu).2), one_mul]
    refine (Finset.prod_bij (fun (x : S_star) _ ↦ x.1) (fun x hx ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_) (fun x hx ↦ ?_)).symm
    · rcases Finset.mem_erase.mp hx with ⟨hxv, hxz⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h ↦ hxv (Subtype.ext h),
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hxz).1 (Subtype.ext h),
          Finset.mem_univ _⟩⟩, x.2⟩
    · rcases Finset.mem_filter.mp hu with ⟨hu', huL⟩; rcases Finset.mem_erase.mp hu' with ⟨huv, huz⟩
      exact ⟨⟨u, huL⟩, Finset.mem_erase.mpr ⟨fun h ↦ huv (congrArg Subtype.val h),
        Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp huz).1 (congrArg Subtype.val h),
          Finset.mem_univ _⟩⟩, rfl⟩
    · exact hdeg_star_ne x fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
  rw [hprod_eq]; ring

private lemma hasDisjointColoredCopies_of_star_glue {V W D : Type*} [Fintype W]
    [DecidableEq V] {G : SimpleGraph V} {C : G.EdgeLabeling D} {T : SimpleGraph W}
    [DecidableRel T.Adj] {cT : T.EdgeLabeling D} {U : Finset V} {v : W} {L : Finset W}
    (hv_not_L : v ∉ L) (hL_adj : ∀ u ∈ L, T.Adj v u ∧ T.degree u = 1) {k_star k_stars : ℕ}
    (f : Fin k_star → ({w : W // w ∉ L} ↪ V))
    (hf_copy : ∀ i : Fin k_star,
      IsColoredCopy C (cT.pullback (Embedding.induce (L : Set W)ᶜ).toHom) U (f i))
    (hf_disj : Pairwise fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j)))
    (eL : Fin #L ≃ L) (g : Fin k_stars → (Fin (#L + 1) ↪ V))
    (hg_mem : ∀ a : Fin k_stars, ∀ j : Fin (#L + 1),
      g a j ∈ Finset.univ.image (fun i : Fin k_star ↦ f i ⟨v, hv_not_L⟩))
    (hg_adj : ∀ a : Fin k_stars, ∀ j : Fin #L,
      (C.labelGraph (cT.get v (eL j).1 (hL_adj (eL j).1 (eL j).2).1)).Adj (g a 0) (g a j.succ))
    (hg_disj : Pairwise fun a b ↦ Disjoint (Set.range (g a)) (Set.range (g b))) :
    HasDisjointColoredCopies C cT U k_stars := by
  classical
  let vs : {w : W // w ∉ L} := ⟨v, hv_not_L⟩
  have hidx_ex : ∀ (a : Fin k_stars) (j : Fin (#L + 1)), ∃ i : Fin k_star, f i vs = g a j :=
    fun a j ↦ by rcases Finset.mem_image.mp (hg_mem a j) with ⟨i, -, hi⟩; exact ⟨i, hi⟩
  choose idx hidx using hidx_ex
  have hidx_inj : ∀ a : Fin k_stars, Function.Injective (idx a) := fun a j₁ j₂ h ↦
    (g a).injective (by rw [← hidx a j₁, ← hidx a j₂, h])
  have hidx_ne : ∀ {a b : Fin k_stars}, a ≠ b →
      ∀ j₁ j₂ : Fin (#L + 1), idx a j₁ ≠ idx b j₂ := fun {a b} hab j₁ j₂ h ↦
    Set.disjoint_left.mp (hg_disj hab) ⟨j₁, rfl⟩ ⟨j₂, by rw [← hidx a j₁, ← hidx b j₂, h]⟩
  let buildFun : Fin k_stars → W → V := fun a w ↦
    if hw : w ∈ L then g a (eL.symm ⟨w, hw⟩).succ else f (idx a 0) ⟨w, hw⟩
  have hbuild_mem : ∀ (a : Fin k_stars) (w : W),
      ∃ j : Fin (#L + 1), buildFun a w ∈ Set.range (f (idx a j)) := fun a w ↦ by
    by_cases hw : w ∈ L
    · exact ⟨(eL.symm ⟨w, hw⟩).succ, vs, by simp [buildFun, hw, hidx]⟩
    · exact ⟨0, ⟨w, hw⟩, by simp [buildFun, hw]⟩
  have hbuild_inj : ∀ a : Fin k_stars, Function.Injective (buildFun a) := fun a w₁ w₂ h ↦ by
    by_cases hw₁ : w₁ ∈ L <;> by_cases hw₂ : w₂ ∈ L <;>
      simp only [buildFun, hw₁, hw₂, ↓reduceDIte] at h
    · exact congrArg Subtype.val (eL.symm.injective (Fin.succ_injective _ ((g a).injective h)))
    · exact absurd ⟨⟨w₂, hw₂⟩, h.symm⟩ (Set.disjoint_left.mp
        (hf_disj fun heq ↦ Fin.succ_ne_zero _ (hidx_inj a heq)) ⟨vs, hidx a _⟩)
    · exact absurd ⟨vs, hidx a _⟩ (Set.disjoint_left.mp
        (hf_disj fun heq ↦ Fin.succ_ne_zero _ (hidx_inj a heq).symm) ⟨⟨w₁, hw₁⟩, h⟩)
    · exact congrArg Subtype.val ((f (idx a 0)).injective h)
  let emb : Fin k_stars → (W ↪ V) := fun a ↦ ⟨buildFun a, hbuild_inj a⟩
  have hbv : ∀ a : Fin k_stars, buildFun a v = g a 0 := fun a ↦ by
    simp [buildFun, hv_not_L, vs, hidx]
  rw [hasDisjointColoredCopies_iff]
  refine ⟨emb, fun a ↦ isColoredCopy_iff.mpr ⟨fun w ↦ ?_, fun x y hxy ↦ ?_⟩, fun a b hab ↦ ?_⟩
  · rcases hbuild_mem a w with ⟨j, u, hu⟩
    change buildFun a w ∈ U; rw [← hu]; exact (hf_copy (idx a j)).mem u
  · change (C.labelGraph (cT.get x y hxy)).Adj (buildFun a x) (buildFun a y)
    by_cases hx : x ∈ L
    · rcases hL_adj x hx with ⟨hvx, hx1⟩
      obtain ⟨_, _, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hx1
      have hyv : y = v := (hu_uniq y hxy).trans (hu_uniq v hvx.symm).symm; subst y
      have hget : cT.get x v hxy = cT.get v (eL (eL.symm ⟨x, hx⟩)).1 (hL_adj _ (eL _).2).1 := by
        rw [EdgeLabeling.get_comm]; simp
      rw [hbv a, show buildFun a x = g a (eL.symm ⟨x, hx⟩).succ by simp [buildFun, hx], hget]
      exact (hg_adj a (eL.symm ⟨x, hx⟩)).symm
    · by_cases hy : y ∈ L
      · rcases hL_adj y hy with ⟨hvy, hy1⟩
        obtain ⟨_, _, hu_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hy1
        have hxv : x = v := (hu_uniq x hxy.symm).trans (hu_uniq v hvy.symm).symm; subst x
        have hget : cT.get v y hxy = cT.get v (eL (eL.symm ⟨y, hy⟩)).1 (hL_adj _ (eL _).2).1 := by
          simp
        rw [hbv a, show buildFun a y = g a (eL.symm ⟨y, hy⟩).succ by simp [buildFun, hy], hget]
        exact hg_adj a (eL.symm ⟨y, hy⟩)
      · simp only [buildFun, hx, hy, ↓reduceDIte]
        exact (hf_copy (idx a 0)).adj (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) hxy
  · change Disjoint (Set.range (emb a)) (Set.range (emb b))
    rw [Set.disjoint_left]; rintro _ ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    change buildFun b w₂ = buildFun a w₁ at hw₂
    rcases hbuild_mem a w₁ with ⟨j₁, hj₁⟩; rcases hbuild_mem b w₂ with ⟨j₂, hj₂⟩
    exact Set.disjoint_left.mp (hf_disj (hidx_ne hab j₁ j₂)) hj₁ (hw₂ ▸ hj₂)

private lemma le_maxDisjointColoredCopies_tree_stringiness_fin {V D : Type*} [Fintype V]
    [Nonempty V] {G : SimpleGraph V} {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ}
    (hC : IsNdlColored C n d lam) (hd : 0 < d) (U : Finset V) :
    ∀ N : ℕ, ∀ (T : SimpleGraph (Fin N)) (_ : T.IsTree) (cT : T.EdgeLabeling D),
      (#U : ℝ) / (stringiness T : ℝ) - lam * (n : ℝ) / (d : ℝ) ≤
        (maxDisjointColoredCopies C cT U : ℝ) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro T hT cT; classical
    have hL_nn : 0 ≤ lam * (n : ℝ) / (d : ℝ) :=
      div_nonneg (mul_nonneg hC.lam_nonneg (Nat.cast_nonneg n)) (Nat.cast_nonneg d)
    have hN_pos : 0 < N := by
      have : Nonempty (Fin N) := hT.connected.nonempty; simpa using Fintype.card_pos_iff.mpr this
    by_cases hN1 : N = 1
    · subst hN1
      rw [stringiness_of_subsingleton, maxDisjointColoredCopies_of_subsingleton]
      simp only [Nat.cast_one, div_one]; linarith
    · have : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
      by_cases hstar : ∃ r : Fin N, T = starGraph r
      · rcases hstar with ⟨r, rfl⟩
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
        let e : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 r
        have hiso : starGraph (0 : Fin (m + 1)) ≃g starGraph r :=
          { toEquiv := e, map_rel_iff' := fun {a b} ↦ by
              simp only [starGraph_adj]
              have hswap : ∀ x : Fin (m + 1), e x = r ↔ x = 0 := fun x ↦ by
                dsimp [e]; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
              simp [hswap] }
        have hbd := hC.le_maxDisjointColoredCopies_starGraph hd U m (cT.pullback hiso.toHom)
        rw [maxDisjointColoredCopies_pullback_iso] at hbd
        rw [stringiness_starGraph_center, Fintype.card_fin]
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        refine (le_trans ?_ hbd)
        rw [le_div_iff₀ hm1, sub_mul, div_mul_cancel₀ _ hm1.ne', Nat.cast_add, Nat.cast_one]
        linarith
      · obtain ⟨v, L, hv_not_L, hL_pos, hL_adj, hTstar_tree, hstr⟩ :=
          exists_leaf_cluster_decomp hT hstar
        let S_star : Set (Fin N) := (L : Set (Fin N))ᶜ
        let M : ℕ := Fintype.card S_star
        have hM_lt : M < N := by
          have : M = N - #L := by
            change Fintype.card {w : Fin N // ¬ (w ∈ L)} = N - #L
            rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
          omega
        let eM : Fin M ≃ S_star := (Fintype.equivFin S_star).symm
        let isoM : (T.induce S_star).comap eM ≃g T.induce S_star :=
          { toEquiv := eM, map_rel_iff' := Iff.rfl }
        let cT_star := cT.pullback (Embedding.induce S_star).toHom
        have hih := ih M hM_lt _ (isoM.isTree_iff.mpr hTstar_tree) (cT_star.pullback isoM.toHom)
        have : Nonempty S_star := ⟨⟨v, hv_not_L⟩⟩
        rw [iso_stringiness_eq isoM, maxDisjointColoredCopies_pullback_iso] at hih
        let k_star := maxDisjointColoredCopies C cT_star U
        obtain ⟨f, hf_copy, hf_disj⟩ := hasDisjointColoredCopies_iff.mp
          (hasDisjointColoredCopies_maxDisjointColoredCopies C cT_star U)
        let W_v : Finset V := Finset.univ.image fun i : Fin k_star ↦ f i ⟨v, hv_not_L⟩
        have hWv_card : #W_v = k_star := by
          rw [Finset.card_image_of_injective _
            (injective_eval_of_disjoint_range hf_disj ⟨v, hv_not_L⟩),
            Finset.card_univ, Fintype.card_fin]
        let eL : Fin #L ≃ L := (Fintype.equivFinOfCardEq (Fintype.card_coe L)).symm
        let hstar_hom : starGraph (0 : Fin (#L + 1)) →g T :=
          { toFun := Fin.cases v fun j ↦ (eL j).1
            map_rel' := fun {a b} hab ↦ by
              rcases (starGraph_adj (r := (0 : Fin (#L + 1)))).mp hab with ⟨hne, rfl | rfl⟩
              · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hne.symm
                exact (hL_adj (eL j).1 (eL j).2).1
              · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hne
                exact (hL_adj (eL i).1 (eL i).2).1.symm }
        let cStar := cT.pullback hstar_hom
        have hstar_bd := hC.le_maxDisjointColoredCopies_starGraph hd W_v #L cStar
        let k_stars := maxDisjointColoredCopies C cStar W_v
        obtain ⟨g, hg_copy, hg_disj⟩ := hasDisjointColoredCopies_iff.mp
          (hasDisjointColoredCopies_maxDisjointColoredCopies C cStar W_v)
        have hle_copies : (k_stars : ℝ) ≤ (maxDisjointColoredCopies C cT U : ℝ) := by
          exact_mod_cast le_maxDisjointColoredCopies_iff.mpr
            (hasDisjointColoredCopies_of_star_glue hv_not_L hL_adj f hf_copy hf_disj eL g
              (fun a j ↦ (hg_copy a).mem j)
              (fun a j ↦ (hg_copy a).adj (starGraph_center_adj (Fin.succ_ne_zero j).symm)) hg_disj)
        have hstr_pos : (0 : ℝ) < (stringiness (T.induce S_star) : ℝ) :=
          Nat.cast_pos.mpr (stringiness_pos_of_isTree hTstar_tree)
        have hL1_pos : (0 : ℝ) < ((#L + 1 : ℕ) : ℝ) := by positivity
        refine ((?_ : _ ≤ _).trans hstar_bd).trans hle_copies
        rw [hWv_card, hstr, Nat.cast_mul, le_div_iff₀ hL1_pos, sub_mul,
          show (#U : ℝ) / (((#L + 1 : ℕ) : ℝ) * (stringiness (T.induce S_star) : ℝ)) *
            ((#L + 1 : ℕ) : ℝ) = (#U : ℝ) / (stringiness (T.induce S_star) : ℝ) by
            field_simp [hL1_pos.ne', hstr_pos.ne'], Nat.cast_add, Nat.cast_one]
        linarith

/-- **Disjoint edge-colored trees via stringiness**: for any `(n, d, λ)`-colored graph `C`, any
finite tree `T` with edge-coloring `cT`, and any subset `U : Finset V`, the number of pairwise
vertex-disjoint colored copies of `(T, cT)` in `U` is at least `#U / stringiness T - λ n / d`. -/
theorem IsNdlColored.le_maxDisjointColoredCopies_tree_stringiness
    {V W D : Type*} [Fintype V] [Nonempty V] [Fintype W] {G : SimpleGraph V}
    {C : G.EdgeLabeling D} {n d : ℕ} {lam : ℝ} (hC : IsNdlColored C n d lam) (hd : 0 < d)
    {T : SimpleGraph W} (hT : T.IsTree) (cT : T.EdgeLabeling D) (U : Finset V) :
    (#U : ℝ) / (stringiness T : ℝ) - lam * (n : ℝ) / (d : ℝ) ≤
      (maxDisjointColoredCopies C cT U : ℝ) := by
  have : Nonempty W := hT.connected.nonempty
  let e : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  have hbd := le_maxDisjointColoredCopies_tree_stringiness_fin hC hd U (Fintype.card W) _
    (iso.isTree_iff.mpr hT) (cT.pullback iso.toHom)
  rwa [iso_stringiness_eq iso, maxDisjointColoredCopies_pullback_iso] at hbd

end DisjointTreesStringiness

end Papers.arxiv_2208_04399
