module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11117.TieredTreeDefs

/-!
# Branch Partition, Weight Invariance, and Maximum-Vertex Leaf Lemma

This module develops induced branch disjointness and partition identities, order-and-tier
isomorphism invariance of `subWeight`, subtree flattening, the maximum-label leaf theorem for
upper-diagonal fully-tiered trees, and concrete three-vertex FTT weight
witnesses inside `Papers.arxiv_2210_11117`.

## Main declarations

- `Papers.arxiv_2210_11117.eq_of_adj_of_mem_branchVerts`, `disjoint_branchVerts_of_ne`,
  `exists_adj_mem_branchVerts`, `biUnion_branchVerts_eq_erase`: branch partition of `S.erase v`.
- `Papers.arxiv_2210_11117.subWeight_eq_zero_of_card_eq_two`, `subWeight_congr_orderIso`,
  `subWeight_eq_weight_of_orderIso`: two-vertex weight vanishing and order-isomorphism invariance
  of `subWeight`.
- `Papers.arxiv_2210_11117.flattenSubtree`, `weight_flattenSubtree`,
  `branch_weight_zero_of_weight_zero`: subtree flattening and branch weight vanishing.
- `Papers.arxiv_2210_11117.max_vertex_degree_le_one`, `max_vertex_isLeaf`: the maximum-label
  vertex of an upper-diagonal FTT is a leaf.
- `Papers.arxiv_2210_11117.fttThreeWeightZero`, `fttThreeWeightOne`: concrete three-vertex
  FTT witnesses with weight `0` and weight `1`.

## Source correspondence

- Lemma 4.10 and three-vertex FTT weight examples: Chen and Ohlig, `arXiv:2210.11117v2`,
  Section 4.1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_11117

open SimpleGraph

public section

/-! ### Branch disjointness and partition of an induced subtree -/

section SubtreeDecomposition

variable {V : Type*} [DecidableEq V]

/-- In an induced tree `G.induce S`, a vertex `v ∈ S` has at most one neighbor in any branch
`branchVerts G S v u`. -/
theorem eq_of_adj_of_mem_branchVerts {G : SimpleGraph V} {S : Finset V}
    (hTree : (G.induce (S : Set V)).IsTree) {v u w : V} (hv : v ∈ S) (hu : u ∈ S)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hw : w ∈ branchVerts G S v u) : w = u := by
  obtain ⟨hwS, hwv, _, _, hreach⟩ := mem_branchVerts_iff.mp hw
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  let f : (G.induce ((S.erase v : Finset V) : Set V)) →g (G.induce (S : Set V)) :=
    { toFun := fun z ↦ ⟨z.1, (Finset.mem_erase.mp z.2).2⟩, map_rel' := fun h ↦ h }
  have hpS : (p.map f).IsPath := hp.map fun a b h ↦ by cases a; cases b; cases h; rfl
  have hv_not : (⟨v, hv⟩ : (S : Set V)) ∉ (p.map f).support := by
    intro hmem
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨z, _, hz⟩
    exact (Finset.mem_erase.mp z.2).1 (congrArg Subtype.val hz)
  let pS : (G.induce (S : Set V)).Walk ⟨u, hu⟩ ⟨w, hwS⟩ := (p.map f).copy rfl rfl
  have h1 : (SimpleGraph.Walk.cons (show (G.induce (S : Set V)).Adj ⟨v, hv⟩ ⟨u, hu⟩ from hvu)
      pS).IsPath :=
    SimpleGraph.Walk.IsPath.cons (by simpa [pS] using hpS) (by simpa [pS] using hv_not)
  have h2 : (SimpleGraph.Walk.cons (show (G.induce (S : Set V)).Adj ⟨v, hv⟩ ⟨w, hwS⟩ from hvw)
      SimpleGraph.Walk.nil).IsPath :=
    SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hwv.symm])
  have heq := congrArg Subtype.val <|
    (hTree.isAcyclic.subsingleton_path ⟨v, hv⟩ ⟨w, hwS⟩).elim ⟨_, h1⟩ ⟨_, h2⟩
  simpa using (congrArg Subtype.val (congrArg SimpleGraph.Walk.snd heq)).symm

/-- For distinct neighbors `u₁ ≠ u₂` of `v` in an induced tree `G.induce S`, their branches are
disjoint. -/
theorem disjoint_branchVerts_of_ne {G : SimpleGraph V} {S : Finset V}
    (hTree : (G.induce (S : Set V)).IsTree) {v u₁ u₂ : V} (hv : v ∈ S)
    (hu₁ : u₁ ∈ S) (hu₂ : u₂ ∈ S) (hvu₁ : G.Adj v u₁) (hvu₂ : G.Adj v u₂) (hne : u₁ ≠ u₂) :
    Disjoint (branchVerts G S v u₁) (branchVerts G S v u₂) := by
  rw [Finset.disjoint_left]
  intro w hw₁ hw₂
  obtain ⟨_, _, hu₁', _, hr₁⟩ := mem_branchVerts_iff.mp hw₁
  obtain ⟨_, _, hu₂', _, hr₂⟩ := mem_branchVerts_iff.mp hw₂
  exact hne (eq_of_adj_of_mem_branchVerts hTree hv hu₁ hvu₁ hvu₂
    (mem_branchVerts_iff.mpr ⟨hu₂, hvu₂.ne', hu₁', hu₂', hr₁.trans hr₂.symm⟩)).symm

/-- Every vertex `w ∈ S \ {v}` of an induced tree `G.induce S` lies in `branchVerts G S v u` for
some neighbor `u ∈ S` of `v`. -/
theorem exists_adj_mem_branchVerts {G : SimpleGraph V} {S : Finset V}
    (hTree : (G.induce (S : Set V)).IsTree) {v w : V} (hv : v ∈ S) (hw : w ∈ S) (hwv : w ≠ v) :
    ∃ u ∈ S, G.Adj v u ∧ w ∈ branchVerts G S v u := by
  obtain ⟨p, hp⟩ := hTree.connected.exists_isPath ⟨v, hv⟩ ⟨w, hw⟩
  cases p with
  | nil => exact absurd rfl hwv
  | @cons _ u _ hadj tail =>
    have hv_not_tail := ((SimpleGraph.Walk.cons_isPath_iff hadj tail).mp hp).2
    have hmem_erase : ∀ z ∈ tail.support, z.1 ∈ ((S.erase v : Finset V) : Set V) := fun z hz ↦ by
      simp only [Finset.mem_coe, Finset.mem_erase]
      refine ⟨fun hzv ↦ hv_not_tail ?_, z.2⟩
      have hzeq : z = ⟨v, hv⟩ := Subtype.ext hzv
      rwa [← hzeq]
    let Tset : Set (S : Set V) := {z : (S : Set V) | z.1 ∈ ((S.erase v : Finset V) : Set V)}
    let hom :
        ((G.induce (S : Set V)).induce Tset) →g (G.induce ((S.erase v : Finset V) : Set V)) :=
      { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := fun h ↦ h }
    exact ⟨u.1, u.2, hadj, mem_branchVerts_iff.mpr ⟨hw, hwv, hmem_erase u tail.start_mem_support,
      hmem_erase ⟨w, hw⟩ tail.end_mem_support, ⟨(tail.induce Tset hmem_erase).map hom⟩⟩⟩

/-- In an induced tree `G.induce S`, the branches over neighbors of `v` partition `S.erase v`. -/
theorem biUnion_branchVerts_eq_erase {G : SimpleGraph V} {S : Finset V}
    (hTree : (G.induce (S : Set V)).IsTree) {v : V} (hv : v ∈ S) [DecidablePred (G.Adj v)] :
    (S.filter (G.Adj v)).biUnion (branchVerts G S v) = S.erase v := by
  classical
  ext w
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase]
  refine ⟨fun ⟨u, _, hw⟩ ↦ Finset.mem_erase.mp (branchVerts_subset_erase G S v u hw),
    fun ⟨hwv, hwS⟩ ↦ ?_⟩
  obtain ⟨u, huS, hvu, hwu⟩ := exists_adj_mem_branchVerts hTree hv hwS hwv
  exact ⟨u, ⟨huS, hvu⟩, hwu⟩

end SubtreeDecomposition

/-! ### Two-vertex vanishing and order-isomorphism invariance of `subWeight` -/

section WeightInvariance

variable {V : Type*} [LinearOrder V]

/-- Any induced subtree of cardinality `2` has weight `0`. -/
theorem subWeight_eq_zero_of_card_eq_two {W : Type*} [Preorder W]
    (G : SimpleGraph V) (tier : V → W) (S : Finset V)
    (hTree : (G.induce (S : Set V)).IsTree) (hcard : S.card = 2) :
    subWeight G tier S hTree = 0 := by
  classical
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  wlog hlt : a < b generalizing a b
  · have heq : ({a, b} : Finset V) = {b, a} := Finset.pair_comm a b
    have hcard' : ({b, a} : Finset V).card = 2 := by rw [← heq]; exact hcard
    have := this b a hab.symm (heq ▸ hTree) hcard' (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    simpa [heq] using this
  rw [subWeight_eq_sum_of_min G tier {a, b} hTree (v := a) (fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · exact (Finset.mem_singleton.mp hx ▸ hlt).le) (by simp)]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hu := Finset.mem_filter.mp u.2
  have hub : u.1 = b := by
    rcases Finset.mem_insert.mp hu.1 with h | h
    · rw [h] at hu; exact absurd hu.2 (G.loopless.irrefl a)
    · exact Finset.mem_singleton.mp h
  have hb : branchVerts G {a, b} a u.1 = {b} := by
    rw [hub]
    ext z
    have herase : ({a, b} : Finset V).erase a = {b} := by
      ext y
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hya, hy⟩ ↦ hy.resolve_left hya, fun hyb ↦ ⟨hyb ▸ hab.symm, Or.inr hyb⟩⟩
    refine ⟨fun hz ↦ herase ▸ branchVerts_subset_erase G {a, b} a b hz, fun hz ↦ ?_⟩
    rw [Finset.mem_singleton.mp hz]
    exact mem_branchVerts_self (by simp) hab.symm
  have hloc : branchLocalWeight G tier {a, b} a u.1 = 0 := by
    rw [branchLocalWeight_eq_zero_iff, hb, hub]
    intro x hx h
    exact absurd (Finset.mem_singleton.mp hx ▸ h.2) (lt_irrefl b)
  have hrec : subWeight G tier (branchVerts G {a, b} a u.1)
      (isTree_induce_branchVerts hTree (Finset.mem_filter.mp u.2).1
        (Finset.mem_filter.mp u.2).2.ne') = 0 :=
    subWeight_eq_zero_of_card_eq_one G tier _ _ (by rw [hb]; rfl)
  rw [hloc, hrec]
  rfl

private theorem image_branchVerts_of_iso {V₁ V₂ : Type*} [LinearOrder V₁] [LinearOrder V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {S₁ : Finset V₁} {S₂ : Finset V₂}
    (e : (S₁ : Set V₁) ≃o (S₂ : Set V₂))
    (heAdj : ∀ x y : (S₁ : Set V₁), G₂.Adj (e x).1 (e y).1 ↔ G₁.Adj x.1 y.1)
    {v u : (S₁ : Set V₁)} :
    (branchVerts G₁ S₁ v.1 u.1).attach.image
        (fun x ↦ (e ⟨x.1, branchVerts_subset G₁ S₁ v.1 u.1 x.2⟩).1) =
      branchVerts G₂ S₂ (e v).1 (e u).1 := by
  classical
  have he_erase : ∀ x : (S₁ : Set V₁),
      x.1 ∈ ((S₁.erase v.1 : Finset V₁) : Set V₁) ↔
        (e x).1 ∈ ((S₂.erase (e v).1 : Finset V₂) : Set V₂) := fun x ↦ by
    simp only [Finset.mem_coe, Finset.mem_erase, ne_eq]
    exact ⟨fun h ↦ ⟨fun h' ↦ h.1 (congrArg Subtype.val (e.injective (Subtype.ext h'))), (e x).2⟩,
      fun h ↦ ⟨fun h' ↦ h.1 (congrArg Subtype.val (congrArg e (Subtype.ext h'))), x.2⟩⟩
  let ψ : (G₁.induce ((S₁.erase v.1 : Finset V₁) : Set V₁)) ≃g
      (G₂.induce ((S₂.erase (e v).1 : Finset V₂) : Set V₂)) :=
    { toFun := fun x ↦ ⟨(e ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).1,
        (he_erase ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).mp x.2⟩
      invFun := fun y ↦ ⟨(e.symm ⟨y.1, (Finset.mem_erase.mp y.2).2⟩).1, by
        have := (he_erase (e.symm ⟨y.1, (Finset.mem_erase.mp y.2).2⟩)).mpr
        rw [OrderIso.apply_symm_apply] at this
        exact this y.2⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      map_rel_iff' := fun {a b} ↦ heAdj ⟨a.1, (Finset.mem_erase.mp a.2).2⟩
        ⟨b.1, (Finset.mem_erase.mp b.2).2⟩ }
  ext w₂
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨w₁, hw₁, rfl⟩
    obtain ⟨hw₁S, hw₁v, hu', hw₁', hr⟩ := mem_branchVerts_iff.mp hw₁
    exact mem_branchVerts_iff.mpr
      ⟨(e ⟨w₁, hw₁S⟩).2, fun h ↦ hw₁v (congrArg Subtype.val (e.injective (Subtype.ext h))),
        (he_erase u).mp hu', (he_erase ⟨w₁, hw₁S⟩).mp hw₁',
        SimpleGraph.Iso.reachable_iff (φ := ψ).mpr hr⟩
  · intro hw₂
    obtain ⟨hw₂S, _, hu₂', hw₂', hr₂⟩ := mem_branchVerts_iff.mp hw₂
    let w₁ : (S₁ : Set V₁) := e.symm ⟨w₂, hw₂S⟩
    have hw₁_eq : (e w₁).1 = w₂ := congrArg Subtype.val (e.apply_symm_apply ⟨w₂, hw₂S⟩)
    have hw₁' : w₁.1 ∈ ((S₁.erase v.1 : Finset V₁) : Set V₁) := by
      have := (he_erase w₁).mpr
      rw [OrderIso.apply_symm_apply] at this
      exact this hw₂'
    have hu₁' : u.1 ∈ ((S₁.erase v.1 : Finset V₁) : Set V₁) := (he_erase u).mpr hu₂'
    have hr₁ : (G₁.induce ((S₁.erase v.1 : Finset V₁) : Set V₁)).Reachable
        ⟨u.1, hu₁'⟩ ⟨w₁.1, hw₁'⟩ := by
      apply (SimpleGraph.Iso.reachable_iff (φ := ψ)).mp
      convert hr₂ using 1
      ext
      exact hw₁_eq
    exact ⟨w₁.1, mem_branchVerts_iff.mpr ⟨w₁.2, (Finset.mem_erase.mp hw₁').1, hu₁', hw₁', hr₁⟩,
      hw₁_eq⟩

/-- **Order-and-tier isomorphism invariance of `subWeight`**: if `e : S₁ ≃o S₂` preserves graph
adjacency and the strict order on tiers, then `S₁` and `S₂` have the same recursive weight. -/
theorem subWeight_congr_orderIso {V₁ V₂ W₁ W₂ : Type*}
    [LinearOrder V₁] [LinearOrder V₂] [Preorder W₁] [Preorder W₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {t₁ : V₁ → W₁} {t₂ : V₂ → W₂}
    {S₁ : Finset V₁} {S₂ : Finset V₂}
    (hTree₁ : (G₁.induce (S₁ : Set V₁)).IsTree) (hTree₂ : (G₂.induce (S₂ : Set V₂)).IsTree)
    (e : (S₁ : Set V₁) ≃o (S₂ : Set V₂))
    (heAdj : ∀ x y : (S₁ : Set V₁), G₂.Adj (e x).1 (e y).1 ↔ G₁.Adj x.1 y.1)
    (heTier : ∀ x y : (S₁ : Set V₁), t₂ (e x).1 < t₂ (e y).1 ↔ t₁ x.1 < t₁ y.1) :
    subWeight G₁ t₁ S₁ hTree₁ = subWeight G₂ t₂ S₂ hTree₂ := by
  classical
  suffices ∀ n (S₁ : Finset V₁) (S₂ : Finset V₂), S₁.card = n →
      ∀ (hTree₁ : (G₁.induce (S₁ : Set V₁)).IsTree) (hTree₂ : (G₂.induce (S₂ : Set V₂)).IsTree)
        (e : (S₁ : Set V₁) ≃o (S₂ : Set V₂)),
        (∀ x y : (S₁ : Set V₁), G₂.Adj (e x).1 (e y).1 ↔ G₁.Adj x.1 y.1) →
        (∀ x y : (S₁ : Set V₁), t₂ (e x).1 < t₂ (e y).1 ↔ t₁ x.1 < t₁ y.1) →
        subWeight G₁ t₁ S₁ hTree₁ = subWeight G₂ t₂ S₂ hTree₂ from
    this S₁.card S₁ S₂ rfl hTree₁ hTree₂ e heAdj heTier
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S₁ S₂ hcard hTree₁ hTree₂ e heAdj heTier
    have hne₁ : S₁.Nonempty := by obtain ⟨x⟩ := hTree₁.connected.nonempty; exact ⟨x.1, x.2⟩
    have hne₂ : S₂.Nonempty := by obtain ⟨x⟩ := hTree₂.connected.nonempty; exact ⟨x.1, x.2⟩
    let v₁ : V₁ := S₁.min' hne₁
    let v₂ : V₂ := S₂.min' hne₂
    have hv₁ : v₁ ∈ S₁ := Finset.min'_mem S₁ hne₁
    have hv₂ : v₂ ∈ S₂ := Finset.min'_mem S₂ hne₂
    have hev : (e ⟨v₁, hv₁⟩).1 = v₂ := by
      refine le_antisymm ?_ (Finset.min'_le S₂ _ (e ⟨v₁, hv₁⟩).2)
      have hle' := e.monotone (show (⟨v₁, hv₁⟩ : (S₁ : Set V₁)) ≤ e.symm ⟨v₂, hv₂⟩ from
        Finset.min'_le S₁ _ (e.symm ⟨v₂, hv₂⟩).2)
      rw [OrderIso.apply_symm_apply] at hle'
      exact hle'
    rw [subWeight_eq_sum_of_min G₁ t₁ S₁ hTree₁ (v := v₁) (fun x hx ↦ Finset.min'_le S₁ x hx) hv₁,
      subWeight_eq_sum_of_min G₂ t₂ S₂ hTree₂ (v := v₂) (fun x hx ↦ Finset.min'_le S₂ x hx) hv₂]
    let fEquiv : {u // u ∈ S₁.filter (G₁.Adj v₁)} ≃ {u // u ∈ S₂.filter (G₂.Adj v₂)} :=
      { toFun := fun u ↦ ⟨(e ⟨u.1, (Finset.mem_filter.mp u.2).1⟩).1, Finset.mem_filter.mpr
          ⟨(e ⟨u.1, (Finset.mem_filter.mp u.2).1⟩).2, by
            rw [← hev]; exact (heAdj ⟨v₁, hv₁⟩ ⟨u.1, _⟩).mpr (Finset.mem_filter.mp u.2).2⟩⟩
        invFun := fun u ↦ ⟨(e.symm ⟨u.1, (Finset.mem_filter.mp u.2).1⟩).1, Finset.mem_filter.mpr
          ⟨(e.symm ⟨u.1, (Finset.mem_filter.mp u.2).1⟩).2, by
            have := (heAdj ⟨v₁, hv₁⟩ (e.symm ⟨u.1, (Finset.mem_filter.mp u.2).1⟩)).mp
            rw [hev, OrderIso.apply_symm_apply] at this
            exact this (Finset.mem_filter.mp u.2).2⟩⟩
        left_inv := fun u ↦ by ext; simp
        right_inv := fun u ↦ by ext; simp }
    refine Fintype.sum_equiv fEquiv _ _ fun u ↦ ?_
    have huS : u.1 ∈ S₁ := (Finset.mem_filter.mp u.2).1
    have hImg : (branchVerts G₁ S₁ v₁ u.1).attach.image
        (fun x ↦ (e ⟨x.1, branchVerts_subset G₁ S₁ v₁ u.1 x.2⟩).1) =
        branchVerts G₂ S₂ v₂ (fEquiv u).1 := by
      have h := image_branchVerts_of_iso e heAdj (v := ⟨v₁, hv₁⟩) (u := ⟨u.1, huS⟩)
      change _ = branchVerts G₂ S₂ (e ⟨v₁, hv₁⟩).1 (e ⟨u.1, huS⟩).1 at h
      rw [hev] at h
      exact h
    congr 1
    · rw [branchLocalWeight_eq_filter_card, branchLocalWeight_eq_filter_card]
      refine Finset.card_bij
        (fun w hw ↦ (e ⟨w, branchVerts_subset G₁ S₁ v₁ u.1 (Finset.mem_filter.mp hw).1⟩).1)
        (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
        (fun w₂ hw₂ ↦ ?_)
      · rcases Finset.mem_filter.mp hw with ⟨hwB, htw, hwu⟩
        refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
        · rw [← hImg]; exact Finset.mem_image.mpr ⟨⟨w, hwB⟩, Finset.mem_attach _ _, rfl⟩
        · rw [← hev]; exact (heTier ⟨v₁, hv₁⟩ ⟨w, branchVerts_subset G₁ S₁ v₁ u.1 hwB⟩).mpr htw
        · exact e.strictMono (show (⟨w, branchVerts_subset G₁ S₁ v₁ u.1 hwB⟩ : (S₁ : Set V₁)) <
            ⟨u.1, huS⟩ from hwu)
      · rcases Finset.mem_filter.mp hw₂ with ⟨hw₂B, htw₂, hwu₂⟩
        rw [← hImg, Finset.mem_image] at hw₂B
        rcases hw₂B with ⟨⟨w₁, hw₁B⟩, _, rfl⟩
        refine ⟨w₁, Finset.mem_filter.mpr ⟨hw₁B, ?_, e.strictMono.lt_iff_lt.mp hwu₂⟩, rfl⟩
        rw [← hev] at htw₂
        exact (heTier ⟨v₁, hv₁⟩ ⟨w₁, branchVerts_subset G₁ S₁ v₁ u.1 hw₁B⟩).mp htw₂
    · have hmem_inv : ∀ w₂ (hw₂ : w₂ ∈ branchVerts G₂ S₂ v₂ (fEquiv u).1),
          (e.symm ⟨w₂, branchVerts_subset G₂ S₂ v₂ (fEquiv u).1 hw₂⟩).1 ∈
            branchVerts G₁ S₁ v₁ u.1 := fun w₂ hw₂ ↦ by
        rw [← hImg, Finset.mem_image] at hw₂
        rcases hw₂ with ⟨⟨x₁, hx₁⟩, _, hx₁eq⟩
        have hsym : e.symm ⟨w₂, branchVerts_subset G₂ S₂ v₂ (fEquiv u).1 (by
              rw [← hImg]; exact Finset.mem_image.mpr ⟨⟨x₁, hx₁⟩, Finset.mem_attach _ _, hx₁eq⟩)⟩ =
            ⟨x₁, branchVerts_subset G₁ S₁ v₁ u.1 hx₁⟩ := by
          apply e.injective
          rw [OrderIso.apply_symm_apply]
          exact Subtype.ext hx₁eq.symm
        exact (congrArg Subtype.val hsym).symm ▸ hx₁
      let eB : ((branchVerts G₁ S₁ v₁ u.1 : Finset V₁) : Set V₁) ≃o
          ((branchVerts G₂ S₂ v₂ (fEquiv u).1 : Finset V₂) : Set V₂) :=
        { toFun := fun x ↦ ⟨(e ⟨x.1, branchVerts_subset G₁ S₁ v₁ u.1 x.2⟩).1, by
            rw [← hImg]; exact Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
          invFun := fun y ↦ ⟨_, hmem_inv y.1 y.2⟩
          left_inv := fun x ↦ by ext; simp
          right_inv := fun y ↦ by ext; simp
          map_rel_iff' := fun {a b} ↦
            e.map_rel_iff (a := ⟨a.1, branchVerts_subset G₁ S₁ v₁ u.1 a.2⟩)
              (b := ⟨b.1, branchVerts_subset G₁ S₁ v₁ u.1 b.2⟩) }
      exact ih (branchVerts G₁ S₁ v₁ u.1).card (hcard ▸ card_branchVerts_lt hv₁)
        (branchVerts G₁ S₁ v₁ u.1) (branchVerts G₂ S₂ v₂ (fEquiv u).1) rfl _ _ eB
        (fun x y ↦ heAdj ⟨x.1, branchVerts_subset G₁ S₁ v₁ u.1 x.2⟩
          ⟨y.1, branchVerts_subset G₁ S₁ v₁ u.1 y.2⟩)
        (fun x y ↦ heTier ⟨x.1, branchVerts_subset G₁ S₁ v₁ u.1 x.2⟩
          ⟨y.1, branchVerts_subset G₁ S₁ v₁ u.1 y.2⟩)

/-- Order-and-tier isomorphism invariance comparing `subWeight` with `T.weight`. -/
theorem subWeight_eq_weight_of_orderIso {W : Type*} [LinearOrder W]
    {G : SimpleGraph V} {t : V → W} {S : Finset V}
    (hTree : (G.induce (S : Set V)).IsTree) {n : ℕ} (T : FullyTieredTree n)
    (e : (S : Set V) ≃o Fin n)
    (heAdj : ∀ x y : (S : Set V), T.graph.Adj (e x) (e y) ↔ G.Adj x.1 y.1)
    (heTier : ∀ x y : (S : Set V), T.tier (e x) < T.tier (e y) ↔ t x.1 < t y.1) :
    subWeight G t S hTree = T.weight := by
  rw [FullyTieredTree.weight_def]
  exact subWeight_congr_orderIso hTree (isTree_induce_univ T.isTree)
    (e.trans { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩, invFun := Subtype.val
               left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl })
    heAdj heTier

end WeightInvariance

/-! ### Subtree flattening and the maximum-vertex leaf lemma (Lemma 4.10) -/

section MaxVertexLeaf

/-- Flatten an induced subtree `S` of `G` to a `FullyTieredTree S.card` with identity tiering. -/
noncomputable def flattenSubtree {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} (hTree : (G.induce (S : Set V)).IsTree) :
    FullyTieredTree S.card where
  graph := (G.induce (S : Set V)).comap (S.orderIsoOfFin rfl)
  isTree := SimpleGraph.Iso.isTree_iff
    { toEquiv := (S.orderIsoOfFin rfl).toEquiv, map_rel_iff' := Iff.rfl } |>.mpr hTree
  tier := 1
  tier_mono := fun _ _ _ huv ↦ huv

@[simp]
theorem flattenSubtree_graph {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} (hTree : (G.induce (S : Set V)).IsTree) :
    (flattenSubtree hTree).graph = (G.induce (S : Set V)).comap (S.orderIsoOfFin rfl) := by
  rw [flattenSubtree]

@[simp]
theorem flattenSubtree_tier {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} (hTree : (G.induce (S : Set V)).IsTree) :
    (flattenSubtree hTree).tier = 1 := by
  rw [flattenSubtree]

theorem weight_flattenSubtree {V : Type*} [LinearOrder V]
    {G : SimpleGraph V} {S : Finset V} (hTree : (G.induce (S : Set V)).IsTree) :
    (flattenSubtree hTree).weight = subWeight G id S hTree := by
  symm
  refine subWeight_eq_weight_of_orderIso hTree (flattenSubtree hTree) (S.orderIsoOfFin rfl).symm
    (fun x y ↦ by
      rw [flattenSubtree_graph]
      change G.Adj (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm x)).1
        (S.orderIsoOfFin rfl ((S.orderIsoOfFin rfl).symm y)).1 ↔ G.Adj x.1 y.1
      simp)
    (fun _ _ ↦ by
      rw [flattenSubtree_tier]
      exact (S.orderIsoOfFin rfl).symm.lt_iff_lt)

/-- In an upper-diagonal FTT of size `n > 0`, every branch from `0` has zero local weight and
zero subtree weight. -/
theorem branch_weight_zero_of_weight_zero {n : ℕ} (hn : 0 < n) (T : FullyTieredTree n)
    (hUD : T.IsUpperDiagonal) (u : Fin n) (hu : T.graph.Adj ⟨0, hn⟩ u) :
    branchLocalWeight T.graph id Finset.univ ⟨0, hn⟩ u = 0 ∧
    subWeight T.graph id (branchVerts T.graph Finset.univ ⟨0, hn⟩ u)
      (isTree_induce_branchVerts (isTree_induce_univ T.isTree) (Finset.mem_univ u) hu.ne') = 0 := by
  classical
  obtain ⟨hwt, htier⟩ := T.isUpperDiagonal_iff.mp hUD
  have hsum := T.weight_eq_sum hn
  rw [hwt] at hsum
  have h0 := (Finset.sum_eq_zero_iff.mp hsum.symm)
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩ (Finset.mem_univ _)
  have htier_id : (T.tier : Fin n → Fin n) = id := funext htier
  rw [htier_id] at h0
  exact Nat.add_eq_zero_iff.mp h0

/-- The maximum-label vertex `⟨n - 1, _⟩` of an upper-diagonal FTT of size `n ≥ 1` has degree at
most `1`. -/
theorem max_vertex_degree_le_one :
    ∀ {n : ℕ} (hn : 1 ≤ n) (T : FullyTieredTree n),
      T.IsUpperDiagonal →
      have : DecidableRel T.graph.Adj := Classical.decRel _
      T.graph.degree ⟨n - 1, by omega⟩ ≤ 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn T hUD
    classical
    let vmax : Fin n := ⟨n - 1, by omega⟩
    let v0 : Fin n := ⟨0, by omega⟩
    have hvmax_ge : ∀ x : Fin n, x ≤ vmax := fun x ↦ Nat.le_sub_one_of_lt x.2
    by_cases hn1 : n = 1
    · subst hn1
      have hdeg0 : T.graph.degree vmax = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero]
        ext x
        simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
        rw [Subsingleton.elim x vmax]
        exact T.graph.loopless.irrefl vmax
      change T.graph.degree vmax ≤ 1
      omega
    have h0_ne_max : v0 ≠ vmax := fun h ↦ by
      have := congrArg Fin.val h
      simp [v0, vmax] at this
      omega
    by_contra hdeg_gt
    have hdeg2 : 2 ≤ T.graph.degree vmax := by change ¬(T.graph.degree vmax ≤ 1) at hdeg_gt; omega
    by_cases h0max : T.graph.Adj v0 vmax
    · have hcard_gt : 1 < (T.graph.neighborFinset vmax).card := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact hdeg2
      have h0mem : v0 ∈ T.graph.neighborFinset vmax :=
        (SimpleGraph.mem_neighborFinset T.graph vmax v0).mpr h0max.symm
      have herase_ne : ((T.graph.neighborFinset vmax).erase v0).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have := Finset.card_erase_of_mem h0mem
        rw [hemp, Finset.card_empty] at this
        omega
      obtain ⟨u, hu⟩ := herase_ne
      rcases Finset.mem_erase.mp hu with ⟨hu0, hu_nb⟩
      have hmax_u : T.graph.Adj vmax u := (SimpleGraph.mem_neighborFinset T.graph vmax u).mp hu_nb
      have hu_in_B : u ∈ branchVerts T.graph Finset.univ v0 vmax :=
        mem_branchVerts_iff.mpr ⟨Finset.mem_univ u, hu0, by simp [h0_ne_max.symm], by simp [hu0],
          SimpleGraph.Adj.reachable (show T.graph.Adj vmax u from hmax_u)⟩
      have hloc0 : branchLocalWeight T.graph id Finset.univ v0 vmax = 0 :=
        (branch_weight_zero_of_weight_zero (by omega) T hUD vmax h0max).1
      have hloc_pos : 0 < branchLocalWeight T.graph id Finset.univ v0 vmax :=
        branchLocalWeight_pos_iff.mpr ⟨u, hu_in_B, Nat.pos_of_ne_zero fun h ↦ hu0 (Fin.ext h),
          lt_of_le_of_ne (hvmax_ge u) hmax_u.ne'⟩
      omega
    · obtain ⟨u0, _, h0u0, hmax_in_B⟩ :=
        exists_adj_mem_branchVerts (isTree_induce_univ T.isTree) (Finset.mem_univ v0)
          (Finset.mem_univ vmax) h0_ne_max.symm
      let B := branchVerts T.graph Finset.univ v0 u0
      have hB_tree : (T.graph.induce (B : Set (Fin n))).IsTree :=
        isTree_induce_branchVerts (isTree_induce_univ T.isTree) (Finset.mem_univ u0) h0u0.ne'
      have hB_lt : B.card < n := by
        simpa using card_branchVerts_lt (G := T.graph) (S := Finset.univ) (u := u0)
          (Finset.mem_univ v0)
      have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨vmax, hmax_in_B⟩
      have hB_wt0 : subWeight T.graph id B hB_tree = 0 :=
        (branch_weight_zero_of_weight_zero (by omega) T hUD u0 h0u0).2
      let T' : FullyTieredTree B.card := flattenSubtree hB_tree
      have hT'_UD : T'.IsUpperDiagonal :=
        T'.isUpperDiagonal_iff.mpr ⟨by rw [weight_flattenSubtree]; exact hB_wt0, fun _ ↦ rfl⟩
      have hnb_sub_B : ∀ w : Fin n, T.graph.Adj vmax w → w ∈ B := fun w hmax_w ↦ by
        have hw0 : w ≠ v0 := fun h ↦ h0max (h ▸ hmax_w.symm)
        obtain ⟨_, _, hu0', _, hr⟩ := mem_branchVerts_iff.mp hmax_in_B
        exact mem_branchVerts_iff.mpr ⟨Finset.mem_univ w, hw0, hu0', by simp [hw0],
          hr.trans (SimpleGraph.Adj.reachable (show T.graph.Adj vmax w from hmax_w))⟩
      let e := (B.orderIsoOfFin rfl).symm
      have he_max : e ⟨vmax, hmax_in_B⟩ = ⟨B.card - 1, by omega⟩ := by
        refine le_antisymm (Nat.le_sub_one_of_lt (e ⟨vmax, hmax_in_B⟩).2) ?_
        simpa [e] using e.monotone (show B.orderIsoOfFin rfl ⟨B.card - 1, by omega⟩ ≤
          ⟨vmax, hmax_in_B⟩ from hvmax_ge _)
      have hdeg_eq : T'.graph.degree ⟨B.card - 1, by omega⟩ = T.graph.degree vmax := by
        rw [← he_max]
        change (T'.graph.neighborFinset (e ⟨vmax, hmax_in_B⟩)).card =
          (T.graph.neighborFinset vmax).card
        refine Finset.card_bij (fun j _ ↦ (B.orderIsoOfFin rfl j).1) (fun j hj ↦ ?_)
          (fun _ _ _ _ h ↦ (B.orderIsoOfFin rfl).injective (Subtype.ext h)) (fun w hw ↦ ?_)
        · rw [SimpleGraph.mem_neighborFinset] at hj ⊢
          rw [flattenSubtree_graph] at hj
          change T.graph.Adj (B.orderIsoOfFin rfl (e ⟨vmax, hmax_in_B⟩)).1
            (B.orderIsoOfFin rfl j).1 at hj
          simpa [e] using hj
        · rw [SimpleGraph.mem_neighborFinset] at hw
          refine ⟨e ⟨w, hnb_sub_B w hw⟩, ?_, by simp [e]⟩
          rw [SimpleGraph.mem_neighborFinset, flattenSubtree_graph]
          change T.graph.Adj (B.orderIsoOfFin rfl (e ⟨vmax, hmax_in_B⟩)).1
            (B.orderIsoOfFin rfl (e ⟨w, hnb_sub_B w hw⟩)).1
          simpa [e] using hw
      have hdeg_le := ih B.card hB_lt hB_pos T' hT'_UD
      rw [← hdeg_eq] at hdeg2
      exact absurd hdeg_le (by omega)

/-- For `2 ≤ n`, the maximum-label vertex `⟨n - 1, _⟩` of an upper-diagonal FTT of size `n` is a
leaf. -/
theorem max_vertex_isLeaf {n : ℕ} (hn : 2 ≤ n) (T : FullyTieredTree n) (hUD : T.IsUpperDiagonal) :
    have : DecidableRel T.graph.Adj := Classical.decRel _
    T.graph.degree ⟨n - 1, by omega⟩ = 1 := by
  classical
  have hle := max_vertex_degree_le_one (by omega) T hUD
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hpos : 0 < T.graph.degree ⟨n - 1, by omega⟩ :=
    T.isTree.connected.preconnected.degree_pos_of_nontrivial ⟨n - 1, by omega⟩
  exact Nat.le_antisymm hle hpos

end MaxVertexLeaf

/-! ### Concrete three-vertex FTT weight examples -/

section Examples

private def path012 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (v = 0 ∧ u = 1) ∨ (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

private instance : DecidableRel path012.Adj := fun u v ↦ by
  dsimp [path012]; infer_instance

/-- The three-vertex path `0 - 1 - 2` with identity tiering, which is an upper-diagonal FTT of
weight `0`. -/
def fttThreeWeightZero : FullyTieredTree 3 where
  graph := path012
  isTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · have h0 : ∀ x : Fin 3, path012.Reachable 0 x := fun x ↦ by
        fin_cases x
        · exact .rfl
        · exact SimpleGraph.Adj.reachable (by decide)
        · exact (SimpleGraph.Adj.reachable (by decide : path012.Adj 0 1)).trans
            (SimpleGraph.Adj.reachable (by decide))
      exact (h0 u).symm.trans (h0 v)
    · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      decide
  tier := 1
  tier_mono := fun _ _ _ hlt ↦ hlt

theorem fttThreeWeightZero_weight : fttThreeWeightZero.weight = 0 := by
  classical
  rw [fttThreeWeightZero.weight_eq_sum (by omega)]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hu : u.1 = 1 := by
    have h := (Finset.mem_filter.mp u.2).2
    rcases u with ⟨u, _⟩
    fin_cases u <;> simp_all [fttThreeWeightZero, path012]
  have hB : branchVerts fttThreeWeightZero.graph Finset.univ 0 u.1 = {1, 2} := by
    rw [hu]
    ext w
    rw [mem_branchVerts_iff]
    fin_cases w
    · simp
    · exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨Finset.mem_univ _, by decide, by simp, by simp, SimpleGraph.Reachable.rfl⟩⟩
    · refine ⟨fun _ ↦ by decide, fun _ ↦
        ⟨Finset.mem_univ _, by decide, by simp, by simp, SimpleGraph.Adj.reachable ?_⟩⟩
      change path012.Adj 1 2
      decide
  have hloc : branchLocalWeight fttThreeWeightZero.graph fttThreeWeightZero.tier
      Finset.univ 0 u.1 = 0 := by
    rw [branchLocalWeight_eq_zero_iff, hB, hu]
    intro w hw h
    fin_cases w <;> simp_all [fttThreeWeightZero]
  have hrec : subWeight fttThreeWeightZero.graph fttThreeWeightZero.tier
      (branchVerts fttThreeWeightZero.graph Finset.univ 0 u.1)
      (isTree_induce_branchVerts (isTree_induce_univ fttThreeWeightZero.isTree)
        (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2.ne') = 0 :=
    subWeight_eq_zero_of_card_eq_two _ _ _ _ (by rw [hB]; decide)
  change branchLocalWeight fttThreeWeightZero.graph fttThreeWeightZero.tier Finset.univ 0 u.1 +
    subWeight fttThreeWeightZero.graph fttThreeWeightZero.tier
      (branchVerts fttThreeWeightZero.graph Finset.univ 0 u.1) _ = 0
  rw [hloc, hrec]

theorem fttThreeWeightZero_isUpperDiagonal : fttThreeWeightZero.IsUpperDiagonal :=
  fttThreeWeightZero.isUpperDiagonal_iff.mpr ⟨fttThreeWeightZero_weight, fun _ ↦ rfl⟩

private def path021 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (v = 0 ∧ u = 2) ∨ (u = 1 ∧ v = 2) ∨ (v = 1 ∧ u = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

private instance : DecidableRel path021.Adj := fun u v ↦ by
  dsimp [path021]; infer_instance

/-- The three-vertex path `0 - 2 - 1` with identity tiering (`0 < 2`, `1 < 2` both satisfy
`u < v → tier u < tier v`), which has weight `1` because vertex `0` connects to `2` while `1 < 2`
lies in the same branch on a higher tier than `0`. -/
def fttThreeWeightOne : FullyTieredTree 3 where
  graph := path021
  isTree := by
    refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨⟨fun u v ↦ ?_⟩, ?_⟩
    · have h0 : ∀ x : Fin 3, path021.Reachable 0 x := fun x ↦ by
        fin_cases x
        · exact .rfl
        · exact (SimpleGraph.Adj.reachable (by decide : path021.Adj 0 2)).trans
            (SimpleGraph.Adj.reachable (by decide))
        · exact SimpleGraph.Adj.reachable (by decide)
      exact (h0 u).symm.trans (h0 v)
    · rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
        Fintype.card_fin]
      decide
  tier := 1
  tier_mono := fun _ _ _ hlt ↦ hlt

theorem fttThreeWeightOne_weight : fttThreeWeightOne.weight = 1 := by
  classical
  rw [fttThreeWeightOne.weight_eq_sum (by omega)]
  have hnb : (Finset.univ : Finset (Fin 3)).filter (fttThreeWeightOne.graph.Adj 0) = {2} := by
    ext x
    fin_cases x <;> simp [fttThreeWeightOne, path021]
  have hB : branchVerts fttThreeWeightOne.graph Finset.univ 0 2 = {1, 2} := by
    ext w
    rw [mem_branchVerts_iff]
    fin_cases w
    · simp
    · refine ⟨fun _ ↦ by decide, fun _ ↦
        ⟨Finset.mem_univ _, by decide, by simp, by simp, SimpleGraph.Adj.reachable ?_⟩⟩
      change path021.Adj 2 1
      decide
    · exact ⟨fun _ ↦ by decide, fun _ ↦
        ⟨Finset.mem_univ _, by decide, by simp, by simp, SimpleGraph.Reachable.rfl⟩⟩
  have hloc : branchLocalWeight fttThreeWeightOne.graph fttThreeWeightOne.tier
      Finset.univ 0 2 = 1 := by
    rw [branchLocalWeight_eq_filter_card, hB]
    have hfilt : ({1, 2} : Finset (Fin 3)).filter
        (fun w ↦ fttThreeWeightOne.tier 0 < fttThreeWeightOne.tier w ∧ w < 2) = {1} := by
      ext w
      fin_cases w <;> decide
    rw [hfilt, Finset.card_singleton]
  have hrec : subWeight fttThreeWeightOne.graph fttThreeWeightOne.tier
      (branchVerts fttThreeWeightOne.graph Finset.univ 0 2)
      (isTree_induce_branchVerts (isTree_induce_univ fttThreeWeightOne.isTree)
        (Finset.mem_univ (2 : Fin 3)) (by decide)) = 0 :=
    subWeight_eq_zero_of_card_eq_two _ _ _ _ (by rw [hB]; decide)
  have h0eq : (⟨0, by omega⟩ : Fin 3) = 0 := rfl
  rw [h0eq]
  have hsum :
      ∑ u : {u // u ∈ (Finset.univ : Finset (Fin 3)).filter (fttThreeWeightOne.graph.Adj 0)},
        (branchLocalWeight fttThreeWeightOne.graph fttThreeWeightOne.tier Finset.univ 0 u.1 +
          subWeight fttThreeWeightOne.graph fttThreeWeightOne.tier
            (branchVerts fttThreeWeightOne.graph Finset.univ 0 u.1)
            (isTree_induce_branchVerts (isTree_induce_univ fttThreeWeightOne.isTree)
              (Finset.mem_filter.mp u.2).1 (Finset.mem_filter.mp u.2).2.ne')) =
      branchLocalWeight fttThreeWeightOne.graph fttThreeWeightOne.tier Finset.univ 0 2 +
        subWeight fttThreeWeightOne.graph fttThreeWeightOne.tier
          (branchVerts fttThreeWeightOne.graph Finset.univ 0 2)
          (isTree_induce_branchVerts (isTree_induce_univ fttThreeWeightOne.isTree)
            (Finset.mem_univ (2 : Fin 3)) (by decide)) := by
    let u2 : {u // u ∈ (Finset.univ : Finset (Fin 3)).filter (fttThreeWeightOne.graph.Adj 0)} :=
      ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change path021.Adj 0 2; decide⟩⟩
    refine Finset.sum_eq_single u2 (fun u _ hne ↦ ?_) (fun hnot ↦ ?_)
    · exfalso
      apply hne
      apply Subtype.ext
      have hu : u.1 ∈ ({2} : Finset (Fin 3)) := hnb ▸ u.2
      exact Finset.mem_singleton.mp hu
    · exact absurd (Finset.mem_univ _) hnot
  rw [hsum, hloc, hrec]

theorem fttThreeWeightOne_not_isUpperDiagonal : ¬ fttThreeWeightOne.IsUpperDiagonal := by
  rw [FullyTieredTree.isUpperDiagonal_iff]
  intro h
  have hw := h.1
  rw [fttThreeWeightOne_weight] at hw
  omega

end Examples

end

end Papers.arxiv_2210_11117
