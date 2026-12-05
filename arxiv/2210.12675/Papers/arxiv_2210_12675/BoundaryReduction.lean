module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Sandi Klavzar, R. Prabha,
   Andrew Arokiaraj, "The geodesic cover problem for butterfly networks", arXiv:2210.12675v3,
   https://arxiv.org/abs/2210.12675, DOI: https://doi.org/10.46298/fi.10201. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2210_12675.BoundaryFamilies

import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Boundary Reduction and Injective Transfer to Augmented Complete Bipartite Graphs

Formalization of the first half of Section 3.1.2 of Paul Manuel,
Sandi Klavžar, R. Prabha, and Andrew Arokiaraj, *The geodesic cover problem for butterfly networks*
(`geodesic_cover_problem.tex`, arXiv:2210.12675v3, CC0 1.0):

1. **Reduction to `reducedBoundaryGeodesics`**: equality of
   restricted cover numbers on `U ∪ W` across maximal geodesics, `boundaryMaximalGeodesics`, and
   `reducedBoundaryGeodesics`, giving
   `(butterflyGraph r).geodesicCoverNumOn (reducedBoundaryGeodesics r hr) (U ∪ W) ≤
     (butterflyGraph r).geodesicCoverNum`.
2. **Complete bipartite models and injective walk transfer**:
   definitions of `gPrime` ($G' = K_{2^r, 2^r}$), `gDoublePrime` ($G'' = K_{2^r + 1, 2^r + 1}$),
   `reducedBoundaryToGDoublePrime`, its injectivity (`injOn_reducedBoundaryToGDoublePrime`), and
   `geodesicCoverNumOn_gDoublePrime_le_reducedBoundary`.

## Main declarations

* `geodesicCoverNumOn_boundaryMaximal_eq_maximal`,
  `geodesicCoverNumOn_reducedBoundary_eq_boundaryMaximal`,
  `geodesicCoverNumOn_reducedBoundary_le_geodesicCoverNum`.
* `gPrime`, `gDoublePrime`, `gDoublePrimeX`, `gDoublePrimeY`, `gDoublePrimeXBlue`,
  `gDoublePrimeXRed`, `gDoublePrimeYBlue`, `gDoublePrimeYRed`, `bipLRLWalk`, `bipRLRWalk`,
  `mixedWalkMid`, `reducedBoundaryToGDoublePrime`, `injOn_reducedBoundaryToGDoublePrime`,
  `geodesicCoverNumOn_gDoublePrime_le_reducedBoundary`.

## Source correspondence

* : `geodesicCoverNumOn_boundaryMaximal_eq_maximal`,
  `geodesicCoverNumOn_reducedBoundary_eq_boundaryMaximal`,
  `geodesicCoverNumOn_reducedBoundary_le_geodesicCoverNum`.
* First half of : `gPrime`, `gDoublePrime`, `gDoublePrimeX`,
  `gDoublePrimeY`, `gDoublePrimeXBlue`, `gDoublePrimeXRed`, `gDoublePrimeYBlue`,
  `gDoublePrimeYRed`, `reducedBoundaryToGDoublePrime`, `injOn_reducedBoundaryToGDoublePrime`,
  `geodesicCoverNumOn_gDoublePrime_le_reducedBoundary`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2210_12675

open SimpleGraph

/-! ### 1. Reduction from All Geodesics to `reducedBoundaryGeodesics` -/

section ReducedBoundaryComparison

private lemma degree_butterflyGraph_eq_two_iff_one_le {r : ℕ} (hr : 1 ≤ r)
    (v : Fin (r + 1) × (Fin r → Bool)) :
    (butterflyGraph r).degree v = 2 ↔ v ∈ levelZeroSet r ∨ v ∈ levelLastSet r := by
  rcases v with ⟨j, s⟩
  by_cases hj0 : j.1 = 0
  · obtain rfl : j = 0 := Fin.ext hj0
    simp [degree_butterflyGraph_zero hr s, mem_levelZeroSet_iff]
  · by_cases hjr : j.1 = r
    · obtain rfl : j = Fin.last r := Fin.ext hjr
      simp [degree_butterflyGraph_last hr s, mem_levelLastSet_iff]
    · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
      have hj_lt : j.1 < r := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) hjr
      simp [degree_butterflyGraph_internal hj1 hj_lt s, Fin.ext_iff, hj0, hjr]

private lemma mem_endpoints_of_mem_support_levelZeroSet {r : ℕ} (hr : 1 ≤ r)
    {u₁ u₂ w : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk u₁ u₂}
    (hp : p.IsGeodesic) (hu₁ : u₁ ∈ levelZeroSet r) (hw0 : w ∈ levelZeroSet r)
    (hw : w ∈ p.support) : w = u₁ ∨ w = u₂ := by
  by_cases h1 : w = u₁
  · exact Or.inl h1
  · have hpair := set_pair_eq_endpoints_of_mem_support_level_zero hr hp hw
      (Walk.start_mem_support _) h1 (congrArg Fin.val (mem_levelZeroSet_iff.mp hw0))
      (congrArg Fin.val (mem_levelZeroSet_iff.mp hu₁))
    simpa using (hpair ▸ Set.mem_insert w {u₁} : w ∈ ({u₁, u₂} : Set _))

private lemma mem_endpoints_of_mem_support_levelLastSet {r : ℕ} (hr : 1 ≤ r)
    {w₁ w₂ w : Fin (r + 1) × (Fin r → Bool)} {p : (butterflyGraph r).Walk w₁ w₂}
    (hp : p.IsGeodesic) (hw₁ : w₁ ∈ levelLastSet r) (hwr : w ∈ levelLastSet r)
    (hw : w ∈ p.support) : w = w₁ ∨ w = w₂ := by
  by_cases h1 : w = w₁
  · exact Or.inl h1
  · have hpair := set_pair_eq_endpoints_of_mem_support_level_last hr hp hw
      (Walk.start_mem_support _) h1
      (by simpa [Fin.val_last] using congrArg Fin.val (mem_levelLastSet_iff.mp hwr))
      (by simpa [Fin.val_last] using congrArg Fin.val (mem_levelLastSet_iff.mp hw₁))
    simpa using (hpair ▸ Set.mem_insert w {w₁} : w ∈ ({w₁, w₂} : Set _))

private lemma exists_reducedBoundary_covering_pair {r : ℕ} (hr : 1 ≤ r)
    (v₁ v₂ : Fin (r + 1) × (Fin r → Bool)) (hv₁ : v₁ ∈ levelZeroSet r ∪ levelLastSet r)
    (hv₂ : v₂ ∈ levelZeroSet r ∪ levelLastSet r) (hne : v₁ ≠ v₂) :
    ∃ q ∈ reducedBoundaryGeodesics r hr, v₁ ∈ q.2.2.support ∧ v₂ ∈ q.2.2.support := by
  have hcover_uw : ∀ {u w : Fin (r + 1) × (Fin r → Bool)}, u ∈ levelZeroSet r →
      w ∈ levelLastSet r →
      ∃ q ∈ reducedBoundaryGeodesics r hr, u ∈ q.2.2.support ∧ w ∈ q.2.2.support := by
    intro u w hu hw
    have hu0 := mem_levelZeroSet_iff.mp hu
    have hwl := mem_levelLastSet_iff.mp hw
    cases hc : levelZeroColor hr u.2
    · refine ⟨⟨(0, fun _ ↦ false), u, diametralWalkThroughW r w _ u hwl rfl hu0⟩,
        mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (mem_mUUMixed_iff.mpr ⟨isMaximalGeodesic_diametralWalkThroughW hr hwl rfl hu0
            (by rw [(levelZeroColor_eq_blue_iff hr _).mpr rfl, hc]; decide),
            Or.inl ⟨mem_uBlueSet_iff.mpr ⟨rfl, (levelZeroColor_eq_blue_iff hr _).mpr rfl⟩,
              mem_uRedSet_iff.mpr ⟨hu0, hc⟩⟩⟩)))))),
        Walk.end_mem_support _, mem_support_diametralWalkThroughW_mid r w _ u hwl rfl hu0⟩
    · refine ⟨⟨u, (0, fun _ ↦ true), diametralWalkThroughW r w u _ hwl hu0 rfl⟩,
        mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (mem_mUUMixed_iff.mpr ⟨isMaximalGeodesic_diametralWalkThroughW hr hwl hu0 rfl
            (by rw [hc, (levelZeroColor_eq_red_iff hr _).mpr rfl]; decide),
            Or.inl ⟨mem_uBlueSet_iff.mpr ⟨hu0, hc⟩,
              mem_uRedSet_iff.mpr ⟨rfl, (levelZeroColor_eq_red_iff hr _).mpr rfl⟩⟩⟩)))))),
        Walk.start_mem_support _, mem_support_diametralWalkThroughW_mid r w u _ hwl hu0 rfl⟩
  rcases hv₁ with h10 | h1r <;> rcases hv₂ with h20 | h2r
  · have h10' := mem_levelZeroSet_iff.mp h10
    have h20' := mem_levelZeroSet_iff.mp h20
    by_cases hcol : levelZeroColor hr v₁.2 = levelZeroColor hr v₂.2
    · refine ⟨⟨v₁, v₂, fixedSameColorGeodesic v₁ v₂⟩,
        mem_reducedBoundaryGeodesics_iff.mpr ?_, Walk.start_mem_support _, Walk.end_mem_support _⟩
      cases hc : levelZeroColor hr v₁.2
      · exact Or.inr (Or.inl ⟨mem_uRedSet_iff.mpr ⟨h10', hc⟩,
          mem_uRedSet_iff.mpr ⟨h20', hcol.symm.trans hc⟩, hne, rfl⟩)
      · exact Or.inl ⟨mem_uBlueSet_iff.mpr ⟨h10', hc⟩,
          mem_uBlueSet_iff.mpr ⟨h20', hcol.symm.trans hc⟩, hne, rfl⟩
    · refine ⟨⟨v₁, v₂, diametralWalkThroughW r (Fin.last r, fun _ ↦ false) v₁ v₂ rfl h10' h20'⟩,
        mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (mem_mUUMixed_iff.mpr ⟨isMaximalGeodesic_diametralWalkThroughW hr rfl h10' h20' hcol,
            ?_⟩)))))),
        Walk.start_mem_support _, Walk.end_mem_support _⟩
      cases c1 : levelZeroColor hr v₁.2 <;> cases c2 : levelZeroColor hr v₂.2
      · exact False.elim (hcol (c1.trans c2.symm))
      · exact Or.inr ⟨mem_uRedSet_iff.mpr ⟨h10', c1⟩, mem_uBlueSet_iff.mpr ⟨h20', c2⟩⟩
      · exact Or.inl ⟨mem_uBlueSet_iff.mpr ⟨h10', c1⟩, mem_uRedSet_iff.mpr ⟨h20', c2⟩⟩
      · exact False.elim (hcol (c1.trans c2.symm))
  · exact hcover_uw h10 h2r
  · obtain ⟨q, hq, h2, h1⟩ := hcover_uw h20 h1r; exact ⟨q, hq, h1, h2⟩
  · have h1r' := mem_levelLastSet_iff.mp h1r
    have h2r' := mem_levelLastSet_iff.mp h2r
    by_cases hcol : levelLastColor hr v₁.2 = levelLastColor hr v₂.2
    · refine ⟨⟨v₁, v₂, fixedSameColorGeodesic v₁ v₂⟩,
        mem_reducedBoundaryGeodesics_iff.mpr ?_, Walk.start_mem_support _, Walk.end_mem_support _⟩
      cases hc : levelLastColor hr v₁.2
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨mem_wRedSet_iff.mpr ⟨h1r', hc⟩,
          mem_wRedSet_iff.mpr ⟨h2r', hcol.symm.trans hc⟩, hne, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨mem_wBlueSet_iff.mpr ⟨h1r', hc⟩,
          mem_wBlueSet_iff.mpr ⟨h2r', hcol.symm.trans hc⟩, hne, rfl⟩))
    · refine ⟨⟨v₁, v₂, diametralWalkThroughU r (0, fun _ ↦ false) v₁ v₂ rfl h1r' h2r'⟩,
        mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (mem_mWWMixed_iff.mpr ⟨isMaximalGeodesic_diametralWalkThroughU hr rfl h1r' h2r' hcol,
            ?_⟩)))))),
        Walk.start_mem_support _, Walk.end_mem_support _⟩
      cases c1 : levelLastColor hr v₁.2 <;> cases c2 : levelLastColor hr v₂.2
      · exact False.elim (hcol (c1.trans c2.symm))
      · exact Or.inr ⟨mem_wRedSet_iff.mpr ⟨h1r', c1⟩, mem_wBlueSet_iff.mpr ⟨h2r', c2⟩⟩
      · exact Or.inl ⟨mem_wBlueSet_iff.mpr ⟨h1r', c1⟩, mem_wRedSet_iff.mpr ⟨h2r', c2⟩⟩
      · exact False.elim (hcol (c1.trans c2.symm))

private lemma exists_reducedBoundary_covering_maximal {r : ℕ} (hr : 1 ≤ r)
    (p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :
    ∃ q ∈ reducedBoundaryGeodesics r hr, p.2.2.IsMaximalGeodesic →
      ∀ v ∈ levelZeroSet r ∪ levelLastSet r, v ∈ p.2.2.support → v ∈ q.2.2.support := by
  classical
  obtain ⟨q₀, hq₀, -⟩ := exists_reducedBoundary_covering_pair hr (0, fun _ ↦ false)
    (0, fun _ ↦ true) (Or.inl (mem_levelZeroSet_iff.mpr rfl))
    (Or.inl (mem_levelZeroSet_iff.mpr rfl))
    (fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.snd h) ⟨0, hr⟩))
  by_cases hmax : p.2.2.IsMaximalGeodesic
  · let S := {w ∈ p.2.2.support.toFinset | w ∈ levelZeroSet r ∪ levelLastSet r}
    have hS_deg : S = {w ∈ p.2.2.support.toFinset | (butterflyGraph r).degree w = 2} := by
      ext w; simp only [S, Finset.mem_filter, Set.mem_union,
        degree_butterflyGraph_eq_two_iff_one_le hr]
    by_cases h3 : 3 ≤ S.card
    · obtain ⟨_, _, hlev⟩ :=
        endpoints_same_boundary_of_three_degree_two hmax.isGeodesic (hS_deg ▸ h3)
      have hp_bnd : p ∈ boundaryMaximalGeodesics r := mem_boundaryMaximalGeodesics_iff.mpr ⟨hmax, by
        rcases hlev with ⟨a, b⟩ | ⟨a, b⟩
        · exact Or.inl ⟨mem_levelZeroSet_iff.mpr (Fin.ext a),
            mem_levelZeroSet_iff.mpr (Fin.ext b)⟩
        · exact Or.inr ⟨mem_levelLastSet_iff.mpr (Fin.ext (by simpa [Fin.val_last] using a)),
            mem_levelLastSet_iff.mpr (Fin.ext (by simpa [Fin.val_last] using b))⟩⟩
      have hlt : ∀ {pu pv : Fin (r + 1) × (Fin r → Bool)} {pw : (butterflyGraph r).Walk pu pv},
          p = ⟨pu, pv, pw⟩ → ((pu ∈ levelZeroSet r ∧ pv ∈ levelZeroSet r ∧
            levelZeroColor hr pu.2 = levelZeroColor hr pv.2) ∨ (pu ∈ levelLastSet r ∧
            pv ∈ levelLastSet r ∧ levelLastColor hr pu.2 = levelLastColor hr pv.2)) → False := by
        intro pu pv pw rfl hs
        have hsub : S ⊆ ({pu, pv} : Finset _) := fun w hw ↦ by
          have hws := List.mem_toFinset.mp (Finset.mem_filter.mp hw).1
          rcases hs with ⟨hu₁, hu₂, hc⟩ | ⟨hw₁, hw₂, hc⟩ <;>
            rcases (Finset.mem_filter.mp hw).2 with hw0 | hwr
          · rcases mem_endpoints_of_mem_support_levelZeroSet hr hmax.isGeodesic hu₁ hw0 hws
              with rfl | rfl <;> simp
          · exfalso; exact Set.disjoint_left.mp
              (disjoint_support_levelLastSet_of_same_levelZeroColor hr hu₁ hu₂ hc hmax.isGeodesic)
              hws hwr
          · exfalso; exact Set.disjoint_left.mp
              (disjoint_support_levelZeroSet_of_same_levelLastColor hr hw₁ hw₂ hc hmax.isGeodesic)
              hws hw0
          · rcases mem_endpoints_of_mem_support_levelLastSet hr hmax.isGeodesic hw₁ hwr hws
              with rfl | rfl <;> simp
        exact absurd h3 (not_le_of_gt ((Finset.card_le_card hsub).trans_lt
          (Finset.card_le_two.trans_lt (by decide))))
      rw [boundaryMaximalGeodesics_eq_union r hr] at hp_bnd; rcases p with ⟨pu, pv, pw⟩
      rcases hp_bnd with ((((hp1 | hp2) | hp3) | hp4) | hm) | hm
      · have h1 := (mem_mUUBlue_iff.mp hp1).2.1; have h2 := (mem_mUUBlue_iff.mp hp1).2.2
        exact False.elim (hlt rfl (Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h1).1,
          mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h2).1,
          (mem_uBlueSet_iff.mp h1).2.trans (mem_uBlueSet_iff.mp h2).2.symm⟩))
      · have h1 := (mem_mUURed_iff.mp hp2).2.1; have h2 := (mem_mUURed_iff.mp hp2).2.2
        exact False.elim (hlt rfl (Or.inl ⟨mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h1).1,
          mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h2).1,
          (mem_uRedSet_iff.mp h1).2.trans (mem_uRedSet_iff.mp h2).2.symm⟩))
      · have h1 := (mem_mWWBlue_iff.mp hp3).2.1; have h2 := (mem_mWWBlue_iff.mp hp3).2.2
        exact False.elim (hlt rfl (Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h1).1,
          mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h2).1,
          (mem_wBlueSet_iff.mp h1).2.trans (mem_wBlueSet_iff.mp h2).2.symm⟩))
      · have h1 := (mem_mWWRed_iff.mp hp4).2.1; have h2 := (mem_mWWRed_iff.mp hp4).2.2
        exact False.elim (hlt rfl (Or.inr ⟨mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h1).1,
          mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h2).1,
          (mem_wRedSet_iff.mp h1).2.trans (mem_wRedSet_iff.mp h2).2.symm⟩))
      · refine ⟨_, mem_reducedBoundaryGeodesics_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm))))), fun _ _ _ hv ↦ hv⟩
      · refine ⟨_, mem_reducedBoundaryGeodesics_iff.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm))))), fun _ _ _ hv ↦ hv⟩
    · by_cases h2 : ∃ v₁ ∈ S, ∃ v₂ ∈ S, v₁ ≠ v₂
      · obtain ⟨v₁, hv₁, v₂, hv₂, hv₁₂⟩ := h2
        obtain ⟨q, hq, hq₁, hq₂⟩ := exists_reducedBoundary_covering_pair hr v₁ v₂
          (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 hv₁₂
        refine ⟨q, hq, fun _ v hv hvp ↦ ?_⟩
        have hS_sub : S ⊆ ({v₁, v₂} : Finset _) := fun w hw ↦ by
          by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          have htri : ({v₁, v₂, w} : Finset _).card = 3 := by rw [Finset.card_insert_of_notMem
            (by simp [hv₁₂, Ne.symm hn.1]), Finset.card_pair (Ne.symm hn.2)]
          have hsub3 : ({v₁, v₂, w} : Finset _) ⊆ S := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          exact h3 (htri ▸ Finset.card_le_card hsub3)
        rcases Finset.mem_insert.mp (hS_sub (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr hvp, hv⟩)) with rfl | hm <;>
          [exact hq₁; exact Finset.mem_singleton.mp hm ▸ hq₂]
      · by_cases h1 : ∃ v₁ ∈ S, True
        · obtain ⟨v₁, hv₁, -⟩ := h1
          let v₂ : Fin (r + 1) × (Fin r → Bool) :=
            if v₁ = ((0 : Fin (r + 1)), fun _ ↦ false) then ((0 : Fin (r + 1)), fun _ ↦ true)
            else ((0 : Fin (r + 1)), fun _ ↦ false)
          have hv₁₂ : v₁ ≠ v₂ := by
            dsimp [v₂]; split_ifs with hv
            · intro h; exact Bool.false_ne_true
                (congrFun (congrArg Prod.snd (hv.symm.trans h)) ⟨0, hr⟩)
            · exact hv
          obtain ⟨q, hq, hq₁, _⟩ := exists_reducedBoundary_covering_pair hr v₁ v₂
            (Finset.mem_filter.mp hv₁).2
            (by dsimp [v₂]; split_ifs <;> exact Or.inl (mem_levelZeroSet_iff.mpr rfl)) hv₁₂
          exact ⟨q, hq, fun _ v hv hvp ↦ (not_ne_iff.mp fun hne ↦ h2 ⟨v₁, hv₁, v,
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvp, hv⟩, hne⟩) ▸ hq₁⟩
        · exact ⟨q₀, hq₀, fun _ v hv hvp ↦
            False.elim (h1 ⟨v, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hvp, hv⟩, trivial⟩)⟩
  · exact ⟨q₀, hq₀, fun hp ↦ False.elim (hmax hp)⟩

/-- Extended cover-number comparison from maximal geodesics to `reducedBoundaryGeodesics r hr`
on `levelZeroSet r ∪ levelLastSet r`. -/
theorem eGeodesicCoverNumOn_reducedBoundary_le_maximal (r : ℕ) (hr : 1 ≤ r) :
    (butterflyGraph r).eGeodesicCoverNumOn (reducedBoundaryGeodesics r hr)
        (levelZeroSet r ∪ levelLastSet r) ≤ (butterflyGraph r).eGeodesicCoverNumOn
        (butterflyGraph r).maximalGeodesicWalks (levelZeroSet r ∪ levelLastSet r) :=
  eGeodesicCoverNumOn_le_of_map (fun p ↦ Classical.choose (exists_reducedBoundary_covering_maximal
    hr p)) (fun _ _ _ ↦ ⟨(Classical.choose_spec (exists_reducedBoundary_covering_maximal hr _)).1,
      (reducedBoundaryGeodesics_subset_maximalGeodesicWalks r hr
        (Classical.choose_spec (exists_reducedBoundary_covering_maximal hr _)).1).isGeodesic⟩)
    (fun v hv ↦ ⟨v, hv, fun _ hp _ hvp ↦
      (Classical.choose_spec (exists_reducedBoundary_covering_maximal hr _)).2 hp v hv hvp⟩)

/-- On `levelZeroSet r ∪ levelLastSet r`, the restricted geodesic cover number using
`boundaryMaximalGeodesics r` equals that using all maximal geodesics. -/
theorem geodesicCoverNumOn_boundaryMaximal_eq_maximal (r : ℕ) :
    (butterflyGraph r).geodesicCoverNumOn (boundaryMaximalGeodesics r)
        (levelZeroSet r ∪ levelLastSet r) =
      (butterflyGraph r).geodesicCoverNumOn (butterflyGraph r).maximalGeodesicWalks
        (levelZeroSet r ∪ levelLastSet r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have heq : boundaryMaximalGeodesics 0 = (butterflyGraph 0).maximalGeodesicWalks :=
      Set.Subset.antisymm (boundaryMaximalGeodesics_subset_maximalGeodesicWalks 0)
        fun _ hp ↦ mem_boundaryMaximalGeodesics_iff.mpr
          ⟨hp, Or.inl ⟨mem_levelZeroSet_iff.mpr (Fin.eq_zero _),
            mem_levelZeroSet_iff.mpr (Fin.eq_zero _)⟩⟩
    rw [heq]
  · exact congrArg ENat.toNat (le_antisymm
      ((eGeodesicCoverNumOn_anti_walks (S := levelZeroSet r ∪ levelLastSet r)
        (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr)).trans
        (eGeodesicCoverNumOn_reducedBoundary_le_maximal r hr))
      (eGeodesicCoverNumOn_anti_walks (S := levelZeroSet r ∪ levelLastSet r)
        (boundaryMaximalGeodesics_subset_maximalGeodesicWalks r)))

/-- On `levelZeroSet r ∪ levelLastSet r`, the restricted geodesic cover number using
`reducedBoundaryGeodesics r hr` equals that using `boundaryMaximalGeodesics r`. -/
theorem geodesicCoverNumOn_reducedBoundary_eq_boundaryMaximal (r : ℕ) (hr : 1 ≤ r) :
    (butterflyGraph r).geodesicCoverNumOn (reducedBoundaryGeodesics r hr)
        (levelZeroSet r ∪ levelLastSet r) = (butterflyGraph r).geodesicCoverNumOn
        (boundaryMaximalGeodesics r) (levelZeroSet r ∪ levelLastSet r) :=
  congrArg ENat.toNat (le_antisymm
    ((eGeodesicCoverNumOn_reducedBoundary_le_maximal r hr).trans
      (eGeodesicCoverNumOn_anti_walks (S := levelZeroSet r ∪ levelLastSet r)
        (boundaryMaximalGeodesics_subset_maximalGeodesicWalks r)))
    (eGeodesicCoverNumOn_anti_walks (S := levelZeroSet r ∪ levelLastSet r)
      (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr)))

/-- Lower bound reduction: for `1 ≤ r`, the restricted cover number of
`levelZeroSet r ∪ levelLastSet r` using `reducedBoundaryGeodesics r hr` is at most
`(butterflyGraph r).geodesicCoverNum`. -/
theorem geodesicCoverNumOn_reducedBoundary_le_geodesicCoverNum (r : ℕ) (hr : 1 ≤ r) :
    (butterflyGraph r).geodesicCoverNumOn (reducedBoundaryGeodesics r hr)
        (levelZeroSet r ∪ levelLastSet r) ≤ (butterflyGraph r).geodesicCoverNum := by
  rw [geodesicCoverNumOn_reducedBoundary_eq_boundaryMaximal r hr,
    geodesicCoverNumOn_boundaryMaximal_eq_maximal r, geodesicCoverNum_eq_on_maximalGeodesicWalks]
  refine geodesicCoverNumOn_mono_target (Set.subset_univ _) ?_
  rw [← eGeodesicCoverNum_eq_on_maximalGeodesicWalks]
  exact (butterflyGraph r).eGeodesicCoverNum_ne_top_of_finite

end ReducedBoundaryComparison

/-! ### 2. Complete Bipartite Models and Injective Transfer to `gDoublePrime` -/

section BipartiteTransfer

/-- The balanced complete bipartite graph `G' = K_{2^r, 2^r}`. -/
abbrev gPrime (r : ℕ) : SimpleGraph (Fin (2 ^ r) ⊕ Fin (2 ^ r)) :=
  completeBipartiteGraph (Fin (2 ^ r)) (Fin (2 ^ r))

/-- Definitional expansion of `gPrime`. -/
theorem gPrime_def (r : ℕ) :
    gPrime r = completeBipartiteGraph (Fin (2 ^ r)) (Fin (2 ^ r)) := by rfl

/-- The augmented complete bipartite graph `G'' = K_{2^r + 1, 2^r + 1}`. -/
abbrev gDoublePrime (r : ℕ) : SimpleGraph (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  completeBipartiteGraph (Option (Fin (2 ^ r))) (Option (Fin (2 ^ r)))

/-- Definitional expansion of `gDoublePrime`. -/
theorem gDoublePrime_def (r : ℕ) :
    gDoublePrime r = completeBipartiteGraph (Option (Fin (2 ^ r))) (Option (Fin (2 ^ r))) := by rfl

/-- The left copy `X` of `Fin (2 ^ r)` inside `gDoublePrime r`. -/
def gDoublePrimeX (r : ℕ) : Set (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  {v | ∃ k : Fin (2 ^ r), v = .inl (some k)}

/-- The right copy `Y` of `Fin (2 ^ r)` inside `gDoublePrime r`. -/
def gDoublePrimeY (r : ℕ) : Set (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  {v | ∃ k : Fin (2 ^ r), v = .inr (some k)}

/-- The blue subset `X^b` of `gDoublePrimeX r`. -/
def gDoublePrimeXBlue (r : ℕ) : Set (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  {v | ∃ k : Fin (2 ^ r), uColor r k = .blue ∧ v = .inl (some k)}

/-- The red subset `X^r` of `gDoublePrimeX r`. -/
def gDoublePrimeXRed (r : ℕ) : Set (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  {v | ∃ k : Fin (2 ^ r), uColor r k = .red ∧ v = .inl (some k)}

/-- The blue subset `Y^b` of `gDoublePrimeY r`. -/
def gDoublePrimeYBlue (r : ℕ) : Set (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  {v | ∃ k : Fin (2 ^ r), wColor r k = .blue ∧ v = .inr (some k)}

/-- The red subset `Y^r` of `gDoublePrimeY r`. -/
def gDoublePrimeYRed (r : ℕ) : Set (Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r))) :=
  {v | ∃ k : Fin (2 ^ r), wColor r k = .red ∧ v = .inr (some k)}

@[simp, grind =] theorem mem_gDoublePrimeX_iff {r : ℕ} {v} :
    v ∈ gDoublePrimeX r ↔ ∃ k : Fin (2 ^ r), v = .inl (some k) := Iff.rfl

@[simp, grind =] theorem mem_gDoublePrimeY_iff {r : ℕ} {v} :
    v ∈ gDoublePrimeY r ↔ ∃ k : Fin (2 ^ r), v = .inr (some k) := Iff.rfl

@[simp, grind =] theorem mem_gDoublePrimeXBlue_iff {r : ℕ} {v} :
    v ∈ gDoublePrimeXBlue r ↔ ∃ k : Fin (2 ^ r), uColor r k = .blue ∧ v = .inl (some k) := Iff.rfl

@[simp, grind =] theorem mem_gDoublePrimeXRed_iff {r : ℕ} {v} :
    v ∈ gDoublePrimeXRed r ↔ ∃ k : Fin (2 ^ r), uColor r k = .red ∧ v = .inl (some k) := Iff.rfl

@[simp, grind =] theorem mem_gDoublePrimeYBlue_iff {r : ℕ} {v} :
    v ∈ gDoublePrimeYBlue r ↔ ∃ k : Fin (2 ^ r), wColor r k = .blue ∧ v = .inr (some k) := Iff.rfl

@[simp, grind =] theorem mem_gDoublePrimeYRed_iff {r : ℕ} {v} :
    v ∈ gDoublePrimeYRed r ↔ ∃ k : Fin (2 ^ r), wColor r k = .red ∧ v = .inr (some k) := Iff.rfl

/-- Every geodesic of length `2` in a nonempty complete bipartite graph is maximal. -/
theorem isMaximalGeodesic_completeBipartiteGraph_of_length_eq_two {α β : Type*}
    [Nonempty α] [Nonempty β] {u v : α ⊕ β}
    {p : (completeBipartiteGraph α β).Walk u v} (hp : p.IsGeodesic) (hlen : p.length = 2) :
    p.IsMaximalGeodesic := by
  refine (Walk.isMaximalGeodesic_def p).mpr ⟨hp, fun x y q hq _ ↦ ?_⟩
  rw [Walk.isGeodesic_iff.mp hq, hlen]
  rcases x with a | b <;> rcases y with a' | b'
  · by_cases ha : a = a' <;> [subst ha; rw [dist_completeBipartiteGraph_inl_inl_of_ne ha]] ; simp
  · rw [dist_completeBipartiteGraph_inl_inr]; decide
  · rw [dist_completeBipartiteGraph_inr_inl]; decide
  · by_cases hb : b = b' <;> [subst hb; rw [dist_completeBipartiteGraph_inr_inr_of_ne hb]] ; simp

/-- Length-`2` walk `.inl a₁ → .inr b → .inl a₂` in `completeBipartiteGraph α β`. -/
def bipLRLWalk {α β : Type*} (a₁ a₂ : α) (b : β) :
    Σ u v : α ⊕ β, (completeBipartiteGraph α β).Walk u v :=
  ⟨.inl a₁, .inl a₂, Walk.cons (v := .inr b) (by simp) (Walk.cons (v := .inl a₂) (by simp) .nil)⟩

/-- Length-`2` walk `.inr b₁ → .inl a → .inr b₂` in `completeBipartiteGraph α β`. -/
def bipRLRWalk {α β : Type*} (b₁ b₂ : β) (a : α) :
    Σ u v : α ⊕ β, (completeBipartiteGraph α β).Walk u v :=
  ⟨.inr b₁, .inr b₂, Walk.cons (v := .inl a) (by simp) (Walk.cons (v := .inr b₂) (by simp) .nil)⟩

/-- Definitional expansion of `bipLRLWalk`. -/
theorem bipLRLWalk_def {α β : Type*} (a₁ a₂ : α) (b : β) :
    bipLRLWalk a₁ a₂ b = ⟨.inl a₁, .inl a₂,
      Walk.cons (v := .inr b) (by simp) (Walk.cons (v := .inl a₂) (by simp) .nil)⟩ := by rfl

/-- Definitional expansion of `bipRLRWalk`. -/
theorem bipRLRWalk_def {α β : Type*} (b₁ b₂ : β) (a : α) :
    bipRLRWalk b₁ b₂ a = ⟨.inr b₁, .inr b₂,
      Walk.cons (v := .inl a) (by simp) (Walk.cons (v := .inr b₂) (by simp) .nil)⟩ := by rfl

/-- `bipLRLWalk a₁ a₂ b` is maximal whenever `a₁ ≠ a₂`. -/
theorem bipLRLWalk_isMaximalGeodesic {α β : Type*} [Nonempty α] [Nonempty β]
    {a₁ a₂ : α} (h : a₁ ≠ a₂) (b : β) : (bipLRLWalk a₁ a₂ b).2.2.IsMaximalGeodesic := by
  refine isMaximalGeodesic_completeBipartiteGraph_of_length_eq_two ?_ rfl
  rw [Walk.isGeodesic_iff]; dsimp [bipLRLWalk]; rw [dist_completeBipartiteGraph_inl_inl_of_ne h]

/-- `bipRLRWalk b₁ b₂ a` is maximal whenever `b₁ ≠ b₂`. -/
theorem bipRLRWalk_isMaximalGeodesic {α β : Type*} [Nonempty α] [Nonempty β]
    {b₁ b₂ : β} (h : b₁ ≠ b₂) (a : α) : (bipRLRWalk b₁ b₂ a).2.2.IsMaximalGeodesic := by
  refine isMaximalGeodesic_completeBipartiteGraph_of_length_eq_two ?_ rfl
  rw [Walk.isGeodesic_iff]; dsimp [bipRLRWalk]; rw [dist_completeBipartiteGraph_inr_inr_of_ne h]

/-- Canonical opposite-boundary midpoint selector for boundary walks. -/
noncomputable def mixedWalkMid {r : ℕ}
    (p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :
    Fin (r + 1) × (Fin r → Bool) := by
  classical
  exact if p.1 ∈ levelZeroSet r then
    if h : ∃ w ∈ p.2.2.support, w ∈ levelLastSet r then Classical.choose h else p.1
  else
    if h : ∃ u ∈ p.2.2.support, u ∈ levelZeroSet r then Classical.choose h else p.1

private lemma mixedWalkMid_of_uMixed {r : ℕ} (hr : 1 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ mUUMixed r hr) : mixedWalkMid p ∈ levelLastSet r ∧
      mixedWalkMid p ∈ p.2.2.support ∧
      ∀ w ∈ levelLastSet r, w ∈ p.2.2.support → w = mixedWalkMid p := by
  have hmem := (mem_mUUMixed_iff.mp hp).2
  have hu0 : p.1 ∈ levelZeroSet r := hmem.elim
    (fun h ↦ mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h.1).1)
    (fun h ↦ mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h.1).1)
  have hc : levelZeroColor hr p.1.2 ≠ levelZeroColor hr p.2.1.2 := by
    rcases hmem with ⟨a, b⟩ | ⟨a, b⟩
    · rw [(mem_uBlueSet_iff.mp a).2, (mem_uRedSet_iff.mp b).2]; decide
    · rw [(mem_uRedSet_iff.mp a).2, (mem_uBlueSet_iff.mp b).2]; decide
  obtain ⟨w₀, hw₀s, hw₀r⟩ :=
    exists_level_last_of_bit_last_ne hr ((levelZeroColor_ne_iff hr).mp hc) p.2.2
  have hex : ∃ w ∈ p.2.2.support, w ∈ levelLastSet r :=
    ⟨w₀, hw₀s, mem_levelLastSet_iff.mpr (Fin.ext (by simpa [Fin.val_last] using hw₀r))⟩
  have hm : mixedWalkMid p = Classical.choose hex := by
    dsimp only [mixedWalkMid]; rw [ite_eq_left hu0, dite_eq_left hex]
  have hwl : mixedWalkMid p ∈ levelLastSet r := hm ▸ (Classical.choose_spec hex).2
  refine ⟨hwl, hm ▸ (Classical.choose_spec hex).1, fun w hw' hws ↦ not_ne_iff.mp fun hne ↦ ?_⟩
  have hp' := set_pair_eq_endpoints_of_mem_support_level_last hr
    (mem_mUUMixed_iff.mp hp).1.isGeodesic hws (hm ▸ (Classical.choose_spec hex).1) hne
    (by simpa [Fin.val_last] using congrArg Fin.val (mem_levelLastSet_iff.mp hw'))
    (by simpa [Fin.val_last] using congrArg Fin.val (mem_levelLastSet_iff.mp hwl))
  rcases (hp' ▸ Set.mem_insert p.1 {p.2.1} : p.1 ∈ ({w, mixedWalkMid p} : Set _)) with h | h <;>
    exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr) hu0
      (h ▸ by first | exact hw' | exact hwl)

private lemma mixedWalkMid_of_wMixed {r : ℕ} (hr : 1 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ mWWMixed r hr) : mixedWalkMid p ∈ levelZeroSet r ∧
      mixedWalkMid p ∈ p.2.2.support ∧
      ∀ u ∈ levelZeroSet r, u ∈ p.2.2.support → u = mixedWalkMid p := by
  have hmem := (mem_mWWMixed_iff.mp hp).2
  have hw1r : p.1 ∈ levelLastSet r := hmem.elim
    (fun h ↦ mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h.1).1)
    (fun h ↦ mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h.1).1)
  have hn : p.1 ∉ levelZeroSet r := fun h0 ↦
    Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr) h0 hw1r
  have hc : levelLastColor hr p.1.2 ≠ levelLastColor hr p.2.1.2 := by
    rcases hmem with ⟨a, b⟩ | ⟨a, b⟩
    · rw [(mem_wBlueSet_iff.mp a).2, (mem_wRedSet_iff.mp b).2]; decide
    · rw [(mem_wRedSet_iff.mp a).2, (mem_wBlueSet_iff.mp b).2]; decide
  obtain ⟨u₀, hu₀s, hu₀0⟩ :=
    exists_level_zero_of_bit_zero_ne hr ((levelLastColor_ne_iff hr).mp hc) p.2.2
  have hex : ∃ u ∈ p.2.2.support, u ∈ levelZeroSet r :=
    ⟨u₀, hu₀s, mem_levelZeroSet_iff.mpr (Fin.ext (by simpa [Fin.val_zero] using hu₀0))⟩
  have hm : mixedWalkMid p = Classical.choose hex := by
    dsimp only [mixedWalkMid]; rw [ite_eq_right hn, dite_eq_left hex]
  refine ⟨hm ▸ (Classical.choose_spec hex).2, hm ▸ (Classical.choose_spec hex).1,
    fun u hu' hus ↦ not_ne_iff.mp fun hne ↦ ?_⟩
  have hp' := set_pair_eq_endpoints_of_mem_support_level_zero hr
    (mem_mWWMixed_iff.mp hp).1.isGeodesic hus (hm ▸ (Classical.choose_spec hex).1) hne
    (congrArg Fin.val (mem_levelZeroSet_iff.mp hu'))
    (congrArg Fin.val (mem_levelZeroSet_iff.mp (hm ▸ (Classical.choose_spec hex).2)))
  rcases (hp' ▸ Set.mem_insert p.1 {p.2.1} : p.1 ∈ ({u, mixedWalkMid p} : Set _)) with h | h <;>
    exact Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr)
      (h ▸ by first | exact hu' | exact hm ▸ (Classical.choose_spec hex).2) hw1r

/-- The 1-1 mapping `f : M'_{U,W}(BF(r)) → M(G'')` sending same-color geodesics through `y_0` or
`x_0` and opposite-color geodesics through their unique opposite-boundary midpoint image. -/
noncomputable def reducedBoundaryToGDoublePrime (r : ℕ) (hr : 1 ≤ r)
    (p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :
    Σ x y : Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r)), (gDoublePrime r).Walk x y := by
  classical
  let k₁ : Fin (2 ^ r) := (butterflyFinEquiv r).symm p.1.2
  let k₂ : Fin (2 ^ r) := (butterflyFinEquiv r).symm p.2.1.2
  exact if p.1 ∈ levelZeroSet r then
    if levelZeroColor hr p.1.2 = levelZeroColor hr p.2.1.2 then bipLRLWalk (some k₁) (some k₂) none
    else bipLRLWalk (some k₁) (some k₂) (some ((butterflyFinEquiv r).symm (mixedWalkMid p).2))
  else
    if levelLastColor hr p.1.2 = levelLastColor hr p.2.1.2 then bipRLRWalk (some k₁) (some k₂) none
    else bipRLRWalk (some k₁) (some k₂) (some ((butterflyFinEquiv r).symm (mixedWalkMid p).2))

private lemma reducedBoundaryToGDoublePrime_mem_maximal {r : ℕ} (hr : 1 ≤ r)
    {p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v}
    (hp : p ∈ reducedBoundaryGeodesics r hr) :
    reducedBoundaryToGDoublePrime r hr p ∈ (gDoublePrime r).maximalGeodesicWalks ∧
      (reducedBoundaryToGDoublePrime r hr p).2.2.IsGeodesic := by
  have hp_bnd := mem_boundaryMaximalGeodesics_iff.mp
    (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr hp)
  have hne_p : p.1 ≠ p.2.1 := by
    simp only [mem_reducedBoundaryGeodesics_iff, mem_mUUMixed_iff, mem_mWWMixed_iff] at hp
    rcases hp with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ | hm | hm
    · exact h
    · exact h
    · exact h
    · exact h
    · rcases hm.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact fun e ↦ Set.disjoint_left.mp
        (disjoint_uBlueSet_uRedSet r hr) (by first | exact a | exact b)
        (by first | exact e ▸ b | exact e ▸ a)
    · rcases hm.2 with ⟨a, b⟩ | ⟨a, b⟩ <;> exact fun e ↦ Set.disjoint_left.mp
        (disjoint_wBlueSet_wRedSet r hr) (by first | exact a | exact b)
        (by first | exact e ▸ b | exact e ▸ a)
  have hne : (some ((butterflyFinEquiv r).symm p.1.2) : Option (Fin (2 ^ r))) ≠
      some ((butterflyFinEquiv r).symm p.2.1.2) := fun h ↦ by
    have hs := (butterflyFinEquiv r).symm.injective (Option.some.inj h)
    rcases hp_bnd.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne_p (Prod.ext ((mem_levelZeroSet_iff.mp h1).trans (mem_levelZeroSet_iff.mp h2).symm)
        hs)
    · exact hne_p (Prod.ext ((mem_levelLastSet_iff.mp h1).trans (mem_levelLastSet_iff.mp h2).symm)
        hs)
  dsimp only [reducedBoundaryToGDoublePrime]; rcases hp_bnd.2 with ⟨h10, _⟩ | ⟨h1r, _⟩
  · rw [ite_eq_left h10]; by_cases hc : levelZeroColor hr p.1.2 = levelZeroColor hr p.2.1.2 <;>
      [rw [ite_eq_left hc]; rw [ite_eq_right hc]] <;>
      [have hm := bipLRLWalk_isMaximalGeodesic (β := Option (Fin (2 ^ r))) hne none;
       have hm := bipLRLWalk_isMaximalGeodesic (β := Option (Fin (2 ^ r))) hne
        (some ((butterflyFinEquiv r).symm (mixedWalkMid p).2))] <;> exact ⟨hm, hm.isGeodesic⟩
  · have hn : p.1 ∉ levelZeroSet r := fun h0 ↦
      Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr) h0 h1r
    rw [ite_eq_right hn]; by_cases hc : levelLastColor hr p.1.2 = levelLastColor hr p.2.1.2 <;>
      [rw [ite_eq_left hc]; rw [ite_eq_right hc]] <;>
      [have hm := bipRLRWalk_isMaximalGeodesic (α := Option (Fin (2 ^ r))) hne none;
       have hm := bipRLRWalk_isMaximalGeodesic (α := Option (Fin (2 ^ r))) hne
        (some ((butterflyFinEquiv r).symm (mixedWalkMid p).2))] <;> exact ⟨hm, hm.isGeodesic⟩

private lemma reducedBoundaryToGDoublePrime_fst_snd {r : ℕ} (hr : 1 ≤ r)
    (p : Σ u v : Fin (r + 1) × (Fin r → Bool), (butterflyGraph r).Walk u v) :
    (p.1 ∈ levelZeroSet r →
      (reducedBoundaryToGDoublePrime r hr p).1 = .inl (some ((butterflyFinEquiv r).symm p.1.2)) ∧
      (reducedBoundaryToGDoublePrime r hr p).2.1 =
        .inl (some ((butterflyFinEquiv r).symm p.2.1.2))) ∧
    (p.1 ∈ levelLastSet r →
      (reducedBoundaryToGDoublePrime r hr p).1 = .inr (some ((butterflyFinEquiv r).symm p.1.2)) ∧
      (reducedBoundaryToGDoublePrime r hr p).2.1 =
        .inr (some ((butterflyFinEquiv r).symm p.2.1.2))) := by
  dsimp only [reducedBoundaryToGDoublePrime]; refine ⟨fun hp0 ↦ ?_, fun hpr ↦ ?_⟩
  · rw [ite_eq_left hp0]; by_cases hc : levelZeroColor hr p.1.2 = levelZeroColor hr p.2.1.2 <;>
      [rw [ite_eq_left hc]; rw [ite_eq_right hc]] <;> exact ⟨rfl, rfl⟩
  · have hn : p.1 ∉ levelZeroSet r := fun h0 ↦
      Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr) h0 hpr
    rw [ite_eq_right hn]; by_cases hc : levelLastColor hr p.1.2 = levelLastColor hr p.2.1.2 <;>
      [rw [ite_eq_left hc]; rw [ite_eq_right hc]] <;> exact ⟨rfl, rfl⟩

/-- `reducedBoundaryToGDoublePrime r hr` is injective on `reducedBoundaryGeodesics r hr`. -/
theorem injOn_reducedBoundaryToGDoublePrime (r : ℕ) (hr : 1 ≤ r) :
    Set.InjOn (reducedBoundaryToGDoublePrime r hr) (reducedBoundaryGeodesics r hr) := by
  intro p hp q hq heq
  have hp_bnd := mem_boundaryMaximalGeodesics_iff.mp
    (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr hp)
  have hq_bnd := mem_boundaryMaximalGeodesics_iff.mp
    (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr hq)
  have h1 := congrArg Sigma.fst heq
  have h2 := congrArg (fun z : Σ x y : Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r)),
    (gDoublePrime r).Walk x y ↦ z.2.1) heq
  have hsame : p.1 = q.1 ∧ p.2.1 = q.2.1 := by
    rcases hp_bnd.2 with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rcases hq_bnd.2 with ⟨q1, q2⟩ | ⟨q1, q2⟩
    · have fp := (reducedBoundaryToGDoublePrime_fst_snd hr p).1 p1
      have fq := (reducedBoundaryToGDoublePrime_fst_snd hr q).1 q1
      rw [fp.1, fq.1] at h1; rw [fp.2, fq.2] at h2
      exact ⟨Prod.ext ((mem_levelZeroSet_iff.mp p1).trans (mem_levelZeroSet_iff.mp q1).symm)
          ((butterflyFinEquiv r).symm.injective (Option.some.inj (Sum.inl.inj h1))),
        Prod.ext ((mem_levelZeroSet_iff.mp p2).trans (mem_levelZeroSet_iff.mp q2).symm)
          ((butterflyFinEquiv r).symm.injective (Option.some.inj (Sum.inl.inj h2)))⟩
    · rw [(reducedBoundaryToGDoublePrime_fst_snd hr p).1 p1 |>.1,
        (reducedBoundaryToGDoublePrime_fst_snd hr q).2 q1 |>.1] at h1; cases h1
    · rw [(reducedBoundaryToGDoublePrime_fst_snd hr p).2 p1 |>.1,
        (reducedBoundaryToGDoublePrime_fst_snd hr q).1 q1 |>.1] at h1; cases h1
    · have fp := (reducedBoundaryToGDoublePrime_fst_snd hr p).2 p1
      have fq := (reducedBoundaryToGDoublePrime_fst_snd hr q).2 q1
      rw [fp.1, fq.1] at h1; rw [fp.2, fq.2] at h2
      exact ⟨Prod.ext ((mem_levelLastSet_iff.mp p1).trans (mem_levelLastSet_iff.mp q1).symm)
          ((butterflyFinEquiv r).symm.injective (Option.some.inj (Sum.inr.inj h1))),
        Prod.ext ((mem_levelLastSet_iff.mp p2).trans (mem_levelLastSet_iff.mp q2).symm)
          ((butterflyFinEquiv r).symm.injective (Option.some.inj (Sum.inr.inj h2)))⟩
  rcases p with ⟨u, v, pw⟩; rcases q with ⟨u', v', qw⟩
  dsimp only at hsame heq hp_bnd hq_bnd; obtain ⟨rfl, rfl⟩ := hsame
  have hv1 := congrArg (fun z : Σ x y : Option (Fin (2 ^ r)) ⊕ Option (Fin (2 ^ r)),
    (gDoublePrime r).Walk x y ↦ z.2.2.getVert 1) heq
  have mk_eq : ∀ {w₁ w₂ : (butterflyGraph r).Walk u v}, w₁ = w₂ →
      (⟨u, v, w₁⟩ : Σ a b, (butterflyGraph r).Walk a b) = ⟨u, v, w₂⟩ := fun h ↦ h ▸ rfl
  have hq' := hq
  simp only [mem_reducedBoundaryGeodesics_iff] at hp hq
  rcases hp with ⟨h1, h2, hne, e⟩ | ⟨h1, h2, hne, e⟩ | ⟨h1, h2, hne, e⟩ | ⟨h1, h2, hne, e⟩ |
      hpm | hpm
  · exact mk_eq ((existsUnique_reducedBoundaryGeodesics_same_color hr hne
      (Or.inl ⟨h1, h2⟩)).unique (mem_reducedBoundaryGeodesics_iff.mpr (Or.inl ⟨h1, h2, hne, e⟩))
      hq')
  · exact mk_eq ((existsUnique_reducedBoundaryGeodesics_same_color hr hne
      (Or.inr (Or.inl ⟨h1, h2⟩))).unique
      (mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inl ⟨h1, h2, hne, e⟩))) hq')
  · exact mk_eq ((existsUnique_reducedBoundaryGeodesics_same_color hr hne
      (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))).unique
      (mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hne, e⟩)))) hq')
  · exact mk_eq ((existsUnique_reducedBoundaryGeodesics_same_color hr hne
      (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))).unique
      (mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, hne, e⟩)))))
      hq')
  · have hmem := (mem_mUUMixed_iff.mp hpm).2
    have hu0 : u ∈ levelZeroSet r := hmem.elim
      (fun h ↦ mem_levelZeroSet_iff.mpr (mem_uBlueSet_iff.mp h.1).1)
      (fun h ↦ mem_levelZeroSet_iff.mpr (mem_uRedSet_iff.mp h.1).1)
    have hc : levelZeroColor hr u.2 ≠ levelZeroColor hr v.2 := by
      rcases hmem with ⟨a, b⟩ | ⟨a, b⟩
      · rw [(mem_uBlueSet_iff.mp a).2, (mem_uRedSet_iff.mp b).2]; decide
      · rw [(mem_uRedSet_iff.mp a).2, (mem_uBlueSet_iff.mp b).2]; decide
    have hm1 := mixedWalkMid_of_uMixed hr hpm
    have hm2 := mixedWalkMid_of_uMixed hr (p := ⟨u, v, qw⟩) (mem_mUUMixed_iff.mpr ⟨hq_bnd.1, hmem⟩)
    dsimp only [reducedBoundaryToGDoublePrime] at hv1
    rw [ite_eq_left hu0, ite_eq_left hu0, ite_eq_right hc, ite_eq_right hc] at hv1
    have hm_eq := Prod.ext ((mem_levelLastSet_iff.mp hm1.1).trans
        (mem_levelLastSet_iff.mp hm2.1).symm)
      ((butterflyFinEquiv r).symm.injective (Option.some.inj (Sum.inr.inj hv1)))
    rw [(existsUnique_reducedBoundaryGeodesics_uMixed hr hmem hm1.1).unique
      ⟨mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hpm))))),
        hm1.2.1⟩ ⟨hq', hm_eq ▸ hm2.2.1⟩]
  · have hmem := (mem_mWWMixed_iff.mp hpm).2
    have hw1r : u ∈ levelLastSet r := hmem.elim
      (fun h ↦ mem_levelLastSet_iff.mpr (mem_wBlueSet_iff.mp h.1).1)
      (fun h ↦ mem_levelLastSet_iff.mpr (mem_wRedSet_iff.mp h.1).1)
    have hn : u ∉ levelZeroSet r := fun h0 ↦
      Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr) h0 hw1r
    have hc : levelLastColor hr u.2 ≠ levelLastColor hr v.2 := by
      rcases hmem with ⟨a, b⟩ | ⟨a, b⟩
      · rw [(mem_wBlueSet_iff.mp a).2, (mem_wRedSet_iff.mp b).2]; decide
      · rw [(mem_wRedSet_iff.mp a).2, (mem_wBlueSet_iff.mp b).2]; decide
    have hm1 := mixedWalkMid_of_wMixed hr hpm
    have hm2 := mixedWalkMid_of_wMixed hr (p := ⟨u, v, qw⟩) (mem_mWWMixed_iff.mpr ⟨hq_bnd.1, hmem⟩)
    dsimp only [reducedBoundaryToGDoublePrime] at hv1
    rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hc, ite_eq_right hc] at hv1
    have hm_eq := Prod.ext ((mem_levelZeroSet_iff.mp hm1.1).trans
        (mem_levelZeroSet_iff.mp hm2.1).symm)
      ((butterflyFinEquiv r).symm.injective (Option.some.inj (Sum.inl.inj hv1)))
    rw [(existsUnique_reducedBoundaryGeodesics_wMixed hr hmem hm1.1).unique
      ⟨mem_reducedBoundaryGeodesics_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hpm))))),
        hm1.2.1⟩ ⟨hq', hm_eq ▸ hm2.2.1⟩]

/-- Cover transfer from `reducedBoundaryGeodesics r hr` to `(gDoublePrime r).maximalGeodesicWalks`
on `gDoublePrimeX r ∪ gDoublePrimeY r`. -/
theorem geodesicCoverNumOn_gDoublePrime_le_reducedBoundary (r : ℕ) (hr : 1 ≤ r) :
    (gDoublePrime r).geodesicCoverNumOn (gDoublePrime r).maximalGeodesicWalks
        (gDoublePrimeX r ∪ gDoublePrimeY r) ≤
      (butterflyGraph r).geodesicCoverNumOn (reducedBoundaryGeodesics r hr)
        (levelZeroSet r ∪ levelLastSet r) := by
  have hne : (butterflyGraph r).eGeodesicCoverNumOn (reducedBoundaryGeodesics r hr)
      (levelZeroSet r ∪ levelLastSet r) ≠ ⊤ := ne_top_of_le_ne_top (by
    rw [← eGeodesicCoverNum_eq_on_maximalGeodesicWalks]
    exact (butterflyGraph r).eGeodesicCoverNum_ne_top_of_finite)
    ((eGeodesicCoverNumOn_reducedBoundary_le_maximal r hr).trans
      (eGeodesicCoverNumOn_mono_target (Set.subset_univ _)))
  refine geodesicCoverNumOn_le_of_map (reducedBoundaryToGDoublePrime r hr)
    (fun p hp _ ↦ reducedBoundaryToGDoublePrime_mem_maximal hr hp) (fun v hv ↦ ?_) hne
  have hkey : ∀ {k : Fin (2 ^ r)} {x : Fin (r + 1) × (Fin r → Bool)},
      normalU r k = x → (butterflyFinEquiv r).symm x.2 = k := fun h ↦ by
    rw [← h, normalU_snd, (butterflyFinEquiv r).symm_apply_apply]
  have hkeyW : ∀ {k : Fin (2 ^ r)} {x : Fin (r + 1) × (Fin r → Bool)},
      normalW r k = x → (butterflyFinEquiv r).symm x.2 = k := fun h ↦ by
    rw [← h, normalW_snd, (butterflyFinEquiv r).symm_apply_apply]
  rcases hv with hvX | hvY
  · obtain ⟨k, rfl⟩ := mem_gDoublePrimeX_iff.mp hvX
    refine ⟨normalU r k, Or.inl (normalU_mem_levelZeroSet r k), fun p hp _ hup ↦ ?_⟩
    have hb := mem_boundaryMaximalGeodesics_iff.mp
      (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr hp)
    rcases hb.2 with ⟨h10, h20⟩ | ⟨h1r, h2r⟩
    · have fp := (reducedBoundaryToGDoublePrime_fst_snd hr p).1 h10
      rcases mem_endpoints_of_mem_support_levelZeroSet hr hb.1.isGeodesic h10
          (normalU_mem_levelZeroSet r k) hup with h | h
      · rw [← hkey h, ← fp.1]; exact Walk.start_mem_support _
      · rw [← hkey h, ← fp.2]; exact Walk.end_mem_support _
    · have hn : p.1 ∉ levelZeroSet r := fun h0 ↦
        Set.disjoint_left.mp (disjoint_levelZeroSet_levelLastSet r hr) h0 h1r
      by_cases hc : levelLastColor hr p.1.2 = levelLastColor hr p.2.1.2
      · exfalso; exact Set.disjoint_left.mp
          (disjoint_support_levelZeroSet_of_same_levelLastColor hr h1r h2r hc hb.1.isGeodesic)
          hup (normalU_mem_levelZeroSet r k)
      · have hpm : p ∈ mWWMixed r hr := by
          refine mem_mWWMixed_iff.mpr ⟨hb.1, ?_⟩
          cases c1 : levelLastColor hr p.1.2 <;> cases c2 : levelLastColor hr p.2.1.2
          · exact False.elim (hc (c1.trans c2.symm))
          · exact Or.inr ⟨mem_wRedSet_iff.mpr ⟨mem_levelLastSet_iff.mp h1r, c1⟩,
              mem_wBlueSet_iff.mpr ⟨mem_levelLastSet_iff.mp h2r, c2⟩⟩
          · exact Or.inl ⟨mem_wBlueSet_iff.mpr ⟨mem_levelLastSet_iff.mp h1r, c1⟩,
              mem_wRedSet_iff.mpr ⟨mem_levelLastSet_iff.mp h2r, c2⟩⟩
          · exact False.elim (hc (c1.trans c2.symm))
        have hk : (butterflyFinEquiv r).symm (mixedWalkMid p).2 = k :=
          hkey ((mixedWalkMid_of_wMixed hr hpm).2.2 (normalU r k)
            (normalU_mem_levelZeroSet r k) hup)
        dsimp only [reducedBoundaryToGDoublePrime]
        rw [ite_eq_right hn, ite_eq_right hc, hk]; simp [bipRLRWalk]
  · obtain ⟨k, rfl⟩ := mem_gDoublePrimeY_iff.mp hvY
    refine ⟨normalW r k, Or.inr (normalW_mem_levelLastSet r k), fun p hp _ hwp ↦ ?_⟩
    have hb := mem_boundaryMaximalGeodesics_iff.mp
      (reducedBoundaryGeodesics_subset_boundaryMaximalGeodesics r hr hp)
    rcases hb.2 with ⟨h10, h20⟩ | ⟨h1r, h2r⟩
    · by_cases hc : levelZeroColor hr p.1.2 = levelZeroColor hr p.2.1.2
      · exfalso; exact Set.disjoint_left.mp
          (disjoint_support_levelLastSet_of_same_levelZeroColor hr h10 h20 hc hb.1.isGeodesic)
          hwp (normalW_mem_levelLastSet r k)
      · have hpm : p ∈ mUUMixed r hr := by
          refine mem_mUUMixed_iff.mpr ⟨hb.1, ?_⟩
          cases c1 : levelZeroColor hr p.1.2 <;> cases c2 : levelZeroColor hr p.2.1.2
          · exact False.elim (hc (c1.trans c2.symm))
          · exact Or.inr ⟨mem_uRedSet_iff.mpr ⟨mem_levelZeroSet_iff.mp h10, c1⟩,
              mem_uBlueSet_iff.mpr ⟨mem_levelZeroSet_iff.mp h20, c2⟩⟩
          · exact Or.inl ⟨mem_uBlueSet_iff.mpr ⟨mem_levelZeroSet_iff.mp h10, c1⟩,
              mem_uRedSet_iff.mpr ⟨mem_levelZeroSet_iff.mp h20, c2⟩⟩
          · exact False.elim (hc (c1.trans c2.symm))
        have hk : (butterflyFinEquiv r).symm (mixedWalkMid p).2 = k :=
          hkeyW ((mixedWalkMid_of_uMixed hr hpm).2.2 (normalW r k)
            (normalW_mem_levelLastSet r k) hwp)
        dsimp only [reducedBoundaryToGDoublePrime]
        rw [ite_eq_left h10, ite_eq_right hc, hk]; simp [bipLRLWalk]
    · have fp := (reducedBoundaryToGDoublePrime_fst_snd hr p).2 h1r
      rcases mem_endpoints_of_mem_support_levelLastSet hr hb.1.isGeodesic h1r
          (normalW_mem_levelLastSet r k) hwp with h | h
      · rw [← hkeyW h, ← fp.1]; exact Walk.start_mem_support _
      · rw [← hkeyW h, ← fp.2]; exact Walk.end_mem_support _

end BipartiteTransfer

end Papers.arxiv_2210_12675
