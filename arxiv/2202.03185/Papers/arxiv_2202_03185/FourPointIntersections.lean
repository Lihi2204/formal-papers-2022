module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03185.PlanarL1TwoPointExclusion

/-!
# Four-Point Two-Intersection Bound for Planar $\ell_1$ Hypersurfaces

Formalization of Proposition 6 (, Section 4.2 lines 929–933)
and its complete proof in Appendix A.5 (, lines 2211–2379) of
`arXiv:2202.03185v2` under standard Lean axioms, building on the unconditional Type 1 reduction
in `PlanarL1TwoPointExclusion`:
* Pair-partition intersection family `fourPtPartitionInter`.
* At most one pair-partition of four points in `PlaneL1` yields two-point bisector intersection
  (`bisector_inter_two_points_at_most_one_four_pts`, `card_filter_two_inter_partitions_le_one`,
  `card_filter_ncard_ge_two_partitions_le_one`, `boundaryHypersurface_inter_two_points_at_most_one`,
  and `not_two_inter_distinct_pair_partitions`).

## Main declarations

- `Papers.arxiv_2202_03185.fourPtPartitionInter`,
  `Papers.arxiv_2202_03185.fourPtPartitionInter_def`,
  `Papers.arxiv_2202_03185.fourPtPartitionInter_zero`,
  `Papers.arxiv_2202_03185.fourPtPartitionInter_one`,
  `Papers.arxiv_2202_03185.fourPtPartitionInter_two`.
- `Papers.arxiv_2202_03185.bisector_inter_two_points_at_most_one_four_pts`,
  `Papers.arxiv_2202_03185.card_filter_two_inter_partitions_le_one`,
  `Papers.arxiv_2202_03185.card_filter_ncard_ge_two_partitions_le_one`,
  `Papers.arxiv_2202_03185.boundaryHypersurface_inter_two_points_at_most_one`,
  `Papers.arxiv_2202_03185.not_two_inter_distinct_pair_partitions`.

## Source correspondence

- `main.tex` (lines 929–933 and 2211–2379,
  , ):
  `fourPtPartitionInter`, `bisector_inter_two_points_at_most_one_four_pts`,
  `card_filter_two_inter_partitions_le_one`, `card_filter_ncard_ge_two_partitions_le_one`,
  `boundaryHypersurface_inter_two_points_at_most_one`, `not_two_inter_distinct_pair_partitions`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Clamping Geometry, Bump Lemmas, and Linear Isometry Symmetries -/

private def clampVal (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampVal_mono (a b : ℝ) : Monotone (clampVal a b) :=
  fun _ _ h ↦ max_le_max_left a (min_le_min_left b h)

private lemma clampVal_eq_left {a b t : ℝ} (hb : a ≤ b) (ht : t ≤ a) : clampVal a b t = a := by
  simp only [clampVal, min_eq_right (ht.trans hb), max_eq_left ht]

private lemma clampVal_eq_self {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : clampVal a b t = t := by
  simp only [clampVal, min_eq_right hb, max_eq_right ha]

private lemma clampVal_eq_right {a b t : ℝ} (ha : a ≤ b) (ht : b ≤ t) : clampVal a b t = b := by
  simp only [clampVal, min_eq_left ht, max_eq_right ha]

private lemma abs_sub_abs_eq_clampVal' {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (|y - b| - |y - a|) / 2 = (a + b) / 2 - clampVal a b y := by
  rcases le_total y a with hya | hay
  · rw [clampVal_eq_left hab hya, abs_of_nonpos (sub_nonpos.mpr (hya.trans hab)),
      abs_of_nonpos (sub_nonpos.mpr hya)]; ring
  · rcases le_total y b with hyb | hby
    · rw [clampVal_eq_self hay hyb, abs_of_nonpos (sub_nonpos.mpr hyb),
        abs_of_nonneg (sub_nonneg.mpr hay)]; ring
    · rw [clampVal_eq_right hab hby, abs_of_nonneg (sub_nonneg.mpr hby),
        abs_of_nonneg (sub_nonneg.mpr (hab.trans hby))]; ring

private lemma clampVal_diff_antitone_of_subset {a₁ b₁ a₂ b₂ : ℝ}
    (ha : a₁ ≤ a₂) (h2 : a₂ ≤ b₂) (hb : b₂ ≤ b₁) :
    Antitone (fun t ↦ clampVal a₂ b₂ t - clampVal a₁ b₁ t) := by
  have h1 : a₁ ≤ b₁ := ha.trans (h2.trans hb)
  have hseg : ∀ u v : ℝ, u ≤ v → (v ≤ a₂ ∨ (a₂ ≤ u ∧ v ≤ b₂) ∨ b₂ ≤ u) →
      clampVal a₂ b₂ v - clampVal a₂ b₂ u ≤ clampVal a₁ b₁ v - clampVal a₁ b₁ u := by
    rintro u v huv (hva | ⟨hau, hvb⟩ | hbu)
    · rw [clampVal_eq_left h2 (huv.trans hva), clampVal_eq_left h2 hva, sub_self]
      exact sub_nonneg.mpr (clampVal_mono a₁ b₁ huv)
    · rw [clampVal_eq_self hau (huv.trans hvb), clampVal_eq_self (hau.trans huv) hvb,
        clampVal_eq_self (ha.trans hau) ((huv.trans hvb).trans hb),
        clampVal_eq_self (ha.trans (hau.trans huv)) (hvb.trans hb)]
    · rw [clampVal_eq_right h2 hbu, clampVal_eq_right h2 (hbu.trans huv), sub_self]
      exact sub_nonneg.mpr (clampVal_mono a₁ b₁ huv)
  have hstep : ∀ u v : ℝ, u ≤ v →
      clampVal a₂ b₂ v - clampVal a₂ b₂ u ≤ clampVal a₁ b₁ v - clampVal a₁ b₁ u := by
    intro u v huv
    rcases le_total v a₂ with hva | hav
    · exact hseg u v huv (Or.inl hva)
    · rcases le_total a₂ u with hau | hua
      · rcases le_total v b₂ with hvb | hbv
        · exact hseg u v huv (Or.inr (Or.inl ⟨hau, hvb⟩))
        · rcases le_total b₂ u with hbu | hub
          · exact hseg u v huv (Or.inr (Or.inr hbu))
          · linarith [hseg u b₂ hub (Or.inr (Or.inl ⟨hau, le_rfl⟩)),
              hseg b₂ v hbv (Or.inr (Or.inr le_rfl))]
      · rcases le_total v b₂ with hvb | hbv
        · linarith [hseg u a₂ hua (Or.inl le_rfl),
            hseg a₂ v hav (Or.inr (Or.inl ⟨le_rfl, hvb⟩))]
        · linarith [hseg u a₂ hua (Or.inl le_rfl),
            hseg a₂ b₂ h2 (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)),
            hseg b₂ v hbv (Or.inr (Or.inr le_rfl))]
  intro u v huv
  linarith [hstep u v huv]

private lemma subsingleton_zeroSet_of_antitoneOn {f : ℝ → ℝ} {S : Set ℝ}
    (ha : AntitoneOn f S) (hfin : ({t : ℝ | f t = 0} ∩ S).Finite)
    (hS : ∀ x ∈ S, ∀ z ∈ S, x ≤ z → Set.Icc x z ⊆ S) :
    ({t : ℝ | f t = 0} ∩ S).Subsingleton := by
  rintro x ⟨hx0, hxS⟩ y ⟨hy0, hyS⟩
  change f x = 0 at hx0; change f y = 0 at hy0
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · refine absurd ((Set.Icc_infinite hlt).mono fun t ht ↦ ?_) hfin.not_infinite
    have htS := hS x hxS y hyS hlt.le ht
    exact ⟨le_antisymm ((ha hxS htS ht.1).trans_eq hx0) (hy0.symm.trans_le (ha htS hyS ht.2)),
      htS⟩
  · rfl
  · refine absurd ((Set.Icc_infinite hgt).mono fun t ht ↦ ?_) hfin.not_infinite
    have htS := hS y hyS x hxS hgt.le ht
    exact ⟨le_antisymm ((ha hyS htS ht.1).trans_eq hy0) (hx0.symm.trans_le (ha htS hxS ht.2)),
      htS⟩

private lemma subsingleton_zeroSet_of_monotoneOn {f : ℝ → ℝ} {S : Set ℝ}
    (hm : MonotoneOn f S) (hfin : ({t : ℝ | f t = 0} ∩ S).Finite)
    (hS : ∀ x ∈ S, ∀ z ∈ S, x ≤ z → Set.Icc x z ⊆ S) :
    ({t : ℝ | f t = 0} ∩ S).Subsingleton := by
  have ha : AntitoneOn (fun t ↦ -f t) S := fun _ hx _ hy hxy ↦ neg_le_neg (hm hx hy hxy)
  have hfin' : ({t : ℝ | -f t = 0} ∩ S).Finite := by
    simpa only [neg_eq_zero] using hfin
  have hsub := subsingleton_zeroSet_of_antitoneOn ha hfin' hS
  simpa only [neg_eq_zero] using hsub

private lemma clampVal_bump_of_two_zeros_lt {A a₁ b₁ a₂ b₂ z₁ z₂ : ℝ}
    (ha1 : a₁ < b₁) (ha2 : a₂ < b₂) (ha : a₂ < a₁) (hb : b₂ < b₁) (hz : z₁ ≠ z₂)
    (hzero : {t : ℝ | A + (clampVal a₂ b₂ t - clampVal a₁ b₁ t) = 0} = {z₁, z₂}) :
    A + (a₂ - a₁) < 0 ∧ A + (b₂ - b₁) < 0 ∧ 0 < A + (min a₁ b₂ - a₁) := by
  let ψ : ℝ → ℝ := fun t ↦ A + (clampVal a₂ b₂ t - clampVal a₁ b₁ t)
  have hfin : {t : ℝ | ψ t = 0}.Finite := by rw [hzero]; simp
  have hmono : MonotoneOn ψ (Set.Iic (max a₁ b₂)) := by
    intro u hu v hv huv
    change u ≤ max a₁ b₂ at hu; change v ≤ max a₁ b₂ at hv
    rcases le_or_gt b₂ a₁ with hba | hab
    · rw [max_eq_left hba] at hu hv
      rw [show ψ u = A + clampVal a₂ b₂ u - a₁ by
        dsimp [ψ]; rw [clampVal_eq_left ha1.le hu]; ring]
      rw [show ψ v = A + clampVal a₂ b₂ v - a₁ by
        dsimp [ψ]; rw [clampVal_eq_left ha1.le hv]; ring]
      linarith [clampVal_mono a₂ b₂ huv]
    · rw [max_eq_right hab.le] at hu hv
      have hmid : ∀ {t : ℝ}, a₁ ≤ t → t ≤ b₂ → ψ t = A := fun ht1 ht2 ↦ by
        dsimp [ψ]
        rw [clampVal_eq_self (ha.le.trans ht1) ht2, clampVal_eq_self ht1 (ht2.trans hb.le)]
        ring
      rcases le_total v a₁ with hva | hav
      · rw [show ψ u = A + clampVal a₂ b₂ u - a₁ by
          dsimp [ψ]; rw [clampVal_eq_left ha1.le (huv.trans hva)]; ring]
        rw [show ψ v = A + clampVal a₂ b₂ v - a₁ by
          dsimp [ψ]; rw [clampVal_eq_left ha1.le hva]; ring]
        linarith [clampVal_mono a₂ b₂ huv]
      · rcases le_total a₁ u with hau | hua
        · rw [hmid hau (huv.trans hv), hmid (hau.trans huv) hv]
        · rw [hmid hav hv, show ψ u = A + clampVal a₂ b₂ u - a₁ by
            dsimp [ψ]; rw [clampVal_eq_left ha1.le hua]; ring]
          have hc : clampVal a₂ b₂ u ≤ a₁ := by
            simpa only [clampVal_eq_self ha.le hab.le] using clampVal_mono a₂ b₂ hua
          linarith
  have hanti : AntitoneOn ψ (Set.Ici (min a₁ b₂)) := by
    intro u hu v hv huv
    change min a₁ b₂ ≤ u at hu; change min a₁ b₂ ≤ v at hv
    rcases le_or_gt b₂ a₁ with hba | hab
    · rw [min_eq_right hba] at hu hv
      rw [show ψ u = A + b₂ - clampVal a₁ b₁ u by
        dsimp [ψ]; rw [clampVal_eq_right ha2.le hu]; ring]
      rw [show ψ v = A + b₂ - clampVal a₁ b₁ v by
        dsimp [ψ]; rw [clampVal_eq_right ha2.le hv]; ring]
      linarith [clampVal_mono a₁ b₁ huv]
    · rw [min_eq_left hab.le] at hu hv
      have hmid : ∀ {t : ℝ}, a₁ ≤ t → t ≤ b₂ → ψ t = A := fun ht1 ht2 ↦ by
        dsimp [ψ]
        rw [clampVal_eq_self (ha.le.trans ht1) ht2, clampVal_eq_self ht1 (ht2.trans hb.le)]
        ring
      rcases le_total b₂ u with hbu | hub
      · rw [show ψ u = A + b₂ - clampVal a₁ b₁ u by
          dsimp [ψ]; rw [clampVal_eq_right ha2.le hbu]; ring]
        rw [show ψ v = A + b₂ - clampVal a₁ b₁ v by
          dsimp [ψ]; rw [clampVal_eq_right ha2.le (hbu.trans huv)]; ring]
        linarith [clampVal_mono a₁ b₁ huv]
      · rcases le_total v b₂ with hvb | hbv
        · rw [hmid hu (huv.trans hvb), hmid (hu.trans huv) hvb]
        · rw [hmid hu hub, show ψ v = A + b₂ - clampVal a₁ b₁ v by
            dsimp [ψ]; rw [clampVal_eq_right ha2.le hbv]; ring]
          have hc : b₂ ≤ clampVal a₁ b₁ v := by
            simpa only [clampVal_eq_self hab.le hb.le] using clampVal_mono a₁ b₁ hbv
          linarith
  have hL_val : ∀ t ≤ a₂, ψ t = A + (a₂ - a₁) := fun t ht ↦ by
    dsimp [ψ]; rw [clampVal_eq_left ha2.le ht, clampVal_eq_left ha1.le (ht.trans ha.le)]
  have hR_val : ∀ t ≥ b₁, ψ t = A + (b₂ - b₁) := fun t ht ↦ by
    dsimp [ψ]; rw [clampVal_eq_right ha2.le (hb.le.trans ht), clampVal_eq_right ha1.le ht]
  have hM_val : ∀ t ∈ Set.Icc (min a₁ b₂) (max a₁ b₂), ψ t = A + (min a₁ b₂ - a₁) := by
    intro t ht; dsimp [ψ]
    rcases le_total a₁ b₂ with h | h
    · rw [min_eq_left h] at ht ⊢; rw [max_eq_right h] at ht
      rw [clampVal_eq_self (ha.le.trans ht.1) ht.2, clampVal_eq_self ht.1 (ht.2.trans hb.le)]
      ring
    · rw [min_eq_right h] at ht ⊢; rw [max_eq_left h] at ht
      rw [clampVal_eq_right ha2.le ht.1, clampVal_eq_left ha1.le ht.2]
  have hL_ne : A + (a₂ - a₁) ≠ 0 := fun h ↦
    (Set.Iic_infinite a₂).not_finite (hfin.subset fun t ht ↦ (hL_val t ht).trans h)
  have hR_ne : A + (b₂ - b₁) ≠ 0 := fun h ↦
    (Set.Ici_infinite b₁).not_finite (hfin.subset fun t ht ↦ (hR_val t ht).trans h)
  have hL_lt : A + (a₂ - a₁) < 0 := by
    refine lt_of_le_of_ne (not_lt.mp fun hpos ↦ ?_) hL_ne
    have hsub : {t : ℝ | ψ t = 0} = {t : ℝ | ψ t = 0} ∩ Set.Ici (min a₁ b₂) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, iff_self_and]
      intro ht0; change ψ t = 0 at ht0
      by_contra hlt; push Not at hlt
      have hle_max : t ≤ max a₁ b₂ := hlt.le.trans min_le_max
      have ha₂_le : a₂ ≤ max a₁ b₂ := ha.le.trans (le_max_left _ _)
      rcases le_total t a₂ with hta | hat
      · rw [hL_val t hta] at ht0; linarith
      · have hge := hmono (show a₂ ∈ Set.Iic (max a₁ b₂) from ha₂_le) hle_max hat
        rw [hL_val a₂ le_rfl] at hge; linarith
    have hss := subsingleton_zeroSet_of_antitoneOn hanti (hsub ▸ hfin)
      (fun _ hx _ _ _ _ hy ↦ hx.trans hy.1)
    rw [← hsub, hzero] at hss
    exact hz (hss (Or.inl rfl) (Or.inr rfl))
  have hR_lt : A + (b₂ - b₁) < 0 := by
    refine lt_of_le_of_ne (not_lt.mp fun hpos ↦ ?_) hR_ne
    have hsub : {t : ℝ | ψ t = 0} = {t : ℝ | ψ t = 0} ∩ Set.Iic (max a₁ b₂) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iic, iff_self_and]
      intro ht0; change ψ t = 0 at ht0
      by_contra hgt; push Not at hgt
      have hmin_le : min a₁ b₂ ≤ t := min_le_max.trans hgt.le
      have hmin_b1 : min a₁ b₂ ≤ b₁ := (min_le_left _ _).trans ha1.le
      rcases le_total b₁ t with hbt | htb
      · rw [hR_val t hbt] at ht0; linarith
      · have hle := hanti hmin_le (show b₁ ∈ Set.Ici (min a₁ b₂) from hmin_b1) htb
        rw [hR_val b₁ le_rfl] at hle; linarith
    have hss := subsingleton_zeroSet_of_monotoneOn hmono (hsub ▸ hfin)
      (fun _ _ _ hz _ _ hy ↦ hy.2.trans hz)
    rw [← hsub, hzero] at hss
    exact hz (hss (Or.inl rfl) (Or.inr rfl))
  have hM_pos : 0 < A + (min a₁ b₂ - a₁) := by
    have hle_M : ∀ t : ℝ, ψ t ≤ A + (min a₁ b₂ - a₁) := fun t ↦ by
      have hm_eq := hM_val (min a₁ b₂) ⟨le_rfl, min_le_max⟩
      rcases le_total t (min a₁ b₂) with htm | hmt
      · exact (hmono (htm.trans min_le_max) min_le_max htm).trans_eq hm_eq
      · exact (hanti (le_rfl : min a₁ b₂ ∈ Set.Ici (min a₁ b₂)) hmt hmt).trans_eq hm_eq
    by_contra hnot; push Not at hnot
    rcases lt_or_eq_of_le hnot with hneg | hzeroM
    · have hz1 : ψ z₁ = 0 := Set.ext_iff.mp hzero z₁ |>.mpr (Or.inl rfl)
      linarith [hle_M z₁]
    · have hc_sub : Set.Icc (min a₁ b₂) (max a₁ b₂) ⊆ {t : ℝ | ψ t = 0} := fun t ht ↦
        (hM_val t ht).trans hzeroM
      rcases lt_or_eq_of_le (min_le_max (a := a₁) (b := b₂)) with hlt | heq
      · exact (Set.Icc_infinite hlt).not_finite (hfin.subset hc_sub)
      · have ha1b2 : a₁ = b₂ := by
          rcases le_total a₁ b₂ with h | h
          · rwa [min_eq_left h, max_eq_right h] at heq
          · rw [min_eq_right h, max_eq_left h] at heq; exact heq.symm
        have hA0 : A = 0 := by rw [ha1b2, min_self, sub_self, add_zero] at hzeroM; exact hzeroM
        have hsub : {t : ℝ | ψ t = 0} ⊆ {a₁} := fun t ht ↦ by
          change ψ t = 0 at ht
          rcases lt_trichotomy t a₁ with hlt1 | rfl | hgt1
          · exfalso
            have hc1 : clampVal a₁ b₁ t = a₁ := clampVal_eq_left ha1.le hlt1.le
            have hc2 : clampVal a₂ b₂ t < a₁ := by
              rw [clampVal, ← ha1b2]; exact max_lt ha (lt_of_le_of_lt (min_le_right _ _) hlt1)
            dsimp [ψ] at ht; linarith
          · rfl
          · exfalso
            have hc2 : clampVal a₂ b₂ t = a₁ := by
              rw [clampVal_eq_right ha2.le (ha1b2 ▸ hgt1.le), ← ha1b2]
            have hc1 : a₁ < clampVal a₁ b₁ t := by
              rcases le_total t b₁ with htb | hbt
              · rwa [clampVal_eq_self hgt1.le htb]
              · rwa [clampVal_eq_right ha1.le hbt]
            dsimp [ψ] at ht; linarith
        have heq_z : z₁ = z₂ := by
          have hz1 := hsub (Set.ext_iff.mp hzero z₁ |>.mpr (Or.inl rfl))
          have hz2 := hsub (Set.ext_iff.mp hzero z₂ |>.mpr (Or.inr rfl))
          rw [Set.mem_singleton_iff] at hz1 hz2; exact hz1.trans hz2.symm
        exact hz heq_z
  exact ⟨hL_lt, hR_lt, hM_pos⟩

private lemma clampVal_bump_of_two_zeros {A a₁ b₁ a₂ b₂ z₁ z₂ : ℝ}
    (ha1 : a₁ < b₁) (ha2 : a₂ < b₂) (hz : z₁ ≠ z₂)
    (hzero : {t : ℝ | A + (clampVal a₂ b₂ t - clampVal a₁ b₁ t) = 0} = {z₁, z₂}) :
    ((a₂ < a₁ ∧ b₂ < b₁) ∧
      A + (a₂ - a₁) < 0 ∧ A + (b₂ - b₁) < 0 ∧ 0 < A + (min a₁ b₂ - a₁)) ∨
    ((a₁ < a₂ ∧ b₁ < b₂) ∧
      0 < A + (a₂ - a₁) ∧ 0 < A + (b₂ - b₁) ∧ A + (a₂ - min a₂ b₁) < 0) := by
  have hfin : {t : ℝ | A + (clampVal a₂ b₂ t - clampVal a₁ b₁ t) = 0}.Finite := by
    rw [hzero]; simp
  have hzero' : {t : ℝ | (-A) + (clampVal a₁ b₁ t - clampVal a₂ b₂ t) = 0} = {z₁, z₂} := by
    rw [← hzero]; ext t; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  have hfin' : {t : ℝ | (-A) + (clampVal a₁ b₁ t - clampVal a₂ b₂ t) = 0}.Finite := by
    rw [hzero']; simp
  have no_sub : ∀ {u₁ v₁ u₂ v₂ C : ℝ}, u₁ ≤ u₂ → u₂ ≤ v₂ → v₂ ≤ v₁ →
      {t : ℝ | C + (clampVal u₂ v₂ t - clampVal u₁ v₁ t) = 0}.Finite →
      {t : ℝ | C + (clampVal u₂ v₂ t - clampVal u₁ v₁ t) = 0} ≠ {z₁, z₂} := by
    intro u₁ v₁ u₂ v₂ C hu h2 hv hfn heq
    have hss := subsingleton_zeroSet_of_antitoneOn
      (f := fun t ↦ C + (clampVal u₂ v₂ t - clampVal u₁ v₁ t)) (S := Set.univ)
      (fun x _ y _ hxy ↦ by dsimp only; linarith [clampVal_diff_antitone_of_subset hu h2 hv hxy])
      (by simpa only [Set.inter_univ] using hfn) (fun _ _ _ _ _ ↦ Set.subset_univ _)
    rw [Set.inter_univ, heq] at hss
    exact hz (hss (Or.inl rfl) (Or.inr rfl))
  rcases lt_or_ge a₂ a₁ with ha | ha <;> rcases lt_or_ge b₂ b₁ with hb | hb
  · exact Or.inl ⟨⟨ha, hb⟩, clampVal_bump_of_two_zeros_lt ha1 ha2 ha hb hz hzero⟩
  · exact absurd hzero' (no_sub ha.le ha1.le hb hfin')
  · exact absurd hzero (no_sub ha ha2.le hb.le hfin)
  · rcases eq_or_lt_of_le ha with rfl | ha'
    · exact absurd hzero' (no_sub le_rfl ha1.le hb hfin')
    · rcases eq_or_lt_of_le hb with rfl | hb'
      · exact absurd hzero (no_sub ha'.le ha2.le le_rfl hfin)
      · obtain ⟨hL, hR, hM⟩ := clampVal_bump_of_two_zeros_lt ha2 ha1 ha' hb' hz hzero'
        exact Or.inr ⟨⟨ha', hb'⟩, by linarith, by linarith, by linarith⟩

private lemma clampVal_bump_same_sign {A s a₁ b₁ a₂ b₂ z₁ z₂ : ℝ}
    (ha1 : a₁ < b₁) (ha2 : a₂ < b₂) (hs : s = 1 ∨ s = -1) (hz : z₁ ≠ z₂)
    (hzero : {t : ℝ | A + s * (clampVal a₂ b₂ t - clampVal a₁ b₁ t) = 0} = {z₁, z₂}) :
    0 < (A + s * (a₂ - a₁)) * (A + s * (b₂ - b₁)) := by
  rcases hs with rfl | rfl
  · simp only [one_mul] at hzero ⊢
    rcases clampVal_bump_of_two_zeros ha1 ha2 hz hzero with
        ⟨_, hL, hR, _⟩ | ⟨_, hL, hR, _⟩
    · exact mul_pos_of_neg_of_neg hL hR
    · exact mul_pos hL hR
  · have hzero' : {t : ℝ | (-A) + (clampVal a₂ b₂ t - clampVal a₁ b₁ t) = 0} = {z₁, z₂} := by
      rw [← hzero]; ext t; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rcases clampVal_bump_of_two_zeros ha1 ha2 hz hzero' with
        ⟨_, hL, hR, _⟩ | ⟨_, hL, hR, _⟩
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

private lemma vertBisectorX_of_lt_eq_clampVal_minus {p q : PlaneL1}
    (hx : p 0 < q 0) (hy : p 1 ≤ q 1) (y : ℝ) :
    vertBisectorX p q y = (p 0 + q 0 + p 1 + q 1) / 2 - clampVal (p 1) (q 1) y := by
  rw [vertBisectorX_of_lt hx]
  have h := abs_sub_abs_eq_clampVal' hy y
  rw [abs_sub_comm y (q 1), abs_sub_comm y (p 1)] at h
  linarith

private lemma vertBisectorX_eq_clampVal_of_type {p q : PlaneL1} (ht : IsType1Pair p q)
    (hv : IsVerticalPair p q) :
    (IsTypeVMinus p q ∧ ∀ y, vertBisectorX p q y =
      (p 0 + q 0 + min (p 1) (q 1) + max (p 1) (q 1)) / 2 -
        clampVal (min (p 1) (q 1)) (max (p 1) (q 1)) y) ∨
    (IsTypeVPlus p q ∧ ∀ y, vertBisectorX p q y =
      (p 0 + q 0 - min (p 1) (q 1) - max (p 1) (q 1)) / 2 +
        clampVal (min (p 1) (q 1)) (max (p 1) (q 1)) y) := by
  have hx0 : p 0 ≠ q 0 := sub_ne_zero.mp (abs_pos.mp ht.1)
  have hy0 : p 1 ≠ q 1 := sub_ne_zero.mp (abs_pos.mp ht.2.1)
  rcases lt_or_gt_of_ne hx0 with hx | hx <;> rcases lt_or_gt_of_ne hy0 with hy | hy
  · refine Or.inl ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_pos_of_neg_of_neg
      (sub_neg.mpr hx) (sub_neg.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_left hy.le, max_eq_right hy.le, vertBisectorX_of_lt_eq_clampVal_minus hx hy.le y]
  · refine Or.inr ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_neg_of_neg_of_pos
      (sub_neg.mpr hx) (sub_pos.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_right hy.le, max_eq_left hy.le, vertBisectorX_of_lt hx]
    have h := abs_sub_abs_eq_clampVal' hy.le y
    rw [abs_sub_comm (q 1) y, abs_sub_comm (p 1) y]; linarith
  · refine Or.inr ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_neg_of_pos_of_neg
      (sub_pos.mpr hx) (sub_neg.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_left hy.le, max_eq_right hy.le, vertBisectorX_comm, vertBisectorX_of_lt hx]
    have h := abs_sub_abs_eq_clampVal' hy.le y
    rw [abs_sub_comm (p 1) y, abs_sub_comm (q 1) y]; linarith
  · refine Or.inl ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_pos (sub_pos.mpr hx)
      (sub_pos.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_right hy.le, max_eq_left hy.le, vertBisectorX_comm,
      vertBisectorX_of_lt_eq_clampVal_minus hx hy.le y]; ring

private lemma isTypeH_swap_iff (p q : PlaneL1) :
    (IsTypeHMinus p q ↔ IsTypeVMinus (planeL1Swap p) (planeL1Swap q)) ∧
    (IsTypeHPlus p q ↔ IsTypeVPlus (planeL1Swap p) (planeL1Swap q)) := by
  simp only [isTypeHMinus_iff, isTypeVMinus_iff, isTypeHPlus_iff, isTypeVPlus_iff,
    planeL1Swap_zero, planeL1Swap_one]
  exact ⟨⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, by nlinarith⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by nlinarith⟩⟩,
    ⟨fun ⟨a, b, c⟩ ↦ ⟨a, b, by nlinarith⟩, fun ⟨a, b, c⟩ ↦ ⟨a, b, by nlinarith⟩⟩⟩

private noncomputable def planeL1FlipY : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1 where
  toFun p := planeL1Pt (p 0) (-p 1)
  invFun p := planeL1Pt (p 0) (-p 1)
  left_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  right_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  map_add' p q := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨rfl, by simp only [planeL1Pt_one, PiLp.add_apply]; ring⟩)
  map_smul' c p := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨rfl, by simp only [planeL1Pt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩)
  norm_map' p := by
    rw [norm_l1Space, norm_l1Space, Fin.sum_univ_two, Fin.sum_univ_two]
    change |p 0| + |-p 1| = |p 0| + |p 1|
    rw [abs_neg]

@[simp] private lemma planeL1FlipY_zero (p : PlaneL1) : planeL1FlipY p 0 = p 0 := rfl
@[simp] private lemma planeL1FlipY_one (p : PlaneL1) : planeL1FlipY p 1 = -p 1 := rfl

private lemma linearIsometryEquiv_image_bisector (T : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1) (p q : PlaneL1) :
    T '' bisector p q = bisector (T p) (T q) := by
  ext z; simp only [Set.mem_image, mem_bisector_iff]; constructor
  · rintro ⟨w, hw, rfl⟩; simpa only [← map_sub, T.norm_map] using hw
  · intro hz; refine ⟨T.symm z, ?_, T.apply_symm_apply z⟩
    have h1 : ‖T (p - T.symm z)‖ = ‖T (q - T.symm z)‖ := by
      simpa only [map_sub, T.apply_symm_apply] using hz
    simpa only [T.norm_map] using h1

private lemma linearIsometryEquiv_inter_pair_iff (T : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1)
    (p₁ q₁ p₂ q₂ : PlaneL1) :
    (∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) ↔
      (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector (T p₁) (T q₁) ∩ bisector (T p₂) (T q₂) = {w₁, w₂}) := by
  have himg : bisector (T p₁) (T q₁) ∩ bisector (T p₂) (T q₂) =
      T '' (bisector p₁ q₁ ∩ bisector p₂ q₂) := by
    rw [Set.image_inter T.injective, linearIsometryEquiv_image_bisector,
      linearIsometryEquiv_image_bisector]
  rw [himg]
  constructor
  · rintro ⟨z₁, z₂, hne, heq⟩
    refine ⟨T z₁, T z₂, T.injective.ne hne, ?_⟩
    rw [heq]; simp
  · rintro ⟨w₁, w₂, hne, heq⟩
    refine ⟨T.symm w₁, T.symm w₂, T.symm.injective.ne hne, ?_⟩
    have hpre := congrArg (fun S ↦ T.symm '' S) heq
    rw [Set.image_image] at hpre
    simpa only [T.symm_apply_apply, Set.image_id', Set.image_insert_eq, Set.image_singleton]
      using hpre

private lemma isType1Pair_planeL1Swap_iff (p q : PlaneL1) :
    IsType1Pair (planeL1Swap p) (planeL1Swap q) ↔ IsType1Pair p q := by
  simp only [isType1Pair_iff, planeL1Swap_zero, planeL1Swap_one]; tauto

private noncomputable def horizBisectorY (p q : PlaneL1) (x : ℝ) : ℝ :=
  vertBisectorX (planeL1Swap p) (planeL1Swap q) x

private lemma vert_zeroSet_of_inter_pair {p₁ q₁ p₂ q₂ z₁ z₂ : PlaneL1}
    (hv₁ : IsVerticalPair p₁ q₁) (hv₂ : IsVerticalPair p₂ q₂) (hz : z₁ ≠ z₂)
    (heq : bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) :
    z₁ 1 ≠ z₂ 1 ∧
      {y : ℝ | vertBisectorX p₁ q₁ y - vertBisectorX p₂ q₂ y = 0} = {z₁ 1, z₂ 1} := by
  have hz1_mem : z₁ ∈ bisector p₁ q₁ ∩ bisector p₂ q₂ := heq ▸ Or.inl rfl
  have hz2_mem : z₂ ∈ bisector p₁ q₁ ∩ bisector p₂ q₂ := heq ▸ Or.inr rfl
  have hz1_0 := (mem_bisector_iff_vertBisectorX hv₁ z₁).mp hz1_mem.1
  have hz2_0 := (mem_bisector_iff_vertBisectorX hv₁ z₂).mp hz2_mem.1
  have hy_ne : z₁ 1 ≠ z₂ 1 := fun hy ↦ hz (PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by rw [hz1_0, hz2_0, hy], hy⟩))
  refine ⟨hy_ne, ?_⟩
  ext y
  simp only [Set.mem_ofPred_eq, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hy
    let z := planeL1Pt (vertBisectorX p₁ q₁ y) y
    have hz_mem : z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂ :=
      ⟨(mem_bisector_iff_vertBisectorX hv₁ z).mpr rfl,
       (mem_bisector_iff_vertBisectorX hv₂ z).mpr hy⟩
    rw [heq] at hz_mem
    rcases hz_mem with h1 | h2
    · exact Or.inl (congrArg (fun u : PlaneL1 ↦ u 1) h1)
    · exact Or.inr (congrArg (fun u : PlaneL1 ↦ u 1) h2)
  · rintro (rfl | rfl)
    · exact ((mem_bisector_iff_vertBisectorX hv₁ z₁).mp hz1_mem.1).symm.trans
        ((mem_bisector_iff_vertBisectorX hv₂ z₁).mp hz1_mem.2)
    · exact ((mem_bisector_iff_vertBisectorX hv₁ z₂).mp hz2_mem.1).symm.trans
        ((mem_bisector_iff_vertBisectorX hv₂ z₂).mp hz2_mem.2)

private lemma subtype_eq_of_bisector_inter_pair {p₁ q₁ p₂ q₂ z₁ z₂ : PlaneL1}
    (ht₁ : IsType1Pair p₁ q₁) (ht₂ : IsType1Pair p₂ q₂) (hz : z₁ ≠ z₂)
    (heq : bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) :
    (IsTypeVMinus p₁ q₁ ∧ IsTypeVMinus p₂ q₂) ∨ (IsTypeVPlus p₁ q₁ ∧ IsTypeVPlus p₂ q₂) ∨
      (IsTypeHMinus p₁ q₁ ∧ IsTypeHMinus p₂ q₂) ∨ (IsTypeHPlus p₁ q₁ ∧ IsTypeHPlus p₂ q₂) := by
  have hfin : (bisector p₁ q₁ ∩ bisector p₂ q₂).Finite := by rw [heq]; simp
  have hv_case : ∀ {a₁ b₁ a₂ b₂ : PlaneL1} {w₁ w₂ : PlaneL1},
      IsType1Pair a₁ b₁ → IsType1Pair a₂ b₂ → IsVerticalPair a₁ b₁ → IsVerticalPair a₂ b₂ →
      w₁ ≠ w₂ → bisector a₁ b₁ ∩ bisector a₂ b₂ = {w₁, w₂} →
      (IsTypeVMinus a₁ b₁ ∧ IsTypeVMinus a₂ b₂) ∨ (IsTypeVPlus a₁ b₁ ∧ IsTypeVPlus a₂ b₂) := by
    intro a₁ b₁ a₂ b₂ w₁ w₂ ha hb hva hvb hw heqw
    obtain ⟨hy_ne, hy_set⟩ := vert_zeroSet_of_inter_pair hva hvb hw heqw
    have no_mono : ∀ {f : ℝ → ℝ}, (Monotone f ∨ Antitone f) →
        {y : ℝ | f y = 0} ≠ {w₁ 1, w₂ 1} := fun {f} hf hset ↦ by
      have hfin_f : {y : ℝ | f y = 0}.Finite := by rw [hset]; simp
      have hss := hf.elim
        (fun hm ↦ subsingleton_zeroSet_of_monotoneOn (f := f) (S := Set.univ) (hm.monotoneOn _)
          (by simpa only [Set.inter_univ] using hfin_f) (fun _ _ _ _ _ ↦ Set.subset_univ _))
        (fun ha' ↦ subsingleton_zeroSet_of_antitoneOn (f := f) (S := Set.univ) (ha'.antitoneOn _)
          (by simpa only [Set.inter_univ] using hfin_f) (fun _ _ _ _ _ ↦ Set.subset_univ _))
      rw [Set.inter_univ, hset] at hss
      exact hy_ne (hss (Or.inl rfl) (Or.inr rfl))
    rcases vertBisectorX_eq_clampVal_of_type ha hva with ⟨hm1, hf1⟩ | ⟨hp1, hf1⟩ <;>
      rcases vertBisectorX_eq_clampVal_of_type hb hvb with ⟨hm2, hf2⟩ | ⟨hp2, hf2⟩
    · exact Or.inl ⟨hm1, hm2⟩
    · exfalso; refine no_mono (Or.inr fun u v huv ↦ ?_) hy_set
      rw [hf1 u, hf2 u, hf1 v, hf2 v]
      linarith [clampVal_mono (min (a₁ 1) (b₁ 1)) (max (a₁ 1) (b₁ 1)) huv,
        clampVal_mono (min (a₂ 1) (b₂ 1)) (max (a₂ 1) (b₂ 1)) huv]
    · exfalso; refine no_mono (Or.inl fun u v huv ↦ ?_) hy_set
      rw [hf1 u, hf2 u, hf1 v, hf2 v]
      linarith [clampVal_mono (min (a₁ 1) (b₁ 1)) (max (a₁ 1) (b₁ 1)) huv,
        clampVal_mono (min (a₂ 1) (b₂ 1)) (max (a₂ 1) (b₂ 1)) huv]
    · exact Or.inr ⟨hp1, hp2⟩
  rcases ht₁.isVerticalPair_or_isHorizontalPair with hv₁ | hh₁ <;>
    rcases ht₂.isVerticalPair_or_isHorizontalPair with hv₂ | hh₂
  · rcases hv_case ht₁ ht₂ hv₁ hv₂ hz heq with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rcases bisector_inter_unique_or_infinite_of_vertical_horizontal hv₁ hh₂ with
        ⟨z, _, hu⟩ | hinf
    · exact False.elim (hz ((hu z₁ (heq ▸ Or.inl rfl)).trans (hu z₂ (heq ▸ Or.inr rfl)).symm))
    · exact absurd hinf hfin.not_infinite
  · rcases bisector_inter_unique_or_infinite_of_vertical_horizontal hv₂ hh₁ with
        ⟨z, _, hu⟩ | hinf
    · exact False.elim (hz ((hu z₁ (Set.inter_comm _ _ ▸ heq ▸ Or.inl rfl)).trans
        (hu z₂ (Set.inter_comm _ _ ▸ heq ▸ Or.inr rfl)).symm))
    · exact absurd (Set.inter_comm (bisector p₁ q₁) (bisector p₂ q₂) ▸ hinf) hfin.not_infinite
  · obtain ⟨w₁, w₂, hw, heqw⟩ :=
      (linearIsometryEquiv_inter_pair_iff planeL1Swap p₁ q₁ p₂ q₂).mp ⟨z₁, z₂, hz, heq⟩
    rcases hv_case ((isType1Pair_planeL1Swap_iff p₁ q₁).mpr ht₁)
        ((isType1Pair_planeL1Swap_iff p₂ q₂).mpr ht₂)
        ((isVerticalPair_planeL1Swap_iff p₁ q₁).mpr hh₁)
        ((isVerticalPair_planeL1Swap_iff p₂ q₂).mpr hh₂) hw heqw with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨(isTypeH_swap_iff p₁ q₁).1.mpr h1,
        (isTypeH_swap_iff p₂ q₂).1.mpr h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨(isTypeH_swap_iff p₁ q₁).2.mpr h1,
        (isTypeH_swap_iff p₂ q₂).2.mpr h2⟩))

private lemma horizBisectorY_eq_clampVal_of_type {p q : PlaneL1} (ht : IsType1Pair p q)
    (hh : IsHorizontalPair p q) :
    (IsTypeHMinus p q ∧ ∀ x, horizBisectorY p q x =
      (p 1 + q 1 + min (p 0) (q 0) + max (p 0) (q 0)) / 2 -
        clampVal (min (p 0) (q 0)) (max (p 0) (q 0)) x) ∨
    (IsTypeHPlus p q ∧ ∀ x, horizBisectorY p q x =
      (p 1 + q 1 - min (p 0) (q 0) - max (p 0) (q 0)) / 2 +
        clampVal (min (p 0) (q 0)) (max (p 0) (q 0)) x) := by
  have h := vertBisectorX_eq_clampVal_of_type ((isType1Pair_planeL1Swap_iff p q).mpr ht)
    ((isVerticalPair_planeL1Swap_iff p q).mpr hh)
  rcases h with ⟨hv, hf⟩ | ⟨hv, hf⟩
  · exact Or.inl ⟨(isTypeH_swap_iff p q).1.mpr hv, fun x ↦ by
      simpa only [horizBisectorY, planeL1Swap_zero, planeL1Swap_one] using hf x⟩
  · exact Or.inr ⟨(isTypeH_swap_iff p q).2.mpr hv, fun x ↦ by
      simpa only [horizBisectorY, planeL1Swap_zero, planeL1Swap_one] using hf x⟩

private lemma horiz_zeroSet_of_inter_pair {p₁ q₁ p₂ q₂ w₁ w₂ : PlaneL1}
    (hh₁ : IsHorizontalPair p₁ q₁) (hh₂ : IsHorizontalPair p₂ q₂) (hw : w₁ ≠ w₂)
    (heq : bisector p₁ q₁ ∩ bisector p₂ q₂ = {w₁, w₂}) :
    w₁ 0 ≠ w₂ 0 ∧
      {x : ℝ | horizBisectorY p₁ q₁ x - horizBisectorY p₂ q₂ x = 0} = {w₁ 0, w₂ 0} := by
  have hv1 : IsVerticalPair (planeL1Swap p₁) (planeL1Swap q₁) :=
    (isVerticalPair_planeL1Swap_iff p₁ q₁).mpr hh₁
  have hv2 : IsVerticalPair (planeL1Swap p₂) (planeL1Swap q₂) :=
    (isVerticalPair_planeL1Swap_iff p₂ q₂).mpr hh₂
  have hsw : bisector (planeL1Swap p₁) (planeL1Swap q₁) ∩
      bisector (planeL1Swap p₂) (planeL1Swap q₂) = {planeL1Swap w₁, planeL1Swap w₂} := by
    have himg := Set.image_inter planeL1Swap.injective
      (s := bisector p₁ q₁) (t := bisector p₂ q₂)
    rw [image_planeL1Swap_bisector, image_planeL1Swap_bisector] at himg
    rw [← himg, heq]; simp
  obtain ⟨hx_ne, hx_set⟩ :=
    vert_zeroSet_of_inter_pair hv1 hv2 (planeL1Swap.injective.ne hw) hsw
  exact ⟨by simpa only [planeL1Swap_one] using hx_ne,
    by simpa only [horizBisectorY, planeL1Swap_one] using hx_set⟩

private lemma horiz_norm_lt_of_lt {p q : PlaneL1} (hh : IsHorizontalPair p q)
    (hy : p 1 < q 1) (z : PlaneL1) :
    (‖p - z‖ < ‖q - z‖ ↔ z 1 < horizBisectorY p q (z 0)) ∧
    (‖q - z‖ < ‖p - z‖ ↔ horizBisectorY p q (z 0) < z 1) := by
  let f : Bool → PlaneL1 := fun b ↦ cond b (planeL1Swap p) (planeL1Swap q)
  have hv : IsVerticalPair (f true) (f false) := (isVerticalPair_planeL1Swap_iff p q).mpr hh
  have hlt : f true 0 < f false 0 := by
    change planeL1Swap p 0 < planeL1Swap q 0
    simpa only [planeL1Swap_zero] using hy
  have hL := dominanceZone_vert_left_iff (c₁ := true) (c₂ := false) f hlt hv (planeL1Swap z)
  have hR := dominanceZone_vert_right_iff (c₁ := true) (c₂ := false) f hlt hv (planeL1Swap z)
  simp only [f, Bool.cond_true, Bool.cond_false, mem_dominanceZone_iff] at hL hR
  have hnp : ‖planeL1Swap p - planeL1Swap z‖ = ‖p - z‖ := by
    rw [← map_sub, planeL1Swap.norm_map]
  have hnq : ‖planeL1Swap q - planeL1Swap z‖ = ‖q - z‖ := by
    rw [← map_sub, planeL1Swap.norm_map]
  rw [hnp, hnq, planeL1Swap_zero, planeL1Swap_one] at hL hR
  exact ⟨hL, hR⟩

private lemma vert_norm_lt_of_lt {p q : PlaneL1} (hv : IsVerticalPair p q)
    (hx : p 0 < q 0) (z : PlaneL1) :
    (‖p - z‖ < ‖q - z‖ ↔ z 0 < vertBisectorX p q (z 1)) ∧
    (‖q - z‖ < ‖p - z‖ ↔ vertBisectorX p q (z 1) < z 0) := by
  let f : Bool → PlaneL1 := fun b ↦ cond b p q
  have hL := dominanceZone_vert_left_iff (c₁ := true) (c₂ := false) f hx hv z
  have hR := dominanceZone_vert_right_iff (c₁ := true) (c₂ := false) f hx hv z
  simp only [f, Bool.cond_true, Bool.cond_false, mem_dominanceZone_iff] at hL hR
  exact ⟨hL, hR⟩

/-! ### Four-Point Two-Intersection Bound -/

private lemma vertMinus_pair_inter_props {c₁ c₂ c₃ c₄ z₁ z₂ : PlaneL1}
    (hm12 : IsTypeVMinus c₁ c₂) (hm34 : IsTypeVMinus c₃ c₄)
    (hx12 : c₁ 0 < c₂ 0) (hx34 : c₃ 0 < c₄ 0)
    (hz : z₁ ≠ z₂) (heq : bisector c₁ c₂ ∩ bisector c₃ c₄ = {z₁, z₂}) :
    c₁ 1 < c₂ 1 ∧ c₃ 1 < c₄ 1 ∧ c₁ 0 < c₄ 0 ∧ c₃ 0 < c₂ 0 ∧
      ((c₃ 1 < c₁ 1 ∧ c₄ 1 < c₂ 1 ∧
        c₁ 0 + c₂ 0 - c₁ 1 + c₂ 1 < c₃ 0 + c₄ 0 - c₃ 1 + c₄ 1 ∧
        c₁ 0 + c₂ 0 + c₁ 1 - c₂ 1 < c₃ 0 + c₄ 0 + c₃ 1 - c₄ 1 ∧
        c₁ 0 + c₂ 0 < c₃ 0 + c₄ 0 ∧
        (c₄ 1 ≤ c₁ 1 → c₃ 0 + c₄ 0 + c₃ 1 - c₄ 1 < c₁ 0 + c₂ 0 - c₁ 1 + c₂ 1)) ∨
       (c₁ 1 < c₃ 1 ∧ c₂ 1 < c₄ 1 ∧
        c₃ 0 + c₄ 0 - c₃ 1 + c₄ 1 < c₁ 0 + c₂ 0 - c₁ 1 + c₂ 1 ∧
        c₃ 0 + c₄ 0 + c₃ 1 - c₄ 1 < c₁ 0 + c₂ 0 + c₁ 1 - c₂ 1 ∧
        c₃ 0 + c₄ 0 < c₁ 0 + c₂ 0 ∧
        (c₂ 1 ≤ c₃ 1 → c₁ 0 + c₂ 0 + c₁ 1 - c₂ 1 < c₃ 0 + c₄ 0 - c₃ 1 + c₄ 1))) := by
  have hy12 : c₁ 1 < c₂ 1 := by nlinarith [hm12.2.2]
  have hy34 : c₃ 1 < c₄ 1 := by nlinarith [hm34.2.2]
  have hz1_mem : z₁ ∈ bisector c₁ c₂ ∩ bisector c₃ c₄ := heq ▸ Or.inl rfl
  have hx_12 := min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hm12.isVerticalPair hz1_mem.1
  have hx_34 := min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hm34.isVerticalPair hz1_mem.2
  rw [min_eq_left hx12.le, max_eq_right hx12.le] at hx_12
  rw [min_eq_left hx34.le, max_eq_right hx34.le] at hx_34
  have hx14 : c₁ 0 < c₄ 0 := hx_12.1.trans hx_34.2
  have hx32 : c₃ 0 < c₂ 0 := hx_34.1.trans hx_12.2
  obtain ⟨hy_ne, hy_set⟩ := vert_zeroSet_of_inter_pair
    hm12.isVerticalPair hm34.isVerticalPair hz heq
  have hzero : {y : ℝ | ((c₁ 0 + c₂ 0 + c₁ 1 + c₂ 1) / 2 - (c₃ 0 + c₄ 0 + c₃ 1 + c₄ 1) / 2) +
      (clampVal (c₃ 1) (c₄ 1) y - clampVal (c₁ 1) (c₂ 1) y) = 0} = {z₁ 1, z₂ 1} := by
    rw [← hy_set]; ext y; simp only [Set.mem_ofPred_eq]
    rw [vertBisectorX_of_lt_eq_clampVal_minus hx12 hy12.le y,
      vertBisectorX_of_lt_eq_clampVal_minus hx34 hy34.le y]
    constructor <;> intro h <;> linarith
  refine ⟨hy12, hy34, hx14, hx32, ?_⟩
  rcases clampVal_bump_of_two_zeros hy12 hy34 hy_ne hzero with
      ⟨⟨h31, h42⟩, hL, hR, hM⟩ | ⟨⟨h13, h24⟩, hL, hR, hM⟩
  · refine Or.inl ⟨h31, h42, by linarith, by linarith, by linarith, fun h41 ↦ ?_⟩
    rw [min_eq_right h41] at hM; linarith
  · refine Or.inr ⟨h13, h24, by linarith, by linarith, by linarith, fun h23 ↦ ?_⟩
    rw [min_eq_right h23] at hM; linarith

private lemma false_of_vertMinus_and_pairA {c₁ c₂ c₃ c₄ w₁ w₂ : PlaneL1}
    (hm12 : IsTypeVMinus c₁ c₂) (hm34 : IsTypeVMinus c₃ c₄)
    (hx12 : c₁ 0 < c₂ 0) (hx34 : c₃ 0 < c₄ 0) (hy31 : c₃ 1 < c₁ 1) (hy42 : c₄ 1 < c₂ 1)
    (hw : w₁ ≠ w₂) (heq : bisector c₁ c₄ ∩ bisector c₂ c₃ = {w₁, w₂}) : False := by
  have hy12 : c₁ 1 < c₂ 1 := by nlinarith [hm12.2.2]
  have hy34 : c₃ 1 < c₄ 1 := by nlinarith [hm34.2.2]
  have hy32 : c₃ 1 < c₂ 1 := hy31.trans hy12
  obtain ⟨ht14, ht23⟩ := isType1Pair_of_bisector_inter_two hw heq
  rcases subtype_eq_of_bisector_inter_pair ht14 ht23 hw heq with
      ⟨v14, v23⟩ | ⟨v14, v23⟩ | ⟨h14, h23⟩ | ⟨h14, h23⟩
  · obtain ⟨hy_ne, hy_set⟩ :=
      vert_zeroSet_of_inter_pair v14.isVerticalPair v23.isVerticalPair hw heq
    have hf14 := (vertBisectorX_eq_clampVal_of_type ht14 v14.isVerticalPair).elim
      And.right (fun hp ↦ absurd hp.1 v14.not_isTypeVPlus)
    have hf23 := (vertBisectorX_eq_clampVal_of_type ht23 v23.isVerticalPair).elim
      And.right (fun hp ↦ absurd hp.1 v23.not_isTypeVPlus)
    have hmin : min (c₂ 1) (c₃ 1) ≤ min (c₁ 1) (c₄ 1) := by
      rw [min_eq_right hy32.le]; exact le_min hy31.le hy34.le
    have hmax : max (c₁ 1) (c₄ 1) ≤ max (c₂ 1) (c₃ 1) := by
      rw [max_eq_left hy32.le]; exact max_le hy12.le hy42.le
    have hmono : Monotone (fun y ↦ vertBisectorX c₁ c₄ y - vertBisectorX c₂ c₃ y) := by
      intro u v huv; dsimp only; rw [hf14 u, hf14 v, hf23 u, hf23 v]
      have h14 : min (c₁ 1) (c₄ 1) ≤ max (c₁ 1) (c₄ 1) := min_le_max
      have hanti := clampVal_diff_antitone_of_subset hmin h14 hmax huv
      linarith
    have hfin : {y : ℝ | vertBisectorX c₁ c₄ y - vertBisectorX c₂ c₃ y = 0}.Finite := by
      rw [hy_set]; simp
    have hss := subsingleton_zeroSet_of_monotoneOn
      (f := fun y ↦ vertBisectorX c₁ c₄ y - vertBisectorX c₂ c₃ y) (S := Set.univ)
      (hmono.monotoneOn _) (by simpa only [Set.inter_univ] using hfin)
      (fun _ _ _ _ _ ↦ Set.subset_univ _)
    rw [Set.inter_univ, hy_set] at hss
    exact hy_ne (hss (Or.inl rfl) (Or.inr rfl))
  · obtain ⟨hy_ne, hy_set⟩ :=
      vert_zeroSet_of_inter_pair v14.isVerticalPair v23.isVerticalPair hw heq
    have hf14 := (vertBisectorX_eq_clampVal_of_type ht14 v14.isVerticalPair).elim
      (fun hm ↦ absurd v14 hm.1.not_isTypeVPlus) And.right
    have hf23 := (vertBisectorX_eq_clampVal_of_type ht23 v23.isVerticalPair).elim
      (fun hm ↦ absurd v23 hm.1.not_isTypeVPlus) And.right
    have hmin : min (c₂ 1) (c₃ 1) ≤ min (c₁ 1) (c₄ 1) := by
      rw [min_eq_right hy32.le]; exact le_min hy31.le hy34.le
    have hmax : max (c₁ 1) (c₄ 1) ≤ max (c₂ 1) (c₃ 1) := by
      rw [max_eq_left hy32.le]; exact max_le hy12.le hy42.le
    have hanti : Antitone (fun y ↦ vertBisectorX c₁ c₄ y - vertBisectorX c₂ c₃ y) := by
      intro u v huv; dsimp only; rw [hf14 u, hf14 v, hf23 u, hf23 v]
      have h14 : min (c₁ 1) (c₄ 1) ≤ max (c₁ 1) (c₄ 1) := min_le_max
      have ha := clampVal_diff_antitone_of_subset hmin h14 hmax huv
      linarith
    have hfin : {y : ℝ | vertBisectorX c₁ c₄ y - vertBisectorX c₂ c₃ y = 0}.Finite := by
      rw [hy_set]; simp
    have hss := subsingleton_zeroSet_of_antitoneOn
      (f := fun y ↦ vertBisectorX c₁ c₄ y - vertBisectorX c₂ c₃ y) (S := Set.univ)
      (hanti.antitoneOn _) (by simpa only [Set.inter_univ] using hfin)
      (fun _ _ _ _ _ ↦ Set.subset_univ _)
    rw [Set.inter_univ, hy_set] at hss
    exact hy_ne (hss (Or.inl rfl) (Or.inr rfl))
  all_goals
    have hh14 : IsHorizontalPair c₁ c₄ := by first | exact h14.isHorizontalPair
    have hh23 : IsHorizontalPair c₂ c₃ := by first | exact h23.isHorizontalPair
    let xL := min (min (c₁ 0) (c₂ 0)) (min (c₃ 0) (c₄ 0)) - 1
    let xR := max (max (c₁ 0) (c₂ 0)) (max (c₃ 0) (c₄ 0)) + 1
    have hxL1 : xL < c₁ 0 := by
      dsimp [xL]
      linarith [min_le_left (c₁ 0) (c₂ 0),
        min_le_left (min (c₁ 0) (c₂ 0)) (min (c₃ 0) (c₄ 0))]
    have hxL3 : xL < c₃ 0 := by
      dsimp [xL]
      linarith [min_le_left (c₃ 0) (c₄ 0),
        min_le_right (min (c₁ 0) (c₂ 0)) (min (c₃ 0) (c₄ 0))]
    have hx2R : c₂ 0 < xR := by
      dsimp [xR]
      linarith [le_max_right (c₁ 0) (c₂ 0),
        le_max_left (max (c₁ 0) (c₂ 0)) (max (c₃ 0) (c₄ 0))]
    have hx4R : c₄ 0 < xR := by
      dsimp [xR]
      linarith [le_max_right (c₃ 0) (c₄ 0),
        le_max_right (max (c₁ 0) (c₂ 0)) (max (c₃ 0) (c₄ 0))]
    let pL := planeL1Pt xL (horizBisectorY c₁ c₄ xL)
    let pR := planeL1Pt xR (horizBisectorY c₁ c₄ xR)
    have hL12 : ‖c₁ - pL‖ < ‖c₂ - pL‖ := (vert_norm_lt_of_lt hm12.isVerticalPair hx12 pL).1.mpr
      (hxL1.trans (by simpa only [min_eq_left hx12.le] using
        (min_lt_vertBisectorX_and_lt_max hm12.isVerticalPair (pL 1)).1))
    have hL34 : ‖c₃ - pL‖ < ‖c₄ - pL‖ := (vert_norm_lt_of_lt hm34.isVerticalPair hx34 pL).1.mpr
      (hxL3.trans (by simpa only [min_eq_left hx34.le] using
        (min_lt_vertBisectorX_and_lt_max hm34.isVerticalPair (pL 1)).1))
    have hL14 : ‖c₁ - pL‖ = ‖c₄ - pL‖ := by
      have hmem := (mem_bisector_iff_vertBisectorX
        ((isVerticalPair_planeL1Swap_iff c₁ c₄).mpr hh14) (planeL1Swap pL)).mpr (by
          simp only [planeL1Swap_zero, planeL1Swap_one, pL, planeL1Pt_zero, planeL1Pt_one,
            horizBisectorY])
      rw [mem_bisector_iff, ← map_sub, planeL1Swap.norm_map, ← map_sub, planeL1Swap.norm_map]
        at hmem
      exact hmem
    have hL_lt : horizBisectorY c₁ c₄ xL < horizBisectorY c₂ c₃ xL := by
      have hL32 : ‖c₃ - pL‖ < ‖c₂ - pL‖ := hL34.trans_eq hL14.symm |>.trans hL12
      have := (horiz_norm_lt_of_lt hh23.symm hy32 pL).1.mp hL32
      simpa only [horizBisectorY, vertBisectorX_comm, pL, planeL1Pt_zero, planeL1Pt_one] using this
    have hR12 : ‖c₂ - pR‖ < ‖c₁ - pR‖ := (vert_norm_lt_of_lt hm12.isVerticalPair hx12 pR).2.mpr
      (lt_trans (by simpa only [max_eq_right hx12.le] using
        (min_lt_vertBisectorX_and_lt_max hm12.isVerticalPair (pR 1)).2) hx2R)
    have hR34 : ‖c₄ - pR‖ < ‖c₃ - pR‖ := (vert_norm_lt_of_lt hm34.isVerticalPair hx34 pR).2.mpr
      (lt_trans (by simpa only [max_eq_right hx34.le] using
        (min_lt_vertBisectorX_and_lt_max hm34.isVerticalPair (pR 1)).2) hx4R)
    have hR14 : ‖c₁ - pR‖ = ‖c₄ - pR‖ := by
      have hmem := (mem_bisector_iff_vertBisectorX
        ((isVerticalPair_planeL1Swap_iff c₁ c₄).mpr hh14) (planeL1Swap pR)).mpr (by
          simp only [planeL1Swap_zero, planeL1Swap_one, pR, planeL1Pt_zero, planeL1Pt_one,
            horizBisectorY])
      rw [mem_bisector_iff, ← map_sub, planeL1Swap.norm_map, ← map_sub, planeL1Swap.norm_map]
        at hmem
      exact hmem
    have hR_lt : horizBisectorY c₂ c₃ xR < horizBisectorY c₁ c₄ xR := by
      have hR23 : ‖c₂ - pR‖ < ‖c₃ - pR‖ := hR12.trans_eq hR14 |>.trans hR34
      have := (horiz_norm_lt_of_lt hh23.symm hy32 pR).2.mp hR23
      simpa only [horizBisectorY, vertBisectorX_comm, pR, planeL1Pt_zero, planeL1Pt_one] using this
    obtain ⟨hx_ne, hx_set⟩ := horiz_zeroSet_of_inter_pair hh14 hh23 hw heq
    have ha14 : min (c₁ 0) (c₄ 0) < max (c₁ 0) (c₄ 0) :=
      min_lt_max.mpr (sub_ne_zero.mp (abs_pos.mp ht14.1))
    have ha23 : min (c₂ 0) (c₃ 0) < max (c₂ 0) (c₃ 0) :=
      min_lt_max.mpr (sub_ne_zero.mp (abs_pos.mp ht23.1))
    have hxL_min : xL ≤ min (min (c₁ 0) (c₄ 0)) (min (c₂ 0) (c₃ 0)) := by
      dsimp [xL]
      have hc : min (min (c₁ 0) (c₂ 0)) (min (c₃ 0) (c₄ 0)) ≤
          min (min (c₁ 0) (c₄ 0)) (min (c₂ 0) (c₃ 0)) := by
        simp only [le_min_iff]
        exact ⟨⟨le_trans (min_le_left _ _) (min_le_left _ _),
          le_trans (min_le_right _ _) (min_le_right _ _)⟩,
          ⟨le_trans (min_le_left _ _) (min_le_right _ _),
          le_trans (min_le_right _ _) (min_le_left _ _)⟩⟩
      linarith
  · have hf14 := (horizBisectorY_eq_clampVal_of_type ht14 hh14).elim
      And.right (fun hp ↦ absurd hp.1 (IsTypeHMinus.not_isTypeHPlus h14))
    have hf23 := (horizBisectorY_eq_clampVal_of_type ht23 hh23).elim
      And.right (fun hp ↦ absurd hp.1 (IsTypeHMinus.not_isTypeHPlus h23))
    let A := (c₁ 1 + c₄ 1 + min (c₁ 0) (c₄ 0) + max (c₁ 0) (c₄ 0)) / 2 -
      (c₂ 1 + c₃ 1 + min (c₂ 0) (c₃ 0) + max (c₂ 0) (c₃ 0)) / 2
    have hzero : {x : ℝ | A + 1 * (clampVal (min (c₂ 0) (c₃ 0)) (max (c₂ 0) (c₃ 0)) x -
        clampVal (min (c₁ 0) (c₄ 0)) (max (c₁ 0) (c₄ 0)) x) = 0} = {w₁ 0, w₂ 0} := by
      rw [← hx_set]; ext x; simp only [Set.mem_ofPred_eq]
      rw [hf14 x, hf23 x]; dsimp only [A]; constructor <;> intro h <;> linarith
    have hpos := clampVal_bump_same_sign ha14 ha23 (Or.inl rfl) hx_ne hzero
    have hL_val : horizBisectorY c₁ c₄ xL - horizBisectorY c₂ c₃ xL =
        A + 1 * (min (c₂ 0) (c₃ 0) - min (c₁ 0) (c₄ 0)) := by
      rw [hf14 xL, hf23 xL, clampVal_eq_left ha14.le (hxL_min.trans (min_le_left _ _)),
        clampVal_eq_left ha23.le (hxL_min.trans (min_le_right _ _))]; dsimp only [A]; ring
    have hR_val : horizBisectorY c₁ c₄ xR - horizBisectorY c₂ c₃ xR =
        A + 1 * (max (c₂ 0) (c₃ 0) - max (c₁ 0) (c₄ 0)) := by
      have hxR_max : max (max (c₁ 0) (c₄ 0)) (max (c₂ 0) (c₃ 0)) ≤ xR := by
        dsimp [xR]
        have : max (max (c₁ 0) (c₄ 0)) (max (c₂ 0) (c₃ 0)) ≤
            max (max (c₁ 0) (c₂ 0)) (max (c₃ 0) (c₄ 0)) := by
          simp only [max_le_iff]; exact ⟨⟨le_max_of_le_left (le_max_left _ _),
            le_max_of_le_right (le_max_right _ _)⟩, ⟨le_max_of_le_left (le_max_right _ _),
            le_max_of_le_right (le_max_left _ _)⟩⟩
        linarith
      rw [hf14 xR, hf23 xR, clampVal_eq_right ha14.le ((le_max_left _ _).trans hxR_max),
        clampVal_eq_right ha23.le ((le_max_right _ _).trans hxR_max)]; dsimp only [A]; ring
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hL_lt) (sub_pos.mpr hR_lt)
    rw [hL_val, hR_val] at hneg; linarith
  · have hf14 := (horizBisectorY_eq_clampVal_of_type ht14 hh14).elim
      (fun hm ↦ absurd h14 (IsTypeHMinus.not_isTypeHPlus hm.1)) And.right
    have hf23 := (horizBisectorY_eq_clampVal_of_type ht23 hh23).elim
      (fun hm ↦ absurd h23 (IsTypeHMinus.not_isTypeHPlus hm.1)) And.right
    let A := (c₁ 1 + c₄ 1 - min (c₁ 0) (c₄ 0) - max (c₁ 0) (c₄ 0)) / 2 -
      (c₂ 1 + c₃ 1 - min (c₂ 0) (c₃ 0) - max (c₂ 0) (c₃ 0)) / 2
    have hzero : {x : ℝ | A + (-1) * (clampVal (min (c₂ 0) (c₃ 0)) (max (c₂ 0) (c₃ 0)) x -
        clampVal (min (c₁ 0) (c₄ 0)) (max (c₁ 0) (c₄ 0)) x) = 0} = {w₁ 0, w₂ 0} := by
      rw [← hx_set]; ext x; simp only [Set.mem_ofPred_eq]
      rw [hf14 x, hf23 x]; dsimp only [A]; constructor <;> intro h <;> linarith
    have hpos := clampVal_bump_same_sign ha14 ha23 (Or.inr rfl) hx_ne hzero
    have hL_val : horizBisectorY c₁ c₄ xL - horizBisectorY c₂ c₃ xL =
        A + (-1) * (min (c₂ 0) (c₃ 0) - min (c₁ 0) (c₄ 0)) := by
      rw [hf14 xL, hf23 xL, clampVal_eq_left ha14.le (hxL_min.trans (min_le_left _ _)),
        clampVal_eq_left ha23.le (hxL_min.trans (min_le_right _ _))]; dsimp only [A]; ring
    have hR_val : horizBisectorY c₁ c₄ xR - horizBisectorY c₂ c₃ xR =
        A + (-1) * (max (c₂ 0) (c₃ 0) - max (c₁ 0) (c₄ 0)) := by
      have hxR_max : max (max (c₁ 0) (c₄ 0)) (max (c₂ 0) (c₃ 0)) ≤ xR := by
        dsimp [xR]
        have : max (max (c₁ 0) (c₄ 0)) (max (c₂ 0) (c₃ 0)) ≤
            max (max (c₁ 0) (c₂ 0)) (max (c₃ 0) (c₄ 0)) := by
          simp only [max_le_iff]; exact ⟨⟨le_max_of_le_left (le_max_left _ _),
            le_max_of_le_right (le_max_right _ _)⟩, ⟨le_max_of_le_left (le_max_right _ _),
            le_max_of_le_right (le_max_left _ _)⟩⟩
        linarith
      rw [hf14 xR, hf23 xR, clampVal_eq_right ha14.le ((le_max_left _ _).trans hxR_max),
        clampVal_eq_right ha23.le ((le_max_right _ _).trans hxR_max)]; dsimp only [A]; ring
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hL_lt) (sub_pos.mpr hR_lt)
    rw [hL_val, hR_val] at hneg; linarith

private lemma false_of_vertMinus_and_pairB {c₁ c₂ c₃ c₄ w₁ w₂ : PlaneL1}
    (hx12 : c₁ 0 < c₂ 0) (hx34 : c₃ 0 < c₄ 0)
    (hy31 : c₃ 1 < c₁ 1) (hy42 : c₄ 1 < c₂ 1)
    (hx32 : c₃ 0 < c₂ 0)
    (hxsum : c₁ 0 + c₂ 0 < c₃ 0 + c₄ 0)
    (hpeak : c₄ 1 ≤ c₁ 1 → c₃ 0 + c₄ 0 + c₃ 1 - c₄ 1 < c₁ 0 + c₂ 0 - c₁ 1 + c₂ 1)
    (hw : w₁ ≠ w₂) (heq : bisector c₁ c₃ ∩ bisector c₂ c₄ = {w₁, w₂}) : False := by
  obtain ⟨ht13, ht24⟩ := isType1Pair_of_bisector_inter_two hw heq
  rcases subtype_eq_of_bisector_inter_pair ht13 ht24 hw heq with
      ⟨v13, v24⟩ | ⟨v13, v24⟩ | ⟨h13, h24⟩ | ⟨h13, h24⟩
  · have hw1 : w₁ ∈ bisector c₁ c₃ ∩ bisector c₂ c₄ := heq ▸ Or.inl rfl
    have hL := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert v13.isVerticalPair hw1.1).2
    have hR := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert v24.isVerticalPair hw1.2).1
    rcases lt_max_iff.mp hL with h | h <;> rcases min_lt_iff.mp hR with h1 | h2 <;> linarith
  · have hw1 : w₁ ∈ bisector c₁ c₃ ∩ bisector c₂ c₄ := heq ▸ Or.inl rfl
    have hL := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert v13.isVerticalPair hw1.1).2
    have hR := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert v24.isVerticalPair hw1.2).1
    rcases lt_max_iff.mp hL with h | h <;> rcases min_lt_iff.mp hR with h1 | h2 <;> linarith
  · have hx31 : c₃ 0 < c₁ 0 := by nlinarith [h13.2.2]
    have hx42 : c₄ 0 < c₂ 0 := by nlinarith [h24.2.2]
    linarith
  · have hx13 : c₁ 0 < c₃ 0 := by nlinarith [h13.2.2]
    have hx24 : c₂ 0 < c₄ 0 := by nlinarith [h24.2.2]
    have hd13 : c₃ 0 - c₁ 0 < c₁ 1 - c₃ 1 := by
      have h := h13.2.1
      rw [deltaX_apply, deltaY_apply, abs_of_neg (sub_neg.mpr hx13),
        abs_of_pos (sub_pos.mpr hy31)] at h
      linarith
    have hd24 : c₄ 0 - c₂ 0 < c₂ 1 - c₄ 1 := by
      have h := h24.2.1
      rw [deltaX_apply, deltaY_apply, abs_of_neg (sub_neg.mpr hx24),
        abs_of_pos (sub_pos.mpr hy42)] at h
      linarith
    obtain ⟨hx_ne, hx_set⟩ :=
      horiz_zeroSet_of_inter_pair h13.isHorizontalPair h24.isHorizontalPair hw heq
    have hf13 := (horizBisectorY_eq_clampVal_of_type ht13 h13.isHorizontalPair).elim
      (fun hm ↦ absurd h13 hm.1.not_isTypeHPlus) And.right
    have hf24 := (horizBisectorY_eq_clampVal_of_type ht24 h24.isHorizontalPair).elim
      (fun hm ↦ absurd h24 hm.1.not_isTypeHPlus) And.right
    let A := (c₁ 1 + c₃ 1 - c₁ 0 - c₃ 0) / 2 - (c₂ 1 + c₄ 1 - c₂ 0 - c₄ 0) / 2
    have hzero : {x : ℝ | A + (clampVal (c₁ 0) (c₃ 0) x - clampVal (c₂ 0) (c₄ 0) x) = 0} =
        {w₁ 0, w₂ 0} := by
      rw [← hx_set]; ext x; simp only [Set.mem_ofPred_eq]
      rw [hf13 x, hf24 x, min_eq_left hx13.le, max_eq_right hx13.le,
        min_eq_left hx24.le, max_eq_right hx24.le]
      dsimp only [A]; constructor <;> intro h <;> linarith
    rcases clampVal_bump_of_two_zeros hx24 hx13 hx_ne hzero with
        ⟨_, hL, _, hM⟩ | ⟨⟨hgt, _⟩, _, _, _⟩
    · rw [min_eq_right hx32.le] at hM
      have hc41 : c₄ 1 ≤ c₁ 1 := by dsimp only [A] at hM; linarith
      have hpk := hpeak hc41
      dsimp only [A] at hM; linarith
    · exact absurd hgt (not_lt.mpr (hx13.trans hx32).le)

private lemma vertMinus_two_pairs_false {a b c d : PlaneL1}
    (hm12 : IsTypeVMinus a b) (hm34 : IsTypeVMinus c d)
    (h1 : ∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector a b ∩ bisector c d = {z₁, z₂})
    (h2 : (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector a c ∩ bisector b d = {w₁, w₂}) ∨
          (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector a d ∩ bisector b c = {w₁, w₂})) : False := by
  have ordered : ∀ {p₁ q₁ p₂ q₂ : PlaneL1}, IsTypeVMinus p₁ q₁ → IsTypeVMinus p₂ q₂ →
      p₁ 0 < q₁ 0 → p₂ 0 < q₂ 0 →
      (∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) →
      ((∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector p₁ p₂ ∩ bisector q₁ q₂ = {w₁, w₂}) ∨
        (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector p₁ q₂ ∩ bisector q₁ p₂ = {w₁, w₂})) → False := by
    have step : ∀ {p₁ q₁ p₂ q₂ : PlaneL1}, IsTypeVMinus p₁ q₁ → IsTypeVMinus p₂ q₂ →
        p₁ 0 < q₁ 0 → p₂ 0 < q₂ 0 → p₂ 1 < p₁ 1 → q₂ 1 < q₁ 1 →
        p₂ 0 < q₁ 0 → p₁ 0 + q₁ 0 < p₂ 0 + q₂ 0 →
        (q₂ 1 ≤ p₁ 1 → p₂ 0 + q₂ 0 + p₂ 1 - q₂ 1 < p₁ 0 + q₁ 0 - p₁ 1 + q₁ 1) →
        ((∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector p₁ p₂ ∩ bisector q₁ q₂ = {w₁, w₂}) ∨
          (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector p₁ q₂ ∩ bisector q₁ p₂ = {w₁, w₂})) → False := by
      rintro p₁ q₁ p₂ q₂ hp1 hp2 hx1 hx2 hy31 hy42 hx32 hxsum hpeak
        (⟨w₁, w₂, hw, heq⟩ | ⟨w₁, w₂, hw, heq⟩)
      · exact false_of_vertMinus_and_pairB hx1 hx2 hy31 hy42 hx32 hxsum hpeak hw heq
      · exact false_of_vertMinus_and_pairA hp1 hp2 hx1 hx2 hy31 hy42 hw heq
    rintro p₁ q₁ p₂ q₂ hp1 hp2 hx1 hx2 ⟨z₁, z₂, hz, heq⟩ hsecond
    obtain ⟨_, _, hx14, hx32,
        ⟨h31, h42, _, _, hxsum, hpeak⟩ | ⟨h13, h24, _, _, hxsum, hpeak⟩⟩ :=
      vertMinus_pair_inter_props hp1 hp2 hx1 hx2 hz heq
    · exact step hp1 hp2 hx1 hx2 h31 h42 hx32 hxsum hpeak hsecond
    · refine step hp2 hp1 hx2 hx1 h13 h24 hx14 hxsum hpeak (hsecond.elim (fun ⟨w₁, w₂, hw, h⟩ ↦
        Or.inl ⟨w₁, w₂, hw, by rwa [bisector_comm p₂ p₁, bisector_comm q₂ q₁]⟩)
        (fun ⟨w₁, w₂, hw, h⟩ ↦ Or.inr ⟨w₁, w₂, hw, by
          rwa [Set.inter_comm, bisector_comm q₁ p₂, bisector_comm p₁ q₂] at h⟩))
  have hab : a 0 ≠ b 0 := sub_ne_zero.mp (abs_pos.mp (by
    have hm := hm12; rw [isTypeVMinus_iff] at hm
    linarith [hm.1, hm.2.1]))
  have hcd : c 0 ≠ d 0 := sub_ne_zero.mp (abs_pos.mp (by
    have hm := hm34; rw [isTypeVMinus_iff] at hm
    linarith [hm.1, hm.2.1]))
  rcases lt_or_gt_of_ne hab with hlt1 | hgt1 <;> rcases lt_or_gt_of_ne hcd with hlt2 | hgt2
  · exact ordered hm12 hm34 hlt1 hlt2 h1 h2
  · exact ordered hm12 hm34.symm hlt1 hgt2 (by simpa only [bisector_comm d c] using h1)
      (h2.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h))
  · exact ordered hm12.symm hm34 hgt1 hlt2 (by simpa only [bisector_comm b a] using h1)
      (h2.elim (fun ⟨w₁, w₂, hw, h⟩ ↦ Or.inr ⟨w₁, w₂, hw, by rwa [Set.inter_comm]⟩)
        (fun ⟨w₁, w₂, hw, h⟩ ↦ Or.inl ⟨w₁, w₂, hw, by rwa [Set.inter_comm]⟩))
  · exact ordered hm12.symm hm34.symm hgt1 hgt2
      (by simpa only [bisector_comm b a, bisector_comm d c] using h1)
      (h2.elim (fun ⟨w₁, w₂, hw, h⟩ ↦ Or.inl ⟨w₁, w₂, hw, by rwa [Set.inter_comm]⟩)
        (fun ⟨w₁, w₂, hw, h⟩ ↦ Or.inr ⟨w₁, w₂, hw, by rwa [Set.inter_comm]⟩))

private lemma false_of_two_pairs_two_inter {a b c d : PlaneL1}
    (h1 : ∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector a b ∩ bisector c d = {z₁, z₂})
    (h2 : ∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector a c ∩ bisector b d = {w₁, w₂}) : False := by
  have flip_vm : ∀ {p q : PlaneL1}, IsTypeVPlus p q →
      IsTypeVMinus (planeL1FlipY p) (planeL1FlipY q) := fun {p q} hp ↦ by
    simp only [isTypeVMinus_iff, planeL1FlipY_zero, planeL1FlipY_one]
    rw [isTypeVPlus_iff] at hp
    have h1' : |-p 1 - -q 1| = |p 1 - q 1| := by
      rw [show -p 1 - -q 1 = -(p 1 - q 1) by ring, abs_neg]
    rw [h1']; exact ⟨hp.1, hp.2.1, by nlinarith [hp.2.2]⟩
  obtain ⟨z₁, z₂, hz, heq⟩ := h1
  obtain ⟨ht12, ht34⟩ := isType1Pair_of_bisector_inter_two hz heq
  rcases subtype_eq_of_bisector_inter_pair ht12 ht34 hz heq with
      ⟨hm12, hm34⟩ | ⟨hp12, hp34⟩ | ⟨hm12, hm34⟩ | ⟨hp12, hp34⟩
  · exact vertMinus_two_pairs_false hm12 hm34 ⟨z₁, z₂, hz, heq⟩ (Or.inl h2)
  · have h1' := (linearIsometryEquiv_inter_pair_iff planeL1FlipY a b c d).mp ⟨z₁, z₂, hz, heq⟩
    have h2' := (linearIsometryEquiv_inter_pair_iff planeL1FlipY a c b d).mp h2
    exact vertMinus_two_pairs_false (flip_vm hp12) (flip_vm hp34) h1' (Or.inl h2')
  · have h1' := (linearIsometryEquiv_inter_pair_iff planeL1Swap a b c d).mp ⟨z₁, z₂, hz, heq⟩
    have h2' := (linearIsometryEquiv_inter_pair_iff planeL1Swap a c b d).mp h2
    exact vertMinus_two_pairs_false ((isTypeH_swap_iff a b).1.mp hm12)
      ((isTypeH_swap_iff c d).1.mp hm34) h1' (Or.inl h2')
  · have h1' := (linearIsometryEquiv_inter_pair_iff planeL1Swap a b c d).mp ⟨z₁, z₂, hz, heq⟩
    have h2' := (linearIsometryEquiv_inter_pair_iff planeL1Swap a c b d).mp h2
    obtain ⟨u₁, u₂, hu, hequ⟩ := h1'
    have h1'' := (linearIsometryEquiv_inter_pair_iff planeL1FlipY _ _ _ _).mp ⟨u₁, u₂, hu, hequ⟩
    have h2'' := (linearIsometryEquiv_inter_pair_iff planeL1FlipY _ _ _ _).mp h2'
    exact vertMinus_two_pairs_false (flip_vm ((isTypeH_swap_iff a b).2.mp hp12))
      (flip_vm ((isTypeH_swap_iff c d).2.mp hp34)) h1'' (Or.inl h2'')

/-- The three unordered pair-partition bisector intersections associated with `f : Fin 4 → PlaneL1`,
indexed by `Fin 3`. -/
@[expose] noncomputable def fourPtPartitionInter (f : Fin 4 → PlaneL1) : Fin 3 → Set PlaneL1
  | 0 => bisector (f 0) (f 1) ∩ bisector (f 2) (f 3)
  | 1 => bisector (f 0) (f 2) ∩ bisector (f 1) (f 3)
  | 2 => bisector (f 0) (f 3) ∩ bisector (f 1) (f 2)

/-- Definition unfolding for `fourPtPartitionInter`. -/
theorem fourPtPartitionInter_def (f : Fin 4 → PlaneL1) (p : Fin 3) :
    fourPtPartitionInter f p = match p with
      | 0 => bisector (f 0) (f 1) ∩ bisector (f 2) (f 3)
      | 1 => bisector (f 0) (f 2) ∩ bisector (f 1) (f 3)
      | 2 => bisector (f 0) (f 3) ∩ bisector (f 1) (f 2) := by
  fin_cases p <;> rfl

/-- Evaluation of `fourPtPartitionInter` at partition `0`. -/
@[simp] theorem fourPtPartitionInter_zero (f : Fin 4 → PlaneL1) :
    fourPtPartitionInter f 0 = bisector (f 0) (f 1) ∩ bisector (f 2) (f 3) := rfl

/-- Evaluation of `fourPtPartitionInter` at partition `1`. -/
@[simp] theorem fourPtPartitionInter_one (f : Fin 4 → PlaneL1) :
    fourPtPartitionInter f 1 = bisector (f 0) (f 2) ∩ bisector (f 1) (f 3) := rfl

/-- Evaluation of `fourPtPartitionInter` at partition `2`. -/
@[simp] theorem fourPtPartitionInter_two (f : Fin 4 → PlaneL1) :
    fourPtPartitionInter f 2 = bisector (f 0) (f 3) ∩ bisector (f 1) (f 2) := rfl

/-- Proposition 6: given four points `c₁, c₂, c₃, c₄` in
`PlaneL1`, no two of the three pair-partition bisector intersections both consist of two distinct
points. -/
theorem bisector_inter_two_points_at_most_one_four_pts (c₁ c₂ c₃ c₄ : PlaneL1) :
    ¬ ((∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector c₁ c₂ ∩ bisector c₃ c₄ = {z₁, z₂}) ∧
       (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector c₁ c₃ ∩ bisector c₂ c₄ = {w₁, w₂})) ∧
    ¬ ((∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector c₁ c₂ ∩ bisector c₃ c₄ = {z₁, z₂}) ∧
       (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector c₁ c₄ ∩ bisector c₂ c₃ = {w₁, w₂})) ∧
    ¬ ((∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector c₁ c₃ ∩ bisector c₂ c₄ = {z₁, z₂}) ∧
       (∃ w₁ w₂, w₁ ≠ w₂ ∧ bisector c₁ c₄ ∩ bisector c₂ c₃ = {w₁, w₂})) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ false_of_two_pairs_two_inter h1 h2,
    fun ⟨h1, h2⟩ ↦ false_of_two_pairs_two_inter (a := c₁) (b := c₂) (c := c₄) (d := c₃)
      (by simpa only [bisector_comm c₃ c₄] using h1) h2,
    fun ⟨h1, h2⟩ ↦ false_of_two_pairs_two_inter (a := c₁) (b := c₃) (c := c₄) (d := c₂)
      (by simpa only [bisector_comm c₂ c₄] using h1)
      (by simpa only [bisector_comm c₂ c₃] using h2)⟩

/-- Partition-counting form of Proposition 6: among the
three pair partitions of four points `f : Fin 4 → PlaneL1`, at most one yields a two-point
bisector intersection. -/
theorem card_filter_two_inter_partitions_le_one (f : Fin 4 → PlaneL1)
    [DecidablePred fun p : Fin 3 ↦
      ∃ z₁ z₂ : PlaneL1, z₁ ≠ z₂ ∧ fourPtPartitionInter f p = {z₁, z₂}] :
    (Finset.univ.filter fun p : Fin 3 ↦
      ∃ z₁ z₂ : PlaneL1, z₁ ≠ z₂ ∧ fourPtPartitionInter f p = {z₁, z₂}).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun p hp q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  have hprop := bisector_inter_two_points_at_most_one_four_pts (f 0) (f 1) (f 2) (f 3)
  rw [fourPtPartitionInter_def] at hp hq
  fin_cases p <;> fin_cases q <;> dsimp only at hp hq
  all_goals first | rfl | exact False.elim (hprop.1 ⟨hp, hq⟩) |
    exact False.elim (hprop.2.1 ⟨hp, hq⟩) | exact False.elim (hprop.2.2 ⟨hp, hq⟩) |
    exact False.elim (hprop.1 ⟨hq, hp⟩) | exact False.elim (hprop.2.1 ⟨hq, hp⟩) |
    exact False.elim (hprop.2.2 ⟨hq, hp⟩)

/-- Under finite intersections (e.g., from Lemma 2), at most one of the three pair partitions of
`f : Fin 4 → PlaneL1` satisfies `2 ≤ (fourPtPartitionInter f p).ncard`. -/
theorem card_filter_ncard_ge_two_partitions_le_one (f : Fin 4 → PlaneL1)
    (hfin : ∀ p : Fin 3, (fourPtPartitionInter f p).Finite)
    [DecidablePred fun p : Fin 3 ↦ 2 ≤ (fourPtPartitionInter f p).ncard] :
    (Finset.univ.filter fun p : Fin 3 ↦ 2 ≤ (fourPtPartitionInter f p).ncard).card ≤ 1 := by
  classical
  refine (Finset.card_le_card fun p hp ↦ ?_).trans (card_filter_two_inter_partitions_le_one f)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have hp_card : 1 < (hfin p).toFinset.card := by
    rwa [← Set.ncard_eq_toFinset_card (fourPtPartitionInter f p) (hfin p)]
  obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ := Finset.one_lt_card.mp hp_card
  have hz₁' : z₁ ∈ fourPtPartitionInter f p := (hfin p).mem_toFinset.mp hz₁
  have hz₂' : z₂ ∈ fourPtPartitionInter f p := (hfin p).mem_toFinset.mp hz₂
  have hle2 : ∀ a b c d : PlaneL1, fourPtPartitionInter f p = bisector a b ∩ bisector c d →
      (fourPtPartitionInter f p).ncard ≤ 2 := fun a b c d hEq ↦ by
    have hfin_ab : (bisector a b ∩ bisector c d).Finite := hEq ▸ hfin p
    obtain ⟨ht1, ht2⟩ := isType1Pair_of_finite_two_mem_bisector_inter hfin_ab hne
      (hEq ▸ hz₁') (hEq ▸ hz₂')
    rw [hEq]
    exact bisector_inter_ncard_le_two_of_finite ht1.isVerticalPair_or_isHorizontalPair
      ht2.isVerticalPair_or_isHorizontalPair hfin_ab
  have hle_two : (fourPtPartitionInter f p).ncard ≤ 2 := by
    fin_cases p
    · exact hle2 _ _ _ _ (fourPtPartitionInter_zero f)
    · exact hle2 _ _ _ _ (fourPtPartitionInter_one f)
    · exact hle2 _ _ _ _ (fourPtPartitionInter_two f)
  have heq2 : (hfin p).toFinset.card = 2 := by
    have hnc := Set.ncard_eq_toFinset_card (fourPtPartitionInter f p) (hfin p)
    omega
  obtain ⟨w₁, w₂, hw_ne, hfinset⟩ := Finset.card_eq_two.mp heq2
  refine ⟨w₁, w₂, hw_ne, ?_⟩
  have hcoe : ((hfin p).toFinset : Set PlaneL1) = fourPtPartitionInter f p := (hfin p).coe_toFinset
  rw [← hcoe, hfinset]
  simp only [Finset.coe_insert, Finset.coe_singleton]

/-- Candidate-indexed form of Proposition 6: given four
candidates `c₁, c₂, c₃, c₄` mapped by `f : C → PlaneL1`, no two pair partitions yield boundary
hypersurfaces intersecting in two distinct points. -/
theorem boundaryHypersurface_inter_two_points_at_most_one {C : Type*} (f : C → PlaneL1)
    (c₁ c₂ c₃ c₄ : C) :
    ¬ ((∃ z₁ z₂, z₁ ≠ z₂ ∧
          boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄ = {z₁, z₂}) ∧
       (∃ w₁ w₂, w₁ ≠ w₂ ∧
          boundaryHypersurface f c₁ c₃ ∩ boundaryHypersurface f c₂ c₄ = {w₁, w₂})) ∧
    ¬ ((∃ z₁ z₂, z₁ ≠ z₂ ∧
          boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄ = {z₁, z₂}) ∧
       (∃ w₁ w₂, w₁ ≠ w₂ ∧
          boundaryHypersurface f c₁ c₄ ∩ boundaryHypersurface f c₂ c₃ = {w₁, w₂})) ∧
    ¬ ((∃ z₁ z₂, z₁ ≠ z₂ ∧
          boundaryHypersurface f c₁ c₃ ∩ boundaryHypersurface f c₂ c₄ = {z₁, z₂}) ∧
       (∃ w₁ w₂, w₁ ≠ w₂ ∧
          boundaryHypersurface f c₁ c₄ ∩ boundaryHypersurface f c₂ c₃ = {w₁, w₂})) := by
  simp only [boundaryHypersurface_eq_bisector]
  exact bisector_inter_two_points_at_most_one_four_pts (f c₁) (f c₂) (f c₃) (f c₄)

private lemma bisector_inter_fin4_eq (g : Fin 4 → PlaneL1) (i j k l a b c d : Fin 4)
    (h : ((i = a ∧ j = b ∨ i = b ∧ j = a) ∧ (k = c ∧ l = d ∨ k = d ∧ l = c)) ∨
         ((i = c ∧ j = d ∨ i = d ∧ j = c) ∧ (k = a ∧ l = b ∨ k = b ∧ l = a))) :
    bisector (g i) (g j) ∩ bisector (g k) (g l) =
      bisector (g a) (g b) ∩ bisector (g c) (g d) := by
  rcases h with ⟨h1 | h1, h2 | h2⟩ | ⟨h1 | h1, h2 | h2⟩ <;>
    rcases h1 with ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩
  · rfl
  · rw [bisector_comm (g k) (g l)]
  · rw [bisector_comm (g i) (g j)]
  · rw [bisector_comm (g i) (g j), bisector_comm (g k) (g l)]
  · rw [Set.inter_comm]
  · rw [Set.inter_comm, bisector_comm (g k) (g l)]
  · rw [Set.inter_comm, bisector_comm (g i) (g j)]
  · rw [Set.inter_comm, bisector_comm (g i) (g j), bisector_comm (g k) (g l)]

private lemma bisector_inter_eq_fourPtPartitionInter (g : Fin 4 → PlaneL1) {i j k l : Fin 4}
    (huniv : ({i, j, k, l} : Finset (Fin 4)) = Finset.univ) :
    ∃ p : Fin 3,
      bisector (g i) (g j) ∩ bisector (g k) (g l) = fourPtPartitionInter g p ∧
      ((p = 0 ∧ ({({i, j} : Finset (Fin 4)), {k, l}} : Finset (Finset (Fin 4))) =
          {{0, 1}, {2, 3}}) ∨
       (p = 1 ∧ ({({i, j} : Finset (Fin 4)), {k, l}} : Finset (Finset (Fin 4))) =
          {{0, 2}, {1, 3}}) ∨
       (p = 2 ∧ ({({i, j} : Finset (Fin 4)), {k, l}} : Finset (Finset (Fin 4))) =
          {{0, 3}, {1, 2}})) := by
  have hcard : ({i, j, k, l} : Finset (Fin 4)).card = 4 := by
    rw [huniv]; exact Finset.card_fin 4
  have hne3 : ∀ a b c : Fin 4, ({a, b, c} : Finset (Fin 4)).card ≠ 4 := fun a b c h ↦ by
    have h1 : ({a, b, c} : Finset (Fin 4)).card ≤ ({b, c} : Finset (Fin 4)).card + 1 :=
      Finset.card_insert_le a {b, c}
    have h2 : ({b, c} : Finset (Fin 4)).card ≤ ({c} : Finset (Fin 4)).card + 1 :=
      Finset.card_insert_le b {c}
    simp only [Finset.card_singleton] at h2
    omega
  have hij : i ≠ j := by
    rintro rfl
    rw [show ({i, i, k, l} : Finset (Fin 4)) = {i, k, l} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at hcard
    exact hne3 i k l hcard
  have hik : i ≠ k := by
    rintro rfl
    rw [show ({i, j, i, l} : Finset (Fin 4)) = {i, j, l} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at hcard
    exact hne3 i j l hcard
  have hil : i ≠ l := by
    rintro rfl
    rw [show ({i, j, k, i} : Finset (Fin 4)) = {i, j, k} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at hcard
    exact hne3 i j k hcard
  have hjk : j ≠ k := by
    rintro rfl
    rw [show ({i, j, j, l} : Finset (Fin 4)) = {i, j, l} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at hcard
    exact hne3 i j l hcard
  have hjl : j ≠ l := by
    rintro rfl
    rw [show ({i, j, k, j} : Finset (Fin 4)) = {i, j, k} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at hcard
    exact hne3 i j k hcard
  have hkl : k ≠ l := by
    rintro rfl
    rw [show ({i, j, k, k} : Finset (Fin 4)) = {i, j, k} by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at hcard
    exact hne3 i j k hcard
  fin_cases i
  all_goals fin_cases j
  all_goals try exact absurd rfl hij
  all_goals fin_cases k
  all_goals try (first | exact absurd rfl hik | exact absurd rfl hjk)
  all_goals fin_cases l
  all_goals first
    | exact absurd rfl hil
    | exact absurd rfl hjl
    | exact absurd rfl hkl
    | exact ⟨0, ⟨by
        rw [fourPtPartitionInter_zero]
        exact bisector_inter_fin4_eq g _ _ _ _ 0 1 2 3 (by decide), Or.inl ⟨rfl, by decide⟩⟩⟩
    | exact ⟨1, ⟨by
        rw [fourPtPartitionInter_one]
        exact bisector_inter_fin4_eq g _ _ _ _ 0 2 1 3 (by decide),
        Or.inr (Or.inl ⟨rfl, by decide⟩)⟩⟩
    | exact ⟨2, ⟨by
        rw [fourPtPartitionInter_two]
        exact bisector_inter_fin4_eq g _ _ _ _ 0 3 1 2 (by decide),
        Or.inr (Or.inr ⟨rfl, by decide⟩)⟩⟩

/-- General unordered pair-partition form of Proposition 6:
for any four candidates `c : Fin 4 → C` mapped by `f : C → PlaneL1`, distinct pair-partitions
`{{i₁, j₁}, {k₁, l₁}} ≠ {{i₂, j₂}, {k₂, l₂}}` with `{i₁, j₁, k₁, l₁} = {i₂, j₂, k₂, l₂} = univ`
cannot both yield boundary hypersurface intersections consisting of two distinct points. -/
theorem not_two_inter_distinct_pair_partitions {C : Type*} (f : C → PlaneL1) (c : Fin 4 → C)
    {i₁ j₁ k₁ l₁ i₂ j₂ k₂ l₂ : Fin 4}
    (hu₁ : ({i₁, j₁, k₁, l₁} : Finset (Fin 4)) = Finset.univ)
    (hu₂ : ({i₂, j₂, k₂, l₂} : Finset (Fin 4)) = Finset.univ)
    (hne : ({({i₁, j₁} : Finset (Fin 4)), {k₁, l₁}} : Finset (Finset (Fin 4))) ≠
      {{i₂, j₂}, {k₂, l₂}})
    (h₁ : ∃ z₁ z₂, z₁ ≠ z₂ ∧
      boundaryHypersurface f (c i₁) (c j₁) ∩ boundaryHypersurface f (c k₁) (c l₁) = {z₁, z₂})
    (h₂ : ∃ w₁ w₂, w₁ ≠ w₂ ∧
      boundaryHypersurface f (c i₂) (c j₂) ∩ boundaryHypersurface f (c k₂) (c l₂) = {w₁, w₂}) :
    False := by
  classical
  simp only [boundaryHypersurface_eq_bisector] at h₁ h₂
  let g : Fin 4 → PlaneL1 := fun m ↦ f (c m)
  obtain ⟨p₁, heq₁, hc₁⟩ := bisector_inter_eq_fourPtPartitionInter g hu₁
  obtain ⟨p₂, heq₂, hc₂⟩ := bisector_inter_eq_fourPtPartitionInter g hu₂
  have hp_ne : p₁ ≠ p₂ := by
    rintro rfl
    rcases hc₁ with ⟨hp1, hs₁⟩ | ⟨hp1, hs₁⟩ | ⟨hp1, hs₁⟩ <;>
      rcases hc₂ with ⟨hp2, hs₂⟩ | ⟨hp2, hs₂⟩ | ⟨hp2, hs₂⟩
    all_goals first
      | exact absurd (hp1.symm.trans hp2) (by decide)
      | exact hne (hs₁.trans hs₂.symm)
  have h1' : p₁ ∈ Finset.univ.filter fun p : Fin 3 ↦
      ∃ z₁ z₂ : PlaneL1, z₁ ≠ z₂ ∧ fourPtPartitionInter g p = {z₁, z₂} :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [← heq₁] using h₁⟩
  have h2' : p₂ ∈ Finset.univ.filter fun p : Fin 3 ↦
      ∃ z₁ z₂ : PlaneL1, z₁ ≠ z₂ ∧ fourPtPartitionInter g p = {z₁, z₂} :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [← heq₂] using h₂⟩
  exact hp_ne (Finset.card_le_one.mp (card_filter_two_inter_partitions_le_one g) p₁ h1' p₂ h2')

end Papers.arxiv_2202_03185
