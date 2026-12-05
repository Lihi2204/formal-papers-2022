module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerold Jäger, Frank Drewes, "Optimal
   Strategies for Static Black-Peg AB Game With Two and Three Pegs", arXiv:2210.04652 (v1),
   https://arxiv.org/abs/2210.04652v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2210_04652.ThreePegsNormalForms

/-!
# Structural Optimality Lemmas for Three Pegs

This file formalizes the upper bounds on the combined count of `(1, 1, ≥2)`-, `(1, ≥2, 1)`-, and
`(≥2, 1, 1)`-questions (`twoOneQuestions`) for feasible strategies in the Static Black-Peg AB Game
with `p = 3` pegs and `c ≥ 5` colors, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_04652.lem4a_card_twoOne_le_three_of_has_111`,
  `Papers.arxiv_2210_04652.lem4b_card_twoOne_le_three_of_all_missing`: upper bound of `3` on
  `twoOneQuestions` in the presence of a `(1, 1, 1)`-question or missing colors on all three pegs.
* `Papers.arxiv_2210_04652.lem5a_card_twoOne_le_six_of_no_111`,
  `Papers.arxiv_2210_04652.lem5b_card_twoOne_le_five_of_no_111_and_two_missing`: upper bounds of
  `6` and `5` on `twoOneQuestions` when no `(1, 1, 1)`-question occurs.

## Source correspondence

* Section 4.3 (`\label{ssec-three-pegs-opt}`, Lemma 4 `\label{lem4}`, `\label{item4a}`–
  `\label{item4b}`): `lem4a_card_twoOne_le_three_of_has_111`,
  `lem4b_card_twoOne_le_three_of_all_missing`.
* Section 4.3 (Lemma 5 `\label{lem5}`, `\label{item5a}`–`\label{item5b}`):
  `lem5a_card_twoOne_le_six_of_no_111`, `lem5b_card_twoOne_le_five_of_no_111_and_two_missing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_04652

private lemma three_1Star1_pinned {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {q₁ q₂ q₃ : Codeword 3 c} (hq₁ : q₁ ∈ typedQuestions S spec1Star1)
    (hq₂ : q₂ ∈ typedQuestions S spec1Star1) (hq₃ : q₃ ∈ typedQuestions S spec1Star1)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃ (r₂ r₃ : Codeword 3 c) (u v w : Fin c),
      ({q₂, q₃} : Finset (Codeword 3 c)) = {r₂, r₃} ∧ r₂ ≠ r₃ ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        q₁ 0 = u ∧ q₁ 2 = v ∧ r₂ 0 = v ∧ r₂ 2 = w ∧ r₃ 0 = w ∧ r₃ 2 = u := by
  obtain ⟨r₂, r₃, u, v, w, hpair, hr23, huv, huw, hvw, h10, h11, h20, h21, h30, h31⟩ :=
    three_11Star_pinned hc ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
      (q₁ := permutePegs perm1Star1 q₁) (q₂ := permutePegs perm1Star1 q₂)
      (q₃ := permutePegs perm1Star1 q₃)
      (by simpa using mem_typedQuestions_iff.mp hq₁)
      (by simpa using mem_typedQuestions_iff.mp hq₂)
      (by simpa using mem_typedQuestions_iff.mp hq₃)
      ((permutePegs_injective perm1Star1).ne h12)
      ((permutePegs_injective perm1Star1).ne h13)
      ((permutePegs_injective perm1Star1).ne h23)
  refine ⟨permutePegs perm1Star1.symm r₂, permutePegs perm1Star1.symm r₃, u, v, w, ?_,
    (permutePegs_injective _).ne hr23, huv, huw, hvw,
    by simpa using h10, by simpa using h11,
    by simpa [perm1Star1_symm] using h20, by simpa [perm1Star1_symm] using h21,
    by simpa [perm1Star1_symm] using h30, by simpa [perm1Star1_symm] using h31⟩
  have hmap := congrArg (Finset.map ⟨permutePegs perm1Star1.symm,
    permutePegs_injective perm1Star1.symm⟩) hpair
  simpa using hmap

/-! ### Lemma 4: Two-Peg Multiplicity-One Bounds in the Presence of `(1, 1, 1)` or Missing Colors -/

private lemma ne_of_disjoint_typed {c : ℕ} {S : Strategy 3 c}
    {spec₁ spec₂ : Fin 3 → PegSpec} {q₁ q₂ : Codeword 3 c}
    (hd : Disjoint (typedQuestions S spec₁) (typedQuestions S spec₂))
    (h₁ : q₁ ∈ typedQuestions S spec₁) (h₂ : q₂ ∈ typedQuestions S spec₂) : q₁ ≠ q₂ :=
  fun h ↦ Finset.disjoint_left.mp hd h₁ (h ▸ h₂)

private lemma lem4a_not_two_two {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {Q₁ : Codeword 3 c} (hQ₁ : Q₁ ∈ typedQuestions S spec111)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 2 ≤ (typedQuestions S spec1Ge21).card) : False := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h12
  obtain ⟨q₂, q₃, hq23, rfl⟩ := Finset.card_eq_two.mp hc₁
  obtain ⟨T₂, hT₂, hc₂⟩ := Finset.exists_subset_card_eq h13
  obtain ⟨q₄, q₅, hq45, rfl⟩ := Finset.card_eq_two.mp hc₂
  have hq₂ : q₂ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp)
  have hq₃ : q₃ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp)
  have hq₄ : q₄ ∈ typedQuestions S spec1Ge21 := hT₂ (by simp)
  have hq₅ : q₅ ∈ typedQuestions S spec1Ge21 := hT₂ (by simp)
  obtain ⟨R₂, R₃, u₀, u₁, u₂, hR23_eq, _, hu01, hu02, hu12, h10, h11, _, _, h30, h31⟩ :=
    three_11Star_pinned hc hS (subset_11Star_of_111 S hQ₁)
      (subset_11Star_of_11Ge2 S hq₂) (subset_11Star_of_11Ge2 S hq₃)
      (ne_of_disjoint_typed (disjoint_typedQuestions_111_11Ge2 S) hQ₁ hq₂)
      (ne_of_disjoint_typed (disjoint_typedQuestions_111_11Ge2 S) hQ₁ hq₃) hq23
  obtain ⟨R₄, R₅, v₀, v₁, v₂, hR45_eq, _, hv01, hv02, hv12, h10', h12', _, _, h50, h52⟩ :=
    three_1Star1_pinned hc hS (subset_1Star1_of_111 S hQ₁)
      (subset_1Star1_of_1Ge21 S hq₄) (subset_1Star1_of_1Ge21 S hq₅)
      (ne_of_disjoint_typed (disjoint_typedQuestions_111_1Ge21 S) hQ₁ hq₄)
      (ne_of_disjoint_typed (disjoint_typedQuestions_111_1Ge21 S) hQ₁ hq₅) hq45
  have hR₃ : R₃ ∈ typedQuestions S spec11Ge2 := hT₁ (by rw [hR23_eq]; simp)
  have hR₅ : R₅ ∈ typedQuestions S spec1Ge21 := hT₂ (by rw [hR45_eq]; simp)
  have hv₀ : v₀ = u₀ := h10'.symm.trans h10; subst hv₀
  have hR35_ne := ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hR₃ hR₅
  have hu2_ne_v2 : u₂ ≠ v₂ := h30 ▸ h50 ▸ ne_of_typed_exact_one (i := 0) hR₃ hR₅ hR35_ne rfl
  have hz3_ne_v0 : R₃ 2 ≠ v₀ := h52 ▸ ne_of_typed_ge_two_exact_one (i := 2) hR₃ hR₅ rfl rfl
  have hz3_ne_v1 : R₃ 2 ≠ v₁ := h12' ▸ ne_of_typed_ge_two_exact_one (i := 2) hR₃ hQ₁ rfl rfl
  have hy5_ne_u1 : R₅ 1 ≠ u₁ := h11 ▸ ne_of_typed_ge_two_exact_one (i := 1) hR₅ hQ₁ rfl rfl
  have hy5_ne_v0 : R₅ 1 ≠ v₀ := h31 ▸ ne_of_typed_ge_two_exact_one (i := 1) hR₅ hR₃ rfl rfl
  exact collide3 hS (q₁ := Q₁) (q₂ := R₃) (q₃ := R₅)
    (avoids_of_typed (by simp) hR₃ rfl h30.symm) (avoids_of_typed (by simp) hR₅ rfl h50.symm)
    (avoids_of_typed (by simp) hQ₁ rfl h11.symm) (avoids_of_typed (by simp) hR₃ rfl h31.symm)
    (avoids_of_typed (by simp) hR₅ rfl h52.symm) (avoids_of_typed (by simp) hQ₁ rfl h12'.symm)

private lemma lem4a_not_two_one_one {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {Q₁ Q₄ Q₅ : Codeword 3 c} (hQ₁ : Q₁ ∈ typedQuestions S spec111)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    (hQ₄ : Q₄ ∈ typedQuestions S spec1Ge21) (hQ₅ : Q₅ ∈ typedQuestions S specGe211) : False := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h12
  obtain ⟨q₂, q₃, hq23, rfl⟩ := Finset.card_eq_two.mp hc₁
  have hq₂ : q₂ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp)
  have hq₃ : q₃ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp)
  obtain ⟨R₂, R₃, u₀, u₁, u₂, hR23_eq, _, hu01, hu02, hu12, h10, h11, h20, h21, h30, h31⟩ :=
    three_11Star_pinned hc hS (subset_11Star_of_111 S hQ₁)
      (subset_11Star_of_11Ge2 S hq₂) (subset_11Star_of_11Ge2 S hq₃)
      (ne_of_disjoint_typed (disjoint_typedQuestions_111_11Ge2 S) hQ₁ hq₂)
      (ne_of_disjoint_typed (disjoint_typedQuestions_111_11Ge2 S) hQ₁ hq₃) hq23
  have hR₂ : R₂ ∈ typedQuestions S spec11Ge2 := hT₁ (by rw [hR23_eq]; simp)
  have hR₃ : R₃ ∈ typedQuestions S spec11Ge2 := hT₁ (by rw [hR23_eq]; simp)
  let b := Q₁ 2; let x₄ := Q₄ 0; let d := Q₄ 2; let a := Q₅ 1; let e := Q₅ 2
  have hQ14 := ne_of_disjoint_typed (disjoint_typedQuestions_111_1Ge21 S) hQ₁ hQ₄
  have hQ15 := ne_of_disjoint_typed (disjoint_typedQuestions_111_Ge211 S) hQ₁ hQ₅
  have hQ45 := ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₄ hQ₅
  have hR24 := ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hR₂ hQ₄
  have hR34 := ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hR₃ hQ₄
  have hR25 := ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hR₂ hQ₅
  have hR35 := ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hR₃ hQ₅
  have hx4_u0 : x₄ ≠ u₀ := h10 ▸ ne_of_typed_exact_one (i := 0) hQ₄ hQ₁ hQ14.symm rfl
  have hx4_u1 : x₄ ≠ u₁ := h20 ▸ ne_of_typed_exact_one (i := 0) hQ₄ hR₂ hR24.symm rfl
  have hx4_u2 : x₄ ≠ u₂ := h30 ▸ ne_of_typed_exact_one (i := 0) hQ₄ hR₃ hR34.symm rfl
  have ha_u0 : a ≠ u₀ := h31 ▸ ne_of_typed_exact_one (i := 1) hQ₅ hR₃ hR35.symm rfl
  have ha_u1 : a ≠ u₁ := h11 ▸ ne_of_typed_exact_one (i := 1) hQ₅ hQ₁ hQ15.symm rfl
  have ha_u2 : a ≠ u₂ := h21 ▸ ne_of_typed_exact_one (i := 1) hQ₅ hR₂ hR25.symm rfl
  have hb_d : b ≠ d := ne_of_typed_exact_one (i := 2) hQ₁ hQ₄ hQ14 rfl
  have hb_e : b ≠ e := ne_of_typed_exact_one (i := 2) hQ₁ hQ₅ hQ15 rfl
  have hd_e : d ≠ e := ne_of_typed_exact_one (i := 2) hQ₄ hQ₅ hQ45 rfl
  have hb_u0 : b ≠ u₀ := h10 ▸ Q₁.injective.ne (by decide)
  have hb_u1 : b ≠ u₁ := h11 ▸ Q₁.injective.ne (by decide)
  have hx4_d : x₄ ≠ d := Q₄.injective.ne (by decide)
  have ha_e : a ≠ e := Q₅.injective.ne (by decide)
  have h50_u0 : Q₅ 0 ≠ u₀ := h10 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hQ₁ rfl rfl
  have h50_u1 : Q₅ 0 ≠ u₁ := h20 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hR₂ rfl rfl
  have h50_u2 : Q₅ 0 ≠ u₂ := h30 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hR₃ rfl rfl
  have h50_x4 : Q₅ 0 ≠ x₄ := ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hQ₄ rfl rfl
  have h41_u0 : Q₄ 1 ≠ u₀ := h31 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hR₃ rfl rfl
  have h41_u1 : Q₄ 1 ≠ u₁ := h11 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hQ₁ rfl rfl
  have h41_u2 : Q₄ 1 ≠ u₂ := h21 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hR₂ rfl rfl
  have h41_a : Q₄ 1 ≠ a := ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hQ₅ rfl rfl
  have h22_b : R₂ 2 ≠ b := ne_of_typed_ge_two_exact_one (i := 2) hR₂ hQ₁ rfl rfl
  have h22_d : R₂ 2 ≠ d := ne_of_typed_ge_two_exact_one (i := 2) hR₂ hQ₄ rfl rfl
  have h22_e : R₂ 2 ≠ e := ne_of_typed_ge_two_exact_one (i := 2) hR₂ hQ₅ rfl rfl
  have h32_b : R₃ 2 ≠ b := ne_of_typed_ge_two_exact_one (i := 2) hR₃ hQ₁ rfl rfl
  have h32_d : R₃ 2 ≠ d := ne_of_typed_ge_two_exact_one (i := 2) hR₃ hQ₄ rfl rfl
  have h32_e : R₃ 2 ≠ e := ne_of_typed_ge_two_exact_one (i := 2) hR₃ hQ₅ rfl rfl
  have hbd_or : b = x₄ ∨ d = u₀ := by
    by_contra hnot; push Not at hnot
    refine lem2b_not_areDisjointInPegs_1Star1 hc hS (subset_1Star1_of_111 S hQ₁)
      (subset_1Star1_of_1Ge21 S hQ₄) fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact h10 ▸ hx4_u0.symm
    · exact h10 ▸ hnot.2.symm
    · exact hnot.1
    · exact hb_d
  have hea_or : e = u₁ ∨ a = b := by
    by_contra hnot; push Not at hnot
    refine lem2b_not_areDisjointInPegs_Star11 hc hS (subset_Star11_of_111 S hQ₁)
      (subset_Star11_of_Ge211 S hQ₅) fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact h11 ▸ ha_u1.symm
    · exact h11 ▸ hnot.1.symm
    · exact hnot.2.symm
    · exact hb_e
  by_cases hab : a = b
  · by_cases hbx : b = x₄
    · have hax : a = x₄ := hab.trans hbx
      by_cases hd2 : d = u₂
      · exact collide3 hS (q₁ := R₂) (q₂ := Q₄) (q₃ := Q₅)
          (avoids_of_typed (by simp) hR₂ rfl h20.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
          (avoids_of_typed (by simp) hQ₅ rfl hax.symm) (avoids_of_typed (by simp) hR₂ rfl h21.symm)
          (avoids_of_typed (by simp) hQ₄ rfl hd2.symm) (avoids_of_typed (by simp) hQ₅ rfl rfl)
      · by_cases he0 : e = u₀
        · exact collide3 hS (q₁ := Q₁) (q₂ := Q₄) (q₃ := Q₅)
            (avoids_of_typed (by simp) hQ₁ rfl h10.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
            (avoids_of_typed (by simp) hQ₅ rfl hax.symm)
            (avoids_of_typed (by simp) hQ₁ rfl h11.symm)
            (avoids_of_typed (by simp) hQ₄ rfl rfl) (avoids_of_typed (by simp) hQ₅ rfl he0.symm)
        · exact collide3 hS (q₁ := R₃) (q₂ := Q₄) (q₃ := Q₅)
            (avoids_of_typed (by simp) hR₃ rfl h30.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
            (avoids_of_typed (by simp) hQ₅ rfl hax.symm)
            (avoids_of_typed (by simp) hR₃ rfl h31.symm)
            (avoids_of_typed (by simp) hQ₄ rfl rfl) (avoids_of_typed (by simp) hQ₅ rfl rfl)
    · have hd0 : d = u₀ := hbd_or.resolve_left hbx
      exact collide3 hS (q₁ := Q₁) (q₂ := R₃) (q₃ := Q₄)
        (avoids_of_typed (by simp) hR₃ rfl h30.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
        (avoids_of_typed (by simp) hQ₁ rfl h11.symm) (avoids_of_typed (by simp) hR₃ rfl h31.symm)
        (avoids_of_typed (by simp) hQ₄ rfl hd0.symm) (avoids_of_typed (by simp) hQ₁ rfl hab)
  · have he1 : e = u₁ := hea_or.resolve_right hab
    by_cases hbx : b = x₄
    · exact collide3 hS (q₁ := Q₁) (q₂ := R₂) (q₃ := Q₅)
        (avoids_of_typed (by simp) hQ₁ rfl h10.symm) (avoids_of_typed (by simp) hR₂ rfl h20.symm)
        (avoids_of_typed (by simp) hR₂ rfl h21.symm) (avoids_of_typed (by simp) hQ₅ rfl rfl)
        (avoids_of_typed (by simp) hQ₅ rfl he1.symm) (avoids_of_typed (by simp) hQ₁ rfl hbx.symm)
    · have hd0 : d = u₀ := hbd_or.resolve_left hbx
      exact collide3 hS (q₁ := R₃) (q₂ := Q₄) (q₃ := Q₅)
        (avoids_of_typed (by simp) hR₃ rfl h30.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
        (avoids_of_typed (by simp) hQ₅ rfl rfl) (avoids_of_typed (by simp) hR₃ rfl h31.symm)
        (avoids_of_typed (by simp) hQ₄ rfl hd0.symm) (avoids_of_typed (by simp) hQ₅ rfl he1.symm)

private lemma lem4a_not_two_one_one_card {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h111 : (typedQuestions S spec111).Nonempty)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 1 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 1 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨Q₁, hQ₁⟩ := h111
  obtain ⟨Q₄, hQ₄⟩ := Finset.one_le_card.mp h13
  obtain ⟨Q₅, hQ₅⟩ := Finset.one_le_card.mp h23
  exact lem4a_not_two_one_one hc hS hQ₁ h12 hQ₄ hQ₅

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains at least one `(1, 1, 1)`-question, then it
contains at most three questions in `twoOneQuestions S`. -/
theorem lem4a_card_twoOne_le_three_of_has_111 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h111 : (typedQuestions S spec111).Nonempty) :
    (twoOneQuestions S).card ≤ 3 := by
  have hpos : 1 ≤ (typedQuestions S spec111).card := Finset.one_le_card.mpr h111
  have h12_le := lem2e_card_11Star_le_three hc hS
  rw [typedQuestions_spec11Star_eq_union,
    Finset.card_union_of_disjoint (disjoint_typedQuestions_111_11Ge2 S)] at h12_le
  have h13_le := lem2e_card_1Star1_le_three hc hS
  rw [typedQuestions_spec1Star1_eq_union,
    Finset.card_union_of_disjoint (disjoint_typedQuestions_111_1Ge21 S)] at h13_le
  have h23_le := lem2e_card_Star11_le_three hc hS
  rw [typedQuestions_specStar11_eq_union,
    Finset.card_union_of_disjoint (disjoint_typedQuestions_111_Ge211 S)] at h23_le
  by_contra hlt; rw [card_twoOneQuestions_eq] at hlt
  obtain ⟨Q₁, hQ₁⟩ := h111
  have hS₁ := (isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS
  have hS₂ := (isFeasible_permutePegsStrategy_iff permStar11.symm S).mpr hS
  have hQ₁_1 : permutePegs permStar11 Q₁ ∈
      typedQuestions (permutePegsStrategy permStar11 S) spec111 := by
    simpa [spec111_comp] using mem_typedQuestions_iff.mp hQ₁
  have hQ₁_2 : permutePegs permStar11.symm Q₁ ∈
      typedQuestions (permutePegsStrategy permStar11.symm S) spec111 := by
    simpa [spec111_comp] using mem_typedQuestions_iff.mp hQ₁
  have hn_220 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧
      2 ≤ (typedQuestions S spec1Ge21).card) := fun ⟨a, b⟩ ↦ lem4a_not_two_two hc hS hQ₁ a b
  have hn_202 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧
      2 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b⟩ ↦
    lem4a_not_two_two hc hS₁ hQ₁_1 (by simpa using b) (by simpa using a)
  have hn_022 : ¬ (2 ≤ (typedQuestions S spec1Ge21).card ∧
      2 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b⟩ ↦
    lem4a_not_two_two hc hS₂ hQ₁_2 (by simpa using a) (by simpa using b)
  have hn_211 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧
      1 ≤ (typedQuestions S spec1Ge21).card ∧ 1 ≤ (typedQuestions S specGe211).card) :=
    fun ⟨a, b, d⟩ ↦ lem4a_not_two_one_one_card hc hS ⟨Q₁, hQ₁⟩ a b d
  have hn_121 : ¬ (1 ≤ (typedQuestions S spec11Ge2).card ∧
      2 ≤ (typedQuestions S spec1Ge21).card ∧ 1 ≤ (typedQuestions S specGe211).card) :=
    fun ⟨a, b, d⟩ ↦ lem4a_not_two_one_one_card hc hS₂ ⟨_, hQ₁_2⟩
      (by simpa using b) (by simpa using d) (by simpa using a)
  have hn_112 : ¬ (1 ≤ (typedQuestions S spec11Ge2).card ∧
      1 ≤ (typedQuestions S spec1Ge21).card ∧ 2 ≤ (typedQuestions S specGe211).card) :=
    fun ⟨a, b, d⟩ ↦ lem4a_not_two_one_one_card hc hS₁ ⟨_, hQ₁_1⟩
      (by simpa using d) (by simpa using a) (by simpa using b)
  omega

private lemma lem4b_missing_ne_of_two_two {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) {m₀ m₁ m₂ : Fin c}
    (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1) (hm₂ : m₂ ∈ missingColors S 2)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 2 ≤ (typedQuestions S spec1Ge21).card) :
    m₀ ≠ m₁ ∧ m₀ ≠ m₂ ∧ m₁ ≠ m₂ := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h12
  obtain ⟨T₂, hT₂, hc₂⟩ := Finset.exists_subset_card_eq h13
  obtain ⟨σ₁, r₁, _, hTeq₁, _, hσ₁1, hr₁0, _, _, _⟩ :=
    lem2g_two_11Star_normal_form hc hS (hT₁.trans (subset_11Star_of_11Ge2 S)) hc₁ hm₀ hm₁
  obtain ⟨σ₂, w₁, _, hTeq₂, _, hσ₂2, hw₁0, _, _, _⟩ :=
    lem2g_two_1Star1_normal_form hc hS (hT₂.trans (subset_1Star1_of_1Ge21 S)) hc₂ hm₀ hm₂
  have hr₁ : r₁ ∈ typedQuestions S spec11Ge2 := hT₁ (by rw [hTeq₁]; simp)
  have hw₁ : w₁ ∈ typedQuestions S spec1Ge21 := hT₂ (by rw [hTeq₂]; simp)
  have hr₁0_eq : r₁ 0 = m₁ := σ₁.injective (by simpa using hr₁0.trans hσ₁1.symm)
  have hw₁0_eq : w₁ 0 = m₂ := σ₂.injective (by simpa using hw₁0.trans hσ₂2.symm)
  exact ⟨(lem2f_missing_ne_and_mem hc hS (subset_11Star_of_11Ge2 S hr₁) hm₀ hm₁).1,
    (lem2f_missing_ne_and_mem_1Star1 hc hS (subset_1Star1_of_1Ge21 S hw₁) hm₀ hm₂).1,
    hr₁0_eq ▸ hw₁0_eq ▸ ne_of_typed_exact_one (i := 0) hr₁ hw₁
      (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hr₁ hw₁) rfl⟩

/-- If a feasible `3`-peg strategy (`c ≥ 5`) has at least one missing color on every peg, then it
contains at most three questions in `twoOneQuestions S`. -/
theorem lem4b_card_twoOne_le_three_of_all_missing {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (hmiss : ∀ i : Fin 3, (missingColors S i).Nonempty) :
    (twoOneQuestions S).card ≤ 3 := by
  by_contra hlt
  obtain ⟨m₀, hm₀⟩ := hmiss 0; obtain ⟨m₁, hm₁⟩ := hmiss 1; obtain ⟨m₂, hm₂⟩ := hmiss 2
  have h12_le : (typedQuestions S spec11Ge2).card ≤ 2 := by
    by_contra h; have h3 : 3 ≤ (typedQuestions S spec11Star).card := by
      have := Finset.card_le_card (subset_11Star_of_11Ge2 S); omega
    rcases lem2d_three_11Star_exists_full_peg hc hS h3 with he | he <;> simp_all
  have h13_le : (typedQuestions S spec1Ge21).card ≤ 2 := by
    by_contra h; have h3 : 3 ≤ (typedQuestions S spec1Star1).card := by
      have := Finset.card_le_card (subset_1Star1_of_1Ge21 S); omega
    rcases lem2d_three_1Star1_exists_full_peg hc hS h3 with he | he <;> simp_all
  have h23_le : (typedQuestions S specGe211).card ≤ 2 := by
    by_contra h; have h3 : 3 ≤ (typedQuestions S specStar11).card := by
      have := Finset.card_le_card (subset_Star11_of_Ge211 S); omega
    rcases lem2d_three_Star11_exists_full_peg hc hS h3 with he | he <;> simp_all
  have hsum : 4 ≤ (typedQuestions S spec11Ge2).card + (typedQuestions S spec1Ge21).card +
      (typedQuestions S specGe211).card := by rw [← card_twoOneQuestions_eq]; omega
  have hdist : m₀ ≠ m₁ ∧ m₀ ≠ m₂ ∧ m₁ ≠ m₂ := by
    by_cases hp12 : 1 ≤ (typedQuestions S spec11Ge2).card
    · by_cases hp13 : 1 ≤ (typedQuestions S spec1Ge21).card
      · by_cases hp23 : 1 ≤ (typedQuestions S specGe211).card
        · obtain ⟨q₁, hq₁⟩ := Finset.one_le_card.mp hp12
          obtain ⟨q₂, hq₂⟩ := Finset.one_le_card.mp hp13
          obtain ⟨q₃, hq₃⟩ := Finset.one_le_card.mp hp23
          exact ⟨(lem2f_missing_ne_and_mem hc hS (subset_11Star_of_11Ge2 S hq₁) hm₀ hm₁).1,
            (lem2f_missing_ne_and_mem_1Star1 hc hS (subset_1Star1_of_1Ge21 S hq₂) hm₀ hm₂).1,
            (lem2f_missing_ne_and_mem_Star11 hc hS (subset_Star11_of_Ge211 S hq₃) hm₁ hm₂).1⟩
        · exact lem4b_missing_ne_of_two_two hc hS hm₀ hm₁ hm₂ (by omega) (by omega)
      · have hd := lem4b_missing_ne_of_two_two hc
          ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
          (by simpa using hm₁) (by simpa using hm₂) (by simpa using hm₀)
          (by simpa using (by omega : 2 ≤ (typedQuestions S specGe211).card))
          (by simpa using (by omega : 2 ≤ (typedQuestions S spec11Ge2).card))
        exact ⟨hd.2.1.symm, hd.2.2.symm, hd.1⟩
    · have hd := lem4b_missing_ne_of_two_two hc
        ((isFeasible_permutePegsStrategy_iff permStar11.symm S).mpr hS)
        (by simpa using hm₂) (by simpa using hm₀) (by simpa using hm₁)
        (by simpa using (by omega : 2 ≤ (typedQuestions S spec1Ge21).card))
        (by simpa using (by omega : 2 ≤ (typedQuestions S specGe211).card))
      exact ⟨hd.2.2, hd.1.symm, hd.2.1.symm⟩
  let Q₀ := codeword3 m₀ m₁ m₂ hdist.1 hdist.2.1 hdist.2.2
  have hQ₀_col : ∀ i : Fin 3, Q₀ i ∈ missingColors S i := fun ⟨i, _⟩ ↦
    match i with | 0 => hm₀ | 1 => hm₁ | 2 => hm₂
  have hcnt_S : ∀ q ∈ S, ∀ i : Fin 3, pegColorCount (Q₀ :: S) i (q i) = pegColorCount S i (q i) :=
    fun q hq i ↦ by
      have hne := (pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp (hQ₀_col i)) q hq).symm
      simp [pegColorCount_cons, hne]
  have hQ₀_111 : Q₀ ∈ typedQuestions (Q₀ :: S) spec111 := by
    rw [mem_typedQuestions_iff, isTypedQuestion_iff]
    refine ⟨List.mem_cons_self, fun i ↦ ?_⟩
    simp [pegColorCount_cons, mem_missingColors_iff.mp (hQ₀_col i)]
  have hsub : twoOneQuestions S ⊆ twoOneQuestions (Q₀ :: S) := fun q hq ↦ by
    rw [mem_twoOneQuestions_exists_peg] at hq ⊢; rcases hq with ⟨hqS, k, hge, h1⟩
    exact ⟨List.mem_cons_of_mem _ hqS, k, hcnt_S q hqS k ▸ hge, fun i hi ↦ hcnt_S q hqS i ▸ h1 i hi⟩
  have hle3 := lem4a_card_twoOne_le_three_of_has_111 hc (hS.cons Q₀) ⟨Q₀, hQ₀_111⟩
  have := Finset.card_le_card hsub; omega

/-! ### Lemma 5: Two-Peg Multiplicity-One Bounds Without `(1, 1, 1)`-Questions -/

private lemma lem5_not_three_three_one {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    (h12 : 3 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 3 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 1 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h12
  obtain ⟨T₂, hT₂, hc₂⟩ := Finset.exists_subset_card_eq h13
  obtain ⟨Q₇, hQ₇⟩ := Finset.one_le_card.mp h23
  obtain ⟨Q₁, Q₂, Q₃, u₁, u₂, u₃, hTeq₁, _, _, _, _, _, hu23,
    h10, h11, h20, h21, h30, h31⟩ :=
    three_11Star_cycle hc hS (hT₁.trans (subset_11Star_of_11Ge2 S)) hc₁
  obtain ⟨Q₄, Q₅, Q₆, v₁, v₂, v₃, hTeq₂, _, _, _, _, _, hv23,
    h40, h42, h50, h52, h60, h62⟩ :=
    three_1Star1_cycle hc hS (hT₂.trans (subset_1Star1_of_1Ge21 S)) hc₂
  have hQ₁ : Q₁ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp [hTeq₁])
  have hQ₂ : Q₂ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp [hTeq₁])
  have hQ₃ : Q₃ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp [hTeq₁])
  have hQ₄ : Q₄ ∈ typedQuestions S spec1Ge21 := hT₂ (by simp [hTeq₂])
  have hQ₅ : Q₅ ∈ typedQuestions S spec1Ge21 := hT₂ (by simp [hTeq₂])
  have hQ₆ : Q₆ ∈ typedQuestions S spec1Ge21 := hT₂ (by simp [hTeq₂])
  let a := Q₇ 1; let b := Q₇ 2
  have hu_ex : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)),
      ∃ r ∈ typedQuestions S spec11Ge2, r 0 = x := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨Q₁, hQ₁, h10⟩
    · exact ⟨Q₂, hQ₂, h20⟩
    · exact ⟨Q₃, hQ₃, h30⟩
  have hv_ex : ∀ y ∈ ({v₁, v₂, v₃} : Finset (Fin c)),
      ∃ w ∈ typedQuestions S spec1Ge21, w 0 = y := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨Q₄, hQ₄, h40⟩
    · exact ⟨Q₅, hQ₅, h50⟩
    · exact ⟨Q₆, hQ₆, h60⟩
  have hu_ne_v : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)),
      ∀ y ∈ ({v₁, v₂, v₃} : Finset (Fin c)), x ≠ y := fun x hx y hy ↦ by
    obtain ⟨r, hr, rfl⟩ := hu_ex x hx; obtain ⟨w, hw, rfl⟩ := hv_ex y hy
    exact ne_of_typed_exact_one (i := 0) hr hw
      (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hr hw) rfl
  have ha_ne_u : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)), a ≠ x := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact h31 ▸ ne_of_typed_exact_one (i := 1) hQ₇ hQ₃
        (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₃ hQ₇).symm rfl
    · exact h11 ▸ ne_of_typed_exact_one (i := 1) hQ₇ hQ₁
        (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₁ hQ₇).symm rfl
    · exact h21 ▸ ne_of_typed_exact_one (i := 1) hQ₇ hQ₂
        (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₂ hQ₇).symm rfl
  have hb_ne_v : ∀ y ∈ ({v₁, v₂, v₃} : Finset (Fin c)), b ≠ y := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl
    · exact h62 ▸ ne_of_typed_exact_one (i := 2) hQ₇ hQ₆
        (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₆ hQ₇).symm rfl
    · exact h42 ▸ ne_of_typed_exact_one (i := 2) hQ₇ hQ₄
        (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₄ hQ₇).symm rfl
    · exact h52 ▸ ne_of_typed_exact_one (i := 2) hQ₇ hQ₅
        (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₅ hQ₇).symm rfl
  have hexQ : ∃ Q ∈ typedQuestions S spec11Ge2,
      Q 0 ∈ ({u₁, u₂, u₃} : Finset (Fin c)) ∧
      Q 1 ∈ ({u₁, u₂, u₃} : Finset (Fin c)) ∧ Q 1 ≠ b := by
    by_cases hb1 : Q₁ 1 = b
    · exact ⟨Q₂, hQ₂, by simp [h20], by simp [h21],
        fun h ↦ hu23 (h11.symm.trans (hb1.trans (h.symm.trans h21)))⟩
    · exact ⟨Q₁, hQ₁, by simp [h10], by simp [h11], hb1⟩
  have hexQ' : ∃ Q' ∈ typedQuestions S spec1Ge21,
      Q' 0 ∈ ({v₁, v₂, v₃} : Finset (Fin c)) ∧
      Q' 2 ∈ ({v₁, v₂, v₃} : Finset (Fin c)) ∧ Q' 2 ≠ a := by
    by_cases ha4 : Q₄ 2 = a
    · exact ⟨Q₅, hQ₅, by simp [h50], by simp [h52],
        fun h ↦ hv23 (h42.symm.trans (ha4.trans (h.symm.trans h52)))⟩
    · exact ⟨Q₄, hQ₄, by simp [h40], by simp [h42], ha4⟩
  obtain ⟨Q, hQ, hQ0_u, hQ1_u, hQ1_b⟩ := hexQ
  obtain ⟨Q', hQ', hQ'0_v, hQ'2_v, hQ'2_a⟩ := hexQ'
  have hQ0_a := (ha_ne_u _ hQ0_u).symm; have hQ0_Q'2 := hu_ne_v _ hQ0_u _ hQ'2_v
  have hQ'0_Q1 := (hu_ne_v _ hQ1_u _ hQ'0_v).symm; have hQ'0_b := (hb_ne_v _ hQ'0_v).symm
  have hQ0_Q'0 := hu_ne_v _ hQ0_u _ hQ'0_v
  have hQ0_Q1 : Q 0 ≠ Q 1 := Q.injective.ne (by decide)
  have hQ'0_Q'2 : Q' 0 ≠ Q' 2 := Q'.injective.ne (by decide)
  have ha_b : a ≠ b := Q₇.injective.ne (by decide)
  have hQ2_Q'2 := ne_of_typed_ge_two_exact_one (i := 2) hQ hQ' rfl rfl
  have hQ2_b : Q 2 ≠ b := ne_of_typed_ge_two_exact_one (i := 2) hQ hQ₇ rfl rfl
  have hQ'1_a : Q' 1 ≠ a := ne_of_typed_ge_two_exact_one (i := 1) hQ' hQ₇ rfl rfl
  have hQ'1_Q1 := ne_of_typed_ge_two_exact_one (i := 1) hQ' hQ rfl rfl
  have hQ70_Q0 := ne_of_typed_ge_two_exact_one (i := 0) hQ₇ hQ rfl rfl
  have hQ70_Q'0 := ne_of_typed_ge_two_exact_one (i := 0) hQ₇ hQ' rfl rfl
  have hQ1_a : Q 1 ≠ a := (ha_ne_u _ hQ1_u).symm
  exact collide3 hS (q₁ := Q) (q₂ := Q') (q₃ := Q₇)
    (avoids_of_typed (by simp) hQ rfl rfl) (avoids_of_typed (by simp) hQ' rfl rfl)
    (avoids_of_typed (by simp) hQ₇ rfl rfl) (avoids_of_typed (by simp) hQ rfl rfl)
    (avoids_of_typed (by simp) hQ' rfl rfl) (avoids_of_typed (by simp) hQ₇ rfl rfl)

private lemma exists_ordered_pair_1Ge21 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h2 : 2 ≤ (typedQuestions S spec1Ge21).card) :
    ∃ Q₄ Q₅ : Codeword 3 c, Q₄ ∈ typedQuestions S spec1Ge21 ∧
      Q₅ ∈ typedQuestions S spec1Ge21 ∧ Q₄ ≠ Q₅ ∧ Q₅ 2 = Q₄ 0 := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨r₄, r₅, hr45, rfl⟩ := Finset.card_eq_two.mp hcard
  have hr₄ : r₄ ∈ typedQuestions S spec1Ge21 := hT (by simp)
  have hr₅ : r₅ ∈ typedQuestions S spec1Ge21 := hT (by simp)
  by_cases h54 : r₅ 2 = r₄ 0
  · exact ⟨r₄, r₅, hr₄, hr₅, hr45, h54⟩
  · refine ⟨r₅, r₄, hr₅, hr₄, hr45.symm, ?_⟩
    by_contra h45
    refine lem2b_not_areDisjointInPegs_1Star1 hc hS (subset_1Star1_of_1Ge21 S hr₄)
      (subset_1Star1_of_1Ge21 S hr₅) fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ne_of_typed_exact_one (i := 0) hr₄ hr₅ hr45 rfl
    · exact Ne.symm h54
    · exact h45
    · exact ne_of_typed_exact_one (i := 2) hr₄ hr₅ hr45 rfl

private lemma exists_ordered_pair_Ge211 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h2 : 2 ≤ (typedQuestions S specGe211).card) :
    ∃ Q₆ Q₇ : Codeword 3 c, Q₆ ∈ typedQuestions S specGe211 ∧
      Q₇ ∈ typedQuestions S specGe211 ∧ Q₆ ≠ Q₇ ∧ Q₇ 2 = Q₆ 1 := by
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h2
  obtain ⟨r₆, r₇, hr67, rfl⟩ := Finset.card_eq_two.mp hcard
  have hr₆ : r₆ ∈ typedQuestions S specGe211 := hT (by simp)
  have hr₇ : r₇ ∈ typedQuestions S specGe211 := hT (by simp)
  by_cases h76 : r₇ 2 = r₆ 1
  · exact ⟨r₆, r₇, hr₆, hr₇, hr67, h76⟩
  · refine ⟨r₇, r₆, hr₇, hr₆, hr67.symm, ?_⟩
    by_contra h67
    refine lem2b_not_areDisjointInPegs_Star11 hc hS (subset_Star11_of_Ge211 S hr₆)
      (subset_Star11_of_Ge211 S hr₇) fun i hi j hj ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact ne_of_typed_exact_one (i := 1) hr₆ hr₇ hr67 rfl
    · exact Ne.symm h76
    · exact h67
    · exact ne_of_typed_exact_one (i := 2) hr₆ hr₇ hr67 rfl

private lemma lem5_not_three_two_two {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    (h12 : 3 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 2 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 2 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h12
  obtain ⟨Q₁, Q₂, Q₃, u₁, u₂, u₃, hTeq₁, _, _, _, hu12, hu13, hu23,
    h10, h11, h20, h21, h30, h31⟩ :=
    three_11Star_cycle hc hS (hT₁.trans (subset_11Star_of_11Ge2 S)) hc₁
  have hQ₁ : Q₁ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp [hTeq₁])
  have hQ₂ : Q₂ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp [hTeq₁])
  have hQ₃ : Q₃ ∈ typedQuestions S spec11Ge2 := hT₁ (by simp [hTeq₁])
  obtain ⟨Q₄, Q₅, hQ₄, hQ₅, hQ45, h52_eq⟩ := exists_ordered_pair_1Ge21 hc hS h13
  obtain ⟨Q₆, Q₇, hQ₆, hQ₇, hQ67, h72_eq⟩ := exists_ordered_pair_Ge211 hc hS h23
  let x₄ := Q₄ 0; let x₅ := Q₅ 0; let d := Q₄ 2; let a := Q₆ 1; let b := Q₇ 1; let e := Q₆ 2
  have h52_x4 : Q₅ 2 = x₄ := h52_eq
  have h72_a : Q₇ 2 = a := h72_eq
  have hx4_x5 := ne_of_typed_exact_one (i := 0) hQ₄ hQ₅ hQ45 rfl
  have ha_b := ne_of_typed_exact_one (i := 1) hQ₆ hQ₇ hQ67 rfl
  have hd_x4 : d ≠ x₄ := Q₄.injective.ne (by decide)
  have he_a : e ≠ a := Q₆.injective.ne (by decide)
  have hx4_a : x₄ ≠ a := h52_x4 ▸ h72_a ▸ ne_of_typed_exact_one (i := 2) hQ₅ hQ₇
    (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₅ hQ₇) rfl
  have hx4_e : x₄ ≠ e := h52_x4 ▸ ne_of_typed_exact_one (i := 2) hQ₅ hQ₆
    (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₅ hQ₆) rfl
  have hd_a : d ≠ a := h72_a ▸ ne_of_typed_exact_one (i := 2) hQ₄ hQ₇
    (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₄ hQ₇) rfl
  have hx4_u1 : x₄ ≠ u₁ := h10 ▸ ne_of_typed_exact_one (i := 0) hQ₄ hQ₁
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hQ₁ hQ₄).symm rfl
  have hx4_u2 : x₄ ≠ u₂ := h20 ▸ ne_of_typed_exact_one (i := 0) hQ₄ hQ₂
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hQ₂ hQ₄).symm rfl
  have hx4_u3 : x₄ ≠ u₃ := h30 ▸ ne_of_typed_exact_one (i := 0) hQ₄ hQ₃
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hQ₃ hQ₄).symm rfl
  have hx5_u1 : x₅ ≠ u₁ := h10 ▸ ne_of_typed_exact_one (i := 0) hQ₅ hQ₁
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hQ₁ hQ₅).symm rfl
  have hx5_u2 : x₅ ≠ u₂ := h20 ▸ ne_of_typed_exact_one (i := 0) hQ₅ hQ₂
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hQ₂ hQ₅).symm rfl
  have hx5_u3 : x₅ ≠ u₃ := h30 ▸ ne_of_typed_exact_one (i := 0) hQ₅ hQ₃
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hQ₃ hQ₅).symm rfl
  have ha_u1 : a ≠ u₁ := h31 ▸ ne_of_typed_exact_one (i := 1) hQ₆ hQ₃
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₃ hQ₆).symm rfl
  have ha_u2 : a ≠ u₂ := h11 ▸ ne_of_typed_exact_one (i := 1) hQ₆ hQ₁
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₁ hQ₆).symm rfl
  have ha_u3 : a ≠ u₃ := h21 ▸ ne_of_typed_exact_one (i := 1) hQ₆ hQ₂
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₂ hQ₆).symm rfl
  have hb_u1 : b ≠ u₁ := h31 ▸ ne_of_typed_exact_one (i := 1) hQ₇ hQ₃
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₃ hQ₇).symm rfl
  have hb_u2 : b ≠ u₂ := h11 ▸ ne_of_typed_exact_one (i := 1) hQ₇ hQ₁
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hQ₁ hQ₇).symm rfl
  have h12_x4 : Q₁ 2 ≠ x₄ := h52_x4 ▸ ne_of_typed_ge_two_exact_one (i := 2) hQ₁ hQ₅ rfl rfl
  have h12_a : Q₁ 2 ≠ a := h72_a ▸ ne_of_typed_ge_two_exact_one (i := 2) hQ₁ hQ₇ rfl rfl
  have h12_e := ne_of_typed_ge_two_exact_one (i := 2) hQ₁ hQ₆ rfl rfl
  have h12_d := ne_of_typed_ge_two_exact_one (i := 2) hQ₁ hQ₄ rfl rfl
  have h22_x4 : Q₂ 2 ≠ x₄ := h52_x4 ▸ ne_of_typed_ge_two_exact_one (i := 2) hQ₂ hQ₅ rfl rfl
  have h22_e := ne_of_typed_ge_two_exact_one (i := 2) hQ₂ hQ₆ rfl rfl
  have h32_d := ne_of_typed_ge_two_exact_one (i := 2) hQ₃ hQ₄ rfl rfl
  have h32_a : Q₃ 2 ≠ a := h72_a ▸ ne_of_typed_ge_two_exact_one (i := 2) hQ₃ hQ₇ rfl rfl
  have h41_b := ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hQ₇ rfl rfl
  have h41_u2 : Q₄ 1 ≠ u₂ := h11 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hQ₁ rfl rfl
  have h41_u1 : Q₄ 1 ≠ u₁ := h31 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₄ hQ₃ rfl rfl
  have h51_b := ne_of_typed_ge_two_exact_one (i := 1) hQ₅ hQ₇ rfl rfl
  have h51_a := ne_of_typed_ge_two_exact_one (i := 1) hQ₅ hQ₆ rfl rfl
  have h51_u2 : Q₅ 1 ≠ u₂ := h11 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₅ hQ₁ rfl rfl
  have h51_u3 : Q₅ 1 ≠ u₃ := h21 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₅ hQ₂ rfl rfl
  have h60_u1 : Q₆ 0 ≠ u₁ := h10 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₆ hQ₁ rfl rfl
  have h60_u2 : Q₆ 0 ≠ u₂ := h20 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₆ hQ₂ rfl rfl
  have h60_x5 := ne_of_typed_ge_two_exact_one (i := 0) hQ₆ hQ₅ rfl rfl
  have h70_u1 : Q₇ 0 ≠ u₁ := h10 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₇ hQ₁ rfl rfl
  have h70_u3 : Q₇ 0 ≠ u₃ := h30 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₇ hQ₃ rfl rfl
  have h70_x5 := ne_of_typed_ge_two_exact_one (i := 0) hQ₇ hQ₅ rfl rfl
  have h70_x4 := ne_of_typed_ge_two_exact_one (i := 0) hQ₇ hQ₄ rfl rfl
  have h50_x5 : Q₅ 0 ≠ Q₅ 2 := Q₅.injective.ne (by decide)
  have h40_d : Q₄ 0 ≠ Q₄ 1 := Q₄.injective.ne (by decide)
  have h31_32 : Q₃ 1 ≠ Q₃ 2 := Q₃.injective.ne (by decide)
  by_cases ha5 : a = x₅
  · by_cases he3 : e = u₃
    · exact collide3 hS (q₁ := Q₁) (q₂ := Q₅) (q₃ := Q₆)
        (avoids_of_typed (by simp) hQ₁ rfl h10.symm) (avoids_of_typed (by simp) hQ₅ rfl rfl)
        (avoids_of_typed (by simp) hQ₆ rfl ha5.symm) (avoids_of_typed (by simp) hQ₁ rfl h11.symm)
        (avoids_of_typed (by simp) hQ₅ rfl h52_eq.symm)
        (avoids_of_typed (by simp) hQ₆ rfl he3.symm)
    · have ha_e : x₅ ≠ e := ha5 ▸ he_a.symm
      exact collide3 hS (q₁ := Q₂) (q₂ := Q₅) (q₃ := Q₆)
        (avoids_of_typed (by simp) hQ₂ rfl h20.symm) (avoids_of_typed (by simp) hQ₅ rfl rfl)
        (avoids_of_typed (by simp) hQ₆ rfl ha5.symm) (avoids_of_typed (by simp) hQ₂ rfl h21.symm)
        (avoids_of_typed (by simp) hQ₅ rfl h52_eq.symm) (avoids_of_typed (by simp) hQ₆ rfl rfl)
  · by_cases hb4 : b = x₄
    · by_cases hd1 : d = u₁
      · exact collide3 hS (q₁ := Q₃) (q₂ := Q₄) (q₃ := Q₇)
          (avoids_of_typed (by simp) hQ₃ rfl h30.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
          (avoids_of_typed (by simp) hQ₇ rfl hb4.symm)
          (avoids_of_typed (by simp) hQ₃ rfl h31.symm)
          (avoids_of_typed (by simp) hQ₄ rfl hd1.symm)
          (avoids_of_typed (by simp) hQ₇ rfl h72_eq.symm)
      · exact collide3 hS (q₁ := Q₁) (q₂ := Q₄) (q₃ := Q₇)
          (avoids_of_typed (by simp) hQ₁ rfl h10.symm) (avoids_of_typed (by simp) hQ₄ rfl rfl)
          (avoids_of_typed (by simp) hQ₇ rfl hb4.symm)
          (avoids_of_typed (by simp) hQ₁ rfl h11.symm)
          (avoids_of_typed (by simp) hQ₄ rfl rfl)
          (avoids_of_typed (by simp) hQ₇ rfl h72_eq.symm)
    · exact collide3 hS (q₁ := Q₁) (q₂ := Q₅) (q₃ := Q₇)
        (avoids_of_typed (by simp) hQ₁ rfl h10.symm) (avoids_of_typed (by simp) hQ₅ rfl rfl)
        (avoids_of_typed (by simp) hQ₇ rfl rfl) (avoids_of_typed (by simp) hQ₁ rfl h11.symm)
        (avoids_of_typed (by simp) hQ₅ rfl h52_eq.symm)
        (avoids_of_typed (by simp) hQ₇ rfl h72_eq.symm)

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains no `(1, 1, 1)`-questions, then it contains at
most six questions in `twoOneQuestions S`. -/
theorem lem5a_card_twoOne_le_six_of_no_111 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c}
    (hS : IsFeasible S) (h111 : typedQuestions S spec111 = ∅) :
    (twoOneQuestions S).card ≤ 6 := by
  have h12_le := lem2e_card_11Star_le_three hc hS
  rw [typedQuestions_spec11Star_eq_union, h111, Finset.empty_union] at h12_le
  have h13_le := lem2e_card_1Star1_le_three hc hS
  rw [typedQuestions_spec1Star1_eq_union, h111, Finset.empty_union] at h13_le
  have h23_le := lem2e_card_Star11_le_three hc hS
  rw [typedQuestions_specStar11_eq_union, h111, Finset.empty_union] at h23_le
  by_contra hlt; rw [card_twoOneQuestions_eq] at hlt
  have hS₁ := (isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS
  have hS₂ := (isFeasible_permutePegsStrategy_iff permStar11.symm S).mpr hS
  have hn_331 : ¬ (3 ≤ (typedQuestions S spec11Ge2).card ∧ 3 ≤ (typedQuestions S spec1Ge21).card ∧
      1 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦ lem5_not_three_three_one hc hS a b d
  have hn_313 : ¬ (3 ≤ (typedQuestions S spec11Ge2).card ∧ 1 ≤ (typedQuestions S spec1Ge21).card ∧
      3 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦
    lem5_not_three_three_one hc hS₁ (by simpa using d) (by simpa using a) (by simpa using b)
  have hn_133 : ¬ (1 ≤ (typedQuestions S spec11Ge2).card ∧ 3 ≤ (typedQuestions S spec1Ge21).card ∧
      3 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦
    lem5_not_three_three_one hc hS₂ (by simpa using b) (by simpa using d) (by simpa using a)
  have hn_322 : ¬ (3 ≤ (typedQuestions S spec11Ge2).card ∧ 2 ≤ (typedQuestions S spec1Ge21).card ∧
      2 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦ lem5_not_three_two_two hc hS a b d
  have hn_232 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧ 3 ≤ (typedQuestions S spec1Ge21).card ∧
      2 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦
    lem5_not_three_two_two hc hS₂ (by simpa using b) (by simpa using d) (by simpa using a)
  have hn_223 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧ 2 ≤ (typedQuestions S spec1Ge21).card ∧
      3 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦
    lem5_not_three_two_two hc hS₁ (by simpa using d) (by simpa using a) (by simpa using b)
  omega

private lemma lem5b_not_three_three {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {m₀ m₁ : Fin c} (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1)
    (h13 : 3 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 3 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h13
  obtain ⟨T₂, hT₂, hc₂⟩ := Finset.exists_subset_card_eq h23
  obtain ⟨Q₁, Q₂, Q₃, u₁, u₂, u₃, hTeq₁, _, _, _, hu12, _, _,
    h10, h12, h20, h22, h30, h32⟩ :=
    three_1Star1_cycle hc hS (hT₁.trans (subset_1Star1_of_1Ge21 S)) hc₁
  obtain ⟨Q₄, Q₅, Q₆, v₁, v₂, v₃, hTeq₂, _, _, _, hv12, _, _,
    h41, h42, h51, h52, h61, h62⟩ :=
    three_Star11_cycle hc hS (hT₂.trans (subset_Star11_of_Ge211 S)) hc₂
  have hQ₁ : Q₁ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₂ : Q₂ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₃ : Q₃ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₄ : Q₄ ∈ typedQuestions S specGe211 := hT₂ (by simp [hTeq₂])
  have hQ₅ : Q₅ ∈ typedQuestions S specGe211 := hT₂ (by simp [hTeq₂])
  have hQ₆ : Q₆ ∈ typedQuestions S specGe211 := hT₂ (by simp [hTeq₂])
  have hu_ex2 : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)),
      ∃ r ∈ typedQuestions S spec1Ge21, r 2 = x := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact ⟨Q₃, hQ₃, h32⟩
    · exact ⟨Q₁, hQ₁, h12⟩
    · exact ⟨Q₂, hQ₂, h22⟩
  have hv_ex2 : ∀ y ∈ ({v₁, v₂, v₃} : Finset (Fin c)),
      ∃ w ∈ typedQuestions S specGe211, w 2 = y := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl
    · exact ⟨Q₆, hQ₆, h62⟩
    · exact ⟨Q₄, hQ₄, h42⟩
    · exact ⟨Q₅, hQ₅, h52⟩
  have hu_ne_v : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)),
      ∀ y ∈ ({v₁, v₂, v₃} : Finset (Fin c)), x ≠ y := fun x hx y hy ↦ by
    obtain ⟨r, hr, rfl⟩ := hu_ex2 x hx; obtain ⟨w, hw, rfl⟩ := hv_ex2 y hy
    exact ne_of_typed_exact_one (i := 2) hr hw
      (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hr hw) rfl
  have hm0_not_u : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)), m₀ ≠ x := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact (h10 ▸ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₁
        (mem_typedQuestions_iff.mp hQ₁).1).symm
    · exact (h20 ▸ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₂
        (mem_typedQuestions_iff.mp hQ₂).1).symm
    · exact (h30 ▸ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₃
        (mem_typedQuestions_iff.mp hQ₃).1).symm
  have hm1_not_v : ∀ y ∈ ({v₁, v₂, v₃} : Finset (Fin c)), m₁ ≠ y := fun y hy ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy; rcases hy with rfl | rfl | rfl
    · exact (h41 ▸ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₄
        (mem_typedQuestions_iff.mp hQ₄).1).symm
    · exact (h51 ▸ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₅
        (mem_typedQuestions_iff.mp hQ₅).1).symm
    · exact (h61 ▸ pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₆
        (mem_typedQuestions_iff.mp hQ₆).1).symm
  have hexQ : ∃ Q ∈ typedQuestions S spec1Ge21,
      Q 0 ∈ ({u₁, u₂, u₃} : Finset (Fin c)) ∧
      Q 2 ∈ ({u₁, u₂, u₃} : Finset (Fin c)) ∧ Q 0 ≠ m₁ := by
    by_cases h1 : Q₁ 0 = m₁
    · exact ⟨Q₂, hQ₂, by simp [h20], by simp [h22],
        fun h ↦ hu12 (h10.symm.trans (h1.trans (h.symm.trans h20)))⟩
    · exact ⟨Q₁, hQ₁, by simp [h10], by simp [h12], h1⟩
  have hexQ' : ∃ Q' ∈ typedQuestions S specGe211,
      Q' 1 ∈ ({v₁, v₂, v₃} : Finset (Fin c)) ∧
      Q' 2 ∈ ({v₁, v₂, v₃} : Finset (Fin c)) ∧ Q' 1 ≠ m₀ := by
    by_cases h4 : Q₄ 1 = m₀
    · exact ⟨Q₅, hQ₅, by simp [h51], by simp [h52],
        fun h ↦ hv12 (h41.symm.trans (h4.trans (h.symm.trans h51)))⟩
    · exact ⟨Q₄, hQ₄, by simp [h41], by simp [h42], h4⟩
  obtain ⟨Q, hQ, hQ0_u, hQ2_u, hQ0_m1⟩ := hexQ
  obtain ⟨Q', hQ', hQ'1_v, hQ'2_v, hQ'1_m0⟩ := hexQ'
  have hm0_Q2 := hm0_not_u _ hQ2_u; have hm0_Q0 := hm0_not_u _ hQ0_u
  have hm1_Q'2 := hm1_not_v _ hQ'2_v; have hm1_Q'1 := hm1_not_v _ hQ'1_v
  have hQ'1_Q2 := (hu_ne_v _ hQ2_u _ hQ'1_v).symm
  have hQ0_Q'2 := hu_ne_v _ hQ0_u _ hQ'2_v
  have hQ2_Q'2 := hu_ne_v _ hQ2_u _ hQ'2_v
  have hQ1_Q'1 := ne_of_typed_ge_two_exact_one (i := 1) hQ hQ' rfl rfl
  have hQ1_m1 : Q 1 ≠ m₁ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q (mem_typedQuestions_iff.mp hQ).1
  have hQ'0_m0 : Q' 0 ≠ m₀ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q' (mem_typedQuestions_iff.mp hQ').1
  have hQ'0_Q0 := ne_of_typed_ge_two_exact_one (i := 0) hQ' hQ rfl rfl
  have hQ0_Q2 : Q 0 ≠ Q 2 := Q.injective.ne (by decide)
  have hQ'1_Q'2 : Q' 1 ≠ Q' 2 := Q'.injective.ne (by decide)
  exact collide2 hS (q₁ := Q) (q₂ := Q')
    (avoidsOutside_of_missing _ hm₀) (avoids_of_typed (by simp) hQ rfl rfl)
    (avoids_of_typed (by simp) hQ' rfl rfl) (avoidsOutside_of_missing _ hm₁)
    (avoids_of_typed (by simp) hQ rfl rfl) (avoids_of_typed (by simp) hQ' rfl rfl)

private lemma lem5b_two_two_one_eq {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {m₀ m₁ : Fin c} (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    {Q₃ Q₄ Q₅ : Codeword 3 c}
    (hQ₃ : Q₃ ∈ typedQuestions S spec1Ge21) (hQ₄ : Q₄ ∈ typedQuestions S spec1Ge21)
    (h42_eq : Q₄ 2 = Q₃ 0) (hQ₅ : Q₅ ∈ typedQuestions S specGe211) :
    Q₃ 2 = Q₅ 1 := by
  by_contra hda
  obtain ⟨T, hT, hcard⟩ := Finset.exists_subset_card_eq h12
  obtain ⟨σ, R₁, R₂, hTeq, hσ0, hσ1, h10, h11, h20, h21⟩ :=
    lem2g_two_11Star_normal_form hc hS (hT.trans (subset_11Star_of_11Ge2 S)) hcard hm₀ hm₁
  have hR₁ : R₁ ∈ typedQuestions S spec11Ge2 := hT (by simp [hTeq])
  have hR₂ : R₂ ∈ typedQuestions S spec11Ge2 := hT (by simp [hTeq])
  let u := σ.symm ⟨1, by omega⟩
  have hm₀_eq : σ.symm ⟨2, by omega⟩ = m₀ := σ.symm_apply_eq.mpr hσ0.symm
  have hm₁_eq : σ.symm ⟨0, by omega⟩ = m₁ := σ.symm_apply_eq.mpr hσ1.symm
  have hm₀₁ : m₀ ≠ m₁ := hm₀_eq ▸ hm₁_eq ▸ σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hm₁u : m₁ ≠ u := hm₁_eq ▸ σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hu₀ : u ≠ m₀ := hm₀_eq ▸ σ.symm.injective.ne (by simp [Fin.ext_iff])
  have hr10 : R₁ 0 = m₁ := by simpa [hm₁_eq] using congrArg σ.symm h10
  have hr11 : R₁ 1 = u := by simpa [u] using congrArg σ.symm h11
  have hr20 : R₂ 0 = u := by simpa [u] using congrArg σ.symm h20
  have hr21 : R₂ 1 = m₀ := by simpa [hm₀_eq] using congrArg σ.symm h21
  have hx3_m0 : Q₃ 0 ≠ m₀ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₃ (mem_typedQuestions_iff.mp hQ₃).1
  have hx3_m1 : Q₃ 0 ≠ m₁ := hr10 ▸ ne_of_typed_exact_one (i := 0) hQ₃ hR₁
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hR₁ hQ₃).symm rfl
  have hx3_u : Q₃ 0 ≠ u := hr20 ▸ ne_of_typed_exact_one (i := 0) hQ₃ hR₂
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hR₂ hQ₃).symm rfl
  have ha_m1 : Q₅ 1 ≠ m₁ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₅ (mem_typedQuestions_iff.mp hQ₅).1
  have ha_u : Q₅ 1 ≠ u := hr11 ▸ ne_of_typed_exact_one (i := 1) hQ₅ hR₁
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hR₁ hQ₅).symm rfl
  have ha_m0 : Q₅ 1 ≠ m₀ := hr21 ▸ ne_of_typed_exact_one (i := 1) hQ₅ hR₂
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hR₂ hQ₅).symm rfl
  have hd_e := ne_of_typed_exact_one (i := 2) hQ₃ hQ₅
    (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₃ hQ₅) rfl
  have hx3_e : Q₃ 0 ≠ Q₅ 2 := h42_eq ▸ ne_of_typed_exact_one (i := 2) hQ₄ hQ₅
    (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hQ₄ hQ₅) rfl
  have hx3_d : Q₃ 0 ≠ Q₃ 2 := Q₃.injective.ne (by decide)
  have ha_e : Q₅ 1 ≠ Q₅ 2 := Q₅.injective.ne (by decide)
  have hr12_d := ne_of_typed_ge_two_exact_one (i := 2) hR₁ hQ₃ rfl rfl
  have hr12_e := ne_of_typed_ge_two_exact_one (i := 2) hR₁ hQ₅ rfl rfl
  have hr22_d := ne_of_typed_ge_two_exact_one (i := 2) hR₂ hQ₃ rfl rfl
  have hr22_e := ne_of_typed_ge_two_exact_one (i := 2) hR₂ hQ₅ rfl rfl
  have h31_m1 : Q₃ 1 ≠ m₁ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₃ (mem_typedQuestions_iff.mp hQ₃).1
  have h31_u : Q₃ 1 ≠ u := hr11 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₃ hR₁ rfl rfl
  have h31_m0 : Q₃ 1 ≠ m₀ := hr21 ▸ ne_of_typed_ge_two_exact_one (i := 1) hQ₃ hR₂ rfl rfl
  have h31_a := ne_of_typed_ge_two_exact_one (i := 1) hQ₃ hQ₅ rfl rfl
  have h50_m0 : Q₅ 0 ≠ m₀ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₅ (mem_typedQuestions_iff.mp hQ₅).1
  have h50_m1 : Q₅ 0 ≠ m₁ := hr10 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hR₁ rfl rfl
  have h50_u : Q₅ 0 ≠ u := hr20 ▸ ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hR₂ rfl rfl
  have h50_x3 := ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hQ₃ rfl rfl
  have hpairB : Q₃ 2 ≠ m₁ → Q₅ 2 ≠ u → False := fun hd_m1 he_u ↦
    collide3 hS (q₁ := R₁) (q₂ := Q₃) (q₃ := Q₅)
      (avoids_of_typed (by simp) hR₁ rfl hr10.symm) (avoids_of_typed (by simp) hQ₃ rfl rfl)
      (avoids_of_typed (by simp) hQ₅ rfl rfl) (avoids_of_typed (by simp) hR₁ rfl hr11.symm)
      (avoids_of_typed (by simp) hQ₃ rfl rfl) (avoids_of_typed (by simp) hQ₅ rfl rfl)
  have hpairC : Q₃ 2 ≠ u → Q₅ 2 ≠ m₀ → False := fun hd_u he_m0 ↦
    collide3 hS (q₁ := R₂) (q₂ := Q₃) (q₃ := Q₅)
      (avoids_of_typed (by simp) hR₂ rfl hr20.symm) (avoids_of_typed (by simp) hQ₃ rfl rfl)
      (avoids_of_typed (by simp) hQ₅ rfl rfl) (avoids_of_typed (by simp) hR₂ rfl hr21.symm)
      (avoids_of_typed (by simp) hQ₃ rfl rfl) (avoids_of_typed (by simp) hQ₅ rfl rfl)
  by_cases hd_m0 : Q₃ 2 = m₀
  · by_cases he_u : Q₅ 2 = u
    · exact hpairC (hd_m0 ▸ hu₀.symm) (he_u ▸ hu₀)
    · exact hpairB (hd_m0 ▸ hm₀₁) he_u
  · by_cases he_m1 : Q₅ 2 = m₁
    · by_cases hd_m1 : Q₃ 2 = m₁
      · exact hpairC (hd_m1 ▸ hm₁u) (he_m1 ▸ hm₀₁.symm)
      · exact hpairB hd_m1 (he_m1 ▸ hm₁u)
    · exact collide2 hS (q₁ := Q₃) (q₂ := Q₅)
        (avoidsOutside_of_missing _ hm₀) (avoids_of_typed (by simp) hQ₃ rfl rfl)
        (avoids_of_typed (by simp) hQ₅ rfl rfl) (avoidsOutside_of_missing _ hm₁)
        (avoids_of_typed (by simp) hQ₃ rfl rfl) (avoids_of_typed (by simp) hQ₅ rfl rfl)

private lemma lem5b_not_two_three_one {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {m₀ m₁ : Fin c} (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 3 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 1 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h13
  obtain ⟨Q₁, Q₂, Q₃, u₁, u₂, u₃, hTeq₁, _, _, _, _, hu13, _,
    _, h12_eq, h20_eq, h22_eq, h30_eq, h32_eq⟩ :=
    three_1Star1_cycle hc hS (hT₁.trans (subset_1Star1_of_1Ge21 S)) hc₁
  obtain ⟨Q₅, hQ₅⟩ := Finset.one_le_card.mp h23
  have hQ₁ : Q₁ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₂ : Q₂ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₃ : Q₃ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hu3_eq := h22_eq.symm.trans
    (lem5b_two_two_one_eq hc hS hm₀ hm₁ h12 hQ₂ hQ₁ (h12_eq.trans h20_eq.symm) hQ₅)
  have hu1_eq := h32_eq.symm.trans
    (lem5b_two_two_one_eq hc hS hm₀ hm₁ h12 hQ₃ hQ₂ (h22_eq.trans h30_eq.symm) hQ₅)
  exact hu13 (hu1_eq.trans hu3_eq.symm)

private lemma lem5b_not_two_two_two {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {m₀ m₁ : Fin c} (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1)
    (h12 : 2 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 2 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 2 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨Q₃, Q₄, hQ₃, hQ₄, _, h42_eq⟩ := exists_ordered_pair_1Ge21 hc hS h13
  obtain ⟨Q₅, Q₆, hQ₅, hQ₆, hQ56, _⟩ := exists_ordered_pair_Ge211 hc hS h23
  have heq5 := lem5b_two_two_one_eq hc hS hm₀ hm₁ h12 hQ₃ hQ₄ h42_eq hQ₅
  have heq6 := lem5b_two_two_one_eq hc hS hm₀ hm₁ h12 hQ₃ hQ₄ h42_eq hQ₆
  exact ne_of_typed_exact_one (i := 1) hQ₅ hQ₆ hQ56 rfl (heq5.symm.trans heq6)

private lemma lem5b_not_one_three_two {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    {m₀ m₁ : Fin c} (hm₀ : m₀ ∈ missingColors S 0) (hm₁ : m₁ ∈ missingColors S 1)
    (h12 : 1 ≤ (typedQuestions S spec11Ge2).card)
    (h13 : 3 ≤ (typedQuestions S spec1Ge21).card)
    (h23 : 2 ≤ (typedQuestions S specGe211).card) : False := by
  obtain ⟨R₀, hR₀⟩ := Finset.one_le_card.mp h12
  obtain ⟨T₁, hT₁, hc₁⟩ := Finset.exists_subset_card_eq h13
  obtain ⟨Q₁, Q₂, Q₃, u₁, u₂, u₃, hTeq₁, _, _, _, hu12, hu13, hu23,
    h10, h12_eq, h20, h22_eq, h30, h32_eq⟩ :=
    three_1Star1_cycle hc hS (hT₁.trans (subset_1Star1_of_1Ge21 S)) hc₁
  have hQ₁ : Q₁ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₂ : Q₂ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  have hQ₃ : Q₃ ∈ typedQuestions S spec1Ge21 := hT₁ (by simp [hTeq₁])
  obtain ⟨Q₄, Q₅, hQ₄, hQ₅, hQ45, h52_eq⟩ := exists_ordered_pair_Ge211 hc hS h23
  obtain ⟨hm₀₁, horR₀⟩ :=
    lem2f_missing_ne_and_mem hc hS (subset_11Star_of_11Ge2 S hR₀) hm₀ hm₁
  have hu_ex0 : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)),
      ∃ r ∈ typedQuestions S spec1Ge21, r 0 = x := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact ⟨Q₁, hQ₁, h10⟩
    · exact ⟨Q₂, hQ₂, h20⟩
    · exact ⟨Q₃, hQ₃, h30⟩
  have hu_ex2 : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)),
      ∃ w ∈ typedQuestions S spec1Ge21, w 2 = x := fun x hx ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl | rfl
    · exact ⟨Q₃, hQ₃, h32_eq⟩
    · exact ⟨Q₁, hQ₁, h12_eq⟩
    · exact ⟨Q₂, hQ₂, h22_eq⟩
  have hm0_not_u : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)), m₀ ≠ x := fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := hu_ex0 x hx
    exact (pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) r
      (mem_typedQuestions_iff.mp hr).1).symm
  have hr00_not_u : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)), R₀ 0 ≠ x := fun x hx ↦ by
    obtain ⟨r, hr, rfl⟩ := hu_ex0 x hx
    exact ne_of_typed_exact_one (i := 0) hR₀ hr
      (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_1Ge21 S) hR₀ hr) rfl
  have ha_not_u : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)), Q₄ 1 ≠ x := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := hu_ex2 x hx
    exact h52_eq ▸ ne_of_typed_exact_one (i := 2) hQ₅ hw
      (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hw hQ₅).symm rfl
  have he_not_u : ∀ x ∈ ({u₁, u₂, u₃} : Finset (Fin c)), Q₄ 2 ≠ x := fun x hx ↦ by
    obtain ⟨w, hw, rfl⟩ := hu_ex2 x hx
    exact ne_of_typed_exact_one (i := 2) hQ₄ hw
      (ne_of_disjoint_typed (disjoint_typedQuestions_1Ge21_Ge211 S) hw hQ₄).symm rfl
  have hm1_a : Q₄ 1 ≠ m₁ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₄ (mem_typedQuestions_iff.mp hQ₄).1
  have hm1_b : Q₅ 1 ≠ m₁ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₁) Q₅ (mem_typedQuestions_iff.mp hQ₅).1
  have ha_b := ne_of_typed_exact_one (i := 1) hQ₄ hQ₅ hQ45 rfl
  have ha_e : Q₄ 1 ≠ Q₄ 2 := Q₄.injective.ne (by decide)
  have hr01_a := ne_of_typed_exact_one (i := 1) hR₀ hQ₄
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hR₀ hQ₄) rfl
  have hr01_b := ne_of_typed_exact_one (i := 1) hR₀ hQ₅
    (ne_of_disjoint_typed (disjoint_typedQuestions_11Ge2_Ge211 S) hR₀ hQ₅) rfl
  have h50_m0 : Q₅ 0 ≠ m₀ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₅ (mem_typedQuestions_iff.mp hQ₅).1
  have h40_m0 : Q₄ 0 ≠ m₀ :=
    pegColorCount_eq_zero_iff.mp (mem_missingColors_iff.mp hm₀) Q₄ (mem_typedQuestions_iff.mp hQ₄).1
  have hexQ : ∀ c₁ c₂ : Fin c, ∃ Q ∈ typedQuestions S spec1Ge21,
      Q 0 ∈ ({u₁, u₂, u₃} : Finset (Fin c)) ∧
      Q 2 ∈ ({u₁, u₂, u₃} : Finset (Fin c)) ∧ Q 0 ≠ c₁ ∧ Q 2 ≠ c₂ := fun c₁ c₂ ↦ by
    have hpig : (Q₁ 0 ≠ c₁ ∧ Q₁ 2 ≠ c₂) ∨ (Q₂ 0 ≠ c₁ ∧ Q₂ 2 ≠ c₂) ∨ (Q₃ 0 ≠ c₁ ∧ Q₃ 2 ≠ c₂) := by
      grind
    rcases hpig with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact ⟨Q₁, hQ₁, by simp [h10], by simp [h12_eq], ha, hb⟩
    · exact ⟨Q₂, hQ₂, by simp [h20], by simp [h22_eq], ha, hb⟩
    · exact ⟨Q₃, hQ₃, by simp [h30], by simp [h32_eq], ha, hb⟩
  by_cases hb_m0 : Q₅ 1 = m₀
  · by_cases hm1_e : m₁ = Q₄ 2
    · obtain ⟨Q, hQ, hQ0_u, hQ2_u, hQ0_r01, _⟩ := hexQ (R₀ 1) m₀
      have hr00_m1 : R₀ 0 = m₁ := horR₀.resolve_right (hb_m0 ▸ hr01_b)
      have hQ0_a := (ha_not_u _ hQ0_u).symm; have hQ2_a := (ha_not_u _ hQ2_u).symm
      have hQ0_r00 := (hr00_not_u _ hQ0_u).symm; have hQ2_r00 := (hr00_not_u _ hQ2_u).symm
      have hQ2_m0 := (hm0_not_u _ hQ2_u).symm
      have hr02_a : R₀ 2 ≠ Q₄ 1 := h52_eq ▸ ne_of_typed_ge_two_exact_one (i := 2) hR₀ hQ₅ rfl rfl
      have hr02_Q2 := ne_of_typed_ge_two_exact_one (i := 2) hR₀ hQ rfl rfl
      have hQ1_r01 := ne_of_typed_ge_two_exact_one (i := 1) hQ hR₀ rfl rfl
      have hQ1_b := ne_of_typed_ge_two_exact_one (i := 1) hQ hQ₅ rfl rfl
      have h50_Q0 := ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hQ rfl rfl
      have h50_r00 := ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hR₀ rfl rfl
      exact collide3 hS (q₁ := R₀) (q₂ := Q) (q₃ := Q₅)
        (avoids_of_typed (by simp) hQ rfl rfl) (avoids_of_typed (by simp) hR₀ rfl rfl)
        (avoids_of_typed (by simp) hR₀ rfl rfl) (avoids_of_typed (by simp) hQ₅ rfl rfl)
        (avoids_of_typed (by simp) hQ₅ rfl h52_eq.symm) (avoids_of_typed (by simp) hQ rfl rfl)
    · obtain ⟨Q, hQ, hQ0_u, hQ2_u, hQ0_m1, _⟩ := hexQ m₁ m₀
      have hQ0_e := (he_not_u _ hQ0_u).symm; have hQ2_e := (he_not_u _ hQ2_u).symm
      have hQ2_a := (ha_not_u _ hQ2_u).symm
      have hQ0_m0 := (hm0_not_u _ hQ0_u).symm; have hQ2_m0 := (hm0_not_u _ hQ2_u).symm
      have hQ1_m1 : Q 1 ≠ m₁ := pegColorCount_eq_zero_iff.mp
        (mem_missingColors_iff.mp hm₁) Q (mem_typedQuestions_iff.mp hQ).1
      have hQ1_a := ne_of_typed_ge_two_exact_one (i := 1) hQ hQ₄ rfl rfl
      have h40_Q0 := ne_of_typed_ge_two_exact_one (i := 0) hQ₄ hQ rfl rfl
      exact collide2 hS (q₁ := Q) (q₂ := Q₄)
        (avoids_of_typed (by simp) hQ rfl rfl) (avoidsOutside_of_missing _ hm₀)
        (avoidsOutside_of_missing _ hm₁) (avoids_of_typed (by simp) hQ₄ rfl rfl)
        (avoids_of_typed (by simp) hQ₄ rfl rfl) (avoids_of_typed (by simp) hQ rfl rfl)
  · obtain ⟨Q, hQ, hQ0_u, hQ2_u, hQ0_m1, hQ2_b⟩ := hexQ m₁ (Q₅ 1)
    have hQ0_a := (ha_not_u _ hQ0_u).symm; have hQ2_a := (ha_not_u _ hQ2_u).symm
    have hQ0_m0 := (hm0_not_u _ hQ0_u).symm; have hQ2_m0 := (hm0_not_u _ hQ2_u).symm
    have hQ1_m1 : Q 1 ≠ m₁ := pegColorCount_eq_zero_iff.mp
      (mem_missingColors_iff.mp hm₁) Q (mem_typedQuestions_iff.mp hQ).1
    have hQ1_b := ne_of_typed_ge_two_exact_one (i := 1) hQ hQ₅ rfl rfl
    have h50_Q0 := ne_of_typed_ge_two_exact_one (i := 0) hQ₅ hQ rfl rfl
    exact collide2 hS (q₁ := Q) (q₂ := Q₅)
      (avoids_of_typed (by simp) hQ rfl rfl) (avoidsOutside_of_missing _ hm₀)
      (avoidsOutside_of_missing _ hm₁) (avoids_of_typed (by simp) hQ₅ rfl rfl)
      (avoids_of_typed (by simp) hQ₅ rfl h52_eq.symm) (avoids_of_typed (by simp) hQ rfl rfl)

private lemma lem5b_01 {c : ℕ} (hc : 5 ≤ c) {S : Strategy 3 c} (hS : IsFeasible S)
    (h111 : typedQuestions S spec111 = ∅)
    (h0 : (missingColors S 0).Nonempty) (h1 : (missingColors S 1).Nonempty) :
    (twoOneQuestions S).card ≤ 5 := by
  obtain ⟨m₀, hm₀⟩ := h0; obtain ⟨m₁, hm₁⟩ := h1
  have h12_le : (typedQuestions S spec11Ge2).card ≤ 2 := by
    by_contra h; have h3 : 3 ≤ (typedQuestions S spec11Star).card := by
      rw [typedQuestions_spec11Star_eq_union, h111, Finset.empty_union]; omega
    rcases lem2d_three_11Star_exists_full_peg hc hS h3 with he | he <;> simp_all
  have h13_le := lem2e_card_1Star1_le_three hc hS
  rw [typedQuestions_spec1Star1_eq_union, h111, Finset.empty_union] at h13_le
  have h23_le := lem2e_card_Star11_le_three hc hS
  rw [typedQuestions_specStar11_eq_union, h111, Finset.empty_union] at h23_le
  by_contra hlt; rw [card_twoOneQuestions_eq] at hlt
  have hSsw := (isFeasible_permutePegsStrategy_iff permSwap01 S).mpr hS
  have hm₀_sw : m₁ ∈ missingColors (permutePegsStrategy permSwap01 S) 0 := by simpa using hm₁
  have hm₁_sw : m₀ ∈ missingColors (permutePegsStrategy permSwap01 S) 1 := by simpa using hm₀
  have hn_033 : ¬ (3 ≤ (typedQuestions S spec1Ge21).card ∧
      3 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b⟩ ↦ lem5b_not_three_three hc hS hm₀ hm₁ a b
  have hn_231 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧ 3 ≤ (typedQuestions S spec1Ge21).card ∧
      1 ≤ (typedQuestions S specGe211).card) :=
    fun ⟨a, b, d⟩ ↦ lem5b_not_two_three_one hc hS hm₀ hm₁ a b d
  have hn_213 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧ 1 ≤ (typedQuestions S spec1Ge21).card ∧
      3 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦
    lem5b_not_two_three_one hc hSsw hm₀_sw hm₁_sw
      (by simpa using a) (by simpa using d) (by simpa using b)
  have hn_222 : ¬ (2 ≤ (typedQuestions S spec11Ge2).card ∧ 2 ≤ (typedQuestions S spec1Ge21).card ∧
      2 ≤ (typedQuestions S specGe211).card) :=
    fun ⟨a, b, d⟩ ↦ lem5b_not_two_two_two hc hS hm₀ hm₁ a b d
  have hn_132 : ¬ (1 ≤ (typedQuestions S spec11Ge2).card ∧ 3 ≤ (typedQuestions S spec1Ge21).card ∧
      2 ≤ (typedQuestions S specGe211).card) :=
    fun ⟨a, b, d⟩ ↦ lem5b_not_one_three_two hc hS hm₀ hm₁ a b d
  have hn_123 : ¬ (1 ≤ (typedQuestions S spec11Ge2).card ∧ 2 ≤ (typedQuestions S spec1Ge21).card ∧
      3 ≤ (typedQuestions S specGe211).card) := fun ⟨a, b, d⟩ ↦
    lem5b_not_one_three_two hc hSsw hm₀_sw hm₁_sw
      (by simpa using a) (by simpa using d) (by simpa using b)
  omega

/-- If a feasible `3`-peg strategy (`c ≥ 5`) contains no `(1, 1, 1)`-questions and has missing
colors on two distinct pegs `i ≠ j`, then `(twoOneQuestions S).card ≤ 5`. -/
theorem lem5b_card_twoOne_le_five_of_no_111_and_two_missing {c : ℕ} (hc : 5 ≤ c)
    {S : Strategy 3 c} (hS : IsFeasible S) (h111 : typedQuestions S spec111 = ∅)
    {i j : Fin 3} (hij : i ≠ j)
    (hi : (missingColors S i).Nonempty) (hj : (missingColors S j).Nonempty) :
    (twoOneQuestions S).card ≤ 5 := by
  have h111_perm : ∀ π : Equiv.Perm (Fin 3),
      typedQuestions (permutePegsStrategy π S) spec111 = ∅ := fun π ↦ by
    rw [typedQuestions_permutePegsStrategy, spec111_comp, h111, Finset.map_empty]
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => exact (hij rfl).elim
  | ⟨0, _⟩, ⟨1, _⟩ => exact lem5b_01 hc hS h111 hi hj
  | ⟨1, _⟩, ⟨0, _⟩ => exact lem5b_01 hc hS h111 hj hi
  | ⟨0, _⟩, ⟨2, _⟩ =>
    simpa using lem5b_01 hc ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
      (h111_perm perm1Star1) (by simpa [perm1Star1_symm] using hi)
      (by simpa [perm1Star1_symm] using hj)
  | ⟨2, _⟩, ⟨0, _⟩ =>
    simpa using lem5b_01 hc ((isFeasible_permutePegsStrategy_iff perm1Star1 S).mpr hS)
      (h111_perm perm1Star1) (by simpa [perm1Star1_symm] using hj)
      (by simpa [perm1Star1_symm] using hi)
  | ⟨1, _⟩, ⟨2, _⟩ =>
    simpa using lem5b_01 hc ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
      (h111_perm permStar11)
      (by simpa using (hi : (missingColors S 1).Nonempty))
      (by simpa using (hj : (missingColors S 2).Nonempty))
  | ⟨2, _⟩, ⟨1, _⟩ =>
    simpa using lem5b_01 hc ((isFeasible_permutePegsStrategy_iff permStar11 S).mpr hS)
      (h111_perm permStar11)
      (by simpa using (hj : (missingColors S 1).Nonempty))
      (by simpa using (hi : (missingColors S 2).Nonempty))

end Papers.arxiv_2210_04652
