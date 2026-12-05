module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.DehnTheorem
import Mathlib.Tactic

/-!
# Harmonic Potential Uniqueness and Almost-Integer Tilings

Formalization of `Lemma l:insteadofnetworks`, `Lemma maintheorem`, `Theorem intro_keycorollary`,
repaired `Theorem rectangletheorem`, and `Lemma rectanglelemma` from Sections 3 and 5
(`main.tex:683-787, 1105-1171`) of `arXiv:2201.11545`.
-/

namespace Papers.arxiv_2201_11545

public section

open BoxIntegral

/-- Lemma `l:insteadofnetworks` (`main.tex:683-755`): if `r : ℝ → ℝ` matches `R.lower 1` and
`R.upper 1` on the bottom and top of `R` and satisfies the cross-multiplied Kirchhoff condition
`(b_i - a_i) * (r d_i - r c_i) = (r b_i - r a_i) * (d_i - c_i)` on every tile, then
`r (B.lower 1) = B.lower 1` and `r (B.upper 1) = B.upper 1` for every tile `B ∈ π.boxes`. -/
theorem rectangle_tiling_potential_eq_on_y {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (r : ℝ → ℝ)
    (hrc : r (R.lower 1) = R.lower 1) (hrd : r (R.upper 1) = R.upper 1)
    (hcond : ∀ B ∈ π.boxes,
      (B.upper 0 - B.lower 0) * (r (B.upper 1) - r (B.lower 1)) =
        (r (B.upper 0) - r (B.lower 0)) * (B.upper 1 - B.lower 1)) :
    ∀ B ∈ π.boxes, r (B.lower 1) = B.lower 1 ∧ r (B.upper 1) = B.upper 1 := by
  classical
  let δ : ℝ → ℝ := fun x ↦ r x - x
  have hδc : δ (R.lower 1) = 0 := sub_eq_zero.mpr hrc
  have hδd : δ (R.upper 1) = 0 := sub_eq_zero.mpr hrd
  have hδcond : ∀ B ∈ π.boxes,
      (B.upper 0 - B.lower 0) * (δ (B.upper 1) - δ (B.lower 1)) =
        (δ (B.upper 0) - δ (B.lower 0)) * (B.upper 1 - B.lower 1) := by
    intro B hB
    have hBcond := hcond B hB
    dsimp [δ]
    linarith
  let topSet : ℝ → Finset (Box (Fin 2)) := fun h ↦ π.boxes.filter (fun B ↦ B.upper 1 = h)
  let botSet : ℝ → Finset (Box (Fin 2)) := fun h ↦ π.boxes.filter (fun B ↦ B.lower 1 = h)
  have hlevel : ∀ h ∈ Set.Ioo (R.lower 1) (R.upper 1),
      ∑ B ∈ topSet h, (δ (B.upper 0) - δ (B.lower 0)) =
        ∑ B ∈ botSet h, (δ (B.upper 0) - δ (B.lower 0)) := by
    intro h hh
    have hdisj_top : Set.Pairwise (topSet h : Set (Box (Fin 2)))
        (Function.onFun Disjoint fun B ↦ Set.Ioc (B.lower 0) (B.upper 0)) := by
      intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_filter.mp hB₁ with ⟨hB₁m, hB₁u⟩
      rcases Finset.mem_filter.mp hB₂ with ⟨hB₂m, hB₂u⟩
      have hp₁ : ![x, h] ∈ B₁ := vec_mem_box_iff.mpr ⟨hx₁, hB₁u ▸ B₁.lower_lt_upper 1, hB₁u.ge⟩
      have hp₂ : ![x, h] ∈ B₂ := vec_mem_box_iff.mpr ⟨hx₂, hB₂u ▸ B₂.lower_lt_upper 1, hB₂u.ge⟩
      exact hne (π.eq_of_mem_of_mem hB₁m hB₂m hp₁ hp₂)
    have hdisj_bot : Set.Pairwise (botSet h : Set (Box (Fin 2)))
        (Function.onFun Disjoint fun B ↦ Set.Ioc (B.lower 0) (B.upper 0)) := by
      intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_filter.mp hB₁ with ⟨hB₁m, hB₁l⟩
      rcases Finset.mem_filter.mp hB₂ with ⟨hB₂m, hB₂l⟩
      let y : ℝ := (h + min (B₁.upper 1) (B₂.upper 1)) / 2
      have hm : h < min (B₁.upper 1) (B₂.upper 1) :=
        lt_min (hB₁l ▸ B₁.lower_lt_upper 1) (hB₂l ▸ B₂.lower_lt_upper 1)
      have hp₁ : ![x, y] ∈ B₁ := vec_mem_box_iff.mpr ⟨hx₁,
        ⟨by dsimp only [y]; linarith [hB₁l],
          by dsimp only [y]; linarith [min_le_left (B₁.upper 1) (B₂.upper 1)]⟩⟩
      have hp₂ : ![x, y] ∈ B₂ := vec_mem_box_iff.mpr ⟨hx₂,
        ⟨by dsimp only [y]; linarith [hB₂l],
          by dsimp only [y]; linarith [min_le_right (B₁.upper 1) (B₂.upper 1)]⟩⟩
      exact hne (π.eq_of_mem_of_mem hB₁m hB₂m hp₁ hp₂)
    have hunion : (⋃ B ∈ topSet h, Set.Ioc (B.lower 0) (B.upper 0)) =
        ⋃ B ∈ botSet h, Set.Ioc (B.lower 0) (B.upper 0) := by
      ext x
      simp only [Set.mem_iUnion₂]
      constructor
      · rintro ⟨B, hB, hx⟩
        rcases Finset.mem_filter.mp hB with ⟨hBm, hBu⟩
        let S_above : Finset ℝ :=
          (π.boxes.image (fun B' ↦ B'.lower 1) ∪ {R.upper 1}).filter (h < ·)
        have hS_ne : S_above.Nonempty :=
          ⟨R.upper 1, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), hh.2⟩⟩
        let m : ℝ := S_above.min' hS_ne
        have hm_gt : h < m := (Finset.mem_filter.mp (S_above.min'_mem hS_ne)).2
        let y : ℝ := (h + m) / 2
        have hy_gt : h < y := by dsimp only [y]; linarith
        have hy_lt_m : y < m := by dsimp only [y]; linarith
        have hm_le_R : m ≤ R.upper 1 :=
          S_above.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (by simp), hh.2⟩)
        have hleR := Box.le_iff_bounds.mp (π.le_of_mem hBm)
        have hpR : ![x, y] ∈ R := vec_mem_box_iff.mpr
          ⟨Set.Ioc_subset_Ioc (hleR.1 0) (hleR.2 0) hx, ⟨by linarith [hh.1], by linarith⟩⟩
        obtain ⟨B', hB', hpB'⟩ := hπ ![x, y] hpR
        obtain ⟨hxB', hyB'⟩ := vec_mem_box_iff.mp hpB'
        have hB'l_le : B'.lower 1 ≤ h := by
          by_contra hgt
          push Not at hgt
          have hmem_S : B'.lower 1 ∈ S_above := Finset.mem_filter.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB'), hgt⟩
          have hm_le : m ≤ B'.lower 1 := S_above.min'_le _ hmem_S
          linarith [hy_lt_m, hm_le, hyB'.1]
        have hB'l_eq : B'.lower 1 = h := by
          refine le_antisymm hB'l_le ?_
          by_contra hlt
          push Not at hlt
          have hpB'_h : ![x, h] ∈ B' := vec_mem_box_iff.mpr ⟨hxB', ⟨hlt, hy_gt.le.trans hyB'.2⟩⟩
          have hpB_h : ![x, h] ∈ B :=
            vec_mem_box_iff.mpr ⟨hx, ⟨hBu ▸ B.lower_lt_upper 1, hBu.ge⟩⟩
          have heqB := π.eq_of_mem_of_mem hB' hBm hpB'_h hpB_h
          rw [heqB, hBu] at hyB'
          linarith [hyB'.2]
        exact ⟨B', Finset.mem_filter.mpr ⟨hB', hB'l_eq⟩, hxB'⟩
      · rintro ⟨B, hB, hx⟩
        rcases Finset.mem_filter.mp hB with ⟨hBm, hBl⟩
        have hleR := Box.le_iff_bounds.mp (π.le_of_mem hBm)
        have hpR : ![x, h] ∈ R :=
          vec_mem_box_iff.mpr ⟨Set.Ioc_subset_Ioc (hleR.1 0) (hleR.2 0) hx, ⟨hh.1, hh.2.le⟩⟩
        obtain ⟨B', hB', hpB'⟩ := hπ ![x, h] hpR
        obtain ⟨hxB', hhB'⟩ := vec_mem_box_iff.mp hpB'
        have hB'u_eq : B'.upper 1 = h := by
          refine le_antisymm ?_ hhB'.2
          by_contra hgt
          push Not at hgt
          let y : ℝ := (h + min (B.upper 1) (B'.upper 1)) / 2
          have hm : h < min (B.upper 1) (B'.upper 1) :=
            lt_min (hBl ▸ B.lower_lt_upper 1) hgt
          have hpB_y : ![x, y] ∈ B := vec_mem_box_iff.mpr
            ⟨hx, ⟨by dsimp only [y]; linarith [hBl],
              by dsimp only [y]; linarith [min_le_left (B.upper 1) (B'.upper 1)]⟩⟩
          have hpB'_y : ![x, y] ∈ B' := vec_mem_box_iff.mpr
            ⟨hxB', ⟨by dsimp only [y]; linarith [hhB'.1],
              by dsimp only [y]; linarith [min_le_right (B.upper 1) (B'.upper 1)]⟩⟩
          have heqB := π.eq_of_mem_of_mem hB' hBm hpB'_y hpB_y
          rw [heqB, hBl] at hhB'
          exact lt_irrefl h hhB'.1
        exact ⟨B', Finset.mem_filter.mpr ⟨hB', hB'u_eq⟩, hxB'⟩
    exact sum_sub_eq_sum_of_iUnion_Ioc_eq
      (fun B _ ↦ B.lower_lt_upper 0) (fun B _ ↦ B.lower_lt_upper 0)
      hdisj_top hdisj_bot hunion δ
  let H : Finset ℝ := π.boxes.image (fun B ↦ B.lower 1) ∪ π.boxes.image (fun B ↦ B.upper 1)
  have hH_range : ∀ h ∈ H, R.lower 1 ≤ h ∧ h ≤ R.upper 1 := by
    intro h hh
    rcases Finset.mem_union.mp hh with hmem | hmem <;>
      rcases Finset.mem_image.mp hmem with ⟨B, hB, rfl⟩
    · have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
      exact ⟨hle.1 1, (B.lower_lt_upper 1).le.trans (hle.2 1)⟩
    · have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
      exact ⟨(hle.1 1).trans (B.lower_lt_upper 1).le, hle.2 1⟩
  have hH_mul : ∀ h ∈ H,
      (∑ B ∈ topSet h, (δ (B.upper 0) - δ (B.lower 0))) * δ h =
        (∑ B ∈ botSet h, (δ (B.upper 0) - δ (B.lower 0))) * δ h := by
    intro h hh
    obtain ⟨hlo, hhi⟩ := hH_range h hh
    by_cases hc : h = R.lower 1
    · simp [hc, hδc]
    · by_cases hd : h = R.upper 1
      · simp [hd, hδd]
      · rw [hlevel h ⟨lt_of_le_of_ne hlo (Ne.symm hc), lt_of_le_of_ne hhi hd⟩]
  have hsum_top :
      ∑ B ∈ π.boxes, (δ (B.upper 0) - δ (B.lower 0)) * δ (B.upper 1) =
        ∑ h ∈ H, (∑ B ∈ topSet h, (δ (B.upper 0) - δ (B.lower 0))) * δ h := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := π.boxes) (t := H) (g := fun B ↦ B.upper 1)
      (fun B hB ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  have hsum_bot :
      ∑ B ∈ π.boxes, (δ (B.upper 0) - δ (B.lower 0)) * δ (B.lower 1) =
        ∑ h ∈ H, (∑ B ∈ botSet h, (δ (B.upper 0) - δ (B.lower 0))) * δ h := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := π.boxes) (t := H) (g := fun B ↦ B.lower 1)
      (fun B hB ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB))]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun B hB ↦ by rw [(Finset.mem_filter.mp hB).2]
  have hsum_zero :
      ∑ B ∈ π.boxes, ((B.upper 0 - B.lower 0) / (B.upper 1 - B.lower 1)) *
        (δ (B.upper 1) - δ (B.lower 1)) ^ 2 = 0 := by
    have hterm : ∀ B ∈ π.boxes,
        ((B.upper 0 - B.lower 0) / (B.upper 1 - B.lower 1)) *
            (δ (B.upper 1) - δ (B.lower 1)) ^ 2 =
          (δ (B.upper 0) - δ (B.lower 0)) * δ (B.upper 1) -
            (δ (B.upper 0) - δ (B.lower 0)) * δ (B.lower 1) := by
      intro B hB
      have hy_ne : B.upper 1 - B.lower 1 ≠ 0 := (sub_pos.mpr (B.lower_lt_upper 1)).ne'
      have hBcond := hδcond B hB
      field_simp [hy_ne]
      calc (B.upper 0 - B.lower 0) * (δ (B.upper 1) - δ (B.lower 1)) ^ 2
          = ((B.upper 0 - B.lower 0) * (δ (B.upper 1) - δ (B.lower 1))) *
              (δ (B.upper 1) - δ (B.lower 1)) := by ring
        _ = ((δ (B.upper 0) - δ (B.lower 0)) * (B.upper 1 - B.lower 1)) *
              (δ (B.upper 1) - δ (B.lower 1)) := by rw [hBcond]
        _ = (B.upper 1 - B.lower 1) * (δ (B.upper 1) - δ (B.lower 1)) *
              (δ (B.upper 0) - δ (B.lower 0)) := by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, hsum_top, hsum_bot, sub_eq_zero]
    exact Finset.sum_congr rfl hH_mul
  have hnonneg : ∀ B ∈ π.boxes,
      0 ≤ ((B.upper 0 - B.lower 0) / (B.upper 1 - B.lower 1)) *
        (δ (B.upper 1) - δ (B.lower 1)) ^ 2 := fun B _ ↦ mul_nonneg
    (div_nonneg (sub_pos.mpr (B.lower_lt_upper 0)).le (sub_pos.mpr (B.lower_lt_upper 1)).le)
    (sq_nonneg _)
  have hB_diff : ∀ B ∈ π.boxes, δ (B.upper 1) = δ (B.lower 1) := by
    intro B hB
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero B hB
    have hpos_coeff : 0 < (B.upper 0 - B.lower 0) / (B.upper 1 - B.lower 1) :=
      div_pos (sub_pos.mpr (B.lower_lt_upper 0)) (sub_pos.mpr (B.lower_lt_upper 1))
    have hsq0 : (δ (B.upper 1) - δ (B.lower 1)) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hpos_coeff.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hH_zero : ∀ k : ℕ, ∀ y ∈ H, (H.filter (· < y)).card = k → δ y = 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro y hy hcard
      have hy_range : R.lower 1 ≤ y ∧ y ≤ R.upper 1 := by
        rcases Finset.mem_union.mp hy with hy' | hy' <;>
          rcases Finset.mem_image.mp hy' with ⟨B, hB, rfl⟩
        · have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
          exact ⟨hle.1 1, (B.lower_lt_upper 1).le.trans (hle.2 1)⟩
        · have hle := Box.le_iff_bounds.mp (π.le_of_mem hB)
          exact ⟨(hle.1 1).trans (B.lower_lt_upper 1).le, hle.2 1⟩
      by_cases hbot : y = R.lower 1
      · rw [hbot, hδc]
      · have hy_gt : R.lower 1 < y := lt_of_le_of_ne hy_range.1 (Ne.symm hbot)
        have hex_top : ∃ B ∈ π.boxes, B.upper 1 = y := by
          rcases Finset.mem_union.mp hy with hy' | hy'
          · rcases Finset.mem_image.mp hy' with ⟨B₀, hB₀, hB₀l⟩
            have hle₀ := Box.le_iff_bounds.mp (π.le_of_mem hB₀)
            have hpR : ![B₀.upper 0, y] ∈ R := vec_mem_box_iff.mpr
              ⟨⟨lt_of_le_of_lt (hle₀.1 0) (B₀.lower_lt_upper 0), hle₀.2 0⟩, ⟨hy_gt, hy_range.2⟩⟩
            obtain ⟨B, hB, hpB⟩ := hπ ![B₀.upper 0, y] hpR
            obtain ⟨hxB, hyB⟩ := vec_mem_box_iff.mp hpB
            refine ⟨B, hB, le_antisymm ?_ hyB.2⟩
            by_contra hgt
            push Not at hgt
            let z : ℝ := (y + min (B₀.upper 1) (B.upper 1)) / 2
            have hm : y < min (B₀.upper 1) (B.upper 1) :=
              lt_min (hB₀l ▸ B₀.lower_lt_upper 1) hgt
            have hpB₀_z : ![B₀.upper 0, z] ∈ B₀ := vec_mem_box_iff.mpr ⟨⟨B₀.lower_lt_upper 0,
              le_rfl⟩, ⟨by dsimp only [z]; linarith [hB₀l],
                by dsimp only [z]; linarith [min_le_left (B₀.upper 1) (B.upper 1)]⟩⟩
            have hpB_z : ![B₀.upper 0, z] ∈ B := vec_mem_box_iff.mpr ⟨hxB,
              ⟨by dsimp only [z]; linarith [hyB.1],
                by dsimp only [z]; linarith [min_le_right (B₀.upper 1) (B.upper 1)]⟩⟩
            have heqB := π.eq_of_mem_of_mem hB hB₀ hpB_z hpB₀_z
            rw [heqB, hB₀l] at hyB
            exact lt_irrefl y hyB.1
          · exact Finset.mem_image.mp hy'
        rcases hex_top with ⟨B, hB, rfl⟩
        have hBl_mem : B.lower 1 ∈ H := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB)
        have hBl_lt : B.lower 1 < B.upper 1 := B.lower_lt_upper 1
        have hss : H.filter (· < B.lower 1) ⊂ H.filter (· < B.upper 1) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨B.lower 1, Finset.mem_filter.mpr ⟨hBl_mem, hBl_lt⟩,
              fun hm ↦ lt_irrefl _ (Finset.mem_filter.mp hm).2⟩
          · intro z hz
            rcases Finset.mem_filter.mp hz with ⟨hzH, hzlt⟩
            exact Finset.mem_filter.mpr ⟨hzH, hzlt.trans hBl_lt⟩
        have hlt_card : (H.filter (· < B.lower 1)).card < k := by
          rw [← hcard]; exact Finset.card_lt_card hss
        rw [hB_diff B hB, ih _ hlt_card _ hBl_mem rfl]
  intro B hB
  refine ⟨sub_eq_zero.mp (hH_zero _ _ ?_ rfl), sub_eq_zero.mp (hH_zero _ _ ?_ rfl)⟩
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hB)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hB)

/-- Lemma `maintheorem` (`main.tex:763-777`): if a rectangle with integer `y`-coordinates is
partitioned into squares such that no tile vertex lies on any `1/2`-shifted grid line and each
square meets equal numbers of `1/2`-shifted vertical and horizontal grid lines, then each square
has side length equal to its `1/2`-shifted grid count (and in particular a positive integer). -/
theorem square_tiling_side_eq_halfGrid_of_int_y {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (hsq : ∀ B ∈ π.boxes, IsSquare B)
    (hy : ∃ m n : ℤ, R.lower 1 = m ∧ R.upper 1 = n)
    (hnovtx : ∀ B ∈ π.boxes, ∀ k : ℤ, ∀ x y : ℝ,
      (x = B.lower 0 ∨ x = B.upper 0) → (y = B.lower 1 ∨ y = B.upper 1) →
      ![x, y] ∉ halfShiftedVerticalLine k ∧ ![x, y] ∉ halfShiftedHorizontalLine k)
    (hequal : ∀ B ∈ π.boxes,
      halfIntOpenCount (B.lower 0) (B.upper 0) = halfIntOpenCount (B.lower 1) (B.upper 1)) :
    ∀ B ∈ π.boxes,
      B.upper 1 - B.lower 1 = (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) ∧
        ∃ k : ℕ, 0 < k ∧ B.upper 0 - B.lower 0 = (k : ℝ) ∧ B.upper 1 - B.lower 1 = (k : ℝ) := by
  let r : ℝ → ℝ := fun x ↦ (round x : ℝ)
  rcases hy with ⟨m, n, hm, hn⟩
  have hrc : r (R.lower 1) = R.lower 1 := by simp [r, hm]
  have hrd : r (R.upper 1) = R.upper 1 := by simp [r, hn]
  have hr_sub : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      (halfIntOpenCount (B.lower i) (B.upper i) : ℝ) = r (B.upper i) - r (B.lower i) := by
    intro B hB i
    have hnh := fract_ne_half_of_hnovtx hnovtx hB i
    have := congr_arg (Int.cast : ℤ → ℝ)
      (halfIntOpenCount_eq_round_sub (B.lower_lt_upper i).le hnh.1 hnh.2)
    simpa [r] using this
  have hcond : ∀ B ∈ π.boxes,
      (B.upper 0 - B.lower 0) * (r (B.upper 1) - r (B.lower 1)) =
        (r (B.upper 0) - r (B.lower 0)) * (B.upper 1 - B.lower 1) := by
    intro B hB
    have hreq : r (B.upper 0) - r (B.lower 0) = r (B.upper 1) - r (B.lower 1) := by
      rw [← hr_sub B hB 0, ← hr_sub B hB 1, hequal B hB]
    rw [hreq, (isSquare_def B).mp (hsq B hB)]
    ring
  have hpot := rectangle_tiling_potential_eq_on_y hπ r hrc hrd hcond
  intro B hB
  have hside1 : B.upper 1 - B.lower 1 = (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) := by
    rw [hr_sub B hB 1, (hpot B hB).1, (hpot B hB).2]
  have hkpos : 0 < halfIntOpenCount (B.lower 1) (B.upper 1) := by
    have hlt : (0 : ℝ) < (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) := by
      rw [← hside1]; exact sub_pos.mpr (B.lower_lt_upper 1)
    exact Nat.cast_pos.mp hlt
  refine ⟨hside1, halfIntOpenCount (B.lower 1) (B.upper 1), hkpos, ?_, hside1⟩
  rw [(isSquare_def B).mp (hsq B hB), hside1]

/-- Theorem `intro_keycorollary` (`main.tex:203-215, 784-787`): if a rectangle `R` is tiled by
squares, has either both `x`-coordinates or both `y`-coordinates of its corners integral, and
every vertex coordinate of every square tile lies within distance `< 1 / 4` of an integer, then
all square tiles have positive integer side lengths. -/
theorem square_tiling_integer_sides_of_distToInt_lt_quarter {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (hsq : ∀ B ∈ π.boxes, IsSquare B)
    (hrect : (∃ m n : ℤ, R.lower 0 = m ∧ R.upper 0 = n) ∨
      (∃ m n : ℤ, R.lower 1 = m ∧ R.upper 1 = n))
    (hdist : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Real.distToInt (B.lower i) < 1 / 4 ∧ Real.distToInt (B.upper i) < 1 / 4) :
    ∀ B ∈ π.boxes,
      ∃ k : ℕ, 0 < k ∧ B.upper 0 - B.lower 0 = (k : ℝ) ∧ B.upper 1 - B.lower 1 = (k : ℝ) := by
  have aux : ∀ {R' : Box (Fin 2)} {π' : Prepartition R'},
      π'.IsPartition → (∀ B ∈ π'.boxes, IsSquare B) →
      (∃ m n : ℤ, R'.lower 1 = m ∧ R'.upper 1 = n) →
      (∀ B ∈ π'.boxes, ∀ i : Fin 2,
        Real.distToInt (B.lower i) < 1 / 4 ∧ Real.distToInt (B.upper i) < 1 / 4) →
      ∀ B ∈ π'.boxes,
        ∃ k : ℕ, 0 < k ∧ B.upper 0 - B.lower 0 = (k : ℝ) ∧ B.upper 1 - B.lower 1 = (k : ℝ) := by
    intro R' π' hπ' hsq' hy' hdist' B hB
    have hequal' : ∀ B ∈ π'.boxes,
        halfIntOpenCount (B.lower 0) (B.upper 0) = halfIntOpenCount (B.lower 1) (B.upper 1) := by
      intro B' hB'
      have hd0 := hdist' B' hB' 0
      have hd1 := hdist' B' hB' 1
      exact square_halfGrid_count_eq_of_distToInt_lt_quarter hd0.1 hd0.2 hd1.1 hd1.2
        ((isSquare_def B').mp (hsq' B' hB')) (sub_pos.mpr (B'.lower_lt_upper 0))
    exact (square_tiling_side_eq_halfGrid_of_int_y hπ' hsq' hy'
      (hnovtx_of_hdist hdist') hequal' B hB).2
  rcases hrect with hx | hy
  · intro B hB
    have hπs : (prepartitionSwap π).IsPartition := isPartition_prepartitionSwap hπ
    have hsqs : ∀ B' ∈ (prepartitionSwap π).boxes, IsSquare B' := by
      intro B' hB'
      rw [Prepartition.mem_boxes, mem_prepartitionSwap] at hB'
      rcases hB' with ⟨K, hK, rfl⟩
      rw [← Prepartition.mem_boxes] at hK
      rw [isSquare_def]
      simpa using ((isSquare_def K).mp (hsq K hK)).symm
    have hys : ∃ m n : ℤ, (boxSwap R).lower 1 = m ∧ (boxSwap R).upper 1 = n := by
      rcases hx with ⟨m, n, hm, hn⟩
      exact ⟨m, n, by simpa using hm, by simpa using hn⟩
    have hdists : ∀ B' ∈ (prepartitionSwap π).boxes, ∀ i : Fin 2,
        Real.distToInt (B'.lower i) < 1 / 4 ∧ Real.distToInt (B'.upper i) < 1 / 4 := by
      intro B' hB' i
      rw [Prepartition.mem_boxes, mem_prepartitionSwap] at hB'
      rcases hB' with ⟨K, hK, rfl⟩
      rw [← Prepartition.mem_boxes] at hK
      simpa using hdist K hK (Fin.rev i)
    have hBswap : boxSwap B ∈ (prepartitionSwap π).boxes := by
      rw [Prepartition.mem_boxes, mem_prepartitionSwap]
      exact ⟨B, (Prepartition.mem_boxes π).mpr hB, rfl⟩
    obtain ⟨k, hk, h0, h1⟩ := aux hπs hsqs hys hdists (boxSwap B) hBswap
    have hr0 : Fin.rev (0 : Fin 2) = 1 := rfl
    have hr1 : Fin.rev (1 : Fin 2) = 0 := rfl
    simp only [boxSwap_upper, boxSwap_lower, hr0, hr1] at h0 h1
    exact ⟨k, hk, h1, h0⟩
  · exact aux hπ hsq hy hdist

/-- Repaired Theorem `rectangletheorem` (`main.tex:1105-1118`, open-interval count): if a
rectangle with integer `y`-coordinates is tiled by rectangles of aspect ratios `p_i / q_i`
(`p_i, q_i > 0`), no `x`- or `y`-coordinate of any tile has fractional part `1/2`, and the
`1/2`-shifted horizontal and vertical grid counts satisfy `q_i * h_i = p_i * v_i`, then each tile
has horizontal side length equal to `halfIntOpenCount (B.lower 0) (B.upper 0)`. -/
theorem rectangle_tiling_width_eq_halfGrid_open {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (p q : Box (Fin 2) → ℕ)
    (hp : ∀ B ∈ π.boxes, 0 < p B) (hq : ∀ B ∈ π.boxes, 0 < q B)
    (hratio : ∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B))
    (hy : ∃ m n : ℤ, R.lower 1 = m ∧ R.upper 1 = n)
    (hnohalf : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2)
    (hequal : ∀ B ∈ π.boxes,
      (q B : ℝ) * (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) =
        (p B : ℝ) * (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ)) :
    ∀ B ∈ π.boxes, B.upper 0 - B.lower 0 = (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) := by
  let r : ℝ → ℝ := fun x ↦ (round x : ℝ)
  rcases hy with ⟨m, n, hm, hn⟩
  have hrc : r (R.lower 1) = R.lower 1 := by simp [r, hm]
  have hrd : r (R.upper 1) = R.upper 1 := by simp [r, hn]
  have hr_sub : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      r (B.upper i) - r (B.lower i) = (halfIntOpenCount (B.lower i) (B.upper i) : ℝ) := by
    intro B hB i
    have hnh := hnohalf B hB i
    have := congr_arg (Int.cast : ℤ → ℝ)
      (halfIntOpenCount_eq_round_sub (B.lower_lt_upper i).le hnh.1 hnh.2)
    simpa [r] using this.symm
  have hcond : ∀ B ∈ π.boxes,
      (B.upper 0 - B.lower 0) * (r (B.upper 1) - r (B.lower 1)) =
        (r (B.upper 0) - r (B.lower 0)) * (B.upper 1 - B.lower 1) := by
    intro B hB
    have hq_ne : (q B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq B hB).ne'
    have hrat := (hasAspectRatio_def B (p B) (q B)).mp (hratio B hB)
    have hgrid := hequal B hB
    rw [← hr_sub B hB 0, ← hr_sub B hB 1] at hgrid
    apply mul_left_cancel₀ hq_ne
    calc (q B : ℝ) * ((B.upper 0 - B.lower 0) * (r (B.upper 1) - r (B.lower 1)))
        = (B.upper 0 - B.lower 0) * ((q B : ℝ) * (r (B.upper 1) - r (B.lower 1))) := by ring
      _ = (B.upper 0 - B.lower 0) * ((p B : ℝ) * (r (B.upper 0) - r (B.lower 0))) := by
          rw [hgrid]
      _ = ((p B : ℝ) * (B.upper 0 - B.lower 0)) * (r (B.upper 0) - r (B.lower 0)) := by ring
      _ = ((q B : ℝ) * (B.upper 1 - B.lower 1)) * (r (B.upper 0) - r (B.lower 0)) := by
          rw [hrat]
      _ = (q B : ℝ) * ((r (B.upper 0) - r (B.lower 0)) * (B.upper 1 - B.lower 1)) := by ring
  have hpot := rectangle_tiling_potential_eq_on_y hπ r hrc hrd hcond
  intro B hB
  have hp_ne : (p B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hp B hB).ne'
  have hrat := (hasAspectRatio_def B (p B) (q B)).mp (hratio B hB)
  have hside1 : B.upper 1 - B.lower 1 = (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) := by
    rw [← hr_sub B hB 1, (hpot B hB).1, (hpot B hB).2]
  apply mul_left_cancel₀ hp_ne
  rw [← hrat, hside1, hequal B hB]

/-- Repaired Theorem `rectangletheorem` (`main.tex:1105-1118`, closed-interval count): if a
rectangle with integer `y`-coordinates is tiled by rectangles of aspect ratios `p_i / q_i`
(`p_i, q_i > 0`), no `x`- or `y`-coordinate of any tile has fractional part `1/2`, and the closed
`1/2`-shifted grid counts satisfy `q_i * h_i = p_i * v_i`, then each tile has horizontal side
length equal to `halfIntClosedCount (B.lower 0) (B.upper 0)`. -/
theorem rectangle_tiling_width_eq_halfGrid_closed {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (p q : Box (Fin 2) → ℕ)
    (hp : ∀ B ∈ π.boxes, 0 < p B) (hq : ∀ B ∈ π.boxes, 0 < q B)
    (hratio : ∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B))
    (hy : ∃ m n : ℤ, R.lower 1 = m ∧ R.upper 1 = n)
    (hnohalf : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2)
    (hequal : ∀ B ∈ π.boxes,
      (q B : ℝ) * (halfIntClosedCount (B.lower 1) (B.upper 1) : ℝ) =
        (p B : ℝ) * (halfIntClosedCount (B.lower 0) (B.upper 0) : ℝ)) :
    ∀ B ∈ π.boxes, B.upper 0 - B.lower 0 = (halfIntClosedCount (B.lower 0) (B.upper 0) : ℝ) := by
  have hopen_eq_closed : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      halfIntClosedCount (B.lower i) (B.upper i) = halfIntOpenCount (B.lower i) (B.upper i) := by
    intro B hB i
    have hnh := hnohalf B hB i
    rw [halfIntClosedCount_def, halfIntOpenCount_def, halfIntClosedSet_eq_open hnh.1 hnh.2]
  have hequal_open : ∀ B ∈ π.boxes,
      (q B : ℝ) * (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) =
        (p B : ℝ) * (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) := by
    intro B hB
    simpa only [← hopen_eq_closed B hB 0, ← hopen_eq_closed B hB 1] using hequal B hB
  intro B hB
  rw [hopen_eq_closed B hB 0]
  exact rectangle_tiling_width_eq_halfGrid_open hπ p q hp hq hratio hy hnohalf hequal_open B hB

private theorem halfIntOpenCount_eq_mul_of_distToInt {l u c : ℝ} {m M : ℕ}
    (hlu : l ≤ u) (hm : 0 < m) (hmM : m ≤ M)
    (hl : Real.distToInt l < 1 / 4) (hu : Real.distToInt u < 1 / 4)
    (hc : Real.distToInt c ≤ 1 / (2 * (M : ℝ))) (hcm : c * (m : ℝ) = u - l) :
    (halfIntOpenCount l u : ℤ) = round c * (m : ℤ) := by
  have hfl : Int.fract l ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith)
  have hfu : Int.fract u ≠ 1 / 2 := fract_ne_half_of_distToInt_lt_half (by linarith)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le hm_pos (Nat.cast_le.mpr hmM)
  have hδ : |c - (round c : ℝ)| ≤ 1 / (2 * (M : ℝ)) := by
    simpa only [Real.distToInt_def] using hc
  rw [Real.distToInt_def] at hl hu
  have habs : |((round u - round l - round c * (m : ℤ) : ℤ) : ℝ)| < 1 := by
    have heq : ((round u - round l - round c * (m : ℤ) : ℤ) : ℝ) =
        (c - (round c : ℝ)) * (m : ℝ) - (u - round u) + (l - round l) := by
      push_cast; linarith [hcm]
    rw [heq]
    have hmul : |(c - (round c : ℝ)) * (m : ℝ)| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hm_pos]
      calc |c - (round c : ℝ)| * (m : ℝ)
          ≤ (1 / (2 * (M : ℝ))) * (m : ℝ) := mul_le_mul_of_nonneg_right hδ hm_pos.le
        _ ≤ (1 / (2 * (M : ℝ))) * (M : ℝ) := by gcongr
        _ = 1 / 2 := by field_simp [hM_pos.ne']
    calc |(c - (round c : ℝ)) * (m : ℝ) - (u - round u) + (l - round l)|
        ≤ |(c - (round c : ℝ)) * (m : ℝ) - (u - round u)| + |l - round l| := abs_add_le _ _
      _ ≤ |(c - (round c : ℝ)) * (m : ℝ)| + |u - round u| + |l - round l| := by
            linarith [abs_sub ((c - (round c : ℝ)) * (m : ℝ)) (u - round u)]
      _ < 1 / 2 + 1 / 4 + 1 / 4 := by linarith [hl, hu]
      _ = 1 := by norm_num
  rw [abs_lt] at habs
  have hi1 : round u - round l - round c * (m : ℤ) < 1 := by exact_mod_cast habs.2
  have hi2 : -1 < round u - round l - round c * (m : ℤ) := by exact_mod_cast habs.1
  rw [halfIntOpenCount_eq_round_sub hlu hfl hfu]
  omega

/-- Lemma `rectanglelemma` (`main.tex:1126-1171`): if a rectangle with integer `y`-coordinates is
tiled by rectangles of aspect ratios `p_i / q_i`, every `(B.upper 1 - B.lower 1) / p_i` has
distance at most `1 / (2 * max p_i q_i)` to an integer, and every vertex coordinate of every tile
has distance `< 1 / 4` to an integer, then the side lengths of every tile are positive integer
multiples of `(p_i, q_i)`. -/
theorem rectangle_tiling_integer_multiples_of_distToInt {R : Box (Fin 2)} {π : Prepartition R}
    (hπ : π.IsPartition) (p q : Box (Fin 2) → ℕ)
    (hp : ∀ B ∈ π.boxes, 0 < p B) (hq : ∀ B ∈ π.boxes, 0 < q B)
    (hratio : ∀ B ∈ π.boxes, HasAspectRatio B (p B) (q B))
    (hy : ∃ m n : ℤ, R.lower 1 = m ∧ R.upper 1 = n)
    (hc : ∀ B ∈ π.boxes,
      Real.distToInt ((B.upper 1 - B.lower 1) / (p B : ℝ)) ≤ 1 / (2 * (max (p B) (q B) : ℝ)))
    (hdist : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Real.distToInt (B.lower i) < 1 / 4 ∧ Real.distToInt (B.upper i) < 1 / 4) :
    ∀ B ∈ π.boxes, ∃ s : ℕ, 0 < s ∧
      B.upper 1 - B.lower 1 = (s * p B : ℝ) ∧ B.upper 0 - B.lower 0 = (s * q B : ℝ) := by
  have hnohalf : ∀ B ∈ π.boxes, ∀ i : Fin 2,
      Int.fract (B.lower i) ≠ 1 / 2 ∧ Int.fract (B.upper i) ≠ 1 / 2 := fun B hB i ↦
    ⟨fract_ne_half_of_distToInt_lt_half (by linarith [(hdist B hB i).1]),
      fract_ne_half_of_distToInt_lt_half (by linarith [(hdist B hB i).2])⟩
  have hcounts : ∀ B ∈ π.boxes, ∃ s : ℤ,
      (halfIntOpenCount (B.lower 1) (B.upper 1) : ℤ) = s * (p B : ℤ) ∧
        (halfIntOpenCount (B.lower 0) (B.upper 0) : ℤ) = s * (q B : ℤ) := by
    intro B hB
    let c : ℝ := (B.upper 1 - B.lower 1) / (p B : ℝ)
    have hp_pos : (0 : ℝ) < (p B : ℝ) := Nat.cast_pos.mpr (hp B hB)
    have hc_mul_p : c * (p B : ℝ) = B.upper 1 - B.lower 1 := div_mul_cancel₀ _ hp_pos.ne'
    have hc_mul_q : c * (q B : ℝ) = B.upper 0 - B.lower 0 := by
      have hrat := (hasAspectRatio_def B (p B) (q B)).mp (hratio B hB)
      dsimp [c]
      rw [div_mul_eq_mul_div, mul_comm (B.upper 1 - B.lower 1) (q B : ℝ), hrat,
        mul_div_cancel_left₀ _ hp_pos.ne']
    have hc' : Real.distToInt c ≤ 1 / (2 * ((max (p B) (q B) : ℕ) : ℝ)) := by
      simpa only [Nat.cast_max] using hc B hB
    exact ⟨round c,
      halfIntOpenCount_eq_mul_of_distToInt (B.lower_lt_upper 1).le (hp B hB) (le_max_left _ _)
        (hdist B hB 1).1 (hdist B hB 1).2 hc' hc_mul_p,
      halfIntOpenCount_eq_mul_of_distToInt (B.lower_lt_upper 0).le (hq B hB) (le_max_right _ _)
        (hdist B hB 0).1 (hdist B hB 0).2 hc' hc_mul_q⟩
  have hequal : ∀ B ∈ π.boxes,
      (q B : ℝ) * (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) =
        (p B : ℝ) * (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) := by
    intro B hB
    obtain ⟨s, hs1, hs0⟩ := hcounts B hB
    have hs1' : (halfIntOpenCount (B.lower 1) (B.upper 1) : ℝ) = (s : ℝ) * (p B : ℝ) := by
      exact_mod_cast hs1
    have hs0' : (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) = (s : ℝ) * (q B : ℝ) := by
      exact_mod_cast hs0
    rw [hs1', hs0']; ring
  have hwidth := rectangle_tiling_width_eq_halfGrid_open hπ p q hp hq hratio hy hnohalf hequal
  intro B hB
  obtain ⟨s, _, hs0⟩ := hcounts B hB
  have hw_eq : B.upper 0 - B.lower 0 = (s : ℝ) * (q B : ℝ) := by
    have hs0' : (halfIntOpenCount (B.lower 0) (B.upper 0) : ℝ) = (s : ℝ) * (q B : ℝ) := by
      exact_mod_cast hs0
    rw [hwidth B hB, hs0']
  have hs_pos : 0 < s := by
    have h0_pos : (0 : ℝ) < (s : ℝ) * (q B : ℝ) := by
      rw [← hw_eq]; exact sub_pos.mpr (B.lower_lt_upper 0)
    have hq_pos : (0 : ℝ) < (q B : ℝ) := Nat.cast_pos.mpr (hq B hB)
    exact_mod_cast ((mul_pos_iff_of_pos_right hq_pos).mp h0_pos)
  have hs_cast : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hs_pos.le
  refine ⟨s.toNat, Int.lt_toNat.mpr hs_pos, ?_, ?_⟩
  · have hq_ne : (q B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hq B hB).ne'
    have hrat := (hasAspectRatio_def B (p B) (q B)).mp (hratio B hB)
    apply mul_left_cancel₀ hq_ne
    rw [hrat, hw_eq]
    push_cast [hs_cast]
    ring
  · rw [hw_eq]
    push_cast [hs_cast]
    rfl

end

end Papers.arxiv_2201_11545
