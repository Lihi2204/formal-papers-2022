module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Dmitriev, "Feynman Checkers with
   Absorption", arXiv:2204.07861 (v1), https://arxiv.org/abs/2204.07861. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2204_07861.Amplitudes

/-!
# Path Bijections and Absorption Amplitude Identities

This module formalizes the lattice-path bijections (shift-and-truncate, reflection across `x = 1`
after the initial step, and shift-truncate-reflect across `x = 0`) relating absorption-avoiding
Feynman checker amplitudes `a(x, t bypass x₀)` near the origin (`x₀ ∈ {-1, 0, 2, 3}`), together
with boundary sharpness counterexamples at small times, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_07861.bypassAmplitude_neg_one`: for `t > 2`,
  `a(-1, t bypass -1) = √2 * a(0, t + 1 bypass 0)`.
* `Papers.arxiv_2204_07861.bypassAmplitude_two`: for `t > 2`,
  `a(2, t bypass 2) = -i * a(0, t bypass 0)`.
* `Papers.arxiv_2204_07861.bypassAmplitude_three_recurrence`: for `t > 3`,
  `a(3, t bypass 3) = √2 * a(2, t - 1 bypass 2) - i * a(-1, t bypass -1)`.
* `Papers.arxiv_2204_07861.bypassAmplitude_three_eq`: for `t > 3`,
  `a(3, t bypass 3) = -i * √2 * a(0, t + 1 bypass 0) - i * √2 * a(0, t - 1 bypass 0)`.
* `Papers.arxiv_2204_07861.bypassAmplitude_neg_one_sharp_at_one`,
  `Papers.arxiv_2204_07861.bypassAmplitude_two_sharp_at_two`,
  `Papers.arxiv_2204_07861.bypassAmplitude_three_eq_sharp_at_three`: concrete counterexamples
  witnessing sharpness of the lower bounds on `t`.

## Source correspondence

* `article.tex` (`arXiv:2204.07861v1`),  (L193–203),
   (L207–230),  (L233–276), and  (L279–288).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2204_07861

/-! ### Single-path amplitude scaling and second-vertex partition -/

private theorem sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast Real.sqrt_ne_zero'.mpr two_pos

private theorem sqrt_two_mul_pathAmplitude_of_steps_succ {s u : CheckerPath} {d : ℕ}
    (hsc : s.stepsCount = u.stepsCount + 1) (hturns : s.turns = u.turns + d) :
    (Real.sqrt 2 : ℂ) * pathAmplitude s = (-Complex.I) ^ d * pathAmplitude u := by
  rw [pathAmplitude_def, pathAmplitude_def, hturns, pow_add]
  have hsc_real : (s.stepsCount : ℝ) = (u.stepsCount : ℝ) + 1 := by exact_mod_cast hsc
  have hexp : ((1 : ℝ) - (u.stepsCount : ℝ)) / 2 =
      ((1 : ℝ) - (s.stepsCount : ℝ)) / 2 + (1 / 2 : ℝ) := by rw [hsc_real]; ring
  rw [hexp, Real.rpow_add two_pos, ← Real.sqrt_eq_rpow]; push_cast; ring

private theorem pathAmplitude_of_turns_succ {q s : CheckerPath}
    (hsc : q.stepsCount = s.stepsCount) (hturns : q.turns = s.turns + 1) :
    pathAmplitude q = -Complex.I * pathAmplitude s := by
  rw [pathAmplitude_def, pathAmplitude_def, hsc, hturns, pow_succ]; ring

private theorem startPt_of_bypass {x t x₀ : ℤ} {s : CheckerPath} (hs : IsBypassPath x t x₀ s) :
    s.startPt = (0, 0) := ((isBypassPath_def x t x₀ s).mp hs).1

private theorem first_step_of_bypass {x t x₀ : ℤ} {s : CheckerPath} (hs : IsBypassPath x t x₀ s) :
    ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1) :=
  ((isBypassPath_iff_getElem x t x₀ s).mp hs).2.2.1

private theorem mem_pt_two_iff {s : CheckerPath} (h0 : s.startPt = (0, 0)) (x : ℤ) :
    (x, (2 : ℤ)) ∈ s.pts ↔ ∃ hk : 2 < s.pts.length, s.pts[2]'hk = (x, (2 : ℤ)) :=
  s.mem_pts_iff_getElem_of_startPt_zero h0 x 2

private def bypassPathsTwo (x t x₀ a : ℤ) : Finset CheckerPath :=
  (bypassPaths x t x₀).filter fun s ↦ (a, (2 : ℤ)) ∈ s.pts

private theorem mem_bypassPathsTwo {x t x₀ a : ℤ} {s : CheckerPath} :
    s ∈ bypassPathsTwo x t x₀ a ↔ IsBypassPath x t x₀ s ∧ (a, (2 : ℤ)) ∈ s.pts := by
  simp [bypassPathsTwo]

private theorem second_pt_dichotomy {s : CheckerPath}
    (hs1 : ∃ hk1 : 1 < s.pts.length, s.pts[1]'hk1 = (1, 1)) (hk2 : 2 < s.pts.length) :
    s.pts[2]'hk2 = (2, 2) ∨ s.pts[2]'hk2 = (0, 2) := by
  rcases hs1 with ⟨_, hp1⟩
  rcases (isCheckerStep_def _).mp (s.valid_step 1 hk2) with h | h
  · left; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    exact Prod.ext (by simp [hp1] at h1 ⊢; omega) (by simp [hp1] at h2 ⊢; omega)
  · right; have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
    exact Prod.ext (by simp [hp1] at h1 ⊢; omega) (by simp [hp1] at h2 ⊢; omega)

private theorem mem_two_two_iff_not_zero_two {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) (ht : 1 < t) :
    ((2 : ℤ), (2 : ℤ)) ∈ s.pts ↔ ((0 : ℤ), (2 : ℤ)) ∉ s.pts := by
  have hsc := hs.stepsCount_eq
  have hk2 : 2 < s.pts.length := by rw [s.length_pts_eq]; omega
  rw [mem_pt_two_iff (startPt_of_bypass hs) 2, mem_pt_two_iff (startPt_of_bypass hs) 0]
  rcases second_pt_dichotomy (first_step_of_bypass hs) hk2 with hp2 | hp2
  · exact ⟨fun _ ⟨_, h02⟩ ↦ by rw [hp2] at h02; simp at h02, fun _ ↦ ⟨hk2, hp2⟩⟩
  · exact ⟨fun ⟨_, h22⟩ ↦ by rw [hp2] at h22; simp at h22, fun hn ↦ absurd ⟨hk2, hp2⟩ hn⟩

private theorem not_mem_avoid_pt_two {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) (ht : 2 < t) : (x₀, (2 : ℤ)) ∉ s.pts := by
  have hsc := hs.stepsCount_eq
  rcases (isBypassPath_iff_getElem x t x₀ s).mp hs with ⟨h0, _, _, hbyp⟩
  rw [mem_pt_two_iff h0 x₀]; rintro ⟨hk2, hp2⟩
  exact hbyp 2 hk2 (by omega) (by omega) (by rw [hp2])

private theorem mem_two_two_of_bypass_zero {x t : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t 0 s) (ht : 2 < t) : ((2 : ℤ), (2 : ℤ)) ∈ s.pts :=
  (mem_two_two_iff_not_zero_two hs (by omega)).mpr (not_mem_avoid_pt_two hs ht)

private theorem bypassAmplitude_eq_sum_two_two_add_sum_zero_two (x t x₀ : ℤ) (ht : 1 < t) :
    bypassAmplitude x t x₀ =
      (∑ s ∈ bypassPathsTwo x t x₀ 2, pathAmplitude s) +
        ∑ s ∈ bypassPathsTwo x t x₀ 0, pathAmplitude s := by
  rw [bypassAmplitude_eq_sum_pathAmplitude, bypassPathsTwo, bypassPathsTwo,
    ← Finset.sum_filter_add_sum_filter_not (bypassPaths x t x₀)
      (fun s ↦ ((2 : ℤ), (2 : ℤ)) ∈ s.pts)]
  congr 1; refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext s; simp only [Finset.mem_filter, mem_bypassPaths]
  exact ⟨fun ⟨hs, hn22⟩ ↦ ⟨hs, by
      by_contra hn02; exact hn22 ((mem_two_two_iff_not_zero_two hs ht).mpr hn02)⟩,
    fun ⟨hs, h02⟩ ↦ ⟨hs, fun h22 ↦ (mem_two_two_iff_not_zero_two hs ht).mp h22 h02⟩⟩

private theorem turns_split_one (s : CheckerPath) (hs2 : 2 < s.pts.length) :
    s.turns = ((Finset.Ioo 1 s.stepsCount).filter s.IsTurnIndex).card +
      if s.IsTurnIndex 1 then 1 else 0 := by
  have hIoo : Finset.Ioo 0 s.stepsCount = insert 1 (Finset.Ioo 1 s.stepsCount) := by
    have := s.length_pts_eq; ext k; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
  have h1 : (1 : ℕ) ∉ Finset.Ioo 1 s.stepsCount := by simp
  rw [s.turns_eq_card_Ioo, hIoo, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (fun hm ↦ h1 (Finset.mem_filter.mp hm).1)]
  · rw [add_zero]

/-! ### Transformation 1: remove first step and shift by `(-1, -1)` -/

private def tailShift (s : CheckerPath) (hs : 1 < s.pts.length) : CheckerPath where
  pts := s.pts.tail.map fun p ↦ p - (1, 1)
  pts_ne_nil := List.ne_nil_of_length_pos (by simp only [List.length_map, List.length_tail]; omega)
  valid_step k hk := by
    simp only [List.length_map, List.length_tail] at hk
    have hk' : (k + 1) + 1 < s.pts.length := by omega
    simp only [List.getElem_map, List.getElem_tail]
    have heq : s.pts[k + 1 + 1] - (1, 1) - (s.pts[k + 1] - (1, 1)) =
        s.pts[(k + 1) + 1] - s.pts[k + 1] := by ext <;> simp
    rw [heq]; exact s.valid_step (k + 1) hk'

private theorem tailShift_pts_getElem (s : CheckerPath) (hs : 1 < s.pts.length)
    (k : ℕ) (hk : k < (tailShift s hs).pts.length) :
    (tailShift s hs).pts[k]'hk =
      s.pts[k + 1]'(by simp [tailShift] at hk; omega) - (1, 1) := by simp [tailShift]

private theorem tailShift_stepsCount (s : CheckerPath) (hs : 1 < s.pts.length) :
    (tailShift s hs).stepsCount = s.stepsCount - 1 := by
  simp [CheckerPath.stepsCount_def, tailShift]

private def consShift (u : CheckerPath) (hu : u.startPt = (0, 0)) : CheckerPath where
  pts := (0, 0) :: u.pts.map fun p ↦ p + (1, 1)
  pts_ne_nil := List.cons_ne_nil _ _
  valid_step k hk := by
    simp only [List.length_cons, List.length_map] at hk
    rcases k with _ | k
    · simp only [zero_add, List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_map]
      rw [← u.startPt_def, hu]; simp
    · have hk' : k + 1 < u.pts.length := by omega
      simp only [List.getElem_cons_succ, List.getElem_map]
      have heq : u.pts[k + 1] + (1, 1) - (u.pts[k] + (1, 1)) = u.pts[k + 1] - u.pts[k] := by
        ext <;> simp
      rw [heq]; exact u.valid_step k hk'

private theorem tailShift_consShift (u : CheckerPath) (hu : u.startPt = (0, 0))
    (hs : 1 < (consShift u hu).pts.length) : tailShift (consShift u hu) hs = u := by
  ext1; refine List.ext_getElem (by simp [tailShift, consShift]) fun k _ _ ↦ ?_
  simp [tailShift, consShift]

private theorem consShift_tailShift (s : CheckerPath) (hs0 : s.startPt = (0, 0))
    (hs : 1 < s.pts.length) (hu0 : (tailShift s hs).startPt = (0, 0)) :
    consShift (tailShift s hs) hu0 = s := by
  ext1; refine List.ext_getElem (by simp [tailShift, consShift]; omega) fun k _ _ ↦ ?_
  rcases k with _ | k <;> simp [consShift, tailShift, ← s.startPt_def, hs0]

private theorem tailShift_inj {s₁ s₂ : CheckerPath}
    (h0₁ : s₁.startPt = (0, 0)) (hs₁ : 1 < s₁.pts.length) (hp₁ : s₁.pts[1]'hs₁ = (1, 1))
    (h0₂ : s₂.startPt = (0, 0)) (hs₂ : 1 < s₂.pts.length) (hp₂ : s₂.pts[1]'hs₂ = (1, 1))
    (heq : tailShift s₁ hs₁ = tailShift s₂ hs₂) : s₁ = s₂ := by
  have hu₁ : (tailShift s₁ hs₁).startPt = (0, 0) := by
    rw [CheckerPath.startPt_def, tailShift_pts_getElem, hp₁]; ext <;> decide
  have hu₂ : (tailShift s₂ hs₂).startPt = (0, 0) := by
    rw [CheckerPath.startPt_def, tailShift_pts_getElem, hp₂]; ext <;> decide
  exact (consShift_tailShift s₁ h0₁ hs₁ hu₁).symm.trans
    ((by congr 1 : consShift _ hu₁ = consShift _ hu₂).trans (consShift_tailShift s₂ h0₂ hs₂ hu₂))

private theorem isTurnIndex_tailShift_iff (s : CheckerPath) (hs1 : 1 < s.pts.length)
    (m : ℕ) (hm : (m + 2) + 1 < s.pts.length) :
    (tailShift s hs1).IsTurnIndex (m + 1) ↔ s.IsTurnIndex (m + 2) := by
  have hu_len : (m + 1) + 1 < (tailShift s hs1).pts.length := by simp [tailShift]; omega
  rw [(tailShift s hs1).isTurnIndex_iff_fst_eq (Nat.succ_pos m) hu_len,
    s.isTurnIndex_iff_fst_eq (by omega) hm]
  have hf1 := congrArg Prod.fst (tailShift_pts_getElem s hs1 (m + 2) hu_len)
  have hf2 := congrArg Prod.fst (tailShift_pts_getElem s hs1 m (by simp [tailShift]; omega))
  change ((tailShift s hs1).pts[m + 2]'hu_len).1 =
      ((tailShift s hs1).pts[m]'(by simp [tailShift]; omega)).1 ↔
    (s.pts[(m + 2) + 1]'hm).1 = (s.pts[m + 1]'(by omega)).1
  simp only [Prod.fst_sub] at hf1 hf2; omega

private theorem turns_eq_turns_tailShift (s : CheckerPath) (hs2 : 2 < s.pts.length) :
    s.turns = (tailShift s (by omega)).turns + if s.IsTurnIndex 1 then 1 else 0 := by
  have hs1 : 1 < s.pts.length := by omega
  have hsc_u := tailShift_stepsCount s hs1
  rw [turns_split_one s hs2, (tailShift s hs1).turns_eq_card_Ioo]; congr 1
  have himg : (Finset.Ioo 1 s.stepsCount).filter s.IsTurnIndex =
      ((Finset.Ioo 0 (tailShift s hs1).stepsCount).filter
        (tailShift s hs1).IsTurnIndex).image (· + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image]
    rcases k with _ | _ | m
    · simp
    · simp
    · constructor
      · rintro ⟨⟨_, hk_sc⟩, hturn⟩
        have hm : (m + 2) + 1 < s.pts.length := by rw [s.length_pts_eq]; omega
        exact ⟨m + 1, ⟨⟨Nat.succ_pos m, by omega⟩,
          (isTurnIndex_tailShift_iff s hs1 m hm).mpr hturn⟩, rfl⟩
      · rintro ⟨r, ⟨⟨_, hr_sc⟩, hturn⟩, hr_eq⟩
        have hrm : r = m + 1 := by omega
        subst hrm; have hm : (m + 2) + 1 < s.pts.length := by rw [s.length_pts_eq]; omega
        exact ⟨⟨by omega, by omega⟩, (isTurnIndex_tailShift_iff s hs1 m hm).mp hturn⟩
  rw [himg, Finset.card_image_of_injective _ (add_left_injective 1)]

private theorem tailShift_isBypassPath {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) (hs1 : 1 < s.pts.length) (h22 : ((2 : ℤ), (2 : ℤ)) ∈ s.pts) :
    IsBypassPath (x - 1) (t - 1) (x₀ - 1) (tailShift s hs1) := by
  rcases (isBypassPath_iff_getElem x t x₀ s).mp hs with ⟨h0, hend, ⟨_, hp1⟩, hbyp⟩
  rcases (mem_pt_two_iff h0 2).mp h22 with ⟨hk2, hp2⟩
  have hu_len : (tailShift s hs1).pts.length = s.pts.length - 1 := by simp [tailShift]
  have hu_sc := tailShift_stepsCount s hs1
  refine (isBypassPath_iff_getElem _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [(tailShift s hs1).startPt_def, tailShift_pts_getElem, hp1]; ext <;> decide
  · rw [(tailShift s hs1).endPt_eq_getElem_stepsCount, tailShift_pts_getElem]
    have hidx : (tailShift s hs1).stepsCount + 1 = s.stepsCount := by
      have := s.length_pts_eq; omega
    have heq_end : s.pts[(tailShift s hs1).stepsCount + 1]'(by
        rw [s.length_pts_eq]; omega) = s.endPt := by
      rw [s.endPt_eq_getElem_stepsCount]; congr 1
    rw [heq_end, hend]; ext <;> simp
  · refine ⟨by omega, ?_⟩; rw [tailShift_pts_getElem, hp2]; ext <;> decide
  · intro k hk hk0 hk_lt
    have hne := hbyp (k + 1) (by omega) (by omega) (by omega)
    have hf := congrArg Prod.fst (tailShift_pts_getElem s hs1 k hk)
    simp only [Prod.fst_sub] at hf; omega

private theorem consShift_isBypassPath {x t x₀ : ℤ} (hx₀ : x₀ ≠ 1) {u : CheckerPath}
    (hu : IsBypassPath (x - 1) (t - 1) (x₀ - 1) u) (hu0 : u.startPt = (0, 0)) :
    IsBypassPath x t x₀ (consShift u hu0) ∧ ((2 : ℤ), (2 : ℤ)) ∈ (consShift u hu0).pts := by
  rcases (isBypassPath_iff_getElem (x - 1) (t - 1) (x₀ - 1) u).mp hu with
    ⟨_, huend, ⟨huk1, hup1⟩, hubyp⟩
  have hs_len : (consShift u hu0).pts.length = u.pts.length + 1 := by simp [consShift]
  have hs_sc : (consShift u hu0).stepsCount = u.stepsCount + 1 := by
    rw [CheckerPath.stepsCount_def, hs_len, u.length_pts_eq]; omega
  have hs0 : (consShift u hu0).startPt = (0, 0) := by simp [CheckerPath.startPt_def, consShift]
  refine ⟨(isBypassPath_iff_getElem x t x₀ _).mpr ⟨hs0, ?_, ?_, ?_⟩, ?_⟩
  · rw [(consShift u hu0).endPt_eq_getElem_stepsCount]
    have hend_s : (consShift u hu0).pts[(consShift u hu0).stepsCount]'(by
        rw [(consShift u hu0).length_pts_eq]; omega) =
        u.pts[u.stepsCount]'(by rw [u.length_pts_eq]; omega) + (1, 1) := by
      simp only [hs_sc]; simp [consShift]
    rw [hend_s, ← u.endPt_eq_getElem_stepsCount, huend]; ext <;> simp
  · refine ⟨by omega, ?_⟩; simp [consShift, ← u.startPt_def, hu0]
  · intro k hk hk0 hk_lt
    rcases k with _ | _ | r
    · omega
    · simp [consShift, ← u.startPt_def, hu0, hx₀.symm]
    · have hr_lt : r + 1 < u.pts.length := by omega
      have hne := hubyp (r + 1) hr_lt (by omega) (by omega)
      simp only [consShift, List.getElem_cons_succ, List.getElem_map, Prod.fst_add]; omega
  · rw [mem_pt_two_iff hs0 2]; refine ⟨by omega, ?_⟩; simp [consShift, hup1]

private theorem sqrt_two_mul_sum_filter_two_two_eq (x t x₀ : ℤ) (hx₀ : x₀ ≠ 1) :
    (Real.sqrt 2 : ℂ) * ∑ s ∈ bypassPathsTwo x t x₀ 2, pathAmplitude s =
      bypassAmplitude (x - 1) (t - 1) (x₀ - 1) := by
  rw [Finset.mul_sum, bypassAmplitude_eq_sum_pathAmplitude]
  refine Finset.sum_bij
    (fun s hs ↦ tailShift s (first_step_of_bypass (mem_bypassPathsTwo.mp hs).1).1) ?_ ?_ ?_ ?_
  · intro s hs; rcases mem_bypassPathsTwo.mp hs with ⟨hbp, h22⟩
    exact (mem_bypassPaths _ _ _ _).mpr (tailShift_isBypassPath hbp _ h22)
  · intro s₁ hs₁ s₂ hs₂ heq
    have hbp₁ := (mem_bypassPathsTwo.mp hs₁).1
    have hbp₂ := (mem_bypassPathsTwo.mp hs₂).1
    exact tailShift_inj (startPt_of_bypass hbp₁) _ (first_step_of_bypass hbp₁).2
      (startPt_of_bypass hbp₂) _ (first_step_of_bypass hbp₂).2 heq
  · intro u hu_mem
    have hubp := (mem_bypassPaths _ _ _ u).mp hu_mem
    have hu0 := startPt_of_bypass hubp
    exact ⟨consShift u hu0, mem_bypassPathsTwo.mpr (consShift_isBypassPath hx₀ hubp hu0),
      tailShift_consShift u hu0 _⟩
  · intro s hs; rcases mem_bypassPathsTwo.mp hs with ⟨hbp, h22⟩
    have h0 := startPt_of_bypass hbp
    rcases (mem_pt_two_iff h0 2).mp h22 with ⟨hk2, hp2⟩
    have hnot_turn1 : ¬ s.IsTurnIndex 1 := by
      rw [s.isTurnIndex_iff_fst_eq Nat.one_pos hk2, hp2, ← s.startPt_def, h0]; decide
    have hturns : s.turns = (tailShift s (first_step_of_bypass hbp).1).turns + 0 := by
      simpa [hnot_turn1] using turns_eq_turns_tailShift s hk2
    have hsc : s.stepsCount = (tailShift s (first_step_of_bypass hbp).1).stepsCount + 1 := by
      have := tailShift_stepsCount s (first_step_of_bypass hbp).1
      have := s.length_pts_eq; omega
    simpa using sqrt_two_mul_pathAmplitude_of_steps_succ hsc hturns

/-! ### Transformation 2: reflection across `x = 1` after the first move -/

private def reflectTailOne (s : CheckerPath)
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1)) : CheckerPath where
  pts := (0, 0) :: s.pts.tail.map fun p ↦ (2 - p.1, p.2)
  pts_ne_nil := List.cons_ne_nil _ _
  valid_step k hk := by
    simp only [List.length_cons, List.length_map, List.length_tail] at hk
    rcases k with _ | k
    · rcases hs1 with ⟨_, hp1⟩; simp [hp1]
    · have hk' : (k + 1) + 1 < s.pts.length := by omega
      simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_tail]
      have heq : (2 - (s.pts[k + 1 + 1]).1, (s.pts[k + 1 + 1]).2) -
            (2 - (s.pts[k + 1]).1, (s.pts[k + 1]).2) =
          (-((s.pts[(k + 1) + 1] - s.pts[k + 1]).1),
            (s.pts[(k + 1) + 1] - s.pts[k + 1]).2) := Prod.ext (by simp) (by simp)
      rw [heq, isCheckerStep_neg_fst]; exact s.valid_step (k + 1) hk'

private theorem reflectTailOne_pts_length (s : CheckerPath)
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1)) :
    (reflectTailOne s hs1).pts.length = s.pts.length := by
  have := s.length_pts_pos
  simp only [reflectTailOne, List.length_cons, List.length_map, List.length_tail]; omega

private theorem reflectTailOne_pts_getElem_pos (s : CheckerPath)
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1))
    {k : ℕ} (hk0 : 0 < k) (hk : k < (reflectTailOne s hs1).pts.length) :
    (reflectTailOne s hs1).pts[k]'hk =
      (2 - (s.pts[k]'(by rw [reflectTailOne_pts_length] at hk; exact hk)).1,
        (s.pts[k]'(by rw [reflectTailOne_pts_length] at hk; exact hk)).2) := by
  rcases k with _ | r; · omega
  simp [reflectTailOne]

private theorem reflectTailOne_stepsCount (s : CheckerPath)
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1)) :
    (reflectTailOne s hs1).stepsCount = s.stepsCount := by
  rw [CheckerPath.stepsCount_def, reflectTailOne_pts_length, s.stepsCount_def]

private theorem reflectTailOne_involutive (s : CheckerPath) (hs0 : s.startPt = (0, 0))
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1))
    (hq1 : ∃ hk : 1 < (reflectTailOne s hs1).pts.length,
      (reflectTailOne s hs1).pts[1]'hk = (1, 1)) :
    reflectTailOne (reflectTailOne s hs1) hq1 = s := by
  ext1; refine List.ext_getElem (by simp [reflectTailOne_pts_length]) fun k hk1 _ ↦ ?_
  rcases k with _ | r
  · simp [reflectTailOne, ← s.startPt_def, hs0]
  · rw [reflectTailOne_pts_getElem_pos _ _ (Nat.succ_pos r) hk1,
      reflectTailOne_pts_getElem_pos s hs1 (Nat.succ_pos r)]; ext <;> simp

private theorem reflectTailOne_inj {s₁ s₂ : CheckerPath}
    (h0₁ : s₁.startPt = (0, 0)) (hs₁ : ∃ hk : 1 < s₁.pts.length, s₁.pts[1]'hk = (1, 1))
    (h0₂ : s₂.startPt = (0, 0)) (hs₂ : ∃ hk : 1 < s₂.pts.length, s₂.pts[1]'hk = (1, 1))
    (hq₁ : ∃ hk : 1 < (reflectTailOne s₁ hs₁).pts.length,
      (reflectTailOne s₁ hs₁).pts[1]'hk = (1, 1))
    (hq₂ : ∃ hk : 1 < (reflectTailOne s₂ hs₂).pts.length,
      (reflectTailOne s₂ hs₂).pts[1]'hk = (1, 1))
    (heq : reflectTailOne s₁ hs₁ = reflectTailOne s₂ hs₂) : s₁ = s₂ :=
  (reflectTailOne_involutive s₁ h0₁ hs₁ hq₁).symm.trans
    ((by congr 1 : reflectTailOne _ hq₁ = reflectTailOne _ hq₂).trans
      (reflectTailOne_involutive s₂ h0₂ hs₂ hq₂))

private theorem reflectTailOne_turns_of_pts_two (s : CheckerPath) (hs0 : s.startPt = (0, 0))
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1))
    (hk2 : 2 < s.pts.length) (hp2 : s.pts[2]'hk2 = (2, 2)) :
    (reflectTailOne s hs1).turns = s.turns + 1 := by
  have hlen_q := reflectTailOne_pts_length s hs1
  have hsc_q := reflectTailOne_stepsCount s hs1
  have hqk2 : 2 < (reflectTailOne s hs1).pts.length := by omega
  rw [turns_split_one (reflectTailOne s hs1) hqk2, turns_split_one s hk2, hsc_q]
  have hfilt_eq : (Finset.Ioo 1 s.stepsCount).filter (reflectTailOne s hs1).IsTurnIndex =
      (Finset.Ioo 1 s.stepsCount).filter s.IsTurnIndex := by
    refine Finset.filter_congr fun k hk ↦ ?_
    rcases Finset.mem_Ioo.mp hk with ⟨hk1, hk_sc⟩
    have hs_len : k + 1 < s.pts.length := by rw [s.length_pts_eq]; omega
    have hq_len : k + 1 < (reflectTailOne s hs1).pts.length := by omega
    rw [(reflectTailOne s hs1).isTurnIndex_iff_fst_eq (by omega) hq_len,
      s.isTurnIndex_iff_fst_eq (by omega) hs_len,
      reflectTailOne_pts_getElem_pos s hs1 (by omega) hq_len,
      reflectTailOne_pts_getElem_pos s hs1 (by omega) (by omega)]
    simp only; omega
  have hnot_s1 : ¬ s.IsTurnIndex 1 := by
    rw [s.isTurnIndex_iff_fst_eq Nat.one_pos hk2, hp2, ← s.startPt_def, hs0]; decide
  have hq1 : (reflectTailOne s hs1).IsTurnIndex 1 := by
    rw [(reflectTailOne s hs1).isTurnIndex_iff_fst_eq Nat.one_pos hqk2,
      reflectTailOne_pts_getElem_pos s hs1 (by omega) hqk2, hp2]; simp [reflectTailOne]
  simp [hfilt_eq, hnot_s1, hq1]

private theorem reflectTailOne_isBypassPath {x t x₀ : ℤ} {s : CheckerPath}
    (hs : IsBypassPath x t x₀ s) (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1)) :
    IsBypassPath (2 - x) t (2 - x₀) (reflectTailOne s hs1) := by
  rcases (isBypassPath_iff_getElem x t x₀ s).mp hs with ⟨_, hend, _, hbyp⟩
  have hq_len := reflectTailOne_pts_length s hs1
  have hq_sc := reflectTailOne_stepsCount s hs1
  have hsc_pos : 0 < s.stepsCount := by rcases hs1 with ⟨_, _⟩; have := s.length_pts_eq; omega
  refine (isBypassPath_iff_getElem _ _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩
  · simp [CheckerPath.startPt_def, reflectTailOne]
  · rw [(reflectTailOne s hs1).endPt_eq_getElem_stepsCount,
      reflectTailOne_pts_getElem_pos s hs1 (by omega)]
    have heq_end : s.pts[(reflectTailOne s hs1).stepsCount]'(by
        rw [s.length_pts_eq]; omega) = s.endPt := by
      simpa [hq_sc] using s.endPt_eq_getElem_stepsCount.symm
    rw [heq_end, hend]
  · rcases hs1 with ⟨hk1, hp1⟩; refine ⟨by omega, ?_⟩
    rw [reflectTailOne_pts_getElem_pos s ⟨hk1, hp1⟩ Nat.one_pos (by omega), hp1]; ext <;> decide
  · intro k hk hk0 hk_lt
    have hne := hbyp k (by omega) hk0 (by omega)
    rw [reflectTailOne_pts_getElem_pos s hs1 hk0 hk]; simp only; omega

private theorem reflectTailOne_mem_pt_two {s : CheckerPath} (hs0 : s.startPt = (0, 0))
    (hs1 : ∃ hk : 1 < s.pts.length, s.pts[1]'hk = (1, 1)) {a : ℤ}
    (ha : (a, (2 : ℤ)) ∈ s.pts) : (2 - a, (2 : ℤ)) ∈ (reflectTailOne s hs1).pts := by
  have hq0 : (reflectTailOne s hs1).startPt = (0, 0) := by
    simp [CheckerPath.startPt_def, reflectTailOne]
  rcases (mem_pt_two_iff hs0 a).mp ha with ⟨hk2, hp2⟩
  rw [mem_pt_two_iff hq0 (2 - a)]
  have hqk2 : 2 < (reflectTailOne s hs1).pts.length := by rw [reflectTailOne_pts_length]; exact hk2
  exact ⟨hqk2, by rw [reflectTailOne_pts_getElem_pos s hs1 (by omega) hqk2, hp2]⟩

private theorem sum_filter_zero_two_eq_neg_I_mul_sum_filter_two_two (x t x₀ : ℤ) :
    ∑ q ∈ bypassPathsTwo (2 - x) t (2 - x₀) 0, pathAmplitude q =
      -Complex.I * ∑ s ∈ bypassPathsTwo x t x₀ 2, pathAmplitude s := by
  rw [Finset.mul_sum]; symm
  refine Finset.sum_bij
    (fun s hs ↦ reflectTailOne s (first_step_of_bypass (mem_bypassPathsTwo.mp hs).1)) ?_ ?_ ?_ ?_
  · intro s hs; rcases mem_bypassPathsTwo.mp hs with ⟨hbp, h22⟩
    exact mem_bypassPathsTwo.mpr ⟨reflectTailOne_isBypassPath hbp _,
      by simpa using reflectTailOne_mem_pt_two (startPt_of_bypass hbp) _ h22⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hbp₁ := (mem_bypassPathsTwo.mp hs₁).1
    have hbp₂ := (mem_bypassPathsTwo.mp hs₂).1
    exact reflectTailOne_inj (startPt_of_bypass hbp₁) _ (startPt_of_bypass hbp₂) _
      (first_step_of_bypass (reflectTailOne_isBypassPath hbp₁ _))
      (first_step_of_bypass (reflectTailOne_isBypassPath hbp₂ _)) heq
  · intro q hq; rcases mem_bypassPathsTwo.mp hq with ⟨hq_bp, h02⟩
    have hs_bp' := reflectTailOne_isBypassPath hq_bp (first_step_of_bypass hq_bp)
    have hx_inv : 2 - (2 - x) = x := by omega
    have hx0_inv : 2 - (2 - x₀) = x₀ := by omega
    rw [hx_inv, hx0_inv] at hs_bp'
    exact ⟨reflectTailOne q (first_step_of_bypass hq_bp),
      mem_bypassPathsTwo.mpr ⟨hs_bp',
        by simpa using reflectTailOne_mem_pt_two (startPt_of_bypass hq_bp) _ h02⟩,
      reflectTailOne_involutive q (startPt_of_bypass hq_bp) _ (first_step_of_bypass hs_bp')⟩
  · intro s hs; rcases mem_bypassPathsTwo.mp hs with ⟨hbp, h22⟩
    rcases (mem_pt_two_iff (startPt_of_bypass hbp) 2).mp h22 with ⟨hk2, hp2⟩
    exact (pathAmplitude_of_turns_succ (reflectTailOne_stepsCount s _)
      (reflectTailOne_turns_of_pts_two s (startPt_of_bypass hbp) _ hk2 hp2)).symm

/-! ### Transformation 3: reflection across `x = 0` after `tailShift` -/

private def reflectZero (w : CheckerPath) : CheckerPath where
  pts := w.pts.map fun p ↦ (-p.1, p.2)
  pts_ne_nil := by simp [w.pts_ne_nil]
  valid_step k hk := by
    simp only [List.length_map] at hk; simp only [List.getElem_map]
    have heq : (-(w.pts[k + 1]).1, (w.pts[k + 1]).2) - (-(w.pts[k]).1, (w.pts[k]).2) =
        (-((w.pts[k + 1] - w.pts[k]).1), (w.pts[k + 1] - w.pts[k]).2) :=
      Prod.ext (by simp; omega) (by simp)
    rw [heq, isCheckerStep_neg_fst]; exact w.valid_step k hk

private theorem reflectZero_turns (w : CheckerPath) : (reflectZero w).turns = w.turns := by
  have hsc : (reflectZero w).stepsCount = w.stepsCount := by
    simp [CheckerPath.stepsCount_def, reflectZero]
  rw [(reflectZero w).turns_eq_card_Ioo, w.turns_eq_card_Ioo, hsc]; congr 1
  refine Finset.filter_congr fun k hk ↦ ?_
  rcases Finset.mem_Ioo.mp hk with ⟨hk0, hk_sc⟩
  have hk_len : k + 1 < w.pts.length := by rw [w.length_pts_eq]; omega
  have hk_rlen : k + 1 < (reflectZero w).pts.length := by
    simp only [reflectZero, List.length_map]; exact hk_len
  rw [(reflectZero w).isTurnIndex_iff_fst_eq hk0 hk_rlen, w.isTurnIndex_iff_fst_eq hk0 hk_len]
  simp only [reflectZero, List.getElem_map]; omega

private theorem reflectZero_tailShift_eq_tailShift_reflectTailOne (q : CheckerPath)
    (hs1 : ∃ hk : 1 < q.pts.length, q.pts[1]'hk = (1, 1))
    (hr1 : 1 < (reflectTailOne q hs1).pts.length) :
    reflectZero (tailShift q hs1.1) = tailShift (reflectTailOne q hs1) hr1 := by
  ext1; refine List.ext_getElem (by simp [reflectZero, tailShift, reflectTailOne_pts_length])
    fun k _ _ ↦ ?_
  rw [tailShift_pts_getElem, reflectTailOne_pts_getElem_pos q hs1 (Nat.succ_pos k)]
  simp only [reflectZero, List.getElem_map, tailShift, List.getElem_tail]
  exact Prod.ext (by simp; omega) (by simp)

private theorem sqrt_two_mul_sum_neg_one_filter_zero_two_eq (t : ℤ) :
    (Real.sqrt 2 : ℂ) * ∑ q ∈ bypassPathsTwo (-1) t (-1) 0, pathAmplitude q =
      -Complex.I * bypassAmplitude 2 (t - 1) 2 := by
  rw [Finset.mul_sum, bypassAmplitude_eq_sum_pathAmplitude, Finset.mul_sum]
  refine Finset.sum_bij
    (fun q hq ↦ reflectZero (tailShift q (first_step_of_bypass (mem_bypassPathsTwo.mp hq).1).1))
    ?_ ?_ ?_ ?_
  · intro q hq; rcases mem_bypassPathsTwo.mp hq with ⟨hbp, h02⟩
    have hs_bp : IsBypassPath 3 t 3 _ := reflectTailOne_isBypassPath hbp (first_step_of_bypass hbp)
    rw [reflectZero_tailShift_eq_tailShift_reflectTailOne q _ (first_step_of_bypass hs_bp).1,
      mem_bypassPaths]
    exact tailShift_isBypassPath hs_bp (first_step_of_bypass hs_bp).1
      (by simpa using reflectTailOne_mem_pt_two (startPt_of_bypass hbp) _ h02)
  · intro q₁ hq₁ q₂ hq₂ heq
    have hbp₁ := (mem_bypassPathsTwo.mp hq₁).1
    have hbp₂ := (mem_bypassPathsTwo.mp hq₂).1
    have hs₁ := reflectTailOne_isBypassPath hbp₁ (first_step_of_bypass hbp₁)
    have hs₂ := reflectTailOne_isBypassPath hbp₂ (first_step_of_bypass hbp₂)
    rw [reflectZero_tailShift_eq_tailShift_reflectTailOne q₁ _ (first_step_of_bypass hs₁).1,
      reflectZero_tailShift_eq_tailShift_reflectTailOne q₂ _ (first_step_of_bypass hs₂).1] at heq
    exact reflectTailOne_inj (startPt_of_bypass hbp₁) _ (startPt_of_bypass hbp₂) _
      (first_step_of_bypass hs₁) (first_step_of_bypass hs₂)
      (tailShift_inj (startPt_of_bypass hs₁) _ (first_step_of_bypass hs₁).2
        (startPt_of_bypass hs₂) _ (first_step_of_bypass hs₂).2 heq)
  · intro u hu_mem
    have hubp : IsBypassPath (3 - 1) (t - 1) (3 - 1) u := (mem_bypassPaths 2 (t - 1) 2 u).mp hu_mem
    have hu0 := startPt_of_bypass hubp
    rcases consShift_isBypassPath (by decide : (3 : ℤ) ≠ 1) hubp hu0 with ⟨hsbp, hs22⟩
    let q := reflectTailOne (consShift u hu0) (first_step_of_bypass hsbp)
    have hq_bp : IsBypassPath (-1) t (-1) q :=
      reflectTailOne_isBypassPath hsbp (first_step_of_bypass hsbp)
    refine ⟨q, mem_bypassPathsTwo.mpr ⟨hq_bp,
      by simpa [q] using reflectTailOne_mem_pt_two (startPt_of_bypass hsbp) _ hs22⟩, ?_⟩
    have hr_inv := reflectTailOne_involutive (consShift u hu0) (startPt_of_bypass hsbp) _
      (first_step_of_bypass hq_bp)
    have hr1 : 1 < (reflectTailOne q (first_step_of_bypass hq_bp)).pts.length := by
      rw [hr_inv]; exact (first_step_of_bypass hsbp).1
    rw [reflectZero_tailShift_eq_tailShift_reflectTailOne q _ hr1]
    have hts_eq : tailShift (reflectTailOne q (first_step_of_bypass hq_bp)) hr1 =
        tailShift (consShift u hu0) (first_step_of_bypass hsbp).1 := by congr 1
    exact hts_eq.trans (tailShift_consShift u hu0 (first_step_of_bypass hsbp).1)
  · intro q hq; rcases mem_bypassPathsTwo.mp hq with ⟨hbp, h02⟩
    have h0 := startPt_of_bypass hbp
    rcases (mem_pt_two_iff h0 0).mp h02 with ⟨hk2, hp2⟩
    have hturn1 : q.IsTurnIndex 1 := by
      rw [q.isTurnIndex_iff_fst_eq Nat.one_pos hk2, hp2, ← q.startPt_def, h0]
    have hturns : q.turns = (reflectZero (tailShift q (first_step_of_bypass hbp).1)).turns + 1 := by
      rw [reflectZero_turns]; simpa [hturn1] using turns_eq_turns_tailShift q hk2
    have hsc : q.stepsCount =
        (reflectZero (tailShift q (first_step_of_bypass hbp).1)).stepsCount + 1 := by
      simp only [CheckerPath.stepsCount_def, reflectZero, List.length_map, tailShift,
        List.length_tail]
      have := q.length_pts_pos; rcases first_step_of_bypass hbp with ⟨_, _⟩; omega
    simpa using sqrt_two_mul_pathAmplitude_of_steps_succ hsc hturns

/-! ### Main absorption amplitude identities -/

/-- For every integer time `t > 2`, the absorption-avoiding amplitude on the vertical line
`x = -1` satisfies `a(-1, t bypass -1) = √2 * a(0, t + 1 bypass 0)`. -/
theorem bypassAmplitude_neg_one (t : ℤ) (ht : 2 < t) :
    bypassAmplitude (-1) t (-1) = (Real.sqrt 2 : ℂ) * bypassAmplitude 0 (t + 1) 0 := by
  have hbij := sqrt_two_mul_sum_filter_two_two_eq 0 (t + 1) 0 (by decide)
  have hfilt : bypassPathsTwo 0 (t + 1) 0 2 = bypassPaths 0 (t + 1) 0 := by
    rw [bypassPathsTwo, Finset.filter_eq_self]
    exact fun s hs ↦ mem_two_two_of_bypass_zero ((mem_bypassPaths 0 (t + 1) 0 s).mp hs) (by omega)
  have ht_sub : t + 1 - 1 = t := by omega
  rw [hfilt, ← bypassAmplitude_eq_sum_pathAmplitude, ht_sub] at hbij
  exact hbij.symm

/-- For every integer time `t > 2`, the absorption-avoiding amplitude on the vertical line
`x = 2` satisfies `a(2, t bypass 2) = -i * a(0, t bypass 0)`. -/
theorem bypassAmplitude_two (t : ℤ) (ht : 2 < t) :
    bypassAmplitude 2 t 2 = -Complex.I * bypassAmplitude 0 t 0 := by
  have hbij := sum_filter_zero_two_eq_neg_I_mul_sum_filter_two_two 0 t 0
  have hfilt_lhs : bypassPathsTwo 2 t 2 0 = bypassPaths 2 t 2 := by
    rw [bypassPathsTwo, Finset.filter_eq_self]; intro q hq
    have hbp := (mem_bypassPaths 2 t 2 q).mp hq
    by_contra hn02
    exact not_mem_avoid_pt_two hbp ht ((mem_two_two_iff_not_zero_two hbp (by omega)).mpr hn02)
  have hfilt_rhs : bypassPathsTwo 0 t 0 2 = bypassPaths 0 t 0 := by
    rw [bypassPathsTwo, Finset.filter_eq_self]
    exact fun s hs ↦ mem_two_two_of_bypass_zero ((mem_bypassPaths 0 t 0 s).mp hs) ht
  change ∑ q ∈ bypassPathsTwo 2 t 2 0, pathAmplitude q =
    -Complex.I * ∑ s ∈ bypassPathsTwo 0 t 0 2, pathAmplitude s at hbij
  rwa [hfilt_lhs, hfilt_rhs, ← bypassAmplitude_eq_sum_pathAmplitude,
    ← bypassAmplitude_eq_sum_pathAmplitude] at hbij

/-- For every integer time `t > 3`, partitioning paths in `bypassPaths 3 t 3` according to whether
their second move goes to `(2, 2)` or `(0, 2)` yields the recurrence
`a(3, t bypass 3) = √2 * a(2, t - 1 bypass 2) - i * a(-1, t bypass -1)`. -/
theorem bypassAmplitude_three_recurrence (t : ℤ) (ht : 3 < t) :
    bypassAmplitude 3 t 3 =
      (Real.sqrt 2 : ℂ) * bypassAmplitude 2 (t - 1) 2 -
        Complex.I * bypassAmplitude (-1) t (-1) := by
  have hsplit3 := bypassAmplitude_eq_sum_two_two_add_sum_zero_two 3 t 3 (by omega)
  have hsplit_neg1 := bypassAmplitude_eq_sum_two_two_add_sum_zero_two (-1) t (-1) (by omega)
  have hR := sqrt_two_mul_sum_filter_two_two_eq 3 t 3 (by decide)
  have hL := sum_filter_zero_two_eq_neg_I_mul_sum_filter_two_two (-1) t (-1)
  have hL' := sqrt_two_mul_sum_neg_one_filter_zero_two_eq t
  change (Real.sqrt 2 : ℂ) * _ = bypassAmplitude 2 (t - 1) 2 at hR
  change ∑ q ∈ bypassPathsTwo 3 t 3 0, pathAmplitude q = -Complex.I * _ at hL
  have hs2_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
  have hI_sq : Complex.I ^ 2 = -1 := Complex.I_sq
  apply mul_left_cancel₀ sqrt_two_ne_zero
  linear_combination
    (Real.sqrt 2 : ℂ) * hsplit3 + hR + (Real.sqrt 2 : ℂ) * hL +
      Complex.I * (Real.sqrt 2 : ℂ) * hsplit_neg1 + Complex.I * hL' -
      bypassAmplitude 2 (t - 1) 2 * hs2_sq - bypassAmplitude 2 (t - 1) 2 * hI_sq

/-- For every integer time `t > 3`, the absorption-avoiding amplitude on `x = 3` expresses in
terms of the origin return amplitudes at `t + 1` and `t - 1` via
`a(3, t bypass 3) = -i * √2 * a(0, t + 1 bypass 0) - i * √2 * a(0, t - 1 bypass 0)`. -/
theorem bypassAmplitude_three_eq (t : ℤ) (ht : 3 < t) :
    bypassAmplitude 3 t 3 =
      -Complex.I * (Real.sqrt 2 : ℂ) * bypassAmplitude 0 (t + 1) 0 -
        Complex.I * (Real.sqrt 2 : ℂ) * bypassAmplitude 0 (t - 1) 0 := by
  rw [bypassAmplitude_three_recurrence t ht, bypassAmplitude_two (t - 1) (by omega),
    bypassAmplitude_neg_one t (by omega)]; ring

/-! ### Boundary sharpness counterexamples -/

/-- The relation `a(-1, t bypass -1) = √2 * a(0, t + 1 bypass 0)` fails at `t = 1`, where
`a(-1, 1 bypass -1) = 0` whereas `√2 * a(0, 2 bypass 0) = 1`. -/
theorem bypassAmplitude_neg_one_sharp_at_one :
    bypassAmplitude (-1) 1 (-1) ≠ (Real.sqrt 2 : ℂ) * bypassAmplitude 0 2 0 := by
  rw [bypassAmplitude_neg_one_one, bypassAmplitude_zero_two, mul_one_div_cancel sqrt_two_ne_zero]
  exact zero_ne_one

/-- The relation `a(2, t bypass 2) = -i * a(0, t bypass 0)` fails at `t = 2`, where
`a(2, 2 bypass 2) = i / √2` whereas `-i * a(0, 2 bypass 0) = -i / √2`. -/
theorem bypassAmplitude_two_sharp_at_two :
    bypassAmplitude 2 2 2 ≠ -Complex.I * bypassAmplitude 0 2 0 := by
  rw [bypassAmplitude_two_two, bypassAmplitude_zero_two]
  intro h; have hs2 := sqrt_two_ne_zero; field_simp [hs2] at h; norm_num at h

/-- The identity `a(3, t bypass 3) = -i * √2 * a(0, t + 1 bypass 0) - i * √2 * a(0, t - 1 bypass 0)`
fails at `t = 3`, where the left-hand side equals `i / 2` and the right-hand side equals
`-3 * i / 2`. -/
theorem bypassAmplitude_three_eq_sharp_at_three :
    bypassAmplitude 3 3 3 ≠
      -Complex.I * (Real.sqrt 2 : ℂ) * bypassAmplitude 0 4 0 -
        Complex.I * (Real.sqrt 2 : ℂ) * bypassAmplitude 0 2 0 := by
  rw [bypassAmplitude_three_three, bypassAmplitude_zero_four, bypassAmplitude_zero_two]
  intro h; have hs2 := sqrt_two_ne_zero; field_simp [hs2] at h; norm_num at h

end Papers.arxiv_2204_07861
