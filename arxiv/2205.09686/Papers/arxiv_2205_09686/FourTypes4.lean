module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Kassie Archer', 'Christina Gravies'], "A
   new statistic on Dyck paths for counting 3-dimensional Catalan words", arXiv:2205.09686 (v1),
   https://arxiv.org/abs/2205.09686, DOI:
   https://doi.org/https://doi.org/10.1016/j.disc.2022.113247. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2205_09686.DyckStats
public import Papers.arxiv_2205_09686.MotzkinWords
public import Papers.arxiv_2205_09686.StarBijection
public import Papers.arxiv_2205_09686.WordOps
public import Papers.arxiv_2205_09686.TwoStarCriteria
public import Papers.arxiv_2205_09686.FourTypes1

/-!
# Two-Star Dyck Paths with $L(D) = 4$: Type 4 Enumeration

Bijective enumeration of the fourth subfamily of two-star Dyck paths in $\widehat{\mathcal{D}}_n$:
paths satisfying $x_1(D) = y_2(D)$, covering both the general regime $n \ge 7$ and the unique
semilength-3 path $D = u d u d u d$ ($M^*_D = * *$), together with emptiness for other $n < 7$.

## Main declarations

- `buildL4Type4Word`, `buildL4Type4Word_def`: forward modified Motzkin word construction from
  $(j, M, P)$.
- `dyckFourType4Equiv`, `l4Type4`, `l4Type4_three`, `l4Type4_other_small`: bijection and
  cardinality $\sum_{i=0}^{n-7} (i + 1) M_i M_{n - 7 - i}$ for $n \ge 7$, cardinality $1$ at
  $n = 3$, and $0$ for $n < 7$ with $n \ne 3$.
- `example_L4Type4_n11`: verification of the semilength-11 worked example.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:844–879` (`Lemma \ref{L4Type4}`, Example 5.9): `dyckFourType4Equiv`, `l4Type4`,
  `l4Type4_three`, `l4Type4_other_small`, `example_L4Type4_n11`.

## Formalization Notes

None.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

private lemma count_star_map_motzkin :
    ∀ w : List Combinatorics.MotzkinStep, (w.map motzkinStepToStar).count .star = 0
  | [] => by simp
  | s :: ws => by
    have hne : motzkinStepToStar s ≠ .star := by cases s <;> simp
    simpa [hne] using count_star_map_motzkin ws

private lemma starMotzkinOfDyck_dyckOfStarMotzkin {n : ℕ} (hn : 1 ≤ n)
    (M : StarMotzkinWord (n - 1)) : starMotzkinOfDyck hn (dyckOfStarMotzkin hn M) = M := by
  rw [← starMotzkinEquivDyck_apply n hn M, ← starMotzkinEquivDyck_symm_apply n hn]
  exact (starMotzkinEquivDyck n hn).symm_apply_apply M

private lemma starIndices_insertAt_single_star {m : List StarMotzkinStep} {idx : ℕ}
    (hm : m.count .star = 0) (hidx : idx ≤ m.length) :
    starIndices (insertAt m idx [.star]) = [idx] := by
  refine pairwise_lt_eq_of_mem_iff (pairwise_lt_starIndices _) (by simp) fun x ↦ ?_
  rw [mem_starIndices_iff, List.mem_singleton]
  rcases lt_trichotomy x idx with hlt | rfl | hgt
  · rw [getElem?_insertAt_lt hidx hlt]
    exact ⟨fun hx ↦ absurd (List.count_pos_iff.mpr (List.mem_of_getElem? hx)) (by omega),
      fun h ↦ by omega⟩
  · simp [getElem?_insertAt_singleton_eq hidx]
  · obtain ⟨r, rfl⟩ : ∃ r, x = idx + 1 + r := ⟨x - idx - 1, by omega⟩
    have hg := getElem?_insertAt_add (w := m) (ins := [.star]) hidx (j := r)
    simp only [List.length_singleton] at hg; rw [hg]
    exact ⟨fun hx ↦ absurd (List.count_pos_iff.mpr (List.mem_of_getElem? hx)) (by omega),
      fun h ↦ by omega⟩

private lemma isMotzkinStepList_remove_block {A mid B : List Combinatorics.MotzkinStep}
    (hfull : IsMotzkinStepList (A ++ mid ++ B)) (hbal_mid : mid.count .up = mid.count .down) :
    IsMotzkinStepList (A ++ B) := by
  obtain ⟨hpref, hbal⟩ := (isMotzkinStepList_iff _).mp hfull
  rw [isMotzkinStepList_iff]
  refine ⟨fun k hk ↦ ?_, by simp only [List.count_append] at hbal ⊢; omega⟩
  rw [List.length_append] at hk
  by_cases hkA : k ≤ A.length
  · have h := hpref k (by simp; omega)
    rw [List.append_assoc, List.take_append_of_le_length hkA] at h
    rwa [List.take_append_of_le_length hkA]
  · obtain ⟨s, rfl⟩ : ∃ s, k = A.length + s := ⟨k - A.length, by omega⟩
    have h := hpref (A.length + mid.length + s) (by simp; omega)
    have htk1 : (A ++ B).take (A.length + s) = A ++ B.take s := by simp [List.take_append]
    have htk2 : (A ++ mid ++ B).take (A.length + mid.length + s) = A ++ mid ++ B.take s := by
      rw [show A.length + mid.length + s = (A ++ mid).length + s by simp, List.take_append,
        List.take_of_length_le (by simp), Nat.add_sub_cancel_left]
    rw [htk2, List.count_append, List.count_append, List.count_append, List.count_append] at h
    rw [htk1, List.count_append, List.count_append]
    omega

/-- Forward modified Motzkin word construction for two-star paths with $x_1(D) = y_2(D)$ when
$n \ge 7$. -/
def buildL4Type4Word (j : ℕ) (m p : List Combinatorics.MotzkinStep) : List StarMotzkinStep :=
  let mbar := insertAt (m.map motzkinStepToStar) j
    ([.star, .up] ++ p.map motzkinStepToStar ++ [.down])
  let xb₁ := (m.take j).count .up
  let yb₁ := (m.take j).count .down
  let w₁ := insertAfterNth (· == .down) mbar (xb₁ + 1) [.star]
  let xb₂ := countBeforeStar .up 1 w₁
  let w₂ := insertAfterNth (· == .up) w₁ yb₁ [.up]
  insertBeforeNth (· == .down) w₂ xb₂ [.down]

theorem buildL4Type4Word_def (j : ℕ) (m p : List Combinatorics.MotzkinStep) :
    buildL4Type4Word j m p =
      let mbar := insertAt (m.map motzkinStepToStar) j
        ([.star, .up] ++ p.map motzkinStepToStar ++ [.down])
      let xb₁ := (m.take j).count .up
      let yb₁ := (m.take j).count .down
      let w₁ := insertAfterNth (· == .down) mbar (xb₁ + 1) [.star]
      let xb₂ := countBeforeStar .up 1 w₁
      let w₂ := insertAfterNth (· == .up) w₁ yb₁ [.up]
      insertBeforeNth (· == .down) w₂ xb₂ [.down] := by
  unfold buildL4Type4Word; rfl

private def invL4Type4Mbar (w : List StarMotzkinStep) : List StarMotzkinStep :=
  let y₁ := countBeforeStar .down 0 w
  let x₂ := countBeforeStar .up 1 w
  let w₂ := deleteAtNth (· == .down) w (x₂ - 1)
  let w₁ := deleteAtNth (· == .up) w₂ y₁
  deleteAtNth (· == .star) w₁ 1

private lemma buildL4Type4Word_spec {n i : ℕ} (hn : 7 ≤ n) (hi : i ≤ n - 7)
    (j : Fin (i + 1)) (M : MotzkinListWord i) (P : MotzkinListWord (n - 7 - i)) :
    let w := buildL4Type4Word j.1 M.1 P.1
    w.length = n - 1 ∧ IsStarMotzkinList w ∧ w.count .star = 2 ∧
      IsTwoStarFourCriteria n w ∧
      countBeforeStar .up 0 w = countBeforeStar .down 1 w ∧
      let mbar := invL4Type4Mbar w
      let ks := (starIndices mbar).headD 0
      let tail := eraseStars (mbar.drop (ks + 2))
      let plen := maxMotzkinPrefixLen tail
      ks = j.1 ∧
        tail.take plen = P.1 ∧
        eraseStars (mbar.take ks) ++ tail.drop (plen + 1) = M.1 := by
  have hj_le : j.1 ≤ M.1.length := by rw [M.2.1]; omega
  let m_no_st := insertAt M.1 j.1 ([.up] ++ P.1 ++ [.down])
  have hmbar_eq : insertAt (M.1.map motzkinStepToStar) j.1
      ([.star, .up] ++ P.1.map motzkinStepToStar ++ [.down]) =
      insertAt (m_no_st.map motzkinStepToStar) j.1 [.star] := by
    have htk : (m_no_st.map motzkinStepToStar).take j.1 = (M.1.take j.1).map motzkinStepToStar := by
      simp [m_no_st, insertAt_def, List.map_append, min_eq_left hj_le]
    have hdr : (m_no_st.map motzkinStepToStar).drop j.1 =
        [.up] ++ P.1.map motzkinStepToStar ++ [.down] ++ (M.1.drop j.1).map motzkinStepToStar := by
      simp [m_no_st, insertAt_def, List.map_append, min_eq_left hj_le, List.append_assoc]
    simp [insertAt_def, htk, hdr, List.map_take, List.map_drop, List.append_assoc]
  let mbar := insertAt (M.1.map motzkinStepToStar) j.1
    ([.star, .up] ++ P.1.map motzkinStepToStar ++ [.down])
  have hmbar_len : mbar.length = n - 4 := by simp [mbar, M.2.1, P.2.1]; omega
  have hmbar_sm : IsStarMotzkinList mbar := by
    dsimp only [mbar]; rw [hmbar_eq]
    refine isStarMotzkinList_insertAt_star ?_ j.1
    rw [isStarMotzkinList_map_motzkinStepToStar]
    have hblk : IsMotzkinStepList ([.up] ++ P.1 ++ [.down]) := by
      simpa [List.append_assoc] using
        isMotzkinStepList_insert_up_down (a := []) (b := P.1) (c := []) (by simpa using P.2.2)
    exact isMotzkinStepList_insertAt_of_isMotzkinStepList M.2.2 hblk j.1
  have hmbar_si : starIndices mbar = [j.1] := by
    dsimp only [mbar]; rw [hmbar_eq]
    exact starIndices_insertAt_single_star (count_star_map_motzkin m_no_st)
      (by simp [m_no_st, M.2.1]; omega)
  set xb₁ := (M.1.take j.1).count .up
  set yb₁ := (M.1.take j.1).count .down
  have hyb₁_le : yb₁ ≤ xb₁ := by
    have hM_sm : IsStarMotzkinList (M.1.map motzkinStepToStar) :=
      (isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2
    have hle := starMotzkin_prefix_down_le_up hM_sm j.1
    rw [← List.map_take] at hle
    have hu : ((M.1.take j.1).map motzkinStepToStar).count .up = (M.1.take j.1).count .up := by
      rw [← count_eraseStars_up, eraseStars_map_motzkinStepToStar]
    have hd : ((M.1.take j.1).map motzkinStepToStar).count .down = (M.1.take j.1).count .down := by
      rw [← count_eraseStars_down, eraseStars_map_motzkinStepToStar]
    omega
  have hmbar_tk_j : mbar.take j.1 = (M.1.take j.1).map motzkinStepToStar := by
    dsimp only [mbar]; rw [hmbar_eq, take_insertAt_le (by simp [m_no_st, M.2.1]; omega) le_rfl]
    simp [m_no_st, insertAt_def, List.map_append, min_eq_left hj_le]
  have hmbar_tk_u : (mbar.take j.1).count .up = xb₁ := by
    rw [hmbar_tk_j, ← count_eraseStars_up, eraseStars_map_motzkinStepToStar]
  have hmbar_tk_d : (mbar.take (j.1 + 2)).count .down = yb₁ := by
    have htk : mbar.take (j.1 + 2) = (M.1.take j.1).map motzkinStepToStar ++ [.star, .up] := by
      dsimp only [mbar]; rw [insertAt_def, ← List.map_take, List.append_assoc, List.take_append,
        List.take_of_length_le (by rw [List.length_map, List.length_take_of_le hj_le]; omega),
        List.length_map, List.length_take_of_le hj_le,
        show j.1 + 2 - j.1 = 2 by omega]
      simp [List.take_append]
    rw [htk, List.count_append, ← count_eraseStars_down, eraseStars_map_motzkinStepToStar]
    have : ([StarMotzkinStep.star, .up] : List StarMotzkinStep).count .down = 0 := by decide
    rw [this, add_zero]
  have hxb₁_succ_le_d : xb₁ + 1 ≤ mbar.count .down := by
    rw [← starMotzkin_count_up_eq_down hmbar_sm]
    have htk : (mbar.take (j.1 + 2)).count .up = xb₁ + 1 := by
      have htk0 : mbar.take (j.1 + 2) = (M.1.take j.1).map motzkinStepToStar ++ [.star, .up] := by
        dsimp only [mbar]; rw [insertAt_def, ← List.map_take, List.append_assoc, List.take_append,
          List.take_of_length_le (by rw [List.length_map, List.length_take_of_le hj_le]; omega),
          List.length_map, List.length_take_of_le hj_le,
          show j.1 + 2 - j.1 = 2 by omega]
        simp [List.take_append]
      rw [htk0, List.count_append, ← count_eraseStars_up, eraseStars_map_motzkinStepToStar]
      have : ([StarMotzkinStep.star, .up] : List StarMotzkinStep).count .up = 1 := by decide
      rw [this]
    have := congrArg (List.count .up) (List.take_append_drop (j.1 + 2) mbar)
    rw [List.count_append, htk] at this; omega
  set pd₁ := posAfterNth (· == .down) mbar (xb₁ + 1)
  have hpd₁_le : pd₁ ≤ mbar.length := posAfterNth_le_length _ mbar (xb₁ + 1)
  have hj2_lt_pd₁ : j.1 + 2 < pd₁ :=
    lt_posAfterNth (by rwa [← List.count_eq_countP])
      (by rw [← List.count_eq_countP, hmbar_tk_d]; omega)
  let w₁ := insertAfterNth (· == .down) mbar (xb₁ + 1) [.star]
  have hw₁_eq : w₁ = insertAt mbar pd₁ [.star] :=
    insertAfterNth_eq_insertAt _ mbar (xb₁ + 1) [.star]
  have hw₁_len : w₁.length = n - 3 := by rw [hw₁_eq, length_insertAt, hmbar_len]; simp; omega
  have hw₁_sm : IsStarMotzkinList w₁ := by
    rw [hw₁_eq]; exact isStarMotzkinList_insertAt_star hmbar_sm pd₁
  have hw₁_si : starIndices w₁ = [j.1, pd₁] := by
    dsimp only [mbar] at hw₁_eq; rw [hw₁_eq, hmbar_eq]
    exact starIndices_insertAt_insertAt_star (count_star_map_motzkin m_no_st)
      (by omega) (by simp [m_no_st, M.2.1, P.2.1]; omega)
  set xb₂ := countBeforeStar .up 1 w₁
  have hxb₂_eq : xb₂ = (w₁.take pd₁).count .up := countBeforeStar_of_getElem? (by simp [hw₁_si])
  have hw₁_tk_d : (w₁.take pd₁).count .down = xb₁ + 1 := by
    rw [hw₁_eq, take_insertAt_le hpd₁_le le_rfl, List.count_eq_countP]
    exact countP_take_posAfterNth (by rwa [← List.count_eq_countP])
  have hxb₁_lt_xb₂ : xb₁ + 1 ≤ xb₂ := by
    rw [← hw₁_tk_d, hxb₂_eq]; exact starMotzkin_prefix_down_le_up hw₁_sm pd₁
  have hxb₂_le_d : xb₂ ≤ w₁.count .down := by
    rw [← starMotzkin_count_up_eq_down hw₁_sm, hxb₂_eq]
    have := congrArg (List.count .up) (List.take_append_drop pd₁ w₁)
    rw [List.count_append] at this; omega
  set pu₁ := posAfterNth (· == .up) w₁ yb₁
  have hw₁_j_u : (w₁.take j.1).count .up = xb₁ := by
    rw [hw₁_eq, take_insertAt_le hpd₁_le (by omega), hmbar_tk_u]
  have hpu₁_le_j : pu₁ ≤ j.1 :=
    posAfterNth_le (by rw [← List.count_eq_countP, hw₁_j_u]; exact hyb₁_le)
  let w₂ := insertAfterNth (· == .up) w₁ yb₁ [.up]
  have hw₂_eq : w₂ = insertAt w₁ pu₁ [.up] := insertAfterNth_eq_insertAt _ w₁ yb₁ [.up]
  have hw₂_si : starIndices w₂ = [j.1 + 1, pd₁ + 1] := by
    rw [hw₂_eq, starIndices_insertAt_ne_star (by decide) (by omega), hw₁_si]
    simp [show ¬j.1 < pu₁ by omega, show ¬pd₁ < pu₁ by omega]
  set pd₂ := posBeforeNth (· == .down) w₂ xb₂
  have hw₂_len : w₂.length = n - 2 := by
    rw [hw₂_eq, length_insertAt, hw₁_len]; simp; omega
  have hpd₂_le : pd₂ ≤ w₂.length := posBeforeNth_le_length _ w₂ xb₂
  have hw₂_tk_pd₁ : (w₂.take (pd₁ + 2)).count .down = xb₁ + 1 := by
    rw [hw₂_eq, count_take_insertAt_singleton (by omega) (by omega),
      show pd₁ + 2 - 1 = pd₁ + 1 by omega,
      hw₁_eq, count_take_insertAt_singleton hpd₁_le (by omega), Nat.add_sub_cancel]
    have hcnt : (mbar.take pd₁).count .down = xb₁ + 1 := by
      rw [List.count_eq_countP]; exact countP_take_posAfterNth (by rwa [← List.count_eq_countP])
    rw [hcnt]; simp
  have hpd₁_lt_pd₂ : pd₁ + 2 ≤ pd₂ :=
    le_posBeforeNth (by omega) (by rw [← List.count_eq_countP, hw₂_tk_pd₁]; exact hxb₁_lt_xb₂)
  let w := insertBeforeNth (· == .down) w₂ xb₂ [.down]
  have hw_eq : w = insertAt w₂ pd₂ [.down] := insertBeforeNth_eq_insertAt _ w₂ xb₂ [.down]
  have hw_def : buildL4Type4Word j.1 M.1 P.1 = w := rfl
  rw [hw_def]
  have hw_len : w.length = n - 1 := by rw [hw_eq, length_insertAt, hw₂_len]; simp; omega
  have hw_sm : IsStarMotzkinList w := by
    have hcomm : w = insertAfterNth (· == .up)
        (insertBeforeNth (· == .down) w₁ xb₂ [.down]) yb₁ [.up] := by
      dsimp only [w, w₂]
      exact (insertAfterNth_insertBeforeNth_comm (fun c h ↦ by simp [beq_iff_eq.mp h])
        (by decide) (by decide) (by
          rw [← List.count_eq_countP, starMotzkin_count_up_eq_down hw₁_sm]; omega)).symm
    rw [hcomm]
    exact isStarMotzkinList_insertUpDown hw₁_sm (k := pd₁) (by omega)
      (by omega) (by rw [hw₁_tk_d]; exact hxb₁_lt_xb₂)
  have hsi : starIndices w = [j.1 + 1, pd₁ + 1] := by
    rw [hw_eq, starIndices_insertAt_ne_star (by decide) hpd₂_le, hw₂_si]
    simp [show j.1 + 1 < pd₂ by omega, show pd₁ + 1 < pd₂ by omega]
  have hw_st : w.count .star = 2 := by rw [← starIndices_length, hsi]; rfl
  have hx1 : countBeforeStar .up 0 w = xb₁ + 1 := by
    rw [countBeforeStar_of_getElem? (k := j.1 + 1) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel, hw₁_j_u]
    simp
  have hy1 : countBeforeStar .down 0 w = yb₁ := by
    rw [countBeforeStar_of_getElem? (k := j.1 + 1) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel,
      hw₁_eq, take_insertAt_le hpd₁_le (by omega), hmbar_tk_j,
      ← count_eraseStars_down, eraseStars_map_motzkinStepToStar]
    simp [yb₁]
  have hx2 : countBeforeStar .up 1 w = xb₂ + 1 := by
    rw [countBeforeStar_of_getElem? (k := pd₁ + 1) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel, ← hxb₂_eq]
    simp
  have hy2 : countBeforeStar .down 1 w = xb₁ + 1 := by
    rw [countBeforeStar_of_getElem? (k := pd₁ + 1) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel, hw₁_tk_d]
    simp
  have hcrit : IsTwoStarFourCriteria n w := by
    rw [isTwoStarFourCriteria_iff, hx1, hy1, hx2, hy2]
    have hpd_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .down) (by decide)
    have hpu_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .up) (by decide)
    have hc1_u : (w.take (j.1 + 1)).count .up = xb₁ + 1 := by
      rw [← countBeforeStar_of_getElem? (idx := 0) (k := j.1 + 1) (by simp [hsi]), hx1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isFollowedBy_iff]
      have hp_st := posAfterNth_preceded_or_zero (p := (· == .down)) (w := mbar) (m := xb₁ + 1)
        StarMotzkinStep.star (by rwa [← List.count_eq_countP])
      dsimp only at hp_st
      rw [show posAfterNth (· == .down) mbar (xb₁ + 1) = pd₁ from rfl, ← hw₁_eq] at hp_st
      rcases hp_st.2.2 with ⟨h0, _⟩ | ⟨_, hppos, hprev⟩
      · omega
      · have hw1_prev : w₁[pd₁ - 1]? = some .down := by
          cases hc : w₁[pd₁ - 1]? with
          | none => simp [hc] at hprev
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hprev; subst hprev; rfl
        have hw_pd1_dn : w[pd₁]? = some .down := by
          rw [hw_eq, getElem?_insertAt_lt hpd₂_le (by omega), hw₂_eq]
          have hg := getElem?_insertAt_add (w := w₁) (ins := [.up]) (idx := pu₁) (by omega)
            (j := pd₁ - 1 - pu₁)
          simp only [List.length_singleton,
            show pu₁ + 1 + (pd₁ - 1 - pu₁) = pd₁ by omega,
            show pu₁ + (pd₁ - 1 - pu₁) = pd₁ - 1 by omega] at hg
          exact hg.trans hw1_prev
        have hw_pd1_st : w[pd₁ + 1]? = some .star :=
          (mem_starIndices_iff w (pd₁ + 1)).mp (by simp [hsi])
        have htk_pd1 : (w.take pd₁).count .down = xb₁ := by
          have h1 : (w.take (pd₁ + 1)).count .down = xb₁ + 1 := by
            rw [← countBeforeStar_of_getElem? (idx := 1) (k := pd₁ + 1) (by simp [hsi]), hy2]
          rw [List.take_add_one, hw_pd1_dn, Option.toList_some, List.count_append] at h1
          have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
          omega
        have hlt_pd1 : pd₁ < w.length := by omega
        have hdn_nth : nthIndex (· == .down) w xb₁ = some pd₁ :=
          (nthIndex_eq_some_iff _ w xb₁ pd₁).mpr ⟨hlt_pd1,
            by rw [Option.some.inj ((List.getElem?_eq_getElem hlt_pd1).symm.trans hw_pd1_dn)]; rfl,
            by rwa [← List.count_eq_countP]⟩
        have hst1 : (w.take pd₁).count .star = 1 := by
          rw [count_star_take_of_two_stars hw_st hsi pd₁]
          simp [show ¬pd₁ ≤ j.1 + 1 by omega]
        exact ⟨pd₁, by simpa [hst1] using hpd_star.2.2.1 xb₁ pd₁ hdn_nth, by simp [hw_pd1_st]⟩
    · have hw₂_cnt_d : w₂.count .down = w₁.count .down := by
        rw [hw₂_eq, count_insertAt]; simp
      have hp_w := posBeforeNth_followed_or_last (p := (· == .down)) StarMotzkinStep.down
        (w := w₂) (m := xb₂) (by rw [← List.count_eq_countP, hw₂_cnt_d]; exact hxb₂_le_d)
      dsimp only at hp_w
      rw [show posBeforeNth (· == .down) w₂ xb₂ = pd₂ from rfl, ← hw_eq] at hp_w
      have htk_d : (w.take pd₂).count .down = xb₂ := by
        rw [hw_eq, take_insertAt_le hpd₂_le le_rfl, List.count_eq_countP]
        exact countP_take_posBeforeNth (by rw [← List.count_eq_countP, hw₂_cnt_d]; exact hxb₂_le_d)
      have hdn_nth : nthIndex (· == .down) w xb₂ = some pd₂ :=
        (nthIndex_eq_some_iff _ w xb₂ pd₂).mpr ⟨hp_w.1,
          by rw [Option.some.inj ((List.getElem?_eq_getElem hp_w.1).symm.trans hp_w.2.1)]; rfl,
          by rwa [← List.count_eq_countP]⟩
      have hst_cnt : (w.take pd₂).count .star = 2 := by
        rw [count_star_take_of_two_stars hw_st hsi pd₂]
        simp [show ¬pd₂ ≤ j.1 + 1 by omega, show ¬pd₂ ≤ pd₁ + 1 by omega]
      have hpd_nth : nthIndex (fun c ↦ c == .down || c == .star) w (xb₂ + 2) = some pd₂ := by
        simpa [hst_cnt] using hpd_star.2.2.1 xb₂ pd₂ hdn_nth
      rcases hp_w.2.2.2 with hany | ⟨hxb2_all, hlast⟩
      · left; rw [isFollowedBy_iff]
        refine ⟨pd₂, hpd_nth, ?_⟩
        rw [hp_w.2.2.1]; cases hc : w₂[pd₂]? with
        | none => simp [hc] at hany
        | some c => simp only [hc, Option.any_some, beq_iff_eq] at hany; subst hany; simp
      · right
        have hwd : w.count .down = w₂.count .down + 1 := by
          rw [hw_eq, count_insertAt]; simp
        rw [← List.count_eq_countP] at hxb2_all
        refine ⟨by omega, ?_⟩
        rw [show n - 2 = pd₂ by omega, hp_w.2.1]; rfl
    · have hp_u := posAfterNth_preceded_or_zero (p := (· == .up)) (w := w₁) (m := yb₁)
        StarMotzkinStep.up (by
          rw [← List.count_eq_countP, starMotzkin_count_up_eq_down hw₁_sm]; omega)
      dsimp only at hp_u
      rw [show posAfterNth (· == .up) w₁ yb₁ = pu₁ from rfl, ← hw₂_eq] at hp_u
      rcases hp_u.2.2 with ⟨hy0, hpu0⟩ | ⟨hypos, hpupos, hprev⟩
      · left; refine ⟨hy0, ?_⟩
        rw [hw_eq, getElem?_insertAt_lt hpd₂_le (by omega), ← hpu0, hp_u.2.1]; rfl
      · right; refine ⟨hypos, ?_⟩
        rw [isFollowedBy_iff]
        have hprev_eq : w₂[pu₁ - 1]? = some .up := by
          cases hc : w₂[pu₁ - 1]? with
          | none => simp [hc] at hprev
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hprev; subst hprev; rfl
        have hlt_u : pu₁ - 1 < w.length := by omega
        have hw_prev : w[pu₁ - 1]? = some .up := by
          rw [hw_eq, getElem?_insertAt_lt hpd₂_le (by omega)]; exact hprev_eq
        have hw_cur : w[pu₁]? = some .up := by
          rw [hw_eq, getElem?_insertAt_lt hpd₂_le (by omega)]; exact hp_u.2.1
        have htk_u : (w.take (pu₁ - 1)).count .up = yb₁ - 1 := by
          have h1 : (w₁.take pu₁).count .up = yb₁ := by
            rw [List.count_eq_countP]
            exact countP_take_posAfterNth (by
              rw [← List.count_eq_countP, starMotzkin_count_up_eq_down hw₁_sm]; omega)
          rw [hw_eq, take_insertAt_le hpd₂_le (by omega),
            hw₂_eq, take_insertAt_le (by omega) (by omega)]
          have hsp := List.take_add_one (i := pu₁ - 1) (l := w₁)
          rw [show pu₁ - 1 + 1 = pu₁ by omega] at hsp
          have hw1_prev : w₁[pu₁ - 1]? = some .up := by
            rwa [hw₂_eq, getElem?_insertAt_lt (by omega) (by omega)] at hprev_eq
          rw [hsp, hw1_prev, Option.toList_some, List.count_append] at h1
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        have hu_nth : nthIndex (· == .up) w (yb₁ - 1) = some (pu₁ - 1) :=
          (nthIndex_eq_some_iff _ w (yb₁ - 1) (pu₁ - 1)).mpr
            ⟨hlt_u, by
              rw [Option.some.inj ((List.getElem?_eq_getElem hlt_u).symm.trans hw_prev)]; rfl,
              by rwa [← List.count_eq_countP]⟩
        have hst0 : (w.take (pu₁ - 1)).count .star = 0 := by
          rw [count_star_take_of_two_stars hw_st hsi (pu₁ - 1)]
          simp [show pu₁ - 1 ≤ j.1 + 1 by omega]
        refine ⟨pu₁ - 1, by simpa [hst0] using hpu_star.2.2.1 (yb₁ - 1) (pu₁ - 1) hu_nth, ?_⟩
        rw [show pu₁ - 1 + 1 = pu₁ by omega, hw_cur]; rfl
    · rw [isFollowedBy_iff]
      refine ⟨j.1 + 1, by simpa [hc1_u] using hpu_star.1, ?_⟩
      have hw_j2_up : w[j.1 + 2]? = some .up := by
        rw [hw_eq, getElem?_insertAt_lt hpd₂_le (by omega), hw₂_eq]
        have hg := getElem?_insertAt_add (w := w₁) (ins := [.up]) (idx := pu₁) (by omega)
          (j := j.1 + 1 - pu₁)
        simp only [List.length_singleton,
          show pu₁ + 1 + (j.1 + 1 - pu₁) = j.1 + 2 by omega,
          show pu₁ + (j.1 + 1 - pu₁) = j.1 + 1 by omega] at hg
        rw [hg, hw₁_eq, getElem?_insertAt_lt hpd₁_le (by omega)]
        dsimp only [mbar]
        rw [insertAt_def, ← List.map_take, List.append_assoc, List.getElem?_append_right
          (by rw [List.length_map, List.length_take_of_le hj_le]; omega),
          List.length_map, List.length_take_of_le hj_le,
          show j.1 + 1 - j.1 = 1 by omega]
        simp
      simp [hw_j2_up]
  refine ⟨hw_len, hw_sm, hw_st, hcrit, by omega, ?_⟩
  have hinv_mbar : invL4Type4Mbar w = mbar := by
    unfold invL4Type4Mbar
    rw [hy1, hx2]; dsimp only; rw [Nat.add_sub_cancel]
    have hdel_d : deleteAtNth (· == .down) w xb₂ = w₂ :=
      deleteAtNth_insertBeforeNth_singleton (by decide)
        (by rw [← List.count_eq_countP, hw₂_eq, count_insertAt]; simpa using hxb₂_le_d)
    have hdel_u : deleteAtNth (· == .up) w₂ yb₁ = w₁ :=
      deleteAtNth_insertAfterNth_singleton (by decide)
        (by rw [← List.count_eq_countP, starMotzkin_count_up_eq_down hw₁_sm]; omega)
    have hdel_st : deleteAtNth (· == .star) w₁ 1 = mbar := by
      rw [hw₁_eq]
      exact deleteAtNth_insertAt (by decide) hpd₁_le (by
        rw [← List.count_eq_countP]
        have hmbar_st1 : mbar.count .star = 1 := by rw [← starIndices_length, hmbar_si]; rfl
        have hge : 1 ≤ (mbar.take pd₁).count .star := by
          have := count_take_mono .star mbar (show j.1 + 1 ≤ pd₁ by omega)
          have hm1 : mbar[j.1]? = some .star :=
            (mem_starIndices_iff mbar j.1).mp (by simp [hmbar_si])
          have htk := List.take_add_one (i := j.1) (l := mbar)
          have hc := congrArg (List.count .star) htk
          rw [hm1, Option.toList_some, List.count_append] at hc
          have : ([StarMotzkinStep.star] : List StarMotzkinStep).count .star = 1 := by decide
          omega
        have hle : (mbar.take pd₁).count .star ≤ 1 := by
          have := congrArg (List.count .star) (List.take_append_drop pd₁ mbar)
          rw [List.count_append, hmbar_st1] at this; omega
        omega)
    rw [hdel_d, hdel_u, hdel_st]
  dsimp only
  rw [hinv_mbar, hmbar_si]; simp only [List.headD_cons]
  have htk_m : eraseStars (mbar.take j.1) = M.1.take j.1 := by
    rw [hmbar_tk_j, eraseStars_map_motzkinStepToStar]
  have hdr_m : eraseStars (mbar.drop (j.1 + 2)) = P.1 ++ [.down] ++ M.1.drop j.1 := by
    have hdr0 : mbar.drop (j.1 + 2) =
        P.1.map motzkinStepToStar ++ [.down] ++ (M.1.drop j.1).map motzkinStepToStar := by
      dsimp only [mbar]; rw [insertAt_def, ← List.map_take, ← List.map_drop, List.append_assoc,
        List.drop_append, List.drop_of_length_le
          (by rw [List.length_map, List.length_take_of_le hj_le]; omega),
        List.nil_append, List.length_map, List.length_take_of_le hj_le,
        show j.1 + 2 - j.1 = 2 by omega]
      simp [List.drop_append, List.append_assoc]
    have hd_er : eraseStars [.down] = [.down] := by simp [eraseStars_def]
    rw [hdr0, eraseStars_append, eraseStars_append, eraseStars_map_motzkinStepToStar,
      hd_er, eraseStars_map_motzkinStepToStar]
  rw [hdr_m, htk_m]
  have hplen : maxMotzkinPrefixLen (P.1 ++ [.down] ++ M.1.drop j.1) = P.1.length := by
    rw [List.append_assoc]
    exact maxMotzkinPrefixLen_append_of_head_down_or_nil P.2.2 (Or.inr rfl)
  rw [hplen]
  have htk_p : (P.1 ++ [Combinatorics.MotzkinStep.down] ++ M.1.drop j.1).take P.1.length = P.1 := by
    simp
  have hdr_p :
      (P.1 ++ [Combinatorics.MotzkinStep.down] ++ M.1.drop j.1).drop (P.1.length + 1) =
        M.1.drop j.1 := by
    simp [List.drop_append]
  rw [htk_p, hdr_p, List.take_append_drop]
  simp

private lemma l4Type4_inv_dichotomy {n : ℕ} (D : dyckTwoStarFour n)
    (hx1_eq : x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1) :
    let hn1 := D.2.one_le_n
    let w := (starMotzkinOfDyck hn1 D.1).1
    (n = 3 ∧ w = [.star, .star]) ∨
    (7 ≤ n ∧
      let mbar := invL4Type4Mbar w
      let ks := (starIndices mbar).headD 0
      let tail := eraseStars (mbar.drop (ks + 2))
      let plen := maxMotzkinPrefixLen tail
      let Plist := tail.take plen
      let Mlist := eraseStars (mbar.take ks) ++ tail.drop (plen + 1)
      Mlist.length ≤ n - 7 ∧ ks ≤ Mlist.length ∧
        IsMotzkinStepList Mlist ∧ Plist.length = n - 7 - Mlist.length ∧
        IsMotzkinStepList Plist ∧
        buildL4Type4Word ks Mlist Plist = w) := by
  let hn1 := D.2.one_le_n
  obtain ⟨hstar, hcrit⟩ := (isDyckTwoStarFour_iff_criteria hn1 D.1).mp D.2
  set w := (starMotzkinOfDyck hn1 D.1).1
  have hw_len : w.length = n - 1 := (starMotzkinOfDyck hn1 D.1).2.1
  have hw_sm : IsStarMotzkinList w := (starMotzkinOfDyck hn1 D.1).2.2
  obtain ⟨k₁, k₂, hk12, hk2, hsi, hm1, hm2, hst1, hst2⟩ := starIndices_eq_two hstar
  set x₁ := countBeforeStar .up 0 w
  set y₁ := countBeforeStar .down 0 w
  set x₂ := countBeforeStar .up 1 w
  set y₂ := countBeforeStar .down 1 w
  have hx1_w : x₁ = y₂ := by rwa [x1Stat_eq_xStat, xStat_def, y2Stat_def] at hx1_eq
  have hx1_tk : (w.take k₁).count .up = x₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (k := k₁) (by simp [hsi])).symm
  have hy1_tk : (w.take k₁).count .down = y₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (k := k₁) (by simp [hsi])).symm
  have hx2_tk : (w.take k₂).count .up = x₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (k := k₂) (by simp [hsi])).symm
  have hy2_tk : (w.take k₂).count .down = y₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (k := k₂) (by simp [hsi])).symm
  obtain ⟨hc1, hc2, hc3, hc4⟩ := (isTwoStarFourCriteria_iff n w).mp hcrit
  have hpd_star := nthIndex_or_star_of_two_stars hstar hsi (s := .down) (by decide)
  have hpu_star := nthIndex_or_star_of_two_stars hstar hsi (s := .up) (by decide)
  have hk1_next : w[k₁ + 1]? = some .up ∨ w[k₁ + 1]? = some .star := by
    rw [show countBeforeStar .down 1 w = x₁ from hx1_w.symm, isFollowedBy_iff] at hc4
    obtain ⟨idx, hnth, hany⟩ := hc4
    have hk1_nth : nthIndex (fun c ↦ c == .up || c == .star) w x₁ = some k₁ := by
      simpa [hx1_tk] using hpu_star.1
    have hidx_eq : idx = k₁ := Option.some.inj (hnth.symm.trans hk1_nth)
    subst idx
    cases hc : w[k₁ + 1]? with
    | none => simp [hc] at hany
    | some c =>
      simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
      rcases hany with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
  rcases hk1_next with hk1_up | hk1_st
  · right
    have hk12_ge2 : k₁ + 2 ≤ k₂ := by
      by_contra hlt; have heq : k₂ = k₁ + 1 := by omega
      rw [heq] at hm2; rw [hm2] at hk1_up; simp at hk1_up
    have hy1_lt_x1 : y₁ < x₁ := by
      have hle := starMotzkin_prefix_down_le_up hw_sm k₁
      rw [hy1_tk, hx1_tk] at hle
      by_contra hnot; have heq : x₁ = y₁ := by omega
      rw [show countBeforeStar .up 0 w = y₁ from heq, isFollowedBy_iff] at hc1
      obtain ⟨idx, hnth, hany⟩ := hc1
      have hk1_nth : nthIndex (fun c ↦ c == .down || c == .star) w y₁ = some k₁ := by
        simpa [hy1_tk] using hpd_star.1
      have hidx_eq : idx = k₁ := Option.some.inj (hnth.symm.trans hk1_nth)
      subst idx
      simp [hk1_up] at hany
    have hy2_lt_x2 : y₂ < x₂ := by
      have hle := count_take_mono .up w hk12_ge2
      rw [show k₁ + 2 = (k₁ + 1) + 1 by omega, List.take_add_one, hk1_up, Option.toList_some,
        List.take_add_one, hm1, Option.toList_some, List.count_append, List.count_append,
        hx1_tk, hx2_tk] at hle
      have hsu : ([StarMotzkinStep.star] : List StarMotzkinStep).count .up = 0 := by decide
      have huu : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
      omega
    have hw_dn_ge2 : 2 ≤ w.count .down := by
      rw [← starMotzkin_count_up_eq_down hw_sm]
      have := congrArg (List.count .up) (List.take_append_drop k₂ w)
      rw [List.count_append, hx2_tk] at this; omega
    have hn7 : 7 ≤ n := by
      have := length_eq_count_starMotzkinStep w
      have := starMotzkin_count_up_eq_down hw_sm; omega
    have hk2_prev_dn : w[k₂ - 1]? = some .down := by
      rw [isFollowedBy_iff] at hc1
      obtain ⟨idx, hnth, hany⟩ := hc1
      obtain ⟨_, hidx_k2, hdn⟩ := (hpd_star.2.2.2 _ idx hnth).2.1
        (by rw [hy1_tk]; exact hy1_lt_x1) (by rw [hy2_tk]; omega)
      have hcnt_dn := countP_take_of_nthIndex hdn
      rw [← List.count_eq_countP] at hcnt_dn
      have hel_dn : w[idx]'(nthIndex_lt_length hdn) = .down := by
        simpa using getElem_of_nthIndex hdn
      by_cases hsucc : idx + 1 = k₂
      · rw [show k₂ - 1 = idx by omega, List.getElem?_eq_getElem (nthIndex_lt_length hdn), hel_dn]
      · cases hc : w[idx + 1]? with
        | none => simp [hc] at hany
        | some c =>
          simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
          rcases hany with rfl | rfl
          · have hle_d := count_take_mono .down w (show idx + 2 ≤ k₂ by omega)
            rw [show idx + 2 = (idx + 1) + 1 by omega, List.take_add_one, hc, Option.toList_some,
              List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hdn), hel_dn,
              Option.toList_some, List.count_append, List.count_append] at hle_d
            have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
            omega
          · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
            rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    obtain ⟨id_w, hid_w, hfol_w⟩ : ∃ id_w, nthIndex (· == .down) w (x₂ - 1) = some id_w ∧
        ((w[id_w + 1]?).any (· == .down) = true ∨ (x₂ = w.count .down ∧ id_w + 1 = w.length)) := by
      rcases hc2 with hfol2 | ⟨hx2_all, hany_last⟩
      · rw [isFollowedBy_iff] at hfol2
        obtain ⟨idx, hnth, hany⟩ := hfol2
        obtain ⟨_, hdn⟩ := (hpd_star.2.2.2 _ idx hnth).2.2 (by rw [hy2_tk]; omega)
        refine ⟨idx, by simpa [show x₂ + 1 - 2 = x₂ - 1 by omega] using hdn, Or.inl ?_⟩
        cases hc : w[idx + 1]? with
        | none => simp [hc] at hany
        | some c =>
          simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
          rcases hany with rfl | rfl
          · simp
          · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
            rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
      · have hlt_last : n - 2 < w.length := by omega
        have hlast_dn : w[n - 2]? = some .down := by
          cases hc : w[n - 2]? with
          | none => simp [hc] at hany_last
          | some c =>
            simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany_last
            rcases hany_last with rfl | rfl
            · rfl
            · have hmem : n - 2 ∈ starIndices w := (mem_starIndices_iff w (n - 2)).mpr hc
              rw [hsi] at hmem
              have hk2_last : k₂ = n - 2 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
              have hsp := List.take_append_drop k₂ w
              have hm2' : w[n - 2]? = some .star := by rwa [← hk2_last]
              rw [hk2_last, List.drop_eq_getElem_cons hlt_last,
                Option.some.inj ((List.getElem?_eq_getElem hlt_last).symm.trans hm2'),
                show w.drop (n - 2 + 1) = [] by rw [List.drop_eq_nil_iff]; omega] at hsp
              have hc_d := congrArg (List.count .down) hsp
              rw [List.count_append, ← hk2_last, hy2_tk] at hc_d
              have : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
              omega
        have hcnt_last : (w.take (n - 2)).count .down = x₂ - 1 := by
          have hsp := List.take_append_drop (n - 2) w
          rw [List.drop_eq_getElem_cons hlt_last,
            Option.some.inj ((List.getElem?_eq_getElem hlt_last).symm.trans hlast_dn),
            show w.drop (n - 2 + 1) = [] by rw [List.drop_eq_nil_iff]; omega] at hsp
          have hc := congrArg (List.count .down) hsp
          rw [List.count_append] at hc
          have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
          omega
        refine ⟨n - 2, (nthIndex_eq_some_iff _ w (x₂ - 1) (n - 2)).mpr
          ⟨hlt_last, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hlt_last).symm.trans hlast_dn)]; rfl,
            by rwa [← List.count_eq_countP]⟩, Or.inr ⟨hx2_all, by omega⟩⟩
    have hk2_lt_id : k₂ + 1 ≤ id_w := by
      by_contra hlt
      have h1 := count_take_mono .down w (show id_w + 1 ≤ k₂ + 1 by omega)
      have htk2 : (w.take (k₂ + 1)).count .down = y₂ := by
        rw [List.take_add_one, hm2, Option.toList_some, List.count_append, hy2_tk]; simp
      rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hid_w),
        Option.toList_some, List.count_append, htk2] at h1
      have hel : w[id_w]'(nthIndex_lt_length hid_w) = .down := by
        simpa using getElem_of_nthIndex hid_w
      have hcnt := countP_take_of_nthIndex hid_w
      rw [← List.count_eq_countP] at hcnt
      rw [hel, hcnt] at h1
      have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
      omega
    obtain ⟨iu_w, hiu_w, hiu_lt_k1, hpre_u⟩ : ∃ iu_w, nthIndex (· == .up) w y₁ = some iu_w ∧
        iu_w < k₁ ∧ ((y₁ = 0 ∧ iu_w = 0) ∨ (0 < y₁ ∧ 0 < iu_w ∧ w[iu_w - 1]? = some .up)) := by
      rcases hc3 with ⟨hy0, hany0⟩ | ⟨hypos, hfol3⟩
      · have h0_lt : 0 < w.length := by omega
        have hw0 : w[0]? = some .up := by
          cases hc : w[0]? with
          | none => simp [hc] at hany0
          | some c =>
            simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany0
            rcases hany0 with rfl | rfl
            · rfl
            · have hmem : 0 ∈ starIndices w := (mem_starIndices_iff w 0).mpr hc
              rw [hsi] at hmem
              have hk1_0 : k₁ = 0 := by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
              simp [hk1_0] at hx1_tk; omega
        have hk1_pos : 0 < k₁ := by
          by_contra h0; have hk0 : k₁ = 0 := by omega
          rw [hk0] at hm1; rw [hm1] at hw0; simp at hw0
        refine ⟨0, ?_, hk1_pos, Or.inl ⟨hy0, rfl⟩⟩
        rw [show y₁ = 0 from hy0]
        exact (nthIndex_eq_some_iff _ w 0 0).mpr ⟨h0_lt,
          by rw [Option.some.inj ((List.getElem?_eq_getElem h0_lt).symm.trans hw0)]; rfl, by simp⟩
      · rw [isFollowedBy_iff] at hfol3
        obtain ⟨idx, hnth, hany⟩ := hfol3
        obtain ⟨hlt1, hu_prev⟩ := (hpu_star.2.2.2 _ idx hnth).1 (by rw [hx1_tk]; omega)
        have hcnt_prev := countP_take_of_nthIndex hu_prev
        rw [← List.count_eq_countP] at hcnt_prev
        have hel_prev : w[idx]'(nthIndex_lt_length hu_prev) = .up := by
          simpa using getElem_of_nthIndex hu_prev
        have hsucc_lt_k1 : idx + 1 < k₁ := by
          by_contra hge
          have htk : (w.take (idx + 1)).count .up = y₁ := by
            rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_prev),
              hel_prev, Option.toList_some, List.count_append, hcnt_prev]
            have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
            omega
          have := count_take_mono .up w (show k₁ ≤ idx + 1 by omega)
          omega
        have hw_succ : w[idx + 1]? = some .up := by
          cases hc : w[idx + 1]? with
          | none => simp [hc] at hany
          | some c =>
            simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
            rcases hany with rfl | rfl
            · rfl
            · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
              rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
        have hlt_succ : idx + 1 < w.length := by omega
        have htk_succ : (w.take (idx + 1)).count .up = y₁ := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_prev),
            hel_prev, Option.toList_some, List.count_append, hcnt_prev]
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        refine ⟨idx + 1, (nthIndex_eq_some_iff _ w y₁ (idx + 1)).mpr
          ⟨hlt_succ, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hlt_succ).symm.trans hw_succ)]; rfl,
            by rwa [← List.count_eq_countP]⟩, hsucc_lt_k1, Or.inr ⟨hypos, Nat.succ_pos _, ?_⟩⟩
        rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (nthIndex_lt_length hu_prev), hel_prev]
    set w₂ := deleteAtNth (· == .down) w (x₂ - 1)
    have hw_rec : insertBeforeNth (· == .down) w₂ (x₂ - 1) [.down] = w := by
      have hel : w[id_w]'(nthIndex_lt_length hid_w) = .down := by
        simpa using getElem_of_nthIndex hid_w
      refine insertBeforeNth_deleteAtNth_of_followed hid_w hel ?_
      rcases hfol_w with hany | ⟨hx2_all, hlast⟩
      · exact Or.inl hany
      · exact Or.inr ⟨by rw [← List.count_eq_countP]; omega, hlast⟩
    have hiu_w2 : nthIndex (· == .up) w₂ y₁ = some iu_w := by
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w]
      have hel : w[id_w]'(nthIndex_lt_length hid_w) = .down := by
        simpa using getElem_of_nthIndex hid_w
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hid_w) (by simp [hel]) hiu_w).2
      simpa [show iu_w < id_w by omega] using h
    set w₁ := deleteAtNth (· == .up) w₂ y₁
    have hw₂_rec : insertAfterNth (· == .up) w₁ y₁ [.up] = w₂ := by
      have hel2 : w₂[iu_w]'(nthIndex_lt_length hiu_w2) = .up := by
        simpa using getElem_of_nthIndex hiu_w2
      refine insertAfterNth_deleteAtNth_of_preceded hiu_w2 hel2 ?_
      rcases hpre_u with ⟨hy0, hiu0⟩ | ⟨hypos, hiupos, hprev⟩
      · exact Or.inl ⟨hy0, hiu0⟩
      · refine Or.inr ⟨hypos, hiupos, ?_⟩
        have hg : w₂[iu_w - 1]? = w[iu_w - 1]? := by
          dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
            (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
            List.getElem?_take_of_lt (by omega)]
        rw [hg, hprev]; rfl
    have hw₂_si : starIndices w₂ = [k₁, k₂] := by
      have hins : w = insertAt w₂ id_w [.down] := by
        have hel : w[id_w]'(nthIndex_lt_length hid_w) = .down := by
          simpa using getElem_of_nthIndex hid_w
        simpa [w₂, hel] using (insertAt_deleteAtNth hid_w).symm
      have hsi_w := hsi
      rw [hins, starIndices_insertAt_ne_star (by decide)
        (by
          have hl := length_deleteAtNth_of_nthIndex hid_w
          change w₂.length + 1 = w.length at hl
          have := nthIndex_lt_length hid_w; omega)]
        at hsi_w
      match hsi2 : starIndices w₂ with
      | [a, b] =>
        rw [hsi2] at hsi_w; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsi_w
        obtain ⟨ha, hb, _⟩ := hsi_w
        have ha' : a = k₁ := by split_ifs at ha <;> omega
        have hb' : b = k₂ := by split_ifs at hb <;> omega
        rw [ha', hb']
      | [] | [_] | _ :: _ :: _ :: _ =>
        rw [hsi2] at hsi_w; simp at hsi_w
    have hw₁_si : starIndices w₁ = [k₁ - 1, k₂ - 1] := by
      have hins : w₂ = insertAt w₁ iu_w [.up] := by
        have hel : w₂[iu_w]'(nthIndex_lt_length hiu_w2) = .up := by
          simpa using getElem_of_nthIndex hiu_w2
        simpa [w₁, hel] using (insertAt_deleteAtNth hiu_w2).symm
      have hsi2 := hw₂_si
      rw [hins, starIndices_insertAt_ne_star (by decide)
        (by
          have hl := length_deleteAtNth_of_nthIndex hiu_w2
          change w₁.length + 1 = w₂.length at hl
          have := nthIndex_lt_length hiu_w2; omega)]
        at hsi2
      match hsi1 : starIndices w₁ with
      | [a, b] =>
        rw [hsi1] at hsi2; simp only [List.map_cons, List.map_nil, List.cons.injEq] at hsi2
        obtain ⟨ha, hb, _⟩ := hsi2
        have ha' : a = k₁ - 1 := by
          split_ifs at ha with hlt
          · exfalso
            have hmem : a ∈ starIndices w₁ := by simp [hsi1]
            have hget : w₁[a]? = some .star := (mem_starIndices_iff w₁ a).mp hmem
            have hg2 : w₂[a]? = w₁[a]? := by
              rw [hins]; exact getElem?_insertAt_lt (by
                have := length_deleteAtNth_of_nthIndex hiu_w2
                have := nthIndex_lt_length hiu_w2; omega) hlt
            have hm2' : a ∈ starIndices w₂ := (mem_starIndices_iff w₂ a).mpr (hg2.trans hget)
            rw [hw₂_si] at hm2'; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2'
            omega
          · omega
        have hb' : b = k₂ - 1 := by
          have hpw := pairwise_lt_starIndices w₁; rw [hsi1] at hpw
          have hab : a < b := by simpa using (List.pairwise_cons.mp hpw).1
          split_ifs at hb <;> omega
        rw [ha', hb']
      | [] | [_] | _ :: _ :: _ :: _ =>
        rw [hsi1] at hsi2; simp at hsi2
    have hw₁_st1_nth : nthIndex (· == .star) w₁ 1 = some (k₂ - 1) := by
      rw [nthIndex_star_eq_starIndices, hw₁_si]; rfl
    set mbar := deleteAtNth (· == .star) w₁ 1
    have hmbar_def : invL4Type4Mbar w = mbar := rfl
    have hw₁_tk_k2 : w₁.take (k₂ - 1) =
        (w.take iu_w) ++ (w.drop (iu_w + 1)).take (k₂ - 1 - iu_w) := by
      have hw2_tk : w₂.take k₂ = w.take k₂ := by
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.take_append_of_le_length
          (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
          List.take_take, min_eq_left (by omega)]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.take_append,
        List.take_take, min_eq_right (by omega),
        List.length_take_of_le (nthIndex_lt_length hiu_w2).le]
      have h1 : w₂.take iu_w = w.take iu_w := by
        rw [← show (w₂.take k₂).take iu_w = w₂.take iu_w by
            rw [List.take_take, min_eq_left (by omega)],
          hw2_tk, List.take_take, min_eq_left (by omega)]
      have h2 : (w₂.drop (iu_w + 1)).take (k₂ - 1 - iu_w) =
          (w.drop (iu_w + 1)).take (k₂ - 1 - iu_w) := by
        have ha : (w₂.take k₂).drop (iu_w + 1) = (w₂.drop (iu_w + 1)).take (k₂ - (iu_w + 1)) := by
          rw [List.drop_take]
        have hb : (w.take k₂).drop (iu_w + 1) = (w.drop (iu_w + 1)).take (k₂ - (iu_w + 1)) := by
          rw [List.drop_take]
        rw [show k₂ - 1 - iu_w = k₂ - (iu_w + 1) by omega, ← ha, hw2_tk, hb]
      rw [h1, h2]
    have hw_sp_k2 : w.take k₂ =
        w.take iu_w ++ [.up] ++ (w.drop (iu_w + 1)).take (k₂ - 1 - iu_w) := by
      have hel : w[iu_w]'(nthIndex_lt_length hiu_w) = .up := by
        simpa using getElem_of_nthIndex hiu_w
      have htk := congrArg (List.take k₂) (eq_take_getElem_drop_of_nthIndex hiu_w)
      rw [hel, List.append_assoc, List.take_append, List.take_take, min_eq_right (by omega),
        List.length_take_of_le (nthIndex_lt_length hiu_w).le,
        show k₂ - iu_w = 1 + (k₂ - 1 - iu_w) by omega, List.take_append,
        List.take_of_length_le (l := [StarMotzkinStep.up]) (by simp), List.length_singleton,
        Nat.add_sub_cancel_left, ← List.append_assoc] at htk
      exact htk
    have hw₁_cnt_k2_u : (w₁.take (k₂ - 1)).count .up = x₂ - 1 := by
      have hc := congrArg (List.count .up) hw_sp_k2
      rw [hx2_tk, List.count_append, List.count_append] at hc
      rw [hw₁_tk_k2, List.count_append]
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
      omega
    have hw₁_cnt_k2_d : (w₁.take (k₂ - 1)).count .down = y₂ := by
      have hc := congrArg (List.count .down) hw_sp_k2
      rw [hy2_tk, List.count_append, List.count_append] at hc
      rw [hw₁_tk_k2, List.count_append]
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .down = 0 := by decide
      omega
    have hx₂_w1 : countBeforeStar .up 1 w₁ = x₂ - 1 := by
      rw [countBeforeStar_of_getElem? (k := k₂ - 1) (by simp [hw₁_si]), hw₁_cnt_k2_u]
    have hw₁_rec : insertAfterNth (· == .down) mbar y₂ [.star] = w₁ := by
      have hst_el : w₁[k₂ - 1]'(nthIndex_lt_length hw₁_st1_nth) = .star := by
        simpa using getElem_of_nthIndex hw₁_st1_nth
      have hins : insertAt mbar (k₂ - 1) [.star] = w₁ := by
        simpa [mbar, hst_el] using insertAt_deleteAtNth hw₁_st1_nth
      have hmbar_tk : mbar.take (k₂ - 1) = w₁.take (k₂ - 1) := by
        dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth,
          List.take_append_of_le_length
            (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]),
          List.take_take, min_self]
      have hmbar_prev_dn : mbar[k₂ - 2]? = some .down := by
        dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth, List.getElem?_append_left
          (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]; omega),
          List.getElem?_take_of_lt (by omega)]
        dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.getElem?_append_right
          (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; omega),
          List.length_take_of_le (nthIndex_lt_length hiu_w2).le, List.getElem?_drop,
          show iu_w + 1 + (k₂ - 2 - iu_w) = k₂ - 1 by omega]
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
          (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
          List.getElem?_take_of_lt (by omega)]
        exact hk2_prev_dn
      have hlt_m : k₂ - 2 < mbar.length := (List.getElem?_eq_some_iff.mp hmbar_prev_dn).1
      have htk_m2 : (mbar.take (k₂ - 2)).count .down = y₂ - 1 := by
        have h1 : (mbar.take (k₂ - 1)).count .down = y₂ := by rw [hmbar_tk, hw₁_cnt_k2_d]
        rw [show k₂ - 1 = (k₂ - 2) + 1 by omega, List.take_add_one, hmbar_prev_dn,
          Option.toList_some, List.count_append] at h1
        have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
        omega
      have hnth_m : nthIndex (· == .down) mbar (y₂ - 1) = some (k₂ - 2) :=
        (nthIndex_eq_some_iff _ mbar (y₂ - 1) (k₂ - 2)).mpr ⟨hlt_m,
          by rw [Option.some.inj ((List.getElem?_eq_getElem hlt_m).symm.trans hmbar_prev_dn)]; rfl,
          by rwa [← List.count_eq_countP]⟩
      rw [show y₂ = (y₂ - 1) + 1 by omega, insertAfterNth_succ_of_nthIndex hnth_m,
        show k₂ - 2 + 1 = k₂ - 1 by omega, hins]
    have hmbar_sm : IsStarMotzkinList mbar := by
      have hdel_sm : IsStarMotzkinList
          (deleteAtNth (· == .down) (deleteAtNth (· == .up) w y₁) (x₂ - 1)) := by
        refine isStarMotzkinList_deleteUpDown hw_sm hiu_w hid_w (by omega) fun k hk_u hk_d ↦ ?_
        by_cases hkk1 : k ≤ k₁ + 1
        · have hd := count_take_mono .down w hkk1
          have htk1 : (w.take (k₁ + 1)).count .down = y₁ := by
            rw [List.take_add_one, hm1, Option.toList_some, List.count_append, hy1_tk]; simp
          have hu := count_take_mono .up w (show iu_w + 1 ≤ k by omega)
          have hu_iu : (w.take (iu_w + 1)).count .up = y₁ + 1 := by
            have hel : w[iu_w]'(nthIndex_lt_length hiu_w) = .up := by
              simpa using getElem_of_nthIndex hiu_w
            have hc := countP_take_of_nthIndex hiu_w
            rw [← List.count_eq_countP] at hc
            rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hiu_w), hel,
              Option.toList_some, List.count_append, hc]
            simp
          omega
        · by_cases hkk2 : k ≤ k₂
          · have hd := count_take_mono .down w hkk2
            have hu := count_take_mono .up w (show k₁ + 2 ≤ k by omega)
            have htk_u2 : (w.take (k₁ + 2)).count .up = x₁ + 1 := by
              rw [show k₁ + 2 = (k₁ + 1) + 1 by omega, List.take_add_one, hk1_up,
                Option.toList_some, List.take_add_one, hm1, Option.toList_some,
                List.count_append, List.count_append, hx1_tk]
              have hsu : ([StarMotzkinStep.star] : List StarMotzkinStep).count .up = 0 := by decide
              have huu : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
              omega
            omega
          · have hd := count_take_mono .down w hk_d
            have hu := count_take_mono .up w (show k₂ ≤ k by omega)
            have hc := countP_take_of_nthIndex hid_w
            rw [← List.count_eq_countP] at hc
            omega
      rw [isStarMotzkinList_iff] at hdel_sm ⊢
      dsimp only [mbar, w₁, w₂]
      rw [eraseStars_deleteAtNth_star, deleteAtNth_comm (fun c h ↦ by simp [beq_iff_eq.mp h])]
      exact hdel_sm
    have hmbar_len : mbar.length = n - 4 := by
      have l1 := length_deleteAtNth_of_nthIndex hw₁_st1_nth
      have l2 := length_deleteAtNth_of_nthIndex hiu_w2
      have l3 := length_deleteAtNth_of_nthIndex hid_w
      change mbar.length + 1 = w₁.length at l1
      change w₁.length + 1 = w₂.length at l2
      change w₂.length + 1 = w.length at l3
      omega
    have hmbar_si : starIndices mbar = [k₁ - 1] := by
      have hst_el : w₁[k₂ - 1]'(nthIndex_lt_length hw₁_st1_nth) = .star := by
        simpa using getElem_of_nthIndex hw₁_st1_nth
      have hins : w₁ = insertAt mbar (k₂ - 1) [.star] := by
        simpa [mbar, hst_el] using (insertAt_deleteAtNth hw₁_st1_nth).symm
      have hmbar_st1 : mbar.count .star = 1 := by
        have hc := count_deleteAtNth_of_nthIndex .star hw₁_st1_nth
        change mbar.count .star + _ = w₁.count .star at hc
        have hw1_st2 : w₁.count .star = 2 := by rw [← starIndices_length, hw₁_si]; rfl
        rw [hst_el, hw1_st2] at hc; simp only [beq_self_eq_true, ↓reduceIte] at hc; omega
      obtain ⟨ks, ha⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hmbar_st1])
      have hm_ks : mbar[ks]? = some .star := (mem_starIndices_iff mbar ks).mp (by simp [ha])
      have hk2_m : k₂ - 1 ≤ mbar.length := by
        have hl := length_deleteAtNth_of_nthIndex hw₁_st1_nth
        change mbar.length + 1 = w₁.length at hl
        have := nthIndex_lt_length hw₁_st1_nth; omega
      have hw1_ks : (if ks < k₂ - 1 then ks else ks + 1) ∈ starIndices w₁ := by
        rw [mem_starIndices_iff, hins]
        split_ifs with hlt
        · rw [getElem?_insertAt_lt hk2_m hlt]; exact hm_ks
        · have hg := getElem?_insertAt_add (w := mbar) (ins := [.star]) (idx := k₂ - 1) hk2_m
            (j := ks - (k₂ - 1))
          simp only [List.length_singleton,
            show k₂ - 1 + 1 + (ks - (k₂ - 1)) = ks + 1 by omega,
            show k₂ - 1 + (ks - (k₂ - 1)) = ks by omega] at hg
          exact hg.trans hm_ks
      rw [hw₁_si] at hw1_ks
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1_ks
      have hks_eq : ks = k₁ - 1 := by split_ifs at hw1_ks <;> omega
      rwa [hks_eq] at ha
    set ks := k₁ - 1
    have hks_hd : (starIndices mbar).headD 0 = ks := by rw [hmbar_si]; rfl
    have hmbar_ks_st : mbar[ks]? = some .star :=
      (mem_starIndices_iff mbar ks).mp (by simp [hmbar_si])
    have hmbar_next_up : mbar[ks + 1]? = some .up := by
      dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth, List.getElem?_append_left
        (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]; omega),
        List.getElem?_take_of_lt (by omega)]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.getElem?_append_right
        (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; omega),
        List.length_take_of_le (nthIndex_lt_length hiu_w2).le, List.getElem?_drop,
        show iu_w + 1 + (ks + 1 - iu_w) = k₁ + 1 by omega]
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
        (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
        List.getElem?_take_of_lt (by omega)]
      exact hk1_up
    have hmbar_sp : mbar = mbar.take ks ++ [.star, .up] ++ mbar.drop (ks + 2) := by
      have hsp1 := List.take_append_drop (ks + 2) mbar
      have htk1 : mbar.take (ks + 2) = mbar.take ks ++ [.star, .up] := by
        rw [show ks + 2 = (ks + 1) + 1 by omega, List.take_add_one, hmbar_next_up,
          Option.toList_some, List.take_add_one, hmbar_ks_st, Option.toList_some,
          List.append_assoc]
        rfl
      rw [htk1] at hsp1; exact hsp1.symm
    have hst_A : (mbar.take ks).count .star = 0 := by
      have h0 : nthIndex (· == .star) mbar 0 = some ks := by
        rw [nthIndex_star_eq_starIndices, hmbar_si]; rfl
      rw [List.count_eq_countP]; exact countP_take_of_nthIndex h0
    have hst_tail : (mbar.drop (ks + 2)).count .star = 0 := by
      have hmbar_st1 : mbar.count .star = 1 := by rw [← starIndices_length, hmbar_si]; rfl
      have hc := congrArg (List.count .star) hmbar_sp
      rw [hmbar_st1, List.count_append, List.count_append, hst_A] at hc
      have : ([StarMotzkinStep.star, .up] : List StarMotzkinStep).count .star = 1 := by decide
      omega
    set A := eraseStars (mbar.take ks)
    set tail := eraseStars (mbar.drop (ks + 2))
    obtain ⟨hA_map, hA_len⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hst_A
    obtain ⟨htail_map, htail_len⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hst_tail
    have hA_len_eq : A.length = ks := by
      rw [hA_len, List.length_take_of_le (by omega)]
    have htail_len_eq : tail.length = n - 4 - ks - 2 := by
      rw [htail_len, List.length_drop, hmbar_len]; omega
    have her_mbar : eraseStars mbar = A ++ [.up] ++ tail := by
      conv_lhs => rw [hmbar_sp]
      have her_su : eraseStars [.star, .up] = [.up] := by simp [eraseStars_def]
      rw [eraseStars_append, eraseStars_append, her_su]
    have her_motz : IsMotzkinStepList (A ++ [.up] ++ tail) := by
      rw [← her_mbar]; exact (isStarMotzkinList_iff mbar).mp hmbar_sm
    have hA_d_le_u : A.count .down ≤ A.count .up := by
      have h1 := ((isMotzkinStepList_iff _).mp her_motz).1 A.length (by simp)
      simpa [List.append_assoc, List.take_left] using h1
    have hw_sp_k1 : w.take k₁ =
        w.take iu_w ++ [.up] ++ (w.drop (iu_w + 1)).take (ks - iu_w) := by
      have hel : w[iu_w]'(nthIndex_lt_length hiu_w) = .up := by
        simpa using getElem_of_nthIndex hiu_w
      have htk := congrArg (List.take k₁) (eq_take_getElem_drop_of_nthIndex hiu_w)
      rw [hel, List.append_assoc, List.take_append, List.take_take, min_eq_right (by omega),
        List.length_take_of_le (nthIndex_lt_length hiu_w).le,
        show k₁ - iu_w = 1 + (ks - iu_w) by omega, List.take_append,
        List.take_of_length_le (l := [StarMotzkinStep.up]) (by simp), List.length_singleton,
        Nat.add_sub_cancel_left, ← List.append_assoc] at htk
      exact htk
    have hmbar_tk_ks_sp : mbar.take ks = w.take iu_w ++ (w.drop (iu_w + 1)).take (ks - iu_w) := by
      have hm1_tk : mbar.take ks = w₁.take ks := by
        dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth, List.take_append_of_le_length
          (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]; omega),
          List.take_take, min_eq_left (by omega)]
      have hw2_tk : w₂.take k₁ = w.take k₁ := by
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.take_append_of_le_length
          (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
          List.take_take, min_eq_left (by omega)]
      rw [hm1_tk]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.take_append,
        List.take_take, min_eq_right (by omega),
        List.length_take_of_le (nthIndex_lt_length hiu_w2).le]
      have h1 : w₂.take iu_w = w.take iu_w := by
        rw [← show (w₂.take k₁).take iu_w = w₂.take iu_w by
            rw [List.take_take, min_eq_left (by omega)],
          hw2_tk, List.take_take, min_eq_left (by omega)]
      have h2 : (w₂.drop (iu_w + 1)).take (ks - iu_w) =
          (w.drop (iu_w + 1)).take (ks - iu_w) := by
        have ha : (w₂.take k₁).drop (iu_w + 1) = (w₂.drop (iu_w + 1)).take (k₁ - (iu_w + 1)) := by
          rw [List.drop_take]
        have hb : (w.take k₁).drop (iu_w + 1) = (w.drop (iu_w + 1)).take (k₁ - (iu_w + 1)) := by
          rw [List.drop_take]
        rw [show ks - iu_w = k₁ - (iu_w + 1) by omega, ← ha, hw2_tk, hb]
      rw [h1, h2]
    have hA_u_eq : A.count .up + 1 = y₂ := by
      rw [count_eraseStars_up, hmbar_tk_ks_sp, List.count_append]
      have hc := congrArg (List.count .up) hw_sp_k1
      rw [hx1_tk, List.count_append, List.count_append] at hc
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
      omega
    have hA_d_eq : A.count .down = y₁ := by
      rw [count_eraseStars_down, hmbar_tk_ks_sp, List.count_append]
      have hc := congrArg (List.count .down) hw_sp_k1
      rw [hy1_tk, List.count_append, List.count_append] at hc
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .down = 0 := by decide
      omega
    have htail_neg : tail.count .up < tail.count .down := by
      have hbal := ((isMotzkinStepList_iff _).mp her_motz).2
      simp only [List.count_append] at hbal
      have hu1 : ([Combinatorics.MotzkinStep.up]).count .up = 1 := by decide
      have hd0 : ([Combinatorics.MotzkinStep.up]).count .down = 0 := by decide
      omega
    obtain ⟨B, htail_sp⟩ := split_at_maxMotzkinPrefixLen_of_exists_neg
      ⟨tail.length, le_rfl, by simpa using htail_neg⟩
    set plen := maxMotzkinPrefixLen tail
    set Plist := tail.take plen
    have hP_m : IsMotzkinStepList Plist := isMotzkinStepList_take_maxMotzkinPrefixLen tail
    have hP_len : Plist.length = plen := List.length_take_of_le (maxMotzkinPrefixLen_le tail)
    have htail_sp' : tail = (Plist ++ [Combinatorics.MotzkinStep.down]) ++ B := htail_sp
    have hB_eq : tail.drop (plen + 1) = B := by
      rw [htail_sp',
        show plen + 1 = (Plist ++ [Combinatorics.MotzkinStep.down]).length by simp [hP_len],
        List.drop_left]
    set Mlist := A ++ tail.drop (plen + 1)
    have hM_eq_AB : Mlist = A ++ B := by dsimp only [Mlist]; rw [hB_eq]
    have hM_m : IsMotzkinStepList Mlist := by
      rw [hM_eq_AB]
      have hfull : IsMotzkinStepList (A ++ ([.up] ++ Plist ++ [.down]) ++ B) := by
        have : A ++ [.up] ++ tail = A ++ ([.up] ++ Plist ++ [.down]) ++ B := by
          rw [htail_sp]; simp [Plist, List.append_assoc]
        rwa [← this]
      refine isMotzkinStepList_remove_block hfull ?_
      have hbal_P := ((isMotzkinStepList_iff _).mp hP_m).2
      simp only [List.count_append]
      have hu : ([Combinatorics.MotzkinStep.up]).count .up = 1 := by decide
      have hd : ([Combinatorics.MotzkinStep.down]).count .down = 1 := by decide
      have hu0 : ([Combinatorics.MotzkinStep.down]).count .up = 0 := by decide
      have hd0 : ([Combinatorics.MotzkinStep.up]).count .down = 0 := by decide
      omega
    have hlen_sum : A.length + Plist.length + 1 + B.length = n - 4 - 2 := by
      have hts := congrArg List.length htail_sp'
      change tail.length = _ at hts
      simp only [List.length_append, List.length_singleton] at hts
      omega
    have hM_len : Mlist.length = n - 7 - Plist.length := by
      rw [hM_eq_AB, List.length_append]; omega
    have hP_len_sub : Plist.length = n - 7 - Mlist.length := by
      rw [hM_eq_AB, List.length_append]; omega
    have hM_le : Mlist.length ≤ n - 7 := by omega
    have hks_le_M : ks ≤ Mlist.length := by
      rw [hM_eq_AB, List.length_append, hA_len_eq]; omega
    have hM_take : Mlist.take ks = A := by
      rw [hM_eq_AB, ← hA_len_eq, List.take_left]
    have hM_drop : Mlist.drop ks = B := by
      rw [hM_eq_AB, ← hA_len_eq, List.drop_left]
    have hmbar_rec : insertAt (Mlist.map motzkinStepToStar) ks
        ([.star, .up] ++ Plist.map motzkinStepToStar ++ [.down]) = mbar := by
      rw [insertAt_def, ← List.map_take, ← List.map_drop, hM_take, hM_drop, hA_map]
      conv_rhs => rw [hmbar_sp]
      have htail_m : mbar.drop (ks + 2) = Plist.map motzkinStepToStar ++ [.down] ++
          B.map motzkinStepToStar := by
        change tail.map motzkinStepToStar = mbar.drop (ks + 2) at htail_map
        rw [← htail_map, htail_sp']; simp [List.map_append, List.append_assoc]
      rw [htail_m]; simp [List.append_assoc]
    refine ⟨hn7, ?_⟩
    dsimp only
    rw [hmbar_def, hks_hd]
    refine ⟨hM_le, hks_le_M, hM_m, hP_len_sub, hP_m, ?_⟩
    rw [buildL4Type4Word_def]; dsimp only
    rw [hmbar_rec, hM_take, hA_u_eq, hA_d_eq, hw₁_rec, hx₂_w1, hw₂_rec, hw_rec]
  · left
    have hk2_eq : k₂ = k₁ + 1 := by
      have hmem : k₁ + 1 ∈ starIndices w := (mem_starIndices_iff w (k₁ + 1)).mpr hk1_st
      rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    have hy2_eq_y1 : y₂ = y₁ := by
      rw [← hy2_tk, ← hy1_tk, hk2_eq, List.take_add_one, hm1]; simp
    have hx2_eq_x1 : x₂ = x₁ := by
      rw [← hx2_tk, ← hx1_tk, hk2_eq, List.take_add_one, hm1]; simp
    have hy1_0 : y₁ = 0 := by
      rcases hc3 with ⟨hy0, _⟩ | ⟨hypos, hfol3⟩
      · exact hy0
      · exfalso
        rw [isFollowedBy_iff] at hfol3
        obtain ⟨idx, hnth, hany⟩ := hfol3
        obtain ⟨hlt1, hu_prev⟩ := (hpu_star.2.2.2 _ idx hnth).1 (by rw [hx1_tk]; omega)
        have hcnt_prev := countP_take_of_nthIndex hu_prev
        rw [← List.count_eq_countP] at hcnt_prev
        have hel_prev : w[idx]'(nthIndex_lt_length hu_prev) = .up := by
          simpa using getElem_of_nthIndex hu_prev
        by_cases hsucc : idx + 1 = k₁
        · have hbad := starMotzkin_prefix_down_le_up hw_sm idx
          have htk : (w.take k₁).count .down = (w.take idx).count .down := by
            rw [← hsucc, List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_prev),
              hel_prev, Option.toList_some, List.count_append]
            have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .down = 0 := by decide
            omega
          omega
        · cases hc : w[idx + 1]? with
          | none => simp [hc] at hany
          | some c =>
            simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
            rcases hany with rfl | rfl
            · have hle_u := count_take_mono .up w (show idx + 2 ≤ k₁ by omega)
              rw [show idx + 2 = (idx + 1) + 1 by omega, List.take_add_one, hc, Option.toList_some,
                List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_prev), hel_prev,
                Option.toList_some, List.count_append, List.count_append] at hle_u
              have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
              omega
            · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
              rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    have hx1_0 : x₁ = 0 := by omega
    have hk1_0 : k₁ = 0 := by
      rcases hc3 with ⟨_, hany0⟩ | ⟨hypos, _⟩
      · cases hc : w[0]? with
        | none => simp [hc] at hany0
        | some c =>
          simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany0
          rcases hany0 with rfl | rfl
          · by_cases hk0 : k₁ = 0
            · exact hk0
            · have hle := count_take_mono .up w (show 1 ≤ k₁ by omega)
              rw [List.take_add_one, hc, Option.toList_some, List.take_zero, List.nil_append,
                hx1_tk] at hle
              simp at hle; omega
          · have hmem : 0 ∈ starIndices w := (mem_starIndices_iff w 0).mpr hc
            rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
      · omega
    have hk2_1 : k₂ = 1 := by omega
    rcases hc2 with hfol2 | ⟨hd_zero, hany_last⟩
    · exfalso
      rw [show countBeforeStar .up 1 w + 1 = 1 by omega, isFollowedBy_iff] at hfol2
      obtain ⟨idx, hnth, hany⟩ := hfol2
      have hk2_nth : nthIndex (fun c ↦ c == .down || c == .star) w 1 = some k₂ := by
        simpa [hy2_tk, show y₂ = 0 by omega] using hpd_star.2.1
      have hidx_eq : idx = k₂ := Option.some.inj (hnth.symm.trans hk2_nth)
      subst idx
      cases hc : w[k₂ + 1]? with
      | none => simp [hc] at hany
      | some c =>
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        rcases hany with rfl | rfl
        · have hbad := starMotzkin_prefix_down_le_up hw_sm 3
          rw [show k₂ + 1 = 2 by omega] at hc
          rw [show (3 : ℕ) = 2 + 1 from rfl, List.take_add_one, hc, Option.toList_some,
            show (2 : ℕ) = 1 + 1 from rfl, List.take_add_one, ← hk2_1, hm2, Option.toList_some,
            hk2_1, List.take_add_one, ← hk1_0, hm1, Option.toList_some, hk1_0, List.take_zero]
            at hbad
          simp at hbad
        · have hmem : k₂ + 1 ∈ starIndices w := (mem_starIndices_iff w (k₂ + 1)).mpr hc
          rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
    · have hn3 : n = 3 := by
        cases hc : w[n - 2]? with
        | none => simp [hc] at hany_last
        | some c =>
          simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany_last
          rcases hany_last with rfl | rfl
          · have hmem : .down ∈ w := List.mem_of_getElem? hc
            have := List.count_pos_iff.mpr hmem; omega
          · have hmem : n - 2 ∈ starIndices w := (mem_starIndices_iff w (n - 2)).mpr hc
            rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
      have hw_eq_ss : w = [.star, .star] := by
        have hlen2 : w.length = 2 := by omega
        have htk2 : w.take 2 = [.star, .star] := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, List.take_add_one, ← hk2_1, hm2, Option.toList_some,
            hk2_1, List.take_add_one, ← hk1_0, hm1, Option.toList_some, hk1_0, List.take_zero]
          rfl
        rw [← List.take_of_length_le hlen2.le, htk2]
      exact ⟨hn3, hw_eq_ss⟩

private lemma sigma_l4Type4_eq {n : ℕ}
    {x y : Σ i : { i : ℕ // i ≤ n - 7 },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinListWord (n - 7 - i.1)}
    (hi : x.1.1 = y.1.1) (hj : x.2.1.1 = y.2.1.1) (hM : x.2.2.1.1 = y.2.2.1.1)
    (hP : x.2.2.2.1 = y.2.2.2.1) : x = y := by
  rcases x with ⟨⟨ix, hix⟩, jx, Mx, Px⟩
  rcases y with ⟨⟨iy, hiy⟩, jy, My, Py⟩
  dsimp only at hi hj hM hP; subst hi
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq
    (Prod.ext (Fin.ext hj) (Prod.ext (MotzkinListWord.ext hM) (MotzkinListWord.ext hP))))

/-- Bijection between two-star Dyck paths in $\widehat{\mathcal{D}}_n$ with $x_1(D) = y_2(D)$
and tuples $(i, j, M, P)$ for $n \ge 7$. -/
def dyckFourType4Equiv (n : ℕ) (hn : 7 ≤ n) :
    { D : dyckTwoStarFour n // x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 } ≃
      Σ i : { i : ℕ // i ≤ n - 7 },
        Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinListWord (n - 7 - i.1) where
  toFun D :=
    have hp := (l4Type4_inv_dichotomy D.1 D.2).resolve_left (by rintro ⟨rfl, _⟩; omega)
    let w := (starMotzkinOfDyck D.1.2.one_le_n D.1.1).1
    let mbar := invL4Type4Mbar w
    let ks := (starIndices mbar).headD 0
    let tail := eraseStars (mbar.drop (ks + 2))
    let plen := maxMotzkinPrefixLen tail
    let Plist := tail.take plen
    let Mlist := eraseStars (mbar.take ks) ++ tail.drop (plen + 1)
    ⟨⟨Mlist.length, hp.2.1⟩, ⟨ks, Nat.lt_succ_of_le hp.2.2.1⟩,
      ⟨Mlist, rfl, hp.2.2.2.1⟩, ⟨Plist, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩⟩
  invFun x :=
    let hs := buildL4Type4Word_spec hn x.1.2 x.2.1 x.2.2.1 x.2.2.2
    let hn1 : 1 ≤ n := by omega
    let w := buildL4Type4Word x.2.1.1 x.2.2.1.1 x.2.2.2.1
    let Mword : StarMotzkinWord (n - 1) := ⟨w, hs.1, hs.2.1⟩
    let D : DyckPathN n := dyckOfStarMotzkin hn1 Mword
    have hsym : (starMotzkinOfDyck hn1 D).1 = w :=
      congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin hn1 Mword)
    have h2s : IsDyckTwoStarFour n D :=
      (isDyckTwoStarFour_dyckOfStarMotzkin_iff hn1 Mword hs.2.2.1).mpr hs.2.2.2.1
    ⟨⟨D, h2s⟩, by rw [x1Stat_eq_xStat, xStat_def, y2Stat_def, hsym]; exact hs.2.2.2.2.1⟩
  left_inv D := by
    let hn1 := D.1.2.one_le_n
    apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck n hn1).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext; dsimp only
    rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]; dsimp only
    exact ((l4Type4_inv_dichotomy D.1 D.2).resolve_left (by rintro ⟨rfl, _⟩; omega)).2.2.2.2.2.2
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩, j, M, P⟩
    have hs := (buildL4Type4Word_spec hn hi j M P).2.2.2.2.2
    refine sigma_l4Type4_eq ?_ ?_ ?_ ?_
    · dsimp only
      rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]
      dsimp only at hs ⊢; rw [hs.2.2, M.2.1]
    · dsimp only
      rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]
      dsimp only at hs ⊢; exact hs.1
    · dsimp only
      rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]
      dsimp only at hs ⊢; exact hs.2.2
    · dsimp only
      rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]
      dsimp only at hs ⊢; exact hs.2.1

/-- For $n \ge 7$, the number of Dyck paths $D \in \widehat{\mathcal{D}}_n$ with $x_1(D) = y_2(D)$
equals $\sum_{i=0}^{n-7} (i + 1) M_i M_{n - 7 - i}$. -/
theorem l4Type4 {n : ℕ} (hn : 7 ≤ n) :
    Fintype.card { D : dyckTwoStarFour n // x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 } =
      ∑ i ∈ Finset.Icc 0 (n - 7), (i + 1) * Nat.motzkin i * Nat.motzkin (n - 7 - i) := by
  let _inst : Fintype { i : ℕ // i ≤ n - 7 } :=
    Fintype.ofEquiv (Fin (n - 7 + 1))
      ⟨fun k ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2⟩,
       fun k ↦ ⟨k.1, Nat.lt_succ_of_le k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (dyckFourType4Equiv n hn), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fin, card_motzkinListWord, mul_assoc]
  refine Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- For $n = 3$, there is a unique Dyck path $D \in \widehat{\mathcal{D}}_3$ with $x_1(D) = y_2(D)$,
corresponding to $M^*_D = * *$ ($D = u d u d u d$). -/
theorem l4Type4_three :
    Fintype.card { D : dyckTwoStarFour 3 // x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 } =
      1 := by
  let w0 : List StarMotzkinStep := [.star, .star]
  have hw0_sm : IsStarMotzkinList w0 := by
    rw [isStarMotzkinList_iff]
    have : eraseStars w0 = [] := by simp [w0, eraseStars_def]
    rw [this]; exact isMotzkinStepList_nil
  let M0 : StarMotzkinWord 2 := ⟨w0, rfl, hw0_sm⟩
  let D0 : DyckPathN 3 := dyckOfStarMotzkin (by decide) M0
  have hsym0 : (starMotzkinOfDyck (by decide) D0).1 = w0 :=
    congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (n := 3) (by decide) M0)
  have hsi0 : starIndices w0 = [0, 1] := by simp [w0, starIndices_cons, starIndices_nil]
  have hx1_0 : countBeforeStar .up 0 w0 = 0 := by
    rw [countBeforeStar_of_getElem? (k := 0) (by simp [hsi0])]; rfl
  have hy1_0 : countBeforeStar .down 0 w0 = 0 := by
    rw [countBeforeStar_of_getElem? (k := 0) (by simp [hsi0])]; rfl
  have hx2_0 : countBeforeStar .up 1 w0 = 0 := by
    rw [countBeforeStar_of_getElem? (k := 1) (by simp [hsi0])]; rfl
  have hy2_0 : countBeforeStar .down 1 w0 = 0 := by
    rw [countBeforeStar_of_getElem? (k := 1) (by simp [hsi0])]; rfl
  have hcrit0 : IsTwoStarFourCriteria 3 w0 := by
    rw [isTwoStarFourCriteria_iff, hx1_0, hy1_0, hx2_0, hy2_0]
    refine ⟨?_, Or.inr ⟨rfl, by simp [w0]⟩, Or.inl ⟨rfl, by simp [w0]⟩, ?_⟩
    · rw [isFollowedBy_iff]
      exact ⟨0, (nthIndex_eq_some_iff _ w0 0 0).mpr ⟨by decide, by decide, by decide⟩, by decide⟩
    · rw [isFollowedBy_iff]
      exact ⟨0, (nthIndex_eq_some_iff _ w0 0 0).mpr ⟨by decide, by decide, by decide⟩, by decide⟩
  have h2s0 : IsDyckTwoStarFour 3 D0 :=
    (isDyckTwoStarFour_dyckOfStarMotzkin_iff (n := 3) (by decide) M0
      (by change w0.count .star = 2; decide)).mpr hcrit0
  let elem : { D : dyckTwoStarFour 3 // x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 } :=
    ⟨⟨D0, h2s0⟩, by rw [x1Stat_eq_xStat, xStat_def, y2Stat_def, hsym0, hx1_0, hy2_0]⟩
  refine Fintype.card_eq_one_iff.mpr ⟨elem, fun D ↦ ?_⟩
  rcases l4Type4_inv_dichotomy D.1 D.2 with ⟨_, hw_eq⟩ | ⟨hn7, _⟩
  · apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck 3 (by decide)).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext; dsimp only [elem]
    exact hw_eq.trans hsym0.symm
  · omega

/-- For $n < 7$ with $n \ne 3$, there are no Dyck paths $D \in \widehat{\mathcal{D}}_n$ with
$x_1(D) = y_2(D)$. -/
theorem l4Type4_other_small {n : ℕ} (hn : n < 7) (hne : n ≠ 3) :
    Fintype.card { D : dyckTwoStarFour n // x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 } =
      0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by
    rcases l4Type4_inv_dichotomy D.1 D.2 with ⟨hn3, _⟩ | ⟨hn7, _⟩ <;> omega⟩

/-- Verification of the semilength-11 Type 4 worked example with $M = u d \in \mathcal{M}_2$,
$P = h h \in \mathcal{M}_2$, and $j = 0$ (1-indexed $j = 1$), yielding
$M^* = u * u h h d * u d d$ with $L(D) = 4$ and $x_1(D) = y_2(D) = 1$. -/
theorem example_L4Type4_n11 :
    ∃ (M P : MotzkinListWord 2) (D : DyckPathN 11),
      M.1 = [.up, .down] ∧
      P.1 = [.level, .level] ∧
      buildL4Type4Word 0 M.1 P.1 =
        [.up, .star, .up, .level, .level, .down, .star, .up, .down, .down] ∧
      D = ((dyckFourType4Equiv 11 (by decide)).symm ⟨⟨2, by decide⟩, 0, M, P⟩).1.1 ∧
      IsDyckTwoStarFour 11 D ∧
      lStat D.1 = 4 ∧
      x1Stat (by decide) D = 1 ∧
      y2Stat (by decide) D = 1 := by
  let M : MotzkinListWord 2 := ⟨[.up, .down], rfl, by decide⟩
  let P : MotzkinListWord 2 := ⟨[.level, .level], rfl, by decide⟩
  let Dsub := (dyckFourType4Equiv 11 (by decide)).symm ⟨⟨2, by decide⟩, 0, M, P⟩
  have hw : buildL4Type4Word 0 M.1 P.1 =
      [.up, .star, .up, .level, .level, .down, .star, .up, .down, .down] := by
    simp [M, P, buildL4Type4Word_def, insertBeforeNth_def, insertAfterNth_def, insertAt_def,
      nthIndex_cons, countBeforeStar_def, starIndices_cons, starIndices_nil]
  have hy2 : y2Stat (by decide) Dsub.1.1 = 1 := by
    have hsym : (starMotzkinOfDyck (by decide) Dsub.1.1).1 = buildL4Type4Word 0 M.1 P.1 := by
      dsimp only [Dsub, dyckFourType4Equiv]
      exact congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by decide) _)
    rw [y2Stat_def, hsym, hw, countBeforeStar_def]
    simp [starIndices_cons, starIndices_nil]
  have hx1 : x1Stat (by decide) Dsub.1.1 = 1 := by
    have h := Dsub.2; omega
  exact ⟨M, P, Dsub.1.1, rfl, rfl, hw, rfl, Dsub.1.2, Dsub.1.2.lStat_eq, hx1, hy2⟩

end Papers.arxiv_2205_09686
