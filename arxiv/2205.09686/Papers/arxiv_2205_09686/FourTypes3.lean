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
# Two-Star Dyck Paths with $L(D) = 4$: Type 3 Enumeration

Bijective enumeration of the third subfamily of two-star Dyck paths in $\widehat{\mathcal{D}}_n$:
paths satisfying $x_1(D) = y_2(D) + 1 \ge 2$.

## Main declarations

- `buildL4Type3Word`, `buildL4Type3Word_def`: forward modified Motzkin word construction from
  $(j, M, P)$.
- `dyckFourType3Equiv`, `l4Type3`, `l4Type3_lt_seven`: bijection and cardinality
  $\sum_{i=0}^{n-7} (i + 1) M_i M_{n - 7 - i}$ for $n \ge 7$ (and $0$ for $n < 7$).
- `example_L4Type3_n11`: verification of the semilength-11 worked example.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:804–842` (`Lemma \ref{L4Type3}`, Example 5.7): `dyckFourType3Equiv`, `l4Type3`,
  `l4Type3_lt_seven`, `example_L4Type3_n11`.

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

/-- Forward modified Motzkin word construction for two-star paths with
$x_1(D) = y_2(D) + 1 \ge 2$. -/
def buildL4Type3Word (j : ℕ) (m p : List Combinatorics.MotzkinStep) : List StarMotzkinStep :=
  let mbar := insertAt (m.map motzkinStepToStar) j
    ([.up, .star] ++ p.map motzkinStepToStar ++ [.down])
  let xb₁ := (m.take j).count .up + 1
  let yb₁ := (m.take j).count .down
  let w₁ := insertBeforeNth (· == .down) mbar xb₁ [.star]
  let xb₂ := countBeforeStar .up 1 w₁
  let w₂ := insertAfterNth (· == .up) w₁ yb₁ [.up]
  insertBeforeNth (· == .down) w₂ xb₂ [.down]

theorem buildL4Type3Word_def (j : ℕ) (m p : List Combinatorics.MotzkinStep) :
    buildL4Type3Word j m p =
      let mbar := insertAt (m.map motzkinStepToStar) j
        ([.up, .star] ++ p.map motzkinStepToStar ++ [.down])
      let xb₁ := (m.take j).count .up + 1
      let yb₁ := (m.take j).count .down
      let w₁ := insertBeforeNth (· == .down) mbar xb₁ [.star]
      let xb₂ := countBeforeStar .up 1 w₁
      let w₂ := insertAfterNth (· == .up) w₁ yb₁ [.up]
      insertBeforeNth (· == .down) w₂ xb₂ [.down] := by
  unfold buildL4Type3Word; rfl

private def invL4Type3Mbar (w : List StarMotzkinStep) : List StarMotzkinStep :=
  let y₁ := countBeforeStar .down 0 w
  let x₂ := countBeforeStar .up 1 w
  let w₂ := deleteAtNth (· == .down) w (x₂ - 1)
  let w₁ := deleteAtNth (· == .up) w₂ y₁
  deleteAtNth (· == .star) w₁ 1

private lemma buildL4Type3Word_spec {n i : ℕ} (hn : 7 ≤ n) (hi : i ≤ n - 7)
    (j : Fin (i + 1)) (M : MotzkinListWord i) (P : MotzkinListWord (n - 7 - i)) :
    let w := buildL4Type3Word j.1 M.1 P.1
    w.length = n - 1 ∧ IsStarMotzkinList w ∧ w.count .star = 2 ∧
      IsTwoStarFourCriteria n w ∧
      countBeforeStar .up 0 w = countBeforeStar .down 1 w + 1 ∧
      2 ≤ countBeforeStar .up 0 w ∧
      let mbar := invL4Type3Mbar w
      let ks := (starIndices mbar).headD 0
      let tail := eraseStars (mbar.drop (ks + 1))
      let plen := maxMotzkinPrefixLen tail
      ks - 1 = j.1 ∧
        tail.take plen = P.1 ∧
        eraseStars (mbar.take (ks - 1)) ++ tail.drop (plen + 1) = M.1 := by
  have hj_le : j.1 ≤ M.1.length := by rw [M.2.1]; omega
  let m_no_st := insertAt M.1 j.1 ([.up] ++ P.1 ++ [.down])
  have hmbar_eq : insertAt (M.1.map motzkinStepToStar) j.1
      ([.up, .star] ++ P.1.map motzkinStepToStar ++ [.down]) =
      insertAt (m_no_st.map motzkinStepToStar) (j.1 + 1) [.star] := by
    have hmap : m_no_st.map motzkinStepToStar =
        (M.1.take j.1).map motzkinStepToStar ++ [.up] ++
          (P.1.map motzkinStepToStar ++ [.down] ++ (M.1.drop j.1).map motzkinStepToStar) := by
      simp [m_no_st, insertAt_def, List.map_append, List.map_take, List.map_drop, List.append_assoc]
    have hlen1 : ((M.1.take j.1).map motzkinStepToStar ++ [StarMotzkinStep.up]).length =
        j.1 + 1 := by
      simp [hj_le]
    have htk : (m_no_st.map motzkinStepToStar).take (j.1 + 1) =
        (M.1.take j.1).map motzkinStepToStar ++ [.up] := by
      rw [hmap, ← hlen1, List.take_left]
    have hdr : (m_no_st.map motzkinStepToStar).drop (j.1 + 1) =
        P.1.map motzkinStepToStar ++ [.down] ++ (M.1.drop j.1).map motzkinStepToStar := by
      rw [hmap, ← hlen1, List.drop_left]
    simp [insertAt_def, htk, hdr, List.map_take, List.map_drop, List.append_assoc]
  let mbar := insertAt (M.1.map motzkinStepToStar) j.1
    ([.up, .star] ++ P.1.map motzkinStepToStar ++ [.down])
  have hmbar_len : mbar.length = n - 4 := by
    simp [mbar, M.2.1, P.2.1]; omega
  have hmbar_sm : IsStarMotzkinList mbar := by
    have hblk : IsStarMotzkinList ([.up, .star] ++ P.1.map motzkinStepToStar ++ [.down]) := by
      have hp_sm : IsStarMotzkinList ([] ++ ([.star] ++ P.1.map motzkinStepToStar) ++ []) := by
        simpa using isStarMotzkinList_append isStarMotzkinList_singleton_star
          ((isStarMotzkinList_map_motzkinStepToStar P.1).mpr P.2.2)
      simpa [List.append_assoc] using isStarMotzkinList_insert_up_down hp_sm
    exact isStarMotzkinList_insertAt_of_isStarMotzkinList
      ((isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2) hblk j.1
  have hmbar_si : starIndices mbar = [j.1 + 1] := by
    dsimp only [mbar]; rw [hmbar_eq]
    exact starIndices_insertAt_single_star (count_star_map_motzkin m_no_st)
      (by simp [m_no_st, M.2.1]; omega)
  set xb₁ := (M.1.take j.1).count .up + 1
  set yb₁ := (M.1.take j.1).count .down
  have hyb₁_lt : yb₁ < xb₁ := by
    have hM_sm : IsStarMotzkinList (M.1.map motzkinStepToStar) :=
      (isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2
    have hle := starMotzkin_prefix_down_le_up hM_sm j.1
    rw [← List.map_take] at hle
    have hu : ((M.1.take j.1).map motzkinStepToStar).count .up = (M.1.take j.1).count .up := by
      rw [← count_eraseStars_up, eraseStars_map_motzkinStepToStar]
    have hd : ((M.1.take j.1).map motzkinStepToStar).count .down = (M.1.take j.1).count .down := by
      rw [← count_eraseStars_down, eraseStars_map_motzkinStepToStar]
    omega
  have hmbar_tk_u : (mbar.take (j.1 + 1)).count .up = xb₁ := by
    have htk : mbar.take (j.1 + 1) = (M.1.take j.1).map motzkinStepToStar ++ [.up] := by
      dsimp only [mbar]; rw [hmbar_eq, take_insertAt_le (by simp [m_no_st, M.2.1]; omega) le_rfl]
      have hmap : m_no_st.map motzkinStepToStar =
          ((M.1.take j.1).map motzkinStepToStar ++ [.up]) ++
            (P.1.map motzkinStepToStar ++ [.down] ++ (M.1.drop j.1).map motzkinStepToStar) := by
        simp [m_no_st, insertAt_def, List.map_append, List.map_take, List.map_drop,
          List.append_assoc]
      rw [hmap, show j.1 + 1 =
        ((M.1.take j.1).map motzkinStepToStar ++ [StarMotzkinStep.up]).length
        by simp [hj_le], List.take_left]
    rw [htk, List.count_append, ← count_eraseStars_up, eraseStars_map_motzkinStepToStar]
    simp [xb₁]
  have hmbar_tk_d : (mbar.take (j.1 + 2)).count .down = yb₁ := by
    have htk : mbar.take (j.1 + 2) = (M.1.take j.1).map motzkinStepToStar ++ [.up, .star] := by
      dsimp only [mbar]
      rw [insertAt_def, ← List.map_take, List.append_assoc, List.take_append,
        List.take_of_length_le (by rw [List.length_map, List.length_take_of_le hj_le]; omega),
        List.length_map, List.length_take_of_le hj_le,
        show j.1 + 2 - j.1 = 2 by omega]
      simp [List.take_append]
    rw [htk, List.count_append, ← count_eraseStars_down, eraseStars_map_motzkinStepToStar]
    simp [yb₁]
  have hxb₁_le_d : xb₁ ≤ mbar.count .down := by
    rw [← starMotzkin_count_up_eq_down hmbar_sm, ← hmbar_tk_u]
    have := congrArg (List.count .up) (List.take_append_drop (j.1 + 1) mbar)
    rw [List.count_append] at this; omega
  set pd₁ := posBeforeNth (· == .down) mbar xb₁
  have hpd₁_le : pd₁ ≤ mbar.length := posBeforeNth_le_length _ mbar xb₁
  have hj2_pd₁ : j.1 + 2 ≤ pd₁ :=
    le_posBeforeNth (by omega) (by rw [← List.count_eq_countP, hmbar_tk_d]; omega)
  let w₁ := insertBeforeNth (· == .down) mbar xb₁ [.star]
  have hw₁_eq : w₁ = insertAt mbar pd₁ [.star] := insertBeforeNth_eq_insertAt _ mbar xb₁ [.star]
  have hw₁_len : w₁.length = n - 3 := by rw [hw₁_eq, length_insertAt, hmbar_len]; simp; omega
  have hw₁_sm : IsStarMotzkinList w₁ := by
    rw [hw₁_eq]; exact isStarMotzkinList_insertAt_star hmbar_sm pd₁
  have hw₁_si : starIndices w₁ = [j.1 + 1, pd₁] := by
    dsimp only [mbar] at hw₁_eq; rw [hw₁_eq, hmbar_eq]
    exact starIndices_insertAt_insertAt_star (count_star_map_motzkin m_no_st)
      (by omega) (by simp [m_no_st, M.2.1, P.2.1]; omega)
  set xb₂ := countBeforeStar .up 1 w₁
  have hxb₂_eq : xb₂ = (w₁.take pd₁).count .up := countBeforeStar_of_getElem? (by simp [hw₁_si])
  have hw₁_tk_d : (w₁.take pd₁).count .down = xb₁ := by
    rw [hw₁_eq, take_insertAt_le hpd₁_le le_rfl, List.count_eq_countP]
    exact countP_take_posBeforeNth (by rwa [← List.count_eq_countP])
  have hxb₁_le_xb₂ : xb₁ ≤ xb₂ := by
    rw [← hw₁_tk_d, hxb₂_eq]; exact starMotzkin_prefix_down_le_up hw₁_sm pd₁
  have hxb₂_le_d : xb₂ ≤ w₁.count .down := by
    rw [← starMotzkin_count_up_eq_down hw₁_sm, hxb₂_eq]
    have := congrArg (List.count .up) (List.take_append_drop pd₁ w₁)
    rw [List.count_append] at this; omega
  set pu₁ := posAfterNth (· == .up) w₁ yb₁
  have hw₁_j_u : (w₁.take j.1).count .up = xb₁ - 1 := by
    rw [hw₁_eq, take_insertAt_le hpd₁_le (by omega)]
    have htk : mbar.take j.1 = (M.1.take j.1).map motzkinStepToStar := by
      dsimp only [mbar]; rw [insertAt_def, ← List.map_take, List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_map, List.length_take_of_le hj_le]),
        List.take_of_length_le (by simp)]
    rw [htk, ← count_eraseStars_up, eraseStars_map_motzkinStepToStar]; omega
  have hpu₁_le_j : pu₁ ≤ j.1 :=
    posAfterNth_le (by rw [← List.count_eq_countP, hw₁_j_u]; omega)
  let w₂ := insertAfterNth (· == .up) w₁ yb₁ [.up]
  have hw₂_eq : w₂ = insertAt w₁ pu₁ [.up] := insertAfterNth_eq_insertAt _ w₁ yb₁ [.up]
  have hw₂_si : starIndices w₂ = [j.1 + 2, pd₁ + 1] := by
    rw [hw₂_eq, starIndices_insertAt_ne_star (by decide) (by omega), hw₁_si]
    simp [show ¬j.1 + 1 < pu₁ by omega, show ¬pd₁ < pu₁ by omega]
  set pd₂ := posBeforeNth (· == .down) w₂ xb₂
  have hw₂_len : w₂.length = n - 2 := by
    rw [hw₂_eq, length_insertAt, hw₁_len]; simp; omega
  have hpd₂_le : pd₂ ≤ w₂.length := posBeforeNth_le_length _ w₂ xb₂
  have hw₂_tk_pd₁ : (w₂.take (pd₁ + 2)).count .down = xb₁ := by
    rw [hw₂_eq, count_take_insertAt_singleton (by omega) (by omega),
      show pd₁ + 2 - 1 = pd₁ + 1 by omega,
      hw₁_eq, count_take_insertAt_singleton hpd₁_le (by omega), Nat.add_sub_cancel]
    have hcnt : (mbar.take pd₁).count .down = xb₁ := by
      rw [List.count_eq_countP]; exact countP_take_posBeforeNth (by rwa [← List.count_eq_countP])
    rw [hcnt]; simp
  have hpd₁_lt_pd₂ : pd₁ + 2 ≤ pd₂ :=
    le_posBeforeNth (by omega) (by rw [← List.count_eq_countP, hw₂_tk_pd₁]; exact hxb₁_le_xb₂)
  let w := insertBeforeNth (· == .down) w₂ xb₂ [.down]
  have hw_eq : w = insertAt w₂ pd₂ [.down] := insertBeforeNth_eq_insertAt _ w₂ xb₂ [.down]
  have hw_def : buildL4Type3Word j.1 M.1 P.1 = w := rfl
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
      (by omega) (by rw [hw₁_tk_d]; exact hxb₁_le_xb₂)
  have hsi : starIndices w = [j.1 + 2, pd₁ + 1] := by
    rw [hw_eq, starIndices_insertAt_ne_star (by decide) hpd₂_le, hw₂_si]
    simp [show j.1 + 2 < pd₂ by omega, show pd₁ + 1 < pd₂ by omega]
  have hw_st : w.count .star = 2 := by rw [← starIndices_length, hsi]; rfl
  have hx1 : countBeforeStar .up 0 w = xb₁ + 1 := by
    rw [countBeforeStar_of_getElem? (k := j.1 + 2) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega),
      show j.1 + 2 - 1 = j.1 + 1 by omega,
      hw₁_eq, take_insertAt_le hpd₁_le (by omega), hmbar_tk_u]
    simp
  have hy1 : countBeforeStar .down 0 w = yb₁ := by
    rw [countBeforeStar_of_getElem? (k := j.1 + 2) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega),
      show j.1 + 2 - 1 = j.1 + 1 by omega,
      hw₁_eq, take_insertAt_le hpd₁_le (by omega)]
    have htk : (mbar.take (j.1 + 1)).count .down = yb₁ := by
      have hle1 := count_take_mono .down mbar (show j.1 + 1 ≤ j.1 + 2 by omega)
      have hge1 : (M.1.take j.1).count .down ≤ (mbar.take (j.1 + 1)).count .down := by
        have htk0 : mbar.take j.1 = (M.1.take j.1).map motzkinStepToStar := by
          dsimp only [mbar]; rw [insertAt_def, ← List.map_take, List.append_assoc,
            List.take_append_of_le_length (by rw [List.length_map, List.length_take_of_le hj_le]),
            List.take_of_length_le (by simp)]
        have := count_take_mono .down mbar (Nat.le_succ j.1)
        rw [htk0, ← count_eraseStars_down, eraseStars_map_motzkinStepToStar] at this; exact this
      omega
    rw [htk]; simp
  have hx2 : countBeforeStar .up 1 w = xb₂ + 1 := by
    rw [countBeforeStar_of_getElem? (k := pd₁ + 1) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel, ← hxb₂_eq]
    simp
  have hy2 : countBeforeStar .down 1 w = xb₁ := by
    rw [countBeforeStar_of_getElem? (k := pd₁ + 1) (by simp [hsi]),
      hw_eq, take_insertAt_le hpd₂_le (by omega),
      hw₂_eq, count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel, hw₁_tk_d]
    simp
  have hcrit : IsTwoStarFourCriteria n w := by
    rw [isTwoStarFourCriteria_iff, hx1, hy1, hx2, hy2]
    have hpd_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .down) (by decide)
    have hpu_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .up) (by decide)
    have hc2_d : (w.take (pd₁ + 1)).count .down = xb₁ := by
      rw [← countBeforeStar_of_getElem? (idx := 1) (k := pd₁ + 1) (by simp [hsi]), hy2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isFollowedBy_iff]
      refine ⟨pd₁ + 1, by simpa [hc2_d] using hpd_star.2.1, ?_⟩
      have hg : w[pd₁ + 2]? = some .down := by
        rw [hw_eq]
        rcases eq_or_lt_of_le hpd₁_lt_pd₂ with hpeq | hplt
        · rw [hpeq]; exact getElem?_insertAt_singleton_eq hpd₂_le
        · rw [getElem?_insertAt_lt hpd₂_le hplt, hw₂_eq]
          have hg2 := getElem?_insertAt_add (w := w₁) (ins := [.up]) (idx := pu₁) (by omega)
            (j := pd₁ + 1 - pu₁)
          simp only [List.length_singleton, show pu₁ + 1 + (pd₁ + 1 - pu₁) = pd₁ + 2 by omega,
            show pu₁ + (pd₁ + 1 - pu₁) = pd₁ + 1 by omega] at hg2
          rw [hg2, hw₁_eq]
          have hg1 := getElem?_insertAt_add (w := mbar) (ins := [.star]) hpd₁_le (j := 0)
          simp only [List.length_singleton, add_zero] at hg1
          rw [hg1]
          have hpd1_lt : pd₁ < mbar.length := by omega
          have hpd1_def : pd₁ = posBeforeNth (· == .down) mbar xb₁ := rfl
          rw [posBeforeNth_def] at hpd1_def
          cases h : nthIndex (· == .down) mbar xb₁ with
          | none => rw [h] at hpd1_def; dsimp only at hpd1_def; omega
          | some idx =>
            rw [h] at hpd1_def; dsimp only at hpd1_def; subst hpd1_def
            rw [List.getElem?_eq_getElem (nthIndex_lt_length h)]
            simpa using congrArg some (beq_iff_eq.mp (getElem_of_nthIndex h))
      simp [hg]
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
        simp [show ¬pd₂ ≤ j.1 + 2 by omega, show ¬pd₂ ≤ pd₁ + 1 by omega]
      have hpd_nth : nthIndex (fun c ↦ c == .down || c == .star) w (xb₂ + 2) = some pd₂ := by
        simpa [hst_cnt] using hpd_star.2.2.1 xb₂ pd₂ hdn_nth
      rcases hp_w.2.2.2 with hany | ⟨hxb2_all, hlast⟩
      · left; rw [isFollowedBy_iff]
        refine ⟨pd₂, hpd_nth, ?_⟩
        rw [hp_w.2.2.1]; cases hc : w₂[pd₂]? with
        | none => simp [hc] at hany
        | some c =>
          simp only [hc, Option.any_some, beq_iff_eq] at hany; subst hany; simp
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
          simp [show pu₁ - 1 ≤ j.1 + 2 by omega]
        refine ⟨pu₁ - 1, by simpa [hst0] using hpu_star.2.2.1 (yb₁ - 1) (pu₁ - 1) hu_nth, ?_⟩
        rw [show pu₁ - 1 + 1 = pu₁ by omega, hw_cur]; rfl
    · rw [isFollowedBy_iff]
      have hw_j1_up : w[j.1 + 1]? = some .up := by
        rw [hw_eq, getElem?_insertAt_lt hpd₂_le (by omega), hw₂_eq]
        have hg := getElem?_insertAt_add (w := w₁) (ins := [.up]) (idx := pu₁) (by omega)
          (j := j.1 - pu₁)
        simp only [List.length_singleton, show pu₁ + 1 + (j.1 - pu₁) = j.1 + 1 by omega,
          show pu₁ + (j.1 - pu₁) = j.1 by omega] at hg
        rw [hg, hw₁_eq, getElem?_insertAt_lt hpd₁_le (by omega)]
        dsimp only [mbar]
        rw [insertAt_def, ← List.map_take, List.append_assoc, List.getElem?_append_right
          (by rw [List.length_map, List.length_take_of_le hj_le]),
          List.length_map, List.length_take_of_le hj_le, Nat.sub_self]
        simp
      have hw_j2_st : w[j.1 + 2]? = some .star :=
        (mem_starIndices_iff w (j.1 + 2)).mp (by simp [hsi])
      have htk_j1 : (w.take (j.1 + 1)).count .up = xb₁ := by
        have h1 : (w.take (j.1 + 2)).count .up = xb₁ + 1 := by
          rw [← countBeforeStar_of_getElem? (idx := 0) (k := j.1 + 2) (by simp [hsi]), hx1]
        rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, List.take_add_one, hw_j1_up, Option.toList_some,
          List.count_append] at h1
        have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
        omega
      have hlt_j1 : j.1 + 1 < w.length := by omega
      have hu_nth : nthIndex (· == .up) w xb₁ = some (j.1 + 1) :=
        (nthIndex_eq_some_iff _ w xb₁ (j.1 + 1)).mpr
          ⟨hlt_j1, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hlt_j1).symm.trans hw_j1_up)]; rfl,
            by rwa [← List.count_eq_countP]⟩
      have hst0 : (w.take (j.1 + 1)).count .star = 0 := by
        rw [count_star_take_of_two_stars hw_st hsi (j.1 + 1)]; simp
      exact ⟨j.1 + 1, by simpa [hst0] using hpu_star.2.2.1 xb₁ (j.1 + 1) hu_nth, by simp [hw_j2_st]⟩
  refine ⟨hw_len, hw_sm, hw_st, hcrit, by omega, by omega, ?_⟩
  have hinv_mbar : invL4Type3Mbar w = mbar := by
    unfold invL4Type3Mbar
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
          have := count_take_mono .star mbar hj2_pd₁
          have hm1 : mbar[j.1 + 1]? = some .star :=
            (mem_starIndices_iff mbar (j.1 + 1)).mp (by simp [hmbar_si])
          have htk := List.take_add_one (i := j.1 + 1) (l := mbar)
          have hc := congrArg (List.count .star) htk
          rw [show j.1 + 1 + 1 = j.1 + 2 by omega, hm1, Option.toList_some,
            List.count_append] at hc
          have : ([StarMotzkinStep.star] : List StarMotzkinStep).count .star = 1 := by decide
          omega
        have hle : (mbar.take pd₁).count .star ≤ 1 := by
          have := congrArg (List.count .star) (List.take_append_drop pd₁ mbar)
          rw [List.count_append, hmbar_st1] at this; omega
        omega)
    rw [hdel_d, hdel_u, hdel_st]
  dsimp only
  rw [hinv_mbar, hmbar_si]; simp only [List.headD_cons]
  have hks_sub : j.1 + 1 - 1 = j.1 := by omega
  rw [hks_sub]
  have htk_m : eraseStars (mbar.take j.1) = M.1.take j.1 := by
    have htk0 : mbar.take j.1 = (M.1.take j.1).map motzkinStepToStar := by
      dsimp only [mbar]; rw [insertAt_def, ← List.map_take, List.append_assoc,
        List.take_append_of_le_length (by rw [List.length_map, List.length_take_of_le hj_le]),
        List.take_of_length_le (by simp)]
    rw [htk0, eraseStars_map_motzkinStepToStar]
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
  have hdr_p : (P.1 ++ [Combinatorics.MotzkinStep.down] ++ M.1.drop j.1).drop (P.1.length + 1) =
      M.1.drop j.1 := by
    simp [List.drop_append]
  rw [htk_p, hdr_p, List.take_append_drop]
  exact ⟨rfl, rfl, rfl⟩

private lemma l4Type3_inv_props {n : ℕ} (D : dyckTwoStarFour n)
    (hx1_eq : x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 + 1)
    (hx1_ge2 : 2 ≤ x1Stat D.2.one_le_n D.1) :
    let hn1 := D.2.one_le_n
    let w := (starMotzkinOfDyck hn1 D.1).1
    let mbar := invL4Type3Mbar w
    let ks := (starIndices mbar).headD 0
    let tail := eraseStars (mbar.drop (ks + 1))
    let plen := maxMotzkinPrefixLen tail
    let Plist := tail.take plen
    let Mlist := eraseStars (mbar.take (ks - 1)) ++ tail.drop (plen + 1)
    7 ≤ n ∧ Mlist.length ≤ n - 7 ∧ ks - 1 ≤ Mlist.length ∧
      IsMotzkinStepList Mlist ∧ Plist.length = n - 7 - Mlist.length ∧
      IsMotzkinStepList Plist ∧
      buildL4Type3Word (ks - 1) Mlist Plist = w := by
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
  have hx1_w : x₁ = y₂ + 1 := by rwa [x1Stat_eq_xStat, xStat_def, y2Stat_def] at hx1_eq
  have hx1_2 : 2 ≤ x₁ := by rwa [x1Stat_eq_xStat, xStat_def] at hx1_ge2
  have hy1_lt_x1 : y₁ < x₁ := twoStarFour_y1_lt_x1_of_ne hw_sm hstar hcrit (by omega)
  have hy2_lt_x2 : y₂ < x₂ := twoStarFour_y2_lt_x2_of_ne hw_sm hstar hcrit (by omega)
  have hx1_tk : (w.take k₁).count .up = x₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (by simp [hsi])).symm
  have hy1_tk : (w.take k₁).count .down = y₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (by simp [hsi])).symm
  have hx2_tk : (w.take k₂).count .up = x₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (by simp [hsi])).symm
  have hy2_tk : (w.take k₂).count .down = y₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (by simp [hsi])).symm
  have hy1_le_y2 : y₁ ≤ y₂ := by
    rw [← hy1_tk, ← hy2_tk]; exact count_take_mono .down w hk12.le
  have hw_dn_ge2 : 2 ≤ w.count .down := by
    rw [← starMotzkin_count_up_eq_down hw_sm]
    have := congrArg (List.count .up) (List.take_append_drop k₁ w)
    rw [List.count_append, hx1_tk] at this; omega
  have hn7 : 7 ≤ n := by
    have := length_eq_count_starMotzkinStep w
    have := starMotzkin_count_up_eq_down hw_sm; omega
  obtain ⟨hc1, hc2, hc3, hc4⟩ := (isTwoStarFourCriteria_iff n w).mp hcrit
  have hpd_star := nthIndex_or_star_of_two_stars hstar hsi (s := .down) (by decide)
  have hpu_star := nthIndex_or_star_of_two_stars hstar hsi (s := .up) (by decide)
  have hk2_dn_next : w[k₂ + 1]? = some .down := by
    rw [show countBeforeStar .up 0 w = y₂ + 1 from hx1_w, isFollowedBy_iff] at hc1
    obtain ⟨idx, hnth, hany⟩ := hc1
    have hk2_nth : nthIndex (fun c ↦ c == .down || c == .star) w (y₂ + 1) = some k₂ := by
      simpa [hy2_tk] using hpd_star.2.1
    have hidx_eq : idx = k₂ := Option.some.inj (hnth.symm.trans hk2_nth)
    subst idx
    cases hc : w[k₂ + 1]? with
    | none => simp [hc] at hany
    | some c =>
      simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
      rcases hany with rfl | rfl
      · rfl
      · have hmem : k₂ + 1 ∈ starIndices w := (mem_starIndices_iff w (k₂ + 1)).mpr hc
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
            have : k₂ + 1 < w.length := (List.getElem?_eq_some_iff.mp hk2_dn_next).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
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
    have hle : id_w ≤ k₂ := by omega
    have h1 := count_take_mono .down w (show id_w + 1 ≤ k₂ + 1 by omega)
    have htk2 : (w.take (k₂ + 1)).count .down = y₂ := by
      rw [List.take_add_one, hm2, Option.toList_some, List.count_append, hy2_tk]; simp
    rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hid_w), Option.toList_some,
      List.count_append, htk2] at h1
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
  have hk1_ge2 : 2 ≤ k₁ := by
    have : (w.take k₁).count .up ≤ (w.take k₁).length := List.count_le_length
    rw [List.length_take_of_le (by omega)] at this; omega
  have hk1_prev_up : w[k₁ - 1]? = some .up := by
    rw [isFollowedBy_iff] at hc4
    obtain ⟨idx, hnth, hany⟩ := hc4
    obtain ⟨hlt1, hu_y2⟩ := (hpu_star.2.2.2 _ idx hnth).1 (by rw [hx1_tk]; omega)
    have hcnt_y2 := countP_take_of_nthIndex hu_y2
    rw [← List.count_eq_countP] at hcnt_y2
    have hel_y2 : w[idx]'(nthIndex_lt_length hu_y2) = .up := by
      simpa using getElem_of_nthIndex hu_y2
    by_cases hsucc : idx + 1 = k₁
    · rw [show k₁ - 1 = idx by omega, List.getElem?_eq_getElem (nthIndex_lt_length hu_y2), hel_y2]
    · cases hc : w[idx + 1]? with
      | none => simp [hc] at hany
      | some c =>
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        rcases hany with rfl | rfl
        · have hle_u := count_take_mono .up w (show idx + 2 ≤ k₁ by omega)
          rw [show idx + 2 = (idx + 1) + 1 by omega, List.take_add_one, hc, Option.toList_some,
            List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_y2), hel_y2,
            Option.toList_some, List.count_append, List.count_append] at hle_u
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
          rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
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
        dsimp only [w₂]
        rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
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
  have hmbar_def : invL4Type3Mbar w = mbar := rfl
  have hw₁_tk_k2 : w₁.take (k₂ - 1) =
      (w.take iu_w) ++ (w.drop (iu_w + 1)).take (k₂ - 1 - iu_w) := by
    have hw2_tk : w₂.take k₂ = w.take k₂ := by
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.take_append_of_le_length
        (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
        List.take_take, min_eq_left (by omega)]
    dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.take_append,
      List.take_of_length_le (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; omega),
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
  have hmbar_len : mbar.length = n - 4 := by
    have l1 := length_deleteAtNth_of_nthIndex hw₁_st1_nth
    have l2 := length_deleteAtNth_of_nthIndex hiu_w2
    have l3 := length_deleteAtNth_of_nthIndex hid_w
    change mbar.length + 1 = w₁.length at l1
    change w₁.length + 1 = w₂.length at l2
    change w₂.length + 1 = w.length at l3
    omega
  have hw₁_rec : insertBeforeNth (· == .down) mbar y₂ [.star] = w₁ := by
    have hst_el : w₁[k₂ - 1]'(nthIndex_lt_length hw₁_st1_nth) = .star := by
      simpa using getElem_of_nthIndex hw₁_st1_nth
    have hins : insertAt mbar (k₂ - 1) [.star] = w₁ := by
      simpa [mbar, hst_el] using insertAt_deleteAtNth hw₁_st1_nth
    have hmbar_tk : mbar.take (k₂ - 1) = w₁.take (k₂ - 1) := by
      dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth,
        List.take_append_of_le_length
          (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]),
        List.take_take, min_self]
    by_cases hk2_id : id_w = k₂ + 1
    · rcases hfol_w with hany | ⟨hx2_all, hlast⟩
      · have hw_next : w[k₂ + 2]? = some .down := by
          rw [hk2_id] at hany
          cases hc : w[k₂ + 2]? with
          | none => simp [hc] at hany
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hany; subst hany; rfl
        have hmbar_get : mbar[k₂ - 1]? = some .down := by
          dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth,
            List.getElem?_append_right
              (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]),
            List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le, Nat.sub_self,
            List.getElem?_drop, add_zero]
          dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.getElem?_append_right
            (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; omega),
            List.length_take_of_le (nthIndex_lt_length hiu_w2).le, List.getElem?_drop,
            show iu_w + 1 + (k₂ - 1 + 1 - iu_w) = k₂ + 1 by omega]
          dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, hk2_id, List.getElem?_append_right
            (by rw [List.length_take_of_le (nthIndex_lt_length (hk2_id ▸ hid_w)).le]),
            List.length_take_of_le (nthIndex_lt_length (hk2_id ▸ hid_w)).le, Nat.sub_self,
            List.getElem?_drop, add_zero]
          exact hw_next
        have hlt_m : k₂ - 1 < mbar.length := (List.getElem?_eq_some_iff.mp hmbar_get).1
        have hnth_m : nthIndex (· == .down) mbar y₂ = some (k₂ - 1) :=
          (nthIndex_eq_some_iff _ mbar y₂ (k₂ - 1)).mpr ⟨hlt_m,
            by rw [Option.some.inj ((List.getElem?_eq_getElem hlt_m).symm.trans hmbar_get)]; rfl,
            by rw [← List.count_eq_countP, hmbar_tk, hw₁_cnt_k2_d]⟩
        rw [insertBeforeNth_of_nthIndex hnth_m, hins]
      · have hmbar_len_eq : mbar.length = k₂ - 1 := by omega
        have hnone : nthIndex (· == .down) mbar y₂ = none := by
          rw [nthIndex_eq_none_iff, ← List.count_eq_countP]
          have htk_m := hmbar_tk
          conv_lhs at htk_m => rw [← hmbar_len_eq, List.take_length]
          rw [htk_m, hw₁_cnt_k2_d]
        rw [insertBeforeNth_of_none hnone, ← insertAt_of_length_le le_rfl, hmbar_len_eq, hins]
    · have hmbar_get : mbar[k₂ - 1]? = some .down := by
        dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth,
          List.getElem?_append_right
            (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]),
          List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le, Nat.sub_self,
          List.getElem?_drop, add_zero]
        dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2, List.getElem?_append_right
          (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; omega),
          List.length_take_of_le (nthIndex_lt_length hiu_w2).le, List.getElem?_drop,
          show iu_w + 1 + (k₂ - 1 + 1 - iu_w) = k₂ + 1 by omega]
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
          (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
          List.getElem?_take_of_lt (by omega)]
        exact hk2_dn_next
      have hlt_m : k₂ - 1 < mbar.length := (List.getElem?_eq_some_iff.mp hmbar_get).1
      have hnth_m : nthIndex (· == .down) mbar y₂ = some (k₂ - 1) :=
        (nthIndex_eq_some_iff _ mbar y₂ (k₂ - 1)).mpr ⟨hlt_m,
          by rw [Option.some.inj ((List.getElem?_eq_getElem hlt_m).symm.trans hmbar_get)]; rfl,
          by rw [← List.count_eq_countP, hmbar_tk, hw₁_cnt_k2_d]⟩
      rw [insertBeforeNth_of_nthIndex hnth_m, hins]
  have hmbar_sm : IsStarMotzkinList mbar := by
    have hdel_sm : IsStarMotzkinList
        (deleteAtNth (· == .down) (deleteAtNth (· == .up) w y₁) (x₂ - 1)) := by
      refine isStarMotzkinList_deleteUpDown hw_sm hiu_w hid_w (by omega) fun k hk_u hk_d ↦ ?_
      by_cases hkk1 : k ≤ k₁
      · have hd := count_take_mono .down w hkk1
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
          have hu := count_take_mono .up w (show k₁ ≤ k by omega)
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
    obtain ⟨ks, hks_si⟩ := List.length_eq_one_iff.mp (by rw [starIndices_length, hmbar_st1])
    have hm_ks : mbar[ks]? = some .star := (mem_starIndices_iff mbar ks).mp (by simp [hks_si])
    have hkslt : ks < mbar.length := (List.getElem?_eq_some_iff.mp hm_ks).1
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
    rwa [hks_eq] at hks_si
  have hmbar_prev_up : mbar[k₁ - 2]? = some .up := by
    have h1 : w₁[k₁ - 2]? = some .up := by
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hiu_w2]
      by_cases hlt_iu : k₁ - 2 < iu_w
      · have hiu_eq : iu_w = k₁ - 1 := by omega
        have hypos : 0 < y₁ := by
          rcases hpre_u with ⟨_, h0⟩ | ⟨hp, _⟩
          · omega
          · exact hp
        rcases hpre_u with ⟨_, h0⟩ | ⟨_, _, hprev⟩
        · omega
        · rw [List.getElem?_append_left
            (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; exact hlt_iu),
            List.getElem?_take_of_lt hlt_iu]
          dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
            (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
            List.getElem?_take_of_lt (by omega), show k₁ - 2 = iu_w - 1 by omega]
          exact hprev
      · rw [List.getElem?_append_right
          (by rw [List.length_take_of_le (nthIndex_lt_length hiu_w2).le]; omega),
          List.length_take_of_le (nthIndex_lt_length hiu_w2).le, List.getElem?_drop,
          show iu_w + 1 + (k₁ - 2 - iu_w) = k₁ - 1 by omega]
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.getElem?_append_left
          (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
          List.getElem?_take_of_lt (by omega)]
        exact hk1_prev_up
    dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth, List.getElem?_append_left
      (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]; omega),
      List.getElem?_take_of_lt (by omega)]
    exact h1
  set ks := k₁ - 1
  have hks_hd : (starIndices mbar).headD 0 = ks := by rw [hmbar_si]; rfl
  have hmbar_ks_st : mbar[ks]? = some .star := (mem_starIndices_iff mbar ks).mp (by simp [hmbar_si])
  have hks_lt : ks < mbar.length := (List.getElem?_eq_some_iff.mp hmbar_ks_st).1
  have hmbar_sp : mbar = mbar.take (ks - 1) ++ [.up, .star] ++ mbar.drop (ks + 1) := by
    have hsp1 := List.take_append_drop (ks + 1) mbar
    have htk1 : mbar.take (ks + 1) = mbar.take (ks - 1) ++ [.up, .star] := by
      rw [List.take_add_one, hmbar_ks_st, Option.toList_some,
        show ks = (ks - 1) + 1 by omega, List.take_add_one,
        show ks - 1 = k₁ - 2 by omega, hmbar_prev_up, Option.toList_some, List.append_assoc]
      rfl
    rw [htk1] at hsp1; exact hsp1.symm
  have hst_A : (mbar.take (ks - 1)).count .star = 0 := by
    have h0 : nthIndex (· == .star) mbar 0 = some ks := by
      rw [nthIndex_star_eq_starIndices, hmbar_si]; rfl
    have hc := countP_take_of_nthIndex h0
    rw [← List.count_eq_countP] at hc
    have := count_take_mono .star mbar (show ks - 1 ≤ ks by omega); omega
  have hst_tail : (mbar.drop (ks + 1)).count .star = 0 := by
    have hmbar_st1 : mbar.count .star = 1 := by rw [← starIndices_length, hmbar_si]; rfl
    have hc := congrArg (List.count .star) hmbar_sp
    rw [hmbar_st1, List.count_append, List.count_append, hst_A] at hc
    have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .star = 1 := by decide
    omega
  set A := eraseStars (mbar.take (ks - 1))
  set tail := eraseStars (mbar.drop (ks + 1))
  obtain ⟨hA_map, hA_len⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hst_A
  obtain ⟨htail_map, htail_len⟩ := map_motzkinStepToStar_eraseStars_of_count_star_zero hst_tail
  have hA_len_eq : A.length = ks - 1 := by
    rw [hA_len, List.length_take_of_le (by omega)]
  have htail_len_eq : tail.length = n - 4 - ks - 1 := by
    rw [htail_len, List.length_drop, hmbar_len]; omega
  have her_mbar : eraseStars mbar = A ++ [.up] ++ tail := by
    conv_lhs => rw [hmbar_sp]
    have her_us : eraseStars [.up, .star] = [.up] := by simp [eraseStars_def]
    rw [eraseStars_append, eraseStars_append, her_us]
  have her_motz : IsMotzkinStepList (A ++ [.up] ++ tail) := by
    rw [← her_mbar]; exact (isStarMotzkinList_iff mbar).mp hmbar_sm
  have hA_d_le_u : A.count .down ≤ A.count .up := by
    have h1 := ((isMotzkinStepList_iff _).mp her_motz).1 A.length (by simp)
    simpa [List.append_assoc, List.take_left] using h1
  have hmbar_tk_ks : mbar.take ks = mbar.take (ks - 1) ++ [.up] := by
    rw [show ks = (ks - 1) + 1 by omega, List.take_add_one,
      show ks - 1 = k₁ - 2 by omega, hmbar_prev_up]; rfl
  have hw1_tk_ks : w₁.take ks = mbar.take ks := by
    dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hw₁_st1_nth, List.take_append_of_le_length
      (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_st1_nth).le]; omega),
      List.take_take, min_eq_left (by omega)]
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
  have hw1_tk_sp : w₁.take ks = w.take iu_w ++ (w.drop (iu_w + 1)).take (ks - iu_w) := by
    have hw2_tk : w₂.take k₁ = w.take k₁ := by
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hid_w, List.take_append_of_le_length
        (by rw [List.length_take_of_le (nthIndex_lt_length hid_w).le]; omega),
        List.take_take, min_eq_left (by omega)]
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
    have hw1_ks_u : (w₁.take ks).count .up = x₁ - 1 := by
      have hc := congrArg (List.count .up) hw_sp_k1
      rw [hx1_tk, List.count_append, List.count_append] at hc
      rw [hw1_tk_sp, List.count_append]
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
      omega
    rw [count_eraseStars_up]
    have hc := congrArg (List.count .up) hmbar_tk_ks
    rw [← hw1_tk_ks, hw1_ks_u, List.count_append] at hc
    have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
    omega
  have hA_d_eq : A.count .down = y₁ := by
    rw [count_eraseStars_down]
    have hw1_ks_d : (w₁.take ks).count .down = y₁ := by
      have hc := congrArg (List.count .down) hw_sp_k1
      rw [hy1_tk, List.count_append, List.count_append] at hc
      rw [hw1_tk_sp, List.count_append]
      have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .down = 0 := by decide
      omega
    have hc := congrArg (List.count .down) hmbar_tk_ks
    rw [← hw1_tk_ks, hw1_ks_d, List.count_append] at hc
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
  have hks_le_M : ks - 1 ≤ Mlist.length := by
    rw [hM_eq_AB, List.length_append, hA_len_eq]; omega
  have hM_take : Mlist.take (ks - 1) = A := by
    rw [hM_eq_AB, ← hA_len_eq, List.take_left]
  have hM_drop : Mlist.drop (ks - 1) = B := by
    rw [hM_eq_AB, ← hA_len_eq, List.drop_left]
  have hmbar_rec : insertAt (Mlist.map motzkinStepToStar) (ks - 1)
      ([.up, .star] ++ Plist.map motzkinStepToStar ++ [.down]) = mbar := by
    rw [insertAt_def, ← List.map_take, ← List.map_drop, hM_take, hM_drop, hA_map]
    conv_rhs => rw [hmbar_sp]
    have htail_m : mbar.drop (ks + 1) = Plist.map motzkinStepToStar ++ [.down] ++
        B.map motzkinStepToStar := by
      change tail.map motzkinStepToStar = mbar.drop (ks + 1) at htail_map
      rw [← htail_map, htail_sp']; simp [List.map_append, List.append_assoc]
    rw [htail_m]; simp [List.append_assoc]
  dsimp only
  rw [hmbar_def, hks_hd]
  refine ⟨hn7, hM_le, hks_le_M, hM_m, hP_len_sub, hP_m, ?_⟩
  rw [buildL4Type3Word_def]; dsimp only
  rw [hmbar_rec, hM_take, hA_u_eq, hA_d_eq, hw₁_rec, hx₂_w1, hw₂_rec, hw_rec]

private lemma sigma_l4Type3_eq {n : ℕ}
    {x y : Σ i : { i : ℕ // i ≤ n - 7 },
      Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinListWord (n - 7 - i.1)}
    (hi : x.1.1 = y.1.1) (hj : x.2.1.1 = y.2.1.1) (hM : x.2.2.1.1 = y.2.2.1.1)
    (hP : x.2.2.2.1 = y.2.2.2.1) : x = y := by
  rcases x with ⟨⟨ix, hix⟩, jx, Mx, Px⟩
  rcases y with ⟨⟨iy, hiy⟩, jy, My, Py⟩
  dsimp only at hi hj hM hP; subst hi
  exact Sigma.ext (Subtype.ext rfl) (heq_of_eq
    (Prod.ext (Fin.ext hj) (Prod.ext (MotzkinListWord.ext hM) (MotzkinListWord.ext hP))))

/-- Bijection between two-star Dyck paths in $\widehat{\mathcal{D}}_n$ with
$x_1(D) = y_2(D) + 1 \ge 2$ and tuples $(i, j, M, P)$ for $n \ge 7$. -/
def dyckFourType3Equiv (n : ℕ) (hn : 7 ≤ n) :
    { D : dyckTwoStarFour n //
        x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 + 1 ∧ 2 ≤ x1Stat D.2.one_le_n D.1 } ≃
      Σ i : { i : ℕ // i ≤ n - 7 },
        Fin (i.1 + 1) × MotzkinListWord i.1 × MotzkinListWord (n - 7 - i.1) where
  toFun D :=
    let hp := l4Type3_inv_props D.1 D.2.1 D.2.2
    let w := (starMotzkinOfDyck D.1.2.one_le_n D.1.1).1
    let mbar := invL4Type3Mbar w
    let ks := (starIndices mbar).headD 0
    let tail := eraseStars (mbar.drop (ks + 1))
    let plen := maxMotzkinPrefixLen tail
    let Plist := tail.take plen
    let Mlist := eraseStars (mbar.take (ks - 1)) ++ tail.drop (plen + 1)
    ⟨⟨Mlist.length, hp.2.1⟩, ⟨ks - 1, Nat.lt_succ_of_le hp.2.2.1⟩,
      ⟨Mlist, rfl, hp.2.2.2.1⟩, ⟨Plist, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩⟩
  invFun x :=
    let hs := buildL4Type3Word_spec hn x.1.2 x.2.1 x.2.2.1 x.2.2.2
    let hn1 : 1 ≤ n := by omega
    let w := buildL4Type3Word x.2.1.1 x.2.2.1.1 x.2.2.2.1
    let Mword : StarMotzkinWord (n - 1) := ⟨w, hs.1, hs.2.1⟩
    let D : DyckPathN n := dyckOfStarMotzkin hn1 Mword
    have hsym : (starMotzkinOfDyck hn1 D).1 = w :=
      congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin hn1 Mword)
    have h2s : IsDyckTwoStarFour n D :=
      (isDyckTwoStarFour_dyckOfStarMotzkin_iff hn1 Mword hs.2.2.1).mpr hs.2.2.2.1
    ⟨⟨D, h2s⟩,
      by rw [x1Stat_eq_xStat, xStat_def, y2Stat_def, hsym]; exact hs.2.2.2.2.1,
      by rw [x1Stat_eq_xStat, xStat_def, hsym]; exact hs.2.2.2.2.2.1⟩
  left_inv D := by
    let hn1 := D.1.2.one_le_n
    apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck n hn1).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext; dsimp only
    rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]; dsimp only
    exact (l4Type3_inv_props D.1 D.2.1 D.2.2).2.2.2.2.2.2
  right_inv x := by
    rcases x with ⟨⟨i, hi⟩, j, M, P⟩
    have hs := (buildL4Type3Word_spec hn hi j M P).2.2.2.2.2.2
    refine sigma_l4Type3_eq ?_ ?_ ?_ ?_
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

/-- For $n \ge 7$, the number of Dyck paths $D \in \widehat{\mathcal{D}}_n$ with
$x_1(D) = y_2(D) + 1 \ge 2$ equals $\sum_{i=0}^{n-7} (i + 1) M_i M_{n - 7 - i}$. -/
theorem l4Type3 {n : ℕ} (hn : 7 ≤ n) :
    Fintype.card { D : dyckTwoStarFour n //
        x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 + 1 ∧ 2 ≤ x1Stat D.2.one_le_n D.1 } =
      ∑ i ∈ Finset.Icc 0 (n - 7), (i + 1) * Nat.motzkin i * Nat.motzkin (n - 7 - i) := by
  let _inst : Fintype { i : ℕ // i ≤ n - 7 } :=
    Fintype.ofEquiv (Fin (n - 7 + 1))
      ⟨fun k ↦ ⟨k.1, Nat.lt_succ_iff.mp k.2⟩,
       fun k ↦ ⟨k.1, Nat.lt_succ_of_le k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr (dyckFourType3Equiv n hn), Fintype.card_sigma]
  simp_rw [Fintype.card_prod, Fintype.card_fin, card_motzkinListWord, mul_assoc]
  refine Finset.sum_bij (fun i _ ↦ i.1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, i.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_Icc.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- When $n < 7$, there are no Dyck paths $D \in \widehat{\mathcal{D}}_n$ with
$x_1(D) = y_2(D) + 1 \ge 2$. -/
theorem l4Type3_lt_seven {n : ℕ} (hn : n < 7) :
    Fintype.card { D : dyckTwoStarFour n //
        x1Stat D.2.one_le_n D.1 = y2Stat D.2.one_le_n D.1 + 1 ∧ 2 ≤ x1Stat D.2.one_le_n D.1 } =
      0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by
    have := (l4Type3_inv_props D.1 D.2.1 D.2.2).1; omega⟩

/-- Verification of the semilength-11 Type 3 worked example with $M = u d \in \mathcal{M}_2$,
$P = h h \in \mathcal{M}_2$, and $j = 0$ (1-indexed $j = 1$), yielding
$M^* = u u * h h d u * d d$ with $L(D) = 4$, $x_1(D) = 2$, and $y_2(D) = 1$. -/
theorem example_L4Type3_n11 :
    ∃ (M P : MotzkinListWord 2) (D : DyckPathN 11),
      M.1 = [.up, .down] ∧
      P.1 = [.level, .level] ∧
      buildL4Type3Word 0 M.1 P.1 =
        [.up, .up, .star, .level, .level, .down, .up, .star, .down, .down] ∧
      D = ((dyckFourType3Equiv 11 (by decide)).symm ⟨⟨2, by decide⟩, 0, M, P⟩).1.1 ∧
      IsDyckTwoStarFour 11 D ∧
      lStat D.1 = 4 ∧
      x1Stat (by decide) D = 2 ∧
      y2Stat (by decide) D = 1 := by
  let M : MotzkinListWord 2 := ⟨[.up, .down], rfl, by decide⟩
  let P : MotzkinListWord 2 := ⟨[.level, .level], rfl, by decide⟩
  let Dsub := (dyckFourType3Equiv 11 (by decide)).symm ⟨⟨2, by decide⟩, 0, M, P⟩
  have hw : buildL4Type3Word 0 M.1 P.1 =
      [.up, .up, .star, .level, .level, .down, .up, .star, .down, .down] := by
    simp [M, P, buildL4Type3Word_def, insertBeforeNth_def, insertAfterNth_def, insertAt_def,
      nthIndex_cons, nthIndex_nil, countBeforeStar_def, starIndices_cons, starIndices_nil]
  have hy2 : y2Stat (by decide) Dsub.1.1 = 1 := by
    have hsym : (starMotzkinOfDyck (by decide) Dsub.1.1).1 = buildL4Type3Word 0 M.1 P.1 := by
      dsimp only [Dsub, dyckFourType3Equiv]
      exact congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by decide) _)
    rw [y2Stat_def, hsym, hw, countBeforeStar_def]
    simp [starIndices_cons, starIndices_nil]
  have hx1 : x1Stat (by decide) Dsub.1.1 = 2 := by
    have h := Dsub.2.1; omega
  exact ⟨M, P, Dsub.1.1, rfl, rfl, hw, rfl, Dsub.1.2, Dsub.1.2.lStat_eq, hx1, hy2⟩

end Papers.arxiv_2205_09686
