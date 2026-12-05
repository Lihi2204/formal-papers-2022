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
# Two-Star Dyck Paths with $L(D) = 4$: Type 2 Enumeration

Bijective enumeration of the second subfamily of two-star Dyck paths in $\widehat{\mathcal{D}}_n$:
paths satisfying $x_1(D) = 1$ and $y_2(D) = 0$.

## Main declarations

- `buildL4Type2Word`, `buildL4Type2Word_def`: forward modified Motzkin word construction from a
  Motzkin word of length $n - 5$.
- `dyckFourType2Equiv`, `l4Type2`, `l4Type2_lt_five`: bijection with $\mathcal{M}_{n - 5}$ and
  cardinality $M_{n - 5}$ for $n \ge 5$ (and $0$ for $n < 5$).
- `example_L4Type2_n11`: verification of the semilength-11 worked example.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:772–802` (`Lemma \ref{L4Type2}`, Example 5.5): `dyckFourType2Equiv`, `l4Type2`,
  `l4Type2_lt_five`, `example_L4Type2_n11`.

## Formalization Notes

- In Example 5.5 (`main.tex:801`), the prose writes "$L(D) = 1$" where "$L(D) = 4$" is intended
  for $D \in \widehat{\mathcal{D}}_{11}$; `example_L4Type2_n11` proves `lStat D.1 = 4`.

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

/-- Forward modified Motzkin word construction for two-star paths with $x_1(D) = 1$ and
$y_2(D) = 0$. -/
def buildL4Type2Word (m : List Combinatorics.MotzkinStep) : List StarMotzkinStep :=
  let m₀ := m.map motzkinStepToStar
  let d₀ := posBeforeNth (· == .down) m₀ 0
  let xb₂ := (m₀.take d₀).count .up
  let w₁ := insertBeforeNth (· == .down) m₀ xb₂ [.down]
  let w₂ := insertBeforeNth (· == .down) w₁ 0 [.star]
  [.up, .star] ++ w₂

theorem buildL4Type2Word_def (m : List Combinatorics.MotzkinStep) :
    buildL4Type2Word m =
      let m₀ := m.map motzkinStepToStar
      let d₀ := posBeforeNth (· == .down) m₀ 0
      let xb₂ := (m₀.take d₀).count .up
      let w₁ := insertBeforeNth (· == .down) m₀ xb₂ [.down]
      let w₂ := insertBeforeNth (· == .down) w₁ 0 [.star]
      [.up, .star] ++ w₂ := by
  unfold buildL4Type2Word; rfl

private lemma buildL4Type2Word_spec {n : ℕ} (hn : 5 ≤ n) (M : MotzkinListWord (n - 5)) :
    let w := buildL4Type2Word M.1
    w.length = n - 1 ∧ IsStarMotzkinList w ∧ w.count .star = 2 ∧
      IsTwoStarFourCriteria n w ∧
      countBeforeStar .up 0 w = 1 ∧ countBeforeStar .down 1 w = 0 ∧
      eraseStars (deleteAtNth (· == .down)
        (deleteAtNth (· == .star) (w.drop 2) 0)
        (countBeforeStar .up 1 w - 1)) = M.1 := by
  let m₀ := M.1.map motzkinStepToStar
  have hm₀_len : m₀.length = n - 5 := by simp [m₀, M.2.1]
  have hm₀_sm : IsStarMotzkinList m₀ := (isStarMotzkinList_map_motzkinStepToStar M.1).mpr M.2.2
  have hm₀_st : m₀.count .star = 0 := count_star_map_motzkin M.1
  have hm₀_bal : m₀.count .up = m₀.count .down := starMotzkin_count_up_eq_down hm₀_sm
  let d₀ := posBeforeNth (· == .down) m₀ 0
  have hd₀_le : d₀ ≤ m₀.length := posBeforeNth_le_length _ m₀ 0
  have hd₀_cnt : (m₀.take d₀).count .down = 0 := by
    rw [List.count_eq_countP]; exact countP_take_posBeforeNth (Nat.zero_le _)
  let xb₂ := (m₀.take d₀).count .up
  have hxb₂_le : xb₂ ≤ m₀.count .down := by
    have := count_take_mono .up m₀ hd₀_le; rw [List.take_length] at this; omega
  set pd := posBeforeNth (· == .down) m₀ xb₂
  have hpd_le : pd ≤ m₀.length := posBeforeNth_le_length _ m₀ xb₂
  have hd₀_pd : d₀ ≤ pd := le_posBeforeNth hd₀_le (by rw [← List.count_eq_countP, hd₀_cnt]; omega)
  let w₁ := insertBeforeNth (· == .down) m₀ xb₂ [.down]
  have hw₁_eq : w₁ = insertAt m₀ pd [.down] := insertBeforeNth_eq_insertAt _ m₀ xb₂ [.down]
  have hw₁_len : w₁.length = n - 4 := by rw [hw₁_eq, length_insertAt]; simp [hm₀_len]; omega
  have hw₁_st : w₁.count .star = 0 := by
    rw [hw₁_eq, count_insertAt, hm₀_st]; decide
  have hw₁_d0 : nthIndex (· == .down) w₁ 0 = some d₀ := by
    rw [nthIndex_eq_some_iff]
    have hlt : d₀ < w₁.length := by omega
    refine ⟨hlt, ?_, ?_⟩
    · have hg : w₁[d₀]? = some .down := by
        rw [hw₁_eq]
        rcases eq_or_lt_of_le hd₀_pd with hpeq | hplt
        · rw [hpeq]; exact getElem?_insertAt_singleton_eq hpd_le
        · rw [getElem?_insertAt_lt hpd_le hplt]
          have hd0_def : d₀ = posBeforeNth (· == .down) m₀ 0 := rfl
          rw [posBeforeNth_def] at hd0_def
          cases h : nthIndex (· == .down) m₀ 0 with
          | none => rw [h] at hd0_def; dsimp only at hd0_def; omega
          | some idx =>
            rw [h] at hd0_def; dsimp only at hd0_def; subst hd0_def
            rw [List.getElem?_eq_getElem (nthIndex_lt_length h)]
            simpa using congrArg some (beq_iff_eq.mp (getElem_of_nthIndex h))
      have hg' := Option.some.inj ((List.getElem?_eq_getElem hlt).symm.trans hg)
      simp [hg']
    · rw [← List.count_eq_countP, hw₁_eq, take_insertAt_le hpd_le hd₀_pd, hd₀_cnt]
  let w₂ := insertBeforeNth (· == .down) w₁ 0 [.star]
  have hw₂_eq : w₂ = insertAt w₁ d₀ [.star] := insertBeforeNth_of_nthIndex hw₁_d0
  let w := [.up, .star] ++ w₂
  have hw_def : buildL4Type2Word M.1 = w := rfl
  rw [hw_def]
  have hw_len : w.length = n - 1 := by simp [w, w₂, hw₁_len]; omega
  have hw_ins2 : w = insertAt (insertAt ([.up] ++ w₁) 1 [.star]) (d₀ + 2) [.star] := by
    have h1 : insertAt ([.up] ++ w₁) 1 [.star] = [.up, .star] ++ w₁ := by
      simp [insertAt_def]
    have htk : ([StarMotzkinStep.up, .star] ++ w₁).take (d₀ + 2) = [.up, .star] ++ w₁.take d₀ := by
      simp
    have hdr : ([StarMotzkinStep.up, .star] ++ w₁).drop (d₀ + 2) = w₁.drop d₀ := by simp
    rw [h1, insertAt_def, htk, hdr]
    dsimp only [w]
    rw [hw₂_eq, insertAt_def]
    simp [List.append_assoc]
  have hw_sm : IsStarMotzkinList w := by
    have huw1 : IsStarMotzkinList ([.up] ++ w₁) := by
      rw [← insertAfterNth_zero (· == .up) w₁ [.up]]
      exact isStarMotzkinList_insertUpDown hm₀_sm hd₀_le (Nat.zero_le _) (by rw [hd₀_cnt]; omega)
    rw [hw_ins2]
    exact isStarMotzkinList_insertAt_star (isStarMotzkinList_insertAt_star huw1 1) (d₀ + 2)
  have huw1_st : ([StarMotzkinStep.up] ++ w₁).count .star = 0 := by simp [hw₁_st]
  have hsi : starIndices w = [1, d₀ + 2] := by
    rw [hw_ins2]
    exact starIndices_insertAt_insertAt_star huw1_st (by omega)
      (by simp [hw₁_len]; omega)
  have hw_st : w.count .star = 2 := by rw [← starIndices_length, hsi]; rfl
  have hx1 : countBeforeStar .up 0 w = 1 := by
    rw [countBeforeStar_of_getElem? (k := 1) (by simp [hsi])]; simp [w]
  have hy1 : countBeforeStar .down 0 w = 0 := by
    rw [countBeforeStar_of_getElem? (k := 1) (by simp [hsi])]; simp [w]
  have hx2 : countBeforeStar .up 1 w = xb₂ + 1 := by
    rw [countBeforeStar_of_getElem? (k := d₀ + 2) (by simp [hsi]),
      show w.take (d₀ + 2) = [.up, .star] ++ w₂.take d₀ by simp [w],
      hw₂_eq, take_insertAt_le (by omega) le_rfl, hw₁_eq, take_insertAt_le hpd_le hd₀_pd,
      List.count_append]
    have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .up = 1 := by decide
    rw [this, Nat.add_comm]
  have hy2 : countBeforeStar .down 1 w = 0 := by
    rw [countBeforeStar_of_getElem? (k := d₀ + 2) (by simp [hsi]),
      show w.take (d₀ + 2) = [.up, .star] ++ w₂.take d₀ by simp [w],
      hw₂_eq, take_insertAt_le (by omega) le_rfl, hw₁_eq, take_insertAt_le hpd_le hd₀_pd,
      List.count_append, hd₀_cnt]
    decide
  have hcrit : IsTwoStarFourCriteria n w := by
    rw [isTwoStarFourCriteria_iff, hx1, hy1, hx2, hy2]
    have hpd_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .down) (by decide)
    have hpu_star := nthIndex_or_star_of_two_stars hw_st hsi (s := .up) (by decide)
    have hc2_d : (w.take (d₀ + 2)).count .down = 0 := by
      rw [← countBeforeStar_of_getElem? (idx := 1) (k := d₀ + 2) (by simp [hsi]), hy2]
    have hc1_u : (w.take 1).count .up = 1 := by
      rw [← countBeforeStar_of_getElem? (idx := 0) (k := 1) (by simp [hsi]), hx1]
    refine ⟨?_, ?_, Or.inl ⟨rfl, by simp [w]⟩, ?_⟩
    · rw [isFollowedBy_iff]
      refine ⟨d₀ + 2, by simpa [hc2_d] using hpd_star.2.1, ?_⟩
      have hg : w[d₀ + 3]? = some .down := by
        dsimp only [w]
        rw [show d₀ + 3 = 2 + (d₀ + 1) by omega, List.getElem?_append_right (by simp),
          List.length_cons, List.length_singleton, show 2 + (d₀ + 1) - 2 = d₀ + 1 by omega, hw₂_eq]
        have hg1 := getElem?_insertAt_add (w := w₁) (ins := [.star]) (idx := d₀) (by omega) (j := 0)
        simp only [List.length_singleton, add_zero] at hg1
        rw [hg1, List.getElem?_eq_getElem (nthIndex_lt_length hw₁_d0)]
        simpa using congrArg some (beq_iff_eq.mp (getElem_of_nthIndex hw₁_d0))
      simp [hg]
    · have hp_w1 := posBeforeNth_followed_or_last (p := (· == .down)) StarMotzkinStep.down
        (w := m₀) (m := xb₂) (by rwa [← List.count_eq_countP])
      dsimp only at hp_w1
      rw [show posBeforeNth (· == .down) m₀ xb₂ = pd from rfl, ← hw₁_eq] at hp_w1
      have hfol1 : w₁[pd + 1]? = some .down ∨ pd + 1 = w₁.length := by
        rcases hp_w1.2.2.2 with hany | ⟨_, hlast⟩
        · cases hc : w₁[pd + 1]? with
          | none => rw [hp_w1.2.2.1] at hc; simp [hc] at hany
          | some c =>
            rw [hp_w1.2.2.1] at hc; simp only [hc, Option.any_some, beq_iff_eq] at hany
            subst hany; exact Or.inl rfl
        · exact Or.inr (by rw [hw₁_eq, length_insertAt, hlast]; simp)
      have hp_w2 := followed_or_last_insertAt_le hd₀_pd hp_w1.1 hp_w1.2.1 hfol1 (c := .star)
      rw [← hw₂_eq] at hp_w2
      have hp_w : pd + 3 < w.length ∧ w[pd + 3]? = some .down ∧
          (w[pd + 4]? = some .down ∨ pd + 4 = w.length) := by
        refine ⟨by simp [w]; have := hp_w2.1; omega, ?_, ?_⟩
        · dsimp only [w]
          rw [show pd + 3 = 2 + (pd + 1) by omega, List.getElem?_append_right (by simp),
            List.length_cons, List.length_singleton, show 2 + (pd + 1) - 2 = pd + 1 by omega]
          exact hp_w2.2.1
        · rcases hp_w2.2.2 with hnext | hlast
          · left; dsimp only [w]
            rw [show pd + 4 = 2 + (pd + 2) by omega, List.getElem?_append_right (by simp),
              List.length_cons, List.length_singleton, show 2 + (pd + 2) - 2 = pd + 2 by omega]
            exact hnext
          · right; simp [w]; omega
      have htk_d : (w.take (pd + 3)).count .down = xb₂ := by
        have h1 : w.take (pd + 3) = [.up, .star] ++ w₂.take (pd + 1) := by simp [w]
        rw [h1, hw₂_eq, List.count_append,
          count_take_insertAt_singleton (by omega) (by omega), Nat.add_sub_cancel, hw₁_eq,
          take_insertAt_le hpd_le le_rfl]
        have hcnt_m0 : (m₀.take pd).count .down = xb₂ := by
          rw [List.count_eq_countP]
          exact countP_take_posBeforeNth (by rwa [← List.count_eq_countP])
        rw [hcnt_m0]; simp
      have hdn_nth : nthIndex (· == .down) w xb₂ = some (pd + 3) :=
        (nthIndex_eq_some_iff _ w xb₂ (pd + 3)).mpr
          ⟨hp_w.1, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hp_w.1).symm.trans hp_w.2.1)]; rfl,
            by rwa [← List.count_eq_countP]⟩
      have hst_cnt : (w.take (pd + 3)).count .star = 2 := by
        rw [count_star_take_of_two_stars hw_st hsi (pd + 3)]
        simp [show ¬pd + 3 ≤ 1 by omega, show ¬pd + 3 ≤ d₀ + 2 by omega]
      have hpd_nth : nthIndex (fun c ↦ c == .down || c == .star) w (xb₂ + 2) = some (pd + 3) := by
        simpa [hst_cnt] using hpd_star.2.2.1 xb₂ (pd + 3) hdn_nth
      rcases hp_w.2.2 with hnext | hlast
      · left; rw [isFollowedBy_iff]; exact ⟨pd + 3, hpd_nth, by simp [hnext]⟩
      · right
        have hwd : w.count .down = m₀.count .down + 1 := by
          simp only [w, w₂, w₁, List.count_append, count_insertBeforeNth]
          have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .down = 0 := by decide
          have : ([StarMotzkinStep.star] : List StarMotzkinStep).count .down = 0 := by decide
          have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
          omega
        have hpd_eq : pd = m₀.length := by omega
        have hxb2_all : xb₂ = m₀.count .down := by
          have hc := countP_take_posBeforeNth (p := (· == .down)) (w := m₀) (m := xb₂)
            (by rwa [← List.count_eq_countP])
          change (m₀.take pd).countP (· == .down) = xb₂ at hc
          rw [hpd_eq, List.take_length, ← List.count_eq_countP] at hc; exact hc.symm
        refine ⟨by omega, ?_⟩
        rw [show n - 2 = pd + 3 by omega, hp_w.2.1]; rfl
    · rw [isFollowedBy_iff]
      refine ⟨0, (nthIndex_eq_some_iff _ w 0 0).mpr ⟨by omega, by simp [w], by simp⟩,
        by simp [w]⟩
  refine ⟨hw_len, hw_sm, hw_st, hcrit, hx1, hy2, ?_⟩
  rw [hx2, Nat.add_sub_cancel]
  have hdrop : w.drop 2 = w₂ := by simp [w]
  have hdel_st : deleteAtNth (· == .star) w₂ 0 = w₁ := by
    rw [hw₂_eq]
    exact deleteAtNth_insertAt (by decide) (by omega)
      (by rw [← List.count_eq_countP, show (w₁.take d₀).count .star = 0 from by
        have := count_take_mono .star w₁ (Nat.le_add_right d₀ w₁.length)
        have h0 := congrArg (List.count .star) (List.take_append_drop d₀ w₁)
        rw [List.count_append, hw₁_st] at h0; omega])
  have hdel_d : deleteAtNth (· == .down) w₁ xb₂ = m₀ :=
    deleteAtNth_insertBeforeNth_singleton (by decide) (by rwa [← List.count_eq_countP])
  rw [hdrop, hdel_st, hdel_d, eraseStars_map_motzkinStepToStar]

private lemma l4Type2_inv_props {n : ℕ} (D : dyckTwoStarFour n)
    (hx1 : x1Stat D.2.one_le_n D.1 = 1) (hy2 : y2Stat D.2.one_le_n D.1 = 0) :
    let hn1 := D.2.one_le_n
    let w := (starMotzkinOfDyck hn1 D.1).1
    let Mlist := eraseStars (deleteAtNth (· == .down)
      (deleteAtNth (· == .star) (w.drop 2) 0)
      (countBeforeStar .up 1 w - 1))
    5 ≤ n ∧ Mlist.length = n - 5 ∧ IsMotzkinStepList Mlist ∧
      buildL4Type2Word Mlist = w := by
  let hn1 := D.2.one_le_n
  obtain ⟨hstar, hcrit⟩ := (isDyckTwoStarFour_iff_criteria hn1 D.1).mp D.2
  set w := (starMotzkinOfDyck hn1 D.1).1
  have hw_len : w.length = n - 1 := (starMotzkinOfDyck hn1 D.1).2.1
  have hw_sm : IsStarMotzkinList w := (starMotzkinOfDyck hn1 D.1).2.2
  obtain ⟨k₁, k₂, hk12, hk2, hsi, hm1, hm2, hst1, hst2⟩ := starIndices_eq_two hstar
  have hx1_w : countBeforeStar .up 0 w = 1 := by
    rwa [x1Stat_eq_xStat, xStat_def] at hx1
  have hy2_w : countBeforeStar .down 1 w = 0 := by
    rwa [y2Stat_def] at hy2
  have hx1_tk : (w.take k₁).count .up = 1 := by
    rw [← countBeforeStar_of_getElem? (idx := 0) (k := k₁) (by simp [hsi]), hx1_w]
  have hy2_tk : (w.take k₂).count .down = 0 := by
    rw [← countBeforeStar_of_getElem? (idx := 1) (k := k₂) (by simp [hsi]), hy2_w]
  have hy1_tk : (w.take k₁).count .down = 0 := by
    have := count_take_mono .down w hk12.le; omega
  have hy1_w : countBeforeStar .down 0 w = 0 := by
    rw [countBeforeStar_of_getElem? (idx := 0) (k := k₁) (by simp [hsi]), hy1_tk]
  have hx2_pos : 1 ≤ (w.take k₂).count .up := by
    have := count_take_mono .up w hk12.le; omega
  have hw_dn_pos : 1 ≤ w.count .down := by
    rw [← starMotzkin_count_up_eq_down hw_sm]
    have := congrArg (List.count .up) (List.take_append_drop k₁ w)
    rw [List.count_append, hx1_tk] at this; omega
  have hn5 : 5 ≤ n := by
    have := length_eq_count_starMotzkinStep w
    have := starMotzkin_count_up_eq_down hw_sm; omega
  obtain ⟨hc1, hc2, hc3, hc4⟩ := (isTwoStarFourCriteria_iff n w).mp hcrit
  have hw0_up : w[0]? = some .up := by
    rcases hc3 with ⟨_, hany⟩ | ⟨hpos, _⟩
    · cases hc : w[0]? with
      | none => simp [hc] at hany
      | some c =>
        simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
        rcases hany with rfl | rfl
        · rfl
        · have hmem : 0 ∈ starIndices w := (mem_starIndices_iff w 0).mpr hc
          rw [hsi] at hmem
          have hk1_0 : k₁ = 0 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
          simp [hk1_0] at hx1_tk
    · omega
  have hk1_pos : 1 ≤ k₁ := by
    by_contra h0; have hk0 : k₁ = 0 := by omega
    rw [hk0] at hm1; rw [hm1] at hw0_up; simp at hw0_up
  have hw1_st : w[1]? = some .star := by
    rw [hy2_w, isFollowedBy_iff] at hc4
    obtain ⟨idx, hnth, hany⟩ := hc4
    have h0_nth : nthIndex (fun c ↦ c == .up || c == .star) w 0 = some 0 :=
      (nthIndex_eq_some_iff _ w 0 0).mpr ⟨by omega,
        by rw [Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hw0_up)]; rfl,
        by simp⟩
    have hidx0 : idx = 0 := Option.some.inj (hnth.symm.trans h0_nth)
    subst hidx0
    cases hc : w[1]? with
    | none => simp [hc] at hany
    | some c =>
      simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
      rcases hany with rfl | rfl
      · by_cases hk1_1 : k₁ = 1
        · rw [hk1_1] at hm1; rw [hm1] at hc; simp at hc
        · have hle2 := count_take_mono .up w (show 2 ≤ k₁ by omega)
          rw [show (2 : ℕ) = 1 + 1 from rfl, List.take_add_one, hc, Option.toList_some,
            List.take_add_one, hw0_up, Option.toList_some] at hle2
          simp only [List.take_zero, List.nil_append, List.count_append, List.count_singleton,
            beq_self_eq_true, ↓reduceIte, hx1_tk] at hle2
          omega
      · rfl
  have hk1_eq : k₁ = 1 := by
    have hmem : 1 ∈ starIndices w := (mem_starIndices_iff w 1).mpr hw1_st
    rw [hsi] at hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  subst hk1_eq
  have hw_hd2 : w = [.up, .star] ++ w.drop 2 := by
    have h01 : w.take 2 = [.up, .star] := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, List.take_add_one, hw1_st, Option.toList_some,
        List.take_add_one, hw0_up, Option.toList_some, List.take_zero, List.nil_append]
      rfl
    simpa [h01] using (List.take_append_drop 2 w).symm
  have hpd_star := nthIndex_or_star_of_two_stars hstar hsi (s := .down) (by decide)
  have hk2_dn_next : w[k₂ + 1]? = some .down := by
    rw [hx1_w, isFollowedBy_iff] at hc1
    obtain ⟨idx, hnth, hany⟩ := hc1
    have hk2_nth : nthIndex (fun c ↦ c == .down || c == .star) w 1 = some k₂ := by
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
  set x₂ := countBeforeStar .up 1 w
  have hx2_tk : (w.take k₂).count .up = x₂ := by
    rw [← countBeforeStar_of_getElem? (idx := 1) (k := k₂) (by simp [hsi])]
  have hx2_le_d : x₂ ≤ w.count .down := by
    rw [← starMotzkin_count_up_eq_down hw_sm, ← hx2_tk]
    have := congrArg (List.count .up) (List.take_append_drop k₂ w)
    rw [List.count_append] at this; omega
  obtain ⟨id_w, hid_w, hfol_w⟩ : ∃ id_w, nthIndex (· == .down) w (x₂ - 1) = some id_w ∧
      ((w[id_w + 1]?).any (· == .down) = true ∨ (x₂ = w.count .down ∧ id_w + 1 = w.length)) := by
    rcases hc2 with hfol2 | ⟨hx2_all, hany_last⟩
    · rw [isFollowedBy_iff] at hfol2
      obtain ⟨idx, hnth, hany⟩ := hfol2
      obtain ⟨hgt2, hdn⟩ := (hpd_star.2.2.2 _ idx hnth).2.2 (by rw [hy2_tk]; omega)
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
            have : k₂ + 1 < w.length := (List.getElem?_eq_some_iff.mp hk2_dn_next).1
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
  have hk2_lt_id : k₂ < id_w := by
    by_contra hle
    have h1 := count_take_mono .down w (show id_w + 1 ≤ k₂ + 1 by omega)
    have htk2 : (w.take (k₂ + 1)).count .down = 0 := by
      rw [List.take_add_one, hm2, Option.toList_some, List.count_append, hy2_tk]; rfl
    rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hid_w), Option.toList_some,
      List.count_append, htk2] at h1
    have hel : w[id_w]'(nthIndex_lt_length hid_w) = .down := by
      simpa using getElem_of_nthIndex hid_w
    rw [hel] at h1
    have hdn1 : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
    rw [hdn1] at h1; omega
  set w₂ := w.drop 2
  have hw₂_st_nth : nthIndex (· == .star) w₂ 0 = some (k₂ - 2) := by
    have hlt2 : k₂ - 2 < w₂.length := by simp [w₂]; omega
    refine (nthIndex_eq_some_iff _ w₂ 0 (k₂ - 2)).mpr ⟨hlt2, ?_, ?_⟩
    · have hg : w₂[k₂ - 2]? = some .star := by
        simp only [w₂, List.getElem?_drop, show 2 + (k₂ - 2) = k₂ by omega]
        exact hm2
      rw [Option.some.inj ((List.getElem?_eq_getElem hlt2).symm.trans hg)]; rfl
    · rw [← List.count_eq_countP]
      have htk : w.take k₂ = [.up, .star] ++ w₂.take (k₂ - 2) := by
        conv_lhs => rw [hw_hd2]
        rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_cons,
          List.length_singleton]
      have hc := congrArg (List.count .star) htk
      rw [hst2, List.count_append] at hc
      have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .star = 1 := by decide
      omega
  set w₁ := deleteAtNth (· == .star) w₂ 0
  have hw₁_del_eq : w₁ = w₂.take (k₂ - 2) ++ w₂.drop (k₂ - 1) := by
    simpa [w₁, show k₂ - 2 + 1 = k₂ - 1 by omega] using deleteAtNth_of_nthIndex hw₂_st_nth
  have hw₁_len : w₁.length = n - 4 := by
    have hl := length_deleteAtNth_of_nthIndex hw₂_st_nth
    change w₁.length + 1 = w₂.length at hl
    have hw2_l : w₂.length = w.length - 2 := List.length_drop
    omega
  have hw₁_d0 : nthIndex (· == .down) w₁ 0 = some (k₂ - 2) := by
    have hlt1 : k₂ - 2 < w₁.length := by
      have := (List.getElem?_eq_some_iff.mp hk2_dn_next).1; omega
    refine (nthIndex_eq_some_iff _ w₁ 0 (k₂ - 2)).mpr ⟨hlt1, ?_, ?_⟩
    · have hg : w₁[k₂ - 2]? = some .down := by
        rw [hw₁_del_eq, List.getElem?_append_right
          (by rw [List.length_take_of_le (by simp [w₂]; omega)]),
          List.length_take_of_le (by simp [w₂]; omega), Nat.sub_self, List.getElem?_drop,
          add_zero]
        simpa [w₂, List.getElem?_drop, show 2 + (k₂ - 1) = k₂ + 1 by omega] using hk2_dn_next
      rw [Option.some.inj ((List.getElem?_eq_getElem hlt1).symm.trans hg)]; rfl
    · rw [← List.count_eq_countP, hw₁_del_eq, List.take_append_of_le_length
        (by rw [List.length_take_of_le (by simp [w₂]; omega)]), List.take_take, min_self]
      have htk : w.take k₂ = [.up, .star] ++ w₂.take (k₂ - 2) := by
        conv_lhs => rw [hw_hd2]
        rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_cons,
          List.length_singleton]
      have hc := congrArg (List.count .down) htk
      rw [hy2_tk, List.count_append] at hc; omega
  have hw₂_rec : insertBeforeNth (· == .down) w₁ 0 [.star] = w₂ := by
    rw [insertBeforeNth_of_nthIndex hw₁_d0]
    have hst_el : w₂[k₂ - 2]'(nthIndex_lt_length hw₂_st_nth) = .star := by
      simpa using getElem_of_nthIndex hw₂_st_nth
    simpa [w₁, hst_el] using insertAt_deleteAtNth hw₂_st_nth
  have hid_w2 : nthIndex (· == .down) w₂ (x₂ - 1) = some (id_w - 2) := by
    have hlt2 : id_w - 2 < w₂.length := by
      have := nthIndex_lt_length hid_w; simp [w₂]; omega
    refine (nthIndex_eq_some_iff _ w₂ (x₂ - 1) (id_w - 2)).mpr ⟨hlt2, ?_, ?_⟩
    · have hg : w₂[id_w - 2]? = w[id_w]? := by
        simp [w₂, List.getElem?_drop, show 2 + (id_w - 2) = id_w by omega]
      have hel : w[id_w]'(nthIndex_lt_length hid_w) = .down := by
        simpa using getElem_of_nthIndex hid_w
      rw [List.getElem?_eq_getElem (nthIndex_lt_length hid_w), hel] at hg
      rw [Option.some.inj ((List.getElem?_eq_getElem hlt2).symm.trans hg)]; rfl
    · rw [← List.count_eq_countP]
      have htk : w.take id_w = [.up, .star] ++ w₂.take (id_w - 2) := by
        conv_lhs => rw [hw_hd2]
        rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_cons,
          List.length_singleton]
      have hc := congrArg (List.count .down) htk
      have hcnt_w := countP_take_of_nthIndex hid_w
      rw [← List.count_eq_countP] at hcnt_w
      rw [hcnt_w, List.count_append] at hc
      have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .down = 0 := by decide
      omega
  have hid_w1 : nthIndex (· == .down) w₁ (x₂ - 1) = some (id_w - 3) := by
    dsimp only [w₁]
    rw [deleteAtNth_of_nthIndex hw₂_st_nth]
    have hst_el : w₂[k₂ - 2]'(nthIndex_lt_length hw₂_st_nth) = .star := by
      simpa using getElem_of_nthIndex hw₂_st_nth
    have h := (nthIndex_delAt_of_false (nthIndex_lt_length hw₂_st_nth)
      (by simp [hst_el]) hid_w2).2
    simpa [show ¬id_w - 2 < k₂ - 2 by omega, show id_w - 2 - 1 = id_w - 3 by omega] using h
  set m₀ := deleteAtNth (· == .down) w₁ (x₂ - 1)
  have hw₁_rec : insertBeforeNth (· == .down) m₀ (x₂ - 1) [.down] = w₁ := by
    have hel1 : w₁[id_w - 3]'(nthIndex_lt_length hid_w1) = .down := by
      simpa using getElem_of_nthIndex hid_w1
    refine insertBeforeNth_deleteAtNth_of_followed hid_w1 hel1 ?_
    rcases hfol_w with hany | ⟨hx2_all, hlast_w⟩
    · left
      have hg : w₁[id_w - 3 + 1]? = w[id_w + 1]? := by
        rw [hw₁_del_eq, List.getElem?_append_right
          (by rw [List.length_take_of_le (by simp [w₂]; omega)]; omega),
          List.length_take_of_le (by simp [w₂]; omega), List.getElem?_drop]
        simp [w₂, List.getElem?_drop,
          show 2 + (k₂ - 1 + (id_w - 3 + 1 - (k₂ - 2))) = id_w + 1 by omega]
      rwa [hg]
    · right
      have hw1_cnt : w₁.countP (· == .down) = w.count .down := by
        rw [← List.count_eq_countP]
        have hdel := count_deleteAtNth_of_nthIndex .down hw₂_st_nth
        change w₁.count .down + _ = w₂.count .down at hdel
        have hst_el : w₂[k₂ - 2]'(nthIndex_lt_length hw₂_st_nth) = .star := by
          simpa using getElem_of_nthIndex hw₂_st_nth
        rw [hst_el] at hdel; simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hdel
        have hsp := congrArg (List.count .down) hw_hd2
        change w.count .down = ([StarMotzkinStep.up, .star] ++ w₂).count .down at hsp
        rw [List.count_append] at hsp
        have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .down = 0 := by decide
        omega
      exact ⟨by omega, by omega⟩
  have hm₀_st : m₀.count .star = 0 := by
    have h1 := count_deleteAtNth_of_nthIndex .star hid_w1
    have hel1 : w₁[id_w - 3]'(nthIndex_lt_length hid_w1) = .down := by
      simpa using getElem_of_nthIndex hid_w1
    change m₀.count .star + _ = w₁.count .star at h1
    rw [hel1] at h1; simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at h1
    have h2 := count_deleteAtNth_of_nthIndex .star hw₂_st_nth
    have hst_el : w₂[k₂ - 2]'(nthIndex_lt_length hw₂_st_nth) = .star := by
      simpa using getElem_of_nthIndex hw₂_st_nth
    change w₁.count .star + _ = w₂.count .star at h2
    rw [hst_el] at h2; simp only [beq_self_eq_true, ↓reduceIte] at h2
    have hsp := congrArg (List.count .star) hw_hd2
    change w.count .star = ([StarMotzkinStep.up, .star] ++ w₂).count .star at hsp
    rw [hstar, List.count_append] at hsp
    have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .star = 1 := by decide
    omega
  have hm₀_len : m₀.length = n - 5 := by
    have hl := length_deleteAtNth_of_nthIndex hid_w1
    change m₀.length + 1 = w₁.length at hl; omega
  have hm₀_sm : IsStarMotzkinList m₀ := by
    have hu0 : nthIndex (· == .up) w 0 = some 0 :=
      (nthIndex_eq_some_iff _ w 0 0).mpr ⟨by omega,
        by rw [Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hw0_up)]; rfl,
        by simp⟩
    have hdel_sm : IsStarMotzkinList (deleteAtNth (· == .down) (deleteAtNth (· == .up) w 0)
        (x₂ - 1)) := by
      refine isStarMotzkinList_deleteUpDown hw_sm hu0 hid_w (by omega) fun k hk1 hkid ↦ ?_
      by_cases hkk2 : k ≤ k₂
      · have hd := count_take_mono .down w hkk2
        have hu := count_take_mono .up w (show 1 ≤ k by omega)
        have hu1 : (w.take 1).count .up = 1 := by
          rw [List.take_add_one, hw0_up]; simp
        omega
      · have hd := count_take_mono .down w hkid
        have hu := count_take_mono .up w (show k₂ ≤ k by omega)
        have hcnt := countP_take_of_nthIndex hid_w
        rw [← List.count_eq_countP] at hcnt
        omega
    rw [isStarMotzkinList_iff] at hdel_sm ⊢
    have her1 : eraseStars m₀ = eraseStars (deleteAtNth (· == .down) w₂ (x₂ - 1)) := by
      dsimp only [m₀, w₁]
      rw [deleteAtNth_comm (fun c h ↦ by simp [beq_iff_eq.mp h]), eraseStars_deleteAtNth_star]
    have her2 : eraseStars (deleteAtNth (· == .up) w 0) = eraseStars w₂ := by
      rw [deleteAtNth_of_nthIndex hu0, List.take_zero, List.nil_append]
      have hd1 : w.drop 1 = .star :: w₂ := by
        conv_lhs => rw [hw_hd2]
        simp
      rw [hd1, eraseStars_cons_star]
    rw [her1, eraseStars_deleteAtNth_of_star_false (by decide), ← her2,
      ← eraseStars_deleteAtNth_of_star_false (p := (· == .down)) (by decide)]
    exact hdel_sm
  set Mlist := eraseStars m₀
  have hm₀_map : Mlist.map motzkinStepToStar = m₀ :=
    (map_motzkinStepToStar_eraseStars_of_count_star_zero hm₀_st).1
  have hM_len : Mlist.length = n - 5 := by
    have := congrArg List.length hm₀_map; rw [List.length_map, hm₀_len] at this; exact this
  have hM_m : IsMotzkinStepList Mlist := (isStarMotzkinList_iff m₀).mp hm₀_sm
  have hd0_m0 : posBeforeNth (· == .down) m₀ 0 = k₂ - 2 := by
    by_cases heq_id : id_w - 3 = k₂ - 2
    · have hx2_1 : x₂ - 1 = 0 := by
        have hc := countP_take_of_nthIndex hid_w1
        have hc0 := countP_take_of_nthIndex hw₁_d0
        rw [heq_id] at hc; omega
      rcases hfol_w with hany | ⟨hx2_all, hlast_w⟩
      · have hw_next_dn : w[id_w + 1]? = some .down := by
          cases hc : w[id_w + 1]? with
          | none => simp [hc] at hany
          | some c => simp only [hc, Option.any_some, beq_iff_eq] at hany; subst hany; rfl
        have hg : w₁[k₂ - 2 + 1]? = some .down := by
          rw [hw₁_del_eq, List.getElem?_append_right
            (by rw [List.length_take_of_le (by simp [w₂]; omega)]; omega),
            List.length_take_of_le (by simp [w₂]; omega), List.getElem?_drop]
          simp only [w₂, List.getElem?_drop, Nat.add_sub_cancel_left]
          rw [show 2 + (k₂ - 1 + 1) = id_w + 1 by omega]; exact hw_next_dn
        have hm0_d0 : nthIndex (· == .down) m₀ 0 = some (k₂ - 2) := by
          have hm0_get : m₀[k₂ - 2]? = some .down := by
            dsimp only [m₀]
            rw [deleteAtNth_of_nthIndex hid_w1, heq_id, List.getElem?_append_right
              (by rw [List.length_take_of_le (nthIndex_lt_length (heq_id ▸ hid_w1)).le]),
              List.length_take_of_le (nthIndex_lt_length (heq_id ▸ hid_w1)).le, Nat.sub_self,
              List.getElem?_drop, add_zero]
            exact hg
          have hlt0 : k₂ - 2 < m₀.length := (List.getElem?_eq_some_iff.mp hm0_get).1
          refine (nthIndex_eq_some_iff _ m₀ 0 (k₂ - 2)).mpr
            ⟨hlt0, by
              rw [Option.some.inj ((List.getElem?_eq_getElem hlt0).symm.trans hm0_get)]; rfl,
              ?_⟩
          dsimp only [m₀]; rw [deleteAtNth_of_nthIndex hid_w1, heq_id,
            List.take_append_of_le_length
              (by rw [List.length_take_of_le (nthIndex_lt_length hw₁_d0).le]),
            List.take_take, min_self]
          exact countP_take_of_nthIndex hw₁_d0
        rw [posBeforeNth_def, hm0_d0]
      · have hm0_d_zero : m₀.countP (· == .down) = 0 := by
          rw [← List.count_eq_countP]
          have hd := count_deleteAtNth_of_nthIndex .down hid_w1
          have hel1 : w₁[id_w - 3]'(nthIndex_lt_length hid_w1) = .down := by
            simpa using getElem_of_nthIndex hid_w1
          change m₀.count .down + _ = w₁.count .down at hd
          rw [hel1] at hd; simp only [beq_self_eq_true, ↓reduceIte] at hd
          have hdel := count_deleteAtNth_of_nthIndex .down hw₂_st_nth
          have hst_el : w₂[k₂ - 2]'(nthIndex_lt_length hw₂_st_nth) = .star := by
            simpa using getElem_of_nthIndex hw₂_st_nth
          change w₁.count .down + _ = w₂.count .down at hdel
          rw [hst_el] at hdel; simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hdel
          have hsp := congrArg (List.count .down) hw_hd2
          change w.count .down = ([StarMotzkinStep.up, .star] ++ w₂).count .down at hsp
          rw [List.count_append] at hsp
          have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .down = 0 := by decide
          omega
        rw [posBeforeNth_def, (nthIndex_eq_none_iff _ m₀ 0).mpr (by omega)]; dsimp only; omega
    · have hm0_d0 : nthIndex (· == .down) m₀ 0 = some (k₂ - 2) := by
        dsimp only [m₀]; rw [deleteAtNth_of_nthIndex hid_w1]
        exact (nthIndex_delAt_of_true_lt (nthIndex_lt_length hid_w1)
          (by rw [countP_take_of_nthIndex hid_w1]; by_contra h0; exact heq_id (by
            have h1 : nthIndex (· == .down) w₁ 0 = some (id_w - 3) := by
              rwa [show x₂ - 1 = 0 by omega] at hid_w1
            exact Option.some.inj (h1.symm.trans hw₁_d0)))
          hw₁_d0).2
      rw [posBeforeNth_def, hm0_d0]
  have hxb2_m0 : (m₀.take (k₂ - 2)).count .up = x₂ - 1 := by
    have hle_id : k₂ - 2 ≤ id_w - 3 := by
      by_contra hgt
      have h1 := countP_take_mono (· == .down) w₁ (show id_w - 3 + 1 ≤ k₂ - 2 by omega)
      rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hid_w1),
        Option.toList_some, List.countP_append, List.countP_singleton,
        countP_take_of_nthIndex hid_w1, getElem_of_nthIndex hid_w1,
        countP_take_of_nthIndex hw₁_d0] at h1
      simp only [↓reduceIte] at h1; omega
    have htk_m0 : m₀.take (k₂ - 2) = w₁.take (k₂ - 2) := by
      dsimp only [m₀]; rw [deleteAtNth_of_nthIndex hid_w1, List.take_append_of_le_length
        (by rw [List.length_take_of_le (nthIndex_lt_length hid_w1).le]; exact hle_id),
        List.take_take, min_eq_left hle_id]
    have htk_w1 : w₁.take (k₂ - 2) = w₂.take (k₂ - 2) := by
      rw [hw₁_del_eq, List.take_append_of_le_length
        (by rw [List.length_take_of_le (by simp [w₂]; omega)]), List.take_take, min_self]
    have htk_w : w.take k₂ = [.up, .star] ++ w₂.take (k₂ - 2) := by
      conv_lhs => rw [hw_hd2]
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_cons,
        List.length_singleton]
    have hc := congrArg (List.count .up) htk_w
    rw [hx2_tk, List.count_append] at hc
    have : ([StarMotzkinStep.up, .star] : List StarMotzkinStep).count .up = 1 := by decide
    rw [htk_m0, htk_w1]; omega
  refine ⟨hn5, hM_len, hM_m, ?_⟩
  rw [buildL4Type2Word_def]; dsimp only
  rw [hm₀_map, hd0_m0, hxb2_m0, hw₁_rec, hw₂_rec, ← hw_hd2]

/-- Bijection between two-star Dyck paths in $\widehat{\mathcal{D}}_n$ with $x_1(D) = 1$ and
$y_2(D) = 0$ and Motzkin words of length $n - 5$ for $n \ge 5$. -/
def dyckFourType2Equiv (n : ℕ) (hn : 5 ≤ n) :
    { D : dyckTwoStarFour n // x1Stat D.2.one_le_n D.1 = 1 ∧ y2Stat D.2.one_le_n D.1 = 0 } ≃
      MotzkinListWord (n - 5) where
  toFun D :=
    let hp := l4Type2_inv_props D.1 D.2.1 D.2.2
    ⟨eraseStars (deleteAtNth (· == .down)
      (deleteAtNth (· == .star) ((starMotzkinOfDyck D.1.2.one_le_n D.1.1).1.drop 2) 0)
      (countBeforeStar .up 1 (starMotzkinOfDyck D.1.2.one_le_n D.1.1).1 - 1)), hp.2.1, hp.2.2.1⟩
  invFun M :=
    let hs := buildL4Type2Word_spec hn M
    let hn1 : 1 ≤ n := by omega
    let Mword : StarMotzkinWord (n - 1) := ⟨buildL4Type2Word M.1, hs.1, hs.2.1⟩
    let D : DyckPathN n := dyckOfStarMotzkin hn1 Mword
    have hsym : (starMotzkinOfDyck hn1 D).1 = buildL4Type2Word M.1 :=
      congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin hn1 Mword)
    have h2s : IsDyckTwoStarFour n D :=
      (isDyckTwoStarFour_dyckOfStarMotzkin_iff hn1 Mword hs.2.2.1).mpr hs.2.2.2.1
    ⟨⟨D, h2s⟩, by rw [x1Stat_eq_xStat, xStat_def, hsym]; exact hs.2.2.2.2.1,
      by rw [y2Stat_def, hsym]; exact hs.2.2.2.2.2.1⟩
  left_inv D := by
    let hn1 := D.1.2.one_le_n
    apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck n hn1).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext; dsimp only
    rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]; dsimp only
    exact (l4Type2_inv_props D.1 D.2.1 D.2.2).2.2.2
  right_inv M := by
    apply MotzkinListWord.ext; dsimp only
    rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin (by omega) _)]; dsimp only
    exact (buildL4Type2Word_spec hn M).2.2.2.2.2.2

/-- For $n \ge 5$, the number of Dyck paths $D \in \widehat{\mathcal{D}}_n$ with $x_1(D) = 1$
and $y_2(D) = 0$ equals $M_{n - 5}$. -/
theorem l4Type2 {n : ℕ} (hn : 5 ≤ n) :
    Fintype.card
        { D : dyckTwoStarFour n // x1Stat D.2.one_le_n D.1 = 1 ∧ y2Stat D.2.one_le_n D.1 = 0 } =
      Nat.motzkin (n - 5) := by
  rw [Fintype.card_congr (dyckFourType2Equiv n hn), card_motzkinListWord]

/-- When $n < 5$, there are no Dyck paths $D \in \widehat{\mathcal{D}}_n$ with $x_1(D) = 1$ and
$y_2(D) = 0$. -/
theorem l4Type2_lt_five {n : ℕ} (hn : n < 5) :
    Fintype.card
        { D : dyckTwoStarFour n // x1Stat D.2.one_le_n D.1 = 1 ∧ y2Stat D.2.one_le_n D.1 = 0 } =
      0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by
    have := (l4Type2_inv_props D.1 D.2.1 D.2.2).1; omega⟩

/-- Verification of the semilength-11 Type 2 worked example from $M = h u u d h d \in \mathcal{M}_6$
yielding $M^* = u * h u u * d h d d$ with $L(D) = 4$, $x_1(D) = 1$, and $y_2(D) = 0$. -/
theorem example_L4Type2_n11 :
    ∃ (M : MotzkinListWord 6) (D : DyckPathN 11),
      M.1 = [.level, .up, .up, .down, .level, .down] ∧
      buildL4Type2Word M.1 =
        [.up, .star, .level, .up, .up, .star, .down, .level, .down, .down] ∧
      D = ((dyckFourType2Equiv 11 (by decide)).symm M).1.1 ∧
      IsDyckTwoStarFour 11 D ∧
      lStat D.1 = 4 ∧
      x1Stat (by decide) D = 1 ∧
      y2Stat (by decide) D = 0 := by
  let M : MotzkinListWord 6 := ⟨[.level, .up, .up, .down, .level, .down], rfl, by decide⟩
  let Dsub := (dyckFourType2Equiv 11 (by decide)).symm M
  have hw : buildL4Type2Word M.1 =
      [.up, .star, .level, .up, .up, .star, .down, .level, .down, .down] := by
    simp [M, buildL4Type2Word_def, posBeforeNth_def, insertBeforeNth_def, insertAt_def,
      nthIndex_cons]
  exact ⟨M, Dsub.1.1, rfl, hw, rfl, Dsub.1.2, Dsub.1.2.lStat_eq, Dsub.2.1, Dsub.2.2⟩

end Papers.arxiv_2205_09686
