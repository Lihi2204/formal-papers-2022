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
public import Papers.arxiv_2205_09686.FourTypes1Fwd

/-!
# Two-Star Dyck Paths with $L(D) = 4$: Type 1 Bijection and Enumeration

Inverse direction, bijection, cardinality formula, and worked examples for the first subfamily of
two-star Dyck paths in $\widehat{\mathcal{D}}_n$: paths satisfying
$x_1(D) \notin \{y_2(D), y_2(D) + 1\}$.

## Main declarations

- `dyckFourType1Equiv`: bijection between Type 1 paths in $\widehat{\mathcal{D}}_n$ and
  $\{(j_1, j_2) \in \mathrm{Fin}(n - 5)^2 : j_1 < j_2\} \times \mathcal{M}_{n - 7}$ for $n \ge 7$.
- `l4Type1`, `l4Type1_lt_seven`: cardinality $\binom{n - 5}{2} M_{n - 7}$ for $n \ge 7$ and $0$ for
  $n < 7$.
- `example_L4Type1_n11`: verification of both semilength-11 worked examples.

## Source correspondence (`arXiv:2205.09686v1`)

- `main.tex:707–770` (`Lemma \ref{L4Type1}`, Example 5.3): `dyckFourType1Equiv`, `l4Type1`,
  `l4Type1_lt_seven`, `example_L4Type1_n11`.

## Formalization Notes

- `main.tex:750–751` (proof prose of `Lemma \ref{L4Type1}`, second inverse case
  $x_1(D) \ge y_2(D) + 2$): the lemma statement (`main.tex:707–708`), forward construction, and
  index relations $x_1 = \overline{x}_1 + 2$, $y_1 = \overline{y}_1$, $x_2 = \overline{x}_2 + 2$,
  $y_2 = \overline{y}_2$ (`main.tex:736`) are exact, whereas the prose bullets on lines 750–751
  write $(x_2(D) + 2)$th / $(x_1(D) + 1)$th $d$ and $(y_2(D) + 1)$th / $(y_1(D) + 2)$th $u$ in
  place of sequentially undoing Steps (4)–(1) with $\overline{x}_i = x_i - 2$ and
  $\overline{y}_i = y_i$ (see `README.md#formalization-notes`).

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_09686

private lemma l4Type1_inv_props {n : ℕ} (D : dyckTwoStarFour n)
    (hne1 : x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1)
    (hne2 : x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 + 1) :
    let hn1 := D.2.one_le_n
    let w := (starMotzkinOfDyck hn1 D.1).1
    let mbar := invL4Type1Mbar w
    let j₁ := (starIndices mbar)[0]?.getD 0
    let j₂ := (starIndices mbar)[1]?.getD 0
    let Mlist := eraseStars mbar
    7 ≤ n ∧ j₁ < j₂ ∧ j₂ < n - 5 ∧ Mlist.length = n - 7 ∧ IsMotzkinStepList Mlist ∧
      buildL4Type1Word j₁ j₂ Mlist = w := by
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
  have hx1_ne1 : x₁ ≠ y₂ := by rwa [x1Stat_eq_xStat, xStat_def, y2Stat_def] at hne1
  have hx1_ne2 : x₁ ≠ y₂ + 1 := by rwa [x1Stat_eq_xStat, xStat_def, y2Stat_def] at hne2
  have hy1_lt_x1 : y₁ < x₁ := twoStarFour_y1_lt_x1_of_ne hw_sm hstar hcrit hx1_ne1
  have hy2_lt_x2 : y₂ < x₂ := twoStarFour_y2_lt_x2_of_ne hw_sm hstar hcrit hx1_ne1
  have hx1_tk : (w.take k₁).count .up = x₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (k := k₁) (by simp [hsi])).symm
  have hy1_tk : (w.take k₁).count .down = y₁ :=
    (countBeforeStar_of_getElem? (idx := 0) (k := k₁) (by simp [hsi])).symm
  have hx2_tk : (w.take k₂).count .up = x₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (k := k₂) (by simp [hsi])).symm
  have hy2_tk : (w.take k₂).count .down = y₂ :=
    (countBeforeStar_of_getElem? (idx := 1) (k := k₂) (by simp [hsi])).symm
  have hx1_le_x2 : x₁ ≤ x₂ := by rw [← hx1_tk, ← hx2_tk]; exact count_take_mono .up w hk12.le
  have hy1_le_y2 : y₁ ≤ y₂ := by rw [← hy1_tk, ← hy2_tk]; exact count_take_mono .down w hk12.le
  have hx2_ge2 : 2 ≤ x₂ := by omega
  have hx2_le_d : x₂ ≤ w.count .down := by
    rw [← starMotzkin_count_up_eq_down hw_sm, ← hx2_tk]
    have := congrArg (List.count .up) (List.take_append_drop k₂ w)
    rw [List.count_append] at this; omega
  have hn7 : 7 ≤ n := by
    have := length_eq_count_starMotzkinStep w
    have := starMotzkin_count_up_eq_down hw_sm; omega
  obtain ⟨hc1, hc2, hc3, hc4⟩ := (isTwoStarFourCriteria_iff n w).mp hcrit
  have hpd_star := nthIndex_or_star_of_two_stars hstar hsi (s := .down) (by decide)
  have hpu_star := nthIndex_or_star_of_two_stars hstar hsi (s := .up) (by decide)
  set yb₂ := if x₁ < y₂ then y₂ - 1 else y₂
  set xb₁ := if x₁ < y₂ then x₁ - 1 else x₁ - 2
  have hy1_le_yb2 : y₁ ≤ yb₂ := by dsimp only [yb₂]; split_ifs <;> omega
  have hxb1_le_x2 : xb₁ ≤ x₂ - 2 := by dsimp only [xb₁]; split_ifs <;> omega
  obtain ⟨iu₁, hiu₁, hiu₁_lt_k1, hpre_u1⟩ : ∃ iu₁, nthIndex (· == .up) w y₁ = some iu₁ ∧
      iu₁ < k₁ ∧ ((y₁ = 0 ∧ iu₁ = 0) ∨ (0 < y₁ ∧ 0 < iu₁ ∧ w[iu₁ - 1]? = some .up)) := by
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
        have := count_take_mono .up w (show k₁ ≤ idx + 1 by omega); omega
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
  obtain ⟨id₂, hid₂, hk2_lt_id2, hfol_d2⟩ : ∃ id₂, nthIndex (· == .down) w (x₂ - 1) = some id₂ ∧
      k₂ < id₂ ∧
      ((w[id₂ + 1]?).any (· == .down) = true ∨ (x₂ = w.count .down ∧ id₂ + 1 = w.length)) := by
    obtain ⟨id_w, hid_w, hfol_w⟩ : ∃ id_w, nthIndex (· == .down) w (x₂ - 1) = some id_w ∧
        ((w[id_w + 1]?).any (· == .down) = true ∨
          (x₂ = w.count .down ∧ id_w + 1 = w.length)) := by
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
              have hm2' : w[n - 2]? = some .star := by rwa [← hk2_last]
              have hsp := List.take_append_drop k₂ w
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
    refine ⟨id_w, hid_w, ?_, hfol_w⟩
    by_contra hle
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
    have hdn1 : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
    rw [hdn1] at h1; omega
  obtain ⟨iu₂, hiu₂, hiu₁_lt_iu₂, hiu₂_k, hpre_u2⟩ :
      ∃ iu₂, nthIndex (· == .up) w (yb₂ + 1) = some iu₂ ∧ iu₁ < iu₂ ∧
        ((x₁ < y₂ ∧ k₁ < iu₂ ∧ iu₂ < k₂) ∨ (¬x₁ < y₂ ∧ iu₂ < k₁)) ∧
        0 < iu₂ ∧ w[iu₂ - 1]? = some .up := by
    rw [isFollowedBy_iff] at hc4
    obtain ⟨idx, hnth, hany⟩ := hc4
    by_cases hlt : x₁ < y₂
    · obtain ⟨hk1_idx, hidx_k2, hu_idx⟩ := (hpu_star.2.2.2 _ idx hnth).2.1
        (by rw [hx1_tk]; exact hlt) (by rw [hx2_tk]; omega)
      have hcnt_idx := countP_take_of_nthIndex hu_idx
      rw [← List.count_eq_countP] at hcnt_idx
      have hel_idx : w[idx]'(nthIndex_lt_length hu_idx) = .up := by
        simpa using getElem_of_nthIndex hu_idx
      have hsucc_lt_k2 : idx + 1 < k₂ := by
        by_contra hge
        have htk : (w.take (idx + 1)).count .up = y₂ := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_idx),
            hel_idx, Option.toList_some, List.count_append, hcnt_idx]
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        have := count_take_mono .up w (show k₂ ≤ idx + 1 by omega); omega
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
      have htk_succ : (w.take (idx + 1)).count .up = yb₂ + 1 := by
        rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_idx),
          hel_idx, Option.toList_some, List.count_append, hcnt_idx]
        have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
        dsimp only [yb₂]; simp only [hlt, ↓reduceIte]; omega
      refine ⟨idx + 1, (nthIndex_eq_some_iff _ w (yb₂ + 1) (idx + 1)).mpr
        ⟨hlt_succ, by
          rw [Option.some.inj ((List.getElem?_eq_getElem hlt_succ).symm.trans hw_succ)]; rfl,
          by rwa [← List.count_eq_countP]⟩, by omega,
        Or.inl ⟨hlt, by omega, hsucc_lt_k2⟩, Nat.succ_pos _, ?_⟩
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (nthIndex_lt_length hu_idx), hel_idx]
    · obtain ⟨hidx_k1, hu_idx⟩ := (hpu_star.2.2.2 _ idx hnth).1 (by rw [hx1_tk]; omega)
      have hcnt_idx := countP_take_of_nthIndex hu_idx
      rw [← List.count_eq_countP] at hcnt_idx
      have hel_idx : w[idx]'(nthIndex_lt_length hu_idx) = .up := by
        simpa using getElem_of_nthIndex hu_idx
      have hsucc_lt_k1 : idx + 1 < k₁ := by
        by_contra hge
        have htk : (w.take (idx + 1)).count .up = y₂ + 1 := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_idx),
            hel_idx, Option.toList_some, List.count_append, hcnt_idx]
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        have := count_take_mono .up w (show k₁ ≤ idx + 1 by omega); omega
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
      have htk_succ : (w.take (idx + 1)).count .up = yb₂ + 1 := by
        rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hu_idx),
          hel_idx, Option.toList_some, List.count_append, hcnt_idx]
        have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
        dsimp only [yb₂]; simp only [hlt, ↓reduceIte]; omega
      have hiu₂_nth : nthIndex (· == .up) w (yb₂ + 1) = some (idx + 1) :=
        (nthIndex_eq_some_iff _ w (yb₂ + 1) (idx + 1)).mpr
          ⟨hlt_succ, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hlt_succ).symm.trans hw_succ)]; rfl,
            by rwa [← List.count_eq_countP]⟩
      refine ⟨idx + 1, hiu₂_nth, nthIndex_lt_of_lt hiu₁ hiu₂_nth (by omega),
        Or.inr ⟨hlt, hsucc_lt_k1⟩, Nat.succ_pos _, ?_⟩
      rw [Nat.add_sub_cancel, List.getElem?_eq_getElem (nthIndex_lt_length hu_idx), hel_idx]
  obtain ⟨id₁, hid₁, hid₁_lt_id₂, hid₁_k, hfol_d1⟩ :
      ∃ id₁, nthIndex (· == .down) w xb₁ = some id₁ ∧ id₁ < id₂ ∧
        ((x₁ < y₂ ∧ k₁ < id₁ ∧ id₁ < k₂) ∨ (¬x₁ < y₂ ∧ k₂ < id₁)) ∧
        w[id₁ + 1]? = some .down := by
    rw [isFollowedBy_iff] at hc1
    obtain ⟨idx, hnth, hany⟩ := hc1
    by_cases hlt : x₁ < y₂
    · obtain ⟨hk1_idx, hidx_k2, hdn_idx⟩ := (hpd_star.2.2.2 _ idx hnth).2.1
        (by rw [hy1_tk]; exact hy1_lt_x1) (by rw [hy2_tk]; omega)
      have hdn_xb1 : nthIndex (· == .down) w xb₁ = some idx := by
        simpa [xb₁, hlt] using hdn_idx
      have hw_succ : w[idx + 1]? = some .down := by
        cases hc : w[idx + 1]? with
        | none => simp [hc] at hany
        | some c =>
          simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
          rcases hany with rfl | rfl
          · rfl
          · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
            rw [hsi] at hmem
            have heq_k2 : idx + 1 = k₂ := by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
            have hcnt_idx := countP_take_of_nthIndex hdn_idx
            rw [← List.count_eq_countP] at hcnt_idx
            have hel_idx : w[idx]'(nthIndex_lt_length hdn_idx) = .down := by
              simpa using getElem_of_nthIndex hdn_idx
            have htk := List.take_add_one (i := idx) (l := w)
            rw [heq_k2, List.getElem?_eq_getElem (nthIndex_lt_length hdn_idx), hel_idx,
              Option.toList_some] at htk
            have hc_d := congrArg (List.count .down) htk
            rw [hy2_tk, List.count_append, hcnt_idx] at hc_d
            have : ([StarMotzkinStep.down] : List StarMotzkinStep).count .down = 1 := by decide
            omega
      exact ⟨idx, hdn_xb1, by omega, Or.inl ⟨hlt, hk1_idx, hidx_k2⟩, hw_succ⟩
    · obtain ⟨hk2_idx, hdn_idx⟩ := (hpd_star.2.2.2 _ idx hnth).2.2 (by rw [hy2_tk]; omega)
      have hdn_xb1 : nthIndex (· == .down) w xb₁ = some idx := by
        simpa [xb₁, hlt] using hdn_idx
      have hw_succ : w[idx + 1]? = some .down := by
        cases hc : w[idx + 1]? with
        | none => simp [hc] at hany
        | some c =>
          simp only [hc, Option.any_some, Bool.or_eq_true, beq_iff_eq] at hany
          rcases hany with rfl | rfl
          · rfl
          · have hmem : idx + 1 ∈ starIndices w := (mem_starIndices_iff w (idx + 1)).mpr hc
            rw [hsi] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
      exact ⟨idx, hdn_xb1, nthIndex_lt_of_lt hdn_xb1 hid₂ (by omega),
        Or.inr ⟨hlt, hk2_idx⟩, hw_succ⟩
  have hiu₂_lt_k2 : iu₂ < k₂ := by rcases hiu₂_k with ⟨_, _, h⟩ | ⟨_, h⟩ <;> omega
  have hk1_lt_id₁ : k₁ < id₁ := by rcases hid₁_k with ⟨_, h, _⟩ | ⟨_, h⟩ <;> omega
  set w₃ := deleteAtNth (· == .up) w y₁
  set w₂ := deleteAtNth (· == .up) w₃ yb₂
  set w₁ := deleteAtNth (· == .down) w₂ xb₁
  set mbar := deleteAtNth (· == .down) w₁ (x₂ - 2)
  have hmbar_def : invL4Type1Mbar w = mbar := by rw [invL4Type1Mbar_def]
  have hel_u1 : w[iu₁]'(nthIndex_lt_length hiu₁) = .up := by simpa using getElem_of_nthIndex hiu₁
  have hw_rec : insertAfterNth (· == .up) w₃ y₁ [.up] = w := by
    refine insertAfterNth_deleteAtNth_of_preceded hiu₁ hel_u1 ?_
    rcases hpre_u1 with ⟨hy0, h0⟩ | ⟨hypos, hpos, hprev⟩
    · exact Or.inl ⟨hy0, h0⟩
    · exact Or.inr ⟨hypos, hpos, by simp [hprev]⟩
  have hiu₂_w3 : nthIndex (· == .up) w₃ yb₂ = some (iu₂ - 1) := by
    dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
    simpa using (nthIndex_delAt_of_true_gt hiu₁ (show y₁ < yb₂ + 1 by omega) hiu₂).2
  have hel_u2_w3 : w₃[iu₂ - 1]'(nthIndex_lt_length hiu₂_w3) = .up := by
    simpa using getElem_of_nthIndex hiu₂_w3
  have hw₃_rec : insertAfterNth (· == .up) w₂ yb₂ [.up] = w₃ := by
    refine insertAfterNth_deleteAtNth_of_preceded hiu₂_w3 hel_u2_w3 ?_
    by_cases hyb2_0 : yb₂ = 0
    · left
      have hy1_0 : y₁ = 0 := by omega
      have hiu1_0 : iu₁ = 0 := by rcases hpre_u1 with ⟨_, h0⟩ | ⟨hp, _⟩ <;> omega
      have hcnt_iu2 := countP_take_of_nthIndex hiu₂
      rw [← List.count_eq_countP, hyb2_0] at hcnt_iu2
      have hcnt_prev : (w.take (iu₂ - 1)).count .up = 0 := by
        have htk := List.take_add_one (i := iu₂ - 1) (l := w)
        rw [show iu₂ - 1 + 1 = iu₂ by omega, hpre_u2.2, Option.toList_some] at htk
        have hc := congrArg (List.count .up) htk
        rw [hcnt_iu2, List.count_append] at hc
        have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
        omega
      have hlt_prev : iu₂ - 1 < w.length := by have := nthIndex_lt_length hiu₂; omega
      have hnth0 : nthIndex (· == .up) w 0 = some (iu₂ - 1) :=
        (nthIndex_eq_some_iff _ w 0 (iu₂ - 1)).mpr
          ⟨hlt_prev, by
            rw [Option.some.inj ((List.getElem?_eq_getElem hlt_prev).symm.trans hpre_u2.2)]; rfl,
            by rwa [← List.count_eq_countP]⟩
      have hiu2_1 : iu₂ - 1 = 0 := by
        rw [hy1_0, hiu1_0] at hiu₁; exact Option.some.inj (hnth0.symm.trans hiu₁)
      exact ⟨hyb2_0, hiu2_1⟩
    · right
      by_cases hgap : iu₁ + 1 < iu₂
      · refine ⟨by omega, by omega, ?_⟩
        dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁,
          getElem?_delAt_ge (nthIndex_lt_length hiu₁) (by omega),
          show iu₂ - 1 - 1 + 1 = iu₂ - 1 by omega, hpre_u2.2]
        rfl
      · have hsucc_iu : iu₂ = iu₁ + 1 := by omega
        have hy1_eq : y₁ = yb₂ := by
          have hc1_u := countP_take_of_nthIndex hiu₁
          have hc2_u := countP_take_of_nthIndex hiu₂
          rw [← List.count_eq_countP] at hc1_u hc2_u
          have htk := List.take_add_one (i := iu₁) (l := w)
          rw [← hsucc_iu, List.getElem?_eq_getElem (nthIndex_lt_length hiu₁), hel_u1,
            Option.toList_some] at htk
          have hc := congrArg (List.count .up) htk
          rw [hc2_u, List.count_append, hc1_u] at hc
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        rcases hpre_u1 with ⟨hy0, _⟩ | ⟨_, hiupos, hprev1⟩
        · omega
        · refine ⟨by omega, by omega, ?_⟩
          dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁,
            show iu₂ - 1 - 1 = iu₁ - 1 by omega,
            getElem?_delAt_lt (nthIndex_lt_length hiu₁) (by omega), hprev1]
          rfl
  set id₁_w2 := if id₁ < iu₂ then id₁ - 1 else id₁ - 2
  have hid₁_w3 : nthIndex (· == .down) w₃ xb₁ = some (id₁ - 1) := by
    dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
    have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₁) (by simp [hel_u1]) hid₁).2
    simpa [show ¬id₁ < iu₁ by omega] using h
  have hid₁_w2_nth : nthIndex (· == .down) w₂ xb₁ = some id₁_w2 := by
    dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
    have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂_w3)
      (by simp [hel_u2_w3]) hid₁_w3).2
    have hcond : (id₁ - 1 < iu₂ - 1) ↔ id₁ < iu₂ := by
      have : id₁ ≠ iu₂ := by
        intro heq; have h1 := getElem_of_nthIndex hid₁; have h2 := getElem_of_nthIndex hiu₂
        subst heq; simp [beq_iff_eq.mp h1] at h2
      omega
    simpa [id₁_w2, hcond, show id₁ - 1 - 1 = id₁ - 2 by omega] using h
  have hid₂_w3 : nthIndex (· == .down) w₃ (x₂ - 1) = some (id₂ - 1) := by
    dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
    have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₁) (by simp [hel_u1]) hid₂).2
    simpa [show ¬id₂ < iu₁ by omega] using h
  have hid₂_w2_nth : nthIndex (· == .down) w₂ (x₂ - 1) = some (id₂ - 2) := by
    dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
    have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂_w3)
      (by simp [hel_u2_w3]) hid₂_w3).2
    simpa [show ¬id₂ - 1 < iu₂ - 1 by omega, show id₂ - 1 - 1 = id₂ - 2 by omega] using h
  have hel_d1_w2 : w₂[id₁_w2]'(nthIndex_lt_length hid₁_w2_nth) = .down := by
    simpa using getElem_of_nthIndex hid₁_w2_nth
  have hw₂_rec : insertBeforeNth (· == .down) w₁ xb₁ [.down] = w₂ := by
    refine insertBeforeNth_deleteAtNth_of_followed hid₁_w2_nth hel_d1_w2 (Or.inl ?_)
    have hg3 : w₃[id₁]? = some .down := by
      dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁,
        getElem?_delAt_ge (nthIndex_lt_length hiu₁) (by omega), hfol_d1]
    have hne_u2 : id₁ ≠ iu₂ - 1 ∧ id₁ - 1 ≠ iu₂ - 1 := by
      refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
      · have h := List.getElem?_eq_getElem (nthIndex_lt_length hiu₂_w3)
        rw [hel_u2_w3, ← heq, hg3] at h; simp at h
      · have hel_d1 : w[id₁]'(nthIndex_lt_length hid₁) = .down := by
          simpa using getElem_of_nthIndex hid₁
        have hg3_prev : w₃[id₁ - 1]? = some .down := by
          dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁,
            getElem?_delAt_ge (nthIndex_lt_length hiu₁) (by omega),
            show id₁ - 1 + 1 = id₁ by omega,
            List.getElem?_eq_getElem (nthIndex_lt_length hid₁), hel_d1]
        have h := List.getElem?_eq_getElem (nthIndex_lt_length hiu₂_w3)
        rw [hel_u2_w3, ← heq, hg3_prev] at h; simp at h
    have hg2 : w₂[id₁_w2 + 1]? = some .down := by
      dsimp only [w₂, id₁_w2]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      split_ifs with hlt
      · rw [show id₁ - 1 + 1 = id₁ by omega,
          getElem?_delAt_lt (nthIndex_lt_length hiu₂_w3) (by omega)]; exact hg3
      · rw [show id₁ - 2 + 1 = id₁ - 1 by omega,
          getElem?_delAt_ge (nthIndex_lt_length hiu₂_w3) (by omega),
          show id₁ - 1 + 1 = id₁ by omega]; exact hg3
    simp [hg2]
  have hid₂_w1_nth : nthIndex (· == .down) w₁ (x₂ - 2) = some (id₂ - 3) := by
    dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth]
    have h := (nthIndex_delAt_of_true_gt hid₁_w2_nth (show xb₁ < x₂ - 1 by omega) hid₂_w2_nth).2
    simpa [show x₂ - 1 - 1 = x₂ - 2 by omega, show id₂ - 2 - 1 = id₂ - 3 by omega] using h
  have hel_d2_w1 : w₁[id₂ - 3]'(nthIndex_lt_length hid₂_w1_nth) = .down := by
    simpa using getElem_of_nthIndex hid₂_w1_nth
  have hw₁_rec : insertBeforeNth (· == .down) mbar (x₂ - 2) [.down] = w₁ := by
    refine insertBeforeNth_deleteAtNth_of_followed hid₂_w1_nth hel_d2_w1 ?_
    rcases hfol_d2 with hany | ⟨hx2_all, hlast⟩
    · left
      have hw_next : w[id₂ + 1]? = some .down := by
        cases hc : w[id₂ + 1]? with
        | none => simp [hc] at hany
        | some c => simp only [hc, Option.any_some, beq_iff_eq] at hany; subst hany; rfl
      have hg3 : w₃[id₂]? = some .down := by
        dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁,
          getElem?_delAt_ge (nthIndex_lt_length hiu₁) (by omega), hw_next]
      have hg2 : w₂[id₂ - 1]? = some .down := by
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3,
          getElem?_delAt_ge (nthIndex_lt_length hiu₂_w3) (by omega),
          show id₂ - 1 + 1 = id₂ by omega, hg3]
      have hg1 : w₁[id₂ - 3 + 1]? = some .down := by
        have hlt_id : id₁_w2 < id₂ - 2 := nthIndex_lt_of_lt hid₁_w2_nth hid₂_w2_nth (by omega)
        dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth,
          getElem?_delAt_ge (nthIndex_lt_length hid₁_w2_nth) (by omega),
          show id₂ - 3 + 1 + 1 = id₂ - 1 by omega, hg2]
      simp [hg1]
    · right
      have hl3 := length_deleteAtNth_of_nthIndex hiu₁
      have hl2 := length_deleteAtNth_of_nthIndex hiu₂_w3
      have hl1 := length_deleteAtNth_of_nthIndex hid₁_w2_nth
      change w₃.length + 1 = w.length at hl3
      change w₂.length + 1 = w₃.length at hl2
      change w₁.length + 1 = w₂.length at hl1
      have hc3_d := count_deleteAtNth_of_nthIndex .down hiu₁
      have hc2_d := count_deleteAtNth_of_nthIndex .down hiu₂_w3
      have hc1_d := count_deleteAtNth_of_nthIndex .down hid₁_w2_nth
      change w₃.count .down + _ = w.count .down at hc3_d
      change w₂.count .down + _ = w₃.count .down at hc2_d
      change w₁.count .down + _ = w₂.count .down at hc1_d
      rw [hel_u1] at hc3_d; rw [hel_u2_w3] at hc2_d; rw [hel_d1_w2] at hc1_d
      simp only [beq_iff_eq, reduceCtorEq, beq_self_eq_true, ↓reduceIte, add_zero]
        at hc3_d hc2_d hc1_d
      rw [← List.count_eq_countP]
      exact ⟨by omega, by omega⟩
  have hmbar_len : mbar.length = n - 5 := by
    have l1 := length_deleteAtNth_of_nthIndex hid₂_w1_nth
    have l2 := length_deleteAtNth_of_nthIndex hid₁_w2_nth
    have l3 := length_deleteAtNth_of_nthIndex hiu₂_w3
    have l4 := length_deleteAtNth_of_nthIndex hiu₁
    change mbar.length + 1 = w₁.length at l1
    change w₁.length + 1 = w₂.length at l2
    change w₂.length + 1 = w₃.length at l3
    change w₃.length + 1 = w.length at l4
    omega
  have hmbar_sm : IsStarMotzkinList mbar := by
    let u_mid := deleteAtNth (· == .down) (deleteAtNth (· == .up) w (yb₂ + 1)) (x₂ - 1)
    have hu_mid_sm : IsStarMotzkinList u_mid := by
      refine isStarMotzkinList_deleteUpDown hw_sm hiu₂ hid₂ (by omega) fun k hk_u hk_d ↦ ?_
      by_cases hkk2 : k ≤ k₂
      · have hd := count_take_mono .down w hkk2
        have hu := count_take_mono .up w (show iu₂ + 1 ≤ k by omega)
        have hcnt_iu2 := countP_take_of_nthIndex hiu₂
        rw [← List.count_eq_countP] at hcnt_iu2
        have hel_iu2 : w[iu₂]'(nthIndex_lt_length hiu₂) = .up := by
          simpa using getElem_of_nthIndex hiu₂
        have htk : (w.take (iu₂ + 1)).count .up = yb₂ + 2 := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hiu₂),
            hel_iu2, Option.toList_some, List.count_append, hcnt_iu2]
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        dsimp only [yb₂] at htk; split_ifs at htk <;> omega
      · have hd := count_take_mono .down w hk_d
        have hu := count_take_mono .up w (show k₂ ≤ k by omega)
        have hcnt_id2 := countP_take_of_nthIndex hid₂
        rw [← List.count_eq_countP] at hcnt_id2
        omega
    have hmbar_alt : mbar = deleteAtNth (· == .down) (deleteAtNth (· == .up) u_mid y₁) xb₁ := by
      dsimp only [mbar, w₁, w₂, w₃, u_mid]
      have hsw_u := (deleteAtNth_swap_lt (p := (· == .up)) w (m₁ := y₁) (m₂ := yb₂ + 1)
        (by omega)).symm
      rw [Nat.add_sub_cancel] at hsw_u
      have hsw_d := (deleteAtNth_swap_lt (p := (· == .down))
        (deleteAtNth (· == .up) (deleteAtNth (· == .up) w (yb₂ + 1)) y₁)
        (m₁ := xb₁) (m₂ := x₂ - 1) (by omega)).symm
      rw [show x₂ - 1 - 1 = x₂ - 2 by omega] at hsw_d
      rw [hsw_u, hsw_d, deleteAtNth_comm (p := fun x : StarMotzkinStep ↦ x == .down)
        (q := fun x : StarMotzkinStep ↦ x == .up) (fun c h ↦ by cases c <;> simp at h ⊢)]
    have hel_iu2 : w[iu₂]'(nthIndex_lt_length hiu₂) = .up := by
      simpa using getElem_of_nthIndex hiu₂
    have hel_id2 : w[id₂]'(nthIndex_lt_length hid₂) = .down := by
      simpa using getElem_of_nthIndex hid₂
    have hiu₁_mid : nthIndex (· == .up) u_mid y₁ = some iu₁ := by
      dsimp only [u_mid]
      have h1 : nthIndex (· == .up) (deleteAtNth (· == .up) w (yb₂ + 1)) y₁ = some iu₁ := by
        rw [deleteAtNth_of_nthIndex hiu₂]
        exact (nthIndex_delAt_of_true_lt (nthIndex_lt_length hiu₂)
          (by rw [countP_take_of_nthIndex hiu₂]; omega) hiu₁).2
      have hid₂_u : nthIndex (· == .down) (deleteAtNth (· == .up) w (yb₂ + 1)) (x₂ - 1) =
          some (id₂ - 1) := by
        rw [deleteAtNth_of_nthIndex hiu₂]
        have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂) (by simp [hel_iu2]) hid₂).2
        simpa [show ¬id₂ < iu₂ by omega] using h
      rw [deleteAtNth_of_nthIndex hid₂_u]
      have hel_d : (deleteAtNth (· == .up) w (yb₂ + 1))[id₂ - 1]'(nthIndex_lt_length hid₂_u) =
          .down := by simpa using getElem_of_nthIndex hid₂_u
      have h2 := (nthIndex_delAt_of_false (nthIndex_lt_length hid₂_u) (by simp [hel_d]) h1).2
      simpa [show iu₁ < id₂ - 1 by omega] using h2
    set id₁_mid := if id₁ < iu₂ then id₁ else id₁ - 1
    have hid₁_mid_nth : nthIndex (· == .down) u_mid xb₁ = some id₁_mid := by
      dsimp only [u_mid]
      have hid₁_u : nthIndex (· == .down) (deleteAtNth (· == .up) w (yb₂ + 1)) xb₁ =
          some id₁_mid := by
        rw [deleteAtNth_of_nthIndex hiu₂]
        exact (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂) (by simp [hel_iu2]) hid₁).2
      have hid₂_u : nthIndex (· == .down) (deleteAtNth (· == .up) w (yb₂ + 1)) (x₂ - 1) =
          some (id₂ - 1) := by
        rw [deleteAtNth_of_nthIndex hiu₂]
        have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂) (by simp [hel_iu2]) hid₂).2
        simpa [show ¬id₂ < iu₂ by omega] using h
      rw [deleteAtNth_of_nthIndex hid₂_u]
      exact (nthIndex_delAt_of_true_lt (nthIndex_lt_length hid₂_u)
        (by rw [countP_take_of_nthIndex hid₂_u]; omega) hid₁_u).2
    rw [hmbar_alt]
    refine isStarMotzkinList_deleteUpDown hu_mid_sm hiu₁_mid hid₁_mid_nth
      (by dsimp only [id₁_mid]; split_ifs <;> omega) fun k hk_u hk_d ↦ ?_
    have htk_mid : ∀ r ≤ id₂ - 1, u_mid.take r =
        (deleteAtNth (· == .up) w (yb₂ + 1)).take r := fun r hr ↦ by
      dsimp only [u_mid]
      have hid₂_u : nthIndex (· == .down) (deleteAtNth (· == .up) w (yb₂ + 1)) (x₂ - 1) =
          some (id₂ - 1) := by
        rw [deleteAtNth_of_nthIndex hiu₂]
        have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂) (by simp [hel_iu2]) hid₂).2
        simpa [show ¬id₂ < iu₂ by omega] using h
      rw [deleteAtNth_of_nthIndex hid₂_u, take_delAt_le (nthIndex_lt_length hid₂_u) hr]
    have hk_le_id2 : k ≤ id₂ - 1 := by dsimp only [id₁_mid] at hk_d; split_ifs at hk_d <;> omega
    rw [htk_mid k hk_le_id2, deleteAtNth_of_nthIndex hiu₂]
    by_cases hkiu2 : k ≤ iu₂
    · rw [take_delAt_le (nthIndex_lt_length hiu₂) hkiu2]
      by_cases hkk1 : k ≤ k₁
      · have hd := count_take_mono .down w hkk1
        have hu := count_take_mono .up w (show iu₁ + 1 ≤ k by omega)
        have hc_u1 := countP_take_of_nthIndex hiu₁
        rw [← List.count_eq_countP] at hc_u1
        have htk1 : (w.take (iu₁ + 1)).count .up = y₁ + 1 := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hiu₁),
            hel_u1, Option.toList_some, List.count_append, hc_u1]
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        omega
      · have hlt_xy : x₁ < y₂ := by rcases hiu₂_k with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
        have hk_id1 : k ≤ id₁ := by
          dsimp only [id₁_mid] at hk_d; split_ifs at hk_d <;> omega
        have hd := count_take_mono .down w hk_id1
        have hu := count_take_mono .up w (show k₁ ≤ k by omega)
        have hc_d1 := countP_take_of_nthIndex hid₁
        rw [← List.count_eq_countP] at hc_d1
        dsimp only [xb₁] at hc_d1; simp only [hlt_xy, ↓reduceIte] at hc_d1
        omega
    · have hcd := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hiu₂) (k := k) (by omega)
      have hcu := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hiu₂) (k := k) (by omega)
      rw [hel_iu2] at hcd hcu
      simp only [← List.count_eq_countP, beq_iff_eq, reduceCtorEq, beq_self_eq_true, ↓reduceIte,
        add_zero] at hcd hcu
      by_cases hkk1 : k + 1 ≤ k₁
      · have hd := count_take_mono .down w hkk1
        have hu2 := count_take_mono .up w (show iu₂ + 1 ≤ k + 1 by omega)
        have hc_u2 := countP_take_of_nthIndex hiu₂
        rw [← List.count_eq_countP] at hc_u2
        have htk2 : (w.take (iu₂ + 1)).count .up = yb₂ + 2 := by
          rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hiu₂),
            hel_iu2, Option.toList_some, List.count_append, hc_u2]
          have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
          omega
        omega
      · have hk1_le : k₁ ≤ k + 1 := by omega
        have hk1_id1 : k + 1 ≤ id₁ := by
          dsimp only [id₁_mid] at hk_d; split_ifs at hk_d <;> omega
        have hd := count_take_mono .down w hk1_id1
        have hu := count_take_mono .up w hk1_le
        have hc_d1 := countP_take_of_nthIndex hid₁
        rw [← List.count_eq_countP] at hc_d1
        by_cases hlt_xy : x₁ < y₂
        · rcases hiu₂_k with ⟨_, _, _⟩ | ⟨hnot, _⟩
          · dsimp only [xb₁] at hc_d1; simp only [hlt_xy, ↓reduceIte] at hc_d1
            have hu_iu2 := count_take_mono .up w (show iu₂ + 1 ≤ k + 1 by omega)
            have hc_u2 := countP_take_of_nthIndex hiu₂
            rw [← List.count_eq_countP] at hc_u2
            have htk2 : (w.take (iu₂ + 1)).count .up = yb₂ + 2 := by
              rw [List.take_add_one, List.getElem?_eq_getElem (nthIndex_lt_length hiu₂),
                hel_iu2, Option.toList_some, List.count_append, hc_u2]
              have : ([StarMotzkinStep.up] : List StarMotzkinStep).count .up = 1 := by decide
              omega
            dsimp only [yb₂] at htk2; simp only [hlt_xy, ↓reduceIte] at htk2
            omega
          · exact absurd hlt_xy hnot
        · dsimp only [xb₁] at hc_d1; simp only [hlt_xy, ↓reduceIte] at hc_d1
          omega
  have hmbar_st : mbar.count .star = 2 := by
    have c1 := count_deleteAtNth_of_nthIndex .star hid₂_w1_nth
    have c2 := count_deleteAtNth_of_nthIndex .star hid₁_w2_nth
    have c3 := count_deleteAtNth_of_nthIndex .star hiu₂_w3
    have c4 := count_deleteAtNth_of_nthIndex .star hiu₁
    change mbar.count .star + _ = w₁.count .star at c1
    change w₁.count .star + _ = w₂.count .star at c2
    change w₂.count .star + _ = w₃.count .star at c3
    change w₃.count .star + _ = w.count .star at c4
    rw [hel_d2_w1] at c1; rw [hel_d1_w2] at c2; rw [hel_u2_w3] at c3; rw [hel_u1, hstar] at c4
    simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at c1 c2 c3 c4
    omega
  obtain ⟨jm₁, jm₂, hjm12, hjm2_lt, hmbar_si, hjm1_get, hjm2_get, _, _⟩ :=
    starIndices_eq_two hmbar_st
  set Mlist := eraseStars mbar
  have hM_m : IsMotzkinStepList Mlist := (isStarMotzkinList_iff mbar).mp hmbar_sm
  have hmbar_ins :
      insertAt (insertAt (Mlist.map motzkinStepToStar) jm₁ [.star]) jm₂ [.star] = mbar :=
    insertAt_insertAt_eraseStars_eq hmbar_st hmbar_si
  have hM_len : Mlist.length = n - 7 := by
    have hl := congrArg List.length hmbar_ins
    simp only [length_insertAt, List.length_singleton, List.length_map, hmbar_len] at hl
    omega
  have hne_iu2_id1 : iu₂ ≠ id₁ := fun h ↦ by
    have hel_u2_w : w[iu₂]'(nthIndex_lt_length hiu₂) = .up := by
      simpa using getElem_of_nthIndex hiu₂
    have hel_d1_w : w[id₁]'(nthIndex_lt_length hid₁) = .down := by
      simpa using getElem_of_nthIndex hid₁
    subst h; rw [hel_u2_w] at hel_d1_w; cases hel_d1_w
  have hjm1_eq : jm₁ = if x₁ < y₂ then k₁ - 1 else k₁ - 2 := by
    have hst0_w3 : nthIndex (· == .star) w₃ 0 = some (k₁ - 1) := by
      dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
      have hn0 : nthIndex (· == .star) w 0 = some k₁ := by
        rw [nthIndex_star_eq_starIndices, hsi]; rfl
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₁) (by simp [hel_u1]) hn0).2
      simpa [show ¬k₁ < iu₁ by omega] using h
    have hst0_w2 : nthIndex (· == .star) w₂ 0 =
        some (if x₁ < y₂ then k₁ - 1 else k₁ - 2) := by
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂_w3)
        (by simp [hel_u2_w3]) hst0_w3).2
      rcases hiu₂_k with ⟨hlt, hk1_iu2, _⟩ | ⟨hnot, hiu2_k1⟩
      · simpa [hlt, show k₁ - 1 < iu₂ - 1 by omega] using h
      · simpa [hnot, show ¬k₁ - 1 < iu₂ - 1 by omega, show k₁ - 1 - 1 = k₁ - 2 by omega] using h
    have hst0_w1 : nthIndex (· == .star) w₁ 0 =
        some (if x₁ < y₂ then k₁ - 1 else k₁ - 2) := by
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth]
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hid₁_w2_nth)
        (by simp [hel_d1_w2]) hst0_w2).2
      have hlt_st : (if x₁ < y₂ then k₁ - 1 else k₁ - 2) < id₁_w2 := by
        dsimp only [id₁_w2]; rcases hiu₂_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩ <;> split_ifs <;> omega
      simpa [hlt_st] using h
    have hst0_m : nthIndex (· == .star) mbar 0 =
        some (if x₁ < y₂ then k₁ - 1 else k₁ - 2) := by
      dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hid₂_w1_nth]
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hid₂_w1_nth)
        (by simp [hel_d2_w1]) hst0_w1).2
      have hlt_st : (if x₁ < y₂ then k₁ - 1 else k₁ - 2) < id₂ - 3 := by
        rcases hiu₂_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩
        · simp only [hlt, ↓reduceIte]; omega
        · simp only [hnot, ↓reduceIte]; omega
      simpa [hlt_st] using h
    simp only [nthIndex_star_eq_starIndices, hmbar_si, List.getElem?_cons_zero,
      Option.some.injEq] at hst0_m
    exact hst0_m
  have hw3_del : w₃ = w.take iu₁ ++ w.drop (iu₁ + 1) := deleteAtNth_of_nthIndex hiu₁
  have htk_m_w2 : mbar.take jm₁ = w₂.take jm₁ := by
    have hlt1 : jm₁ ≤ id₂ - 3 := by
      rw [hjm1_eq]; rcases hiu₂_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩
      · simp only [hlt, ↓reduceIte]; omega
      · simp only [hnot, ↓reduceIte]; omega
    have hlt2 : jm₁ ≤ id₁_w2 := by
      rw [hjm1_eq]; dsimp only [id₁_w2]
      rcases hiu₂_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩ <;> split_ifs <;> omega
    dsimp only [mbar]
    rw [deleteAtNth_of_nthIndex hid₂_w1_nth,
      take_delAt_le (nthIndex_lt_length hid₂_w1_nth) hlt1]
    dsimp only [w₁]
    rw [deleteAtNth_of_nthIndex hid₁_w2_nth,
      take_delAt_le (nthIndex_lt_length hid₁_w2_nth) hlt2]
  have hmbar_x1 : countBeforeStar .up 0 mbar = xb₁ := by
    rw [countBeforeStar_of_getElem? (idx := 0) (k := jm₁) (by simp [hmbar_si]), htk_m_w2]
    rcases hiu₂_k with ⟨hlt, hk1_iu2, _⟩ | ⟨hnot, hiu2_k1⟩
    · have hjm : jm₁ = k₁ - 1 := by simp [hjm1_eq, hlt]
      rw [hjm]
      have htk23 : w₂.take (k₁ - 1) = w₃.take (k₁ - 1) := by
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3,
          take_delAt_le (nthIndex_lt_length hiu₂_w3) (by omega)]
      rw [htk23, List.count_eq_countP]
      dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
      have hcu := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hiu₁)
        (k := k₁ - 1) (by omega)
      simp only [← List.count_eq_countP] at hcu ⊢
      rw [show k₁ - 1 + 1 = k₁ by omega, hel_u1, hx1_tk] at hcu
      simp only [beq_self_eq_true, ↓reduceIte, xb₁, hlt] at hcu ⊢; omega
    · have hjm : jm₁ = k₁ - 2 := by simp [hjm1_eq, hnot]
      rw [hjm, List.count_eq_countP]
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      have hcu2 := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hiu₂_w3)
        (k := k₁ - 2) (by omega)
      rw [show k₁ - 2 + 1 = k₁ - 1 by omega, hel_u2_w3] at hcu2
      have hcu1 := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hiu₁)
        (k := k₁ - 1) (by omega)
      rw [← hw3_del] at hcu1
      simp only [← List.count_eq_countP] at hcu1 hcu2 ⊢
      rw [show k₁ - 1 + 1 = k₁ by omega, hel_u1, hx1_tk] at hcu1
      simp only [beq_self_eq_true, ↓reduceIte, xb₁, hnot] at hcu1 hcu2 ⊢; omega
  have hmbar_y1 : countBeforeStar .down 0 mbar = y₁ := by
    rw [countBeforeStar_of_getElem? (idx := 0) (k := jm₁) (by simp [hmbar_si]), htk_m_w2]
    rcases hiu₂_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩
    · have hjm : jm₁ = k₁ - 1 := by simp [hjm1_eq, hlt]
      rw [hjm]
      have htk23 : w₂.take (k₁ - 1) = w₃.take (k₁ - 1) := by
        dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3,
          take_delAt_le (nthIndex_lt_length hiu₂_w3) (by omega)]
      rw [htk23, List.count_eq_countP]
      dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
      have hcd := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hiu₁)
        (k := k₁ - 1) (by omega)
      simp only [← List.count_eq_countP] at hcd ⊢
      rw [show k₁ - 1 + 1 = k₁ by omega, hel_u1, hy1_tk] at hcd
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hcd; exact hcd
    · have hjm : jm₁ = k₁ - 2 := by simp [hjm1_eq, hnot]
      rw [hjm, List.count_eq_countP]
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      have hcd2 := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hiu₂_w3)
        (k := k₁ - 2) (by omega)
      rw [show k₁ - 2 + 1 = k₁ - 1 by omega, hel_u2_w3] at hcd2
      have hcd1 := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hiu₁)
        (k := k₁ - 1) (by omega)
      rw [← hw3_del] at hcd1
      simp only [← List.count_eq_countP] at hcd1 hcd2 ⊢
      rw [show k₁ - 1 + 1 = k₁ by omega, hel_u1, hy1_tk] at hcd1
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hcd1 hcd2; omega
  have hjm2_eq : jm₂ = if x₁ < y₂ then k₂ - 3 else k₂ - 2 := by
    have hst1_w3 : nthIndex (· == .star) w₃ 1 = some (k₂ - 1) := by
      dsimp only [w₃]; rw [deleteAtNth_of_nthIndex hiu₁]
      have hn1_s : nthIndex (· == .star) w 1 = some k₂ := by
        rw [nthIndex_star_eq_starIndices, hsi]; rfl
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₁) (by simp [hel_u1]) hn1_s).2
      simpa [show ¬k₂ < iu₁ by omega] using h
    have hst1_w2 : nthIndex (· == .star) w₂ 1 = some (k₂ - 2) := by
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hiu₂_w3)
        (by simp [hel_u2_w3]) hst1_w3).2
      simpa [show ¬k₂ - 1 < iu₂ - 1 by omega, show k₂ - 1 - 1 = k₂ - 2 by omega] using h
    have hst1_w1 : nthIndex (· == .star) w₁ 1 =
        some (if x₁ < y₂ then k₂ - 3 else k₂ - 2) := by
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth]
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hid₁_w2_nth)
        (by simp [hel_d1_w2]) hst1_w2).2
      rcases hid₁_k with ⟨hlt, _, hid1_k2⟩ | ⟨hnot, hk2_id1⟩
      · have : ¬k₂ - 2 < id₁_w2 := by dsimp only [id₁_w2]; split_ifs <;> omega
        simpa [hlt, this, show k₂ - 2 - 1 = k₂ - 3 by omega] using h
      · have : k₂ - 2 < id₁_w2 := by
          dsimp only [id₁_w2]; split_ifs <;> omega
        simpa [hnot, this] using h
    have hst1_m : nthIndex (· == .star) mbar 1 =
        some (if x₁ < y₂ then k₂ - 3 else k₂ - 2) := by
      dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hid₂_w1_nth]
      have h := (nthIndex_delAt_of_false (nthIndex_lt_length hid₂_w1_nth)
        (by simp [hel_d2_w1]) hst1_w1).2
      have hlt_st : (if x₁ < y₂ then k₂ - 3 else k₂ - 2) < id₂ - 3 := by split_ifs <;> omega
      simpa [hlt_st] using h
    simp only [nthIndex_star_eq_starIndices, hmbar_si, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at hst1_m
    exact hst1_m
  have hmbar_x2 : countBeforeStar .up 1 mbar = x₂ - 2 := by
    rw [countBeforeStar_of_getElem? (idx := 1) (k := jm₂) (by simp [hmbar_si])]
    have htk_m_w1 : mbar.take jm₂ = w₁.take jm₂ := by
      dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hid₂_w1_nth,
        take_delAt_le (nthIndex_lt_length hid₂_w1_nth) (by rw [hjm2_eq]; split_ifs <;> omega)]
    have hw2_k2_u : (w₂.take (k₂ - 2)).count .up = x₂ - 2 := by
      rw [List.count_eq_countP]
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      have hcu2 := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hiu₂_w3)
        (k := k₂ - 2) (by omega)
      rw [show k₂ - 2 + 1 = k₂ - 1 by omega, hel_u2_w3] at hcu2
      have hcu1 := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hiu₁)
        (k := k₂ - 1) (by omega)
      rw [← hw3_del] at hcu1
      simp only [← List.count_eq_countP] at hcu1 hcu2 ⊢
      rw [show k₂ - 1 + 1 = k₂ by omega, hel_u1, hx2_tk] at hcu1
      simp only [beq_self_eq_true, ↓reduceIte] at hcu1 hcu2 ⊢; omega
    rw [htk_m_w1]
    rcases hid₁_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩
    · have hjm : jm₂ = k₂ - 3 := by simp [hjm2_eq, hlt]
      rw [hjm, List.count_eq_countP]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth]
      have hcu := countP_take_delAt_ge (· == .up) (nthIndex_lt_length hid₁_w2_nth)
        (k := k₂ - 3) (by dsimp only [id₁_w2]; split_ifs <;> omega)
      simp only [← List.count_eq_countP] at hcu ⊢
      rw [show k₂ - 3 + 1 = k₂ - 2 by omega, hel_d1_w2, hw2_k2_u] at hcu
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hcu; exact hcu
    · have hjm : jm₂ = k₂ - 2 := by simp [hjm2_eq, hnot]
      rw [hjm]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth,
        take_delAt_le (nthIndex_lt_length hid₁_w2_nth)
          (by dsimp only [id₁_w2]; split_ifs <;> omega),
        hw2_k2_u]
  have hmbar_y2 : countBeforeStar .down 1 mbar = yb₂ := by
    rw [countBeforeStar_of_getElem? (idx := 1) (k := jm₂) (by simp [hmbar_si])]
    have htk_m_w1 : mbar.take jm₂ = w₁.take jm₂ := by
      dsimp only [mbar]; rw [deleteAtNth_of_nthIndex hid₂_w1_nth,
        take_delAt_le (nthIndex_lt_length hid₂_w1_nth) (by rw [hjm2_eq]; split_ifs <;> omega)]
    have hw2_k2_d : (w₂.take (k₂ - 2)).count .down = y₂ := by
      rw [List.count_eq_countP]
      dsimp only [w₂]; rw [deleteAtNth_of_nthIndex hiu₂_w3]
      have hcd2 := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hiu₂_w3)
        (k := k₂ - 2) (by omega)
      rw [show k₂ - 2 + 1 = k₂ - 1 by omega, hel_u2_w3] at hcd2
      have hcd1 := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hiu₁)
        (k := k₂ - 1) (by omega)
      rw [← hw3_del] at hcd1
      simp only [← List.count_eq_countP] at hcd1 hcd2 ⊢
      rw [show k₂ - 1 + 1 = k₂ by omega, hel_u1, hy2_tk] at hcd1
      simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte, add_zero] at hcd1 hcd2 ⊢; omega
    rw [htk_m_w1]
    rcases hid₁_k with ⟨hlt, _, _⟩ | ⟨hnot, _⟩
    · have hjm : jm₂ = k₂ - 3 := by simp [hjm2_eq, hlt]
      rw [hjm, List.count_eq_countP]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth]
      have hcd := countP_take_delAt_ge (· == .down) (nthIndex_lt_length hid₁_w2_nth)
        (k := k₂ - 3) (by dsimp only [id₁_w2]; split_ifs <;> omega)
      simp only [← List.count_eq_countP] at hcd ⊢
      rw [show k₂ - 3 + 1 = k₂ - 2 by omega, hel_d1_w2, hw2_k2_d] at hcd
      simp only [beq_self_eq_true, ↓reduceIte, yb₂, hlt] at hcd ⊢; omega
    · have hjm : jm₂ = k₂ - 2 := by simp [hjm2_eq, hnot]
      rw [hjm]
      dsimp only [w₁]; rw [deleteAtNth_of_nthIndex hid₁_w2_nth,
        take_delAt_le (nthIndex_lt_length hid₁_w2_nth)
          (by dsimp only [id₁_w2]; split_ifs <;> omega),
        hw2_k2_d]
      simp [yb₂, hnot]
  dsimp only
  rw [hmbar_def, hmbar_si]
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  refine ⟨hn7, hjm12, by omega, hM_len, hM_m, ?_⟩
  rw [buildL4Type1Word_def]; dsimp only
  rw [hmbar_ins, hmbar_x1, hmbar_y1, hmbar_x2, hmbar_y2, hw₁_rec, hw₂_rec, hw₃_rec, hw_rec]

/-- Bijection between two-star Dyck paths in $\widehat{\mathcal{D}}_n$ satisfying
$x_1(D) \notin \{y_2(D), y_2(D) + 1\}$ and pairs $((j_1, j_2), M)$ with
$0 \le j_1 < j_2 < n - 5$ and $M \in \mathcal{M}_{n - 7}$ for $n \ge 7$. -/
def dyckFourType1Equiv (n : ℕ) (hn : 7 ≤ n) :
    { D : dyckTwoStarFour n //
        x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 ∧
          x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 + 1 } ≃
      { p : Fin (n - 5) × Fin (n - 5) // p.1 < p.2 } × MotzkinListWord (n - 7) where
  toFun D :=
    let hp := l4Type1_inv_props D.1 D.2.1 D.2.2
    let mbar := invL4Type1Mbar (starMotzkinOfDyck D.1.2.one_le_n D.1.1).1
    let j₁ := (starIndices mbar)[0]?.getD 0
    let j₂ := (starIndices mbar)[1]?.getD 0
    (⟨(⟨j₁, lt_trans hp.2.1 hp.2.2.1⟩, ⟨j₂, hp.2.2.1⟩), hp.2.1⟩,
      ⟨eraseStars mbar, hp.2.2.2.1, hp.2.2.2.2.1⟩)
  invFun x :=
    let hs := buildL4Type1Word_spec hn x.1 x.2
    let hn1 : 1 ≤ n := by omega
    let w := buildL4Type1Word x.1.1.1.1 x.1.1.2.1 x.2.1
    let Mword : StarMotzkinWord (n - 1) := ⟨w, hs.1, hs.2.1⟩
    let D : DyckPathN n := dyckOfStarMotzkin hn1 Mword
    have hsym : (starMotzkinOfDyck hn1 D).1 = w :=
      congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 hn1 Mword)
    have h2s : IsDyckTwoStarFour n D :=
      (isDyckTwoStarFour_dyckOfStarMotzkin_iff hn1 Mword hs.2.2.1).mpr hs.2.2.2.1
    ⟨⟨D, h2s⟩,
      by rw [x1Stat_eq_xStat, xStat_def, y2Stat_def, hsym]; exact hs.2.2.2.2.1,
      by rw [x1Stat_eq_xStat, xStat_def, y2Stat_def, hsym]; exact hs.2.2.2.2.2.1⟩
  left_inv D := by
    let hn1 := D.1.2.one_le_n
    apply Subtype.ext; apply Subtype.ext
    apply (starMotzkinEquivDyck n hn1).symm.injective
    rw [starMotzkinEquivDyck_symm_apply, starMotzkinEquivDyck_symm_apply]
    apply StarMotzkinWord.ext; dsimp only
    rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 (by omega) _)]; dsimp only
    exact (l4Type1_inv_props D.1 D.2.1 D.2.2).2.2.2.2.2
  right_inv x := by
    rcases x with ⟨⟨⟨j₁, j₂⟩, hj12⟩, M⟩
    have hs := (buildL4Type1Word_spec hn ⟨(j₁, j₂), hj12⟩ M).2.2.2.2.2.2
    apply Prod.ext
    · apply Subtype.ext; apply Prod.ext <;> apply Fin.ext
      · dsimp only
        rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 (by omega) _)]
        dsimp only at hs ⊢; rw [hs.1]; rfl
      · dsimp only
        rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 (by omega) _)]
        dsimp only at hs ⊢; rw [hs.1]; rfl
    · apply MotzkinListWord.ext; dsimp only
      rw [congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 (by omega) _)]
      dsimp only at hs ⊢; exact hs.2

/-- For $n \ge 7$, the number of Dyck paths $D \in \widehat{\mathcal{D}}_n$ satisfying
$x_1(D) \notin \{y_2(D), y_2(D) + 1\}$ equals $\binom{n - 5}{2} M_{n - 7}$. -/
theorem l4Type1 {n : ℕ} (hn : 7 ≤ n) :
    Fintype.card
        { D : dyckTwoStarFour n //
            x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 ∧
              x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 + 1 } =
      (n - 5).choose 2 * Nat.motzkin (n - 7) := by
  rw [Fintype.card_congr (dyckFourType1Equiv n hn), Fintype.card_prod, card_fin_lt_pairs,
    card_motzkinListWord]

/-- When $n < 7$, there are no Dyck paths $D \in \widehat{\mathcal{D}}_n$ satisfying
$x_1(D) \notin \{y_2(D), y_2(D) + 1\}$. -/
theorem l4Type1_lt_seven {n : ℕ} (hn : n < 7) :
    Fintype.card
        { D : dyckTwoStarFour n //
            x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 ∧
              x1Stat D.2.one_le_n D.1 ≠ y2Stat D.2.one_le_n D.1 + 1 } = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun D ↦ by
    have := (l4Type1_inv_props D.1 D.2.1 D.2.2).1; omega⟩

/-- Verification of both semilength-11 Type 1 worked examples for $M = h u d h \in \mathcal{M}_4$:
0-indexed star positions $(1, 4)$ (1-indexed $(2, 5)$) give $M^* = u h * u u d d * h d$ with
$x_1(D) = 1 < 2 = y_2(D)$, and 0-indexed star positions $(1, 3)$ (1-indexed $(2, 4)$) give
$M^* = u u h * u * d d h d$ with $x_1(D) = 2 \ge y_2(D) + 2 = 2$. -/
theorem example_L4Type1_n11 :
    ∃ (M : MotzkinListWord 4) (D₁ D₂ : DyckPathN 11),
      M.1 = [.level, .up, .down, .level] ∧
      buildL4Type1Word 1 4 M.1 =
        [.up, .level, .star, .up, .up, .down, .down, .star, .level, .down] ∧
      buildL4Type1Word 1 3 M.1 =
        [.up, .up, .level, .star, .up, .star, .down, .down, .level, .down] ∧
      D₁ = ((dyckFourType1Equiv 11 (by decide)).symm (⟨(1, 4), by decide⟩, M)).1.1 ∧
      D₂ = ((dyckFourType1Equiv 11 (by decide)).symm (⟨(1, 3), by decide⟩, M)).1.1 ∧
      IsDyckTwoStarFour 11 D₁ ∧ lStat D₁.1 = 4 ∧
      x1Stat (by decide) D₁ = 1 ∧ y2Stat (by decide) D₁ = 2 ∧
      IsDyckTwoStarFour 11 D₂ ∧ lStat D₂.1 = 4 ∧
      x1Stat (by decide) D₂ = 2 ∧ y2Stat (by decide) D₂ = 0 := by
  let M : MotzkinListWord 4 := ⟨[.level, .up, .down, .level], rfl, by decide⟩
  let S₁ := (dyckFourType1Equiv 11 (by decide)).symm (⟨(1, 4), by decide⟩, M)
  let S₂ := (dyckFourType1Equiv 11 (by decide)).symm (⟨(1, 3), by decide⟩, M)
  have hw₁ : buildL4Type1Word 1 4 M.1 =
      [.up, .level, .star, .up, .up, .down, .down, .star, .level, .down] := by
    simp [M, buildL4Type1Word_def, insertBeforeNth_def, insertAfterNth_def, insertAt_def,
      nthIndex_cons, countBeforeStar_def, starIndices_cons, starIndices_nil]
  have hw₂ : buildL4Type1Word 1 3 M.1 =
      [.up, .up, .level, .star, .up, .star, .down, .down, .level, .down] := by
    simp [M, buildL4Type1Word_def, insertBeforeNth_def, insertAfterNth_def, insertAt_def,
      nthIndex_cons, countBeforeStar_def, starIndices_cons, starIndices_nil]
  have hsym₁ : (starMotzkinOfDyck (by decide) S₁.1.1).1 = buildL4Type1Word 1 4 M.1 := by
    dsimp only [S₁, dyckFourType1Equiv]
    exact congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 (by decide) _)
  have hsym₂ : (starMotzkinOfDyck (by decide) S₂.1.1).1 = buildL4Type1Word 1 3 M.1 := by
    dsimp only [S₂, dyckFourType1Equiv]
    exact congrArg Subtype.val (starMotzkinOfDyck_dyckOfStarMotzkin_t1 (by decide) _)
  have hx1_1 : x1Stat (by decide) S₁.1.1 = 1 := by
    rw [x1Stat_eq_xStat, xStat_def, hsym₁, hw₁, countBeforeStar_def]
    simp [starIndices_cons, starIndices_nil]
  have hy2_1 : y2Stat (by decide) S₁.1.1 = 2 := by
    rw [y2Stat_def, hsym₁, hw₁, countBeforeStar_def]
    simp [starIndices_cons, starIndices_nil]
  have hx1_2 : x1Stat (by decide) S₂.1.1 = 2 := by
    rw [x1Stat_eq_xStat, xStat_def, hsym₂, hw₂, countBeforeStar_def]
    simp [starIndices_cons, starIndices_nil]
  have hy2_2 : y2Stat (by decide) S₂.1.1 = 0 := by
    rw [y2Stat_def, hsym₂, hw₂, countBeforeStar_def]
    simp [starIndices_cons, starIndices_nil]
  exact ⟨M, S₁.1.1, S₂.1.1, rfl, hw₁, hw₂, rfl, rfl,
    S₁.1.2, S₁.1.2.lStat_eq, hx1_1, hy2_1, S₂.1.2, S₂.1.2.lStat_eq, hx1_2, hy2_2⟩

end Papers.arxiv_2205_09686
