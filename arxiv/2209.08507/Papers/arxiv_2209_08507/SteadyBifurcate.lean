module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507,
   https://arxiv.org/abs/2209.08507, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08507.Defs

import Mathlib.Tactic.FinCases

/-!
# Steady Words Are Bifurcate (Section 2.3)

This module formalizes Section 2.3 of Michał Dębski, Jarosław Grytczuk, and Bartłomiej Pawlik,
*"Extensions and reductions of square-free words"* (`arXiv:2209.08507`), under standard Lean
axioms: every steady word over an alphabet of cardinality at least `3` is bifurcate.

## Main declarations

* `Papers.arxiv_2209_08507.isSquareFree_extendAt_iff`: an extension `extendAt w j x` of a
  square-free word `w` is square-free iff no square infix overlaps the inserted position `j`.
* `Papers.arxiv_2209_08507.IsSteady.isBifurcate_of_length_le_three`: short steady words
  (`w.length ≤ 3`) over an alphabet with `3 ≤ ENat.card α` are bifurcate.
* `Papers.arxiv_2209_08507.isSquareFree_cons_second`,
  `Papers.arxiv_2209_08507.isSquareFree_concat_penultimate`: Case 1 (`j = 0` and `j = n`).
* `Papers.arxiv_2209_08507.isSquareFree_extendAt_one`,
  `Papers.arxiv_2209_08507.isSquareFree_extendAt_length_sub_one`: Case 2 (`j = 1` and
  `j = n - 1`).
* `Papers.arxiv_2209_08507.isSquareFree_extendAt_interior`: Case 3 (`2 ≤ j ≤ n - 2`),
  splitting into suffix `S_{n-j+1}(Z)`, prefix `P_{j+1}(Z)` (Subcase 1), prefix `P_{j+2}(Z)`
  (Subcase 2), prefix `P_{j+3}(Z)`, and squares containing `cbc` (Subcase 3).
* `Papers.arxiv_2209_08507.IsSteady.isBifurcate`,
  `Papers.arxiv_2209_08507.IsSteady.isBifurcateOver`: Theorem 3.
* `Papers.arxiv_2209_08507.IsSteady.not_isBifurcate_iff`: complete classification of steady
  non-bifurcate words over arbitrary alphabets (repairing line 219).

## Source correspondence

Corresponds to `Jumping_Thue_18.09_arxiv.tex` (`arXiv:2209.08507`,
lines 218–291):
* Line 219: `IsSteady.not_isBifurcate_iff` (sharp classification of steady non-bifurcate words).
* `\label{Theorem Steady-Bifurcate}`: `IsSteady.isBifurcate`, `IsSteady.isBifurcateOver`.

## Formalization notes

* Line 219 (`Jumping_Thue_18.09_arxiv.tex:219`): asserts that `1` over `{1}` is the *only*
  square-free word which is steady yet not bifurcate. Over `Fin 2`, `[0, 1]` and `[1, 0]` are also
  steady and not bifurcate (and over `Empty`, `[]` is steady and not bifurcate);
  `IsSteady.not_isBifurcate_iff` proves the complete sharp characterization.
-/

public section

namespace Papers.arxiv_2209_08507

section ExtensionCriterion

variable {α : Type*}

private lemma take_extendAt_le {w : List α} {j k : ℕ} (hk : k ≤ j) (hj : j ≤ w.length) (x : α) :
    (extendAt w j x).take k = w.take k := by
  rw [extendAt_apply, List.take_append, List.length_take_of_le hj,
    Nat.sub_eq_zero_of_le hk, List.take_zero, List.append_nil, List.take_take, min_eq_left hk]

private lemma drop_extendAt_gt {w : List α} {j k : ℕ} (hk : j < k) (hj : j ≤ w.length) (x : α) :
    (extendAt w j x).drop k = w.drop (k - 1) := by
  rw [extendAt_apply, List.drop_append, List.length_take_of_le hj]
  have h1 : (w.take j).drop k = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take_of_le hj]; omega)
  rw [h1, List.nil_append]
  cases hk_eq : k - j with
  | zero => omega
  | succ m =>
    rw [List.drop_succ_cons, List.drop_drop]
    congr 1
    omega

private lemma getElem_extendAt_lt {w : List α} {j i : ℕ} (hj : j ≤ w.length) (hij : i < j)
    (x : α) (hi : i < (extendAt w j x).length) : (extendAt w j x)[i] = w[i] := by
  simp only [extendAt_apply]
  rw [List.getElem_append_left (by simp [List.length_take_of_le hj, hij])]
  simp

private lemma getElem_extendAt_eq {w : List α} {j : ℕ} (hj : j ≤ w.length) (x : α)
    (h : j < (extendAt w j x).length) : (extendAt w j x)[j] = x := by
  simp only [extendAt_apply]
  rw [List.getElem_append_right (by simp [List.length_take_of_le hj])]
  simp [List.length_take_of_le hj]

private lemma getElem_extendAt_gt {w : List α} {j i : ℕ} (hj : j ≤ w.length) (hji : j < i)
    (x : α) (hi : i < (extendAt w j x).length) :
    (extendAt w j x)[i] = w[i - 1]'(by rw [length_extendAt hj] at hi; omega) := by
  have hi_len : i < w.length + 1 := by rwa [length_extendAt hj] at hi
  have hlen : (w.take j).length = j := List.length_take_of_le hj
  have hget := congrArg (·[i]?) (extendAt_apply w j x)
  rw [List.getElem?_eq_getElem hi, List.getElem?_append_right (by rw [hlen]; omega), hlen] at hget
  rcases Nat.exists_eq_add_of_lt hji with ⟨m, rfl⟩
  have hsub : j + m + 1 - j = m + 1 := by omega
  simp only [hsub, List.getElem?_cons_succ, List.getElem?_drop] at hget
  rw [List.getElem?_eq_getElem (by omega)] at hget
  have hidx : j + m + 1 - 1 = j + m := by omega
  simp_rw [hidx]
  exact Option.some.inj hget

private lemma getElem_eq_of_append {l u r y : List α} (h : l ++ (u ++ u) ++ r = y)
    {k : ℕ} (hk : k < u.length) (hlk : l.length + k < y.length)
    (hlku : l.length + u.length + k < y.length) :
    y[l.length + k] = u[k] ∧ y[l.length + u.length + k] = u[k] := by
  have h1 := congrArg (·[l.length + k]?) h
  have h2 := congrArg (·[l.length + u.length + k]?) h
  have ha1 : (l ++ (u ++ u) ++ r)[l.length + k]? = some u[k] := by
    rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have ha2 : (l ++ (u ++ u) ++ r)[l.length + u.length + k]? = some u[k] := by
    rw [List.append_assoc, List.getElem?_append_right (by omega),
      show l.length + u.length + k - l.length = u.length + k by omega]
    rw [List.getElem?_append_left (by simp only [List.length_append]; omega)]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_eq_getElem hk]
  rw [ha1, List.getElem?_eq_getElem hlk] at h1
  rw [ha2, List.getElem?_eq_getElem hlku] at h2
  exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩

/-- Helper lemma (Section 2.3, L229): if `w` is square-free and `j ≤ w.length`, then
`extendAt w j x` is square-free if and only if no square factor `u ++ u` (`u ≠ []`) appears
at an index range covering the inserted position `j` (i.e., `l.length ≤ j < l.length + 2 * |u|`).
-/
theorem isSquareFree_extendAt_iff {w : List α} (hw : w.IsSquareFree) {j : ℕ} (hj : j ≤ w.length)
    (x : α) :
    (extendAt w j x).IsSquareFree ↔
      ∀ l u r : List α, u ≠ [] → l ++ (u ++ u) ++ r = extendAt w j x →
        j < l.length ∨ l.length + 2 * u.length ≤ j := by
  constructor
  · intro hext l u r hu hlr
    exact False.elim (hext u hu ⟨l, r, hlr⟩)
  · intro hcand u hu ⟨l, r, hlr⟩
    rcases le_or_gt (l.length + 2 * u.length) j with hleft | hright
    · have htake : u ++ u <:+: w.take j := by
        have ht := congrArg (List.take j) hlr
        rw [take_extendAt_le le_rfl hj x] at ht
        have hlen_luu : (l ++ (u ++ u)).length ≤ j := by simp; omega
        rw [List.take_append, List.take_of_length_le hlen_luu] at ht
        rw [List.length_append] at hlen_luu
        exact ⟨l, r.take (j - (l.length + (u ++ u).length)), by
          simpa [List.append_assoc] using ht⟩
      exact hw.of_prefix (List.take_prefix j w) u hu htake
    · rcases le_or_gt (j + 1) l.length with hfar | hnear
      · have hdrop : u ++ u <:+: w.drop j := by
          have hd := congrArg (List.drop (j + 1)) hlr
          have hd_rhs : (extendAt w j x).drop (j + 1) = w.drop j := by
            rw [drop_extendAt_gt (Nat.lt_succ_self j) hj x, show j + 1 - 1 = j by omega]
          rw [hd_rhs, List.append_assoc, List.drop_append_of_le_length hfar] at hd
          exact ⟨l.drop (j + 1), r, by simpa [List.append_assoc] using hd⟩
        exact hw.of_suffix (List.drop_suffix j w) u hu hdrop
      · have hdisj := hcand l u r hu hlr
        omega

end ExtensionCriterion

section ShortWords

variable {α : Type*}

/-- Every steady word of length at most `3` over an alphabet `α` with `3 ≤ ENat.card α` is
bifurcate. -/
theorem IsSteady.isBifurcate_of_length_le_three (hα : 3 ≤ ENat.card α) {w : List α}
    (hw : IsSteady w) (hlen : w.length ≤ 3) : IsBifurcate w := by
  have hne : Nonempty α := (ENat.card_pos_iff_nonempty α).mp (lt_of_lt_of_le (by decide) hα)
  have hnt : Nontrivial α :=
    (ENat.one_lt_card_iff_nontrivial α).mp (lt_of_lt_of_le (by decide) hα)
  rw [isBifurcate_iff]
  refine ⟨hw.isSquareFree, fun i hi ↦ ?_⟩
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · obtain ⟨x⟩ := hne
    exact ⟨x, by
      have hi0 : i = 0 := by simp only [List.length_nil, Nat.le_zero] at hi; exact hi
      subst hi0
      rw [extendAt_apply, List.take_zero, List.drop_zero, List.nil_append]
      exact List.isSquareFree_singleton x⟩
  · obtain ⟨x, hxa⟩ := exists_ne a
    have hi01 : i = 0 ∨ i = 1 := by simp only [List.length_singleton] at hi; omega
    rcases hi01 with rfl | rfl
    · exact ⟨x, by
        rw [extendAt_apply, List.take_zero, List.drop_zero, List.nil_append,
          List.isSquareFree_pair_iff]
        exact hxa⟩
    · exact ⟨x, by
        have hdrop1 : ([a] : List α).drop 1 = [] := rfl
        have htake1 : ([a] : List α).take 1 = [a] := rfl
        rw [extendAt_apply, htake1, hdrop1, List.singleton_append, List.isSquareFree_pair_iff]
        exact hxa.symm⟩
  · have hab : a ≠ b := hw.isSquareFree.ne_getElem_succ 0 (by simp)
    obtain ⟨x, hxa, hxb⟩ := ENat.exists_ne_ne_of_three_le hα a b
    have hsf3 : ∀ u v y : α, u ≠ v → u ≠ y → v ≠ y → ([u, v, y] : List α).IsSquareFree := by
      intro u v y huv huy hvy
      rw [List.isSquareFree_iff_forall_slice]
      intro p m hm hpm
      have hm1 : m = 1 := by simp at hpm; omega
      subst hm1
      have hp : p = 0 ∨ p = 1 := by simp at hpm; omega
      rcases hp with rfl | rfl <;> simp [huv, hvy]
    have hi012 : i = 0 ∨ i = 1 ∨ i = 2 := by
      simp only [List.length_cons, List.length_nil] at hi; omega
    rcases hi012 with rfl | rfl | rfl
    · exact ⟨x, by simpa [extendAt_apply] using hsf3 x a b hxa hxb hab⟩
    · exact ⟨x, by simpa [extendAt_apply] using hsf3 a x b hxa.symm hab hxb⟩
    · exact ⟨x, by simpa [extendAt_apply] using hsf3 a b x hab hxa.symm hxb.symm⟩
  · have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
    subst hrest
    have hab : a ≠ b := hw.isSquareFree.ne_getElem_succ 0 (by simp)
    have hbc : b ≠ c := hw.isSquareFree.ne_getElem_succ 1 (by simp)
    have hac : a ≠ c := hw.ne_getElem_add_two (i := 0) (by simp)
    have hsf_xyxz : ∀ u v y z : α, u ≠ v → u ≠ z → v ≠ z → u = y →
        ([u, v, y, z] : List α).IsSquareFree := by
      rintro u v _ z huv huz hvz rfl
      rw [List.isSquareFree_iff_forall_slice]
      intro p m hm hpm
      have hm12 : m = 1 ∨ m = 2 := by simp at hpm; omega
      rcases hm12 with rfl | rfl
      · have hp : p = 0 ∨ p = 1 ∨ p = 2 := by simp at hpm; omega
        rcases hp with rfl | rfl | rfl <;> simp [huv, huv.symm, huz]
      · have hp : p = 0 := by simp at hpm; omega
        subst hp
        simp [hvz]
    have hsf_zxyx : ∀ z u v y : α, u ≠ v → z ≠ u → z ≠ v → u = y →
        ([z, u, v, y] : List α).IsSquareFree := by
      rintro z u v _ huv hzu hzv rfl
      rw [List.isSquareFree_iff_forall_slice]
      intro p m hm hpm
      have hm12 : m = 1 ∨ m = 2 := by simp at hpm; omega
      rcases hm12 with rfl | rfl
      · have hp : p = 0 ∨ p = 1 ∨ p = 2 := by simp at hpm; omega
        rcases hp with rfl | rfl | rfl <;> simp [hzu, huv, huv.symm]
      · have hp : p = 0 := by simp at hpm; omega
        subst hp
        simp [hzv]
    have hi03 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      simp only [List.length_cons, List.length_nil] at hi; omega
    rcases hi03 with rfl | rfl | rfl | rfl
    · exact ⟨b, by simpa [extendAt_apply] using hsf_xyxz b a b c hab.symm hbc hac rfl⟩
    · exact ⟨c, by simpa [extendAt_apply] using hsf_zxyx a c b c hbc.symm hac hab rfl⟩
    · exact ⟨a, by simpa [extendAt_apply] using hsf_xyxz a b a c hab hac hbc rfl⟩
    · exact ⟨b, by simpa [extendAt_apply] using hsf_zxyx a b c b hbc hab hac rfl⟩

end ShortWords

section CaseOneAndTwo

variable {α : Type*}

private lemma no_palindromic_three_at_positive {w : List α} (hw : IsSteady w) {x : α} :
    ∀ k : ℕ, (hk : k + 2 < (x :: w).length) → (x :: w)[k] = (x :: w)[k + 2] → k = 0 := by
  intro k hk heq
  rcases k with _ | k
  · rfl
  · exfalso
    have hk_w : k + 2 < w.length := by simp only [List.length_cons] at hk; omega
    have hneq := hw.ne_getElem_add_two (i := k) hk_w
    simp only [List.getElem_cons_succ] at heq
    exact hneq heq

/-- **Case 1 (`j = 0`, L230–235)**: inserting `w[1]` at the beginning of any steady word `w` of
length at least `2` produces a square-free word. (Note that length `≥ 2` is used in Case 3, L255,
when applying Case 1 to `S_{n - j}(W)`.) -/
theorem isSquareFree_cons_second {w : List α} (hw : IsSteady w) (hlen : 2 ≤ w.length) :
    (extendAt w 0 w[1]).IsSquareFree := by
  have h01 : w[0] ≠ w[1] := hw.isSquareFree.ne_getElem_succ 0 (by omega)
  let y := w[1] :: w
  have hy_eq : extendAt w 0 w[1] = y := by
    rw [extendAt_apply, List.take_zero, List.drop_zero, List.nil_append]
  rw [isSquareFree_extendAt_iff hw.isSquareFree (Nat.zero_le _) w[1]]
  intro l u r hu hlr
  rw [hy_eq] at hlr
  by_contra! hnot
  have hl0 : l = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hl0
  rw [List.nil_append] at hlr
  have hlen_u : u.length ≥ 1 := List.length_pos_of_ne_nil hu
  have h2u : 2 * u.length ≤ y.length := by
    have := congrArg List.length hlr
    simp only [List.length_append] at this
    omega
  have hy_len : y.length = w.length + 1 := by simp [y]
  rcases Nat.lt_trichotomy u.length 2 with hlt2 | heq2 | hgt2
  · have hu1 : u.length = 1 := by omega
    obtain ⟨hy0, hy1⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 0) (by omega)
      (by simp; omega) (by simp; omega)
    simp only [List.length_nil, zero_add, hu1] at hy0 hy1
    exact h01.symm (by simpa [y] using hy0.trans hy1.symm)
  · have h3w : 3 ≤ w.length := by omega
    obtain ⟨hy1, hy3⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 1) (by omega)
      (by simp; omega) (by simp; omega)
    simp only [List.length_nil, zero_add, heq2] at hy1 hy3
    exact hw.ne_getElem_add_two (i := 0) (by omega) (by simpa [y] using hy1.trans hy3.symm)
  · have hu3 : 3 ≤ u.length := hgt2
    have hm_len : u.length + 2 < y.length := by omega
    obtain ⟨hy0, hyu0⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 0) (by omega)
      (by simp; omega) (by simp; omega)
    obtain ⟨hy2, hyu2⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 2) (by omega)
      (by simp; omega) (by simp; omega)
    simp only [List.length_nil, zero_add, add_zero] at hy0 hyu0 hy2 hyu2
    have hm0 : y[0] = y[2] := by simp [y]
    have hy_eq2 : y[u.length] = y[u.length + 2] := by
      rw [hyu0, ← hy0, hm0, hy2, ← hyu2]
    have h0 := no_palindromic_three_at_positive hw u.length hm_len hy_eq2
    omega

/-- **Case 1 (`j = n`, L236)**: appending `w[w.length - 2]` at the end of any steady word `w`
of length at least `2` produces a square-free word. -/
theorem isSquareFree_concat_penultimate {w : List α} (hw : IsSteady w) (hlen : 2 ≤ w.length) :
    (extendAt w w.length w[w.length - 2]).IsSquareFree := by
  have hrev_len : 2 ≤ w.reverse.length := by simpa using hlen
  have hrev_sf := isSquareFree_cons_second hw.reverse hrev_len
  have hrev_elem : w.reverse[1] = w[w.length - 2] := by
    rw [List.getElem_reverse (by simp; omega)]
    have hsub : w.length - 1 - 1 = w.length - 2 := by omega
    simp_rw [hsub]
  have heq :
      (extendAt w.reverse 0 w.reverse[1]).reverse = extendAt w w.length w[w.length - 2] := by
    rw [extendAt_apply, List.take_zero, List.drop_zero, List.nil_append, List.reverse_cons,
      extendAt_apply, List.take_length, List.drop_length, List.reverse_reverse, hrev_elem]
  rw [← heq, List.isSquareFree_reverse_iff]
  exact hrev_sf

/-- **Case 2 (`j = 1`, L237–242)**: inserting `w[2]` at position `1` of any steady word `w` of
length at least `4` produces a square-free word `w[0] :: w[2] :: w.drop 1`. -/
theorem isSquareFree_extendAt_one {w : List α} (hw : IsSteady w) (hlen : 4 ≤ w.length) :
    (extendAt w 1 w[2]).IsSquareFree := by
  let y := extendAt w 1 w[2]
  have hy_len : y.length = w.length + 1 := length_extendAt (by omega) _
  have h02 : w[0] ≠ w[2] := hw.ne_getElem_add_two (i := 0) (by omega)
  have hy0 : y[0] = w[0] := getElem_extendAt_lt (by omega) (by omega) _ (by rw [hy_len]; omega)
  have hy1 : y[1] = w[2] := getElem_extendAt_eq (by omega) _ (by rw [hy_len]; omega)
  have hy2 : y[2] = w[1] := getElem_extendAt_gt (by omega) (by omega) _ (by rw [hy_len]; omega)
  have hy3 : y[3] = w[2] := getElem_extendAt_gt (by omega) (by omega) _ (by rw [hy_len]; omega)
  have hdrop1_len : 1 < (w.drop 1).length := by rw [List.length_drop]; omega
  have hy_drop1 : y.drop 1 = extendAt (w.drop 1) 0 (w.drop 1)[1] := by
    have hlen1 : (w.take 1).length = 1 := List.length_take_of_le (by omega)
    dsimp only [y]
    rw [extendAt_apply, extendAt_apply, List.take_zero, List.drop_zero, List.nil_append,
      List.drop_append, hlen1, List.drop_of_length_le hlen1.le, Nat.sub_self, List.drop_zero,
      List.nil_append, List.getElem_drop]
  have hy_drop1_sf : (y.drop 1).IsSquareFree := by
    rw [hy_drop1]
    exact isSquareFree_cons_second (hw.of_suffix (List.drop_suffix 1 w))
      (by rw [List.length_drop]; omega)
  have hy_palin : ∀ k : ℕ, (hk : k + 2 < y.length) → y[k] = y[k + 2] → k = 1 := by
    intro k hk heq
    rcases k with _ | _ | k
    · exfalso; rw [hy0, hy2] at heq; exact hw.isSquareFree.ne_getElem_succ 0 (by omega) heq
    · rfl
    · exfalso
      have hk_w : k + 1 + 2 < w.length := by rw [hy_len] at hk; omega
      have h1 : y[k + 2] = w[k + 1] :=
        getElem_extendAt_gt (by omega) (by omega) _ (by rw [hy_len]; omega)
      have h2 : y[k + 4] = w[k + 3] :=
        getElem_extendAt_gt (by omega) (by omega) _ (by rw [hy_len]; omega)
      rw [h1, h2] at heq
      exact hw.ne_getElem_add_two (i := k + 1) hk_w heq
  rw [isSquareFree_extendAt_iff hw.isSquareFree (by omega) w[2]]
  intro l u r hu hlr
  change l ++ (u ++ u) ++ r = y at hlr
  by_contra! hnot
  have hl01 : l.length = 0 ∨ l.length = 1 := by omega
  rcases hl01 with hl0 | hl1
  · have hl_nil : l = [] := List.eq_nil_of_length_eq_zero hl0
    subst hl_nil
    rw [List.nil_append] at hlr
    have hlen_u : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have h2u_pos : 2 ≤ 2 * u.length := by simp at hnot; omega
    have h2u_le : 2 * u.length ≤ y.length := by
      have := congrArg List.length hlr
      simp only [List.length_append] at this
      omega
    rcases Nat.lt_trichotomy u.length 2 with hlt2 | heq2 | hgt2
    · have hu1 : u.length = 1 := by omega
      obtain ⟨hy0', hy1'⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 0)
        (by omega) (by rw [hy_len]; omega) (by rw [hy_len]; omega)
      simp only [List.length_nil, zero_add, hu1] at hy0' hy1'
      rw [hy0] at hy0'
      rw [hy1] at hy1'
      exact h02 (hy0'.trans hy1'.symm)
    · obtain ⟨hy0', hy2'⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 0)
        (by omega) (by rw [hy_len]; omega) (by rw [hy_len]; omega)
      simp only [List.length_nil, zero_add, heq2, add_zero] at hy0' hy2'
      rw [hy0] at hy0'
      rw [hy2] at hy2'
      exact hw.isSquareFree.ne_getElem_succ 0 (by omega) (hy0'.trans hy2'.symm)
    · rcases eq_or_lt_of_le (show 3 ≤ u.length from hgt2) with hu3 | hu4
      · obtain ⟨hy0', hy3'⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 0)
          (by omega) (by rw [hy_len]; omega) (by rw [hy_len]; omega)
        simp only [List.length_nil, zero_add, ← hu3, add_zero] at hy0' hy3'
        rw [hy0] at hy0'
        rw [hy3] at hy3'
        exact h02 (hy0'.trans hy3'.symm)
      · have hm_len : u.length + 3 < y.length := by omega
        obtain ⟨hy1', hyu1'⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 1)
          (by omega) (by rw [hy_len]; omega) (by rw [hy_len]; omega)
        obtain ⟨hy3', hyu3'⟩ := getElem_eq_of_append (l := []) (by simpa using hlr) (k := 3)
          (by omega) (by rw [hy_len]; omega) (by rw [hy_len]; omega)
        simp only [List.length_nil, zero_add] at hy1' hyu1' hy3' hyu3'
        have h13_y : y[1] = y[3] := by rw [hy1, hy3]
        have hy_eq : y[u.length + 1] = y[u.length + 3] := by
          rw [hyu1', ← hy1', h13_y, hy3', ← hyu3']
        have h1 := hy_palin (u.length + 1) hm_len hy_eq
        omega
  · have hd := congrArg (List.drop 1) hlr
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append] at hd
    exact hy_drop1_sf u hu ⟨[], r, by simpa using hd⟩

/-- **Case 2 (`j = n - 1`, L243)**: inserting `w[w.length - 3]` at position `w.length - 1` of
any steady word `w` of length at least `4` produces a square-free word. -/
theorem isSquareFree_extendAt_length_sub_one {w : List α} (hw : IsSteady w)
    (hlen : 4 ≤ w.length) :
    (extendAt w (w.length - 1) w[w.length - 3]).IsSquareFree := by
  have hrev_len : 4 ≤ w.reverse.length := by simpa using hlen
  have hrev_sf := isSquareFree_extendAt_one hw.reverse hrev_len
  have hrev_elem : w.reverse[2] = w[w.length - 3] := by
    rw [List.getElem_reverse (by simp; omega)]
    have hsub : w.length - 1 - 2 = w.length - 3 := by omega
    simp_rw [hsub]
  have heq : (extendAt w.reverse 1 w.reverse[2]).reverse =
      extendAt w (w.length - 1) w[w.length - 3] := by
    have htake : (w.reverse.take 1).reverse = w.drop (w.length - 1) := by
      rw [List.take_reverse, List.reverse_reverse]
    have hdrop : (w.reverse.drop 1).reverse = w.take (w.length - 1) := by
      rw [List.drop_reverse, List.reverse_reverse]
    rw [extendAt_apply, extendAt_apply, List.reverse_append, List.reverse_cons, htake, hdrop,
      hrev_elem]
    simp [List.append_assoc]
  rw [← heq, List.isSquareFree_reverse_iff]
  exact hrev_sf

end CaseOneAndTwo

section CaseThree

variable {α : Type*}

private lemma infix_of_append_cons {v w : List α} {a : α} {r₀ : α} {r' l₀ : List α}
    (h : l₀ ++ v ++ (r₀ :: r') = w ++ [a]) : v <:+: w := by
  have hd := congrArg List.dropLast h
  rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_concat] at hd
  exact ⟨l₀, (r₀ :: r').dropLast, by simpa [List.append_assoc] using hd⟩

private lemma reduceAt_append_cons_eq (a b : List α) (x : α) :
    reduceAt (a ++ x :: b) a.length = a ++ b := by
  rw [reduceAt_eq_take_append_drop, List.take_left, List.drop_append,
    List.drop_of_length_le (Nat.le_succ _), List.nil_append,
    show a.length + 1 - a.length = 1 by omega]
  rfl

/-- **Case 3 suffix step (L255)**: for `j + 2 ≤ w.length`, the suffix
`(extendAt w j w[j + 1]).drop j` equals `extendAt (w.drop j) 0 (w.drop j)[1]` and is
square-free by Case 1. -/
theorem isSquareFree_drop_extendAt_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hjn : j + 2 ≤ w.length) : ((extendAt w j w[j + 1]).drop j).IsSquareFree := by
  have hlen_take : (w.take j).length = j := List.length_take_of_le (by omega)
  have hlen_drop : 2 ≤ (w.drop j).length := by rw [List.length_drop]; omega
  have hdrop_eq : (extendAt w j w[j + 1]).drop j = extendAt (w.drop j) 0 (w.drop j)[1] := by
    rw [extendAt_apply, List.drop_append, hlen_take, List.drop_of_length_le hlen_take.le,
      Nat.sub_self, List.drop_zero, List.nil_append, extendAt_apply, List.take_zero,
      List.drop_zero, List.nil_append, List.getElem_drop]
  rw [hdrop_eq]
  exact isSquareFree_cons_second (hw.of_suffix (List.drop_suffix j w)) hlen_drop

/-- **Case 3, Subcase 1 (L259–265)**: `(extendAt w j w[j + 1]).take (j + 1)` is square-free. -/
theorem isSquareFree_take_one_extendAt_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j + 2 ≤ w.length) :
    ((extendAt w j w[j + 1]).take (j + 1)).IsSquareFree := by
  have hlen_take : (w.take j).length = j := List.length_take_of_le (by omega)
  have htake_eq : (extendAt w j w[j + 1]).take (j + 1) = w.take j ++ [w[j + 1]] := by
    rw [extendAt_apply, List.take_append, List.take_of_length_le (by rw [hlen_take]; omega),
      hlen_take, Nat.add_sub_cancel_left]
    rfl
  rw [htake_eq]
  intro u hu ⟨l, r, hlr⟩
  have hpref : (w.take j).IsSquareFree := (hw.of_prefix (List.take_prefix j w)).isSquareFree
  rcases r with _ | ⟨r₀, r'⟩
  · rw [List.append_nil] at hlr
    have hpos_u : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    rcases eq_or_lt_of_le hpos_u with hu1 | hu2
    · obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp hu1.symm
      have hlen_l : l.length = j - 1 := by
        have := congrArg List.length hlr
        simp only [List.length_append, List.length_cons, List.length_nil, hlen_take] at this
        omega
      have hlr' : l ++ ([c] ++ [c]) ++ [] = w.take j ++ [w[j + 1]] := by
        simpa [List.append_assoc] using hlr
      obtain ⟨h0, h1⟩ := getElem_eq_of_append hlr' (k := 0) (by simp)
        (by simp; omega) (by simp; omega)
      simp only [add_zero] at h0 h1
      have hw0 : (w.take j ++ [w[j + 1]])[l.length]'(by simp [hlen_take]; omega) =
          w[j - 1]'(by omega) := by
        rw [List.getElem_append_left (by rw [hlen_take]; omega), List.getElem_take]
        simp_rw [hlen_l]
      have hw1 : (w.take j ++ [w[j + 1]])[l.length + [c].length]'(by simp [hlen_take]; omega) =
          w[j + 1] := by
        rw [List.getElem_append_right (by rw [hlen_take]; omega)]
        simp [hlen_take, hlen_l]
      have heq_w : w[j - 1] = w[j + 1] := hw0.symm.trans (h0.trans (h1.symm.trans hw1))
      have hidx : j - 1 + 2 = j + 1 := by omega
      simp_rw [← hidx] at heq_w
      exact hw.ne_getElem_add_two (i := j - 1) (by omega) heq_w
    · let u' := u.dropLast
      have hu'_len : u'.length = u.length - 1 := by simp [u']
      have hu'_ne : u' ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hu_eq : u = u' ++ [u.getLast hu] := (List.dropLast_append_getLast hu).symm
      rw [hu_eq] at hlr
      have hconcat : (l ++ u' ++ [u.getLast hu] ++ u') ++ [u.getLast hu] =
          w.take j ++ [w[j + 1]] := by
        simpa [List.append_assoc] using hlr
      have hdrop := congrArg List.dropLast hconcat
      rw [List.dropLast_concat, List.dropLast_concat] at hdrop
      have hred_idx : l.length + u'.length < (w.take j).length := by
        have := congrArg List.length hdrop
        simp only [List.length_append, List.length_cons, List.length_nil] at this
        rw [← this]
        omega
      have hred_sq : (u' ++ u') <:+: reduceAt (w.take j) (l.length + u'.length) := by
        refine ⟨l, [], ?_⟩
        rw [reduceAt_eq_take_append_drop, ← hdrop]
        have hlen_lu' : (l ++ u').length = l.length + u'.length := List.length_append
        have ht : (l ++ u' ++ [u.getLast hu] ++ u').take (l.length + u'.length) = l ++ u' := by
          rw [List.append_assoc (l ++ u') [u.getLast hu] u', List.take_append, hlen_lu',
            Nat.sub_self, List.take_zero, List.append_nil, List.take_of_length_le hlen_lu'.le]
        have hd : (l ++ u' ++ [u.getLast hu] ++ u').drop (l.length + u'.length + 1) = u' := by
          rw [List.append_assoc (l ++ u') [u.getLast hu] u', List.drop_append, hlen_lu',
            List.drop_of_length_le (by omega), List.nil_append, Nat.add_sub_cancel_left]
          rfl
        rw [ht, hd, List.append_nil, List.append_assoc]
      exact (hw.of_prefix (List.take_prefix j w)).isSquareFree_reduceAt hred_idx u' hu'_ne hred_sq
  · exact hpref u hu (infix_of_append_cons (r₀ := r₀) (r' := r') (a := w[j + 1]) hlr)

/-- **Case 3, Subcase 2 (L267–275)**: `(extendAt w j w[j + 1]).take (j + 2)` is square-free. -/
theorem isSquareFree_take_two_extendAt_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j + 2 ≤ w.length) :
    ((extendAt w j w[j + 1]).take (j + 2)).IsSquareFree := by
  have hlen_take : (w.take j).length = j := List.length_take_of_le (by omega)
  have htake1 : (extendAt w j w[j + 1]).take (j + 1) = w.take j ++ [w[j + 1]] := by
    rw [extendAt_apply, List.take_append, List.take_of_length_le (by rw [hlen_take]; omega),
      hlen_take, Nat.add_sub_cancel_left]
    rfl
  have htake2 : (extendAt w j w[j + 1]).take (j + 2) = w.take j ++ [w[j + 1], w[j]] := by
    have hdropj : w.drop j = w[j] :: w.drop (j + 1) := List.drop_eq_getElem_cons (by omega)
    rw [extendAt_apply, List.take_append, List.take_of_length_le (by rw [hlen_take]; omega),
      hlen_take, show j + 2 - j = 2 by omega, hdropj]
    rfl
  rw [htake2]
  intro u hu ⟨l, r, hlr⟩
  have hsub1 := isSquareFree_take_one_extendAt_interior hw hj2 hjn
  rw [htake1] at hsub1
  rcases r with _ | ⟨r₀, r'⟩
  · rw [List.append_nil] at hlr
    have hpos_u : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    rcases eq_or_lt_of_le hpos_u with hu1 | hu2
    · obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp hu1.symm
      have hlen_l : l.length = j := by
        have := congrArg List.length hlr
        simp only [List.length_append, List.length_cons, List.length_nil, hlen_take] at this
        omega
      have hlr' : l ++ ([d] ++ [d]) ++ [] = w.take j ++ [w[j + 1], w[j]] := by
        simpa [List.append_assoc] using hlr
      obtain ⟨h0, h1⟩ := getElem_eq_of_append hlr' (k := 0) (by simp)
        (by simp; omega) (by simp; omega)
      simp only [add_zero] at h0 h1
      have hw0 : (w.take j ++ [w[j + 1], w[j]])[l.length]'(by simp [hlen_take]; omega) =
          w[j + 1] := by
        rw [List.getElem_append_right (by rw [hlen_take]; omega)]
        simp [hlen_take, hlen_l]
      have hw1 :
          (w.take j ++ [w[j + 1], w[j]])[l.length + [d].length]'(by simp [hlen_take]; omega) =
            w[j] := by
        rw [List.getElem_append_right (by rw [hlen_take]; omega)]
        simp [hlen_take, hlen_l]
      exact hw.isSquareFree.ne_getElem_succ j (by omega)
        (hw1.symm.trans (h1.trans (h0.symm.trans hw0)))
    · let u' := u.dropLast
      let B := u'.dropLast
      have hu'_ne : u' ≠ [] := List.ne_nil_of_length_pos (by simp [u']; omega)
      have hB_len : B.length = u.length - 2 := by simp [B, u']; omega
      have hu_eq : u = B ++ [u'.getLast hu'_ne, u.getLast hu] := by
        have h1 : u = u' ++ [u.getLast hu] := (List.dropLast_append_getLast hu).symm
        have h2 : u' = B ++ [u'.getLast hu'_ne] := (List.dropLast_append_getLast hu'_ne).symm
        calc u = u' ++ [u.getLast hu] := h1
          _ = (B ++ [u'.getLast hu'_ne]) ++ [u.getLast hu] := by rw [← h2]
          _ = B ++ [u'.getLast hu'_ne, u.getLast hu] := by simp [List.append_assoc]
      have hconcat : (l ++ B ++ [u'.getLast hu'_ne, u.getLast hu] ++ B) ++
          [u'.getLast hu'_ne, u.getLast hu] = w.take j ++ [w[j + 1], w[j]] := by
        calc (l ++ B ++ [u'.getLast hu'_ne, u.getLast hu] ++ B) ++
              [u'.getLast hu'_ne, u.getLast hu]
            = l ++ ((B ++ [u'.getLast hu'_ne, u.getLast hu]) ++
                (B ++ [u'.getLast hu'_ne, u.getLast hu])) := by simp [List.append_assoc]
          _ = l ++ (u ++ u) := by simp [← hu_eq]
          _ = w.take j ++ [w[j + 1], w[j]] := hlr
      have hlen_u : u.length = B.length + 2 := by omega
      have hlen_left : (l ++ B ++ [u'.getLast hu'_ne, u.getLast hu] ++ B).length =
          (w.take j).length := by
        have hlen_hlr := congrArg List.length hlr
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen_hlr ⊢
        omega
      have hpair := List.append_inj hconcat hlen_left
      have hwj : w.take j = l ++ B ++ [u'.getLast hu'_ne, u.getLast hu] ++ B := hpair.1.symm
      have hcb : [u'.getLast hu'_ne, u.getLast hu] = [w[j + 1], w[j]] := hpair.2
      simp only [List.cons.injEq, and_true] at hcb
      rcases hcb with ⟨hc, hb⟩
      have hwj1 : w.take (j + 1) = w.take j ++ [w[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
      rw [hwj, hc, hb] at hwj1
      let v := B ++ [w[j]]
      have hv_ne : v ≠ [] := List.append_ne_nil_of_right_ne_nil B (List.cons_ne_nil _ _)
      have hred_idx : l.length + B.length < (w.take (j + 1)).length := by
        rw [hwj1]; simp
      have hred_sq : (v ++ v) <:+: reduceAt (w.take (j + 1)) (l.length + B.length) := by
        refine ⟨l, [], ?_⟩
        rw [reduceAt_eq_take_append_drop, hwj1]
        have hlen_lB : (l ++ B).length = l.length + B.length := List.length_append
        have hassoc : (l ++ B ++ [w[j + 1], w[j]] ++ B) ++ [w[j]] =
            (l ++ B) ++ ([w[j + 1]] ++ (w[j] :: (B ++ [w[j]]))) := by
          simp [List.append_assoc]
        rw [hassoc]
        have ht : ((l ++ B) ++ ([w[j + 1]] ++ (w[j] :: (B ++ [w[j]])))).take
            (l.length + B.length) = l ++ B := by
          rw [List.take_append, hlen_lB, Nat.sub_self, List.take_zero, List.append_nil,
            List.take_of_length_le hlen_lB.le]
        have hd : ((l ++ B) ++ ([w[j + 1]] ++ (w[j] :: (B ++ [w[j]])))).drop
            (l.length + B.length + 1) = w[j] :: (B ++ [w[j]]) := by
          rw [List.drop_append, hlen_lB, List.drop_of_length_le (by omega), List.nil_append,
            Nat.add_sub_cancel_left]
          rfl
        rw [ht, hd, List.append_nil]
        simp [v, List.append_assoc]
      exact (hw.of_prefix (List.take_prefix (j + 1) w)).isSquareFree_reduceAt hred_idx v hv_ne
        hred_sq
  · have hinf : (u ++ u) <:+: w.take j ++ [w[j + 1]] := by
      have hd := congrArg List.dropLast hlr
      rw [List.dropLast_append_of_ne_nil (by simp)] at hd
      have hrhs : (w.take j ++ [w[j + 1], w[j]]).dropLast = w.take j ++ [w[j + 1]] := by
        rw [show ([w[j + 1], w[j]] : List α) = [w[j + 1]] ++ [w[j]] from rfl,
          ← List.append_assoc, List.dropLast_concat]
      rw [hrhs] at hd
      exact ⟨l, (r₀ :: r').dropLast, by simpa [List.append_assoc] using hd⟩
    exact hsub1 u hu hinf

private lemma cbc_unique_at_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hjn : j + 2 ≤ w.length) {k : ℕ} (hk : k + 2 < (extendAt w j w[j + 1]).length)
    (h0 : (extendAt w j w[j + 1])[k] = w[j + 1])
    (h1 : (extendAt w j w[j + 1])[k + 1] = w[j])
    (h2 : (extendAt w j w[j + 1])[k + 2] = w[j + 1]) : k = j := by
  have hjw : j ≤ w.length := by omega
  have hlen : (extendAt w j w[j + 1]).length = w.length + 1 := length_extendAt hjw _
  rcases Nat.lt_trichotomy (k + 2) j with hlt | heq | hgt
  · have hget0 : (extendAt w j w[j + 1])[k] = w[k] :=
      getElem_extendAt_lt hjw (by omega) _ (by omega)
    have hget2 : (extendAt w j w[j + 1])[k + 2] = w[k + 2] :=
      getElem_extendAt_lt hjw (by omega) _ hk
    rw [hget0] at h0
    rw [hget2] at h2
    exact False.elim (hw.ne_getElem_add_two (i := k) (by omega) (h0.trans h2.symm))
  · exfalso
    have hget1 : (extendAt w j w[j + 1])[k + 1] = w[k + 1] :=
      getElem_extendAt_lt hjw (by omega) _ (by omega)
    rw [hget1] at h1
    have hneq := hw.isSquareFree.ne_getElem_succ (k + 1) (by omega)
    have hw_eq : w[k + 1 + 1]'(by omega) = w[j] := by
      have hk1 : k + 1 + 1 = j := by omega
      simp_rw [hk1]
    exact hneq (h1.trans hw_eq.symm)
  · rcases eq_or_lt_of_le (show j + 1 ≤ k + 2 from hgt) with hj_eq | hgt'
    · exfalso
      have hget1 : (extendAt w j w[j + 1])[k + 1] = w[j + 1] := by
        have hk1 : k + 1 = j := by omega
        simp_rw [hk1]
        exact getElem_extendAt_eq hjw _ (by omega)
      rw [hget1] at h1
      exact hw.isSquareFree.ne_getElem_succ j (by omega) h1.symm
    · rcases eq_or_lt_of_le (show j ≤ k from by omega) with hkj | hkj_gt
      · exact hkj.symm
      · exfalso
        have hget0 : (extendAt w j w[j + 1])[k] = w[k - 1]'(by rw [hlen] at hk; omega) :=
          getElem_extendAt_gt hjw hkj_gt _ (by omega)
        have hget2 : (extendAt w j w[j + 1])[k + 2] = w[k + 1]'(by rw [hlen] at hk; omega) :=
          getElem_extendAt_gt hjw (by omega) _ hk
        rw [hget0] at h0
        rw [hget2] at h2
        have hk_w : k - 1 + 2 < w.length := by rw [hlen] at hk; omega
        have hneq := hw.ne_getElem_add_two (i := k - 1) hk_w
        have hidx : k - 1 + 2 = k + 1 := by omega
        have heq_w : w[k - 1] = w[k - 1 + 2] := by
          rw [h0, ← h2]
          simp_rw [hidx]
        exact hneq heq_w

/-- **Case 3 prefix `P_{j+3}(Z)` (L257)**: `(extendAt w j w[j + 1]).take (j + 3)` is
square-free. -/
theorem isSquareFree_take_three_extendAt_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j + 2 ≤ w.length) :
    ((extendAt w j w[j + 1]).take (j + 3)).IsSquareFree := by
  let Z := extendAt w j w[j + 1]
  have hZ_len : Z.length = w.length + 1 := length_extendAt (by omega) _
  have htake3_len : (Z.take (j + 3)).length = j + 3 :=
    List.length_take_of_le (by rw [hZ_len]; omega)
  have hZ_j : Z[j] = w[j + 1] := getElem_extendAt_eq (by omega) _ (by rw [hZ_len]; omega)
  have hZ_j1 : Z[j + 1] = w[j] :=
    getElem_extendAt_gt (by omega) (by omega) _ (by rw [hZ_len]; omega)
  have hZ_j2 : Z[j + 2] = w[j + 1] :=
    getElem_extendAt_gt (by omega) (by omega) _ (by rw [hZ_len]; omega)
  have hsub2 := isSquareFree_take_two_extendAt_interior hw hj2 hjn
  intro u hu ⟨l, r, hlr⟩
  rcases r with _ | ⟨r₀, r'⟩
  · rw [List.append_nil] at hlr
    have hZ_pref : l ++ (u ++ u) ++ Z.drop (j + 3) = Z := by
      calc l ++ (u ++ u) ++ Z.drop (j + 3)
          = Z.take (j + 3) ++ Z.drop (j + 3) := by rw [← hlr]
        _ = Z := List.take_append_drop (j + 3) Z
    have hlen_luu : l.length + 2 * u.length = j + 3 := by
      have := congrArg List.length hlr
      simp only [List.length_append] at this
      change l.length + (u.length + u.length) = (Z.take (j + 3)).length at this
      omega
    have hpos_u : 1 ≤ u.length := List.length_pos_of_ne_nil hu
    have hlr' : l ++ (u ++ u) ++ [] = Z.take (j + 3) := by
      rw [List.append_nil]; exact hlr
    rcases Nat.lt_trichotomy u.length 3 with hlt3 | heq3 | hgt3
    · have hu12 : u.length = 1 ∨ u.length = 2 := by omega
      rcases hu12 with hu1 | hu2
      · obtain ⟨hz1, hz2⟩ := getElem_eq_of_append hlr' (k := 0)
          (by omega) (by rw [htake3_len]; omega) (by rw [htake3_len]; omega)
        simp only [hu1, List.getElem_take] at hz1 hz2
        have hidx1 : l.length + 0 = j + 1 := by omega
        have hidx2 : l.length + 1 + 0 = j + 2 := by omega
        rw [show Z[l.length + 0]'(by rw [hZ_len]; omega) = Z[j + 1] by simp [hidx1]] at hz1
        rw [show Z[l.length + 1 + 0]'(by rw [hZ_len]; omega) = Z[j + 2] by simp [hidx2]] at hz2
        rw [hZ_j1] at hz1
        rw [hZ_j2] at hz2
        exact hw.isSquareFree.ne_getElem_succ j (by omega) (hz1.trans hz2.symm)
      · obtain ⟨hz0, hz2⟩ := getElem_eq_of_append hlr' (k := 0)
          (by omega) (by rw [htake3_len]; omega) (by rw [htake3_len]; omega)
        simp only [hu2, List.getElem_take] at hz0 hz2
        have h0 : l.length + 0 = j - 1 := by omega
        have h2 : l.length + 2 + 0 = j + 1 := by omega
        rw [show Z[l.length + 0]'(by rw [hZ_len]; omega) = Z[j - 1] by simp [h0]] at hz0
        rw [show Z[l.length + 2 + 0]'(by rw [hZ_len]; omega) = Z[j + 1] by simp [h2]] at hz2
        have hj1 : Z[j - 1] = Z[j + 1] := hz0.trans hz2.symm
        have hZ_jm1 : Z[j - 1] = w[j - 1] :=
          getElem_extendAt_lt (by omega) (by omega) _ (by rw [hZ_len]; omega)
        rw [hZ_jm1, hZ_j1] at hj1
        have hw_eq : w[j - 1 + 1]'(by omega) = w[j] := by
          have hsucc : j - 1 + 1 = j := by omega
          simp_rw [hsucc]
        exact hw.isSquareFree.ne_getElem_succ (j - 1) (by omega) (hj1.trans hw_eq.symm)
    · obtain ⟨hz0, hzu0⟩ := getElem_eq_of_append hZ_pref (k := 0) (by omega)
        (by rw [hZ_len]; omega) (by rw [hZ_len]; omega)
      obtain ⟨hz1, hzu1⟩ := getElem_eq_of_append hZ_pref (k := 1) (by omega)
        (by rw [hZ_len]; omega) (by rw [hZ_len]; omega)
      obtain ⟨hz2, hzu2⟩ := getElem_eq_of_append hZ_pref (k := 2) (by omega)
        (by rw [hZ_len]; omega) (by rw [hZ_len]; omega)
      have h0 : l.length + u.length + 0 = j := by omega
      have h1 : l.length + u.length + 1 = j + 1 := by omega
      have h2 : l.length + u.length + 2 = j + 2 := by omega
      have hl_lt_Z : l.length + 2 < (extendAt w j w[j + 1]).length := by
        change l.length + 2 < Z.length; omega
      have hcb0 : (extendAt w j w[j + 1])[l.length]'(by omega) = w[j + 1] := by
        change Z[l.length] = w[j + 1]
        have hz0' : Z[l.length] = u[0] := by simpa using hz0
        rw [hz0', ← hzu0]; simp_rw [h0]; exact hZ_j
      have hcb1 : (extendAt w j w[j + 1])[l.length + 1]'(by omega) = w[j] := by
        change Z[l.length + 1] = w[j]
        rw [hz1, ← hzu1]; simp_rw [h1]; exact hZ_j1
      have hcb2 : (extendAt w j w[j + 1])[l.length + 2] = w[j + 1] := by
        change Z[l.length + 2] = w[j + 1]
        rw [hz2, ← hzu2]; simp_rw [h2]; exact hZ_j2
      have hkj := cbc_unique_at_interior hw hjn (k := l.length) hl_lt_Z hcb0 hcb1 hcb2
      omega
    · have hu_ge4 : 4 ≤ u.length := hgt3
      let p := j - u.length
      have hp_lt_Z : p + 2 < (extendAt w j w[j + 1]).length := by
        change p + 2 < Z.length; rw [hZ_len]; omega
      have hp0 : (extendAt w j w[j + 1])[p]'(by omega) = w[j + 1] := by
        change Z[p] = w[j + 1]
        obtain ⟨hzp, hzpu⟩ := getElem_eq_of_append hZ_pref (k := p - l.length) (by omega)
          (by rw [hZ_len]; omega) (by rw [hZ_len]; omega)
        have h1 : l.length + (p - l.length) = p := by omega
        have h2 : l.length + u.length + (p - l.length) = j := by omega
        simp_rw [h1] at hzp; simp_rw [h2] at hzpu
        rw [hzp, ← hzpu, hZ_j]
      have hp1 : (extendAt w j w[j + 1])[p + 1]'(by omega) = w[j] := by
        change Z[p + 1] = w[j]
        obtain ⟨hzp, hzpu⟩ := getElem_eq_of_append hZ_pref (k := p + 1 - l.length) (by omega)
          (by rw [hZ_len]; omega) (by rw [hZ_len]; omega)
        have h1 : l.length + (p + 1 - l.length) = p + 1 := by omega
        have h2 : l.length + u.length + (p + 1 - l.length) = j + 1 := by omega
        simp_rw [h1] at hzp; simp_rw [h2] at hzpu
        rw [hzp, ← hzpu, hZ_j1]
      have hp2 : (extendAt w j w[j + 1])[p + 2] = w[j + 1] := by
        change Z[p + 2] = w[j + 1]
        obtain ⟨hzp, hzpu⟩ := getElem_eq_of_append hZ_pref (k := p + 2 - l.length) (by omega)
          (by rw [hZ_len]; omega) (by rw [hZ_len]; omega)
        have h1 : l.length + (p + 2 - l.length) = p + 2 := by omega
        have h2 : l.length + u.length + (p + 2 - l.length) = j + 2 := by omega
        simp_rw [h1] at hzp; simp_rw [h2] at hzpu
        rw [hzp, ← hzpu, hZ_j2]
      have hp_eq_j := cbc_unique_at_interior hw hjn (k := p) hp_lt_Z hp0 hp1 hp2
      omega
  · have hinf : (u ++ u) <:+: Z.take (j + 2) := by
      have hd := congrArg List.dropLast hlr
      rw [List.dropLast_append_of_ne_nil (by simp)] at hd
      have htake_dl : (Z.take (j + 3)).dropLast = Z.take (j + 2) := by
        have h1 : Z.take (j + 3) = Z.take (j + 2) ++ [Z[j + 2]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by rw [hZ_len]; omega),
            Option.toList_some]
        rw [h1, List.dropLast_concat]
      rw [htake_dl] at hd
      exact ⟨l, (r₀ :: r').dropLast, by simpa [List.append_assoc] using hd⟩
    exact hsub2 u hu hinf

/-- **Case 3, Subcase 3 (L277–285)**: no square `l ++ (u ++ u) ++ r = extendAt w j w[j + 1]`
contains the `[w[j + 1], w[j], w[j + 1]]` factor at position `j` (i.e., `l.length ≤ j` and
`j + 3 ≤ l.length + 2 * u.length`). -/
theorem no_square_containing_cbc_extendAt_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j + 2 ≤ w.length) :
    ∀ l u r : List α, u ≠ [] → l ++ (u ++ u) ++ r = extendAt w j w[j + 1] →
      ¬ (l.length ≤ j ∧ j + 3 ≤ l.length + 2 * u.length) := by
  intro l u r hu hlr ⟨hl_le, hru_ge⟩
  let Z := extendAt w j w[j + 1]
  change l ++ (u ++ u) ++ r = Z at hlr
  have hZ_len : Z.length = w.length + 1 := length_extendAt (by omega) _
  have hZ_j : Z[j] = w[j + 1] := getElem_extendAt_eq (by omega) _ (by rw [hZ_len]; omega)
  have hZ_j1 : Z[j + 1] = w[j] :=
    getElem_extendAt_gt (by omega) (by omega) _ (by rw [hZ_len]; omega)
  have hZ_j2 : Z[j + 2] = w[j + 1] :=
    getElem_extendAt_gt (by omega) (by omega) _ (by rw [hZ_len]; omega)
  have h2u_le : l.length + 2 * u.length ≤ Z.length := by
    have := congrArg List.length hlr
    simp only [List.length_append] at this
    omega
  have hu_ge2 : 2 ≤ u.length := by omega
  rcases eq_or_lt_of_le hu_ge2 with hu2 | hu3
  · have hcases : l.length = j - 1 ∨ l.length = j := by omega
    rcases hcases with hlm1 | hlj
    · obtain ⟨hz0, hz2⟩ := getElem_eq_of_append hlr (k := 0) (by omega) (by omega) (by omega)
      have h0 : l.length + 0 = j - 1 := by omega
      have h2 : l.length + u.length + 0 = j + 1 := by omega
      simp_rw [h0] at hz0; simp_rw [h2] at hz2
      have hZ_jm1 : Z[j - 1] = w[j - 1] :=
        getElem_extendAt_lt (by omega) (by omega) _ (by rw [hZ_len]; omega)
      have heq_w : w[j - 1] = w[j] := by rw [← hZ_jm1, hz0, ← hz2, hZ_j1]
      have hneq := hw.isSquareFree.ne_getElem_succ (j - 1) (by omega)
      have hw_eq : w[j - 1 + 1]'(by omega) = w[j] := by
        have hsucc : j - 1 + 1 = j := by omega
        simp_rw [hsucc]
      exact hneq (heq_w.trans hw_eq.symm)
    · obtain ⟨hz1, hz3⟩ := getElem_eq_of_append hlr (k := 1) (by omega) (by omega) (by omega)
      have h1 : l.length + 1 = j + 1 := by omega
      have h3 : l.length + u.length + 1 = j + 3 := by omega
      simp_rw [h1] at hz1; simp_rw [h3] at hz3
      have hZ_j3 : Z[j + 3]'(by rw [hZ_len]; omega) = w[j + 2] :=
        getElem_extendAt_gt (by omega) (by omega) _ (by rw [hZ_len]; omega)
      have heq_w : w[j] = w[j + 2] := by rw [← hZ_j1, hz1, ← hz3, hZ_j3]
      exact hw.ne_getElem_add_two (i := j) (by omega) heq_w
  · rcases le_or_gt (j + 3) (l.length + u.length) with hfirst | hnot_first
    · obtain ⟨hz0, hzu0⟩ := getElem_eq_of_append hlr (k := j - l.length) (by omega) (by omega)
        (by omega)
      obtain ⟨hz1, hzu1⟩ := getElem_eq_of_append hlr (k := j - l.length + 1) (by omega) (by omega)
        (by omega)
      obtain ⟨hz2, hzu2⟩ := getElem_eq_of_append hlr (k := j - l.length + 2) (by omega) (by omega)
        (by omega)
      have h0a : l.length + (j - l.length) = j := by omega
      have h1a : l.length + (j - l.length + 1) = j + 1 := by omega
      have h2a : l.length + (j - l.length + 2) = j + 2 := by omega
      have h0b : l.length + u.length + (j - l.length) = j + u.length := by omega
      have h1b : l.length + u.length + (j - l.length + 1) = j + u.length + 1 := by omega
      have h2b : l.length + u.length + (j - l.length + 2) = j + u.length + 2 := by omega
      simp_rw [h0a] at hz0; simp_rw [h0b] at hzu0
      simp_rw [h1a] at hz1; simp_rw [h1b] at hzu1
      simp_rw [h2a] at hz2; simp_rw [h2b] at hzu2
      have hlt_Z : j + u.length + 2 < (extendAt w j w[j + 1]).length := by
        change j + u.length + 2 < Z.length; omega
      have hcb0 : (extendAt w j w[j + 1])[j + u.length]'(by omega) = w[j + 1] := by
        change Z[j + u.length] = w[j + 1]
        rw [hzu0, ← hz0, hZ_j]
      have hcb1 : (extendAt w j w[j + 1])[j + u.length + 1]'(by omega) = w[j] := by
        change Z[j + u.length + 1] = w[j]
        rw [hzu1, ← hz1, hZ_j1]
      have hcb2 : (extendAt w j w[j + 1])[j + u.length + 2] = w[j + 1] := by
        change Z[j + u.length + 2] = w[j + 1]
        rw [hzu2, ← hz2, hZ_j2]
      have hk := cbc_unique_at_interior hw hjn (k := j + u.length) hlt_Z hcb0 hcb1 hcb2
      omega
    · rcases le_or_gt (l.length + u.length) j with hsecond | hstraddle
      · obtain ⟨hz0, hzu0⟩ := getElem_eq_of_append hlr (k := j - (l.length + u.length))
          (by omega) (by omega) (by omega)
        obtain ⟨hz1, hzu1⟩ := getElem_eq_of_append hlr (k := j + 1 - (l.length + u.length))
          (by omega) (by omega) (by omega)
        obtain ⟨hz2, hzu2⟩ := getElem_eq_of_append hlr (k := j + 2 - (l.length + u.length))
          (by omega) (by omega) (by omega)
        have h0a : l.length + (j - (l.length + u.length)) = j - u.length := by omega
        have h1a : l.length + (j + 1 - (l.length + u.length)) = j - u.length + 1 := by omega
        have h2a : l.length + (j + 2 - (l.length + u.length)) = j - u.length + 2 := by omega
        have h0b : l.length + u.length + (j - (l.length + u.length)) = j := by omega
        have h1b : l.length + u.length + (j + 1 - (l.length + u.length)) = j + 1 := by omega
        have h2b : l.length + u.length + (j + 2 - (l.length + u.length)) = j + 2 := by omega
        simp_rw [h0a] at hz0; simp_rw [h0b] at hzu0
        simp_rw [h1a] at hz1; simp_rw [h1b] at hzu1
        simp_rw [h2a] at hz2; simp_rw [h2b] at hzu2
        have hlt_Z : j - u.length + 2 < (extendAt w j w[j + 1]).length := by
          change j - u.length + 2 < Z.length; omega
        have hcb0 : (extendAt w j w[j + 1])[j - u.length]'(by omega) = w[j + 1] := by
          change Z[j - u.length] = w[j + 1]
          rw [hz0, ← hzu0, hZ_j]
        have hcb1 : (extendAt w j w[j + 1])[j - u.length + 1]'(by omega) = w[j] := by
          change Z[j - u.length + 1] = w[j]
          rw [hz1, ← hzu1, hZ_j1]
        have hcb2 : (extendAt w j w[j + 1])[j - u.length + 2] = w[j + 1] := by
          change Z[j - u.length + 2] = w[j + 1]
          rw [hz2, ← hzu2, hZ_j2]
        have hk := cbc_unique_at_interior hw hjn (k := j - u.length) hlt_Z hcb0 hcb1 hcb2
        omega
      · have hsplit : l.length + u.length = j + 1 ∨ l.length + u.length = j + 2 := by omega
        rcases hsplit with hs1 | hs2
        · let u' := u.dropLast
          let c := w[j + 1]
          have hu'_len : u'.length = u.length - 1 := by simp [u']
          have hu'_ne : u' ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hu_eq : u = u' ++ [c] := by
            have hu_last : u.getLast hu = c := by
              obtain ⟨hz_last, _⟩ := getElem_eq_of_append hlr (k := u.length - 1) (by omega)
                (by omega) (by omega)
              have hidx : l.length + (u.length - 1) = j := by omega
              rw [List.getLast_eq_getElem]
              simp_rw [hidx] at hz_last
              exact hz_last.symm.trans hZ_j
            rw [← hu_last]
            exact (List.dropLast_append_getLast hu).symm
          have hZ_split : (l ++ u') ++ c :: (u' ++ [c] ++ r) = Z := by
            calc (l ++ u') ++ c :: (u' ++ [c] ++ r)
                = l ++ ((u' ++ [c]) ++ (u' ++ [c])) ++ r := by simp [List.append_assoc]
              _ = l ++ (u ++ u) ++ r := by simp [← hu_eq]
              _ = Z := hlr
          have hidx_j : (l ++ u').length = j := by rw [List.length_append, hu'_len]; omega
          have hw_split : w = (l ++ u') ++ (u' ++ [c] ++ r) := by
            have hredZ : reduceAt Z j = (l ++ u') ++ (u' ++ [c] ++ r) := by
              rw [← hZ_split, ← hidx_j, reduceAt_append_cons_eq]
            rwa [reduceAt_extendAt (by omega)] at hredZ
          exact hw.isSquareFree u' hu'_ne
            ⟨l, [c] ++ r, by rw [hw_split]; simp [List.append_assoc]⟩
        · let u' := u.dropLast
          let A := u'.dropLast
          let b := w[j]
          let c := w[j + 1]
          have hu'_ne : u' ≠ [] := List.ne_nil_of_length_pos (by simp [u']; omega)
          have hA_len : A.length = u.length - 2 := by simp [A, u']; omega
          have hA_ne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hu_last : u.getLast hu = b := by
            obtain ⟨hz_last, _⟩ := getElem_eq_of_append hlr (k := u.length - 1) (by omega)
              (by omega) (by omega)
            have hidx : l.length + (u.length - 1) = j + 1 := by omega
            rw [List.getLast_eq_getElem]
            simp_rw [hidx] at hz_last
            exact hz_last.symm.trans hZ_j1
          have hu'_last : u'.getLast hu'_ne = c := by
            obtain ⟨hz_pen, _⟩ := getElem_eq_of_append hlr (k := u.length - 2) (by omega)
              (by omega) (by omega)
            have hidx : l.length + (u.length - 2) = j := by omega
            rw [List.getLast_eq_getElem]
            simp_rw [hidx] at hz_pen
            have hget_u' : u'[u'.length - 1]'(by simp [u']; omega) = u[u.length - 2] := by
              rw [List.getElem_dropLast]
              simp_rw [show u'.length - 1 = u.length - 2 by simp [u']; omega]
            rw [hget_u', ← hz_pen, hZ_j]
          have hu_eq : u = A ++ [c, b] := by
            have h1 : u = u' ++ [u.getLast hu] := (List.dropLast_append_getLast hu).symm
            have h2 : u' = A ++ [u'.getLast hu'_ne] := (List.dropLast_append_getLast hu'_ne).symm
            calc u = (A ++ [u'.getLast hu'_ne]) ++ [u.getLast hu] := by rw [← h2, ← h1]
              _ = A ++ [c, b] := by rw [hu'_last, hu_last, List.append_assoc]; rfl
          have hZ_split : (l ++ A) ++ c :: (b :: (A ++ [c, b] ++ r)) = Z := by
            calc (l ++ A) ++ c :: (b :: (A ++ [c, b] ++ r))
                = l ++ ((A ++ [c, b]) ++ (A ++ [c, b])) ++ r := by simp [List.append_assoc]
              _ = l ++ (u ++ u) ++ r := by simp [← hu_eq]
              _ = Z := hlr
          have hidx_j : (l ++ A).length = j := by rw [List.length_append, hA_len]; omega
          have hw_split : w = (l ++ A) ++ b :: (A ++ [c, b] ++ r) := by
            have hredZ : reduceAt Z j = (l ++ A) ++ b :: (A ++ [c, b] ++ r) := by
              rw [← hZ_split, ← hidx_j, reduceAt_append_cons_eq]
            rwa [reduceAt_extendAt (by omega)] at hredZ
          have hred_w : reduceAt w j = (l ++ A) ++ (A ++ [c, b] ++ r) := by
            rw [hw_split, ← hidx_j, reduceAt_append_cons_eq]
          exact hw.isSquareFree_reduceAt (i := j) (by omega) A hA_ne
            ⟨l, [c, b] ++ r, by rw [hred_w]; simp [List.append_assoc]⟩

/-- **Case 3 (`2 ≤ j ≤ w.length - 2`, L244–286)**: inserting `w[j + 1]` at interior position `j`
of any steady word `w` produces a square-free word. -/
theorem isSquareFree_extendAt_interior {w : List α} (hw : IsSteady w) {j : ℕ}
    (hj2 : 2 ≤ j) (hjn : j + 2 ≤ w.length) :
    (extendAt w j w[j + 1]).IsSquareFree := by
  have hdrop_sf := isSquareFree_drop_extendAt_interior hw hjn
  have htake3_sf := isSquareFree_take_three_extendAt_interior hw hj2 hjn
  have hno_cbc := no_square_containing_cbc_extendAt_interior hw (by omega) hjn
  intro u hu ⟨l, r, hlr⟩
  rcases le_or_gt (j + 3) l.length with hfar | _
  · have hd := congrArg (List.drop j) hlr
    rw [List.append_assoc, List.drop_append_of_le_length (by omega)] at hd
    exact hdrop_sf u hu ⟨l.drop j, r, by simpa [List.append_assoc] using hd⟩
  · rcases le_or_gt (l.length + 2 * u.length) (j + 3) with hpref | hgt3
    · have ht := congrArg (List.take (j + 3)) hlr
      have hlen_luu : (l ++ (u ++ u)).length ≤ j + 3 := by simp; omega
      rw [List.take_append, List.take_of_length_le hlen_luu] at ht
      exact htake3_sf u hu ⟨l, r.take (j + 3 - (l ++ (u ++ u)).length),
        by simpa [List.append_assoc] using ht⟩
    · rcases le_or_gt j l.length with hl_ge_j | hl_lt_j
      · rcases eq_or_lt_of_le hl_ge_j with hl_eq | _
        · exact hno_cbc l u r hu hlr ⟨hl_eq.symm.le, hgt3.le⟩
        · have hd := congrArg (List.drop j) hlr
          rw [List.append_assoc, List.drop_append_of_le_length hl_ge_j] at hd
          exact hdrop_sf u hu ⟨l.drop j, r, by simpa [List.append_assoc] using hd⟩
      · exact hno_cbc l u r hu hlr ⟨hl_lt_j.le, hgt3.le⟩

end CaseThree

section TheoremThree

variable {α : Type*}

/-- **Theorem 3 (`\label{Theorem Steady-Bifurcate}`, L221–223)**: every steady word `w` over
an alphabet `α` with at least three letters (`3 ≤ ENat.card α`) is bifurcate. -/
theorem IsSteady.isBifurcate (hα : 3 ≤ ENat.card α) {w : List α} (hw : IsSteady w) :
    IsBifurcate w := by
  by_cases hlen : w.length ≤ 3
  · exact hw.isBifurcate_of_length_le_three hα hlen
  · have h4 : 4 ≤ w.length := by omega
    rw [isBifurcate_iff]
    refine ⟨hw.isSquareFree, fun j hj ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hj_pos
    · exact ⟨w[1], isSquareFree_cons_second hw (by omega)⟩
    · rcases eq_or_lt_of_le hj with rfl | hj_lt
      · exact ⟨w[w.length - 2], isSquareFree_concat_penultimate hw (by omega)⟩
      · rcases eq_or_lt_of_le (by omega : 1 ≤ j) with rfl | hj2
        · exact ⟨w[2], isSquareFree_extendAt_one hw h4⟩
        · rcases eq_or_lt_of_le (show j ≤ w.length - 1 by omega) with rfl | hj_n1
          · exact ⟨w[w.length - 3], isSquareFree_extendAt_length_sub_one hw h4⟩
          · exact ⟨w[j + 1], isSquareFree_extendAt_interior hw hj2 (by omega)⟩

/-- Subset-alphabet form of **Theorem 3**: every steady word
whose letters lie in `A : Set α` (`3 ≤ A.encard`) is bifurcate over `A`. -/
theorem IsSteady.isBifurcateOver {A : Set α} (hA : 3 ≤ A.encard) {w : List α} (hw : IsSteady w)
    (hwA : ∀ a ∈ w, a ∈ A) : IsBifurcateOver A w := by
  have hcard : 3 ≤ ENat.card A := by
    rwa [← ENat.card_coe_set_eq A] at hA
  let wA : List A := w.pmap (fun a ha ↦ ⟨a, ha⟩) hwA
  have hwA_map : wA.map Subtype.val = w := by
    dsimp [wA]
    rw [List.map_pmap]
    simp only [List.pmap_eq_map, List.map_id']
  have hwA_steady : IsSteady wA := by
    rw [isSteady_iff]
    have hsfA : wA.IsSquareFree :=
      (List.isSquareFree_map_iff_of_injective Subtype.val_injective).mp
        (by rw [hwA_map]; exact hw.isSquareFree)
    refine ⟨hsfA, fun i hi ↦ ?_⟩
    have hiw : i < w.length := by simpa [wA] using hi
    have hred_map : (reduceAt wA i).map Subtype.val = reduceAt w i := by
      rw [reduceAt_eq_take_append_drop, List.map_append, List.map_take, List.map_drop,
        hwA_map, ← reduceAt_eq_take_append_drop]
    exact (List.isSquareFree_map_iff_of_injective Subtype.val_injective).mp
      (by rw [hred_map]; exact hw.isSquareFree_reduceAt hiw)
  have hbiA : IsBifurcate wA := hwA_steady.isBifurcate hcard
  rw [isBifurcateOver_iff]
  refine ⟨hw.isSquareFree, hwA, fun i hi ↦ ?_⟩
  have hiA : i ≤ wA.length := by simpa [wA] using hi
  obtain ⟨x, hx⟩ := (isBifurcate_iff.mp hbiA).2 i hiA
  refine ⟨x.val, x.property, ?_⟩
  have hext_map : extendAt w i x.val = (extendAt wA i x).map Subtype.val := by
    rw [extendAt_apply, extendAt_apply, List.map_append, List.map_cons, List.map_take,
      List.map_drop, hwA_map]
  rw [hext_map]
  exact hx.map_of_injective Subtype.val_injective

/-- Sharp classification of all steady non-bifurcate words (repairing Section 2.3, line 219):
a steady word `w` over `α` fails to be bifurcate iff either `IsEmpty α ∧ w = []`, or
`ENat.card α = 1 ∧ w.length = 1`, or `ENat.card α = 2 ∧ w.length = 2`. -/
theorem IsSteady.not_isBifurcate_iff {w : List α} (hw : IsSteady w) :
    ¬ IsBifurcate w ↔
      (IsEmpty α ∧ w = []) ∨ (ENat.card α = 1 ∧ w.length = 1) ∨
        (ENat.card α = 2 ∧ w.length = 2) := by
  have hle3 : ENat.card α ≤ 2 ∨ (3 : ℕ∞) ≤ ENat.card α := by
    suffices ∀ c : ℕ∞, c ≤ 2 ∨ (3 : ℕ∞) ≤ c from this (ENat.card α)
    intro c
    cases c with
    | top => exact Or.inr le_top
    | coe n =>
      by_cases hn : n ≤ 2
      · exact Or.inl (by exact_mod_cast hn)
      · exact Or.inr (by exact_mod_cast (by omega : 3 ≤ n))
  rcases hle3 with hle | h3
  · exact not_isBifurcate_of_card_le_two_of_isSteady hle hw
  · have hbi : IsBifurcate w := hw.isBifurcate h3
    constructor
    · intro hnb; exact absurd hbi hnb
    · rintro (⟨hem, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
      · exact absurd (ENat.card_pos_iff_nonempty α |>.mp
          (lt_of_lt_of_le (by decide) h3)) (not_nonempty_iff.mpr hem)
      · rw [h1] at h3; exact absurd h3 (by decide)
      · rw [h2] at h3; exact absurd h3 (by decide)

end TheoremThree

section NonVacuity

/-- Non-vacuity check: `[0, 1, 2, 0]` (`1231`) over `Fin 3` satisfies Theorem 3. -/
theorem isBifurcate_of_steady_example_fin3 : IsBifurcate ([0, 1, 2, 0] : List (Fin 3)) :=
  isSteady_example_fin3.isBifurcate (by simp)

/-- Non-vacuity check (subset alphabet): `[0, 1, 2, 0]` is bifurcate over
`{0, 1, 2} : Set (Fin 4)`. -/
theorem isBifurcateOver_of_steady_example_fin4 :
    IsBifurcateOver ({0, 1, 2} : Set (Fin 4)) ([0, 1, 2, 0] : List (Fin 4)) := by
  have hf : Function.Injective (Fin.castLE (by decide : 3 ≤ 4)) :=
    Fin.castLE_injective (by decide)
  have hst : IsSteady ([0, 1, 2, 0] : List (Fin 4)) := by
    simpa [List.map] using isSteady_example_fin3.map_of_injective hf
  refine hst.isBifurcateOver ?_ ?_
  · have heq : ({0, 1, 2} : Set (Fin 4)).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by decide), Set.encard_insert_of_notMem (by decide),
        Set.encard_singleton]
      norm_num
    rw [heq]
  · intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl <;> simp

end NonVacuity

end Papers.arxiv_2209_08507
