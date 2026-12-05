module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartosz Sobolewski, "On monochromatic
   arithmetic progressions in binary words associated with pattern sequences", arXiv:2204.05287,
   https://arxiv.org/abs/2204.05287, DOI: https://doi.org/10.1016/j.tcs.2024.114815. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05287.LimitPoints

import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Explicit Pattern Constants $C_v, B_v$, Upper Limits, and Conjectures (`arxiv-2204.05287`)

Explicit formulas for $C_v$ and $B_v$ when $v$ ends in `true`, sharp universal upper bounds on
$C_v$, upper-limit bounds on $L_{0,v}$ and $L_v$, and the five open conjectures from Bartosz
Sobolewski, *On monochromatic arithmetic progressions in binary words associated with pattern
sequences* (`arXiv:2204.05287v2`).

## Main declarations
- `Papers.arxiv_2204_05287.minLimitCongPair_eq_of_getLast_true`,
  `Papers.arxiv_2204_05287.patternConstC_eq_of_getLast_true`,
  `Papers.arxiv_2204_05287.patternConstB_eq_of_getLast_true`,
  `Papers.arxiv_2204_05287.patternConstC_le_of_isNonZeroPattern`,
  `Papers.arxiv_2204_05287.patternConstC_replicate_true`,
  `Papers.arxiv_2204_05287.patternConstC_false_cons_replicate_true`,
  `Papers.arxiv_2204_05287.patternConstC_true_cons_replicate_false`.
- `Papers.arxiv_2204_05287.patternConstC_le_limsupProgRatioFromZero`,
  `Papers.arxiv_2204_05287.limsupProgRatioFromZero_le_limsupProgRatio`,
  `Papers.arxiv_2204_05287.limsupProgRatio_le_two_pow`,
  `Papers.arxiv_2204_05287.limsupProgRatioFromZero_replicate_false`,
  `Papers.arxiv_2204_05287.limsupProgRatio_pos`,
  `Papers.arxiv_2204_05287.limsupProgRatio_ne_top`,
  `Papers.arxiv_2204_05287.limsupProgRatioFromZero_ne_top`.
- `Papers.arxiv_2204_05287.ConjectureLimitPoints`,
  `Papers.arxiv_2204_05287.ConjectureUpperBound`,
  `Papers.arxiv_2204_05287.ConjectureThueMorseBound`,
  `Papers.arxiv_2204_05287.ConjectureRudinShapiroBound`,
  `Papers.arxiv_2204_05287.ConjectureRudinShapiroDyadicMax`.

## Source correspondence
Corresponds to `Monochromatic_arithmetic_progressions.tex`:
- , : `minLimitCongPair_eq_of_getLast_true`,
  `patternConstC_eq_of_getLast_true`, `patternConstB_eq_of_getLast_true`,
  `patternConstC_le_of_isNonZeroPattern`, `patternConstC_replicate_true`,
  `patternConstC_false_cons_replicate_true`, `patternConstC_true_cons_replicate_false`.
- : `patternConstC_le_limsupProgRatioFromZero`,
  `limsupProgRatioFromZero_le_limsupProgRatio`, `limsupProgRatio_le_two_pow`,
  `limsupProgRatioFromZero_replicate_false`, `limsupProgRatio_pos`, `limsupProgRatio_ne_top`,
  `limsupProgRatioFromZero_ne_top`, `ConjectureLimitPoints`, `ConjectureUpperBound`,
  `ConjectureThueMorseBound`, `ConjectureRudinShapiroBound`, `ConjectureRudinShapiroDyadicMax`.

## Formalization Notes
None. -/

public section
open scoped ENNReal Topology
namespace Papers.arxiv_2204_05287
open TauCeti

/-! ### 1. Patterns Ending in `true` -/

private lemma list_lex_irrefl : ∀ (l : List Bool), ¬ List.Lex (· < ·) l l
  | [], h => nomatch h | _ :: _, .rel h => lt_irrefl _ h | _ :: l, .cons h => list_lex_irrefl l h
private lemma wordLexLe_take_of_wordLexLe {a b : List Bool} (k : ℕ) (h : List.WordLexLe a b) :
    List.WordLexLe (a.take k) (b.take k) := by
  induction a generalizing b k with
  | nil => rw [List.take_nil]; exact List.wordLexLe_nil_left _
  | cons x xs ih =>
    cases k with
    | zero => exact List.wordLexLe_refl []
    | succ k =>
      cases b with
      | nil => rcases List.wordLexLe_iff.mp h with h | h <;> cases h
      | cons y ys =>
        rcases List.wordLexLe_iff.mp h with heq | hlex
        · injection heq with hxy hxs; subst hxy; subst hxs; exact List.wordLexLe_refl _
        · cases hlex with
          | rel hlt => exact Or.inr (List.Lex.rel hlt)
          | cons hrest =>
            rw [List.take_succ_cons, List.take_succ_cons, List.wordLexLe_cons_iff]
            exact ih k (Or.inr hrest)
private lemma wordLexLe_of_take_lt {a b : List Bool} {k : ℕ}
    (hlt : List.Lex (· < ·) (a.take k) (b.take k)) : List.Lex (· < ·) a b := by
  induction a generalizing b k with
  | nil =>
    cases k with
    | zero => cases hlt
    | succ k => cases b with | nil => cases hlt | cons _ _ => exact .nil
  | cons x xs ih =>
    cases k with
    | zero => cases hlt
    | succ k =>
      cases b with
      | nil => cases hlt
      | cons y ys =>
        rw [List.take_succ_cons, List.take_succ_cons] at hlt
        cases hlt with | rel hxy => exact .rel hxy | cons hrest => exact .cons (ih hrest)
private lemma wordLexLe_append_left_iff {p a b : List Bool} :
    List.WordLexLe (p ++ a) (p ++ b) ↔ List.WordLexLe a b := by
  induction p with | nil => simp | cons c p _ => simp
private lemma wordLexLe_of_isPrefix {a b : List Bool} (h : a <+: b) : List.WordLexLe a b := by
  rcases h with ⟨r, rfl⟩
  simpa using wordLexLe_append_left_iff.mpr (List.wordLexLe_nil_left r)
private lemma replicate_false_wordLexLe {w : List Bool} :
    List.WordLexLe (List.replicate w.length false) w :=
  (wordLexLe_iff_binWordVal_le (by simp)).mpr (by simp)
private lemma eq_replicate_false_of_wordLexLe_replicate_false {w : List Bool} {n : ℕ}
    (hlen : w.length = n) (h : List.WordLexLe w (List.replicate n false)) :
    w = List.replicate n false := List.wordLexLe_antisymm h (hlen ▸ replicate_false_wordLexLe)
private lemma occ_yx_unique_and_min {v p s x y : List Bool}
    (hlast : v.getLast? = some true) (hp : p ≠ []) (hs : s ≠ []) (hv_eq : v = p ++ s)
    (hmin : ∀ p' s' : List Bool, p' ≠ [] → s' ≠ [] → v = p' ++ s' → List.WordLexLe s s')
    (hx_len : x.length = v.length - 1) (hy_len : y.length = v.length - 1)
    (hx_le : List.WordLexLe x (s ++ List.replicate (p.length - 1) false))
    {k : ℕ} (hfit : k + v.length ≤ (y ++ x).length)
    (hmatch : ((y ++ x).drop k).take v.length = v) :
    k = s.length - 1 ∧ x = s ++ List.replicate (p.length - 1) false ∧ p <:+ y := by
  have hv_len : v.length = p.length + s.length := by rw [hv_eq, List.length_append]
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs
  have hk_le : k ≤ v.length - 2 := by simp only [List.length_append, hy_len, hx_len] at hfit; omega
  set m := v.length - 1 - k; set p' := v.take m; set s' := v.drop m
  have hp'_ne : p' ≠ [] := List.ne_nil_of_length_pos (by simp [p']; omega)
  have hs'_ne : s' ≠ [] := List.ne_nil_of_length_pos (by simp [s']; omega)
  have hv_eq' : v = p' ++ s' := (List.take_append_drop m v).symm
  have hs'_len : s'.length = k + 1 := by simp [s']; omega
  have hlen_dy : (y.drop k).length = m := by simp [hy_len, m]
  have hy_drop : y.drop k = p' := by
    have ht := congrArg (List.take m) hmatch
    rw [List.drop_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (by omega),
      List.take_left' hlen_dy] at ht; exact ht
  have hx_take : x.take (k + 1) = s' := by
    have hd := congrArg (List.drop m) hmatch
    rw [List.drop_append_of_le_length (by omega), List.drop_take, List.drop_left' hlen_dy,
      show v.length - m = k + 1 by omega] at hd; exact hd
  have hs'_last : s'.getLast? = some true := by
    rw [hv_eq', List.getLast?_append_of_ne_nil _ hs'_ne] at hlast; exact hlast
  have hs'_le_s_len : s'.length ≤ s.length := by
    by_contra! hgt
    have htake_le : List.WordLexLe (x.take s.length) s := by
      simpa [List.take_left] using wordLexLe_take_of_wordLexLe s.length hx_le
    rw [show x.take s.length = s'.take s.length by
      rw [← hx_take, List.take_take, Nat.min_eq_left (by omega)]] at htake_le
    rcases List.wordLexLe_iff.mp htake_le with heq_tk | hlt_tk
    · have hs'_split : s' = s ++ s'.drop s.length := by
        conv_lhs => rw [← List.take_append_drop s.length s']; rw [heq_tk]
      have hx_split : x = s ++ (s'.drop s.length ++ x.drop (k + 1)) := by
        conv_lhs => rw [← List.take_append_drop (k + 1) x, hx_take, hs'_split, List.append_assoc]
      rw [hx_split, wordLexLe_append_left_iff] at hx_le
      have hall_f := eq_replicate_false_of_wordLexLe_replicate_false
        (by simp [hs'_len, hx_len, hv_len]; omega) hx_le
      have hd_ne : s'.drop s.length ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
      have ht_mem : true ∈ s'.drop s.length := List.mem_of_getLast? (by
        rw [hs'_split, List.getLast?_append_of_ne_nil _ hd_ne] at hs'_last; exact hs'_last)
      have : true ∈ List.replicate (p.length - 1) false := hall_f ▸ List.mem_append_left _ ht_mem
      simp at this
    · have hlex_s' : List.Lex (· < ·) s' s :=
        wordLexLe_of_take_lt (k := s.length) (by simpa [List.take_of_length_le le_rfl] using hlt_tk)
      rw [List.wordLexLe_antisymm (hmin p' s' hp'_ne hs'_ne hv_eq') (Or.inr hlex_s')] at hgt
      exact lt_irrefl _ hgt
  have hs'_le_s : List.WordLexLe s' s := by
    have h1 := wordLexLe_take_of_wordLexLe (k + 1) hx_le
    rw [hx_take, List.take_append_of_le_length (by omega)] at h1
    exact List.wordLexLe_trans h1 (wordLexLe_of_isPrefix (List.take_prefix (k + 1) s))
  have hs_eq : s' = s := List.wordLexLe_antisymm hs'_le_s (hmin p' s' hp'_ne hs'_ne hv_eq')
  have hk_eq : k = s.length - 1 := by rw [← hs_eq, hs'_len]; omega
  have hp_eq : p' = p := List.append_cancel_right ((hs_eq ▸ hv_eq').symm.trans hv_eq)
  have hx_eq : x = s ++ List.replicate (p.length - 1) false := by
    have hx_sp : x = s ++ x.drop (k + 1) := by
      conv_lhs => rw [← List.take_append_drop (k + 1) x, hx_take, hs_eq]
    rw [hx_sp, wordLexLe_append_left_iff] at hx_le
    rw [hx_sp, eq_replicate_false_of_wordLexLe_replicate_false
      (by simp [hx_len, hv_len, hk_eq]; omega) hx_le]
  exact ⟨hk_eq, hx_eq, hp_eq ▸ hy_drop ▸ List.drop_suffix k y⟩
private lemma wordLexLe_append_replicate_false_of_wordLexLe_end_true {s s₂ : List Bool} {r : ℕ}
    (hlen : s.length + r = s₂.length) (hs₂_last : s₂.getLast? = some true)
    (h : List.WordLexLe s s₂) :
    List.WordLexLe (s ++ List.replicate r false) s₂ ∧
      (s ++ List.replicate r false = s₂ ↔ s = s₂) := by
  rcases List.wordLexLe_iff.mp h with rfl | hlex
  · have hr0 : r = 0 := by omega
    subst hr0; simp
  · have h_rec : ∀ (a b : List Bool) (t : ℕ), a.length + t = b.length →
        b.getLast? = some true → List.Lex (· < ·) a b →
        List.Lex (· < ·) (a ++ List.replicate t false) b := fun a b t hlen' hlast' hlt ↦ by
      induction hlt generalizing t with
      | nil =>
        rename_i c cs; obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by simp at hlen'; omega⟩
        simp only [List.nil_append, List.replicate_succ]; cases c
        · have hne : cs ≠ [] := by rintro rfl; simp at hlast'
          have hcs_ne : cs ≠ List.replicate t' false := fun heq ↦ by
            have hm := List.mem_of_getLast?
              (by simpa [List.getLast?_cons_of_ne_nil hne] using hlast')
            rw [heq] at hm; simp at hm
          exact List.Lex.cons ((List.wordLexLe_iff.mp ((show cs.length = t' by
            simp at hlen'; omega) ▸ replicate_false_wordLexLe)).resolve_left hcs_ne.symm)
        · exact List.Lex.rel Bool.false_lt_true
      | rel hab => exact List.Lex.rel hab
      | cons hrest ih =>
        rename_i c l₁ l₂
        have hl₂_ne : l₂ ≠ [] := by rintro rfl; cases hrest
        exact List.Lex.cons (ih t (by simp at hlen'; omega)
          (by simpa [List.getLast?_cons_of_ne_nil hl₂_ne] using hlast'))
    have hlt := h_rec s s₂ r hlen hs₂_last hlex
    exact ⟨Or.inr hlt, ⟨fun heq ↦ absurd (heq ▸ hlt) (list_lex_irrefl _),
      fun heq ↦ by subst heq; exact absurd hlex (list_lex_irrefl _)⟩⟩
/-- Explicit formula for `minLimitCongPair v` when `v ∈ V` ends
with `true` and `v = p ++ s` with `s` the lexicographically minimal proper nonempty suffix of
`v`. -/
theorem minLimitCongPair_eq_of_getLast_true {v p s : List Bool} (hv : IsNonZeroPattern v)
    (hlast : v.getLast? = some true) (hp : p ≠ []) (hs : s ≠ []) (hv_eq : v = p ++ s)
    (hmin : ∀ p' s' : List Bool, p' ≠ [] → s' ≠ [] → v = p' ++ s' → List.WordLexLe s s') :
    minLimitCongPair v =
      (s ++ List.replicate (p.length - 1) false,
        if p = [false] then List.replicate (v.length - 2) false ++ [true]
        else List.replicate (s.length - 1) false ++ p) := by
  have ⟨hv2, htrue⟩ := isNonZeroPattern_iff.mp hv
  have hj0 : trailingZeros v = 0 := trailingZeros_eq_zero_iff.mpr (by rw [hlast]; decide)
  have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hv_len : v.length = p.length + s.length := by rw [hv_eq, List.length_append]
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  have hs_pos : 0 < s.length := List.length_pos_of_ne_nil hs
  set i := leadingZeros v
  set x₁ := s ++ List.replicate (p.length - 1) false
  set y₁ := List.replicate (s.length - 1) false ++ p
  have hx₁_len : x₁.length = v.length - 1 := by simp [x₁]; omega
  have hy₁_len : y₁.length = v.length - 1 := by simp [y₁]; omega
  have hy₁x₁_cnt : InfiniteWord.wordOccurrenceCount v (y₁ ++ x₁) = 1 := by
    refine wordOccurrenceCount_eq_one_of_unique (k₀ := s.length - 1) hv_ne
      (by simp [hy₁_len, hx₁_len]; omega)
      (by rw [show y₁ ++ x₁ = List.replicate (s.length - 1) false ++ v ++
            List.replicate (p.length - 1) false by simp only [y₁, x₁, hv_eq, List.append_assoc],
          List.append_assoc, List.drop_left' (by simp), List.take_left])
      fun k hfit hmatch ↦ (occ_yx_unique_and_min hlast hp hs hv_eq hmin hx₁_len hy₁_len
        (List.wordLexLe_refl x₁) hfit hmatch).1
  have hyx_zero_of_lt : ∀ x y : List Bool, x.length = v.length - 1 → y.length = v.length - 1 →
      (List.Lex (· < ·) x x₁ ∨ (x = x₁ ∧ List.Lex (· < ·) y y₁)) →
      InfiniteWord.wordOccurrenceCount v (y ++ x) = 0 := fun x y hx_l hy_l hlt ↦ by
    refine wordOccurrenceCount_eq_zero_of_forall fun k hfit hmatch ↦ ?_
    have hx_le : List.WordLexLe x x₁ := match hlt with
      | Or.inl h => Or.inr h | Or.inr ⟨rfl, _⟩ => List.wordLexLe_refl _
    obtain ⟨_, hx_eq, hp_suf⟩ := occ_yx_unique_and_min hlast hp hs hv_eq hmin hx_l hy_l
      hx_le hfit hmatch
    rcases hlt with hx_lt | ⟨_, hy_lt⟩
    · rw [hx_eq] at hx_lt; exact list_lex_irrefl _ hx_lt
    · rcases hp_suf with ⟨r, rfl⟩
      have hge : List.WordLexLe y₁ (r ++ p) :=
        (wordLexLe_iff_binWordVal_le (by simp [y₁]; simp at hy_l; omega)).mpr (by simp [y₁])
      exact list_lex_irrefl _ (List.wordLexLe_antisymm hge (Or.inr hy_lt) ▸ hy_lt)
  have hy_trail_zero : ∀ y : List Bool, y.length = v.length - 1 →
      InfiniteWord.wordOccurrenceCount v (y ++ List.replicate (trailingZeros v) false) = 0 :=
    fun y hy_l ↦ wordOccurrenceCount_eq_zero_of_lt (by simp [hj0, hy_l]; omega)
  have hmin_from_not_lt : ∀ x y, ¬ (List.Lex (· < ·) x x₁ ∨ (x = x₁ ∧ List.Lex (· < ·) y y₁)) →
      List.WordLexLe x₁ x ∧ (x₁ = x → List.WordLexLe y₁ y) := fun x y hnot ↦
    ⟨by rcases List.wordLexLe_total x₁ x with h | h
        · exact h
        · rcases List.wordLexLe_iff.mp h with rfl | hlt
          · exact List.wordLexLe_refl _
          · exact absurd (Or.inl hlt) hnot,
     fun heq ↦ by
      subst heq; rcases List.wordLexLe_total y₁ y with h | h
      · exact h
      · rcases List.wordLexLe_iff.mp h with rfl | hlt
        · exact List.wordLexLe_refl _
        · exact absurd (Or.inr ⟨rfl, hlt⟩) hnot⟩
  rw [minLimitCongPair_eq_iff (exists_isLimitCongSolution_of_isNonZeroPattern hv)]
  by_cases hi0 : i = 0
  · have hp_ne_f : p ≠ [false] := by
      rintro rfl; have hhead := leadingZeros_eq_zero_iff.mp hi0
      rw [hv_eq] at hhead; exact hhead rfl
    simp only [hp_ne_f, ↓reduceIte]
    have hlead_zero : ∀ x : List Bool, x.length = v.length - 1 →
        InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) = 0 :=
      fun x hx_l ↦ wordOccurrenceCount_eq_zero_of_lt (by simp [hi0, hx_l]; omega)
    refine ⟨isLimitCongSolution_iff.mpr ⟨hx₁_len, hy₁_len,
        by simp [i, hlead_zero x₁ hx₁_len, hy₁x₁_cnt, hy_trail_zero y₁ hy₁_len]⟩, fun x y hsol ↦ ?_⟩
    have ⟨hx_l, hy_l, hmod⟩ := isLimitCongSolution_iff.mp hsol
    refine hmin_from_not_lt x y fun hlt ↦ ?_
    rw [hlead_zero x hx_l, hyx_zero_of_lt x y hx_l hy_l hlt, hy_trail_zero y hy_l] at hmod; omega
  · have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
    obtain ⟨u, hu_head, _, hv_decomp⟩ := exists_leading_trailing_zeros_decomp htrue
    have hv_iu : v = List.replicate i false ++ u := by simpa [i, hj0] using hv_decomp
    set x₂ := List.replicate (i - 1) false ++ u
    have hv_f_x₂ : v = [false] ++ x₂ := by
      conv_lhs => rw [hv_iu, show i = 1 + (i - 1) by omega, List.replicate_add]
      simp [x₂]
    have hx₂_len : x₂.length = v.length - 1 := by
      have := congrArg List.length hv_f_x₂; simp at this; omega
    have hx₂_ne : x₂ ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hx₂_last : x₂.getLast? = some true := by
      rw [hv_f_x₂, List.getLast?_append_of_ne_nil _ hx₂_ne] at hlast; exact hlast
    have hlead_ge_x₂ : ∀ x : List Bool, x.length = v.length - 1 →
        InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) ≠ 0 →
        List.WordLexLe x₂ x := fun x hx_l hne0 ↦ by
      by_contra hnot; apply hne0
      refine wordOccurrenceCount_eq_zero_of_forall fun k hfit hmatch ↦ ?_
      have hk_le : k ≤ i - 1 := by simp [hx_l] at hfit; omega
      have hpref_u : List.replicate k false ++ u <+: x := by
        rw [List.drop_append_of_le_length (by simp; omega), List.drop_replicate] at hmatch
        have hd := congrArg (List.drop (i - k)) hmatch
        rw [List.drop_take, List.drop_left' (by simp),
          show v.drop (i - k) = List.replicate k false ++ u by
            rw [hv_iu, show i = (i - k) + k by omega, List.replicate_add, List.append_assoc,
              List.drop_left' (by simp)]] at hd
        exact hd ▸ List.take_prefix _ x
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt
      · rcases hpref_u with ⟨r, hr⟩
        have hr_nil : r = [] := List.length_eq_zero_iff.mp (by
          have := congrArg List.length hr; simp [x₂] at this hx₂_len; omega)
        subst hr_nil; rw [List.append_nil] at hr; exact hnot (hr ▸ List.wordLexLe_refl x₂)
      · rcases hpref_u with ⟨r, rfl⟩
        have hlt_x₂ : List.Lex (· < ·) x₂ (List.replicate k false ++ u ++ r) := by
          rw [show x₂ = List.replicate k false ++ (List.replicate (i - 1 - k) false ++ u) by
            simp only [x₂, ← List.append_assoc, ← List.replicate_add]; congr 2; omega,
            List.append_assoc]
          have h2 : List.Lex (· < ·) (List.replicate (i - 1 - k) false ++ u) (u ++ r) := by
            obtain ⟨t, ht⟩ : ∃ t, i - 1 - k = t + 1 := ⟨i - 1 - k - 1, by omega⟩
            rw [ht, List.replicate_succ, List.cons_append]
            cases u with
            | nil => simp at hu_head
            | cons b us =>
              simp only [List.head?_cons, Option.some.injEq] at hu_head; subst hu_head
              exact .rel Bool.false_lt_true
          have h1 := (wordLexLe_append_left_iff (p := List.replicate k false)
            (a := List.replicate (i - 1 - k) false ++ u) (b := u ++ r)).mpr (Or.inr h2)
          exact (List.wordLexLe_iff.mp h1).resolve_left fun heq ↦
            list_lex_irrefl _ (List.append_cancel_left heq ▸ h2)
        exact hnot (Or.inr hlt_x₂)
    have hlead_x₂_one : InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x₂) = 1 := by
      rw [show List.replicate i false ++ x₂ = List.replicate (i - 1) false ++ v by
        simp only [x₂]; rw [hv_iu, ← List.append_assoc, ← List.replicate_add,
          show i + (i - 1) = i - 1 + i by omega, List.replicate_add, List.append_assoc]]
      exact wordOccurrenceCount_lead_self_pred htrue hi_pos
    have hx₁_vs_x₂ := wordLexLe_append_replicate_false_of_wordLexLe_end_true
      (s := s) (s₂ := x₂) (r := p.length - 1) (by omega) hx₂_last
      (hmin [false] x₂ (by decide) hx₂_ne hv_f_x₂)
    by_cases hp_eq_f : p = [false]
    · simp only [hp_eq_f, ↓reduceIte]
      have hs_eq_x₂ : s = x₂ := List.append_cancel_left (by rw [← hv_eq, hp_eq_f, hv_f_x₂])
      have hx₁_eq_x₂ : x₁ = x₂ := by simp [x₁, hp_eq_f, hs_eq_x₂]
      set y' := List.replicate (v.length - 2) false ++ [true]
      have hy'_len : y'.length = v.length - 1 := by simp [y']; omega
      have hy'x₁_zero : InfiniteWord.wordOccurrenceCount v (y' ++ x₁) = 0 := by
        refine wordOccurrenceCount_eq_zero_of_forall fun k hfit hmatch ↦ ?_
        obtain ⟨_, _, hp_suf⟩ := occ_yx_unique_and_min hlast hp hs hv_eq hmin hx₁_len hy'_len
          (List.wordLexLe_refl x₁) hfit hmatch
        rw [hp_eq_f] at hp_suf; rcases hp_suf with ⟨r, hr⟩
        have := congrArg List.getLast? hr; simp [y'] at this
      refine ⟨isLimitCongSolution_iff.mpr ⟨hx₁_len, hy'_len, by
          rw [hy'x₁_zero, hy_trail_zero y' hy'_len, hx₁_eq_x₂]
          change (InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x₂) + 0 + 0) % 2 = 1
          rw [hlead_x₂_one]⟩,
        fun x y hsol ↦ ?_⟩
      have ⟨hx_l, hy_l, hmod⟩ := isLimitCongSolution_iff.mp hsol
      have hx_ge : List.WordLexLe x₁ x := by
        by_contra hnot
        have hx_lt : List.Lex (· < ·) x x₁ := ((List.wordLexLe_total x₁ x).resolve_left hnot |>
          List.wordLexLe_iff.mp).resolve_left fun heq ↦ hnot (heq ▸ List.wordLexLe_refl _)
        have h1 : InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) = 0 := by
          by_contra hne0
          exact list_lex_irrefl _
            (List.wordLexLe_antisymm (hx₁_eq_x₂ ▸ hlead_ge_x₂ x hx_l hne0) (Or.inr hx_lt) ▸ hx_lt)
        rw [h1, hyx_zero_of_lt x y hx_l hy_l (Or.inl hx_lt), hy_trail_zero y hy_l] at hmod; omega
      refine ⟨hx_ge, fun heq_x ↦ ?_⟩; subst heq_x
      rw [wordLexLe_iff_binWordVal_le (by rw [hy'_len, hy_l]),
        show binWordVal y' = 1 by simp [y']]; by_contra! hlt1
      have hy_eq_y₁ : y = y₁ := binWordVal_inj_of_length_eq (by rw [hy_l, hy₁_len])
        (by simp [y₁, hp_eq_f, show binWordVal y = 0 by omega])
      rw [hy_eq_y₁, hy₁x₁_cnt, hy_trail_zero y₁ hy₁_len, hx₁_eq_x₂, hlead_x₂_one] at hmod; omega
    · simp only [hp_eq_f, ↓reduceIte]
      have hx₁_lt_x₂ : List.Lex (· < ·) x₁ x₂ :=
        (List.wordLexLe_iff.mp hx₁_vs_x₂.1).resolve_left fun heq ↦
          hp_eq_f (List.append_cancel_right (by rw [← hv_eq, hv_f_x₂, ← hx₁_vs_x₂.2.mp heq]))
      have hlead_zero_of_le : ∀ x : List Bool, x.length = v.length - 1 → List.WordLexLe x x₁ →
          InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) = 0 :=
        fun x hx_l hx_le ↦ by
        by_contra hne0
        have hle := List.wordLexLe_trans (hlead_ge_x₂ x hx_l hne0) hx_le
        exact list_lex_irrefl _ (List.wordLexLe_antisymm hle (Or.inr hx₁_lt_x₂) ▸ hx₁_lt_x₂)
      refine ⟨isLimitCongSolution_iff.mpr ⟨hx₁_len, hy₁_len, by
          simp [i, hlead_zero_of_le x₁ hx₁_len (List.wordLexLe_refl x₁), hy₁x₁_cnt,
            hy_trail_zero y₁ hy₁_len]⟩,
        fun x y hsol ↦ ?_⟩
      have ⟨hx_l, hy_l, hmod⟩ := isLimitCongSolution_iff.mp hsol
      refine hmin_from_not_lt x y fun hlt ↦ ?_
      rw [hlead_zero_of_le x hx_l (match hlt with
          | Or.inl h => Or.inr h | Or.inr ⟨rfl, _⟩ => List.wordLexLe_refl _),
        hyx_zero_of_lt x y hx_l hy_l hlt, hy_trail_zero y hy_l] at hmod; omega
/-- Explicit formula `C_v = [s]_2 / 2^|s|` when `v ∈ V` ends with `true`. -/
theorem patternConstC_eq_of_getLast_true {v p s : List Bool} (hv : IsNonZeroPattern v)
    (hlast : v.getLast? = some true) (hp : p ≠ []) (hs : s ≠ []) (hv_eq : v = p ++ s)
    (hmin : ∀ p' s' : List Bool, p' ≠ [] → s' ≠ [] → v = p' ++ s' → List.WordLexLe s s') :
    patternConstC v = (binWordVal s : ℚ) / (2 : ℚ) ^ s.length := by
  have hj0 : trailingZeros v = 0 := trailingZeros_eq_zero_iff.mpr (by rw [hlast]; decide)
  have hpair := minLimitCongPair_eq_of_getLast_true hv hlast hp hs hv_eq hmin
  have hv_len : v.length = p.length + s.length := by rw [hv_eq, List.length_append]
  have hp_pos : 0 < p.length := List.length_pos_of_ne_nil hp
  rw [patternConstC_of_isNonZeroPattern hv, hpair, hj0, zero_add]
  simp only [binWordVal_append, List.length_replicate, binWordVal_replicate_false, add_zero]
  rw [show v.length - 1 = s.length + (p.length - 1) by omega, pow_add]; push_cast; field_simp
/-- Explicit formula `B_v = max([p]_2, 1) - C_v` when `v ∈ V` ends with `true`. -/
theorem patternConstB_eq_of_getLast_true {v p s : List Bool} (hv : IsNonZeroPattern v)
    (hlast : v.getLast? = some true) (hp : p ≠ []) (hs : s ≠ []) (hv_eq : v = p ++ s)
    (hmin : ∀ p' s' : List Bool, p' ≠ [] → s' ≠ [] → v = p' ++ s' → List.WordLexLe s s') :
    patternConstB v = (max (binWordVal p) 1 : ℚ) - patternConstC v := by
  have hj0 : trailingZeros v = 0 := trailingZeros_eq_zero_iff.mpr (by rw [hlast]; decide)
  have hpair := minLimitCongPair_eq_of_getLast_true hv hlast hp hs hv_eq hmin
  rw [patternConstB_def, hj0, pow_zero, one_mul, hpair]; congr 1
  by_cases hp_eq : p = [false]
  · simp [hp_eq]
  · simp only [hp_eq, ↓reduceIte, binWordVal_append, binWordVal_replicate_false, mul_zero, zero_add]
    have hp_val_pos : 1 ≤ binWordVal p := by
      by_contra! h0
      have hp_rep : p = List.replicate p.length false :=
        binWordVal_inj_of_length_eq (by simp) (by simp [show binWordVal p = 0 by omega])
      have hp_len2 : 2 ≤ p.length := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (List.length_pos_of_ne_nil hp)) with h1 | _
        · rw [← h1] at hp_rep; exact absurd hp_rep hp_eq
        · omega
      have hmin2 := hmin (List.replicate (p.length - 1) false) (false :: s)
        (List.ne_nil_of_length_pos (by simp; omega)) (List.cons_ne_nil _ _) (by
          rw [hv_eq, hp_rep, show p.length = (p.length - 1) + 1 by omega, List.replicate_add]
          simp [List.append_assoc])
      have hs_true : true ∈ s := List.mem_of_getLast? (by
        rw [hv_eq, List.getLast?_append_of_ne_nil _ hs] at hlast; exact hlast)
      obtain ⟨u, hu_head, _, hs_dec⟩ := exists_leading_trailing_zeros_decomp hs_true
      set a := leadingZeros s; set r := u ++ List.replicate (trailingZeros s) false
      have hs_eq : s = List.replicate a false ++ r := by simpa [r, List.append_assoc] using hs_dec
      have hr_head : r.head? = some true := by
        rw [List.head?_append_of_ne_nil _ (by cases u <;> simp at hu_head ⊢)]; exact hu_head
      have hlt_fs : List.Lex (· < ·) (false :: s) s := by
        rw [hs_eq, show false :: (List.replicate a false ++ r) =
            List.replicate a false ++ (false :: r) by
          rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc]
          rfl]
        have h1 : List.Lex (· < ·) (false :: r) r := by
          cases hr : r with
          | nil => simp [hr] at hr_head
          | cons b rs =>
            rw [hr, List.head?_cons, Option.some.injEq] at hr_head; subst hr_head
            exact .rel Bool.false_lt_true
        exact (List.wordLexLe_iff.mp ((wordLexLe_append_left_iff (p := List.replicate a false)
          (a := false :: r) (b := r)).mpr (Or.inr h1))).resolve_left fun heq ↦ by
            have := congrArg List.length heq; simp at this
      have := congrArg List.length (List.wordLexLe_antisymm hmin2 (Or.inr hlt_fs)); simp at this
    exact (max_eq_left (by exact_mod_cast hp_val_pos : (1 : ℚ) ≤ (binWordVal p : ℚ))).symm

/-! ### 2. Sharp Upper Bounds on $C_v$ -/

private lemma exists_min_proper_suffix {v : List Bool} (hv : 2 ≤ v.length) :
    ∃ p s : List Bool, p ≠ [] ∧ s ≠ [] ∧ v = p ++ s ∧
      ∀ p' s' : List Bool, p' ≠ [] → s' ≠ [] → v = p' ++ s' → List.WordLexLe s s' := by
  let S : List (List Bool) := (List.range (v.length - 1)).map fun k ↦ v.drop (k + 1)
  have hS_mem : ∀ w, w ∈ S ↔ ∃ p', p' ≠ [] ∧ w ≠ [] ∧ v = p' ++ w := fun w ↦ by
    simp only [S, List.mem_map, List.mem_range]; constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨v.take (k + 1), List.ne_nil_of_length_pos (by simp; omega),
        List.ne_nil_of_length_pos (by simp; omega), (List.take_append_drop (k + 1) v).symm⟩
    · rintro ⟨p', hp', hw', heq⟩
      have := List.length_pos_of_ne_nil hp'; have := List.length_pos_of_ne_nil hw'
      have := congrArg List.length heq; simp only [List.length_append] at this
      exact ⟨p'.length - 1, by omega, by rw [show p'.length - 1 + 1 = p'.length by omega, heq,
        List.drop_left]⟩
  have hex : ∀ L : List (List Bool), L ≠ [] → ∃ s ∈ L, ∀ t ∈ L, List.WordLexLe s t := fun L hL ↦ by
    induction L with
    | nil => exact absurd rfl hL
    | cons a ls ih =>
      cases ls with
      | nil =>
        exact ⟨a, List.mem_cons_self, fun t ht ↦ List.mem_singleton.mp ht ▸ List.wordLexLe_refl a⟩
      | cons b bs =>
        obtain ⟨s, hs_mem, hs_min⟩ := ih (List.cons_ne_nil b bs)
        rcases List.wordLexLe_total a s with h | h
        · exact ⟨a, List.mem_cons_self, fun t ht ↦ by
            rcases List.mem_cons.mp ht with rfl | ht'
            · exact List.wordLexLe_refl _
            · exact List.wordLexLe_trans h (hs_min t ht')⟩
        · exact ⟨s, List.mem_cons_of_mem a hs_mem, fun t ht ↦ by
            rcases List.mem_cons.mp ht with rfl | ht' <;> [exact h; exact hs_min t ht']⟩
  obtain ⟨s, hs_mem, hs_min⟩ := hex S (by simp [S]; omega)
  obtain ⟨p, hp, hs, hv_eq⟩ := (hS_mem s).mp hs_mem
  exact ⟨p, s, hp, hs, hv_eq, fun p' s' hp' hs' hv' ↦
    hs_min s' ((hS_mem s').mpr ⟨p', hp', hs', hv'⟩)⟩
private lemma count_true_le_of_occ {v w : List Bool} {k : ℕ}
    (hmatch : (w.drop k).take v.length = v) : v.count true ≤ w.count true := by
  have h1 := (List.take_sublist v.length (w.drop k)).count_le true
  rw [hmatch] at h1; exact h1.trans ((List.drop_sublist k w).count_le true)
private lemma wordOccurrenceCount_replicate_false_append_self {w : List Bool} {j : ℕ}
    (hw_last : w.getLast? = some true) (hj : 1 ≤ j) :
    InfiniteWord.wordOccurrenceCount (w ++ List.replicate j false)
      (List.replicate (j - 1) false ++ (w ++ List.replicate j false)) = 1 := by
  set v := w ++ List.replicate j false
  have hw_pos : 0 < w.length := by cases w <;> simp at hw_last ⊢
  have hv_last_t : v[w.length - 1]? = some true := by
    simp only [v]; rw [List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]
    exact hw_last
  refine wordOccurrenceCount_eq_one_of_unique (k₀ := j - 1)
    (List.ne_nil_of_length_pos (by simp [v]; omega)) (by simp) (by simp) fun k hfit hmatch ↦ ?_
  have hk_le : k ≤ j - 1 := by simp at hfit; omega
  by_contra hne; set idx := j - 1 + (w.length - 1) - k; have hget := congrArg (·[idx]?) hmatch
  have hv_idx : v[idx]? = some false := by
    simp only [v]; rw [List.getElem?_append_right (by omega), List.getElem?_replicate]
    simp [show idx - w.length < j by omega]
  rw [List.getElem?_take_of_lt (by simp [v]; omega), List.getElem?_drop,
    show k + idx = (j - 1) + (w.length - 1) by omega, List.getElem?_append_right (by simp),
    List.length_replicate, Nat.add_sub_cancel_left, hv_last_t, hv_idx] at hget; simp at hget
/-- Sharp upper bound on $C_v$: for every `v ∈ V`,
`C_v ≤ 1 / 2` if `v` ends with `true` (`trailingZeros v = 0`), and
`C_v ≤ 1 / 2 ^ (2 * trailingZeros v)` if `v` ends with `false` (`trailingZeros v ≥ 1`). -/
theorem patternConstC_le_of_isNonZeroPattern {v : List Bool} (hv : IsNonZeroPattern v) :
    patternConstC v ≤
      if trailingZeros v = 0 then (1 : ℚ) / 2 else 1 / (2 : ℚ) ^ (2 * trailingZeros v) := by
  have ⟨hv2, htrue⟩ := isNonZeroPattern_iff.mp hv
  split_ifs with hj0
  · have hlast : v.getLast? = some true := by
      have hne_f := trailingZeros_eq_zero_iff.mp hj0
      cases h : v.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp h) (List.ne_nil_of_length_pos (by omega))
      | some b => cases b <;> [exact absurd h hne_f; rfl]
    obtain ⟨p, s, hp, hs, hv_eq, hmin⟩ := exists_min_proper_suffix hv2
    rw [patternConstC_eq_of_getLast_true hv hlast hp hs hv_eq hmin]
    have hv_init : v = v.take (v.length - 1) ++ [true] := by
      have hne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
      have := List.dropLast_append_getLast hne
      rw [Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hlast),
        List.dropLast_eq_take] at this; exact this.symm
    rcases List.wordLexLe_iff.mp (hmin (v.take (v.length - 1)) [true]
      (List.ne_nil_of_length_pos (by simp; omega)) (by decide) hv_init) with rfl | hlt
    · norm_num
    · cases hs_c : s with
      | nil => exact absurd hs_c hs
      | cons b bs =>
        rw [hs_c] at hlt; cases b
        · rw [binWordVal_cons, List.length_cons, Bool.toNat_false, mul_zero, zero_add, pow_succ',
            div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (binWordVal bs : ℚ) < (2 : ℚ) ^ bs.length := by
            exact_mod_cast binWordVal_lt_two_pow bs
          linarith
        · cases hlt with | rel h => cases h | cons h => cases h
  · have hj_pos : 1 ≤ trailingZeros v := Nat.pos_of_ne_zero hj0
    obtain ⟨u, hu_head, hu_last, hv_eq⟩ := exists_leading_trailing_zeros_decomp htrue
    set i := leadingZeros v; set j := trailingZeros v; set w := List.replicate i false ++ u
    have hu_pos : 0 < u.length := by cases u <;> simp at hu_head ⊢
    have hv_wj : v = w ++ List.replicate j false := hv_eq
    have hv_len_wj : v.length = w.length + j := by rw [hv_wj]; simp
    have hw_len : w.length = v.length - j := by omega
    have hw_pos : 1 ≤ w.length := by simp [w]; omega
    have hw_last : w.getLast? = some true := by
      rw [List.getLast?_append_of_ne_nil _ (List.ne_nil_of_length_pos hu_pos)]; exact hu_last
    have hv_ne : v ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hv_last_t : v[w.length - 1]? = some true := by
      rw [hv_wj, List.getElem?_append_left (by omega), ← List.getLast?_eq_getElem?]; exact hw_last
    set x := List.replicate (j - 1) false ++ [true] ++ List.replicate (w.length - 1) false
    have hx_len : x.length = v.length - 1 := by simp [x]; omega
    suffices hex : ∃ y : List Bool, IsLimitCongSolution v x y by
      obtain ⟨y, hy⟩ := hex
      have hsp := minLimitCongPair_spec (exists_isLimitCongSolution_of_isNonZeroPattern hv)
      have hval_le : binWordVal (minLimitCongPair v).1 ≤ 2 ^ (w.length - 1) :=
        (show binWordVal x = 2 ^ (w.length - 1) by simp [x]) ▸
          (wordLexLe_iff_binWordVal_le (by rw [(isLimitCongSolution_iff.mp hsp.1).1, hx_len])).mp
            (hsp.2 x y hy).1
      rw [patternConstC_of_isNonZeroPattern hv,
        show trailingZeros v + v.length - 1 = 2 * j + (w.length - 1) by omega, pow_add,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have : (binWordVal (minLimitCongPair v).1 : ℚ) ≤ (2 : ℚ) ^ (w.length - 1) := by
        exact_mod_cast hval_le
      nlinarith [show (0 : ℚ) < (2 : ℚ) ^ (2 * j) by positivity]
    by_cases hix : InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) ≠ 0
    · have hi_pos : 1 ≤ i := by
        by_contra! h0; exact hix (wordOccurrenceCount_eq_zero_of_lt
          (by simp [show i = 0 by omega, hx_len]; omega))
      have hix_one : InfiniteWord.wordOccurrenceCount v (List.replicate i false ++ x) = 1 := by
        rw [InfiniteWord.wordOccurrenceCount_def, Finset.card_ne_zero] at hix
        obtain ⟨k₀, hk₀⟩ := hix; simp only [Finset.mem_filter] at hk₀
        refine wordOccurrenceCount_eq_one_of_unique (k₀ := k₀) hv_ne hk₀.2.1 hk₀.2.2
          fun k _ hmatch ↦ ?_
        have hpos_eq : ∀ k', ((List.replicate i false ++ x).drop k').take v.length = v →
            k' + i = i + (j - 1) := fun k' hm' ↦ by
          have hvi : v[i]? = some true := by
            rw [hv_eq, List.append_assoc, List.getElem?_append_right (by simp),
              List.length_replicate, Nat.sub_self]
            cases u with
            | nil => simp at hu_head
            | cons b us =>
              simp only [List.head?_cons, Option.some.injEq] at hu_head; subst hu_head; simp
          have hget := congrArg (·[i]?) hm'
          have hi_lt_v : i < v.length := by
            have := congrArg List.length hv_eq; simp [w] at this; omega
          rw [List.getElem?_take_of_lt hi_lt_v, List.getElem?_drop, hvi,
            show List.replicate i false ++ x =
              List.replicate (i + j - 1) false ++ ([true] ++ List.replicate (w.length - 1) false) by
              simp only [x, ← List.append_assoc, ← List.replicate_add]
              rw [show i + (j - 1) = i + j - 1 by omega, List.append_assoc]] at hget
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
            simp [show k' + i < i + j - 1 by omega] at hget
          · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
              show k' + i - (i + j - 1) = (k' + i - (i + j - 1) - 1) + 1 by omega,
              List.singleton_append, List.getElem?_cons_succ, List.getElem?_replicate] at hget
            split_ifs at hget; simp at hget
        have h1 := hpos_eq k hmatch; have h2 := hpos_eq k₀ hk₀.2.2; omega
      have hv0 : v[0]? = some false := by
        rw [hv_wj]; dsimp only [w]; rw [show i = (i - 1) + 1 by omega, List.replicate_succ]; simp
      have hc2 := wordOccurrenceCount_replicate_true_append_eq_zero (by omega) hv0 hx_len.le
      have hc3 := wordOccurrenceCount_replicate_true_append_eq_zero (by omega) hv0
        (r := List.replicate j false) (by simp; omega)
      exact ⟨List.replicate (v.length - 1) true, isLimitCongSolution_iff.mpr
        ⟨hx_len, by simp, by simp [i, j, hix_one, hc2, hc3]⟩⟩
    · push Not at hix
      by_cases hsuf : 2 * j + 1 ≤ v.length ∧
          List.replicate (j - 1) false ++ [true] ++ List.replicate j false <:+ v
      · rcases hsuf with ⟨hj2_v, ⟨q, hq⟩⟩
        have hq_len : q.length = w.length - j := by
          have := congrArg List.length hq; simp at this; omega
        set y := List.replicate (2 * j - 1) false ++ q
        have hy_len : y.length = v.length - 1 := by simp [y, hq_len]; omega
        have hc3 : InfiniteWord.wordOccurrenceCount v (y ++ List.replicate j false) = 0 := by
          refine wordOccurrenceCount_eq_zero_of_forall fun k _ hmatch ↦ ?_
          have := count_true_le_of_occ hmatch
          have : v.count true = q.count true + 1 := by rw [← hq]; simp [List.count_replicate]
          have : (y ++ List.replicate j false).count true = q.count true := by
            simp [y, List.count_replicate]
          omega
        have hc2 : InfiniteWord.wordOccurrenceCount v (y ++ x) = 1 := by
          rw [show y ++ x = List.replicate (2 * j - 1) false ++ v ++
              List.replicate (w.length - 1 - j) false by
            simp only [y, x]
            rw [show List.replicate (w.length - 1) false =
                List.replicate j false ++ List.replicate (w.length - 1 - j) false by
              rw [← List.replicate_add, show j + (w.length - 1 - j) = w.length - 1 by omega],
              ← hq]; simp [List.append_assoc]]
          refine wordOccurrenceCount_eq_one_of_unique (k₀ := 2 * j - 1) hv_ne (by simp)
            (by rw [List.append_assoc, List.drop_left' (by simp), List.take_left])
            fun k _ hmatch ↦ ?_
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : ((List.replicate (2 * j - 1) false ++ v ++
                List.replicate (w.length - 1 - j) false).drop k).take v.length =
                List.replicate (2 * j - 1 - k) false ++ v.take (v.length - (2 * j - 1 - k)) := by
              rw [List.drop_append_of_le_length (by simp; omega),
                List.take_append_of_le_length (by simp; omega),
                List.drop_append_of_le_length (by simp; omega), List.drop_replicate,
                List.take_append, List.length_replicate, List.take_of_length_le (by simp; omega)]
            set s := 2 * j - 1 - k; have heq := hmatch.symm.trans hsub
            have hall : ∀ m < v.length, v[m]? = some false := fun m ↦
              Nat.strong_induction_on m fun m ih hm ↦ by
                conv_lhs => rw [heq]
                rcases lt_or_ge m s with hms | hms
                · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
                  simp [hms]
                · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
                    List.getElem?_take_of_lt (by omega)]
                  exact ih (m - s) (by omega) (by omega)
            have := hall (w.length - 1) (by omega); rw [hv_last_t] at this; simp at this
          · have hget := congrArg (·[w.length - 1]?) hmatch
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hv_last_t,
              show List.replicate (2 * j - 1) false ++ v ++
                  List.replicate (w.length - 1 - j) false =
                (List.replicate (2 * j - 1) false ++ w) ++
                  List.replicate (j + (w.length - 1 - j)) false by
                rw [hv_wj, List.replicate_add]; simp [List.append_assoc],
              List.getElem?_append_right (by simp; omega), List.length_append,
              List.length_replicate, List.getElem?_replicate] at hget
            split_ifs at hget; simp at hget
        exact ⟨y, isLimitCongSolution_iff.mpr ⟨hx_len, hy_len, by simp [i, j, hix, hc2, hc3]⟩⟩
      · set y := List.replicate (j - 1) false ++ w
        have hy_len : y.length = v.length - 1 := by simp [y]; omega
        have hc3 : InfiniteWord.wordOccurrenceCount v (y ++ List.replicate j false) = 1 := by
          simpa [y, hv_wj, List.append_assoc] using
            wordOccurrenceCount_replicate_false_append_self hw_last hj_pos
        have hc2 : InfiniteWord.wordOccurrenceCount v (y ++ x) = 0 := by
          refine wordOccurrenceCount_eq_zero_of_forall fun k hfit hmatch ↦ ?_
          have hcat' : y ++ x = (List.replicate (j - 1) false ++ w) ++
              (List.replicate (j - 1) false ++ ([true] ++ List.replicate (w.length - 1) false)) :=
            by simp [y, x, List.append_assoc]
          rcases lt_or_ge k j with hk_lt | hk_ge
          · rcases eq_or_lt_of_le ((Nat.lt_iff_le_pred hj_pos).mp hk_lt) with rfl | hk_lt1
            · have hget := congrArg (·[v.length - 1]?) hmatch
              have hv_end : v[v.length - 1]? = some false := by
                rw [show v[v.length - 1]? = (w ++ List.replicate j false)[v.length - 1]? by
                    rw [hv_wj], List.getElem?_append_right (by omega), List.getElem?_replicate]
                simp [show v.length - 1 - w.length < j by omega]
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hv_end, hcat',
                List.getElem?_append_right (by simp; omega),
                show j - 1 + (v.length - 1) - (List.replicate (j - 1) false ++ w).length = j - 1 by
                  simp; omega, List.getElem?_append_right (by simp), List.length_replicate,
                Nat.sub_self] at hget; simp at hget
            · set idx := (j - 1) + (w.length - 1) - k; have hget := congrArg (·[idx]?) hmatch
              have hv_idx : v[idx]? = some false := by
                rw [hv_wj, List.getElem?_append_right (by omega), List.getElem?_replicate]
                simp [show idx - w.length < j by omega]
              rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hv_idx,
                show k + idx = (j - 1) + (w.length - 1) by omega, hcat',
                List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
                List.length_replicate, Nat.add_sub_cancel_left, ← List.getLast?_eq_getElem?,
                hw_last] at hget; simp at hget
          · have hget := congrArg (·[w.length - 1]?) hmatch
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, hv_last_t, hcat',
              List.getElem?_append_right (by simp; omega)] at hget
            have hk_eq : k = 2 * j - 1 := by
              by_contra hne
              set off := k + (w.length - 1) - (List.replicate (j - 1) false ++ w).length
              rcases lt_or_gt_of_ne (show off ≠ j - 1 by simp [off]; omega) with hlt | hgt
              · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
                simp [hlt] at hget
              · rw [List.getElem?_append_right (by simp; omega), List.length_replicate] at hget
                obtain ⟨r, hr⟩ : ∃ r, off - (j - 1) = r + 1 := ⟨off - (j - 1) - 1, by omega⟩
                rw [hr, List.singleton_append, List.getElem?_cons_succ, List.getElem?_replicate]
                  at hget
                split_ifs at hget; simp at hget
            have hj2_v : 2 * j + 1 ≤ v.length := by simp [hy_len, hx_len] at hfit; omega
            apply hsuf; refine ⟨hj2_v, v.take (v.length - 2 * j), ?_⟩
            have hd := congrArg (List.drop (v.length - 2 * j)) hmatch
            rw [List.drop_take, List.drop_drop, hcat',
              show k + (v.length - 2 * j) = (List.replicate (j - 1) false ++ w).length by
                simp [hk_eq]; omega,
              List.drop_left, show v.length - (v.length - 2 * j) = 2 * j by omega] at hd
            have hdrop_v : v.drop (v.length - 2 * j) =
                List.replicate (j - 1) false ++ [true] ++ List.replicate j false := by
              rw [← hd, List.take_append, List.length_replicate,
                List.take_of_length_le (by simp; omega), List.append_assoc]; congr 1
              rw [show 2 * j - (j - 1) = j + 1 by omega, List.singleton_append,
                List.take_succ_cons, List.take_replicate, Nat.min_eq_left (by omega)]; rfl
            rw [← hdrop_v, List.take_append_drop]
        exact ⟨y, isLimitCongSolution_iff.mpr ⟨hx_len, hy_len, by simp [i, j, hix, hc2, hc3]⟩⟩
/-- Sharpness of the upper bound on $C_v$: `C_{1^l} = 1 / 2` for
all `l ≥ 2`. -/
theorem patternConstC_replicate_true {l : ℕ} (hl : 2 ≤ l) :
    patternConstC (List.replicate l true) = 1 / 2 := by
  have hv : IsNonZeroPattern (List.replicate l true) :=
    isNonZeroPattern_iff.mpr ⟨by simp [hl], List.mem_replicate.mpr ⟨by omega, rfl⟩⟩
  have hlast : (List.replicate l true).getLast? = some true := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [List.replicate_succ', List.getLast?_append_of_ne_nil _ (by decide)]; rfl
  have hv_eq : List.replicate l true = List.replicate (l - 1) true ++ [true] := by
    conv_lhs => rw [show l = (l - 1) + 1 by omega, List.replicate_succ']
  rw [patternConstC_eq_of_getLast_true hv hlast (List.ne_nil_of_length_pos (by simp; omega))
    (by decide) hv_eq]
  · norm_num
  · intro p' s' _ hs' heq
    cases s' with
    | nil => exact absurd rfl hs'
    | cons b bs =>
      have hb : b = true :=
        (List.mem_replicate.mp (heq ▸ List.mem_append_right p' List.mem_cons_self)).2
      subst hb; exact wordLexLe_of_isPrefix ⟨bs, rfl⟩
/-- Sharpness of the upper bound on $C_v$: `C_{0 1^l} = 1 / 2` for
all `l ≥ 1`. -/
theorem patternConstC_false_cons_replicate_true {l : ℕ} (hl : 1 ≤ l) :
    patternConstC (false :: List.replicate l true) = 1 / 2 := by
  have hv : IsNonZeroPattern (false :: List.replicate l true) := isNonZeroPattern_iff.mpr
    ⟨by simp; omega, List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by omega, rfl⟩)⟩
  have hlast : (false :: List.replicate l true).getLast? = some true := by
    obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
    rw [show false :: List.replicate (k + 1) true = (false :: List.replicate k true) ++ [true] by
      rw [List.replicate_succ']; rfl, List.getLast?_append_of_ne_nil _ (by decide)]; rfl
  have hv_eq : false :: List.replicate l true =
      (false :: List.replicate (l - 1) true) ++ [true] := by
    rw [show l = (l - 1) + 1 by omega, List.replicate_succ']; rfl
  rw [patternConstC_eq_of_getLast_true hv hlast (List.cons_ne_nil _ _) (by decide) hv_eq]
  · norm_num
  · intro p' s' hp' hs' heq
    cases p' with
    | nil => exact absurd rfl hp'
    | cons a ps =>
      cases s' with
      | nil => exact absurd rfl hs'
      | cons b bs =>
        have hmem : b ∈ List.replicate l true := by
          rw [(List.cons.inj heq).2]; exact List.mem_append_right ps List.mem_cons_self
        have hb : b = true := (List.mem_replicate.mp hmem).2
        subst hb; exact wordLexLe_of_isPrefix ⟨bs, rfl⟩
/-- Sharpness of the upper bound on $C_v$:
`C_{1 0^j} = 1 / 2^(2 * j)` for all `j ≥ 1`. -/
theorem patternConstC_true_cons_replicate_false {j : ℕ} (hj : 1 ≤ j) :
    patternConstC (true :: List.replicate j false) = 1 / (2 : ℚ) ^ (2 * j) := by
  have hv : IsNonZeroPattern (true :: List.replicate j false) :=
    isNonZeroPattern_iff.mpr ⟨by simp; omega, List.mem_cons_self⟩
  have htr : trailingZeros (true :: List.replicate j false) = j := by
    rw [trailingZeros_def, List.reverse_cons, List.reverse_replicate]
    induction j with | zero => rfl | succ n _ => simp [List.replicate_succ]
  refine le_antisymm (by simpa [htr, show j ≠ 0 by omega] using
      patternConstC_le_of_isNonZeroPattern hv) ?_
  have hpos := patternConstC_pos_of_isNonZeroPattern hv
  rw [patternConstC_of_isNonZeroPattern hv] at hpos
  have hval_pos : 0 < binWordVal (minLimitCongPair (true :: List.replicate j false)).1 := by
    exact_mod_cast (div_pos_iff_of_pos_right (by positivity)).mp hpos
  rw [patternConstC_of_isNonZeroPattern hv, htr,
    show (true :: List.replicate j false).length = j + 1 by simp,
    show j + (j + 1) - 1 = 2 * j by omega]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hval_pos) (by positivity)

/-! ### 3. Bounds on Upper Limits $L_{0,v}, L_v$ -/

private lemma thueMorse_progLenFrom_zero_two_pow_even_sub_one_ge {m : ℕ} :
    ((2 ^ (2 * m) : ℕ) : ℕ∞) ≤ patternProgLenFrom [true] 0 (2 ^ (2 * m) - 1) := by
  rw [patternProgLenFrom_singleton_true, natCast_le_monoProgLenFrom_iff]; intro i hi
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [zero_add, thueMorse_zero, show i * (2 ^ (2 * m) - 1) =
        2 ^ (2 * m) * (i - 1) + (2 ^ (2 * m) - 1 - (i - 1)) by
        zify [Nat.one_le_two_pow (n := 2 * m), show 1 ≤ i by omega,
          show i - 1 ≤ 2 ^ (2 * m) - 1 by omega]; ring,
      thueMorse_two_pow_mul_add (by omega), thueMorse_two_pow_sub_one_sub (by omega)]
    simp [show (2 * m) % 2 = 0 by omega]
private lemma isNonZeroPattern_of_mem_true_ne_singleton {v : List Bool} (hv : v ≠ [])
    (htrue : true ∈ v) (hv1 : v ≠ [true]) : IsNonZeroPattern v :=
  isNonZeroPattern_iff.mpr ⟨by
    cases v with
    | nil => exact absurd rfl hv
    | cons b vs =>
      cases vs with
      | nil => cases b <;> [simp at htrue; exact absurd rfl hv1]
      | cons _ _ => simp,
    htrue⟩
/-- Lower bound `C_v ≤ L_{0,v}` for every nonempty binary pattern `v ≠ []`. -/
theorem patternConstC_le_limsupProgRatioFromZero {v : List Bool} (hv : v ≠ []) :
    ENNReal.ofReal (patternConstC v : ℝ) ≤ limsupProgRatioFromZero v := by
  by_cases htrue : true ∈ v
  · by_cases hv1 : v = [true]
    · subst hv1; simp only [patternConstC_singleton_true, Rat.cast_one, ENNReal.ofReal_one]
      rw [limsupProgRatioFromZero_def]; refine Filter.le_limsup_of_frequently_le ?_
      rw [Filter.frequently_atTop]; intro N
      refine ⟨2 ^ (2 * (N + 1)) - 1, ?_, ?_⟩
      · have := lt_of_lt_of_le (Nat.lt_two_pow_self (n := N + 1))
          (Nat.pow_le_pow_right Nat.zero_lt_two (show N + 1 ≤ 2 * (N + 1) by omega)); omega
      · have hd_pos : 0 < 2 ^ (2 * (N + 1)) - 1 := by
          have := @Nat.one_lt_two_pow (2 * (N + 1)) (by omega); omega
        rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast hd_pos.ne'))
          (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
        exact (show ((2 ^ (2 * (N + 1)) - 1 : ℕ) : ℝ≥0∞) ≤ ((2 ^ (2 * (N + 1)) : ℕ) : ℝ≥0∞) by
          exact_mod_cast Nat.sub_le (2 ^ (2 * (N + 1))) 1).trans
          (ENat.toENNReal_mono (thueMorse_progLenFrom_zero_two_pow_even_sub_one_ge (m := N + 1)))
    · have hcl := mapClusterPt_patternProgLenFrom_zero_div_ennreal
        (isNonZeroPattern_of_mem_true_ne_singleton hv htrue hv1) 0 1 le_rfl
      simp only [pow_zero, Nat.cast_one, one_pow, mul_one, div_one] at hcl
      rw [limsupProgRatioFromZero_def]; exact hcl.le_limsup
  · rw [patternConstC_of_not_mem_true htrue]; simp
/-- Monotonicity `L_{0,v} ≤ L_v` for every binary pattern `v`. -/
theorem limsupProgRatioFromZero_le_limsupProgRatio (v : List Bool) :
    limsupProgRatioFromZero v ≤ limsupProgRatio v := by
  rw [limsupProgRatioFromZero_def, limsupProgRatio_def]
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun d ↦ ?_)
  gcongr; rw [patternProgLenFrom_def, patternProgLen_def]
  exact monoProgLenFrom_le_monoProgLen _ 0 d
private lemma patternProgLen_singleton_false_le_two_mul_of_five_le {d : ℕ} (hd : 5 ≤ d) :
    patternProgLen [false] d ≤ (2 * d : ℕ∞) := by
  set k := binLength d; have hd_lt : d < 2 ^ k := lt_two_pow_binLength d
  have hd_ge : 2 ^ (k - 1) ≤ d := two_pow_pred_le_of_pos (by omega)
  have hk_ge : 3 ≤ k := by
    by_contra! hlt
    have : 2 ^ k ≤ 4 := (Nat.pow_le_pow_right Nat.zero_lt_two (show k ≤ 2 by omega)).trans
      (by decide)
    omega
  have h8 : 8 ≤ 2 ^ k := (by decide : 8 ≤ 2 ^ 3).trans (Nat.pow_le_pow_right Nat.zero_lt_two hk_ge)
  have h2k_le : 2 ^ k ≤ 2 * d := by rw [show k = (k - 1) + 1 by omega, pow_succ']; omega
  rcases eq_or_lt_of_le ((Nat.lt_iff_le_pred (by positivity)).mp hd_lt) with hd_eq | hd_lt'
  · rw [hd_eq, patternProgLen_singleton_false_two_pow_sub_one (by omega)]
    split_ifs <;> norm_cast <;> omega
  · exact (patternProgLen_singleton_false_le_two_pow (k := k) (by omega) (by omega)
      (by omega)).trans (by exact_mod_cast h2k_le)
/-- Universal upper bound `L_v ≤ 2 ^ |v|` for every nonempty binary pattern `v ≠ []`. -/
theorem limsupProgRatio_le_two_pow {v : List Bool} (hv : v ≠ []) :
    limsupProgRatio v ≤ (2 ^ v.length : ℝ≥0∞) := by
  rw [limsupProgRatio_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault)
    (Filter.eventually_atTop.mpr ⟨5, fun d hd5 ↦ ?_⟩)
  have hd_pos : 1 ≤ d := by omega
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast (show d ≠ 0 by omega)))
    (Or.inl (ENNReal.natCast_ne_top d))]
  rcases lt_or_ge v.length 2 with hv_lt | hv2
  · cases v with
    | nil => exact absurd rfl hv
    | cons a vs =>
      have hvs : vs = [] := List.length_eq_zero_iff.mp (by simpa using hv_lt); subst hvs
      simp only [List.length_singleton, pow_one]
      have hle : patternProgLen [a] d ≤ (2 * d : ℕ∞) := by
        cases a
        · exact patternProgLen_singleton_false_le_two_mul_of_five_le hd5
        · exact (patternProgLen_singleton_true_le_singleton_false hd_pos).trans
            (patternProgLen_singleton_false_le_two_mul_of_five_le hd5)
      simpa using ENat.toENNReal_mono hle
  · refine (patternProgLen_le_two_zpow_mul hv2 hd_pos).2.trans ?_; gcongr
    calc (2 : ℝ≥0∞) ^ ((v.length : ℤ) - (padicValNat 2 d : ℤ))
        ≤ (2 : ℝ≥0∞) ^ (v.length : ℤ) := ENNReal.zpow_le_of_le (by norm_num) (by omega)
      _ = (2 : ℝ≥0∞) ^ v.length := zpow_natCast _ _
/-- For every all-zero pattern `0^i` (`1 ≤ i`), `L_{0, 0^i} = 0`. -/
theorem limsupProgRatioFromZero_replicate_false {i : ℕ} (hi : 1 ≤ i) :
    limsupProgRatioFromZero (List.replicate i false) = 0 := by
  rw [limsupProgRatioFromZero_def, ← le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  by_cases hε_top : ε = ⊤
  · subst hε_top; exact le_top
  · obtain ⟨M, hM⟩ := exists_nat_gt ((2 ^ i : ℝ) / ε.toReal)
    refine Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.eventually_atTop.mpr ⟨max M 1, fun d hd ↦ ?_⟩)
    have hd_pos : 1 ≤ d := le_trans (le_max_right M 1) hd
    have hbd := ENat.toENNReal_mono (patternProgLenFrom_replicate_false_zero_le hi hd_pos)
    refine (ENNReal.div_le_div_right (by simpa using hbd) _).trans ?_
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by exact_mod_cast (show d ≠ 0 by omega)))
      (Or.inl (ENNReal.natCast_ne_top d))]
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have h1 : (2 ^ i : ℝ) < ε.toReal * (M : ℝ) := by have := (div_lt_iff₀ hε_pos).mp hM; linarith
    have hMd : (M : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_trans (le_max_left M 1) hd
    have h3 := ENNReal.ofReal_le_ofReal (show (2 ^ i : ℝ) ≤ ε.toReal * (d : ℝ) by nlinarith)
    rw [ENNReal.ofReal_mul hε_pos.le, ENNReal.ofReal_toReal hε_top, ENNReal.ofReal_natCast] at h3
    simpa using h3
private lemma wordOccurrenceCount_rep_false_append_true_append {i : ℕ} (hi : 1 ≤ i)
    (a b : List Bool) :
    InfiniteWord.wordOccurrenceCount (List.replicate i false) (a ++ [true] ++ b) =
      InfiniteWord.wordOccurrenceCount (List.replicate i false) a +
        InfiniteWord.wordOccurrenceCount (List.replicate i false) b := by
  rw [InfiniteWord.wordOccurrenceCount_def, InfiniteWord.wordOccurrenceCount_def,
    InfiniteWord.wordOccurrenceCount_def, Finset.card_filter, Finset.card_filter,
    Finset.card_filter, List.length_append, List.length_append, List.length_singleton,
    Finset.sum_range_add, Finset.sum_range_add]
  have hmid : (∑ x ∈ Finset.range 1,
      if a.length + x + (List.replicate i false).length ≤ a.length + 1 + b.length ∧
          (((a ++ [true] ++ b).drop (a.length + x)).take (List.replicate i false).length =
            List.replicate i false) then 1 else 0) = 0 := by
    rw [Finset.range_one, Finset.sum_singleton, add_zero, ite_eq_right_iff]; rintro ⟨_, heq⟩
    rw [List.length_replicate, List.append_assoc, List.drop_left] at heq
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩; simp [List.replicate_succ] at heq
  rw [hmid, add_zero]; congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt := Finset.mem_range.mp hj; rw [List.length_replicate]
    refine if_congr ⟨fun ⟨_, heq⟩ ↦ ?_, fun ⟨hfit, heq⟩ ↦ ⟨by omega, ?_⟩⟩ rfl rfl
    · have hfit : j + i ≤ a.length := by
        by_contra! hgt; set k := a.length - j; have hlhs := congrArg (·[k]?) heq
        rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, show j + k = a.length by omega,
          List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self, List.cons_append,
          List.getElem?_cons_zero, List.getElem?_replicate] at hlhs
        simp [show k < i by omega] at hlhs
      rw [List.append_assoc, List.drop_append_of_le_length hj_lt.le,
        List.take_append_of_le_length (by simp; omega)] at heq; exact ⟨hfit, heq⟩
    · rwa [List.append_assoc, List.drop_append_of_le_length hj_lt.le,
        List.take_append_of_le_length (by simp; omega)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (a ++ [true] ++ b).drop (a.length + 1 + j) = b.drop j by
      rw [show a.length + 1 + j = (a ++ [true]).length + j by simp, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left],
      List.length_replicate]; simp [Nat.add_assoc]
private lemma patternProgLen_replicate_false_two_pow_add_one_ge {i k : ℕ} (hi : 1 ≤ i)
    (hk : 1 ≤ k) :
    ((2 ^ (k - 1) : ℕ) : ℕ∞) ≤ patternProgLen (List.replicate i false) (2 ^ k + 1) := by
  rw [patternProgLen_def, natCast_le_monoProgLen_iff]
  refine ⟨2 ^ (k - 1) * (2 ^ k + 1), natCast_le_monoProgLenFrom_iff.mpr fun t ht ↦ ?_⟩
  have hval : ∀ m, 2 ^ (k - 1) ≤ m → m < 2 ^ k →
      patternWord (List.replicate i false) (m * (2 ^ k + 1)) = false := fun m hm1 hm2 ↦ by
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le (by positivity) hm1
    have hbl : binLength m = k := by
      have := binLength_eq_of_Ico_two_pow hm1 (by simpa [Nat.sub_add_cancel hk] using hm2); omega
    have hbe : binExpansion (m * (2 ^ k + 1)) = binExpansion m ++ binExpansion m := by
      rw [show m * (2 ^ k + 1) = 2 ^ k * m + m by ring, binExpansion_two_pow_mul_add hm_pos hm2,
        paddedBinWord_eq_replicate_append_binExpansion hm2, length_binExpansion, hbl, Nat.sub_self,
        List.replicate_zero, List.nil_append]
    have hhead := head?_binExpansion_of_pos hm_pos
    cases hbe_m : binExpansion m with
    | nil => simp [hbe_m] at hhead
    | cons b r =>
      rw [hbe_m, List.head?_cons, Option.some.injEq] at hhead; subst hhead
      have hcnt : patternCount (List.replicate i false) (m * (2 ^ k + 1)) =
          2 * InfiniteWord.wordOccurrenceCount (List.replicate i false) r := by
        simp only [patternCount_def, show true ∉ List.replicate i false by simp, ↓reduceIte, hbe,
          hbe_m]
        rw [show (true :: r) ++ (true :: r) = (true :: r) ++ [true] ++ r by simp,
          wordOccurrenceCount_rep_false_append_true_append hi,
          show true :: r = [] ++ [true] ++ r by simp,
          wordOccurrenceCount_rep_false_append_true_append hi,
          InfiniteWord.wordOccurrenceCount_nil_right, zero_add]; omega
      rw [patternWord_def, hcnt]; simp
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  rw [show 2 ^ (k - 1) * (2 ^ k + 1) + t * (2 ^ k + 1) = (2 ^ (k - 1) + t) * (2 ^ k + 1) by ring,
    hval (2 ^ (k - 1) + t) (by omega) (by omega), hval (2 ^ (k - 1)) le_rfl (by omega)]
/-- Strict positivity `0 < L_v` for every nonempty binary pattern `v ≠ []`. -/
theorem limsupProgRatio_pos {v : List Bool} (hv : v ≠ []) : 0 < limsupProgRatio v := by
  by_cases htrue : true ∈ v
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (patternConstC v : ℝ) := by
      rw [ENNReal.ofReal_pos]; by_cases hv1 : v = [true]
      · subst hv1; norm_num
      · exact_mod_cast patternConstC_pos_of_isNonZeroPattern
          (isNonZeroPattern_of_mem_true_ne_singleton hv htrue hv1)
    exact hpos.trans_le ((patternConstC_le_limsupProgRatioFromZero hv).trans
      (limsupProgRatioFromZero_le_limsupProgRatio v))
  · have hv_rep : v = List.replicate v.length false :=
      List.eq_replicate_iff.mpr ⟨rfl, fun b hb ↦ by
        cases b with | false => rfl | true => exact absurd hb htrue⟩
    rw [hv_rep]; have hv_pos := List.length_pos_of_ne_nil hv
    have hge_q : (1 / 4 : ℝ≥0∞) ≤ limsupProgRatio (List.replicate v.length false) := by
      rw [limsupProgRatio_def]; refine Filter.le_limsup_of_frequently_le ?_
      rw [Filter.frequently_atTop]; intro N; set k := N + 2
      refine ⟨2 ^ k + 1, by have := Nat.lt_two_pow_self (n := k); omega, ?_⟩
      rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (ENNReal.natCast_ne_top _))]
      refine le_trans ?_ (ENat.toENNReal_mono
        (patternProgLen_replicate_false_two_pow_add_one_ge hv_pos (k := k) (by omega)))
      rw [one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
      have h4 : 2 ^ k + 1 ≤ 4 * 2 ^ (k - 1) := by
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
        have := @Nat.one_le_two_pow (k - 1); omega
      exact_mod_cast h4
    exact lt_of_lt_of_le (by norm_num) hge_q
/-- Finiteness `L_v ≠ ⊤` for every nonempty binary pattern `v ≠ []`. -/
theorem limsupProgRatio_ne_top {v : List Bool} (hv : v ≠ []) : limsupProgRatio v ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (by norm_num)) (limsupProgRatio_le_two_pow hv)
/-- Finiteness `L_{0,v} ≠ ⊤` for every nonempty binary pattern `v ≠ []`. -/
theorem limsupProgRatioFromZero_ne_top {v : List Bool} (hv : v ≠ []) :
    limsupProgRatioFromZero v ≠ ⊤ :=
  ne_top_of_le_ne_top (limsupProgRatio_ne_top hv) (limsupProgRatioFromZero_le_limsupProgRatio v)

/-! ### 4. Open Conjectures -/

/-- Open conjecture: for all `v ∈ V ∪ {1}`, the set of limit points
of `(A_v(0, d) / d)_{d ≥ 1}` equals `{C_v / (2^l m^2) : l, m ∈ ℕ, m ≥ 1} ∪ {0}`, and in particular
`L_{0, v} = C_v`. -/
def ConjectureLimitPoints : Prop :=
  ∀ v : List Bool, (IsNonZeroPattern v ∨ v = [true]) →
    {x : ℝ | MapClusterPt x Filter.atTop
      (fun d : ℕ ↦ ((patternProgLenFrom v 0 d).toNat : ℝ) / (d : ℝ))} =
    {x : ℝ | ∃ l m : ℕ, 1 ≤ m ∧ x = (patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2)} ∪ {0} ∧
    limsupProgRatioFromZero v = ENNReal.ofReal (patternConstC v : ℝ)
theorem conjectureLimitPoints_def : ConjectureLimitPoints =
    ∀ v : List Bool, (IsNonZeroPattern v ∨ v = [true]) →
      {x : ℝ | MapClusterPt x Filter.atTop
        (fun d : ℕ ↦ ((patternProgLenFrom v 0 d).toNat : ℝ) / (d : ℝ))} =
      {x : ℝ | ∃ l m : ℕ, 1 ≤ m ∧ x = (patternConstC v : ℝ) / (2 ^ l * (m : ℝ) ^ 2)} ∪ {0} ∧
      limsupProgRatioFromZero v = ENNReal.ofReal (patternConstC v : ℝ) :=
  by rfl
/-- Open conjecture: for all `v ∈ V \ {11}` and `d ≥ 2^{2|v| + 1}`,
`A_v(0, d) ≤ C_v d + B_v` with equality iff `d = 2^j (2^k + 1)` for some `k ≥ 2|v| - 2`. -/
def ConjectureUpperBound : Prop :=
  ∀ v : List Bool, IsNonZeroPattern v → v ≠ [true, true] →
    ∀ d : ℕ, 2 ^ (2 * v.length + 1) ≤ d →
      ((patternProgLenFrom v 0 d).toNat : ℚ) ≤ patternConstC v * (d : ℚ) + patternConstB v ∧
      (((patternProgLenFrom v 0 d).toNat : ℚ) = patternConstC v * (d : ℚ) + patternConstB v ↔
        ∃ k : ℕ, 2 * v.length - 2 ≤ k ∧ d = 2 ^ trailingZeros v * (2 ^ k + 1))
theorem conjectureUpperBound_def : ConjectureUpperBound =
    ∀ v : List Bool, IsNonZeroPattern v → v ≠ [true, true] →
      ∀ d : ℕ, 2 ^ (2 * v.length + 1) ≤ d →
        ((patternProgLenFrom v 0 d).toNat : ℚ) ≤ patternConstC v * (d : ℚ) + patternConstB v ∧
        (((patternProgLenFrom v 0 d).toNat : ℚ) = patternConstC v * (d : ℚ) + patternConstB v ↔
          ∃ k : ℕ, 2 * v.length - 2 ≤ k ∧ d = 2 ^ trailingZeros v * (2 ^ k + 1)) := by rfl
/-- Open conjecture: for all `d ≥ 1`, `A_t(d) ≤ d + 5`, with equality
iff `d = 2^k - 1` for some even `k ≥ 2`. -/
def ConjectureThueMorseBound : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    monoProgLen TauCeti.thueMorse d ≤ (d + 5 : ℕ∞) ∧
    (monoProgLen TauCeti.thueMorse d = (d + 5 : ℕ∞) ↔
      ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ d = 2 ^ k - 1)
theorem conjectureThueMorseBound_def : ConjectureThueMorseBound =
    ∀ d : ℕ, 1 ≤ d →
      monoProgLen TauCeti.thueMorse d ≤ (d + 5 : ℕ∞) ∧
      (monoProgLen TauCeti.thueMorse d = (d + 5 : ℕ∞) ↔
        ∃ k : ℕ, 2 ≤ k ∧ Even k ∧ d = 2 ^ k - 1) := by rfl
/-- Open conjecture: for all `d ≥ 23`, `A_r(d) ≤ (d + 7) / 2`, with
equality iff `d = 2^k - 1` for some odd `k ≥ 5`. -/
def ConjectureRudinShapiroBound : Prop :=
  ∀ d : ℕ, 23 ≤ d →
    2 * monoProgLen TauCeti.rudinShapiro d ≤ (d + 7 : ℕ∞) ∧
    (2 * monoProgLen TauCeti.rudinShapiro d = (d + 7 : ℕ∞) ↔
      ∃ k : ℕ, 5 ≤ k ∧ Odd k ∧ d = 2 ^ k - 1)
theorem conjectureRudinShapiroBound_def : ConjectureRudinShapiroBound =
    ∀ d : ℕ, 23 ≤ d →
      2 * monoProgLen TauCeti.rudinShapiro d ≤ (d + 7 : ℕ∞) ∧
      (2 * monoProgLen TauCeti.rudinShapiro d = (d + 7 : ℕ∞) ↔
        ∃ k : ℕ, 5 ≤ k ∧ Odd k ∧ d = 2 ^ k - 1) := by rfl
/-- Open conjecture (dyadic Rudin–Shapiro maximum): for all `k ≥ 5`,
`max_{1 ≤ d ≤ 2^k - 2} A_r(d) ≤ 2^{k - 1}` and `A_r(2^k - 1)` equals `2^{k - 1} + 1` for even `k`
and `2^{k - 1} + 3` for odd `k`. -/
def ConjectureRudinShapiroDyadicMax : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    (Finset.Icc 1 (2 ^ k - 2)).sup (monoProgLen TauCeti.rudinShapiro) ≤ (2 ^ (k - 1) : ℕ∞) ∧
    monoProgLen TauCeti.rudinShapiro (2 ^ k - 1) =
      if Even k then (2 ^ (k - 1) + 1 : ℕ∞) else (2 ^ (k - 1) + 3 : ℕ∞)
theorem conjectureRudinShapiroDyadicMax_def : ConjectureRudinShapiroDyadicMax =
    ∀ k : ℕ, 5 ≤ k →
      (Finset.Icc 1 (2 ^ k - 2)).sup (monoProgLen TauCeti.rudinShapiro) ≤ (2 ^ (k - 1) : ℕ∞) ∧
      monoProgLen TauCeti.rudinShapiro (2 ^ k - 1) =
        if Even k then (2 ^ (k - 1) + 1 : ℕ∞) else (2 ^ (k - 1) + 3 : ℕ∞) := by rfl

end Papers.arxiv_2204_05287
