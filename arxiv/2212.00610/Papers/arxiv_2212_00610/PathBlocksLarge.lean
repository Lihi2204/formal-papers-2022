module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v2,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.PathBlocks

import Mathlib.Tactic

/-!
# General-`t` Closed-Form Path Coloring (`t ≥ 22`, `m ≥ 7`)

Completes the upper bound `(pathGraph n).IsTToneColorable t (K_t t)` for all `t ≥ 1` and `n : ℕ`
using the modular gap-block family `closedFormBlocks t` (`isTToneColorable_pathGraph_all`).
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Arithmetic Threshold, Parity, and `List` / `Finset` Helpers -/

private lemma seven_le_pathThreshold {t : ℕ} (ht : 22 ≤ t) : 7 ≤ pathThreshold t := by
  by_contra hlt; have h1 := le_choose_two_pathThreshold_succ t
  have h2 : (pathThreshold t + 1).choose 2 ≤ Nat.choose 7 2 := Nat.choose_le_choose 2 (by omega)
  have h3 : Nat.choose 7 2 = 21 := by decide
  omega

private lemma four_le_pathThreshold {t : ℕ} (ht : 7 ≤ t) : 4 ≤ pathThreshold t := by
  by_contra hlt; have h1 := le_choose_two_pathThreshold_succ t
  have h2 : (pathThreshold t + 1).choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 (by omega)
  have h3 : Nat.choose 4 2 = 6 := by decide
  omega

private lemma choose_two_succ (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by
  rw [Nat.choose_succ_succ n 1, Nat.choose_one_right, Nat.add_comm]

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [choose_two_succ]
    cases k with
    | zero => simp
    | succ k' => simp only [Nat.add_sub_cancel] at ih ⊢; linarith

private lemma r0_bounds {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ t - (pathThreshold t).choose 2 ∧ t - (pathThreshold t).choose 2 ≤ pathThreshold t := by
  have h1 := choose_two_pathThreshold_lt ht
  have h2 := le_choose_two_pathThreshold_succ t
  rw [choose_two_succ] at h2; omega

private lemma mod_two_choose_two_add_div_two (m : ℕ) : (m.choose 2 + m / 2) % 2 = 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [choose_two_succ]; omega

private lemma r0_add_d1_even {t : ℕ} (ht : 1 ≤ t) :
    (t - (pathThreshold t).choose 2 +
      (pathThreshold t / 2 + if t % 2 = 1 then 1 else 0)) % 2 = 0 := by
  have hlt := choose_two_pathThreshold_lt ht
  have hsum := mod_two_choose_two_add_div_two (pathThreshold t)
  split_ifs <;> omega

private lemma count_flatten {α : Type*} [BEq α] (L : List (List α)) (x : α) :
    L.flatten.count x = (L.map (fun b ↦ b.count x)).sum := by
  induction L with
  | nil => simp
  | cons b bs ih => simp [List.count_append, ih]

private lemma sum_map_flatMap {α β : Type*} (L : List α) (f : α → List β) (g : β → ℕ) :
    ((L.flatMap f).map g).sum = (L.map (fun a ↦ ((f a).map g).sum)).sum := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, ih]

private lemma sum_listIco_eq_finset (a b : ℕ) (f : ℕ → ℕ) :
    ((listIco a b).map f).sum = ∑ x ∈ Finset.Ico a b, f x := by
  rw [← show (listIco a b).toFinset = Finset.Ico a b by ext x; simp,
    List.sum_toFinset _ (nodup_listIco a b)]

private lemma sum_range_eq_finset (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ x ∈ Finset.range n, f x := by
  rw [← show (List.range n).toFinset = Finset.range n by ext x; simp,
    List.sum_toFinset _ List.nodup_range]

private lemma count_listIco (a b x : ℕ) :
    (listIco a b).count x = if a ≤ x ∧ x < b then 1 else 0 := by
  by_cases hx : a ≤ x ∧ x < b
  · simp only [hx, and_self, ↓reduceIte]
    exact List.count_eq_one_of_mem (nodup_listIco a b) (mem_listIco.mpr hx)
  · simp only [hx, ↓reduceIte]
    exact List.count_eq_zero.mpr fun hmem ↦ hx (mem_listIco.mp hmem)

private lemma sum_ite_le_of_unique {α : Type*} (s : Finset α) (P : α → Prop) [DecidablePred P]
    (R : Prop) [Decidable R] (c : ℕ) (hR : ∀ x ∈ s, P x → R)
    (huniq : ∀ x ∈ s, ∀ y ∈ s, P x → P y → x = y) :
    (∑ x ∈ s, if P x then c else 0) ≤ if R then c else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  by_cases hrc : R
  · simp only [hrc, ↓reduceIte]
    have hcard : (s.filter P).card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦ by
      rw [Finset.mem_filter] at hx hy; exact huniq x hx.1 y hy.1 hx.2 hy.2
    exact (Nat.mul_le_mul_right c hcard).trans_eq (Nat.one_mul c)
  · simp only [hrc, ↓reduceIte]
    have hemp : s.filter P = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx hP ↦ hrc (hR x hx hP)
    simp [hemp]

private lemma length_eq_sum_count_Ico {L : List ℕ} {a b : ℕ}
    (hmem : ∀ x ∈ L, x ∈ Finset.Ico a b) : L.length = ∑ x ∈ Finset.Ico a b, L.count x := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have hy : y ∈ Finset.Ico a b := hmem y (by simp)
    have hys := ih fun x hx ↦ hmem x (by simp [hx])
    have hfn : ∀ x, (y :: ys).count x = ys.count x + (if x = y then 1 else 0) := fun x ↦ by
      rw [List.count_cons]; by_cases hxy : x = y
      · subst hxy; simp
      · simp [beq_false_of_ne (Ne.symm hxy), hxy]
    simp_rw [hfn]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ y, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    simp only [List.length_cons]; omega

private lemma sum_eq_sum_mul_count_Ico {L : List ℕ} {a b : ℕ}
    (hmem : ∀ x ∈ L, x ∈ Finset.Ico a b) : L.sum = ∑ x ∈ Finset.Ico a b, x * L.count x := by
  induction L with
  | nil => simp
  | cons y ys ih =>
    have hy : y ∈ Finset.Ico a b := hmem y (by simp)
    have hys := ih fun x hx ↦ hmem x (by simp [hx])
    have hfn : ∀ x, x * (y :: ys).count x = x * ys.count x + (if x = y then y else 0) := fun x ↦ by
      rw [List.count_cons]; by_cases hxy : x = y
      · subst hxy; simp [mul_add]
      · simp [beq_false_of_ne (Ne.symm hxy), hxy]
    simp_rw [hfn]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ y, ite_eq_left_iff.mpr fun h ↦ absurd hy h]
    simp only [List.sum_cons]; omega

/-! ### 2. Block Decomposition, Multiset Counts, and `K_t` Sum (`t ≥ 7`, `m ≥ 4`) -/

private def cfKPos (t : ℕ) : ℕ :=
  let m := pathThreshold t; let r0 := t - m.choose 2
  let d1 := m / 2 + if t % 2 == 1 then 1 else 0
  if d1 ≤ r0 then (r0 - d1) / 2 else 0

private def cfKNeg (t : ℕ) : ℕ :=
  let m := pathThreshold t; let r0 := t - m.choose 2
  let d1 := m / 2 + if t % 2 == 1 then 1 else 0
  if r0 < d1 then (d1 - r0) / 2 else 0

private def cfStartS (t : ℕ) : ℕ := if t % 2 == 1 then 3 else 2
private def cfEndX (t : ℕ) : ℕ := if t % 2 == 1 then pathThreshold t - 1 else pathThreshold t
private def cfLowX (m : ℕ) : ℕ := (m + 1) / 2 + 1

private def cfPosPairs (t : ℕ) : List (List ℕ) :=
  (List.range (cfKPos t)).flatMap fun j ↦
    [[cfStartS t + j, pathThreshold t + 1], [cfEndX t - j, pathThreshold t + 1]]

private def cfIsRemoved (t b a : ℕ) : Bool :=
  (List.range (cfKPos t)).any fun j ↦ (b == cfStartS t + j && a == cfEndX t - j)

private def cfGmSub (t : ℕ) : List (List ℕ) :=
  let m := pathThreshold t
  (listIco 2 m).flatMap fun b ↦ (listIco (b + 1) (m + 1)).flatMap fun a ↦
    if a + b ≥ m + 2 then
      if (t % 2 == 1) && b == 2 && a == m then [[2, m, m + 1]]
      else if cfIsRemoved t b a then [] else [[b, a]]
    else []

private def cfStarNeg (t : ℕ) : List (List ℕ) :=
  (List.range (cfKNeg t)).map fun j ↦ [pathThreshold t - 2 * j - 1, pathThreshold t - 2 * j]

private def cfStarKept (t : ℕ) : List (List ℕ) :=
  (listIco (cfLowX (pathThreshold t)) (pathThreshold t + 1 - 2 * cfKNeg t)).map fun x ↦
    [x, pathThreshold t + 1]

private lemma closedFormBlocks_eq {t : ℕ} (ht : 7 ≤ t) :
    closedFormBlocks t = cfPosPairs t ++ cfGmSub t ++ cfStarNeg t ++ cfStarKept t := by
  rw [closedFormBlocks_def]
  simp only [show t ≠ 1 by omega, show t ≠ 2 by omega, show t ≠ 3 by omega,
    show t ≠ 4 by omega, show t ≠ 5 by omega, show t ≠ 6 by omega, ↓reduceIte]
  rfl

private lemma cf_param_bounds {t : ℕ} (ht : 7 ≤ t) :
    let m := pathThreshold t
    let r0 := t - m.choose 2
    let d1 := m / 2 + if t % 2 = 1 then 1 else 0
    4 ≤ m ∧ 1 ≤ r0 ∧ r0 ≤ m ∧ (r0 + d1) % 2 = 0 ∧
      (d1 ≤ r0 → 2 * cfKPos t = r0 - d1 ∧ cfKNeg t = 0) ∧
      (r0 < d1 → 2 * cfKNeg t = d1 - r0 ∧ cfKPos t = 0) ∧
      cfLowX m ≤ m + 1 - 2 * cfKNeg t := by
  intro m r0 d1
  have hm4 : 4 ≤ m := four_le_pathThreshold ht
  obtain ⟨hr1, hr2⟩ := r0_bounds (by omega : 1 ≤ t)
  have hev : (r0 + d1) % 2 = 0 := r0_add_d1_even (by omega : 1 ≤ t)
  have hkpos_eq : cfKPos t = if d1 ≤ r0 then (r0 - d1) / 2 else 0 := by
    unfold cfKPos; by_cases h : t % 2 = 1 <;> simp [h, d1, r0, m]
  have hkneg_eq : cfKNeg t = if r0 < d1 then (d1 - r0) / 2 else 0 := by
    unfold cfKNeg; by_cases h : t % 2 = 1 <;> simp [h, d1, r0, m]
  refine ⟨hm4, hr1, hr2, hev, ?_, ?_, ?_⟩
  · intro hle; rw [hkpos_eq, hkneg_eq]; simp [hle, show ¬ (r0 < d1) by omega]; omega
  · intro hlt; rw [hkpos_eq, hkneg_eq]; simp [hlt, show ¬ (d1 ≤ r0) by omega]; omega
  · rw [hkneg_eq]; unfold cfLowX
    by_cases hlt : r0 < d1
    · simp only [hlt, ↓reduceIte]
      by_cases hodd : t % 2 = 1 <;>
        (dsimp only [d1, r0, m] at hlt hr1 hr2 ⊢; simp only [hodd, ↓reduceIte] at hlt ⊢; omega)
    · simp only [hlt, ↓reduceIte]; omega

private lemma cfPos_pair_bounds {t j : ℕ} (ht : 7 ≤ t) (hj : j < cfKPos t) :
    let m := pathThreshold t
    2 ≤ cfStartS t + j ∧ cfStartS t + j < cfEndX t - j ∧ cfEndX t - j ≤ m ∧
      (cfStartS t + j) + (cfEndX t - j) = m + 2 ∧
      ¬ (t % 2 = 1 ∧ cfStartS t + j = 2 ∧ cfEndX t - j = m) := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, hr1, hr2, _, hpos, hneg, _⟩ := cf_param_bounds ht
  rw [← hm_def] at hm4 hr1 hr2 hpos hneg
  have hle : m / 2 + (if t % 2 = 1 then 1 else 0) ≤ t - m.choose 2 := by
    by_contra hlt; have := (hneg (by omega)).2; omega
  have hk2 := (hpos hle).1
  dsimp only; unfold cfStartS cfEndX; rw [← hm_def]
  by_cases hodd : t % 2 = 1
  · simp only [hodd, beq_self_eq_true, ↓reduceIte] at hle hk2 ⊢; omega
  · simp only [beq_false_of_ne hodd, Bool.false_eq_true, hodd, ↓reduceIte, false_and,
      not_false_eq_true, and_true] at hle hk2 ⊢; omega

private lemma closedFormBlocks_mem_bounds {t : ℕ} (ht : 7 ≤ t) :
    ∀ b ∈ closedFormBlocks t, b ≠ [] ∧ ∀ g ∈ b, 2 ≤ g ∧ g ≤ pathThreshold t + 1 := by
  rw [closedFormBlocks_eq ht]; set m := pathThreshold t with hm_def
  obtain ⟨hm4, _, _, _, _, _, hlow⟩ := cf_param_bounds ht; rw [← hm_def] at hm4 hlow
  have hlow3 : 3 ≤ cfLowX m := by unfold cfLowX; omega
  have hpair : ∀ x y, 2 ≤ x → x ≤ m + 1 → 2 ≤ y → y ≤ m + 1 →
      ([x, y] : List ℕ) ≠ [] ∧ ∀ g ∈ [x, y], 2 ≤ g ∧ g ≤ m + 1 := fun x y hx1 hx2 hy1 hy2 ↦
    ⟨by simp, fun g hg ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> omega⟩
  intro b hb; simp only [List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · unfold cfPosPairs at hb; rw [← hm_def, List.mem_flatMap] at hb
    obtain ⟨j, hj, hbj⟩ := hb; obtain ⟨hs2, hsx, hxm, _, _⟩ := cfPos_pair_bounds ht
      (List.mem_range.mp hj); rw [← hm_def] at hxm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hbj
    rcases hbj with rfl | rfl <;> exact hpair _ _ (by omega) (by omega) (by omega) (by omega)
  · unfold cfGmSub at hb; rw [← hm_def, List.mem_flatMap] at hb
    obtain ⟨x, hx, hbx⟩ := hb; rw [mem_listIco] at hx; rw [List.mem_flatMap] at hbx
    obtain ⟨y, hy, hby⟩ := hbx; rw [mem_listIco] at hy
    split_ifs at hby <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hby
    · subst hby; exact ⟨by simp, fun g hg ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> omega⟩
    · subst hby; exact hpair _ _ (by omega) (by omega) (by omega) (by omega)
  · unfold cfStarNeg at hb; rw [← hm_def, List.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb; rw [List.mem_range] at hj
    exact hpair _ _ (by omega) (by omega) (by omega) (by omega)
  · unfold cfStarKept at hb; rw [← hm_def, List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb; rw [mem_listIco] at hx
    exact hpair _ _ (by omega) (by omega) (by omega) (by omega)

private lemma mem_flatten_closedFormBlocks {t : ℕ} (ht : 7 ≤ t) :
    ∀ g ∈ (closedFormBlocks t).flatten, g ∈ Finset.Ico 2 (pathThreshold t + 2) := by
  intro g hg; rw [List.mem_flatten] at hg; obtain ⟨b, hb, hgb⟩ := hg
  obtain ⟨h1, h2⟩ := (closedFormBlocks_mem_bounds ht b hb).2 g hgb
  exact Finset.mem_Ico.mpr ⟨h1, by omega⟩

private lemma count_pair (x y g : ℕ) :
    [x, y].count g = (if x = g then 1 else 0) + (if y = g then 1 else 0) := by
  simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega

private lemma cfStarNeg_flatten_count (t g : ℕ) (ht : 7 ≤ t) :
    (cfStarNeg t).flatten.count g =
      (listIco (pathThreshold t + 1 - 2 * cfKNeg t) (pathThreshold t + 1)).count g := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, _, _, _, _, _, hlow⟩ := cf_param_bounds ht
  rw [← hm_def] at hm4 hlow; have hlow2 : 2 ≤ cfLowX m := by unfold cfLowX; omega
  unfold cfStarNeg; rw [← hm_def]
  suffices h : ∀ k : ℕ, 2 * k ≤ m + 1 →
      (((List.range k).map fun j ↦ [m - 2 * j - 1, m - 2 * j]).flatten).count g =
        (listIco (m + 1 - 2 * k) (m + 1)).count g from h (cfKNeg t) (by omega)
  intro k hk
  induction k with
  | zero => simp [listIco_def]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.count_append, ih (by omega)]
    simp only [List.map_singleton, List.flatten_singleton, count_pair, count_listIco]
    split_ifs <;> omega

private lemma cfPosPairs_flatten_count_le (t g : ℕ) (hg : g ≤ pathThreshold t) :
    (cfPosPairs t).flatten.count g =
      ∑ j ∈ Finset.range (cfKPos t), [cfStartS t + j, cfEndX t - j].count g := by
  unfold cfPosPairs; rw [count_flatten, sum_map_flatMap, sum_range_eq_finset]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, count_pair,
    show pathThreshold t + 1 ≠ g by omega, ↓reduceIte]

private lemma cfRemovedPairs_eq_sum_isRemoved (t g : ℕ) (ht : 7 ≤ t) :
    let m := pathThreshold t
    ∑ j ∈ Finset.range (cfKPos t), [cfStartS t + j, cfEndX t - j].count g =
      ∑ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
        if cfIsRemoved t b a then [b, a].count g else 0 := by
  set m := pathThreshold t with hm_def
  suffices h : ∀ k ≤ cfKPos t,
      ∑ j ∈ Finset.range k, [cfStartS t + j, cfEndX t - j].count g =
        ∑ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
          if (List.range k).any fun j ↦ (b == cfStartS t + j && a == cfEndX t - j)
          then [b, a].count g else 0 from h (cfKPos t) le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨hs2, hsx, hxm, _, _⟩ := cfPos_pair_bounds ht (by omega : k < cfKPos t)
    rw [← hm_def] at hxm
    have hsingle : ∑ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
        (if b = cfStartS t + k ∧ a = cfEndX t - k then [b, a].count g else 0) =
        [cfStartS t + k, cfEndX t - k].count g := by
      have hinner : ∀ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
            (if b = cfStartS t + k ∧ a = cfEndX t - k then [b, a].count g else 0) =
          if b = cfStartS t + k then [cfStartS t + k, cfEndX t - k].count g else 0 := fun b _ ↦ by
        by_cases hb : b = cfStartS t + k
        · subst hb; simp only [true_and, ↓reduceIte]; rw [Finset.sum_ite_eq' _ (cfEndX t - k)]
          exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h
        · simp [hb]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' _ (cfStartS t + k)]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨hs2, by omega⟩) h
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    by_cases hcur : b = cfStartS t + k ∧ a = cfEndX t - k
    · simp [hcur]
    · have hcur_f : (b == cfStartS t + k && a == cfEndX t - k) = false :=
        Bool.eq_false_iff.mpr fun h ↦ by simp only [Bool.and_eq_true, beq_iff_eq] at h; exact hcur h
      simp [hcur, hcur_f]

private lemma cfBaseGm_count (m g : ℕ) (hm : 4 ≤ m) (hg1 : 2 ≤ g) (hg2 : g ≤ m) :
    (∑ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
      if m + 2 ≤ a + b then [b, a].count g else 0) +
      (if cfLowX m ≤ g ∧ g < m + 1 then 1 else 0) = g - 1 := by
  have hsplit : ∀ b ∈ Finset.Ico 2 m,
      (∑ a ∈ Finset.Ico (b + 1) (m + 1), if m + 2 ≤ a + b then [b, a].count g else 0) =
      (if b = g then ((Finset.Ico (g + 1) (m + 1)).filter fun a ↦ m + 2 ≤ a + g).card else 0) +
      (if b < g ∧ m + 2 ≤ g + b then 1 else 0) := by
    intro b hb; rw [Finset.mem_Ico] at hb
    by_cases hbg : b = g
    · subst hbg; simp only [↓reduceIte, show ¬ (b < b ∧ m + 2 ≤ b + b) by omega, Nat.add_zero,
        Finset.card_filter]
      exact Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_Ico] at ha; rw [count_pair]; split_ifs <;> omega
    · simp only [hbg, ↓reduceIte, Nat.zero_add]
      rw [Finset.sum_congr rfl (fun a ha ↦ show (if m + 2 ≤ a + b then [b, a].count g else 0) =
            if a = g then (if b < g ∧ m + 2 ≤ g + b then 1 else 0) else 0 by
          rw [Finset.mem_Ico] at ha; rw [count_pair]; split_ifs <;> omega), Finset.sum_ite_eq' _ g]
      by_cases hc : b < g ∧ m + 2 ≤ g + b
      · have hmem : g ∈ Finset.Ico (b + 1) (m + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        simp only [hmem, hc, ↓reduceIte]
      · split_ifs <;> omega
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have h1 : (∑ b ∈ Finset.Ico 2 m,
      if b = g then ((Finset.Ico (g + 1) (m + 1)).filter fun a ↦ m + 2 ≤ a + g).card else 0) =
      (m + 1) - max (g + 1) (m + 2 - g) := by
    rw [Finset.sum_ite_eq' _ g]
    by_cases hgm : g < m
    · simp only [Finset.mem_Ico.mpr ⟨hg1, hgm⟩, ↓reduceIte]
      rw [show (Finset.Ico (g + 1) (m + 1)).filter (fun a ↦ m + 2 ≤ a + g) =
        Finset.Ico (max (g + 1) (m + 2 - g)) (m + 1) by
          ext a; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Nat.card_Ico]
    · simp only [show g ∉ Finset.Ico 2 m by simp [Finset.mem_Ico]; omega, ↓reduceIte]; omega
  have h2 : (∑ b ∈ Finset.Ico 2 m, if b < g ∧ m + 2 ≤ g + b then 1 else 0) =
      min m g - max 2 (m + 2 - g) := by
    rw [← Finset.card_filter, show (Finset.Ico 2 m).filter (fun b ↦ b < g ∧ m + 2 ≤ g + b) =
      Finset.Ico (max 2 (m + 2 - g)) (min m g) by
        ext b; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Nat.card_Ico]
  rw [h1, h2]; unfold cfLowX; split_ifs <;> omega

private lemma count_flatten_closedFormBlocks_le {t g : ℕ} (ht : 7 ≤ t) (hg1 : 2 ≤ g)
    (hg2 : g ≤ pathThreshold t) : (closedFormBlocks t).flatten.count g = g - 1 := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, _, _, _, _, _, hlow⟩ := cf_param_bounds ht; rw [← hm_def] at hm4 hlow
  rw [closedFormBlocks_eq ht, List.flatten_append, List.flatten_append, List.flatten_append,
    List.count_append, List.count_append, List.count_append]
  have hstar : (cfStarNeg t).flatten.count g + (cfStarKept t).flatten.count g =
      if cfLowX m ≤ g ∧ g < m + 1 then 1 else 0 := by
    rw [cfStarNeg_flatten_count t g ht, ← hm_def, count_listIco]
    unfold cfStarKept; rw [← hm_def, count_flatten, List.map_map, sum_listIco_eq_finset]
    dsimp only [Function.comp_apply]
    rw [Finset.sum_congr rfl (fun x _ ↦ show [x, m + 1].count g = if x = g then 1 else 0 by
        rw [count_pair]; split_ifs <;> omega), Finset.sum_ite_eq' _ g]
    by_cases hx : cfLowX m ≤ g ∧ g < m + 1 - 2 * cfKNeg t
    · simp only [Finset.mem_Ico.mpr hx, ↓reduceIte]; split_ifs <;> omega
    · simp only [show g ∉ Finset.Ico (cfLowX m) (m + 1 - 2 * cfKNeg t) by
        simpa [Finset.mem_Ico] using hx, ↓reduceIte]; split_ifs <;> omega
  have hgm : (cfPosPairs t).flatten.count g + (cfGmSub t).flatten.count g =
      ∑ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
        if m + 2 ≤ a + b then [b, a].count g else 0 := by
    rw [cfPosPairs_flatten_count_le t g hg2, cfRemovedPairs_eq_sum_isRemoved t g ht, ← hm_def]
    unfold cfGmSub; rw [← hm_def, count_flatten, sum_map_flatMap, sum_listIco_eq_finset,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb ↦ ?_; rw [Finset.mem_Ico] at hb
    rw [sum_map_flatMap, sum_listIco_eq_finset, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mem_Ico] at ha
    by_cases hsum : m + 2 ≤ a + b
    · by_cases htri : ((t % 2 == 1) && b == 2 && a == m) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at htri; obtain ⟨⟨hodd, rfl⟩, rfl⟩ := htri
        have hrem : cfIsRemoved t 2 m = false := by
          rw [cfIsRemoved, Bool.eq_false_iff]; intro hany; rw [List.any_eq_true] at hany
          obtain ⟨j, hj, hje⟩ := hany
          obtain ⟨_, _, _, _, hnot⟩ := cfPos_pair_bounds ht (List.mem_range.mp hj)
          simp only [Bool.and_eq_true, beq_iff_eq] at hje; exact hnot ⟨hodd, hje.1.symm, hje.2.symm⟩
        have hgm1 : (m + 1 == g) = false := beq_false_of_ne (by omega)
        simp only [hsum, hodd, beq_self_eq_true, Bool.and_self, hrem, Bool.false_eq_true,
          ↓reduceIte, List.map_singleton, List.sum_singleton, List.count_cons, List.count_nil,
          hgm1, Nat.add_zero, Nat.zero_add]
      · have htf : ((t % 2 == 1) && b == 2 && a == m) = false := Bool.eq_false_iff.mpr htri
        by_cases hrem : cfIsRemoved t b a = true
        · simp only [hsum, htf, hrem, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
            Nat.add_zero]
        · simp only [hsum, htf, Bool.eq_false_iff.mpr hrem, Bool.false_eq_true, ↓reduceIte,
            List.map_singleton, List.sum_singleton, Nat.zero_add]
    · have hrem : cfIsRemoved t b a = false := by
        rw [cfIsRemoved, Bool.eq_false_iff]; intro hany; rw [List.any_eq_true] at hany
        obtain ⟨j, hj, hje⟩ := hany
        obtain ⟨_, _, _, heq, _⟩ := cfPos_pair_bounds ht (List.mem_range.mp hj)
        simp only [Bool.and_eq_true, beq_iff_eq] at hje; omega
      simp only [hsum, hrem, Bool.false_eq_true, ↓reduceIte, List.map_nil, List.sum_nil,
        Nat.add_zero]
  have hbase := cfBaseGm_count m g hm4 hg1 hg2; omega

private lemma count_flatten_closedFormBlocks_succ {t : ℕ} (ht : 7 ≤ t) :
    (closedFormBlocks t).flatten.count (pathThreshold t + 1) = t - (pathThreshold t).choose 2 := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, hr1, hr2, hev, hpos, hneg, hlow⟩ := cf_param_bounds ht
  rw [← hm_def] at hm4 hr1 hr2 hev hpos hneg hlow
  rw [closedFormBlocks_eq ht, List.flatten_append, List.flatten_append, List.flatten_append,
    List.count_append, List.count_append, List.count_append]
  have h1 : (cfPosPairs t).flatten.count (m + 1) = 2 * cfKPos t := by
    unfold cfPosPairs; rw [← hm_def, count_flatten, sum_map_flatMap, sum_range_eq_finset]
    rw [Finset.sum_congr rfl fun j hj ↦ show (([[cfStartS t + j, m + 1],
        [cfEndX t - j, m + 1]]).map fun b ↦ b.count (m + 1)).sum = 2 by
      obtain ⟨_, _, hxm, _, _⟩ := cfPos_pair_bounds ht (Finset.mem_range.mp hj)
      rw [← hm_def] at hxm
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, count_pair]
      split_ifs <;> omega, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  have h2 : (cfGmSub t).flatten.count (m + 1) = if t % 2 = 1 then 1 else 0 := by
    unfold cfGmSub; rw [← hm_def, count_flatten, sum_map_flatMap, sum_listIco_eq_finset]
    trans ∑ b ∈ Finset.Ico 2 m, if b = 2 then (if t % 2 = 1 then 1 else 0) else 0
    · refine Finset.sum_congr rfl fun b hb ↦ ?_; rw [Finset.mem_Ico] at hb
      rw [sum_map_flatMap, sum_listIco_eq_finset]
      trans ∑ a ∈ Finset.Ico (b + 1) (m + 1),
          if a = m then (if b = 2 then (if t % 2 = 1 then 1 else 0) else 0) else 0
      · refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [Finset.mem_Ico] at ha
        by_cases hsum : a + b ≥ m + 2
        · by_cases htri : ((t % 2 == 1) && b == 2 && a == m) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at htri; obtain ⟨⟨hodd, rfl⟩, rfl⟩ := htri
            simp [hodd, List.count_cons, beq_false_of_ne (by omega : 2 ≠ m + 1)]
          · have htf : ((t % 2 == 1) && b == 2 && a == m) = false := Bool.eq_false_iff.mpr htri
            have hm0 : [b, a].count (m + 1) = 0 := by rw [count_pair]; split_ifs <;> omega
            have hnot : ¬ (a = m ∧ b = 2 ∧ t % 2 = 1) := by
              rintro ⟨rfl, rfl, hodd⟩; exact htri (by simp [hodd])
            by_cases hrem : cfIsRemoved t b a = true
            · simp only [hsum, htf, hrem, ↓reduceIte, Bool.false_eq_true, List.map_nil,
                List.sum_nil]; split_ifs <;> omega
            · simp only [hsum, htf, Bool.eq_false_iff.mpr hrem, ↓reduceIte, Bool.false_eq_true,
                List.map_singleton, List.sum_singleton, hm0]; split_ifs <;> omega
        · simp only [hsum, ↓reduceIte, List.map_nil, List.sum_nil]; split_ifs <;> omega
      · rw [Finset.sum_ite_eq' _ m]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h
    · rw [Finset.sum_ite_eq' _ 2]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h
  have h3 : (cfStarNeg t).flatten.count (m + 1) = 0 := by
    rw [cfStarNeg_flatten_count t (m + 1) ht, ← hm_def, count_listIco]; simp
  have h4 : (cfStarKept t).flatten.count (m + 1) = m + 1 - 2 * cfKNeg t - cfLowX m := by
    unfold cfStarKept; rw [← hm_def, count_flatten, List.map_map, sum_listIco_eq_finset]
    dsimp only [Function.comp_apply]
    have hsum : ∑ x ∈ Finset.Ico (cfLowX m) (m + 1 - 2 * cfKNeg t), [x, m + 1].count (m + 1) =
        ∑ _x ∈ Finset.Ico (cfLowX m) (m + 1 - 2 * cfKNeg t), 1 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_Ico] at hx; rw [count_pair]; split_ifs <;> omega
    rw [hsum, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  rw [h1, h2, h3, h4]
  have hlow_eq : m + 1 - cfLowX m = m / 2 := by unfold cfLowX; omega
  by_cases hle : m / 2 + (if t % 2 = 1 then 1 else 0) ≤ t - m.choose 2
  · obtain ⟨hp, hn⟩ := hpos hle; rw [hn]; split_ifs at hle hp ⊢ <;> omega
  · obtain ⟨hn, hp⟩ := hneg (by omega); rw [hp]; split_ifs at hle hn ⊢ <;> omega

private lemma sum_pred_Ico (m : ℕ) : ∑ g ∈ Finset.Ico 2 (m + 1), (g - 1) = m.choose 2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k'
    · decide
    · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k' + 2), ih, choose_two_succ (k' + 1)]; omega

private lemma sum_mul_pred_Ico (m : ℕ) :
    ∑ g ∈ Finset.Ico 2 (m + 1), g * (g - 1) = 2 * (m + 1).choose 3 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rcases k with _ | k'
    · decide
    · rw [Finset.sum_Ico_succ_top (by omega : 2 ≤ k' + 2), ih]
      have hch : (k' + 3).choose 3 = (k' + 2).choose 3 + (k' + 2).choose 2 := by
        rw [Nat.choose_succ_succ (k' + 2) 2, Nat.add_comm]
      have h2c : 2 * (k' + 2).choose 2 = (k' + 2) * (k' + 1) := by
        simpa using two_mul_choose_two (k' + 2)
      rw [show k' + 2 - 1 = k' + 1 by omega]; linarith

private lemma closedFormBlocks_length_sum {t : ℕ} (ht : 7 ≤ t) :
    ((closedFormBlocks t).map List.length).sum = t := by
  set m := pathThreshold t with hm_def; have hm4 : 4 ≤ m := four_le_pathThreshold ht
  rw [← List.length_flatten, length_eq_sum_count_Ico (mem_flatten_closedFormBlocks ht), ← hm_def,
    Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1)]
  rw [Finset.sum_congr rfl (fun g hg ↦ count_flatten_closedFormBlocks_le ht
      (Finset.mem_Ico.mp hg).1 (by have := (Finset.mem_Ico.mp hg).2; omega)),
    sum_pred_Ico, hm_def, count_flatten_closedFormBlocks_succ ht]
  have := choose_two_pathThreshold_lt (by omega : 1 ≤ t); omega

private lemma sum_choose_two_range (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), i.choose 2 = (m + 1).choose 3 := by
  induction m with
  | zero => decide
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.add_comm, ← Nat.choose_succ_succ (k + 1) 2]

private lemma mul_choose_two_eq_three_choose_three (m : ℕ) :
    (m + 1) * m.choose 2 = 3 * (m + 1).choose 3 := by
  induction m with
  | zero => decide
  | succ k ih =>
    rw [Nat.choose_succ_succ (k + 1) 2, choose_two_succ]
    have hcomb : k.choose 2 + (k + 2) * k = 3 * (k + 1).choose 2 := by
      rw [choose_two_succ]; have hk2 := two_mul_choose_two k
      cases k with
      | zero => simp
      | succ k' => simp only [Nat.add_sub_cancel] at hk2; linarith
    have hstep : (k + 2) * (k.choose 2 + k) =
        (k + 1) * k.choose 2 + (k.choose 2 + (k + 2) * k) := by ring
    rw [hstep, ih, hcomb, choose_two_succ]; ring

private lemma K_t_eq_closed_form {t : ℕ} (ht : 1 ≤ t) :
    K_t t = 2 * (pathThreshold t + 1).choose 3 +
      (pathThreshold t + 1) * (t - (pathThreshold t).choose 2) := by
  set m := pathThreshold t with hm_def
  have hlt : m.choose 2 < t := choose_two_pathThreshold_lt ht
  have hadd : K_t t + ∑ i ∈ Finset.range (m + 1), i.choose 2 = (m + 1) * t := by
    rw [K_t_def, pathBound_def, ← hm_def, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i hi ↦ show (t - i.choose 2) + i.choose 2 = t by
        have := Nat.choose_le_choose 2 (show i ≤ m by rw [Finset.mem_range] at hi; omega); omega),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [sum_choose_two_range] at hadd
  have hmul : (m + 1) * t = (m + 1) * (t - m.choose 2) + (m + 1) * m.choose 2 := by
    rw [← mul_add, Nat.sub_add_cancel (by omega)]
  rw [hmul, mul_choose_two_eq_three_choose_three] at hadd; omega

private lemma closedFormBlocks_sum_sum {t : ℕ} (ht : 7 ≤ t) :
    ((closedFormBlocks t).map List.sum).sum = K_t t := by
  set m := pathThreshold t with hm_def; have hm4 : 4 ≤ m := four_le_pathThreshold ht
  rw [← List.sum_flatten, sum_eq_sum_mul_count_Ico (mem_flatten_closedFormBlocks ht), ← hm_def,
    Finset.sum_Ico_succ_top (by omega : 2 ≤ m + 1)]
  rw [Finset.sum_congr rfl (fun g hg ↦ by
      rw [count_flatten_closedFormBlocks_le ht (Finset.mem_Ico.mp hg).1
        (by have := (Finset.mem_Ico.mp hg).2; omega)]),
    sum_mul_pred_Ico, hm_def, count_flatten_closedFormBlocks_succ ht,
    K_t_eq_closed_form (by omega : 1 ≤ t)]

/-! ### 3. Single-Block Overlap Formulas and Modular Quotient Bounds -/

private lemma ite_le_const (P : Prop) [Decidable P] (c : ℕ) : (if P then c else 0) ≤ c := by
  split_ifs <;> omega

private lemma singleBlockOverlap_pair_le (x y d : ℕ) : singleBlockOverlap [x, y] d ≤ 2 := by
  rw [singleBlockOverlap_def]; exact List.length_filter_le _ _

private lemma singleBlockOverlap_pair {x y d : ℕ} (hx : 1 ≤ x) (hxy : x < y) :
    singleBlockOverlap [x, y] d =
      if d % (x + y) = 0 then 2
      else if d % (x + y) = x ∨ d % (x + y) = y then 1 else 0 := by
  have hp : blockPrefs [x, y] = [0, 0 + x] := rfl
  rw [singleBlockOverlap_def, hp, show ([x, y] : List ℕ).sum = x + y by simp, Nat.zero_add]
  set L := x + y
  have h0m : 0 % L = 0 := Nat.zero_mod L
  have hxm : x % L = x := Nat.mod_eq_of_lt (by omega)
  have h00 : (0 + L - 0 % L) % L = 0 := by rw [h0m]; simp
  have hx0 : (x + L - 0 % L) % L = x := by rw [h0m, Nat.sub_zero, Nat.add_mod_right, hxm]
  have h0x : (0 + L - x % L) % L = y := by
    rw [hxm, show 0 + L - x = y by omega, Nat.mod_eq_of_lt (by omega)]
  have hxx : (x + L - x % L) % L = 0 := by rw [hxm, show x + L - x = L by omega, Nat.mod_self]
  simp only [List.filter_cons, List.filter_nil, List.any_cons, List.any_nil, Bool.or_false,
    h00, hx0, h0x, hxx, Bool.or_eq_true, beq_iff_eq]
  split_ifs <;> simp_all

private lemma singleBlockOverlap_triple {m d : ℕ} (hm : 7 ≤ m) :
    singleBlockOverlap [2, m, m + 1] d =
      if d % (2 * m + 3) = 0 then 3
      else if d % (2 * m + 3) = 2 ∨ d % (2 * m + 3) = m ∨ d % (2 * m + 3) = m + 1 ∨
              d % (2 * m + 3) = m + 2 ∨ d % (2 * m + 3) = m + 3 ∨
              d % (2 * m + 3) = 2 * m + 1 then 1 else 0 := by
  have hp : blockPrefs [2, m, m + 1] = [0, 0 + 2, 0 + 2 + m] := rfl
  rw [singleBlockOverlap_def, hp, show ([2, m, m + 1] : List ℕ).sum = 2 * m + 3 by simp; omega,
    show 0 + 2 = 2 by rfl, show 2 + m = m + 2 by omega]
  set L := 2 * m + 3
  have hm' : ∀ a b r, b < L → r < L → (a + L - b = r ∨ a + L - b = r + L) →
      (a + L - b % L) % L = r := fun a b r hb hr h ↦ by
    rw [Nat.mod_eq_of_lt hb]; rcases h with h | h <;> rw [h]
    · exact Nat.mod_eq_of_lt hr
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  simp only [List.filter_cons, List.filter_nil, List.any_cons, List.any_nil, Bool.or_false,
    hm' 0 0 0 (by omega) (by omega) (Or.inr (by omega)),
    hm' 2 0 2 (by omega) (by omega) (Or.inr (by omega)),
    hm' (m + 2) 0 (m + 2) (by omega) (by omega) (Or.inr (by omega)),
    hm' 0 2 (2 * m + 1) (by omega) (by omega) (Or.inl (by omega)),
    hm' 2 2 0 (by omega) (by omega) (Or.inr (by omega)),
    hm' (m + 2) 2 m (by omega) (by omega) (Or.inr (by omega)),
    hm' 0 (m + 2) (m + 1) (by omega) (by omega) (Or.inl (by omega)),
    hm' 2 (m + 2) (m + 3) (by omega) (by omega) (Or.inl (by omega)),
    hm' (m + 2) (m + 2) 0 (by omega) (by omega) (Or.inr (by omega)),
    Bool.or_eq_true, beq_iff_eq]
  split_ifs <;> simp_all <;> omega

private lemma totalBlockOverlap_le_small_d {t d : ℕ} (ht : 22 ≤ t) (hd1 : 1 ≤ d)
    (hd2 : d ≤ pathThreshold t + 1) :
    totalBlockOverlap (closedFormBlocks t) d = (closedFormBlocks t).flatten.count d := by
  set m := pathThreshold t with hm_def; have hm7 : 7 ≤ m := seven_le_pathThreshold ht
  obtain ⟨_, _, _, _, _, _, hlow⟩ := cf_param_bounds (by omega : 7 ≤ t)
  rw [← hm_def] at hlow; have hlow3 : 3 ≤ cfLowX m := by unfold cfLowX; omega
  have hpair : ∀ x y, 1 ≤ x → x < y → d < x + y → singleBlockOverlap [x, y] d = [x, y].count d :=
    fun x y hx hxy hlt ↦ by
      rw [singleBlockOverlap_pair hx hxy, Nat.mod_eq_of_lt hlt, count_pair]; split_ifs <;> omega
  rw [totalBlockOverlap_def, count_flatten]
  refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
  rw [closedFormBlocks_eq (by omega : 7 ≤ t)] at hb; simp only [List.mem_append] at hb
  rcases hb with ((hb | hb) | hb) | hb
  · unfold cfPosPairs at hb; rw [← hm_def, List.mem_flatMap] at hb
    obtain ⟨j, hj, hbj⟩ := hb
    obtain ⟨hs2, hsx, hxm, _, _⟩ := cfPos_pair_bounds (by omega : 7 ≤ t) (List.mem_range.mp hj)
    rw [← hm_def] at hxm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbj
    rcases hbj with rfl | rfl <;> exact hpair _ _ (by omega) (by omega) (by omega)
  · unfold cfGmSub at hb; rw [← hm_def, List.mem_flatMap] at hb
    obtain ⟨x, hx, hbx⟩ := hb; rw [mem_listIco] at hx; rw [List.mem_flatMap] at hbx
    obtain ⟨y, hy, hby⟩ := hbx; rw [mem_listIco] at hy
    split_ifs at hby <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hby
    · subst hby; rw [singleBlockOverlap_triple hm7, Nat.mod_eq_of_lt (by omega)]
      simp only [List.count_cons, List.count_nil, beq_iff_eq]; split_ifs <;> omega
    · subst hby; exact hpair _ _ (by omega) (by omega) (by omega)
  · unfold cfStarNeg at hb; rw [← hm_def, List.mem_map] at hb
    obtain ⟨j, hj, rfl⟩ := hb; rw [List.mem_range] at hj
    have hlo : (m + 1) / 2 + 1 ≤ m + 1 - 2 * cfKNeg t := hlow
    exact hpair _ _ (by omega) (by omega) (by omega)
  · unfold cfStarKept at hb; rw [← hm_def, List.mem_map] at hb
    obtain ⟨x, hx, rfl⟩ := hb; rw [mem_listIco] at hx
    exact hpair _ _ (by omega) (by omega) (by omega)

private lemma overlap_pair_succ_q {s : Finset ℕ} {a m d q : ℕ} (ha : 2 ≤ a)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ m) (hq : 1 ≤ q) :
    (∑ x ∈ s, if d / (x + (m + 1)) = q then singleBlockOverlap [x, m + 1] d else 0) ≤
      (if q * (a + m + 1) ≤ d ∧ d ≤ q * (2 * m + 1) then 2 else 0) +
      (if q * (a + m + 1) + a ≤ d ∧ d < (q + 1) * (2 * m + 1) then 1 else 0) +
      (if q * (a + m + 1) + (m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1) then 1 else 0) := by
  have hdm : ∀ x r, d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = r →
      q * (x + (m + 1)) + r = d := fun x r h ↦ by
    have := Nat.div_add_mod d (x + (m + 1)); rw [h.1, h.2] at this; linarith
  refine (Finset.sum_le_sum fun x hx ↦ show
      (if d / (x + (m + 1)) = q then singleBlockOverlap [x, m + 1] d else 0) ≤
      (if d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = 0 then 2 else 0) +
      (if d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = x then 1 else 0) +
      (if d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = m + 1 then 1 else 0) by
    obtain ⟨_, _⟩ := hs x hx; rw [singleBlockOverlap_pair (by omega) (by omega)]
    split_ifs <;> omega).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h1 := sum_ite_le_of_unique s (fun x ↦ d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = 0)
    (q * (a + m + 1) ≤ d ∧ d ≤ q * (2 * m + 1)) 2
    (fun x hx hP ↦ by
      obtain ⟨_, _⟩ := hs x hx; have := hdm x 0 hP; exact ⟨by nlinarith, by nlinarith⟩)
    (fun x _ y _ hPx hPy ↦ by
      have := hdm x 0 hPx; have := hdm y 0 hPy
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
        (show q * (x + (m + 1)) = q * (y + (m + 1)) by linarith); omega)
  have h2 := sum_ite_le_of_unique s (fun x ↦ d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = x)
    (q * (a + m + 1) + a ≤ d ∧ d < (q + 1) * (2 * m + 1)) 1
    (fun x hx hP ↦ by
      obtain ⟨_, _⟩ := hs x hx; have := hdm x x hP; exact ⟨by nlinarith, by nlinarith⟩)
    (fun x _ y _ hPx hPy ↦ by
      have := hdm x x hPx; have := hdm y y hPy
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q + 1)
        (show (q + 1) * x = (q + 1) * y by linarith))
  have h3 := sum_ite_le_of_unique s (fun x ↦ d / (x + (m + 1)) = q ∧ d % (x + (m + 1)) = m + 1)
    (q * (a + m + 1) + (m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1)) 1
    (fun x hx hP ↦ by
      obtain ⟨_, _⟩ := hs x hx; have := hdm x (m + 1) hP; exact ⟨by nlinarith, by nlinarith⟩)
    (fun x _ y _ hPx hPy ↦ by
      have := hdm x (m + 1) hPx; have := hdm y (m + 1) hPy
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (show q * x = q * y by linarith))
  omega

private lemma overlap_pair_succ_mid {X : List ℕ} {a m d : ℕ} (hnd : X.Nodup) (ha : 2 ≤ a)
    (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ m) (hd1 : m + 2 ≤ d) (hd2 : d ≤ 2 * m + 1) :
    totalBlockOverlap (X.map fun x ↦ [x, m + 1]) d ≤
      (if a + m + 1 ≤ d then 2 else 0) + (if 2 * a + m + 1 ≤ d then 1 else 0) := by
  rw [totalBlockOverlap_def, List.map_map, ← List.sum_toFinset _ hnd]
  have hs : ∀ x ∈ X.toFinset, a ≤ x ∧ x ≤ m := fun x hx ↦ hX x (List.mem_toFinset.mp hx)
  refine (Finset.sum_le_sum fun x hx ↦ show singleBlockOverlap [x, m + 1] d ≤
      if d / (x + (m + 1)) = 1 then singleBlockOverlap [x, m + 1] d else 0 by
    obtain ⟨hx1, hx2⟩ := hs x hx
    by_cases hq : d / (x + (m + 1)) = 1
    · simp [hq]
    · have hlt : d < x + (m + 1) := by
        have h2 : d / (x + (m + 1)) < 2 := Nat.div_lt_of_lt_mul (by omega)
        by_contra hge; have : 1 ≤ d / (x + (m + 1)) := Nat.div_pos (by omega) (by omega); omega
      rw [singleBlockOverlap_pair (by omega) (by omega), Nat.mod_eq_of_lt hlt]
      simp [show d ≠ 0 by omega, show d ≠ x by omega, show d ≠ m + 1 by omega]).trans
    ((overlap_pair_succ_q ha hs le_rfl).trans (by split_ifs <;> omega))

private lemma overlap_pair_succ_6m {X : List ℕ} {a m d : ℕ} (hnd : X.Nodup) (ha : 2 ≤ a)
    (hX : ∀ x ∈ X, a ≤ x ∧ x ≤ m) (hd1 : 2 * m + 2 ≤ d) (hd2 : d ≤ 6 * m) :
    totalBlockOverlap (X.map fun x ↦ [x, m + 1]) d ≤
      (if d < 2 * (2 * m + 1) then 2 else 0) +
      ∑ q ∈ Finset.Ico 2 6, if q * (a + m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1) then 4 else 0 := by
  rw [totalBlockOverlap_def, List.map_map, ← List.sum_toFinset _ hnd]
  have hs : ∀ x ∈ X.toFinset, a ≤ x ∧ x ≤ m := fun x hx ↦ hX x (List.mem_toFinset.mp hx)
  have hdecomp : (∑ x ∈ X.toFinset, ((fun b ↦ singleBlockOverlap b d) ∘ fun x ↦ [x, m + 1]) x) =
      ∑ x ∈ X.toFinset, ∑ q ∈ Finset.Ico 1 6,
        if d / (x + (m + 1)) = q then singleBlockOverlap [x, m + 1] d else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hs x hx; dsimp only [Function.comp_apply]
      rw [Finset.sum_ite_eq (Finset.Ico 1 6) (d / (x + (m + 1)))]
      have hq1 : 1 ≤ d / (x + (m + 1)) := Nat.div_pos (by omega) (by omega)
      have hq6 : d / (x + (m + 1)) < 6 := Nat.div_lt_of_lt_mul (by omega)
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨hq1, hq6⟩) h).symm
  rw [hdecomp, Finset.sum_comm, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 6)]
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun q hq ↦ ?_)
  · refine (overlap_pair_succ_q ha hs le_rfl).trans ?_; split_ifs <;> omega
  · rw [Finset.mem_Ico] at hq
    refine (overlap_pair_succ_q ha hs (by omega)).trans ?_
    by_cases hr : q * (a + m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1)
    · have := ite_le_const (q * (a + m + 1) ≤ d ∧ d ≤ q * (2 * m + 1)) 2
      have := ite_le_const (q * (a + m + 1) + a ≤ d ∧ d < (q + 1) * (2 * m + 1)) 1
      have := ite_le_const (q * (a + m + 1) + (m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1)) 1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; omega
    · simp only [hr, ↓reduceIte]
      have h1 : ¬ (q * (a + m + 1) ≤ d ∧ d ≤ q * (2 * m + 1)) := fun h ↦ hr ⟨h.1, by nlinarith⟩
      have h2 : ¬ (q * (a + m + 1) + a ≤ d ∧ d < (q + 1) * (2 * m + 1)) := fun h ↦
        hr ⟨by omega, h.2⟩
      have h3 : ¬ (q * (a + m + 1) + (m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1)) := fun h ↦
        hr ⟨by omega, h.2⟩
      simp [h1, h2, h3]

private def cfPosXs (t : ℕ) : List ℕ :=
  (List.range (cfKPos t)).flatMap fun j ↦ [cfStartS t + j, cfEndX t - j]

private lemma cfPosPairs_eq_map (t : ℕ) :
    cfPosPairs t = (cfPosXs t).map fun x ↦ [x, pathThreshold t + 1] := by
  unfold cfPosPairs cfPosXs
  induction (List.range (cfKPos t)) with
  | nil => rfl
  | cons j js ih => simp [List.flatMap_cons, ih]

private lemma nodup_cfPosXs {t : ℕ} (ht : 7 ≤ t) : (cfPosXs t).Nodup := by
  unfold cfPosXs
  suffices h : ∀ k ≤ cfKPos t,
      ((List.range k).flatMap fun j ↦ [cfStartS t + j, cfEndX t - j]).Nodup from h _ le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.nodup_append]
    obtain ⟨_, hlt, _, hsumk, _⟩ := cfPos_pair_bounds ht (by omega : k < cfKPos t)
    refine ⟨ih (by omega), by simp [show cfStartS t + k ≠ cfEndX t - k by omega], ?_⟩
    intro x hx y hy; rw [List.mem_flatMap] at hx
    obtain ⟨j, hj, hxj⟩ := hx; rw [List.mem_range] at hj
    obtain ⟨_, hltj, _, hsumj, _⟩ := cfPos_pair_bounds ht (by omega : j < cfKPos t)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj hy
    rcases hxj with rfl | rfl <;> rcases hy with rfl | rfl <;> omega

private lemma mem_cfPosXs {t x : ℕ} (ht : 7 ≤ t) (hx : x ∈ cfPosXs t) :
    2 ≤ x ∧ x ≤ pathThreshold t := by
  unfold cfPosXs at hx; rw [List.mem_flatMap] at hx; obtain ⟨j, hj, hxj⟩ := hx
  obtain ⟨h1, h2, h3, _, _⟩ := cfPos_pair_bounds ht (List.mem_range.mp hj)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hxj
  rcases hxj with rfl | rfl <;> omega

private lemma overlap_starNeg_q {s : Finset ℕ} {a m d q : ℕ} (ha : 2 ≤ a)
    (hs : ∀ x ∈ s, a ≤ x ∧ x ≤ m - 1) (hq : 1 ≤ q) :
    (∑ x ∈ s, if d / (2 * x + 1) = q then singleBlockOverlap [x, x + 1] d else 0) ≤
      (if q * (2 * a + 1) ≤ d ∧ d ≤ q * (2 * m - 1) then 2 else 0) +
      (if q * (2 * a + 1) + a ≤ d ∧ d < (q + 1) * (2 * m - 1) then 1 else 0) := by
  have hdm : ∀ x r, d / (2 * x + 1) = q → d % (2 * x + 1) = r → q * (2 * x + 1) + r = d :=
    fun x r h1 h2 ↦ by have := Nat.div_add_mod d (2 * x + 1); rw [h1, h2] at this; linarith
  refine (Finset.sum_le_sum fun x hx ↦ show
      (if d / (2 * x + 1) = q then singleBlockOverlap [x, x + 1] d else 0) ≤
      (if d / (2 * x + 1) = q ∧ d % (2 * x + 1) = 0 then 2 else 0) +
      (if d / (2 * x + 1) = q ∧ (d % (2 * x + 1) = x ∨ d % (2 * x + 1) = x + 1) then 1 else 0) by
    obtain ⟨_, _⟩ := hs x hx
    rw [singleBlockOverlap_pair (by omega) (by omega), show x + (x + 1) = 2 * x + 1 by omega]
    split_ifs <;> omega).trans ?_
  rw [Finset.sum_add_distrib]
  have h1 := sum_ite_le_of_unique s (fun x ↦ d / (2 * x + 1) = q ∧ d % (2 * x + 1) = 0)
    (q * (2 * a + 1) ≤ d ∧ d ≤ q * (2 * m - 1)) 2
    (fun x hx hP ↦ by
      obtain ⟨_, _⟩ := hs x hx; have := hdm x 0 hP.1 hP.2
      have : 2 * x + 1 ≤ 2 * m - 1 := by omega
      exact ⟨by nlinarith, by nlinarith⟩)
    (fun x _ y _ hPx hPy ↦ by
      have := hdm x 0 hPx.1 hPx.2; have := hdm y 0 hPy.1 hPy.2
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
        (show q * (2 * x + 1) = q * (2 * y + 1) by linarith); omega)
  have hmod_ne : ∀ u v : ℕ, (2 * q + 1) * u ≠ (2 * q + 1) * v + 1 := fun u v h ↦ by
    have hm := congrArg (· % (2 * q + 1)) h
    rw [Nat.mul_mod_right, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * q + 1)] at hm
    omega
  have h2 := sum_ite_le_of_unique s
    (fun x ↦ d / (2 * x + 1) = q ∧ (d % (2 * x + 1) = x ∨ d % (2 * x + 1) = x + 1))
    (q * (2 * a + 1) + a ≤ d ∧ d < (q + 1) * (2 * m - 1)) 1
    (fun x hx hP ↦ by
      obtain ⟨_, _⟩ := hs x hx
      have : 2 * x + 1 ≤ 2 * m - 1 := by omega
      rcases hP.2 with h | h <;> have := hdm x _ hP.1 h <;> exact ⟨by nlinarith, by nlinarith⟩)
    (fun x _ y _ hPx hPy ↦ by
      rcases hPx.2 with hx' | hx' <;> rcases hPy.2 with hy' | hy' <;>
        (have := hdm x _ hPx.1 hx'; have := hdm y _ hPy.1 hy')
      · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * q + 1) (by linarith)
      · exact absurd (by linarith) (hmod_ne x y)
      · exact absurd (by linarith) (hmod_ne y x)
      · exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * q + 1) (by linarith))
  omega

private lemma cfStarNeg_eq_map {t : ℕ} (ht : 7 ≤ t) :
    cfStarNeg t = ((List.range (cfKNeg t)).map fun j ↦ pathThreshold t - 2 * j - 1).map
      fun x ↦ [x, x + 1] := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, _, _, _, _, _, hlow⟩ := cf_param_bounds ht
  rw [← hm_def] at hm4 hlow; have hlow3 : 3 ≤ cfLowX m := by unfold cfLowX; omega
  unfold cfStarNeg; rw [← hm_def, List.map_map]
  exact List.map_congr_left fun j hj ↦ by
    rw [List.mem_range] at hj; simp [show m - 2 * j - 1 + 1 = m - 2 * j by omega]

private lemma cfStarNeg_xs_props {t : ℕ} (ht : 7 ≤ t) :
    let m := pathThreshold t
    let X := (List.range (cfKNeg t)).map fun j ↦ m - 2 * j - 1
    X.Nodup ∧ ∀ x ∈ X, cfLowX m ≤ x ∧ x ≤ m - 1 := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, _, _, _, _, _, hlow⟩ := cf_param_bounds ht
  rw [← hm_def] at hm4 hlow; have hlow3 : 3 ≤ cfLowX m := by unfold cfLowX; omega
  refine ⟨List.nodup_range.map_on fun j₁ hj₁ j₂ hj₂ heq ↦ ?_, fun x hx ↦ ?_⟩
  · rw [List.mem_range] at hj₁ hj₂; omega
  · rw [List.mem_map] at hx; obtain ⟨j, hj, rfl⟩ := hx; rw [List.mem_range] at hj; omega

private lemma cfStarNeg_overlap_mid {t d : ℕ} (ht : 22 ≤ t)
    (hd1 : pathThreshold t + 2 ≤ d) (hd2 : d ≤ 2 * pathThreshold t + 1) :
    totalBlockOverlap (cfStarNeg t) d ≤
      (if 2 * cfLowX (pathThreshold t) + 1 ≤ d then 2 else 0) +
      (if 3 * cfLowX (pathThreshold t) + 1 ≤ d then 1 else 0) := by
  set m := pathThreshold t with hm_def; have hm7 : 7 ≤ m := seven_le_pathThreshold ht
  obtain ⟨hnd, hX⟩ := cfStarNeg_xs_props (by omega : 7 ≤ t); rw [← hm_def] at hnd hX
  set X := (List.range (cfKNeg t)).map fun j ↦ m - 2 * j - 1
  rw [cfStarNeg_eq_map (by omega : 7 ≤ t), ← hm_def, totalBlockOverlap_def, List.map_map,
    ← List.sum_toFinset _ hnd]
  have hs : ∀ x ∈ X.toFinset, cfLowX m ≤ x ∧ x ≤ m - 1 := fun x hx ↦ hX x (List.mem_toFinset.mp hx)
  refine (Finset.sum_le_sum fun x hx ↦ show singleBlockOverlap [x, x + 1] d ≤
      if d / (2 * x + 1) = 1 then singleBlockOverlap [x, x + 1] d else 0 by
    obtain ⟨hx1, hx2⟩ := hs x hx
    have h2x : m + 3 ≤ 2 * x + 1 := by unfold cfLowX at hx1; omega
    by_cases hq : d / (2 * x + 1) = 1
    · simp [hq]
    · have hlt : d < 2 * x + 1 := by
        have h2 : d / (2 * x + 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        by_contra hge; have : 1 ≤ d / (2 * x + 1) := Nat.div_pos (by omega) (by omega); omega
      rw [singleBlockOverlap_pair (by omega) (by omega), show x + (x + 1) = 2 * x + 1 by omega,
        Nat.mod_eq_of_lt hlt]
      simp [show d ≠ 0 by omega, show d ≠ x by omega, show d ≠ x + 1 by omega]).trans
    ((overlap_starNeg_q (by unfold cfLowX; omega) hs le_rfl).trans (by split_ifs <;> omega))

private lemma cfStarNeg_overlap_6m {t d : ℕ} (ht : 22 ≤ t)
    (hd1 : 2 * pathThreshold t + 2 ≤ d) (hd2 : d ≤ 6 * pathThreshold t) :
    totalBlockOverlap (cfStarNeg t) d ≤
      (if d < 2 * (2 * pathThreshold t + 1) then 2 else 0) +
      ∑ q ∈ Finset.Ico 2 6,
        if q * (pathThreshold t + 3) ≤ d ∧ d < (q + 1) * (2 * pathThreshold t + 1)
        then 4 else 0 := by
  set m := pathThreshold t with hm_def; have hm7 : 7 ≤ m := seven_le_pathThreshold ht
  obtain ⟨hnd, hX⟩ := cfStarNeg_xs_props (by omega : 7 ≤ t); rw [← hm_def] at hnd hX
  set X := (List.range (cfKNeg t)).map fun j ↦ m - 2 * j - 1
  rw [cfStarNeg_eq_map (by omega : 7 ≤ t), ← hm_def, totalBlockOverlap_def, List.map_map,
    ← List.sum_toFinset _ hnd]
  have hs : ∀ x ∈ X.toFinset, cfLowX m ≤ x ∧ x ≤ m - 1 := fun x hx ↦ hX x (List.mem_toFinset.mp hx)
  have hlow_sum : m + 3 ≤ 2 * cfLowX m + 1 := by unfold cfLowX; omega
  have hdecomp : (∑ x ∈ X.toFinset, ((fun b ↦ singleBlockOverlap b d) ∘ fun x ↦ [x, x + 1]) x) =
      ∑ x ∈ X.toFinset, ∑ q ∈ Finset.Ico 1 6,
        if d / (2 * x + 1) = q then singleBlockOverlap [x, x + 1] d else 0 :=
    Finset.sum_congr rfl fun x hx ↦ by
      obtain ⟨hx1, hx2⟩ := hs x hx; dsimp only [Function.comp_apply]
      rw [Finset.sum_ite_eq (Finset.Ico 1 6) (d / (2 * x + 1))]
      have hq1 : 1 ≤ d / (2 * x + 1) := Nat.div_pos (by omega) (by omega)
      have hq6 : d / (2 * x + 1) < 6 := Nat.div_lt_of_lt_mul (by omega)
      exact (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨hq1, hq6⟩) h).symm
  rw [hdecomp, Finset.sum_comm, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 6)]
  have ha2 : 2 ≤ cfLowX m := by unfold cfLowX; omega
  refine Nat.add_le_add ?_ (Finset.sum_le_sum fun q hq ↦ ?_)
  · refine (overlap_starNeg_q ha2 hs le_rfl).trans ?_; split_ifs <;> omega
  · rw [Finset.mem_Ico] at hq
    refine (overlap_starNeg_q ha2 hs (by omega)).trans ?_
    by_cases hr : q * (m + 3) ≤ d ∧ d < (q + 1) * (2 * m + 1)
    · have := ite_le_const (q * (2 * cfLowX m + 1) ≤ d ∧ d ≤ q * (2 * m - 1)) 2
      have := ite_le_const (q * (2 * cfLowX m + 1) + cfLowX m ≤ d ∧ d < (q + 1) * (2 * m - 1)) 1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hr h]; omega
    · simp only [hr, ↓reduceIte]
      have h1 : ¬ (q * (2 * cfLowX m + 1) ≤ d ∧ d ≤ q * (2 * m - 1)) := fun h ↦
        hr ⟨by nlinarith, by nlinarith⟩
      have h2 : ¬ (q * (2 * cfLowX m + 1) + cfLowX m ≤ d ∧ d < (q + 1) * (2 * m - 1)) := fun h ↦
        hr ⟨by nlinarith, by nlinarith⟩
      simp [h1, h2]

/-! ### 4. `cfGmSub` Sum-Grouped Overlap Bounds and Full Overlap Theorem (`t ≥ 22`) -/

private def allGmSumOverlap (m d : ℕ) : ℕ :=
  ∑ L ∈ Finset.Ico (m + 2) (2 * m),
    ∑ b ∈ Finset.Ico (L - m) ((L + 1) / 2), singleBlockOverlap [b, L - b] d

private lemma cfGmSub_overlap_le {t d : ℕ} (ht : 7 ≤ t) :
    totalBlockOverlap (cfGmSub t) d ≤
      (if t % 2 = 1 then singleBlockOverlap [2, pathThreshold t, pathThreshold t + 1] d else 0) +
      allGmSumOverlap (pathThreshold t) d := by
  set m := pathThreshold t with hm_def; have hm4 : 4 ≤ m := four_le_pathThreshold ht
  have h1 : totalBlockOverlap (cfGmSub t) d ≤
      (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) +
      ∑ b ∈ Finset.Ico 2 m, ∑ a ∈ Finset.Ico (b + 1) (m + 1),
        if m + 2 ≤ a + b then singleBlockOverlap [b, a] d else 0 := by
    rw [totalBlockOverlap_def]; unfold cfGmSub
    rw [← hm_def, sum_map_flatMap, sum_listIco_eq_finset]
    trans ∑ b ∈ Finset.Ico 2 m,
        ((if b = 2 then (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) else 0) +
          ∑ a ∈ Finset.Ico (b + 1) (m + 1),
            if m + 2 ≤ a + b then singleBlockOverlap [b, a] d else 0)
    · refine Finset.sum_le_sum fun b hb ↦ ?_
      rw [Finset.mem_Ico] at hb; rw [sum_map_flatMap, sum_listIco_eq_finset]
      trans ∑ a ∈ Finset.Ico (b + 1) (m + 1),
          ((if a = m then (if b = 2 then
              (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) else 0) else 0) +
            (if m + 2 ≤ a + b then singleBlockOverlap [b, a] d else 0))
      · refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [Finset.mem_Ico] at ha
        change _ ≤ (if a = m then (if b = 2 then
          (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) else 0) else 0) +
          (if m + 2 ≤ a + b then singleBlockOverlap [b, a] d else 0)
        by_cases hsum : a + b ≥ m + 2
        · by_cases htri : ((t % 2 == 1) && b == 2 && a == m) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at htri
            obtain ⟨⟨hodd, rfl⟩, rfl⟩ := htri; simp [hodd]
          · have htf : ((t % 2 == 1) && b == 2 && a == m) = false := Bool.eq_false_iff.mpr htri
            by_cases hrem : cfIsRemoved t b a = true <;>
              simp [hsum, htf, hrem]
        · simp [hsum]
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ m,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) h]
    · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ 2,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h]
  refine h1.trans (Nat.add_le_add_left ?_ _)
  unfold allGmSumOverlap
  rw [Finset.sum_sigma' (Finset.Ico 2 m) (fun b ↦ Finset.Ico (b + 1) (m + 1))
      (fun b a ↦ if m + 2 ≤ a + b then singleBlockOverlap [b, a] d else 0),
    Finset.sum_sigma' (Finset.Ico (m + 2) (2 * m)) (fun L ↦ Finset.Ico (L - m) ((L + 1) / 2))
      (fun L b ↦ singleBlockOverlap [b, L - b] d), ← Finset.sum_filter]
  refine le_of_eq (Finset.sum_bij (fun p _ ↦ ⟨p.1 + p.2, p.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico] at hp ⊢; omega)
    (fun ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq ↦ by
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hsum, rfl⟩ := heq; exact Sigma.ext rfl (heq_of_eq (by dsimp; omega)))
    (fun q hq ↦ by
      simp only [Finset.mem_sigma, Finset.mem_Ico] at hq
      exact ⟨⟨q.2, q.1 - q.2⟩,
        by simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ico]; omega,
        Sigma.ext (by dsimp; omega) (heq_of_eq rfl)⟩)
    (fun p _ ↦ by dsimp only; rw [show p.1 + p.2 - p.1 = p.2 by omega]))

private lemma allGmSumOverlap_term_le {m L d : ℕ} (hL1 : m + 2 ≤ L) (hL2 : L < 2 * m)
    (hd : m + 2 ≤ d) :
    (∑ b ∈ Finset.Ico (L - m) ((L + 1) / 2), singleBlockOverlap [b, L - b] d) ≤
      if d % L = 0 then 2 * m + 1 - L else if L < d then 1 else 0 := by
  by_cases h0 : d % L = 0
  · simp only [h0, ↓reduceIte]
    refine (Finset.sum_le_sum fun b _ ↦ singleBlockOverlap_pair_le b (L - b) d).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]; omega
  · simp only [h0, ↓reduceIte]
    by_cases hLt : L < d
    · simp only [hLt, ↓reduceIte]
      refine (Finset.sum_le_sum fun b hb ↦ show singleBlockOverlap [b, L - b] d ≤
          if b = d % L ∨ L - b = d % L then 1 else 0 by
        rw [Finset.mem_Ico] at hb; rw [singleBlockOverlap_pair (by omega) (by omega),
          show b + (L - b) = L by omega]; simp only [h0, ↓reduceIte]; split_ifs <;> omega).trans ?_
      simpa using sum_ite_le_of_unique (Finset.Ico (L - m) ((L + 1) / 2))
        (fun b ↦ b = d % L ∨ L - b = d % L) True 1 (fun _ _ _ ↦ trivial)
        (fun b₁ hb₁ b₂ hb₂ h1 h2 ↦ by rw [Finset.mem_Ico] at hb₁ hb₂; omega)
    · simp only [hLt, ↓reduceIte]
      have hdlt : d < L := by
        by_contra hge
        have hdeq : d = L := by omega
        subst hdeq; exact h0 (Nat.mod_self d)
      refine le_of_eq (Finset.sum_eq_zero fun b hb ↦ ?_)
      rw [Finset.mem_Ico] at hb; rw [singleBlockOverlap_pair (by omega) (by omega),
        show b + (L - b) = L by omega, Nat.mod_eq_of_lt hdlt]
      simp [show d ≠ 0 by omega, show d ≠ b by omega, show d ≠ L - b by omega]

private lemma allGmSumOverlap_mid {m d : ℕ} (hm : 7 ≤ m) (hd1 : m + 2 ≤ d) (hd2 : d ≤ 2 * m + 1) :
    allGmSumOverlap m d ≤ m - 1 := by
  unfold allGmSumOverlap
  refine (Finset.sum_le_sum fun L hL ↦ show
      (∑ b ∈ Finset.Ico (L - m) ((L + 1) / 2), singleBlockOverlap [b, L - b] d) ≤
      (if L = d then 2 * m + 1 - d else 0) + (if L < d then 1 else 0) by
    rw [Finset.mem_Ico] at hL; refine (allGmSumOverlap_term_le hL.1 hL.2 hd1).trans ?_
    by_cases h0 : d % L = 0
    · have hLeq : L = d := by
        have hq1 : 1 ≤ d / L := Nat.div_pos (by
          by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at h0; omega) (by omega)
        have hq2 : d / L < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hd_eq := Nat.div_add_mod d L; rw [h0, show d / L = 1 by omega] at hd_eq; omega
      subst hLeq; simp [h0]
    · simp only [h0, ↓reduceIte]; split_ifs <;> omega).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' _ d, ← Finset.card_filter,
    show (Finset.Ico (m + 2) (2 * m)).filter (fun L ↦ L < d) =
      Finset.Ico (m + 2) (min (2 * m) d) by
        ext L; simp only [Finset.mem_filter, Finset.mem_Ico]; omega, Nat.card_Ico]
  by_cases hdm : d < 2 * m
  · simp only [Finset.mem_Ico.mpr ⟨hd1, hdm⟩, ↓reduceIte]; omega
  · simp only [show d ∉ Finset.Ico (m + 2) (2 * m) by simp [Finset.mem_Ico]; omega, ↓reduceIte]
    omega

private lemma allGmSumOverlap_8m {m d : ℕ} (hm : 7 ≤ m) (hd1 : 2 * m + 2 ≤ d) (hd2 : d ≤ 8 * m) :
    allGmSumOverlap m d ≤ (m - 2) +
      ∑ q ∈ Finset.Ico 2 8,
        if q * (m + 2) ≤ d ∧ d ≤ q * (2 * m - 1) then 2 * m - d / q else 0 := by
  unfold allGmSumOverlap
  refine (Finset.sum_le_sum fun L hL ↦ show
      (∑ b ∈ Finset.Ico (L - m) ((L + 1) / 2), singleBlockOverlap [b, L - b] d) ≤
      1 + ∑ q ∈ Finset.Ico 2 8, if q * L = d then 2 * m - d / q else 0 by
    rw [Finset.mem_Ico] at hL; refine (allGmSumOverlap_term_le hL.1 hL.2 (by omega)).trans ?_
    by_cases h0 : d % L = 0
    · simp only [h0, ↓reduceIte]
      have hd_eq : (d / L) * L = d := by have := Nat.div_add_mod d L; rw [h0] at this; linarith
      have hq2 : 2 ≤ d / L := by by_contra hlt; have : d / L ≤ 1 := by omega
                                 nlinarith
      have hq8 : d / L < 8 := by by_contra hge; have : 8 ≤ d / L := by omega
                                 nlinarith
      have hterm : 2 * m - d / (d / L) ≤
          ∑ q ∈ Finset.Ico 2 8, if q * L = d then 2 * m - d / q else 0 :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Ico.mpr ⟨hq2, hq8⟩)).trans_eq' (by simp [hd_eq])
      have hdivL : d / (d / L) = L := by
        nth_rw 1 [← hd_eq]; exact Nat.mul_div_cancel_left L (by omega)
      omega
    · simp only [h0, ↓reduceIte]; split_ifs <;> omega).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
    Finset.sum_comm]
  refine Nat.add_le_add (by omega) (Finset.sum_le_sum fun q hq ↦ ?_)
  rw [Finset.mem_Ico] at hq
  exact sum_ite_le_of_unique (Finset.Ico (m + 2) (2 * m)) (fun L ↦ q * L = d)
    (q * (m + 2) ≤ d ∧ d ≤ q * (2 * m - 1)) (2 * m - d / q)
    (fun L hL heq ↦ by
      rw [Finset.mem_Ico] at hL; have : L ≤ 2 * m - 1 := by omega
      exact ⟨by nlinarith, by nlinarith⟩)
    (fun _ _ _ _ h1 h2 ↦ Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (by linarith))

private lemma allGmSumOverlap_large {m d : ℕ} (hm : 7 ≤ m) (hd : 2 * m + 2 ≤ d) :
    allGmSumOverlap m d ≤ (m - 2) + (d / (m + 2) - (d - 1) / (2 * m - 1)) * (m - 2) := by
  unfold allGmSumOverlap
  refine (Finset.sum_le_sum fun L hL ↦ show
      (∑ b ∈ Finset.Ico (L - m) ((L + 1) / 2), singleBlockOverlap [b, L - b] d) ≤
      1 + (if d % L = 0 then m - 2 else 0) by
    rw [Finset.mem_Ico] at hL
    refine (allGmSumOverlap_term_le hL.1 hL.2 (by omega)).trans ?_; split_ifs <;> omega).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one]
  set S := (Finset.Ico (m + 2) (2 * m)).filter fun L ↦ d % L = 0
  rw [show (∑ L ∈ Finset.Ico (m + 2) (2 * m), if d % L = 0 then m - 2 else 0) =
    S.card * (m - 2) by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]]
  have hinj : Set.InjOn (fun L ↦ d / L) (S : Set ℕ) := fun L₁ h1 L₂ h2 heq ↦ by
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Ico] at h1 h2; dsimp only at heq
    have hd1 : L₁ * (d / L₁) = d := by have := Nat.div_add_mod d L₁; rw [h1.2] at this; linarith
    have hd2 : L₂ * (d / L₂) = d := by have := Nat.div_add_mod d L₂; rw [h2.2] at this; linarith
    have hqpos : 0 < d / L₁ := Nat.div_pos (by omega) (by omega)
    rw [heq] at hd1 hqpos; exact Nat.eq_of_mul_eq_mul_right hqpos (by linarith)
  have hmaps : S.image (fun L ↦ d / L) ⊆
      Finset.Ico ((d - 1) / (2 * m - 1) + 1) (d / (m + 2) + 1) := by
    intro q hq; rw [Finset.mem_image] at hq; obtain ⟨L, hL, rfl⟩ := hq
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hL; rw [Finset.mem_Ico]
    have hdL : L * (d / L) = d := by have := Nat.div_add_mod d L; rw [hL.2] at this; linarith
    have hlo : (d - 1) / (2 * m - 1) < d / L := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; have : L ≤ 2 * m - 1 := by omega
      have : d ≤ (d / L) * (2 * m - 1) := by nlinarith
      omega
    have hhi : d / L ≤ d / (m + 2) := Nat.div_le_div_left hL.1.1 (by omega)
    omega
  have hcard : S.card ≤ d / (m + 2) - (d - 1) / (2 * m - 1) := by
    rw [← Finset.card_image_of_injOn hinj]
    exact (Finset.card_le_card hmaps).trans (by rw [Nat.card_Ico]; omega)
  have := Nat.mul_le_mul_right (m - 2) hcard; omega

private lemma totalBlockOverlap_map_pair_le {α : Type*} (L : List α) (f g : α → ℕ) (d : ℕ) :
    totalBlockOverlap (L.map fun a ↦ [f a, g a]) d ≤ 2 * L.length := by
  rw [totalBlockOverlap_def]
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := singleBlockOverlap_pair_le (f a) (g a) d; omega

private lemma nonGm_overlap_le_two_m_succ {t d : ℕ} (ht : 7 ≤ t) :
    totalBlockOverlap (cfPosPairs t) d +
      (if t % 2 = 1 then singleBlockOverlap [2, pathThreshold t, pathThreshold t + 1] d else 0) +
      totalBlockOverlap (cfStarNeg t) d + totalBlockOverlap (cfStarKept t) d ≤
      2 * pathThreshold t + 1 := by
  set m := pathThreshold t with hm_def
  obtain ⟨hm4, hr1, hr2, hev, hpos, hneg, hlow⟩ := cf_param_bounds ht
  rw [← hm_def] at hm4 hr1 hr2 hev hpos hneg hlow
  have h1 : totalBlockOverlap (cfPosPairs t) d ≤ 4 * cfKPos t := by
    rw [cfPosPairs_eq_map]; refine (totalBlockOverlap_map_pair_le _ _ _ d).trans ?_
    have hlen : (cfPosXs t).length = 2 * cfKPos t := by
      unfold cfPosXs; rw [List.length_flatMap, sum_range_eq_finset]
      have : ∑ j ∈ Finset.range (cfKPos t), ([cfStartS t + j, cfEndX t - j]).length =
          ∑ _j ∈ Finset.range (cfKPos t), 2 := rfl
      rw [this, Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
    omega
  have h2 : (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) ≤
      if t % 2 = 1 then 3 else 0 := by
    split_ifs
    · rw [singleBlockOverlap_def]; exact (List.length_filter_le _ _).trans_eq rfl
    · exact le_rfl
  have h3 : totalBlockOverlap (cfStarNeg t) d ≤ 2 * cfKNeg t := by
    unfold cfStarNeg; exact (totalBlockOverlap_map_pair_le _ _ _ d).trans (by simp)
  have h4 : totalBlockOverlap (cfStarKept t) d ≤ 2 * (m + 1 - 2 * cfKNeg t - cfLowX m) := by
    unfold cfStarKept; rw [← hm_def]
    exact (totalBlockOverlap_map_pair_le _ _ _ d).trans (by rw [listIco_def, List.length_range'])
  have hlow_eq : m + 1 - cfLowX m = m / 2 := by unfold cfLowX; omega
  by_cases hle : m / 2 + (if t % 2 = 1 then 1 else 0) ≤ t - m.choose 2
  · obtain ⟨hp, hn⟩ := hpos hle; split_ifs at h2 hle hp ⊢ <;> omega
  · obtain ⟨hn, hp⟩ := hneg (by omega); split_ifs at h2 hle hn ⊢ <;> omega

private lemma sum_Ico_2_6 (f : ℕ → ℕ) :
    ∑ q ∈ Finset.Ico 2 6, f q = f 2 + f 3 + f 4 + f 5 := by
  rw [show Finset.Ico 2 6 = {2, 3, 4, 5} by decide]; simp [add_assoc]

private lemma sum_Ico_2_8 (f : ℕ → ℕ) :
    ∑ q ∈ Finset.Ico 2 8, f q = f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  rw [show Finset.Ico 2 8 = {2, 3, 4, 5, 6, 7} by decide]; simp [add_assoc]

private lemma arith_6m {m d : ℕ} (hm : 7 ≤ m) (hd1 : 2 * m + 2 ≤ d) (hd2 : d ≤ 6 * m) :
    (m - 2) +
    (∑ q ∈ Finset.Ico 2 8, if q * (m + 2) ≤ d ∧ d ≤ q * (2 * m - 1) then 2 * m - d / q else 0) +
    (if d = 2 * m + 3 ∨ d = 4 * m + 6 then 3 else 1) +
    ((if d < 2 * (2 * m + 1) then 2 else 0) +
     ∑ q ∈ Finset.Ico 2 6,
       if q * (cfLowX m + m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1) then 4 else 0) +
    ((if d < 2 * (2 * m + 1) then 2 else 0) +
     ∑ q ∈ Finset.Ico 2 6,
       if q * (m + 3) ≤ d ∧ d < (q + 1) * (2 * m + 1) then 4 else 0) < d := by
  rw [sum_Ico_2_8, sum_Ico_2_6, sum_Ico_2_6]
  have hlow : cfLowX m = (m + 1) / 2 + 1 := rfl
  simp only [show ¬ (6 * (m + 2) ≤ d ∧ d ≤ 6 * (2 * m - 1)) by omega,
    show ¬ (7 * (m + 2) ≤ d ∧ d ≤ 7 * (2 * m - 1)) by omega,
    show ¬ (4 * (cfLowX m + m + 1) ≤ d ∧ d < (4 + 1) * (2 * m + 1)) by omega,
    show ¬ (5 * (cfLowX m + m + 1) ≤ d ∧ d < (5 + 1) * (2 * m + 1)) by omega,
    ↓reduceIte, Nat.add_zero]
  by_cases ha : d ≤ 3 * m + 3
  · simp only [show ¬ (3 * (m + 2) ≤ d ∧ d ≤ 3 * (2 * m - 1)) by omega,
      show ¬ (4 * (m + 2) ≤ d ∧ d ≤ 4 * (2 * m - 1)) by omega,
      show ¬ (5 * (m + 2) ≤ d ∧ d ≤ 5 * (2 * m - 1)) by omega,
      show ¬ (2 * (cfLowX m + m + 1) ≤ d ∧ d < (2 + 1) * (2 * m + 1)) by omega,
      show ¬ (3 * (cfLowX m + m + 1) ≤ d ∧ d < (3 + 1) * (2 * m + 1)) by omega,
      show ¬ (3 * (m + 3) ≤ d ∧ d < (3 + 1) * (2 * m + 1)) by omega,
      show ¬ (4 * (m + 3) ≤ d ∧ d < (4 + 1) * (2 * m + 1)) by omega,
      show ¬ (5 * (m + 3) ≤ d ∧ d < (5 + 1) * (2 * m + 1)) by omega, ↓reduceIte, Nat.add_zero]
    split_ifs <;> omega
  · by_cases hc : d ≤ 4 * m - 2
    · simp only [show ¬ (4 * (m + 2) ≤ d ∧ d ≤ 4 * (2 * m - 1)) by omega,
        show ¬ (5 * (m + 2) ≤ d ∧ d ≤ 5 * (2 * m - 1)) by omega,
        show ¬ (3 * (cfLowX m + m + 1) ≤ d ∧ d < (3 + 1) * (2 * m + 1)) by omega,
        show ¬ (4 * (m + 3) ≤ d ∧ d < (4 + 1) * (2 * m + 1)) by omega,
        show ¬ (5 * (m + 3) ≤ d ∧ d < (5 + 1) * (2 * m + 1)) by omega,
        show ¬ (d = 2 * m + 3 ∨ d = 4 * m + 6) by omega, ↓reduceIte, Nat.add_zero]
      have := ite_le_const (d < 2 * (2 * m + 1)) 2
      have := ite_le_const (2 * (cfLowX m + m + 1) ≤ d ∧ d < (2 + 1) * (2 * m + 1)) 4
      have := ite_le_const (2 * (m + 3) ≤ d ∧ d < (2 + 1) * (2 * m + 1)) 4
      split_ifs <;> omega
    · simp only [show ¬ (2 * (m + 2) ≤ d ∧ d ≤ 2 * (2 * m - 1)) by omega,
        ↓reduceIte, Nat.zero_add]
      have := ite_le_const (2 * (cfLowX m + m + 1) ≤ d ∧ d < (2 + 1) * (2 * m + 1)) 4
      have := ite_le_const (2 * (m + 3) ≤ d ∧ d < (2 + 1) * (2 * m + 1)) 4
      have := ite_le_const (3 * (m + 2) ≤ d ∧ d ≤ 3 * (2 * m - 1)) (2 * m - d / 3)
      have := ite_le_const (3 * (cfLowX m + m + 1) ≤ d ∧ d < (3 + 1) * (2 * m + 1)) 4
      have := ite_le_const (3 * (m + 3) ≤ d ∧ d < (3 + 1) * (2 * m + 1)) 4
      by_cases hd' : d ≤ 4 * m + 7
      · simp only [show ¬ (4 * (m + 2) ≤ d ∧ d ≤ 4 * (2 * m - 1)) by omega,
          show ¬ (5 * (m + 2) ≤ d ∧ d ≤ 5 * (2 * m - 1)) by omega,
          show ¬ (4 * (m + 3) ≤ d ∧ d < (4 + 1) * (2 * m + 1)) by omega,
          show ¬ (5 * (m + 3) ≤ d ∧ d < (5 + 1) * (2 * m + 1)) by omega, ↓reduceIte, Nat.add_zero]
        have := ite_le_const (d < 2 * (2 * m + 1)) 2; split_ifs <;> omega
      · simp only [show ¬ (d < 2 * (2 * m + 1)) by omega,
          show ¬ (d = 2 * m + 3 ∨ d = 4 * m + 6) by omega, ↓reduceIte, Nat.zero_add]
        have := ite_le_const (4 * (m + 3) ≤ d ∧ d < (4 + 1) * (2 * m + 1)) 4
        have := ite_le_const (4 * (m + 2) ≤ d ∧ d ≤ 4 * (2 * m - 1)) (2 * m - d / 4)
        by_cases he : d ≤ 5 * m + 9
        · simp only [show ¬ (5 * (m + 2) ≤ d ∧ d ≤ 5 * (2 * m - 1)) by omega,
            show ¬ (5 * (m + 3) ≤ d ∧ d < (5 + 1) * (2 * m + 1)) by omega,
            ↓reduceIte, Nat.add_zero]; omega
        · have := ite_le_const (5 * (m + 3) ≤ d ∧ d < (5 + 1) * (2 * m + 1)) 4
          have := ite_le_const (5 * (m + 2) ≤ d ∧ d ≤ 5 * (2 * m - 1)) (2 * m - d / 5); omega

private lemma arith_8m {m d : ℕ} (hm : 7 ≤ m) (hd1 : 6 * m + 1 ≤ d) (hd2 : d ≤ 8 * m) :
    (m - 2) +
    (∑ q ∈ Finset.Ico 2 8, if q * (m + 2) ≤ d ∧ d ≤ q * (2 * m - 1) then 2 * m - d / q else 0) +
    (2 * m + 1) < d := by
  rw [sum_Ico_2_8]
  simp only [show ¬ (2 * (m + 2) ≤ d ∧ d ≤ 2 * (2 * m - 1)) by omega,
    show ¬ (3 * (m + 2) ≤ d ∧ d ≤ 3 * (2 * m - 1)) by omega, ↓reduceIte, Nat.zero_add]
  have := ite_le_const (4 * (m + 2) ≤ d ∧ d ≤ 4 * (2 * m - 1)) (2 * m - d / 4)
  have := ite_le_const (5 * (m + 2) ≤ d ∧ d ≤ 5 * (2 * m - 1)) (2 * m - d / 5)
  have := ite_le_const (6 * (m + 2) ≤ d ∧ d ≤ 6 * (2 * m - 1)) (2 * m - d / 6)
  by_cases h7 : d < 7 * (m + 2)
  · simp only [show ¬ (7 * (m + 2) ≤ d ∧ d ≤ 7 * (2 * m - 1)) by omega, ↓reduceIte, Nat.add_zero]
    omega
  · have := ite_le_const (7 * (m + 2) ≤ d ∧ d ≤ 7 * (2 * m - 1)) (2 * m - d / 7); omega

private lemma arith_large_d {m d : ℕ} (hm : 7 ≤ m) (hd : 8 * m + 1 ≤ d) :
    (m - 2) + (d / (m + 2) - (d - 1) / (2 * m - 1)) * (m - 2) + (2 * m + 1) < d := by
  set q1 := d / (m + 2); set q2 := (d - 1) / (2 * m - 1)
  by_cases hqq : q1 ≤ q2
  · rw [show q1 - q2 = 0 by omega, Nat.zero_mul]; omega
  · have hq1_le : q1 * (m + 2) ≤ d := by simpa [Nat.mul_comm] using Nat.mul_div_le d (m + 2)
    have hq2_ge : d ≤ (q2 + 1) * (2 * m - 1) := by
      have hlt : d - 1 < (2 * m - 1) * (q2 + 1) :=
        Nat.lt_mul_div_succ (d - 1) (by omega : 0 < 2 * m - 1)
      have := Nat.mul_comm (2 * m - 1) (q2 + 1); omega
    set k := q1 - q2; rw [show q1 = q2 + k by omega] at hq1_le
    by_contra hge
    have hz1 : ((q2 : ℤ) + k) * (m + 2) ≤ d := by exact_mod_cast hq1_le
    have hz2 : (d : ℤ) ≤ ((q2 : ℤ) + 1) * (2 * m - 1) := by
      have : (d : ℤ) ≤ ↑((q2 + 1) * (2 * m - 1)) := by exact_mod_cast hq2_ge
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * m)] at this; linarith
    have hzl : (d : ℤ) ≤ (k : ℤ) * (m - 2) + 3 * m - 1 := by
      have : (d : ℤ) ≤ ↑(k * (m - 2) + 3 * m - 1) := by exact_mod_cast (show d ≤ _ by omega)
      push_cast [Nat.cast_sub (by omega : 1 ≤ k * (m - 2) + 3 * m),
        Nat.cast_sub (by omega : 2 ≤ m)] at this; linarith
    have hm_z : (7 : ℤ) ≤ m := by omega
    have hd_z : 8 * (m : ℤ) + 1 ≤ d := by omega
    have hdiff : (k : ℤ) * ((m + 2) * (2 * m - 1)) ≤
        (d : ℤ) * (m - 3) + (m + 2) * (2 * m - 1) := by nlinarith
    have hmul1 : (k : ℤ) * (m - 2) * ((m + 2) * (2 * m - 1)) ≤
        ((d : ℤ) * (m - 3) + (m + 2) * (2 * m - 1)) * (m - 2) := by nlinarith
    have hmul2 : (d : ℤ) * ((m + 2) * (2 * m - 1)) ≤
        ((k : ℤ) * (m - 2) + 3 * m - 1) * ((m + 2) * (2 * m - 1)) := by nlinarith
    nlinarith

private lemma totalBlockOverlap_closedFormBlocks_lt {t d : ℕ} (ht : 22 ≤ t) (hd : 1 ≤ d) :
    totalBlockOverlap (closedFormBlocks t) d < d := by
  set m := pathThreshold t with hm_def
  have hm7 : 7 ≤ m := seven_le_pathThreshold ht; have ht7 : 7 ≤ t := by omega
  obtain ⟨_, hr1, hr2, _, hpos, hneg, hlow⟩ := cf_param_bounds ht7
  rw [← hm_def] at hr1 hr2 hpos hneg hlow
  have hlow_def : cfLowX m = (m + 1) / 2 + 1 := rfl
  by_cases h1 : d ≤ m + 1
  · rw [totalBlockOverlap_le_small_d ht hd h1]
    by_cases hd1 : d = 1
    · subst hd1
      have h0 : (closedFormBlocks t).flatten.count 1 = 0 := List.count_eq_zero.mpr fun hmem ↦ by
        have := (Finset.mem_Ico.mp (mem_flatten_closedFormBlocks ht7 1 hmem)).1; omega
      omega
    · by_cases hdm : d ≤ m
      · rw [count_flatten_closedFormBlocks_le ht7 (by omega) hdm]; omega
      · have hdeq : d = m + 1 := by omega
        subst hdeq; rw [hm_def, count_flatten_closedFormBlocks_succ ht7, ← hm_def]; omega
  have hdecomp : totalBlockOverlap (closedFormBlocks t) d ≤
      totalBlockOverlap (cfPosPairs t) d +
      (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) +
      allGmSumOverlap m d + totalBlockOverlap (cfStarNeg t) d +
      totalBlockOverlap (cfStarKept t) d := by
    rw [closedFormBlocks_eq ht7, totalBlockOverlap_append, totalBlockOverlap_append,
      totalBlockOverlap_append]
    have hgm := cfGmSub_overlap_le (d := d) ht7; rw [← hm_def] at hgm; omega
  have hmut : cfKPos t = 0 ∨ cfKNeg t = 0 := by
    by_cases hle : m / 2 + (if t % 2 = 1 then 1 else 0) ≤ t - m.choose 2
    · exact Or.inr (hpos hle).2
    · exact Or.inl (hneg (by omega)).2
  by_cases h2 : d ≤ 2 * m + 1
  · have hgm := allGmSumOverlap_mid hm7 (by omega) h2
    have hkept : totalBlockOverlap (cfStarKept t) d ≤
        (if cfLowX m + m + 1 ≤ d then 2 else 0) + (if 2 * cfLowX m + m + 1 ≤ d then 1 else 0) := by
      unfold cfStarKept; rw [← hm_def]
      exact overlap_pair_succ_mid (a := cfLowX m) (nodup_listIco _ _) (by omega)
        (fun x hx ↦ by rw [mem_listIco] at hx; omega) (by omega) h2
    have hpos_neg : totalBlockOverlap (cfPosPairs t) d + totalBlockOverlap (cfStarNeg t) d ≤
        (if m + 3 ≤ d then 2 else 0) + (if m + 5 ≤ d then 1 else 0) := by
      rcases hmut with hp0 | hn0
      · rw [show totalBlockOverlap (cfPosPairs t) d = 0 by
          simp [cfPosPairs, hp0, totalBlockOverlap_def], Nat.zero_add]
        have hsn := cfStarNeg_overlap_mid ht (show pathThreshold t + 2 ≤ d by omega)
          (show d ≤ 2 * pathThreshold t + 1 by omega)
        rw [← hm_def] at hsn; refine hsn.trans ?_; split_ifs <;> omega
      · rw [show totalBlockOverlap (cfStarNeg t) d = 0 by
          simp [cfStarNeg, hn0, totalBlockOverlap_def], Nat.add_zero, cfPosPairs_eq_map, ← hm_def]
        exact (overlap_pair_succ_mid (a := 2) (nodup_cfPosXs ht7) le_rfl
          (fun x hx ↦ mem_cfPosXs ht7 hx) (by omega) h2).trans (by split_ifs <;> omega)
    have htri : (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) ≤
        if d = m + 2 ∨ d = m + 3 ∨ d = 2 * m + 1 then 1 else 0 := by
      by_cases hodd : t % 2 = 1
      · simp only [hodd, ↓reduceIte]
        rw [singleBlockOverlap_triple hm7, Nat.mod_eq_of_lt (by omega)]; split_ifs <;> omega
      · simp only [hodd, ↓reduceIte]; exact Nat.zero_le _
    have har : (m - 1) +
        ((if cfLowX m + m + 1 ≤ d then 2 else 0) + (if 2 * cfLowX m + m + 1 ≤ d then 1 else 0)) +
        ((if m + 3 ≤ d then 2 else 0) + (if m + 5 ≤ d then 1 else 0)) +
        (if d = m + 2 ∨ d = m + 3 ∨ d = 2 * m + 1 then 1 else 0) < d := by split_ifs <;> omega
    omega
  by_cases h3 : d ≤ 6 * m
  · have hgm := allGmSumOverlap_8m (d := d) hm7 (by omega) (by omega)
    have hkept : totalBlockOverlap (cfStarKept t) d ≤
        (if d < 2 * (2 * m + 1) then 2 else 0) +
        ∑ q ∈ Finset.Ico 2 6,
          if q * (cfLowX m + m + 1) ≤ d ∧ d < (q + 1) * (2 * m + 1) then 4 else 0 := by
      unfold cfStarKept; rw [← hm_def]
      exact overlap_pair_succ_6m (a := cfLowX m) (nodup_listIco _ _) (by omega)
        (fun x hx ↦ by rw [mem_listIco] at hx; omega) (by omega) h3
    have hpos_neg : totalBlockOverlap (cfPosPairs t) d + totalBlockOverlap (cfStarNeg t) d ≤
        (if d < 2 * (2 * m + 1) then 2 else 0) +
        ∑ q ∈ Finset.Ico 2 6, if q * (m + 3) ≤ d ∧ d < (q + 1) * (2 * m + 1) then 4 else 0 := by
      rcases hmut with hp0 | hn0
      · rw [show totalBlockOverlap (cfPosPairs t) d = 0 by
          simp [cfPosPairs, hp0, totalBlockOverlap_def], Nat.zero_add]
        have hsn := cfStarNeg_overlap_6m ht (show 2 * pathThreshold t + 2 ≤ d by omega)
          (show d ≤ 6 * pathThreshold t by omega)
        rw [← hm_def] at hsn; exact hsn
      · rw [show totalBlockOverlap (cfStarNeg t) d = 0 by
          simp [cfStarNeg, hn0, totalBlockOverlap_def], Nat.add_zero, cfPosPairs_eq_map, ← hm_def]
        have hpp := overlap_pair_succ_6m (a := 2) (m := m) (d := d) (nodup_cfPosXs ht7) le_rfl
          (fun x hx ↦ mem_cfPosXs ht7 hx) (by omega) h3
        rw [show 2 + m + 1 = m + 3 by omega] at hpp; exact hpp
    have htri : (if t % 2 = 1 then singleBlockOverlap [2, m, m + 1] d else 0) ≤
        if d = 2 * m + 3 ∨ d = 4 * m + 6 then 3 else 1 := by
      by_cases hodd : t % 2 = 1
      · simp only [hodd, ↓reduceIte]; rw [singleBlockOverlap_triple hm7]
        by_cases hdiv : d % (2 * m + 3) = 0
        · have hd_eq : d = 2 * m + 3 ∨ d = 4 * m + 6 := by
            have hq1 : 1 ≤ d / (2 * m + 3) := Nat.div_pos (by
              by_contra hlt; rw [Nat.mod_eq_of_lt (by omega)] at hdiv; omega) (by omega)
            have hq3 : d / (2 * m + 3) < 3 := Nat.div_lt_of_lt_mul (by omega)
            have hda := Nat.div_add_mod d (2 * m + 3); rw [hdiv] at hda
            have : d / (2 * m + 3) = 1 ∨ d / (2 * m + 3) = 2 := by omega
            rcases this with h | h <;> rw [h] at hda <;> omega
          simp [hdiv, hd_eq]
        · split_ifs <;> omega
      · simp only [hodd, ↓reduceIte]; exact Nat.zero_le _
    have har := arith_6m hm7 (by omega) h3; omega
  by_cases h4 : d ≤ 8 * m
  · have hgm := allGmSumOverlap_8m hm7 (by omega) h4
    have hnon := nonGm_overlap_le_two_m_succ (d := d) ht7; rw [← hm_def] at hnon
    have har := arith_8m hm7 (by omega) h4; omega
  · have hgm := allGmSumOverlap_large hm7 (show 2 * m + 2 ≤ d by omega)
    have hnon := nonGm_overlap_le_two_m_succ (d := d) ht7; rw [← hm_def] at hnon
    have har := arith_large_d hm7 (by omega : 8 * m + 1 ≤ d); omega

/-! ### 5. Public Upper Bounds for Lemma 2.4 (`isTToneColorable_pathGraph_all` and `pathBound`) -/

/-- For every `t ≥ 1` and `n : ℕ`, `pathGraph n` is $t$-tone `(K_t t)`-colorable. -/
theorem isTToneColorable_pathGraph_all {t n : ℕ} (ht : 1 ≤ t) :
    (pathGraph n).IsTToneColorable t (K_t t) := by
  by_cases hsmall : t ≤ 21
  · exact isTToneColorable_pathGraph_small ht hsmall
  · have ht22 : 22 ≤ t := by omega
    have ht7 : 7 ≤ t := by omega
    rw [← closedFormBlocks_sum_sum ht7]
    exact isTToneColorable_of_blocks (closedFormBlocks t)
      (fun b hb ↦ (closedFormBlocks_mem_bounds ht7 b hb).1)
      (fun b hb g hg ↦ by have := (closedFormBlocks_mem_bounds ht7 b hb).2 g hg; omega)
      (closedFormBlocks_length_sum ht7)
      (fun d hd ↦ totalBlockOverlap_closedFormBlocks_lt ht22 hd)

end Papers.arxiv_2212_00610
