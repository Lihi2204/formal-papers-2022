module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2202_13591.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper Bound for Type-4 Minimal Absent Words (Section 3.2)

This module formalizes Section 3.2 (`main.tex:393-573`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`), proving `|ℳ₄(S)| ∈ O(m²)` where
`m = R(S)`.

## Main definitions

- `KSet`, `K1`: inverse image `K^(t)(w) = {w' ∈ ℬ | w'^(t) = w}` and `K(w) = K^(1)(w)`.
- `KPlus`, `KPlus1`: branching subset `K_+^(t)(w) = {w' ∈ K^(t)(w) | |K(w')| ≥ 2}` and `K_+(w)`.
- `WSet`: the bridge set `𝒲 = {w ∈ ℬ | |K(w)| ≥ 2 ∨ w ∈ B₂ ∪ B₃}`.
- `XVal`: the branching total `𝒳 = ∑_{w ∈ 𝒲} |K(w)|`.

## Main results

- `obs_M4_count` (Observation 1, `main.tex:424-432`): every `z ∈ ℳ₄` yields distinct bridges
  `w₁, w₂ ∈ K(z^(1))` uniquely determining `z`.
- `card_M4_fiber_le` (Lemma 6, `lem:M4toBridges`, `main.tex:434-450`):
  `|{z ∈ ℳ₄ | z^(1) = w}| ≤ |K(w)| (|K(w)| - 1)`.
- `XVal_eq_sum` (Lemma 7, `lem:boundByX`, `main.tex:483-498`): decomposition of `𝒳` over
  `B₂ ∪ B₃` and `K_+^(i)(w)`.
- `countOcc_eq_sum_K1`, `card_K1_eq_sub`, `card_K1_le_occur_KPlus` (Observation 2,
  `occur_kwsize`, `main.tex:504-510`): exact occurrence-counting identity for `K(w)`.
- `m4_savespace2` (Lemma 8, `main.tex:514-543`): recursive `K_+^(i)` upper bound.
- `m4_block` (Observation 3, `main.tex:549-553`): `∑_{i=1}^t |K_+^(i)(w)| ≤ #w`.
- `XVal_le_sentinelize`, `XVal_le` (Lemma 9, `M4_upper`, `main.tex:555-567`): `𝒳 ∈ O(m)`.
- `card_M4_le_XVal_sq`, `card_M4_le_sentinelize`, `card_M4_le` (Lemma 5, `M4_number`,
  `main.tex:397-400, 569-573`): `|ℳ₄| ≤ 𝒳² ≤ 36 m²`.
-/

public section

namespace Papers.arxiv_2202_13591

section UpperBoundM4

variable {α : Type*} [DecidableEq α]

/-! ### Inverse-image bridge sets `K^(t)(w)`, `K_+^(t)(w)`, `𝒲`, and `𝒳` -/

/-- Inverse image `K^(t)(w) = {w' ∈ ℬ | w'^(t) = w}` (`main.tex:403-406`). -/
def KSet (S : List α) (t : ℕ) (w : List (Option α)) : Finset (List (Option α)) :=
  (bridgeSubstrings S).filter fun w' => shrinkBridge t w' = w

/-- One-step inverse image `K(w) = K^(1)(w)` (`main.tex:406`). -/
def K1 (S : List α) (w : List (Option α)) : Finset (List (Option α)) :=
  KSet S 1 w

/-- Branching inverse image `K_+^(t)(w) = {w' ∈ K^(t)(w) | |K(w')| ≥ 2}` (`main.tex:458-460`). -/
def KPlus (S : List α) (t : ℕ) (w : List (Option α)) : Finset (List (Option α)) :=
  (KSet S t w).filter fun w' => 2 ≤ (K1 S w').card

/-- One-step branching inverse image `K_+(w) = K_+^(1)(w)` (`main.tex:462`). -/
def KPlus1 (S : List α) (w : List (Option α)) : Finset (List (Option α)) :=
  KPlus S 1 w

/-- The set `𝒲` of bridges `w ∈ ℬ` with `|K(w)| ≥ 2` or `w ∈ B₂ ∪ B₃` (`main.tex:453`). -/
def WSet (S : List α) : Finset (List (Option α)) :=
  (bridgeSubstrings S).filter fun w =>
    2 ≤ (K1 S w).card ∨ rleSize w = 2 ∨ rleSize w = 3

/-- The total branching count `𝒳 = ∑_{w ∈ 𝒲} |K(w)|` (`main.tex:454`). -/
def XVal (S : List α) : ℕ :=
  ∑ w ∈ WSet S, (K1 S w).card

theorem mem_KSet_iff {S : List α} {t : ℕ} {w w' : List (Option α)} :
    w' ∈ KSet S t w ↔ w' ∈ bridgeSubstrings S ∧ shrinkBridge t w' = w := by
  simp [KSet]

theorem mem_K1_iff {S : List α} {w w' : List (Option α)} :
    w' ∈ K1 S w ↔ w' ∈ bridgeSubstrings S ∧ shrinkBridgeOnce w' = w := by
  simp [K1, KSet, shrinkBridge_succ]

theorem mem_KPlus_iff {S : List α} {t : ℕ} {w w' : List (Option α)} :
    w' ∈ KPlus S t w ↔ w' ∈ KSet S t w ∧ 2 ≤ (K1 S w').card := by
  simp [KPlus]

theorem mem_KPlus1_iff {S : List α} {w w' : List (Option α)} :
    w' ∈ KPlus1 S w ↔ w' ∈ K1 S w ∧ 2 ≤ (K1 S w').card := by
  rw [KPlus1, K1, mem_KPlus_iff]

theorem mem_WSet_iff {S : List α} {w : List (Option α)} :
    w ∈ WSet S ↔
      w ∈ bridgeSubstrings S ∧ (2 ≤ (K1 S w).card ∨ rleSize w = 2 ∨ rleSize w = 3) := by
  simp [WSet]

/-- Unfolding lemma for `XVal S = ∑ w ∈ WSet S, (K1 S w).card`. -/
theorem XVal_eq_sum_WSet (S : List α) :
    XVal S = ∑ w ∈ WSet S, (K1 S w).card := by
  rfl

theorem KPlus_subset_KSet (S : List α) (t : ℕ) (w : List (Option α)) :
    KPlus S t w ⊆ KSet S t w :=
  Finset.filter_subset _ _

theorem KPlus1_subset_K1 (S : List α) (w : List (Option α)) :
    KPlus1 S w ⊆ K1 S w :=
  Finset.filter_subset _ _

/-! ### Helper lemmas on `Option.some` lifting and run endpoints -/

private theorem expandRLE_map {β γ : Type*} (f : β → γ) (rs : List (β × ℕ)) :
    expandRLE (rs.map fun p => (f p.1, p.2)) = (expandRLE rs).map f := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    simp [expandRLE_cons, List.map_append, List.map_replicate, ih]

/-- `rle` commutes with `List.map some`. -/
theorem rle_map_some (w : List α) :
    rle (w.map some) = (rle w).map fun p => (some p.1, p.2) :=
  rle_map_injective (Option.some_injective α) w

/-- `rleSize (w.map some) = rleSize w`. -/
theorem rleSize_map_some (w : List α) : rleSize (w.map some) = rleSize w := by
  simp [rleSize_eq_length_rle, rle_map_some]

omit [DecidableEq α] in
/-- `w.map some` is a bridge iff `w` is a bridge. -/
theorem isBridge_map_some_iff {w : List α} : IsBridge (w.map some) ↔ IsBridge w := by
  classical
  simp only [isBridge_iff_rle, rle_map_some, List.length_map, List.getElem_map]

/-- `shrinkBridgeOnce` commutes with `List.map some` when `R(w) ≥ 4`. -/
theorem shrinkBridgeOnce_map_some {w : List α} (h4 : 4 ≤ rleSize w) :
    shrinkBridgeOnce (w.map some) = (shrinkBridgeOnce w).map some := by
  have h4' : 4 ≤ rleSize (w.map some) := by rwa [rleSize_map_some]
  rw [← expandRLE_rle (shrinkBridgeOnce (w.map some)), ← expandRLE_rle (shrinkBridgeOnce w),
    ← expandRLE_map, rle_shrinkBridgeOnce h4', rle_shrinkBridgeOnce h4]
  congr 1
  simp only [List.map_cons, List.map_append, List.map_nil, rle_map_some, List.length_map,
    List.getElem_map, listSlice_map]

private theorem rle_tail_of_first_one {β : Type*} [DecidableEq β] {w : List β}
    (hr2 : 2 ≤ (rle w).length) (hf : ((rle w)[0]'(by omega)).2 = 1) :
    rle w.tail = (rle w).tail := by
  cases hr : rle w with
  | nil => rw [hr] at hr2; simp at hr2
  | cons p rest =>
    rcases p with ⟨a, e⟩
    have he1 : e = 1 := by simpa [hr] using hf
    subst he1
    have hw : w = a :: expandRLE rest := by
      rw [← expandRLE_rle w, hr, expandRLE_cons]; simp
    have hval_rest : IsValidRLE rest :=
      (isValidRLE_rle w).infix (by rw [hr]; exact ⟨[(a, 1)], [], by simp⟩)
    rw [hw, List.tail_cons, rle_expandRLE hval_rest, List.tail_cons]

private theorem rle_dropLast_of_last_one {β : Type*} [DecidableEq β] {w : List β}
    (hr2 : 2 ≤ (rle w).length) (hl : ((rle w)[(rle w).length - 1]'(by omega)).2 = 1) :
    rle w.dropLast = (rle w).dropLast := by
  have hne : rle w ≠ [] := by intro h; rw [h] at hr2; simp at hr2
  have hsplit : (rle w).dropLast ++ [(rle w).getLast hne] = rle w :=
    List.dropLast_append_getLast hne
  have hgl : ((rle w).getLast hne).2 = 1 := by
    rw [List.getLast_eq_getElem]; exact hl
  have hw : w = expandRLE (rle w).dropLast ++ [((rle w).getLast hne).1] := by
    conv_lhs => rw [← expandRLE_rle w, ← hsplit]
    rw [expandRLE_append, expandRLE_singleton, hgl, List.replicate_one]
  have hval_dl : IsValidRLE (rle w).dropLast :=
    (isValidRLE_rle w).infix ⟨[], [(rle w).getLast hne], by simp [hsplit]⟩
  conv_lhs => rw [hw]
  rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ []), List.dropLast_singleton,
    List.append_nil, rle_expandRLE hval_dl]

private theorem rle_sentinelize_head_last {S : List α} (hS : S ≠ []) :
    ∃ hlen : 3 ≤ (rle (sentinelize S)).length,
      ((rle (sentinelize S))[0]'(by omega)).1 = none ∧
      ((rle (sentinelize S))[(rle (sentinelize S)).length - 1]'(by omega)).1 = none := by
  have hr := rle_sentinelize hS
  have hpos : 1 ≤ (rle S).length := by
    have : rleSize S ≠ 0 := by rwa [ne_eq, rleSize_eq_zero_iff]
    exact Nat.pos_of_ne_zero this
  have hlen : (rle (sentinelize S)).length = (rle S).length + 2 := by
    rw [hr]; simp
  refine ⟨by omega, ?_, ?_⟩
  · simp [hr]
  · set body := (rle S).map (fun p => (some p.1, p.2))
    have hbody_len : body.length = (rle S).length := List.length_map _
    have hget : ((none, 1) :: body ++ [(none, 1)])[
        ((none, 1) :: body ++ [(none, 1)]).length - 1]'(by simp) = (none, 1) := by
      have h1 : (((none, 1) :: body) ++ [(none, 1)])[
          (((none, 1) :: body) ++ [(none, 1)]).length - 1]'(by simp) = (none, 1) := by
        rw [List.getElem_append_right (by simp)]
        simp
      simpa only [List.cons_append] using h1
    have hget' : (rle (sentinelize S))[(rle (sentinelize S)).length - 1]'(by omega) =
        (none, 1) := by
      simpa only [hr] using hget
    rw [hget']

/-! ### Observation 1 (`obs:M4_count`, `main.tex:424-432`) and Lemma 6 (`lem:M4toBridges`) -/

private theorem getElem_rle_bridgeFromRuns {β : Type*} [DecidableEq β] {ts : List (β × ℕ)}
    (ht : IsValidRLE ts) {idx L : ℕ} (h2 : 2 ≤ L) (hlen : idx + L ≤ ts.length) :
    ∃ hlen_w : (rle (bridgeFromRuns ts idx L)).length = L,
      ((rle (bridgeFromRuns ts idx L))[0]'(by omega) = (ts[idx].1, 1)) ∧
      (∀ k, 1 ≤ k → ∀ (hk : k + 1 < L),
        (rle (bridgeFromRuns ts idx L))[k]'(by omega) = ts[idx + k]'(by omega)) ∧
      ((rle (bridgeFromRuns ts idx L))[L - 1]'(by omega) = (ts[idx + L - 1].1, 1)) := by
  have hprops := isBridge_bridgeFromRuns ht h2 hlen
  have hr := rle_bridgeFromRuns ht h2 hlen
  have hlen_w : (rle (bridgeFromRuns ts idx L)).length = L := hprops.2.1
  have hmid_len : (listSlice ts (idx + 1) (idx + L - 1)).length = L - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  refine ⟨hlen_w, ?_, ?_, ?_⟩
  · simp [hr]
  · intro k hk1 hk2
    cases k with
    | zero => omega
    | succ k' =>
      have h1 : (((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1)) ++
          [(ts[idx + L - 1].1, 1)])[k' + 1]'(by simp [hmid_len]; omega) =
          ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1))[k' + 1]'(by
            simp [hmid_len]; omega) :=
        List.getElem_append_left (by simp [hmid_len]; omega)
      have h2' : ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1) ++
          [(ts[idx + L - 1].1, 1)])[k' + 1]'(by simp [hmid_len]; omega) =
          ts[idx + (k' + 1)]'(by omega) := by
        have h1' : ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1) ++
            [(ts[idx + L - 1].1, 1)])[k' + 1]'(by simp [hmid_len]; omega) =
            ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1))[k' + 1]'(by
              simp [hmid_len]; omega) := by
          simpa only [List.cons_append] using h1
        rw [h1', List.getElem_cons_succ, getElem_listSlice _ _ _ _ (by omega)]
        congr 1; omega
      simpa only [hr] using h2'
  · have h1 : (((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1)) ++
        [(ts[idx + L - 1].1, 1)])[L - 1]'(by simp [hmid_len]; omega) =
        (ts[idx + L - 1].1, 1) := by
      rw [List.getElem_append_right (by simp [hmid_len]; omega)]
      simp [hmid_len]
    have h2' : ((ts[idx].1, 1) :: listSlice ts (idx + 1) (idx + L - 1) ++
        [(ts[idx + L - 1].1, 1)])[L - 1]'(by simp [hmid_len]; omega) =
        (ts[idx + L - 1].1, 1) := by
      simpa only [List.cons_append] using h1
    simpa only [hr] using h2'

private theorem obs_M4_left_bridge {S z : List α} (hS_ne : S ≠ [])
    (hr4 : 4 ≤ rleSize z) (hbr : IsBridge z) (htl_inf : z.tail <:+: S) :
    ∃ w₁ : List (Option α),
      w₁ ∈ K1 S (shrinkBridgeOnce (z.map some)) ∧
      rleSize w₁ = rleSize z ∧
      (rle w₁).drop (rleSize z - 2) = (rle (z.map some)).drop (rleSize z - 2) := by
  obtain ⟨hr2, hfirst, hlast⟩ := isBridge_iff_rle.mp hbr
  set L := rleSize z with hL_def
  have hL4 : 4 ≤ L := hr4
  have hrlen : (rle z).length = L := rfl
  have hrtail : rle z.tail = (rle z).tail := rle_tail_of_first_one (by omega) hfirst
  obtain ⟨hT3, hT_first, -⟩ := rle_sentinelize_head_last hS_ne
  set T := sentinelize S with hT_def
  have hvalT := isValidRLE_rle T
  have hzm_len : (rle (z.map some)).length = L := by rw [rle_map_some, List.length_map, hrlen]
  have htl_T : expandRLE (rle (z.tail.map some)) <:+: expandRLE (rle T) := by
    rw [expandRLE_rle, expandRLE_rle]
    exact map_some_isInfix_sentinelize_iff.mpr htl_inf
  have htl_len : (rle (z.tail.map some)).length = L - 1 := by
    rw [rle_map_some, List.length_map, hrtail, List.length_tail, hrlen]
  obtain ⟨idx₁, hlen₁, -, hch₁, hmid₁, hlast_ch₁, -⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle _) hvalT (by omega)).mp htl_T
  have htl_get : ∀ j (hj : j < L - 1),
      (rle (z.tail.map some))[j]'(by omega) = (rle (z.map some))[j + 1]'(by omega) := by
    intro j hj
    simp only [rle_map_some, hrtail, List.getElem_map, List.getElem_tail]
  have hzm_get : ∀ j (hj : j < L),
      (rle (z.map some))[j]'(by omega) =
        (some ((rle z)[j]'(by omega)).1, ((rle z)[j]'(by omega)).2) := by
    intro j hj
    simp only [rle_map_some, List.getElem_map]
  have hidx1_pos : 1 ≤ idx₁ := by
    by_contra h0
    have hidx0 : idx₁ = 0 := by omega
    subst hidx0
    have h0' := htl_get 0 (by omega)
    have hzm1 := hzm_get 1 (by omega)
    rw [h0', hzm1] at hch₁
    exact absurd (hT_first.symm.trans hch₁) (by simp)
  set w₁ := bridgeFromRuns (rle T) (idx₁ - 1) L with hw1_def
  have hw1_props := isBridge_bridgeFromRuns hvalT (idx := idx₁ - 1) (len := L) (by omega) (by omega)
  obtain ⟨hw1_len0, -, hw1_get_mid, hw1_get_last⟩ :=
    getElem_rle_bridgeFromRuns hvalT (idx := idx₁ - 1) (L := L) (by omega) (by omega)
  have hw1_inf : w₁ <:+: T := by simpa only [expandRLE_rle] using hw1_props.2.2
  have hw1_sz : rleSize w₁ = L := hw1_props.2.1
  have hw1_len : (rle w₁).length = L := hw1_sz
  have hw1_k_eq : ∀ k, 2 ≤ k → ∀ (hk : k < L),
      (rle w₁)[k]'(by omega) = (rle (z.map some))[k]'(by omega) := by
    intro k hk2 hkL
    by_cases hkl : k = L - 1
    · subst hkl
      rw [hw1_get_last]
      have hidx_eq : (rle T)[idx₁ - 1 + L - 1]'(by omega) =
          (rle T)[idx₁ + ((rle (z.tail.map some)).length - 1)]'(by omega) := by congr 1; omega
      have htl_l := htl_get (L - 2) (by omega)
      have htl_l' : (rle (z.tail.map some))[(rle (z.tail.map some)).length - 1]'(by omega) =
          (rle (z.map some))[L - 1]'(by omega) := by
        have : (rle (z.tail.map some))[(rle (z.tail.map some)).length - 1]'(by omega) =
            (rle (z.tail.map some))[L - 2]'(by omega) := by congr 1; omega
        rw [this, htl_l]; congr 1; omega
      ext
      · rw [hidx_eq, hlast_ch₁, htl_l']
      · rw [hzm_get (L - 1) (by omega)]; exact hlast.symm
    · rw [hw1_get_mid k (by omega) (by omega)]
      have hmid := hmid₁ (k - 1) (by omega) (by omega)
      have hidx_eq : (rle T)[idx₁ - 1 + k]'(by omega) =
          (rle T)[idx₁ + (k - 1)]'(by omega) := by congr 1; omega
      rw [hidx_eq, hmid, htl_get (k - 1) (by omega)]
      congr 1; omega
  have hw1_ch1 : ((rle w₁)[1]'(by omega)).1 = ((rle (z.map some))[1]'(by omega)).1 := by
    rw [hw1_get_mid 1 (le_refl 1) (by omega)]
    have hidx_eq : (rle T)[idx₁ - 1 + 1]'(by omega) = (rle T)[idx₁]'(by omega) := by congr 1; omega
    rw [hidx_eq, hch₁, htl_get 0 (by omega)]
  have hzm_sz4 : 4 ≤ rleSize (z.map some) := by rw [rleSize_map_some]; exact hL4
  have hw1_shrink : shrinkBridgeOnce w₁ = shrinkBridgeOnce (z.map some) := by
    rw [← expandRLE_rle (shrinkBridgeOnce w₁), ← expandRLE_rle (shrinkBridgeOnce (z.map some))]
    congr 1
    rw [rle_shrinkBridgeOnce (by omega : 4 ≤ rleSize w₁), rle_shrinkBridgeOnce hzm_sz4]
    have hslice : listSlice (rle w₁) 2 ((rle w₁).length - 2) =
        listSlice (rle (z.map some)) 2 ((rle (z.map some)).length - 2) := by
      refine List.ext_getElem
        (by rw [length_listSlice _ (by omega), length_listSlice _ (by omega)]; omega)
        fun j hj₁ hj₂ => ?_
      have hj_lt : j < L - 4 := by rw [length_listSlice _ (by omega)] at hj₁; omega
      rw [getElem_listSlice _ _ _ _ (by omega), getElem_listSlice _ _ _ _ (by omega)]
      exact hw1_k_eq (2 + j) (by omega) (by omega)
    have hlast_eq : ((rle w₁)[(rle w₁).length - 2]'(by omega)).1 =
        ((rle (z.map some))[(rle (z.map some)).length - 2]'(by omega)).1 := by
      have h1 : (rle w₁)[(rle w₁).length - 2]'(by omega) = (rle w₁)[L - 2]'(by omega) := by
        congr 1; omega
      have h2 : (rle (z.map some))[(rle (z.map some)).length - 2]'(by omega) =
          (rle (z.map some))[L - 2]'(by omega) := by congr 1; omega
      rw [h1, h2, hw1_k_eq (L - 2) (by omega) (by omega)]
    rw [hw1_ch1, hslice, hlast_eq]
  have hdrop : (rle w₁).drop (L - 2) = (rle (z.map some)).drop (L - 2) := by
    refine List.ext_getElem (by simp [hw1_len, hzm_len]) fun j hj₁ hj₂ => ?_
    rw [List.getElem_drop, List.getElem_drop]
    have hj_lt : L - 2 + j < L := by simp [hw1_len] at hj₁; omega
    exact hw1_k_eq (L - 2 + j) (by omega) hj_lt
  exact ⟨w₁, mem_K1_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hw1_inf, hw1_props.1⟩, hw1_shrink⟩,
    hw1_sz, hdrop⟩

private theorem obs_M4_right_bridge {S z : List α} (hS_ne : S ≠ [])
    (hr4 : 4 ≤ rleSize z) (hbr : IsBridge z) (hdl_inf : z.dropLast <:+: S) :
    ∃ w₂ : List (Option α),
      w₂ ∈ K1 S (shrinkBridgeOnce (z.map some)) ∧
      rleSize w₂ = rleSize z ∧
      (rle w₂).take (rleSize z - 2) = (rle (z.map some)).take (rleSize z - 2) := by
  obtain ⟨hr2, hfirst, hlast⟩ := isBridge_iff_rle.mp hbr
  set L := rleSize z with hL_def
  have hL4 : 4 ≤ L := hr4
  have hrlen : (rle z).length = L := rfl
  have hrdl : rle z.dropLast = (rle z).dropLast := rle_dropLast_of_last_one (by omega) hlast
  obtain ⟨hT3, -, hT_last⟩ := rle_sentinelize_head_last hS_ne
  set T := sentinelize S with hT_def
  have hvalT := isValidRLE_rle T
  have hzm_len : (rle (z.map some)).length = L := by rw [rle_map_some, List.length_map, hrlen]
  have hdl_T : expandRLE (rle (z.dropLast.map some)) <:+: expandRLE (rle T) := by
    rw [expandRLE_rle, expandRLE_rle]
    exact map_some_isInfix_sentinelize_iff.mpr hdl_inf
  have hdl_len : (rle (z.dropLast.map some)).length = L - 1 := by
    rw [rle_map_some, List.length_map, hrdl, List.length_dropLast, hrlen]
  obtain ⟨idx₂, hlen₂, -, hch₂, hmid₂, hlast_ch₂, -⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle _) hvalT (by omega)).mp hdl_T
  have hdl_get : ∀ j (hj : j < L - 1),
      (rle (z.dropLast.map some))[j]'(by omega) = (rle (z.map some))[j]'(by omega) := by
    intro j hj
    simp only [rle_map_some, hrdl, List.getElem_map, List.getElem_dropLast]
  have hzm_get : ∀ j (hj : j < L),
      (rle (z.map some))[j]'(by omega) =
        (some ((rle z)[j]'(by omega)).1, ((rle z)[j]'(by omega)).2) := by
    intro j hj
    simp only [rle_map_some, List.getElem_map]
  have hidx2_lt : idx₂ + L ≤ (rle T).length := by
    by_contra hge
    have heq_end : idx₂ + ((rle (z.dropLast.map some)).length - 1) = (rle T).length - 1 := by omega
    have hget_end : (rle T)[idx₂ + ((rle (z.dropLast.map some)).length - 1)]'(by omega) =
        (rle T)[(rle T).length - 1]'(by omega) := by congr 1
    rw [hget_end] at hlast_ch₂
    have hl := hdl_get (L - 2) (by omega)
    have hl' : (rle (z.dropLast.map some))[(rle (z.dropLast.map some)).length - 1]'(by omega) =
        (rle (z.map some))[L - 2]'(by omega) := by
      have : (rle (z.dropLast.map some))[(rle (z.dropLast.map some)).length - 1]'(by omega) =
          (rle (z.dropLast.map some))[L - 2]'(by omega) := by congr 1; omega
      rw [this, hl]
    rw [hl', hzm_get (L - 2) (by omega)] at hlast_ch₂
    exact absurd (hT_last.symm.trans hlast_ch₂) (by simp)
  set w₂ := bridgeFromRuns (rle T) idx₂ L with hw2_def
  have hw2_props := isBridge_bridgeFromRuns hvalT (idx := idx₂) (len := L) (by omega) hidx2_lt
  obtain ⟨hw2_len0, hw2_get_zero, hw2_get_mid, -⟩ :=
    getElem_rle_bridgeFromRuns hvalT (idx := idx₂) (L := L) (by omega) hidx2_lt
  have hw2_inf : w₂ <:+: T := by simpa only [expandRLE_rle] using hw2_props.2.2
  have hw2_sz : rleSize w₂ = L := hw2_props.2.1
  have hw2_len : (rle w₂).length = L := hw2_sz
  have hw2_k_eq : ∀ k (hk : k < L - 2),
      (rle w₂)[k]'(by omega) = (rle (z.map some))[k]'(by omega) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [hw2_get_zero]
      ext
      · rw [hch₂, hdl_get 0 (by omega)]
      · rw [hzm_get 0 (by omega)]; exact hfirst.symm
    · rw [hw2_get_mid k (by omega) (by omega)]
      have hmid := hmid₂ k (by omega) (by omega)
      rw [hmid, hdl_get k (by omega)]
  have hw2_ch_last2 : ((rle w₂)[L - 2]'(by omega)).1 =
      ((rle (z.map some))[L - 2]'(by omega)).1 := by
    rw [hw2_get_mid (L - 2) (by omega) (by omega)]
    have hidx_eq : (rle T)[idx₂ + (L - 2)]'(by omega) =
        (rle T)[idx₂ + ((rle (z.dropLast.map some)).length - 1)]'(by omega) := by congr 1; omega
    have hl := hdl_get (L - 2) (by omega)
    have hl' : (rle (z.dropLast.map some))[(rle (z.dropLast.map some)).length - 1]'(by omega) =
        (rle (z.map some))[L - 2]'(by omega) := by
      have : (rle (z.dropLast.map some))[(rle (z.dropLast.map some)).length - 1]'(by omega) =
          (rle (z.dropLast.map some))[L - 2]'(by omega) := by congr 1; omega
      rw [this, hl]
    rw [hidx_eq, hlast_ch₂, hl']
  have hzm_sz4 : 4 ≤ rleSize (z.map some) := by rw [rleSize_map_some]; exact hL4
  have hw2_shrink : shrinkBridgeOnce w₂ = shrinkBridgeOnce (z.map some) := by
    rw [← expandRLE_rle (shrinkBridgeOnce w₂), ← expandRLE_rle (shrinkBridgeOnce (z.map some))]
    congr 1
    rw [rle_shrinkBridgeOnce (by omega : 4 ≤ rleSize w₂), rle_shrinkBridgeOnce hzm_sz4]
    have hch1_eq : ((rle w₂)[1]'(by omega)).1 = ((rle (z.map some))[1]'(by omega)).1 := by
      rw [hw2_k_eq 1 (by omega)]
    have hslice : listSlice (rle w₂) 2 ((rle w₂).length - 2) =
        listSlice (rle (z.map some)) 2 ((rle (z.map some)).length - 2) := by
      refine List.ext_getElem
        (by rw [length_listSlice _ (by omega), length_listSlice _ (by omega)]; omega)
        fun j hj₁ hj₂ => ?_
      have hj_lt : j < L - 4 := by rw [length_listSlice _ (by omega)] at hj₁; omega
      rw [getElem_listSlice _ _ _ _ (by omega), getElem_listSlice _ _ _ _ (by omega)]
      exact hw2_k_eq (2 + j) (by omega)
    have hlast_eq : ((rle w₂)[(rle w₂).length - 2]'(by omega)).1 =
        ((rle (z.map some))[(rle (z.map some)).length - 2]'(by omega)).1 := by
      have h1 : (rle w₂)[(rle w₂).length - 2]'(by omega) = (rle w₂)[L - 2]'(by omega) := by
        congr 1; omega
      have h2 : (rle (z.map some))[(rle (z.map some)).length - 2]'(by omega) =
          (rle (z.map some))[L - 2]'(by omega) := by congr 1; omega
      rw [h1, h2, hw2_ch_last2]
    rw [hch1_eq, hslice, hlast_eq]
  have htake : (rle w₂).take (L - 2) = (rle (z.map some)).take (L - 2) := by
    refine List.ext_getElem (by simp [hw2_len, hzm_len]) fun j hj₁ hj₂ => ?_
    rw [List.getElem_take, List.getElem_take]
    have hj_lt : j < L - 2 := by simp [hw2_len] at hj₁; omega
    exact hw2_k_eq j hj_lt
  exact ⟨w₂, mem_K1_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hw2_inf, hw2_props.1⟩, hw2_shrink⟩,
    hw2_sz, htake⟩

/-- **Observation 1** (`obs:M4_count`, `main.tex:424-432`): every type-4 MAW `z ∈ ℳ₄(S)` induces
two distinct bridges `w₁, w₂ ∈ K(z^(1))` of RLE size `R(z)` whose RLE slices determine `z` via
`rle (z.map some) = (rle w₂).take (R(z) - 2) ++ (rle w₁).drop (R(z) - 2)`. -/
theorem obs_M4_count [Fintype α] {S z : List α} (hz : z ∈ M4 S) :
    ∃ w₁ w₂ : List (Option α),
      w₁ ∈ K1 S (shrinkBridgeOnce (z.map some)) ∧
      w₂ ∈ K1 S (shrinkBridgeOnce (z.map some)) ∧
      w₁ ≠ w₂ ∧
      rleSize w₁ = rleSize z ∧
      rleSize w₂ = rleSize z ∧
      rle (z.map some) = (rle w₂).take (rleSize z - 2) ++ (rle w₁).drop (rleSize z - 2) := by
  obtain ⟨hmaw, ht4⟩ := mem_M4_iff.mp hz
  obtain ⟨hr4, hbr⟩ := isType4_iff.mp ht4
  have htl_inf : z.tail <:+: S := (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
  have hdl_inf : z.dropLast <:+: S := (isMAW_iff_dropLast_tail.mp hmaw).2.2.1
  have hS_ne : S ≠ [] := by
    intro hS; subst hS
    have hnil := List.eq_nil_of_infix_nil htl_inf
    have hlen_z : 4 ≤ z.length := le_trans hr4 (rleSize_le_length z)
    have : z.tail.length = z.length - 1 := List.length_tail
    rw [hnil] at this; simp at this; omega
  obtain ⟨w₁, hw₁, hsz₁, hdrop₁⟩ := obs_M4_left_bridge hS_ne hr4 hbr htl_inf
  obtain ⟨w₂, hw₂, hsz₂, htake₂⟩ := obs_M4_right_bridge hS_ne hr4 hbr hdl_inf
  have hrecon :
      rle (z.map some) = (rle w₂).take (rleSize z - 2) ++ (rle w₁).drop (rleSize z - 2) := by
    rw [htake₂, hdrop₁, List.take_append_drop]
  have hne : w₁ ≠ w₂ := by
    intro heq
    have hr_eq : rle (z.map some) = rle w₁ := by
      rw [hrecon, ← heq, List.take_append_drop]
    have hz_eq : z.map some = w₁ := by
      rw [← expandRLE_rle (z.map some), hr_eq, expandRLE_rle]
    have hw1_inf : w₁ <:+: sentinelize S := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hw₁).1).1
    have hz_inf : z <:+: S := map_some_isInfix_sentinelize_iff.mp (hz_eq ▸ hw1_inf)
    exact hmaw.not_infix hz_inf
  exact ⟨w₁, w₂, hw₁, hw₂, hne, hsz₁, hsz₂, hrecon⟩

/-- **Lemma 6** (`lem:M4toBridges`, `main.tex:434-450`): for any bridge `w`, the number of type-4
MAWs `z ∈ ℳ₄(S)` with `z^(1) = w` is at most `|K(w)| (|K(w)| - 1)`. -/
theorem card_M4_fiber_le [Fintype α] (S : List α) (w : List (Option α)) :
    ((M4 S).filter fun z => shrinkBridgeOnce (z.map some) = w).card ≤
      (K1 S w).card * ((K1 S w).card - 1) := by
  classical
  set F := (M4 S).filter fun z => shrinkBridgeOnce (z.map some) = w
  rcases F.eq_empty_or_nonempty with hemp | ⟨z₀, hz₀⟩
  · simp [hemp]
  · obtain ⟨hz₀M4, hz₀w⟩ := Finset.mem_filter.mp hz₀
    obtain ⟨w₁₀, _, hw₁₀, _, _, _, _, _⟩ := obs_M4_count hz₀M4
    choose f₁ f₂ hf₁ hf₂ hne hlen₁ hlen₂ hrecon using fun z (hz : z ∈ M4 S) => obs_M4_count hz
    have hinj : F.card ≤ (K1 S w).offDiag.card := by
      refine Finset.card_le_card_of_injOn
        (fun z => if h : z ∈ F then (f₁ z (Finset.mem_filter.mp h).1,
          f₂ z (Finset.mem_filter.mp h).1) else (w₁₀, w₁₀)) ?_ ?_
      · intro z hz
        rw [Finset.mem_coe] at hz ⊢
        simp only [hz, ↓reduceDIte, Finset.mem_offDiag]
        obtain ⟨hzM4, hzw⟩ := Finset.mem_filter.mp hz
        exact ⟨hzw ▸ hf₁ z hzM4, hzw ▸ hf₂ z hzM4, hne z hzM4⟩
      · intro z₁ hz₁ z₂ hz₂ heq
        rw [Finset.mem_coe] at hz₁ hz₂
        simp only [hz₁, hz₂, ↓reduceDIte, Prod.mk.injEq] at heq
        obtain ⟨hz₁M4, -⟩ := Finset.mem_filter.mp hz₁
        obtain ⟨hz₂M4, -⟩ := Finset.mem_filter.mp hz₂
        have hsz : rleSize z₁ = rleSize z₂ := by
          rw [← hlen₁ z₁ hz₁M4, heq.1, hlen₁ z₂ hz₂M4]
        have hr_eq : rle (z₁.map some) = rle (z₂.map some) := by
          rw [hrecon z₁ hz₁M4, hrecon z₂ hz₂M4, heq.1, heq.2, hsz]
        have hmap_eq : z₁.map some = z₂.map some := by
          rw [← expandRLE_rle (z₁.map some), hr_eq, expandRLE_rle]
        exact List.map_injective_iff.mpr (Option.some_injective α) hmap_eq
    have hoff : (K1 S w).offDiag.card = (K1 S w).card * ((K1 S w).card - 1) := by
      rw [Finset.offDiag_card]
      cases h : (K1 S w).card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    omega

/-! ### Lemma 7 (`lem:boundByX`, `main.tex:483-498`) -/

private theorem rleSize_le_of_mem_bridgeSubstrings {S : List α} {w : List (Option α)}
    (hw : w ∈ bridgeSubstrings S) : rleSize w ≤ rleSize (sentinelize S) := by
  obtain ⟨hinf, hbr⟩ := mem_bridgeSubstrings_iff.mp hw
  have h2 : 2 ≤ (rle w).length := (isBridge_iff_rle.mp hbr).1
  have hinf' : expandRLE (rle w) <:+: expandRLE (rle (sentinelize S)) := by
    simpa only [expandRLE_rle] using hinf
  obtain ⟨idx, hlen, -, -, -, -, -⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle w) (isValidRLE_rle (sentinelize S)) h2).mp hinf'
  rw [rleSize_eq_length_rle, rleSize_eq_length_rle]
  omega

/-- **Lemma 7** (`lem:boundByX`, `main.tex:483-498`): exact tree decomposition of `𝒳` over root
bridges `w ∈ B₂ ∪ B₃` and depth `i ∈ [1, ⌊m_T/2⌋ - 1]` where `m_T = R(sentinelize S)`. -/
theorem XVal_eq_sum (S : List α) :
    XVal S =
      ∑ w ∈ bridgeSubstringsOfSize S 2 ∪ bridgeSubstringsOfSize S 3,
        ((K1 S w).card +
          ∑ i ∈ Finset.Icc 1 (rleSize (sentinelize S) / 2 - 1),
            ∑ z ∈ KPlus S i w, (K1 S z).card) := by
  set B23 := bridgeSubstringsOfSize S 2 ∪ bridgeSubstringsOfSize S 3
  set D := Finset.Icc 1 (rleSize (sentinelize S) / 2 - 1)
  have hB23_sub : B23 ⊆ WSet S := by
    intro w hw
    rcases Finset.mem_union.mp hw with h2 | h3
    · obtain ⟨hinf, hbr, hsz⟩ := mem_bridgeSubstringsOfSize_iff.mp h2
      exact mem_WSet_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hinf, hbr⟩, Or.inr (Or.inl hsz)⟩
    · obtain ⟨hinf, hbr, hsz⟩ := mem_bridgeSubstringsOfSize_iff.mp h3
      exact mem_WSet_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hinf, hbr⟩, Or.inr (Or.inr hsz)⟩
  have hKPlus_sub : ∀ w ∈ B23, ∀ i ∈ D, KPlus S i w ⊆ WSet S := by
    intro w _ i _ z hz
    obtain ⟨hzK, h2⟩ := mem_KPlus_iff.mp hz
    exact mem_WSet_iff.mpr ⟨(mem_KSet_iff.mp hzK).1, Or.inl h2⟩
  have hKPlus_disj_B23 : Disjoint B23 (B23.biUnion fun w => D.biUnion fun i => KPlus S i w) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_biUnion] at hz2
    obtain ⟨w, hwB, i, hiD, hzK⟩ := hz2
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hiD).1
    obtain ⟨hzB, hsh⟩ := mem_KSet_iff.mp (mem_KPlus_iff.mp hzK).1
    have hbr_w : IsBridge w := by
      rcases Finset.mem_union.mp hwB with h2 | h3
      · exact (mem_bridgeSubstringsOfSize_iff.mp h2).2.1
      · exact (mem_bridgeSubstringsOfSize_iff.mp h3).2.1
    have hbr_z : IsBridge z := (mem_bridgeSubstrings_iff.mp hzB).2
    have hsz := rleSize_of_isBridge_shrinkBridge hbr_z (hsh ▸ hbr_w)
    rcases Finset.mem_union.mp hz1 with h2 | h3
    · have := (mem_bridgeSubstringsOfSize_iff.mp h2).2.2; omega
    · have := (mem_bridgeSubstringsOfSize_iff.mp h3).2.2; omega
  have hW_eq : WSet S = B23 ∪ B23.biUnion fun w => D.biUnion fun i => KPlus S i w := by
    ext z
    constructor
    · intro hz
      obtain ⟨hzB, hcase⟩ := mem_WSet_iff.mp hz
      obtain ⟨hz_inf, hz_br⟩ := mem_bridgeSubstrings_iff.mp hzB
      rw [Finset.mem_union]
      by_cases hle3 : rleSize z = 2 ∨ rleSize z = 3
      · left
        rcases hle3 with h2 | h3
        · exact Finset.mem_union_left _ (mem_bridgeSubstringsOfSize_iff.mpr ⟨hz_inf, hz_br, h2⟩)
        · exact Finset.mem_union_right _ (mem_bridgeSubstringsOfSize_iff.mpr ⟨hz_inf, hz_br, h3⟩)
      · right
        have h2K : 2 ≤ (K1 S z).card := by
          rcases hcase with h | h | h
          · exact h
          · exact absurd (Or.inl h) hle3
          · exact absurd (Or.inr h) hle3
        have hz4 : 4 ≤ rleSize z := by
          have := (isBridge_iff_rle.mp hz_br).1
          simp only [rleSize_eq_length_rle] at hle3 ⊢; omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (K1 S z).card)
        obtain ⟨hxB, hx_sh⟩ := mem_K1_iff.mp hx
        have hx_le := rleSize_le_of_mem_bridgeSubstrings hxB
        have hx_sz := rleSize_of_isBridge_shrinkBridge (t := 1)
          (mem_bridgeSubstrings_iff.mp hxB).2
          (by rw [shrinkBridge_succ, shrinkBridge_zero, hx_sh]; exact hz_br)
        rw [shrinkBridge_succ, shrinkBridge_zero, hx_sh] at hx_sz
        have hzm : rleSize z + 2 ≤ rleSize (sentinelize S) := by omega
        set i := (rleSize z - 2) / 2
        set w := shrinkBridge i z
        have hiD : i ∈ D := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        obtain ⟨hw_br, hw_sz, hw_inf⟩ := shrinkBridge_props (t := i) (by omega) hz_br
        have hw_sz' : rleSize w = rleSize z - 2 * i := hw_sz
        have hwB : w ∈ B23 := by
          have hpar : rleSize w = 2 ∨ rleSize w = 3 := by omega
          rcases hpar with h2 | h3
          · exact Finset.mem_union_left _
              (mem_bridgeSubstringsOfSize_iff.mpr ⟨hw_inf.trans hz_inf, hw_br, h2⟩)
          · exact Finset.mem_union_right _
              (mem_bridgeSubstringsOfSize_iff.mpr ⟨hw_inf.trans hz_inf, hw_br, h3⟩)
        simp only [Finset.mem_biUnion]
        exact ⟨w, hwB, i, hiD, mem_KPlus_iff.mpr ⟨mem_KSet_iff.mpr ⟨hzB, rfl⟩, h2K⟩⟩
    · intro hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hB23_sub h1
      · simp only [Finset.mem_biUnion] at h2
        obtain ⟨w, hw, i, hi, hzK⟩ := h2
        exact hKPlus_sub w hw i hi hzK
  have hdisj_w : (B23 : Set _).PairwiseDisjoint
      (fun w => D.biUnion fun i => KPlus S i w) := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Finset.mem_biUnion] at hz₁ hz₂
    obtain ⟨i₁, -, hz₁K⟩ := hz₁
    obtain ⟨i₂, -, hz₂K⟩ := hz₂
    obtain ⟨hzB, hsh₁⟩ := mem_KSet_iff.mp (mem_KPlus_iff.mp hz₁K).1
    obtain ⟨-, hsh₂⟩ := mem_KSet_iff.mp (mem_KPlus_iff.mp hz₂K).1
    have hbr_z := (mem_bridgeSubstrings_iff.mp hzB).2
    have hw₁_info : IsBridge w₁ ∧ (rleSize w₁ = 2 ∨ rleSize w₁ = 3) := by
      rcases Finset.mem_union.mp hw₁ with h | h
      · exact ⟨(mem_bridgeSubstringsOfSize_iff.mp h).2.1,
          Or.inl (mem_bridgeSubstringsOfSize_iff.mp h).2.2⟩
      · exact ⟨(mem_bridgeSubstringsOfSize_iff.mp h).2.1,
          Or.inr (mem_bridgeSubstringsOfSize_iff.mp h).2.2⟩
    have hw₂_info : IsBridge w₂ ∧ (rleSize w₂ = 2 ∨ rleSize w₂ = 3) := by
      rcases Finset.mem_union.mp hw₂ with h | h
      · exact ⟨(mem_bridgeSubstringsOfSize_iff.mp h).2.1,
          Or.inl (mem_bridgeSubstringsOfSize_iff.mp h).2.2⟩
      · exact ⟨(mem_bridgeSubstringsOfSize_iff.mp h).2.1,
          Or.inr (mem_bridgeSubstringsOfSize_iff.mp h).2.2⟩
    have hs1 := rleSize_of_isBridge_shrinkBridge hbr_z (hsh₁ ▸ hw₁_info.1)
    have hs2 := rleSize_of_isBridge_shrinkBridge hbr_z (hsh₂ ▸ hw₂_info.1)
    rw [hsh₁] at hs1; rw [hsh₂] at hs2
    have hi_eq : i₁ = i₂ := by omega
    subst hi_eq
    exact hne (hsh₁.symm.trans hsh₂)
  have hdisj_i : ∀ w ∈ B23, (D : Set _).PairwiseDisjoint (fun i => KPlus S i w) := by
    intro w hw i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨hzB, hsh₁⟩ := mem_KSet_iff.mp (mem_KPlus_iff.mp hz₁).1
    obtain ⟨-, hsh₂⟩ := mem_KSet_iff.mp (mem_KPlus_iff.mp hz₂).1
    have hbr_z := (mem_bridgeSubstrings_iff.mp hzB).2
    have hbr_w : IsBridge w := by
      rcases Finset.mem_union.mp hw with h | h
      · exact (mem_bridgeSubstringsOfSize_iff.mp h).2.1
      · exact (mem_bridgeSubstringsOfSize_iff.mp h).2.1
    have hs1 := rleSize_of_isBridge_shrinkBridge hbr_z (hsh₁ ▸ hbr_w)
    have hs2 := rleSize_of_isBridge_shrinkBridge hbr_z (hsh₂ ▸ hbr_w)
    rw [hsh₁] at hs1; rw [hsh₂] at hs2
    exact hne (by omega)
  rw [XVal, hW_eq, Finset.sum_union hKPlus_disj_B23, Finset.sum_biUnion hdisj_w,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [Finset.sum_biUnion (hdisj_i w hw)]

/-! ### Observation 2 (`occur_kwsize`, `main.tex:504-510`) -/

private theorem K1_occ_image_subset {S : List α} {w : List (Option α)}
    (hw : w ∈ bridgeSubstrings S) :
    (K1 S w).biUnion (fun z => (bridgeRunIdxs z (sentinelize S)).image (· + 1)) ⊆
      bridgeRunIdxs w (sentinelize S) := by
  intro idx hidx
  simp only [Finset.mem_biUnion, Finset.mem_image] at hidx
  obtain ⟨z, hzK, j, hj, rfl⟩ := hidx
  obtain ⟨hzB, hsh⟩ := mem_K1_iff.mp hzK
  have hbr_w := (mem_bridgeSubstrings_iff.mp hw).2
  have hbr_z := (mem_bridgeSubstrings_iff.mp hzB).2
  have hsz := rleSize_of_isBridge_shrinkBridge (t := 1) hbr_z
    (by rw [shrinkBridge_succ, shrinkBridge_zero, hsh]; exact hbr_w)
  have hsz_z : rleSize z = rleSize w + 2 := by
    rw [shrinkBridge_succ, shrinkBridge_zero, hsh] at hsz; omega
  have h2w : 2 ≤ rleSize w := (isBridge_iff_rle.mp hbr_w).1
  have hz_eq : z = bridgeFromRuns (rle (sentinelize S)) j (rleSize w + 2) := by
    simpa only [hsz_z] using eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr_z hj
  have hlen_j : j + (rleSize w + 2) ≤ (rle (sentinelize S)).length := by
    have hmem := ((mem_bridgeRunIdxs_iff (isBridge_iff_rle.mp hbr_z).1).mp hj).1
    have : (rle z).length = rleSize w + 2 := hsz_z
    omega
  have hsh_br := shrinkBridgeOnce_bridgeFromRuns (isValidRLE_rle (sentinelize S)) h2w hlen_j
  have hw_eq : w = bridgeFromRuns (rle (sentinelize S)) (j + 1) (rleSize w) := by
    conv_lhs => rw [← hsh, hz_eq]
    exact hsh_br
  rw [hw_eq]
  exact mem_bridgeRunIdxs_bridgeFromRuns h2w (by omega)

private theorem K1_occ_image_disjoint {S : List α} {w : List (Option α)}
    (hw : w ∈ bridgeSubstrings S) :
    ((K1 S w : Set _)).PairwiseDisjoint
      (fun z => (bridgeRunIdxs z (sentinelize S)).image (· + 1)) := by
  intro z₁ hz₁ z₂ hz₂ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro idx h₁ h₂
  simp only [Finset.mem_image] at h₁ h₂
  obtain ⟨j₁, hj₁, rfl⟩ := h₁
  obtain ⟨j₂, hj₂, heq⟩ := h₂
  have hj_eq : j₁ = j₂ := by omega
  subst hj_eq
  obtain ⟨hz₁B, hsh₁⟩ := mem_K1_iff.mp hz₁
  obtain ⟨hz₂B, hsh₂⟩ := mem_K1_iff.mp hz₂
  have hbr_w := (mem_bridgeSubstrings_iff.mp hw).2
  have hbr_z₁ := (mem_bridgeSubstrings_iff.mp hz₁B).2
  have hbr_z₂ := (mem_bridgeSubstrings_iff.mp hz₂B).2
  have hs1 := rleSize_of_isBridge_shrinkBridge (t := 1) hbr_z₁
    (by rw [shrinkBridge_succ, shrinkBridge_zero, hsh₁]; exact hbr_w)
  have hs2 := rleSize_of_isBridge_shrinkBridge (t := 1) hbr_z₂
    (by rw [shrinkBridge_succ, shrinkBridge_zero, hsh₂]; exact hbr_w)
  rw [shrinkBridge_succ, shrinkBridge_zero, hsh₁] at hs1
  rw [shrinkBridge_succ, shrinkBridge_zero, hsh₂] at hs2
  have hsz_eq : rleSize z₁ = rleSize z₂ := by omega
  have eq1 := eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr_z₁ hj₁
  have eq2 := eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr_z₂ hj₂
  exact hne (by rw [eq1, eq2, hsz_eq])

/-- For any bridge substring `w ∈ ℬ` (with or without `$`), `∑_{z ∈ K(w)} #z ≤ #w`. -/
theorem sum_K1_countOcc_le {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S) :
    ∑ z ∈ K1 S w, countOcc z (sentinelize S) ≤ countOcc w (sentinelize S) := by
  have hbr_w := (mem_bridgeSubstrings_iff.mp hw).2
  rw [countOcc_eq_card_bridgeRunIdxs hbr_w]
  calc ∑ z ∈ K1 S w, countOcc z (sentinelize S)
      = ∑ z ∈ K1 S w, ((bridgeRunIdxs z (sentinelize S)).image (· + 1)).card := by
        refine Finset.sum_congr rfl fun z hz => ?_
        have hbr_z := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hz).1).2
        rw [countOcc_eq_card_bridgeRunIdxs hbr_z,
          Finset.card_image_of_injective _ Nat.succ_injective]
    _ = ((K1 S w).biUnion fun z => (bridgeRunIdxs z (sentinelize S)).image (· + 1)).card := by
        rw [Finset.card_biUnion (K1_occ_image_disjoint hw)]
    _ ≤ (bridgeRunIdxs w (sentinelize S)).card :=
        Finset.card_le_card (K1_occ_image_subset hw)

/-- **Observation 2** (`occur_kwsize`, `main.tex:504-510`), exact equality for sentinel-free bridges
`w ∈ Σ*`: `∑_{z ∈ K(w)} #z = #w`. -/
theorem countOcc_eq_sum_K1 {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S)
    (hno : none ∉ w) :
    countOcc w (sentinelize S) = ∑ z ∈ K1 S w, countOcc z (sentinelize S) := by
  have hbr_w := (mem_bridgeSubstrings_iff.mp hw).2
  have h2w : 2 ≤ rleSize w := (isBridge_iff_rle.mp hbr_w).1
  have h2w' : 2 ≤ (rle w).length := h2w
  have hS_ne : S ≠ [] := by
    intro hS; subst hS
    have hle := rleSize_le_of_mem_bridgeSubstrings hw
    rw [rleSize_sentinelize_nil] at hle
    omega
  obtain ⟨hT3, hT_first, hT_last⟩ := rle_sentinelize_head_last hS_ne
  have heq : (K1 S w).biUnion (fun z => (bridgeRunIdxs z (sentinelize S)).image (· + 1)) =
      bridgeRunIdxs w (sentinelize S) := by
    refine Finset.Subset.antisymm (K1_occ_image_subset hw) fun idx hidx => ?_
    obtain ⟨hlen, h0, -, hl⟩ := (mem_bridgeRunIdxs_iff h2w').mp hidx
    have hw0_ne : ((rle w)[0]'(by omega)).1 ≠ none := by
      intro hnone
      apply hno
      rw [← expandRLE_rle w, mem_expandRLE_iff (isValidRLE_rle w).pos]
      exact ⟨(rle w)[0]'(by omega), List.getElem_mem _, hnone⟩
    have hwl_ne : ((rle w)[(rle w).length - 1]'(by omega)).1 ≠ none := by
      intro hnone
      apply hno
      rw [← expandRLE_rle w, mem_expandRLE_iff (isValidRLE_rle w).pos]
      exact ⟨(rle w)[(rle w).length - 1]'(by omega), List.getElem_mem _, hnone⟩
    have hidx_pos : 1 ≤ idx := by
      by_contra h0'; have : idx = 0 := by omega
      subst this; exact hw0_ne (h0.symm.trans hT_first)
    have hidx_end : idx - 1 + (rleSize w + 2) ≤ (rle (sentinelize S)).length := by
      by_contra hge
      have heq_end : idx + ((rle w).length - 1) = (rle (sentinelize S)).length - 1 := by
        rw [rleSize_eq_length_rle] at hge; omega
      have hget : (rle (sentinelize S))[idx + ((rle w).length - 1)]'(by omega) =
          (rle (sentinelize S))[(rle (sentinelize S)).length - 1]'(by omega) := by congr 1
      rw [hget] at hl
      exact hwl_ne (hl.symm.trans hT_last)
    set z := bridgeFromRuns (rle (sentinelize S)) (idx - 1) (rleSize w + 2)
    have hz_props := isBridge_bridgeFromRuns (isValidRLE_rle (sentinelize S))
      (idx := idx - 1) (len := rleSize w + 2) (by omega) hidx_end
    have hz_inf : z <:+: sentinelize S := by simpa only [expandRLE_rle] using hz_props.2.2
    have hz_sh : shrinkBridgeOnce z = w := by
      rw [shrinkBridgeOnce_bridgeFromRuns (isValidRLE_rle _) h2w hidx_end,
        show idx - 1 + 1 = idx by omega]
      exact (eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr_w hidx).symm
    have hzK : z ∈ K1 S w :=
      mem_K1_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hz_inf, hz_props.1⟩, hz_sh⟩
    have hj_mem : idx - 1 ∈ bridgeRunIdxs z (sentinelize S) :=
      mem_bridgeRunIdxs_bridgeFromRuns (by omega) hidx_end
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨z, hzK, idx - 1, hj_mem, by omega⟩
  rw [countOcc_eq_card_bridgeRunIdxs hbr_w, ← heq, Finset.card_biUnion (K1_occ_image_disjoint hw)]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hbr_z := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hz).1).2
  rw [countOcc_eq_card_bridgeRunIdxs hbr_z, Finset.card_image_of_injective _ Nat.succ_injective]

private theorem one_le_countOcc_of_mem_bridgeSubstrings {S : List α} {w : List (Option α)}
    (hw : w ∈ bridgeSubstrings S) : 1 ≤ countOcc w (sentinelize S) := by
  obtain ⟨hinf, hbr⟩ := mem_bridgeSubstrings_iff.mp hw
  obtain ⟨h2, -, -⟩ := isBridge_iff_rle.mp hbr
  have hinf' : expandRLE (rle w) <:+: expandRLE (rle (sentinelize S)) := by
    simpa only [expandRLE_rle] using hinf
  obtain ⟨idx, hlen, -, h0, hmid, hl, -⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle w) (isValidRLE_rle (sentinelize S)) h2).mp hinf'
  have hmem : idx ∈ bridgeRunIdxs w (sentinelize S) :=
    (mem_bridgeRunIdxs_iff h2).mpr ⟨hlen, h0, hmid, hl⟩
  rw [countOcc_eq_card_bridgeRunIdxs hbr]
  exact Finset.card_pos.mpr ⟨idx, hmem⟩

/-- **Observation 2** (`occur_kwsize`, `main.tex:508`), equality form for `w ∈ Σ*`:
`|K(w)| = #w - ∑_{z ∈ K(w)} (#z - 1)`. -/
theorem card_K1_eq_sub {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S)
    (hno : none ∉ w) :
    (K1 S w).card =
      countOcc w (sentinelize S) - ∑ z ∈ K1 S w, (countOcc z (sentinelize S) - 1) := by
  have hsum : (K1 S w).card + ∑ z ∈ K1 S w, (countOcc z (sentinelize S) - 1) =
      countOcc w (sentinelize S) := by
    rw [countOcc_eq_sum_K1 hw hno, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h1 := one_le_countOcc_of_mem_bridgeSubstrings (mem_K1_iff.mp hz).1
    omega
  omega

/-- **Observation 2** (`occur_kwsize`, `main.tex:508`), upper-bound form valid for every bridge
substring `w ∈ ℬ`: `|K(w)| ≤ #w + |K_+(w)| - ∑_{z ∈ K_+(w)} #z`. -/
theorem card_K1_le_occur_KPlus {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S) :
    (K1 S w).card ≤
      countOcc w (sentinelize S) + (KPlus1 S w).card -
        ∑ z ∈ KPlus1 S w, countOcc z (sentinelize S) := by
  have h1 : (K1 S w).card + ∑ z ∈ K1 S w, (countOcc z (sentinelize S) - 1) ≤
      countOcc w (sentinelize S) := by
    calc (K1 S w).card + ∑ z ∈ K1 S w, (countOcc z (sentinelize S) - 1)
        = ∑ z ∈ K1 S w, (1 + (countOcc z (sentinelize S) - 1)) := by
          rw [Finset.card_eq_sum_ones, Finset.sum_add_distrib]
      _ = ∑ z ∈ K1 S w, countOcc z (sentinelize S) := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hpos := one_le_countOcc_of_mem_bridgeSubstrings (mem_K1_iff.mp hz).1
          omega
      _ ≤ countOcc w (sentinelize S) := sum_K1_countOcc_le hw
  have h2 : ∑ z ∈ KPlus1 S w, (countOcc z (sentinelize S) - 1) ≤
      ∑ z ∈ K1 S w, (countOcc z (sentinelize S) - 1) :=
    Finset.sum_le_sum_of_subset (KPlus1_subset_K1 S w)
  have h3 : (KPlus1 S w).card + ∑ z ∈ KPlus1 S w, (countOcc z (sentinelize S) - 1) =
      ∑ z ∈ KPlus1 S w, countOcc z (sentinelize S) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hpos := one_le_countOcc_of_mem_bridgeSubstrings (mem_K1_iff.mp (mem_KPlus1_iff.mp hz).1).1
    omega
  omega

/-! ### Core branching-tree invariant, Lemma 8 (`m4_savespace2`), and Observation 3 (`m4_block`) -/

private theorem KPlus_succ_eq_biUnion {S : List α} {w : List (Option α)}
    (hw : w ∈ bridgeSubstrings S) (i : ℕ) :
    KPlus S (i + 1) w = (K1 S w).biUnion fun w' => KPlus S i w' := by
  have hbr_w := (mem_bridgeSubstrings_iff.mp hw).2
  ext z
  simp only [Finset.mem_biUnion, mem_KPlus_iff, mem_KSet_iff, mem_K1_iff]
  constructor
  · rintro ⟨⟨hzB, hsh⟩, h2⟩
    have hbr_z := (mem_bridgeSubstrings_iff.mp hzB).2
    have hsz := rleSize_of_isBridge_shrinkBridge hbr_z (hsh ▸ hbr_w)
    obtain ⟨hbr_i, -, hinf_i⟩ := shrinkBridge_props (t := i) (by omega) hbr_z
    refine ⟨shrinkBridge i z, ⟨⟨mem_bridgeSubstrings_iff.mpr
      ⟨hinf_i.trans (mem_bridgeSubstrings_iff.mp hzB).1, hbr_i⟩, ?_⟩, ⟨hzB, rfl⟩, h2⟩⟩
    rw [← shrinkBridge_succ]; exact hsh
  · rintro ⟨w', ⟨-, hsh_w'⟩, ⟨hzB, hsh_z⟩, h2⟩
    refine ⟨⟨hzB, ?_⟩, h2⟩
    rw [shrinkBridge_succ, hsh_z, hsh_w']

private theorem KPlus_succ_pairwiseDisjoint (S : List α) (w : List (Option α)) (i : ℕ) :
    ((K1 S w : Set _)).PairwiseDisjoint (fun w' => KPlus S i w') := by
  intro w₁ _ w₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro z h₁ h₂
  have e1 := (mem_KSet_iff.mp (mem_KPlus_iff.mp h₁).1).2
  have e2 := (mem_KSet_iff.mp (mem_KPlus_iff.mp h₂).1).2
  exact hne (e1.symm.trans e2)

/-- Tree-leaf branching invariant: for every bridge substring `w ∈ ℬ` and every depth `t : ℕ`,
`max(|K(w)|, 1) + ∑_{i=1}^t ∑_{z ∈ K_+^(i)(w)} (|K(z)| - 1) ≤ #w`. -/
private theorem branching_excess_le_countOcc {S : List α} (t : ℕ) :
    ∀ w ∈ bridgeSubstrings S,
      max (K1 S w).card 1 +
        ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, ((K1 S z).card - 1) ≤
      countOcc w (sentinelize S) := by
  induction t with
  | zero =>
    intro w hw
    simp only [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, Nat.add_zero]
    have hpos := one_le_countOcc_of_mem_bridgeSubstrings hw
    have hcard : (K1 S w).card ≤ countOcc w (sentinelize S) := by
      calc (K1 S w).card
          = ∑ _z ∈ K1 S w, 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ z ∈ K1 S w, countOcc z (sentinelize S) :=
            Finset.sum_le_sum fun z hz =>
              one_le_countOcc_of_mem_bridgeSubstrings (mem_K1_iff.mp hz).1
        _ ≤ countOcc w (sentinelize S) := sum_K1_countOcc_le hw
    exact max_le hcard hpos
  | succ t ih =>
    intro w hw
    rcases (K1 S w).eq_empty_or_nonempty with hemp | hne
    · have hzero : ∀ i ∈ Finset.Icc 1 (t + 1), KPlus S i w = ∅ := by
        intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have heq : i = (i - 1) + 1 := by omega
        rw [heq, KPlus_succ_eq_biUnion hw (i - 1), hemp, Finset.biUnion_empty]
      have hsum0 : ∑ i ∈ Finset.Icc 1 (t + 1), ∑ z ∈ KPlus S i w, ((K1 S z).card - 1) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hzero i hi, Finset.sum_empty]
      rw [hemp, Finset.card_empty, hsum0]
      simpa using one_le_countOcc_of_mem_bridgeSubstrings hw
    · have hcard1 : 1 ≤ (K1 S w).card := Finset.card_pos.mpr hne
      have hmax : max (K1 S w).card 1 = (K1 S w).card := max_eq_left hcard1
      have hIcc : Finset.Icc 1 (t + 1) = insert 1 ((Finset.Icc 1 t).image (· + 1)) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hk : k = 1
          · exact Or.inl hk
          · exact Or.inr ⟨k - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j, ⟨hj1, hj2⟩, rfl⟩) <;> omega
      have h1not : 1 ∉ (Finset.Icc 1 t).image (· + 1) := by
        simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
        intro j hj _; omega
      have hsplit :
          ∑ i ∈ Finset.Icc 1 (t + 1), ∑ z ∈ KPlus S i w, ((K1 S z).card - 1) =
            ∑ z ∈ KPlus1 S w, ((K1 S z).card - 1) +
            ∑ w' ∈ K1 S w, ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w', ((K1 S z).card - 1) := by
        rw [hIcc, Finset.sum_insert h1not,
          Finset.sum_image (fun _ _ _ _ h => Nat.succ.inj h)]
        congr 1
        calc ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S (i + 1) w, ((K1 S z).card - 1)
            = ∑ i ∈ Finset.Icc 1 t, ∑ w' ∈ K1 S w, ∑ z ∈ KPlus S i w', ((K1 S z).card - 1) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [KPlus_succ_eq_biUnion hw i,
                Finset.sum_biUnion (KPlus_succ_pairwiseDisjoint S w i)]
          _ = ∑ w' ∈ K1 S w, ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w', ((K1 S z).card - 1) :=
              Finset.sum_comm
      have hfirst : (K1 S w).card + ∑ z ∈ KPlus1 S w, ((K1 S z).card - 1) =
          ∑ w' ∈ K1 S w, max (K1 S w').card 1 := by
        have hstep : ∑ z ∈ KPlus1 S w, ((K1 S z).card - 1) =
            ∑ w' ∈ K1 S w, (if 2 ≤ (K1 S w').card then (K1 S w').card - 1 else 0) := by
          rw [KPlus1, KPlus, K1, Finset.sum_filter]
        rw [Finset.card_eq_sum_ones, hstep, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w' _ => ?_
        split_ifs with h2
        · omega
        · omega
      rw [hmax, hsplit, ← Nat.add_assoc, hfirst, ← Finset.sum_add_distrib]
      calc ∑ w' ∈ K1 S w, (max (K1 S w').card 1 +
              ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w', ((K1 S z).card - 1))
          ≤ ∑ w' ∈ K1 S w, countOcc w' (sentinelize S) :=
            Finset.sum_le_sum fun w' hw' => ih w' (mem_K1_iff.mp hw').1
        _ ≤ countOcc w (sentinelize S) := sum_K1_countOcc_le hw

/-- **Lemma 8** (`m4_savespace2`, `main.tex:514-543`): for every bridge substring `w ∈ ℬ` and
every `t : ℕ`, `|K(w)| + ∑_{i=1}^t ∑_{z ∈ K_+^(i)(w)} |K(z)| ≤ #w + ∑_{i=1}^t |K_+^(i)(w)|`. -/
theorem m4_savespace2 {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S) (t : ℕ) :
    (K1 S w).card + ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, (K1 S z).card ≤
      countOcc w (sentinelize S) + ∑ i ∈ Finset.Icc 1 t, (KPlus S i w).card := by
  have hinv := branching_excess_le_countOcc t w hw
  have hsplit : ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, (K1 S z).card =
      ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, ((K1 S z).card - 1) +
        ∑ i ∈ Finset.Icc 1 t, (KPlus S i w).card := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    have h2 := (mem_KPlus_iff.mp hz).2
    omega
  have hle : (K1 S w).card ≤ max (K1 S w).card 1 := le_max_left _ _
  omega

/-- **Observation 3** (`m4_block`, `main.tex:549-553`): for every bridge substring `w ∈ ℬ` and
every `t : ℕ` (in particular `t = ⌊m_T/2⌋ - 1`), `∑_{i=1}^t |K_+^(i)(w)| ≤ #w`. -/
theorem m4_block {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (KPlus S i w).card ≤ countOcc w (sentinelize S) := by
  have hinv := branching_excess_le_countOcc t w hw
  have hle : ∑ i ∈ Finset.Icc 1 t, (KPlus S i w).card ≤
      ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, ((K1 S z).card - 1) := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun z hz => ?_
    have h2 := (mem_KPlus_iff.mp hz).2
    omega
  omega

/-! ### Lemma 9 (`M4_upper`, `main.tex:555-567`) and Lemma 5 (`M4_number`, `main.tex:397-400`) -/

private theorem sum_bridgeSubstringsOfSize_countOcc_le (S : List α) (ℓ : ℕ) :
    ∑ w ∈ bridgeSubstringsOfSize S ℓ, countOcc w (sentinelize S) ≤
      rleSize (sentinelize S) + 1 - ℓ := by
  have hdisj : ((bridgeSubstringsOfSize S ℓ : Set _)).PairwiseDisjoint
      (fun w => bridgeRunIdxs w (sentinelize S)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro idx h₁ h₂
    obtain ⟨-, hbr₁, hsz₁⟩ := mem_bridgeSubstringsOfSize_iff.mp hw₁
    obtain ⟨-, hbr₂, hsz₂⟩ := mem_bridgeSubstringsOfSize_iff.mp hw₂
    have e1 := eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr₁ h₁
    have e2 := eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr₂ h₂
    exact hne (by rw [e1, e2, hsz₁, hsz₂])
  have hsub : (bridgeSubstringsOfSize S ℓ).biUnion (fun w => bridgeRunIdxs w (sentinelize S)) ⊆
      Finset.range (rleSize (sentinelize S) + 1 - ℓ) := by
    intro idx hidx
    simp only [Finset.mem_biUnion] at hidx
    obtain ⟨w, hw, hmem⟩ := hidx
    obtain ⟨-, hbr, hsz⟩ := mem_bridgeSubstringsOfSize_iff.mp hw
    have hlen := ((mem_bridgeRunIdxs_iff (isBridge_iff_rle.mp hbr).1).mp hmem).1
    rw [Finset.mem_range]
    have : (rle w).length = ℓ := hsz
    rw [rleSize_eq_length_rle]
    omega
  calc ∑ w ∈ bridgeSubstringsOfSize S ℓ, countOcc w (sentinelize S)
      = ∑ w ∈ bridgeSubstringsOfSize S ℓ, (bridgeRunIdxs w (sentinelize S)).card := by
        refine Finset.sum_congr rfl fun w hw => ?_
        exact countOcc_eq_card_bridgeRunIdxs (mem_bridgeSubstringsOfSize_iff.mp hw).2.1
    _ = ((bridgeSubstringsOfSize S ℓ).biUnion
          (fun w => bridgeRunIdxs w (sentinelize S))).card := by
        rw [Finset.card_biUnion hdisj]
    _ ≤ (Finset.range (rleSize (sentinelize S) + 1 - ℓ)).card := Finset.card_le_card hsub
    _ = rleSize (sentinelize S) + 1 - ℓ := Finset.card_range _

/-- **Lemma 9** (`M4_upper`, `main.tex:555-567`), sentinelized form:
`𝒳 ≤ 2 ((m_T - 1) + (m_T - 2))` where `m_T = R(sentinelize S)`. -/
theorem XVal_le_sentinelize (S : List α) :
    XVal S ≤ 2 * ((rleSize (sentinelize S) - 1) + (rleSize (sentinelize S) - 2)) := by
  rw [XVal_eq_sum]
  set t := rleSize (sentinelize S) / 2 - 1
  have hstep :
      ∑ w ∈ bridgeSubstringsOfSize S 2 ∪ bridgeSubstringsOfSize S 3,
        ((K1 S w).card + ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, (K1 S z).card) ≤
      ∑ w ∈ bridgeSubstringsOfSize S 2 ∪ bridgeSubstringsOfSize S 3,
        2 * countOcc w (sentinelize S) := by
    refine Finset.sum_le_sum fun w hw => ?_
    have hwB : w ∈ bridgeSubstrings S := by
      rcases Finset.mem_union.mp hw with h | h
      · exact mem_bridgeSubstrings_iff.mpr
          ⟨(mem_bridgeSubstringsOfSize_iff.mp h).1, (mem_bridgeSubstringsOfSize_iff.mp h).2.1⟩
      · exact mem_bridgeSubstrings_iff.mpr
          ⟨(mem_bridgeSubstringsOfSize_iff.mp h).1, (mem_bridgeSubstringsOfSize_iff.mp h).2.1⟩
    have h8 := m4_savespace2 hwB t
    have h3 := m4_block hwB t
    omega
  have hdisj23 : Disjoint (bridgeSubstringsOfSize S 2) (bridgeSubstringsOfSize S 3) := by
    rw [Finset.disjoint_left]
    intro w h2 h3
    have e2 := (mem_bridgeSubstringsOfSize_iff.mp h2).2.2
    have e3 := (mem_bridgeSubstringsOfSize_iff.mp h3).2.2
    omega
  have h2 := sum_bridgeSubstringsOfSize_countOcc_le S 2
  have h3 := sum_bridgeSubstringsOfSize_countOcc_le S 3
  calc ∑ w ∈ bridgeSubstringsOfSize S 2 ∪ bridgeSubstringsOfSize S 3,
          ((K1 S w).card + ∑ i ∈ Finset.Icc 1 t, ∑ z ∈ KPlus S i w, (K1 S z).card)
      ≤ ∑ w ∈ bridgeSubstringsOfSize S 2 ∪ bridgeSubstringsOfSize S 3,
          2 * countOcc w (sentinelize S) := hstep
    _ = 2 * (∑ w ∈ bridgeSubstringsOfSize S 2, countOcc w (sentinelize S) +
          ∑ w ∈ bridgeSubstringsOfSize S 3, countOcc w (sentinelize S)) := by
        rw [Finset.sum_union hdisj23, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.mul_add]
    _ ≤ 2 * ((rleSize (sentinelize S) - 1) + (rleSize (sentinelize S) - 2)) := by omega

/-- **Lemma 9** (`M4_upper`, `main.tex:555-567`), in terms of `m = R(S)`: `𝒳 ≤ 4m + 2`. -/
theorem XVal_le (S : List α) : XVal S ≤ 4 * rleSize S + 2 := by
  have h := XVal_le_sentinelize S
  by_cases hS : S = []
  · subst hS
    rw [rleSize_sentinelize_nil] at h
    omega
  · have hr : rleSize (sentinelize S) = rleSize S + 2 := by
      simp [rleSize_eq_length_rle, rle_sentinelize hS]
    rw [hr] at h
    omega

/-- **Lemma 5** (`M4_number`, `main.tex:499, 571`), `𝒳²` bound: `|ℳ₄(S)| ≤ 𝒳²`. -/
theorem card_M4_le_XVal_sq [Fintype α] (S : List α) :
    (M4 S).card ≤ (XVal S) ^ 2 := by
  have hsub : M4 S ⊆ (WSet S).biUnion
      fun w => (M4 S).filter fun z => shrinkBridgeOnce (z.map some) = w := by
    intro z hz
    obtain ⟨w₁, w₂, hw₁, hw₂, hne, -, -, -⟩ := obs_M4_count hz
    have hw_br : IsBridge (shrinkBridgeOnce (z.map some)) := by
      have h4 : 4 ≤ rleSize (z.map some) := by
        rw [rleSize_map_some]; exact (isType4_iff.mp (mem_M4_iff.mp hz).2).1
      exact (shrinkBridgeOnce_props h4).1
    have hw_inf : shrinkBridgeOnce (z.map some) <:+: sentinelize S := by
      obtain ⟨hw₁B, hw₁_sh⟩ := mem_K1_iff.mp hw₁
      have h4 : 4 ≤ rleSize w₁ := four_le_rleSize_of_isBridge_shrinkBridgeOnce (hw₁_sh ▸ hw_br)
      exact (hw₁_sh ▸ (shrinkBridgeOnce_props h4).2.2).trans (mem_bridgeSubstrings_iff.mp hw₁B).1
    have hcard2 : 2 ≤ (K1 S (shrinkBridgeOnce (z.map some))).card := by
      have hpair : ({w₁, w₂} : Finset (List (Option α))) ⊆
          K1 S (shrinkBridgeOnce (z.map some)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card hpair
      rwa [Finset.card_pair hne] at this
    have hwW : shrinkBridgeOnce (z.map some) ∈ WSet S :=
      mem_WSet_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hw_inf, hw_br⟩, Or.inl hcard2⟩
    exact Finset.mem_biUnion.mpr ⟨shrinkBridgeOnce (z.map some), hwW,
      Finset.mem_filter.mpr ⟨hz, rfl⟩⟩
  have hsum_sq : ∑ w ∈ WSet S, (K1 S w).card ^ 2 ≤ (∑ w ∈ WSet S, (K1 S w).card) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [sq]
    exact Nat.mul_le_mul_left _
      (Finset.single_le_sum (f := fun x => (K1 S x).card) (fun _ _ => Nat.zero_le _) hw)
  calc (M4 S).card
      ≤ ((WSet S).biUnion
          fun w => (M4 S).filter fun z => shrinkBridgeOnce (z.map some) = w).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ w ∈ WSet S, ((M4 S).filter fun z => shrinkBridgeOnce (z.map some) = w).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ w ∈ WSet S, (K1 S w).card * ((K1 S w).card - 1) :=
        Finset.sum_le_sum fun w _ => card_M4_fiber_le S w
    _ ≤ ∑ w ∈ WSet S, (K1 S w).card ^ 2 := by
        refine Finset.sum_le_sum fun w _ => ?_
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (XVal S) ^ 2 := hsum_sq

/-- **Lemma 5** (`M4_number`, `main.tex:572`), sentinelized bound:
`|ℳ₄(S)| ≤ (2 ((m_T - 1) + (m_T - 2)))²`. -/
theorem card_M4_le_sentinelize [Fintype α] (S : List α) :
    (M4 S).card ≤ (2 * ((rleSize (sentinelize S) - 1) + (rleSize (sentinelize S) - 2))) ^ 2 :=
  (card_M4_le_XVal_sq S).trans (Nat.pow_le_pow_left (XVal_le_sentinelize S) 2)

/-- **Lemma 5** (`M4_number`, `main.tex:397-400`): `|ℳ₄(S)| ≤ 36 m²` (hence `|ℳ₄| ∈ O(m²)`). -/
theorem card_M4_le [Fintype α] (S : List α) :
    (M4 S).card ≤ 36 * (rleSize S) ^ 2 := by
  by_cases hS : S = []
  · subst hS
    have hemp : M4 ([] : List α) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨hmaw, ht4⟩ := mem_M4_iff.mp hz
      have h4 : 4 ≤ z.length := le_trans (isType4_iff.mp ht4).1 (rleSize_le_length z)
      have htl := (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
      have hnil := List.eq_nil_of_infix_nil htl
      have : z.tail.length = z.length - 1 := List.length_tail
      rw [hnil] at this; simp at this; omega
    simp [hemp]
  · have hm1 : 1 ≤ rleSize S := by
      have : rleSize S ≠ 0 := by rwa [ne_eq, rleSize_eq_zero_iff]
      omega
    have hX : XVal S ≤ 6 * rleSize S := by have := XVal_le S; omega
    calc (M4 S).card
        ≤ (XVal S) ^ 2 := card_M4_le_XVal_sq S
      _ ≤ (6 * rleSize S) ^ 2 := Nat.pow_le_pow_left hX 2
      _ = 36 * (rleSize S) ^ 2 := by rw [mul_pow]; rfl

end UpperBoundM4

end Papers.arxiv_2202_13591
