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

public import Papers.arxiv_2202_13591.UpperBoundM4

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.IntervalCases

/-!
# Section 5.4: Bipartite Graph `G_w` and Lemma 18 (`M4_mawequal`)

This module formalizes the bipartite graph `G_w = (V_L ∪ V_R, E)` (`main.tex:864-888`) and
**Lemma 18** (`M4_mawequal`, `main.tex:913-924`) of Akagi–Okabe–Mieno–Nakashima–Inenaga
(`arXiv:2202.13591`), together with a concrete counterexample documenting the sentinel endpoint
restriction.

## Main definitions

- `extendBridge4`, `bridge4Tuple`: 4-tuple `(c_L, e_L, e_R, c_R)` bridge extension/extraction.
- `m4Fw`, `m4VL`, `m4VR`, `m4Edges`, `m4MaxER`, `m4MaxEL`: bipartite graph `G_w` over `K(w)`.

## Main results

- `m4_mawequal` (**Lemma 18**, `main.tex:913-924`, sharp repaired statement): exact `↔` for
  non-sentinel vertices `(some a, e_L) ∈ V_L` and `(e_R, some b) ∈ V_R`.
- `m4_mawequal_sentinel_counterexample`: concrete `Fin 5` witness on `S = ab²cdab²e` showing both
  that sentinel endpoints violate the literal statement (`$ab²e ∉ Σ*`) and that `$`-edges must
  remain in `E(G_w)` when computing `E^{LR}_max` and `E^{RL}_max` (else `dab²c ∈ ℳ₄(S)` is lost).
-/

public section

namespace Papers.arxiv_2202_13591

/-! ### Index-wise characterization of `IsValidRLE` -/

/-- Index-wise characterization of `IsValidRLE rs`. -/
theorem isValidRLE_iff_getElem {γ : Type*} {rs : List (γ × ℕ)} :
    IsValidRLE rs ↔
      (∀ i (hi : i < rs.length), 1 ≤ (rs[i]'hi).2) ∧
      (∀ i (hi : i + 1 < rs.length), (rs[i]'(by omega)).1 ≠ (rs[i + 1]'hi).1) := by
  constructor
  · intro h
    exact ⟨fun i hi => h.pos _ (List.getElem_mem hi), List.isChain_iff_getElem.mp h.chain⟩
  · rintro ⟨hpos, hch⟩
    exact ⟨fun p hp => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp; exact hpos i hi,
      List.isChain_iff_getElem.mpr hch⟩

/-! ### 4-tuple bridge extension `extendBridge4` and extraction `bridge4Tuple` -/

/-- Reconstructs the bridge `c_L α^{e_L} u β^{e_R} c_R` extending a bridge `w = α u β`
(`R(w) ≥ 2`) by outer characters `c_L, c_R` and run exponents `e_L, e_R`. -/
def extendBridge4 {β : Type*} [DecidableEq β] (w : List β) (cL : β) (eL eR : ℕ) (cR : β) :
    List β :=
  let rs := rle w
  if h : 2 ≤ rs.length then
    expandRLE ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++
      listSlice rs 1 (rs.length - 1) ++
      [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)])
  else []

/-- Extracts the 4-tuple `(c_L, e_L, e_R, c_R)` from a bridge `w'` of RLE size `≥ 4` over
`Option α` (returning `(none, 0, 0, none)` if `R(w') < 4`). -/
def bridge4Tuple {α : Type*} [DecidableEq α] (w' : List (Option α)) :
    Option α × ℕ × ℕ × Option α :=
  let rs := rle w'
  if h : 4 ≤ rs.length then
    ((rs[0]'(by omega)).1, (rs[1]'(by omega)).2,
      (rs[rs.length - 2]'(by omega)).2, (rs[rs.length - 1]'(by omega)).1)
  else (none, 0, 0, none)

private theorem getElem_eq_of_eq {γ : Type*} {l₁ l₂ : List γ} (h : l₁ = l₂)
    {i j : ℕ} (hij : i = j) (hi : i < l₁.length) (hj : j < l₂.length) :
    l₁[i]'hi = l₂[j]'hj := by
  subst h; subst hij; rfl

private theorem map_dropLast_comm {α β : Type*} (f : α → β) (l : List α) :
    l.dropLast.map f = (l.map f).dropLast := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.map_cons, ih]

private theorem map_tail_comm {α β : Type*} (f : α → β) (l : List α) :
    l.tail.map f = (l.map f).tail := by
  cases l <;> rfl

private theorem extendBridge4_mid_lengths {β : Type*} (rs : List (β × ℕ)) (h2 : 2 ≤ rs.length)
    (cL : β) (eL : ℕ) :
    (listSlice rs 1 (rs.length - 1)).length = rs.length - 2 ∧
    ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ listSlice rs 1 (rs.length - 1)).length =
      rs.length := by
  have hmid : (listSlice rs 1 (rs.length - 1)).length = rs.length - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  exact ⟨hmid, by simp [hmid]; omega⟩

private theorem isValidRLE_extendBridge4_list {β : Type*} [DecidableEq β] {w : List β}
    (h2 : 2 ≤ (rle w).length) {cL cR : β} {eL eR : ℕ}
    (hcL : cL ≠ ((rle w)[0]'(by omega)).1)
    (hcR : cR ≠ ((rle w)[(rle w).length - 1]'(by omega)).1)
    (heL : 1 ≤ eL) (heR : 1 ≤ eR) :
    IsValidRLE ([(cL, 1), (((rle w)[0]'(by omega)).1, eL)] ++
      listSlice (rle w) 1 ((rle w).length - 1) ++
      [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (cR, 1)]) := by
  set rs := rle w
  have hval : IsValidRLE rs := isValidRLE_rle w
  obtain ⟨hmid_len, hlen_l⟩ := extendBridge4_mid_lengths rs h2 cL eL
  set mid := listSlice rs 1 (rs.length - 1)
  set full := [(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
    [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)]
  have hlen : full.length = rs.length + 2 := by simp [full, hmid_len]; omega
  have hget : ∀ i (hi : i < full.length),
      (i = 0 → full[i]'hi = (cL, 1)) ∧
      (i = 1 → full[i]'hi = ((rs[0]'(by omega)).1, eL)) ∧
      ((h2i : 2 ≤ i) → (hilt : i < rs.length) → full[i]'hi = rs[i - 1]'(by omega)) ∧
      (i = rs.length → full[i]'hi = ((rs[rs.length - 1]'(by omega)).1, eR)) ∧
      (i = rs.length + 1 → full[i]'hi = (cR, 1)) := by
    intro i hi
    have hi_le : i < rs.length + 2 := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl; simp [full]
    · rintro rfl; simp [full]
    · intro h2i hilt
      have h1 : full[i]'hi = ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid)[i]'(by
          rw [hlen_l]; exact hilt) :=
        List.getElem_append_left (by rw [hlen_l]; exact hilt)
      rw [h1, List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show mid[i - (0 + 1 + 1)]'(by rw [hmid_len]; omega) =
          (listSlice rs 1 (rs.length - 1))[i - 2]'(by
            rw [show (listSlice rs 1 (rs.length - 1)).length = rs.length - 2 from hmid_len]; omega)
          from rfl]
      rw [getElem_listSlice]
      exact getElem_eq_of_eq rfl (by omega) _ _
    · rintro rfl
      simp only [full]
      rw [List.getElem_append_right (by rw [hlen_l])]
      exact (getElem_eq_of_eq rfl (j := 0) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
    · rintro rfl
      simp only [full]
      rw [List.getElem_append_right (by rw [hlen_l]; omega)]
      exact (getElem_eq_of_eq rfl (j := 1) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
  rw [isValidRLE_iff_getElem]
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases h0 : i = 0
    · simp [(hget i hi).1 h0]
    · by_cases h1 : i = 1
      · rw [(hget i hi).2.1 h1]; exact heL
      · by_cases hm : i < rs.length
        · rw [(hget i hi).2.2.1 (by omega) hm]
          exact (isValidRLE_iff_getElem.mp hval).1 (i - 1) (by omega)
        · by_cases hl : i = rs.length
          · rw [(hget i hi).2.2.2.1 hl]; exact heR
          · simp [(hget i hi).2.2.2.2 (by omega)]
  · intro i hi
    by_cases h0 : i = 0
    · rw [(hget i (by omega)).1 h0, (hget (i + 1) hi).2.1 (by omega)]
      exact hcL
    · by_cases h1 : i = 1
      · rw [(hget i (by omega)).2.1 h1]
        by_cases hr2 : rs.length = 2
        · rw [(hget (i + 1) hi).2.2.2.1 (by omega)]
          have hadj := (isValidRLE_iff_getElem.mp hval).2 0 (by omega)
          simpa [hr2] using hadj
        · rw [(hget (i + 1) hi).2.2.1 (by omega) (by omega)]
          have hadj := (isValidRLE_iff_getElem.mp hval).2 0 (by omega)
          simpa [h1] using hadj
      · by_cases hm : i + 1 < rs.length
        · rw [(hget i (by omega)).2.2.1 (by omega) (by omega),
            (hget (i + 1) hi).2.2.1 (by omega) hm]
          have hadj := (isValidRLE_iff_getElem.mp hval).2 (i - 1) (by omega)
          simpa [show i - 1 + 1 = i by omega] using hadj
        · by_cases hm2 : i + 1 = rs.length
          · rw [(hget i (by omega)).2.2.1 (by omega) (by omega),
              (hget (i + 1) hi).2.2.2.1 hm2]
            have hadj := (isValidRLE_iff_getElem.mp hval).2 (rs.length - 2) (by omega)
            have heq1 : i - 1 = rs.length - 2 := by omega
            have heq2 : rs.length - 2 + 1 = rs.length - 1 := by omega
            simpa [heq1, heq2] using hadj
          · rw [(hget i (by omega)).2.2.2.1 (by omega),
              (hget (i + 1) hi).2.2.2.2 (by omega)]
            exact hcR.symm

/-- Exact RLE of `extendBridge4 w cL eL eR cR`. -/
theorem rle_extendBridge4 {β : Type*} [DecidableEq β] {w : List β}
    (h2 : 2 ≤ (rle w).length) {cL cR : β} {eL eR : ℕ}
    (hcL : cL ≠ ((rle w)[0]'(by omega)).1)
    (hcR : cR ≠ ((rle w)[(rle w).length - 1]'(by omega)).1)
    (heL : 1 ≤ eL) (heR : 1 ≤ eR) :
    rle (extendBridge4 w cL eL eR cR) =
      [(cL, 1), (((rle w)[0]'(by omega)).1, eL)] ++
        listSlice (rle w) 1 ((rle w).length - 1) ++
        [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (cR, 1)] := by
  unfold extendBridge4
  simp only [h2, ↓reduceDIte]
  exact rle_expandRLE (isValidRLE_extendBridge4_list h2 hcL hcR heL heR)

/-- `extendBridge4 w cL eL eR cR` is a bridge of RLE size `rleSize w + 2` that shrinks to `w`
under `shrinkBridgeOnce` when `w` is a bridge. -/
theorem extendBridge4_props {β : Type*} [DecidableEq β] {w : List β}
    (hbr : IsBridge w) {cL cR : β} {eL eR : ℕ}
    (hcL : cL ≠ ((rle w)[0]'(by have := (isBridge_iff_rle.mp hbr).1; omega)).1)
    (hcR : cR ≠ ((rle w)[(rle w).length - 1]'(by
      have := (isBridge_iff_rle.mp hbr).1; omega)).1)
    (heL : 1 ≤ eL) (heR : 1 ≤ eR) :
    IsBridge (extendBridge4 w cL eL eR cR) ∧
    rleSize (extendBridge4 w cL eL eR cR) = rleSize w + 2 ∧
    shrinkBridgeOnce (extendBridge4 w cL eL eR cR) = w := by
  obtain ⟨h2, hwf, hwl⟩ := isBridge_iff_rle.mp hbr
  have hr := rle_extendBridge4 h2 hcL hcR heL heR
  set rs := rle w
  obtain ⟨hmid_len, hlen_l⟩ := extendBridge4_mid_lengths rs h2 cL eL
  set mid := listSlice rs 1 (rs.length - 1)
  have hsz : rleSize (extendBridge4 w cL eL eR cR) = rs.length + 2 := by
    simp only [rleSize_eq_length_rle, hr, List.length_append, List.length_cons, List.length_nil,
      hmid_len]
    omega
  have hlen : (rle (extendBridge4 w cL eL eR cR)).length = rs.length + 2 := hsz
  have hfirst : ((rle (extendBridge4 w cL eL eR cR))[0]'(by omega)).2 = 1 := by
    simp [hr]
  have hlast : ((rle (extendBridge4 w cL eL eR cR))[
      (rle (extendBridge4 w cL eL eR cR)).length - 1]'(by omega)).2 = 1 := by
    have hidx : ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
        [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)])[rs.length + 1]'(by
          rw [List.length_append, hlen_l]; simp) = (cR, 1) := by
      rw [List.getElem_append_right (by rw [hlen_l]; omega)]
      exact (getElem_eq_of_eq rfl (j := 1) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
    have heq := (getElem_eq_of_eq hr (by omega)
      (by omega : (rle (extendBridge4 w cL eL eR cR)).length - 1 < _) _).trans hidx
    rw [heq]
  have hbr_ext : IsBridge (extendBridge4 w cL eL eR cR) :=
    isBridge_iff_rle.mpr ⟨by omega, hfirst, hlast⟩
  have hsh : shrinkBridgeOnce (extendBridge4 w cL eL eR cR) = w := by
    conv_lhs => rw [← expandRLE_rle (shrinkBridgeOnce _)]
    conv_rhs => rw [← expandRLE_rle w]
    congr 1
    change rle _ = rs
    rw [rle_shrinkBridgeOnce (by rw [hsz]; omega)]
    have h1 : ((rle (extendBridge4 w cL eL eR cR))[1]'(by omega)).1 = (rs[0]'(by omega)).1 := by
      have heq := getElem_eq_of_eq hr (rfl : 1 = 1) (by omega)
        (by rw [List.length_append, hlen_l]; simp)
      rw [heq, List.getElem_append_left (by rw [hlen_l]; omega)]; simp [rs]
    have h2' : ((rle (extendBridge4 w cL eL eR cR))[
        (rle (extendBridge4 w cL eL eR cR)).length - 2]'(by omega)).1 =
        (rs[rs.length - 1]'(by omega)).1 := by
      have hidx : ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
          [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)])[rs.length]'(by
            rw [List.length_append, hlen_l]; simp) = ((rs[rs.length - 1]'(by omega)).1, eR) := by
        rw [List.getElem_append_right (by rw [hlen_l])]
        exact (getElem_eq_of_eq rfl (j := 0) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
      have hget := (getElem_eq_of_eq hr (by omega)
        (by omega : (rle (extendBridge4 w cL eL eR cR)).length - 2 < _) _).trans hidx
      rw [hget]
    have hslice : listSlice (rle (extendBridge4 w cL eL eR cR)) 2
        ((rle (extendBridge4 w cL eL eR cR)).length - 2) = mid := by
      refine List.ext_getElem
        (by rw [length_listSlice _ (by omega), hlen, hmid_len]; omega)
        fun j hj₁ hj₂ => ?_
      have hj_lt : j < rs.length - 2 := by rwa [hmid_len] at hj₂
      rw [getElem_listSlice _ _ _ _ (by omega)]
      have hidx : ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
          [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)])[2 + j]'(by
            rw [List.length_append, hlen_l]; simp; omega) = mid[j]'hj₂ := by
        rw [List.getElem_append_left (by rw [hlen_l]; omega),
          List.getElem_append_right (by simp)]
        simp
      exact (getElem_eq_of_eq hr rfl _ _).trans hidx
    rw [h1, h2', hslice]
    refine List.ext_getElem (by simp [hmid_len]; omega) fun j hj₁ hj₂ => ?_
    by_cases hj0 : j = 0
    · subst hj0; simp only [List.cons_append, List.getElem_cons_zero]
      exact Prod.ext rfl hwf.symm
    · by_cases hjl : j = rs.length - 1
      · subst hjl
        have hidx : (((rs[0]'(by omega)).1, 1) :: mid ++
            [((rs[rs.length - 1]'(by omega)).1, 1)])[rs.length - 1]'hj₁ =
            ((rs[rs.length - 1]'(by omega)).1, 1) := by
          have : (((((rs[0]'(by omega)).1, 1) :: mid) ++
              [((rs[rs.length - 1]'(by omega)).1, 1)]))[rs.length - 1]'(by
                simpa using hj₁) = ((rs[rs.length - 1]'(by omega)).1, 1) := by
            rw [List.getElem_append_right (by simp [hmid_len]; omega)]
            simp [hmid_len, show rs.length - 1 - (rs.length - 2 + 1) = 0 by omega]
          simpa only [List.cons_append] using this
        rw [hidx]; exact Prod.ext rfl hwl.symm
      · have hidx : (((rs[0]'(by omega)).1, 1) :: mid ++
            [((rs[rs.length - 1]'(by omega)).1, 1)])[j]'hj₁ =
            mid[j - 1]'(by omega) := by
          have : (((((rs[0]'(by omega)).1, 1) :: mid) ++
              [((rs[rs.length - 1]'(by omega)).1, 1)]))[j]'(by simpa using hj₁) =
              (((rs[0]'(by omega)).1, 1) :: mid)[j]'(by simp [hmid_len]; omega) :=
            List.getElem_append_left (by simp [hmid_len]; omega)
          have hcons : (((rs[0]'(by omega)).1, 1) :: mid)[j]'(by simp [hmid_len]; omega) =
              mid[j - 1]'(by omega) := by
            cases j with
            | zero => omega
            | succ j' => simp
          simpa only [List.cons_append] using this.trans hcons
        rw [hidx, getElem_listSlice _ _ _ _ (by rw [hmid_len]; omega)]
        exact getElem_eq_of_eq rfl (by omega) _ _
  exact ⟨hbr_ext, hsz, hsh⟩

/-- `extendBridge4` commutes with `List.map some`. -/
theorem extendBridge4_map_some {α : Type*} [DecidableEq α] (w₀ : List α) (a : α)
    (eL eR : ℕ) (b : α) :
    (extendBridge4 w₀ a eL eR b).map some =
      extendBridge4 (w₀.map some) (some a) eL eR (some b) := by
  have hexp_map : ∀ (rs : List (α × ℕ)),
      (expandRLE rs).map some = expandRLE (rs.map fun p => (some p.1, p.2)) := by
    intro rs; induction rs with
    | nil => rfl
    | cons p rest ih => simp [expandRLE_cons, List.map_append, List.map_replicate, ih]
  unfold extendBridge4
  simp only [rle_map_some, List.length_map]
  split_ifs with h2
  · rw [hexp_map]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil, List.getElem_map, listSlice_map]
  · rfl

/-- Extracting the 4-tuple from `extendBridge4` recovers `(cL, eL, eR, cR)`. -/
theorem bridge4Tuple_extendBridge4 {α : Type*} [DecidableEq α] {w : List (Option α)}
    (h2 : 2 ≤ (rle w).length) {cL cR : Option α} {eL eR : ℕ}
    (hcL : cL ≠ ((rle w)[0]'(by omega)).1)
    (hcR : cR ≠ ((rle w)[(rle w).length - 1]'(by omega)).1)
    (heL : 1 ≤ eL) (heR : 1 ≤ eR) :
    bridge4Tuple (extendBridge4 w cL eL eR cR) = (cL, eL, eR, cR) := by
  have hr := rle_extendBridge4 h2 hcL hcR heL heR
  set rs := rle w
  obtain ⟨hmid_len, hlen_l⟩ := extendBridge4_mid_lengths rs h2 cL eL
  set mid := listSlice rs 1 (rs.length - 1)
  have hlen : (rle (extendBridge4 w cL eL eR cR)).length = rs.length + 2 := by
    simp [hr, hmid_len]; omega
  unfold bridge4Tuple
  simp only [show 4 ≤ (rle (extendBridge4 w cL eL eR cR)).length by omega, ↓reduceDIte]
  have h0 : ((rle (extendBridge4 w cL eL eR cR))[0]'(by omega)).1 = cL := by
    have heq := getElem_eq_of_eq hr (rfl : 0 = 0) (by omega)
      (by rw [List.length_append, hlen_l]; simp)
    rw [heq]; simp
  have h1 : ((rle (extendBridge4 w cL eL eR cR))[1]'(by omega)).2 = eL := by
    have heq := getElem_eq_of_eq hr (rfl : 1 = 1) (by omega)
      (by rw [List.length_append, hlen_l]; simp)
    rw [heq]; simp
  have h2' : ((rle (extendBridge4 w cL eL eR cR))[
      (rle (extendBridge4 w cL eL eR cR)).length - 2]'(by omega)).2 = eR := by
    have hidx : ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
        [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)])[rs.length]'(by
          rw [List.length_append, hlen_l]; simp) = ((rs[rs.length - 1]'(by omega)).1, eR) := by
      rw [List.getElem_append_right (by rw [hlen_l])]
      exact (getElem_eq_of_eq rfl (j := 0) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
    have hget := (getElem_eq_of_eq hr (by omega)
      (by omega : (rle (extendBridge4 w cL eL eR cR)).length - 2 < _) _).trans hidx
    rw [hget]
  have h3 : ((rle (extendBridge4 w cL eL eR cR))[
      (rle (extendBridge4 w cL eL eR cR)).length - 1]'(by omega)).1 = cR := by
    have hidx : ([(cL, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
        [((rs[rs.length - 1]'(by omega)).1, eR), (cR, 1)])[rs.length + 1]'(by
          rw [List.length_append, hlen_l]; simp) = (cR, 1) := by
      rw [List.getElem_append_right (by rw [hlen_l]; omega)]
      exact (getElem_eq_of_eq rfl (j := 1) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
    have hget := (getElem_eq_of_eq hr (by omega)
      (by omega : (rle (extendBridge4 w cL eL eR cR)).length - 1 < _) _).trans hidx
    rw [hget]
  simp only [h0, h1, h2', h3]

/-- Every `w' ∈ K1 S w` (with `w ∈ bridgeSubstrings S`) is uniquely reconstructed from
`bridge4Tuple w'` via `extendBridge4 w`, and its tuple satisfies the non-adjacency and
positivity invariants. -/
theorem K1_bridge4Tuple_spec {α : Type*} [DecidableEq α] {S : List α}
    {w w' : List (Option α)} (hw : w ∈ bridgeSubstrings S) (hw' : w' ∈ K1 S w) :
    let t := bridge4Tuple w'
    have h2 : 2 ≤ (rle w).length := (isBridge_iff_rle.mp (mem_bridgeSubstrings_iff.mp hw).2).1
    t.1 ≠ ((rle w)[0]'(by omega)).1 ∧
    t.2.2.2 ≠ ((rle w)[(rle w).length - 1]'(by omega)).1 ∧
    1 ≤ t.2.1 ∧ 1 ≤ t.2.2.1 ∧
    extendBridge4 w t.1 t.2.1 t.2.2.1 t.2.2.2 = w' := by
  obtain ⟨hw'B, hsh⟩ := mem_K1_iff.mp hw'
  have hbr_w : IsBridge w := (mem_bridgeSubstrings_iff.mp hw).2
  have hbr_w' : IsBridge w' := (mem_bridgeSubstrings_iff.mp hw'B).2
  have h4 : 4 ≤ rleSize w' := four_le_rleSize_of_isBridge_shrinkBridgeOnce (hsh ▸ hbr_w)
  have h2 : 2 ≤ (rle w).length := (isBridge_iff_rle.mp hbr_w).1
  set rs' := rle w'
  have hval' : IsValidRLE rs' := isValidRLE_rle w'
  have hlen' : 4 ≤ rs'.length := h4
  have hr_sh : rle w =
      ((rs'[1]'(by omega)).1, 1) ::
        listSlice rs' 2 (rs'.length - 2) ++
        [((rs'[rs'.length - 2]'(by omega)).1, 1)] := by
    rw [← hsh]; exact rle_shrinkBridgeOnce h4
  have hmid'_len : (listSlice rs' 2 (rs'.length - 2)).length = rs'.length - 4 := by
    rw [length_listSlice _ (by omega)]; omega
  have hlen_w : (rle w).length = rs'.length - 2 := by
    rw [hr_sh]; simp [List.length_append, hmid'_len]; omega
  have hw0 : ((rle w)[0]'(by omega)).1 = (rs'[1]'(by omega)).1 := by
    have heq := getElem_eq_of_eq hr_sh (rfl : 0 = 0) (by omega) (by simp)
    rw [heq]; simp
  have hwl : ((rle w)[(rle w).length - 1]'(by omega)).1 = (rs'[rs'.length - 2]'(by omega)).1 := by
    have hidx : (((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2) ++
        [((rs'[rs'.length - 2]'(by omega)).1, 1)])[rs'.length - 3]'(by
          simp [hmid'_len]; omega) = ((rs'[rs'.length - 2]'(by omega)).1, 1) := by
      have : ((((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2)) ++
          [((rs'[rs'.length - 2]'(by omega)).1, 1)])[rs'.length - 3]'(by
            simp [hmid'_len]; omega) = ((rs'[rs'.length - 2]'(by omega)).1, 1) := by
        rw [List.getElem_append_right (by simp [hmid'_len]; omega)]
        simp [hmid'_len, show rs'.length - 3 - (rs'.length - 4 + 1) = 0 by omega]
      simpa only [List.cons_append] using this
    have hget := (getElem_eq_of_eq hr_sh (by omega)
      (by omega : (rle w).length - 1 < _) _).trans hidx
    rw [hget]
  have ht_eq : bridge4Tuple w' =
      ((rs'[0]'(by omega)).1, (rs'[1]'(by omega)).2,
       (rs'[rs'.length - 2]'(by omega)).2, (rs'[rs'.length - 1]'(by omega)).1) := by
    unfold bridge4Tuple; simp [hlen', rs']
  have hcL : (rs'[0]'(by omega)).1 ≠ ((rle w)[0]'(by omega)).1 := by
    rw [hw0]; exact (isValidRLE_iff_getElem.mp hval').2 0 (by omega)
  have hcR : (rs'[rs'.length - 1]'(by omega)).1 ≠ ((rle w)[(rle w).length - 1]'(by omega)).1 := by
    rw [hwl]
    have h := (isValidRLE_iff_getElem.mp hval').2 (rs'.length - 2) (by omega)
    simpa [show rs'.length - 2 + 1 = rs'.length - 1 by omega] using h.symm
  have heL : 1 ≤ (rs'[1]'(by omega)).2 := (isValidRLE_iff_getElem.mp hval').1 1 (by omega)
  have heR : 1 ≤ (rs'[rs'.length - 2]'(by omega)).2 :=
    (isValidRLE_iff_getElem.mp hval').1 (rs'.length - 2) (by omega)
  dsimp only
  rw [ht_eq]
  refine ⟨hcL, hcR, heL, heR, ?_⟩
  conv_lhs => rw [← expandRLE_rle (extendBridge4 _ _ _ _ _)]
  conv_rhs => rw [← expandRLE_rle w']
  congr 1
  change rle _ = rs'
  rw [rle_extendBridge4 h2 hcL hcR heL heR, hw0, hwl]
  obtain ⟨_, hwf', hwl'⟩ := isBridge_iff_rle.mp hbr_w'
  have hwf_rs : (rs'[0]'(by omega)).2 = 1 := hwf'
  have hwl_rs : (rs'[rs'.length - 1]'(by omega)).2 = 1 := hwl'
  have hmid_eq : listSlice (rle w) 1 ((rle w).length - 1) =
      listSlice rs' 2 (rs'.length - 2) := by
    refine List.ext_getElem
      (by rw [length_listSlice _ (by omega), hmid'_len, hlen_w]; omega)
      fun j hj₁ hj₂ => ?_
    have hj_lt : j < rs'.length - 4 := by rwa [hmid'_len] at hj₂
    rw [getElem_listSlice _ _ _ _ hj₁, getElem_listSlice _ _ _ _ hj₂]
    have hidx : (((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2) ++
        [((rs'[rs'.length - 2]'(by omega)).1, 1)])[1 + j]'(by
          simp [hmid'_len]; omega) = rs'[2 + j]'(by omega) := by
      have hleft : ((((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2)) ++
          [((rs'[rs'.length - 2]'(by omega)).1, 1)])[1 + j]'(by
            simp [hmid'_len]; omega) =
          (((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2))[1 + j]'(by
            simp [hmid'_len]; omega) :=
        List.getElem_append_left (by simp [hmid'_len]; omega)
      have hstep : (((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2) ++
          [((rs'[rs'.length - 2]'(by omega)).1, 1)])[1 + j]'(by simp [hmid'_len]; omega) =
          (((rs'[1]'(by omega)).1, 1) :: listSlice rs' 2 (rs'.length - 2))[1 + j]'(by
            simp [hmid'_len]; omega) :=
        (getElem_eq_of_eq List.cons_append.symm rfl _ _).trans hleft
      rw [hstep, getElem_eq_of_eq rfl (by omega : 1 + j = j + 1) _ (by simp [hmid'_len]; omega),
        List.getElem_cons_succ, getElem_listSlice]
    exact (getElem_eq_of_eq hr_sh rfl _ _).trans hidx
  rw [hmid_eq]
  refine List.ext_getElem (by simp [hmid'_len]; omega) fun j hj₁ hj₂ => ?_
  by_cases hj0 : j = 0
  · subst hj0; simp only [List.append_assoc, List.cons_append, List.getElem_cons_zero]
    exact Prod.ext rfl hwf_rs.symm
  · by_cases hj1 : j = 1
    · subst hj1; simp
    · by_cases hjm : j < rs'.length - 2
      · rw [List.getElem_append_left (by simp [hmid'_len]; omega),
          List.getElem_append_right (by simp; omega),
          getElem_listSlice _ _ _ _ (by simp [hmid'_len]; omega)]
        exact getElem_eq_of_eq rfl (by simp; omega) _ _
      · by_cases hjl2 : j = rs'.length - 2
        · subst hjl2
          rw [List.getElem_append_right (by simp [hmid'_len]; omega)]
          exact (getElem_eq_of_eq rfl (j := 0) (by simp [hmid'_len]; omega) _ (by simp)).trans rfl
        · have hjl1 : j = rs'.length - 1 := by omega
          subst hjl1
          rw [List.getElem_append_right (by simp [hmid'_len]; omega)]
          rw [getElem_eq_of_eq rfl (j := 1) (by simp [hmid'_len]; omega) _ (by simp)]
          simp only [List.getElem_cons_succ, List.getElem_cons_zero]
          exact Prod.ext rfl hwl_rs.symm

/-! ### Bipartite graph `G_w = (V_L ∪ V_R, E)` (`main.tex:864-888`) -/

section BipartiteGraph

variable {α : Type*} [DecidableEq α]

/-- Set `F_w` of 4-tuples `(c_L, e_L, e_R, c_R)` representing all bridges in `K(w)`
(`main.tex:866`). -/
def m4Fw (S : List α) (w : List (Option α)) : Finset (Option α × ℕ × ℕ × Option α) :=
  (K1 S w).image bridge4Tuple

/-- Left vertex set `V_L(G_w) = {(c_L, e_L) | (c_L, e_L, e_R, c_R) ∈ F_w}` (`main.tex:869`). -/
def m4VL (S : List α) (w : List (Option α)) : Finset (Option α × ℕ) :=
  (m4Fw S w).image fun t => (t.1, t.2.1)

/-- Right vertex set `V_R(G_w) = {(e_R, c_R) | (c_L, e_L, e_R, c_R) ∈ F_w}` (`main.tex:870`). -/
def m4VR (S : List α) (w : List (Option α)) : Finset (ℕ × Option α) :=
  (m4Fw S w).image fun t => (t.2.2.1, t.2.2.2)

/-- Edge set `E(G_w) = {((c_L, e_L), (e_R, c_R)) | (c_L, e_L, e_R, c_R) ∈ F_w}`
(`main.tex:871`). -/
def m4Edges (S : List α) (w : List (Option α)) :
    Finset ((Option α × ℕ) × (ℕ × Option α)) :=
  (m4Fw S w).image fun t => ((t.1, t.2.1), (t.2.2.1, t.2.2.2))

/-- Maximum right exponent `e_R(E^{LR}_max(v_L))` over all edges incident to `v_L` in `G_w`
(`main.tex:884`). -/
def m4MaxER (S : List α) (w : List (Option α)) (vL : Option α × ℕ) : ℕ :=
  ((m4Edges S w).filter fun e => e.1 = vL).sup fun e => e.2.1

/-- Maximum left exponent `e_L(E^{RL}_max(v_R))` over all edges incident to `v_R` in `G_w`
(`main.tex:887`). -/
def m4MaxEL (S : List α) (w : List (Option α)) (vR : ℕ × Option α) : ℕ :=
  ((m4Edges S w).filter fun e => e.2 = vR).sup fun e => e.1.2

theorem card_m4Edges_eq {S : List α} {w : List (Option α)} (hw : w ∈ bridgeSubstrings S) :
    (m4Edges S w).card = (K1 S w).card := by
  have hinj1 : Set.InjOn bridge4Tuple (K1 S w : Set (List (Option α))) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := (K1_bridge4Tuple_spec hw hw₁).2.2.2.2
    have h2 := (K1_bridge4Tuple_spec hw hw₂).2.2.2.2
    rw [← h1, ← h2, heq]
  have hinj2 : Set.InjOn (fun t : Option α × ℕ × ℕ × Option α => ((t.1, t.2.1), (t.2.2.1, t.2.2.2)))
      (m4Fw S w : Set _) := by
    intro t₁ _ t₂ _ heq
    rcases t₁ with ⟨a₁, i₁, j₁, b₁⟩; rcases t₂ with ⟨a₂, i₂, j₂, b₂⟩
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1.1 (Prod.ext heq.1.2 (Prod.ext heq.2.1 heq.2.2))
  rw [m4Edges, Finset.card_image_of_injOn hinj2, m4Fw, Finset.card_image_of_injOn hinj1]

theorem card_m4VL_le (S : List α) (w : List (Option α)) :
    (m4VL S w).card ≤ (K1 S w).card :=
  (Finset.card_image_le).trans Finset.card_image_le

theorem card_m4VR_le (S : List α) (w : List (Option α)) :
    (m4VR S w).card ≤ (K1 S w).card :=
  (Finset.card_image_le).trans Finset.card_image_le

theorem mem_m4Edges_iff {S : List α} {w : List (Option α)}
    {vL : Option α × ℕ} {vR : ℕ × Option α} :
    (vL, vR) ∈ m4Edges S w ↔
      ∃ w' ∈ K1 S w, bridge4Tuple w' = (vL.1, vL.2, vR.1, vR.2) := by
  simp only [m4Edges, m4Fw, Finset.mem_image]
  constructor
  · rintro ⟨t, ⟨w', hw', rfl⟩, heq⟩
    refine ⟨w', hw', ?_⟩
    rcases vL with ⟨a, i⟩; rcases vR with ⟨j, b⟩
    simp only [Prod.mk.injEq] at heq
    rcases hbt : bridge4Tuple w' with ⟨cL, eL, eR, cR⟩
    rw [hbt] at heq
    exact Prod.ext heq.1.1 (Prod.ext heq.1.2 (Prod.ext heq.2.1 heq.2.2))
  · rintro ⟨w', hw', heq⟩
    exact ⟨(vL.1, vL.2, vR.1, vR.2), ⟨w', hw', heq⟩, rfl⟩

theorem mem_m4VL_iff {S : List α} {w : List (Option α)} {vL : Option α × ℕ} :
    vL ∈ m4VL S w ↔ ∃ vR, (vL, vR) ∈ m4Edges S w := by
  rw [m4VL, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t.2.2.1, t.2.2.2), Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
  · rintro ⟨vR, he⟩
    rw [m4Edges, Finset.mem_image] at he
    obtain ⟨t, ht, heq⟩ := he
    exact ⟨t, ht, (Prod.mk.inj heq).1⟩

theorem mem_m4VR_iff {S : List α} {w : List (Option α)} {vR : ℕ × Option α} :
    vR ∈ m4VR S w ↔ ∃ vL, (vL, vR) ∈ m4Edges S w := by
  rw [m4VR, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(t.1, t.2.1), Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩
  · rintro ⟨vL, he⟩
    rw [m4Edges, Finset.mem_image] at he
    obtain ⟨t, ht, heq⟩ := he
    exact ⟨t, ht, (Prod.mk.inj heq).2⟩

private theorem finset_exists_mem_eq_sup_nat {β : Type*}
    {s : Finset β} (hs : s.Nonempty) (f : β → ℕ) :
    ∃ x ∈ s, s.sup f = f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨y, hy, hmax⟩ := ih ht
      rw [Finset.sup_insert, hmax]
      by_cases hle : f a ≤ f y
      · exact ⟨y, Finset.mem_insert_of_mem hy, max_eq_right hle⟩
      · exact ⟨a, Finset.mem_insert_self _ _, max_eq_left (by omega)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨a, Finset.mem_singleton_self a, by simp⟩

theorem le_m4MaxER_iff {S : List α} {w : List (Option α)} {vL : Option α × ℕ}
    (hvL : vL ∈ m4VL S w) {eR : ℕ} :
    eR ≤ m4MaxER S w vL ↔ ∃ vR, (vL, vR) ∈ m4Edges S w ∧ eR ≤ vR.1 := by
  have hne : ((m4Edges S w).filter fun e => e.1 = vL).Nonempty := by
    rw [m4VL, Finset.mem_image] at hvL
    obtain ⟨t, ht, rfl⟩ := hvL
    exact ⟨((t.1, t.2.1), (t.2.2.1, t.2.2.2)),
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, ht, rfl⟩, rfl⟩⟩
  constructor
  · intro hle
    obtain ⟨e, he, hmax⟩ := finset_exists_mem_eq_sup_nat hne (fun e => e.2.1)
    rw [Finset.mem_filter] at he
    have : e = (vL, e.2) := Prod.ext he.2 rfl
    exact ⟨e.2, this ▸ he.1, by rw [m4MaxER, hmax] at hle; exact hle⟩
  · rintro ⟨vR, he, hle⟩
    unfold m4MaxER
    exact hle.trans (Finset.le_sup (f := fun e => e.2.1)
      (s := (m4Edges S w).filter fun e => e.1 = vL) (Finset.mem_filter.mpr ⟨he, rfl⟩))

theorem le_m4MaxEL_iff {S : List α} {w : List (Option α)} {vR : ℕ × Option α}
    (hvR : vR ∈ m4VR S w) {eL : ℕ} :
    eL ≤ m4MaxEL S w vR ↔ ∃ vL, (vL, vR) ∈ m4Edges S w ∧ eL ≤ vL.2 := by
  have hne : ((m4Edges S w).filter fun e => e.2 = vR).Nonempty := by
    rw [m4VR, Finset.mem_image] at hvR
    obtain ⟨t, ht, rfl⟩ := hvR
    exact ⟨((t.1, t.2.1), (t.2.2.1, t.2.2.2)),
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, ht, rfl⟩, rfl⟩⟩
  constructor
  · intro hle
    obtain ⟨e, he, hmax⟩ := finset_exists_mem_eq_sup_nat hne (fun e => e.1.2)
    rw [Finset.mem_filter] at he
    have : e = (e.1, vR) := Prod.ext rfl he.2
    exact ⟨e.1, this ▸ he.1, by rw [m4MaxEL, hmax] at hle; exact hle⟩
  · rintro ⟨vL, he, hle⟩
    unfold m4MaxEL
    exact hle.trans (Finset.le_sup (f := fun e => e.1.2)
      (s := (m4Edges S w).filter fun e => e.2 = vR) (Finset.mem_filter.mpr ⟨he, rfl⟩))

/-! ### Prefix/suffix edge extraction and Lemma 18 (`M4_mawequal`, `main.tex:913-924`) -/

private theorem rle_dropLast_extendBridge4 {β : Type*} [DecidableEq β] {w : List β}
    (h2 : 2 ≤ (rle w).length) {cL cR : β} {eL eR : ℕ}
    (hcL : cL ≠ ((rle w)[0]'(by omega)).1)
    (hcR : cR ≠ ((rle w)[(rle w).length - 1]'(by omega)).1)
    (heL : 1 ≤ eL) (heR : 1 ≤ eR) :
    rle (extendBridge4 w cL eL eR cR).dropLast =
      [(cL, 1), (((rle w)[0]'(by omega)).1, eL)] ++
        listSlice (rle w) 1 ((rle w).length - 1) ++
        [(((rle w)[(rle w).length - 1]'(by omega)).1, eR)] := by
  have hval := isValidRLE_extendBridge4_list h2 hcL hcR heL heR
  set pref := [(cL, 1), (((rle w)[0]'(by omega)).1, eL)] ++
    listSlice (rle w) 1 ((rle w).length - 1) ++
    [(((rle w)[(rle w).length - 1]'(by omega)).1, eR)]
  have hsplit : [(cL, 1), (((rle w)[0]'(by omega)).1, eL)] ++
      listSlice (rle w) 1 ((rle w).length - 1) ++
      [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (cR, 1)] = pref ++ [(cR, 1)] := by
    simp [pref, List.append_assoc]
  have hval_pref : IsValidRLE pref :=
    hval.infix ⟨[], [(cR, 1)], by rw [List.nil_append, ← hsplit]⟩
  have hext : extendBridge4 w cL eL eR cR = expandRLE pref ++ [cR] := by
    unfold extendBridge4
    simp only [h2, ↓reduceDIte, hsplit, expandRLE_append, expandRLE_singleton, List.replicate_one]
  rw [hext, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ []), List.dropLast_singleton,
    List.append_nil, rle_expandRLE hval_pref]

private theorem rle_tail_extendBridge4 {β : Type*} [DecidableEq β] {w : List β}
    (h2 : 2 ≤ (rle w).length) {cL cR : β} {eL eR : ℕ}
    (hcL : cL ≠ ((rle w)[0]'(by omega)).1)
    (hcR : cR ≠ ((rle w)[(rle w).length - 1]'(by omega)).1)
    (heL : 1 ≤ eL) (heR : 1 ≤ eR) :
    rle (extendBridge4 w cL eL eR cR).tail =
      [(((rle w)[0]'(by omega)).1, eL)] ++
        listSlice (rle w) 1 ((rle w).length - 1) ++
        [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (cR, 1)] := by
  have hval := isValidRLE_extendBridge4_list h2 hcL hcR heL heR
  set suf := [(((rle w)[0]'(by omega)).1, eL)] ++
    listSlice (rle w) 1 ((rle w).length - 1) ++
    [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (cR, 1)]
  have hsplit : [(cL, 1), (((rle w)[0]'(by omega)).1, eL)] ++
      listSlice (rle w) 1 ((rle w).length - 1) ++
      [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (cR, 1)] = (cL, 1) :: suf := by
    simp [suf, List.cons_append]
  have hval_suf : IsValidRLE suf :=
    hval.infix ⟨[(cL, 1)], [], by rw [List.append_nil, List.singleton_append, ← hsplit]⟩
  have hext : extendBridge4 w cL eL eR cR = cL :: expandRLE suf := by
    unfold extendBridge4
    simp only [h2, ↓reduceDIte, hsplit, expandRLE_cons, List.replicate_one, List.singleton_append]
  rw [hext, List.tail_cons, rle_expandRLE hval_suf]

private theorem bridge_map_some_rle_ge_two {S w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S) :
    IsBridge (w₀.map some) ∧ IsBridge w₀ ∧
      2 ≤ (rle w₀).length ∧ 2 ≤ (rle (w₀.map some)).length := by
  have hbr_w : IsBridge (w₀.map some) := (mem_bridgeSubstrings_iff.mp hw).2
  have hbr_w0 : IsBridge w₀ := isBridge_map_some_iff.mp hbr_w
  have h2_0 : 2 ≤ (rle w₀).length := (isBridge_iff_rle.mp hbr_w0).1
  exact ⟨hbr_w, hbr_w0, h2_0, by simp [rle_map_some, h2_0]⟩

private theorem m4VL_m4VR_extend_params {S : List α} {w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S)
    {a b : α} {eL eR : ℕ}
    (hvL : (some a, eL) ∈ m4VL S (w₀.map some))
    (hvR : (eR, some b) ∈ m4VR S (w₀.map some)) :
    IsBridge w₀ ∧ ∃ (h2_0 : 2 ≤ (rle w₀).length) (h2 : 2 ≤ (rle (w₀.map some)).length),
      a ≠ ((rle w₀)[0]'(by omega)).1 ∧
      b ≠ ((rle w₀)[(rle w₀).length - 1]'(by omega)).1 ∧
      some a ≠ ((rle (w₀.map some))[0]'(by omega)).1 ∧
      some b ≠ ((rle (w₀.map some))[(rle (w₀.map some)).length - 1]'(by omega)).1 ∧
      1 ≤ eL ∧ 1 ≤ eR := by
  obtain ⟨-, hbr_w0, h2_0, h2⟩ := bridge_map_some_rle_ge_two hw
  obtain ⟨vR₀, he₀⟩ := mem_m4VL_iff.mp hvL
  obtain ⟨w₁, hw₁K, ht₁⟩ := mem_m4Edges_iff.mp he₀
  have hsp₁ := K1_bridge4Tuple_spec hw hw₁K; rw [ht₁] at hsp₁
  have ha_ne : a ≠ ((rle w₀)[0]'(by omega)).1 := fun h => hsp₁.1 (by simp [rle_map_some, h])
  obtain ⟨vL₀, he₁⟩ := mem_m4VR_iff.mp hvR
  obtain ⟨w₂, hw₂K, ht₂⟩ := mem_m4Edges_iff.mp he₁
  have hsp₂ := K1_bridge4Tuple_spec hw hw₂K; rw [ht₂] at hsp₂
  have hb_ne : b ≠ ((rle w₀)[(rle w₀).length - 1]'(by omega)).1 := fun h =>
    hsp₂.2.1 (by simp [rle_map_some, h])
  exact ⟨hbr_w0, h2_0, h2, ha_ne, hb_ne, hsp₁.1, hsp₂.2.1, hsp₁.2.2.1, hsp₂.2.2.2.1⟩

/-- If `(extendBridge4 w₀ a eL eR b).dropLast` occurs in `S`, then there is an edge
`((some a, eL), (eR', cR')) ∈ E(G_{w₀})` with `eR ≤ eR'`. -/
theorem exists_m4Edge_of_dropLast_infix {S : List α} {w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S)
    {a b : α} {eL eR : ℕ}
    (ha_ne : a ≠ ((rle w₀)[0]'(by
      have := (isBridge_iff_rle.mp (isBridge_map_some_iff.mp
        (mem_bridgeSubstrings_iff.mp hw).2)).1; omega)).1)
    (hb_ne : b ≠ ((rle w₀)[(rle w₀).length - 1]'(by
      have := (isBridge_iff_rle.mp (isBridge_map_some_iff.mp
        (mem_bridgeSubstrings_iff.mp hw).2)).1; omega)).1)
    (heL1 : 1 ≤ eL) (heR1 : 1 ≤ eR)
    (hinf : (extendBridge4 w₀ a eL eR b).dropLast <:+: S) :
    ∃ vR, ((some a, eL), vR) ∈ m4Edges S (w₀.map some) ∧ eR ≤ vR.1 := by
  obtain ⟨hbr_w, -, h2_0, h2⟩ := bridge_map_some_rle_ge_two hw
  set w := w₀.map some
  have ha_ne' : some a ≠ ((rle w)[0]'(by omega)).1 := by simp [w, rle_map_some, ha_ne]
  have hb_ne' : some b ≠ ((rle w)[(rle w).length - 1]'(by omega)).1 := by
    simp [w, rle_map_some, hb_ne]
  have hdl_map : (extendBridge4 w₀ a eL eR b).dropLast.map some =
      (extendBridge4 w (some a) eL eR (some b)).dropLast := by
    rw [map_dropLast_comm, extendBridge4_map_some]
  have hinf_T : (extendBridge4 w (some a) eL eR (some b)).dropLast <:+: sentinelize S := by
    rw [← hdl_map]; exact map_some_isInfix_sentinelize_iff.mpr hinf
  set T := sentinelize S
  have hvalT := isValidRLE_rle T
  set dl := (extendBridge4 w (some a) eL eR (some b)).dropLast
  have hrdl := rle_dropLast_extendBridge4 h2 ha_ne' hb_ne' heL1 heR1
  set rs := rle w
  set mid := listSlice rs 1 (rs.length - 1)
  have hmid_len : mid.length = rs.length - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hlen_l : ([(some a, 1), ((rs[0]'(by omega)).1, eL)] ++ mid).length = rs.length := by
    simp [hmid_len]; omega
  have hrdl_len : (rle dl).length = rs.length + 1 := by
    simp only [dl, hrdl, List.length_append, List.length_cons, List.length_nil, hmid_len]; omega
  obtain ⟨idx, hidx_len, -, hfirst_ch, hmid_eq, hlast_ch, hlast_le⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle dl) hvalT (by omega)).mp
      (by rwa [expandRLE_rle, expandRLE_rle])
  have hS_ne : S ≠ [] := by
    intro hnil; subst hnil
    have hlenT1 : (rle T).length = 1 := by simp [T, rle_sentinelize_nil]
    omega
  have hrT := rle_sentinelize hS_ne
  have hT_last_none : ((rle T)[(rle T).length - 1]'(by omega)).1 = none := by
    have hlenT : (rle T).length = (rle S).length + 2 := by simp [T, hrT]
    have hget : (((none, 1) :: (rle S).map (fun p => (some p.1, p.2))) ++ [(none, 1)])[
        (rle S).length + 1]'(by simp) = (none, 1) := by
      rw [List.getElem_append_right (by simp)]; simp
    have hrT' : rle T = ((none, 1) :: (rle S).map (fun p => (some p.1, p.2))) ++ [(none, 1)] := by
      simpa [T, List.cons_append] using hrT
    have h1 := (getElem_eq_of_eq hrT' (by omega)
      (by omega : (rle T).length - 1 < _) _).trans hget
    rw [h1]
  have hdl_last_eq : (rle dl)[(rle dl).length - 1]'(by omega) =
      ((rs[rs.length - 1]'(by omega)).1, eR) := by
    have hidx_l : ([(some a, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
        [((rs[rs.length - 1]'(by omega)).1, eR)])[rs.length]'(by
          rw [List.length_append, hlen_l]; simp) = ((rs[rs.length - 1]'(by omega)).1, eR) := by
      rw [List.getElem_append_right (by rw [hlen_l])]
      exact (getElem_eq_of_eq rfl (j := 0) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
    exact (getElem_eq_of_eq hrdl (by omega) _ _).trans hidx_l
  have hlast_ne_end : idx + (rs.length + 1) < (rle T).length := by
    by_contra hge
    have heq_end : idx + ((rle dl).length - 1) = (rle T).length - 1 := by omega
    have hT_end := congrArg Prod.fst (getElem_eq_of_eq (l₁ := rle T) rfl heq_end
      (by omega) (by omega))
    have hch_none : ((rle dl)[(rle dl).length - 1]'(by omega)).1 = none := by
      rw [← hlast_ch, hT_end, hT_last_none]
    rw [hdl_last_eq] at hch_none
    have hβ_some : ((rs[rs.length - 1]'(by omega)).1) =
        some ((rle w₀)[(rle w₀).length - 1]'(by omega)).1 := by simp [rs, w, rle_map_some]
    rw [hβ_some] at hch_none; simp at hch_none
  set w' := bridgeFromRuns (rle T) idx (rs.length + 2)
  have hbr_props := isBridge_bridgeFromRuns hvalT (idx := idx) (len := rs.length + 2)
    (by omega) (by omega)
  have hrw' := rle_bridgeFromRuns hvalT (idx := idx) (len := rs.length + 2) (by omega) (by omega)
  have hfirst_ch' : ((rle T)[idx]'(by omega)).1 = some a := by
    have hdl0_lt : 0 < (rle dl).length := by omega
    have hdl0 : ((rle dl)[0]'hdl0_lt).1 = some a := by
      have heq := getElem_eq_of_eq hrdl (rfl : 0 = 0) hdl0_lt
        (by rw [List.length_append, hlen_l]; simp)
      rw [heq, List.getElem_append_left (by rw [hlen_l]; omega)]; simp
    rw [hfirst_ch, hdl0]
  set eR' := ((rle T)[idx + rs.length]'(by omega)).2
  set cR' := ((rle T)[idx + rs.length + 1]'(by omega)).1
  have hchR' : ((rle T)[idx + rs.length]'(by omega)).1 = (rs[rs.length - 1]'(by omega)).1 := by
    have hT_eq := congrArg Prod.fst (getElem_eq_of_eq (l₁ := rle T) rfl
      (by omega : idx + rs.length = idx + ((rle dl).length - 1)) (by omega) (by omega))
    rw [hT_eq, hlast_ch, hdl_last_eq]
  have heR_le' : eR ≤ eR' := by
    have hT_eq := congrArg Prod.snd (getElem_eq_of_eq (l₁ := rle T) rfl
      (by omega : idx + ((rle dl).length - 1) = idx + rs.length) (by omega) (by omega))
    have hle := hlast_le
    rw [hT_eq, hdl_last_eq] at hle
    exact hle
  have hcR'_ne : cR' ≠ (rs[rs.length - 1]'(by omega)).1 := by
    rw [← hchR']
    exact ((isValidRLE_iff_getElem.mp hvalT).2 (idx + rs.length) (by omega)).symm
  have hw'_eq : w' = extendBridge4 w (some a) eL eR' cR' := by
    rw [← expandRLE_rle w', ← expandRLE_rle (extendBridge4 _ _ _ _ _)]
    congr 1
    rw [hrw', rle_extendBridge4 h2 ha_ne' hcR'_ne heL1 (by omega)]
    have hlast_T : ((rle T)[idx + (rs.length + 2) - 1]'(by omega)).1 = cR' :=
      congrArg Prod.fst (getElem_eq_of_eq (l₁ := rle T) rfl
        (by omega : idx + (rs.length + 2) - 1 = idx + rs.length + 1) _ (by omega))
    rw [hfirst_ch', hlast_T, show idx + (rs.length + 2) - 1 = idx + rs.length + 1 by omega]
    have hslice_T : listSlice (rle T) (idx + 1) (idx + rs.length + 1) =
        [((rs[0]'(by omega)).1, eL)] ++ mid ++ [((rs[rs.length - 1]'(by omega)).1, eR')] := by
      refine List.ext_getElem
        (by rw [length_listSlice _ (by omega)]; simp [hmid_len]; omega)
        fun j hj₁ hj₂ => ?_
      have hj_lt : j < rs.length := by rw [length_listSlice _ (by omega)] at hj₁; omega
      rw [getElem_listSlice _ _ _ _ hj₁]
      by_cases hj0 : j = 0
      · subst hj0
        have hm := hmid_eq 1 le_rfl (by omega)
        have hdl1_lt : 1 < (rle dl).length := by omega
        have hdl1 : (rle dl)[1]'hdl1_lt = ((rs[0]'(by omega)).1, eL) := by
          have heq := getElem_eq_of_eq hrdl (rfl : 1 = 1) hdl1_lt
            (by rw [List.length_append, hlen_l]; simp; omega)
          rw [heq, List.getElem_append_left (by rw [hlen_l]; omega)]; simp [rs]
        simpa [hdl1] using hm
      · by_cases hjl : j = rs.length - 1
        · subst hjl
          rw [List.getElem_append_right (by simp [hmid_len]; omega), List.getElem_singleton]
          exact (getElem_eq_of_eq (l₁ := rle T) rfl
            (by omega : idx + 1 + (rs.length - 1) = idx + rs.length) _ (by omega)).trans
            (Prod.ext hchR' rfl)
        · rw [List.getElem_append_left (by simp [hmid_len]; omega),
            List.getElem_append_right (by simp; omega)]
          have hm := hmid_eq (1 + j) (by omega) (by omega)
          rw [getElem_eq_of_eq (l₁ := rle T) rfl (by omega : idx + 1 + j = idx + (1 + j))
            _ (by omega), hm]
          have hidx_m : ([(some a, 1), ((rs[0]'(by omega)).1, eL)] ++ mid ++
              [((rs[rs.length - 1]'(by omega)).1, eR)])[1 + j]'(by
                rw [List.length_append, hlen_l]; simp; omega) =
              mid[j - 1]'(by rw [hmid_len]; omega) := by
            rw [List.getElem_append_left (by rw [hlen_l]; omega),
              List.getElem_append_right (by simp; omega)]
            exact getElem_eq_of_eq rfl (by simp; omega) _ _
          exact ((getElem_eq_of_eq hrdl rfl _ _).trans hidx_m).trans
            (getElem_eq_of_eq rfl (by simp) _ _)
    rw [hslice_T]; simp [List.cons_append, List.append_assoc, cR', rs, mid]
  have hw'_K1 : w' ∈ K1 S w := by
    rw [mem_K1_iff]
    refine ⟨mem_bridgeSubstrings_iff.mpr ⟨by simpa [expandRLE_rle] using hbr_props.2.2,
      hbr_props.1⟩, ?_⟩
    rw [hw'_eq]
    exact (extendBridge4_props hbr_w ha_ne' hcR'_ne heL1 (by omega)).2.2
  refine ⟨(eR', cR'), mem_m4Edges_iff.mpr ⟨w', hw'_K1, ?_⟩, heR_le'⟩
  rw [hw'_eq]
  exact bridge4Tuple_extendBridge4 h2 ha_ne' hcR'_ne heL1 (by omega)

/-- If `(extendBridge4 w₀ a eL eR b).tail` occurs in `S`, then there is an edge
`((cL', eL'), (eR, some b)) ∈ E(G_{w₀})` with `eL ≤ eL'`. -/
theorem exists_m4Edge_of_tail_infix {S : List α} {w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S)
    {a b : α} {eL eR : ℕ}
    (ha_ne : a ≠ ((rle w₀)[0]'(by
      have := (isBridge_iff_rle.mp (isBridge_map_some_iff.mp
        (mem_bridgeSubstrings_iff.mp hw).2)).1; omega)).1)
    (hb_ne : b ≠ ((rle w₀)[(rle w₀).length - 1]'(by
      have := (isBridge_iff_rle.mp (isBridge_map_some_iff.mp
        (mem_bridgeSubstrings_iff.mp hw).2)).1; omega)).1)
    (heL1 : 1 ≤ eL) (heR1 : 1 ≤ eR)
    (hinf : (extendBridge4 w₀ a eL eR b).tail <:+: S) :
    ∃ vL, (vL, (eR, some b)) ∈ m4Edges S (w₀.map some) ∧ eL ≤ vL.2 := by
  obtain ⟨hbr_w, -, h2_0, h2⟩ := bridge_map_some_rle_ge_two hw
  set w := w₀.map some
  have ha_ne' : some a ≠ ((rle w)[0]'(by omega)).1 := by simp [w, rle_map_some, ha_ne]
  have hb_ne' : some b ≠ ((rle w)[(rle w).length - 1]'(by omega)).1 := by
    simp [w, rle_map_some, hb_ne]
  have htl_map : (extendBridge4 w₀ a eL eR b).tail.map some =
      (extendBridge4 w (some a) eL eR (some b)).tail := by
    rw [map_tail_comm, extendBridge4_map_some]
  have hinf_T : (extendBridge4 w (some a) eL eR (some b)).tail <:+: sentinelize S := by
    rw [← htl_map]; exact map_some_isInfix_sentinelize_iff.mpr hinf
  set T := sentinelize S
  have hvalT := isValidRLE_rle T
  set tl := (extendBridge4 w (some a) eL eR (some b)).tail
  have hrtl := rle_tail_extendBridge4 h2 ha_ne' hb_ne' heL1 heR1
  set rs := rle w
  set mid := listSlice rs 1 (rs.length - 1)
  have hmid_len : mid.length = rs.length - 2 := by
    rw [length_listSlice _ (by omega)]; omega
  have hlen_l : ([((rs[0]'(by omega)).1, eL)] ++ mid).length = rs.length - 1 := by
    simp [hmid_len]; omega
  have hrtl_len : (rle tl).length = rs.length + 1 := by
    simp only [tl, hrtl, List.length_append, List.length_cons, List.length_nil, hmid_len]; omega
  obtain ⟨idx, hidx_len, hfirst_le, hfirst_ch, hmid_eq, hlast_ch, -⟩ :=
    (isInfix_expandRLE_ge_two_iff (isValidRLE_rle tl) hvalT (by omega)).mp
      (by rwa [expandRLE_rle, expandRLE_rle])
  have hS_ne : S ≠ [] := by
    intro hnil; subst hnil
    have hlenT1 : (rle T).length = 1 := by simp [T, rle_sentinelize_nil]
    omega
  have hrT := rle_sentinelize hS_ne
  have hT_first_none : ((rle T)[0]'(by omega)).1 = none := by simp [T, hrT]
  have htl0_lt : 0 < (rle tl).length := by omega
  have htl_first : (rle tl)[0]'htl0_lt = ((rs[0]'(by omega)).1, eL) := by
    have heq := getElem_eq_of_eq hrtl (rfl : 0 = 0) htl0_lt
      (by rw [List.length_append, hlen_l]; simp)
    rw [heq, List.getElem_append_left (by rw [hlen_l]; omega)]; simp [rs]
  have hidx_pos : 1 ≤ idx := by
    by_contra h0
    have hidx0 : idx = 0 := by omega
    have hα_some : (rs[0]'(by omega)).1 = some ((rle w₀)[0]'(by omega)).1 := by
      simp [rs, w, rle_map_some]
    have hT0 := congrArg Prod.fst (getElem_eq_of_eq (l₁ := rle T) rfl hidx0
      (by omega) (by omega))
    have heq_opt : (none : Option α) = some ((rle w₀)[0]'(by omega)).1 := by
      rw [← hT_first_none, ← hT0, hfirst_ch, htl_first, hα_some]
    cases heq_opt
  set w' := bridgeFromRuns (rle T) (idx - 1) (rs.length + 2)
  have hbr_props := isBridge_bridgeFromRuns hvalT (idx := idx - 1) (len := rs.length + 2)
    (by omega) (by omega)
  have hrw' := rle_bridgeFromRuns hvalT (idx := idx - 1) (len := rs.length + 2)
    (by omega) (by omega)
  set cL' := ((rle T)[idx - 1]'(by omega)).1
  set eL' := ((rle T)[idx]'(by omega)).2
  have hchL' : ((rle T)[idx]'(by omega)).1 = (rs[0]'(by omega)).1 := by
    rw [hfirst_ch, htl_first]
  have heL_le' : eL ≤ eL' := by have hle := hfirst_le; rw [htl_first] at hle; exact hle
  have hcL'_ne : cL' ≠ (rs[0]'(by omega)).1 := by
    rw [← hchL']
    have := (isValidRLE_iff_getElem.mp hvalT).2 (idx - 1) (by omega)
    simpa [show idx - 1 + 1 = idx by omega] using this
  have hlast_ch' : ((rle T)[idx + rs.length]'(by omega)).1 = some b := by
    have htl_last : (rle tl)[(rle tl).length - 1]'(by omega) = (some b, 1) := by
      have hidx_l : ([((rs[0]'(by omega)).1, eL)] ++ mid ++
          [((rs[rs.length - 1]'(by omega)).1, eR), (some b, 1)])[rs.length]'(by
            rw [List.length_append, hlen_l]; simp; omega) = (some b, 1) := by
        rw [List.getElem_append_right (by rw [hlen_l]; omega)]
        exact (getElem_eq_of_eq rfl (j := 1) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
      exact (getElem_eq_of_eq hrtl (by omega) _ _).trans hidx_l
    have hT_eq := congrArg Prod.fst (getElem_eq_of_eq (l₁ := rle T) rfl
      (by omega : idx + rs.length = idx + ((rle tl).length - 1)) (by omega) (by omega))
    rw [hT_eq, hlast_ch, htl_last]
  have hw'_eq : w' = extendBridge4 w cL' eL' eR (some b) := by
    rw [← expandRLE_rle w', ← expandRLE_rle (extendBridge4 _ _ _ _ _)]
    congr 1
    rw [hrw', rle_extendBridge4 h2 hcL'_ne hb_ne' (by omega) heR1]
    have hlast_T : ((rle T)[idx - 1 + (rs.length + 2) - 1]'(by omega)).1 = some b := by
      rw [congrArg Prod.fst (getElem_eq_of_eq (l₁ := rle T) rfl
        (by omega : idx - 1 + (rs.length + 2) - 1 = idx + rs.length) _ (by omega)), hlast_ch']
    rw [hlast_T, show idx - 1 + (rs.length + 2) - 1 = idx + rs.length by omega]
    have hslice_T : listSlice (rle T) (idx - 1 + 1) (idx + rs.length) =
        [((rs[0]'(by omega)).1, eL')] ++ mid ++ [((rs[rs.length - 1]'(by omega)).1, eR)] := by
      refine List.ext_getElem
        (by rw [length_listSlice _ (by omega)]; simp [hmid_len]; omega)
        fun j hj₁ hj₂ => ?_
      have hj_lt : j < rs.length := by rw [length_listSlice _ (by omega)] at hj₁; omega
      rw [getElem_listSlice _ _ _ _ hj₁,
        getElem_eq_of_eq (l₁ := rle T) rfl (by omega : idx - 1 + 1 + j = idx + j) _ (by omega)]
      by_cases hj0 : j = 0
      · subst hj0; simp only [Nat.add_zero, List.singleton_append]
        exact Prod.ext hchL' rfl
      · rw [hmid_eq j (by omega) (by omega)]
        by_cases hjl : j = rs.length - 1
        · subst hjl
          rw [List.getElem_append_right (by simp [hmid_len]; omega), List.getElem_singleton]
          have hidx_r : ([((rs[0]'(by omega)).1, eL)] ++ mid ++
              [((rs[rs.length - 1]'(by omega)).1, eR), (some b, 1)])[rs.length - 1]'(by
                rw [List.length_append, hlen_l]; simp) =
              ((rs[rs.length - 1]'(by omega)).1, eR) := by
            rw [List.getElem_append_right (by rw [hlen_l])]
            exact (getElem_eq_of_eq rfl (j := 0) (by rw [hlen_l]; omega) _ (by simp)).trans rfl
          exact (getElem_eq_of_eq hrtl rfl _ _).trans hidx_r
        · rw [List.getElem_append_left (by simp [hmid_len]; omega),
            List.getElem_append_right (by simp; omega)]
          have hidx_m : ([((rs[0]'(by omega)).1, eL)] ++ mid ++
              [((rs[rs.length - 1]'(by omega)).1, eR), (some b, 1)])[j]'(by
                rw [List.length_append, hlen_l]; simp; omega) =
              mid[j - 1]'(by rw [hmid_len]; omega) := by
            rw [List.getElem_append_left (by rw [hlen_l]; omega),
              List.getElem_append_right (by simp; omega)]
            exact getElem_eq_of_eq rfl (by simp) _ _
          exact ((getElem_eq_of_eq hrtl rfl _ _).trans hidx_m).trans
            (getElem_eq_of_eq rfl (by simp) _ _)
    rw [hslice_T]; simp [List.cons_append, List.append_assoc, cL', rs, mid]
  have hw'_K1 : w' ∈ K1 S w := by
    rw [mem_K1_iff]
    refine ⟨mem_bridgeSubstrings_iff.mpr ⟨by simpa [expandRLE_rle] using hbr_props.2.2,
      hbr_props.1⟩, ?_⟩
    rw [hw'_eq]
    exact (extendBridge4_props hbr_w hcL'_ne hb_ne' (by omega) heR1).2.2
  refine ⟨(cL', eL'), mem_m4Edges_iff.mpr ⟨w', hw'_K1, ?_⟩, heL_le'⟩
  rw [hw'_eq]
  exact bridge4Tuple_extendBridge4 h2 hcL'_ne hb_ne' (by omega) heR1

private theorem dropLast_extendBridge4_infix_iff {S : List α} {w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S)
    {a : α} {eL eR : ℕ} {b : α}
    (hvL : (some a, eL) ∈ m4VL S (w₀.map some))
    (hvR : (eR, some b) ∈ m4VR S (w₀.map some)) :
    (extendBridge4 w₀ a eL eR b).dropLast <:+: S ↔ eR ≤ m4MaxER S (w₀.map some) (some a, eL) := by
  obtain ⟨-, h2_0, h2, ha_ne, hb_ne, ha_ne', hb_ne', heL1, heR1⟩ :=
    m4VL_m4VR_extend_params hw hvL hvR
  set w := w₀.map some
  rw [le_m4MaxER_iff hvL]
  constructor
  · exact exists_m4Edge_of_dropLast_infix hw ha_ne hb_ne heL1 heR1
  · rintro ⟨⟨eR', cR'⟩, he, heR_le'⟩
    obtain ⟨w', hw'K, ht'⟩ := mem_m4Edges_iff.mp he
    have hsp' := K1_bridge4Tuple_spec hw hw'K; rw [ht'] at hsp'
    have hw'_inf : w' <:+: sentinelize S := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hw'K).1).1
    have hdl_map : (extendBridge4 w₀ a eL eR b).dropLast.map some =
        (extendBridge4 w (some a) eL eR (some b)).dropLast := by
      rw [map_dropLast_comm, extendBridge4_map_some]
    rw [← map_some_isInfix_sentinelize_iff, hdl_map]
    have hrdl := rle_dropLast_extendBridge4 h2 ha_ne' hb_ne' heL1 heR1
    have hw'_rle : rle w' = [(some a, 1), (((rle w)[0]'(by omega)).1, eL)] ++
        listSlice (rle w) 1 ((rle w).length - 1) ++
        [(((rle w)[(rle w).length - 1]'(by omega)).1, eR'), (cR', 1)] := by
      rw [← hsp'.2.2.2.2]; exact rle_extendBridge4 h2 hsp'.1 hsp'.2.1 hsp'.2.2.1 hsp'.2.2.2.1
    have hdl_inf_w' : (extendBridge4 w (some a) eL eR (some b)).dropLast <:+: w' := by
      rw [← expandRLE_rle (extendBridge4 w (some a) eL eR (some b)).dropLast, ← expandRLE_rle w',
        hrdl, hw'_rle]
      simp only [expandRLE_append, expandRLE_cons, expandRLE_nil,
        List.append_nil, List.replicate_one, List.singleton_append]
      have hrep : List.replicate eR ((rle w)[(rle w).length - 1]'(by omega)).1 ++
          List.replicate (eR' - eR) ((rle w)[(rle w).length - 1]'(by omega)).1 =
          List.replicate eR' ((rle w)[(rle w).length - 1]'(by omega)).1 := by
        rw [← List.replicate_add, Nat.add_sub_cancel' heR_le']
      refine ⟨[], List.replicate (eR' - eR) ((rle w)[(rle w).length - 1]'(by omega)).1 ++ [cR'], ?_⟩
      simp only [List.nil_append, List.append_assoc, ← hrep]
    exact hdl_inf_w'.trans hw'_inf

private theorem tail_extendBridge4_infix_iff {S : List α} {w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S)
    {a : α} {eL eR : ℕ} {b : α}
    (hvL : (some a, eL) ∈ m4VL S (w₀.map some))
    (hvR : (eR, some b) ∈ m4VR S (w₀.map some)) :
    (extendBridge4 w₀ a eL eR b).tail <:+: S ↔ eL ≤ m4MaxEL S (w₀.map some) (eR, some b) := by
  obtain ⟨-, h2_0, h2, ha_ne, hb_ne, ha_ne', hb_ne', heL1, heR1⟩ :=
    m4VL_m4VR_extend_params hw hvL hvR
  set w := w₀.map some
  rw [le_m4MaxEL_iff hvR]
  constructor
  · exact exists_m4Edge_of_tail_infix hw ha_ne hb_ne heL1 heR1
  · rintro ⟨⟨cL', eL'⟩, he, heL_le'⟩
    obtain ⟨w', hw'K, ht'⟩ := mem_m4Edges_iff.mp he
    have hsp' := K1_bridge4Tuple_spec hw hw'K; rw [ht'] at hsp'
    have hw'_inf : w' <:+: sentinelize S := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hw'K).1).1
    have htl_map : (extendBridge4 w₀ a eL eR b).tail.map some =
        (extendBridge4 w (some a) eL eR (some b)).tail := by
      rw [map_tail_comm, extendBridge4_map_some]
    rw [← map_some_isInfix_sentinelize_iff, htl_map]
    have hrtl := rle_tail_extendBridge4 h2 ha_ne' hb_ne' heL1 heR1
    have hw'_rle : rle w' = [(cL', 1), (((rle w)[0]'(by omega)).1, eL')] ++
        listSlice (rle w) 1 ((rle w).length - 1) ++
        [(((rle w)[(rle w).length - 1]'(by omega)).1, eR), (some b, 1)] := by
      rw [← hsp'.2.2.2.2]; exact rle_extendBridge4 h2 hsp'.1 hsp'.2.1 hsp'.2.2.1 hsp'.2.2.2.1
    have htl_inf_w' : (extendBridge4 w (some a) eL eR (some b)).tail <:+: w' := by
      rw [← expandRLE_rle (extendBridge4 w (some a) eL eR (some b)).tail, ← expandRLE_rle w',
        hrtl, hw'_rle]
      simp only [expandRLE_append, expandRLE_cons, expandRLE_nil,
        List.append_nil, List.replicate_one, List.singleton_append]
      have hrep : List.replicate (eL' - eL) ((rle w)[0]'(by omega)).1 ++
          List.replicate eL ((rle w)[0]'(by omega)).1 =
          List.replicate eL' ((rle w)[0]'(by omega)).1 := by
        rw [← List.replicate_add, Nat.sub_add_cancel heL_le']
      refine ⟨cL' :: List.replicate (eL' - eL) ((rle w)[0]'(by omega)).1, [], ?_⟩
      simp only [List.append_nil, List.cons_append, List.append_assoc, ← hrep]
    exact htl_inf_w'.trans hw'_inf

/-- **Lemma 18** (`M4_mawequal`, `main.tex:913-924`, sharp repaired statement): for any
sentinel-free bridge `w₀` (`w₀.map some ∈ ℬ`), non-sentinel left vertex `(some a, e_L) ∈ V_L`,
and non-sentinel right vertex `(e_R, some b) ∈ V_R` of `G_{w₀}`, the extended word
`a α^{e_L} u β^{e_R} b` is a type-4 MAW of `S` iff `(v_L, v_R) ∉ E`,
`e_R ≤ e_R(E^{LR}_max(v_L))`, and `e_L ≤ e_L(E^{RL}_max(v_R))`. -/
theorem m4_mawequal [Fintype α] {S : List α} {w₀ : List α}
    (hw : w₀.map some ∈ bridgeSubstrings S)
    {a b : α} {eL eR : ℕ}
    (hvL : (some a, eL) ∈ m4VL S (w₀.map some))
    (hvR : (eR, some b) ∈ m4VR S (w₀.map some)) :
    extendBridge4 w₀ a eL eR b ∈ M4 S ↔
      ((some a, eL), (eR, some b)) ∉ m4Edges S (w₀.map some) ∧
      eR ≤ m4MaxER S (w₀.map some) (some a, eL) ∧
      eL ≤ m4MaxEL S (w₀.map some) (eR, some b) := by
  obtain ⟨hbr_w0, h2_0, h2, ha_ne, hb_ne, ha_ne', hb_ne', heL1, heR1⟩ :=
    m4VL_m4VR_extend_params hw hvL hvR
  set w := w₀.map some
  have hprops := extendBridge4_props hbr_w0 ha_ne hb_ne heL1 heR1
  have ht4 : IsType4 (extendBridge4 w₀ a eL eR b) :=
    isType4_iff.mpr ⟨by have := hprops.2.1; simp only [rleSize_eq_length_rle] at this ⊢; omega,
      hprops.1⟩
  have hlen2 : 2 ≤ (extendBridge4 w₀ a eL eR b).length :=
    le_trans (by omega : 2 ≤ 4) (le_trans (isType4_iff.mp ht4).1 (rleSize_le_length _))
  have hne : extendBridge4 w₀ a eL eR b ≠ [] := fun h => by rw [h] at hlen2; simp at hlen2
  have hnot_inf_iff : ¬ (extendBridge4 w₀ a eL eR b <:+: S) ↔
      ((some a, eL), (eR, some b)) ∉ m4Edges S w := by
    constructor
    · intro hnot hmem
      obtain ⟨w', hw'K, ht'⟩ := mem_m4Edges_iff.mp hmem
      have hsp' := K1_bridge4Tuple_spec hw hw'K; rw [ht'] at hsp'
      have hw'_eq : w' = (extendBridge4 w₀ a eL eR b).map some := by
        rw [← hsp'.2.2.2.2, extendBridge4_map_some]
      have hinf : (extendBridge4 w₀ a eL eR b).map some <:+: sentinelize S :=
        hw'_eq ▸ (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hw'K).1).1
      exact hnot (map_some_isInfix_sentinelize_iff.mp hinf)
    · intro hnot hinf
      have hinf_s : (extendBridge4 w₀ a eL eR b).map some <:+: sentinelize S :=
        map_some_isInfix_sentinelize_iff.mpr hinf
      have hbr_s : IsBridge ((extendBridge4 w₀ a eL eR b).map some) :=
        isBridge_map_some_iff.mpr hprops.1
      have hsh_s : shrinkBridgeOnce ((extendBridge4 w₀ a eL eR b).map some) = w := by
        rw [shrinkBridgeOnce_map_some (isType4_iff.mp ht4).1, hprops.2.2]
      have hK1 : (extendBridge4 w₀ a eL eR b).map some ∈ K1 S w :=
        mem_K1_iff.mpr ⟨mem_bridgeSubstrings_iff.mpr ⟨hinf_s, hbr_s⟩, hsh_s⟩
      apply hnot
      rw [mem_m4Edges_iff]
      refine ⟨(extendBridge4 w₀ a eL eR b).map some, hK1, ?_⟩
      rw [extendBridge4_map_some]
      exact bridge4Tuple_extendBridge4 h2 ha_ne' hb_ne' heL1 heR1
  rw [mem_M4_iff, and_iff_left ht4, isMAW_iff_dropLast_tail]
  simp only [hne, ne_eq, not_false_eq_true, true_and, hnot_inf_iff,
    dropLast_extendBridge4_infix_iff hw hvL hvR,
    tail_extendBridge4_infix_iff hw hvL hvR, w]

/-- Counterexample witnessing why Lemma 18 (`M4_mawequal`, `main.tex:913-924`) requires both:
(1) restricting output pairs `(v_L, v_R)` to non-sentinel characters (`c_L ≠ $`, `c_R ≠ $`),
    since on `S = ab²cdab²e` and `w = ab`, the sentinel pair `(($, 1), (2, e))` satisfies all
    three conditions of `main.tex:919-923` yet yields `$ab²e ∉ Σ*`; and
(2) retaining `$`-edges in `E(G_w)` when computing `E^{LR}_max` and `E^{RL}_max`, since
    `dab²c ∈ ℳ₄(S)` relies on the sentinel edge `(($, 1), (2, c)) ∈ E(G_{ab})`. -/
theorem m4_mawequal_sentinel_counterexample :
    let S : List (Fin 5) := [0, 1, 1, 2, 3, 0, 1, 1, 4]
    let w : List (Option (Fin 5)) := [some 0, some 1]
    w ∈ bridgeSubstrings S ∧
    (none, 1) ∈ m4VL S w ∧ (2, some 4) ∈ m4VR S w ∧
    ((none, 1), (2, some 4)) ∉ m4Edges S w ∧
    2 ≤ m4MaxER S w (none, 1) ∧
    1 ≤ m4MaxEL S w (2, some 4) ∧
    (∀ z : List (Fin 5), z.map some ≠ extendBridge4 w none 1 2 (some 4)) ∧
    extendBridge4 [0, 1] (3 : Fin 5) 1 2 2 ∈ M4 S ∧
    (∀ vL, (vL, (2, some 2)) ∈ m4Edges S w → vL.1 = none) := by
  intro S w
  set w₁ : List (Option (Fin 5)) := [none, some 0, some 1, some 1, some 2]
  set w₂ : List (Option (Fin 5)) := [some 3, some 0, some 1, some 1, some 4]
  have hw : w ∈ bridgeSubstrings S := by
    rw [mem_bridgeSubstrings_iff]
    refine ⟨⟨[none], [some 1, some 2, some 3, some 0, some 1, some 1, some 4, none], by decide⟩,
      isBridge_iff_rle.mpr (by decide)⟩
  have hw1_K1 : w₁ ∈ K1 S w := by
    rw [mem_K1_iff, mem_bridgeSubstrings_iff]
    refine ⟨⟨⟨[], [some 3, some 0, some 1, some 1, some 4, none], by decide⟩,
      isBridge_iff_rle.mpr (by decide)⟩, ?_⟩
    rw [← expandRLE_rle (shrinkBridgeOnce w₁), rle_shrinkBridgeOnce (by decide)]; decide
  have hw2_K1 : w₂ ∈ K1 S w := by
    rw [mem_K1_iff, mem_bridgeSubstrings_iff]
    refine ⟨⟨⟨[none, some 0, some 1, some 1, some 2], [none], by decide⟩,
      isBridge_iff_rle.mpr (by decide)⟩, ?_⟩
    rw [← expandRLE_rle (shrinkBridgeOnce w₂), rle_shrinkBridgeOnce (by decide)]; decide
  have hK1_eq : K1 S w = {w₁, w₂} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      have hbr_x : IsBridge x := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hx).1).2
      have hsh_x : shrinkBridgeOnce x = w := (mem_K1_iff.mp hx).2
      have h4 : 4 ≤ rleSize x :=
        four_le_rleSize_of_isBridge_shrinkBridgeOnce
          (by rw [hsh_x]; exact (mem_bridgeSubstrings_iff.mp hw).2)
      have hsz_x : rleSize x = 4 := by
        have h := (shrinkBridgeOnce_props h4).2.1
        rw [hsh_x] at h
        have hw_sz : rleSize w = 2 := by decide
        omega
      have hinf_x : x <:+: sentinelize S := (mem_bridgeSubstrings_iff.mp (mem_K1_iff.mp hx).1).1
      obtain ⟨idx, hidx_mem⟩ := Finset.card_pos.mp (by
        rw [← countOcc_eq_card_bridgeRunIdxs hbr_x]
        exact countOcc_pos_iff.mpr hinf_x)
      have hx_from := eq_bridgeFromRuns_of_mem_bridgeRunIdxs hbr_x hidx_mem
      have hlen_rT : (rle (sentinelize S)).length = 9 := by decide
      have hidx_lt : idx + 4 ≤ 9 := by
        have := ((mem_bridgeRunIdxs_iff (isBridge_iff_rle.mp hbr_x).1).mp hidx_mem).1
        rw [show (rle x).length = 4 from hsz_x, hlen_rT] at this; exact this
      rw [hx_from, hsz_x] at hsh_x ⊢
      have hidx_le5 : idx ≤ 5 := by omega
      have hvalT := isValidRLE_rle (sentinelize S)
      interval_cases idx
      · left
        rw [← expandRLE_rle (bridgeFromRuns _ _ _),
          rle_bridgeFromRuns hvalT (by decide) (by decide)]
        decide
      · exfalso
        have hu : bridgeFromRuns (rle (sentinelize S)) 1 4 =
            [some 0, some 1, some 1, some 2, some 3] := by
          rw [← expandRLE_rle (bridgeFromRuns _ _ _),
            rle_bridgeFromRuns hvalT (by decide) (by decide)]
          decide
        rw [hu] at hsh_x
        have h := congrArg rle hsh_x
        rw [rle_shrinkBridgeOnce (by decide)] at h
        exact absurd h (by decide)
      · exfalso
        have hu : bridgeFromRuns (rle (sentinelize S)) 2 4 =
            [some 1, some 2, some 3, some 0] := by
          rw [← expandRLE_rle (bridgeFromRuns _ _ _),
            rle_bridgeFromRuns hvalT (by decide) (by decide)]
          decide
        rw [hu] at hsh_x
        have h := congrArg rle hsh_x
        rw [rle_shrinkBridgeOnce (by decide)] at h
        exact absurd h (by decide)
      · exfalso
        have hu : bridgeFromRuns (rle (sentinelize S)) 3 4 =
            [some 2, some 3, some 0, some 1] := by
          rw [← expandRLE_rle (bridgeFromRuns _ _ _),
            rle_bridgeFromRuns hvalT (by decide) (by decide)]
          decide
        rw [hu] at hsh_x
        have h := congrArg rle hsh_x
        rw [rle_shrinkBridgeOnce (by decide)] at h
        exact absurd h (by decide)
      · right
        rw [← expandRLE_rle (bridgeFromRuns _ _ _),
          rle_bridgeFromRuns hvalT (by decide) (by decide)]
        decide
      · exfalso
        have hu : bridgeFromRuns (rle (sentinelize S)) 5 4 =
            [some 0, some 1, some 1, some 4, none] := by
          rw [← expandRLE_rle (bridgeFromRuns _ _ _),
            rle_bridgeFromRuns hvalT (by decide) (by decide)]
          decide
        rw [hu] at hsh_x
        have h := congrArg rle hsh_x
        rw [rle_shrinkBridgeOnce (by decide)] at h
        exact absurd h (by decide)
    · rintro (rfl | rfl)
      · exact hw1_K1
      · exact hw2_K1
  have hbt1 : bridge4Tuple w₁ = (none, 1, 2, some 2) := by decide
  have hbt2 : bridge4Tuple w₂ = (some 3, 1, 2, some 4) := by decide
  have he1 : ((none, 1), (2, some 2)) ∈ m4Edges S w :=
    mem_m4Edges_iff.mpr ⟨w₁, hw1_K1, hbt1⟩
  have he2 : ((some 3, 1), (2, some 4)) ∈ m4Edges S w :=
    mem_m4Edges_iff.mpr ⟨w₂, hw2_K1, hbt2⟩
  have hedges_eq : m4Edges S w = {((none, 1), (2, some 2)), ((some 3, 1), (2, some 4))} := by
    ext e
    rcases e with ⟨⟨a, i⟩, ⟨j, b⟩⟩
    rw [mem_m4Edges_iff, hK1_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      hbt1, hbt2, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
      · left; exact ⟨⟨h1.symm, h2.symm⟩, ⟨h3.symm, h4.symm⟩⟩
      · right; exact ⟨⟨h1.symm, h2.symm⟩, ⟨h3.symm, h4.symm⟩⟩
    · rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
      · left; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
      · right; exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩
  have hvL_s : (none, 1) ∈ m4VL S w := mem_m4VL_iff.mpr ⟨_, he1⟩
  have hvR_e : (2, some 4) ∈ m4VR S w := mem_m4VR_iff.mpr ⟨_, he2⟩
  have hvL_d : (some 3, 1) ∈ m4VL S w := mem_m4VL_iff.mpr ⟨_, he2⟩
  have hvR_c : (2, some 2) ∈ m4VR S w := mem_m4VR_iff.mpr ⟨_, he1⟩
  have hnotE : ((none, 1), (2, some 4)) ∉ m4Edges S w := by rw [hedges_eq]; decide
  have hmaxER : 2 ≤ m4MaxER S w (none, 1) := (le_m4MaxER_iff hvL_s).mpr ⟨_, he1, le_rfl⟩
  have hmaxEL : 1 ≤ m4MaxEL S w (2, some 4) := (le_m4MaxEL_iff hvR_e).mpr ⟨_, he2, le_rfl⟩
  have hnot_sigma : ∀ z : List (Fin 5), z.map some ≠ extendBridge4 w none 1 2 (some 4) := by
    intro z h
    have hnone : none ∈ extendBridge4 w none 1 2 (some 4) := by decide
    rw [← h, List.mem_map] at hnone
    obtain ⟨_, _, hc⟩ := hnone; simp at hc
  have hgen_maw : extendBridge4 [0, 1] (3 : Fin 5) 1 2 2 ∈ M4 S := by
    rw [m4_mawequal hw hvL_d hvR_c]
    refine ⟨?_,
      (le_m4MaxER_iff hvL_d).mpr ⟨_, he2, le_rfl⟩,
      (le_m4MaxEL_iff hvR_c).mpr ⟨_, he1, le_rfl⟩⟩
    change ((some 3, 1), (2, some 2)) ∉ m4Edges S w
    rw [hedges_eq]; decide
  have honly_sent : ∀ vL, (vL, (2, some 2)) ∈ m4Edges S w → vL.1 = none := by
    intro vL hvL
    rw [hedges_eq] at hvL
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hvL
    rcases hvL with ⟨rfl, _⟩ | ⟨-, h⟩
    · rfl
    · simp at h
  exact ⟨hw, hvL_s, hvR_e, hnotE, hmaxER, hmaxEL, hnot_sigma, hgen_maw, honly_sent⟩

end BipartiteGraph

end Papers.arxiv_2202_13591
