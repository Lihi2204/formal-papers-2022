module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nayana Shibu Deepthi, "Super edge-magic
   total strength of some unicyclic graphs", arXiv:2212.05329, https://arxiv.org/abs/2212.05329v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_05329.Basic
public import Papers.arxiv_2212_05329.PairPlusOneDefs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit `1 ≤ k` Labeling for `G(n; k, r)` (`\eqref{eq:semlabel2}`)

This module formalizes the explicit super edge-magic total vertex labeling `\eqref{eq:semlabel2}`
for `1 ≤ k` and its extension in the proof of Theorem `\label{thm:3}` from Section 4 of Nayana
Shibu Deepthi, *Super edge-magic total strength of some unicyclic
graphs*, `arXiv:2212.05329` (`main.tex`, lines 1071–1115). All
results are proved under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2212_05329`:

* `Papers.arxiv_2212_05329.pairFCyc`,
  `Papers.arxiv_2212_05329.pairFCyc_def`:
  canonical odd-cycle vertex numbering (`\eqref{eq:semlabel1}`).
* `Papers.arxiv_2212_05329.pairVertexLabelingPos`,
  `Papers.arxiv_2212_05329.pairVertexLabelingPos_def`,
  `Papers.arxiv_2212_05329.pairVertexLabelingPos_inl`,
  `Papers.arxiv_2212_05329.pairVertexLabelingPos_inr`:
  explicit vertex labeling `\eqref{eq:semlabel2}` for `G(n; k, r)` when `1 ≤ k`.
* `Papers.arxiv_2212_05329.pairLabelingPos`,
  `Papers.arxiv_2212_05329.pairLabelingPos_def`,
  `Papers.arxiv_2212_05329.pairLabelingPos_inl`,
  `Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_pairLabelingPos`:
  super edge-magic total extension of `pairVertexLabelingPos` with magic constant
  `2 * n * (k + 1) + 4 + (n + 3) / 2`.

## Source correspondence

Corresponds to `main.tex`, Section 4,
lines 1071–1115 (`\eqref{eq:semlabel1}`–`\eqref{eq:semlabel2}` and `\eqref{eq:5}` in the proof of
Theorem `\label{thm:3}`):
`Papers.arxiv_2212_05329.pairFCyc`,
`Papers.arxiv_2212_05329.pairVertexLabelingPos`,
`Papers.arxiv_2212_05329.pairLabelingPos`, and
`Papers.arxiv_2212_05329.isSuperEdgeMagicTotalWith_pairLabelingPos`.
-/

public section

namespace Papers.arxiv_2212_05329

open SimpleGraph

/-! ### 3. Explicit Super Edge-Magic Total Labeling for `1 ≤ k` (`\eqref{eq:semlabel2}`) -/

section PairPosLabeling

private lemma bijOn_of_mapsTo_of_surjOn_pair {α : Type*} [Fintype α] {f : α → ℕ} {S : Finset ℕ}
    (hcard : Fintype.card α = S.card)
    (hmaps : ∀ x : α, f x ∈ S)
    (hsurj : ∀ m ∈ S, ∃ x : α, f x = m) :
    Set.BijOn f Set.univ (S : Set ℕ) := by
  have himg : Finset.univ.image f = S := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro m hm; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hm; exact hmaps x
    · intro m hm
      obtain ⟨x, hx⟩ := hsurj m hm
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hx⟩
  have hinj : Set.InjOn f (Finset.univ : Finset α) :=
    Finset.card_image_iff.mp (by rw [himg, Finset.card_univ, hcard])
  exact ⟨fun x _ ↦ hmaps x, fun x₁ _ x₂ _ h ↦ hinj (Finset.mem_univ x₁) (Finset.mem_univ x₂) h,
    fun m hm ↦ let ⟨x, hx⟩ := hsurj m hm; ⟨x, Set.mem_univ x, hx⟩⟩

/-- Canonical odd-cycle vertex numbering used in `pairVertexLabelingPos`. -/
def pairFCyc (n : ℕ) (i : Fin n) : ℕ :=
  if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1

lemma pairFCyc_def (n : ℕ) (i : Fin n) :
    pairFCyc n i = if Even i.1 then i.1 / 2 + 1 else (n + i.1) / 2 + 1 := by
  simp only [pairFCyc]

private lemma pairFCyc_range {s : ℕ} (i : Fin (2 * s + 1)) :
    1 ≤ pairFCyc (2 * s + 1) i ∧ pairFCyc (2 * s + 1) i ≤ 2 * s + 1 := by
  have hi := i.isLt
  unfold pairFCyc
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he; rw [ite_eq_left ⟨r, hir⟩]; omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he; rw [ite_eq_right he]; omega

private lemma pairFCyc_inv (s v : ℕ) (hv1 : 1 ≤ v) (hvn : v ≤ 2 * s + 1) :
    ∃ i : Fin (2 * s + 1), pairFCyc (2 * s + 1) i = v := by
  by_cases hvs : v ≤ s + 1
  · refine ⟨⟨2 * (v - 1), by omega⟩, ?_⟩
    unfold pairFCyc; rw [ite_eq_left ⟨v - 1, by dsimp; ring⟩]; dsimp; omega
  · refine ⟨⟨2 * (v - (s + 2)) + 1, by omega⟩, ?_⟩
    unfold pairFCyc; rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨v - (s + 2), rfl⟩)]; dsimp; omega

private lemma pairFCyc_edge_last {s : ℕ} (i : Fin (2 * s + 1)) (hi : i.1 = 2 * s) :
    pairFCyc (2 * s + 1) i + pairFCyc (2 * s + 1) (i + 1) = s + 2 := by
  have : NeZero (2 * s + 1) := ⟨by omega⟩
  have hi_even : Even i.1 := ⟨s, by omega⟩
  have hi1_val : (i + 1).1 = 0 := by simp [Fin.val_add, hi]
  have hi1_even : Even (i + 1).1 := ⟨0, by omega⟩
  unfold pairFCyc; rw [ite_eq_left hi_even, ite_eq_left hi1_even, hi, hi1_val]; omega

private lemma pairFCyc_edge_lt {s : ℕ} (hs : 1 ≤ s) (i : Fin (2 * s + 1)) (hi : i.1 < 2 * s) :
    pairFCyc (2 * s + 1) i + pairFCyc (2 * s + 1) (i + 1) = s + 2 + (i.1 + 1) := by
  have hi1_val : (i + 1).1 = i.1 + 1 := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < 2 * s + 1),
      Nat.mod_eq_of_lt (by omega)]
  unfold pairFCyc; rw [hi1_val]
  by_cases he : Even i.1
  · obtain ⟨r, hir⟩ := he
    have ho : ¬Even (i.1 + 1) := Nat.not_even_iff_odd.mpr ⟨r, by omega⟩
    rw [ite_eq_left ⟨r, hir⟩, ite_eq_right ho]; omega
  · obtain ⟨r, hir⟩ := Nat.not_even_iff_odd.mp he
    have he1 : Even (i.1 + 1) := ⟨r + 1, by omega⟩
    rw [ite_eq_right he, ite_eq_left he1]; omega

private lemma pairFCyc_at_r {s t : ℕ} (hts : t < s) :
    pairFCyc (2 * s + 1) ⟨2 * t, by omega⟩ = t + 1 := by
  unfold pairFCyc; rw [ite_eq_left ⟨t, by dsimp; ring⟩]; dsimp; omega

private lemma pairFCyc_at_nr {s t : ℕ} (hts : t < s) :
    pairFCyc (2 * s + 1) ⟨2 * s + 1 - (2 * t + 1) - 1, by omega⟩ = 2 * s + 1 - t := by
  unfold pairFCyc
  have ho : ¬Even (2 * s + 1 - (2 * t + 1) - 1) :=
    Nat.not_even_iff_odd.mpr ⟨s - t - 1, by omega⟩
  rw [ite_eq_right ho]; dsimp; omega

/-- Explicit vertex labeling for `G(n; k, r)` when `1 ≤ k`. -/
def pairVertexLabelingPos (n k r : ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) → ℕ
  | Sum.inl i => pairFCyc n i
  | Sum.inr ⟨i, j⟩ =>
    let v := pairFCyc n i
    if j.1 + 1 < k then n * (k + 1 - j.1) + 2 - 2 * v
    else if j.1 + 1 = k then
      if v ≤ (n + 1) / 2 then 2 * n + 2 - 2 * v
      else if v ≤ n - ((r - 1) / 2 + 1) then n * (k + 2) + 4 - 2 * v
      else n * (k + 2) + 2 - 2 * v
    else
      if i.1 + 1 = r then n * (k + 1) + 2 else n * k + r + 3

lemma pairVertexLabelingPos_def (n k r : ℕ) :
    pairVertexLabelingPos n k r = fun
      | Sum.inl i => pairFCyc n i
      | Sum.inr ⟨i, j⟩ =>
        let v := pairFCyc n i
        if j.1 + 1 < k then n * (k + 1 - j.1) + 2 - 2 * v
        else if j.1 + 1 = k then
          if v ≤ (n + 1) / 2 then 2 * n + 2 - 2 * v
          else if v ≤ n - ((r - 1) / 2 + 1) then n * (k + 2) + 4 - 2 * v
          else n * (k + 2) + 2 - 2 * v
        else
          if i.1 + 1 = r then n * (k + 1) + 2 else n * k + r + 3 := by
  funext x; rcases x with i | ⟨i, j⟩ <;> simp only [pairVertexLabelingPos]

@[simp]
lemma pairVertexLabelingPos_inl (n k r : ℕ) (i : Fin n) :
    pairVertexLabelingPos n k r (Sum.inl i) = pairFCyc n i := by
  simp only [pairVertexLabelingPos]

@[simp]
lemma pairVertexLabelingPos_inr (n k r : ℕ) (p : Σ i : Fin n, Fin (kPair n k r i)) :
    pairVertexLabelingPos n k r (Sum.inr p) =
      let v := pairFCyc n p.1
      if p.2.1 + 1 < k then n * (k + 1 - p.2.1) + 2 - 2 * v
      else if p.2.1 + 1 = k then
        if v ≤ (n + 1) / 2 then 2 * n + 2 - 2 * v
        else if v ≤ n - ((r - 1) / 2 + 1) then n * (k + 2) + 4 - 2 * v
        else n * (k + 2) + 2 - 2 * v
      else
        if p.1.1 + 1 = r then n * (k + 1) + 2 else n * k + r + 3 := by
  simp only [pairVertexLabelingPos]

private lemma mapsTo_pairVertexLabelingPos
    {s k t : ℕ} (hk1 : 1 ≤ k) (hts : t < s)
    (x : Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (kPair (2 * s + 1) k (2 * t + 1) i)) :
    pairVertexLabelingPos (2 * s + 1) k (2 * t + 1) x ∈
      Finset.Icc 1 ((2 * s + 1) * (k + 1) + 2) := by
  have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  have hr_sub : (2 * t + 1 - 1) / 2 + 1 = t + 1 := by omega
  have htot_k : (2 * s + 1) * (k + 1) = (2 * s + 1) * k + (2 * s + 1) := by ring
  have hk2_eq : (2 * s + 1) * (k + 2) = (2 * s + 1) * (k + 1) + (2 * s + 1) := by ring
  rcases x with i | ⟨i, j⟩
  · rw [Finset.mem_Icc, pairVertexLabelingPos_inl]
    have ⟨h1, h2⟩ := pairFCyc_range i
    have hle : 2 * s + 1 ≤ (2 * s + 1) * (k + 1) + 2 := by nlinarith
    exact ⟨h1, h2.trans hle⟩
  · rw [Finset.mem_Icc, pairVertexLabelingPos_inr]
    dsimp only
    have ⟨hv1, hv2⟩ := pairFCyc_range i
    have hj_lt := j.isLt
    by_cases hj1 : j.1 + 1 < k
    · rw [ite_eq_left hj1]
      have h3 : 3 ≤ k + 1 - j.1 := by omega
      have hmul1 : (2 * s + 1) * 3 ≤ (2 * s + 1) * (k + 1 - j.1) := Nat.mul_le_mul_left _ h3
      have hmul2 : (2 * s + 1) * (k + 1 - j.1) ≤ (2 * s + 1) * (k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · by_cases hj2 : j.1 + 1 = k
      · rw [ite_eq_right hj1, ite_eq_left hj2, hdiv, hr_sub]
        by_cases hv_low : pairFCyc (2 * s + 1) i ≤ s + 1
        · rw [ite_eq_left hv_low]
          have hle : 2 * (2 * s + 1) ≤ (2 * s + 1) * (k + 1) := by nlinarith
          omega
        · rw [ite_eq_right hv_low]
          have h3 : 3 * (2 * s + 1) ≤ (2 * s + 1) * (k + 2) := by nlinarith
          split_ifs <;> omega
      · rw [ite_eq_right hj1, ite_eq_right hj2]
        by_cases hir : i.1 + 1 = 2 * t + 1
        · rw [ite_eq_left hir]; omega
        · rw [ite_eq_right hir]; omega

private lemma surjOn_pairVertexLabelingPos_le_mul
    {s k t : ℕ} (hs : 1 ≤ s) {x : ℕ}
    (hx1 : ¬x ≤ 2 * s + 1) (hxk : x ≤ (2 * s + 1) * k) :
    ∃ p, pairVertexLabelingPos (2 * s + 1) k (2 * t + 1) p = x := by
  have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  let m := (x - 1) / (2 * s + 1)
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) (by omega)
  have hm_lt : m < k := Nat.div_lt_of_lt_mul (by omega)
  have hdm := Nat.div_add_mod (x - 1) (2 * s + 1)
  have hrem := Nat.mod_lt (x - 1) (by omega : 0 < 2 * s + 1)
  have hxm1 : (2 * s + 1) * m + 1 ≤ x := by dsimp only [m]; omega
  have hxm2 : x ≤ (2 * s + 1) * (m + 1) := by
    have hmul : (2 * s + 1) * (m + 1) = (2 * s + 1) * m + (2 * s + 1) := by ring
    dsimp only [m] at hmul ⊢; omega
  let d := (2 * s + 1) * (m + 1) + 2 - x
  have hd_lo : 2 ≤ d := by dsimp only [d]; omega
  have hd_hi : d ≤ 2 * s + 2 := by
    have hmul : (2 * s + 1) * (m + 1) = (2 * s + 1) * m + (2 * s + 1) := by ring
    dsimp only [d]; omega
  by_cases hd : Even d
  · obtain ⟨v, hv_raw⟩ := hd
    have h2v : d = 2 * v := by omega
    have hv1 : 1 ≤ v := by omega
    have hvs : v ≤ s + 1 := by omega
    obtain ⟨i, hi⟩ := pairFCyc_inv s v hv1 (by omega)
    by_cases hm_eq : m = 1
    · have hj : k - 1 < kPair (2 * s + 1) k (2 * t + 1) i := by
        by_cases hm : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
        · rw [kPair_apply_mem hm]; omega
        · rw [kPair_apply_not_mem hm]; omega
      refine ⟨Sum.inr ⟨i, ⟨k - 1, hj⟩⟩, ?_⟩
      rw [pairVertexLabelingPos_inr]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, ite_eq_left hvs]
      dsimp only [d] at h2v; rw [hm_eq] at h2v; omega
    · have hj : k - m < kPair (2 * s + 1) k (2 * t + 1) i := by
        by_cases hm : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
        · rw [kPair_apply_mem hm]; omega
        · rw [kPair_apply_not_mem hm]; omega
      refine ⟨Sum.inr ⟨i, ⟨k - m, hj⟩⟩, ?_⟩
      rw [pairVertexLabelingPos_inr]; dsimp only
      rw [ite_eq_left (by omega), hi, show k + 1 - (k - m) = m + 1 by omega]
      dsimp only [d] at h2v; omega
  · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hd
    let v := a + s + 1
    have h2v : d + (2 * s + 1) = 2 * v := by dsimp only [v]; omega
    have hv1 : s + 2 ≤ v := by dsimp only [v]; omega
    have hvn : v ≤ 2 * s + 1 := by dsimp only [v]; omega
    obtain ⟨i, hi⟩ := pairFCyc_inv s v (by omega) hvn
    have hj : k - m - 1 < kPair (2 * s + 1) k (2 * t + 1) i := by
      by_cases hm : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
      · rw [kPair_apply_mem hm]; omega
      · rw [kPair_apply_not_mem hm]; omega
    refine ⟨Sum.inr ⟨i, ⟨k - m - 1, hj⟩⟩, ?_⟩
    rw [pairVertexLabelingPos_inr]; dsimp only
    rw [ite_eq_left (by omega), hi, show k + 1 - (k - m - 1) = m + 2 by omega]
    have hmul_eq : (2 * s + 1) * (m + 2) = (2 * s + 1) * (m + 1) + (2 * s + 1) := by ring
    dsimp only [d] at h2v; omega

private lemma surjOn_pairVertexLabelingPos_gt_mul
    {s k t : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hts : t < s) {x : ℕ}
    (hxk : ¬x ≤ (2 * s + 1) * k) (hx_ub : x ≤ (2 * s + 1) * (k + 1) + 2)
    (hx_top : x ≠ (2 * s + 1) * (k + 1) + 2)
    (hx_nr : x ≠ (2 * s + 1) * k + (2 * t + 1) + 3) :
    ∃ p, pairVertexLabelingPos (2 * s + 1) k (2 * t + 1) p = x := by
  have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  have hr_sub : (2 * t + 1 - 1) / 2 + 1 = t + 1 := by omega
  have htot_k : (2 * s + 1) * (k + 1) = (2 * s + 1) * k + (2 * s + 1) := by ring
  have hk2_eq : (2 * s + 1) * (k + 2) = (2 * s + 1) * (k + 1) + (2 * s + 1) := by ring
  let d := (2 * s + 1) * (k + 1) + 2 - x
  have hx_ge : (2 * s + 1) * k + 1 ≤ x := by omega
  have hd_ge : 1 ≤ d := by dsimp only [d]; omega
  have hd_le : d ≤ 2 * s + 2 := by dsimp only [d]; omega
  by_cases hd : Even d
  · obtain ⟨v, hv_raw⟩ := hd
    have h2v : d = 2 * v := by omega
    have hv1 : 1 ≤ v := by omega
    have hvs : v ≤ s + 1 := by omega
    obtain ⟨i, hi⟩ := pairFCyc_inv s v hv1 (by omega)
    have hj : 0 < kPair (2 * s + 1) k (2 * t + 1) i := by
      by_cases hm : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
      · rw [kPair_apply_mem hm]; omega
      · rw [kPair_apply_not_mem hm]; omega
    refine ⟨Sum.inr ⟨i, ⟨0, hj⟩⟩, ?_⟩
    rw [pairVertexLabelingPos_inr]; dsimp only
    by_cases hk_eq : k = 1
    · rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, ite_eq_left hvs]
      dsimp only [d] at h2v; rw [hk_eq] at h2v; omega
    · rw [ite_eq_left (by omega), hi, show k + 1 - 0 = k + 1 by omega]
      dsimp only [d] at h2v; omega
  · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hd
    have hj_lt : ∀ i : Fin (2 * s + 1), k - 1 < kPair (2 * s + 1) k (2 * t + 1) i := fun i ↦ by
      by_cases hm : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
      · rw [kPair_apply_mem hm]; omega
      · rw [kPair_apply_not_mem hm]; omega
    by_cases hx_lt : x < (2 * s + 1) * k + (2 * t + 1) + 3
    · let v := a + s + 1
      have h2v : d + (2 * s + 1) = 2 * v := by dsimp only [v]; omega
      have hv_ge : 2 * s + 1 - (t + 1) + 1 ≤ v := by dsimp only [d] at h2v; omega
      have hv_le : v ≤ 2 * s + 1 := by dsimp only [d] at h2v; omega
      obtain ⟨i, hi⟩ := pairFCyc_inv s v (by omega) hv_le
      refine ⟨Sum.inr ⟨i, ⟨k - 1, hj_lt i⟩⟩, ?_⟩
      rw [pairVertexLabelingPos_inr]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, hr_sub,
        ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only [d] at h2v; omega
    · let v := a + s + 2
      have h2v : d + (2 * s + 1) + 2 = 2 * v := by dsimp only [v]; omega
      have hv_ge : s + 2 ≤ v := by dsimp only [d] at h2v; omega
      have hv_le : v ≤ 2 * s + 1 - (t + 1) := by dsimp only [d] at h2v; omega
      obtain ⟨i, hi⟩ := pairFCyc_inv s v (by omega) (by omega)
      refine ⟨Sum.inr ⟨i, ⟨k - 1, hj_lt i⟩⟩, ?_⟩
      rw [pairVertexLabelingPos_inr]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, hr_sub,
        ite_eq_right (by omega), ite_eq_left hv_le]
      dsimp only [d] at h2v; omega

private lemma bijOn_pairVertexLabelingPos
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k r : ℕ} (hk1 : 1 ≤ k) (hr_odd : Odd r)
    (hr1 : 1 ≤ r) (hrn : r < n) :
    Set.BijOn (pairVertexLabelingPos n k r) Set.univ (Set.Icc 1 (n * (k + 1) + 2)) := by
  obtain ⟨s, rfl⟩ := hodd
  obtain ⟨t, rfl⟩ := hr_odd
  have hs : 1 ≤ s := by omega
  have hts : t < s := by omega
  rw [← Finset.coe_Icc]
  refine bijOn_of_mapsTo_of_surjOn_pair ?_ (mapsTo_pairVertexLabelingPos hk1 hts) ?_
  · rw [← Nat.card_eq_fintype_card, card_vertex_unicyclicPairGraph ⟨s, rfl⟩ ⟨t, rfl⟩ hr1 hrn k,
      Nat.card_Icc]
    omega
  · intro x hx; rw [Finset.mem_Icc] at hx
    by_cases hx1 : x ≤ 2 * s + 1
    · obtain ⟨i, hi⟩ := pairFCyc_inv s x hx.1 hx1
      exact ⟨Sum.inl i, by rw [pairVertexLabelingPos_inl, hi]⟩
    · by_cases hx_top : x = (2 * s + 1) * (k + 1) + 2
      · let i : Fin (2 * s + 1) := ⟨2 * t, by omega⟩
        have hi_eq : i.1 + 1 = 2 * t + 1 := rfl
        have hj : k < kPair (2 * s + 1) k (2 * t + 1) i := by
          rw [kPair_apply_mem (Or.inl hi_eq)]; omega
        refine ⟨Sum.inr ⟨i, ⟨k, hj⟩⟩, ?_⟩
        rw [pairVertexLabelingPos_inr]; dsimp only
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi_eq]
        exact hx_top.symm
      · by_cases hx_nr : x = (2 * s + 1) * k + (2 * t + 1) + 3
        · let i : Fin (2 * s + 1) := ⟨2 * s + 1 - (2 * t + 1) - 1, by omega⟩
          have hi_eq : i.1 + 1 = 2 * s + 1 - (2 * t + 1) := by dsimp [i]; omega
          have hj : k < kPair (2 * s + 1) k (2 * t + 1) i := by
            rw [kPair_apply_mem (Or.inr hi_eq)]; omega
          refine ⟨Sum.inr ⟨i, ⟨k, hj⟩⟩, ?_⟩
          rw [pairVertexLabelingPos_inr]; dsimp only
          have hne : i.1 + 1 ≠ 2 * t + 1 := by dsimp [i]; omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne, hx_nr]
        · by_cases hxk : x ≤ (2 * s + 1) * k
          · exact surjOn_pairVertexLabelingPos_le_mul hs hx1 hxk
          · exact surjOn_pairVertexLabelingPos_gt_mul hs hk1 hts hxk hx.2 hx_top hx_nr

private lemma mapsTo_edgeVertexSum_pairVertexLabelingPos
    {s k t : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hts : t < s)
    (x : Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (kPair (2 * s + 1) k (2 * t + 1) i)) :
    edgeVertexSum (pairVertexLabelingPos (2 * s + 1) k (2 * t + 1))
      (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1) (kPair (2 * s + 1) k (2 * t + 1)) x).1 ∈
      Finset.Ico (s + 2) (s + 2 + ((2 * s + 1) * (k + 1) + 2)) := by
  have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  have hr_sub : (2 * t + 1 - 1) / 2 + 1 = t + 1 := by omega
  have htot_k : (2 * s + 1) * (k + 1) = (2 * s + 1) * k + (2 * s + 1) := by ring
  have hk2_eq : (2 * s + 1) * (k + 2) = (2 * s + 1) * (k + 1) + (2 * s + 1) := by ring
  rw [Finset.mem_Ico]
  rcases x with i | ⟨i, j⟩
  · rw [edgeVertexSum_unicyclicEdgeEquiv_inl, pairVertexLabelingPos_inl,
      pairVertexLabelingPos_inl]
    by_cases hi : i.1 = 2 * s
    · rw [pairFCyc_edge_last i hi]; exact ⟨le_rfl, by nlinarith⟩
    · have hi' : i.1 < 2 * s := by have := i.isLt; omega
      rw [pairFCyc_edge_lt hs i hi']; exact ⟨by omega, by nlinarith⟩
  · rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
      pairVertexLabelingPos_inr]
    dsimp only
    have ⟨hv1, hv2⟩ := pairFCyc_range i
    have hj_lt := j.isLt
    by_cases hj1 : j.1 + 1 < k
    · rw [ite_eq_left hj1]
      have h3 : 3 ≤ k + 1 - j.1 := by omega
      have hmul1 : (2 * s + 1) * 3 ≤ (2 * s + 1) * (k + 1 - j.1) := Nat.mul_le_mul_left _ h3
      have hmul2 : (2 * s + 1) * (k + 1 - j.1) ≤ (2 * s + 1) * (k + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hmul3 : 2 * (2 * s + 1) ≤ (2 * s + 1) * (k - j.1) := by
        rw [mul_comm 2 (2 * s + 1)]
        exact Nat.mul_le_mul_left (2 * s + 1) (by omega)
      have hk_sub : (2 * s + 1) * (k + 1 - j.1) = (2 * s + 1) * (k - j.1) + (2 * s + 1) := by
        rw [show k + 1 - j.1 = (k - j.1) + 1 by omega, mul_add, mul_one]
      omega
    · by_cases hj2 : j.1 + 1 = k
      · rw [ite_eq_right hj1, ite_eq_left hj2, hdiv, hr_sub]
        by_cases hv_low : pairFCyc (2 * s + 1) i ≤ s + 1
        · rw [ite_eq_left hv_low]
          have hle : 2 * (2 * s + 1) ≤ (2 * s + 1) * (k + 1) := by nlinarith
          omega
        · rw [ite_eq_right hv_low]
          split_ifs <;> omega
      · rw [ite_eq_right hj1, ite_eq_right hj2]
        have hmem : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1) := by
          by_contra hnot
          have hlt0 : j.1 < k := Nat.lt_of_lt_of_eq hj_lt (kPair_apply_not_mem hnot)
          omega
        by_cases hir : i.1 + 1 = 2 * t + 1
        · rw [ite_eq_left hir]
          have hieq : i = ⟨2 * t, by omega⟩ := Fin.ext (by change i.1 = 2 * t; omega)
          rw [hieq, pairFCyc_at_r hts]; omega
        · rw [ite_eq_right hir]
          have hieq : i = ⟨2 * s + 1 - (2 * t + 1) - 1, by omega⟩ :=
            Fin.ext (by change i.1 = 2 * s + 1 - (2 * t + 1) - 1; omega)
          rw [hieq, pairFCyc_at_nr hts]; omega

private lemma surjOn_edgeVertexSum_pairVertexLabelingPos_le
    {s k t : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) {m : ℕ}
    (hm_lo : s + 2 ≤ m) (hm3 : m ≤ (2 * s + 1) * (k + 1) + 1) :
    ∃ x, edgeVertexSum (pairVertexLabelingPos (2 * s + 1) k (2 * t + 1))
      (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1)
        (kPair (2 * s + 1) k (2 * t + 1)) x).1 = m := by
  have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  by_cases hm1 : m < s + 2 + (2 * s + 1)
  · by_cases hm0 : m = s + 2
    · refine ⟨Sum.inl ⟨2 * s, by omega⟩, ?_⟩
      rw [edgeVertexSum_unicyclicEdgeEquiv_inl, pairVertexLabelingPos_inl,
        pairVertexLabelingPos_inl, pairFCyc_edge_last ⟨2 * s, by omega⟩ rfl, hm0]
    · let i : Fin (2 * s + 1) := ⟨m - (s + 2) - 1, by omega⟩
      refine ⟨Sum.inl i, ?_⟩
      rw [edgeVertexSum_unicyclicEdgeEquiv_inl, pairVertexLabelingPos_inl,
        pairVertexLabelingPos_inl, pairFCyc_edge_lt hs i (by dsimp [i]; omega)]
      simp only [i]; omega
  · by_cases hm2 : m ≤ 2 * (2 * s + 1) + 1
    · let v := 2 * (2 * s + 1) + 2 - m
      have hv1 : 1 ≤ v := by dsimp only [v]; omega
      have hvs : v ≤ s + 1 := by dsimp only [v]; omega
      obtain ⟨i, hi⟩ := pairFCyc_inv s v hv1 (by omega)
      have hj : k - 1 < kPair (2 * s + 1) k (2 * t + 1) i := by
        by_cases hmem : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
        · rw [kPair_apply_mem hmem]; omega
        · rw [kPair_apply_not_mem hmem]; omega
      refine ⟨Sum.inr ⟨i, ⟨k - 1, hj⟩⟩, ?_⟩
      rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
        pairVertexLabelingPos_inr]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, ite_eq_left hvs]
      dsimp only [v]; omega
    · have hk2 : 2 ≤ k := by
        by_contra hk_le
        have hk1' : k = 1 := by omega
        subst hk1'; omega
      let qoff := m - (2 * (2 * s + 1) + 2)
      have hqoff_lt : qoff < (2 * s + 1) * (k - 1) := by
        have : (2 * s + 1) * (k - 1) + 2 * (2 * s + 1) = (2 * s + 1) * (k + 1) := by
          cases k with
          | zero => omega
          | succ k' => simp only [Nat.add_sub_cancel]; ring
        dsimp only [qoff]; omega
      obtain ⟨d, hd_eq⟩ : ∃ d, d = qoff / (2 * s + 1) := ⟨_, rfl⟩
      have hd_lt : d < k - 1 := hd_eq ▸ Nat.div_lt_of_lt_mul hqoff_lt
      have hdm := Nat.div_add_mod qoff (2 * s + 1)
      have hdm' : (2 * s + 1) * d + qoff % (2 * s + 1) = qoff := by rw [hd_eq]; exact hdm
      have hrem := Nat.mod_lt qoff (by omega : 0 < 2 * s + 1)
      let v := 2 * s + 1 - qoff % (2 * s + 1)
      have hv1 : 1 ≤ v := by dsimp only [v]; omega
      have hvn : v ≤ 2 * s + 1 := by dsimp only [v]; omega
      obtain ⟨i, hi⟩ := pairFCyc_inv s v hv1 hvn
      have hj_lt_k : k - 2 - d < k := by omega
      have hj_succ_lt : (k - 2 - d) + 1 < k := by omega
      have hj : k - 2 - d < kPair (2 * s + 1) k (2 * t + 1) i := by
        by_cases hmem : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
        · rw [kPair_apply_mem hmem]; omega
        · rw [kPair_apply_not_mem hmem]; exact hj_lt_k
      refine ⟨Sum.inr ⟨i, ⟨k - 2 - d, hj⟩⟩, ?_⟩
      rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
        pairVertexLabelingPos_inr]
      dsimp only
      rw [ite_eq_left hj_succ_lt, hi, show k + 1 - (k - 2 - d) = d + 3 by omega]
      obtain ⟨pd, hpd⟩ : ∃ pd, pd = (2 * s + 1) * d := ⟨_, rfl⟩
      have hmul_d : (2 * s + 1) * (d + 3) = pd + 2 * (2 * s + 1) + (2 * s + 1) := by
        rw [hpd]; ring
      rw [← hpd] at hdm'
      rw [hmul_d]
      dsimp only [qoff, v] at hdm' hrem ⊢
      omega

private lemma surjOn_edgeVertexSum_pairVertexLabelingPos_gt
    {s k t : ℕ} (hs : 1 ≤ s) (hk1 : 1 ≤ k) (hts : t < s) {m : ℕ}
    (hm3 : ¬m ≤ (2 * s + 1) * (k + 1) + 1)
    (hm_ub : m < s + 2 + ((2 * s + 1) * (k + 1) + 2)) :
    ∃ x, edgeVertexSum (pairVertexLabelingPos (2 * s + 1) k (2 * t + 1))
      (unicyclicEdgeEquiv (by omega : 3 ≤ 2 * s + 1)
        (kPair (2 * s + 1) k (2 * t + 1)) x).1 = m := by
  have hdiv : (2 * s + 1 + 1) / 2 = s + 1 := by omega
  have hr_sub : (2 * t + 1 - 1) / 2 + 1 = t + 1 := by omega
  have htot_k : (2 * s + 1) * (k + 1) = (2 * s + 1) * k + (2 * s + 1) := by ring
  have hk2_eq : (2 * s + 1) * (k + 2) = (2 * s + 1) * (k + 1) + (2 * s + 1) := by ring
  by_cases hm4 : m ≤ (2 * s + 1) * (k + 1) + 1 + (t + 1)
  · let v := (2 * s + 1) * (k + 2) + 2 - m
    have hv_ge : 2 * s + 1 - (t + 1) + 1 ≤ v := by dsimp only [v]; omega
    have hv_le : v ≤ 2 * s + 1 := by dsimp only [v]; omega
    obtain ⟨i, hi⟩ := pairFCyc_inv s v (by omega) hv_le
    have hj : k - 1 < kPair (2 * s + 1) k (2 * t + 1) i := by
      by_cases hmem : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
      · rw [kPair_apply_mem hmem]; omega
      · rw [kPair_apply_not_mem hmem]; omega
    refine ⟨Sum.inr ⟨i, ⟨k - 1, hj⟩⟩, ?_⟩
    rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
      pairVertexLabelingPos_inr]
    dsimp only
    rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, hr_sub,
      ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only [v]; omega
  · by_cases hm5 : m = (2 * s + 1) * (k + 1) + 2 + (t + 1)
    · let i : Fin (2 * s + 1) := ⟨2 * t, by omega⟩
      have hi_eq : i.1 + 1 = 2 * t + 1 := rfl
      have hj : k < kPair (2 * s + 1) k (2 * t + 1) i := by
        rw [kPair_apply_mem (Or.inl hi_eq)]; omega
      refine ⟨Sum.inr ⟨i, ⟨k, hj⟩⟩, ?_⟩
      rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
        pairVertexLabelingPos_inr]
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hi_eq, pairFCyc_at_r hts]
      omega
    · by_cases hm6 : m = (2 * s + 1) * (k + 1) + 3 + (t + 1)
      · let i : Fin (2 * s + 1) := ⟨2 * s + 1 - (2 * t + 1) - 1, by omega⟩
        have hi_eq : i.1 + 1 = 2 * s + 1 - (2 * t + 1) := by dsimp [i]; omega
        have hj : k < kPair (2 * s + 1) k (2 * t + 1) i := by
          rw [kPair_apply_mem (Or.inr hi_eq)]; omega
        refine ⟨Sum.inr ⟨i, ⟨k, hj⟩⟩, ?_⟩
        rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
          pairVertexLabelingPos_inr]
        dsimp only
        have hne : i.1 + 1 ≠ 2 * t + 1 := by dsimp [i]; omega
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hne,
          pairFCyc_at_nr hts]
        omega
      · let v := (2 * s + 1) * (k + 2) + 4 - m
        have hm_lo : (2 * s + 1) * (k + 1) + 4 + (t + 1) ≤ m := by omega
        have hv_ge : s + 2 ≤ v := by dsimp only [v]; omega
        have hv_le : v ≤ 2 * s + 1 - (t + 1) := by dsimp only [v]; omega
        obtain ⟨i, hi⟩ := pairFCyc_inv s v (by omega) (by omega)
        have hj : k - 1 < kPair (2 * s + 1) k (2 * t + 1) i := by
          by_cases hmem : i.1 + 1 = 2 * t + 1 ∨ i.1 + 1 = 2 * s + 1 - (2 * t + 1)
          · rw [kPair_apply_mem hmem]; omega
          · rw [kPair_apply_not_mem hmem]; omega
        refine ⟨Sum.inr ⟨i, ⟨k - 1, hj⟩⟩, ?_⟩
        rw [edgeVertexSum_unicyclicEdgeEquiv_inr, pairVertexLabelingPos_inl,
          pairVertexLabelingPos_inr]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega), hi, hdiv, hr_sub,
          ite_eq_right (by omega), ite_eq_left hv_le]
        dsimp only [v]; omega

private lemma bijOn_edgeVertexSum_pairVertexLabelingPos
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k r : ℕ} (hk1 : 1 ≤ k) (hr_odd : Odd r)
    (hr1 : 1 ≤ r) (hrn : r < n) :
    Set.BijOn
      (fun e : (unicyclicPairGraph n k r).edgeSet ↦
        edgeVertexSum (pairVertexLabelingPos n k r) e.1)
      Set.univ
      (Set.Ico ((n + 3) / 2) ((n + 3) / 2 + (n * (k + 1) + 2))) := by
  obtain ⟨s, rfl⟩ := hodd
  obtain ⟨t, rfl⟩ := hr_odd
  have hs : 1 ≤ s := by omega
  have hts : t < s := by omega
  let eEquiv := unicyclicEdgeEquiv hn (kPair (2 * s + 1) k (2 * t + 1))
  have hS₀ : (2 * s + 1 + 3) / 2 = s + 2 := by omega
  rw [hS₀]
  let g : (Fin (2 * s + 1) ⊕ Σ i : Fin (2 * s + 1), Fin (kPair (2 * s + 1) k (2 * t + 1) i)) →
      ℕ := fun x ↦ edgeVertexSum (pairVertexLabelingPos (2 * s + 1) k (2 * t + 1)) (eEquiv x).1
  have hg_bij :
      Set.BijOn g Set.univ (Set.Ico (s + 2) (s + 2 + ((2 * s + 1) * (k + 1) + 2))) := by
    rw [← Finset.coe_Ico]
    refine bijOn_of_mapsTo_of_surjOn_pair ?_
      (mapsTo_edgeVertexSum_pairVertexLabelingPos hs hk1 hts) ?_
    · rw [← Nat.card_eq_fintype_card,
        card_vertex_unicyclicPairGraph ⟨s, rfl⟩ ⟨t, rfl⟩ hr1 hrn k, Nat.card_Ico]
      omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      by_cases hm3 : m ≤ (2 * s + 1) * (k + 1) + 1
      · exact surjOn_edgeVertexSum_pairVertexLabelingPos_le hs hk1 hm.1 hm3
      · exact surjOn_edgeVertexSum_pairVertexLabelingPos_gt hs hk1 hts hm3 hm.2
  have hcomp : (fun e : (unicyclicPairGraph (2 * s + 1) k (2 * t + 1)).edgeSet ↦
      edgeVertexSum (pairVertexLabelingPos (2 * s + 1) k (2 * t + 1)) e.1) =
      g ∘ eEquiv.symm := by
    ext e; simp [g]
  rw [hcomp]
  exact hg_bij.comp eEquiv.symm.bijective.bijOn_univ

/-- Explicit super edge-magic total labeling of `unicyclicPairGraph n k r` for `1 ≤ k`. -/
noncomputable def pairLabelingPos (n k r : ℕ) :
    (Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) ⊕ (unicyclicPairGraph n k r).edgeSet → ℕ :=
  (unicyclicPairGraph n k r).superEdgeMagicExtend
    (pairVertexLabelingPos n k r) ((n + 3) / 2)

lemma pairLabelingPos_def (n k r : ℕ) :
    pairLabelingPos n k r =
      (unicyclicPairGraph n k r).superEdgeMagicExtend
        (pairVertexLabelingPos n k r) ((n + 3) / 2) := by
  simp only [pairLabelingPos]

@[simp]
lemma pairLabelingPos_inl (n k r : ℕ) (v : Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) :
    pairLabelingPos n k r (Sum.inl v) = pairVertexLabelingPos n k r v := by
  simp only [pairLabelingPos, superEdgeMagicExtend_inl]

/-- For odd `n ≥ 3`, odd `1 ≤ r < n`, and `1 ≤ k`, `pairLabelingPos n k r` is a super edge-magic
total labeling of `unicyclicPairGraph n k r` with magic constant
`2 * n * (k + 1) + 4 + (n + 3) / 2`. -/
theorem isSuperEdgeMagicTotalWith_pairLabelingPos
    {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) {k r : ℕ} (hk1 : 1 ≤ k) (hr_odd : Odd r)
    (hr1 : 1 ≤ r) (hrn : r < n) :
    (unicyclicPairGraph n k r).IsSuperEdgeMagicTotalWith
      (pairLabelingPos n k r) (2 * n * (k + 1) + 4 + (n + 3) / 2) := by
  have hfV := bijOn_pairVertexLabelingPos hn hodd hk1 hr_odd hr1 hrn
  rw [← card_vertex_unicyclicPairGraph hodd hr_odd hr1 hrn k] at hfV
  have hbijE := bijOn_edgeVertexSum_pairVertexLabelingPos hn hodd hk1 hr_odd hr1 hrn
  rw [← edgeSet_ncard_unicyclicPairGraph hn hodd hr_odd hr1 hrn k] at hbijE
  have hext := isSuperEdgeMagicTotalWith_superEdgeMagicExtend hfV hbijE
  have hc_eq :
      Nat.card (Fin n ⊕ Σ i : Fin n, Fin (kPair n k r i)) +
          (unicyclicPairGraph n k r).edgeSet.ncard + (n + 3) / 2 =
        2 * n * (k + 1) + 4 + (n + 3) / 2 := by
    rw [card_vertex_unicyclicPairGraph hodd hr_odd hr1 hrn k,
      edgeSet_ncard_unicyclicPairGraph hn hodd hr_odd hr1 hrn k]
    ring
  rwa [hc_eq] at hext

end PairPosLabeling

end Papers.arxiv_2212_05329
