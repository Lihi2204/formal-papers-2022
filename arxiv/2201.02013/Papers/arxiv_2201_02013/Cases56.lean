module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wentu Song, Kui Cai, and Tuan Thanh Nguyen, "List-decodable Codes for Single-deletion
Single-substitution with List-size Two", arXiv:2201.02013 (v2), https://arxiv.org/abs/2201.02013.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2201_02013.Cases123

import Mathlib.Tactic.Ring

/-!
# Song–Cai–Nguyen List-Decodable Codes: Section IV-D–E (Cases (v)–(vi)) and Lemma 1

This module formalizes the piecewise tail-weight formulas, sign-block claims (Claims 4–5), and
codeword equality theorems for Cases (v) and (vi) in Section IV, together with Lemma 1 in
Section III, of Wentu Song, Kui Cai, and Tuan Thanh Nguyen, *List-decodable Codes for
Single-deletion Single-substitution with List-size Two* (`arXiv:2201.02013v2`).

## Main declarations

* `Papers.arxiv_2201_02013.case5_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim4_case5`,
  `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case5`: exact five-interval
  tail-weight-difference formula, Claim 4 ($\lvert u_i \rvert \le 2$ and constant sign on two
  blocks), and $x = x'$ in Case (v) ($d_1 < e_1 \le d_2 < e_2$ or $d_1 \le e_2 < d_2 < e_1$).
* `Papers.arxiv_2201_02013.case6_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim5_case6`,
  `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case6`: exact five-interval
  tail-weight-difference formula, Claim 5 ($\lvert u_i \rvert \le 1$ and constant sign on the two
  blocks split at $p_1 = d_2 + 1$), and $x = x'$ in Case (vi) ($d_2 < e_1$ and $d_2 < e_2$).
* `Papers.arxiv_2201_02013.songCaiNguyen_mainLemma`: **Lemma 1** (Section III): if
  $x, x' \in \mathscr{C}_n(c_0, c_1, c_2)$ are distinct codewords with $d_1 \le d_2$,
  $d_1 \neq e_1$, $d_2 \neq e_2$, and $E(x, d_1, e_1) = E(x', d_2, e_2)$, then
  $d_1 < e_1 \le d_2$ and $d_1 \le e_2 < d_2$ (Case (iv)).

## Source correspondence

* Compiled TeX source of `arXiv:2201.02013v2`
  (`List-decodable_Codes_for_Single-deletion_Single-substitution_with_List-size_Two_-_Full.tex`):
  * Section IV-D (Equation (16), Claim 4, lines 919–1021):
    `Papers.arxiv_2201_02013.case5_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim4_case5`,
    `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case5`.
  * Section IV-E (Equation (18), Claim 5, lines 1022–1100):
    `Papers.arxiv_2201_02013.case6_tailWeightDiff_eq`, `Papers.arxiv_2201_02013.claim5_case6`,
    `Papers.arxiv_2201_02013.eq_of_songCaiNguyenCode_case6`.
  * Section III, Lemma 1 (lines 290–296): `Papers.arxiv_2201_02013.songCaiNguyen_mainLemma`.

## Formalization notes

* In Claims 4–5, the source takes $p_0 = 1$ ($1$-based), omitting $u_1 = \mathrm{wt}(x) -
  \mathrm{wt}(x') = 0$, and in lines 1016 and 1096 writes $< 2n^j$ / $< n^j$ over all $n$
  summands (which holds with equality at $j = 1$). Both are resolved via $u_0 = 0$; see
  `README.md#formalization-notes` and `Papers/arxiv_2201_02013/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2201_02013

open TauCeti

private lemma zmod2_val_eq_zero_or_one : ∀ a : ZMod 2, (a.val : ℤ) = 0 ∨ (a.val : ℤ) = 1 := by
  decide

/-! ### Section IV-D: Case (v) — $d_1 < e_1 \le d_2 < e_2$ or $d_1 \le e_2 < d_2 < e_1$ -/

/-- Equation `\eqref{xxp-case5-1}`: piecewise formula for $u_i(x, x')$ in Case (v), separating
subcases $d_1 < e_1 \le d_2 < e_2$ ($\lambda_1 = e_1, \lambda_2 = e_2$) and
$d_1 \le e_2 < d_2 < e_1$ ($\lambda_1 = e_2 + 1, \lambda_2 = e_1$). -/
theorem case5_tailWeightDiff_eq {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4)) :
    (d₁ < e₁ → e₁ ≤ d₂ → d₂ < e₂ →
      (∀ i : Fin (m + 1), i ≤ d₁ → tailWeightDiff x x' i = 0) ∧
      (∀ i : Fin (m + 1), d₁ < i → i < e₁ →
        tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), e₁ ≤ i → i ≤ d₂ →
        tailWeightDiff x x' i =
          ((x i).val : ℤ) + ((x e₂).val : ℤ) - ((x' d₂).val : ℤ) - ((x' e₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), d₂ < i → i ≤ e₂ →
        tailWeightDiff x x' i = ((x e₂).val : ℤ) - ((x' e₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), e₂ < i → tailWeightDiff x x' i = 0)) ∧
    (d₁ ≤ e₂ → e₂ < d₂ → d₂ < e₁ →
      (∀ i : Fin (m + 1), i ≤ d₁ → tailWeightDiff x x' i = 0) ∧
      (∀ i : Fin (m + 1), d₁ < i → i ≤ e₂ →
        tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
      (∀ i : Fin (m + 1), e₂ < i → i ≤ d₂ →
        tailWeightDiff x x' i =
          ((x i).val : ℤ) + ((x e₁).val : ℤ) - ((x' d₂).val : ℤ) - ((x' e₁).val : ℤ)) ∧
      (∀ i : Fin (m + 1), d₂ < i → i ≤ e₁ →
        tailWeightDiff x x' i = ((x e₁).val : ℤ) - ((x' e₁).val : ℤ)) ∧
      (∀ i : Fin (m + 1), e₁ < i → tailWeightDiff x x' i = 0)) := by
  obtain ⟨u1, u2, u3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  obtain ⟨_, hxe, _⟩ := eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  constructor
  · intro hd1e1 he1d2 hd2e2
    have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inr hd2e2)
    have hne12 : e₂ ≠ e₁ := (he1d2.trans_lt hd2e2).ne'
    rw [flipAt_apply_ne _ hne12, flipAt_apply_self] at hflip
    have hbit := int_sub_eq_neg_two_mul_sub_one hflip rfl
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_,
      fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
    · have hie1 : i ≤ e₁ := hi.trans hd1e1.le
      have hie2 : i ≤ e₂ := hi.trans (hd.trans hd2e2.le)
      rw [u1 i hi]
      simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul]
    · have hid2 : i ≤ d₂ := hi2.le.trans he1d2
      have hie2 : i ≤ e₂ := hid2.trans hd2e2.le
      rw [u2 i hi1 hid2]
      simp only [hi2, hie2, ↓reduceIte, sub_self, zero_mul, add_zero]
    · have hnot1 : ¬ (i < e₁) := not_lt_of_ge hi1
      have hie2 : i ≤ e₂ := hi2.trans hd2e2.le
      rw [u2 i (hd1e1.trans_le hi1) hi2]
      simp only [hnot1, hie2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      linarith
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt (he1d2.trans_lt hi1)
      rw [u3 i hi1]
      simp only [hnot1, hi2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      exact hbit.symm
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt ((he1d2.trans_lt hd2e2).trans hi)
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt hi
      rw [u3 i (hd2e2.trans hi)]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]
  · intro hd1e2 he2d2 hd2e1
    have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inr hd2e1)
    have hne12 : e₁ ≠ e₂ := (he2d2.trans hd2e1).ne'
    rw [flipAt_apply_self, flipAt_apply_ne _ hne12] at hflip
    have hbit := int_sub_eq_two_mul_sub_one hflip hxe
    refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_,
      fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
    · have hie1 : i ≤ e₁ := hi.trans (hd.trans hd2e1.le)
      have hie2 : i ≤ e₂ := hi.trans hd1e2
      rw [u1 i hi]
      simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul]
    · have hid2 : i ≤ d₂ := hi2.trans he2d2.le
      have hie1 : i < e₁ := hid2.trans_lt hd2e1
      rw [u2 i hi1 hid2]
      simp only [hie1, hi2, ↓reduceIte, sub_self, zero_mul, add_zero]
    · have hie1 : i < e₁ := hi2.trans_lt hd2e1
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt hi1
      rw [u2 i (hd1e2.trans_lt hi1) hi2]
      simp only [hie1, hnot2, ↓reduceIte, sub_zero, one_mul]
      linarith
    · have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt (he2d2.trans hi1)
      rw [u3 i hi1]
      simp only [hi2, hnot2, ↓reduceIte, sub_zero, one_mul]
      exact hbit.symm
    · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt hi
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((he2d2.trans hd2e1).trans hi)
      rw [u3 i (hd2e1.trans hi)]
      simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]

/-- **Claim 4** (Section IV-D, `arXiv:2201.02013v2`, lines 965–968): in Case (v), setting
$p_1 = e_1$ when $d_1 < e_1 \le d_2 < e_2$ and $p_1 = e_2 + 1$ when $d_1 \le e_2 < d_2 < e_1$
($0$-based), $u_i(x, x')$ has constant sign on $\{i < p_1\}$ and on $\{p_1 \le i\}$, and
$\lvert u_i(x, x') \rvert \le 2$ for all $i$. -/
theorem claim4_case5 {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (hcase : (d₁ < e₁ ∧ e₁ ≤ d₂ ∧ d₂ < e₂) ∨ (d₁ ≤ e₂ ∧ e₂ < d₂ ∧ d₂ < e₁)) :
    let p₁ : ℕ := if d₁ < e₁ ∧ e₁ ≤ d₂ then e₁.val else e₂.val + 1
    p₁ ≤ m + 1 ∧
      ((∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0)) ∧
      ((∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) ∧
      (∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 2) := by
  intro p₁
  obtain ⟨_, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  have hp1_le : p₁ ≤ m + 1 := by
    dsimp only [p₁]
    split_ifs
    · exact e₁.isLt.le
    · exact e₂.isLt
  have hc0 : (0 : ℤ) ≤ ((x' d₂).val : ℤ) := Int.natCast_nonneg _
  have hc1 : ((x' d₂).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x' d₂); omega
  rcases hcase with ⟨hd1e1, he1d2, hd2e2⟩ | ⟨hd1e2, he2d2, hd2e1⟩
  · have hp1_eq : p₁ = e₁.val := by simp [p₁, hd1e1, he1d2]
    have hb1 : (∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc
      · left
        intro i hi
        have hie1_lt : i < e₁ := Fin.lt_def.mpr (by omega)
        have hie1 : i ≤ e₁ := hie1_lt.le
        have hie2 : i ≤ e₂ := hie1.trans (he1d2.trans hd2e2.le)
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1]
          simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, le_refl]
        · rw [h2 i hd1i (hie1.trans he1d2), hc]
          simp only [hie1_lt, hie2, ↓reduceIte, sub_self, zero_mul, add_zero, sub_zero]
          exact hxi0
      · right
        intro i hi
        have hie1_lt : i < e₁ := Fin.lt_def.mpr (by omega)
        have hie1 : i ≤ e₁ := hie1_lt.le
        have hie2 : i ≤ e₂ := hie1.trans (he1d2.trans hd2e2.le)
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1]
          simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, le_refl]
        · rw [h2 i hd1i (hie1.trans he1d2), hc]
          simp only [hie1_lt, hie2, ↓reduceIte, sub_self, zero_mul, add_zero]
          omega
    have hb2 : (∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · left
        intro i hi
        have he1i : e₁ ≤ i := Fin.le_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e1.trans_le he1i
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [not_lt_of_ge he1i, hid2.trans hd2e2.le, ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt (he1d2.trans_lt hd2i), ↓reduceIte]
          split_ifs <;> omega
      · right
        intro i hi
        have he1i : e₁ ≤ i := Fin.le_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e1.trans_le he1i
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [not_lt_of_ge he1i, hid2.trans hd2e2.le, ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt (he1d2.trans_lt hd2i), ↓reduceIte]
          split_ifs <;> omega
    exact ⟨hp1_le, hb1, hb2, hub⟩
  · have hnot : ¬ (d₁ < e₁ ∧ e₁ ≤ d₂) :=
      fun ⟨_, h⟩ ↦ absurd (h.trans_lt hd2e1) (lt_irrefl _)
    have hp1_eq : p₁ = e₂.val + 1 := by simp [p₁, hnot]
    have hb1 : (∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc
      · left
        intro i hi
        have hie2 : i ≤ e₂ := Fin.le_def.mpr (by omega)
        have hie1 : i ≤ e₁ := hie2.trans (he2d2.le.trans hd2e1.le)
        have hie1_lt : i < e₁ := hie2.trans_lt (he2d2.trans hd2e1)
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1]
          simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, le_refl]
        · rw [h2 i hd1i (hie2.trans he2d2.le), hc]
          simp only [hie1_lt, hie2, ↓reduceIte, sub_self, zero_mul, add_zero, sub_zero]
          exact hxi0
      · right
        intro i hi
        have hie2 : i ≤ e₂ := Fin.le_def.mpr (by omega)
        have hie1 : i ≤ e₁ := hie2.trans (he2d2.le.trans hd2e1.le)
        have hie1_lt : i < e₁ := hie2.trans_lt (he2d2.trans hd2e1)
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        rcases le_or_gt i d₁ with hid1 | hd1i
        · rw [h1 i hid1]
          simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, le_refl]
        · rw [h2 i hd1i (hie2.trans he2d2.le), hc]
          simp only [hie1_lt, hie2, ↓reduceIte, sub_self, zero_mul, add_zero]
          omega
    have hb2 : (∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0) := by
      rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · right
        intro i hi
        have he2i : e₂ < i := Fin.lt_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e2.trans_lt he2i
        have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [hid2.trans_lt hd2e1, not_le_of_gt he2i, ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt (he2d2.trans hd2i), ↓reduceIte]
          split_ifs <;> omega
      · left
        intro i hi
        have he2i : e₂ < i := Fin.lt_def.mpr (by omega)
        have hd1i : d₁ < i := hd1e2.trans_lt he2i
        have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
        rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs]
          simp only [hid2.trans_lt hd2e1, not_le_of_gt he2i, ↓reduceIte]
          omega
        · rw [h3 i hd2i, hs]
          simp only [not_le_of_gt (he2d2.trans hd2i), ↓reduceIte]
          split_ifs <;> omega
    exact ⟨hp1_le, hb1, hb2, hub⟩

/-- **Case (v)** (Section IV-D, `arXiv:2201.02013v2`, lines 919–1021): if $x, x' \in
\mathscr{C}_n(c_0, c_1, c_2)$ satisfy $E(x, d_1, e_1) = E(x', d_2, e_2)$ with
$d_1 < e_1 \le d_2 < e_2$ or $d_1 \le e_2 < d_2 < e_1$, then $x = x'$. -/
theorem eq_of_songCaiNguyenCode_case5 {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hcase : (d₁ < e₁ ∧ e₁ ≤ d₂ ∧ d₂ < e₂) ∨ (d₁ ≤ e₂ ∧ e₂ < d₂ ∧ d₂ < e₁)) :
    x = x' := by
  refine eq_of_songCaiNguyenCode_of_case_witness hx hx' fun m hm hwt ↦ ?_
  subst hm
  obtain ⟨hu0, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨hp₁, hb1, hb2, _⟩ := claim4_case5 hne₁ hne₂ hd hE hwt hcase
  exact ⟨_, hp₁, hu0, hub, hb1, hb2⟩

/-! ### Section IV-E: Case (vi) — $d_2 < e_1$ and $d_2 < e_2$ -/

/-- Equation `\eqref{xxp-case6-1}`: piecewise formula for $u_i(x, x')$ in Case (vi)
($d_1 \le d_2 < e_1$ and $d_1 \le d_2 < e_2$), with $\lambda_1 = \min\{e_1, e_2\}$ and
$\lambda_2 = \max\{e_1, e_2\}$. -/
theorem case6_tailWeightDiff_eq {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (he1 : d₂ < e₁) (he2 : d₂ < e₂) :
    let lam₁ : Fin (m + 1) := min e₁ e₂
    let lam₂ : Fin (m + 1) := max e₁ e₂
    (∀ i : Fin (m + 1), i ≤ d₁ → tailWeightDiff x x' i = 0) ∧
    (∀ i : Fin (m + 1), d₁ < i → i ≤ d₂ →
      tailWeightDiff x x' i = ((x i).val : ℤ) - ((x' d₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), d₂ < i → i ≤ lam₁ → tailWeightDiff x x' i = 0) ∧
    (∀ i : Fin (m + 1), lam₁ < i → i ≤ lam₂ →
      tailWeightDiff x x' i = ((x lam₂).val : ℤ) - ((x' lam₂).val : ℤ)) ∧
    (∀ i : Fin (m + 1), lam₂ < i → tailWeightDiff x x' i = 0) := by
  intro lam₁ lam₂
  obtain ⟨u1, u2, u3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  obtain ⟨_, hxe, _⟩ := eq_of_delSub_eq_of_hammingNorm_modEq hwt hne₁ hne₂ hE
  refine ⟨fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi1 hi2 ↦ ?_, fun i hi ↦ ?_⟩
  · have hie1 : i ≤ e₁ := (hi.trans hd).trans he1.le
    have hie2 : i ≤ e₂ := (hi.trans hd).trans he2.le
    rw [u1 i hi]
    simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul]
  · have hie1 : i < e₁ := hi2.trans_lt he1
    have hie2 : i ≤ e₂ := hi2.trans he2.le
    rw [u2 i hi1 hi2]
    simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, add_zero]
  · have hie1 : i ≤ e₁ := hi2.trans (min_le_left _ _)
    have hie2 : i ≤ e₂ := hi2.trans (min_le_right _ _)
    rw [u3 i hi1]
    simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul]
  · have hd2i : d₂ < i := (lt_min he1 he2).trans hi1
    rw [u3 i hd2i]
    rcases lt_trichotomy e₁ e₂ with h12 | rfl | h21
    · have hlam1 : lam₁ = e₁ := min_eq_left h12.le
      have hlam2 : lam₂ = e₂ := max_eq_right h12.le
      rw [hlam1] at hi1
      rw [hlam2] at hi2 ⊢
      have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt hi1
      simp only [hnot1, hi2, ↓reduceIte, zero_sub, neg_mul, one_mul]
      have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inr he2)
      rw [flipAt_apply_ne _ h12.ne', flipAt_apply_self] at hflip
      exact (int_sub_eq_neg_two_mul_sub_one hflip rfl).symm
    · dsimp only [lam₁, lam₂] at hi1 hi2
      simp only [min_self, max_self] at hi1 hi2
      exact absurd (hi1.trans_le hi2) (lt_irrefl _)
    · have hlam1 : lam₁ = e₂ := min_eq_right h21.le
      have hlam2 : lam₂ = e₁ := max_eq_left h21.le
      rw [hlam1] at hi1
      rw [hlam2] at hi2 ⊢
      have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt hi1
      simp only [hi2, hnot2, ↓reduceIte, sub_zero, one_mul]
      have hflip := flipAt_eq_of_delSub_eq_outer hd hE (Or.inr he1)
      rw [flipAt_apply_self, flipAt_apply_ne _ h21.ne'] at hflip
      exact (int_sub_eq_two_mul_sub_one hflip hxe).symm
  · have hnot1 : ¬ (i ≤ e₁) := not_le_of_gt ((le_max_left e₁ e₂).trans_lt hi)
    have hnot2 : ¬ (i ≤ e₂) := not_le_of_gt ((le_max_right e₁ e₂).trans_lt hi)
    have hd2i : d₂ < i := (lt_max_iff.mpr (Or.inl he1)).trans hi
    rw [u3 i hd2i]
    simp only [hnot1, hnot2, ↓reduceIte, sub_self, zero_mul]

/-- **Claim 5** (Section IV-E, `arXiv:2201.02013v2`, lines 1069–1072): in Case (vi)
($d_1 \le d_2 < e_1$ and $d_1 \le d_2 < e_2$), setting $p_1 = d_2 + 1$ ($0$-based),
$u_i(x, x')$ has constant sign on $\{i < p_1\}$ and on $\{p_1 \le i\}$, and
$\lvert u_i(x, x') \rvert \le 1$ for all $i$. -/
theorem claim5_case6 {m : ℕ} {x x' : Fin (m + 1) → ZMod 2}
    {d₁ e₁ d₂ e₂ : Fin (m + 1)} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (hwt : (hammingNorm x : ZMod 4) = (hammingNorm x' : ZMod 4))
    (he1 : d₂ < e₁) (he2 : d₂ < e₂) :
    let p₁ : ℕ := d₂.val + 1
    p₁ ≤ m + 1 ∧
      ((∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0)) ∧
      ((∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
        (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0)) ∧
      (∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 1) := by
  intro p₁
  obtain ⟨h1, h2, h3⟩ := tailWeightDiff_delSub_of_le hne₁ hne₂ hd hE hwt
  have hp1_le : p₁ ≤ m + 1 := d₂.isLt
  have hb1 : (∀ i : Fin (m + 1), i.val < p₁ → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin (m + 1), i.val < p₁ → tailWeightDiff x x' i ≤ 0) := by
    rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc
    · left
      intro i hi
      have hid2 : i ≤ d₂ := Fin.le_def.mpr (by omega)
      have hie1 : i ≤ e₁ := hid2.trans he1.le
      have hie2 : i ≤ e₂ := hid2.trans he2.le
      have hxi0 : (0 : ℤ) ≤ ((x i).val : ℤ) := Int.natCast_nonneg _
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1]
        simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, le_refl]
      · rw [h2 i hd1i hid2, hc]
        simp only [hid2.trans_lt he1, hie2, ↓reduceIte, sub_self, zero_mul, add_zero, sub_zero]
        exact hxi0
    · right
      intro i hi
      have hid2 : i ≤ d₂ := Fin.le_def.mpr (by omega)
      have hie1 : i ≤ e₁ := hid2.trans he1.le
      have hie2 : i ≤ e₂ := hid2.trans he2.le
      have hxi1 : ((x i).val : ℤ) ≤ 1 := by have := ZMod.val_lt (x i); omega
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1]
        simp only [hie1, hie2, ↓reduceIte, sub_self, zero_mul, le_refl]
      · rw [h2 i hd1i hid2, hc]
        simp only [hid2.trans_lt he1, hie2, ↓reduceIte, sub_self, zero_mul, add_zero]
        omega
  have hb2 : (∀ i : Fin (m + 1), p₁ ≤ i.val → 0 ≤ tailWeightDiff x x' i) ∨
      (∀ i : Fin (m + 1), p₁ ≤ i.val → tailWeightDiff x x' i ≤ 0) := by
    rcases le_total e₁ e₂ with h12 | h21
    · rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · left
        intro i hi
        have hd2i : d₂ < i := Fin.lt_def.mpr (by omega)
        rw [h3 i hd2i, hs]
        by_cases hie1 : i ≤ e₁
        · simp only [hie1, hie1.trans h12, ↓reduceIte]
          omega
        · simp only [hie1, ↓reduceIte]
          split_ifs <;> omega
      · right
        intro i hi
        have hd2i : d₂ < i := Fin.lt_def.mpr (by omega)
        rw [h3 i hd2i, hs]
        by_cases hie1 : i ≤ e₁
        · simp only [hie1, hie1.trans h12, ↓reduceIte]
          omega
        · simp only [hie1, ↓reduceIte]
          split_ifs <;> omega
    · rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs
      · right
        intro i hi
        have hd2i : d₂ < i := Fin.lt_def.mpr (by omega)
        rw [h3 i hd2i, hs]
        by_cases hie2 : i ≤ e₂
        · simp only [hie2.trans h21, hie2, ↓reduceIte]
          omega
        · simp only [hie2, ↓reduceIte]
          split_ifs <;> omega
      · left
        intro i hi
        have hd2i : d₂ < i := Fin.lt_def.mpr (by omega)
        rw [h3 i hd2i, hs]
        by_cases hie2 : i ≤ e₂
        · simp only [hie2.trans h21, hie2, ↓reduceIte]
          omega
        · simp only [hie2, ↓reduceIte]
          split_ifs <;> omega
  have habs : ∀ i : Fin (m + 1), |tailWeightDiff x x' i| ≤ 1 := by
    intro i
    rcases zmod2_val_eq_zero_or_one (x' e₂) with hs | hs <;>
      rcases zmod2_val_eq_zero_or_one (x' d₂) with hc | hc <;>
      rcases zmod2_val_eq_zero_or_one (x i) with hx | hx
    all_goals
      rcases le_or_gt i d₁ with hid1 | hd1i
      · rw [h1 i hid1, hs]
        split_ifs <;> rw [abs_le] <;> omega
      · rcases le_or_gt i d₂ with hid2 | hd2i
        · rw [h2 i hd1i hid2, hs, hc, hx]
          simp only [hid2.trans_lt he1, hid2.trans he2.le, ↓reduceIte, sub_self, zero_mul, add_zero,
            abs_le]
          omega
        · rw [h3 i hd2i, hs]
          split_ifs <;> rw [abs_le] <;> omega
  exact ⟨hp1_le, hb1, hb2, habs⟩

/-- **Case (vi)** (Section IV-E, `arXiv:2201.02013v2`, lines 1022–1100): if $x, x' \in
\mathscr{C}_n(c_0, c_1, c_2)$ satisfy $E(x, d_1, e_1) = E(x', d_2, e_2)$ with
$d_1 \le d_2 < e_1$ and $d_1 \le d_2 < e_2$, then $x = x'$. -/
theorem eq_of_songCaiNguyenCode_case6 {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hd : d₁ ≤ d₂) (hE : delSub x d₁ e₁ = delSub x' d₂ e₂)
    (he1 : d₂ < e₁) (he2 : d₂ < e₂) :
    x = x' := by
  refine eq_of_songCaiNguyenCode_of_case_witness hx hx' fun m hm hwt ↦ ?_
  subst hm
  obtain ⟨hu0, hub⟩ := tailWeightDiff_zero_and_abs_le_two hne₁ hne₂ hd hE hwt
  obtain ⟨hp₁, hb1, hb2, _⟩ := claim5_case6 hne₁ hne₂ hd hE hwt he1 he2
  exact ⟨_, hp₁, hu0, hub, hb1, hb2⟩

/-! ### Section III, Lemma 1 (`\label{main-lem}`) -/

/-- **Lemma 1 (`\label{main-lem}`, `arXiv:2201.02013v2`, lines 290–296)**:
If $x, x' \in \mathscr{C}_n(c_0, c_1, c_2)$ are distinct codewords with $d_1 \le d_2$,
$d_1 \neq e_1$, $d_2 \neq e_2$, and $E(x, d_1, e_1) = E(x', d_2, e_2)$, then
$d_1 < e_1 \le d_2$ and $d_1 \le e_2 < d_2$ (Case (iv)). -/
theorem songCaiNguyen_mainLemma {n : ℕ}
    {c₀ : ZMod 4} {c₁ : ZMod (2 * n)} {c₂ : ZMod (2 * n ^ 2)}
    {x x' : Fin n → ZMod 2}
    (hx : x ∈ songCaiNguyenCode n c₀ c₁ c₂)
    (hx' : x' ∈ songCaiNguyenCode n c₀ c₁ c₂)
    {d₁ e₁ d₂ e₂ : Fin n} (hne₁ : d₁ ≠ e₁) (hne₂ : d₂ ≠ e₂)
    (hne : x ≠ x') (hd : d₁ ≤ d₂)
    (hE : delSub x d₁ e₁ = delSub x' d₂ e₂) :
    (d₁ < e₁ ∧ e₁ ≤ d₂) ∧ (d₁ ≤ e₂ ∧ e₂ < d₂) := by
  rcases remark2_six_cases hne₁ hne₂ hd with
    ⟨h1, h2⟩ | hcase2 | hcase3 | hcase4 | hcase5 | ⟨h1, h2⟩
  · exact absurd (eq_of_songCaiNguyenCode_case1 hx hx' hne₁ hne₂ hd hE h1 h2) hne
  · exact absurd (eq_of_songCaiNguyenCode_case2 hx hx' hne₁ hne₂ hd hE hcase2) hne
  · exact absurd (eq_of_songCaiNguyenCode_case3 hx hx' hne₁ hne₂ hd hE hcase3) hne
  · exact hcase4
  · exact absurd (eq_of_songCaiNguyenCode_case5 hx hx' hne₁ hne₂ hd hE hcase5) hne
  · exact absurd (eq_of_songCaiNguyenCode_case6 hx hx' hne₁ hne₂ hd hE h1 h2) hne

end Papers.arxiv_2201_02013
