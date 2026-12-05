module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyan Jing, Aixian Zhang, Keqin Feng,
   "Arithmetic autocorrelation distribution of binary $m$-sequences", arXiv:2211.16766 (v1),
   https://arxiv.org/abs/2211.16766v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16766.MSequence
public import Papers.arxiv_2211_16766.ShiftFormula
public import PaperLib.InformationTheory.Coding.MSequence.Conjecture
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Tactic.FinCases

/-!
# Arithmetic Autocorrelation Distribution of Binary $m$-Sequences

Exact block-count formulas (Lemma 4), weighted sum and full arithmetic autocorrelation
distribution (Theorem 2 and Remark), and proof of the Chen–Niu–Sang–Wu conjecture
(Section 1) from Xiaoyan Jing, Aixian Zhang, and Keqin Feng, *Arithmetic autocorrelation
distribution of binary $m$-sequences* (`main.tex`, Sections 1
and 3).

## Main declarations

* **Lemma 4 (`\label{le4}`, `L645–L713`)**:
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_add_two_le`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_le_sub_two`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_eq_sub_one`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_ge`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_lt_rat`,
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_sub_one`, and
  `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_sub_one_rat`.
* **Theorem 2 `(I)` (`\label{th2}`, `L722–L730`) and closed autocorrelation**:
  `Papers.arxiv_2211_16766.sum_mul_blockTypeCount_mSeq_zero_add`,
  `Papers.arxiv_2211_16766.pairG_mSeq_eq_invOneAdd`, and
  `Papers.arxiv_2211_16766.arithAutocorr_mSeq_eq`.
* **Remark (`L784–L792`)**:
  `Papers.arxiv_2211_16766.abs_arithAutocorr_mSeq_eq_iff`,
  `Papers.arxiv_2211_16766.arithAutocorr_mSeq_eq_pos_iff`, and
  `Papers.arxiv_2211_16766.arithAutocorr_mSeq_eq_neg_iff`.
* **Theorem 2 `(II)` (`\label{th2}`, `L732`)**:
  `Papers.arxiv_2211_16766.arithAutocorr_mSeq_mem`,
  `Papers.arxiv_2211_16766.card_filter_arithAutocorr_mSeq_eq`, and
  `Papers.arxiv_2211_16766.count_arithAutocorrDist_mSeq_eq`.
* **Conjecture 1 (`L212–L218`)**:
  `Papers.arxiv_2211_16766.card_filter_abs_arithAutocorr_mSeq_eq` and
  `Papers.arxiv_2211_16766.count_abs_arithAutocorrDist_mSeq_eq`.
* **Canonical `InformationTheory.IsBinaryMSequence` distribution & Conjecture 1 proof**:
  `Papers.arxiv_2211_16766.isBinaryMSequence_arithAutocorr_mem`,
  `Papers.arxiv_2211_16766.card_filter_isBinaryMSequence_arithAutocorr_eq`,
  `Papers.arxiv_2211_16766.card_filter_abs_isBinaryMSequence_arithAutocorr_eq`,
  `Papers.arxiv_2211_16766.mSequenceArithmeticAutocorrelationConjectureAt_holds`, and
  `Papers.arxiv_2211_16766.mSequenceArithmeticAutocorrelationConjecture_holds`.

## Source correspondence

* `main.tex`:
  * Section 1 (`\label{sec1}`, `L212–L218`, Conjecture 1):
    `Papers.arxiv_2211_16766.arithAutocorr_mSeq_mem`,
    `Papers.arxiv_2211_16766.card_filter_abs_arithAutocorr_mSeq_eq`,
    `Papers.arxiv_2211_16766.count_abs_arithAutocorrDist_mSeq_eq`,
    `Papers.arxiv_2211_16766.isBinaryMSequence_arithAutocorr_mem`,
    `Papers.arxiv_2211_16766.card_filter_isBinaryMSequence_arithAutocorr_eq`,
    `Papers.arxiv_2211_16766.card_filter_abs_isBinaryMSequence_arithAutocorr_eq`,
    `Papers.arxiv_2211_16766.mSequenceArithmeticAutocorrelationConjectureAt_holds`,
    `Papers.arxiv_2211_16766.mSequenceArithmeticAutocorrelationConjecture_holds`.
  * Section 3 (`\label{sec3}`, `L645–L713`):
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_add_two_le`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_le_sub_two`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_eq_sub_one`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_of_ge`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_lt_rat`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_sub_one`,
    `Papers.arxiv_2211_16766.blockTypeCount_mSeq_zero_add_sub_one_rat`.
  * Section 3 (`\label{sec3}`, Remark, `L716–L792`):
    `Papers.arxiv_2211_16766.sum_mul_blockTypeCount_mSeq_zero_add`,
    `Papers.arxiv_2211_16766.pairG_mSeq_eq_invOneAdd`,
    `Papers.arxiv_2211_16766.arithAutocorr_mSeq_eq`,
    `Papers.arxiv_2211_16766.abs_arithAutocorr_mSeq_eq_iff`,
    `Papers.arxiv_2211_16766.arithAutocorr_mSeq_eq_pos_iff`,
    `Papers.arxiv_2211_16766.arithAutocorr_mSeq_eq_neg_iff`,
    `Papers.arxiv_2211_16766.arithAutocorr_mSeq_mem`,
    `Papers.arxiv_2211_16766.card_filter_arithAutocorr_mSeq_eq`,
    `Papers.arxiv_2211_16766.count_arithAutocorrDist_mSeq_eq`.

## Formalization Notes

* Lemma 4 (`L647`) writes `(1 + π^e)^{-1}` in place of `(1 + π^τ)^{-1}` (alongside `b_{s-1}`
  for `b_{e-1}` in `L643` and `L647`); here the expansion parameters are defined directly from
  `(1 + π^τ)^{-1}` via `Papers.arxiv_2211_16766.invOneAddExp` and
  `Papers.arxiv_2211_16766.invOneAddConst`.
* Theorem 2 `(II)` (`L732`) writes `ε ∈ {0, 1}` and `0 ≤ k ≤ n - 1` instead of `ε ∈ {-1, 1}`
  and `1 ≤ k ≤ m - 1`, and Conjecture Part 2 (`L217`) writes `2^{n - k}` instead of `2^{m - k}`.
  Here `Papers.arxiv_2211_16766.card_filter_arithAutocorr_mSeq_eq`,
  `Papers.arxiv_2211_16766.count_arithAutocorrDist_mSeq_eq`,
  `Papers.arxiv_2211_16766.card_filter_abs_arithAutocorr_mSeq_eq`, and
  `Papers.arxiv_2211_16766.count_abs_arithAutocorrDist_mSeq_eq` establish the repaired ranges and
  counts.
-/

public section

namespace Papers.arxiv_2211_16766

open Finset PaperLib

/-! ### Private `ZMod 2`, trace-substitution, and finite-sum helpers -/

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

private lemma m_ge_two_of_tau {m τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) : 2 ≤ m := by
  by_contra hm
  have hm1 : m ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm1 with rfl | rfl <;> omega

private lemma inv_one_add_mul_sub_one {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (π : F) (τ : ℕ) (x : F) :
    π ^ τ * x = (1 + π ^ τ) * x + x := by
  have htwo : ((1 + π ^ τ) * x + x) = (1 + 1 + π ^ τ) * x := by ring
  rw [htwo, add_self_eq_zero_of_algebra_zmod_two (1 : F), zero_add]

section FieldHelpers

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

private lemma blockTypeCount_mSeq_zero_add_eq_natCard_y {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      Nat.card { y : F //
        (∀ j : Fin (l + 2), Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * y) =
          if (j : ℕ) = 0 ∨ (j : ℕ) = l + 1 then 1 else 0) ∧
        Algebra.trace (ZMod 2) F ((1 + π ^ τ)⁻¹ * y) = 0 } := by
  let c := 1 + π ^ τ
  have hc : c ≠ 0 := one_add_pow_ne_zero hπ hτ₁ hτ₂
  let target : Fin (l + 2) → ZMod 2 := fun j ↦
    if (j : ℕ) = 0 ∨ (j : ℕ) = l + 1 then 1 else 0
  let e :
      { x : F // x ≠ 0 ∧
        Algebra.trace (ZMod 2) F x = 0 ∧
        Algebra.trace (ZMod 2) F (π ^ τ * x) = 1 ∧
        Algebra.trace (ZMod 2) F (π ^ (l + 1) * (1 + π ^ τ) * x) = 1 ∧
        ∀ j ∈ Finset.Icc 1 l, Algebra.trace (ZMod 2) F (π ^ j * (1 + π ^ τ) * x) = 0 } ≃
      { y : F // (∀ j : Fin (l + 2), Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * y) = target j) ∧
        Algebra.trace (ZMod 2) F (c⁻¹ * y) = 0 } :=
    { toFun := fun x ↦ ⟨c * x.1, by
        rcases x.2 with ⟨_, hx0, hxτ, hxl, hxj⟩
        have hcx : c⁻¹ * (c * x.1) = x.1 := inv_mul_cancel_left₀ hc x.1
        have hy0 : Algebra.trace (ZMod 2) F (c * x.1) = 1 := by
          have hadd : Algebra.trace (ZMod 2) F (π ^ τ * x.1) =
              Algebra.trace (ZMod 2) F (c * x.1) + Algebra.trace (ZMod 2) F x.1 := by
            rw [inv_one_add_mul_sub_one π τ x.1, map_add]
          rw [hxτ, hx0, add_zero] at hadd
          exact hadd.symm
        refine ⟨fun j ↦ ?_, by rw [hcx, hx0]⟩
        dsimp [target]
        by_cases hj0 : (j : ℕ) = 0
        · rw [ite_eq_left (Or.inl hj0), hj0, pow_zero, one_mul, hy0]
        · by_cases hjl : (j : ℕ) = l + 1
          · rw [ite_eq_left (Or.inr hjl), hjl, ← mul_assoc]
            exact hxl
          · rw [ite_eq_right (by omega), ← mul_assoc]
            exact hxj (j : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩)⟩
      invFun := fun y ↦ ⟨c⁻¹ * y.1, by
        rcases y.2 with ⟨hy_all, hy_inv⟩
        have hx0 : Algebra.trace (ZMod 2) F (c⁻¹ * y.1) = 0 := hy_inv
        have hcy : c * (c⁻¹ * y.1) = y.1 := mul_inv_cancel_left₀ hc y.1
        have hy0 : Algebra.trace (ZMod 2) F y.1 = 1 := by
          have h0 := hy_all ⟨0, by omega⟩
          simpa [target] using h0
        have hy_ne : y.1 ≠ 0 := by
          intro hzero
          rw [hzero, map_zero] at hy0
          exact zero_ne_one hy0
        have hx_ne : c⁻¹ * y.1 ≠ 0 := mul_ne_zero (inv_ne_zero hc) hy_ne
        have hxτ : Algebra.trace (ZMod 2) F (π ^ τ * (c⁻¹ * y.1)) = 1 := by
          rw [inv_one_add_mul_sub_one π τ (c⁻¹ * y.1), map_add, hcy, hy0, hy_inv, add_zero]
        have hxl : Algebra.trace (ZMod 2) F (π ^ (l + 1) * c * (c⁻¹ * y.1)) = 1 := by
          have hl := hy_all ⟨l + 1, by omega⟩
          have hmul : π ^ (l + 1) * c * (c⁻¹ * y.1) = π ^ (l + 1) * y.1 := by
            rw [mul_assoc (π ^ (l + 1)), hcy]
          rw [hmul, hl]
          simp [target]
        have hxj : ∀ j ∈ Finset.Icc 1 l,
            Algebra.trace (ZMod 2) F (π ^ j * c * (c⁻¹ * y.1)) = 0 := by
          intro j hj
          obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
          have hj_ev := hy_all ⟨j, by omega⟩
          have hmul : π ^ j * c * (c⁻¹ * y.1) = π ^ j * y.1 := by
            rw [mul_assoc (π ^ j), hcy]
          rw [hmul, hj_ev]
          dsimp [target]
          rw [ite_eq_right]
          omega
        exact ⟨hx_ne, hx0, hxτ, hxl, hxj⟩⟩
      left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left₀ hc x.1)
      right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left₀ hc y.1) }
  rw [blockTypeCount_mSeq_zero_add hF hπ τ l, Nat.card_congr e]

private lemma linearIndependent_pow_snoc_invOneAdd {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ}
    (hle : l + 2 ≤ invOneAddExp hF hπ τ) :
    LinearIndependent (ZMod 2)
      (Fin.snoc (fun j : Fin (l + 2) ↦ π ^ (j : ℕ)) (1 + π ^ τ)⁻¹ : Fin (l + 3) → F) := by
  let e := invOneAddExp hF hπ τ
  have he_lt : e < m := invOneAddExp_lt hF hπ τ
  have he_sub : l + 2 ≤ m := le_trans hle he_lt.le
  let w : Fin (l + 3) → F := Fin.snoc (fun j : Fin (l + 2) ↦ π ^ (j : ℕ)) (1 + π ^ τ)⁻¹
  rw [Fintype.linearIndependent_iff]
  intro a ha
  rw [Fin.sum_univ_castSucc] at ha
  have hsnoc_last : w (Fin.last (l + 2)) = (1 + π ^ τ)⁻¹ := Fin.snoc_last _ _
  have hsnoc_cast : ∀ j : Fin (l + 2), w j.castSucc = π ^ (j : ℕ) := fun j ↦ by
    dsimp [w]
    simp
  change (∑ i : Fin (l + 2), a i.castSucc • w i.castSucc) +
      a (Fin.last (l + 2)) • w (Fin.last (l + 2)) = 0 at ha
  rw [hsnoc_last] at ha
  have ha_repr := congrArg ((basisPrimitivePow hF hπ).coord ⟨e, he_lt⟩) ha
  rw [map_zero, map_add, map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply,
    ← invOneAddRepr_def, invOneAddRepr_invOneAddExp hF hπ hτ₁ hτ₂, mul_one] at ha_repr
  have hzero_sum :
      ∑ i : Fin (l + 2), (basisPrimitivePow hF hπ).coord ⟨e, he_lt⟩
        (a i.castSucc • w i.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi_m : (i : ℕ) < m := lt_of_lt_of_le i.isLt he_sub
    have hpow : w i.castSucc = basisPrimitivePow hF hπ ⟨(i : ℕ), hi_m⟩ := by
      rw [hsnoc_cast, basisPrimitivePow_apply]
    have hne : (⟨(i : ℕ), hi_m⟩ : Fin m) ≠ ⟨e, he_lt⟩ := by
      intro h
      have hv := congrArg Fin.val h
      change (i : ℕ) = e at hv
      have := i.isLt
      omega
    rw [hpow, map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_eq_of_ne hne.symm, mul_zero]
  rw [hzero_sum, zero_add] at ha_repr
  rw [ha_repr, zero_smul, add_zero] at ha
  have ha_cast : ∑ i : Fin (l + 2), a i.castSucc • π ^ (i : ℕ) = 0 := by
    rw [← ha]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsnoc_cast]
  have hli := linearIndependent_primitive_pow_fin hF hπ he_sub
  have hc0 := Fintype.linearIndependent_iff.mp hli (fun i ↦ a i.castSucc) ha_cast
  intro k
  have hk_lt := k.isLt
  by_cases hk : (k : ℕ) = l + 2
  · have hkl : k = Fin.last (l + 2) := Fin.ext hk
    rw [hkl]
    exact ha_repr
  · have hkj : k = (⟨(k : ℕ), by omega⟩ : Fin (l + 2)).castSucc := Fin.ext rfl
    rw [hkj]
    exact hc0 ⟨(k : ℕ), by omega⟩

private lemma inv_one_add_pow_eq_sum_fin {m k : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) (hk1 : invOneAddExp hF hπ τ < k) (hk2 : k ≤ m) :
    (1 + π ^ τ)⁻¹ =
      ∑ j : Fin k, invOneAddRepr hF hπ τ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hk2⟩ • π ^ (j : ℕ) := by
  have hm : 0 < m := hF ▸ Module.finrank_pos
  have he_lt : invOneAddExp hF hπ τ < m := invOneAddExp_lt hF hπ τ
  have hbase := inv_one_add_pow_eq_sum_invOneAddExp hF hπ hτ₁ hτ₂
  have hconv :
      (∑ j : Fin k, invOneAddRepr hF hπ τ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hk2⟩ • π ^ (j : ℕ)) =
        ∑ j : Fin k,
          if hi : (j : ℕ) < m then
            invOneAddRepr hF hπ τ ⟨(j : ℕ), hi⟩ • π ^ (j : ℕ)
          else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [dite_eq_left (lt_of_lt_of_le j.isLt hk2)]
  rw [hconv, Fin.sum_univ_eq_sum_range
    (fun i ↦ if hi : i < m then invOneAddRepr hF hπ τ ⟨i, hi⟩ • π ^ i else 0) k]
  have hsplit : Finset.range k =
      Finset.range (invOneAddExp hF hπ τ + 1) ∪ Finset.Ico (invOneAddExp hF hπ τ + 1) k := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.Ico_union_Ico_eq_Ico (Nat.zero_le _) (Nat.succ_le_of_lt hk1)]
  have hdisj : Disjoint (Finset.range (invOneAddExp hF hπ τ + 1))
      (Finset.Ico (invOneAddExp hF hπ τ + 1) k) := by
    rw [Finset.range_eq_Ico]
    exact Finset.Ico_disjoint_Ico_consecutive 0 (invOneAddExp hF hπ τ + 1) k
  rw [hsplit, Finset.sum_union hdisj]
  have htail : ∑ i ∈ Finset.Ico (invOneAddExp hF hπ τ + 1) k,
      (if hi : i < m then invOneAddRepr hF hπ τ ⟨i, hi⟩ • π ^ i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    have him : i < m := lt_of_lt_of_le hi2 hk2
    rw [dite_eq_left him,
      invOneAddRepr_eq_zero_of_lt hF hπ τ ⟨i, him⟩ (Nat.succ_le_iff.mp hi1), zero_smul]
  rw [htail, add_zero, Finset.sum_range_succ, dite_eq_left he_lt,
    invOneAddRepr_invOneAddExp hF hπ hτ₁ hτ₂, one_smul, hbase]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := lt_trans (Finset.mem_range.mp hi) he_lt
  rw [dite_eq_left him, dite_eq_left him]

private lemma pow_finrank_eq_sum_minpoly {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) :
    π ^ m = ∑ j : Fin m, (minpoly (ZMod 2) π).coeff (j : ℕ) • π ^ (j : ℕ) := by
  have hint : IsIntegral (ZMod 2) π := Algebra.IsIntegral.isIntegral π
  have hdeg : (minpoly (ZMod 2) π).natDegree = m := natDegree_minpoly_primitive hF hπ
  have hmonic : (minpoly (ZMod 2) π).Monic := minpoly.monic hint
  have haev : Polynomial.aeval π (minpoly (ZMod 2) π) = 0 := minpoly.aeval (ZMod 2) π
  rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ] at haev
  have hlead : (minpoly (ZMod 2) π).coeff m = 1 := by
    simpa [← hdeg] using hmonic.leadingCoeff
  rw [hlead, one_smul] at haev
  have hadd := congrArg (· + π ^ m) haev
  rw [zero_add, add_assoc, add_self_eq_zero_of_algebra_zmod_two (π ^ m), add_zero] at hadd
  rw [← hadd, ← Fin.sum_univ_eq_sum_range]

private lemma natCard_mSeq_zero_add_of_le_sub_two_aux {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l)
    (hle : l + 2 ≤ invOneAddExp hF hπ τ) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      2 ^ (m - l - 3) := by
  rw [blockTypeCount_mSeq_zero_add_eq_natCard_y hF hπ hτ₁ hτ₂ hl₁]
  let w : Fin (l + 3) → F := Fin.snoc (fun j : Fin (l + 2) ↦ π ^ (j : ℕ)) (1 + π ^ τ)⁻¹
  let target : Fin (l + 3) → ZMod 2 := fun k ↦
    if (k : ℕ) = 0 ∨ (k : ℕ) = l + 1 then 1 else 0
  let e :
      { y : F //
        (∀ j : Fin (l + 2), Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * y) =
          if (j : ℕ) = 0 ∨ (j : ℕ) = l + 1 then 1 else 0) ∧
        Algebra.trace (ZMod 2) F ((1 + π ^ τ)⁻¹ * y) = 0 } ≃
      { y : F // ∀ k : Fin (l + 3), Algebra.trace (ZMod 2) F (w k * y) = target k } :=
    Equiv.subtypeEquivRight fun y ↦ by
      constructor
      · rintro ⟨hy1, hy2⟩ k
        have hkt := k.isLt
        by_cases hk : (k : ℕ) = l + 2
        · have hkl : k = Fin.last (l + 2) := Fin.ext hk
          rw [hkl]
          simp only [w, target, Fin.snoc_last, Fin.val_last]
          rw [ite_eq_right (by omega), hy2]
        · have hkj : k = (⟨(k : ℕ), by omega⟩ : Fin (l + 2)).castSucc := Fin.ext rfl
          rw [hkj]
          simp only [w, target, Fin.snoc_castSucc, Fin.val_castSucc]
          exact hy1 ⟨(k : ℕ), by omega⟩
      · intro hy
        refine ⟨fun j ↦ ?_, ?_⟩
        · have hj := hy j.castSucc
          simp only [w, target, Fin.snoc_castSucc, Fin.val_castSucc] at hj
          exact hj
        · have hlast := hy (Fin.last (l + 2))
          simp only [w, target, Fin.snoc_last, Fin.val_last] at hlast
          rw [ite_eq_right (by omega)] at hlast
          exact hlast
  rw [Nat.card_congr e,
    natCard_fiber_traceEvalMap_eq hF (linearIndependent_pow_snoc_invOneAdd hF hπ hτ₁ hτ₂ hle)
      target]
  have hsub : m - (l + 3) = m - l - 3 := by omega
  rw [hsub]

private lemma natCard_mSeq_zero_add_of_ge_sub_one_aux {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ m - 2) (hle : invOneAddExp hF hπ τ < l + 2) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      if (0 : ZMod 2) =
          (invOneAddConst hF hπ τ +
            invOneAddRepr hF hπ τ ⟨l + 1, by omega⟩) then
        2 ^ (m - l - 2)
      else 0 := by
  have hm : 2 ≤ m := m_ge_two_of_tau hτ₁ hτ₂
  have hlm : l + 2 ≤ m := by omega
  rw [blockTypeCount_mSeq_zero_add_eq_natCard_y hF hπ hτ₁ hτ₂ hl₁]
  let v : Fin (l + 2) → F := fun j ↦ π ^ (j : ℕ)
  let a : Fin (l + 2) → ZMod 2 := fun j ↦
    invOneAddRepr hF hπ τ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hlm⟩
  let c : Fin (l + 2) → ZMod 2 := fun j ↦
    if (j : ℕ) = 0 ∨ (j : ℕ) = l + 1 then 1 else 0
  have hsum_inv : (1 + π ^ τ)⁻¹ = ∑ j : Fin (l + 2), a j • v j :=
    inv_one_add_pow_eq_sum_fin hF hπ hτ₁ hτ₂ hle hlm
  rw [hsum_inv,
    natCard_traceEvalMap_and_sum_eq hF (linearIndependent_primitive_pow_fin hF hπ hlm) a c 0]
  have hdot : ∑ j : Fin (l + 2), a j * c j =
      invOneAddConst hF hπ τ + invOneAddRepr hF hπ τ ⟨l + 1, by omega⟩ := by
    let z : Fin (l + 2) := ⟨0, by omega⟩
    have hpt : ∀ j : Fin (l + 2),
        a j * c j =
          (if j = z then a j else 0) + (if j = Fin.last (l + 1) then a j else 0) := by
      intro j
      dsimp [c]
      have hjt := j.isLt
      by_cases hj0 : (j : ℕ) = 0
      · have hjz : j = z := Fin.ext hj0
        have hjl : j ≠ Fin.last (l + 1) := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_last] at hv
          omega
        rw [ite_eq_left (Or.inl hj0), mul_one, ite_eq_left hjz, ite_eq_right hjl, add_zero]
      · by_cases hjl : (j : ℕ) = l + 1
        · have hjz : j ≠ z := by
            intro h
            have hv := congrArg Fin.val h
            exact hj0 hv
          have hjlf : j = Fin.last (l + 1) := Fin.ext hjl
          rw [ite_eq_left (Or.inr hjl), mul_one, ite_eq_right hjz, ite_eq_left hjlf, zero_add]
        · have hjz : j ≠ z := by
            intro h
            have hv := congrArg Fin.val h
            exact hj0 hv
          have hjlf : j ≠ Fin.last (l + 1) := by
            intro h
            have hv := congrArg Fin.val h
            simp only [Fin.val_last] at hv
            exact hjl hv
          rw [ite_eq_right (by omega), mul_zero, ite_eq_right hjz, ite_eq_right hjlf, add_zero]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [invOneAddConst_def]
    congr 1
  have hsub : m - (l + 2) = m - l - 2 := by omega
  rw [hdot, hsub]

end FieldHelpers

/-! ### Lemma 4: closed formulas for `N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)` -/

section LemmaFour

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

/-- For `1 ≤ τ < 2 ^ m - 1` and `1 ≤ l` satisfying `l + 2 ≤ invOneAddExp hF hπ τ`, the sum of
window counts `N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)` for `mSeq π (2 ^ m - 1)` against its
`τ`-shift equals `2 ^ (m - l - 3)`. -/
theorem blockTypeCount_mSeq_zero_add_of_add_two_le {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l)
    (hle : l + 2 ≤ invOneAddExp hF hπ τ) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      2 ^ (m - l - 3) :=
  natCard_mSeq_zero_add_of_le_sub_two_aux hF hπ hτ₁ hτ₂ hl₁ hle

/-- For `1 ≤ τ < 2 ^ m - 1` and `1 ≤ l` satisfying `l ≤ invOneAddExp hF hπ τ - 2`,
`N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l) = 2 ^ (m - l - 3)` for `mSeq π (2 ^ m - 1)`. -/
theorem blockTypeCount_mSeq_zero_add_of_le_sub_two {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l)
    (hle : l ≤ invOneAddExp hF hπ τ - 2) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      2 ^ (m - l - 3) :=
  natCard_mSeq_zero_add_of_le_sub_two_aux hF hπ hτ₁ hτ₂ hl₁ (by omega)

/-- When `1 ≤ τ < 2 ^ m - 1`, `1 ≤ l ≤ m - 2`, and `l = invOneAddExp hF hπ τ - 1`, the sum
`N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)` for `mSeq π (2 ^ m - 1)` equals `2 ^ (m - l - 2)` if
`invOneAddConst hF hπ τ = 1` and `0` otherwise. -/
theorem blockTypeCount_mSeq_zero_add_of_eq_sub_one {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ m - 2) (hle : l = invOneAddExp hF hπ τ - 1) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      if invOneAddConst hF hπ τ = 1 then 2 ^ (m - l - 2) else 0 := by
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he_lt : invOneAddExp hF hπ τ < m := invOneAddExp_lt hF hπ τ
  have hl_eq : l + 1 = invOneAddExp hF hπ τ := by omega
  rw [natCard_mSeq_zero_add_of_ge_sub_one_aux hF hπ hτ₁ hτ₂ hl₁ hl₂ (by omega)]
  have hfin : (⟨l + 1, by omega⟩ : Fin m) =
      ⟨invOneAddExp hF hπ τ, he_lt⟩ := Fin.ext hl_eq
  rw [hfin, invOneAddRepr_invOneAddExp hF hπ hτ₁ hτ₂]
  rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
  · have hne0 : (0 : ZMod 2) ≠ 0 + 1 := by decide
    have hne1 : (0 : ZMod 2) ≠ 1 := by decide
    rw [h0, ite_eq_right hne0, ite_eq_right hne1]
  · have heq : (0 : ZMod 2) = 1 + 1 := by decide
    rw [h1, ite_eq_left heq, ite_eq_left rfl]

/-- When `1 ≤ τ < 2 ^ m - 1`, `1 ≤ l ≤ m - 2`, and `invOneAddExp hF hπ τ ≤ l`, the sum
`N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)` for `mSeq π (2 ^ m - 1)` equals `2 ^ (m - l - 2)` if
`invOneAddConst hF hπ τ = 0` and `0` otherwise. -/
theorem blockTypeCount_mSeq_zero_add_of_ge {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l)
    (hl₂ : l ≤ m - 2) (hle : invOneAddExp hF hπ τ ≤ l) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l =
      if invOneAddConst hF hπ τ = 0 then 2 ^ (m - l - 2) else 0 := by
  have hm : 2 ≤ m := m_ge_two_of_tau hτ₁ hτ₂
  rw [natCard_mSeq_zero_add_of_ge_sub_one_aux hF hπ hτ₁ hτ₂ hl₁ hl₂ (by omega),
    invOneAddRepr_eq_zero_of_lt hF hπ τ ⟨l + 1, by omega⟩ (by dsimp; omega), add_zero]
  rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
  · rw [h0, ite_eq_left rfl]
  · have hne : (0 : ZMod 2) ≠ 1 := by decide
    rw [h1, ite_eq_right hne, ite_eq_right hne.symm]

/-- Unified rational formula over `ℚ` for `N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l)` when
`1 ≤ τ < 2 ^ m - 1` and `1 ≤ l ≤ m - 2`, avoiding `ℕ`-exponent truncation at `l = m - 2`. -/
theorem blockTypeCount_mSeq_zero_add_lt_rat {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) {l : ℕ} (hl₁ : 1 ≤ l) (hl₂ : l ≤ m - 2) :
    ((blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l : ℕ) : ℚ) =
      if l ≤ invOneAddExp hF hπ τ - 2 then
        (2 : ℚ) ^ ((m : ℤ) - l - 3)
      else if l = invOneAddExp hF hπ τ - 1 then
        (2 : ℚ) ^ ((m : ℤ) - l - 3) * (1 - (-1 : ℚ) ^ (invOneAddConst hF hπ τ).val)
      else
        (2 : ℚ) ^ ((m : ℤ) - l - 3) * (1 + (-1 : ℚ) ^ (invOneAddConst hF hπ τ).val) := by
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : invOneAddExp hF hπ τ ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  by_cases h1 : l ≤ invOneAddExp hF hπ τ - 2
  · rw [ite_eq_left h1, blockTypeCount_mSeq_zero_add_of_le_sub_two hF hπ hτ₁ hτ₂ hl₁ h1]
    have hexp : (m : ℤ) - l - 3 = ((m - l - 3 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast]
    norm_cast
  · by_cases h2 : l = invOneAddExp hF hπ τ - 1
    · rw [ite_eq_right h1, ite_eq_left h2,
        blockTypeCount_mSeq_zero_add_of_eq_sub_one hF hπ hτ₁ hτ₂ hl₁ hl₂ h2]
      have hexp : (m : ℤ) - l - 3 = ((m - l - 2 : ℕ) : ℤ) - 1 := by omega
      rw [hexp, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv, mul_assoc]
      rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1c
      · have hne : invOneAddConst hF hπ τ ≠ 1 := by rw [h0]; decide
        rw [ite_eq_right hne, h0, hv0]
        push_cast
        ring
      · rw [ite_eq_left h1c, h1c, hv1]
        push_cast
        ring
    · have h3 : invOneAddExp hF hπ τ ≤ l := by omega
      rw [ite_eq_right h1, ite_eq_right h2,
        blockTypeCount_mSeq_zero_add_of_ge hF hπ hτ₁ hτ₂ hl₁ hl₂ h3]
      have hexp : (m : ℤ) - l - 3 = ((m - l - 2 : ℕ) : ℤ) - 1 := by omega
      rw [hexp, zpow_sub₀ (by norm_num), zpow_one, zpow_natCast, div_eq_mul_inv, mul_assoc]
      rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1c
      · rw [ite_eq_left h0, h0, hv0]
        push_cast
        ring
      · have hne : invOneAddConst hF hπ τ ≠ 0 := by rw [h1c]; decide
        rw [ite_eq_right hne, h1c, hv1]
        push_cast
        ring

/-- For `1 ≤ τ < 2 ^ m - 1`, the maximal-length window sum
`N^{(\tau)}(0, 0; m - 1) + N^{(\tau)}(0, 1; m - 1)` for `mSeq π (2 ^ m - 1)` equals `1` if
`invOneAddConst hF hπ τ = 0` and `0` otherwise. -/
theorem blockTypeCount_mSeq_zero_add_sub_one {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 (m - 1) +
        blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 (m - 1) =
      if invOneAddConst hF hπ τ = 0 then 1 else 0 := by
  have hm : 2 ≤ m := m_ge_two_of_tau hτ₁ hτ₂
  have hm1 : 1 ≤ m - 1 := by omega
  have hm_eq : m - 1 + 1 = m := by omega
  rw [blockTypeCount_mSeq_zero_add_eq_natCard_y hF hπ hτ₁ hτ₂ hm1]
  let c : Fin m → ZMod 2 := fun j ↦ if (j : ℕ) = 0 then 1 else 0
  let a : Fin m → ZMod 2 := fun j ↦ invOneAddRepr hF hπ τ j
  let z : Fin m := ⟨0, by omega⟩
  have hm_poly : π ^ m = ∑ j : Fin m, (minpoly (ZMod 2) π).coeff (j : ℕ) • π ^ (j : ℕ) :=
    pow_finrank_eq_sum_minpoly hF hπ
  have hc0 : (minpoly (ZMod 2) π).coeff 0 = 1 := coeff_zero_minpoly_primitive hF hπ
  have htr_m : ∀ y : F,
      (∀ j : Fin m, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * y) = c j) →
      Algebra.trace (ZMod 2) F (π ^ m * y) = 1 := by
    intro y hy
    rw [hm_poly, Finset.sum_mul, map_sum]
    have hsum :
        ∑ j : Fin m, Algebra.trace (ZMod 2) F
            (((minpoly (ZMod 2) π).coeff (j : ℕ) • π ^ (j : ℕ)) * y) =
          ∑ j : Fin m, if (j : ℕ) = 0 then (1 : ZMod 2) else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_mul_assoc, map_smul, smul_eq_mul, hy j]
      dsimp [c]
      by_cases hj : (j : ℕ) = 0
      · rw [ite_eq_left hj, mul_one, hj, hc0]
      · rw [ite_eq_right hj, mul_zero]
    rw [hsum, Finset.sum_eq_single z]
    · simp [z]
    · intro j _ hj
      have hj0 : (j : ℕ) ≠ 0 := by intro h; exact hj (Fin.ext h)
      rw [ite_eq_right hj0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  let e :
      { y : F //
        (∀ j : Fin (m - 1 + 2), Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * y) =
          if (j : ℕ) = 0 ∨ (j : ℕ) = m - 1 + 1 then 1 else 0) ∧
        Algebra.trace (ZMod 2) F ((1 + π ^ τ)⁻¹ * y) = 0 } ≃
      { y : F // (∀ j : Fin m, Algebra.trace (ZMod 2) F (π ^ (j : ℕ) * y) = c j) ∧
        Algebra.trace (ZMod 2) F ((∑ j : Fin m, a j • π ^ (j : ℕ)) * y) = 0 } :=
    Equiv.subtypeEquivRight fun y ↦ by
      have hsum_inv : ∑ j : Fin m, a j • π ^ (j : ℕ) = (1 + π ^ τ)⁻¹ :=
        invOneAddRepr_sum_eq hF hπ τ
      rw [hsum_inv]
      refine and_congr ?_ Iff.rfl
      constructor
      · intro hy j
        have hyj := hy ⟨(j : ℕ), by omega⟩
        dsimp [c]
        by_cases hj : (j : ℕ) = 0
        · simpa [hj] using hyj
        · have hj_lt : (j : ℕ) ≠ m - 1 + 1 := by have := j.isLt; omega
          simpa [hj, hj_lt] using hyj
      · intro hy j
        by_cases hjm : (j : ℕ) = m - 1 + 1
        · rw [ite_eq_left (Or.inr hjm), hjm, hm_eq]
          exact htr_m y hy
        · have hj_lt : (j : ℕ) < m := by have := j.isLt; omega
          have hyj := hy ⟨(j : ℕ), hj_lt⟩
          dsimp [c] at hyj
          by_cases hj0 : (j : ℕ) = 0
          · simpa [hj0] using hyj
          · simpa [hj0, hjm] using hyj
  rw [Nat.card_congr e,
    natCard_traceEvalMap_and_sum_eq hF (linearIndependent_primitive_pow_fin hF hπ le_rfl) a c 0]
  have hdot : ∑ j : Fin m, a j * c j = invOneAddConst hF hπ τ := by
    have hpt : ∀ j : Fin m, a j * c j = if j = z then a j else 0 := by
      intro j
      dsimp [c]
      by_cases hj : (j : ℕ) = 0
      · have hjeq : j = z := Fin.ext hj
        rw [ite_eq_left hj, mul_one, ite_eq_left hjeq]
      · have hjne : j ≠ z := by intro h; exact hj (congrArg Fin.val h)
        rw [ite_eq_right hj, mul_zero, ite_eq_right hjne]
    simp only [hpt, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact (invOneAddConst_def hF hπ τ).symm
  rw [hdot, Nat.sub_self, pow_zero]
  rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
  · rw [h0, ite_eq_left rfl]
  · have hne : (0 : ZMod 2) ≠ 1 := by decide
    rw [h1, ite_eq_right hne, ite_eq_right hne.symm]

/-- Rational formula over `ℚ` for `N^{(\tau)}(0, 0; m - 1) + N^{(\tau)}(0, 1; m - 1)` when
`1 ≤ τ < 2 ^ m - 1`, evaluating to `(1 + (-1) ^ (invOneAddConst hF hπ τ).val) / 2`. -/
theorem blockTypeCount_mSeq_zero_add_sub_one_rat {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ((blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 (m - 1) +
        blockTypeCount (mSeq π (2 ^ m - 1))
          (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 (m - 1) : ℕ) : ℚ) =
      (1 + (-1 : ℚ) ^ (invOneAddConst hF hπ τ).val) / 2 := by
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  rw [blockTypeCount_mSeq_zero_add_sub_one hF hπ hτ₁ hτ₂]
  rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
  · rw [ite_eq_left h0, h0, hv0]
    norm_num
  · have hne : invOneAddConst hF hπ τ ≠ 0 := by rw [h1]; decide
    rw [ite_eq_right hne, h1, hv1]
    norm_num

end LemmaFour

/-! ### Arithmetic weighted-sum helpers and Theorem 2 -/

section TheoremTwo

private lemma sum_Ico_mul_two_pow_sub_add {d : ℕ} (hd : 1 ≤ d) :
    (∑ l ∈ Finset.Ico 1 d, l * 2 ^ (d - 1 - l)) + d = 2 ^ d - 1 := by
  induction d with
  | zero => exact absurd hd (by decide)
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d =>
      have ih' := ih (Nat.succ_pos d)
      have hsub_le : 1 ≤ d + 1 := Nat.succ_pos d
      rw [Finset.sum_Ico_succ_top hsub_le]
      have hterm : ∑ l ∈ Finset.Ico 1 (d + 1), l * 2 ^ (d + 1 - l) =
          2 * ∑ l ∈ Finset.Ico 1 (d + 1), l * 2 ^ (d - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hl_lt : l < d + 1 := (Finset.mem_Ico.mp hl).2
        have hpow : 2 ^ (d + 1 - l) = 2 * 2 ^ (d - l) := by
          rw [show d + 1 - l = (d - l) + 1 by omega, pow_succ']
        rw [hpow]
        ring
      have hshow : ∑ l ∈ Finset.Ico 1 (d + 1), l * 2 ^ (d + 1 - 1 - l) =
          ∑ l ∈ Finset.Ico 1 (d + 1), l * 2 ^ (d - l) := by
        refine Finset.sum_congr rfl fun l _ ↦ rfl
      rw [Nat.add_sub_cancel, hterm, Nat.sub_self, pow_zero, mul_one]
      have hpow : 2 ≤ 2 ^ (d + 1) := Nat.le_self_pow (Nat.succ_ne_zero d) 2
      have hpow2 : 2 ^ (d + 1 + 1) = 2 * 2 ^ (d + 1) := by rw [pow_succ']
      omega

private lemma sum_Ico_left_block {m e : ℕ} (hm : 2 ≤ m) (he2 : 2 ≤ e) (he_lt : e ≤ m - 1) :
    (∑ l ∈ Finset.Ico 1 (e - 1), l * 2 ^ (m - l - 3)) + (e - 1) * 2 ^ (m - e - 1) =
      2 ^ (m - 2) - 2 ^ (m - e - 1) := by
  have h1e : 1 ≤ e - 1 := by omega
  have hsum : ∑ l ∈ Finset.Ico 1 (e - 1), l * 2 ^ (m - l - 3) =
      2 ^ (m - e - 1) * ∑ l ∈ Finset.Ico 1 (e - 1), l * 2 ^ (e - 1 - 1 - l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl2 : l < e - 1 := (Finset.mem_Ico.mp hl).2
    have hpow : 2 ^ (m - l - 3) = 2 ^ (m - e - 1) * 2 ^ (e - 1 - 1 - l) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [hsum, mul_comm (e - 1), ← mul_add, sum_Ico_mul_two_pow_sub_add h1e]
  have h1pe : 1 ≤ 2 ^ (e - 1) := Nat.one_le_two_pow
  rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show m - e - 1 + (e - 1) = m - 2 by omega]

private lemma two_pow_sub_one_mul_le {m e : ℕ} (he1 : 1 ≤ e) :
    2 ^ (m - e - 1) ≤ 2 ^ (m - 2) :=
  Nat.pow_le_pow_right (by decide) (by omega)

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] [Finite F]

/-- For `1 ≤ τ < 2 ^ m - 1`, the weighted block-count sum
`∑ l ∈ Finset.range m, l * (N^{(\tau)}(0, 0; l) + N^{(\tau)}(0, 1; l))` for
`mSeq π (2 ^ m - 1)` equals `2 ^ (m - 2) + 2 ^ (m - e - 1) - 1` when `b₀ = 0` and
`2 ^ (m - 2) - 2 ^ (m - e - 1)` when `b₀ = 1` (with `e = invOneAddExp`, `b₀ = invOneAddConst`).
-/
theorem sum_mul_blockTypeCount_mSeq_zero_add {m : ℕ}
    (hF : Module.finrank (ZMod 2) F = m) {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1))
    {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∑ l ∈ Finset.range m,
        l * (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
          blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l) =
      if invOneAddConst hF hπ τ = 0 then
        2 ^ (m - 2) + 2 ^ (m - invOneAddExp hF hπ τ - 1) - 1
      else
        2 ^ (m - 2) - 2 ^ (m - invOneAddExp hF hπ τ - 1) := by
  let s := mSeq π (2 ^ m - 1)
  let N : ℕ → ℕ := fun l ↦ blockTypeCount s (seqShift s τ) 0 0 l +
    blockTypeCount s (seqShift s τ) 0 1 l
  change ∑ l ∈ Finset.range m, l * N l = _
  have hm : 2 ≤ m := m_ge_two_of_tau hτ₁ hτ₂
  set e := invOneAddExp hF hπ τ
  set b₀ := invOneAddConst hF hπ τ
  have he1 : 1 ≤ e := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : e ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  have hm1 : 1 ≤ m - 1 := by omega
  have hsplit_top : ∑ l ∈ Finset.range m, l * N l =
      (∑ l ∈ Finset.Ico 1 (m - 1), l * N l) + (m - 1) * N (m - 1) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m), zero_mul,
      zero_add, Nat.zero_add]
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [Finset.sum_Ico_succ_top hm1]
  have hN_last : N (m - 1) = if b₀ = 0 then 1 else 0 :=
    blockTypeCount_mSeq_zero_add_sub_one hF hπ hτ₁ hτ₂
  have hsplit_mid : ∑ l ∈ Finset.Ico 1 (m - 1), l * N l =
      (∑ l ∈ Finset.Ico 1 e, l * N l) + ∑ l ∈ Finset.Ico e (m - 1), l * N l := by
    rw [← Finset.sum_Ico_consecutive (fun l ↦ l * N l) he1 he2]
  have hleft_val : ∑ l ∈ Finset.Ico 1 (e - 1), l * N l =
      ∑ l ∈ Finset.Ico 1 (e - 1), l * 2 ^ (m - l - 3) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.mp hl
    have hle_e : l ≤ e - 2 := by omega
    rw [show N l = 2 ^ (m - l - 3) from
      blockTypeCount_mSeq_zero_add_of_le_sub_two hF hπ hτ₁ hτ₂ hl1 hle_e]
  have hright_val : ∑ l ∈ Finset.Ico e (m - 1), l * N l =
      ∑ l ∈ Finset.Ico e (m - 1), l * (if b₀ = 0 then 2 ^ (m - l - 2) else 0) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    obtain ⟨hl1, hl2⟩ := Finset.mem_Ico.mp hl
    have hl_ge1 : 1 ≤ l := by omega
    have hl_le : l ≤ m - 2 := by omega
    rw [show N l = if b₀ = 0 then 2 ^ (m - l - 2) else 0 from
      blockTypeCount_mSeq_zero_add_of_ge hF hπ hτ₁ hτ₂ hl_ge1 hl_le hl1]
  rw [hsplit_top, hsplit_mid, hN_last, hright_val]
  rcases zmod_two_eq_zero_or_one b₀ with hb0 | hb1
  · have hb_if : b₀ = 0 := hb0
    simp only [hb_if, ↓reduceIte, mul_one]
    have hU_full : (∑ l ∈ Finset.Ico 1 (m - 1), l * 2 ^ (m - 2 - l)) + (m - 1) =
        2 ^ (m - 1) - 1 := by
      simpa [show m - 1 - 1 = m - 2 by omega] using sum_Ico_mul_two_pow_sub_add hm1
    have hU_split : ∑ l ∈ Finset.Ico 1 (m - 1), l * 2 ^ (m - 2 - l) =
        (∑ l ∈ Finset.Ico 1 e, l * 2 ^ (m - 2 - l)) +
          ∑ l ∈ Finset.Ico e (m - 1), l * 2 ^ (m - l - 2) := by
      rw [← Finset.sum_Ico_consecutive (fun l ↦ l * 2 ^ (m - 2 - l)) he1 he2]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show m - 2 - l = m - l - 2 by omega]
    by_cases he_eq : e = 1
    · have hIco1 : Finset.Ico 1 e = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [hIco1, Finset.sum_empty, zero_add] at hU_split ⊢
      have hpow2 : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
        rw [← two_mul, show m - 1 = (m - 2) + 1 by omega, pow_succ']
      have he_exp : m - e - 1 = m - 2 := by omega
      rw [hU_split, hpow2] at hU_full
      rw [he_exp, hU_full]
    · have he2_ge : 2 ≤ e := by omega
      have h1_lt_e : 1 ≤ e - 1 := by omega
      have hmid_e : ∑ l ∈ Finset.Ico 1 e, l * N l = ∑ l ∈ Finset.Ico 1 (e - 1), l * N l := by
        have hsum_e : ∑ l ∈ Finset.Ico 1 e, l * N l =
            (∑ l ∈ Finset.Ico 1 (e - 1), l * N l) + (e - 1) * N (e - 1) := by
          conv_lhs => rw [show e = (e - 1) + 1 by omega]
          rw [Finset.sum_Ico_succ_top h1_lt_e]
        have hNe : N (e - 1) = 0 := by
          have h := blockTypeCount_mSeq_zero_add_of_eq_sub_one hF hπ hτ₁ hτ₂ h1_lt_e (by omega) rfl
          change N (e - 1) = if b₀ = 1 then 2 ^ (m - (e - 1) - 2) else 0 at h
          have hne1 : b₀ ≠ 1 := by rw [hb_if]; decide
          rw [ite_eq_right hne1] at h
          exact h
        rw [hsum_e, hNe, mul_zero, add_zero]
      have hUe : ∑ l ∈ Finset.Ico 1 e, l * 2 ^ (m - 2 - l) =
          2 * (∑ l ∈ Finset.Ico 1 (e - 1), l * 2 ^ (m - l - 3)) + (e - 1) * 2 ^ (m - e - 1) := by
        conv_lhs => rw [show e = (e - 1) + 1 by omega]
        rw [Finset.sum_Ico_succ_top h1_lt_e]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hl2 : l < e - 1 := (Finset.mem_Ico.mp hl).2
          have hpow : 2 ^ (m - 2 - l) = 2 * 2 ^ (m - l - 3) := by
            rw [show m - 2 - l = (m - l - 3) + 1 by omega, pow_succ']
          rw [hpow]
          ring
        · rw [show m - 2 - (e - 1) = m - e - 1 by omega]
      have hblk := sum_Ico_left_block hm he2_ge he2
      have hle_pow : 2 ^ (m - e - 1) ≤ 2 ^ (m - 2) := two_pow_sub_one_mul_le he1
      have h1_pow : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
      have hpow2 : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
        rw [← two_mul, show m - 1 = (m - 2) + 1 by omega, pow_succ']
      rw [hU_split, hUe, hpow2] at hU_full
      rw [hmid_e, hleft_val]
      omega
  · have hb_ne : b₀ ≠ 0 := by rw [hb1]; decide
    simp only [hb_ne, ↓reduceIte, mul_zero, add_zero, Finset.sum_const_zero]
    by_cases he_eq : e = 1
    · have hIco1 : Finset.Ico 1 e = ∅ := Finset.Ico_eq_empty_of_le (by omega)
      rw [hIco1, Finset.sum_empty]
      have he_exp : m - e - 1 = m - 2 := by omega
      rw [he_exp, Nat.sub_self]
    · have he2_ge : 2 ≤ e := by omega
      have h1_lt_e : 1 ≤ e - 1 := by omega
      conv_lhs => rw [show e = (e - 1) + 1 by omega]
      rw [Finset.sum_Ico_succ_top h1_lt_e, hleft_val]
      have hNe : N (e - 1) = 2 ^ (m - e - 1) := by
        have h := blockTypeCount_mSeq_zero_add_of_eq_sub_one hF hπ hτ₁ hτ₂ h1_lt_e (by omega) rfl
        change N (e - 1) = if b₀ = 1 then 2 ^ (m - (e - 1) - 2) else 0 at h
        rw [ite_eq_left hb1, show m - (e - 1) - 2 = m - e - 1 by omega] at h
        exact h
      rw [hNe]
      exact sum_Ico_left_block hm he2_ge he2

/-- Closed formula for `pairG (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ)` when
`1 ≤ τ < 2 ^ m - 1`, in terms of `invOneAddExp hF hπ τ` and `invOneAddConst hF hπ τ`. -/
theorem pairG_mSeq_eq_invOneAdd {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    pairG (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) =
      if invOneAddConst hF hπ τ = 0 then
        2 ^ (m - 1) + 2 ^ (m - invOneAddExp hF hπ τ - 1) - 1
      else
        2 ^ (m - 1) - 2 ^ (m - invOneAddExp hF hπ τ - 1) := by
  have hm : 2 ≤ m := m_ge_two_of_tau hτ₁ hτ₂
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have hsum := sum_mul_blockTypeCount_mSeq_zero_add hF hπ hτ₁ hτ₂
  have hico :
      ∑ l ∈ Finset.Ico 1 m,
          l * (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
            blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l) =
        ∑ l ∈ Finset.range m,
          l * (blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 0 l +
            blockTypeCount (mSeq π (2 ^ m - 1)) (seqShift (mSeq π (2 ^ m - 1)) τ) 0 1 l) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m), zero_mul,
      zero_add, Nat.zero_add]
  rw [pairG_mSeq_eq hF hπ hτ₁ hτ₂, hico, hsum]
  have hpow2 : 2 ^ (m - 1) = 2 ^ (m - 2) + 2 ^ (m - 2) := by
    rw [← two_mul, show m - 1 = (m - 2) + 1 by omega, pow_succ']
  have hle : 2 ^ (m - invOneAddExp hF hπ τ - 1) ≤ 2 ^ (m - 2) := two_pow_sub_one_mul_le he1
  have hpow1 : 1 ≤ 2 ^ (m - 2) := Nat.one_le_two_pow
  have hpow_sum : 1 ≤ 2 ^ (m - 2) + 2 ^ (m - invOneAddExp hF hπ τ - 1) :=
    Nat.le_add_right_of_le hpow1
  rw [hpow2]
  split_ifs
  · rw [← Nat.add_sub_assoc hpow_sum, Nat.add_assoc]
  · rw [← Nat.add_sub_assoc hle]

/-- Closed formula for `arithAutocorr (mSeq π (2 ^ m - 1)) τ` when `1 ≤ τ < 2 ^ m - 1`: it
equals `2 ^ (m - e) - 1` when `b₀ = 1` and `-(2 ^ (m - e) - 1)` when `b₀ = 0`
(`e = invOneAddExp hF hπ τ`, `b₀ = invOneAddConst hF hπ τ`). -/
theorem arithAutocorr_mSeq_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    arithAutocorr (mSeq π (2 ^ m - 1)) τ =
      if invOneAddConst hF hπ τ = 1 then
        (2 ^ (m - invOneAddExp hF hπ τ) : ℤ) - 1
      else
        -((2 ^ (m - invOneAddExp hF hπ τ) : ℤ) - 1) := by
  have hm : 2 ≤ m := m_ge_two_of_tau hτ₁ hτ₂
  have hm_n : 2 ≤ 2 ^ m - 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
    omega
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : invOneAddExp hF hπ τ ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  rw [arithAutocorr_eq_sub_two_mul_pairG_of_hasMinimalPeriod hm_n
    (hasMinimalPeriod_mSeq hF hπ) hτ₁ hτ₂, pairG_mSeq_eq_invOneAdd hF hπ hτ₁ hτ₂]
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2m1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
  have h2e : 2 ^ (m - invOneAddExp hF hπ τ) = 2 * 2 ^ (m - invOneAddExp hF hπ τ - 1) := by
    conv_lhs => rw [show m - invOneAddExp hF hπ τ =
      (m - invOneAddExp hF hπ τ - 1) + 1 by omega, pow_succ']
  have hle_sum : 2 ^ (m - invOneAddExp hF hπ τ - 1) ≤ 2 ^ (m - 1) := by
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h1_sum : 1 ≤ 2 ^ (m - 1) + 2 ^ (m - invOneAddExp hF hπ τ - 1) := by
    have : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
    omega
  rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
  · have hne : invOneAddConst hF hπ τ ≠ 1 := by rw [h0]; decide
    rw [ite_eq_left h0, ite_eq_right hne]
    zify [h2m, h1_sum]
    zify at h2m1 h2e
    omega
  · have hne : invOneAddConst hF hπ τ ≠ 0 := by rw [h1]; decide
    rw [ite_eq_right hne, ite_eq_left h1]
    zify [h2m, hle_sum]
    zify at h2m1 h2e
    omega

/-! ### Remark and Theorem 2 `(II)` / Conjecture 1 -/

private lemma two_pow_sub_one_inj {a b : ℕ} (h : (2 ^ a : ℤ) - 1 = (2 ^ b : ℤ) - 1) :
    a = b := by
  have hpow : (2 ^ a : ℤ) = (2 ^ b : ℤ) := sub_left_inj.mp h
  have hnat : 2 ^ a = 2 ^ b := by exact_mod_cast hpow
  exact (Nat.pow_right_injective (by decide : 1 < 2)) hnat

private lemma abs_two_pow_sub_one {k : ℕ} (hk : 1 ≤ k) :
    |(2 ^ k : ℤ) - 1| = (2 ^ k : ℤ) - 1 := by
  have h2 : (2 : ℤ) ≤ 2 ^ k := by exact_mod_cast Nat.le_self_pow (by omega) 2
  exact abs_of_nonneg (by omega)

/-- For `1 ≤ τ < 2 ^ m - 1` and any `k : ℕ`,
`|arithAutocorr (mSeq π (2 ^ m - 1)) τ| = 2 ^ k - 1` iff `invOneAddExp hF hπ τ = m - k`. -/
theorem abs_arithAutocorr_mSeq_eq_iff {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) (k : ℕ) :
    |arithAutocorr (mSeq π (2 ^ m - 1)) τ| = (2 ^ k : ℤ) - 1 ↔
      invOneAddExp hF hπ τ = m - k := by
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : invOneAddExp hF hπ τ ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  have hme1 : 1 ≤ m - invOneAddExp hF hπ τ := by omega
  rw [arithAutocorr_mSeq_eq hF hπ hτ₁ hτ₂]
  have habs :
      |(if invOneAddConst hF hπ τ = 1 then
          (2 ^ (m - invOneAddExp hF hπ τ) : ℤ) - 1
        else
          -((2 ^ (m - invOneAddExp hF hπ τ) : ℤ) - 1))| =
        (2 ^ (m - invOneAddExp hF hπ τ) : ℤ) - 1 := by
    split_ifs
    · exact abs_two_pow_sub_one hme1
    · rw [abs_neg]
      exact abs_two_pow_sub_one hme1
  rw [habs]
  constructor
  · intro heq
    have hk_eq := two_pow_sub_one_inj heq
    omega
  · intro heq
    have hk_eq : m - invOneAddExp hF hπ τ = k := by omega
    rw [hk_eq]

/-- For `1 ≤ τ < 2 ^ m - 1` and any `k : ℕ`,
`arithAutocorr (mSeq π (2 ^ m - 1)) τ = 2 ^ k - 1` iff `invOneAddExp hF hπ τ = m - k` and
`invOneAddConst hF hπ τ = 1`. -/
theorem arithAutocorr_mSeq_eq_pos_iff {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) (k : ℕ) :
    arithAutocorr (mSeq π (2 ^ m - 1)) τ = (2 ^ k : ℤ) - 1 ↔
      invOneAddExp hF hπ τ = m - k ∧ invOneAddConst hF hπ τ = 1 := by
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : invOneAddExp hF hπ τ ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  have h2k : (1 : ℤ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
  have h2me : (2 : ℤ) ≤ 2 ^ (m - invOneAddExp hF hπ τ) := by
    exact_mod_cast Nat.le_self_pow (by omega : m - invOneAddExp hF hπ τ ≠ 0) 2
  constructor
  · intro h
    rw [arithAutocorr_mSeq_eq hF hπ hτ₁ hτ₂] at h
    rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
    · exfalso
      have hne : invOneAddConst hF hπ τ ≠ 1 := by rw [h0]; decide
      rw [ite_eq_right hne] at h
      omega
    · rw [ite_eq_left h1] at h
      have heq := two_pow_sub_one_inj h
      exact ⟨by omega, h1⟩
  · rintro ⟨he, hb⟩
    rw [arithAutocorr_mSeq_eq hF hπ hτ₁ hτ₂, ite_eq_left hb, he, show m - (m - k) = k by omega]

/-- For `1 ≤ τ < 2 ^ m - 1` and any `k : ℕ`,
`arithAutocorr (mSeq π (2 ^ m - 1)) τ = -(2 ^ k - 1)` iff `invOneAddExp hF hπ τ = m - k` and
`invOneAddConst hF hπ τ = 0`. -/
theorem arithAutocorr_mSeq_eq_neg_iff {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) (k : ℕ) :
    arithAutocorr (mSeq π (2 ^ m - 1)) τ = -((2 ^ k : ℤ) - 1) ↔
      invOneAddExp hF hπ τ = m - k ∧ invOneAddConst hF hπ τ = 0 := by
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : invOneAddExp hF hπ τ ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  have h2k : (1 : ℤ) ≤ 2 ^ k := by exact_mod_cast Nat.one_le_two_pow (n := k)
  have h2me : (2 : ℤ) ≤ 2 ^ (m - invOneAddExp hF hπ τ) := by
    exact_mod_cast Nat.le_self_pow (by omega : m - invOneAddExp hF hπ τ ≠ 0) 2
  constructor
  · intro h
    rw [arithAutocorr_mSeq_eq hF hπ hτ₁ hτ₂] at h
    rcases zmod_two_eq_zero_or_one (invOneAddConst hF hπ τ) with h0 | h1
    · have hne : invOneAddConst hF hπ τ ≠ 1 := by rw [h0]; decide
      rw [ite_eq_right hne] at h
      have heq := two_pow_sub_one_inj (neg_inj.mp h)
      exact ⟨by omega, h0⟩
    · exfalso
      rw [ite_eq_left h1] at h
      omega
  · rintro ⟨he, hb⟩
    have hne : invOneAddConst hF hπ τ ≠ 1 := by rw [hb]; decide
    rw [arithAutocorr_mSeq_eq hF hπ hτ₁ hτ₂, ite_eq_right hne, he, show m - (m - k) = k by omega]

/-- For every proper shift `1 ≤ τ < 2 ^ m - 1`, `arithAutocorr (mSeq π (2 ^ m - 1)) τ` equals
`2 ^ k - 1` or `-(2 ^ k - 1)` for some `1 ≤ k ≤ m - 1`. -/
theorem arithAutocorr_mSeq_mem {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {τ : ℕ}
    (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m - 1 ∧
      (arithAutocorr (mSeq π (2 ^ m - 1)) τ = (2 ^ k : ℤ) - 1 ∨
        arithAutocorr (mSeq π (2 ^ m - 1)) τ = -((2 ^ k : ℤ) - 1)) := by
  have he1 : 1 ≤ invOneAddExp hF hπ τ := one_le_invOneAddExp hF hπ hτ₁ hτ₂
  have he2 : invOneAddExp hF hπ τ ≤ m - 1 := invOneAddExp_le_sub_one hF hπ τ
  refine ⟨m - invOneAddExp hF hπ τ, by omega, by omega, ?_⟩
  rw [arithAutocorr_mSeq_eq hF hπ hτ₁ hτ₂]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- For `ε ∈ {1, -1}` and `1 ≤ k ≤ m - 1`, the number of shifts `1 ≤ τ < 2 ^ m - 1`
satisfying `arithAutocorr (mSeq π (2 ^ m - 1)) τ = ε * (2 ^ k - 1)` equals
`2 ^ (m - k - 1)`. -/
theorem card_filter_arithAutocorr_mSeq_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m - 1) :
    ((Finset.Ico 1 (2 ^ m - 1)).filter fun τ ↦
      arithAutocorr (mSeq π (2 ^ m - 1)) τ = ε * ((2 ^ k : ℤ) - 1)).card =
      2 ^ (m - k - 1) := by
  have hm_pos : 0 < m := hF ▸ Module.finrank_pos
  have he1 : 1 ≤ m - k := by omega
  have he2 : m - k ≤ m - 1 := Nat.sub_le_sub_left hk₁ m
  rcases hε with rfl | rfl
  · simp only [one_mul]
    have hfilt :
        (Finset.Ico 1 (2 ^ m - 1)).filter
            (fun τ ↦ arithAutocorr (mSeq π (2 ^ m - 1)) τ = (2 ^ k : ℤ) - 1) =
          (Finset.Ico 1 (2 ^ m - 1)).filter
            (fun τ ↦ invOneAddExp hF hπ τ = m - k ∧ invOneAddConst hF hπ τ = 1) := by
      refine Finset.filter_congr fun τ hτ ↦ ?_
      obtain ⟨hτ₁, hτ₂⟩ := Finset.mem_Ico.mp hτ
      exact arithAutocorr_mSeq_eq_pos_iff hF hπ hτ₁ hτ₂ k
    rw [hfilt, card_filter_invOneAddExp_and_const hF hπ he1 he2 1]
  · simp only [neg_one_mul]
    have hfilt :
        (Finset.Ico 1 (2 ^ m - 1)).filter
            (fun τ ↦ arithAutocorr (mSeq π (2 ^ m - 1)) τ = -((2 ^ k : ℤ) - 1)) =
          (Finset.Ico 1 (2 ^ m - 1)).filter
            (fun τ ↦ invOneAddExp hF hπ τ = m - k ∧ invOneAddConst hF hπ τ = 0) := by
      refine Finset.filter_congr fun τ hτ ↦ ?_
      obtain ⟨hτ₁, hτ₂⟩ := Finset.mem_Ico.mp hτ
      exact arithAutocorr_mSeq_eq_neg_iff hF hπ hτ₁ hτ₂ k
    rw [hfilt, card_filter_invOneAddExp_and_const hF hπ he1 he2 0]

/-- For `ε ∈ {1, -1}` and `1 ≤ k ≤ m - 1`, the value `ε * (2 ^ k - 1)` has multiplicity
`2 ^ (m - k - 1)` in `arithAutocorrDist (2 ^ m - 1) (mSeq π (2 ^ m - 1))`. -/
theorem count_arithAutocorrDist_mSeq_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m - 1) :
    Multiset.count (ε * ((2 ^ k : ℤ) - 1))
        (arithAutocorrDist (2 ^ m - 1) (mSeq π (2 ^ m - 1))) =
      2 ^ (m - k - 1) := by
  rw [count_arithAutocorrDist]
  exact card_filter_arithAutocorr_mSeq_eq hF hπ hε hk₁ hk₂

/-- For `1 ≤ k ≤ m - 1`, the number of proper shifts `1 ≤ τ < 2 ^ m - 1` with
`|arithAutocorr (mSeq π (2 ^ m - 1)) τ| = 2 ^ k - 1` equals `2 ^ (m - k)`. -/
theorem card_filter_abs_arithAutocorr_mSeq_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m - 1) :
    ((Finset.Ico 1 (2 ^ m - 1)).filter fun τ ↦
      |arithAutocorr (mSeq π (2 ^ m - 1)) τ| = (2 ^ k : ℤ) - 1).card =
      2 ^ (m - k) := by
  let S := Finset.Ico 1 (2 ^ m - 1)
  let s := mSeq π (2 ^ m - 1)
  let A_pos := S.filter fun τ ↦ arithAutocorr s τ = (2 ^ k : ℤ) - 1
  let A_neg := S.filter fun τ ↦ arithAutocorr s τ = -((2 ^ k : ℤ) - 1)
  have h2k : (2 : ℤ) ≤ 2 ^ k := by
    have : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hdisj : Disjoint A_pos A_neg := by
    rw [Finset.disjoint_left]
    intro τ h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    omega
  have hunion : S.filter (fun τ ↦ |arithAutocorr s τ| = (2 ^ k : ℤ) - 1) = A_pos ∪ A_neg := by
    ext τ
    simp only [Finset.mem_filter, Finset.mem_union, A_pos, A_neg, S]
    constructor
    · rintro ⟨hmem, habs⟩
      rcases abs_eq (by omega : 0 ≤ (2 ^ k : ℤ) - 1) |>.mp habs with h | h
      · exact Or.inl ⟨hmem, h⟩
      · exact Or.inr ⟨hmem, h⟩
    · rintro (⟨hmem, h⟩ | ⟨hmem, h⟩)
      · exact ⟨hmem, by rw [h, abs_two_pow_sub_one hk₁]⟩
      · exact ⟨hmem, by rw [h, abs_neg, abs_two_pow_sub_one hk₁]⟩
  have hc_pos : A_pos.card = 2 ^ (m - k - 1) := by
    simpa [A_pos, S, s] using
      card_filter_arithAutocorr_mSeq_eq hF hπ (Or.inl rfl) hk₁ hk₂
  have hc_neg : A_neg.card = 2 ^ (m - k - 1) := by
    simpa [A_neg, S, s] using
      card_filter_arithAutocorr_mSeq_eq hF hπ (Or.inr rfl) hk₁ hk₂
  rw [hunion, Finset.card_union_of_disjoint hdisj, hc_pos, hc_neg, ← two_mul,
    ← pow_succ', show m - k - 1 + 1 = m - k by omega]

/-- For `1 ≤ k ≤ m - 1`, the sum of multiplicities of `2 ^ k - 1` and `-(2 ^ k - 1)` in
`arithAutocorrDist (2 ^ m - 1) (mSeq π (2 ^ m - 1))` equals `2 ^ (m - k)`. -/
theorem count_abs_arithAutocorrDist_mSeq_eq {m : ℕ} (hF : Module.finrank (ZMod 2) F = m)
    {π : F} (hπ : IsPrimitiveRoot π (2 ^ m - 1)) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ m - 1) :
    Multiset.count ((2 ^ k : ℤ) - 1)
          (arithAutocorrDist (2 ^ m - 1) (mSeq π (2 ^ m - 1))) +
        Multiset.count (-((2 ^ k : ℤ) - 1))
          (arithAutocorrDist (2 ^ m - 1) (mSeq π (2 ^ m - 1))) =
      2 ^ (m - k) := by
  have hc1 := count_arithAutocorrDist_mSeq_eq hF hπ (Or.inl rfl) hk₁ hk₂
  have hc2 := count_arithAutocorrDist_mSeq_eq hF hπ (Or.inr rfl) hk₁ hk₂
  rw [one_mul] at hc1
  rw [neg_one_mul] at hc2
  rw [hc1, hc2, ← two_mul, ← pow_succ', show m - k - 1 + 1 = m - k by omega]

end TheoremTwo

/-! ### Canonical `InformationTheory.IsBinaryMSequence` & Conjecture 1 proof -/

section CanonicalConjectureProof

private lemma exists_arithAutocorr_eq_mSeq {m : ℕ} {s : ℕ → ZMod 2}
    (hs : InformationTheory.IsBinaryMSequence m s) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra (ZMod 2) F) (_ : Finite F)
      (_ : Module.finrank (ZMod 2) F = m) (π : F) (_ : IsPrimitiveRoot π (2 ^ m - 1)),
      ∀ τ : ℕ,
        InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ =
          arithAutocorr (mSeq π (2 ^ m - 1)) τ := by
  obtain ⟨E, _, hE_prim, _, β, hβ, hs_eq⟩ := hs.exists_trace_repr
  let F := AdjoinRoot E.charPoly
  let π : F := AdjoinRoot.root E.charPoly
  have : Fact (Irreducible E.charPoly) := ⟨hE_prim.irreducible⟩
  let pb : PowerBasis (ZMod 2) F := AdjoinRoot.powerBasis' E.charPoly_monic
  have : Module.Finite (ZMod 2) F := pb.finite
  have : Finite F := Module.finite_of_finite (ZMod 2)
  have hF : Module.finrank (ZMod 2) F = m := by
    rw [pb.finrank, AdjoinRoot.powerBasis'_dim, hE_prim.natDegree_eq]
  have hπ : IsPrimitiveRoot π (2 ^ m - 1) := hE_prim.isPrimitiveRoot_root
  have hm_pos : 0 < m := hF ▸ Module.finrank_pos
  have hn_ne : 2 ^ m - 1 ≠ 0 := (Nat.sub_pos_of_lt (Nat.one_lt_two_pow hm_pos.ne')).ne'
  have hπ0 : π ≠ 0 := hπ.ne_zero hn_ne
  let φ : Fin (2 ^ m - 1) → Fˣ := fun i ↦ Units.mk0 (π ^ (i : ℕ)) (pow_ne_zero _ hπ0)
  have hφ_inj : Function.Injective φ := fun i j hij ↦
    Fin.ext (hπ.pow_inj i.isLt j.isLt (congrArg Units.val hij))
  have hcard : Nat.card Fˣ = 2 ^ m - 1 := by
    rw [Nat.card_units, natCard_eq_two_pow_of_finrank hF]
  let _ : Fintype Fˣ := Fintype.ofFinite Fˣ
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_fin, hcard]⟩
  obtain ⟨t, ht⟩ := hφ_bij.2 (Units.mk0 β hβ)
  have hπt : π ^ (t : ℕ) = β := congrArg Units.val ht
  have hs_per : s = periodicExtend (seqShift (mSeq π (2 ^ m - 1)) (t : ℕ)) := by
    ext i
    rw [periodicExtend_seqShift, periodicExtend_mSeq_apply hF hπ, hs_eq i, ← hπt, ← pow_add,
      Nat.add_comm (t : ℕ) i]
  refine ⟨F, inferInstance, inferInstance, inferInstance, hF, π, hπ, fun τ ↦ ?_⟩
  rw [hs_per, ← arithAutocorr_eq_arithmeticAutocorrelation, arithAutocorr_seqShift]

/-- For every canonical binary $m$-sequence `s` of order `m` and every nontrivial shift
`1 ≤ τ < 2 ^ m - 1`, `InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ` equals
`2 ^ k - 1` or `-(2 ^ k - 1)` for some `1 ≤ k < m`. -/
theorem isBinaryMSequence_arithAutocorr_mem {m : ℕ} {s : ℕ → ZMod 2}
    (hs : InformationTheory.IsBinaryMSequence m s) {τ : ℕ} (hτ₁ : 1 ≤ τ) (hτ₂ : τ < 2 ^ m - 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k < m ∧
      (InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ = (2 ^ k : ℤ) - 1 ∨
        InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ = -((2 ^ k : ℤ) - 1)) := by
  obtain ⟨F, _, _, _, hF, π, hπ, h_eq⟩ := exists_arithAutocorr_eq_mSeq hs
  obtain ⟨k, hk₁, hk₂, hmem⟩ := arithAutocorr_mSeq_mem hF hπ hτ₁ hτ₂
  have hm_pos : 0 < m := hF ▸ Module.finrank_pos
  refine ⟨k, hk₁, by omega, ?_⟩
  rw [h_eq τ]
  exact hmem

/-- For every canonical binary $m$-sequence `s` of order `m`, sign `ε ∈ {1, -1}`, and `1 ≤ k < m`,
the number of nontrivial shifts `1 ≤ τ < 2 ^ m - 1` satisfying
`InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ = ε * (2 ^ k - 1)` equals
`2 ^ (m - k - 1)`. -/
theorem card_filter_isBinaryMSequence_arithAutocorr_eq {m : ℕ} {s : ℕ → ZMod 2}
    (hs : InformationTheory.IsBinaryMSequence m s) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    ((Finset.Ico 1 (2 ^ m - 1)).filter fun τ ↦
      InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ = ε * ((2 ^ k : ℤ) - 1)).card =
      2 ^ (m - k - 1) := by
  obtain ⟨F, _, _, _, hF, π, hπ, h_eq⟩ := exists_arithAutocorr_eq_mSeq hs
  simp_rw [h_eq]
  exact card_filter_arithAutocorr_mSeq_eq hF hπ hε hk₁ (by omega)

/-- For every canonical binary $m$-sequence `s` of order `m` and `1 ≤ k < m`, the number of
nontrivial shifts `1 ≤ τ < 2 ^ m - 1` satisfying
`|InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ| = 2 ^ k - 1` equals `2 ^ (m - k)`.
-/
theorem card_filter_abs_isBinaryMSequence_arithAutocorr_eq {m : ℕ} {s : ℕ → ZMod 2}
    (hs : InformationTheory.IsBinaryMSequence m s) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < m) :
    ((Finset.Ico 1 (2 ^ m - 1)).filter fun τ ↦
      |InformationTheory.arithmeticAutocorrelation s (2 ^ m - 1) τ| = (2 ^ k : ℤ) - 1).card =
      2 ^ (m - k) := by
  obtain ⟨F, _, _, _, hF, π, hπ, h_eq⟩ := exists_arithAutocorr_eq_mSeq hs
  simp_rw [h_eq]
  exact card_filter_abs_arithAutocorr_mSeq_eq hF hπ hk₁ (by omega)

/-- The Chen–Niu–Sang–Wu / Goresky–Klapper $2$-adic arithmetic autocorrelation distribution
conjecture holds at every order `m ≥ 1`. -/
theorem mSequenceArithmeticAutocorrelationConjectureAt_holds (m : ℕ) (_hm : 1 ≤ m) :
    InformationTheory.MSequenceArithmeticAutocorrelationConjectureAt m := by
  rw [InformationTheory.mSequenceArithmeticAutocorrelationConjectureAt_iff]
  intro s hs
  exact ⟨fun τ hτ₁ hτ₂ ↦ isBinaryMSequence_arithAutocorr_mem hs hτ₁ hτ₂,
    fun k hk₁ hk₂ ↦ card_filter_abs_isBinaryMSequence_arithAutocorr_eq hs hk₁ hk₂⟩

/-- Full proof of the Chen–Niu–Sang–Wu / Goresky–Klapper $2$-adic arithmetic autocorrelation
distribution conjecture for all orders `m ≥ 1`. -/
theorem mSequenceArithmeticAutocorrelationConjecture_holds :
    InformationTheory.MSequenceArithmeticAutocorrelationConjecture := by
  rw [InformationTheory.mSequenceArithmeticAutocorrelationConjecture_iff]
  exact fun m hm ↦ mSequenceArithmeticAutocorrelationConjectureAt_holds m hm

end CanonicalConjectureProof

end Papers.arxiv_2211_16766
