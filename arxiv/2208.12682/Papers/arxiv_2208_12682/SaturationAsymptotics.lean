module

/- Source paper attribution (adapted work):
Title: Saturation of multidimensional 0-1 matrices
Authors: Shen-Fu Tsai
Source: arXiv:2208.12682 (v1), https://arxiv.org/abs/2208.12682v1
Copyright: Copyright (c) 2022 Shen-Fu Tsai
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original author does not endorse this adapted work.
See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2208_12682.Defs
public import Papers.arxiv_2208_12682.Basics
public import Papers.arxiv_2208_12682.Extremal

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Push

/-!
# General Saturation Asymptotics for Multidimensional 0-1 Matrices

Asymptotic and quantitative saturation upper and lower bounds (under standard Lean axioms) for
`d`-dimensional 0-1 matrices from Section 4 (lines 102–115) of Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices* (`arXiv:2208.12682v1`):

* `ZeroOneMatrix.frameMatrix`, `ZeroOneMatrix.frameMatrix_def`,
  `ZeroOneMatrix.frameMatrix_eq_false_iff`, `ZeroOneMatrix.frameMatrix_eq_true_iff`,
  `ZeroOneMatrix.avoids_frameMatrix`, `ZeroOneMatrix.isSaturating_frameMatrix`,
  `ZeroOneMatrix.weight_frameMatrix`, `ZeroOneMatrix.satUnif_le`,
  `ZeroOneMatrix.satUnif_le_of_isNonzero`,
  `ZeroOneMatrix.satUnif_isBigO_pow`: boundary-frame saturating matrix construction, exact weight
  `n ^ d - ∏ i, (n + 1 - l i)` (for `l i ≤ n`), uniform polynomial bound, and
  `sat(n; P, d) = O(n^{d - 1})` for every `d`-dimensional 0-1 pattern `P`.
* `ZeroOneMatrix.exists_true_mem_iRow_of_isSaturating_diagConcat`,
  `ZeroOneMatrix.prod_compl_le_sat_diagConcat`,
  `ZeroOneMatrix.pow_sub_one_le_satUnif_diagConcat`,
  `ZeroOneMatrix.satUnif_diagConcat_isTheta_pow`: every `i`-row (`CrossSection.iRow`) of a matrix
  saturating for `diagConcat A B` contains a `1`-entry, yielding
  `∏ j ∈ {i}ᶜ, n j ≤ sat n (diagConcat A B)`, `n ^ (d - 1) ≤ satUnif n (diagConcat A B)`, and
  `sat(n; diagConcat A B, d) = Θ(n^{d - 1})`.

## Source correspondence

Corresponds to Section 4 (lines 102–115) of Shen-Fu Tsai,
*Saturation of multidimensional 0-1 matrices*, `arXiv:2208.12682v1`:

* Section 4, Lemma 3 (lines 102–108): `ZeroOneMatrix.frameMatrix`,
  `ZeroOneMatrix.avoids_frameMatrix`, `ZeroOneMatrix.isSaturating_frameMatrix`,
  `ZeroOneMatrix.weight_frameMatrix`, `ZeroOneMatrix.satUnif_le`,
  `ZeroOneMatrix.satUnif_le_of_isNonzero`, `ZeroOneMatrix.satUnif_isBigO_pow`.
* Section 4, Lemma 4 (lines 110–115):
  `ZeroOneMatrix.exists_true_mem_iRow_of_isSaturating_diagConcat`,
  `ZeroOneMatrix.prod_compl_le_sat_diagConcat`,
  `ZeroOneMatrix.pow_sub_one_le_satUnif_diagConcat`,
  `ZeroOneMatrix.satUnif_diagConcat_isTheta_pow`.

## Formalization notes

* **All-zero pattern in Section 4, Lemma 3 (lines 102–108) of `arXiv:2208.12682v1`**: Line 106
  remarks that if `P` has no `1`-entry then `sat(n; P, d) = 0`. In
  `Papers.arxiv_2208_12682.Extremal` (`ZeroOneMatrix.sat_zeroMatrix_eq_zero`), when
  `P = zeroMatrix l` and `l i ≤ n` for every `i`, `sat(n; P, d) = 0` holds via the empty-set
  infimum, so `ZeroOneMatrix.satUnif_le` and `ZeroOneMatrix.satUnif_isBigO_pow` hold
  unconditionally for every `d`-dimensional 0-1 matrix `P` without an `IsNonzero P` hypothesis.
-/

namespace Papers.arxiv_2208_12682

public section

open scoped Finset

namespace ZeroOneMatrix

/-! ### General `O(n^{d - 1})` Saturation Upper Bound -/

section FrameUpperBound

variable {d : ℕ} {l : Fin d → ℕ}

/-- The `n × ⋯ × n` boundary-frame 0-1 matrix associated to a coordinate `x₀ : ∀ i, Fin (l i)`,
whose entry at `x'` is `false` (`0`) if and only if `(x₀ i : ℕ) ≤ (x' i : ℕ)` and
`(x' i : ℕ) + (l i - (x₀ i : ℕ)) ≤ n` along every axis `i`. -/
@[expose] def frameMatrix (n : ℕ) (x₀ : ∀ i : Fin d, Fin (l i)) :
    ZeroOneMatrix (fun _ : Fin d ↦ n) :=
  fun x' ↦
    !decide (∀ i : Fin d, (x₀ i : ℕ) ≤ (x' i : ℕ) ∧ (x' i : ℕ) + (l i - (x₀ i : ℕ)) ≤ n)

theorem frameMatrix_def (n : ℕ) (x₀ : ∀ i : Fin d, Fin (l i)) :
    frameMatrix n x₀ = fun x' ↦
      !decide (∀ i : Fin d, (x₀ i : ℕ) ≤ (x' i : ℕ) ∧ (x' i : ℕ) + (l i - (x₀ i : ℕ)) ≤ n) :=
  rfl

@[simp, grind =]
theorem frameMatrix_eq_false_iff {n : ℕ} {x₀ : ∀ i : Fin d, Fin (l i)}
    {x' : Fin d → Fin n} :
    frameMatrix n x₀ x' = false ↔
      ∀ i : Fin d, (x₀ i : ℕ) ≤ (x' i : ℕ) ∧ (x' i : ℕ) + (l i - (x₀ i : ℕ)) ≤ n := by
  simp [frameMatrix]

theorem frameMatrix_eq_true_iff {n : ℕ} {x₀ : ∀ i : Fin d, Fin (l i)}
    {x' : Fin d → Fin n} :
    frameMatrix n x₀ x' = true ↔
      ∃ i : Fin d, (x' i : ℕ) < (x₀ i : ℕ) ∨ n < (x' i : ℕ) + (l i - (x₀ i : ℕ)) := by
  simp only [frameMatrix, Bool.not_eq_true', decide_eq_false_iff_not]
  push Not
  exact exists_congr fun _ ↦ by omega

/-- Whenever `P x₀ = true`, `frameMatrix n x₀` avoids `P` for every grid size `n`. -/
theorem avoids_frameMatrix {P : ZeroOneMatrix l} {x₀ : ∀ i : Fin d, Fin (l i)}
    (hx₀ : P x₀ = true) (n : ℕ) :
    Avoids (frameMatrix n x₀) P := by
  rw [avoids_iff, contains_iff]
  rintro ⟨φ, hφ⟩
  have htrue : frameMatrix n x₀ (φ.applyPoint x₀) = true := isCopy_iff.mp hφ x₀ hx₀
  have hfalse : frameMatrix n x₀ (φ.applyPoint x₀) = false :=
    frameMatrix_eq_false_iff.mpr fun i ↦
      ⟨φ.val_le_applyPoint x₀ i, φ.applyPoint_add_sub_le x₀ i⟩
  exact Bool.false_ne_true (hfalse.symm.trans htrue)

/-- Whenever `P x₀ = true`, `frameMatrix n x₀` is saturating for `P` for every grid size `n`. -/
theorem isSaturating_frameMatrix {P : ZeroOneMatrix l} {x₀ : ∀ i : Fin d, Fin (l i)}
    (hx₀ : P x₀ = true) (n : ℕ) :
    IsSaturating (frameMatrix n x₀) P := by
  rw [isSaturating_def]
  refine ⟨avoids_frameMatrix hx₀ n, fun z hz ↦ ?_⟩
  have hz_box := frameMatrix_eq_false_iff.mp hz
  let φ : GridEmb l (fun _ : Fin d ↦ n) :=
    fun i ↦ sliceOrderEmb (x₀ i) (z i) (hz_box i).1 (hz_box i).2
  rw [contains_iff]
  refine ⟨φ, isCopy_iff.mpr fun y _ ↦ ?_⟩
  rcases eq_or_ne y x₀ with rfl | hy
  · have hφz : φ.applyPoint y = z := by
      funext i
      exact sliceOrderEmb_apply_self (y i) (z i) (hz_box i).1 (hz_box i).2
    rw [hφz, flipEntry_self]
  · have hex : ∃ i : Fin d, y i ≠ x₀ i := by
      by_contra h; push Not at h; exact hy (funext h)
    obtain ⟨i, hi⟩ := hex
    rw [flipEntry_eq_true_iff]
    refine Or.inr (frameMatrix_eq_true_iff.mpr ⟨i, ?_⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · exact Or.inl (by rw [GridEmb.applyPoint_apply,
        sliceOrderEmb_apply_lt (x₀ i) (z i) (hz_box i).1 (hz_box i).2 hlt]; exact hlt)
    · right
      rw [GridEmb.applyPoint_apply,
        sliceOrderEmb_apply_gt (x₀ i) (z i) (hz_box i).1 (hz_box i).2 hgt]
      have := (y i).isLt; have := (x₀ i).isLt; have := (hz_box i).2; omega

private lemma card_frameZeroInterval {l₀ n : ℕ} (x₀ : Fin l₀) (hln : l₀ ≤ n) :
    #(Finset.univ.filter fun t : Fin n ↦
        (x₀ : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) + (l₀ - (x₀ : ℕ)) ≤ n) =
      n + 1 - l₀ := by
  have hxlt : (x₀ : ℕ) < l₀ := x₀.isLt
  have hbij : #(Finset.univ.filter fun t : Fin n ↦
      (x₀ : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) + (l₀ - (x₀ : ℕ)) ≤ n) =
        #(Finset.Icc (x₀ : ℕ) (n - (l₀ - (x₀ : ℕ)))) := by
    refine Finset.card_bij (fun t _ ↦ (t : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rw [Finset.mem_Icc]; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      exact ⟨⟨k, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega, rfl⟩
  rw [hbij, Nat.card_Icc]; omega

/-- When `l i ≤ n` for every axis `i`, `frameMatrix n x₀` has exact weight
`n ^ d - ∏ i, (n + 1 - l i)`. -/
theorem weight_frameMatrix {n : ℕ} (x₀ : ∀ i : Fin d, Fin (l i)) (hln : ∀ i, l i ≤ n) :
    weight (frameMatrix n x₀) = n ^ d - ∏ i : Fin d, (n + 1 - l i) := by
  let B : Fin d → Finset (Fin n) := fun i ↦
    Finset.univ.filter fun t : Fin n ↦
      (x₀ i : ℕ) ≤ (t : ℕ) ∧ (t : ℕ) + (l i - (x₀ i : ℕ)) ≤ n
  have hzeros :
      (Finset.univ.filter fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = false) =
        Fintype.piFinset B := by
    ext x'
    simp [B, Fintype.mem_piFinset]
  have hpart :
      #(Finset.univ.filter fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = true) +
        #(Finset.univ.filter fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = false) =
          n ^ d := by
    have h :=
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = true)
    simpa [Bool.not_eq_true] using h
  have hcard_zeros :
      #(Finset.univ.filter fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = false) =
        ∏ i : Fin d, (n + 1 - l i) := by
    rw [hzeros, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun i _ ↦ card_frameZeroInterval (x₀ i) (hln i)
  rw [weight_def]
  omega

private lemma card_frameBoundaryCoord {l₀ n : ℕ} (x₀ : Fin l₀) :
    #(Finset.univ.filter fun t : Fin n ↦
        (t : ℕ) < (x₀ : ℕ) ∨ n < (t : ℕ) + (l₀ - (x₀ : ℕ))) ≤ l₀ - 1 := by
  have hxlt : (x₀ : ℕ) < l₀ := x₀.isLt
  let S₁ : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ (t : ℕ) < (x₀ : ℕ)
  let S₂ : Finset (Fin n) :=
    Finset.univ.filter fun t : Fin n ↦ n < (t : ℕ) + (l₀ - (x₀ : ℕ))
  have hsub : (Finset.univ.filter fun t : Fin n ↦
      (t : ℕ) < (x₀ : ℕ) ∨ n < (t : ℕ) + (l₀ - (x₀ : ℕ))) ⊆ S₁ ∪ S₂ := fun t ht ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₁, S₂] at ht ⊢
    exact ht
  have hS₁ : #S₁ ≤ (x₀ : ℕ) := card_filter_fin_lt_le fun _ h ↦ h
  have hS₂ : #S₂ ≤ l₀ - 1 - (x₀ : ℕ) := card_filter_fin_rev_le fun t h ↦ by
    have := t.isLt; omega
  calc
    #(Finset.univ.filter fun t : Fin n ↦
        (t : ℕ) < (x₀ : ℕ) ∨ n < (t : ℕ) + (l₀ - (x₀ : ℕ))) ≤ #S₁ + #S₂ :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
    _ ≤ (x₀ : ℕ) + (l₀ - 1 - (x₀ : ℕ)) := Nat.add_le_add hS₁ hS₂
    _ = l₀ - 1 := by omega

private lemma card_coordFilter_eq_mul_pow {n : ℕ} (i : Fin d) (p : Fin n → Prop)
    [DecidablePred p] :
    #(Finset.univ.filter fun x' : Fin d → Fin n ↦ p (x' i)) =
      #(Finset.univ.filter p) * n ^ (d - 1) := by
  classical
  let B : Fin d → Finset (Fin n) := fun j ↦
    if j = i then Finset.univ.filter p else Finset.univ
  have hset :
      (Finset.univ.filter fun x' : Fin d → Fin n ↦ p (x' i)) = Fintype.piFinset B := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, B]
    constructor
    · intro hx j
      split_ifs with hji
      · subst hji
        simpa using hx
      · exact Finset.mem_univ _
    · intro hx
      simpa using hx i
  rw [hset, Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∏ j ∈ Finset.univ.erase i, #(B j) = n ^ (d - 1) := by
    have hcongr :
        ∏ j ∈ Finset.univ.erase i, #(B j) = ∏ _j ∈ Finset.univ.erase i, n := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [B, hne]
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  rw [hrest]
  simp [B]

private lemma weight_frameMatrix_le_aux (n : ℕ) (x₀ : ∀ i : Fin d, Fin (l i)) :
    weight (frameMatrix n x₀) ≤ (∑ i : Fin d, (l i - 1)) * n ^ (d - 1) := by
  rw [weight_def]
  have hsub :
      (Finset.univ.filter fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = true) ⊆
        Finset.univ.biUnion fun i : Fin d ↦
          Finset.univ.filter fun x' : Fin d → Fin n ↦
            (x' i : ℕ) < (x₀ i : ℕ) ∨ n < (x' i : ℕ) + (l i - (x₀ i : ℕ)) := by
    intro x' hx'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, frameMatrix_eq_true_iff] at hx'
    obtain ⟨i, hi⟩ := hx'
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hi]⟩
  calc
    #(Finset.univ.filter fun x' : Fin d → Fin n ↦ frameMatrix n x₀ x' = true) ≤
        ∑ i : Fin d, #(Finset.univ.filter fun x' : Fin d → Fin n ↦
          (x' i : ℕ) < (x₀ i : ℕ) ∨ n < (x' i : ℕ) + (l i - (x₀ i : ℕ))) :=
      (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ i : Fin d, (l i - 1) * n ^ (d - 1) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [card_coordFilter_eq_mul_pow i
        (fun t : Fin n ↦ (t : ℕ) < (x₀ i : ℕ) ∨ n < (t : ℕ) + (l i - (x₀ i : ℕ)))]
      exact Nat.mul_le_mul_right _ (card_frameBoundaryCoord (x₀ i))
    _ = (∑ i : Fin d, (l i - 1)) * n ^ (d - 1) := by
      rw [Finset.sum_mul]

/-- Quantitative saturation upper bound: for every `d`-dimensional pattern `P` and every
`n : ℕ`, `satUnif n P ≤ (∑ i, (l i - 1)) * n ^ (d - 1)`. -/
theorem satUnif_le {P : ZeroOneMatrix l} (n : ℕ) :
    satUnif n P ≤ (∑ i : Fin d, (l i - 1)) * n ^ (d - 1) := by
  by_cases hP : IsNonzero P
  · obtain ⟨x₀, hx₀⟩ := isNonzero_iff.mp hP
    rw [satUnif_def]
    exact (sat_le_weight_of_isSaturating (isSaturating_frameMatrix hx₀ n)).trans
      (weight_frameMatrix_le_aux n x₀)
  · have hPzero : P = zeroMatrix l := by
      funext y
      simp only [zeroMatrix_apply]
      exact Bool.eq_false_iff.mpr fun hy ↦ hP ⟨y, hy⟩
    by_cases hln : ∀ i, l i ≤ n
    · rw [satUnif_def, hPzero, sat_zeroMatrix_eq_zero hln]
      exact Nat.zero_le _
    · push Not at hln
      obtain ⟨i₀, hi₀⟩ := hln
      have hd : 0 < d := Fin.pos i₀
      have hsat : satUnif n P ≤ n ^ d := by
        rw [satUnif_def]
        exact (sat_le_weight_of_isSaturating
          (isSaturating_onesMatrix_of_lt ⟨i₀, hi₀⟩)).trans_eq
            (by simp [weight_onesMatrix])
      have hstep : n ^ d ≤ (l i₀ - 1) * n ^ (d - 1) := by
        have hd1 : d = 1 + (d - 1) := by omega
        conv_lhs => rw [hd1, pow_add, pow_one]
        exact Nat.mul_le_mul_right _ (by omega)
      have hsum : l i₀ - 1 ≤ ∑ i : Fin d, (l i - 1) :=
        Finset.single_le_sum (f := fun i ↦ l i - 1) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ i₀)
      exact hsat.trans (hstep.trans (Nat.mul_le_mul_right _ hsum))

/-- Quantitative saturation upper bound: for every nonzero `d`-dimensional pattern `P` and every
`n : ℕ`, `satUnif n P ≤ (∑ i, (l i - 1)) * n ^ (d - 1)`. -/
theorem satUnif_le_of_isNonzero {P : ZeroOneMatrix l} (hP : IsNonzero P) (n : ℕ) :
    satUnif n P ≤ (∑ i : Fin d, (l i - 1)) * n ^ (d - 1) := by
  obtain ⟨x₀, hx₀⟩ := isNonzero_iff.mp hP
  rw [satUnif_def]
  exact (sat_le_weight_of_isSaturating (isSaturating_frameMatrix hx₀ n)).trans
    (weight_frameMatrix_le_aux n x₀)

/-- General saturation upper bound (Section 4, Lemma 3): for every `d`-dimensional 0-1 matrix `P`,
`sat(n; P, d) = O(n^{d - 1})` as `n → ∞`. -/
theorem satUnif_isBigO_pow {P : ZeroOneMatrix l} :
    (fun n : ℕ ↦ (satUnif n P : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) := by
  refine Asymptotics.IsBigO.of_bound (((∑ i : Fin d, (l i - 1) : ℕ) : ℝ)) ?_
  refine Filter.Eventually.of_forall fun n ↦ ?_
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast satUnif_le n

end FrameUpperBound

/-! ### Diagonal Concatenation `Θ(n^{d - 1})` Saturation Bound -/

section DiagConcatLowerBound

variable {d : ℕ} {l k : Fin d → ℕ}

private lemma exists_step_false {m : ℕ} {p : ℕ → Prop} (hm : 2 ≤ m) (h0 : p 0)
    (hlast : ¬ p (m - 1)) :
    ∃ t : ℕ, t + 1 < m ∧ p t ∧ ¬ p (t + 1) := by
  by_contra hno
  push Not at hno
  have hall : ∀ t : ℕ, t < m → p t := by
    intro t ht
    induction t with
    | zero => exact h0
    | succ t ih => exact hno t ht (ih (Nat.lt_of_succ_lt ht))
  exact hlast (hall (m - 1) (by omega))

private def spliceCoordEmb {l₀ k₀ n₀ : ℕ} (φ₁ φ₂ : Fin (l₀ + k₀) ↪o Fin n₀)
    (hsep : ∀ (y₁ y₂ : Fin (l₀ + k₀)), (y₁ : ℕ) < l₀ → l₀ ≤ (y₂ : ℕ) → φ₂ y₁ < φ₁ y₂) :
    Fin (l₀ + k₀) ↪o Fin n₀ :=
  OrderEmbedding.ofStrictMono
    (fun y ↦ if (y : ℕ) < l₀ then φ₂ y else φ₁ y)
    (by
      intro y₁ y₂ hy
      dsimp only
      split_ifs with h₁ h₂
      · exact φ₂.strictMono hy
      · exact hsep y₁ y₂ h₁ (Nat.not_lt.mp h₂)
      · have hy' : (y₁ : ℕ) < (y₂ : ℕ) := hy
        omega
      · exact φ₁.strictMono hy)

private lemma spliceCoordEmb_apply_left {l₀ k₀ n₀ : ℕ} (φ₁ φ₂ : Fin (l₀ + k₀) ↪o Fin n₀)
    (hsep : ∀ (y₁ y₂ : Fin (l₀ + k₀)), (y₁ : ℕ) < l₀ → l₀ ≤ (y₂ : ℕ) → φ₂ y₁ < φ₁ y₂)
    {y : Fin (l₀ + k₀)} (hy : (y : ℕ) < l₀) :
    spliceCoordEmb φ₁ φ₂ hsep y = φ₂ y := by
  change (if (y : ℕ) < l₀ then φ₂ y else φ₁ y) = φ₂ y
  simp [hy]

private lemma spliceCoordEmb_apply_right {l₀ k₀ n₀ : ℕ} (φ₁ φ₂ : Fin (l₀ + k₀) ↪o Fin n₀)
    (hsep : ∀ (y₁ y₂ : Fin (l₀ + k₀)), (y₁ : ℕ) < l₀ → l₀ ≤ (y₂ : ℕ) → φ₂ y₁ < φ₁ y₂)
    {y : Fin (l₀ + k₀)} (hy : l₀ ≤ (y : ℕ)) :
    spliceCoordEmb φ₁ φ₂ hsep y = φ₁ y := by
  have hnotlt : ¬ (y : ℕ) < l₀ := Nat.not_lt.mpr hy
  change (if (y : ℕ) < l₀ then φ₂ y else φ₁ y) = φ₁ y
  simp [hnotlt]

/-- Every `i`-row of a `d`-dimensional 0-1 matrix `M` saturating for `diagConcat A B` (with
`0 < d`, `IsNonzero A`, `IsNonzero B`, and `0 < n i`) contains at least one `1`-entry. -/
theorem exists_true_mem_iRow_of_isSaturating_diagConcat {n : Fin d → ℕ}
    {A : ZeroOneMatrix l} {B : ZeroOneMatrix k} {M : ZeroOneMatrix n}
    (hd : 0 < d) (hA : IsNonzero A) (hB : IsNonzero B)
    (hM : IsSaturating M (diagConcat A B)) (i : Fin d) (hni : 0 < n i)
    (x₀ : ∀ j : Fin d, Fin (n j)) :
    ∃ x ∈ CrossSection.iRow i x₀, M x = true := by
  obtain ⟨yA₀, _⟩ := isNonzero_iff.mp hA
  obtain ⟨yB₀, _⟩ := isNonzero_iff.mp hB
  have hli_pos : 0 < l i := (yA₀ i).pos
  have hki_pos : 0 < k i := (yB₀ i).pos
  by_cases hsmall : ∃ j : Fin d, n j < l j + k j
  · have hones : M = onesMatrix n := (isSaturating_iff_eq_onesMatrix_of_lt hsmall).mp hM
    refine ⟨Function.update x₀ i ⟨0, hni⟩, ?_, by simp [hones]⟩
    rw [CrossSection.mem_iRow]
    intro j hj
    exact Function.update_of_ne hj _ _
  · push Not at hsmall
    have hni_two : 2 ≤ n i := by have := hsmall i; omega
    by_contra hno; push Not at hno
    have hrow_false : ∀ t : Fin (n i), M (Function.update x₀ i t) = false := fun t ↦ by
      have hmem : Function.update x₀ i t ∈ CrossSection.iRow i x₀ :=
        CrossSection.mem_iRow.mpr fun j hj ↦ Function.update_of_ne hj _ _
      cases hMt : M (Function.update x₀ i t)
      · rfl
      · exact absurd hMt (hno _ hmem)
    let p : ℕ → Prop := fun t ↦
      ∃ ht : t < n i, ∃ o : ∀ j : Fin d, Fin (l j + k j),
        (∀ j, (o j : ℕ) < l j) ∧
          PotentiallyMatches M (diagConcat A B) (Function.update x₀ i ⟨t, ht⟩) o
    have hp0 : p 0 := by
      obtain ⟨o, hpm⟩ := hM.exists_potentiallyMatches (hrow_false ⟨0, hni⟩)
      obtain ⟨-, hoP, φ, hφo, -⟩ := potentiallyMatches_iff.mp hpm
      have ho_val : (o i : ℕ) = 0 := by
        have hle := φ.val_le_applyPoint o i
        have happly : (φ.applyPoint o i : ℕ) = 0 := by rw [hφo]; simp
        omega
      rcases (diagConcat_eq_true_iff hd).mp hoP with ⟨y, hxy, -⟩ | ⟨y, hxy, -⟩
      · exact ⟨hni, o, fun j ↦ by rw [hxy j]; exact (y j).isLt, hpm⟩
      · exfalso; have := hxy i; omega
    have hplast : ¬ p (n i - 1) := by
      rintro ⟨ht, o, ho_lt, hpm⟩
      obtain ⟨-, -, φ, hφo, -⟩ := potentiallyMatches_iff.mp hpm
      have hhi := φ.applyPoint_add_sub_le o i
      have happly : (φ.applyPoint o i : ℕ) = n i - 1 := by rw [hφo]; simp
      have := ho_lt i; omega
    obtain ⟨t, ht1, ⟨ht, o₁, ho₁_lt, hpm₁⟩, hnot_next⟩ := exists_step_false hni_two hp0 hplast
    let z₁ : ∀ j : Fin d, Fin (n j) := Function.update x₀ i ⟨t, ht⟩
    let z₂ : ∀ j : Fin d, Fin (n j) := Function.update x₀ i ⟨t + 1, ht1⟩
    obtain ⟨o₂, hpm₂⟩ := hM.exists_potentiallyMatches (hrow_false ⟨t + 1, ht1⟩)
    obtain ⟨-, ho₂P, φ₂, hφ₂o, hφ₂rest⟩ := potentiallyMatches_iff.mp hpm₂
    have ho₂_ge : ∀ j : Fin d, l j ≤ (o₂ j : ℕ) := by
      rcases (diagConcat_eq_true_iff hd).mp ho₂P with ⟨y, hxy, -⟩ | ⟨y, hxy, -⟩
      · exact False.elim (hnot_next ⟨ht1, o₂, fun j ↦ by rw [hxy j]; exact (y j).isLt, hpm₂⟩)
      · exact fun j ↦ by rw [hxy j]; exact Nat.le_add_right _ _
    obtain ⟨-, -, φ₁, hφ₁o, hφ₁rest⟩ := potentiallyMatches_iff.mp hpm₁
    have hsep : ∀ (j : Fin d) (y₁ y₂ : Fin (l j + k j)),
        (y₁ : ℕ) < l j → l j ≤ (y₂ : ℕ) → φ₂ j y₁ < φ₁ j y₂ := by
      intro j y₁ y₂ hy₁ hy₂
      have hlt₂ : φ₂ j y₁ < z₂ j :=
        ((φ₂ j).strictMono (Nat.lt_of_lt_of_le hy₁ (ho₂_ge j))).trans_eq (congrFun hφ₂o j)
      have hlt₁ : z₁ j < φ₁ j y₂ :=
        (congrFun hφ₁o j).symm.trans_lt ((φ₁ j).strictMono (Nat.lt_of_lt_of_le (ho₁_lt j) hy₂))
      by_cases hji : j = i
      · subst hji
        have hz₂_val : (z₂ j : ℕ) = t + 1 := by simp [z₂]
        have hz₁_val : (z₁ j : ℕ) = t := by simp [z₁]
        rw [Fin.lt_def] at hlt₂ hlt₁ ⊢; omega
      · exact (hlt₂.trans_eq (by simp [z₁, z₂, hji])).trans hlt₁
    let Φ : GridEmb (fun j ↦ l j + k j) n := fun j ↦ spliceCoordEmb (φ₁ j) (φ₂ j) (hsep j)
    have hcopy : IsCopy M (diagConcat A B) Φ := by
      rw [isCopy_iff]
      intro y hyP
      rcases (diagConcat_eq_true_iff hd).mp hyP with ⟨yA, hxy, -⟩ | ⟨yB, hxy, -⟩
      · have hy_lt : ∀ j, (y j : ℕ) < l j := fun j ↦ by rw [hxy j]; exact (yA j).isLt
        have hΦeq : Φ.applyPoint y = φ₂.applyPoint y :=
          funext fun j ↦ spliceCoordEmb_apply_left (φ₁ j) (φ₂ j) (hsep j) (hy_lt j)
        have hy_ne : y ≠ o₂ := fun heq ↦ by
          have := hy_lt i; have := ho₂_ge i; rw [heq] at *; omega
        rw [hΦeq]; exact hφ₂rest y hyP hy_ne
      · have hy_ge : ∀ j, l j ≤ (y j : ℕ) := fun j ↦ by rw [hxy j]; exact Nat.le_add_right _ _
        have hΦeq : Φ.applyPoint y = φ₁.applyPoint y :=
          funext fun j ↦ spliceCoordEmb_apply_right (φ₁ j) (φ₂ j) (hsep j) (hy_ge j)
        have hy_ne : y ≠ o₁ := fun heq ↦ by
          have := ho₁_lt i; have := hy_ge i; rw [heq] at *; omega
        rw [hΦeq]; exact hφ₁rest y hyP hy_ne
    exact avoids_iff.mp hM.1 (contains_iff.mpr ⟨Φ, hcopy⟩)

/-- Quantitative saturation lower bound along axis `i`: for `0 < d`, nonzero `A` and `B`, and
`0 < n i`, `∏ j ∈ {i}ᶜ, n j ≤ sat n (diagConcat A B)`. -/
theorem prod_compl_le_sat_diagConcat {n : Fin d → ℕ} {A : ZeroOneMatrix l} {B : ZeroOneMatrix k}
    (hd : 0 < d) (hA : IsNonzero A) (hB : IsNonzero B) (i : Fin d) (hni : 0 < n i) :
    ∏ j ∈ ({i}ᶜ : Finset (Fin d)), n j ≤ sat n (diagConcat A B) := by
  have hP : IsNonzero (diagConcat A B) := isNonzero_diagConcat_left hA
  refine le_sat_of_forall_isSaturating ⟨zeroMatrix n, avoids_zeroMatrix_of_isNonzero hP⟩ ?_
  intro M hM
  let C : Finset (Fin d) := {i}ᶜ
  let basePt : (∀ j : C, Fin (n j.1)) → ∀ j : Fin d, Fin (n j) := fun g j ↦
    if hji : j = i then ⟨0, hji ▸ hni⟩
    else g ⟨j, Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hji)⟩
  let chooseOne : (∀ j : C, Fin (n j.1)) → ∀ j : Fin d, Fin (n j) := fun g ↦
    Classical.choose
      (exists_true_mem_iRow_of_isSaturating_diagConcat hd hA hB hM i hni (basePt g))
  have hspec : ∀ g : ∀ j : C, Fin (n j.1),
      chooseOne g ∈ CrossSection.iRow i (basePt g) ∧ M (chooseOne g) = true := fun g ↦
    Classical.choose_spec
      (exists_true_mem_iRow_of_isSaturating_diagConcat hd hA hB hM i hni (basePt g))
  have hinj : Function.Injective chooseOne := by
    intro g₁ g₂ heq
    funext ⟨j, hj⟩
    have hne : j ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)
    have h₁ := (CrossSection.mem_iRow.mp (hspec g₁).1) j hne
    have h₂ := (CrossSection.mem_iRow.mp (hspec g₂).1) j hne
    simp only [basePt, hne, ↓reduceDIte] at h₁ h₂
    exact h₁.symm.trans ((congrFun heq j).trans h₂)
  rw [weight_def]
  calc
    ∏ j ∈ C, n j = Fintype.card (∀ j : C, Fin (n j.1)) := by
      rw [← Finset.prod_coe_sort C n]
      simp
    _ = #(Finset.univ.image chooseOne) := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ #(Finset.univ.filter fun x ↦ M x = true) := by
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hspec g).2

/-- Quantitative uniform-grid saturation lower bound for diagonal concatenations: for `0 < d`,
nonzero `A` and `B`, and `0 < n`, `n ^ (d - 1) ≤ satUnif n (diagConcat A B)`. -/
theorem pow_sub_one_le_satUnif_diagConcat {A : ZeroOneMatrix l} {B : ZeroOneMatrix k}
    (hd : 0 < d) (hA : IsNonzero A) (hB : IsNonzero B) {n : ℕ} (hn : 0 < n) :
    n ^ (d - 1) ≤ satUnif n (diagConcat A B) := by
  rw [satUnif_def]
  let i₀ : Fin d := ⟨0, hd⟩
  have hcard : #(({i₀}ᶜ : Finset (Fin d))) = d - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  calc
    n ^ (d - 1) = ∏ _j ∈ ({i₀}ᶜ : Finset (Fin d)), n := by
      rw [Finset.prod_const, hcard]
    _ ≤ sat (fun _ : Fin d ↦ n) (diagConcat A B) :=
      prod_compl_le_sat_diagConcat hd hA hB i₀ hn

/-- Tight saturation order for diagonal concatenations: if `P = diagConcat A B` for nonzero
`d`-dimensional 0-1 matrices `A` and `B` (`0 < d`), then `sat(n; P, d) = Θ(n^{d - 1})`. -/
theorem satUnif_diagConcat_isTheta_pow {A : ZeroOneMatrix l} {B : ZeroOneMatrix k}
    (hd : 0 < d) (hA : IsNonzero A) (hB : IsNonzero B) :
    (fun n : ℕ ↦ (satUnif n (diagConcat A B) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (d - 1)) := by
  refine ⟨satUnif_isBigO_pow, ?_⟩
  refine Asymptotics.IsBigO.of_bound 1 ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast pow_sub_one_le_satUnif_diagConcat hd hA hB (Nat.pos_of_ne_zero (by omega))

end DiagConcatLowerBound

end ZeroOneMatrix

end

end Papers.arxiv_2208_12682
