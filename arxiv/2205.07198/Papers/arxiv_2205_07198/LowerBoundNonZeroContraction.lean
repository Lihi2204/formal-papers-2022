module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katsuaki Morisawa, Takiko Sasaki, Hiroyuki
   Takamura, "The combined effect in one space dimension beyond the general theory for nonlinear
   wave equations", arXiv:2205.07198, https://arxiv.org/abs/2205.07198, DOI:
   https://doi.org/10.3934/cpaa.2023040. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_07198.LowerBoundNonZeroNorms

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric Contraction Bounds for Non-Zero Velocity Mass Picard Iterates

Proves the geometric contraction estimates for consecutive differences of the global Picard
iterates `(uSeq, wSeq, uxSeq, wxSeq)` in Section 3 of `arXiv:2205.07198v3`, under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_07198.nonZero_diff_uw_ux`: geometric `(1/2)^j` decay for consecutive
  differences of `uSeq`, `wSeq`, and `uxSeq`.
- `Papers.arxiv_2205_07198.nonZero_diff_wx`: geometric `s^j` (`0 ≤ s < 1`) decay for
  consecutive differences of `wxSeq`.

## Source correspondence

- Section 3 (`Proof of Theorem \ref{thm:lower-bound_non-zero}`, lines 831–950) in
  `MST_arXiv3.tex` (`arXiv:2205.07198v3`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open Set

public section

/-! ### Geometric Contraction Estimates for Consecutive Picard Differences -/

/-- Geometric contraction `(1/2)^j` bounds for consecutive differences of `uSeq`, `wSeq`, and
`uxSeq`. -/
theorem nonZero_diff_uw_ux {A B p q R T ε C M : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε)
    (hC : 0 < C) (hM : 1 ≤ M) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hsupp : HasInitialSupport f g R)
    (hC_ap1 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap2 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelOp (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hC_ap3 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap4 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hC_ap5 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap6 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normOne T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hbd_p : 8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1)
    (hbd_q : 8 * q * B * C * (3 : ℝ) ^ (q - 1) * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2 ≤ 1)
    (h_norms : ∀ j, normOne T (uSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normOne T (uxSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wxSeq A B p q f g ε j) ≤ 3 * M * ε) :
    ∃ D₁ ≥ 0, ∃ D₂ ≥ 0, ∀ j,
      normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) ≤
        D₁ * (1 / 2 : ℝ) ^ j ∧
      normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) ≤
        D₁ * (1 / 2 : ℝ) ^ j ∧
      normOne T (fun z ↦ uxSeq A B p q f g ε (j + 1) z - uxSeq A B p q f g ε j z) ≤
        D₂ * (1 / 2 : ℝ) ^ j := by
  have hRpos : 0 < R := by linarith
  have hp_coef : 2 * p * A * C * (3 * M * ε) ^ (p - 1) * (T + R) ≤ 1 / 4 := by
    have heq : 2 * p * A * C * (3 * M * ε) ^ (p - 1) * (T + R) =
        (1 / 4 : ℝ) *
          (8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) * ε ^ (p - 1) * (T + R)) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]
      ring
    rw [heq]; linarith
  have hq_coef : 2 * q * B * C * (3 * M * ε) ^ (q - 1) * (T + R) ^ 2 ≤ 1 / 4 := by
    have heq : 2 * q * B * C * (3 * M * ε) ^ (q - 1) * (T + R) ^ 2 =
        (1 / 4 : ℝ) *
          (8 * q * B * C * (3 : ℝ) ^ (q - 1) * M ^ (q - 1) * ε ^ (q - 1) * (T + R) ^ 2) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]
      ring
    rw [heq]; linarith
  have hstep : ∀ j,
      let du := normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)
      let dw := normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)
      normOne T (fun z ↦ uSeq A B p q f g ε (j + 2) z - uSeq A B p q f g ε (j + 1) z) ≤
        (1 / 4 : ℝ) * (du + dw) ∧
      normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 2) z - wSeq A B p q f g ε (j + 1) z) ≤
        (1 / 4 : ℝ) * (du + dw) ∧
      normOne T (fun z ↦ uxSeq A B p q f g ε (j + 2) z - uxSeq A B p q f g ε (j + 1) z) ≤
        (1 / 4 : ℝ) * (du + dw) := by
    intro j
    obtain ⟨hu1_c, hw1_c, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg (j + 1)
    obtain ⟨hu0_c, hw0_c, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg j
    obtain ⟨hu1_s, hw1_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T)
      (ε := ε) hp hq (by linarith) hsupp (j + 1)
    obtain ⟨hu0_s, hw0_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T)
      (ε := ε) hp hq (by linarith) hsupp j
    let s1 : ℝ × ℝ → ℝ := fun z ↦
      A * |wSeq A B p q f g ε (j + 1) z| ^ p + B * |uSeq A B p q f g ε (j + 1) z| ^ q
    let s0 : ℝ × ℝ → ℝ := fun z ↦
      A * |wSeq A B p q f g ε j z| ^ p + B * |uSeq A B p q f g ε j z| ^ q
    let srcD : ℝ × ℝ → ℝ := fun z ↦ s1 z - s0 z
    have hs1_c : Continuous s1 := (continuous_const.mul (hw1_c.abs.rpow_const fun _ ↦
      Or.inr (by linarith))).add (continuous_const.mul (hu1_c.abs.rpow_const fun _ ↦
      Or.inr (by linarith)))
    have hs0_c : Continuous s0 := (continuous_const.mul (hw0_c.abs.rpow_const fun _ ↦
      Or.inr (by linarith))).add (continuous_const.mul (hu0_c.abs.rpow_const fun _ ↦
      Or.inr (by linarith)))
    have hsrcD_c : Continuous srcD := hs1_c.sub hs0_c
    have hdw_c : Continuous (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) :=
      hw1_c.sub hw0_c
    have hdu_c : Continuous (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) :=
      hu1_c.sub hu0_c
    have hdw_s := inLightConeOn_sub hw1_s hw0_s
    have hdu_s := inLightConeOn_sub hu1_s hu0_s
    let hw1_d : ℝ × ℝ → ℝ := fun z ↦
      |wSeq A B p q f g ε (j + 1) z| ^ (p - 1) *
        |wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z|
    let hw0_d : ℝ × ℝ → ℝ := fun z ↦
      |wSeq A B p q f g ε j z| ^ (p - 1) *
        |wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z|
    let hu1_d : ℝ × ℝ → ℝ := fun z ↦
      |uSeq A B p q f g ε (j + 1) z| ^ (q - 1) *
        |uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z|
    let hu0_d : ℝ × ℝ → ℝ := fun z ↦
      |uSeq A B p q f g ε j z| ^ (q - 1) *
        |uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z|
    let hw_sum : ℝ × ℝ → ℝ := fun z ↦ hw1_d z + hw0_d z
    let hu_sum : ℝ × ℝ → ℝ := fun z ↦ hu1_d z + hu0_d z
    have hw1_dc : Continuous hw1_d :=
      (hw1_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdw_c.abs
    have hw0_dc : Continuous hw0_d :=
      (hw0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdw_c.abs
    have hu1_dc : Continuous hu1_d :=
      (hu1_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdu_c.abs
    have hu0_dc : Continuous hu0_d :=
      (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdu_c.abs
    have hws_c : Continuous hw_sum := hw1_dc.add hw0_dc
    have hus_c : Continuous hu_sum := hu1_dc.add hu0_dc
    have hw1_ds : InLightConeOn R T hw1_d :=
      inLightConeOn_mul_rpow (v := fun z ↦ wSeq A B p q f g ε (j + 1) z -
        wSeq A B p q f g ε j z) (by linarith : 0 < p - 1) hw1_s
    have hw0_ds : InLightConeOn R T hw0_d :=
      inLightConeOn_mul_rpow (v := fun z ↦ wSeq A B p q f g ε (j + 1) z -
        wSeq A B p q f g ε j z) (by linarith : 0 < p - 1) hw0_s
    have hu1_ds : InLightConeOn R T hu1_d :=
      inLightConeOn_mul_rpow (v := fun z ↦ uSeq A B p q f g ε (j + 1) z -
        uSeq A B p q f g ε j z) (by linarith : 0 < q - 1) hu1_s
    have hu0_ds : InLightConeOn R T hu0_d :=
      inLightConeOn_mul_rpow (v := fun z ↦ uSeq A B p q f g ε (j + 1) z -
        uSeq A B p q f g ε j z) (by linarith : 0 < q - 1) hu0_s
    have hws_s : InLightConeOn R T hw_sum := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [hw_sum]
      rw [inLightConeOn_iff.mp hw1_ds x t ht hgt, inLightConeOn_iff.mp hw0_ds x t ht hgt,
        add_zero]
    have hus_s : InLightConeOn R T hu_sum := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [hu_sum]
      rw [inLightConeOn_iff.mp hu1_ds x t ht hgt, inLightConeOn_iff.mp hu0_ds x t ht hgt,
        add_zero]
    have hsrcD_s : InLightConeOn R T srcD := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [srcD, s1, s0]
      rw [inLightConeOn_iff.mp hw1_s x t ht hgt, inLightConeOn_iff.mp hu1_s x t ht hgt,
        inLightConeOn_iff.mp hw0_s x t ht hgt, inLightConeOn_iff.mp hu0_s x t ht hgt]
      simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : q ≠ 0)]
    have hsrcD_le : ∀ z, |srcD z| ≤ (A * p) * hw_sum z + (B * q) * hu_sum z := fun z ↦ by
      have h1 := abs_rpow_sub_abs_rpow_le hp (wSeq A B p q f g ε (j + 1) z)
        (wSeq A B p q f g ε j z)
      have h2 := abs_rpow_sub_abs_rpow_le hq (uSeq A B p q f g ε (j + 1) z)
        (uSeq A B p q f g ε j z)
      have hsplit : srcD z = A * (|wSeq A B p q f g ε (j + 1) z| ^ p -
          |wSeq A B p q f g ε j z| ^ p) +
          B * (|uSeq A B p q f g ε (j + 1) z| ^ q - |uSeq A B p q f g ε j z| ^ q) := by
        dsimp only [srcD, s1, s0]; ring
      rw [hsplit]
      calc |A * (|wSeq A B p q f g ε (j + 1) z| ^ p - |wSeq A B p q f g ε j z| ^ p) +
            B * (|uSeq A B p q f g ε (j + 1) z| ^ q - |uSeq A B p q f g ε j z| ^ q)|
          ≤ |A * (|wSeq A B p q f g ε (j + 1) z| ^ p - |wSeq A B p q f g ε j z| ^ p)| +
            |B * (|uSeq A B p q f g ε (j + 1) z| ^ q - |uSeq A B p q f g ε j z| ^ q)| :=
            abs_add_le _ _
        _ = A * |(|wSeq A B p q f g ε (j + 1) z| ^ p - |wSeq A B p q f g ε j z| ^ p)| +
            B * |(|uSeq A B p q f g ε (j + 1) z| ^ q - |uSeq A B p q f g ε j z| ^ q)| := by
            rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hB]
        _ ≤ A * (p * (|wSeq A B p q f g ε (j + 1) z| ^ (p - 1) +
                |wSeq A B p q f g ε j z| ^ (p - 1)) *
              |wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z|) +
            B * (q * (|uSeq A B p q f g ε (j + 1) z| ^ (q - 1) +
                |uSeq A B p q f g ε j z| ^ (q - 1)) *
              |uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z|) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (le_of_lt hA))
              (mul_le_mul_of_nonneg_left h2 (le_of_lt hB))
        _ = (A * p) * hw_sum z + (B * q) * hu_sum z := by
            dsimp only [hw_sum, hw1_d, hw0_d, hu_sum, hu1_d, hu0_d]; ring
    have hws_abs : (fun z ↦ |hw_sum z|) = hw_sum := by
      ext z; exact abs_of_nonneg (add_nonneg
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
    have hus_abs : (fun z ↦ |hu_sum z|) = hu_sum := by
      ext z; exact abs_of_nonneg (add_nonneg
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
    have hws_n2 : normTwoPow R T p hw_sum ≤
        2 * (3 * M * ε) ^ (p - 1) *
          normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) := by
      have hadd := normTwoPow_add_nonneg_le (p := p) hRpos (le_of_lt hT) hw1_dc.continuousOn hw1_ds
        hw0_dc.continuousOn hw0_ds
      have hm1 := normTwoPow_mul_le hRpos (le_of_lt hT) hp hw1_c.continuousOn hw1_s
        hdw_c.continuousOn hdw_s
      have hm0 := normTwoPow_mul_le hRpos (le_of_lt hT) hp hw0_c.continuousOn hw0_s
        hdw_c.continuousOn hdw_s
      have hpw1 : normTwo R T (wSeq A B p q f g ε (j + 1)) ^ (p - 1) ≤ (3 * M * ε) ^ (p - 1) :=
        Real.rpow_le_rpow (normTwo_nonneg (by linarith) (le_of_lt hT) hw1_c.continuousOn hw1_s)
          (h_norms (j + 1)).2.1 (by linarith)
      have hpw0 : normTwo R T (wSeq A B p q f g ε j) ^ (p - 1) ≤ (3 * M * ε) ^ (p - 1) :=
        Real.rpow_le_rpow (normTwo_nonneg (by linarith) (le_of_lt hT) hw0_c.continuousOn hw0_s)
          (h_norms j).2.1 (by linarith)
      have hdw_nn := normTwo_nonneg (by linarith) (le_of_lt hT) hdw_c.continuousOn hdw_s
      have h_le1 : normTwoPow R T p hw1_d ≤ (3 * M * ε) ^ (p - 1) *
          normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) :=
        le_trans hm1 (mul_le_mul_of_nonneg_right hpw1 hdw_nn)
      have h_le0 : normTwoPow R T p hw0_d ≤ (3 * M * ε) ^ (p - 1) *
          normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) :=
        le_trans hm0 (mul_le_mul_of_nonneg_right hpw0 hdw_nn)
      calc normTwoPow R T p hw_sum
          ≤ normTwoPow R T p hw1_d + normTwoPow R T p hw0_d := hadd
        _ ≤ _ := by linarith
    have hus_n1 : normOne T hu_sum ≤
        2 * (3 * M * ε) ^ (q - 1) *
          normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) := by
      have hadd := normOne_add_le hu1_dc.continuousOn hu1_ds hu0_dc.continuousOn hu0_ds
      have hm1 := normOne_mul_le (by linarith : 0 ≤ q - 1) hu1_c.continuousOn hu1_s
        hdu_c.continuousOn hdu_s
      have hm0 := normOne_mul_le (by linarith : 0 ≤ q - 1) hu0_c.continuousOn hu0_s
        hdu_c.continuousOn hdu_s
      have hpu1 : normOne T (uSeq A B p q f g ε (j + 1)) ^ (q - 1) ≤ (3 * M * ε) ^ (q - 1) :=
        Real.rpow_le_rpow (normOne_nonneg T _) (h_norms (j + 1)).1 (by linarith)
      have hpu0 : normOne T (uSeq A B p q f g ε j) ^ (q - 1) ≤ (3 * M * ε) ^ (q - 1) :=
        Real.rpow_le_rpow (normOne_nonneg T _) (h_norms j).1 (by linarith)
      have hdu_nn := normOne_nonneg T
        (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)
      have h_le1 : normOne T hu1_d ≤ (3 * M * ε) ^ (q - 1) *
          normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) :=
        le_trans hm1 (mul_le_mul_of_nonneg_right hpu1 hdu_nn)
      have h_le0 : normOne T hu0_d ≤ (3 * M * ε) ^ (q - 1) *
          normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) :=
        le_trans hm0 (mul_le_mul_of_nonneg_right hpu0 hdu_nn)
      calc normOne T hu_sum
          ≤ normOne T hu1_d + normOne T hu0_d := hadd
        _ ≤ _ := by linarith
    have hws_nn : ∀ z, 0 ≤ hw_sum z := fun z ↦ add_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
    have hus_nn : ∀ z, 0 ≤ hu_sum z := fun z ↦ add_nonneg
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _))
    have hdu_eq : (fun z ↦ uSeq A B p q f g ε (j + 2) z - uSeq A B p q f g ε (j + 1) z) =
        fun r ↦ duhamelOp srcD r.1 r.2 := by
      ext r; rw [uSeq_succ, uSeq_succ, duhamelOp_sub hs1_c hs0_c]; ring
    have hdw_eq : (fun z ↦ wSeq A B p q f g ε (j + 2) z - wSeq A B p q f g ε (j + 1) z) =
        fun r ↦ duhamelDt srcD r.1 r.2 := by
      ext r; rw [wSeq_succ, wSeq_succ, duhamelDt_sub hs1_c hs0_c]; ring
    have hdux_eq : (fun z ↦ uxSeq A B p q f g ε (j + 2) z - uxSeq A B p q f g ε (j + 1) z) =
        fun r ↦ duhamelDx srcD r.1 r.2 := by
      ext r; rw [uxSeq_succ, uxSeq_succ, duhamelDx_sub hs1_c hs0_c]; ring
    have hdw_nn := normTwo_nonneg (by linarith) (le_of_lt hT) hdw_c.continuousOn hdw_s
    have hdu_nn := normOne_nonneg T
      (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)
    have h_u : normOne T (fun z ↦ uSeq A B p q f g ε (j + 2) z -
        uSeq A B p q f g ε (j + 1) z) ≤ (1 / 4 : ℝ) *
        (normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) +
          normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) := by
      rw [hdu_eq]
      have hdu := normOne_duhamelOp_le_add (by positivity) (by positivity) hsrcD_c hws_c hus_c
        hws_s hus_s hws_nn hus_nn hsrcD_le
      have h1 := hC_ap1 hws_c.continuousOn hws_s
      have h2 := hC_ap2 hus_c.continuousOn hus_s
      rw [hws_abs] at h1 hdu; rw [hus_abs] at h2 hdu
      have ha1 : (A * p) * normOne T (fun r ↦ duhamelOp hw_sum r.1 r.2) ≤
          (1 / 4 : ℝ) * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
            wSeq A B p q f g ε j z) := by
        calc (A * p) * normOne T (fun r ↦ duhamelOp hw_sum r.1 r.2)
            ≤ (A * p) * (C * normTwoPow R T p hw_sum * (T + R)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ (A * p) * (C * (2 * (3 * M * ε) ^ (p - 1) *
                normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) *
                (T + R)) := by gcongr
          _ = (2 * p * A * C * (3 * M * ε) ^ (p - 1) * (T + R)) *
                normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) := by
              ring
          _ ≤ (1 / 4 : ℝ) * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
                wSeq A B p q f g ε j z) := mul_le_mul_of_nonneg_right hp_coef hdw_nn
      have hb1 : (B * q) * normOne T (fun r ↦ duhamelOp hu_sum r.1 r.2) ≤
          (1 / 4 : ℝ) * normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
            uSeq A B p q f g ε j z) := by
        calc (B * q) * normOne T (fun r ↦ duhamelOp hu_sum r.1 r.2)
            ≤ (B * q) * (C * normOne T hu_sum * (T + R) ^ 2) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ (B * q) * (C * (2 * (3 * M * ε) ^ (q - 1) *
                normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)) *
                (T + R) ^ 2) := by gcongr
          _ = (2 * q * B * C * (3 * M * ε) ^ (q - 1) * (T + R) ^ 2) *
                normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) := by
              ring
          _ ≤ (1 / 4 : ℝ) * normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
                uSeq A B p q f g ε j z) := mul_le_mul_of_nonneg_right hq_coef hdu_nn
      linarith
    have h_w : normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 2) z -
        wSeq A B p q f g ε (j + 1) z) ≤ (1 / 4 : ℝ) *
        (normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) +
          normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) := by
      rw [hdw_eq]
      have hdu := normTwo_duhamelDt_le_add (by linarith) (le_of_lt hT) (by positivity)
        (by positivity) hsrcD_c hws_c hus_c hsrcD_s hws_s hus_s hws_nn hus_nn hsrcD_le
      have h3 := hC_ap3 hws_c.continuousOn hws_s
      have h4 := hC_ap4 hus_c.continuousOn hus_s
      rw [hws_abs] at h3 hdu; rw [hus_abs] at h4 hdu
      have ha1 : (A * p) * normTwo R T (fun r ↦ duhamelDt hw_sum r.1 r.2) ≤
          (1 / 4 : ℝ) * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
            wSeq A B p q f g ε j z) := by
        calc (A * p) * normTwo R T (fun r ↦ duhamelDt hw_sum r.1 r.2)
            ≤ (A * p) * (C * normTwoPow R T p hw_sum * (T + R)) :=
              mul_le_mul_of_nonneg_left h3 (by positivity)
          _ ≤ (A * p) * (C * (2 * (3 * M * ε) ^ (p - 1) *
                normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) *
                (T + R)) := by gcongr
          _ = (2 * p * A * C * (3 * M * ε) ^ (p - 1) * (T + R)) *
                normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) := by
              ring
          _ ≤ (1 / 4 : ℝ) * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
                wSeq A B p q f g ε j z) := mul_le_mul_of_nonneg_right hp_coef hdw_nn
      have hb1 : (B * q) * normTwo R T (fun r ↦ duhamelDt hu_sum r.1 r.2) ≤
          (1 / 4 : ℝ) * normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
            uSeq A B p q f g ε j z) := by
        calc (B * q) * normTwo R T (fun r ↦ duhamelDt hu_sum r.1 r.2)
            ≤ (B * q) * (C * normOne T hu_sum * (T + R) ^ 2) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ ≤ (B * q) * (C * (2 * (3 * M * ε) ^ (q - 1) *
                normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)) *
                (T + R) ^ 2) := by gcongr
          _ = (2 * q * B * C * (3 * M * ε) ^ (q - 1) * (T + R) ^ 2) *
                normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) := by
              ring
          _ ≤ (1 / 4 : ℝ) * normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
                uSeq A B p q f g ε j z) := mul_le_mul_of_nonneg_right hq_coef hdu_nn
      linarith
    have h_ux : normOne T (fun z ↦ uxSeq A B p q f g ε (j + 2) z -
        uxSeq A B p q f g ε (j + 1) z) ≤ (1 / 4 : ℝ) *
        (normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) +
          normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) := by
      rw [hdux_eq]
      have hdu := normOne_duhamelDx_le_add (by positivity) (by positivity) hsrcD_c hws_c hus_c
        hws_s hus_s hws_nn hus_nn hsrcD_le
      have h5 := hC_ap5 hws_c.continuousOn hws_s
      have h6 := hC_ap6 hus_c.continuousOn hus_s
      rw [hws_abs] at h5 hdu; rw [hus_abs] at h6 hdu
      have ha1 : (A * p) * normOne T (fun r ↦ duhamelDt hw_sum r.1 r.2) ≤
          (1 / 4 : ℝ) * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
            wSeq A B p q f g ε j z) := by
        calc (A * p) * normOne T (fun r ↦ duhamelDt hw_sum r.1 r.2)
            ≤ (A * p) * (C * normTwoPow R T p hw_sum * (T + R)) :=
              mul_le_mul_of_nonneg_left h5 (by positivity)
          _ ≤ (A * p) * (C * (2 * (3 * M * ε) ^ (p - 1) *
                normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) *
                (T + R)) := by gcongr
          _ = (2 * p * A * C * (3 * M * ε) ^ (p - 1) * (T + R)) *
                normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) := by
              ring
          _ ≤ (1 / 4 : ℝ) * normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z -
                wSeq A B p q f g ε j z) := mul_le_mul_of_nonneg_right hp_coef hdw_nn
      have hb1 : (B * q) * normOne T (fun r ↦ duhamelDt hu_sum r.1 r.2) ≤
          (1 / 4 : ℝ) * normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
            uSeq A B p q f g ε j z) := by
        calc (B * q) * normOne T (fun r ↦ duhamelDt hu_sum r.1 r.2)
            ≤ (B * q) * (C * normOne T hu_sum * (T + R) ^ 2) :=
              mul_le_mul_of_nonneg_left h6 (by positivity)
          _ ≤ (B * q) * (C * (2 * (3 * M * ε) ^ (q - 1) *
                normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)) *
                (T + R) ^ 2) := by gcongr
          _ = (2 * q * B * C * (3 * M * ε) ^ (q - 1) * (T + R) ^ 2) *
                normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) := by
              ring
          _ ≤ (1 / 4 : ℝ) * normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
                uSeq A B p q f g ε j z) := mul_le_mul_of_nonneg_right hq_coef hdu_nn
      linarith
    exact ⟨h_u, h_w, h_ux⟩
  let D₁ : ℝ := normOne T (fun z ↦ uSeq A B p q f g ε 1 z - uSeq A B p q f g ε 0 z) +
    normTwo R T (fun z ↦ wSeq A B p q f g ε 1 z - wSeq A B p q f g ε 0 z)
  obtain ⟨_, hw1_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
    hp hq (by linarith) hsupp 1
  obtain ⟨_, hw0_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
    hp hq (by linarith) hsupp 0
  obtain ⟨_, hw1_c', _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg 1
  obtain ⟨_, hw0_c', _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg 0
  have hD₁_nn : 0 ≤ D₁ := add_nonneg (normOne_nonneg T _) (normTwo_nonneg (by linarith)
    (le_of_lt hT) (hw1_c'.sub hw0_c').continuousOn (inLightConeOn_sub hw1_s hw0_s))
  have hgeom : ∀ j, normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) +
      normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) ≤
      D₁ * (1 / 2 : ℝ) ^ j := by
    intro j; induction j with
    | zero => simp [D₁]
    | succ j ih =>
      obtain ⟨h_u, h_w, _⟩ := hstep j
      calc _ ≤ (1 / 2 : ℝ) * (normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z -
              uSeq A B p q f g ε j z) +
            normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z)) := by
            linarith
        _ ≤ (1 / 2 : ℝ) * (D₁ * (1 / 2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = D₁ * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  let D₂ : ℝ := max (6 * M * ε) (D₁ / 2)
  have hD₂_nn : 0 ≤ D₂ := le_trans (by positivity : 0 ≤ 6 * M * ε) (le_max_left _ _)
  refine ⟨D₁, hD₁_nn, D₂, hD₂_nn, fun j ↦ ?_⟩
  obtain ⟨hu_j_c, hw_j_c, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg j
  obtain ⟨hu_j1_c, hw_j1_c, _, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
    hp hq hf hg (j + 1)
  obtain ⟨hu_j_s, hw_j_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
    hp hq (by linarith) hsupp j
  obtain ⟨hu_j1_s, hw_j1_s, _, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T)
    (ε := ε) hp hq (by linarith) hsupp (j + 1)
  have hu_nn := normOne_nonneg T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z)
  have hw_nn := normTwo_nonneg (by linarith) (le_of_lt hT) (hw_j1_c.sub hw_j_c).continuousOn
    (inLightConeOn_sub hw_j1_s hw_j_s)
  refine ⟨le_trans (le_add_of_nonneg_right hw_nn) (hgeom j),
    le_trans (le_add_of_nonneg_left hu_nn) (hgeom j), ?_⟩
  cases j with
  | zero =>
    obtain ⟨_, _, hux0_c, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg 0
    obtain ⟨_, _, hux1_c, _⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε) hp hq hf hg 1
    obtain ⟨_, _, hux0_s, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp 0
    obtain ⟨_, _, hux1_s, _⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp 1
    have hsub := normOne_sub_le hux1_c.continuousOn hux1_s hux0_c.continuousOn hux0_s
    have hb1 := (h_norms 1).2.2.1
    have hb0 := (h_norms 0).2.2.1
    simp only [pow_zero, mul_one]
    exact le_trans hsub (le_trans (by linarith) (le_max_left (6 * M * ε) (D₁ / 2)))
  | succ k =>
    have h_ux := (hstep k).2.2
    calc normOne T (fun z ↦ uxSeq A B p q f g ε (k + 2) z - uxSeq A B p q f g ε (k + 1) z)
        ≤ (1 / 4 : ℝ) * (normOne T (fun z ↦ uSeq A B p q f g ε (k + 1) z -
              uSeq A B p q f g ε k z) +
            normTwo R T (fun z ↦ wSeq A B p q f g ε (k + 1) z - wSeq A B p q f g ε k z)) := h_ux
      _ ≤ (1 / 4 : ℝ) * (D₁ * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hgeom k) (by positivity)
      _ = (D₁ / 2) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ D₂ * (1 / 2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Geometric contraction `s^j` (`0 ≤ s < 1`) bound for consecutive differences of `wxSeq`. -/
theorem nonZero_diff_wx {A B p q R T ε C M D₁ D₂ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R) (hT : 0 < T) (hε : 0 < ε)
    (hC : 0 < C) (hM : 1 ≤ M) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hC_ap3 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normTwoPow R T p v * (T + R))
    (hC_ap4 : ∀ {v : ℝ × ℝ → ℝ}, ContinuousOn v (univ ×ˢ Icc (0 : ℝ) T) → InLightConeOn R T v →
      normTwo R T (fun r ↦ duhamelDt (fun z ↦ |v z|) r.1 r.2) ≤ C * normOne T v * (T + R) ^ 2)
    (hbd_p : 8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) * ε ^ (p - 1) * (T + R) ≤ 1)
    (h_norms : ∀ j, normOne T (uSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normOne T (uxSeq A B p q f g ε j) ≤ 3 * M * ε ∧
      normTwo R T (wxSeq A B p q f g ε j) ≤ 3 * M * ε)
    (hdiff : ∀ j,
      normOne T (fun z ↦ uSeq A B p q f g ε (j + 1) z - uSeq A B p q f g ε j z) ≤
        D₁ * (1 / 2 : ℝ) ^ j ∧
      normTwo R T (fun z ↦ wSeq A B p q f g ε (j + 1) z - wSeq A B p q f g ε j z) ≤
        D₁ * (1 / 2 : ℝ) ^ j ∧
      normOne T (fun z ↦ uxSeq A B p q f g ε (j + 1) z - uxSeq A B p q f g ε j z) ≤
        D₂ * (1 / 2 : ℝ) ^ j) :
    ∃ B₀ ≥ 0, ∃ s, 0 ≤ s ∧ s < 1 ∧ ∀ j,
      normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z) ≤
        B₀ * s ^ j := by
  have hRpos : 0 < R := by linarith
  have hMε_nn : 0 ≤ 3 * M * ε := by positivity
  let α : ℝ := min (min (p - 1) (q - 1)) 1
  have hα_pos : 0 < α := lt_min (lt_min (by linarith) (by linarith)) zero_lt_one
  have hα_le1 : α ≤ 1 := min_le_right _ _
  have hα_lep : α ≤ p - 1 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hα_leq : α ≤ q - 1 := le_trans (min_le_left _ _) (min_le_right _ _)
  obtain ⟨K₁, hK₁, hbd_w⟩ :=
    exists_signedPow_diff_normTwoPow_bound hp hMε_nn hD₁ hα_le1 hα_lep
  obtain ⟨K₃, hK₃, hbd_u⟩ :=
    exists_signedPow_diff_normOne_bound hq hMε_nn hD₁ hα_le1 hα_leq
  have hp_coef : A * p * C * (3 * M * ε) ^ (p - 1) * (T + R) ≤ 1 / 2 := by
    have heq : A * p * C * (3 * M * ε) ^ (p - 1) * (T + R) =
        (1 / 8 : ℝ) *
          (8 * p * A * C * (3 : ℝ) ^ (p - 1) * M ^ (p - 1) * ε ^ (p - 1) * (T + R)) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hε),
        Real.mul_rpow (by norm_num) (by positivity)]; ring
    rw [heq]; linarith
  let K : ℝ := (A * p) * (C * K₁ * (T + R)) +
    (B * q) * (C * (K₃ + (3 * M * ε) ^ (q - 1) * D₂) * (T + R) ^ 2)
  have hK_nn : 0 ≤ K := by positivity
  have hr_pos : 0 ≤ (1 / 2 : ℝ) ^ α := by positivity
  have hr_lt : (1 / 2 : ℝ) ^ α < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) hα_pos
  refine summable_of_le_mul_add_geom (r := (1 / 2 : ℝ) ^ α) (θ := 1 / 2) (K := K)
    (fun j ↦ ?_) (by norm_num) (by norm_num) hr_pos hr_lt hK_nn fun j ↦ ?_
  · obtain ⟨_, _, _, hwx1_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg (j + 1)
    obtain ⟨_, _, _, hwx0_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg j
    obtain ⟨_, _, _, hwx1_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp (j + 1)
    obtain ⟨_, _, _, hwx0_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B) (T := T) (ε := ε)
      hp hq (by linarith) hsupp j
    exact normTwo_nonneg (by linarith) (le_of_lt hT) (hwx1_c.sub hwx0_c).continuousOn
      (inLightConeOn_sub hwx1_s hwx0_s)
  · obtain ⟨hu1_c, hw1_c, hux1_c, hwx1_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg (j + 1)
    obtain ⟨hu0_c, hw0_c, hux0_c, hwx0_c⟩ := continuous_picardSeqs (A := A) (B := B) (ε := ε)
      hp hq hf hg j
    obtain ⟨hu1_s, hw1_s, hux1_s, hwx1_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B)
      (T := T) (ε := ε) hp hq (by linarith) hsupp (j + 1)
    obtain ⟨hu0_s, hw0_s, hux0_s, hwx0_s⟩ := picardSeqs_inLightConeOn (A := A) (B := B)
      (T := T) (ε := ε) hp hq (by linarith) hsupp j
    let f1 : ℝ × ℝ → ℝ := fun z ↦
      A * p * signedPow p (wSeq A B p q f g ε (j + 1) z) * wxSeq A B p q f g ε (j + 1) z +
      B * q * signedPow q (uSeq A B p q f g ε (j + 1) z) * uxSeq A B p q f g ε (j + 1) z
    let f0 : ℝ × ℝ → ℝ := fun z ↦
      A * p * signedPow p (wSeq A B p q f g ε j z) * wxSeq A B p q f g ε j z +
      B * q * signedPow q (uSeq A B p q f g ε j z) * uxSeq A B p q f g ε j z
    let srcXD : ℝ × ℝ → ℝ := fun z ↦ f1 z - f0 z
    have hf1_c : Continuous f1 :=
      ((continuous_const.mul ((continuous_signedPow hp).comp hw1_c)).mul hwx1_c).add
      ((continuous_const.mul ((continuous_signedPow hq).comp hu1_c)).mul hux1_c)
    have hf0_c : Continuous f0 :=
      ((continuous_const.mul ((continuous_signedPow hp).comp hw0_c)).mul hwx0_c).add
      ((continuous_const.mul ((continuous_signedPow hq).comp hu0_c)).mul hux0_c)
    have hsrcXD_c : Continuous srcXD := hf1_c.sub hf0_c
    have hf1_s : InLightConeOn R T f1 := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [f1]
      rw [inLightConeOn_iff.mp hw1_s x t ht hgt, inLightConeOn_iff.mp hu1_s x t ht hgt,
        inLightConeOn_iff.mp hwx1_s x t ht hgt, inLightConeOn_iff.mp hux1_s x t ht hgt,
        signedPow_zero hp, signedPow_zero hq]; ring
    have hf0_s : InLightConeOn R T f0 := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [f0]
      rw [inLightConeOn_iff.mp hw0_s x t ht hgt, inLightConeOn_iff.mp hu0_s x t ht hgt,
        inLightConeOn_iff.mp hwx0_s x t ht hgt, inLightConeOn_iff.mp hux0_s x t ht hgt,
        signedPow_zero hp, signedPow_zero hq]; ring
    have hsrcXD_s := inLightConeOn_sub hf1_s hf0_s
    let t₁ : ℝ × ℝ → ℝ := fun z ↦
      (signedPow p (wSeq A B p q f g ε (j + 1) z) - signedPow p (wSeq A B p q f g ε j z)) *
        wxSeq A B p q f g ε (j + 1) z
    let t₂ : ℝ × ℝ → ℝ := fun z ↦
      signedPow p (wSeq A B p q f g ε j z) *
        (wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z)
    let t₃ : ℝ × ℝ → ℝ := fun z ↦
      (signedPow q (uSeq A B p q f g ε (j + 1) z) - signedPow q (uSeq A B p q f g ε j z)) *
        uxSeq A B p q f g ε (j + 1) z
    let t₄ : ℝ × ℝ → ℝ := fun z ↦
      signedPow q (uSeq A B p q f g ε j z) *
        (uxSeq A B p q f g ε (j + 1) z - uxSeq A B p q f g ε j z)
    let fp : ℝ × ℝ → ℝ := fun z ↦ |t₁ z| + |t₂ z|
    let fq : ℝ × ℝ → ℝ := fun z ↦ |t₃ z| + |t₄ z|
    have ht1_c : Continuous t₁ :=
      (((continuous_signedPow hp).comp hw1_c).sub
        ((continuous_signedPow hp).comp hw0_c)).mul hwx1_c
    have ht2_c : Continuous t₂ :=
      ((continuous_signedPow hp).comp hw0_c).mul (hwx1_c.sub hwx0_c)
    have ht3_c : Continuous t₃ :=
      (((continuous_signedPow hq).comp hu1_c).sub
        ((continuous_signedPow hq).comp hu0_c)).mul hux1_c
    have ht4_c : Continuous t₄ :=
      ((continuous_signedPow hq).comp hu0_c).mul (hux1_c.sub hux0_c)
    have hfp_c : Continuous fp := ht1_c.abs.add ht2_c.abs
    have hfq_c : Continuous fq := ht3_c.abs.add ht4_c.abs
    have ht1_s : InLightConeOn R T t₁ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [t₁]; rw [inLightConeOn_iff.mp hwx1_s x t ht hgt, mul_zero]
    have ht2_s : InLightConeOn R T t₂ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [t₂]; rw [inLightConeOn_iff.mp hw0_s x t ht hgt, signedPow_zero hp, zero_mul]
    have ht3_s : InLightConeOn R T t₃ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [t₃]; rw [inLightConeOn_iff.mp hux1_s x t ht hgt, mul_zero]
    have ht4_s : InLightConeOn R T t₄ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [t₄]; rw [inLightConeOn_iff.mp hu0_s x t ht hgt, signedPow_zero hq, zero_mul]
    have hfp_s : InLightConeOn R T fp := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [fp]
      rw [inLightConeOn_iff.mp ht1_s x t ht hgt, inLightConeOn_iff.mp ht2_s x t ht hgt,
        abs_zero, add_zero]
    have hfq_s : InLightConeOn R T fq := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [fq]
      rw [inLightConeOn_iff.mp ht3_s x t ht hgt, inLightConeOn_iff.mp ht4_s x t ht hgt,
        abs_zero, add_zero]
    have hsrcXD_le : ∀ z, |srcXD z| ≤ (A * p) * fp z + (B * q) * fq z := fun z ↦ by
      have hsplit : srcXD z = (A * p) * (t₁ z + t₂ z) + (B * q) * (t₃ z + t₄ z) := by
        dsimp only [srcXD, f1, f0, t₁, t₂, t₃, t₄]; ring
      rw [hsplit]
      calc |(A * p) * (t₁ z + t₂ z) + (B * q) * (t₃ z + t₄ z)|
          ≤ |(A * p) * (t₁ z + t₂ z)| + |(B * q) * (t₃ z + t₄ z)| := abs_add_le _ _
        _ = (A * p) * |t₁ z + t₂ z| + (B * q) * |t₃ z + t₄ z| := by
            rw [abs_mul (A * p), abs_mul (B * q),
              abs_of_pos (by positivity : 0 < A * p),
              abs_of_pos (by positivity : 0 < B * q)]
        _ ≤ (A * p) * fp z + (B * q) * fq z := by
            dsimp only [fp, fq]
            exact add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
              (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity))
    have hwx_eq : (fun z ↦ wxSeq A B p q f g ε (j + 2) z - wxSeq A B p q f g ε (j + 1) z) =
        fun r ↦ duhamelDt srcXD r.1 r.2 := by
      ext r; rw [wxSeq_succ, wxSeq_succ, duhamelDt_sub hf1_c hf0_c]; ring
    have hdu := normTwo_duhamelDt_le_add (by linarith) (le_of_lt hT) (by positivity)
      (by positivity) hsrcXD_c hfp_c hfq_c hsrcXD_s hfp_s hfq_s
      (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) hsrcXD_le
    have h3 := hC_ap3 hfp_c.continuousOn hfp_s
    have h4 := hC_ap4 hfq_c.continuousOn hfq_s
    have hfp_abs : (fun z ↦ |fp z|) = fp := by
      ext z; exact abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    have hfq_abs : (fun z ↦ |fq z|) = fq := by
      ext z; exact abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [hfp_abs] at h3 hdu; rw [hfq_abs] at h4 hdu
    have ht1_bd := hbd_w hRpos hw1_c.continuousOn hw1_s hw0_c.continuousOn hw0_s
      hwx1_c.continuousOn hwx1_s (h_norms (j + 1)).2.1 (h_norms j).2.1 (h_norms (j + 1)).2.2.2
      (hdiff j).2.1
    have ht3_bd := hbd_u hu1_c.continuousOn hu1_s hu0_c.continuousOn hu0_s
      hux1_c.continuousOn hux1_s (h_norms (j + 1)).1 (h_norms j).1 (h_norms (j + 1)).2.2.1
      (hdiff j).1
    have ht2_abs_eq : (fun z ↦ |t₂ z|) = fun z ↦
        |wSeq A B p q f g ε j z| ^ (p - 1) *
          |wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z| := by
      ext z; dsimp only [t₂]; rw [abs_mul, abs_signedPow]
    have ht4_abs_eq : (fun z ↦ |t₄ z|) = fun z ↦
        |uSeq A B p q f g ε j z| ^ (q - 1) *
          |uxSeq A B p q f g ε (j + 1) z - uxSeq A B p q f g ε j z| := by
      ext z; dsimp only [t₄]; rw [abs_mul, abs_signedPow]
    have ht2_bd : normTwoPow R T p (fun z ↦ |t₂ z|) ≤
        (3 * M * ε) ^ (p - 1) *
          normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z) := by
      rw [ht2_abs_eq]
      have hm := normTwoPow_mul_le hRpos (le_of_lt hT) hp hw0_c.continuousOn hw0_s
        (hwx1_c.sub hwx0_c).continuousOn (inLightConeOn_sub hwx1_s hwx0_s)
      have hpw : normTwo R T (wSeq A B p q f g ε j) ^ (p - 1) ≤ (3 * M * ε) ^ (p - 1) :=
        Real.rpow_le_rpow (normTwo_nonneg (by linarith) (le_of_lt hT) hw0_c.continuousOn hw0_s)
          (h_norms j).2.1 (by linarith)
      exact le_trans hm (mul_le_mul_of_nonneg_right hpw
        (normTwo_nonneg (by linarith) (le_of_lt hT) (hwx1_c.sub hwx0_c).continuousOn
          (inLightConeOn_sub hwx1_s hwx0_s)))
    have ht4_bd : normOne T (fun z ↦ |t₄ z|) ≤
        (3 * M * ε) ^ (q - 1) * (D₂ * ((1 / 2 : ℝ) ^ α) ^ j) := by
      rw [ht4_abs_eq]
      have hm := normOne_mul_le (by linarith : 0 ≤ q - 1) hu0_c.continuousOn hu0_s
        (hux1_c.sub hux0_c).continuousOn (inLightConeOn_sub hux1_s hux0_s)
      have hpu : normOne T (uSeq A B p q f g ε j) ^ (q - 1) ≤ (3 * M * ε) ^ (q - 1) :=
        Real.rpow_le_rpow (normOne_nonneg T _) (h_norms j).1 (by linarith)
      have h_half : (1 / 2 : ℝ) ^ j ≤ ((1 / 2 : ℝ) ^ α) ^ j := by
        have hbase : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ α := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
            (by positivity : (0 : ℝ) < 1 / 2) (by norm_num) hα_le1
        exact pow_le_pow_left₀ (by positivity) hbase j
      have hdux : normOne T (fun z ↦ uxSeq A B p q f g ε (j + 1) z - uxSeq A B p q f g ε j z) ≤
          D₂ * ((1 / 2 : ℝ) ^ α) ^ j :=
        le_trans (hdiff j).2.2 (mul_le_mul_of_nonneg_left h_half hD₂)
      exact le_trans hm (mul_le_mul hpu hdux (normOne_nonneg T _) (by positivity))
    have ht1_abs_n2 : normTwoPow R T p (fun z ↦ |t₁ z|) = normTwoPow R T p t₁ := by
      simp only [normTwoPow_apply, abs_abs]
    have ht3_abs_n1 : normOne T (fun z ↦ |t₃ z|) = normOne T t₃ := by
      simp only [normOne_apply, abs_abs]
    have hfp_n2 : normTwoPow R T p fp ≤ K₁ * ((1 / 2 : ℝ) ^ α) ^ j + (3 * M * ε) ^ (p - 1) *
        normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z) := by
      have hadd := normTwoPow_add_nonneg_le (p := p) hRpos (le_of_lt hT)
        ht1_c.abs.continuousOn ((inLightConeOn_iff (R := R)).mpr fun x t ht hgt ↦ by
          simp [inLightConeOn_iff.mp ht1_s x t ht hgt])
        ht2_c.abs.continuousOn ((inLightConeOn_iff (R := R)).mpr fun x t ht hgt ↦ by
          simp [inLightConeOn_iff.mp ht2_s x t ht hgt])
      rw [ht1_abs_n2] at hadd
      exact le_trans hadd (add_le_add ht1_bd ht2_bd)
    have hfq_n1 : normOne T fq ≤ (K₃ + (3 * M * ε) ^ (q - 1) * D₂) * ((1 / 2 : ℝ) ^ α) ^ j := by
      have hadd := normOne_add_le (R := R) (T := T)
        ht3_c.abs.continuousOn ((inLightConeOn_iff (R := R)).mpr fun x t ht hgt ↦ by
          simp [inLightConeOn_iff.mp ht3_s x t ht hgt])
        ht4_c.abs.continuousOn ((inLightConeOn_iff (R := R)).mpr fun x t ht hgt ↦ by
          simp [inLightConeOn_iff.mp ht4_s x t ht hgt])
      rw [ht3_abs_n1] at hadd
      calc normOne T fq
          ≤ normOne T t₃ + normOne T (fun z ↦ |t₄ z|) := hadd
        _ ≤ K₃ * ((1 / 2 : ℝ) ^ α) ^ j +
              (3 * M * ε) ^ (q - 1) * (D₂ * ((1 / 2 : ℝ) ^ α) ^ j) := add_le_add ht3_bd ht4_bd
        _ = (K₃ + (3 * M * ε) ^ (q - 1) * D₂) * ((1 / 2 : ℝ) ^ α) ^ j := by ring
    have h3' : (A * p) * normTwo R T (fun r ↦ duhamelDt fp r.1 r.2) ≤
        (A * p) * (C * K₁ * (T + R)) * ((1 / 2 : ℝ) ^ α) ^ j +
          (1 / 2 : ℝ) * normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z -
            wxSeq A B p q f g ε j z) := by
      have hwx_nn := normTwo_nonneg (by linarith) (le_of_lt hT)
        (hwx1_c.sub hwx0_c).continuousOn (inLightConeOn_sub hwx1_s hwx0_s)
      calc (A * p) * normTwo R T (fun r ↦ duhamelDt fp r.1 r.2)
          ≤ (A * p) * (C * normTwoPow R T p fp * (T + R)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ (A * p) * (C * (K₁ * ((1 / 2 : ℝ) ^ α) ^ j + (3 * M * ε) ^ (p - 1) *
              normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z)) *
              (T + R)) := by gcongr
        _ = (A * p) * (C * K₁ * (T + R)) * ((1 / 2 : ℝ) ^ α) ^ j +
              (A * p * C * (3 * M * ε) ^ (p - 1) * (T + R)) *
                normTwo R T (fun z ↦ wxSeq A B p q f g ε (j + 1) z - wxSeq A B p q f g ε j z) := by
            ring
        _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hp_coef hwx_nn) _
    have h4' : (B * q) * normTwo R T (fun r ↦ duhamelDt fq r.1 r.2) ≤
        (B * q) * (C * (K₃ + (3 * M * ε) ^ (q - 1) * D₂) * (T + R) ^ 2) *
          ((1 / 2 : ℝ) ^ α) ^ j := by
      calc (B * q) * normTwo R T (fun r ↦ duhamelDt fq r.1 r.2)
          ≤ (B * q) * (C * normOne T fq * (T + R) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ (B * q) * (C * ((K₃ + (3 * M * ε) ^ (q - 1) * D₂) * ((1 / 2 : ℝ) ^ α) ^ j) *
              (T + R) ^ 2) := by gcongr
        _ = (B * q) * (C * (K₃ + (3 * M * ε) ^ (q - 1) * D₂) * (T + R) ^ 2) *
              ((1 / 2 : ℝ) ^ α) ^ j := by ring
    rw [hwx_eq]
    calc normTwo R T (fun r ↦ duhamelDt srcXD r.1 r.2)
        ≤ (A * p) * normTwo R T (fun r ↦ duhamelDt fp r.1 r.2) +
            (B * q) * normTwo R T (fun r ↦ duhamelDt fq r.1 r.2) := hdu
      _ ≤ _ := by dsimp only [K]; linarith

end

end Papers.arxiv_2205_07198
