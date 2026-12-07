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

public import Papers.arxiv_2205_07198.LowerBoundZeroIterates

import Papers.arxiv_2205_07198.NonZeroPicard
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Geometric Contraction Bounds for Zero-Mass Velocity Picard Iterates

Proves the geometric contraction estimates `zero_diff_UW_Ux` and `zero_diff_Wx` for consecutive
differences of the Section 5 Huygens-subtracted Picard iterates
`(zeroUSeq, zeroWSeq, zeroUxSeq, zeroWxSeq)` in `arXiv:2205.07198v4`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_07198.zero_diff_UW_Ux`: geometric `(1/2)^j` decay for consecutive
  differences of `zeroUSeq`, `zeroWSeq`, and `zeroUxSeq`.
- `Papers.arxiv_2205_07198.zero_diff_Wx`: geometric `s^j` (`0 ≤ s < 1`) decay for consecutive
  differences of `zeroWxSeq`.

## Source correspondence

- Section 5 (`Proof of Theorem \ref{thm:lower-bound_zero}`, equations (5.17)–(5.20),
  lines 1745–1948) in `MST_arXiv3.tex` (`arXiv:2205.07198v4`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_07198

open MeasureTheory Set

public section

private lemma zero_normThree_sub_le {R T : ℝ} (hR : 0 < R) (hT : 0 ≤ T) {U₁ U₂ : ℝ × ℝ → ℝ}
    (hU₁ : ContinuousOn U₁ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₁ : InLightConeOn R T U₁)
    (hU₂ : ContinuousOn U₂ (univ ×ˢ Icc (0 : ℝ) T)) (hsupp₂ : InLightConeOn R T U₂) :
    normThree R T (fun r ↦ U₁ r - U₂ r) ≤ normThree R T U₁ + normThree R T U₂ := by
  have h2_neg_c : ContinuousOn (fun r ↦ -U₂ r) (univ ×ˢ Icc (0 : ℝ) T) := hU₂.neg
  have h2_neg_supp : InLightConeOn R T (fun r ↦ -U₂ r) := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    simp [inLightConeOn_iff.mp hsupp₂ x t ht hgt]
  have hneg : normThree R T (fun r ↦ -U₂ r) = normThree R T U₂ := by
    simp only [normThree_apply, abs_neg]
  have hadd := zero_normThree_add_le hR hT hU₁ hsupp₁ h2_neg_c h2_neg_supp
  rw [show (fun r ↦ U₁ r - U₂ r) = fun r ↦ U₁ r + -U₂ r from rfl]
  exact le_trans hadd (by rw [hneg])

private lemma zero_half_rpow_pow_le {D α e : ℝ} (hD : 0 ≤ D) (hα : α ≤ e) (j : ℕ) :
    (D * (1 / 2 : ℝ) ^ j) ^ e ≤ D ^ e * ((1 / 2 : ℝ) ^ α) ^ j := by
  rw [Real.mul_rpow hD (by positivity), ← Real.rpow_natCast (1 / 2 : ℝ) j,
    ← Real.rpow_mul (by positivity), mul_comm (j : ℝ), Real.rpow_mul (by positivity),
    Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (Real.rpow_le_rpow_of_exponent_ge (by positivity : (0 : ℝ) < 1 / 2) (by norm_num) hα) j)
    (Real.rpow_nonneg hD e)

private lemma zero_half_pow_le_rpow {α : ℝ} (hα : α ≤ 1) (j : ℕ) :
    (1 / 2 : ℝ) ^ j ≤ ((1 / 2 : ℝ) ^ α) ^ j := by
  have h := zero_half_rpow_pow_le (by norm_num : (0 : ℝ) ≤ 1) hα j
  simpa [one_mul, Real.one_rpow, Real.rpow_one] using h

private lemma zero_diff_UW_Ux_step {A B p q R ε T M N μ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε0 : 0 < ε) (hT : 0 < T)
    (hu0_ns : normSupOn T (fun r ↦ ε * freeWave f g r.1 r.2) ≤ ε * M)
    (hu0t_ns : normSupOn T (fun r ↦ ε * freeWaveDt f g r.1 r.2) ≤ ε * M)
    (hsm_3 : 16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) * (3 : ℝ) ^ (p - 1) *
      N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1)
    (hsm_6 : 16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) *
      N ^ (q - 1)) * (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1)) ≤ 1)
    (hsm_8 : 16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1)) *
      (ε ^ (p - 1) * (T + R)) ≤ 1)
    (hsm_10 : 16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1)) *
      (ε ^ (q - 1) * (T + R)) ≤ 1)
    (h_norms : ∀ j : ℕ,
      normThree R T (zeroUSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ ∧
      normFour R T (zeroWSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ ∧
      normThree R T (zeroUxSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ ∧
      normFour R T (zeroWxSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ)
    (j : ℕ) :
    let dU := fun z ↦ zeroUSeq A B p q f g ε (j + 1) z - zeroUSeq A B p q f g ε j z
    let dW := fun z ↦ zeroWSeq A B p q f g ε (j + 1) z - zeroWSeq A B p q f g ε j z
    let dU' := fun z ↦ zeroUSeq A B p q f g ε (j + 2) z - zeroUSeq A B p q f g ε (j + 1) z
    let dW' := fun z ↦ zeroWSeq A B p q f g ε (j + 2) z - zeroWSeq A B p q f g ε (j + 1) z
    let dUx' := fun z ↦ zeroUxSeq A B p q f g ε (j + 2) z - zeroUxSeq A B p q f g ε (j + 1) z
    normThree R T dU' ≤ (1 / 4 : ℝ) * (normThree R T dU + normFour R T dW) ∧
    normFour R T dW' ≤ (1 / 4 : ℝ) * (normThree R T dU + normFour R T dW) ∧
    normThree R T dUx' ≤ (1 / 4 : ℝ) * (normThree R T dU + normFour R T dW) := by
  intro dU dW dU' dW' dUx'
  have hRpos : 0 < R := by linarith
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  set u0 : ℝ × ℝ → ℝ := fun r ↦ ε * freeWave f g r.1 r.2
  set u0t : ℝ × ℝ → ℝ := fun r ↦ ε * freeWaveDt f g r.1 r.2
  have hu0_c : Continuous u0 :=
    continuous_const.mul (continuous_freeWave hf.continuous hg.continuous)
  have hu0t_c : Continuous u0t :=
    continuous_const.mul (continuous_freeWaveDt hf1 hg.continuous)
  have hu0_ext : InExteriorConeOn R T u0 :=
    zero_inExteriorConeOn_smul ε
      (zero_freeWave_inExteriorConeOn (by linarith) hf hg hsupp hg_zero)
  have hu0t_ext : InExteriorConeOn R T u0t :=
    zero_inExteriorConeOn_smul ε (zero_freeWaveDt_inExteriorConeOn hf hg hsupp)
  set U₁ := zeroUSeq A B p q f g ε (j + 1)
  set U₀ := zeroUSeq A B p q f g ε j
  set W₁ := zeroWSeq A B p q f g ε (j + 1)
  set W₀ := zeroWSeq A B p q f g ε j
  obtain ⟨hU1_c, hW1_c, _, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε (j + 1)
  obtain ⟨hU0_c, hW0_c, _, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
  obtain ⟨hU1_s, hW1_s, _, _⟩ :=
    zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε (j + 1)
  obtain ⟨hU0_s, hW0_s, _, _⟩ :=
    zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
  have hU1_c : Continuous U₁ := hU1_c
  have hW1_c : Continuous W₁ := hW1_c
  have hU0_c : Continuous U₀ := hU0_c
  have hW0_c : Continuous W₀ := hW0_c
  have hU1_s : InLightConeOn R T U₁ := hU1_s
  have hW1_s : InLightConeOn R T W₁ := hW1_s
  have hU0_s : InLightConeOn R T U₀ := hU0_s
  have hW0_s : InLightConeOn R T W₀ := hW0_s
  have hdU_c : Continuous dU := hU1_c.sub hU0_c
  have hdW_c : Continuous dW := hW1_c.sub hW0_c
  have hdU_s : InLightConeOn R T dU := zero_inLightConeOn_sub' hU1_s hU0_s
  have hdW_s : InLightConeOn R T dW := zero_inLightConeOn_sub' hW1_s hW0_s
  set s1 : ℝ × ℝ → ℝ := fun z ↦ A * |W₁ z + u0t z| ^ p + B * |U₁ z + u0 z| ^ q
  set s0 : ℝ × ℝ → ℝ := fun z ↦ A * |W₀ z + u0t z| ^ p + B * |U₀ z + u0 z| ^ q
  set srcD : ℝ × ℝ → ℝ := fun z ↦ s1 z - s0 z
  have hs1_c : Continuous s1 :=
    (continuous_const.mul ((hW1_c.add hu0t_c).abs.rpow_const fun _ ↦ Or.inr (by linarith))).add
      (continuous_const.mul ((hU1_c.add hu0_c).abs.rpow_const fun _ ↦ Or.inr (by linarith)))
  have hs0_c : Continuous s0 :=
    (continuous_const.mul ((hW0_c.add hu0t_c).abs.rpow_const fun _ ↦ Or.inr (by linarith))).add
      (continuous_const.mul ((hU0_c.add hu0_c).abs.rpow_const fun _ ↦ Or.inr (by linarith)))
  have hsrcD_c : Continuous srcD := hs1_c.sub hs0_c
  have hsrcD_s : InLightConeOn R T srcD := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    dsimp only [srcD, s1, s0]
    rw [inLightConeOn_iff.mp hW1_s x t ht hgt, inLightConeOn_iff.mp hW0_s x t ht hgt,
      inLightConeOn_iff.mp hU1_s x t ht hgt, inLightConeOn_iff.mp hU0_s x t ht hgt]
    simp
  set cWp : ℝ := p * A * (2 : ℝ) ^ (p - 1)
  set cUq : ℝ := q * B * (2 : ℝ) ^ (q - 1)
  set wp1 : ℝ × ℝ → ℝ := fun z ↦ |W₁ z| ^ (p - 1) * |dW z|
  set wp0 : ℝ × ℝ → ℝ := fun z ↦ |W₀ z| ^ (p - 1) * |dW z|
  set wpt : ℝ × ℝ → ℝ := fun z ↦ |u0t z| ^ (p - 1) * |dW z|
  set uq1 : ℝ × ℝ → ℝ := fun z ↦ |U₁ z| ^ (q - 1) * |dU z|
  set uq0 : ℝ × ℝ → ℝ := fun z ↦ |U₀ z| ^ (q - 1) * |dU z|
  set uqt : ℝ × ℝ → ℝ := fun z ↦ |u0 z| ^ (q - 1) * |dU z|
  set g₁ : ℝ × ℝ → ℝ := fun z ↦ cWp * (wp1 z + wp0 z)
  set g₂ : ℝ × ℝ → ℝ := fun z ↦ (2 * cWp) * wpt z
  set g₃ : ℝ × ℝ → ℝ := fun z ↦ cUq * (uq1 z + uq0 z)
  set g₄ : ℝ × ℝ → ℝ := fun z ↦ (2 * cUq) * uqt z
  have hwp1_c : Continuous wp1 := (hW1_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdW_c.abs
  have hwp0_c : Continuous wp0 := (hW0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdW_c.abs
  have hwpt_c : Continuous wpt :=
    (hu0t_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdW_c.abs
  have huq1_c : Continuous uq1 := (hU1_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdU_c.abs
  have huq0_c : Continuous uq0 := (hU0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdU_c.abs
  have huqt_c : Continuous uqt := (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdU_c.abs
  have hg1_c : Continuous g₁ := continuous_const.mul (hwp1_c.add hwp0_c)
  have hg2_c : Continuous g₂ := continuous_const.mul hwpt_c
  have hg3_c : Continuous g₃ := continuous_const.mul (huq1_c.add huq0_c)
  have hg4_c : Continuous g₄ := continuous_const.mul huqt_c
  have hwp1_s : InLightConeOn R T wp1 := zero_inLightConeOn_abs_mul hdW_s
  have hwp0_s : InLightConeOn R T wp0 := zero_inLightConeOn_abs_mul hdW_s
  have hwpt_s : InLightConeOn R T wpt := zero_inLightConeOn_abs_mul hdW_s
  have huq1_s : InLightConeOn R T uq1 := zero_inLightConeOn_abs_mul hdU_s
  have huq0_s : InLightConeOn R T uq0 := zero_inLightConeOn_abs_mul hdU_s
  have huqt_s : InLightConeOn R T uqt := zero_inLightConeOn_abs_mul hdU_s
  have hg1_s : InLightConeOn R T g₁ :=
    zero_inLightConeOn_smul' _ (zero_inLightConeOn_add' hwp1_s hwp0_s)
  have hg2_s : InLightConeOn R T g₂ := zero_inLightConeOn_smul' _ hwpt_s
  have hg3_s : InLightConeOn R T g₃ :=
    zero_inLightConeOn_smul' _ (zero_inLightConeOn_add' huq1_s huq0_s)
  have hg4_s : InLightConeOn R T g₄ := zero_inLightConeOn_smul' _ huqt_s
  have hsrcD_le : ∀ z, |srcD z| ≤ g₁ z + g₂ z + g₃ z + g₄ z := fun z ↦ by
    have hp1 := abs_rpow_sub_abs_rpow_le hp (W₁ z + u0t z) (W₀ z + u0t z)
    have hq1 := abs_rpow_sub_abs_rpow_le hq (U₁ z + u0 z) (U₀ z + u0 z)
    rw [show (W₁ z + u0t z) - (W₀ z + u0t z) = dW z by ring] at hp1
    rw [show (U₁ z + u0 z) - (U₀ z + u0 z) = dU z by ring] at hq1
    have hp_a := zero_abs_add_rpow_le (x := W₁ z) (y := u0t z) (by linarith : 0 ≤ p - 1)
    have hp_b := zero_abs_add_rpow_le (x := W₀ z) (y := u0t z) (by linarith : 0 ≤ p - 1)
    have hq_a := zero_abs_add_rpow_le (x := U₁ z) (y := u0 z) (by linarith : 0 ≤ q - 1)
    have hq_b := zero_abs_add_rpow_le (x := U₀ z) (y := u0 z) (by linarith : 0 ≤ q - 1)
    have hp_m := mul_le_mul_of_nonneg_left (le_trans hp1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hp_a hp_b) (by linarith : 0 ≤ p)) (abs_nonneg _)))
      (le_of_lt hA)
    have hq_m := mul_le_mul_of_nonneg_left (le_trans hq1 (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add hq_a hq_b) (by linarith : 0 ≤ q)) (abs_nonneg _)))
      (le_of_lt hB)
    have hsplit : srcD z = A * (|W₁ z + u0t z| ^ p - |W₀ z + u0t z| ^ p) +
        B * (|U₁ z + u0 z| ^ q - |U₀ z + u0 z| ^ q) := by
      dsimp only [srcD, s1, s0]; ring
    rw [hsplit]
    have htri := abs_add_le (A * (|W₁ z + u0t z| ^ p - |W₀ z + u0t z| ^ p))
      (B * (|U₁ z + u0 z| ^ q - |U₀ z + u0 z| ^ q))
    rw [abs_mul, abs_mul, abs_of_pos hA, abs_of_pos hB] at htri
    dsimp only [g₁, g₂, g₃, g₄, cWp, cUq, wp1, wp0, wpt, uq1, uq0, uqt]
    linarith only [htri, hp_m, hq_m]
  have hdW_nn := normFour_nonneg R T dW
  have hdU_nn := normThree_nonneg R T dU
  have hpowW1 : (normFour R T W₁) ^ (p - 1) ≤
      (3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1)) := by
    have h1 : (normFour R T W₁) ^ (p - 1) ≤ (3 * N * ε ^ μ) ^ (p - 1) :=
      Real.rpow_le_rpow (normFour_nonneg R T W₁) (h_norms (j + 1)).2.1 (by linarith)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
  have hpowW0 : (normFour R T W₀) ^ (p - 1) ≤
      (3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1)) := by
    have h1 : (normFour R T W₀) ^ (p - 1) ≤ (3 * N * ε ^ μ) ^ (p - 1) :=
      Real.rpow_le_rpow (normFour_nonneg R T W₀) (h_norms j).2.1 (by linarith)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
  have hpowU1 : (normThree R T U₁) ^ (q - 1) ≤
      (3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1)) := by
    have h1 : (normThree R T U₁) ^ (q - 1) ≤ (3 * N * ε ^ μ) ^ (q - 1) :=
      Real.rpow_le_rpow (normThree_nonneg R T U₁) (h_norms (j + 1)).1 (by linarith)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
  have hpowU0 : (normThree R T U₀) ^ (q - 1) ≤
      (3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1)) := by
    have h1 : (normThree R T U₀) ^ (q - 1) ≤ (3 * N * ε ^ μ) ^ (q - 1) :=
      Real.rpow_le_rpow (normThree_nonneg R T U₀) (h_norms j).1 (by linarith)
    rwa [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
  have hpow_u0t : (normSupOn T u0t) ^ (p - 1) ≤ ε ^ (p - 1) * M ^ (p - 1) := by
    have h1 : (normSupOn T u0t) ^ (p - 1) ≤ (ε * M) ^ (p - 1) :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0t) hu0t_ns (by linarith)
    rwa [Real.mul_rpow (le_of_lt hε0) (by linarith)] at h1
  have hpow_u0 : (normSupOn T u0) ^ (q - 1) ≤ ε ^ (q - 1) * M ^ (q - 1) := by
    have h1 : (normSupOn T u0) ^ (q - 1) ≤ (ε * M) ^ (q - 1) :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0) hu0_ns (by linarith)
    rwa [Real.mul_rpow (le_of_lt hε0) (by linarith)] at h1
  have hc_wp : cWp * (2 * ((1 + 2 * R * (2 : ℝ) ^ p) *
      ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) *
      normFour R T dW * (T + R) ^ p)) ≤ (1 / 8 : ℝ) * normFour R T dW := by
    calc _ = (1 / 8 : ℝ) * (16 * (p * A * (2 : ℝ) ^ (p - 1) * (1 + 2 * R * 2 ^ p) *
            (3 : ℝ) ^ (p - 1) * N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p)) *
            normFour R T dW := by dsimp only [cWp]; ring
      _ ≤ (1 / 8 : ℝ) * 1 * normFour R T dW := by gcongr
      _ = (1 / 8 : ℝ) * normFour R T dW := by ring
  have hc_wpt : (2 * cWp) * ((4 * R) * (ε ^ (p - 1) * M ^ (p - 1)) *
      normFour R T dW * (T + R)) ≤ (1 / 8 : ℝ) * normFour R T dW := by
    calc _ = (1 / 8 : ℝ) * (16 * (p * A * (2 : ℝ) ^ (p - 1) * (4 * R) * M ^ (p - 1)) *
            (ε ^ (p - 1) * (T + R))) * normFour R T dW := by dsimp only [cWp]; ring
      _ ≤ (1 / 8 : ℝ) * 1 * normFour R T dW := by gcongr
      _ = (1 / 8 : ℝ) * normFour R T dW := by ring
  have hc_uq : cUq * (2 * ((2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
      normThree R T dU * (T + R) ^ (q + 1))) ≤ (1 / 8 : ℝ) * normThree R T dU := by
    calc _ = (1 / 8 : ℝ) * (16 * (q * B * (2 : ℝ) ^ (q - 1) * 2 ^ q * (3 : ℝ) ^ (q - 1) *
            N ^ (q - 1)) * (ε ^ (μ * (q - 1)) * (T + R) ^ (q + 1))) *
            normThree R T dU := by dsimp only [cUq]; ring
      _ ≤ (1 / 8 : ℝ) * 1 * normThree R T dU := by gcongr
      _ = (1 / 8 : ℝ) * normThree R T dU := by ring
  have hc_uqt : (2 * cUq) * ((4 * R) * (ε ^ (q - 1) * M ^ (q - 1)) *
      normThree R T dU * (T + R)) ≤ (1 / 8 : ℝ) * normThree R T dU := by
    calc _ = (1 / 8 : ℝ) * (16 * (q * B * (2 : ℝ) ^ (q - 1) * (4 * R) * M ^ (q - 1)) *
            (ε ^ (q - 1) * (T + R))) * normThree R T dU := by dsimp only [cUq]; ring
      _ ≤ (1 / 8 : ℝ) * 1 * normThree R T dU := by gcongr
      _ = (1 / 8 : ℝ) * normThree R T dU := by ring
  have hp1 := prop_apriori_zero_pair hp hq hR hT hU1_c.continuousOn hU1_s hdU_c.continuousOn hdU_s
    hW1_c.continuousOn hW1_s hdW_c.continuousOn hdW_s
  have hp0 := prop_apriori_zero_pair hp hq hR hT hU0_c.continuousOn hU0_s hdU_c.continuousOn hdU_s
    hW0_c.continuousOn hW0_s hdW_c.continuousOn hdW_s
  have hm_u0t := prop_apriori_linear_m1 hp hq hR hT hdU_c.continuousOn hdU_s
    hdW_c.continuousOn hdW_s hu0t_c.continuousOn hu0t_ext
  have hm_u0 := prop_apriori_linear_m1 hp hq hR hT hdU_c.continuousOn hdU_s
    hdW_c.continuousOn hdW_s hu0_c.continuousOn hu0_ext
  have h12R : 1 + R * (2 : ℝ) ^ p ≤ 1 + 2 * R * (2 : ℝ) ^ p := by
    have : 0 ≤ R * (2 : ℝ) ^ p := by positivity
    linarith
  have h24R : 2 * R ≤ 4 * R := by linarith
  have hdU'_eq : dU' = fun r ↦ duhamelOp srcD r.1 r.2 := by
    ext r; dsimp only [dU', U₁, U₀]
    rw [zeroUSeq_succ, zeroUSeq_succ, duhamelOp_sub hs1_c hs0_c]
  have hdW'_eq : dW' = fun r ↦ duhamelDt srcD r.1 r.2 := by
    ext r; dsimp only [dW', W₁, W₀]
    rw [zeroWSeq_succ, zeroWSeq_succ, duhamelDt_sub hs1_c hs0_c]
  have hdUx'_eq : dUx' = fun r ↦ duhamelDx srcD r.1 r.2 := by
    ext r; dsimp only [dUx']
    rw [zeroUxSeq_succ, zeroUxSeq_succ, duhamelDx_sub hs1_c hs0_c]
  have h_U : normThree R T dU' ≤ (1 / 4 : ℝ) * (normThree R T dU + normFour R T dW) := by
    rw [hdU'_eq]
    have h4 := zero_normThree_duhamelOp_le_sum4 hRpos (le_of_lt hT) hsrcD_c
      hg1_c hg2_c hg3_c hg4_c hg1_s hg2_s hg3_s hg4_s
      (fun _ ↦ by dsimp only [g₁, wp1, wp0]; positivity)
      (fun _ ↦ by dsimp only [g₂, wpt]; positivity)
      (fun _ ↦ by dsimp only [g₃, uq1, uq0]; positivity)
      (fun _ ↦ by dsimp only [g₄, uqt]; positivity)
      fun x t _ ↦ hsrcD_le (x, t)
    have hb1 : normThree R T (fun r ↦ duhamelOp g₁ r.1 r.2) ≤ (1 / 8 : ℝ) * normFour R T dW := by
      have hs := zero_normThree_duhamelOp_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ cWp)
        (hwp1_c.add hwp0_c) (zero_inLightConeOn_add' hwp1_s hwp0_s)
      have ha := zero_normThree_duhamelOp_le_add hRpos (le_of_lt hT) (hwp1_c.add hwp0_c)
        hwp1_c hwp0_c hwp1_s hwp0_s fun x t _ ↦ by
          simp only [Pi.add_apply]; rw [abs_of_nonneg (by dsimp only [wp1, wp0]; positivity)]
      have hw1 : normThree R T (fun r ↦ duhamelOp wp1 r.1 r.2) ≤
          (1 + 2 * R * (2 : ℝ) ^ p) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * normFour R T dW *
            (T + R) ^ p :=
        le_trans hp1.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowW1 (by positivity)) hdW_nn) (by positivity))
      have hw0 : normThree R T (fun r ↦ duhamelOp wp0 r.1 r.2) ≤
          (1 + 2 * R * (2 : ℝ) ^ p) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * normFour R T dW *
            (T + R) ^ p :=
        le_trans hp0.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowW0 (by positivity)) hdW_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left
        (le_trans ha (by linarith only [hw1, hw0])) (by positivity)) hc_wp)
    have hb2 : normThree R T (fun r ↦ duhamelOp g₂ r.1 r.2) ≤ (1 / 8 : ℝ) * normFour R T dW := by
      have hs := zero_normThree_duhamelOp_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ 2 * cWp)
        hwpt_c hwpt_s
      have hlin : normThree R T (fun r ↦ duhamelOp wpt r.1 r.2) ≤
          (4 * R) * (ε ^ (p - 1) * M ^ (p - 1)) * normFour R T dW * (T + R) :=
        le_trans hm_u0t.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_u0t (by positivity)) hdW_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) hc_wpt)
    have hb3 : normThree R T (fun r ↦ duhamelOp g₃ r.1 r.2) ≤ (1 / 8 : ℝ) * normThree R T dU := by
      have hs := zero_normThree_duhamelOp_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ cUq)
        (huq1_c.add huq0_c) (zero_inLightConeOn_add' huq1_s huq0_s)
      have ha := zero_normThree_duhamelOp_le_add hRpos (le_of_lt hT) (huq1_c.add huq0_c)
        huq1_c huq0_c huq1_s huq0_s fun x t _ ↦ by
          simp only [Pi.add_apply]; rw [abs_of_nonneg (by dsimp only [uq1, uq0]; positivity)]
      have hu1 : normThree R T (fun r ↦ duhamelOp uq1 r.1 r.2) ≤
          (2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
            normThree R T dU * (T + R) ^ (q + 1) :=
        le_trans hp1.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowU1 (by positivity)) hdU_nn) (by positivity))
      have hu0 : normThree R T (fun r ↦ duhamelOp uq0 r.1 r.2) ≤
          (2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
            normThree R T dU * (T + R) ^ (q + 1) :=
        le_trans hp0.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowU0 (by positivity)) hdU_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left
        (le_trans ha (by linarith only [hu1, hu0])) (by positivity)) hc_uq)
    have hb4 : normThree R T (fun r ↦ duhamelOp g₄ r.1 r.2) ≤ (1 / 8 : ℝ) * normThree R T dU := by
      have hs := zero_normThree_duhamelOp_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ 2 * cUq)
        huqt_c huqt_s
      have hlin : normThree R T (fun r ↦ duhamelOp uqt r.1 r.2) ≤
          (4 * R) * (ε ^ (q - 1) * M ^ (q - 1)) * normThree R T dU * (T + R) :=
        le_trans hm_u0.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow_u0 (by positivity)) hdU_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) hc_uqt)
    linarith only [h4, hb1, hb2, hb3, hb4]
  have h_W : normFour R T dW' ≤ (1 / 4 : ℝ) * (normThree R T dU + normFour R T dW) := by
    rw [hdW'_eq]
    have h4 := zero_normFour_duhamelDt_le_sum4 hRpos (le_of_lt hT) zero_le_one hsrcD_c
      hg1_c hg2_c hg3_c hg4_c hg1_s hg2_s hg3_s hg4_s
      (fun _ ↦ by dsimp only [g₁, wp1, wp0]; positivity)
      (fun _ ↦ by dsimp only [g₂, wpt]; positivity)
      (fun _ ↦ by dsimp only [g₃, uq1, uq0]; positivity)
      (fun _ ↦ by dsimp only [g₄, uqt]; positivity)
      fun x t _ ↦ by rw [one_mul]; exact hsrcD_le (x, t)
    rw [one_mul] at h4
    have hb1 : normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2) ≤ (1 / 8 : ℝ) * normFour R T dW := by
      have hs := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ cWp)
        (hwp1_c.add hwp0_c) (zero_inLightConeOn_add' hwp1_s hwp0_s)
      have ha := zero_normFour_duhamelDt_le_add hRpos (le_of_lt hT) (hwp1_c.add hwp0_c)
        hwp1_c hwp0_c hwp1_s hwp0_s fun x t _ ↦ by
          simp only [Pi.add_apply]; rw [abs_of_nonneg (by dsimp only [wp1, wp0]; positivity)]
      have hw1 : normFour R T (fun r ↦ duhamelDt wp1 r.1 r.2) ≤
          (1 + 2 * R * (2 : ℝ) ^ p) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * normFour R T dW *
            (T + R) ^ p :=
        le_trans hp1.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h12R hpowW1 (Real.rpow_nonneg (normFour_nonneg R T W₁) _) (by positivity))
          hdW_nn) (by positivity))
      have hw0 : normFour R T (fun r ↦ duhamelDt wp0 r.1 r.2) ≤
          (1 + 2 * R * (2 : ℝ) ^ p) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * normFour R T dW *
            (T + R) ^ p :=
        le_trans hp0.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h12R hpowW0 (Real.rpow_nonneg (normFour_nonneg R T W₀) _) (by positivity))
          hdW_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left
        (le_trans ha (by linarith only [hw1, hw0])) (by positivity)) hc_wp)
    have hb2 : normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2) ≤ (1 / 8 : ℝ) * normFour R T dW := by
      have hs := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ 2 * cWp)
        hwpt_c hwpt_s
      have hlin : normFour R T (fun r ↦ duhamelDt wpt r.1 r.2) ≤
          (4 * R) * (ε ^ (p - 1) * M ^ (p - 1)) * normFour R T dW * (T + R) :=
        le_trans hm_u0t.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h24R hpow_u0t (Real.rpow_nonneg (normSupOn_nonneg T u0t) _) (by positivity))
          hdW_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) hc_wpt)
    have hb3 : normFour R T (fun r ↦ duhamelDt g₃ r.1 r.2) ≤ (1 / 8 : ℝ) * normThree R T dU := by
      have hs := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ cUq)
        (huq1_c.add huq0_c) (zero_inLightConeOn_add' huq1_s huq0_s)
      have ha := zero_normFour_duhamelDt_le_add hRpos (le_of_lt hT) (huq1_c.add huq0_c)
        huq1_c huq0_c huq1_s huq0_s fun x t _ ↦ by
          simp only [Pi.add_apply]; rw [abs_of_nonneg (by dsimp only [uq1, uq0]; positivity)]
      have hu1 : normFour R T (fun r ↦ duhamelDt uq1 r.1 r.2) ≤
          (2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
            normThree R T dU * (T + R) ^ (q + 1) :=
        le_trans hp1.2.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowU1 (by positivity)) hdU_nn) (by positivity))
      have hu0 : normFour R T (fun r ↦ duhamelDt uq0 r.1 r.2) ≤
          (2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
            normThree R T dU * (T + R) ^ (q + 1) :=
        le_trans hp0.2.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowU0 (by positivity)) hdU_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left
        (le_trans ha (by linarith only [hu1, hu0])) (by positivity)) hc_uq)
    have hb4 : normFour R T (fun r ↦ duhamelDt g₄ r.1 r.2) ≤ (1 / 8 : ℝ) * normThree R T dU := by
      have hs := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ 2 * cUq)
        huqt_c huqt_s
      have hlin : normFour R T (fun r ↦ duhamelDt uqt r.1 r.2) ≤
          (4 * R) * (ε ^ (q - 1) * M ^ (q - 1)) * normThree R T dU * (T + R) :=
        le_trans hm_u0.2.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h24R hpow_u0 (Real.rpow_nonneg (normSupOn_nonneg T u0) _) (by positivity))
          hdU_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) hc_uqt)
    linarith only [h4, hb1, hb2, hb3, hb4]
  have h_Ux : normThree R T dUx' ≤ (1 / 4 : ℝ) * (normThree R T dU + normFour R T dW) := by
    rw [hdUx'_eq]
    have hdx := zero_normThree_duhamelDx_le hRpos (le_of_lt hT) hsrcD_c hsrcD_s
    have h4 := zero_normThree_duhamelDt_le_sum4 hRpos (le_of_lt hT) hsrcD_c.abs
      hg1_c hg2_c hg3_c hg4_c hg1_s hg2_s hg3_s hg4_s
      (fun _ ↦ by dsimp only [g₁, wp1, wp0]; positivity)
      (fun _ ↦ by dsimp only [g₂, wpt]; positivity)
      (fun _ ↦ by dsimp only [g₃, uq1, uq0]; positivity)
      (fun _ ↦ by dsimp only [g₄, uqt]; positivity)
      fun x t _ ↦ by rw [abs_abs]; exact hsrcD_le (x, t)
    have hb1 : normThree R T (fun r ↦ duhamelDt g₁ r.1 r.2) ≤ (1 / 8 : ℝ) * normFour R T dW := by
      have hs := zero_normThree_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ cWp)
        (hwp1_c.add hwp0_c) (zero_inLightConeOn_add' hwp1_s hwp0_s)
      have ha := zero_normThree_duhamelDt_le_add hRpos (le_of_lt hT) (hwp1_c.add hwp0_c)
        hwp1_c hwp0_c hwp1_s hwp0_s fun x t _ ↦ by
          simp only [Pi.add_apply]; rw [abs_of_nonneg (by dsimp only [wp1, wp0]; positivity)]
      have hw1 : normThree R T (fun r ↦ duhamelDt wp1 r.1 r.2) ≤
          (1 + 2 * R * (2 : ℝ) ^ p) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * normFour R T dW *
            (T + R) ^ p :=
        le_trans hp1.2.2.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h12R hpowW1 (Real.rpow_nonneg (normFour_nonneg R T W₁) _) (by positivity))
          hdW_nn) (by positivity))
      have hw0 : normThree R T (fun r ↦ duhamelDt wp0 r.1 r.2) ≤
          (1 + 2 * R * (2 : ℝ) ^ p) *
            ((3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1))) * normFour R T dW *
            (T + R) ^ p :=
        le_trans hp0.2.2.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h12R hpowW0 (Real.rpow_nonneg (normFour_nonneg R T W₀) _) (by positivity))
          hdW_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left
        (le_trans ha (by linarith only [hw1, hw0])) (by positivity)) hc_wp)
    have hb2 : normThree R T (fun r ↦ duhamelDt g₂ r.1 r.2) ≤ (1 / 8 : ℝ) * normFour R T dW := by
      have hs := zero_normThree_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ 2 * cWp)
        hwpt_c hwpt_s
      have hlin : normThree R T (fun r ↦ duhamelDt wpt r.1 r.2) ≤
          (4 * R) * (ε ^ (p - 1) * M ^ (p - 1)) * normFour R T dW * (T + R) :=
        le_trans hm_u0t.2.2.2.2.1 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h24R hpow_u0t (Real.rpow_nonneg (normSupOn_nonneg T u0t) _) (by positivity))
          hdW_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) hc_wpt)
    have hb3 : normThree R T (fun r ↦ duhamelDt g₃ r.1 r.2) ≤ (1 / 8 : ℝ) * normThree R T dU := by
      have hs := zero_normThree_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ cUq)
        (huq1_c.add huq0_c) (zero_inLightConeOn_add' huq1_s huq0_s)
      have ha := zero_normThree_duhamelDt_le_add hRpos (le_of_lt hT) (huq1_c.add huq0_c)
        huq1_c huq0_c huq1_s huq0_s fun x t _ ↦ by
          simp only [Pi.add_apply]; rw [abs_of_nonneg (by dsimp only [uq1, uq0]; positivity)]
      have hu1 : normThree R T (fun r ↦ duhamelDt uq1 r.1 r.2) ≤
          (2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
            normThree R T dU * (T + R) ^ (q + 1) :=
        le_trans hp1.2.2.2.2.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowU1 (by positivity)) hdU_nn) (by positivity))
      have hu0 : normThree R T (fun r ↦ duhamelDt uq0 r.1 r.2) ≤
          (2 : ℝ) ^ q * ((3 : ℝ) ^ (q - 1) * N ^ (q - 1) * ε ^ (μ * (q - 1))) *
            normThree R T dU * (T + R) ^ (q + 1) :=
        le_trans hp0.2.2.2.2.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpowU0 (by positivity)) hdU_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left
        (le_trans ha (by linarith only [hu1, hu0])) (by positivity)) hc_uq)
    have hb4 : normThree R T (fun r ↦ duhamelDt g₄ r.1 r.2) ≤ (1 / 8 : ℝ) * normThree R T dU := by
      have hs := zero_normThree_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ 2 * cUq)
        huqt_c huqt_s
      have hlin : normThree R T (fun r ↦ duhamelDt uqt r.1 r.2) ≤
          (4 * R) * (ε ^ (q - 1) * M ^ (q - 1)) * normThree R T dU * (T + R) :=
        le_trans hm_u0.2.2.2.2.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul h24R hpow_u0 (Real.rpow_nonneg (normSupOn_nonneg T u0) _) (by positivity))
          hdU_nn) (by positivity))
      exact le_trans hs (le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) hc_uqt)
    linarith only [hdx, h4, hb1, hb2, hb3, hb4]
  exact ⟨h_U, h_W, h_Ux⟩

/-- Geometric `(1/2)^j` decay for consecutive differences of `zeroUSeq`, `zeroWSeq`, and
`zeroUxSeq` under the Section 5 lifespan bound. -/
theorem zero_diff_UW_Ux {A B p q R C ε T : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0) (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 < T)
    (hTR_bd : T + R ≤ (zeroK0 A B p q R C f g)⁻¹ *
      ε ^ (-(if p ≤ (q + 1) / 2 then p - 1
             else if p ≤ q then p * (q - 1) / (q + 1)
             else q * (q - 1) / (q + 1))))
    (h_norms : ∀ j : ℕ,
      normThree R T (zeroUSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normFour R T (zeroWSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normThree R T (zeroUxSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normFour R T (zeroWxSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q)) :
    ∃ D₁ ≥ 0, ∃ D₂ ≥ 0, ∀ j : ℕ,
      normThree R T (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z -
        zeroUSeq A B p q f g ε j z) ≤ D₁ * (1 / 2 : ℝ) ^ j ∧
      normFour R T (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z -
        zeroWSeq A B p q f g ε j z) ≤ D₁ * (1 / 2 : ℝ) ^ j ∧
      normThree R T (fun z ↦ zeroUxSeq A B p q f g ε (j + 1) z -
        zeroUxSeq A B p q f g ε j z) ≤ D₂ * (1 / 2 : ℝ) ^ j := by
  set M := zeroDataBound R f g
  set N := zeroN A B p q R f g
  set μ := min p q
  have hM : 1 ≤ M := one_le_zeroDataBound (by linarith) f g
  have hN : 1 ≤ N := one_le_zeroN A B p q R f g
  have hRpos : 0 < R := by linarith
  obtain ⟨_, _, hsm_3, _, _, hsm_6, _, hsm_8, _, hsm_10, _, _⟩ :=
    zero_scaled_smallness (f := f) (g := g) hA hB hp hq hR hC hε0 hε1 hT hTR_bd
  have hu0_ns : normSupOn T (fun r ↦ ε * freeWave f g r.1 r.2) ≤ ε * M := by
    simpa only [abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWave_le (by linarith) hf hg hsupp)
  have hu0t_ns : normSupOn T (fun r ↦ ε * freeWaveDt f g r.1 r.2) ≤ ε * M := by
    simpa only [abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWaveDt_le (by linarith) hf hg hsupp)
  have hstep := zero_diff_UW_Ux_step hA hB hp hq hR hf hg hsupp hg_zero hM hN hε0 hT
    hu0_ns hu0t_ns hsm_3 hsm_6 hsm_8 hsm_10 h_norms
  set D₁ : ℝ :=
    normThree R T (fun z ↦ zeroUSeq A B p q f g ε 1 z - zeroUSeq A B p q f g ε 0 z) +
      normFour R T (fun z ↦ zeroWSeq A B p q f g ε 1 z - zeroWSeq A B p q f g ε 0 z)
  have hD₁_nn : 0 ≤ D₁ := add_nonneg (normThree_nonneg R T _) (normFour_nonneg R T _)
  have hgeom : ∀ j : ℕ,
      normThree R T (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z - zeroUSeq A B p q f g ε j z) +
        normFour R T (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z - zeroWSeq A B p q f g ε j z) ≤
        D₁ * (1 / 2 : ℝ) ^ j := by
    intro j; induction j with
    | zero => simp [D₁]
    | succ j ih =>
      obtain ⟨h_U, h_W, _⟩ := hstep j
      calc _ ≤ (1 / 2 : ℝ) * (normThree R T (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z -
              zeroUSeq A B p q f g ε j z) +
            normFour R T (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z -
              zeroWSeq A B p q f g ε j z)) := by linarith
        _ ≤ (1 / 2 : ℝ) * (D₁ * (1 / 2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ = D₁ * (1 / 2 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  set D₂ : ℝ := max (6 * N * ε ^ μ) (D₁ / 2)
  have hD₂_nn : 0 ≤ D₂ := le_trans (by positivity : 0 ≤ 6 * N * ε ^ μ) (le_max_left _ _)
  refine ⟨D₁, hD₁_nn, D₂, hD₂_nn, fun j ↦ ?_⟩
  have hU_nn := normThree_nonneg R T
    (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z - zeroUSeq A B p q f g ε j z)
  have hW_nn := normFour_nonneg R T
    (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z - zeroWSeq A B p q f g ε j z)
  refine ⟨le_trans (le_add_of_nonneg_right hW_nn) (hgeom j),
    le_trans (le_add_of_nonneg_left hU_nn) (hgeom j), ?_⟩
  cases j with
  | zero =>
    obtain ⟨_, _, hUx0_c, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε 0
    obtain ⟨_, _, hUx1_c, _⟩ := zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε 1
    obtain ⟨_, _, hUx0_s, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε 0
    obtain ⟨_, _, hUx1_s, _⟩ :=
      zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε 1
    have hsub := zero_normThree_sub_le hRpos (le_of_lt hT) hUx1_c.continuousOn hUx1_s
      hUx0_c.continuousOn hUx0_s
    have hb1 := (h_norms 1).2.2.1
    have hb0 := (h_norms 0).2.2.1
    simp only [pow_zero, mul_one]
    exact le_trans hsub (le_trans (by linarith) (le_max_left (6 * N * ε ^ μ) (D₁ / 2)))
  | succ k =>
    have h_Ux := (hstep k).2.2
    calc normThree R T
          (fun z ↦ zeroUxSeq A B p q f g ε (k + 2) z - zeroUxSeq A B p q f g ε (k + 1) z)
        ≤ (1 / 4 : ℝ) * (normThree R T (fun z ↦ zeroUSeq A B p q f g ε (k + 1) z -
              zeroUSeq A B p q f g ε k z) +
            normFour R T (fun z ↦ zeroWSeq A B p q f g ε (k + 1) z -
              zeroWSeq A B p q f g ε k z)) := h_Ux
      _ ≤ (1 / 4 : ℝ) * (D₁ * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hgeom k) (by positivity)
      _ = (D₁ / 2) * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ D₂ * (1 / 2 : ℝ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma zero_diff_Wx_step {A B p q R ε T M N μ D₁ D₂ K₁ K₃ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (hε0 : 0 < ε) (hT : 0 < T)
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hK₁ : 0 ≤ K₁) (hK₃ : 0 ≤ K₃)
    (hu0_ns : normSupOn T (fun r ↦ ε * freeWave f g r.1 r.2) ≤ ε * M)
    (hu0t_ns : normSupOn T (fun r ↦ ε * freeWaveDt f g r.1 r.2) ≤ ε * M)
    (hsm_2 : 3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p *
      N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p) ≤ 1)
    (hsm_7 : 3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) *
      (ε ^ (p - 1) * (T + R)) ≤ 1)
    (hK₁_bd : ∀ {W₁ W₀ Wx₁ : ℝ × ℝ → ℝ},
      Continuous W₁ → InLightConeOn R T W₁ → Continuous W₀ → InLightConeOn R T W₀ →
      Continuous Wx₁ → InLightConeOn R T Wx₁ →
      normFour R T W₁ ≤ 3 * N * ε ^ μ → normFour R T W₀ ≤ 3 * N * ε ^ μ →
      normFour R T Wx₁ ≤ 3 * N * ε ^ μ →
      normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow p (W₁ z + ε * freeWaveDt f g z.1 z.2) -
          signedPow p (W₀ z + ε * freeWaveDt f g z.1 z.2)| *
          |Wx₁ z + ε * freeWaveDtx f g z.1 z.2|) r.1 r.2) ≤
        K₁ * (normFour R T (fun r ↦ W₁ r - W₀ r)) ^ min (p - 1) 1)
    (hK₃_bd : ∀ {U₁ U₀ Ux₁ : ℝ × ℝ → ℝ},
      Continuous U₁ → InLightConeOn R T U₁ → Continuous U₀ → InLightConeOn R T U₀ →
      Continuous Ux₁ → InLightConeOn R T Ux₁ →
      normThree R T U₁ ≤ 3 * N * ε ^ μ → normThree R T U₀ ≤ 3 * N * ε ^ μ →
      normThree R T Ux₁ ≤ 3 * N * ε ^ μ →
      normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow q (U₁ z + ε * freeWave f g z.1 z.2) -
          signedPow q (U₀ z + ε * freeWave f g z.1 z.2)| *
          |Ux₁ z + ε * freeWaveDx f g z.1 z.2|) r.1 r.2) ≤
        K₃ * (normThree R T (fun r ↦ U₁ r - U₀ r)) ^ min (q - 1) 1)
    (h_norms : ∀ j : ℕ,
      normThree R T (zeroUSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ ∧
      normFour R T (zeroWSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ ∧
      normThree R T (zeroUxSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ ∧
      normFour R T (zeroWxSeq A B p q f g ε j) ≤ 3 * N * ε ^ μ)
    (hdiff : ∀ j : ℕ,
      normThree R T (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z -
        zeroUSeq A B p q f g ε j z) ≤ D₁ * (1 / 2 : ℝ) ^ j ∧
      normFour R T (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z -
        zeroWSeq A B p q f g ε j z) ≤ D₁ * (1 / 2 : ℝ) ^ j ∧
      normThree R T (fun z ↦ zeroUxSeq A B p q f g ε (j + 1) z -
        zeroUxSeq A B p q f g ε j z) ≤ D₂ * (1 / 2 : ℝ) ^ j)
    (j : ℕ) :
    let α₀ := min (min (p - 1) (q - 1)) 1
    let K := (A * p) * K₁ * D₁ ^ min (p - 1) 1 + (B * q) * K₃ * D₁ ^ min (q - 1) 1 +
      (B * q * (2 : ℝ) ^ (q - 1)) *
        ((2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (T + R) ^ (q + 1) +
          (2 * R) * (ε * M) ^ (q - 1) * (T + R)) * D₂
    normFour R T (fun z ↦ zeroWxSeq A B p q f g ε (j + 2) z -
        zeroWxSeq A B p q f g ε (j + 1) z) ≤
      (4 / 9 : ℝ) * normFour R T (fun z ↦ zeroWxSeq A B p q f g ε (j + 1) z -
        zeroWxSeq A B p q f g ε j z) + K * ((1 / 2 : ℝ) ^ α₀) ^ j := by
  intro α₀ K
  have hRpos : 0 < R := by linarith
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  set w0 : ℝ × ℝ → ℝ := fun r ↦ freeWaveDt f g r.1 r.2
  set w0x : ℝ × ℝ → ℝ := fun r ↦ freeWaveDtx f g r.1 r.2
  set u0_b : ℝ × ℝ → ℝ := fun r ↦ freeWave f g r.1 r.2
  set u0x_b : ℝ × ℝ → ℝ := fun r ↦ freeWaveDx f g r.1 r.2
  set u0 : ℝ × ℝ → ℝ := fun r ↦ ε * u0_b r
  set u0t : ℝ × ℝ → ℝ := fun r ↦ ε * w0 r
  set u0x : ℝ × ℝ → ℝ := fun r ↦ ε * u0x_b r
  set u0tx : ℝ × ℝ → ℝ := fun r ↦ ε * w0x r
  have hw0_c : Continuous w0 := continuous_freeWaveDt hf1 hg.continuous
  have hw0x_c : Continuous w0x := continuous_freeWaveDtx hf hg
  have hu0b_c : Continuous u0_b := continuous_freeWave hf.continuous hg.continuous
  have hu0xb_c : Continuous u0x_b := continuous_freeWaveDx hf1 hg.continuous
  have hu0_c : Continuous u0 := continuous_const.mul hu0b_c
  have hu0t_c : Continuous u0t := continuous_const.mul hw0_c
  have hu0x_c : Continuous u0x := continuous_const.mul hu0xb_c
  have hu0tx_c : Continuous u0tx := continuous_const.mul hw0x_c
  have hu0_ext : InExteriorConeOn R T u0 :=
    zero_inExteriorConeOn_smul ε
      (zero_freeWave_inExteriorConeOn (by linarith) hf hg hsupp hg_zero)
  have hu0t_ext : InExteriorConeOn R T u0t :=
    zero_inExteriorConeOn_smul ε (zero_freeWaveDt_inExteriorConeOn hf hg hsupp)
  set U₁ := zeroUSeq A B p q f g ε (j + 1)
  set U₀ := zeroUSeq A B p q f g ε j
  set W₁ := zeroWSeq A B p q f g ε (j + 1)
  set W₀ := zeroWSeq A B p q f g ε j
  set Ux₁ := zeroUxSeq A B p q f g ε (j + 1)
  set Ux₀ := zeroUxSeq A B p q f g ε j
  set Wx₁ := zeroWxSeq A B p q f g ε (j + 1)
  set Wx₀ := zeroWxSeq A B p q f g ε j
  set dUx := fun z ↦ Ux₁ z - Ux₀ z
  set dWx := fun z ↦ Wx₁ z - Wx₀ z
  obtain ⟨hU1_c, hW1_c, hUx1_c, hWx1_c⟩ :=
    zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε (j + 1)
  obtain ⟨hU0_c, hW0_c, hUx0_c, hWx0_c⟩ :=
    zeroPicard_continuous (A := A) (B := B) hp hq hf hg ε j
  obtain ⟨hU1_s, hW1_s, hUx1_s, hWx1_s⟩ :=
    zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε (j + 1)
  obtain ⟨hU0_s, hW0_s, hUx0_s, hWx0_s⟩ :=
    zeroPicard_inLightConeOn (A := A) (B := B) (T := T) hp hq (by linarith) hsupp ε j
  have hU1_c : Continuous U₁ := hU1_c
  have hW1_c : Continuous W₁ := hW1_c
  have hUx1_c : Continuous Ux₁ := hUx1_c
  have hWx1_c : Continuous Wx₁ := hWx1_c
  have hU0_c : Continuous U₀ := hU0_c
  have hW0_c : Continuous W₀ := hW0_c
  have hUx0_c : Continuous Ux₀ := hUx0_c
  have hWx0_c : Continuous Wx₀ := hWx0_c
  have hU1_s : InLightConeOn R T U₁ := hU1_s
  have hW1_s : InLightConeOn R T W₁ := hW1_s
  have hUx1_s : InLightConeOn R T Ux₁ := hUx1_s
  have hWx1_s : InLightConeOn R T Wx₁ := hWx1_s
  have hU0_s : InLightConeOn R T U₀ := hU0_s
  have hW0_s : InLightConeOn R T W₀ := hW0_s
  have hUx0_s : InLightConeOn R T Ux₀ := hUx0_s
  have hWx0_s : InLightConeOn R T Wx₀ := hWx0_s
  have hdUx_c : Continuous dUx := hUx1_c.sub hUx0_c
  have hdWx_c : Continuous dWx := hWx1_c.sub hWx0_c
  have hdUx_s : InLightConeOn R T dUx := zero_inLightConeOn_sub' hUx1_s hUx0_s
  have hdWx_s : InLightConeOn R T dWx := zero_inLightConeOn_sub' hWx1_s hWx0_s
  set f1 : ℝ × ℝ → ℝ := fun z ↦
    A * p * signedPow p (W₁ z + u0t z) * (Wx₁ z + u0tx z) +
      B * q * signedPow q (U₁ z + u0 z) * (Ux₁ z + u0x z)
  set f0 : ℝ × ℝ → ℝ := fun z ↦
    A * p * signedPow p (W₀ z + u0t z) * (Wx₀ z + u0tx z) +
      B * q * signedPow q (U₀ z + u0 z) * (Ux₀ z + u0x z)
  set srcXD : ℝ × ℝ → ℝ := fun z ↦ f1 z - f0 z
  have hf1_c : Continuous f1 :=
    ((continuous_const.mul ((continuous_signedPow hp).comp (hW1_c.add hu0t_c))).mul
      (hWx1_c.add hu0tx_c)).add
      ((continuous_const.mul ((continuous_signedPow hq).comp (hU1_c.add hu0_c))).mul
        (hUx1_c.add hu0x_c))
  have hf0_c : Continuous f0 :=
    ((continuous_const.mul ((continuous_signedPow hp).comp (hW0_c.add hu0t_c))).mul
      (hWx0_c.add hu0tx_c)).add
      ((continuous_const.mul ((continuous_signedPow hq).comp (hU0_c.add hu0_c))).mul
        (hUx0_c.add hu0x_c))
  have hsrcXD_c : Continuous srcXD := hf1_c.sub hf0_c
  set g₁ : ℝ × ℝ → ℝ := fun z ↦
    (A * p) * (|signedPow p (W₁ z + u0t z) - signedPow p (W₀ z + u0t z)| * |Wx₁ z + u0tx z|)
  set g₂ : ℝ × ℝ → ℝ := fun z ↦
    (B * q) * (|signedPow q (U₁ z + u0 z) - signedPow q (U₀ z + u0 z)| * |Ux₁ z + u0x z|)
  set g₃ : ℝ × ℝ → ℝ := fun z ↦ (B * q) * (|signedPow q (U₀ z + u0 z)| * |dUx z|)
  set g₄ : ℝ × ℝ → ℝ := fun z ↦ (A * p) * (|signedPow p (W₀ z + u0t z)| * |dWx z|)
  have hg1_c : Continuous g₁ := continuous_const.mul
    ((((continuous_signedPow hp).comp (hW1_c.add hu0t_c)).sub
      ((continuous_signedPow hp).comp (hW0_c.add hu0t_c))).abs.mul (hWx1_c.add hu0tx_c).abs)
  have hg2_c : Continuous g₂ := continuous_const.mul
    ((((continuous_signedPow hq).comp (hU1_c.add hu0_c)).sub
      ((continuous_signedPow hq).comp (hU0_c.add hu0_c))).abs.mul (hUx1_c.add hu0x_c).abs)
  have hg3_c : Continuous g₃ := continuous_const.mul
    (((continuous_signedPow hq).comp (hU0_c.add hu0_c)).abs.mul hdUx_c.abs)
  have hg4_c : Continuous g₄ := continuous_const.mul
    (((continuous_signedPow hp).comp (hW0_c.add hu0t_c)).abs.mul hdWx_c.abs)
  have hg1_s : InLightConeOn R T g₁ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    dsimp only [g₁]
    rw [inLightConeOn_iff.mp hW1_s x t ht hgt, inLightConeOn_iff.mp hW0_s x t ht hgt, sub_self,
      abs_zero, zero_mul, mul_zero]
  have hg2_s : InLightConeOn R T g₂ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    dsimp only [g₂]
    rw [inLightConeOn_iff.mp hU1_s x t ht hgt, inLightConeOn_iff.mp hU0_s x t ht hgt, sub_self,
      abs_zero, zero_mul, mul_zero]
  have hg3_s : InLightConeOn R T g₃ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    dsimp only [g₃]; rw [inLightConeOn_iff.mp hdUx_s x t ht hgt, abs_zero, mul_zero, mul_zero]
  have hg4_s : InLightConeOn R T g₄ := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
    dsimp only [g₄]; rw [inLightConeOn_iff.mp hdWx_s x t ht hgt, abs_zero, mul_zero, mul_zero]
  have hsrc_le : ∀ x t, t ∈ Icc (0 : ℝ) T →
      |srcXD (x, t)| ≤ g₁ (x, t) + g₂ (x, t) + g₃ (x, t) + g₄ (x, t) := fun x t _ ↦ by
    have hsplit : srcXD (x, t) =
        (A * p) * ((signedPow p (W₁ (x, t) + u0t (x, t)) - signedPow p (W₀ (x, t) + u0t (x, t))) *
            (Wx₁ (x, t) + u0tx (x, t)) +
          signedPow p (W₀ (x, t) + u0t (x, t)) * dWx (x, t)) +
        (B * q) * ((signedPow q (U₁ (x, t) + u0 (x, t)) - signedPow q (U₀ (x, t) + u0 (x, t))) *
            (Ux₁ (x, t) + u0x (x, t)) +
          signedPow q (U₀ (x, t) + u0 (x, t)) * dUx (x, t)) := by
      dsimp only [srcXD, f1, f0, dWx, dUx]; ring
    rw [hsplit]
    have htri := abs_add_le
      ((A * p) * ((signedPow p (W₁ (x, t) + u0t (x, t)) - signedPow p (W₀ (x, t) + u0t (x, t))) *
          (Wx₁ (x, t) + u0tx (x, t)) +
        signedPow p (W₀ (x, t) + u0t (x, t)) * dWx (x, t)))
      ((B * q) * ((signedPow q (U₁ (x, t) + u0 (x, t)) - signedPow q (U₀ (x, t) + u0 (x, t))) *
          (Ux₁ (x, t) + u0x (x, t)) +
        signedPow q (U₀ (x, t) + u0 (x, t)) * dUx (x, t)))
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hA, abs_of_pos (by linarith : 0 < p),
      abs_of_pos hB, abs_of_pos (by linarith : 0 < q)] at htri
    have hp_a : (A * p) * |(signedPow p (W₁ (x, t) + u0t (x, t)) -
        signedPow p (W₀ (x, t) + u0t (x, t))) * (Wx₁ (x, t) + u0tx (x, t)) +
        signedPow p (W₀ (x, t) + u0t (x, t)) * dWx (x, t)| ≤
        (A * p) * (|signedPow p (W₁ (x, t) + u0t (x, t)) -
          signedPow p (W₀ (x, t) + u0t (x, t))| * |Wx₁ (x, t) + u0tx (x, t)| +
          |signedPow p (W₀ (x, t) + u0t (x, t))| * |dWx (x, t)|) := by
      refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) ?_) (by positivity)
      rw [abs_mul, abs_mul]
    have hq_a : (B * q) * |(signedPow q (U₁ (x, t) + u0 (x, t)) -
        signedPow q (U₀ (x, t) + u0 (x, t))) * (Ux₁ (x, t) + u0x (x, t)) +
        signedPow q (U₀ (x, t) + u0 (x, t)) * dUx (x, t)| ≤
        (B * q) * (|signedPow q (U₁ (x, t) + u0 (x, t)) -
          signedPow q (U₀ (x, t) + u0 (x, t))| * |Ux₁ (x, t) + u0x (x, t)| +
          |signedPow q (U₀ (x, t) + u0 (x, t))| * |dUx (x, t)|) := by
      refine mul_le_mul_of_nonneg_left (le_trans (abs_add_le _ _) ?_) (by positivity)
      rw [abs_mul, abs_mul]
    dsimp only [g₁, g₂, g₃, g₄]
    linarith only [htri, hp_a, hq_a]
  have h4 := zero_normFour_duhamelDt_le_sum4 hRpos (le_of_lt hT) zero_le_one hsrcXD_c
    hg1_c hg2_c hg3_c hg4_c hg1_s hg2_s hg3_s hg4_s
    (fun _ ↦ by dsimp only [g₁]; positivity) (fun _ ↦ by dsimp only [g₂]; positivity)
    (fun _ ↦ by dsimp only [g₃]; positivity) (fun _ ↦ by dsimp only [g₄]; positivity)
    fun x t ht ↦ by rw [one_mul]; exact hsrc_le x t ht
  rw [one_mul] at h4
  have hα_lep : α₀ ≤ min (p - 1) 1 := le_min (le_trans (min_le_left _ _) (min_le_left _ _))
    (min_le_right _ _)
  have hα_leq : α₀ ≤ min (q - 1) 1 := le_min (le_trans (min_le_left _ _) (min_le_right _ _))
    (min_le_right _ _)
  have hα_le1 : α₀ ≤ 1 := min_le_right _ _
  have hb1 : normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2) ≤
      (A * p) * K₁ * D₁ ^ min (p - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j := by
    set h := fun z ↦ |signedPow p (W₁ z + u0t z) - signedPow p (W₀ z + u0t z)| *
      |Wx₁ z + u0tx z|
    have hh_c : Continuous h :=
      (((continuous_signedPow hp).comp (hW1_c.add hu0t_c)).sub
        ((continuous_signedPow hp).comp (hW0_c.add hu0t_c))).abs.mul (hWx1_c.add hu0tx_c).abs
    have hh_s : InLightConeOn R T h := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [h]
      rw [inLightConeOn_iff.mp hW1_s x t ht hgt, inLightConeOn_iff.mp hW0_s x t ht hgt, sub_self,
        abs_zero, zero_mul]
    have hs := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ A * p)
      hh_c hh_s
    have hk := hK₁_bd hW1_c hW1_s hW0_c hW0_s hWx1_c hWx1_s
      (h_norms (j + 1)).2.1 (h_norms j).2.1 (h_norms (j + 1)).2.2.2
    have hrpow : (normFour R T (fun r ↦ W₁ r - W₀ r)) ^ min (p - 1) 1 ≤
        D₁ ^ min (p - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j :=
      le_trans (Real.rpow_le_rpow (normFour_nonneg R T _) (hdiff j).2.1 (by positivity))
        (zero_half_rpow_pow_le hD₁ hα_lep j)
    calc normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2)
        ≤ (A * p) * normFour R T (fun r ↦ duhamelDt h r.1 r.2) := hs
      _ ≤ (A * p) * (K₁ * (normFour R T (fun r ↦ W₁ r - W₀ r)) ^ min (p - 1) 1) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ (A * p) * (K₁ * (D₁ ^ min (p - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j)) := by gcongr
      _ = (A * p) * K₁ * D₁ ^ min (p - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j := by ring
  have hb2 : normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2) ≤
      (B * q) * K₃ * D₁ ^ min (q - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j := by
    set h := fun z ↦ |signedPow q (U₁ z + u0 z) - signedPow q (U₀ z + u0 z)| * |Ux₁ z + u0x z|
    have hh_c : Continuous h :=
      (((continuous_signedPow hq).comp (hU1_c.add hu0_c)).sub
        ((continuous_signedPow hq).comp (hU0_c.add hu0_c))).abs.mul (hUx1_c.add hu0x_c).abs
    have hh_s : InLightConeOn R T h := inLightConeOn_iff.mpr fun x t ht hgt ↦ by
      dsimp only [h]
      rw [inLightConeOn_iff.mp hU1_s x t ht hgt, inLightConeOn_iff.mp hU0_s x t ht hgt, sub_self,
        abs_zero, zero_mul]
    have hs := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ B * q)
      hh_c hh_s
    have hk := hK₃_bd hU1_c hU1_s hU0_c hU0_s hUx1_c hUx1_s
      (h_norms (j + 1)).1 (h_norms j).1 (h_norms (j + 1)).2.2.1
    have hrpow : (normThree R T (fun r ↦ U₁ r - U₀ r)) ^ min (q - 1) 1 ≤
        D₁ ^ min (q - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j :=
      le_trans (Real.rpow_le_rpow (normThree_nonneg R T _) (hdiff j).1 (by positivity))
        (zero_half_rpow_pow_le hD₁ hα_leq j)
    calc normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2)
        ≤ (B * q) * normFour R T (fun r ↦ duhamelDt h r.1 r.2) := hs
      _ ≤ (B * q) * (K₃ * (normThree R T (fun r ↦ U₁ r - U₀ r)) ^ min (q - 1) 1) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ ≤ (B * q) * (K₃ * (D₁ ^ min (q - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j)) := by gcongr
      _ = (B * q) * K₃ * D₁ ^ min (q - 1) 1 * ((1 / 2 : ℝ) ^ α₀) ^ j := by ring
  have hb3 : normFour R T (fun r ↦ duhamelDt g₃ r.1 r.2) ≤
      (B * q * (2 : ℝ) ^ (q - 1)) *
        ((2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (T + R) ^ (q + 1) +
          (2 * R) * (ε * M) ^ (q - 1) * (T + R)) * D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j := by
    set h3a : ℝ × ℝ → ℝ := fun z ↦ |U₀ z| ^ (q - 1) * |dUx z|
    set h3b : ℝ × ℝ → ℝ := fun z ↦ |u0 z| ^ (q - 1) * |dUx z|
    set h3s : ℝ × ℝ → ℝ := fun z ↦ (2 : ℝ) ^ (q - 1) * (h3a z + h3b z)
    have hh3a_c : Continuous h3a :=
      (hU0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdUx_c.abs
    have hh3b_c : Continuous h3b :=
      (hu0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdUx_c.abs
    have hh3a_s : InLightConeOn R T h3a := zero_inLightConeOn_abs_mul hdUx_s
    have hh3b_s : InLightConeOn R T h3b := zero_inLightConeOn_abs_mul hdUx_s
    have hh3s_c : Continuous h3s := continuous_const.mul (hh3a_c.add hh3b_c)
    have hh3s_s : InLightConeOn R T h3s :=
      zero_inLightConeOn_smul' _ (zero_inLightConeOn_add' hh3a_s hh3b_s)
    have hh3_c : Continuous (fun z ↦ |signedPow q (U₀ z + u0 z)| * |dUx z|) :=
      ((continuous_signedPow hq).comp (hU0_c.add hu0_c)).abs.mul hdUx_c.abs
    have hh3_s : InLightConeOn R T (fun z ↦ |signedPow q (U₀ z + u0 z)| * |dUx z|) :=
      inLightConeOn_iff.mpr fun x t ht hgt ↦ by
        rw [inLightConeOn_iff.mp hdUx_s x t ht hgt, abs_zero, mul_zero]
    have hs1 := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ B * q)
      hh3_c hh3_s
    have hs2 : normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow q (U₀ z + u0 z)| * |dUx z|) r.1 r.2) ≤
        normFour R T (fun r ↦ duhamelDt h3s r.1 r.2) := by
      refine zero_normFour_mono_abs hRpos (le_of_lt hT) (continuous_duhamelDt hh3s_c).continuousOn
        (duhamelDt_inLightConeOn hh3s_s) fun x t ht ↦ ?_
      rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ by positivity),
        abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ by dsimp only [h3s, h3a, h3b]; positivity)]
      refine duhamelDt_mono hh3_c hh3s_c ht.1 fun y s _ ↦ ?_
      have hsub := zero_abs_add_rpow_le (x := U₀ (y, s)) (y := u0 (y, s)) (by linarith : 0 ≤ q - 1)
      rw [abs_signedPow]
      have hm := mul_le_mul_of_nonneg_right hsub (abs_nonneg (dUx (y, s)))
      dsimp only [h3s, h3a, h3b]; linarith
    have hs3 : normFour R T (fun r ↦ duhamelDt h3s r.1 r.2) ≤
        (2 : ℝ) ^ (q - 1) * (normFour R T (fun r ↦ duhamelDt h3a r.1 r.2) +
          normFour R T (fun r ↦ duhamelDt h3b r.1 r.2)) := by
      refine le_trans (zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT)
        (by positivity : 0 ≤ (2 : ℝ) ^ (q - 1)) (hh3a_c.add hh3b_c)
        (zero_inLightConeOn_add' hh3a_s hh3b_s))
        (mul_le_mul_of_nonneg_left (zero_normFour_duhamelDt_le_add hRpos (le_of_lt hT)
          (hh3a_c.add hh3b_c) hh3a_c hh3b_c hh3a_s hh3b_s
          fun x t _ ↦ by rw [abs_of_nonneg (by dsimp only [h3a, h3b]; positivity)])
          (by positivity))
    have hpair := (prop_apriori_zero_pair hp hq hR hT hU0_c.continuousOn hU0_s hdUx_c.continuousOn
      hdUx_s hW0_c.continuousOn hW0_s hW0_c.continuousOn hW0_s).2.2.2.1
    have hlin := (prop_apriori_linear_m1 hp hq hR hT hdUx_c.continuousOn hdUx_s
      hdWx_c.continuousOn hdWx_s hu0_c.continuousOn hu0_ext).2.2.2.1
    have hdux_nn := normThree_nonneg R T dUx
    have hdux_bd : normThree R T dUx ≤ D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j :=
      le_trans (hdiff j).2.2 (mul_le_mul_of_nonneg_left (zero_half_pow_le_rpow hα_le1 j) hD₂)
    have hU0_bd : (normThree R T U₀) ^ (q - 1) ≤ (3 * N * ε ^ μ) ^ (q - 1) :=
      Real.rpow_le_rpow (normThree_nonneg R T U₀) (h_norms j).1 (by linarith)
    have hu0_bd : (normSupOn T u0) ^ (q - 1) ≤ (ε * M) ^ (q - 1) :=
      Real.rpow_le_rpow (normSupOn_nonneg T u0) hu0_ns (by linarith)
    have ha_bd : normFour R T (fun r ↦ duhamelDt h3a r.1 r.2) ≤
        ((2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (T + R) ^ (q + 1)) *
          (D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j) := by
      calc normFour R T (fun r ↦ duhamelDt h3a r.1 r.2)
          ≤ (2 : ℝ) ^ q * (normThree R T U₀) ^ (q - 1) * normThree R T dUx *
              (T + R) ^ (q + 1) := hpair
        _ ≤ (2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j) *
              (T + R) ^ (q + 1) := by gcongr
        _ = _ := by ring
    have hb_bd : normFour R T (fun r ↦ duhamelDt h3b r.1 r.2) ≤
        ((2 * R) * (ε * M) ^ (q - 1) * (T + R)) * (D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j) := by
      calc normFour R T (fun r ↦ duhamelDt h3b r.1 r.2)
          ≤ (2 * R) * (normSupOn T u0) ^ (q - 1) * normThree R T dUx * (T + R) := hlin
        _ ≤ (2 * R) * (ε * M) ^ (q - 1) * (D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j) * (T + R) := by gcongr
        _ = _ := by ring
    calc normFour R T (fun r ↦ duhamelDt g₃ r.1 r.2)
        ≤ (B * q) * ((2 : ℝ) ^ (q - 1) * (normFour R T (fun r ↦ duhamelDt h3a r.1 r.2) +
            normFour R T (fun r ↦ duhamelDt h3b r.1 r.2))) :=
          le_trans hs1 (mul_le_mul_of_nonneg_left (le_trans hs2 hs3) (by positivity))
      _ ≤ (B * q) * ((2 : ℝ) ^ (q - 1) *
            (((2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (T + R) ^ (q + 1)) *
                (D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j) +
              ((2 * R) * (ε * M) ^ (q - 1) * (T + R)) *
                (D₂ * ((1 / 2 : ℝ) ^ α₀) ^ j))) := by gcongr
      _ = _ := by ring
  have hb4 : normFour R T (fun r ↦ duhamelDt g₄ r.1 r.2) ≤ (4 / 9 : ℝ) * normFour R T dWx := by
    set h4a : ℝ × ℝ → ℝ := fun z ↦ |W₀ z| ^ (p - 1) * |dWx z|
    set h4b : ℝ × ℝ → ℝ := fun z ↦ |u0t z| ^ (p - 1) * |dWx z|
    set h4s : ℝ × ℝ → ℝ := fun z ↦ (2 : ℝ) ^ (p - 1) * (h4a z + h4b z)
    have hh4a_c : Continuous h4a :=
      (hW0_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdWx_c.abs
    have hh4b_c : Continuous h4b :=
      (hu0t_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)).mul hdWx_c.abs
    have hh4a_s : InLightConeOn R T h4a := zero_inLightConeOn_abs_mul hdWx_s
    have hh4b_s : InLightConeOn R T h4b := zero_inLightConeOn_abs_mul hdWx_s
    have hh4s_c : Continuous h4s := continuous_const.mul (hh4a_c.add hh4b_c)
    have hh4s_s : InLightConeOn R T h4s :=
      zero_inLightConeOn_smul' _ (zero_inLightConeOn_add' hh4a_s hh4b_s)
    have hh4_c : Continuous (fun z ↦ |signedPow p (W₀ z + u0t z)| * |dWx z|) :=
      ((continuous_signedPow hp).comp (hW0_c.add hu0t_c)).abs.mul hdWx_c.abs
    have hh4_s : InLightConeOn R T (fun z ↦ |signedPow p (W₀ z + u0t z)| * |dWx z|) :=
      inLightConeOn_iff.mpr fun x t ht hgt ↦ by
        rw [inLightConeOn_iff.mp hdWx_s x t ht hgt, abs_zero, mul_zero]
    have hs1 := zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT) (by positivity : 0 ≤ A * p)
      hh4_c hh4_s
    have hs2 : normFour R T (fun r ↦ duhamelDt (fun z ↦
        |signedPow p (W₀ z + u0t z)| * |dWx z|) r.1 r.2) ≤
        normFour R T (fun r ↦ duhamelDt h4s r.1 r.2) := by
      refine zero_normFour_mono_abs hRpos (le_of_lt hT) (continuous_duhamelDt hh4s_c).continuousOn
        (duhamelDt_inLightConeOn hh4s_s) fun x t ht ↦ ?_
      rw [abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ by positivity),
        abs_of_nonneg (duhamelDt_nonneg ht.1 fun _ _ _ ↦ by dsimp only [h4s, h4a, h4b]; positivity)]
      refine duhamelDt_mono hh4_c hh4s_c ht.1 fun y s _ ↦ ?_
      have hsub := zero_abs_add_rpow_le (x := W₀ (y, s)) (y := u0t (y, s)) (by linarith : 0 ≤ p - 1)
      rw [abs_signedPow]
      have hm := mul_le_mul_of_nonneg_right hsub (abs_nonneg (dWx (y, s)))
      dsimp only [h4s, h4a, h4b]; linarith
    have hs3 : normFour R T (fun r ↦ duhamelDt h4s r.1 r.2) ≤
        (2 : ℝ) ^ (p - 1) * (normFour R T (fun r ↦ duhamelDt h4a r.1 r.2) +
          normFour R T (fun r ↦ duhamelDt h4b r.1 r.2)) := by
      refine le_trans (zero_normFour_duhamelDt_smul_le hRpos (le_of_lt hT)
        (by positivity : 0 ≤ (2 : ℝ) ^ (p - 1)) (hh4a_c.add hh4b_c)
        (zero_inLightConeOn_add' hh4a_s hh4b_s))
        (mul_le_mul_of_nonneg_left (zero_normFour_duhamelDt_le_add hRpos (le_of_lt hT)
          (hh4a_c.add hh4b_c) hh4a_c hh4b_c hh4a_s hh4b_s
          fun x t _ ↦ by rw [abs_of_nonneg (by dsimp only [h4a, h4b]; positivity)])
          (by positivity))
    have hpair := (prop_apriori_zero_pair hp hq hR hT hU0_c.continuousOn hU0_s hU0_c.continuousOn
      hU0_s hW0_c.continuousOn hW0_s hdWx_c.continuousOn hdWx_s).2.2.1
    have hlin := (prop_apriori_linear_m1 hp hq hR hT hdUx_c.continuousOn hdUx_s
      hdWx_c.continuousOn hdWx_s hu0t_c.continuousOn hu0t_ext).2.2.1
    have hW0_bd : (normFour R T W₀) ^ (p - 1) ≤
        (3 : ℝ) ^ (p - 1) * N ^ (p - 1) * ε ^ (μ * (p - 1)) := by
      have h1 : (normFour R T W₀) ^ (p - 1) ≤ (3 * N * ε ^ μ) ^ (p - 1) :=
        Real.rpow_le_rpow (normFour_nonneg R T W₀) (h_norms j).2.1 (by linarith)
      rwa [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (le_of_lt hε0)] at h1
    have h3p : (3 : ℝ) ^ (p - 1) ≤ (3 : ℝ) ^ p :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hW0_bd' : (normFour R T W₀) ^ (p - 1) ≤
        (3 : ℝ) ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1)) :=
      le_trans hW0_bd (by gcongr)
    have hu0t_bd : (normSupOn T u0t) ^ (p - 1) ≤ ε ^ (p - 1) * M ^ (p - 1) := by
      have h1 : (normSupOn T u0t) ^ (p - 1) ≤ (ε * M) ^ (p - 1) :=
        Real.rpow_le_rpow (normSupOn_nonneg T u0t) hu0t_ns (by linarith)
      rwa [Real.mul_rpow (le_of_lt hε0) (by linarith)] at h1
    have ha_bd : (A * p * (2 : ℝ) ^ (p - 1)) * normFour R T (fun r ↦ duhamelDt h4a r.1 r.2) ≤
        (1 / 3 : ℝ) * normFour R T dWx := by
      have hdwx_nn := normFour_nonneg R T dWx
      have hle : normFour R T (fun r ↦ duhamelDt h4a r.1 r.2) ≤
          (1 + R * (2 : ℝ) ^ p) * ((3 : ℝ) ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1))) *
            normFour R T dWx * (T + R) ^ p := by
        refine le_trans hpair (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hW0_bd' (by positivity)) hdwx_nn) (by positivity))
      calc (A * p * (2 : ℝ) ^ (p - 1)) * normFour R T (fun r ↦ duhamelDt h4a r.1 r.2)
          ≤ (A * p * (2 : ℝ) ^ (p - 1)) * ((1 + R * (2 : ℝ) ^ p) *
              ((3 : ℝ) ^ p * N ^ (p - 1) * ε ^ (μ * (p - 1))) *
              normFour R T dWx * (T + R) ^ p) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (1 / 3 : ℝ) * (3 * (A * p * (2 : ℝ) ^ (p - 1) * (1 + R * 2 ^ p) * (3 : ℝ) ^ p *
              N ^ (p - 1)) * (ε ^ (μ * (p - 1)) * (T + R) ^ p)) * normFour R T dWx := by ring
        _ ≤ (1 / 3 : ℝ) * 1 * normFour R T dWx := by gcongr
        _ = (1 / 3 : ℝ) * normFour R T dWx := by ring
    have hb_bd : (A * p * (2 : ℝ) ^ (p - 1)) * normFour R T (fun r ↦ duhamelDt h4b r.1 r.2) ≤
        (1 / 9 : ℝ) * normFour R T dWx := by
      have hdwx_nn := normFour_nonneg R T dWx
      have hle : normFour R T (fun r ↦ duhamelDt h4b r.1 r.2) ≤
          (2 * R) * (ε ^ (p - 1) * M ^ (p - 1)) * normFour R T dWx * (T + R) := by
        refine le_trans hlin (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hu0t_bd (by positivity)) hdwx_nn) (by positivity))
      calc (A * p * (2 : ℝ) ^ (p - 1)) * normFour R T (fun r ↦ duhamelDt h4b r.1 r.2)
          ≤ (A * p * (2 : ℝ) ^ (p - 1)) *
              ((2 * R) * (ε ^ (p - 1) * M ^ (p - 1)) * normFour R T dWx * (T + R)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = (1 / 9 : ℝ) * (3 * (A * p * (2 : ℝ) ^ (p - 1) * (2 * R) * M ^ (p - 1) * 3) *
              (ε ^ (p - 1) * (T + R))) * normFour R T dWx := by ring
        _ ≤ (1 / 9 : ℝ) * 1 * normFour R T dWx := by gcongr
        _ = (1 / 9 : ℝ) * normFour R T dWx := by ring
    calc normFour R T (fun r ↦ duhamelDt g₄ r.1 r.2)
        ≤ (A * p * (2 : ℝ) ^ (p - 1)) * normFour R T (fun r ↦ duhamelDt h4a r.1 r.2) +
            (A * p * (2 : ℝ) ^ (p - 1)) * normFour R T (fun r ↦ duhamelDt h4b r.1 r.2) := by
          have := le_trans hs1 (mul_le_mul_of_nonneg_left (le_trans hs2 hs3) (by positivity))
          linarith only [this]
      _ ≤ (1 / 3 : ℝ) * normFour R T dWx + (1 / 9 : ℝ) * normFour R T dWx :=
          add_le_add ha_bd hb_bd
      _ = (4 / 9 : ℝ) * normFour R T dWx := by ring
  have hwx_eq : (fun z ↦ zeroWxSeq A B p q f g ε (j + 2) z -
        zeroWxSeq A B p q f g ε (j + 1) z) = fun r ↦ duhamelDt srcXD r.1 r.2 := by
    ext r; rw [zeroWxSeq_succ, zeroWxSeq_succ, duhamelDt_sub hf1_c hf0_c]
  rw [hwx_eq]
  calc normFour R T (fun r ↦ duhamelDt srcXD r.1 r.2)
      ≤ normFour R T (fun r ↦ duhamelDt g₁ r.1 r.2) +
          normFour R T (fun r ↦ duhamelDt g₂ r.1 r.2) +
          normFour R T (fun r ↦ duhamelDt g₃ r.1 r.2) +
          normFour R T (fun r ↦ duhamelDt g₄ r.1 r.2) := h4
    _ ≤ (4 / 9 : ℝ) * normFour R T dWx + K * ((1 / 2 : ℝ) ^ α₀) ^ j := by
        dsimp only [K]; linarith only [hb1, hb2, hb3, hb4]

/-- Geometric `s^j` (`0 ≤ s < 1`) decay for consecutive differences of `zeroWxSeq` under the
Section 5 lifespan bound. -/
theorem zero_diff_Wx {A B p q R C ε T D₁ D₂ : ℝ} {f g : ℝ → ℝ}
    (hA : 0 < A) (hB : 0 < B) (hp : 1 < p) (hq : 1 < q) (hR : 1 ≤ R)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (hsupp : HasInitialSupport f g R)
    (hg_zero : ∫ x, g x = 0) (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hT : 0 < T)
    (hTR_bd : T + R ≤ (zeroK0 A B p q R C f g)⁻¹ *
      ε ^ (-(if p ≤ (q + 1) / 2 then p - 1
             else if p ≤ q then p * (q - 1) / (q + 1)
             else q * (q - 1) / (q + 1))))
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (h_norms : ∀ j : ℕ,
      normThree R T (zeroUSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normFour R T (zeroWSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normThree R T (zeroUxSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q) ∧
      normFour R T (zeroWxSeq A B p q f g ε j) ≤ 3 * zeroN A B p q R f g * ε ^ (min p q))
    (hdiff : ∀ j : ℕ,
      normThree R T (fun z ↦ zeroUSeq A B p q f g ε (j + 1) z -
        zeroUSeq A B p q f g ε j z) ≤ D₁ * (1 / 2 : ℝ) ^ j ∧
      normFour R T (fun z ↦ zeroWSeq A B p q f g ε (j + 1) z -
        zeroWSeq A B p q f g ε j z) ≤ D₁ * (1 / 2 : ℝ) ^ j ∧
      normThree R T (fun z ↦ zeroUxSeq A B p q f g ε (j + 1) z -
        zeroUxSeq A B p q f g ε j z) ≤ D₂ * (1 / 2 : ℝ) ^ j) :
    ∃ B₀ ≥ 0, ∃ s, 0 ≤ s ∧ s < 1 ∧ ∀ j : ℕ,
      normFour R T (fun z ↦ zeroWxSeq A B p q f g ε (j + 1) z -
        zeroWxSeq A B p q f g ε j z) ≤ B₀ * s ^ j := by
  set M := zeroDataBound R f g
  set N := zeroN A B p q R f g
  set μ := min p q
  have hM : 1 ≤ M := one_le_zeroDataBound (by linarith) f g
  have hN : 1 ≤ N := one_le_zeroN A B p q R f g
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  obtain ⟨_, hsm_2, _, _, _, _, hsm_7, _, _, _, _, _⟩ :=
    zero_scaled_smallness (f := f) (g := g) hA hB hp hq hR hC hε0 hε1 hT hTR_bd
  have hu0_ns : normSupOn T (fun r ↦ ε * freeWave f g r.1 r.2) ≤ ε * M := by
    simpa only [abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWave_le (by linarith) hf hg hsupp)
  have hu0t_ns : normSupOn T (fun r ↦ ε * freeWaveDt f g r.1 r.2) ≤ ε * M := by
    simpa only [abs_of_pos hε0] using
      zero_normSupOn_smul_le (le_of_lt hT) ε (zero_abs_freeWaveDt_le (by linarith) hf hg hsupp)
  have hM_nn : 0 ≤ 3 * N * ε ^ μ := by positivity
  have hD_nn : 0 ≤ M := by linarith
  obtain ⟨K₁, hK₁, hK₁_bd⟩ :=
    zero_duhamelDt_signedPow_diff_four_bound hp hR hT hε0 hM_nn hM_nn hD_nn
  obtain ⟨K₃, hK₃, hK₃_bd⟩ :=
    zero_duhamelDt_signedPow_diff_three_bound hq hR hT hε0 hM_nn hM_nn hD_nn
  have hw0_c : Continuous (fun r : ℝ × ℝ ↦ freeWaveDt f g r.1 r.2) :=
    continuous_freeWaveDt hf1 hg.continuous
  have hw0x_c : Continuous (fun r : ℝ × ℝ ↦ freeWaveDtx f g r.1 r.2) :=
    continuous_freeWaveDtx hf hg
  have hu0b_c : Continuous (fun r : ℝ × ℝ ↦ freeWave f g r.1 r.2) :=
    continuous_freeWave hf.continuous hg.continuous
  have hu0xb_c : Continuous (fun r : ℝ × ℝ ↦ freeWaveDx f g r.1 r.2) :=
    continuous_freeWaveDx hf1 hg.continuous
  have hw0_ext : InExteriorConeOn R T (fun r ↦ freeWaveDt f g r.1 r.2) :=
    zero_freeWaveDt_inExteriorConeOn hf hg hsupp
  have hw0x_ext : InExteriorConeOn R T (fun r ↦ freeWaveDtx f g r.1 r.2) :=
    zero_freeWaveDtx_inExteriorConeOn hf hg hsupp
  have hu0b_ext : InExteriorConeOn R T (fun r ↦ freeWave f g r.1 r.2) :=
    zero_freeWave_inExteriorConeOn (by linarith) hf hg hsupp hg_zero
  have hu0xb_ext : InExteriorConeOn R T (fun r ↦ freeWaveDx f g r.1 r.2) :=
    zero_freeWaveDx_inExteriorConeOn hf hg hsupp
  have hw0_ns : normSupOn T (fun r ↦ freeWaveDt f g r.1 r.2) ≤ M :=
    zero_normSupOn_le_of_abs_le (le_of_lt hT) fun x t _ ↦
      zero_abs_freeWaveDt_le (by linarith) hf hg hsupp x t
  have hw0x_ns : normSupOn T (fun r ↦ freeWaveDtx f g r.1 r.2) ≤ M :=
    zero_normSupOn_le_of_abs_le (le_of_lt hT) fun x t _ ↦
      zero_abs_freeWaveDtx_le (by linarith) hf hg hsupp x t
  have hu0b_ns : normSupOn T (fun r ↦ freeWave f g r.1 r.2) ≤ M :=
    zero_normSupOn_le_of_abs_le (le_of_lt hT) fun x t _ ↦
      zero_abs_freeWave_le (by linarith) hf hg hsupp x t
  have hu0xb_ns : normSupOn T (fun r ↦ freeWaveDx f g r.1 r.2) ≤ M :=
    zero_normSupOn_le_of_abs_le (le_of_lt hT) fun x t _ ↦
      zero_abs_freeWaveDx_le (by linarith) hf hg hsupp x t
  set α₀ : ℝ := min (min (p - 1) (q - 1)) 1
  have hα₀_pos : 0 < α₀ := lt_min (lt_min (by linarith) (by linarith)) zero_lt_one
  set K : ℝ := (A * p) * K₁ * D₁ ^ min (p - 1) 1 + (B * q) * K₃ * D₁ ^ min (q - 1) 1 +
    (B * q * (2 : ℝ) ^ (q - 1)) *
      ((2 : ℝ) ^ q * (3 * N * ε ^ μ) ^ (q - 1) * (T + R) ^ (q + 1) +
        (2 * R) * (ε * M) ^ (q - 1) * (T + R)) * D₂
  have hK_nn : 0 ≤ K := by positivity
  have hr_nn : 0 ≤ (1 / 2 : ℝ) ^ α₀ := by positivity
  have hr_lt : (1 / 2 : ℝ) ^ α₀ < 1 :=
    Real.rpow_lt_one (by positivity) (by norm_num) hα₀_pos
  refine summable_of_le_mul_add_geom (r := (1 / 2 : ℝ) ^ α₀) (θ := 4 / 9) (K := K)
    (fun j ↦ normFour_nonneg R T _) (by norm_num) (by norm_num) hr_nn hr_lt hK_nn fun j ↦ ?_
  exact zero_diff_Wx_step hA hB hp hq hR hf hg hsupp hg_zero hM hN hε0 hT hD₁ hD₂ hK₁ hK₃
    hu0_ns hu0t_ns hsm_2 hsm_7
    (fun hW1c hW1s hW0c hW0s hWx1c hWx1s hW1b hW0b hWx1b ↦
      hK₁_bd hW1c hW1s hW0c hW0s hWx1c hWx1s hw0_c hw0_ext hw0x_c hw0x_ext
        hW1b hW0b hWx1b hw0_ns hw0x_ns)
    (fun hU1c hU1s hU0c hU0s hUx1c hUx1s hU1b hU0b hUx1b ↦
      hK₃_bd hU1c hU1s hU0c hU0s hUx1c hUx1s hu0b_c hu0b_ext hu0xb_c hu0xb_ext
        hU1b hU0b hUx1b hu0b_ns hu0xb_ns)
    h_norms hdiff j

end

end Papers.arxiv_2205_07198
