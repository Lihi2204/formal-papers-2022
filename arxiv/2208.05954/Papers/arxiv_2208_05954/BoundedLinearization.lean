module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Wilkening, Xinyu Zhao, "Spatially
   quasi-periodic bifurcations from periodic traveling water waves and a method for detecting
   bifurcations using signed singular values", arXiv:2208.05954 (v2),
   https://arxiv.org/abs/2208.05954v2, DOI: https://doi.org/10.1016/j.jcp.2023.111954. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_05954.AnalyticTorusSpace

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Fourier.Decay

/-!
# Boundedness of the Linearized Traveling Water-Wave Residual Operator

This module formalizes the boundedness theory for the linearization
`D_q \mathcal{R}[q^{\mathrm{per}}]` about a periodic traveling water-wave profile from
Section 3.1 and Appendix B of Wilkening and Zhao (`arXiv:2208.05954v2`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.ofPeriodicFourier`: embedding of exponentially decaying 1D Fourier
  sequences into `periodicSubspace ρ` with squared-norm bound.
* `Papers.arxiv_2208_05954.mulPeriodicCLM`: horizontal-slice convolution / multiplication
  operator on `AnalyticTorusFn ρ` with discrete Young's inequality norm bound and slice
  invariance.
* `Papers.arxiv_2208_05954.arclengthSq1DC`, `Papers.arxiv_2208_05954.curvature1DC`, and the
  1D strip-holomorphic coefficient functions appearing in the linearization, together with their
  common strip exponential Fourier decay bound via
  `TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip`.
* `Papers.arxiv_2208_05954.linResidualCLM`: the bounded linearized residual operator
  `D_q \mathcal{R}[q^{\mathrm{per}}] : (AnalyticTorusFn σ₁ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ`
  with pointwise agreement, periodic/slice/quasi-periodic invariance,
  `appendixB_linResidual_bounded`, `thm_bdd_linResidual`, and `thm_bdd_nonvacuity_witness`.

## Source correspondence

* `bifurcation.tex` `thm:bdd` and `sec:proof` (lines 3674–3799), `eq:mult:list`,
  `eq:dot:R:tau:b1`, `eq:Rdot:again`: `PeriodicCoeffStrip`, `exists_periodicCoeffStrip`,
  `ofPeriodicFourier`, `linResidualCLM`, `appendixB_linResidual_bounded`, `thm_bdd_linResidual`,
  `thm_bdd_nonvacuity_witness`.
* `bifurcation.tex` `sec:proof` Lemma (lines 3802–3839) and `eq:young`: `mulPeriodicCLM`,
  `norm_mulPeriodicCLM_le`, `evalR_mulPeriodicCLM`, `mulPeriodicCLM_mem_sliceSubspace`.

## Formalization Notes

None (uses the squared symbol norm bound from `AnalyticTorusSpace.lean`).
-/

public section

open Complex MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

private instance : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 1: Exponential Series Bounds, Periodic Embedding, and Slice Multiplication -/

private theorem tsum_exp_neg_mul_abs_eq {δ : ℝ} (hδ : 0 < δ) :
    (∑' m : ℤ, Real.exp (-δ * |(m : ℝ)|)) = 1 + 2 / (Real.exp δ - 1) := by
  have hr_nonneg : 0 ≤ Real.exp (-δ) := (Real.exp_pos _).le
  have hr_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ)
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-δ) ^ n) (1 - Real.exp (-δ))⁻¹ :=
    hasSum_geometric_of_lt_one hr_nonneg hr_lt
  have hsum_pos : HasSum (fun n : ℕ ↦ Real.exp (-δ * |((n + 1 : ℕ) : ℝ)|))
      (Real.exp (-δ) * (1 - Real.exp (-δ))⁻¹) :=
    (hgeom.mul_left (Real.exp (-δ))).congr_fun fun n ↦ by
      rw [← pow_succ', abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_nat_mul]; congr 1; ring
  have hnat : HasSum (fun n : ℕ ↦ Real.exp (-δ * |(n : ℝ)|)) ((1 - Real.exp (-δ))⁻¹) :=
    hgeom.congr_fun fun n ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg n), ← Real.exp_nat_mul]; congr 1; ring
  have hneg : HasSum (fun n : ℕ ↦ Real.exp (-δ * |(Int.negSucc n : ℝ)|))
      (Real.exp (-δ) * (1 - Real.exp (-δ))⁻¹) :=
    hsum_pos.congr_fun fun n ↦ by rw [Int.negSucc_eq]; push_cast; simp only [abs_neg]
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq]
  have hinl : (fun s : ℕ ⊕ ℕ ↦ Real.exp (-δ * |(Equiv.intEquivNatSumNat.symm s : ℝ)|)) ∘
      Sum.inl = fun n : ℕ ↦ Real.exp (-δ * |(n : ℝ)|) := rfl
  have hinr : (fun s : ℕ ⊕ ℕ ↦ Real.exp (-δ * |(Equiv.intEquivNatSumNat.symm s : ℝ)|)) ∘
      Sum.inr = fun n : ℕ ↦ Real.exp (-δ * |(Int.negSucc n : ℝ)|) := rfl
  rw [Summable.tsum_sum (hinl ▸ hnat.summable) (hinr ▸ hneg.summable),
    show (∑' i : ℕ, Real.exp (-δ * |(Equiv.intEquivNatSumNat.symm (Sum.inl i) : ℝ)|)) =
      (1 - Real.exp (-δ))⁻¹ from hnat.tsum_eq,
    show (∑' i : ℕ, Real.exp (-δ * |(Equiv.intEquivNatSumNat.symm (Sum.inr i) : ℝ)|)) =
      Real.exp (-δ) * (1 - Real.exp (-δ))⁻¹ from hneg.tsum_eq]
  have hne1 : Real.exp δ - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr hδ).ne'
  have hne2 : 1 - Real.exp (-δ) ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
  rw [Real.exp_neg]
  have hexp_ne : Real.exp δ ≠ 0 := (Real.exp_pos δ).ne'
  field_simp
  ring

theorem tsum_exp_neg_mul_abs_le {δ : ℝ} (hδ : 0 < δ) :
    (∑' m : ℤ, Real.exp (-δ * |(m : ℝ)|)) ≤ 1 + 2 / δ := by
  rw [tsum_exp_neg_mul_abs_eq hδ]
  have h1 : δ ≤ Real.exp δ - 1 := by linarith [Real.add_one_le_exp δ]
  gcongr

theorem tsum_const_mul_exp_neg_mul_abs_le {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) :
    (∑' m : ℤ, C * Real.exp (-δ * |(m : ℝ)|)) ≤ C + 2 * C / δ := by
  rw [tsum_mul_left]
  exact (mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_abs_le hδ) hC).trans_eq (by ring)

theorem tsum_exp_neg_two_mul_abs_le {δ : ℝ} (hδ : 0 < δ) :
    (∑' m : ℤ, Real.exp (-2 * δ * |(m : ℝ)|)) ≤ 1 + 1 / δ :=
  (le_of_eq (tsum_congr fun m ↦ by congr 1; ring)).trans
    ((tsum_exp_neg_mul_abs_le (δ := 2 * δ) (by positivity)).trans_eq (by ring))

/-- Embedding of an exponentially decaying 1D Fourier sequence `γhat : ℤ → ℂ` into
`periodicSubspace ρ ⊆ AnalyticTorusFn ρ`. -/
noncomputable def ofPeriodicFourier (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ}
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) :
    AnalyticTorusFn ρ :=
  AnalyticTorusFn.ofCoeffOfSummable
    (fun j : ℤ × ℤ ↦ if j.2 = 0 then γhat j.1 else 0)
    (by
      have hδ : 0 < ρ₁ - ρ := sub_pos.mpr hρ_lt
      have h1d : Summable fun j₁ : ℤ ↦ C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) := by
        refine ((AnalyticTorusFn.summable_exp_neg_mul_abs (δ := 2 * (ρ₁ - ρ))
          (by positivity)).mul_left (C ^ 2)).congr fun j₁ ↦ ?_
        congr 2; ring
      have h2d : Summable fun j : ℤ × ℤ ↦
          if j.2 = 0 then C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j.1 : ℝ)|) else 0 := by
        have hinj : Function.Injective (fun j₁ : ℤ ↦ (j₁, (0 : ℤ))) :=
          fun _ _ h ↦ (Prod.ext_iff.mp h).1
        refine (hinj.summable_iff (f := fun j : ℤ × ℤ ↦
          if j.2 = 0 then C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j.1 : ℝ)|) else 0) ?_).mp ?_
        · intro ⟨j₁, j₂⟩ hj
          have hj₂ : j₂ ≠ 0 := fun h0 ↦ hj ⟨j₁, Prod.ext rfl h0.symm⟩
          simp [hj₂]
        · simpa [Function.comp_def] using h1d
      refine h2d.of_nonneg_of_le (fun _ ↦ by positivity) fun ⟨j₁, j₂⟩ ↦ ?_
      split_ifs with hj₂
      · subst hj₂
        have hsq : ‖γhat j₁‖ ^ 2 ≤ (C * Real.exp (-ρ₁ * |(j₁ : ℝ)|)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hγ j₁) 2
        calc ‖γhat j₁‖ ^ 2 * Real.exp (2 * ρ * (|(j₁ : ℝ)| + |((0 : ℤ) : ℝ)|))
            ≤ (C * Real.exp (-ρ₁ * |(j₁ : ℝ)|)) ^ 2 *
                Real.exp (2 * ρ * (|(j₁ : ℝ)| + |((0 : ℤ) : ℝ)|)) :=
              mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
          _ = C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) := by
              rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
              simp only [Int.cast_zero, abs_zero, add_zero]
              congr 2; ring
      · simp)

@[simp] theorem coeff_ofPeriodicFourier (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ}
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) (j : ℤ × ℤ) :
    (ofPeriodicFourier γhat hρ_lt hγ).coeff j = if j.2 = 0 then γhat j.1 else 0 := by
  rw [ofPeriodicFourier, AnalyticTorusFn.coeff_ofCoeffOfSummable]

theorem ofPeriodicFourier_mem_periodicSubspace (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ}
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) :
    ofPeriodicFourier γhat hρ_lt hγ ∈ periodicSubspace ρ := by
  rw [mem_periodicSubspace_iff]
  intro j₁ j₂ hj₂
  simp [hj₂]

theorem norm_sq_ofPeriodicFourier_le (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ}
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) :
    ‖ofPeriodicFourier γhat hρ_lt hγ‖ ^ 2 ≤ C ^ 2 + C ^ 2 / (ρ₁ - ρ) := by
  have hδ : 0 < ρ₁ - ρ := sub_pos.mpr hρ_lt
  rw [AnalyticTorusFn.norm_sq_eq_tsum]
  have hinj : Function.Injective (fun j₁ : ℤ ↦ (j₁, (0 : ℤ))) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).1
  have htsum_eq :
      (∑' j : ℤ × ℤ, ‖(ofPeriodicFourier γhat hρ_lt hγ).coeff j‖ ^ 2 *
        Real.exp (2 * ρ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))) =
      ∑' j₁ : ℤ, ‖γhat j₁‖ ^ 2 * Real.exp (2 * ρ * |(j₁ : ℝ)|) := by
    rw [← hinj.tsum_eq]
    · exact tsum_congr fun j₁ ↦ by simp
    · intro ⟨j₁, j₂⟩ hj
      simp only [Function.mem_support, ne_eq, coeff_ofPeriodicFourier] at hj
      by_contra hmem
      exact hj (by simp [show j₂ ≠ 0 from fun h0 ↦ hmem ⟨j₁, Prod.ext rfl h0.symm⟩])
  rw [htsum_eq]
  have hdom : Summable fun j₁ : ℤ ↦ C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) :=
    ((AnalyticTorusFn.summable_exp_neg_mul_abs (δ := 2 * (ρ₁ - ρ))
      (by positivity)).mul_left (C ^ 2)).congr fun j₁ ↦ by congr 2; ring
  have hle : ∀ j₁ : ℤ, ‖γhat j₁‖ ^ 2 * Real.exp (2 * ρ * |(j₁ : ℝ)|) ≤
      C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) := fun j₁ ↦ by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hγ j₁) 2
    calc ‖γhat j₁‖ ^ 2 * Real.exp (2 * ρ * |(j₁ : ℝ)|)
        ≤ (C * Real.exp (-ρ₁ * |(j₁ : ℝ)|)) ^ 2 * Real.exp (2 * ρ * |(j₁ : ℝ)|) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) := by
          rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; congr 2; ring
  calc ∑' j₁ : ℤ, ‖γhat j₁‖ ^ 2 * Real.exp (2 * ρ * |(j₁ : ℝ)|)
      ≤ ∑' j₁ : ℤ, C ^ 2 * Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) :=
        (hdom.of_nonneg_of_le (fun _ ↦ by positivity) hle).tsum_le_tsum hle hdom
    _ = C ^ 2 * ∑' j₁ : ℤ, Real.exp (-2 * (ρ₁ - ρ) * |(j₁ : ℝ)|) := tsum_mul_left
    _ ≤ C ^ 2 * (1 + 1 / (ρ₁ - ρ)) :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_two_mul_abs_le hδ) (sq_nonneg C)
    _ = C ^ 2 + C ^ 2 / (ρ₁ - ρ) := by ring

theorem evalR_ofPeriodicFourier (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ}
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) (α : ℝ × ℝ) :
    (ofPeriodicFourier γhat hρ_lt hγ).evalR α =
      ∑' j : ℤ, γhat j * Complex.exp (Complex.I * (j : ℂ) * (α.1 : ℂ)) := by
  rw [AnalyticTorusFn.evalR_eq_tsum, ← (show Function.Injective (fun j₁ : ℤ ↦ (j₁, (0 : ℤ))) from
    fun _ _ h ↦ (Prod.ext_iff.mp h).1).tsum_eq]
  · exact tsum_congr fun j₁ ↦ by simp [mul_assoc]
  · intro ⟨j₁, j₂⟩ hj
    simp only [Function.mem_support, ne_eq, coeff_ofPeriodicFourier] at hj
    by_contra hmem
    exact hj (by simp [show j₂ ≠ 0 from fun h0 ↦ hmem ⟨j₁, Prod.ext rfl h0.symm⟩])

private theorem young_discrete_slice {w b : ℤ → ℝ} (hw_nn : ∀ m, 0 ≤ w m) (hb_nn : ∀ j, 0 ≤ b j)
    (hw : Summable w) (hb2 : Summable fun j ↦ b j ^ 2) :
    Summable (fun l : ℤ ↦ (∑' j : ℤ, w (l - j) * b j) ^ 2) ∧
      (∑' l : ℤ, (∑' j : ℤ, w (l - j) * b j) ^ 2) ≤ (∑' m : ℤ, w m) ^ 2 * ∑' j : ℤ, b j ^ 2 := by
  set W : ℝ := ∑' m : ℤ, w m
  have hW_nn : 0 ≤ W := tsum_nonneg hw_nn
  have hw_shift (l : ℤ) : Summable (fun j : ℤ ↦ w (l - j)) := by
    have heq : (fun j : ℤ ↦ w (l - j)) = w ∘ (Equiv.subLeft l) := rfl
    rw [heq]
    exact (Equiv.subLeft l).summable_iff.mpr hw
  have hw_shift_tsum (l : ℤ) : (∑' j : ℤ, w (l - j)) = W :=
    (Equiv.subLeft l).tsum_eq w
  have hw_le (m : ℤ) : w m ≤ W := hw.le_tsum m fun k _ ↦ hw_nn k
  have hwb2_sum (l : ℤ) : Summable fun j : ℤ ↦ w (l - j) * b j ^ 2 :=
    (hb2.mul_left W).of_nonneg_of_le (fun j ↦ mul_nonneg (hw_nn _) (sq_nonneg _))
      (fun j ↦ mul_le_mul_of_nonneg_right (hw_le _) (sq_nonneg _))
  have hwb_sum (l : ℤ) : Summable fun j : ℤ ↦ w (l - j) * b j := by
    refine ((hw_shift l).add (hwb2_sum l)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (hw_nn _) (hb_nn _)) fun j ↦ ?_
    have h1 : b j ≤ 1 + b j ^ 2 := by nlinarith [sq_nonneg (b j - 1)]
    calc w (l - j) * b j
        ≤ w (l - j) * (1 + b j ^ 2) := mul_le_mul_of_nonneg_left h1 (hw_nn _)
      _ = w (l - j) + w (l - j) * b j ^ 2 := by ring
  have hcs (l : ℤ) :
      (∑' j : ℤ, w (l - j) * b j) ^ 2 ≤ W * ∑' j : ℤ, w (l - j) * b j ^ 2 := by
    have hinner : ∀ t : ℝ, 0 ≤ t ^ 2 * W - 2 * t * (∑' j : ℤ, w (l - j) * b j) +
        ∑' j : ℤ, w (l - j) * b j ^ 2 := fun t ↦ by
      have hcomb :
          t ^ 2 * W - 2 * t * (∑' j : ℤ, w (l - j) * b j) + ∑' j : ℤ, w (l - j) * b j ^ 2 =
          ∑' j : ℤ, w (l - j) * (t - b j) ^ 2 := by
        rw [← hw_shift_tsum l, ← tsum_mul_left, ← tsum_mul_left,
          ← ((hw_shift l).mul_left (t ^ 2)).tsum_sub ((hwb_sum l).mul_left (2 * t)),
          ← (((hw_shift l).mul_left (t ^ 2)).sub ((hwb_sum l).mul_left (2 * t))).tsum_add
            (hwb2_sum l)]
        refine tsum_congr fun j ↦ ?_
        ring
      rw [hcomb]
      exact tsum_nonneg fun j ↦ mul_nonneg (hw_nn _) (sq_nonneg _)
    rcases eq_or_lt_of_le hW_nn with hW0 | hWpos
    · have hw0 : ∀ m, w m = 0 := fun m ↦ le_antisymm (hW0 ▸ hw_le m) (hw_nn m)
      simp [← hW0, hw0]
    · have h0 := hinner ((∑' j : ℤ, w (l - j) * b j) / W)
      have hWne : W ≠ 0 := hWpos.ne'
      have hsimp :
          ((∑' j : ℤ, w (l - j) * b j) / W) ^ 2 * W -
            2 * ((∑' j : ℤ, w (l - j) * b j) / W) * (∑' j : ℤ, w (l - j) * b j) +
            ∑' j : ℤ, w (l - j) * b j ^ 2 =
          (∑' j : ℤ, w (l - j) * b j ^ 2) - (∑' j : ℤ, w (l - j) * b j) ^ 2 / W := by
        field_simp; ring
      rw [hsimp, sub_nonneg, div_le_iff₀ hWpos] at h0
      linarith
  -- Tonelli via product summability on `ℤ × ℤ` mapped by `(m, j) ↦ (m + j, j)`
  have hprod_mj : Summable fun p : ℤ × ℤ ↦ w p.1 * b p.2 ^ 2 :=
    hw.mul_of_nonneg hb2 hw_nn (fun _ ↦ sq_nonneg _)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2)
      invFun := fun p ↦ (p.1 - p.2, p.2)
      left_inv := fun ⟨m, j⟩ ↦ Prod.ext (add_sub_cancel_right m j) rfl
      right_inv := fun ⟨l, j⟩ ↦ Prod.ext (sub_add_cancel l j) rfl }
  have hprod_lj : Summable fun p : ℤ × ℤ ↦ w (p.1 - p.2) * b p.2 ^ 2 := by
    refine (e.symm.summable_iff.mpr hprod_mj).congr fun ⟨l, j⟩ ↦ ?_
    rfl
  have hrow_sum : Summable fun l : ℤ ↦ ∑' j : ℤ, w (l - j) * b j ^ 2 :=
    (hprod_lj.hasSum.prod_fiberwise fun l ↦ (hwb2_sum l).hasSum).summable
  have hrow_tsum : (∑' l : ℤ, ∑' j : ℤ, w (l - j) * b j ^ 2) = W * ∑' j : ℤ, b j ^ 2 := by
    rw [← hprod_lj.tsum_prod]
    have h1 : (∑' p : ℤ × ℤ, w (p.1 - p.2) * b p.2 ^ 2) =
        ∑' p : ℤ × ℤ, w p.1 * b p.2 ^ 2 := by
      simpa [e] using e.symm.tsum_eq (fun p : ℤ × ℤ ↦ w p.1 * b p.2 ^ 2)
    rw [h1, hprod_mj.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
    rfl
  have hlhs_sum : Summable fun l : ℤ ↦ (∑' j : ℤ, w (l - j) * b j) ^ 2 :=
    (hrow_sum.mul_left W).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hcs
  refine ⟨hlhs_sum, ?_⟩
  calc ∑' l : ℤ, (∑' j : ℤ, w (l - j) * b j) ^ 2
      ≤ ∑' l : ℤ, W * ∑' j : ℤ, w (l - j) * b j ^ 2 :=
        hlhs_sum.tsum_le_tsum hcs (hrow_sum.mul_left W)
    _ = W * ∑' l : ℤ, ∑' j : ℤ, w (l - j) * b j ^ 2 := tsum_mul_left
    _ = W ^ 2 * ∑' j : ℤ, b j ^ 2 := by rw [hrow_tsum]; ring

private theorem summable_conv_slice (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    (u : AnalyticTorusFn ρ) (l₁ l₂ : ℤ) :
    Summable fun j : ℤ ↦ γhat (l₁ - j) * u.coeff (j, l₂) := by
  have hδ : 0 < ρ₁ - ρ := sub_pos.mpr hρ_lt
  have hdom : Summable fun j : ℤ ↦
      (C * Real.exp (-(ρ₁ - ρ) * |((l₁ - j : ℤ) : ℝ)|)) * ‖u‖ := by
    have h1 : Summable fun m : ℤ ↦ C * Real.exp (-(ρ₁ - ρ) * |(m : ℝ)|) :=
      (AnalyticTorusFn.summable_exp_neg_mul_abs hδ).mul_left C
    exact ((Equiv.subLeft l₁).summable_iff.mpr h1).mul_right ‖u‖
  refine hdom.of_norm_bounded fun j ↦ ?_
  rw [norm_mul]
  have hu : ‖u.coeff (j, l₂)‖ ≤ ‖u‖ := by
    refine (AnalyticTorusFn.norm_coeff_le u (j, l₂)).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg u)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hρ_pos.le)
        (by positivity)))
  have hγj : ‖γhat (l₁ - j)‖ ≤ C * Real.exp (-(ρ₁ - ρ) * |((l₁ - j : ℤ) : ℝ)|) := by
    refine (hγ (l₁ - j)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    nlinarith [abs_nonneg ((l₁ - j : ℤ) : ℝ)]
  exact mul_le_mul hγj hu (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)

private theorem conv_norm_sq_bound (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    (u : AnalyticTorusFn ρ) :
    Summable (fun l : ℤ × ℤ ↦
      ‖∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|))) ∧
      (∑' l : ℤ × ℤ, ‖∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|))) ≤
      (∑' m : ℤ, C * Real.exp (-(ρ₁ - ρ) * |(m : ℝ)|)) ^ 2 * ‖u‖ ^ 2 := by
  have hδ : 0 < ρ₁ - ρ := sub_pos.mpr hρ_lt
  let w : ℤ → ℝ := fun m ↦ C * Real.exp (-(ρ₁ - ρ) * |(m : ℝ)|)
  let A : ℝ := ∑' m : ℤ, w m
  have hw_nn : ∀ m, 0 ≤ w m := fun m ↦ mul_nonneg hC (Real.exp_pos _).le
  have hw_sum : Summable w := (AnalyticTorusFn.summable_exp_neg_mul_abs hδ).mul_left C
  have hu_sum : Summable fun l : ℤ × ℤ ↦
      ‖u.coeff l‖ ^ 2 * Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|)) :=
    (AnalyticTorusFn.hasSum_norm_sq_coeff u).summable
  have hu_swap : Summable fun p : ℤ × ℤ ↦
      ‖u.coeff (p.2, p.1)‖ ^ 2 * Real.exp (2 * ρ * (|(p.2 : ℝ)| + |(p.1 : ℝ)|)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hu_sum
  have hslice (l₂ : ℤ) :
      Summable (fun l₁ : ℤ ↦
        ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
          Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|))) ∧
      (∑' l₁ : ℤ, ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|))) ≤
      A ^ 2 * ∑' j : ℤ, ‖u.coeff (j, l₂)‖ ^ 2 * Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) := by
    let b : ℤ → ℝ := fun j ↦ ‖u.coeff (j, l₂)‖ * Real.exp (ρ * (|(j : ℝ)| + |(l₂ : ℝ)|))
    have hb_nn : ∀ j, 0 ≤ b j := fun j ↦ mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
    have hb2_eq : ∀ j : ℤ, b j ^ 2 =
        ‖u.coeff (j, l₂)‖ ^ 2 * Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) := fun j ↦ by
      simp only [b, mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hb2_sum : Summable fun j : ℤ ↦ b j ^ 2 :=
      (hu_swap.prod_factor l₂).congr fun j ↦ (hb2_eq j).symm
    obtain ⟨hy_sum, hy_le⟩ := young_discrete_slice hw_nn hb_nn hw_sum hb2_sum
    have hpt (l₁ : ℤ) :
        ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ *
          Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) ≤ ∑' j : ℤ, w (l₁ - j) * b j := by
      have hwb : Summable fun j : ℤ ↦ w (l₁ - j) * b j := by
        have hw_sh : Summable fun j : ℤ ↦ w (l₁ - j) :=
          (Equiv.subLeft l₁).summable_iff.mpr hw_sum
        have hw_le_A (m : ℤ) : w m ≤ A := hw_sum.le_tsum m fun _ _ ↦ hw_nn _
        have hwb2 : Summable fun j : ℤ ↦ w (l₁ - j) * b j ^ 2 :=
          (hb2_sum.mul_left A).of_nonneg_of_le (fun _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _))
            (fun j ↦ mul_le_mul_of_nonneg_right (hw_le_A _) (sq_nonneg _))
        refine (hw_sh.add hwb2).of_nonneg_of_le (fun _ ↦ mul_nonneg (hw_nn _) (hb_nn _)) fun j ↦ ?_
        have h1 : b j ≤ 1 + b j ^ 2 := by nlinarith [sq_nonneg (b j - 1)]
        calc w (l₁ - j) * b j ≤ w (l₁ - j) * (1 + b j ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (hw_nn _)
          _ = w (l₁ - j) + w (l₁ - j) * b j ^ 2 := by ring
      have hmul : (∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)) *
          ((Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) : ℝ) : ℂ) =
          ∑' j : ℤ, (γhat (l₁ - j) * u.coeff (j, l₂)) *
            ((Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) : ℝ) : ℂ) := tsum_mul_right.symm
      have hnorm_eq : ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ *
          Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) =
          ‖∑' j : ℤ, (γhat (l₁ - j) * u.coeff (j, l₂)) *
            ((Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) : ℝ) : ℂ)‖ := by
        rw [← hmul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      rw [hnorm_eq]
      refine norm_tsum_le_of_le hwb fun j ↦ ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have htri : |(l₁ : ℝ)| ≤ |((l₁ - j : ℤ) : ℝ)| + |(j : ℝ)| := by
        have : (l₁ : ℝ) = ((l₁ - j : ℤ) : ℝ) + (j : ℝ) := by push_cast; ring
        rw [this]; exact abs_add_le _ _
      have hexp_le : Real.exp (-ρ₁ * |((l₁ - j : ℤ) : ℝ)|) *
          Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) ≤
          Real.exp (-(ρ₁ - ρ) * |((l₁ - j : ℤ) : ℝ)|) *
            Real.exp (ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      calc ‖γhat (l₁ - j)‖ * ‖u.coeff (j, l₂)‖ * Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|))
          ≤ (C * Real.exp (-ρ₁ * |((l₁ - j : ℤ) : ℝ)|)) * ‖u.coeff (j, l₂)‖ *
              Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) := by
            gcongr; exact hγ (l₁ - j)
        _ = C * ‖u.coeff (j, l₂)‖ * (Real.exp (-ρ₁ * |((l₁ - j : ℤ) : ℝ)|) *
              Real.exp (ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|))) := by ring
        _ ≤ C * ‖u.coeff (j, l₂)‖ * (Real.exp (-(ρ₁ - ρ) * |((l₁ - j : ℤ) : ℝ)|) *
              Real.exp (ρ * (|(j : ℝ)| + |(l₂ : ℝ)|))) := by
            gcongr
        _ = w (l₁ - j) * b j := by simp only [w, b]; ring
    have hpt_sq (l₁ : ℤ) :
        ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
          Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) ≤ (∑' j : ℤ, w (l₁ - j) * b j) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) (hpt l₁) 2
      refine (le_of_eq ?_).trans hsq
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
    have hsum_l1 : Summable fun l₁ : ℤ ↦
        ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
          Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) :=
      hy_sum.of_nonneg_of_le (fun _ ↦ by positivity) hpt_sq
    refine ⟨hsum_l1, ?_⟩
    calc ∑' l₁ : ℤ, ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
            Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|))
        ≤ ∑' l₁ : ℤ, (∑' j : ℤ, w (l₁ - j) * b j) ^ 2 := hsum_l1.tsum_le_tsum hpt_sq hy_sum
      _ ≤ A ^ 2 * ∑' j : ℤ, b j ^ 2 := hy_le
      _ = A ^ 2 * ∑' j : ℤ, ‖u.coeff (j, l₂)‖ ^ 2 *
            Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) := by
          congr 1; exact tsum_congr hb2_eq
  -- Sum over `l₂ : ℤ` using `summable_prod_of_nonneg`
  have hu_fib : Summable fun l₂ : ℤ ↦
      ∑' j : ℤ, ‖u.coeff (j, l₂)‖ ^ 2 * Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) :=
    (hu_swap.hasSum.prod_fiberwise fun l₂ ↦ (hu_swap.prod_factor l₂).hasSum).summable
  have houter_sum : Summable fun l₂ : ℤ ↦
      ∑' l₁ : ℤ, ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) :=
    (hu_fib.mul_left (A ^ 2)).of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity)
      (fun l₂ ↦ (hslice l₂).2)
  have hprod_swap : Summable fun p : ℤ × ℤ ↦
      ‖∑' j : ℤ, γhat (p.2 - j) * u.coeff (j, p.1)‖ ^ 2 *
        Real.exp (2 * ρ * (|(p.2 : ℝ)| + |(p.1 : ℝ)|)) :=
    (summable_prod_of_nonneg (fun _ ↦ by positivity)).mpr ⟨fun l₂ ↦ (hslice l₂).1, houter_sum⟩
  have hprod : Summable fun l : ℤ × ℤ ↦
      ‖∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|)) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hprod_swap
  refine ⟨hprod, ?_⟩
  have hswap_eq :
      (∑' l : ℤ × ℤ, ‖∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|))) =
      ∑' l₂ : ℤ, ∑' l₁ : ℤ, ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|)) := by
    rw [← hprod_swap.tsum_prod]
    exact ((Equiv.prodComm ℤ ℤ).tsum_eq fun l : ℤ × ℤ ↦
      ‖∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2)‖ ^ 2 *
        Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|))).symm
  have hu_eq :
      (∑' l₂ : ℤ, ∑' j : ℤ, ‖u.coeff (j, l₂)‖ ^ 2 *
        Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|))) = ‖u‖ ^ 2 := by
    rw [← hu_swap.tsum_prod, AnalyticTorusFn.norm_sq_eq_tsum]
    exact (Equiv.prodComm ℤ ℤ).tsum_eq fun l : ℤ × ℤ ↦
      ‖u.coeff l‖ ^ 2 * Real.exp (2 * ρ * (|(l.1 : ℝ)| + |(l.2 : ℝ)|))
  rw [hswap_eq]
  calc ∑' l₂ : ℤ, ∑' l₁ : ℤ, ‖∑' j : ℤ, γhat (l₁ - j) * u.coeff (j, l₂)‖ ^ 2 *
          Real.exp (2 * ρ * (|(l₁ : ℝ)| + |(l₂ : ℝ)|))
      ≤ ∑' l₂ : ℤ, A ^ 2 * ∑' j : ℤ, ‖u.coeff (j, l₂)‖ ^ 2 *
          Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) :=
        houter_sum.tsum_le_tsum (fun l₂ ↦ (hslice l₂).2) (hu_fib.mul_left (A ^ 2))
    _ = A ^ 2 * ∑' l₂ : ℤ, ∑' j : ℤ, ‖u.coeff (j, l₂)‖ ^ 2 *
          Real.exp (2 * ρ * (|(j : ℝ)| + |(l₂ : ℝ)|)) := tsum_mul_left
    _ = A ^ 2 * ‖u‖ ^ 2 := by rw [hu_eq]

/-- Horizontal-slice convolution (pointwise multiplication by a `2π`-periodic function in `α₁`)
as a bounded linear operator `AnalyticTorusFn ρ →L[ℂ] AnalyticTorusFn ρ`. -/
noncomputable def mulPeriodicCLM (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) :
    AnalyticTorusFn ρ →L[ℂ] AnalyticTorusFn ρ :=
  let A : ℝ := ∑' m : ℤ, C * Real.exp (-(ρ₁ - ρ) * |(m : ℝ)|)
  let hA_nn : 0 ≤ A := tsum_nonneg fun _ ↦ mul_nonneg hC (Real.exp_pos _).le
  let L : AnalyticTorusFn ρ →ₗ[ℂ] AnalyticTorusFn ρ :=
    { toFun := fun u ↦
        AnalyticTorusFn.ofCoeffOfSummable
          (fun l : ℤ × ℤ ↦ ∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2))
          (conv_norm_sq_bound γhat hC hρ_pos hρ_lt hγ u).1
      map_add' := fun u v ↦ AnalyticTorusFn.ext_coeff fun ⟨l₁, l₂⟩ ↦ by
        simp only [AnalyticTorusFn.coeff_ofCoeffOfSummable, AnalyticTorusFn.coeff_add, mul_add]
        exact (summable_conv_slice γhat hC hρ_pos hρ_lt hγ u l₁ l₂).tsum_add
          (summable_conv_slice γhat hC hρ_pos hρ_lt hγ v l₁ l₂)
      map_smul' := fun c u ↦ AnalyticTorusFn.ext_coeff fun ⟨l₁, l₂⟩ ↦ by
        simp only [AnalyticTorusFn.coeff_ofCoeffOfSummable, AnalyticTorusFn.coeff_smul,
          RingHom.id_apply]
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        ring }
  L.mkContinuous A fun u ↦ by
    have hsq : ‖L u‖ ^ 2 ≤ (A * ‖u‖) ^ 2 := by
      rw [AnalyticTorusFn.norm_sq_eq_tsum, mul_pow]
      have hconv := (conv_norm_sq_bound γhat hC hρ_pos hρ_lt hγ u).2
      simpa [L, A] using hconv
    exact (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg hA_nn (norm_nonneg _)) two_ne_zero).1 hsq

@[simp] theorem coeff_mulPeriodicCLM (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    (u : AnalyticTorusFn ρ) (l : ℤ × ℤ) :
    (mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ u).coeff l =
      ∑' j : ℤ, γhat (l.1 - j) * u.coeff (j, l.2) := by
  rw [mulPeriodicCLM, LinearMap.mkContinuous_apply]
  exact AnalyticTorusFn.coeff_ofCoeffOfSummable
    (fun l' : ℤ × ℤ ↦ ∑' j : ℤ, γhat (l'.1 - j) * u.coeff (j, l'.2))
    (conv_norm_sq_bound γhat hC hρ_pos hρ_lt hγ u).1 l

theorem norm_mulPeriodicCLM_le_tsum (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) :
    ‖mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ‖ ≤
      ∑' m : ℤ, C * Real.exp (-(ρ₁ - ρ) * |(m : ℝ)|) := by
  rw [mulPeriodicCLM]
  exact LinearMap.mkContinuous_norm_le _
    (tsum_nonneg fun _ ↦ mul_nonneg hC (Real.exp_pos _).le) _

theorem norm_mulPeriodicCLM_le (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)) :
    ‖mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ‖ ≤ C + 2 * C / (ρ₁ - ρ) :=
  (norm_mulPeriodicCLM_le_tsum γhat hC hρ_pos hρ_lt hγ).trans
    (tsum_const_mul_exp_neg_mul_abs_le hC (sub_pos.mpr hρ_lt))

theorem evalR_mulPeriodicCLM (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    (u : AnalyticTorusFn ρ) (α : ℝ × ℝ) :
    (mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ u).evalR α =
      (∑' m : ℤ, γhat m * Complex.exp (Complex.I * (m : ℂ) * (α.1 : ℂ))) * u.evalR α := by
  have hγ_norm : Summable fun m : ℤ ↦ ‖γhat m‖ :=
    ((AnalyticTorusFn.summable_exp_neg_mul_abs (hρ_pos.trans hρ_lt)).mul_left C).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hγ
  have hu_norm : Summable fun j : ℤ × ℤ ↦ ‖u.coeff j‖ :=
    ((AnalyticTorusFn.summable_strip_weight hρ_pos).mul_right ‖u‖).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun j ↦ AnalyticTorusFn.norm_coeff_le u j)
  have hexp2 (j : ℤ × ℤ) :
      ‖Complex.exp (Complex.I * ((j.1 : ℂ) * (α.1 : ℂ) + (j.2 : ℂ) * (α.2 : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.add_im, Complex.mul_im]
  have hprod_sum : Summable fun p : ℤ × (ℤ × ℤ) ↦
      γhat p.1 * u.coeff p.2 *
        Complex.exp (Complex.I * (((p.1 + p.2.1 : ℤ) : ℂ) * (α.1 : ℂ) +
          (p.2.2 : ℂ) * (α.2 : ℂ))) :=
    ((hγ_norm.mul_of_nonneg hu_norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr
      fun ⟨m, j₁, j₂⟩ ↦ by rw [norm_mul, norm_mul, hexp2 (m + j₁, j₂), mul_one]).of_norm
  let e : (ℤ × ℤ) × ℤ ≃ ℤ × (ℤ × ℤ) :=
    { toFun := fun p ↦ (p.1.1 - p.2, (p.2, p.1.2))
      invFun := fun p ↦ ((p.1 + p.2.1, p.2.2), p.2.1)
      left_inv := fun ⟨⟨l₁, l₂⟩, j⟩ ↦ Prod.ext (Prod.ext (sub_add_cancel l₁ j) rfl) rfl
      right_inv := fun ⟨m, ⟨j₁, j₂⟩⟩ ↦ Prod.ext (add_sub_cancel_right m j₁) rfl }
  have hreidx : Summable fun p : (ℤ × ℤ) × ℤ ↦
      γhat (p.1.1 - p.2) * u.coeff (p.2, p.1.2) *
        Complex.exp (Complex.I * ((p.1.1 : ℂ) * (α.1 : ℂ) + (p.1.2 : ℂ) * (α.2 : ℂ))) :=
    (e.summable_iff.mpr hprod_sum).congr fun ⟨⟨l₁, l₂⟩, j⟩ ↦ by simp [e]
  rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum]
  calc ∑' l : ℤ × ℤ, (mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ u).coeff l *
          Complex.exp (Complex.I * ((l.1 : ℂ) * (α.1 : ℂ) + (l.2 : ℂ) * (α.2 : ℂ)))
      = ∑' p : (ℤ × ℤ) × ℤ, γhat (p.1.1 - p.2) * u.coeff (p.2, p.1.2) *
          Complex.exp (Complex.I * ((p.1.1 : ℂ) * (α.1 : ℂ) + (p.1.2 : ℂ) * (α.2 : ℂ))) := by
        rw [hreidx.tsum_prod]
        exact tsum_congr fun ⟨l₁, l₂⟩ ↦ by rw [coeff_mulPeriodicCLM, ← tsum_mul_right]
    _ = ∑' p : ℤ × (ℤ × ℤ), γhat p.1 * u.coeff p.2 *
          Complex.exp (Complex.I * (((p.1 + p.2.1 : ℤ) : ℂ) * (α.1 : ℂ) +
            (p.2.2 : ℂ) * (α.2 : ℂ))) := by
        rw [← e.tsum_eq]; exact tsum_congr fun ⟨⟨l₁, l₂⟩, j⟩ ↦ by simp [e]
    _ = (∑' m : ℤ, γhat m * Complex.exp (Complex.I * (m : ℂ) * (α.1 : ℂ))) *
          ∑' j : ℤ × ℤ, u.coeff j *
            Complex.exp (Complex.I * ((j.1 : ℂ) * (α.1 : ℂ) + (j.2 : ℂ) * (α.2 : ℂ))) := by
        rw [hprod_sum.tsum_prod, ← tsum_mul_right]
        refine tsum_congr fun m ↦ ?_
        rw [← tsum_mul_left]
        refine tsum_congr fun ⟨j₁, j₂⟩ ↦ ?_
        have hexp_mul :
            Complex.exp (Complex.I * (m : ℂ) * (α.1 : ℂ)) *
              Complex.exp (Complex.I * ((j₁ : ℂ) * (α.1 : ℂ) + (j₂ : ℂ) * (α.2 : ℂ))) =
            Complex.exp (Complex.I * (((m + j₁ : ℤ) : ℂ) * (α.1 : ℂ) + (j₂ : ℂ) * (α.2 : ℂ))) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [← hexp_mul]; ring

theorem mulPeriodicCLM_mem_sliceSubspace (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C) (hρ_pos : 0 < ρ)
    (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    {l : ℤ} {u : AnalyticTorusFn ρ} (hu : u ∈ sliceSubspace ρ l) :
    mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ u ∈ sliceSubspace ρ l := by
  rw [mem_sliceSubspace_iff] at hu ⊢
  intro j₁ j₂ hj₂; rw [coeff_mulPeriodicCLM]; simp [hu _ j₂ hj₂]

theorem mulPeriodicCLM_mem_periodicSubspace (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    {u : AnalyticTorusFn ρ} (hu : u ∈ periodicSubspace ρ) :
    mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ u ∈ periodicSubspace ρ :=
  mulPeriodicCLM_mem_sliceSubspace γhat hC hρ_pos hρ_lt hγ hu

theorem mulPeriodicCLM_mem_quasiPeriodicSubspace (γhat : ℤ → ℂ) {C ρ₁ ρ : ℝ} (hC : 0 ≤ C)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < ρ₁) (hγ : ∀ j : ℤ, ‖γhat j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|))
    {u : AnalyticTorusFn ρ} (hu : u ∈ quasiPeriodicSubspace ρ) :
    mulPeriodicCLM γhat hC hρ_pos hρ_lt hγ u ∈ quasiPeriodicSubspace ρ := by
  rw [mem_quasiPeriodicSubspace_iff] at hu ⊢
  intro j₁; rw [coeff_mulPeriodicCLM]; simp [hu]

/-! ### Section 2: Strip Analyticity and Exponential Fourier Decay of the 9 Coefficient Functions -/

/-- 1D complex strip evaluation `\tilde{\eta}(z) = \eta(z, 0)`. -/
noncomputable def eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  η.evalC (z, 0)

theorem eta1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    eta1DC η z = η.evalC (z, 0) := by rw [eta1DC]

/-- 1D derivative `\partial_\alpha \tilde{\eta}(z)` with symbol `i j_1`. -/
noncomputable def d1Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  AnalyticTorusFn.symbolEvalC η (fun j ↦ Complex.I * (j.1 : ℂ)) (z, 0)

theorem d1Eta1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    d1Eta1DC η z = AnalyticTorusFn.symbolEvalC η (fun j ↦ Complex.I * (j.1 : ℂ)) (z, 0) := by
  rw [d1Eta1DC]

/-- 1D Hilbert derivative `H \partial_\alpha \tilde{\eta}(z)` with symbol `|j_1|`. -/
noncomputable def hd1Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  AnalyticTorusFn.symbolEvalC η (fun j ↦ ((|(j.1 : ℝ)| : ℝ) : ℂ)) (z, 0)

theorem hd1Eta1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    hd1Eta1DC η z =
      AnalyticTorusFn.symbolEvalC η (fun j ↦ ((|(j.1 : ℝ)| : ℝ) : ℂ)) (z, 0) := by
  rw [hd1Eta1DC]

/-- 1D second derivative `\partial_\alpha^2 \tilde{\eta}(z)` with symbol `-j_1^2`. -/
noncomputable def d2Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  AnalyticTorusFn.symbolEvalC η (fun j ↦ -((j.1 : ℂ) ^ 2)) (z, 0)

theorem d2Eta1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    d2Eta1DC η z = AnalyticTorusFn.symbolEvalC η (fun j ↦ -((j.1 : ℂ) ^ 2)) (z, 0) := by
  rw [d2Eta1DC]

/-- 1D Hilbert second derivative `H \partial_\alpha^2 \tilde{\eta}(z)` with symbol
`i j_1 |j_1|`. -/
noncomputable def hd2Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  AnalyticTorusFn.symbolEvalC η (fun j ↦ Complex.I * (j.1 : ℂ) * ((|(j.1 : ℝ)| : ℝ) : ℂ)) (z, 0)

theorem hd2Eta1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    hd2Eta1DC η z = AnalyticTorusFn.symbolEvalC η
      (fun j ↦ Complex.I * (j.1 : ℂ) * ((|(j.1 : ℝ)| : ℝ) : ℂ)) (z, 0) := by
  rw [hd2Eta1DC]

/-- 1D complexified arclength-squared element
`\tilde{J}(z) = (1 + H \partial_\alpha \tilde{\eta}(z))^2 + (\partial_\alpha \tilde{\eta}(z))^2`. -/
noncomputable def arclengthSq1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  (1 + hd1Eta1DC η z) ^ 2 + (d1Eta1DC η z) ^ 2

theorem arclengthSq1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    arclengthSq1DC η z = (1 + hd1Eta1DC η z) ^ 2 + (d1Eta1DC η z) ^ 2 := by
  rw [arclengthSq1DC]

/-- Real-valued arclength-squared element `\tilde{J}(\alpha) = \mathrm{Re} \tilde{J}(\alpha)`
for real `\alpha`. -/
noncomputable def arclengthSq1DR {σ : ℝ} (η : AnalyticTorusFn σ) (α : ℝ) : ℝ :=
  (arclengthSq1DC η α).re

theorem arclengthSq1DR_def {σ : ℝ} (η : AnalyticTorusFn σ) (α : ℝ) :
    arclengthSq1DR η α = (arclengthSq1DC η α).re := by
  rw [arclengthSq1DR]

/-- Principal-branch complex power `\tilde{J}(z)^{-3/2} = \exp(-(3/2) \log \tilde{J}(z))`. -/
noncomputable def invArclengthPow321DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  Complex.exp (-(3 / 2 : ℂ) * Complex.log (arclengthSq1DC η z))

theorem invArclengthPow321DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    invArclengthPow321DC η z = Complex.exp (-(3 / 2 : ℂ) * Complex.log (arclengthSq1DC η z)) := by
  rw [invArclengthPow321DC]

/-- 1D complexified curvature
`\tilde{\kappa}(z) = ((1 + H \partial_\alpha \tilde{\eta}) \partial_\alpha^2 \tilde{\eta}
  - (\partial_\alpha \tilde{\eta}) (H \partial_\alpha^2 \tilde{\eta})) \tilde{J}(z)^{-3/2}`. -/
noncomputable def curvature1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) : ℂ :=
  ((1 + hd1Eta1DC η z) * d2Eta1DC η z - d1Eta1DC η z * hd2Eta1DC η z) *
    invArclengthPow321DC η z

theorem curvature1DC_def {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    curvature1DC η z =
      ((1 + hd1Eta1DC η z) * d2Eta1DC η z - d1Eta1DC η z * hd2Eta1DC η z) *
        invArclengthPow321DC η z := by
  rw [curvature1DC]

theorem invArclengthPow321DC_ofReal {σ : ℝ} (η : AnalyticTorusFn σ) {α : ℝ}
    (him : (arclengthSq1DC η α).im = 0) (hpos : 0 < arclengthSq1DR η α) :
    invArclengthPow321DC η α = (((arclengthSq1DR η α) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) := by
  have hJeq : arclengthSq1DC η α = ((arclengthSq1DR η α : ℝ) : ℂ) :=
    Complex.ext (by rw [arclengthSq1DR_def]; simp) (by simp [him])
  rw [invArclengthPow321DC_def, hJeq, ← Complex.ofReal_log hpos.le]
  rw [Real.rpow_def_of_pos hpos, Complex.ofReal_exp]
  congr 1; push_cast; ring

private theorem coeff_neg_eq_conj_of_real_evalR {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (f.evalR α).im = 0) (j : ℤ × ℤ) :
    f.coeff (-j.1, -j.2) = starRingEnd ℂ (f.coeff j) := by
  rw [AnalyticTorusFn.coeff_eq_integral_evalR hσ f (-j.1, -j.2),
    AnalyticTorusFn.coeff_eq_integral_evalR hσ f j]
  have hconj_int (g : ℝ → ℂ) :
      starRingEnd ℂ (∫ x in (0 : ℝ)..2 * π, g x) = ∫ x in (0 : ℝ)..2 * π, starRingEnd ℂ (g x) := by
    have h1 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
      (Complex.conjCLE.toContinuousLinearMap) (f := g) (a := (0 : ℝ)) (b := 2 * π)
    by_cases hg : IntervalIntegrable g volume (0 : ℝ) (2 * π)
    · exact (h1 hg).symm
    · have hg' : ¬ IntervalIntegrable (fun x ↦ starRingEnd ℂ (g x)) volume (0 : ℝ) (2 * π) := by
        intro h
        have hcomp : IntervalIntegrable (fun x ↦ Complex.conjCLE (Complex.conjCLE (g x)))
            volume (0 : ℝ) (2 * π) :=
          ⟨(Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1),
           (Complex.conjCLE.toContinuousLinearMap.integrable_comp h.2)⟩
        exact hg (by simpa using hcomp)
      rw [intervalIntegral.integral_undef hg, intervalIntegral.integral_undef hg', map_zero]
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal]
  rw [hconj_int]
  congr 1
  refine intervalIntegral.integral_congr fun α₂ _ ↦ ?_
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, ← Complex.exp_conj]
  rw [hconj_int]
  congr 1
  · congr 1
    simp only [Int.cast_neg, map_neg, Complex.conj_I, map_intCast]
    ring
  · congr 1
    refine intervalIntegral.integral_congr fun α₁ _ ↦ ?_
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_eq_iff_im.mpr (hreal (α₁, α₂))]
    congr 2
    simp only [Int.cast_neg, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal]
    ring

theorem im_d1Eta1DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) :
    (d1Eta1DC η α).im = 0 := by
  rw [d1Eta1DC_def]
  have := AnalyticTorusFn.im_symbolEvalC_eq_zero η (fun j ↦ Complex.I * (j.1 : ℂ))
    (coeff_neg_eq_conj_of_real_evalR hσ η hreal)
    (fun j ↦ by simp [map_mul, Complex.conj_I]) (α, 0)
  simpa using this

theorem im_hd1Eta1DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) :
    (hd1Eta1DC η α).im = 0 := by
  rw [hd1Eta1DC_def]
  have := AnalyticTorusFn.im_symbolEvalC_eq_zero η (fun j ↦ ((|(j.1 : ℝ)| : ℝ) : ℂ))
    (coeff_neg_eq_conj_of_real_evalR hσ η hreal)
    (fun j ↦ by simp) (α, 0)
  simpa using this

theorem im_arclengthSq1DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) :
    (arclengthSq1DC η α).im = 0 := by
  rw [arclengthSq1DC_def]
  have h1 := im_hd1Eta1DC_ofReal hσ η hreal α
  have h2 := im_d1Eta1DC_ofReal hσ η hreal α
  simp [sq, Complex.add_im, Complex.mul_im, h1, h2]

theorem arclengthSq1DR_nonneg {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) :
    0 ≤ arclengthSq1DR η α := by
  rw [arclengthSq1DR_def, arclengthSq1DC_def]
  have h1 := im_hd1Eta1DC_ofReal hσ η hreal α
  have h2 := im_d1Eta1DC_ofReal hσ η hreal α
  have hre : ((1 + hd1Eta1DC η α) ^ 2 + (d1Eta1DC η α) ^ 2).re =
      (1 + (hd1Eta1DC η α).re) ^ 2 + ((d1Eta1DC η α).re) ^ 2 := by
    simp [sq, Complex.add_re, Complex.mul_re, h1, h2]
  rw [hre]
  positivity

theorem arclengthSq1DR_pos {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0) (α : ℝ) :
    0 < arclengthSq1DR η α := by
  refine lt_of_le_of_ne (arclengthSq1DR_nonneg hσ η hreal α) ?_
  intro h0
  apply hJ α
  exact Complex.ext (by rw [← arclengthSq1DR_def, ← h0]; simp)
    (by rw [im_arclengthSq1DC_ofReal hσ η hreal α]; simp)

private theorem differentiableOn_1d_symbol {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (m : ℤ × ℤ → ℂ) (M₀ : ℝ)
    (hm : ∀ j : ℤ × ℤ, ‖m j‖ ≤ M₀ * (1 + |(j.1 : ℝ)| + |(j.2 : ℝ)|) ^ 2) :
    DifferentiableOn ℂ (fun z : ℂ ↦ AnalyticTorusFn.symbolEvalC η m (z, 0))
      {z : ℂ | |z.im| < σ} := by
  have h2 := AnalyticTorusFn.differentiableOn_symbolEvalC η m M₀ hm
  have him : Differentiable ℂ (fun z : ℂ ↦ (z, (0 : ℂ))) :=
    differentiable_id.prodMk (differentiable_const 0)
  exact h2.comp him.differentiableOn fun z hz ↦ ⟨hz, by simpa using hσ⟩

private theorem differentiableOn_d1Eta1DC {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ) :
    DifferentiableOn ℂ (d1Eta1DC η) {z : ℂ | |z.im| < σ} :=
  differentiableOn_1d_symbol hσ η (fun j ↦ Complex.I * (j.1 : ℂ)) 1 fun j ↦ by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, one_mul]
    nlinarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ), sq_nonneg (|(j.1 : ℝ)| - 1)]

private theorem differentiableOn_hd1Eta1DC {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ) :
    DifferentiableOn ℂ (hd1Eta1DC η) {z : ℂ | |z.im| < σ} :=
  differentiableOn_1d_symbol hσ η (fun j ↦ ((|(j.1 : ℝ)| : ℝ) : ℂ)) 1 fun j ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_abs, one_mul]
    nlinarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ), sq_nonneg (|(j.1 : ℝ)| - 1)]

private theorem differentiableOn_d2Eta1DC {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ) :
    DifferentiableOn ℂ (d2Eta1DC η) {z : ℂ | |z.im| < σ} :=
  differentiableOn_1d_symbol hσ η (fun j ↦ -((j.1 : ℂ) ^ 2)) 1 fun j ↦ by
    rw [norm_neg, norm_pow, Complex.norm_intCast, one_mul]
    nlinarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ)]

private theorem differentiableOn_hd2Eta1DC {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ) :
    DifferentiableOn ℂ (hd2Eta1DC η) {z : ℂ | |z.im| < σ} :=
  differentiableOn_1d_symbol hσ η
    (fun j ↦ Complex.I * (j.1 : ℂ) * ((|(j.1 : ℝ)| : ℝ) : ℂ)) 1 fun j ↦ by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast,
        Complex.norm_real, Real.norm_eq_abs, abs_abs, one_mul, ← sq]
      nlinarith [abs_nonneg (j.1 : ℝ), abs_nonneg (j.2 : ℝ)]

private theorem differentiableOn_arclengthSq1DC {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ) :
    DifferentiableOn ℂ (arclengthSq1DC η) {z : ℂ | |z.im| < σ} := by
  rw [show arclengthSq1DC η = fun z ↦ (1 + hd1Eta1DC η z) ^ 2 + (d1Eta1DC η z) ^ 2 from
    funext (arclengthSq1DC_def η)]
  exact (((differentiableOn_const 1).add (differentiableOn_hd1Eta1DC hσ η)).pow 2).add
    ((differentiableOn_d1Eta1DC hσ η).pow 2)

private theorem periodic_d1Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    d1Eta1DC η (z + 2 * π) = d1Eta1DC η z := AnalyticTorusFn.symbolEvalC_periodic_fst η _ (z, 0)

private theorem periodic_hd1Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    hd1Eta1DC η (z + 2 * π) = hd1Eta1DC η z := AnalyticTorusFn.symbolEvalC_periodic_fst η _ (z, 0)

private theorem periodic_d2Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    d2Eta1DC η (z + 2 * π) = d2Eta1DC η z := AnalyticTorusFn.symbolEvalC_periodic_fst η _ (z, 0)

private theorem periodic_hd2Eta1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    hd2Eta1DC η (z + 2 * π) = hd2Eta1DC η z := AnalyticTorusFn.symbolEvalC_periodic_fst η _ (z, 0)

private theorem periodic_arclengthSq1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    arclengthSq1DC η (z + 2 * π) = arclengthSq1DC η z := by
  rw [arclengthSq1DC_def, arclengthSq1DC_def, periodic_hd1Eta1DC, periodic_d1Eta1DC]

private theorem periodic_invArclengthPow321DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    invArclengthPow321DC η (z + 2 * π) = invArclengthPow321DC η z := by
  rw [invArclengthPow321DC_def, invArclengthPow321DC_def, periodic_arclengthSq1DC]

private theorem periodic_curvature1DC {σ : ℝ} (η : AnalyticTorusFn σ) (z : ℂ) :
    curvature1DC η (z + 2 * π) = curvature1DC η z := by
  rw [curvature1DC_def, curvature1DC_def, periodic_hd1Eta1DC, periodic_d2Eta1DC,
    periodic_d1Eta1DC, periodic_hd2Eta1DC, periodic_invArclengthPow321DC]

private theorem shift_to_strip_box (z : ℂ) :
    ∃ (w : ℂ) (n : ℤ), w.re ∈ Set.Icc (0 : ℝ) (2 * π) ∧ w.im = z.im ∧
      z = w + (n : ℂ) * (2 * π) := by
  let x : ℝ := toIcoMod Real.two_pi_pos 0 z.re
  let n : ℤ := toIcoDiv Real.two_pi_pos 0 z.re
  have hx_mem : x ∈ Set.Ico 0 (0 + 2 * π) := toIcoMod_mem_Ico Real.two_pi_pos 0 z.re
  have hx_eq : z.re = x + (n : ℝ) * (2 * π) := by
    have h := toIcoMod_sub_self Real.two_pi_pos 0 z.re
    simp only [x, n, zsmul_eq_mul, Int.cast_neg] at h ⊢
    linarith
  refine ⟨⟨x, z.im⟩, n, ⟨hx_mem.1, by linarith [hx_mem.2]⟩, rfl, ?_⟩
  exact Complex.ext (by simp [hx_eq]) (by simp)

private theorem periodic_add_int_mul_two_pi {g : ℂ → ℂ} (hper : ∀ z : ℂ, g (z + 2 * π) = g z)
    (n : ℤ) (z : ℂ) : g (z + (n : ℂ) * (2 * π)) = g z := by
  simpa [zsmul_eq_mul] using Function.Periodic.zsmul hper n z

private theorem isCompact_strip_box (r : ℝ) :
    IsCompact {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) (2 * π) ∧ z.im ∈ Set.Icc (-r) r} := by
  have himg := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).prod
    (isCompact_Icc (a := -r) (b := r))).image Complex.equivRealProdCLM.symm.continuous
  have hset : Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) (2 * π) ×ˢ Set.Icc (-r) r) =
      {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) (2 * π) ∧ z.im ∈ Set.Icc (-r) r} := by
    ext z; simp only [Set.mem_image, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩,
      fun ⟨hre, him⟩ ↦ ⟨(z.re, z.im), ⟨hre, him⟩, Complex.equivRealProdCLM.symm_apply_apply z⟩⟩
  rwa [hset] at himg

private theorem exists_bound_on_strip_of_continuousOn_periodic {g : ℂ → ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hper : ∀ z : ℂ, g (z + 2 * π) = g z)
    (hcont : ContinuousOn g {z : ℂ | |z.im| ≤ r}) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |z.im| ≤ r → ‖g z‖ ≤ M := by
  let K : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) (2 * π) ∧ z.im ∈ Set.Icc (-r) r}
  have hK_sub : K ⊆ {z : ℂ | |z.im| ≤ r} := fun z hz ↦ abs_le.mpr hz.2
  have hK_ne : K.Nonempty := ⟨0, ⟨by simp [Real.two_pi_pos.le], by simp [hr]⟩⟩
  obtain ⟨z₀, _, hmax⟩ := (isCompact_strip_box r).exists_isMaxOn hK_ne
    (continuous_norm.comp_continuousOn (hcont.mono hK_sub))
  refine ⟨‖g z₀‖, norm_nonneg _, fun z hz ↦ ?_⟩
  obtain ⟨w, n, hw_re, hw_im, rfl⟩ := shift_to_strip_box z
  rw [periodic_add_int_mul_two_pi hper n w]
  exact hmax ⟨hw_re, abs_le.mp (hw_im.symm ▸ hz)⟩

/-- Positive lower bound on `\mathrm{Re} \tilde{J}(z)` in a horizontal complex strip
`|Im z| ≤ ρ₁` with `0 < ρ₁ < σ`. -/
theorem exists_strip_arclengthSq1DC_re_pos {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0) :
    ∃ ρ₁ m : ℝ, 0 < ρ₁ ∧ ρ₁ < σ ∧ 0 < m ∧
      ∀ z : ℂ, |z.im| ≤ ρ₁ → m ≤ (arclengthSq1DC η z).re := by
  have hdiff := differentiableOn_arclengthSq1DC hσ η
  have hcontR : Continuous (arclengthSq1DR η) := by
    have hc : Continuous (fun α : ℝ ↦ arclengthSq1DC η (α : ℂ)) :=
      hdiff.continuousOn.comp_continuous Complex.continuous_ofReal fun _ ↦ by simpa using hσ
    exact Complex.continuous_re.comp hc
  have hIcc_ne : (Set.Icc (0 : ℝ) (2 * π)).Nonempty := ⟨0, le_rfl, Real.two_pi_pos.le⟩
  obtain ⟨α₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcontR.continuousOn
  set m₀ : ℝ := arclengthSq1DR η α₀
  have hm₀_pos : 0 < m₀ := arclengthSq1DR_pos hσ η hreal hJ α₀
  have hreal_lb : ∀ α : ℝ, m₀ ≤ arclengthSq1DR η α := fun α ↦ by
    obtain ⟨w, n, hw_re, hw_im, hzw⟩ := shift_to_strip_box (α : ℂ)
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hw_im)
    have hper_α : arclengthSq1DC η (α : ℂ) = arclengthSq1DC η (w.re : ℂ) := by
      rw [hzw, periodic_add_int_mul_two_pi (periodic_arclengthSq1DC η) n w]
      exact congrArg (arclengthSq1DC η) hw_eq
    have hre : arclengthSq1DR η α = arclengthSq1DR η w.re := by
      rw [arclengthSq1DR_def, arclengthSq1DR_def, hper_α]
    rw [hre]
    exact hmin hw_re
  let K : Set ℂ := {z : ℂ | z.re ∈ Set.Icc (0 : ℝ) (2 * π) ∧ z.im ∈ Set.Icc (-(σ / 2)) (σ / 2)}
  have hK_sub : K ⊆ {z : ℂ | |z.im| < σ} := fun z hz ↦ by
    have h1 : |z.im| ≤ σ / 2 := abs_le.mpr hz.2
    exact h1.trans_lt (half_lt_self hσ)
  have hunif : UniformContinuousOn (arclengthSq1DC η) K :=
    (isCompact_strip_box (σ / 2)).uniformContinuousOn_of_continuous
      (hdiff.continuousOn.mono hK_sub)
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (m₀ / 2) (half_pos hm₀_pos)
  let ρ₁ : ℝ := min (σ / 2) (δ / 2)
  have hρ₁_pos : 0 < ρ₁ := lt_min (half_pos hσ) (half_pos hδ_pos)
  have hρ₁_lt_σ : ρ₁ < σ := (min_le_left _ _).trans_lt (half_lt_self hσ)
  have hρ₁_lt_δ : ρ₁ < δ := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
  refine ⟨ρ₁, m₀ / 2, hρ₁_pos, hρ₁_lt_σ, half_pos hm₀_pos, fun z hz ↦ ?_⟩
  obtain ⟨w, n, hw_re, hw_im, hzw⟩ := shift_to_strip_box z
  rw [hzw, periodic_add_int_mul_two_pi (periodic_arclengthSq1DC η) n w]
  have hw_im_le : |w.im| ≤ ρ₁ := hw_im.symm ▸ hz
  have hwK : w ∈ K := ⟨hw_re, abs_le.mp (hw_im_le.trans (min_le_left _ _))⟩
  have hwrK : (w.re : ℂ) ∈ K :=
    ⟨by simpa using hw_re, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hdist : dist w (w.re : ℂ) < δ := by
    rw [Complex.dist_eq]
    have hsub : w - (w.re : ℂ) = (w.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    exact hw_im_le.trans_lt hρ₁_lt_δ
  have hclose : ‖arclengthSq1DC η w - arclengthSq1DC η (w.re : ℂ)‖ < m₀ / 2 := by
    simpa [Complex.dist_eq] using hδ w hwK (w.re : ℂ) hwrK hdist
  have hre_diff : |(arclengthSq1DC η w).re - (arclengthSq1DC η (w.re : ℂ)).re| < m₀ / 2 := by
    have := Complex.abs_re_le_norm (arclengthSq1DC η w - arclengthSq1DC η (w.re : ℂ))
    simpa [Complex.sub_re] using this.trans_lt hclose
  have hlb := hreal_lb w.re
  rw [arclengthSq1DR_def] at hlb
  linarith [(abs_lt.mp hre_diff).1]

/-- 1D Fourier coefficient of a `2π`-periodic function `g : ℂ → ℂ` restricted to `ℝ`. -/
noncomputable def stripFourierCoeff (g : ℂ → ℂ) (hper : ∀ z : ℂ, g (z + 2 * π) = g z) (n : ℤ) :
    ℂ :=
  fourierCoeff (T := 2 * π)
    (Function.Periodic.lift (f := fun x : ℝ ↦ g (x : ℂ))
      (fun x ↦ by simpa [Complex.ofReal_add] using hper (x : ℂ))) n

theorem norm_stripFourierCoeff_le {g : ℂ → ℂ} {δ M : ℝ} (hδ : 0 ≤ δ)
    (hper : ∀ z : ℂ, g (z + 2 * π) = g z)
    (hg : DifferentiableOn ℂ g {z : ℂ | |z.im| ≤ δ})
    (hM : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M) (n : ℤ) :
    ‖stripFourierCoeff g hper n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := by
  have hT_ne : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have h := TauCeti.norm_fourierCoeff_le_of_differentiableOn_strip (T := 2 * π) hδ
    (f := Function.Periodic.lift (f := fun x : ℝ ↦ g (x : ℂ))
      (fun x ↦ by simpa [Complex.ofReal_add] using hper (x : ℂ)))
    (g := g) (fun _ ↦ rfl) (fun z _ ↦ by simpa using hper z) hg hM n
  refine h.trans_eq ?_
  congr 2
  field_simp

theorem tsum_stripFourierCoeff_eq {g : ℂ → ℂ} {δ M : ℝ} (hδ : 0 < δ)
    (hper : ∀ z : ℂ, g (z + 2 * π) = g z)
    (hg : DifferentiableOn ℂ g {z : ℂ | |z.im| ≤ δ})
    (hM : ∀ z : ℂ, |z.im| ≤ δ → ‖g z‖ ≤ M) (α : ℝ) :
    (∑' n : ℤ, stripFourierCoeff g hper n * Complex.exp (Complex.I * (n : ℂ) * (α : ℂ))) =
      g (α : ℂ) := by
  let fR : ℝ → ℂ := fun x ↦ g (x : ℂ)
  have hfR_per : Function.Periodic fR (2 * π) := fun x ↦ by
    simpa [fR, Complex.ofReal_add] using hper (x : ℂ)
  have hfR_cont : Continuous fR :=
    hg.continuousOn.comp_continuous Complex.continuous_ofReal fun _ ↦ by simp [hδ.le]
  let fC : C(AddCircle (2 * π), ℂ) :=
    ⟨hfR_per.lift, by
      rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
      exact hfR_cont⟩
  have hbound : ∀ n : ℤ, ‖fourierCoeff (⇑fC) n‖ ≤ M * Real.exp (-δ * |(n : ℝ)|) := fun n ↦
    norm_stripFourierCoeff_le hδ.le hper hg hM n
  have hsum : Summable (fourierCoeff (⇑fC)) :=
    (((AnalyticTorusFn.summable_exp_neg_mul_abs hδ).mul_left M).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hbound).of_norm
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum (α : AddCircle (2 * π))
  have heq := hpt.tsum_eq
  have h2pi_ne : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine (tsum_congr fun n : ℤ ↦ ?_).trans heq
  rw [smul_eq_mul, fourier_coe_apply]
  congr 2
  push_cast
  field_simp

/-- The nine strip-holomorphic coefficient functions of the linearized operator about a periodic
wave together with their common strip radius `ρ₁ ∈ (0, σ)` and exponential Fourier decay constant
`C`. -/
structure PeriodicCoeffStrip {σ : ℝ} (η : AnalyticTorusFn σ) (b : ℝ) where
  /-- Common exponential decay rate `ρ₁ ∈ (0, σ)`. -/
  ρ₁ : ℝ
  /-- Common Fourier decay constant `C ≥ 0`. -/
  C : ℝ
  /-- Strict positivity of `ρ₁`. -/
  hρ₁_pos : 0 < ρ₁
  /-- Strict inequality `ρ₁ < σ`. -/
  hρ₁_lt : ρ₁ < σ
  /-- Nonnegativity of `C`. -/
  hC_nonneg : 0 ≤ C
  /-- Strict positivity of `Re (arclengthSq1DC η z)` on the strip `|Im z| ≤ ρ₁`. -/
  hJ_re_pos : ∀ z : ℂ, |z.im| ≤ ρ₁ → 0 < (arclengthSq1DC η z).re
  /-- Fourier coefficients of the nine periodic multiplier functions:
  `0`: `1/(2J̃)`, `1`: `κ̃`, `2`: `b/(2J̃²)`, `3`: `1+H∂_α η̃`, `4`: `∂_α η̃`,
  `5`: `3κ̃/(2J̃)`, `6`: `J̃^{-3/2}`, `7`: `∂_α² η̃`, `8`: `H∂_α² η̃`. -/
  coeff : Fin 9 → ℤ → ℂ
  /-- Common exponential decay bound `‖coeff i j‖ ≤ C * exp (-ρ₁ * |j|)`. -/
  hbound : ∀ (i : Fin 9) (j : ℤ), ‖coeff i j‖ ≤ C * Real.exp (-ρ₁ * |(j : ℝ)|)
  /-- Pointwise Fourier series evaluation of each of the nine coefficient functions on `ℝ`. -/
  heval : ∀ (i : Fin 9) (α : ℝ),
    (∑' j : ℤ, coeff i j * Complex.exp (Complex.I * (j : ℂ) * (α : ℂ))) =
      match i with
      | ⟨0, _⟩ => 1 / (2 * arclengthSq1DC η α)
      | ⟨1, _⟩ => curvature1DC η α
      | ⟨2, _⟩ => (b : ℂ) / (2 * arclengthSq1DC η α ^ 2)
      | ⟨3, _⟩ => 1 + hd1Eta1DC η α
      | ⟨4, _⟩ => d1Eta1DC η α
      | ⟨5, _⟩ => 3 * curvature1DC η α / (2 * arclengthSq1DC η α)
      | ⟨6, _⟩ => invArclengthPow321DC η α
      | ⟨7, _⟩ => d2Eta1DC η α
      | ⟨8, _⟩ => hd2Eta1DC η α

/-- Existence of a common strip radius and exponential Fourier decay constant for all nine
periodic multiplier functions in the linearization about a real-valued periodic wave. -/
theorem exists_periodicCoeffStrip {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ) (b : ℝ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0) :
    Nonempty (PeriodicCoeffStrip η b) := by
  obtain ⟨ρ₁, m, hρ₁_pos, hρ₁_lt, hm_pos, hJ_re⟩ :=
    exists_strip_arclengthSq1DC_re_pos hσ η hreal hJ
  let S : Set ℂ := {z : ℂ | |z.im| ≤ ρ₁}
  have hS_sub : S ⊆ {z : ℂ | |z.im| < σ} := fun z hz ↦ hz.trans_lt hρ₁_lt
  have hJ_slit : ∀ z ∈ S, arclengthSq1DC η z ∈ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hm_pos.trans_le (hJ_re z hz)))
  have hJ_ne : ∀ z ∈ S, arclengthSq1DC η z ≠ 0 := fun z hz ↦
    Complex.slitPlane_ne_zero (hJ_slit z hz)
  have hd1_diff := (differentiableOn_d1Eta1DC hσ η).mono hS_sub
  have hhd1_diff := (differentiableOn_hd1Eta1DC hσ η).mono hS_sub
  have hd2_diff := (differentiableOn_d2Eta1DC hσ η).mono hS_sub
  have hhd2_diff := (differentiableOn_hd2Eta1DC hσ η).mono hS_sub
  have hJ_diff := (differentiableOn_arclengthSq1DC hσ η).mono hS_sub
  have h1hd1_diff : DifferentiableOn ℂ (fun z ↦ 1 + hd1Eta1DC η z) S :=
    (differentiableOn_const 1).add hhd1_diff
  have hinvJ32_diff : DifferentiableOn ℂ (invArclengthPow321DC η) S := by
    rw [show invArclengthPow321DC η =
        fun z ↦ Complex.exp (-(3 / 2 : ℂ) * Complex.log (arclengthSq1DC η z)) from
      funext (invArclengthPow321DC_def η)]
    intro z hz
    exact Complex.differentiableAt_exp.comp_differentiableWithinAt z
      (((Complex.differentiableAt_log (hJ_slit z hz)).comp_differentiableWithinAt z
        (hJ_diff z hz)).const_mul (-(3 / 2 : ℂ)))
  have hkappa_diff : DifferentiableOn ℂ (curvature1DC η) S := by
    rw [show curvature1DC η = fun z ↦
        ((1 + hd1Eta1DC η z) * d2Eta1DC η z - d1Eta1DC η z * hd2Eta1DC η z) *
          invArclengthPow321DC η z from funext (curvature1DC_def η)]
    exact ((h1hd1_diff.mul hd2_diff).sub (hd1_diff.mul hhd2_diff)).mul hinvJ32_diff
  let g : Fin 9 → ℂ → ℂ := fun i z ↦
    match i with
    | ⟨0, _⟩ => 1 / (2 * arclengthSq1DC η z)
    | ⟨1, _⟩ => curvature1DC η z
    | ⟨2, _⟩ => (b : ℂ) / (2 * arclengthSq1DC η z ^ 2)
    | ⟨3, _⟩ => 1 + hd1Eta1DC η z
    | ⟨4, _⟩ => d1Eta1DC η z
    | ⟨5, _⟩ => 3 * curvature1DC η z / (2 * arclengthSq1DC η z)
    | ⟨6, _⟩ => invArclengthPow321DC η z
    | ⟨7, _⟩ => d2Eta1DC η z
    | ⟨8, _⟩ => hd2Eta1DC η z
  have hg_diff : ∀ i : Fin 9, DifferentiableOn ℂ (g i) S := fun i ↦ by
    fin_cases i
    · exact (differentiableOn_const 1).div ((differentiableOn_const 2).mul hJ_diff)
        (fun z hz ↦ mul_ne_zero two_ne_zero (hJ_ne z hz))
    · exact hkappa_diff
    · exact (differentiableOn_const (b : ℂ)).div ((differentiableOn_const 2).mul (hJ_diff.pow 2))
        (fun z hz ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (hJ_ne z hz)))
    · exact h1hd1_diff
    · exact hd1_diff
    · exact ((differentiableOn_const 3).mul hkappa_diff).div
        ((differentiableOn_const 2).mul hJ_diff) (fun z hz ↦ mul_ne_zero two_ne_zero (hJ_ne z hz))
    · exact hinvJ32_diff
    · exact hd2_diff
    · exact hhd2_diff
  have hg_per : ∀ (i : Fin 9) (z : ℂ), g i (z + 2 * π) = g i z := fun i z ↦ by
    fin_cases i <;>
      simp only [g, periodic_arclengthSq1DC, periodic_curvature1DC, periodic_hd1Eta1DC,
        periodic_d1Eta1DC, periodic_invArclengthPow321DC, periodic_d2Eta1DC, periodic_hd2Eta1DC]
  have hM_ex : ∀ i : Fin 9, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, |z.im| ≤ ρ₁ → ‖g i z‖ ≤ M := fun i ↦
    exists_bound_on_strip_of_continuousOn_periodic hρ₁_pos.le (hg_per i) (hg_diff i).continuousOn
  choose M hM_nn hM using hM_ex
  let C : ℝ := ∑ i : Fin 9, M i
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hM_nn i
  have hC_le : ∀ (i : Fin 9) (z : ℂ), |z.im| ≤ ρ₁ → ‖g i z‖ ≤ C := fun i z hz ↦
    (hM i z hz).trans (Finset.single_le_sum (fun j _ ↦ hM_nn j) (Finset.mem_univ i))
  exact ⟨⟨ρ₁, C, hρ₁_pos, hρ₁_lt, hC_nn, fun z hz ↦ hm_pos.trans_le (hJ_re z hz),
    fun i ↦ stripFourierCoeff (g i) (hg_per i),
    fun i ↦ norm_stripFourierCoeff_le hρ₁_pos.le (hg_per i) (hg_diff i) (hC_le i),
    fun i α ↦ tsum_stripFourierCoeff_eq hρ₁_pos (hg_per i) (hg_diff i) (hC_le i) α⟩⟩

/-! ### Section 3: The Bounded Linearized Residual Operator, Appendix B Theorem & `thm:bdd` -/

/-- Pointwise evaluation formula for the unprojected linearized residual about a periodic profile
`(\eta, \tau, b)` evaluated at `(\dot{\eta}, \dot{\tau}, \dot{b})` and
`\alpha = (\alpha_1, \alpha_2) \in \mathbb{R}^2`. -/
noncomputable def linResidualUnprojPointwise {σ σ₁ ρ : ℝ} (hρ_σ₁ : ρ < σ₁) (k g τ b : ℝ)
    (η : AnalyticTorusFn σ) (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) (α : ℝ × ℝ) : ℂ :=
  let ηdot := qdot.1
  let τdot := qdot.2.1
  let bdot := qdot.2.2
  let J := arclengthSq1DC η α.1
  let κ := curvature1DC η α.1
  let Jdot := 2 * ((1 + hd1Eta1DC η α.1) * (hilbertDirDerivCLM hρ_σ₁ k ηdot).evalR α +
    d1Eta1DC η α.1 * (dirDerivCLM hρ_σ₁ k ηdot).evalR α)
  let κdot := -(3 * κ / (2 * J)) * Jdot +
    invArclengthPow321DC η α.1 *
      (d2Eta1DC η α.1 * (hilbertDirDerivCLM hρ_σ₁ k ηdot).evalR α +
        (1 + hd1Eta1DC η α.1) * (dirDerivSqCLM hρ_σ₁ k ηdot).evalR α -
        hd2Eta1DC η α.1 * (dirDerivCLM hρ_σ₁ k ηdot).evalR α -
        d1Eta1DC η α.1 * (hilbertDirDerivSqCLM hρ_σ₁ k ηdot).evalR α)
  (1 / (2 * J)) * bdot - ((b : ℂ) / (2 * J ^ 2)) * Jdot +
    (g : ℂ) * ηdot.evalR α - (τ : ℂ) * κdot - κ * τdot

theorem linResidualUnprojPointwise_def {σ σ₁ ρ : ℝ} (hρ_σ₁ : ρ < σ₁) (k g τ b : ℝ)
    (η : AnalyticTorusFn σ) (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) (α : ℝ × ℝ) :
    linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot α =
      let J := arclengthSq1DC η α.1; let κ := curvature1DC η α.1
      let Jdot := 2 * ((1 + hd1Eta1DC η α.1) * (hilbertDirDerivCLM hρ_σ₁ k qdot.1).evalR α +
        d1Eta1DC η α.1 * (dirDerivCLM hρ_σ₁ k qdot.1).evalR α)
      let κdot := -(3 * κ / (2 * J)) * Jdot + invArclengthPow321DC η α.1 *
        (d2Eta1DC η α.1 * (hilbertDirDerivCLM hρ_σ₁ k qdot.1).evalR α +
          (1 + hd1Eta1DC η α.1) * (dirDerivSqCLM hρ_σ₁ k qdot.1).evalR α -
          hd2Eta1DC η α.1 * (dirDerivCLM hρ_σ₁ k qdot.1).evalR α -
          d1Eta1DC η α.1 * (hilbertDirDerivSqCLM hρ_σ₁ k qdot.1).evalR α)
      (1 / (2 * J)) * qdot.2.2 - ((b : ℂ) / (2 * J ^ 2)) * Jdot +
        (g : ℂ) * qdot.1.evalR α - (τ : ℂ) * κdot - κ * qdot.2.1 := by rfl

/-- Unprojected `(τ̇, ḃ)` part `ḃ / (2 J) - κ τ̇` in `periodicSubspace ρ`. -/
noncomputable def linResidualParamCLM {σ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_lt : ρ < d.ρ₁) : (ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ :=
  let fInv2J : AnalyticTorusFn ρ := ofPeriodicFourier (d.coeff 0) hρ_lt (d.hbound 0)
  let fKappa : AnalyticTorusFn ρ := ofPeriodicFourier (d.coeff 1) hρ_lt (d.hbound 1)
  (ContinuousLinearMap.snd ℂ ℂ ℂ).smulRight fInv2J -
    (ContinuousLinearMap.fst ℂ ℂ ℂ).smulRight fKappa

theorem norm_proj_linResidualParamCLM_le {σ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_lt : ρ < d.ρ₁) (p : ℂ × ℂ) :
    ‖projCLM ρ (linResidualParamCLM d hρ_lt p)‖ ≤
      Real.sqrt (d.C ^ 2 + d.C ^ 2 / (d.ρ₁ - ρ)) * Real.sqrt 2 *
        Real.sqrt (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) := by
  set A : ℝ := Real.sqrt (d.C ^ 2 + d.C ^ 2 / (d.ρ₁ - ρ))
  have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
  have h0 : ‖ofPeriodicFourier (d.coeff 0) hρ_lt (d.hbound 0)‖ ≤ A :=
    Real.le_sqrt_of_sq_le (norm_sq_ofPeriodicFourier_le (d.coeff 0) hρ_lt (d.hbound 0))
  have h1 : ‖ofPeriodicFourier (d.coeff 1) hρ_lt (d.hbound 1)‖ ≤ A :=
    Real.le_sqrt_of_sq_le (norm_sq_ofPeriodicFourier_le (d.coeff 1) hρ_lt (d.hbound 1))
  have hcs : ‖p.2‖ + ‖p.1‖ ≤ Real.sqrt 2 * Real.sqrt (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) := by
    have hsq : (‖p.2‖ + ‖p.1‖) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      nlinarith [sq_nonneg (‖p.2‖ - ‖p.1‖)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  calc ‖projCLM ρ (linResidualParamCLM d hρ_lt p)‖
      ≤ ‖linResidualParamCLM d hρ_lt p‖ := norm_projCLM_apply_le ρ _
    _ = ‖p.2 • ofPeriodicFourier (d.coeff 0) hρ_lt (d.hbound 0) -
          p.1 • ofPeriodicFourier (d.coeff 1) hρ_lt (d.hbound 1)‖ := rfl
    _ ≤ ‖p.2 • ofPeriodicFourier (d.coeff 0) hρ_lt (d.hbound 0)‖ +
          ‖p.1 • ofPeriodicFourier (d.coeff 1) hρ_lt (d.hbound 1)‖ := norm_sub_le _ _
    _ = ‖p.2‖ * ‖ofPeriodicFourier (d.coeff 0) hρ_lt (d.hbound 0)‖ +
          ‖p.1‖ * ‖ofPeriodicFourier (d.coeff 1) hρ_lt (d.hbound 1)‖ := by
          rw [norm_smul, norm_smul]
    _ ≤ ‖p.2‖ * A + ‖p.1‖ * A := by gcongr
    _ = A * (‖p.2‖ + ‖p.1‖) := by ring
    _ ≤ A * (Real.sqrt 2 * Real.sqrt (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hA_nn
    _ = A * Real.sqrt 2 * Real.sqrt (‖p.2‖ ^ 2 + ‖p.1‖ ^ 2) := by ring

/-- Unprojected `η̇` part of the linearized residual as a bounded linear operator
`AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ` (`0 < ρ < d.ρ₁` and `ρ < σ₁`). -/
noncomputable def linResidualEtaUnprojCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
  let M (i : Fin 9) : AnalyticTorusFn ρ →L[ℂ] AnalyticTorusFn ρ :=
    mulPeriodicCLM (d.coeff i) d.hC_nonneg hρ_pos hρ_lt (d.hbound i)
  let JdotCLM : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    (2 : ℂ) • ((M 3).comp (hilbertDirDerivCLM hρ_σ₁ k) + (M 4).comp (dirDerivCLM hρ_σ₁ k))
  let κdotCLM : AnalyticTorusFn σ₁ →L[ℂ] AnalyticTorusFn ρ :=
    (-((M 5).comp JdotCLM)) +
      (M 6).comp ((M 7).comp (hilbertDirDerivCLM hρ_σ₁ k) +
        (M 3).comp (dirDerivSqCLM hρ_σ₁ k) -
        (M 8).comp (dirDerivCLM hρ_σ₁ k) -
        (M 4).comp (hilbertDirDerivSqCLM hρ_σ₁ k))
  (-((M 2).comp JdotCLM)) + (g : ℂ) • AnalyticTorusFn.restrictRadius hρ_σ₁.le - (τ : ℂ) • κdotCLM

/-- Unprojected linearized residual operator `(η̇, τ̇, ḃ) ↦ \dot{\mathcal{R}}_{\mathrm{unproj}}`
from `AnalyticTorusFn σ₁ × ℂ × ℂ` to `AnalyticTorusFn ρ`. -/
noncomputable def linResidualUnprojCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) : (AnalyticTorusFn σ₁ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ :=
  (linResidualEtaUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ).comp
      (ContinuousLinearMap.fst ℂ (AnalyticTorusFn σ₁) (ℂ × ℂ)) +
    (linResidualParamCLM d hρ_lt).comp
      (ContinuousLinearMap.snd ℂ (AnalyticTorusFn σ₁) (ℂ × ℂ))

/-- Bounded linearized traveling water-wave residual operator
`D_q \mathcal{R}[q^{\mathrm{per}}] : (AnalyticTorusFn σ₁ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ`. -/
noncomputable def linResidualCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) : (AnalyticTorusFn σ₁ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ :=
  (projCLM ρ).comp (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ)

theorem linResidualCLM_apply {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot =
      projCLM ρ (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot) := by rfl

theorem evalR_linResidualUnprojCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) (α : ℝ × ℝ) :
    (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).evalR α =
      linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot α := by
  have heval_neg (f : AnalyticTorusFn ρ) : (-f).evalR α = -f.evalR α := by
    simpa using AnalyticTorusFn.evalR_sub hρ_pos 0 f α
  dsimp only [linResidualUnprojCLM, linResidualEtaUnprojCLM, linResidualParamCLM,
    linResidualUnprojPointwise]
  simp only [add_apply, sub_apply, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.smulRight_apply,
    AnalyticTorusFn.evalR_add hρ_pos, AnalyticTorusFn.evalR_sub hρ_pos, heval_neg,
    AnalyticTorusFn.evalR_smul, AnalyticTorusFn.evalR_restrictRadius,
    evalR_mulPeriodicCLM, evalR_ofPeriodicFourier,
    d.heval 0 α.1, d.heval 1 α.1, d.heval 2 α.1, d.heval 3 α.1, d.heval 4 α.1,
    d.heval 5 α.1, d.heval 6 α.1, d.heval 7 α.1, d.heval 8 α.1]
  ring

theorem evalR_linResidualCLM {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ) (α : ℝ × ℝ) :
    (linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).evalR α =
      linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot α -
        (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff (0, 0) := by
  rw [linResidualCLM_apply, projCLM_apply,
    AnalyticTorusFn.evalR_sub hρ_pos, evalR_linResidualUnprojCLM]
  congr 1
  rw [AnalyticTorusFn.evalR_eq_tsum, tsum_eq_single ((0, 0) : ℤ × ℤ)]
  · simp
  · intro j hj; simp [hj]

private theorem linResidualCLM_mem_of_closed {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (W : Submodule ℂ (AnalyticTorusFn ρ))
    (hproj : ∀ u ∈ W, projCLM ρ u ∈ W)
    (hM : ∀ (i : Fin 9) {u : AnalyticTorusFn ρ}, u ∈ W →
      mulPeriodicCLM (d.coeff i) d.hC_nonneg hρ_pos hρ_lt (d.hbound i) u ∈ W)
    {ηdot : AnalyticTorusFn σ₁}
    (hd1 : dirDerivCLM hρ_σ₁ k ηdot ∈ W)
    (hhd1 : hilbertDirDerivCLM hρ_σ₁ k ηdot ∈ W)
    (hd2 : dirDerivSqCLM hρ_σ₁ k ηdot ∈ W)
    (hhd2 : hilbertDirDerivSqCLM hρ_σ₁ k ηdot ∈ W)
    (hres : AnalyticTorusFn.restrictRadius hρ_σ₁.le ηdot ∈ W) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ W := by
  have hJdot := Submodule.smul_mem W (2 : ℂ) (Submodule.add_mem W (hM 3 hhd1) (hM 4 hd1))
  have hκdot := Submodule.add_mem W (Submodule.neg_mem W (hM 5 hJdot))
    (hM 6 (Submodule.sub_mem W (Submodule.sub_mem W
      (Submodule.add_mem W (hM 7 hhd1) (hM 3 hd2)) (hM 8 hd1)) (hM 4 hhd2)))
  have heta : linResidualEtaUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ ηdot ∈ W := by
    have hmem := Submodule.sub_mem W (Submodule.add_mem W (Submodule.neg_mem W (hM 2 hJdot))
      (Submodule.smul_mem W (g : ℂ) hres)) (Submodule.smul_mem W (τ : ℂ) hκdot)
    simpa only [linResidualEtaUnprojCLM, add_apply, sub_apply, neg_apply, smul_apply,
      ContinuousLinearMap.comp_apply] using hmem
  have hparam : linResidualParamCLM d hρ_lt (0, 0) = 0 := by simp [linResidualParamCLM]
  have hunproj : linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ W := by
    simp only [linResidualUnprojCLM, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', hparam, add_zero]
    exact heta
  exact hproj _ hunproj

/-- Bloch block-diagonality of the `η̇`-linearization: `linResidualCLM` maps every horizontal
slice `(sliceSubspace σ₁ l, 0, 0)` into `sliceSubspace ρ l`. -/
theorem linResidualCLM_mem_sliceSubspace {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) {l : ℤ} {ηdot : AnalyticTorusFn σ₁} (hηdot : ηdot ∈ sliceSubspace σ₁ l) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ sliceSubspace ρ l := by
  rw [mem_sliceSubspace_iff] at hηdot
  refine linResidualCLM_mem_of_closed d hρ_pos hρ_lt hρ_σ₁ k g τ (sliceSubspace ρ l)
    (fun u hu j₁ j₂ hj₂ ↦ by rw [coeff_projCLM]; split_ifs <;> [rfl; exact hu j₁ j₂ hj₂])
    (fun i _ hu ↦ mulPeriodicCLM_mem_sliceSubspace _ _ _ _ _ hu)
    (fun j₁ j₂ hj₂ ↦ by simp [hηdot j₁ j₂ hj₂])
    (fun j₁ j₂ hj₂ ↦ by simp [hηdot j₁ j₂ hj₂])
    (fun j₁ j₂ hj₂ ↦ by simp [hηdot j₁ j₂ hj₂])
    (fun j₁ j₂ hj₂ ↦ by simp [hηdot j₁ j₂ hj₂])
    (fun j₁ j₂ hj₂ ↦ by simp [hηdot j₁ j₂ hj₂])

/-- Periodic invariance: `linResidualCLM` maps `(periodicSubspace σ₁ × ℂ × ℂ)` into
`periodicSubspace ρ`. -/
theorem linResidualCLM_mem_periodicSubspace {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) {qdot : AnalyticTorusFn σ₁ × ℂ × ℂ} (hηdot : qdot.1 ∈ periodicSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot ∈ periodicSubspace ρ := by
  have h1 := linResidualCLM_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ (l := 0) hηdot
  have h2 : projCLM ρ (linResidualParamCLM d hρ_lt qdot.2) ∈ periodicSubspace ρ := by
    have hmem : linResidualParamCLM d hρ_lt qdot.2 ∈ periodicSubspace ρ :=
      Submodule.sub_mem _
        (Submodule.smul_mem _ _ (ofPeriodicFourier_mem_periodicSubspace _ hρ_lt (d.hbound 0)))
        (Submodule.smul_mem _ _ (ofPeriodicFourier_mem_periodicSubspace _ hρ_lt (d.hbound 1)))
    intro j₁ j₂ hj₂
    rw [coeff_projCLM]; split_ifs <;> [rfl; exact hmem j₁ j₂ hj₂]
  have hsplit : linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot =
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (qdot.1, 0, 0) +
        projCLM ρ (linResidualParamCLM d hρ_lt qdot.2) := by
    have hq : qdot = (qdot.1, 0, 0) + (0, qdot.2) := by rcases qdot with ⟨u, τd, bd⟩; simp
    conv_lhs => rw [hq]
    rw [map_add]
    congr 1
    simp [linResidualCLM, linResidualUnprojCLM]
  rw [hsplit]
  exact Submodule.add_mem _ h1 h2

/-- Quasi-periodic invariance: `linResidualCLM` maps `(quasiPeriodicSubspace σ₁, 0, 0)` into
`quasiPeriodicSubspace ρ`. -/
theorem linResidualCLM_mem_quasiPeriodicSubspace {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) {ηdot : AnalyticTorusFn σ₁} (hηdot : ηdot ∈ quasiPeriodicSubspace σ₁) :
    linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (ηdot, 0, 0) ∈ quasiPeriodicSubspace ρ := by
  rw [mem_quasiPeriodicSubspace_iff] at hηdot
  refine linResidualCLM_mem_of_closed d hρ_pos hρ_lt hρ_σ₁ k g τ (quasiPeriodicSubspace ρ)
    (fun u hu j₁ ↦ by rw [coeff_projCLM]; split_ifs <;> [rfl; exact hu j₁])
    (fun i _ hu ↦ mulPeriodicCLM_mem_quasiPeriodicSubspace _ _ _ _ _ hu)
    (fun j₁ ↦ by simp [hηdot j₁])
    (fun j₁ ↦ by simp [hηdot j₁])
    (fun j₁ ↦ by simp [hηdot j₁])
    (fun j₁ ↦ by simp [hηdot j₁])
    (fun j₁ ↦ by simp [hηdot j₁])

/-- Generalized boundedness of the linearized traveling water-wave residual operator:
given a real-valued periodic wave profile `\eta \in \mathcal{V}_\sigma^{\mathrm{per}}`
(`\sigma > 0`) with non-vanishing `\tilde{J}(\alpha_1) \neq 0` on `\mathbb{T}`, there exists
`\rho_1 \in (0, \sigma]` such that for all `0 < \rho < \rho_1` and `\rho < \sigma_1`,
`D_q \mathcal{R}[q^{\mathrm{per}}]` is a bounded linear operator from
`AnalyticTorusFn σ₁ × ℂ × ℂ` to `AnalyticTorusFn ρ` matching the pointwise linearization modulo
`P`, preserving `periodicSubspace`, each slice `(sliceSubspace σ₁ l, 0, 0)`, and
`quasiPeriodicSubspace`. -/
theorem appendixB_linResidual_bounded {σ : ℝ} (hσ : 0 < σ) (k g τ b : ℝ)
    (η : AnalyticTorusFn σ) (hη_per : η ∈ periodicSubspace σ)
    (hη_real : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0) :
    ∃ ρ₁ : ℝ, ρ₁ ∈ Set.Ioc 0 σ ∧
      ∀ (ρ σ₁ : ℝ), 0 < ρ → ρ < ρ₁ → (hρ_σ₁ : ρ < σ₁) →
        ∃ T : (AnalyticTorusFn σ₁ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ,
          (∀ (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ),
            ∃ c : ℂ, (T qdot).coeff (0, 0) = 0 ∧
              ∀ α : ℝ × ℝ,
                (T qdot).evalR α = linResidualUnprojPointwise hρ_σ₁ k g τ b η qdot α - c) ∧
          (∀ (qdot : AnalyticTorusFn σ₁ × ℂ × ℂ),
            qdot.1 ∈ periodicSubspace σ₁ → T qdot ∈ periodicSubspace ρ) ∧
          (∀ (l : ℤ) (ηdot : AnalyticTorusFn σ₁),
            ηdot ∈ sliceSubspace σ₁ l → T (ηdot, 0, 0) ∈ sliceSubspace ρ l) ∧
          (∀ (ηdot : AnalyticTorusFn σ₁),
            ηdot ∈ quasiPeriodicSubspace σ₁ → T (ηdot, 0, 0) ∈ quasiPeriodicSubspace ρ) ∧
          (∀ α₁ α₂ : ℝ, η.evalR (α₁, α₂) = η.evalR (α₁, 0)) := by
  obtain ⟨d⟩ := exists_periodicCoeffStrip hσ η b hη_real hJ
  refine ⟨d.ρ₁, ⟨d.hρ₁_pos, d.hρ₁_lt.le⟩, fun ρ σ₁ hρ_pos hρ_lt hρ_σ₁ ↦ ?_⟩
  refine ⟨linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ,
    fun qdot ↦ ⟨(linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot).coeff (0, 0),
      by simp [linResidualCLM],
      fun α ↦ evalR_linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ qdot α⟩,
    fun qdot hper ↦ linResidualCLM_mem_periodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hper,
    fun l ηdot hslice ↦ linResidualCLM_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hslice,
    fun ηdot hqua ↦ linResidualCLM_mem_quasiPeriodicSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ hqua,
    fun α₁ α₂ ↦ evalR_eq_of_mem_periodicSubspace hη_per α₁ α₂⟩

/-- Boundedness of the linearized traveling water-wave residual operator:
given a real-valued periodic profile `\eta \in \mathcal{V}_\sigma^{\mathrm{per}}` (`\sigma > 0`)
with `\tilde{J}(\alpha_1) \neq 0` on `\mathbb{T}`, there exists `\rho \in (0, \sigma)` such that
`D_q \mathcal{R}[q^{\mathrm{per}}]` is a bounded linear operator from
`(\mathcal{V}_\sigma, \mathbb{C}, \mathbb{C})` to `\mathcal{V}_\rho`. -/
theorem thm_bdd_linResidual {σ : ℝ} (hσ : 0 < σ) (k g τ b : ℝ)
    (η : AnalyticTorusFn σ) (hη_per : η ∈ periodicSubspace σ)
    (hη_real : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (hJ : ∀ α : ℝ, arclengthSq1DC η α ≠ 0) :
    ∃ (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < σ),
      ∃ T : (AnalyticTorusFn σ × ℂ × ℂ) →L[ℂ] AnalyticTorusFn ρ,
        (∀ (qdot : AnalyticTorusFn σ × ℂ × ℂ),
          ∃ c : ℂ, (T qdot).coeff (0, 0) = 0 ∧
            ∀ α : ℝ × ℝ,
              (T qdot).evalR α = linResidualUnprojPointwise hρ.2 k g τ b η qdot α - c) ∧
        (∀ (qdot : AnalyticTorusFn σ × ℂ × ℂ),
          qdot.1 ∈ periodicSubspace σ → T qdot ∈ periodicSubspace ρ) ∧
        (∀ (l : ℤ) (ηdot : AnalyticTorusFn σ),
          ηdot ∈ sliceSubspace σ l → T (ηdot, 0, 0) ∈ sliceSubspace ρ l) ∧
        (∀ (ηdot : AnalyticTorusFn σ),
          ηdot ∈ quasiPeriodicSubspace σ → T (ηdot, 0, 0) ∈ quasiPeriodicSubspace ρ) := by
  obtain ⟨ρ₁, ⟨hρ₁_pos, hρ₁_le⟩, hmain⟩ :=
    appendixB_linResidual_bounded hσ k g τ b η hη_per hη_real hJ
  have hρ_pos : 0 < ρ₁ / 2 := half_pos hρ₁_pos
  have hρ_lt_ρ₁ : ρ₁ / 2 < ρ₁ := half_lt_self hρ₁_pos
  have hρ_lt_σ : ρ₁ / 2 < σ := hρ_lt_ρ₁.trans_le hρ₁_le
  obtain ⟨T, heval, hper, hslice, hqua, _⟩ := hmain (ρ₁ / 2) σ hρ_pos hρ_lt_ρ₁ hρ_lt_σ
  exact ⟨ρ₁ / 2, ⟨hρ_pos, hρ_lt_σ⟩, T, heval, hper, hslice, hqua⟩

/-- Intended-domain non-vacuity witness for `thm_bdd_linResidual` and
`appendixB_linResidual_bounded`: `\eta(\alpha_1, \alpha_2) = (1/4) \cos(\alpha_1)` in
`\mathcal{V}_1^{\mathrm{per}}` satisfies every hypothesis with
`\tilde{J}(\alpha_1) = 1 + (1/2) \cos(\alpha_1) + 1/16 \ge 9/16 > 0`. -/
theorem thm_bdd_nonvacuity_witness :
    let η : AnalyticTorusFn (1 : ℝ) := ((1 / 8 : ℝ) : ℂ) • varphiMode 1 (1, 0)
    (0 : ℝ) < 1 ∧ η ∈ periodicSubspace 1 ∧ η ≠ 0 ∧
      (∀ α : ℝ × ℝ, (η.evalR α).im = 0) ∧
      (∀ α : ℝ, arclengthSq1DC η α ≠ 0) ∧
      (∀ α : ℝ, (9 / 16 : ℝ) ≤ arclengthSq1DR η α) := by
  intro η
  have hσ : (0 : ℝ) < 1 := zero_lt_one
  have hper : η ∈ periodicSubspace 1 := by
    rw [mem_periodicSubspace_iff]; intro j₁ j₂ hj₂; simp [η, Prod.ext_iff, hj₂]
  have hne : η ≠ 0 := by
    intro h0; have h1 : η.coeff (1, 0) = 0 := by rw [h0]; simp
    simp [η] at h1
  have hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0 := fun α ↦ by
    have hev : η.evalR α = (((1 / 4 : ℝ) * Real.cos α.1 : ℝ) : ℂ) := by
      rw [show η = ((1 / 8 : ℝ) : ℂ) • varphiMode 1 (1, 0) from rfl,
        AnalyticTorusFn.evalR_smul, evalR_varphiMode 1 hσ (1, 0) α]
      simp only [show ((1, 0) : ℤ × ℤ) ≠ (0, 0) by decide, ↓reduceIte, Int.cast_one, one_mul,
        Int.cast_zero, zero_mul, add_zero]
      push_cast; ring
    rw [hev, Complex.ofReal_im]
  have hd1 (α : ℝ) : d1Eta1DC η α = (((-(1 / 4 : ℝ) * Real.sin α : ℝ) : ℂ)) := by
    rw [d1Eta1DC_def, AnalyticTorusFn.symbolEvalC_def,
      tsum_eq_sum (s := ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)))]
    · rw [Finset.sum_pair (by decide)]
      simp only [η, AnalyticTorusFn.coeff_smul, coeff_varphiMode,
        show ((1, 0) : ℤ × ℤ) ≠ (0, 0) by decide, ↓reduceIte,
        show -((1, 0) : ℤ × ℤ) = (-1, 0) by decide,
        show ((1, 0) : ℤ × ℤ) ≠ (-1, 0) by decide,
        show ((-1, 0) : ℤ × ℤ) ≠ (1, 0) by decide,
        add_zero, zero_add, mul_one, Int.cast_one, Int.cast_neg, Int.cast_zero,
        zero_mul, one_mul, neg_one_mul]
      rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        show Complex.I * -(α : ℂ) = (-(α : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination (1 / 4 : ℂ) * Complex.sin (α : ℂ) * hI2
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [η, hj.1, hj.2]
  have hhd1 (α : ℝ) : hd1Eta1DC η α = (((1 / 4 : ℝ) * Real.cos α : ℝ) : ℂ) := by
    rw [hd1Eta1DC_def, AnalyticTorusFn.symbolEvalC_def,
      tsum_eq_sum (s := ({(1, 0), (-1, 0)} : Finset (ℤ × ℤ)))]
    · rw [Finset.sum_pair (by decide)]
      simp only [η, AnalyticTorusFn.coeff_smul, coeff_varphiMode,
        show ((1, 0) : ℤ × ℤ) ≠ (0, 0) by decide, ↓reduceIte,
        show -((1, 0) : ℤ × ℤ) = (-1, 0) by decide,
        show ((1, 0) : ℤ × ℤ) ≠ (-1, 0) by decide,
        show ((-1, 0) : ℤ × ℤ) ≠ (1, 0) by decide,
        add_zero, zero_add, mul_one, Int.cast_one, Int.cast_neg, Int.cast_zero,
        abs_one, abs_neg, zero_mul, one_mul, neg_one_mul]
      rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
        show Complex.I * -(α : ℂ) = (-(α : ℂ)) * Complex.I by ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    · intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [η, hj.1, hj.2]
  have hJ_val (α : ℝ) : arclengthSq1DC η α =
      (((1 + (1 / 2 : ℝ) * Real.cos α + 1 / 16 : ℝ) : ℂ)) := by
    rw [arclengthSq1DC_def, hhd1 α, hd1 α]
    have htrig : Complex.cos (α : ℂ) ^ 2 + Complex.sin (α : ℂ) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq (α : ℂ)
    push_cast
    linear_combination (1 / 16 : ℂ) * htrig
  have hJ_lb (α : ℝ) : (9 / 16 : ℝ) ≤ arclengthSq1DR η α := by
    rw [arclengthSq1DR_def, hJ_val α, Complex.ofReal_re]
    linarith [Real.neg_one_le_cos α]
  have hJ_ne (α : ℝ) : arclengthSq1DC η α ≠ 0 := by
    rw [hJ_val α]
    exact Complex.ofReal_ne_zero.mpr (by linarith [Real.neg_one_le_cos α])
  exact ⟨hσ, hper, hne, hreal, hJ_ne, hJ_lb⟩

end Papers.arxiv_2208_05954
