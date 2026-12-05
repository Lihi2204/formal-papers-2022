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

public import Papers.arxiv_2208_05954.BoundedLinearization

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Bloch-Fourier Plane-Wave Linearization, Symmetries, and Frequency Rescaling

This module formalizes reflection and conjugation involutions on `AnalyticTorusFn σ`, Hilbert-space
Fourier series convergence, and the Bloch-Fourier plane-wave reduction, integral formulas,
conjugate and even symmetries, real Fourier coefficients, and frequency-rescaling invariance from
Section 3.1 of Wilkening and Zhao (`arXiv:2208.05954v2`), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2208_05954.reflectFn`, `conjFn`, `hasSum_singleMode`, `hasSum_singleMode_slice`:
  reflection and conjugation involutions on `AnalyticTorusFn σ`, real/even/odd characterizations,
  and Hilbert-space Fourier series convergence.
* `Papers.arxiv_2208_05954.blochA1`, `blochA2`, `blochA3`, `blochA4`,
  `linResidualUnprojPointwise_singleMode`: 1D Bloch-Fourier coefficient functions and pointwise
  plane-wave factorization of the unprojected linearized residual.
* `Papers.arxiv_2208_05954.blochModeFn`, `blochModeUCoeff`, `blochModeUCoeff_eq_integral`,
  `evalR_blochModeFn`: horizontal-slice image of plane-wave perturbations, shifted 1D Fourier
  integral formula, and Bloch factorization.
* `Papers.arxiv_2208_05954.blochModeUCoeff_neg_mode`, `blochModeUCoeff_im_eq_zero`,
  `blochModeUCoeff_neg_eq`, `blochModeUCoeff_rescale`: conjugate and even symmetries, real-valued
  Bloch Fourier coefficients, and frequency-rescaling invariance `k ↦ k l₀`.

## Source correspondence

* `bifurcation.tex` `eq:lin:l1l2`, `eq:fourier:xi:eta`, `eq:A34`: `blochA1`, `blochA2`, `blochA3`,
  `blochA4`, `linResidualUnprojPointwise_singleMode`.
* `bifurcation.tex` `eq:dot:R:pqua`, `eq:uhat:l1l2`, `rmk:block:diag`: `blochModeFn`,
  `blochModeUCoeff`, `blochModeFn_mem_sliceSubspace`, `blochModeUCoeff_zero_zero`,
  `blochModeUCoeff_eq_integral`, `evalR_blochModeFn`.
* `bifurcation.tex` `eq:Au:neg:l` and lines 1394–1416, 1682–1688: `blochA1_neg_mode` through
  `blochA4_neg_mode`, `blochA1_neg_arg` through `blochA4_neg_arg`, `blochModeUCoeff_neg_mode`,
  `evalR_blochModeFn_neg_mode`, `blochModeUCoeff_im_eq_zero`, `blochModeUCoeff_neg_eq`,
  `blochModeUCoeff_rescale`.

## Formalization Notes

None.
-/

public section

open Complex MeasureTheory
open scoped ComplexInnerProductSpace InnerProductSpace Real

namespace Papers.arxiv_2208_05954

/-! ### Section 1: Reflection, Conjugation, Parity, and Single-Mode Series Convergence -/

private theorem summable_neg_weight {σ : ℝ} (f : AnalyticTorusFn σ) :
    Summable fun j : ℤ × ℤ ↦
      ‖f.coeff (-j)‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) := by
  refine ((Equiv.neg (ℤ × ℤ)).summable_iff.mpr
    (AnalyticTorusFn.hasSum_norm_sq_coeff f).summable).congr fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    abs_neg]

/-- Spatial reflection `(reflectFn f)(α) = f(-α)` on `AnalyticTorusFn σ`. -/
noncomputable def reflectFn {σ : ℝ} (f : AnalyticTorusFn σ) : AnalyticTorusFn σ :=
  AnalyticTorusFn.ofCoeffOfSummable (fun j ↦ f.coeff (-j)) (summable_neg_weight f)

@[simp] theorem coeff_reflectFn {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (reflectFn f).coeff j = f.coeff (-j) := by
  rw [reflectFn, AnalyticTorusFn.coeff_ofCoeffOfSummable]

theorem evalR_reflectFn {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    (reflectFn f).evalR α = f.evalR (-α) := by
  rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum,
    ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [coeff_reflectFn, Equiv.neg_apply, neg_neg, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    Complex.ofReal_neg]
  rw [show Complex.I * (-(j.1 : ℂ) * α.1 + -(j.2 : ℂ) * α.2) =
    Complex.I * ((j.1 : ℂ) * -α.1 + (j.2 : ℂ) * -α.2) by ring]

theorem reflectFn_involutive {σ : ℝ} (f : AnalyticTorusFn σ) : reflectFn (reflectFn f) = f :=
  AnalyticTorusFn.ext_coeff fun _ ↦ by simp

/-- Pointwise complex conjugation `(conjFn f)(α) = \overline{f(\alpha)}` on `AnalyticTorusFn σ`. -/
noncomputable def conjFn {σ : ℝ} (f : AnalyticTorusFn σ) : AnalyticTorusFn σ :=
  AnalyticTorusFn.ofCoeffOfSummable (fun j ↦ starRingEnd ℂ (f.coeff (-j)))
    ((summable_neg_weight f).congr fun _ ↦ by simp)

@[simp] theorem coeff_conjFn {σ : ℝ} (f : AnalyticTorusFn σ) (j : ℤ × ℤ) :
    (conjFn f).coeff j = starRingEnd ℂ (f.coeff (-j)) := by
  rw [conjFn, AnalyticTorusFn.coeff_ofCoeffOfSummable]

theorem evalR_conjFn {σ : ℝ} (f : AnalyticTorusFn σ) (α : ℝ × ℝ) :
    (conjFn f).evalR α = starRingEnd ℂ (f.evalR α) := by
  rw [AnalyticTorusFn.evalR_eq_tsum, AnalyticTorusFn.evalR_eq_tsum, Complex.conj_tsum,
    ← (Equiv.neg (ℤ × ℤ)).tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp only [coeff_conjFn, Equiv.neg_apply, map_mul, ← Complex.exp_conj, neg_neg]
  congr 1; congr 1
  simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, map_mul, map_add, Complex.conj_I,
    map_intCast, Complex.conj_ofReal]
  ring

/-- Characterization of real-valuedness on `ℝ × ℝ` by Hermitian Fourier symmetry. -/
theorem evalR_im_eq_zero_iff_coeff_neg_eq_conj {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    (∀ α : ℝ × ℝ, (f.evalR α).im = 0) ↔ ∀ j : ℤ × ℤ, f.coeff (-j) = starRingEnd ℂ (f.coeff j) := by
  constructor
  · intro hreal j
    have hconj : conjFn f = f := AnalyticTorusFn.evalR_injective hσ (funext fun α ↦ by
      rw [evalR_conjFn, Complex.conj_eq_iff_im.mpr (hreal α)])
    simpa [coeff_conjFn] using (congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff (-j)) hconj).symm
  · exact fun hcoeff α ↦ AnalyticTorusFn.evalR_im_eq_zero_of_coeff_neg_eq_conj f hcoeff α

/-- Characterization of evenness on `ℝ × ℝ` by symmetric Fourier coefficients. -/
theorem evalR_neg_eq_self_iff_coeff_neg_eq {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    (∀ α : ℝ × ℝ, f.evalR (-α) = f.evalR α) ↔ ∀ j : ℤ × ℤ, f.coeff (-j) = f.coeff j := by
  constructor
  · intro heven j
    have href : reflectFn f = f := AnalyticTorusFn.evalR_injective hσ (funext fun α ↦ by
      rw [evalR_reflectFn, heven α])
    simpa [coeff_reflectFn] using congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff j) href
  · intro hcoeff α
    rw [← evalR_reflectFn]
    exact congrArg (fun g : AnalyticTorusFn σ ↦ g.evalR α)
      (AnalyticTorusFn.ext_coeff fun j ↦ by simp [hcoeff j])

/-- Characterization of oddness on `ℝ × ℝ` by antisymmetric Fourier coefficients. -/
theorem evalR_neg_eq_neg_iff_coeff_neg_eq_neg {σ : ℝ} (hσ : 0 < σ) (f : AnalyticTorusFn σ) :
    (∀ α : ℝ × ℝ, f.evalR (-α) = -f.evalR α) ↔ ∀ j : ℤ × ℤ, f.coeff (-j) = -f.coeff j := by
  have hneg (α : ℝ × ℝ) : (-f).evalR α = -f.evalR α := by
    simpa using AnalyticTorusFn.evalR_sub hσ 0 f α
  constructor
  · intro hodd j
    have href : reflectFn f = -f := AnalyticTorusFn.evalR_injective hσ (funext fun α ↦ by
      rw [evalR_reflectFn, hneg, hodd α])
    simpa [coeff_reflectFn] using congrArg (fun g : AnalyticTorusFn σ ↦ g.coeff j) href
  · intro hcoeff α
    rw [← evalR_reflectFn, ← hneg]
    exact congrArg (fun g : AnalyticTorusFn σ ↦ g.evalR α)
      (AnalyticTorusFn.ext_coeff fun j ↦ by simp [hcoeff j])

private theorem coeff_finset_sum_singleMode {σ : ℝ} (f : AnalyticTorusFn σ)
    (s : Finset (ℤ × ℤ)) (j : ℤ × ℤ) :
    (∑ i ∈ s, AnalyticTorusFn.singleMode σ i (f.coeff i)).coeff j =
      if j ∈ s then f.coeff j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AnalyticTorusFn.coeff_add, AnalyticTorusFn.coeff_singleMode, ih]
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

private theorem hasSum_ite_mem {α : Type*} [DecidableEq α] (s : Finset α) (w : α → ℝ) :
    HasSum (fun j : α ↦ if j ∈ s then w j else 0) (∑ i ∈ s, w i) := by
  induction s using Finset.induction_on with
  | empty => simp [hasSum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine ((hasSum_ite_eq a (w a)).add ih).congr_fun fun j ↦ ?_
    by_cases hja : j = a
    · subst hja; simp [ha]
    · simp [hja]

/-- Unconditional Hilbert-space convergence of the Fourier expansion in `AnalyticTorusFn σ`. -/
theorem hasSum_singleMode {σ : ℝ} (f : AnalyticTorusFn σ) :
    HasSum (fun j : ℤ × ℤ ↦ AnalyticTorusFn.singleMode σ j (f.coeff j)) f := by
  let w : ℤ × ℤ → ℝ := fun j ↦
    ‖f.coeff j‖ ^ 2 * Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|))
  have hw : HasSum w (‖f‖ ^ 2) := AnalyticTorusFn.hasSum_norm_sq_coeff f
  rw [HasSum, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp hw) (ε ^ 2) (sq_pos_of_pos hε)] with s hs
  have hnorm_sq : ‖(∑ i ∈ s, AnalyticTorusFn.singleMode σ i (f.coeff i)) - f‖ ^ 2 =
      ‖f‖ ^ 2 - ∑ i ∈ s, w i := by
    rw [AnalyticTorusFn.norm_sq_eq_tsum]
    have hterm (j : ℤ × ℤ) :
        ‖((∑ i ∈ s, AnalyticTorusFn.singleMode σ i (f.coeff i)) - f).coeff j‖ ^ 2 *
          Real.exp (2 * σ * (|(j.1 : ℝ)| + |(j.2 : ℝ)|)) = if j ∈ s then 0 else w j := by
      rw [AnalyticTorusFn.coeff_sub, coeff_finset_sum_singleMode]; split_ifs <;> simp [w]
    simp_rw [hterm]
    have hsub : Summable fun j : ℤ × ℤ ↦ if j ∈ s then (0 : ℝ) else w j :=
      hw.summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> [exact le_rfl; positivity])
        (fun j ↦ by split_ifs <;> [positivity; exact le_rfl])
    have htot := ((hsub.hasSum.add (hasSum_ite_mem s w)).congr_fun fun j ↦ by
      split_ifs <;> simp).unique hw
    linarith
  rw [dist_eq_norm]
  have hlt : ‖(∑ i ∈ s, AnalyticTorusFn.singleMode σ i (f.coeff i)) - f‖ ^ 2 < ε ^ 2 := by
    rw [hnorm_sq]; linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hs)).1]
  nlinarith [norm_nonneg ((∑ i ∈ s, AnalyticTorusFn.singleMode σ i (f.coeff i)) - f)]

/-- Hilbert-space Fourier expansion along a horizontal slice `sliceSubspace σ l₂`. -/
theorem hasSum_singleMode_slice {σ : ℝ} {l₂ : ℤ} {f : AnalyticTorusFn σ}
    (hf : f ∈ sliceSubspace σ l₂) :
    HasSum (fun j₁ : ℤ ↦ AnalyticTorusFn.singleMode σ (j₁, l₂) (f.coeff (j₁, l₂))) f := by
  have hinj : Function.Injective (fun j₁ : ℤ ↦ (j₁, l₂)) := fun _ _ h ↦ (Prod.ext_iff.mp h).1
  refine (hinj.hasSum_iff (f := fun j : ℤ × ℤ ↦ AnalyticTorusFn.singleMode σ j (f.coeff j))
    ?_).mpr (hasSum_singleMode f)
  intro ⟨j₁, j₂⟩ hmem
  rw [mem_sliceSubspace_iff] at hf
  rw [hf j₁ j₂ (fun h0 ↦ hmem ⟨j₁, Prod.ext rfl h0.symm⟩)]
  exact AnalyticTorusFn.ext_coeff fun _ ↦ by simp

/-! ### Section 2: Real-Valuedness and Parity of the 1D Coefficient Functions -/

theorem im_d2Eta1DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) : (d2Eta1DC η α).im = 0 := by
  rw [d2Eta1DC_def]
  simpa using AnalyticTorusFn.im_symbolEvalC_eq_zero η (fun j ↦ -((j.1 : ℂ) ^ 2))
    (fun j ↦ (evalR_im_eq_zero_iff_coeff_neg_eq_conj hσ η).mp hreal j) (fun _ ↦ by simp) (α, 0)

theorem im_hd2Eta1DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) : (hd2Eta1DC η α).im = 0 := by
  rw [hd2Eta1DC_def]
  simpa using AnalyticTorusFn.im_symbolEvalC_eq_zero η
    (fun j ↦ Complex.I * (j.1 : ℂ) * ((|(j.1 : ℝ)| : ℝ) : ℂ))
    (fun j ↦ (evalR_im_eq_zero_iff_coeff_neg_eq_conj hσ η).mp hreal j)
    (fun _ ↦ by simp [map_mul, Complex.conj_I]) (α, 0)

theorem im_invArclengthPow321DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) :
    (invArclengthPow321DC η α).im = 0 := by
  have him := im_arclengthSq1DC_ofReal hσ η hreal α
  rcases eq_or_lt_of_le (arclengthSq1DR_nonneg hσ η hreal α) with h0 | hpos
  · have hJ0 : arclengthSq1DC η α = 0 :=
      Complex.ext (by rw [← arclengthSq1DR_def, ← h0]; simp) (by simp [him])
    rw [invArclengthPow321DC_def, hJ0, Complex.log_zero, mul_zero, Complex.exp_zero,
      Complex.one_im]
  · rw [invArclengthPow321DC_ofReal η him hpos, Complex.ofReal_im]

theorem im_curvature1DC_ofReal {σ : ℝ} (hσ : 0 < σ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (α : ℝ) : (curvature1DC η α).im = 0 := by
  rw [curvature1DC_def]
  simp [Complex.mul_im, Complex.sub_im, Complex.add_im, im_hd1Eta1DC_ofReal hσ η hreal α,
    im_d2Eta1DC_ofReal hσ η hreal α, im_d1Eta1DC_ofReal hσ η hreal α,
    im_hd2Eta1DC_ofReal hσ η hreal α, im_invArclengthPow321DC_ofReal hσ η hreal α]

private theorem symbolEvalC_neg_fst_parity {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (m : ℤ × ℤ → ℂ) (s : ℂ)
    (hm : ∀ j : ℤ × ℤ, m (-j) = s * m j) (α : ℝ) :
    AnalyticTorusFn.symbolEvalC η m ((-α : ℝ), 0) = s * AnalyticTorusFn.symbolEvalC η m (α, 0) := by
  rw [AnalyticTorusFn.symbolEvalC_def, AnalyticTorusFn.symbolEvalC_def,
    ← (Equiv.neg (ℤ × ℤ)).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  simp only [Equiv.neg_apply, hm j, heven j, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
    Complex.ofReal_neg, mul_zero, add_zero]
  rw [show Complex.I * (-(j.1 : ℂ) * -(α : ℂ)) = Complex.I * ((j.1 : ℂ) * (α : ℂ)) by ring]
  ring

theorem d1Eta1DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    d1Eta1DC η ((-α : ℝ) : ℂ) = -d1Eta1DC η (α : ℂ) := by
  rw [d1Eta1DC_def, d1Eta1DC_def]
  simpa using symbolEvalC_neg_fst_parity η heven _ (-1) (fun _ ↦ by simp) α

theorem hd1Eta1DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    hd1Eta1DC η ((-α : ℝ) : ℂ) = hd1Eta1DC η (α : ℂ) := by
  rw [hd1Eta1DC_def, hd1Eta1DC_def]
  simpa using symbolEvalC_neg_fst_parity η heven _ 1 (fun _ ↦ by simp) α

theorem d2Eta1DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    d2Eta1DC η ((-α : ℝ) : ℂ) = d2Eta1DC η (α : ℂ) := by
  rw [d2Eta1DC_def, d2Eta1DC_def]
  simpa using symbolEvalC_neg_fst_parity η heven _ 1 (fun _ ↦ by simp) α

theorem hd2Eta1DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    hd2Eta1DC η ((-α : ℝ) : ℂ) = -hd2Eta1DC η (α : ℂ) := by
  rw [hd2Eta1DC_def, hd2Eta1DC_def]
  simpa using symbolEvalC_neg_fst_parity η heven _ (-1) (fun _ ↦ by simp) α

theorem arclengthSq1DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    arclengthSq1DC η ((-α : ℝ) : ℂ) = arclengthSq1DC η (α : ℂ) := by
  rw [arclengthSq1DC_def, arclengthSq1DC_def, hd1Eta1DC_neg η heven, d1Eta1DC_neg η heven]; ring

theorem invArclengthPow321DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    invArclengthPow321DC η ((-α : ℝ) : ℂ) = invArclengthPow321DC η (α : ℂ) := by
  rw [invArclengthPow321DC_def, invArclengthPow321DC_def, arclengthSq1DC_neg η heven]

theorem curvature1DC_neg {σ : ℝ} (η : AnalyticTorusFn σ)
    (heven : ∀ j : ℤ × ℤ, η.coeff (-j) = η.coeff j) (α : ℝ) :
    curvature1DC η ((-α : ℝ) : ℂ) = curvature1DC η (α : ℂ) := by
  rw [curvature1DC_def, curvature1DC_def, hd1Eta1DC_neg η heven, d2Eta1DC_neg η heven,
    d1Eta1DC_neg η heven, hd2Eta1DC_neg η heven, invArclengthPow321DC_neg η heven]; ring

/-! ### Section 3: Bloch Plane-Wave Action, Fourier Modes, Symmetries, and Rescaling -/

/-- First 1D Bloch-Fourier coefficient function `\tilde{A}^{(l_1, l_2, 1)}(\alpha)`. -/
noncomputable def blochA1 {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) : ℂ :=
  let ω : ℝ := (l₁ : ℝ) + k * (l₂ : ℝ)
  ((|ω| : ℝ) : ℂ) * (1 + hd1Eta1DC η α) + Complex.I * (ω : ℂ) * d1Eta1DC η α

theorem blochA1_def {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA1 k η l₁ l₂ α =
      ((|(l₁ : ℝ) + k * (l₂ : ℝ)| : ℝ) : ℂ) * (1 + hd1Eta1DC η α) +
        Complex.I * (((l₁ : ℝ) + k * (l₂ : ℝ) : ℝ) : ℂ) * d1Eta1DC η α := by rw [blochA1]

/-- Second 1D Bloch-Fourier coefficient function `\tilde{A}^{(l_1, l_2, 2)}(\alpha)`. -/
noncomputable def blochA2 {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) : ℂ :=
  let ω : ℝ := (l₁ : ℝ) + k * (l₂ : ℝ)
  ((|ω| : ℝ) : ℂ) * d2Eta1DC η α - ((ω : ℂ) ^ 2) * (1 + hd1Eta1DC η α) -
    Complex.I * (ω : ℂ) * (hd2Eta1DC η α + ((|ω| : ℝ) : ℂ) * d1Eta1DC η α)

theorem blochA2_def {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA2 k η l₁ l₂ α =
      ((|(l₁ : ℝ) + k * (l₂ : ℝ)| : ℝ) : ℂ) * d2Eta1DC η α -
        ((((l₁ : ℝ) + k * (l₂ : ℝ) : ℝ) : ℂ) ^ 2) * (1 + hd1Eta1DC η α) -
        Complex.I * (((l₁ : ℝ) + k * (l₂ : ℝ) : ℝ) : ℂ) *
          (hd2Eta1DC η α + ((|(l₁ : ℝ) + k * (l₂ : ℝ)| : ℝ) : ℂ) * d1Eta1DC η α) := by
  rw [blochA2]

/-- Third 1D Bloch-Fourier coefficient function `\tilde{A}^{(l_1, l_2, 3)}(\alpha)`. -/
noncomputable def blochA3 {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) : ℂ :=
  -(3 * curvature1DC η α / arclengthSq1DC η α) * blochA1 k η l₁ l₂ α +
    invArclengthPow321DC η α * blochA2 k η l₁ l₂ α

theorem blochA3_def {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA3 k η l₁ l₂ α =
      -(3 * curvature1DC η α / arclengthSq1DC η α) * blochA1 k η l₁ l₂ α +
        invArclengthPow321DC η α * blochA2 k η l₁ l₂ α := by rw [blochA3]

/-- Fourth 1D Bloch-Fourier coefficient function `\tilde{A}^{(l_1, l_2, 4)}(\alpha)`. -/
noncomputable def blochA4 {σ : ℝ} (k g τ b : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ)
    (α : ℝ) : ℂ :=
  -((b : ℂ) / arclengthSq1DC η α ^ 2) * blochA1 k η l₁ l₂ α + (g : ℂ) -
    (τ : ℂ) * blochA3 k η l₁ l₂ α

theorem blochA4_def {σ : ℝ} (k g τ b : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA4 k g τ b η l₁ l₂ α =
      -((b : ℂ) / arclengthSq1DC η α ^ 2) * blochA1 k η l₁ l₂ α + (g : ℂ) -
        (τ : ℂ) * blochA3 k η l₁ l₂ α := by rw [blochA4]

private theorem evalR_singleMode_diag {ρ : ℝ} (f : AnalyticTorusFn ρ) (l : ℤ × ℤ) (c : ℂ)
    (hc : ∀ j : ℤ × ℤ, f.coeff j = if j = l then c else 0) (α : ℝ × ℝ) :
    f.evalR α = c * Complex.exp (Complex.I * ((l.1 : ℂ) * α.1 + (l.2 : ℂ) * α.2)) := by
  rw [AnalyticTorusFn.evalR_eq_tsum, tsum_eq_single l]
  · simp [hc l]
  · intro j hj; simp [hc j, hj]

/-- Pointwise Bloch plane-wave identity for the unprojected linearized water-wave residual. -/
theorem linResidualUnprojPointwise_singleMode {σ σ₁ ρ : ℝ} (hρ_σ₁ : ρ < σ₁) (k g τ b : ℝ)
    (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ) (α₁ α₂ : ℝ) :
    linResidualUnprojPointwise hρ_σ₁ k g τ b η
        (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0) (α₁, α₂) =
      blochA4 k g τ b η l₁ l₂ α₁ *
        Complex.exp (Complex.I * ((l₁ : ℂ) * α₁ + (l₂ : ℂ) * α₂)) := by
  have hd1 := evalR_singleMode_diag
    (dirDerivCLM hρ_σ₁ k (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1)) (l₁, l₂)
    (Complex.I * (((l₁ : ℝ) + k * (l₂ : ℝ) : ℝ) : ℂ)) (fun j ↦ by
      rw [coeff_dirDerivCLM, AnalyticTorusFn.coeff_singleMode]
      split_ifs with h
      · subst h; push_cast; ring
      · simp) (α₁, α₂)
  have hhd1 := evalR_singleMode_diag
    (hilbertDirDerivCLM hρ_σ₁ k (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1)) (l₁, l₂)
    (((|(l₁ : ℝ) + k * (l₂ : ℝ)| : ℝ) : ℂ)) (fun j ↦ by
      rw [coeff_hilbertDirDerivCLM, AnalyticTorusFn.coeff_singleMode]
      split_ifs with h
      · subst h; simp
      · simp) (α₁, α₂)
  have hd2 := evalR_singleMode_diag
    (dirDerivSqCLM hρ_σ₁ k (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1)) (l₁, l₂)
    (-((((l₁ : ℝ) + k * (l₂ : ℝ) : ℝ) : ℂ) ^ 2)) (fun j ↦ by
      rw [coeff_dirDerivSqCLM, AnalyticTorusFn.coeff_singleMode]
      split_ifs with h
      · subst h; push_cast; ring
      · simp) (α₁, α₂)
  have hhd2 := evalR_singleMode_diag
    (hilbertDirDerivSqCLM hρ_σ₁ k (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1)) (l₁, l₂)
    (Complex.I * (((l₁ : ℝ) + k * (l₂ : ℝ) : ℝ) : ℂ) *
      ((|(l₁ : ℝ) + k * (l₂ : ℝ)| : ℝ) : ℂ)) (fun j ↦ by
      rw [coeff_hilbertDirDerivSqCLM, AnalyticTorusFn.coeff_singleMode]
      split_ifs with h
      · subst h; push_cast; ring
      · simp) (α₁, α₂)
  have hdiv2 (x y : ℂ) : x / (2 * y) * 2 = x / y := by
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    calc x * ((2 : ℂ)⁻¹ * y⁻¹) * 2 = x * y⁻¹ * ((2 : ℂ)⁻¹ * 2) := by ring
      _ = x * y⁻¹ := by rw [inv_mul_cancel₀ two_ne_zero, mul_one]
  rw [linResidualUnprojPointwise_def, blochA4_def, blochA3_def, blochA2_def, blochA1_def]
  simp only [hd1, hhd1, hd2, hhd2, AnalyticTorusFn.evalR_singleMode, one_mul, mul_zero,
    zero_sub, sub_zero]
  rw [neg_mul, ← mul_assoc _ (2 : ℂ), hdiv2, ← mul_assoc _ (2 : ℂ), hdiv2]
  ring

section BlochModes

variable {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
  (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ)

/-- Image of a single plane-wave perturbation `(e^{i (l_1 \alpha_1 + l_2 \alpha_2)}, 0, 0)` under
the linearized residual operator `linResidualCLM`. -/
noncomputable def blochModeFn (l₁ l₂ : ℤ) : AnalyticTorusFn ρ :=
  linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0)

theorem blochModeFn_def (l₁ l₂ : ℤ) :
    blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ =
      linResidualCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
        (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0) := by rw [blochModeFn]

/-- The `j`-th horizontal Fourier coefficient `\hat{u}_j^{(l_1, l_2)}` of `blochModeFn`. -/
noncomputable def blochModeUCoeff (l₁ l₂ j : ℤ) : ℂ :=
  (blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂).coeff (j, l₂)

theorem blochModeUCoeff_def (l₁ l₂ j : ℤ) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j =
      (blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂).coeff (j, l₂) := by rw [blochModeUCoeff]

theorem blochModeFn_mem_sliceSubspace (l₁ l₂ : ℤ) :
    blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ ∈ sliceSubspace ρ l₂ := by
  rw [blochModeFn_def]
  exact linResidualCLM_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ
    fun _ _ hj₂ ↦ by simp [Prod.ext_iff, hj₂]

theorem blochModeUCoeff_zero_zero {l₁ l₂ j : ℤ} (h0 : (j, l₂) = (0, 0)) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j = 0 := by
  rw [blochModeUCoeff_def, blochModeFn_def, linResidualCLM_apply, coeff_projCLM, h0]; simp

theorem blochModeUCoeff_ne_zero {l₁ l₂ j : ℤ} (hne : (j, l₂) ≠ (0, 0)) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j =
      (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
        (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0)).coeff (j, l₂) := by
  rw [blochModeUCoeff_def, blochModeFn_def, linResidualCLM_apply, coeff_projCLM]
  exact ite_eq_right_iff.mpr fun h ↦ (hne h).elim

/-- Fourier integral formula for the `(j, l₂)`-th mode of the unprojected plane-wave response:
it equals the `(j - l₁)`-th 1D Fourier coefficient of `blochA4`. -/
theorem coeff_linResidualUnprojCLM_singleMode (l₁ l₂ j : ℤ) :
    (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
        (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0)).coeff (j, l₂) =
      (2 * π : ℂ)⁻¹ * ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * ((j - l₁ : ℤ) : ℂ) * (α₁ : ℂ)) *
          blochA4 k g τ b η l₁ l₂ α₁ := by
  rw [AnalyticTorusFn.coeff_eq_integral_evalR hρ_pos]
  set I1 : ℂ := ∫ α₁ in (0 : ℝ)..2 * π,
    Complex.exp (-Complex.I * ((j - l₁ : ℤ) : ℂ) * (α₁ : ℂ)) * blochA4 k g τ b η l₁ l₂ α₁
  have hinner (α₂ : ℝ) :
      ∫ α₁ in (0 : ℝ)..2 * π, Complex.exp (-Complex.I * (j : ℂ) * (α₁ : ℂ)) *
        (linResidualUnprojCLM d hρ_pos hρ_lt hρ_σ₁ k g τ
          (AnalyticTorusFn.singleMode σ₁ (l₁, l₂) 1, 0, 0)).evalR (α₁, α₂) =
        Complex.exp (Complex.I * (l₂ : ℂ) * (α₂ : ℂ)) * I1 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun α₁ _ ↦ ?_
    rw [evalR_linResidualUnprojCLM, linResidualUnprojPointwise_singleMode]
    have hexp : Complex.exp (-Complex.I * (j : ℂ) * α₁) *
        Complex.exp (Complex.I * ((l₁ : ℂ) * α₁ + (l₂ : ℂ) * α₂)) =
        Complex.exp (Complex.I * (l₂ : ℂ) * α₂) *
          Complex.exp (-Complex.I * ((j - l₁ : ℤ) : ℂ) * α₁) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination blochA4 k g τ b η l₁ l₂ α₁ * hexp
  simp_rw [hinner]
  have houter :
      (∫ α₂ in (0 : ℝ)..2 * π, Complex.exp (-Complex.I * (l₂ : ℂ) * α₂) *
          ((2 * π : ℂ)⁻¹ * (Complex.exp (Complex.I * (l₂ : ℂ) * α₂) * I1))) =
        ∫ _α₂ in (0 : ℝ)..2 * π, ((2 * π : ℂ)⁻¹ * I1) := by
    refine intervalIntegral.integral_congr fun α₂ _ ↦ ?_
    have hcancel : Complex.exp (-Complex.I * (l₂ : ℂ) * α₂) *
        Complex.exp (Complex.I * (l₂ : ℂ) * α₂) = 1 := by
      rw [← Complex.exp_add, show -Complex.I * (l₂ : ℂ) * α₂ + Complex.I * (l₂ : ℂ) * α₂ = 0 by
        ring, Complex.exp_zero]
    linear_combination (2 * π : ℂ)⁻¹ * I1 * hcancel
  rw [houter, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  have h2pi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; field_simp

theorem blochModeUCoeff_eq_integral {l₁ l₂ j : ℤ} (hne : (j, l₂) ≠ (0, 0)) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j =
      (2 * π : ℂ)⁻¹ * ∫ α₁ in (0 : ℝ)..2 * π,
        Complex.exp (-Complex.I * ((j - l₁ : ℤ) : ℂ) * (α₁ : ℂ)) *
          blochA4 k g τ b η l₁ l₂ α₁ := by
  rw [blochModeUCoeff_ne_zero d hρ_pos hρ_lt hρ_σ₁ k g τ hne,
    coeff_linResidualUnprojCLM_singleMode]

/-- Pointwise Bloch factorization of `blochModeFn` into a `2π`-periodic function of `α₁` times
`e^{i l_2 \alpha_2}`. -/
theorem evalR_blochModeFn (l₁ l₂ : ℤ) (α₁ α₂ : ℝ) :
    (blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂).evalR (α₁, α₂) =
      (∑' j : ℤ, blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j *
          Complex.exp (Complex.I * (j : ℂ) * (α₁ : ℂ))) *
        Complex.exp (Complex.I * (l₂ : ℂ) * (α₂ : ℂ)) := by
  have hslice := blochModeFn_mem_sliceSubspace d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂
  rw [AnalyticTorusFn.evalR_eq_tsum, ← tsum_mul_right]
  rw [← (show Function.Injective (fun j : ℤ ↦ (j, l₂)) from
    fun _ _ h ↦ (Prod.ext_iff.mp h).1).tsum_eq]
  · refine tsum_congr fun j ↦ ?_
    rw [blochModeUCoeff_def, mul_assoc, ← Complex.exp_add]; congr 2; ring
  · intro ⟨j₁, j₂⟩ hmem
    simp only [Function.mem_support, ne_eq] at hmem
    by_contra hrange
    exact hmem (by simp [hslice j₁ j₂ (fun h0 ↦ hrange ⟨j₁, Prod.ext rfl h0.symm⟩)])

end BlochModes

/-! #### Conjugate Symmetry, Even Symmetry, and Frequency-Rescaling Invariance -/

theorem blochA1_neg_mode {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA1 k η (-l₁) (-l₂) α = starRingEnd ℂ (blochA1 k η l₁ l₂ α) := by
  rw [blochA1_def, blochA1_def]
  have hneg : ((-l₁ : ℤ) : ℝ) + k * ((-l₂ : ℤ) : ℝ) = -((l₁ : ℝ) + k * (l₂ : ℝ)) := by
    push_cast; ring
  simp only [hneg, abs_neg, map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_eq_iff_im.mpr (im_hd1Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_d1Eta1DC_ofReal hσ η hreal α), Complex.ofReal_neg]
  ring

theorem blochA2_neg_mode {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA2 k η (-l₁) (-l₂) α = starRingEnd ℂ (blochA2 k η l₁ l₂ α) := by
  rw [blochA2_def, blochA2_def]
  have hneg : ((-l₁ : ℤ) : ℝ) + k * ((-l₂ : ℤ) : ℝ) = -((l₁ : ℝ) + k * (l₂ : ℝ)) := by
    push_cast; ring
  simp only [hneg, abs_neg, map_sub, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal,
    Complex.conj_I, Complex.conj_eq_iff_im.mpr (im_hd1Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_d1Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_d2Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_hd2Eta1DC_ofReal hσ η hreal α), Complex.ofReal_neg]
  ring

theorem blochA3_neg_mode {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA3 k η (-l₁) (-l₂) α = starRingEnd ℂ (blochA3 k η l₁ l₂ α) := by
  rw [blochA3_def, blochA3_def, blochA1_neg_mode hσ k η hreal, blochA2_neg_mode hσ k η hreal]
  simp only [map_add, map_mul, map_neg, map_div₀, map_ofNat,
    Complex.conj_eq_iff_im.mpr (im_curvature1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_arclengthSq1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_invArclengthPow321DC_ofReal hσ η hreal α)]

theorem blochA4_neg_mode {σ : ℝ} (hσ : 0 < σ) (k g τ b : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA4 k g τ b η (-l₁) (-l₂) α = starRingEnd ℂ (blochA4 k g τ b η l₁ l₂ α) := by
  rw [blochA4_def, blochA4_def, blochA1_neg_mode hσ k η hreal, blochA3_neg_mode hσ k η hreal]
  simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_pow, Complex.conj_ofReal,
    Complex.conj_eq_iff_im.mpr (im_arclengthSq1DC_ofReal hσ η hreal α)]

private theorem conj_intervalIntegral (g : ℝ → ℂ) (a b : ℝ) :
    starRingEnd ℂ (∫ x in a..b, g x) = ∫ x in a..b, starRingEnd ℂ (g x) := by
  have h1 := ContinuousLinearMap.intervalIntegral_comp_comm (μ := volume)
    (Complex.conjCLE.toContinuousLinearMap) (f := g) (a := a) (b := b)
  by_cases hg : IntervalIntegrable g volume a b
  · exact (h1 hg).symm
  · have hg' : ¬ IntervalIntegrable (fun x ↦ starRingEnd ℂ (g x)) volume a b := by
      intro h
      have hcomp : IntervalIntegrable (fun x ↦ Complex.conjCLE (Complex.conjCLE (g x)))
          volume a b :=
        ⟨Complex.conjCLE.toContinuousLinearMap.integrable_comp h.1,
         Complex.conjCLE.toContinuousLinearMap.integrable_comp h.2⟩
      exact hg (by simpa using hcomp)
    rw [intervalIntegral.integral_undef hg, intervalIntegral.integral_undef hg', map_zero]

theorem blochA1_neg_arg {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA1 k η l₁ l₂ (-α) = starRingEnd ℂ (blochA1 k η l₁ l₂ α) := by
  have hev := (evalR_neg_eq_self_iff_coeff_neg_eq hσ η).mp heven
  rw [blochA1_def, blochA1_def, hd1Eta1DC_neg η hev, d1Eta1DC_neg η hev]
  simp only [map_add, map_mul, map_one, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_eq_iff_im.mpr (im_hd1Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_d1Eta1DC_ofReal hσ η hreal α)]
  ring

theorem blochA2_neg_arg {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA2 k η l₁ l₂ (-α) = starRingEnd ℂ (blochA2 k η l₁ l₂ α) := by
  have hev := (evalR_neg_eq_self_iff_coeff_neg_eq hσ η).mp heven
  rw [blochA2_def, blochA2_def, d2Eta1DC_neg η hev, hd1Eta1DC_neg η hev,
    hd2Eta1DC_neg η hev, d1Eta1DC_neg η hev]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_eq_iff_im.mpr (im_hd1Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_d1Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_d2Eta1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_hd2Eta1DC_ofReal hσ η hreal α)]
  ring

theorem blochA3_neg_arg {σ : ℝ} (hσ : 0 < σ) (k : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA3 k η l₁ l₂ (-α) = starRingEnd ℂ (blochA3 k η l₁ l₂ α) := by
  have hev := (evalR_neg_eq_self_iff_coeff_neg_eq hσ η).mp heven
  rw [blochA3_def, blochA3_def, curvature1DC_neg η hev, arclengthSq1DC_neg η hev,
    invArclengthPow321DC_neg η hev, blochA1_neg_arg hσ k η hreal heven,
    blochA2_neg_arg hσ k η hreal heven]
  simp only [map_add, map_mul, map_neg, map_div₀, map_ofNat,
    Complex.conj_eq_iff_im.mpr (im_curvature1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_arclengthSq1DC_ofReal hσ η hreal α),
    Complex.conj_eq_iff_im.mpr (im_invArclengthPow321DC_ofReal hσ η hreal α)]

theorem blochA4_neg_arg {σ : ℝ} (hσ : 0 < σ) (k g τ b : ℝ) (η : AnalyticTorusFn σ)
    (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ : ℤ) (α : ℝ) :
    blochA4 k g τ b η l₁ l₂ (-α) = starRingEnd ℂ (blochA4 k g τ b η l₁ l₂ α) := by
  have hev := (evalR_neg_eq_self_iff_coeff_neg_eq hσ η).mp heven
  rw [blochA4_def, blochA4_def, arclengthSq1DC_neg η hev,
    blochA1_neg_arg hσ k η hreal heven, blochA3_neg_arg hσ k η hreal heven]
  simp only [map_sub, map_add, map_mul, map_neg, map_div₀, map_pow, Complex.conj_ofReal,
    Complex.conj_eq_iff_im.mpr (im_arclengthSq1DC_ofReal hσ η hreal α)]

private theorem blochA4_periodic {σ : ℝ} (k g τ b : ℝ) (η : AnalyticTorusFn σ) (l₁ l₂ : ℤ)
    (α : ℝ) : blochA4 k g τ b η l₁ l₂ (α + 2 * π) = blochA4 k g τ b η l₁ l₂ α := by
  have hp (m : ℤ × ℤ → ℂ) :
      AnalyticTorusFn.symbolEvalC η m ((α : ℂ) + 2 * π, 0) =
        AnalyticTorusFn.symbolEvalC η m (α, 0) :=
    AnalyticTorusFn.symbolEvalC_periodic_fst η m (α, 0)
  simp only [blochA4_def, blochA3_def, blochA2_def, blochA1_def, curvature1DC_def,
    invArclengthPow321DC_def, arclengthSq1DC_def, d1Eta1DC_def, hd1Eta1DC_def, d2Eta1DC_def,
    hd2Eta1DC_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, hp]

section BlochSymmetry

variable {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
  (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁) (k g τ : ℝ)

/-- Conjugate symmetry of Bloch Fourier coefficients under mode negation for real-valued `η`. -/
theorem blochModeUCoeff_neg_mode (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (l₁ l₂ j : ℤ) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂) (-j) =
      starRingEnd ℂ (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j) := by
  by_cases h0 : (j, l₂) = (0, 0)
  · have h0' : (-j, -l₂) = (0, 0) := by rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; simp
    rw [blochModeUCoeff_zero_zero d hρ_pos hρ_lt hρ_σ₁ k g τ h0',
      blochModeUCoeff_zero_zero d hρ_pos hρ_lt hρ_σ₁ k g τ h0, map_zero]
  · have hne' : (-j, -l₂) ≠ (0, 0) := fun h ↦ h0 (by
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      exact Prod.ext (neg_eq_zero.mp h1) (neg_eq_zero.mp h2))
    rw [blochModeUCoeff_eq_integral d hρ_pos hρ_lt hρ_σ₁ k g τ hne',
      blochModeUCoeff_eq_integral d hρ_pos hρ_lt hρ_σ₁ k g τ h0]
    simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal, conj_intervalIntegral]
    congr 1
    refine intervalIntegral.integral_congr fun α₁ _ ↦ ?_
    rw [← Complex.exp_conj, blochA4_neg_mode hσ k g τ b η hreal]
    congr 2
    simp only [map_mul, map_neg, map_sub, Complex.conj_I, map_intCast, Complex.conj_ofReal,
      Int.cast_sub, Int.cast_neg]
    ring

/-- Pointwise conjugate symmetry of `blochModeFn` under simultaneous sign flip of `(l₁, l₂)`. -/
theorem evalR_blochModeFn_neg_mode (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (l₁ l₂ : ℤ) (α : ℝ × ℝ) :
    (blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂)).evalR α =
      starRingEnd ℂ ((blochModeFn d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂).evalR α) := by
  rcases α with ⟨α₁, α₂⟩
  rw [evalR_blochModeFn, evalR_blochModeFn, map_mul, Complex.conj_tsum, ← Complex.exp_conj]
  congr 1
  · rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun j ↦ ?_
    simp only [Equiv.neg_apply, blochModeUCoeff_neg_mode d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal,
      map_mul, ← Complex.exp_conj]
    congr 2
    simp only [Int.cast_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal]; ring
  · congr 1
    simp only [Int.cast_neg, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]; ring

/-- When `η` is real-valued and even, every Bloch Fourier coefficient is real. -/
theorem blochModeUCoeff_im_eq_zero (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ j : ℤ) :
    (blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j).im = 0 := by
  by_cases h0 : (j, l₂) = (0, 0)
  · rw [blochModeUCoeff_zero_zero d hρ_pos hρ_lt hρ_σ₁ k g τ h0, Complex.zero_im]
  · rw [← Complex.conj_eq_iff_im, blochModeUCoeff_eq_integral d hρ_pos hρ_lt hρ_σ₁ k g τ h0]
    let F : ℝ → ℂ := fun α ↦
      Complex.exp (-Complex.I * ((j - l₁ : ℤ) : ℂ) * (α : ℂ)) * blochA4 k g τ b η l₁ l₂ α
    have hF_conj (α : ℝ) : starRingEnd ℂ (F α) = F (2 * π - α) := by
      dsimp only [F]
      rw [map_mul, ← Complex.exp_conj, ← blochA4_neg_arg hσ k g τ b η hreal heven,
        show (2 * π - α : ℝ) = -α + 2 * π by ring, blochA4_periodic]
      congr 1
      have hexp : -Complex.I * ((j - l₁ : ℤ) : ℂ) * (((-α + 2 * π : ℝ) : ℂ)) =
          starRingEnd ℂ (-Complex.I * ((j - l₁ : ℤ) : ℂ) * (α : ℂ)) +
            ((-(j - l₁) : ℤ) : ℂ) * (2 * π * Complex.I) := by
        simp only [map_mul, map_neg, Complex.conj_I, map_intCast, Complex.conj_ofReal,
          Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Int.cast_neg]
        ring
      rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    change starRingEnd ℂ ((2 * π : ℂ)⁻¹ * ∫ α₁ in (0 : ℝ)..2 * π, F α₁) =
      (2 * π : ℂ)⁻¹ * ∫ α₁ in (0 : ℝ)..2 * π, F α₁
    rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, conj_intervalIntegral]
    congr 1
    calc ∫ α₁ in (0 : ℝ)..2 * π, starRingEnd ℂ (F α₁)
        = ∫ α₁ in (0 : ℝ)..2 * π, F (2 * π - α₁) :=
          intervalIntegral.integral_congr fun α₁ _ ↦ hF_conj α₁
      _ = ∫ α₁ in (2 * π - 2 * π)..(2 * π - 0), F α₁ :=
          intervalIntegral.integral_comp_sub_left F (2 * π)
      _ = ∫ α₁ in (0 : ℝ)..2 * π, F α₁ := by simp

/-- Mode-reflection invariance `\hat{u}_{-j}^{(-l_1, -l_2)} = \hat{u}_j^{(l_1, l_2)}` for real,
even periodic waves. -/
theorem blochModeUCoeff_neg_eq (hσ : 0 < σ) (hreal : ∀ α : ℝ × ℝ, (η.evalR α).im = 0)
    (heven : ∀ α : ℝ × ℝ, η.evalR (-α) = η.evalR α) (l₁ l₂ j : ℤ) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ (-l₁) (-l₂) (-j) =
      blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₂ j := by
  rw [blochModeUCoeff_neg_mode d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal,
    Complex.conj_eq_iff_im.mpr
      (blochModeUCoeff_im_eq_zero d hρ_pos hρ_lt hρ_σ₁ k g τ hσ hreal heven l₁ l₂ j)]

end BlochSymmetry

theorem blochA1_rescale {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₀ : ℤ) (α : ℝ) :
    blochA1 (k * (l₀ : ℝ)) η l₁ 1 α = blochA1 k η l₁ l₀ α := by
  rw [blochA1_def, blochA1_def]; simp only [Int.cast_one, mul_one]

theorem blochA2_rescale {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₀ : ℤ) (α : ℝ) :
    blochA2 (k * (l₀ : ℝ)) η l₁ 1 α = blochA2 k η l₁ l₀ α := by
  rw [blochA2_def, blochA2_def]; simp only [Int.cast_one, mul_one]

theorem blochA3_rescale {σ : ℝ} (k : ℝ) (η : AnalyticTorusFn σ) (l₁ l₀ : ℤ) (α : ℝ) :
    blochA3 (k * (l₀ : ℝ)) η l₁ 1 α = blochA3 k η l₁ l₀ α := by
  rw [blochA3_def, blochA3_def, blochA1_rescale, blochA2_rescale]

theorem blochA4_rescale {σ : ℝ} (k g τ b : ℝ) (η : AnalyticTorusFn σ) (l₁ l₀ : ℤ) (α : ℝ) :
    blochA4 (k * (l₀ : ℝ)) g τ b η l₁ 1 α = blochA4 k g τ b η l₁ l₀ α := by
  rw [blochA4_def, blochA4_def, blochA1_rescale, blochA3_rescale]

/-- Frequency-rescaling invariance of the Bloch Fourier coefficients for any `l₀ ≠ 0`. -/
theorem blochModeUCoeff_rescale {σ σ₁ ρ : ℝ} {η : AnalyticTorusFn σ} {b : ℝ}
    (d : PeriodicCoeffStrip η b) (hρ_pos : 0 < ρ) (hρ_lt : ρ < d.ρ₁) (hρ_σ₁ : ρ < σ₁)
    (k g τ : ℝ) (l₁ : ℤ) {l₀ : ℤ} (hl₀ : l₀ ≠ 0) (j : ℤ) :
    blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ (k * (l₀ : ℝ)) g τ l₁ 1 j =
      blochModeUCoeff d hρ_pos hρ_lt hρ_σ₁ k g τ l₁ l₀ j := by
  rw [blochModeUCoeff_eq_integral d hρ_pos hρ_lt hρ_σ₁ (k * (l₀ : ℝ)) g τ (by simp),
    blochModeUCoeff_eq_integral d hρ_pos hρ_lt hρ_σ₁ k g τ
      (fun h ↦ hl₀ (Prod.ext_iff.mp h).2)]
  simp_rw [blochA4_rescale]

end Papers.arxiv_2208_05954
