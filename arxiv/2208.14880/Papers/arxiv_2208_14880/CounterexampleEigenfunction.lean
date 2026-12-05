module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Beiner, Nancy Mae Eagles, William
   Verreault, Runyue Wang, "A counterexample to symmetry of $L^p$ norms of eigenfunctions",
   arXiv:2208.14880 (v1), https://arxiv.org/abs/2208.14880. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.EigenfunctionSymmetry

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Counterexample Eigenfunction on the Flat 3-Torus

This module formalizes the Laplace–Beltrami eigenfunction
`ψ(x, y, z) = sin(2π(x + y)) - cos(2π(y - z)) - sin(2π(x + z))` on `(UnitAddTorus (Fin 3),
flatMetric 3)` with eigenvalue `8π²`, together with its global pointwise and $L^\infty$ bounds,
the positive and negative part moment ratios `counterexampleF` and `counterexampleG`, their
Hölder monotonicity, `|g(q)| ≤ 3 / 2`, and the logarithmic-derivative strict-increase criterion
for the $p$-moment ratio.

## Main declarations

* `Papers.arxiv_2208_14880.counterexamplePsi`,
  `Papers.arxiv_2208_14880.counterexamplePsi_def`,
  `Papers.arxiv_2208_14880.continuous_counterexamplePsi`,
  `Papers.arxiv_2208_14880.measurable_counterexamplePsi`,
  `Papers.arxiv_2208_14880.counterexamplePsi_ofEuclidean`: definition, regularity, and Euclidean
  lift of `ψ`.
* `Papers.arxiv_2208_14880.contMDiff_counterexamplePsi`,
  `Papers.arxiv_2208_14880.isLaplaceEigenfunction_counterexamplePsi`,
  `Papers.arxiv_2208_14880.exists_ne_counterexamplePsi`: smoothness, eigenvalue `8π²`, and
  nonconstancy.
* `Papers.arxiv_2208_14880.counterexamplePsi_le_three`,
  `Papers.arxiv_2208_14880.neg_three_halves_le_counterexamplePsi`,
  `Papers.arxiv_2208_14880.eLpNorm_top_counterexamplePsi_pos`,
  `Papers.arxiv_2208_14880.eLpNorm_top_counterexamplePsi_neg`: pointwise bounds `-3 / 2 ≤ ψ ≤ 3`
  and exact $L^\infty$ norms `‖ψ₊‖_∞ = 3` and `‖ψ₋‖_∞ = 3 / 2`.
* `Papers.arxiv_2208_14880.counterexamplePosMeasure`,
  `Papers.arxiv_2208_14880.counterexamplePosMeasure_def`,
  `Papers.arxiv_2208_14880.counterexampleNegMeasure`,
  `Papers.arxiv_2208_14880.counterexampleNegMeasure_def` (with scoped `IsFiniteMeasure` and
  `NeZero` instances): restricted measures on `{ψ > 0}` and `{ψ < 0}`.
* `Papers.arxiv_2208_14880.eLpNorm_toReal_pos_eq_integral_rpow`,
  `Papers.arxiv_2208_14880.eLpNorm_toReal_neg_eq_integral_rpow`: identification of `L^p` norms
  for `1 ≤ p < ∞` with integrals against `counterexamplePosMeasure` and `counterexampleNegMeasure`.
* `Papers.arxiv_2208_14880.counterexampleF`, `Papers.arxiv_2208_14880.counterexampleF_def`,
  `Papers.arxiv_2208_14880.counterexampleG`, `Papers.arxiv_2208_14880.counterexampleG_def`,
  `Papers.arxiv_2208_14880.antitoneOn_counterexampleF`,
  `Papers.arxiv_2208_14880.monotoneOn_counterexampleG`, `Papers.arxiv_2208_14880.lem_mono`,
  `Papers.arxiv_2208_14880.counterexampleG_nonneg`,
  `Papers.arxiv_2208_14880.counterexampleG_le`,
  `Papers.arxiv_2208_14880.abs_counterexampleG_le`: moment ratios `f(p)` and `g(q)`,
  monotonicity on `[1, ∞)` and `[0, ∞)`, and uniform bound `|g(q)| ≤ 3 / 2`.
* `Papers.arxiv_2208_14880.counterexampleMomentRatio`,
  `Papers.arxiv_2208_14880.counterexampleMomentRatio_def`,
  `Papers.arxiv_2208_14880.counterexampleMomentRatio_one`,
  `Papers.arxiv_2208_14880.hasDerivAt_counterexampleMomentRatio`,
  `Papers.arxiv_2208_14880.deriv_counterexampleMomentRatio_ge`,
  `Papers.arxiv_2208_14880.counterexampleMomentRatio_gt_one_of_add_lt_two`: moment ratio
  `∫ ψ₊^p / ∫ ψ₋^p`, value `1` at `p = 1`, exact derivative, derivative lower bound, and
  strict increase above `1` when `f(p) + g(p) < 2` for `p ≥ 1`.

## Source correspondence

* `main.tex` (Sections 2 and 3):
  * Section 2 (definition of `ψ` and eigenvalue `8π²`):
    `Papers.arxiv_2208_14880.counterexamplePsi`,
    `Papers.arxiv_2208_14880.isLaplaceEigenfunction_counterexamplePsi`,
    `Papers.arxiv_2208_14880.exists_ne_counterexamplePsi`.
  * Section 2 (, derivative lower bound, and strict-increase reduction):
    `Papers.arxiv_2208_14880.counterexampleMomentRatio`,
    `Papers.arxiv_2208_14880.counterexampleMomentRatio_one`,
    `Papers.arxiv_2208_14880.hasDerivAt_counterexampleMomentRatio`,
    `Papers.arxiv_2208_14880.deriv_counterexampleMomentRatio_ge`,
    `Papers.arxiv_2208_14880.counterexampleMomentRatio_gt_one_of_add_lt_two`.
  * Section 2: `Papers.arxiv_2208_14880.lem_mono`,
    `Papers.arxiv_2208_14880.antitoneOn_counterexampleF`,
    `Papers.arxiv_2208_14880.monotoneOn_counterexampleG`.
  * Section 3 (line 281, `‖ψ₋‖_∞ = 3/2` and `|g(p)| ≤ 3/2`):
    `Papers.arxiv_2208_14880.neg_three_halves_le_counterexamplePsi`,
    `Papers.arxiv_2208_14880.eLpNorm_top_counterexamplePsi_neg`,
    `Papers.arxiv_2208_14880.counterexampleG_le`,
    `Papers.arxiv_2208_14880.abs_counterexampleG_le`.

## Formalization notes
None.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_14880

open Filter MeasureTheory Set TauCeti TauCeti.Manifold UnitAddTorus
open scoped ContDiff ENNReal FlatTorus InnerProductSpace Laplacian Manifold Real Topology

/-! ### Definition and Basic Regularity of `counterexamplePsi` -/

section Definition

/-- The counterexample Laplace eigenfunction
`ψ(x, y, z) = sin(2π(x + y)) - cos(2π(y - z)) - sin(2π(x + z))` on `UnitAddTorus (Fin 3)`. -/
@[expose] def counterexamplePsi (z : UnitAddTorus (Fin 3)) : ℝ :=
  (fourier (1 : ℤ) (z 0 + z 1)).im - (fourier (1 : ℤ) (z 1 - z 2)).re -
    (fourier (1 : ℤ) (z 0 + z 2)).im

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexamplePsi`. -/
theorem counterexamplePsi_def (z : UnitAddTorus (Fin 3)) :
    counterexamplePsi z =
      (fourier (1 : ℤ) (z 0 + z 1)).im - (fourier (1 : ℤ) (z 1 - z 2)).re -
        (fourier (1 : ℤ) (z 0 + z 2)).im :=
  rfl

/-- Continuity of `counterexamplePsi` on `UnitAddTorus (Fin 3)`. -/
theorem continuous_counterexamplePsi : Continuous counterexamplePsi := by
  have h0 : Continuous fun z : UnitAddTorus (Fin 3) ↦ z 0 := continuous_apply 0
  have h1 : Continuous fun z : UnitAddTorus (Fin 3) ↦ z 1 := continuous_apply 1
  have h2 : Continuous fun z : UnitAddTorus (Fin 3) ↦ z 2 := continuous_apply 2
  have hf1 : Continuous fun z : UnitAddTorus (Fin 3) ↦ (fourier (1 : ℤ) (z 0 + z 1)).im :=
    Complex.continuous_im.comp ((fourier (1 : ℤ)).continuous.comp (h0.add h1))
  have hf2 : Continuous fun z : UnitAddTorus (Fin 3) ↦ (fourier (1 : ℤ) (z 1 - z 2)).re :=
    Complex.continuous_re.comp ((fourier (1 : ℤ)).continuous.comp (h1.sub h2))
  have hf3 : Continuous fun z : UnitAddTorus (Fin 3) ↦ (fourier (1 : ℤ) (z 0 + z 2)).im :=
    Complex.continuous_im.comp ((fourier (1 : ℤ)).continuous.comp (h0.add h2))
  exact (hf1.sub hf2).sub hf3

/-- Measurability of `counterexamplePsi` on `UnitAddTorus (Fin 3)`. -/
theorem measurable_counterexamplePsi : Measurable counterexamplePsi :=
  continuous_counterexamplePsi.measurable

private lemma fourier_one_coe_re (t : ℝ) :
    (fourier (1 : ℤ) (t : UnitAddCircle)).re = Real.cos (2 * π * t) := by
  simp only [fourier_coe_apply, Int.cast_one]
  rw [show (2 * ↑π * Complex.I * 1 * ↑t / ↑(1 : ℝ) : ℂ) = ↑(2 * π * t) * Complex.I by
    push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma fourier_one_coe_im (t : ℝ) :
    (fourier (1 : ℤ) (t : UnitAddCircle)).im = Real.sin (2 * π * t) := by
  simp only [fourier_coe_apply, Int.cast_one]
  rw [show (2 * ↑π * Complex.I * 1 * ↑t / ↑(1 : ℝ) : ℂ) = ↑(2 * π * t) * Complex.I by
    push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- Evaluation of `counterexamplePsi` along the Euclidean covering map `ofEuclidean 3`. -/
@[simp]
theorem counterexamplePsi_ofEuclidean (x : EuclideanSpace ℝ (Fin 3)) :
    counterexamplePsi (ofEuclidean 3 x) =
      Real.sin (2 * π * (x.ofLp 0 + x.ofLp 1)) - Real.cos (2 * π * (x.ofLp 1 - x.ofLp 2)) -
        Real.sin (2 * π * (x.ofLp 0 + x.ofLp 2)) := by
  rw [counterexamplePsi_def, ofEuclidean_apply, ofEuclidean_apply, ofEuclidean_apply]
  rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_add]
  change (fourier (1 : ℤ) ((x.ofLp 0 + x.ofLp 1 : ℝ) : UnitAddCircle)).im -
      (fourier (1 : ℤ) ((x.ofLp 1 - x.ofLp 2 : ℝ) : UnitAddCircle)).re -
      (fourier (1 : ℤ) ((x.ofLp 0 + x.ofLp 2 : ℝ) : UnitAddCircle)).im = _
  rw [fourier_one_coe_im, fourier_one_coe_re, fourier_one_coe_im]

end Definition

/-! ### Smoothness, Eigenfunction Property, and Nonconstancy -/

section Eigenfunction

private def coordProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toContinuousLinearMap

private lemma coordProj_apply (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    coordProj i x = x.ofLp i :=
  rfl

private lemma counterexamplePsi_comp_ofEuclidean :
    counterexamplePsi ∘ ofEuclidean 3 =
      fun x : EuclideanSpace ℝ (Fin 3) ↦
        Real.sin (2 * π * (coordProj 0 + coordProj 1) x) -
          Real.cos (2 * π * (coordProj 1 - coordProj 2) x) -
          Real.sin (2 * π * (coordProj 0 + coordProj 2) x) := by
  ext x
  simp [coordProj_apply]

/-- Smoothness (`C^∞`) of `counterexamplePsi` on `UnitAddTorus (Fin 3)`. -/
theorem contMDiff_counterexamplePsi :
    ContMDiff (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ) ∞ counterexamplePsi := by
  rw [contMDiff_iff_contDiff_comp_ofEuclidean, counterexamplePsi_comp_ofEuclidean]
  exact ((Real.contDiff_sin.comp (contDiff_const.mul (coordProj 0 + coordProj 1).contDiff)).sub
    (Real.contDiff_cos.comp (contDiff_const.mul (coordProj 1 - coordProj 2).contDiff))).sub
    (Real.contDiff_sin.comp (contDiff_const.mul (coordProj 0 + coordProj 2).contDiff))

/-- `counterexamplePsi` is a Laplace–Beltrami eigenfunction on `(UnitAddTorus (Fin 3),
flatMetric 3)` with eigenvalue `8π²`. -/
theorem isLaplaceEigenfunction_counterexamplePsi :
    IsLaplaceEigenfunction (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ))
      counterexamplePsi (8 * π ^ 2) := by
  have hreg : ContMDiff (ModelWithCorners.pi fun _ : Fin 3 ↦ 𝓘(ℝ)) 𝓘(ℝ) 2 counterexamplePsi :=
    contMDiff_counterexamplePsi.of_le (by simp)
  refine ⟨hreg, fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean 3 z
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := coordProj 0 + coordProj 1
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := coordProj 1 - coordProj 2
  let C : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := coordProj 0 + coordProj 2
  rw [laplaceBeltrami_ofEuclidean hreg.contMDiffAt, counterexamplePsi_comp_ofEuclidean]
  change Δ (fun t ↦ Real.sin (2 * π * A t) - Real.cos (2 * π * B t) -
    Real.sin (2 * π * C t)) x = -(8 * π ^ 2 * counterexamplePsi (ofEuclidean 3 x))
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
  let df : EuclideanSpace ℝ (Fin 3) → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun y ↦
    (2 * π * Real.cos (2 * π * A y)) • A - (-(2 * π * Real.sin (2 * π * B y))) • B -
      (2 * π * Real.cos (2 * π * C y)) • C
  have h1 : ∀ y : EuclideanSpace ℝ (Fin 3),
      HasFDerivAt (fun t ↦ Real.sin (2 * π * A t) - Real.cos (2 * π * B t) -
        Real.sin (2 * π * C t)) (df y) y := fun y ↦ by
    have hA : HasFDerivAt (fun t ↦ Real.sin (2 * π * A t))
        ((2 * π * Real.cos (2 * π * A y)) • A) y := by
      have hs := (Real.hasDerivAt_sin (2 * π * A y)).comp_hasFDerivAt y
        (A.hasFDerivAt.const_mul (2 * π))
      rwa [smul_smul, mul_comm (Real.cos _) (2 * π)] at hs
    have hB : HasFDerivAt (fun t ↦ Real.cos (2 * π * B t))
        ((-(2 * π * Real.sin (2 * π * B y))) • B) y := by
      have hc := (Real.hasDerivAt_cos (2 * π * B y)).comp_hasFDerivAt y
        (B.hasFDerivAt.const_mul (2 * π))
      rwa [smul_smul, neg_mul, mul_comm (Real.sin _) (2 * π)] at hc
    have hC : HasFDerivAt (fun t ↦ Real.sin (2 * π * C t))
        ((2 * π * Real.cos (2 * π * C y)) • C) y := by
      have hs := (Real.hasDerivAt_sin (2 * π * C y)).comp_hasFDerivAt y
        (C.hasFDerivAt.const_mul (2 * π))
      rwa [smul_smul, mul_comm (Real.cos _) (2 * π)] at hs
    exact (hA.sub hB).sub hC
  have hf1 : fderiv ℝ (fun t : EuclideanSpace ℝ (Fin 3) ↦
      Real.sin (2 * π * A t) - Real.cos (2 * π * B t) - Real.sin (2 * π * C t)) = df :=
    funext fun y ↦ (h1 y).fderiv
  have h2 : HasFDerivAt df
      ((((-(4 * π ^ 2) * Real.sin (2 * π * A x)) • A).smulRight A -
        ((-(4 * π ^ 2 * Real.cos (2 * π * B x))) • B).smulRight B) -
        ((-(4 * π ^ 2) * Real.sin (2 * π * C x)) • C).smulRight C) x := by
    have hA2 : HasFDerivAt (fun y ↦ (2 * π * Real.cos (2 * π * A y)) • A)
        (((-(4 * π ^ 2) * Real.sin (2 * π * A x)) • A).smulRight A) x := by
      have hc := ((Real.hasDerivAt_cos (2 * π * A x)).const_mul (2 * π)).comp_hasFDerivAt x
        (A.hasFDerivAt.const_mul (2 * π))
      have hc' : HasFDerivAt (fun y ↦ 2 * π * Real.cos (2 * π * A y))
          ((-(4 * π ^ 2) * Real.sin (2 * π * A x)) • A) x := by
        refine hc.congr_fderiv ?_
        rw [smul_smul]
        congr 1
        ring
      exact hc'.smul_const A
    have hB2 : HasFDerivAt (fun y ↦ (-(2 * π * Real.sin (2 * π * B y))) • B)
        (((-(4 * π ^ 2 * Real.cos (2 * π * B x))) • B).smulRight B) x := by
      have hs := ((Real.hasDerivAt_sin (2 * π * B x)).const_mul (2 * π)).neg.comp_hasFDerivAt x
        (B.hasFDerivAt.const_mul (2 * π))
      have hs' : HasFDerivAt (fun y ↦ -(2 * π * Real.sin (2 * π * B y)))
          ((-(4 * π ^ 2 * Real.cos (2 * π * B x))) • B) x := by
        refine hs.congr_fderiv ?_
        rw [smul_smul]
        congr 1
        ring
      exact hs'.smul_const B
    have hC2 : HasFDerivAt (fun y ↦ (2 * π * Real.cos (2 * π * C y)) • C)
        (((-(4 * π ^ 2) * Real.sin (2 * π * C x)) • C).smulRight C) x := by
      have hc := ((Real.hasDerivAt_cos (2 * π * C x)).const_mul (2 * π)).comp_hasFDerivAt x
        (C.hasFDerivAt.const_mul (2 * π))
      have hc' : HasFDerivAt (fun y ↦ 2 * π * Real.cos (2 * π * C y))
          ((-(4 * π ^ 2) * Real.sin (2 * π * C x)) • C) x := by
        refine hc.congr_fderiv ?_
        rw [smul_smul]
        congr 1
        ring
      exact hc'.smul_const C
    exact (hA2.sub hB2).sub hC2
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hterm (i : Fin 3) :
      iteratedFDeriv ℝ 2 (fun t ↦
          Real.sin (2 * π * A t) - Real.cos (2 * π * B t) - Real.sin (2 * π * C t)) x
          ![b i, b i] =
        (-(4 * π ^ 2) * Real.sin (2 * π * A x)) * (A (b i)) ^ 2 +
          (4 * π ^ 2 * Real.cos (2 * π * B x)) * (B (b i)) ^ 2 -
          (-(4 * π ^ 2) * Real.sin (2 * π * C x)) * (C (b i)) ^ 2 := by
    rw [iteratedFDeriv_two_apply, hf1, h2.fderiv]
    change (((((-(4 * π ^ 2) * Real.sin (2 * π * A x)) • A).smulRight A -
        ((-(4 * π ^ 2 * Real.cos (2 * π * B x))) • B).smulRight B) -
        ((-(4 * π ^ 2) * Real.sin (2 * π * C x)) • C).smulRight C) (b i)) (b i) = _
    simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul]
    ring
  have hsumA : ∑ i : Fin 3, (A (b i)) ^ 2 = 2 := by
    simp only [A, b, add_apply, coordProj_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.sum_univ_three]
    norm_num
  have hsumB : ∑ i : Fin 3, (B (b i)) ^ 2 = 2 := by
    simp only [B, b, sub_apply, coordProj_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.sum_univ_three]
    norm_num
  have hsumC : ∑ i : Fin 3, (C (b i)) ^ 2 = 2 := by
    simp only [C, b, add_apply, coordProj_apply,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.sum_univ_three]
    norm_num
  dsimp only
  dsimp only [b] at hterm hsumA hsumB hsumC
  rw [Finset.sum_congr rfl (fun i _ ↦ hterm i), Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    hsumA, hsumB, hsumC]
  rw [show counterexamplePsi (ofEuclidean 3 x) =
      Real.sin (2 * π * A x) - Real.cos (2 * π * B x) - Real.sin (2 * π * C x) by
    simp [A, B, C, coordProj_apply]]
  ring

/-- `counterexamplePsi` is nonconstant on `UnitAddTorus (Fin 3)`. -/
theorem exists_ne_counterexamplePsi : ∃ x y, counterexamplePsi x ≠ counterexamplePsi y := by
  let x₁ : EuclideanSpace ℝ (Fin 3) := 0
  let x₂ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1 / 2, 0]
  refine ⟨ofEuclidean 3 x₁, ofEuclidean 3 x₂, ?_⟩
  have hx1 : counterexamplePsi (ofEuclidean 3 x₁) = -1 := by
    rw [counterexamplePsi_ofEuclidean]
    simp [x₁]
  have hx2 : counterexamplePsi (ofEuclidean 3 x₂) = 1 := by
    have h0 : x₂.ofLp 0 = 0 := rfl
    have h1 : x₂.ofLp 1 = 1 / 2 := rfl
    have h2 : x₂.ofLp 2 = 0 := rfl
    rw [counterexamplePsi_ofEuclidean, h0, h1, h2,
      show 2 * π * (0 + 1 / 2 : ℝ) = π by ring,
      show 2 * π * (1 / 2 - 0 : ℝ) = π by ring,
      show 2 * π * (0 + 0 : ℝ) = 0 by ring]
    norm_num [Real.sin_pi, Real.cos_pi]
  rw [hx1, hx2]
  norm_num

end Eigenfunction

/-! ### Global Pointwise Bounds, $L^\infty$ Norms, and Restricted Measures -/

section BoundsAndMeasures

/-- Global upper bound `counterexamplePsi z ≤ 3`. -/
theorem counterexamplePsi_le_three : ∀ z, counterexamplePsi z ≤ 3 := by
  intro z
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean 3 z
  rw [counterexamplePsi_ofEuclidean]
  linarith [Real.sin_le_one (2 * π * (x.ofLp 0 + x.ofLp 1)),
    Real.neg_one_le_cos (2 * π * (x.ofLp 1 - x.ofLp 2)),
    Real.neg_one_le_sin (2 * π * (x.ofLp 0 + x.ofLp 2))]

/-- Global lower bound `-3 / 2 ≤ counterexamplePsi z`. -/
theorem neg_three_halves_le_counterexamplePsi : ∀ z, -(3 / 2 : ℝ) ≤ counterexamplePsi z := by
  intro z
  obtain ⟨x, rfl⟩ := surjective_ofEuclidean 3 z
  rw [counterexamplePsi_ofEuclidean]
  set a : ℝ := 2 * π * (x.ofLp 0 + x.ofLp 2)
  set b : ℝ := 2 * π * (x.ofLp 1 - x.ofLp 2)
  have hab : 2 * π * (x.ofLp 0 + x.ofLp 1) = a + b := by dsimp [a, b]; ring
  have hsin_diff : Real.sin (a + b) - Real.sin a =
      2 * Real.sin (b / 2) * Real.cos (a + b / 2) := by
    rw [Real.sin_sub_sin]
    ring_nf
  have hcos_b : Real.cos b = 1 - 2 * Real.sin (b / 2) ^ 2 := by
    conv_lhs => rw [show b = 2 * (b / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (b / 2)]
  have htrig : Real.sin (a + b) - Real.cos b - Real.sin a =
      2 * Real.sin (b / 2) ^ 2 + 2 * Real.sin (b / 2) * Real.cos (a + b / 2) - 1 := by
    linarith [hsin_diff, hcos_b]
  have hb2 : b / 2 = π * (x.ofLp 1 - x.ofLp 2) := by dsimp [b]; ring
  have hprod : -|Real.sin (π * (x.ofLp 1 - x.ofLp 2))| ≤
      Real.sin (π * (x.ofLp 1 - x.ofLp 2)) * Real.cos (a + π * (x.ofLp 1 - x.ofLp 2)) := by
    have h1 : |Real.sin (π * (x.ofLp 1 - x.ofLp 2)) *
          Real.cos (a + π * (x.ofLp 1 - x.ofLp 2))| ≤
        |Real.sin (π * (x.ofLp 1 - x.ofLp 2))| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    exact (abs_le.1 h1).1
  rw [hab, htrig, hb2, ← sq_abs]
  nlinarith [sq_nonneg (|Real.sin (π * (x.ofLp 1 - x.ofLp 2))| - 1 / 2)]

private lemma eLpNorm_top_indicator_pos_eq_of_le_of_attains {u : UnitAddTorus (Fin 3) → ℝ}
    {C : ℝ} (hC : 0 < C) (hu : Continuous u) (hle : ∀ z, u z ≤ C)
    {z₀ : UnitAddTorus (Fin 3)} (hz₀ : u z₀ = C) :
    eLpNorm ({z | 0 < u z}.indicator u) ⊤ volume = ENNReal.ofReal C := by
  have hm : AEStronglyMeasurable ({z | 0 < u z}.indicator u)
      (volume : Measure (UnitAddTorus (Fin 3))) :=
    (hu.measurable.indicator (measurableSet_lt measurable_const hu.measurable)).aestronglyMeasurable
  rw [eLpNorm_exponent_top hm, eLpNormEssSup_eq_essSup_eNorm]
  refine le_antisymm ?_ ?_
  · refine essSup_le_of_ae_le (ENNReal.ofReal C) (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    by_cases hz : 0 < u z
    · rw [Set.indicator_of_mem hz, Real.eNorm_eq_ofReal hz.le]
      exact ENNReal.ofReal_le_ofReal (hle z)
    · rw [Set.indicator_of_notMem (show z ∉ {w | 0 < u w} from hz), eNorm_zero]
      exact bot_le
  · by_contra! hlt
    obtain ⟨c, hc1, hc2⟩ := exists_between hlt
    have hct : c < ⊤ := lt_of_lt_of_le hc2 le_top
    have hc_real : c.toReal < C := by
      have hc_eq : ENNReal.ofReal c.toReal = c := ENNReal.ofReal_toReal hct.ne
      rw [← hc_eq] at hc2
      exact (ENNReal.ofReal_lt_ofReal_iff hC).1 hc2
    have hae : ∀ᵐ z ∂(volume : Measure (UnitAddTorus (Fin 3))),
        ‖{z | 0 < u z}.indicator u z‖ₑ < c :=
      ae_lt_of_essSup_lt hc1
    let r : ℝ := max c.toReal 0
    have hr_nn : 0 ≤ r := le_max_right _ _
    have hr_lt : r < C := max_lt hc_real hC
    let U : Set (UnitAddTorus (Fin 3)) := {z | r < u z}
    have hU_open : IsOpen U := isOpen_lt continuous_const hu
    have hz₀U : z₀ ∈ U := by simpa [U, hz₀] using hr_lt
    have hU_pos : 0 < (volume : Measure (UnitAddTorus (Fin 3))) U := by
      rw [← riemannianVolume_flatMetric_eq_volume]
      exact hU_open.measure_pos _ ⟨z₀, hz₀U⟩
    have hU_sub : U ⊆ {z | ¬ ‖{w | 0 < u w}.indicator u z‖ₑ < c} := by
      intro z hzU hzlt
      have hz_pos : 0 < u z := lt_of_le_of_lt hr_nn hzU
      have hcr : c ≤ ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_toReal hct.ne]
        exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
      have hle_c : c ≤ ‖{w | 0 < u w}.indicator u z‖ₑ := by
        rw [Set.indicator_of_mem hz_pos, Real.eNorm_eq_ofReal hz_pos.le]
        exact hcr.trans (ENNReal.ofReal_le_ofReal (le_of_lt hzU))
      exact not_lt_of_ge hle_c hzlt
    have hnull : (volume : Measure (UnitAddTorus (Fin 3))) U = 0 :=
      measure_mono_null hU_sub (ae_iff.1 hae)
    exact hU_pos.ne' hnull

/-- Exact $L^\infty$ norm of the positive part: `‖ψ₊‖_∞ = 3`. -/
theorem eLpNorm_top_counterexamplePsi_pos :
    eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) ⊤ volume = 3 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![3 / 4, 1 / 2, 0]
  have hx₀ : counterexamplePsi (ofEuclidean 3 x₀) = 3 := by
    have h0 : x₀.ofLp 0 = 3 / 4 := rfl
    have h1 : x₀.ofLp 1 = 1 / 2 := rfl
    have h2 : x₀.ofLp 2 = 0 := rfl
    rw [counterexamplePsi_ofEuclidean, h0, h1, h2]
    have hs1 : Real.sin (2 * π * (3 / 4 + 1 / 2)) = 1 := by
      rw [show (2 * π * (3 / 4 + 1 / 2 : ℝ)) = π / 2 + 2 * π by ring, Real.sin_add_two_pi,
        Real.sin_pi_div_two]
    have hc1 : Real.cos (2 * π * (1 / 2 - 0)) = -1 := by
      rw [show (2 * π * (1 / 2 - 0 : ℝ)) = π by ring, Real.cos_pi]
    have hs2 : Real.sin (2 * π * (3 / 4 + 0)) = -1 := by
      rw [show (2 * π * (3 / 4 + 0 : ℝ)) = 3 * π / 2 by ring,
        show (3 * π / 2 : ℝ) = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1, hc1, hs2]
    norm_num
  have h := eLpNorm_top_indicator_pos_eq_of_le_of_attains (by norm_num)
    continuous_counterexamplePsi counterexamplePsi_le_three hx₀
  simpa using h

/-- Exact $L^\infty$ norm of the negative part: `‖ψ₋‖_∞ = 3 / 2`. -/
theorem eLpNorm_top_counterexamplePsi_neg :
    eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) ⊤ volume = 3 / 2 := by
  let x₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![5 / 12, 1 / 6, 0]
  have hx₀ : (-counterexamplePsi) (ofEuclidean 3 x₀) = 3 / 2 := by
    have h0 : x₀.ofLp 0 = 5 / 12 := rfl
    have h1 : x₀.ofLp 1 = 1 / 6 := rfl
    have h2 : x₀.ofLp 2 = 0 := rfl
    rw [Pi.neg_apply, counterexamplePsi_ofEuclidean, h0, h1, h2]
    have hs1 : Real.sin (2 * π * (5 / 12 + 1 / 6)) = -(1 / 2) := by
      rw [show (2 * π * (5 / 12 + 1 / 6 : ℝ)) = π / 6 + π by ring, Real.sin_add_pi,
        Real.sin_pi_div_six]
    have hc1 : Real.cos (2 * π * (1 / 6 - 0)) = 1 / 2 := by
      rw [show (2 * π * (1 / 6 - 0 : ℝ)) = π / 3 by ring, Real.cos_pi_div_three]
    have hs2 : Real.sin (2 * π * (5 / 12 + 0)) = 1 / 2 := by
      rw [show (2 * π * (5 / 12 + 0 : ℝ)) = π - π / 6 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_six]
    rw [hs1, hc1, hs2]
    norm_num
  have hset : ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) =
      ({z | 0 < (-counterexamplePsi) z}.indicator (-counterexamplePsi)) := by
    simp only [Pi.neg_apply, neg_pos]
  rw [hset]
  have h := eLpNorm_top_indicator_pos_eq_of_le_of_attains (by norm_num)
    continuous_counterexamplePsi.neg
    (fun z ↦ neg_le.2 (neg_three_halves_le_counterexamplePsi z)) hx₀
  rw [h, ENNReal.ofReal_div_of_pos zero_lt_two]
  norm_num

/-- Haar `volume` restricted to the positive locus `{z | 0 < counterexamplePsi z}`. -/
@[expose] def counterexamplePosMeasure : Measure (UnitAddTorus (Fin 3)) :=
  (volume : Measure (UnitAddTorus (Fin 3))).restrict {z | 0 < counterexamplePsi z}

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexamplePosMeasure`. -/
theorem counterexamplePosMeasure_def :
    counterexamplePosMeasure =
      (volume : Measure (UnitAddTorus (Fin 3))).restrict {z | 0 < counterexamplePsi z} :=
  rfl

/-- `counterexamplePosMeasure` is a finite measure on `UnitAddTorus (Fin 3)`. -/
scoped instance instIsFiniteMeasureCounterexamplePosMeasure :
    IsFiniteMeasure counterexamplePosMeasure := by
  rw [counterexamplePosMeasure_def]
  have hfin : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin 3))) :=
    ⟨by rw [← riemannianVolume_flatMetric_eq_volume, riemannianVolume_flatMetric_univ]
        exact ENNReal.one_lt_top⟩
  infer_instance

/-- `counterexamplePosMeasure` is nonzero because `{ψ > 0}` is nonempty and open. -/
scoped instance instNeZeroCounterexamplePosMeasure : NeZero counterexamplePosMeasure := by
  refine ⟨fun h0 ↦ ?_⟩
  let x₀ : EuclideanSpace ℝ (Fin 3) := (EuclideanSpace.equiv (Fin 3) ℝ).symm ![0, 1 / 2, 0]
  have hz₀ : ofEuclidean 3 x₀ ∈ {z | 0 < counterexamplePsi z} := by
    have hval : counterexamplePsi (ofEuclidean 3 x₀) = 1 := by
      have h0' : x₀.ofLp 0 = 0 := rfl
      have h1' : x₀.ofLp 1 = 1 / 2 := rfl
      have h2' : x₀.ofLp 2 = 0 := rfl
      rw [counterexamplePsi_ofEuclidean, h0', h1', h2',
        show 2 * π * (0 + 1 / 2 : ℝ) = π by ring,
        show 2 * π * (1 / 2 - 0 : ℝ) = π by ring,
        show 2 * π * (0 + 0 : ℝ) = 0 by ring]
      norm_num [Real.sin_pi, Real.cos_pi]
    change 0 < counterexamplePsi (ofEuclidean 3 x₀)
    linarith
  have hpos : 0 < (volume : Measure (UnitAddTorus (Fin 3))) {z | 0 < counterexamplePsi z} := by
    rw [← riemannianVolume_flatMetric_eq_volume]
    exact (isOpen_lt continuous_const continuous_counterexamplePsi).measure_pos _ ⟨_, hz₀⟩
  have hzero : (volume : Measure (UnitAddTorus (Fin 3))) {z | 0 < counterexamplePsi z} = 0 := by
    have h' := congrArg (fun μ : Measure (UnitAddTorus (Fin 3)) ↦ μ Set.univ) h0
    simpa [counterexamplePosMeasure_def] using h'
  exact hpos.ne' hzero

/-- Haar `volume` restricted to the negative locus `{z | counterexamplePsi z < 0}`. -/
@[expose] def counterexampleNegMeasure : Measure (UnitAddTorus (Fin 3)) :=
  (volume : Measure (UnitAddTorus (Fin 3))).restrict {z | counterexamplePsi z < 0}

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexampleNegMeasure`. -/
theorem counterexampleNegMeasure_def :
    counterexampleNegMeasure =
      (volume : Measure (UnitAddTorus (Fin 3))).restrict {z | counterexamplePsi z < 0} :=
  rfl

/-- `counterexampleNegMeasure` is a finite measure on `UnitAddTorus (Fin 3)`. -/
scoped instance instIsFiniteMeasureCounterexampleNegMeasure :
    IsFiniteMeasure counterexampleNegMeasure := by
  rw [counterexampleNegMeasure_def]
  have hfin : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin 3))) :=
    ⟨by rw [← riemannianVolume_flatMetric_eq_volume, riemannianVolume_flatMetric_univ]
        exact ENNReal.one_lt_top⟩
  infer_instance

/-- `counterexampleNegMeasure` is nonzero because `{ψ < 0}` is nonempty and open. -/
scoped instance instNeZeroCounterexampleNegMeasure : NeZero counterexampleNegMeasure := by
  refine ⟨fun h0 ↦ ?_⟩
  have hz₀ : ofEuclidean 3 0 ∈ {z | counterexamplePsi z < 0} := by
    have hval : counterexamplePsi (ofEuclidean 3 0) = -1 := by
      rw [counterexamplePsi_ofEuclidean]
      simp
    change counterexamplePsi (ofEuclidean 3 0) < 0
    linarith
  have hpos : 0 < (volume : Measure (UnitAddTorus (Fin 3))) {z | counterexamplePsi z < 0} := by
    rw [← riemannianVolume_flatMetric_eq_volume]
    exact (isOpen_lt continuous_counterexamplePsi continuous_const).measure_pos _ ⟨_, hz₀⟩
  have hzero : (volume : Measure (UnitAddTorus (Fin 3))) {z | counterexamplePsi z < 0} = 0 := by
    have h' := congrArg (fun μ : Measure (UnitAddTorus (Fin 3)) ↦ μ Set.univ) h0
    simpa [counterexampleNegMeasure_def] using h'
  exact hpos.ne' hzero

private lemma eLpNorm_toReal_indicator_pos_eq {u : UnitAddTorus (Fin 3) → ℝ}
    (hu : Continuous u) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    (eLpNorm ({z | 0 < u z}.indicator u) p volume).toReal =
      (∫ z, u z ^ p.toReal ∂((volume : Measure (UnitAddTorus (Fin 3))).restrict {z | 0 < u z})) ^
        (1 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hs : MeasurableSet {z | 0 < u z} := (isOpen_lt continuous_const hu).measurableSet
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hp_top hu.aestronglyMeasurable.restrict, one_div]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem hs] with z hz
  rw [Real.norm_of_nonneg (le_of_lt hz)]

/-- For `1 ≤ p` with `p ≠ ⊤`, `(‖ψ₊‖_p).toReal` equals `(∫ ψ^p ∂counterexamplePosMeasure) ^
(1 / p.toReal)`. -/
theorem eLpNorm_toReal_pos_eq_integral_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    (eLpNorm ({z | 0 < counterexamplePsi z}.indicator counterexamplePsi) p volume).toReal =
      (∫ z, counterexamplePsi z ^ p.toReal ∂counterexamplePosMeasure) ^ (1 / p.toReal) := by
  rw [counterexamplePosMeasure_def]
  exact eLpNorm_toReal_indicator_pos_eq continuous_counterexamplePsi hp hp_top

/-- For `1 ≤ p` with `p ≠ ⊤`, `(‖ψ₋‖_p).toReal` equals `(∫ (-ψ)^p ∂counterexampleNegMeasure) ^
(1 / p.toReal)`. -/
theorem eLpNorm_toReal_neg_eq_integral_rpow {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤) :
    (eLpNorm ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) p volume).toReal =
      (∫ z, (-counterexamplePsi z) ^ p.toReal ∂counterexampleNegMeasure) ^ (1 / p.toReal) := by
  have hset : ({z | counterexamplePsi z < 0}.indicator (-counterexamplePsi)) =
      ({z | 0 < (-counterexamplePsi) z}.indicator (-counterexamplePsi)) := by
    simp only [Pi.neg_apply, neg_pos]
  rw [hset, counterexampleNegMeasure_def, show {z | counterexamplePsi z < 0} =
      {z | 0 < (-counterexamplePsi) z} by simp]
  exact eLpNorm_toReal_indicator_pos_eq continuous_counterexamplePsi.neg hp hp_top

end BoundsAndMeasures

/-! ### Moment Ratios `f(p)` and `g(q)`, Monotonicity, and Strict Increase -/

section Moments

private lemma ae_pos_counterexamplePosMeasure :
    ∀ᵐ z ∂counterexamplePosMeasure, 0 < counterexamplePsi z := by
  rw [counterexamplePosMeasure_def]
  exact ae_restrict_mem (isOpen_lt continuous_const continuous_counterexamplePsi).measurableSet

private lemma ae_pos_neg_counterexampleNegMeasure :
    ∀ᵐ z ∂counterexampleNegMeasure, 0 < (-counterexamplePsi) z := by
  rw [counterexampleNegMeasure_def]
  exact (ae_restrict_mem
    (isOpen_lt continuous_counterexamplePsi continuous_const).measurableSet).mono
    fun _ hz ↦ neg_pos.2 hz

private lemma ae_le_neg_counterexampleNegMeasure :
    ∀ᵐ z ∂counterexampleNegMeasure, (-counterexamplePsi) z ≤ 3 / 2 :=
  Eventually.of_forall fun z ↦ neg_le.2 (neg_three_halves_le_counterexamplePsi z)

/-- The positive-part moment ratio `f(p) = (∫ ψ₊^(p - 1)) / (∫ ψ₊^p)` on `{ψ > 0}`. -/
@[expose] def counterexampleF (p : ℝ) : ℝ :=
  (∫ z, counterexamplePsi z ^ (p - 1) ∂counterexamplePosMeasure) /
    (∫ z, counterexamplePsi z ^ p ∂counterexamplePosMeasure)

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexampleF`. -/
theorem counterexampleF_def (p : ℝ) :
    counterexampleF p =
      (∫ z, counterexamplePsi z ^ (p - 1) ∂counterexamplePosMeasure) /
        (∫ z, counterexamplePsi z ^ p ∂counterexamplePosMeasure) :=
  rfl

/-- The negative-part moment ratio `g(q) = (∫ ψ₋^(q + 1)) / (∫ ψ₋^q)` on `{ψ < 0}`. -/
@[expose] def counterexampleG (q : ℝ) : ℝ :=
  (∫ z, (-counterexamplePsi z) ^ (q + 1) ∂counterexampleNegMeasure) /
    (∫ z, (-counterexamplePsi z) ^ q ∂counterexampleNegMeasure)

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexampleG`. -/
theorem counterexampleG_def (q : ℝ) :
    counterexampleG q =
      (∫ z, (-counterexamplePsi z) ^ (q + 1) ∂counterexampleNegMeasure) /
        (∫ z, (-counterexamplePsi z) ^ q ∂counterexampleNegMeasure) :=
  rfl

/-- `counterexampleF` is decreasing on `[1, ∞)`. -/
theorem antitoneOn_counterexampleF : AntitoneOn counterexampleF (Set.Ici 1) := by
  change AntitoneOn (fun p : ℝ ↦
    (∫ z, counterexamplePsi z ^ (p - 1) ∂counterexamplePosMeasure) /
      (∫ z, counterexamplePsi z ^ p ∂counterexamplePosMeasure)) (Set.Ici 1)
  exact MeasureTheory.antitoneOn_div_integral_rpow zero_le_one
    continuous_counterexamplePsi.aestronglyMeasurable ae_pos_counterexamplePosMeasure
    (Eventually.of_forall counterexamplePsi_le_three)

/-- `counterexampleG` is increasing on `[0, ∞)`. -/
theorem monotoneOn_counterexampleG : MonotoneOn counterexampleG (Set.Ici 0) := by
  change MonotoneOn (fun q : ℝ ↦
    (∫ z, (-counterexamplePsi z) ^ (q + 1) ∂counterexampleNegMeasure) /
      (∫ z, (-counterexamplePsi z) ^ q ∂counterexampleNegMeasure)) (Set.Ici 0)
  exact MeasureTheory.monotoneOn_div_integral_rpow zero_le_one
    continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
    ae_le_neg_counterexampleNegMeasure

/-- Combined monotonicity: `counterexampleF` is decreasing on `[1, ∞)` while `counterexampleG`
is increasing on `[0, ∞)`. -/
theorem lem_mono :
    AntitoneOn counterexampleF (Set.Ici 1) ∧ MonotoneOn counterexampleG (Set.Ici 0) :=
  ⟨antitoneOn_counterexampleF, monotoneOn_counterexampleG⟩

/-- Nonnegativity `0 ≤ counterexampleG q` for all `q ≥ 0`. -/
theorem counterexampleG_nonneg : ∀ q ≥ 0, 0 ≤ counterexampleG q := fun q hq ↦ by
  rw [counterexampleG_def]
  have hnum := integral_rpow_pos_of_pos (μ := counterexampleNegMeasure) (by linarith : 0 ≤ q + 1)
    continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
    ae_le_neg_counterexampleNegMeasure
  have hden := integral_rpow_pos_of_pos (μ := counterexampleNegMeasure) hq
    continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
    ae_le_neg_counterexampleNegMeasure
  exact div_nonneg hnum.le hden.le

/-- Uniform upper bound `counterexampleG q ≤ 3 / 2` for all `q ≥ 0`. -/
theorem counterexampleG_le : ∀ q ≥ 0, counterexampleG q ≤ 3 / 2 := fun q hq ↦
  MeasureTheory.div_integral_rpow_le_const (q := q) hq
    continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
    ae_le_neg_counterexampleNegMeasure

/-- Uniform $L^\infty$ bound `|counterexampleG q| ≤ 3 / 2` for all `q ≥ 0`. -/
theorem abs_counterexampleG_le : ∀ q ≥ 0, |counterexampleG q| ≤ 3 / 2 := fun q hq ↦ by
  rw [abs_of_nonneg (counterexampleG_nonneg q hq)]
  exact counterexampleG_le q hq

/-- The $p$-moment ratio `∫ ψ₊^p / ∫ ψ₋^p` for `p : ℝ`. -/
@[expose] def counterexampleMomentRatio (p : ℝ) : ℝ :=
  (∫ z, counterexamplePsi z ^ p ∂counterexamplePosMeasure) /
    (∫ z, (-counterexamplePsi z) ^ p ∂counterexampleNegMeasure)

/-- Unfolding lemma for `Papers.arxiv_2208_14880.counterexampleMomentRatio`. -/
theorem counterexampleMomentRatio_def (p : ℝ) :
    counterexampleMomentRatio p =
      (∫ z, counterexamplePsi z ^ p ∂counterexamplePosMeasure) /
        (∫ z, (-counterexamplePsi z) ^ p ∂counterexampleNegMeasure) :=
  rfl

/-- At `p = 1`, `counterexampleMomentRatio 1 = 1` by the zero-mean property of
`counterexamplePsi`. -/
theorem counterexampleMomentRatio_one : counterexampleMomentRatio 1 = 1 := by
  rw [counterexampleMomentRatio_def]
  simp_rw [Real.rpow_one]
  have hmean : ∫ z, counterexamplePsi z ∂volume = 0 := by
    rw [← riemannianVolume_flatMetric_eq_volume]
    exact integral_eq_zero_of_isLaplaceEigenfunction isLaplaceEigenfunction_counterexamplePsi
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 Real.pi_ne_zero))
  have hint : Integrable counterexamplePsi volume :=
    continuous_counterexamplePsi.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq_ind := integral_indicator_pos_eq_indicator_neg hint hmean
  have hs_pos : MeasurableSet {z | 0 < counterexamplePsi z} :=
    (isOpen_lt continuous_const continuous_counterexamplePsi).measurableSet
  have hs_neg : MeasurableSet {z | counterexamplePsi z < 0} :=
    (isOpen_lt continuous_counterexamplePsi continuous_const).measurableSet
  have hpos_eq : ∫ z, counterexamplePsi z ∂counterexamplePosMeasure =
      ∫ z, {w | 0 < counterexamplePsi w}.indicator counterexamplePsi z ∂volume := by
    rw [counterexamplePosMeasure_def, ← integral_indicator hs_pos]
  have hneg_eq : ∫ z, (-counterexamplePsi z) ∂counterexampleNegMeasure =
      ∫ z, {w | counterexamplePsi w < 0}.indicator (-counterexamplePsi) z ∂volume := by
    rw [counterexampleNegMeasure_def, ← integral_indicator hs_neg]
    rfl
  have hneg_pos : 0 < ∫ z, (-counterexamplePsi z) ∂counterexampleNegMeasure := by
    have h := integral_rpow_pos_of_pos (μ := counterexampleNegMeasure) zero_le_one
      continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
      ae_le_neg_counterexampleNegMeasure
    simpa [Real.rpow_one] using h
  rw [hpos_eq, hneg_eq] at *
  rw [heq_ind, div_self hneg_pos.ne']

/-- Exact logarithmic derivative identity for `counterexampleMomentRatio` at `p > 0`. -/
theorem hasDerivAt_counterexampleMomentRatio {p : ℝ} (hp : 0 < p) :
    HasDerivAt counterexampleMomentRatio
      (counterexampleMomentRatio p *
        ((∫ z, counterexamplePsi z ^ p * Real.log (counterexamplePsi z)
            ∂counterexamplePosMeasure) /
          (∫ z, counterexamplePsi z ^ p ∂counterexamplePosMeasure) -
        (∫ z, (-counterexamplePsi z) ^ p * Real.log (-counterexamplePsi z)
            ∂counterexampleNegMeasure) /
          (∫ z, (-counterexamplePsi z) ^ p ∂counterexampleNegMeasure))) p :=
  hasDerivAt_div_integral_rpow hp continuous_counterexamplePsi.aestronglyMeasurable
    ae_pos_counterexamplePosMeasure (Eventually.of_forall counterexamplePsi_le_three)
    continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
    ae_le_neg_counterexampleNegMeasure

/-- Lower bound on the derivative of `counterexampleMomentRatio` for `p ≥ 1` in terms of
`counterexampleF` and `counterexampleG`. -/
theorem deriv_counterexampleMomentRatio_ge {p : ℝ} (hp : 1 ≤ p) :
    counterexampleMomentRatio p * (2 - counterexampleF p - counterexampleG p) ≤
      deriv counterexampleMomentRatio p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [(hasDerivAt_counterexampleMomentRatio hp0).deriv]
  have hratio_nonneg : 0 ≤ counterexampleMomentRatio p :=
    div_nonneg
      (integral_rpow_pos_of_pos hp0.le continuous_counterexamplePsi.aestronglyMeasurable
        ae_pos_counterexamplePosMeasure (Eventually.of_forall counterexamplePsi_le_three)).le
      (integral_rpow_pos_of_pos hp0.le continuous_counterexamplePsi.neg.aestronglyMeasurable
        ae_pos_neg_counterexampleNegMeasure ae_le_neg_counterexampleNegMeasure).le
  have hlog := two_sub_div_le_div_log_sub hp continuous_counterexamplePsi.aestronglyMeasurable
    ae_pos_counterexamplePosMeasure (Eventually.of_forall counterexamplePsi_le_three)
    continuous_counterexamplePsi.neg.aestronglyMeasurable ae_pos_neg_counterexampleNegMeasure
    ae_le_neg_counterexampleNegMeasure
  exact mul_le_mul_of_nonneg_left hlog hratio_nonneg

/-- If `f(p) + g(p) < 2` for all `p ≥ 1`, then the logarithmic derivative of
`counterexampleMomentRatio` is strictly positive on `(1, ∞)`, yielding
`1 < counterexampleMomentRatio p` for every `p > 1`. -/
theorem counterexampleMomentRatio_gt_one_of_add_lt_two
    (h : ∀ p ≥ 1, counterexampleF p + counterexampleG p < 2) :
    ∀ p > 1, 1 < counterexampleMomentRatio p := by
  have hcont : ContinuousOn counterexampleMomentRatio (Set.Ici 1) := fun t ht ↦
    (hasDerivAt_counterexampleMomentRatio
      (lt_of_lt_of_le zero_lt_one ht)).continuousAt.continuousWithinAt
  have hderiv_pos : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 < deriv counterexampleMomentRatio t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have hratio_pos : 0 < counterexampleMomentRatio t :=
      div_pos
        (integral_rpow_pos_of_pos ht0.le continuous_counterexamplePsi.aestronglyMeasurable
          ae_pos_counterexamplePosMeasure (Eventually.of_forall counterexamplePsi_le_three))
        (integral_rpow_pos_of_pos ht0.le continuous_counterexamplePsi.neg.aestronglyMeasurable
          ae_pos_neg_counterexampleNegMeasure ae_le_neg_counterexampleNegMeasure)
    have hfg : 0 < 2 - counterexampleF t - counterexampleG t := by linarith [h t ht.le]
    exact lt_of_lt_of_le (mul_pos hratio_pos hfg) (deriv_counterexampleMomentRatio_ge ht.le)
  have hstrict : StrictMonoOn counterexampleMomentRatio (Set.Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1) hcont hderiv_pos
  intro p hp
  rw [← counterexampleMomentRatio_one]
  exact hstrict (Set.mem_Ici.2 le_rfl) hp.le hp

end Moments

end Papers.arxiv_2208_14880
