module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polona Durcik and Mario Stipčić,
   "Quantitative bounds for products of simplices in subsets of the unit cube",
   arXiv:2206.10004 (2022-06-20), https://arxiv.org/abs/2206.10004. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10004.CountingForms
public import Papers.arxiv_2206_10004.Defs
public import Papers.arxiv_2206_10004.SimplexMeasure
public import Papers.arxiv_2206_10004.SphericalBounds

import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Kernel.MeasurableIntegral
import Papers.arxiv_2206_10004.HeatTelescoping
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional Laplacian Kernel and Plancherel Frequency-Space Bounds

This module defines the unit-cube indicator `indUnitCube`, pointwise bounds for rescaled
Gaussian and Laplacian kernels, the conditional circle-averaged Laplacian kernel
`condLaplacianKernel`, and its convolution `convCondLaplacian`, culminating in the `L²` Plancherel
frequency-decay bound `integral_conv_condLaplacianKernel_sq_le`.

## Main declarations

- `indUnitCube`: indicator function of the unit cube `[0, 1]^D` in `ℝ^D` with measurability and
  integrability API.
- `laplacianBoundConst`: explicit uniform `L^∞` bound for rescaled Gaussian Laplacians.
- `condLaplacianKernel`: conditional circle average of the rescaled Gaussian Laplacian.
- `convCondLaplacian`: convolution of a function `F` with `condLaplacianKernel`.
- `integral_conv_condLaplacianKernel_sq_le`: uniform `O(t)` bound on the prefix-averaged `L²`
  norm of `convCondLaplacian`.

## Source correspondence

Formalizes the kernel estimates and Plancherel–Fourier decay step in Section 5 (`\eqref{estFour}`,
`\eqref{rotinv}`, `main.tex:570-609`) of `main.tex` (Polona Durcik
and Mario Stipčić, *Quantitative bounds for products of simplices in subsets of the unit cube*,
arXiv:2206.10004v1), proved under standard Lean axioms.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2206_10004

open MeasureTheory Real Set Filter
open scoped Topology BigOperators ENNReal FourierTransform Convolution InnerProductSpace
  RealInnerProductSpace

/-! ### Plancherel, Conditional Laplacian Kernel, and Frequency-Space Decay -/

section FourierKernelBounds

private abbrev Vec (D : ℕ) := EuclideanSpace ℝ (Fin D)

/-- Indicator function of the unit cube `[0, 1]^D` in `EuclideanSpace ℝ (Fin D)`. -/
def indUnitCube (D : ℕ) : EuclideanSpace ℝ (Fin D) → ℝ :=
  (EuclideanSpace.unitCube D).indicator (fun _ ↦ 1)

/-- Definitional unfolding of `indUnitCube`. -/
lemma indUnitCube_def (D : ℕ) :
    indUnitCube D = (EuclideanSpace.unitCube D).indicator (fun _ ↦ 1) := (rfl)

/-- Pointwise evaluation formula for `indUnitCube`. -/
@[simp, grind =]
lemma indUnitCube_apply (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    indUnitCube D z = (EuclideanSpace.unitCube D).indicator (fun _ ↦ 1) z := (rfl)

/-- Measurability of `indUnitCube D`. -/
lemma measurable_indUnitCube (D : ℕ) : Measurable (indUnitCube D) :=
  measurable_const.indicator (EuclideanSpace.measurableSet_unitCube D)

/-- Nonnegativity of `indUnitCube D`. -/
lemma indUnitCube_nonneg (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) : 0 ≤ indUnitCube D z :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z

/-- Upper bound `indUnitCube D z ≤ 1`. -/
lemma indUnitCube_le_one (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) : indUnitCube D z ≤ 1 :=
  Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)

/-- Idempotence `(indUnitCube D z) ^ 2 = indUnitCube D z`. -/
lemma indUnitCube_sq (D : ℕ) (z : EuclideanSpace ℝ (Fin D)) :
    (indUnitCube D z) ^ 2 = indUnitCube D z := by
  by_cases h : z ∈ EuclideanSpace.unitCube D <;> simp [indUnitCube, h]

/-- Multiplication by `indUnitCube D` preserves any nonnegative function dominated by it. -/
lemma indUnitCube_mul_eq_self {D : ℕ} {F : EuclideanSpace ℝ (Fin D) → ℝ}
    (hF_nn : ∀ z, 0 ≤ F z) (hF_le : ∀ z, F z ≤ indUnitCube D z)
    (z : EuclideanSpace ℝ (Fin D)) :
    indUnitCube D z * F z = F z := by
  by_cases h : z ∈ EuclideanSpace.unitCube D
  · simp [indUnitCube, h]
  · have h0 : F z = 0 := le_antisymm ((hF_le z).trans (by simp [indUnitCube, h])) (hF_nn z)
    simp [h0]

/-- Integrability of `indUnitCube D` with respect to Lebesgue measure. -/
lemma integrable_indUnitCube (D : ℕ) : Integrable (indUnitCube D) volume :=
  (integrableOn_const (C := (1 : ℝ))
    (by rw [EuclideanSpace.volume_unitCube]; exact ENNReal.one_ne_top)).integrable_indicator
    (EuclideanSpace.measurableSet_unitCube D)

/-- The Lebesgue integral of `indUnitCube D` equals `1`. -/
lemma integral_indUnitCube (D : ℕ) : ∫ z, indUnitCube D z = 1 := by
  rw [indUnitCube, integral_indicator (EuclideanSpace.measurableSet_unitCube D),
    setIntegral_const, smul_eq_mul, mul_one, measureReal_def, EuclideanSpace.volume_unitCube,
    ENNReal.toReal_one]

/-- A measurable nonnegative function bounded by `indUnitCube D` is integrable. -/
lemma integrable_of_le_indUnitCube {D : ℕ} {F : EuclideanSpace ℝ (Fin D) → ℝ}
    (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube D z) : Integrable F volume :=
  (integrable_indUnitCube D).mono' hFm.aestronglyMeasurable
    (Eventually.of_forall fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nn z)]; exact hF_le z)

private lemma integral_norm_sq_eq_eLpNorm_sq {d : ℕ} {f : Vec d → ℂ} (hf : MemLp f 2 volume) :
    ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) = (eLpNorm f 2 volume) ^ (2 : ℝ) := by
  have hint := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ sq_nonneg _),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [ENNReal.rpow_inv_rpow two_ne_zero]
  refine lintegral_congr fun x ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2]
  norm_cast

private lemma integral_norm_sq_fourier_eq {d : ℕ} {f : Vec d → ℂ} (hf₁ : Integrable f volume)
    (hf₂ : MemLp f 2 volume) : ∫ ξ, ‖𝓕 f ξ‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have heq : ENNReal.ofReal (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) := by
    rw [integral_norm_sq_eq_eLpNorm_sq (hf₁.memLp_fourier_two hf₂),
      integral_norm_sq_eq_eLpNorm_sq hf₂, hf₁.eLpNorm_fourier_two_eq hf₂]
  have h1 := congrArg ENNReal.toReal heq
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at h1

private lemma pow_three_mul_exp_neg_two_pi_sq_le_one {u : ℝ} (hu : 0 ≤ u) :
    u ^ 3 * Real.exp (-2 * Real.pi * u ^ 2) ≤ 1 := by
  by_cases hu1 : u ≤ 1
  · have hp : u ^ 3 ≤ 1 := pow_le_one₀ hu hu1
    have he : Real.exp (-2 * Real.pi * u ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, sq_nonneg u])
    nlinarith [Real.exp_pos (-2 * Real.pi * u ^ 2)]
  · push Not at hu1
    have hu34 : u ^ 3 ≤ u ^ 4 :=
      (mul_one _).symm.trans_le
        ((mul_le_mul_of_nonneg_left hu1.le (pow_nonneg hu 3)).trans_eq (by ring))
    have hpu2 : u ^ 2 ≤ Real.pi * u ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg u) (by linarith [Real.two_le_pi])
    have hu3 : u ^ 3 ≤ (1 + Real.pi * u ^ 2) ^ 2 := by nlinarith [sq_nonneg u]
    have hexp1 : 1 + Real.pi * u ^ 2 ≤ Real.exp (Real.pi * u ^ 2) := by
      linarith [Real.add_one_le_exp (Real.pi * u ^ 2)]
    have hexp2 : (1 + Real.pi * u ^ 2) ^ 2 ≤ Real.exp (2 * Real.pi * u ^ 2) :=
      (pow_le_pow_left₀ (by positivity) hexp1 2).trans_eq
        (by rw [sq, ← Real.exp_add]; congr 1; ring)
    exact (mul_le_mul_of_nonneg_right (hu3.trans hexp2) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add]; simp)

/-- Continuity of the rescaled Gaussian Laplacian kernel. -/
lemma continuous_rescaledLaplacian (D : ℕ) (s : ℝ) :
    Continuous (rescaledKernel D s (unitGaussianLaplacian D)) := by
  rw [rescaledKernel_def]
  exact continuous_const.mul ((continuous_unitGaussianLaplacian D).comp (continuous_const_smul _))

/-- Continuity of the rescaled unit Gaussian kernel. -/
lemma continuous_rescaledGaussian (D : ℕ) (s : ℝ) :
    Continuous (rescaledKernel D s (unitGaussian D)) := by
  rw [rescaledKernel_def]
  exact continuous_const.mul ((continuous_unitGaussian D).comp (continuous_const_smul _))

/-- Pointwise upper bound for a product of rescaled unit Gaussians. -/
lemma prod_rescaledGaussian_le (D : ℕ) {ι : Type*} (S : Finset ι) {s : ℝ} (hs : 0 < s)
    (z : ι → EuclideanSpace ℝ (Fin D)) :
    ∏ r ∈ S, rescaledKernel D s (unitGaussian D) (z r) ≤ (s ^ (-(D : ℝ))) ^ S.card := by
  calc ∏ r ∈ S, rescaledKernel D s (unitGaussian D) (z r)
      ≤ ∏ _ ∈ S, s ^ (-(D : ℝ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ rescaledKernel_nonneg hs.le unitGaussian_nonneg _)
          fun _ _ ↦ mul_le_of_le_one_right (Real.rpow_nonneg hs.le _) (unitGaussian_le_one _)
    _ = (s ^ (-(D : ℝ))) ^ S.card := Finset.prod_const _

/-- Uniform `L^∞` upper bound constant for `rescaledKernel D s (unitGaussianLaplacian D)`. -/
def laplacianBoundConst (D : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi * (D : ℝ) + 8 * Real.pi) * (Real.sqrt 2) ^ (D : ℝ) *
    (Real.sqrt 2 * s) ^ (-(D : ℝ))

/-- Definitional unfolding of `laplacianBoundConst`. -/
lemma laplacianBoundConst_def (D : ℕ) (s : ℝ) :
    laplacianBoundConst D s =
      (2 * Real.pi * (D : ℝ) + 8 * Real.pi) * (Real.sqrt 2) ^ (D : ℝ) *
        (Real.sqrt 2 * s) ^ (-(D : ℝ)) := (rfl)

/-- Nonnegativity of `laplacianBoundConst D s` for `s > 0`. -/
lemma laplacianBoundConst_nonneg (D : ℕ) {s : ℝ} (hs : 0 < s) :
    0 ≤ laplacianBoundConst D s := by
  unfold laplacianBoundConst
  have hrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (zero_lt_two : (0 : ℝ) < 2)
  positivity

/-- Uniform pointwise bound on `|rescaledKernel D s (unitGaussianLaplacian D) z|`. -/
lemma abs_rescaledKernel_unitGaussianLaplacian_le_const (D : ℕ) {s : ℝ} (hs : 0 < s)
    (z : EuclideanSpace ℝ (Fin D)) :
    |rescaledKernel D s (unitGaussianLaplacian D) z| ≤ laplacianBoundConst D s := by
  have hbd := abs_rescaledKernel_unitGaussianLaplacian_le_of_Icc hs le_rfl le_rfl z
  rw [show Real.sqrt 2 * s / s = Real.sqrt 2 by field_simp [hs.ne']] at hbd
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (zero_lt_two : (0 : ℝ) < 2)
  have hrt : 0 < Real.sqrt 2 * s := mul_pos hrt2 hs
  refine hbd.trans ?_
  rw [rescaledKernel_apply]; unfold laplacianBoundConst
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Real.rpow_nonneg hrt.le _) (unitGaussian_le_one _)) (by positivity)

/-- Conditional circle-averaged rescaled Gaussian Laplacian kernel. -/
def condLaplacianKernel {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    (lam s : ℝ) (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1)))
    (w : EuclideanSpace ℝ (Fin (m + 1 + 1))) : ℝ :=
  ∫ p_last, rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (w - p_last)
    ∂condSphereMeasure v lam (Fin.last m) p_pref

/-- Definitional unfolding of `condLaplacianKernel`. -/
lemma condLaplacianKernel_def {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    (lam s : ℝ) (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1)))
    (w : EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    condLaplacianKernel v lam s p_pref w =
      ∫ p_last, rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (w - p_last)
        ∂condSphereMeasure v lam (Fin.last m) p_pref := (rfl)

private def condCircleKernel {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ) :
    ProbabilityTheory.Kernel ((Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1))
      (Vec (m + 1 + 1)) where
  toFun q := condSphereMeasure v lam (Fin.last m) q.1
  measurable' := (measurable_condSphereMeasure v lam (Fin.last m)).comp measurable_fst

private instance instIsMarkovKernelCondCircleKernel {m : ℕ}
    (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ) :
    ProbabilityTheory.IsMarkovKernel (condCircleKernel v lam) :=
  ⟨fun q ↦ isProbabilityMeasure_condSphereMeasure v lam (Fin.last m) q.1⟩

/-- Joint measurability of `condLaplacianKernel` in `(p_pref, w)`. -/
lemma condLaplacianKernel_measurable {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (lam s : ℝ) :
    Measurable fun q : (Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1))) ×
        EuclideanSpace ℝ (Fin (m + 1 + 1)) ↦
      condLaplacianKernel v lam s q.1 q.2 := by
  have hF : Measurable fun r :
      ((Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
      rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (r.1.2 - r.2) :=
    (continuous_rescaledLaplacian (m + 1 + 1) s).measurable.comp
      ((measurable_snd.comp measurable_fst).sub measurable_snd)
  exact (hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := condCircleKernel v lam)).measurable

private lemma measurable_fourier_condCircle {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ) :
    Measurable fun q : (Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
      ∫ p_last, Complex.exp (-2 * Real.pi * Complex.I * ⟪q.2, p_last⟫_ℝ)
        ∂condSphereMeasure v lam (Fin.last m) q.1 := by
  have hF : Measurable fun r :
      ((Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
      Complex.exp (-2 * Real.pi * Complex.I * (⟪r.1.2, r.2⟫_ℝ : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_inner.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd))))).measurable
  exact (hF.stronglyMeasurable.integral_kernel_prod_right'
    (κ := condCircleKernel v lam)).measurable

/-- Uniform `L^∞` bound on `|condLaplacianKernel v lam s p_pref w|`. -/
lemma abs_condLaplacianKernel_le {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ) {s : ℝ} (hs : 0 < s)
    (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1)))
    (w : EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    |condLaplacianKernel v lam s p_pref w| ≤ laplacianBoundConst (m + 1 + 1) s := by
  have hbd := norm_integral_le_of_norm_le_const (μ := condSphereMeasure v lam (Fin.last m) p_pref)
    (f := fun p_last ↦
      rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (w - p_last))
    (C := laplacianBoundConst (m + 1 + 1) s)
    (Eventually.of_forall fun _ ↦ by
      rw [Real.norm_eq_abs]; exact abs_rescaledKernel_unitGaussianLaplacian_le_const _ hs _)
  simpa only [condLaplacianKernel, Real.norm_eq_abs, measureReal_def, measure_univ,
    ENNReal.toReal_one, mul_one] using hbd

private lemma integrable_laplacian_sub_prod {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam s : ℝ)
    (p_pref : Fin m → Vec (m + 1 + 1)) :
    Integrable (fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦
      rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (q.1 - q.2))
      (volume.prod (condSphereMeasure v lam (Fin.last m) p_pref)) := by
  have hL_int := integrable_rescaledKernel s (integrable_unitGaussianLaplacian (m + 1 + 1))
  have hm : Measurable fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦
      rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) (q.1 - q.2) :=
    (continuous_rescaledLaplacian (m + 1 + 1) s).measurable.comp (measurable_fst.sub measurable_snd)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod_symm _ hm.eNorm.aemeasurable]
  simp_rw [lintegral_sub_right_eq_self (μ := volume)
    (fun w : Vec (m + 1 + 1) ↦
      ‖rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1)) w‖ₑ)]
  simpa only [lintegral_const, measure_univ, mul_one] using hL_int.hasFiniteIntegral.lt_top

/-- Integrability of `condLaplacianKernel v lam s p_pref` on `ℝ^{m+2}`. -/
lemma integrable_condLaplacianKernel {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (lam s : ℝ)
    (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    Integrable (condLaplacianKernel v lam s p_pref) volume :=
  (integrable_laplacian_sub_prod v lam s p_pref).integral_prod_left

private lemma fourierChar_smul_eq_cexp_mul (t : ℝ) (z : ℂ) :
    𝐞 t • z = Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) * z := by
  rw [Circle.smul_def, Real.fourierChar_apply]; congr 2; push_cast; ring

private lemma fourier_condLaplacianKernel_eq {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) (p_pref : Fin m → Vec (m + 1 + 1)) (ξ : Vec (m + 1 + 1)) :
    𝓕 (fun w ↦ (condLaplacianKernel v lam s p_pref w : ℂ)) ξ =
      (∫ p_last, Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, p_last⟫_ℝ)
        ∂condSphereMeasure v lam (Fin.last m) p_pref) *
        𝓕 (fun u ↦ (rescaledKernel (m + 1 + 1) s
          (unitGaussianLaplacian (m + 1 + 1)) u : ℂ)) ξ := by
  let L : Vec (m + 1 + 1) → ℝ :=
    rescaledKernel (m + 1 + 1) s (unitGaussianLaplacian (m + 1 + 1))
  let μ := condSphereMeasure v lam (Fin.last m) p_pref
  have hL_cont : Continuous L := continuous_rescaledLaplacian (m + 1 + 1) s
  have hjoint : Integrable (fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦
      Complex.exp (2 * Real.pi * Complex.I * ((-⟪q.1, ξ⟫_ℝ : ℝ) : ℂ)) * (L (q.1 - q.2) : ℂ))
      (volume.prod μ) := by
    have hm : Measurable fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦
        Complex.exp (2 * Real.pi * Complex.I * ((-⟪q.1, ξ⟫_ℝ : ℝ) : ℂ)) *
          (L (q.1 - q.2) : ℂ) :=
      ((by fun_prop : Continuous fun q : Vec (m + 1 + 1) × Vec (m + 1 + 1) ↦
        Complex.exp (2 * Real.pi * Complex.I * ((-⟪q.1, ξ⟫_ℝ : ℝ) : ℂ))).mul
        (Complex.continuous_ofReal.comp
          (hL_cont.comp (continuous_fst.sub continuous_snd)))).measurable
    refine (integrable_laplacian_sub_prod v lam s p_pref).norm.mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * ((-⟪q.1, ξ⟫_ℝ : ℝ) : ℂ) =
        ((-2 * Real.pi * ⟪q.1, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  rw [Real.fourier_eq]
  have hpull : ∀ w : Vec (m + 1 + 1),
      𝐞 (-⟪w, ξ⟫_ℝ) • (condLaplacianKernel v lam s p_pref w : ℂ) =
        ∫ p_last, Complex.exp (2 * Real.pi * Complex.I * ((-⟪w, ξ⟫_ℝ : ℝ) : ℂ)) *
          (L (w - p_last) : ℂ) ∂μ := fun w ↦ by
    have hint_w : Integrable (fun p_last ↦ L (w - p_last)) μ :=
      (integrable_const (laplacianBoundConst (m + 1 + 1) s)).mono'
        (hL_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact abs_rescaledKernel_unitGaussianLaplacian_le_const _ hs _)
    rw [fourierChar_smul_eq_cexp_mul,
      show (condLaplacianKernel v lam s p_pref w : ℂ) =
        ∫ p_last, (L (w - p_last) : ℂ) ∂μ from
        (Complex.ofRealCLM.integral_comp_comm hint_w).symm, ← integral_const_mul]
  simp_rw [hpull]
  rw [integral_integral_swap hjoint]
  have hshift : ∀ p_last : Vec (m + 1 + 1),
      (∫ w, Complex.exp (2 * Real.pi * Complex.I * ((-⟪w, ξ⟫_ℝ : ℝ) : ℂ)) *
          (L (w - p_last) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, p_last⟫_ℝ) *
          𝓕 (fun u ↦ (L u : ℂ)) ξ := fun p_last ↦ by
    rw [← integral_add_right_eq_self
      (fun w ↦ Complex.exp (2 * Real.pi * Complex.I * ((-⟪w, ξ⟫_ℝ : ℝ) : ℂ)) *
        (L (w - p_last) : ℂ)) p_last]
    have hcongr : ∀ u : Vec (m + 1 + 1),
        Complex.exp (2 * Real.pi * Complex.I * ((-⟪u + p_last, ξ⟫_ℝ : ℝ) : ℂ)) *
            (L (u + p_last - p_last) : ℂ) =
          Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, p_last⟫_ℝ) *
            (𝐞 (-⟪u, ξ⟫_ℝ) • (L u : ℂ)) := fun u ↦ by
      rw [add_sub_cancel_right, fourierChar_smul_eq_cexp_mul, ← mul_assoc, ← Complex.exp_add]
      congr 2; rw [inner_add_left, real_inner_comm p_last ξ]; push_cast; ring
    simp_rw [hcongr]
    rw [integral_const_mul, ← Real.fourier_eq]
  rw [integral_congr_ae (Eventually.of_forall hshift)]
  exact integral_mul_const _ _

/-- Convolution of `F` with the conditional circle-averaged Laplacian kernel
`condLaplacianKernel v lam s p_pref`. -/
def convCondLaplacian {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (lam s : ℝ)
    (F : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ)
    (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1)))
    (x₀ : EuclideanSpace ℝ (Fin (m + 1 + 1))) : ℝ :=
  ∫ z, F z * condLaplacianKernel v lam s p_pref (z - x₀)

/-- Definitional unfolding of `convCondLaplacian`. -/
lemma convCondLaplacian_def {m : ℕ} (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)))
    (lam s : ℝ) (F : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ)
    (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1)))
    (x₀ : EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    convCondLaplacian v lam s F p_pref x₀ =
      ∫ z, F z * condLaplacianKernel v lam s p_pref (z - x₀) := (rfl)

/-- Joint measurability of `convCondLaplacian v lam s F` in `(p_pref, x₀)`. -/
lemma measurable_convCondLaplacian {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (lam s : ℝ)
    {F : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hFm : Measurable F) :
    Measurable fun q : (Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1))) ×
        EuclideanSpace ℝ (Fin (m + 1 + 1)) ↦
      convCondLaplacian v lam s F q.1 q.2 := by
  have hm_in : Measurable fun r :
      ((Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
      F r.2 * condLaplacianKernel v lam s r.1.1 (r.2 - r.1.2) :=
    (hFm.comp measurable_snd).mul ((condLaplacianKernel_measurable v lam s).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.sub (measurable_snd.comp measurable_fst))))
  exact hm_in.stronglyMeasurable.integral_prod_right'.measurable

/-- Uniform `L^∞` bound on `|convCondLaplacian v lam s F p_pref x₀|`. -/
lemma abs_convCondLaplacian_le {m : ℕ}
    (v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))) (lam : ℝ) {s : ℝ} (hs : 0 < s)
    {F : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ} (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z)
    (p_pref : Fin m → EuclideanSpace ℝ (Fin (m + 1 + 1)))
    (x₀ : EuclideanSpace ℝ (Fin (m + 1 + 1))) :
    |convCondLaplacian v lam s F p_pref x₀| ≤ laplacianBoundConst (m + 1 + 1) s := by
  calc |convCondLaplacian v lam s F p_pref x₀|
      ≤ ∫ z, |F z * condLaplacianKernel v lam s p_pref (z - x₀)| := abs_integral_le_integral_abs
    _ ≤ ∫ z, laplacianBoundConst (m + 1 + 1) s * indUnitCube (m + 1 + 1) z := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((integrable_indUnitCube _).const_mul _) (Eventually.of_forall fun z ↦ ?_)
        dsimp only; rw [abs_mul, abs_of_nonneg (hF_nn z), mul_comm]
        exact mul_le_mul (abs_condLaplacianKernel_le v lam hs p_pref _) (hF_le z)
          (hF_nn z) (laplacianBoundConst_nonneg _ hs)
    _ = laplacianBoundConst (m + 1 + 1) s := by
        rw [integral_const_mul, integral_indUnitCube, mul_one]

private lemma convCondLaplacian_eq_convolution {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) (p_pref : Fin m → Vec (m + 1 + 1))
    (x₀ : Vec (m + 1 + 1)) :
    (((fun z ↦ (F (-z) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun w ↦ (condLaplacianKernel v lam s p_pref w : ℂ))) (-x₀)) =
      (convCondLaplacian v lam s F p_pref x₀ : ℂ) := by
  have hint : Integrable (fun z ↦ F z * condLaplacianKernel v lam s p_pref (z - x₀)) volume := by
    refine ((integrable_indUnitCube _).const_mul (laplacianBoundConst (m + 1 + 1) s)).mono'
      (hFm.mul ((condLaplacianKernel_measurable v lam s).comp
        (measurable_const.prodMk (measurable_id.sub measurable_const)))).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hF_nn z), mul_comm]
    exact mul_le_mul (abs_condLaplacianKernel_le v lam hs p_pref _) (hF_le z)
      (hF_nn z) (laplacianBoundConst_nonneg _ hs)
  change (∫ u : Vec (m + 1 + 1),
    (F (-u) : ℂ) * (condLaplacianKernel v lam s p_pref (-x₀ - u) : ℂ)) = _
  rw [← integral_neg_eq_self
    (fun u : Vec (m + 1 + 1) ↦
      (F (-u) : ℂ) * (condLaplacianKernel v lam s p_pref (-x₀ - u) : ℂ))]
  dsimp only [convCondLaplacian]
  rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [Complex.ofRealCLM_apply]
  rw [neg_neg, sub_neg_eq_add, show -x₀ + z = z - x₀ by abel, Complex.ofReal_mul]

private lemma integrable_convCondLaplacian_sq {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) (p_pref : Fin m → Vec (m + 1 + 1)) :
    Integrable (fun x₀ ↦ (convCondLaplacian v lam s F p_pref x₀) ^ 2) volume := by
  let Hc : Vec (m + 1 + 1) → ℂ := (fun z ↦ (F (-z) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
    (fun w ↦ (condLaplacianKernel v lam s p_pref w : ℂ))
  have hHc_int : Integrable Hc volume :=
    ((integrable_of_le_indUnitCube hFm hF_nn hF_le).comp_neg).ofReal.integrable_convolution
      (ContinuousLinearMap.mul ℂ ℂ) (integrable_condLaplacianKernel v lam s p_pref).ofReal
  have hm : Measurable fun x₀ : Vec (m + 1 + 1) ↦ (convCondLaplacian v lam s F p_pref x₀) ^ 2 :=
    ((measurable_convCondLaplacian v lam s hFm).comp
      (measurable_const.prodMk measurable_id)).pow_const 2
  refine ((hHc_int.comp_neg).norm.const_mul (laplacianBoundConst (m + 1 + 1) s)).mono'
    hm.aestronglyMeasurable (Eventually.of_forall fun x₀ ↦ ?_)
  have hnorm : ‖Hc (-x₀)‖ = |convCondLaplacian v lam s F p_pref x₀| := by
    rw [show Hc (-x₀) = (convCondLaplacian v lam s F p_pref x₀ : ℂ) from
      convCondLaplacian_eq_convolution v lam hs hFm hF_nn hF_le p_pref x₀,
      Complex.norm_real, Real.norm_eq_abs]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    ← sq_abs (convCondLaplacian v lam s F p_pref x₀), sq, ← hnorm]
  exact mul_le_mul_of_nonneg_right
    (hnorm.trans_le (abs_convCondLaplacian_le v lam hs hF_nn hF_le p_pref x₀)) (norm_nonneg _)

private lemma plancherel_convCondLaplacian_sq {m : ℕ} (v : Fin (m + 1) → Vec (m + 1)) (lam : ℝ)
    {s : ℝ} (hs : 0 < s) {F : Vec (m + 1 + 1) → ℝ} (hFm : Measurable F) (hF_nn : ∀ z, 0 ≤ F z)
    (hF_le : ∀ z, F z ≤ indUnitCube (m + 1 + 1) z) (p_pref : Fin m → Vec (m + 1 + 1)) :
    ENNReal.ofReal (∫ x₀, (convCondLaplacian v lam s F p_pref x₀) ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal
        (‖𝓕 (fun z ↦ (F (-z) : ℂ)) ξ‖ ^ 2 *
          ‖∫ p_last, Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, p_last⟫_ℝ)
            ∂condSphereMeasure v lam (Fin.last m) p_pref‖ ^ 2 *
          (16 * Real.pi ^ 4 * ‖s • ξ‖ ^ 4 *
            (unitGaussian (m + 1 + 1) (s • ξ)) ^ 2)) ∂volume := by
  let Fc_neg : Vec (m + 1 + 1) → ℂ := fun z ↦ (F (-z) : ℂ)
  let Kc : Vec (m + 1 + 1) → ℂ := fun w ↦ (condLaplacianKernel v lam s p_pref w : ℂ)
  have hFc_int : Integrable Fc_neg volume :=
    ((integrable_of_le_indUnitCube hFm hF_nn hF_le).comp_neg).ofReal
  have hKc_int : Integrable Kc volume := (integrable_condLaplacianKernel v lam s p_pref).ofReal
  let Hc : Vec (m + 1 + 1) → ℂ := Fc_neg ⋆[ContinuousLinearMap.mul ℂ ℂ] Kc
  have hHc_int : Integrable Hc volume :=
    hFc_int.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hKc_int
  have hHc_sq_eq : (fun x₀ : Vec (m + 1 + 1) ↦ ‖Hc (-x₀)‖ ^ 2) =
      fun x₀ ↦ (convCondLaplacian v lam s F p_pref x₀) ^ 2 := by
    ext x₀
    rw [show Hc (-x₀) = (convCondLaplacian v lam s F p_pref x₀ : ℂ) from
      convCondLaplacian_eq_convolution v lam hs hFm hF_nn hF_le p_pref x₀,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hHc_memLp2 : MemLp Hc 2 volume :=
    (memLp_two_iff_integrable_sq_norm hHc_int.aestronglyMeasurable).2
      ((integrable_convCondLaplacian_sq v lam hs hFm hF_nn hF_le p_pref).comp_neg.congr
        (Eventually.of_forall fun y ↦ by
          have hy := congrFun hHc_sq_eq (-y); simpa only [neg_neg] using hy.symm))
  rw [show ∫ x₀, (convCondLaplacian v lam s F p_pref x₀) ^ 2 = ∫ y, ‖Hc y‖ ^ 2 by
      rw [← integral_neg_eq_self (fun y ↦ ‖Hc y‖ ^ 2), hHc_sq_eq],
    ← integral_norm_sq_fourier_eq hHc_int hHc_memLp2]
  have hFourH_int := (memLp_two_iff_integrable_sq_norm
    (hHc_int.memLp_fourier_two hHc_memLp2).aestronglyMeasurable).1
    (hHc_int.memLp_fourier_two hHc_memLp2)
  rw [ofReal_integral_eq_lintegral_ofReal hFourH_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun ξ ↦ congrArg ENNReal.ofReal ?_
  rw [Real.fourier_mul_convolution_eq hFc_int hKc_int ξ,
    fourier_condLaplacianKernel_eq v lam hs p_pref ξ, fourier_rescaledKernel_real hs,
    fourier_unitGaussianLaplacian]
  have hfour_c : ‖(-4 : ℂ) * (Real.pi : ℂ) ^ 2 * (‖s • ξ‖ ^ 2 : ℂ) *
        (unitGaussian (m + 1 + 1) (s • ξ) : ℂ)‖ ^ 2 =
      16 * Real.pi ^ 4 * ‖s • ξ‖ ^ 4 * (unitGaussian (m + 1 + 1) (s • ξ)) ^ 2 := by
    have heq : (-4 : ℂ) * (Real.pi : ℂ) ^ 2 * (‖s • ξ‖ ^ 2 : ℂ) =
        ((-4 * Real.pi ^ 2 * ‖s • ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [norm_mul, mul_pow, heq, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; ring
  rw [norm_mul, mul_pow, norm_mul, mul_pow, hfour_c]; ring

/-- Uniform `O(t)` upper bound on the `simplexPrefixMeasure`-averaged `L²` norm of
`convCondLaplacian v lam (t * lam) F p_pref`. -/
theorem integral_conv_condLaplacianKernel_sq_le {m : ℕ}
    {v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1))} (hv : LinearIndependent ℝ v) :
    ∃ C > 0, ∀ {lam t : ℝ}, 0 < lam → 0 < t →
      ∀ {F : EuclideanSpace ℝ (Fin (m + 1 + 1)) → ℝ}, Measurable F → (∀ z, 0 ≤ F z) →
        (∀ z, F z ≤ indUnitCube (m + 1 + 1) z) →
        (∫⁻ p_pref,
            ENNReal.ofReal (∫ x₀, (convCondLaplacian v lam (t * lam) F p_pref x₀) ^ 2)
            ∂simplexPrefixMeasure v lam m (Nat.le_succ m)) ≤
          ENNReal.ofReal (C * t) := by
  obtain ⟨C₁, hC₁, hdecay⟩ := norm_fourier_condCircleMeasure_le_inv_sqrt (Nat.succ_pos m) hv
  obtain ⟨C₂, hC₂, hdist_int⟩ := lintegral_inv_dist_simplexPrefixMeasure_le (Nat.succ_pos m) hv
  refine ⟨16 * Real.pi ^ 4 * C₁ ^ 2 * C₂, by positivity,
    fun {lam t} hlam ht {F} hFm hF_nn hF_le ↦ ?_⟩
  let s : ℝ := t * lam
  have hs : 0 < s := mul_pos ht hlam
  let ν := simplexPrefixMeasure v lam m (Nat.le_succ m)
  have hF_sq_int : Integrable (fun z : Vec (m + 1 + 1) ↦ (F z) ^ 2) volume :=
    (integrable_indUnitCube _).mono' (hFm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
        exact (mul_le_of_le_one_right (hF_nn z) ((hF_le z).trans (indUnitCube_le_one _ z))).trans
          (hF_le z))
  let Fc_neg : Vec (m + 1 + 1) → ℂ := fun z ↦ (F (-z) : ℂ)
  have hFc_int : Integrable Fc_neg volume :=
    ((integrable_of_le_indUnitCube hFm hF_nn hF_le).comp_neg).ofReal
  have hFc_sq_eq : (fun z : Vec (m + 1 + 1) ↦ ‖Fc_neg z‖ ^ 2) = fun z ↦ (F (-z)) ^ 2 := by
    ext z; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hFc_memLp2 : MemLp Fc_neg 2 volume :=
    (memLp_two_iff_integrable_sq_norm hFc_int.aestronglyMeasurable).2
      (hFc_sq_eq ▸ hF_sq_int.comp_neg)
  have hFourF_int : Integrable (fun ξ : Vec (m + 1 + 1) ↦ ‖𝓕 Fc_neg ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (hFc_int.memLp_fourier_two hFc_memLp2).aestronglyMeasurable).1
      (hFc_int.memLp_fourier_two hFc_memLp2)
  have hFourF_le_one : ∫ ξ : Vec (m + 1 + 1), ‖𝓕 Fc_neg ξ‖ ^ 2 ≤ 1 := by
    rw [integral_norm_sq_fourier_eq hFc_int hFc_memLp2, hFc_sq_eq,
      integral_neg_eq_self (fun z ↦ (F z) ^ 2)]
    exact (integral_mono hF_sq_int (integrable_indUnitCube _) fun z ↦ by
      rw [sq]
      exact (mul_le_of_le_one_right (hF_nn z) ((hF_le z).trans (indUnitCube_le_one _ z))).trans
        (hF_le z)).trans_eq (integral_indUnitCube _)
  let σHat : (Fin m → Vec (m + 1 + 1)) → Vec (m + 1 + 1) → ℂ := fun p_pref ξ ↦
    ∫ p_last, Complex.exp (-2 * Real.pi * Complex.I * ⟪ξ, p_last⟫_ℝ)
      ∂condSphereMeasure v lam (Fin.last m) p_pref
  let wLap : Vec (m + 1 + 1) → ℝ := fun ξ ↦
    16 * Real.pi ^ 4 * ‖s • ξ‖ ^ 4 * (unitGaussian (m + 1 + 1) (s • ξ)) ^ 2
  have hm_freq : Measurable fun q : (Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
      ENNReal.ofReal (‖𝓕 Fc_neg q.2‖ ^ 2 * ‖σHat q.1 q.2‖ ^ 2 * wLap q.2) := by
    have hm1 : Measurable fun q : (Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
        ‖𝓕 Fc_neg q.2‖ ^ 2 :=
      (hFc_int.continuous_fourier.measurable.comp measurable_snd).norm.pow_const 2
    have hm2 : Measurable fun q : (Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦
        ‖σHat q.1 q.2‖ ^ 2 := (measurable_fourier_condCircle v lam).norm.pow_const 2
    have hm3 : Measurable fun q : (Fin m → Vec (m + 1 + 1)) × Vec (m + 1 + 1) ↦ wLap q.2 :=
      (((continuous_const.mul ((continuous_const_smul s).norm.pow 4)).mul
        (((continuous_unitGaussian _).comp (continuous_const_smul s)).pow 2)).comp
          continuous_snd).measurable
    exact ENNReal.measurable_ofReal.comp ((hm1.mul hm2).mul hm3)
  have hfreq_bd : ∀ ξ : Vec (m + 1 + 1),
      (∫⁻ p_pref, ENNReal.ofReal (‖𝓕 Fc_neg ξ‖ ^ 2 * ‖σHat p_pref ξ‖ ^ 2 * wLap ξ) ∂ν) ≤
        ENNReal.ofReal (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t * ‖𝓕 Fc_neg ξ‖ ^ 2) := by
    intro ξ
    by_cases hξ : ξ = 0
    · subst hξ; simp [wLap]
    · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hpull : ∀ p_pref,
          ENNReal.ofReal (‖𝓕 Fc_neg ξ‖ ^ 2 * ‖σHat p_pref ξ‖ ^ 2 * wLap ξ) =
            ENNReal.ofReal (‖𝓕 Fc_neg ξ‖ ^ 2 * wLap ξ) *
              ENNReal.ofReal (‖σHat p_pref ξ‖ ^ 2) := fun p_pref ↦ by
        rw [← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (by dsimp [wLap]; positivity))]
        congr 1; ring
      simp_rw [hpull]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hae_bd : ∀ᵐ p_pref ∂ν, ENNReal.ofReal (‖σHat p_pref ξ‖ ^ 2) ≤
          ENNReal.ofReal (C₁ ^ 2 * lam⁻¹) *
            (ENNReal.ofReal
              (Metric.infDist ξ (Submodule.span ℝ (Set.range p_pref) : Set _)))⁻¹ := by
        filter_upwards [ae_linearIndependent_simplexPrefixMeasure hv hlam m (Nat.le_succ m),
          ae_infDist_pos_simplexPrefixMeasure hv hlam m (Nat.le_succ m) hξ] with p_pref hli hdist
        have hpow := pow_le_pow_left₀ (norm_nonneg _) (hdecay lam hlam p_pref hli ξ hdist) 2
        have hrpow_sq :
            ((lam * Metric.infDist ξ (Submodule.span ℝ (Set.range p_pref) : Set _)) ^
              (-(1 / 2 : ℝ))) ^ 2 =
            lam⁻¹ * (Metric.infDist ξ (Submodule.span ℝ (Set.range p_pref) : Set _))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos hlam hdist).le]
          norm_num [Real.rpow_neg_one, mul_inv_rev]; ring
        rw [mul_pow, hrpow_sq, ← mul_assoc (C₁ ^ 2)] at hpow
        exact (ENNReal.ofReal_le_ofReal hpow).trans_eq
          (by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hdist])
      have hint_inv : (∫⁻ p_pref, ENNReal.ofReal (‖σHat p_pref ξ‖ ^ 2) ∂ν) ≤
          ENNReal.ofReal (C₁ ^ 2 * C₂ * (lam * ‖ξ‖)⁻¹) := by
        calc (∫⁻ p_pref, ENNReal.ofReal (‖σHat p_pref ξ‖ ^ 2) ∂ν)
            ≤ ENNReal.ofReal (C₁ ^ 2 * lam⁻¹) * ∫⁻ p_pref,
                (ENNReal.ofReal (Metric.infDist ξ
                  (Submodule.span ℝ (Set.range p_pref) : Set _)))⁻¹ ∂ν :=
              (lintegral_mono_ae hae_bd).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
          _ ≤ ENNReal.ofReal (C₁ ^ 2 * lam⁻¹) * ENNReal.ofReal (C₂ * ‖ξ‖⁻¹) := by
              gcongr; exact hdist_int lam hlam ξ hξ
          _ = ENNReal.ofReal (C₁ ^ 2 * C₂ * (lam * ‖ξ‖)⁻¹) := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_inv]; congr 1; ring
      calc ENNReal.ofReal (‖𝓕 Fc_neg ξ‖ ^ 2 * wLap ξ) *
            ∫⁻ p_pref, ENNReal.ofReal (‖σHat p_pref ξ‖ ^ 2) ∂ν
          ≤ ENNReal.ofReal (‖𝓕 Fc_neg ξ‖ ^ 2 * wLap ξ) *
              ENNReal.ofReal (C₁ ^ 2 * C₂ * (lam * ‖ξ‖)⁻¹) := by gcongr
        _ = ENNReal.ofReal ((‖𝓕 Fc_neg ξ‖ ^ 2 * wLap ξ) * (C₁ ^ 2 * C₂ * (lam * ‖ξ‖)⁻¹)) :=
            (ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (by dsimp [wLap]; positivity))).symm
        _ ≤ ENNReal.ofReal (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t * ‖𝓕 Fc_neg ξ‖ ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            let u : ℝ := t * lam * ‖ξ‖
            have hnorm_sξ : ‖s • ξ‖ = u := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
            have hg_sq : (unitGaussian (m + 1 + 1) (s • ξ)) ^ 2 =
                Real.exp (-2 * Real.pi * u ^ 2) := by
              rw [unitGaussian_apply, hnorm_sξ, sq, ← Real.exp_add]; congr 1; ring
            have halg : (‖𝓕 Fc_neg ξ‖ ^ 2 * wLap ξ) * (C₁ ^ 2 * C₂ * (lam * ‖ξ‖)⁻¹) =
                (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t * ‖𝓕 Fc_neg ξ‖ ^ 2) *
                  (u ^ 3 * Real.exp (-2 * Real.pi * u ^ 2)) := by
              dsimp only [wLap]; rw [hnorm_sξ, hg_sq]; dsimp only [u]
              field_simp [hlam.ne', hξ_pos.ne']
            rw [halg]
            exact mul_le_of_le_one_right (by positivity)
              (pow_three_mul_exp_neg_two_pi_sq_le_one (by positivity))
  rw [lintegral_congr (plancherel_convCondLaplacian_sq v lam hs hFm hF_nn hF_le),
    lintegral_lintegral_swap hm_freq.aemeasurable]
  calc ∫⁻ ξ, (∫⁻ p_pref,
          ENNReal.ofReal (‖𝓕 Fc_neg ξ‖ ^ 2 * ‖σHat p_pref ξ‖ ^ 2 * wLap ξ) ∂ν) ∂volume
      ≤ ∫⁻ ξ, ENNReal.ofReal (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t * ‖𝓕 Fc_neg ξ‖ ^ 2) ∂volume :=
        lintegral_mono hfreq_bd
    _ = ENNReal.ofReal (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t) *
          ENNReal.ofReal (∫ ξ, ‖𝓕 Fc_neg ξ‖ ^ 2) := by
        simp_rw [ENNReal.ofReal_mul (show 0 ≤ 16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t by positivity)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          ofReal_integral_eq_lintegral_ofReal hFourF_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    _ ≤ ENNReal.ofReal (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t) * ENNReal.ofReal 1 := by gcongr
    _ = ENNReal.ofReal (16 * Real.pi ^ 4 * C₁ ^ 2 * C₂ * t) := by rw [ENNReal.ofReal_one, mul_one]

end FourierKernelBounds

end Papers.arxiv_2206_10004

end
end
