module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, "Local maxima of white
   noise spectrograms and Gaussian Entire Functions", arXiv:2210.06721,
   https://arxiv.org/abs/2210.06721, DOI: https://doi.org/10.1007/s00041-022-09979-7. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2210_06721.ChernHessian
public import Papers.arxiv_2210_06721.StftBargmannHermite

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Landau Levels, Iterated Laguerre Kernels, and Polyanalytic Fock Decomposition

This module formalizes Section 5.1 and Section 5.5 of Luis Daniel Abreu, *Local maxima of white
noise spectrograms and Gaussian Entire Functions* (`arXiv:2210.06721`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2210.06721».landauOp`: the Bargmann–Fock Landau operator `L_z = -∇'_z ∇''_z`,
  raising/lowering commutation identities, and eigenvalue `r` on `(chernRaise^[r]) F` for entire
  functions `F`.
* `Papers.«arxiv-2210.06721».landauKernel`: the `r`-th Landau-level reproducing kernel
  `K_r(z, w) = r! L_r^0(‖z - w‖²) exp(z w̄)`, its iterated Chern raising representation, and its
  expansion over the raised Fock monomials.
* `Papers.«arxiv-2210.06721».IsPolyanalytic`, `Papers.«arxiv-2210.06721».landauBasisFun`,
  `Papers.«arxiv-2210.06721».landauBasisLp`, `Papers.«arxiv-2210.06721».orthonormal_landauBasisLp`:
  polyanalytic functions, normalized Landau basis in `L²(ℂ, μ₁)`, and orthonormality via 2D
  Gaussian integration by parts.
* `Papers.«arxiv-2210.06721».landauSubmodule`,
  `Papers.«arxiv-2210.06721».polyanalyticFockSubmodule`,
  `Papers.«arxiv-2210.06721».polyanalyticFockSubmodule_eq_iSup`,
  `Papers.«arxiv-2210.06721».isInternal_landauSubmodule_polyanalyticFockSubmodule`:
  Vasilevski's orthogonal decomposition of polyanalytic Fock spaces into Landau-level eigenspaces.
* `Papers.«arxiv-2210.06721».polyanalyticKernel`: polyanalytic reproducing kernel and the
  bi-analytic identity `K(z, w) = L_1^{(1)}(‖z - w‖²) exp(z w̄)`.
-/

public section
noncomputable section

open MeasureTheory Filter Topology Finset Polynomial
open scoped ComplexConjugate ENNReal InnerProductSpace Nat

namespace Papers.arxiv_2210_06721

/-! ### 1. Landau Operator and Raising/Lowering Commutation -/

/-- The Bargmann–Fock Landau operator `L_z f = -∇'_z (∇''_z f)`. -/
def landauOp (f : ℂ → ℂ) (z : ℂ) : ℂ := -chernRaise (chernLower f) z
/-- Unapplied definitional unfolding of `landauOp`. -/
theorem landauOp_def (f : ℂ → ℂ) : landauOp f = fun z ↦ -chernRaise (chernLower f) z := by rfl
/-- Pointwise evaluation of `landauOp`. -/
@[simp, grind =] theorem landauOp_apply (f : ℂ → ℂ) (z : ℂ) :
    landauOp f z = -chernRaise (chernLower f) z := by rfl

/-- Coordinate Wirtinger formula `L_z f = -∂_z ∂_{\bar z} f + \bar z ∂_{\bar z} f`. -/
theorem landauOp_eq_neg_wirtinger (f : ℂ → ℂ) (z : ℂ) :
    landauOp f z = -Complex.planarWirtingerDeriv (Complex.planarWirtingerDerivBar f) z +
      conj z * Complex.planarWirtingerDerivBar f z := by
  rw [landauOp_apply, chernRaise_apply, chernLower_def]; ring

private lemma contDiff_wirtinger_comb {m : ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ (m + 1) f)
    (c : ℂ) : ContDiff ℝ m (fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + c * fderiv ℝ f z Complex.I)) :=
  let d := hf.fderiv_right le_rfl
  contDiff_const.mul (((ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp d).add
    (contDiff_const.mul ((ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp d)))

private lemma planarWirtingerDeriv_eq_comb (f : ℂ → ℂ) : Complex.planarWirtingerDeriv f =
    fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + (-Complex.I) * fderiv ℝ f z Complex.I) :=
  funext fun z ↦ by rw [Complex.planarWirtingerDeriv_eq_fderiv]; ring
private lemma planarWirtingerDerivBar_eq_comb (f : ℂ → ℂ) : Complex.planarWirtingerDerivBar f =
    fun z ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) :=
  funext (Complex.planarWirtingerDerivBar_eq_fderiv f)
private lemma contDiff_chernRaise_of_contDiff {m : ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ m (chernRaise f) :=
  chernRaise_def f ▸ planarWirtingerDeriv_eq_comb f ▸ (contDiff_wirtinger_comb hf (-Complex.I)).sub
    (Complex.conjCLE.contDiff.mul (hf.of_le le_self_add))
private lemma contDiff_chernLower_of_contDiff {m : ℕ∞} {f : ℂ → ℂ} (hf : ContDiff ℝ (m + 1) f) :
    ContDiff ℝ m (chernLower f) :=
  chernLower_def f ▸ planarWirtingerDerivBar_eq_comb f ▸ contDiff_wirtinger_comb hf Complex.I

private lemma fderiv_wirtinger_comb {f : ℂ → ℂ} {z : ℂ} (hf : ContDiff ℝ 2 f) (c v : ℂ) :
    fderiv ℝ (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + c * fderiv ℝ f w Complex.I)) z v =
      (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v 1 + c * fderiv ℝ (fderiv ℝ f) z v Complex.I) := by
  have hd (u : ℂ) : HasFDerivAt (fun w ↦ fderiv ℝ f w u)
      ((ContinuousLinearMap.apply ℝ ℂ u).comp (fderiv ℝ (fderiv ℝ f) z)) z :=
    (ContinuousLinearMap.apply ℝ ℂ u).hasFDerivAt.comp z
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
  rw [show (fun w ↦ (2 : ℂ)⁻¹ * (fderiv ℝ f w 1 + c * fderiv ℝ f w Complex.I)) = (2 : ℂ)⁻¹ •
      ((fun w ↦ fderiv ℝ f w 1) + c • fun w ↦ fderiv ℝ f w Complex.I) from funext fun _ ↦ by
      simp [smul_eq_mul], (((hd 1).add ((hd Complex.I).const_smul c)).const_smul (2 : ℂ)⁻¹).fderiv]
  simp [smul_eq_mul]; ring

private lemma planarWirtingerDerivBar_planarWirtingerDeriv_eq {f : ℂ → ℂ} {z : ℂ}
    (hf : ContDiff ℝ 2 f) : Complex.planarWirtingerDerivBar (Complex.planarWirtingerDeriv f) z =
      Complex.planarWirtingerDeriv (Complex.planarWirtingerDerivBar f) z := by
  rw [Complex.planarWirtingerDerivBar_eq_fderiv, Complex.planarWirtingerDeriv_eq_fderiv,
    planarWirtingerDeriv_eq_comb f, planarWirtingerDerivBar_eq_comb f,
    fderiv_wirtinger_comb hf (-Complex.I) 1, fderiv_wirtinger_comb hf (-Complex.I) Complex.I,
    fderiv_wirtinger_comb hf Complex.I 1, fderiv_wirtinger_comb hf Complex.I Complex.I,
    ((hf.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)).eq 1 Complex.I]
  simp only [mul_add, mul_neg, mul_sub, ← mul_assoc]
  rw [show (2 : ℂ)⁻¹ * Complex.I * (2 : ℂ)⁻¹ * Complex.I = -(2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ by
    linear_combination (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * Complex.I_sq]; ring

private lemma planarWirtingerDeriv_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDeriv (fun w ↦ f₁ w * f₂ w) z = f₁ z *
      Complex.planarWirtingerDeriv f₂ z + Complex.planarWirtingerDeriv f₁ z * f₂ z := by
  simpa [Complex.planarWirtingerDeriv_apply, smul_eq_mul] using
    TauCeti.wirtingerDeriv_smul_apply h₁ h₂ (1 : ℂ)
private lemma planarWirtingerDerivBar_mul {f₁ f₂ : ℂ → ℂ} {z : ℂ}
    (h₁ : DifferentiableAt ℝ f₁ z) (h₂ : DifferentiableAt ℝ f₂ z) :
    Complex.planarWirtingerDerivBar (fun w ↦ f₁ w * f₂ w) z = f₁ z *
      Complex.planarWirtingerDerivBar f₂ z + Complex.planarWirtingerDerivBar f₁ z * f₂ z := by
  simpa [Complex.planarWirtingerDerivBar_apply, smul_eq_mul] using
    TauCeti.conjWirtingerDeriv_smul_apply h₁ h₂ (1 : ℂ)
private lemma chernRaise_const_mul {f : ℂ → ℂ} {z : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    chernRaise (fun w ↦ c * f w) z = c * chernRaise f z := by
  simp only [chernRaise_apply, planarWirtingerDeriv_mul (differentiableAt_const c) hf,
    Complex.planarWirtingerDeriv_const, zero_mul, add_zero]; ring
private lemma chernLower_const_mul {f : ℂ → ℂ} {z : ℂ} (c : ℂ) (hf : DifferentiableAt ℝ f z) :
    chernLower (fun w ↦ c * f w) z = c * chernLower f z := by
  simp only [chernLower_apply, planarWirtingerDerivBar_mul (differentiableAt_const c) hf,
    Complex.planarWirtingerDerivBar_const, zero_mul, add_zero]

/-- Commutator identity `[∇''_z, ∇'_z] f = -f` for `C²` planar functions. -/
theorem chernLower_chernRaise_sub_chernRaise_chernLower {f : ℂ → ℂ} (hf : ContDiff ℝ 2 f)
    (z : ℂ) : chernLower (chernRaise f) z - chernRaise (chernLower f) z = -f z := by
  have hd : DifferentiableAt ℝ (Complex.planarWirtingerDeriv f) z := planarWirtingerDeriv_eq_comb f
    ▸ (contDiff_wirtinger_comb (m := 1) hf (-Complex.I)).differentiable one_ne_zero z
  have hfz := hf.differentiable (by norm_num) z
  have hcz : DifferentiableAt ℝ conj z := Complex.conjCLE.differentiableAt
  rw [chernLower_apply, chernRaise_def]
  change Complex.planarWirtingerDerivBar (Complex.planarWirtingerDeriv f - fun w ↦ conj w * f w)
    z - _ = _
  simp only [Complex.planarWirtingerDerivBar_apply,
    TauCeti.conjWirtingerDeriv_sub hd (hcz.fun_mul hfz), sub_apply]
  change Complex.planarWirtingerDerivBar (Complex.planarWirtingerDeriv f) z -
    Complex.planarWirtingerDerivBar (fun w ↦ conj w * f w) z - _ = _
  rw [planarWirtingerDerivBar_mul hcz hfz, Complex.planarWirtingerDerivBar_conj, one_mul,
    planarWirtingerDerivBar_planarWirtingerDeriv_eq hf, chernRaise_apply, chernLower_def]
  dsimp only; ring

/-- Inter-Landau raising commutation `L_z (∇'_z f) = ∇'_z (L_z f) + ∇'_z f` for `C³` functions. -/
theorem landauOp_chernRaise {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f) (z : ℂ) :
    landauOp (chernRaise f) z = chernRaise (landauOp f) z + chernRaise f z := by
  have hfun : chernLower (chernRaise f) = fun w ↦ chernRaise (chernLower f) w - f w :=
    funext fun w ↦ by
      have h := chernLower_chernRaise_sub_chernRaise_chernLower (hf.of_le (by norm_num)) w
      linear_combination h
  have hcrcl := (contDiff_chernRaise_of_contDiff (m := 1)
    (contDiff_chernLower_of_contDiff (m := 2) hf)).differentiable one_ne_zero z
  have hsub : chernRaise (fun w ↦ chernRaise (chernLower f) w - f w) z =
      chernRaise (chernRaise (chernLower f)) z - chernRaise f z := by
    change chernRaise (chernRaise (chernLower f) - f) z = _
    simp only [chernRaise_apply, Complex.planarWirtingerDeriv_apply,
      TauCeti.wirtingerDeriv_sub hcrcl (hf.differentiable (by norm_num) z), sub_apply, Pi.sub_apply]
    ring
  rw [landauOp_apply, hfun, hsub, landauOp_def, show (fun w ↦ -chernRaise (chernLower f) w) =
      fun w ↦ (-1 : ℂ) * chernRaise (chernLower f) w from funext fun _ ↦ neg_eq_neg_one_mul _,
    chernRaise_const_mul (-1) hcrcl]; ring

/-- Inter-Landau lowering commutation `L_z (∇''_z f) = ∇''_z (L_z f) - ∇''_z f` for `C³`
functions. -/
theorem landauOp_chernLower {f : ℂ → ℂ} (hf : ContDiff ℝ 3 f) (z : ℂ) :
    landauOp (chernLower f) z = chernLower (landauOp f) z - chernLower f z := by
  have hcl := contDiff_chernLower_of_contDiff (m := 2) hf
  rw [landauOp_apply, landauOp_def, show (fun w ↦ -chernRaise (chernLower f) w) =
      fun w ↦ (-1 : ℂ) * chernRaise (chernLower f) w from funext fun _ ↦ neg_eq_neg_one_mul _,
    chernLower_const_mul (-1) ((contDiff_chernRaise_of_contDiff (m := 1) hcl).differentiable
      one_ne_zero z)]
  linear_combination chernLower_chernRaise_sub_chernRaise_chernLower hcl z

private lemma contDiff_iterate_chernRaise {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (r : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) ((chernRaise^[r]) f) := Nat.rec hf (fun _ _ ↦ by
  rw [Function.iterate_succ_apply']; exact contDiff_chernRaise_of_contDiff (by simpa)) r

/-- Smoothness over `ℝ` of `(chernRaise^[r]) F` for any entire function `F`. -/
theorem contDiff_iterate_chernRaise_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) ((chernRaise^[r]) F) :=
  contDiff_iterate_chernRaise ((hF.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ) r

private lemma iterate_chernRaise_const_mul {f : ℂ → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (c : ℂ)
    (r : ℕ) (z : ℂ) : (chernRaise^[r]) (fun w ↦ c * f w) z = c * (chernRaise^[r]) f z := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (chernRaise^[r]) (fun w ↦ c * f w) = fun w ↦ c * (chernRaise^[r]) f w from funext ih,
      chernRaise_const_mul c ((contDiff_iterate_chernRaise hf r).differentiable (by simp) z)]
private lemma planarWirtingerDeriv_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) : Complex.planarWirtingerDeriv
      (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, Complex.planarWirtingerDeriv (f i) z := by
  simp only [Complex.planarWirtingerDeriv_eq_fderiv, fderiv_fun_sum hf, FunLike.coe_sum,
    Finset.sum_apply, Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
private lemma iterate_chernRaise_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) (r : ℕ) (z : ℂ) :
    (chernRaise^[r]) (fun w ↦ ∑ i ∈ s, f i w) z = ∑ i ∈ s, (chernRaise^[r]) (f i) z := by
  induction r generalizing z with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', show (chernRaise^[r]) (fun w ↦ ∑ i ∈ s, f i w) =
        fun w ↦ ∑ i ∈ s, (chernRaise^[r]) (f i) w from funext ih, chernRaise_apply,
      planarWirtingerDeriv_finsetSum s _ fun i hi ↦
        (contDiff_iterate_chernRaise (hf i hi) r).differentiable (by simp) z,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.iterate_succ_apply', chernRaise_apply]

/-- Lowering ladder identity `-∇''_z (∇'_z)^{r+1} F = (r + 1) (∇'_z)^r F` for entire `F`. -/
theorem neg_chernLower_iterate_chernRaise_of_differentiable {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (r : ℕ) (z : ℂ) :
    -chernLower ((chernRaise^[r + 1]) F) z = ((r : ℂ) + 1) * (chernRaise^[r]) F z := by
  induction r generalizing z with
  | zero => rw [Function.iterate_one, Function.iterate_zero_apply,
      chernLower_chernRaise_of_differentiable hF z]; ring
  | succ r ih =>
    have hcomm := chernLower_chernRaise_sub_chernRaise_chernLower
      ((contDiff_iterate_chernRaise_of_differentiable hF (r + 1)).of_le (by simp)) z
    rw [show chernLower ((chernRaise^[r + 1]) F) = fun w ↦ -((r : ℂ) + 1) * (chernRaise^[r]) F w
        from funext fun w ↦ by linear_combination -(ih w), chernRaise_const_mul (-((r : ℂ) + 1))
        ((contDiff_iterate_chernRaise_of_differentiable hF r).differentiable (by simp) z),
      ← Function.iterate_succ_apply' chernRaise r F] at hcomm
    rw [Function.iterate_succ_apply' chernRaise (r + 1) F]; push_cast at hcomm ⊢
    linear_combination -hcomm

private lemma chernLower_iterate_chernRaise_eq {F : ℂ → ℂ} (hF : Differentiable ℂ F) (r : ℕ) :
    chernLower ((chernRaise^[r + 1]) F) = fun w ↦ -((r : ℂ) + 1) * (chernRaise^[r]) F w :=
  funext fun w ↦ by linear_combination -(neg_chernLower_iterate_chernRaise_of_differentiable hF r w)

/-- Landau eigenvalue identity `L_z ((∇'_z)^r F) = r * (∇'_z)^r F` for entire `F`. -/
theorem landauOp_iterate_chernRaise_of_differentiable {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (r : ℕ) (z : ℂ) : landauOp ((chernRaise^[r]) F) z = (r : ℂ) * (chernRaise^[r]) F z := by
  cases r with
  | zero => simp [landauOp_apply, show chernLower F = 0 from funext fun w ↦
      chernLower_of_differentiableAt (hF w)]
  | succ r => rw [landauOp_apply, chernLower_iterate_chernRaise_eq hF r, chernRaise_const_mul
      (-((r : ℂ) + 1)) ((contDiff_iterate_chernRaise_of_differentiable hF r).differentiable
      (by simp) z), ← Function.iterate_succ_apply' chernRaise r F]; push_cast; ring

/-! ### 2. Sub-Gaussian Growth and 2D Gaussian Integration by Parts -/

private lemma abs_le_exp_abs (x : ℝ) : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
private lemma exp_quad_le {C : ℝ} (hC : 0 ≤ C) (A r : ℝ) :
    C * Real.exp (A * r - r ^ 2) ≤ C * Real.exp (A ^ 2 / 2) * Real.exp (-(1 / 2 : ℝ) * r ^ 2) :=
  have hq : A * r - r ^ 2 ≤ A ^ 2 / 2 + -(1 / 2 : ℝ) * r ^ 2 := by nlinarith [sq_nonneg (r - A)]
  (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) hC).trans_eq (by rw [Real.exp_add]; ring)

private lemma integrable_gaussianPlanarMeasure_of_bound {ψ : ℂ → ℂ} (hc : Continuous ψ)
    {C : ℝ} (A : ℝ) (hC : 0 ≤ C) (hb : ∀ z : ℂ, ‖ψ z‖ ≤ C * Real.exp (A * ‖z‖)) :
    Integrable ψ (Complex.gaussianPlanarMeasure 1) := by
  have hj := (Complex.integrable_gaussianPlanarMeasure_iff (α := 1 / 2) (by norm_num)).mp
    (Complex.integrable_norm_pow_gaussianPlanarMeasure (α := 1 / 2) (by norm_num) 0)
  rw [Complex.integrable_gaussianPlanarMeasure_iff zero_le_one]
  refine (hj.const_mul (2 * C * Real.exp (A ^ 2 / 2))).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, neg_one_mul]
  have h1 : Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2) * ‖ψ z‖ ≤
      Real.pi⁻¹ * (C * Real.exp (A * ‖z‖ - ‖z‖ ^ 2)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    exact (mul_le_mul_of_nonneg_left (hb z) (by positivity)).trans_eq (by ring)
  exact h1.trans ((mul_le_mul_of_nonneg_left (exp_quad_le hC A ‖z‖) (by positivity)).trans_eq
    (by simp [smul_eq_mul]; ring))
private lemma integrable_mul_gaussianWeight_of_bound {ψ : ℂ → ℂ} (hc : Continuous ψ)
    {C : ℝ} (A : ℝ) (hC : 0 ≤ C) (hb : ∀ z : ℂ, ‖ψ z‖ ≤ C * Real.exp (A * ‖z‖)) :
    Integrable (fun z : ℂ ↦ ψ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) volume :=
  (((Complex.integrable_gaussianPlanarMeasure_iff zero_le_one).mp
    (integrable_gaussianPlanarMeasure_of_bound hc A hC hb)).const_mul (Real.pi : ℂ)).congr
    (ae_of_all _ fun z ↦ by simp [Complex.real_smul, ← mul_assoc, mul_comm])
private lemma integrable_exp_gaussian_real {C : ℝ} (hC : 0 ≤ C) (A : ℝ) :
    Integrable (fun x : ℝ ↦ C * Real.exp (A * |x| - x ^ 2)) volume :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (C * Real.exp (A ^ 2 / 2))).mono' (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]; simpa [sq_abs] using exp_quad_le hC A |x|)
private def HasSubGaussGrowth (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ 1 f ∧ ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ (∀ z : ℂ, ‖f z‖ ≤ C * Real.exp (A * ‖z‖)) ∧
    (∀ z : ℂ, ‖fderiv ℝ f z‖ ≤ C * Real.exp (A * ‖z‖))
private lemma integral_1d_gaussian_ibp {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (C A : ℝ) (hC : 0 ≤ C) (hbu : ∀ x, ‖u x‖ ≤ C * Real.exp (A * |x|))
    (hbu' : ∀ x, ‖u' x‖ ≤ C * Real.exp (A * |x|)) (hcu' : Continuous u') :
    (∫ x : ℝ, u' x * ((Real.exp (-x ^ 2) : ℝ) : ℂ)) =
      ∫ x : ℝ, ((2 * x : ℝ) : ℂ) * u x * ((Real.exp (-x ^ 2) : ℝ) : ℂ) := by
  have hcu : Continuous u := continuous_iff_continuousAt.mpr fun x ↦ (hu x).continuousAt
  let v (x : ℝ) : ℂ := ((Real.exp (-x ^ 2) : ℝ) : ℂ)
  have hv (x : ℝ) : HasDerivAt v ((-2 * x * Real.exp (-x ^ 2) : ℝ) : ℂ) x :=
    (by simpa [mul_comm, mul_assoc] using (((hasDerivAt_pow 2 x).neg).exp) :
      HasDerivAt _ (-2 * x * Real.exp (-x ^ 2)) x).ofReal_comp
  have hmul (w : ℝ → ℂ) (h : ∀ x, ‖w x‖ ≤ C * Real.exp (A * |x|)) (x : ℝ) :
      ‖w x * v x‖ ≤ C * Real.exp (A * |x| - x ^ 2) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, sub_eq_add_neg,
      Real.exp_add]; exact (mul_le_mul_of_nonneg_right (h x) (Real.exp_pos _).le).trans_eq (by ring)
  have hint_u :=
    (integrable_exp_gaussian_real hC A).mono' (by fun_prop) (ae_of_all _ (hmul u' hbu'))
  have hint_v : Integrable (fun x ↦ u x * ((-2 * x * Real.exp (-x ^ 2) : ℝ) : ℂ)) :=
    (integrable_exp_gaussian_real (mul_nonneg zero_le_two hC) (A + 1)).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ by
        rw [show u x * ((-2 * x * Real.exp (-x ^ 2) : ℝ) : ℂ) = ((-2 * x : ℝ) : ℂ) * (u x * v x)
            from by simp [v]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_neg, abs_two, sub_eq_add_neg, add_mul, one_mul, Real.exp_add, Real.exp_add]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_le_exp_abs x) zero_le_two)
          ((hmul u hbu x).trans_eq (by rw [sub_eq_add_neg, Real.exp_add])) (norm_nonneg _)
          (by positivity)).trans_eq (by ring))
  have hlim {l : Filter ℝ} (hl : Tendsto abs l atTop) : Tendsto (fun x ↦ u x * v x) l (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) (Eventually.of_forall fun x ↦ (hmul u hbu x).trans (by
      simpa [sq_abs] using exp_quad_le hC A |x|)) (by simpa [mul_zero] using
      ((Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ))
        < 0) ((tendsto_pow_atTop two_ne_zero).comp hl))).const_mul (C * Real.exp (A ^ 2 / 2))))
  have hibp := MeasureTheory.integral_deriv_mul_eq_sub (fun x _ ↦ hu x) (fun x _ ↦ hv x)
    (hint_u.add hint_v) (hlim tendsto_abs_atBot_atTop) (hlim tendsto_abs_atTop_atTop)
  rw [sub_self, integral_add hint_u hint_v, show (∫ x : ℝ, u x * ((-2 * x * Real.exp (-x ^ 2) : ℝ)
      : ℂ)) = -∫ x : ℝ, ((2 * x : ℝ) : ℂ) * u x * v x by
    rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [v]; ring)] at hibp
  exact eq_of_sub_eq_zero hibp

private lemma integral_planarWirtingerDeriv_gaussianPlanarMeasure (Φ : ℂ → ℂ)
    (hΦs : HasSubGaussGrowth Φ) :
    (∫ z : ℂ, Complex.planarWirtingerDeriv Φ z ∂Complex.gaussianPlanarMeasure 1) =
      ∫ z : ℂ, conj z * Φ z ∂Complex.gaussianPlanarMeasure 1 := by
  obtain ⟨hΦ, C, A, hC, hA, hb, hbd⟩ := hΦs
  have hΦ_diff := hΦ.differentiable one_ne_zero; have hf_cont := hΦ.continuous_fderiv one_ne_zero
  have hint_dir (v : ℂ) : Integrable
      (fun z : ℂ ↦ fderiv ℝ Φ z v * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) volume :=
    integrable_mul_gaussianWeight_of_bound (hf_cont.clm_apply continuous_const) A
      (mul_nonneg hC (norm_nonneg v)) fun z ↦ (((fderiv ℝ Φ z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbd z) (norm_nonneg v))).trans_eq (by ring)
  have hint_coord (c : ℂ → ℝ) (hc : Continuous c) (hcb : ∀ z, |c z| ≤ 2 * ‖z‖) : Integrable
      (fun z : ℂ ↦ ((c z : ℝ) : ℂ) * Φ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) volume :=
    integrable_mul_gaussianWeight_of_bound ((Complex.continuous_ofReal.comp hc).mul hΦ.continuous)
      (A + 1) (mul_nonneg zero_le_two hC) fun z ↦ by
      have hz := abs_le_exp_abs ‖z‖; rw [abs_of_nonneg (norm_nonneg z)] at hz
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, add_mul, one_mul, Real.exp_add]
      exact (mul_le_mul ((hcb z).trans (mul_le_mul_of_nonneg_left hz zero_le_two)) (hb z)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have he : (Complex.measurableEquivRealProd.symm : ℝ × ℝ → ℂ) =
      fun p ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := funext fun _ ↦ Complex.ext (by simp) (by simp)
  have hint_p {F : ℂ → ℂ} (hF : Integrable F volume) : Integrable
      (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, show (fun p : ℝ × ℝ ↦ F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
      F ∘ ⇑Complex.measurableEquivRealProd.symm from by rw [he]; rfl]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hF
  have h2d (F : ℂ → ℂ) : (∫ z : ℂ, F z) = ∫ p : ℝ × ℝ, F ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
      ∂(volume.prod volume) := by
    simp_rw [← Complex.volume_preserving_equiv_real_prod.symm.integral_comp', he,
      Measure.volume_eq_prod]
  have hexp (x y : ℝ) : ((Real.exp (-‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2) : ℝ) : ℂ) =
      ((Real.exp (-x ^ 2) : ℝ) : ℂ) * ((Real.exp (-y ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.sq_norm, Complex.normSq_apply]; simp; ring_nf
  have hibp_line (z₀ v : ℂ) (hv : ‖v‖ = 1) :
      (∫ t : ℝ, fderiv ℝ Φ (z₀ + (t : ℂ) * v) v * ((Real.exp (-t ^ 2) : ℝ) : ℂ)) =
        ∫ t : ℝ, ((2 * t : ℝ) : ℂ) * Φ (z₀ + (t : ℂ) * v) * ((Real.exp (-t ^ 2) : ℝ) : ℂ) :=
    have hslice (ψ : ℂ → ℂ) (hψ : ∀ z, ‖ψ z‖ ≤ C * Real.exp (A * ‖z‖)) (t : ℝ) :
        ‖ψ (z₀ + (t : ℂ) * v)‖ ≤ (C * Real.exp (A * ‖z₀‖)) * Real.exp (A * |t|) :=
      have hle : ‖z₀ + (t : ℂ) * v‖ ≤ ‖z₀‖ + |t| :=
        (norm_add_le z₀ ((t : ℂ) * v)).trans_eq (by simp [hv])
      (hψ _).trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left
        hle hA).trans_eq (mul_add _ _ _))) hC).trans_eq (by rw [Real.exp_add]; ring))
    integral_1d_gaussian_ibp (fun t ↦ (hΦ_diff _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using ((hasDerivAt_id t).ofReal_comp.mul_const v).const_add z₀))
      (C * Real.exp (A * ‖z₀‖)) A (by positivity) (hslice Φ hb) (hslice (fun z ↦ fderiv ℝ Φ z v)
        fun z ↦ ((fderiv ℝ Φ z).le_opNorm v).trans (by rw [hv, mul_one]; exact hbd z))
      ((hf_cont.comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).clm_apply continuous_const)
  have hre := hint_coord (fun z ↦ 2 * z.re) (continuous_const.mul Complex.continuous_re) fun z ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm z) zero_le_two
  have him := hint_coord (fun z ↦ 2 * z.im) (continuous_const.mul Complex.continuous_im) fun z ↦ by
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm z) zero_le_two
  have hx : (∫ z : ℂ, fderiv ℝ Φ z 1 * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) =
      ∫ z : ℂ, ((2 * z.re : ℝ) : ℂ) * Φ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [h2d, h2d, integral_prod_symm _ (hint_p (hint_dir 1)), integral_prod_symm _ (hint_p hre)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have h := congrArg (· * ((Real.exp (-y ^ 2) : ℝ) : ℂ))
      (hibp_line ((y : ℂ) * Complex.I) 1 norm_one)
    rw [← integral_mul_const, ← integral_mul_const] at h
    convert h using 2 <;> (funext x; simp [hexp, add_comm ((y : ℂ) * Complex.I)]; ring)
  have hy : (∫ z : ℂ, fderiv ℝ Φ z Complex.I * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) =
      ∫ z : ℂ, ((2 * z.im : ℝ) : ℂ) * Φ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) := by
    rw [h2d, h2d, integral_prod _ (hint_p (hint_dir Complex.I)), integral_prod _ (hint_p him)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have h := congrArg (· * ((Real.exp (-x ^ 2) : ℝ) : ℂ))
      (hibp_line (x : ℂ) Complex.I Complex.norm_I)
    rw [← integral_mul_const, ← integral_mul_const] at h
    convert h using 2 <;> (funext y; simp [hexp]; ring)
  have hsplit (f₁ f₂ F : ℂ → ℂ)
      (h1 : Integrable (fun z : ℂ ↦ f₁ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) volume)
      (h2 : Integrable (fun z : ℂ ↦ f₂ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) volume)
      (heq : ∀ z, F z = (2 : ℂ)⁻¹ * (f₁ z - Complex.I * f₂ z)) :
      (∫ z : ℂ, ((1 / Real.pi * Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ) * F z) = ((1 : ℂ) / Real.pi *
        (2 : ℂ)⁻¹) * ((∫ z : ℂ, f₁ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) - Complex.I *
          ∫ z : ℂ, f₂ z * ((Real.exp (-‖z‖ ^ 2) : ℝ) : ℂ)) := by
    rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [heq z]; push_cast; ring)
  simp_rw [Complex.integral_gaussianPlanarMeasure zero_le_one, Complex.real_smul, neg_one_mul]
  rw [hsplit _ _ _ (hint_dir 1) (hint_dir Complex.I)
      (fun z ↦ Complex.planarWirtingerDeriv_eq_fderiv Φ z), hsplit _ _ _ hre him (fun z ↦ by
      rw [show conj z = (z.re : ℂ) - Complex.I * (z.im : ℂ) from Complex.ext (by simp) (by simp)]
      push_cast; ring), hx, hy]

private lemma hasSubGaussGrowth_integrable {f : ℂ → ℂ} (hf : HasSubGaussGrowth f) :
    Integrable f (Complex.gaussianPlanarMeasure 1) :=
  integrable_gaussianPlanarMeasure_of_bound hf.1.continuous hf.2.choose_spec.choose
    hf.2.choose_spec.choose_spec.1 hf.2.choose_spec.choose_spec.2.2.1
private lemma hasSubGaussGrowth_const (c : ℂ) : HasSubGaussGrowth (fun _ ↦ c) :=
  ⟨contDiff_const, ‖c‖, 0, norm_nonneg c, le_rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩
private lemma hasSubGaussGrowth_id : HasSubGaussGrowth id :=
  ⟨contDiff_id, 1, 1, zero_le_one, zero_le_one,
    fun z ↦ by simpa using (Real.add_one_le_exp ‖z‖).trans' (by linarith), fun _ ↦ by simp⟩
private lemma hasSubGaussGrowth_conj {f : ℂ → ℂ} (hf : HasSubGaussGrowth f) :
    HasSubGaussGrowth (fun z ↦ conj (f z)) :=
  let ⟨hC, C, A, hC0, hA0, hb, hbd⟩ := hf
  ⟨Complex.conjCLE.contDiff.comp hC, C, A, hC0, hA0, fun z ↦ by simpa using hb z, fun z ↦ by
    rw [show fderiv ℝ (fun w ↦ conj (f w)) z = fderiv ℝ (Complex.conjCLE ∘ f) z from rfl,
      (Complex.conjCLE.hasFDerivAt.comp z (hC.differentiable one_ne_zero z).hasFDerivAt).fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      simpa [Complex.norm_conj] using ((fderiv ℝ f z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hbd z) (norm_nonneg v))⟩
private lemma hasSubGaussGrowth_add {f g : ℂ → ℂ} (hf : HasSubGaussGrowth f)
    (hg : HasSubGaussGrowth g) : HasSubGaussGrowth (fun z ↦ f z + g z) :=
  let ⟨hfC, C₁, A₁, hC₁, hA₁, hb₁, hbd₁⟩ := hf; let ⟨hgC, C₂, A₂, hC₂, _, hb₂, hbd₂⟩ := hg
  have hle {u₁ u₂ : ℝ} {z : ℂ} (h1 : u₁ ≤ C₁ * Real.exp (A₁ * ‖z‖))
      (h2 : u₂ ≤ C₂ * Real.exp (A₂ * ‖z‖)) : u₁ + u₂ ≤ (C₁ + C₂) * Real.exp (max A₁ A₂ * ‖z‖) :=
    (add_le_add (h1.trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) hC₁) (h2.trans <|
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_right
        (le_max_right _ _) (norm_nonneg _)) hC₂)).trans_eq (by ring)
  ⟨hfC.add hgC, C₁ + C₂, max A₁ A₂, add_nonneg hC₁ hC₂, le_max_of_le_left hA₁, fun z ↦
    (norm_add_le _ _).trans (hle (hb₁ z) (hb₂ z)), fun z ↦ by
    rw [show fderiv ℝ (fun w ↦ f w + g w) z = fderiv ℝ (f + g) z from rfl, ((hfC.differentiable
      one_ne_zero z).hasFDerivAt.add (hgC.differentiable one_ne_zero z).hasFDerivAt).fderiv]
    exact (norm_add_le _ _).trans (hle (hbd₁ z) (hbd₂ z))⟩
private lemma hasSubGaussGrowth_mul {f g : ℂ → ℂ} (hf : HasSubGaussGrowth f)
    (hg : HasSubGaussGrowth g) : HasSubGaussGrowth (fun z ↦ f z * g z) :=
  let ⟨hfC, C₁, A₁, hC₁, hA₁, hb₁, hbd₁⟩ := hf; let ⟨hgC, C₂, A₂, hC₂, hA₂, hb₂, hbd₂⟩ := hg
  have hprod {u v : ℝ} {z : ℂ} (hv : 0 ≤ v) (h1 : u ≤ C₁ * Real.exp (A₁ * ‖z‖))
      (h2 : v ≤ C₂ * Real.exp (A₂ * ‖z‖)) : u * v ≤ C₁ * C₂ * Real.exp ((A₁ + A₂) * ‖z‖) :=
    (mul_le_mul h1 h2 hv (by positivity)).trans_eq (by rw [add_mul, Real.exp_add]; ring)
  ⟨hfC.mul hgC, 2 * (C₁ * C₂), A₁ + A₂, by positivity, add_nonneg hA₁ hA₂, fun z ↦ by
      rw [norm_mul]; linarith [hprod (norm_nonneg _) (hb₁ z) (hb₂ z), show 0 ≤ C₁ * C₂ * Real.exp
        ((A₁ + A₂) * ‖z‖) from by positivity], fun z ↦ by
    rw [((hfC.differentiable one_ne_zero z).hasFDerivAt.fun_mul (hgC.differentiable one_ne_zero
      z).hasFDerivAt).fderiv]
    linarith [ContinuousLinearMap.opNorm_add_le (f z • fderiv ℝ g z) (g z • fderiv ℝ f z),
      (norm_smul_le (f z) (fderiv ℝ g z)).trans (hprod (norm_nonneg _) (hb₁ z) (hbd₂ z)),
      ((norm_smul_le (g z) (fderiv ℝ f z)).trans_eq (mul_comm _ _)).trans
        (hprod (norm_nonneg _) (hbd₁ z) (hb₂ z))]⟩
private lemma hasSubGaussGrowth_memLp_two {f : ℂ → ℂ} (hf : HasSubGaussGrowth f) :
    MemLp f 2 (Complex.gaussianPlanarMeasure 1) :=
  (memLp_two_iff_integrable_sq_norm hf.1.continuous.aestronglyMeasurable).mpr
    ((hasSubGaussGrowth_integrable (hasSubGaussGrowth_mul hf hf)).norm.congr
      (ae_of_all _ fun z ↦ by simp [sq]))
private lemma hasSubGaussGrowth_finsetSum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, HasSubGaussGrowth (f i)) : HasSubGaussGrowth (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasSubGaussGrowth_const 0
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact hasSubGaussGrowth_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma hasSubGaussGrowth_pow_of {f : ℂ → ℂ} (hf : HasSubGaussGrowth f) (n : ℕ) :
    HasSubGaussGrowth (fun z ↦ f z ^ n) :=
  Nat.rec (by simpa using hasSubGaussGrowth_const 1)
    (fun _ ih ↦ by simpa [pow_succ'] using hasSubGaussGrowth_mul hf ih) n
private lemma hasSubGaussGrowth_exp_conj_mul (w : ℂ) :
    HasSubGaussGrowth (fun z : ℂ ↦ Complex.exp (conj w * z)) :=
  have hre (z : ℂ) : Real.exp (conj w * z).re ≤ Real.exp (‖w‖ * ‖z‖) :=
    Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj]))
  ⟨(((by fun_prop : Differentiable ℂ fun z : ℂ ↦ Complex.exp (conj w * z)).contDiff
    (n := 1)).restrict_scalars ℝ), 1 + ‖w‖, ‖w‖, by positivity, norm_nonneg _, fun z ↦
      (Complex.norm_exp _).trans_le ((hre z).trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (by linarith [norm_nonneg w]))), fun z ↦ by
    have hd : HasDerivAt (fun ζ ↦ Complex.exp (conj w * ζ)) (conj w * Complex.exp (conj w * z)) z :=
      by simpa [mul_comm] using ((hasDerivAt_id z).const_mul (conj w)).cexp
    rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv.trans (by
      change _ = (conj w * Complex.exp (conj w * z)) • ContinuousLinearMap.id ℝ ℂ; ext v
      simp [mul_comm])]
    exact ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
      (norm_nonneg _))).trans (by
        simpa [Complex.norm_exp] using mul_le_mul (le_add_of_nonneg_left zero_le_one) (hre z)
          (Real.exp_pos _).le (by positivity))⟩

private lemma planarWirtingerDeriv_conj_comp {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) :
    Complex.planarWirtingerDeriv (fun w ↦ conj (f w)) z =
      conj (Complex.planarWirtingerDerivBar f z) := by
  rw [Complex.planarWirtingerDeriv_eq_fderiv, Complex.planarWirtingerDerivBar_eq_fderiv, show
    (fun w ↦ conj (f w)) = Complex.conjCLE ∘ f from rfl,
    (Complex.conjCLE.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, map_mul, map_add, map_inv₀,
    Complex.conj_ofNat, Complex.conj_I]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℝ f z 1) - Complex.I * conj (fderiv ℝ f z Complex.I)) = _; ring
private lemma norm_wirtinger_comb_le {f : ℂ → ℂ} {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) :
    ‖(2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + c * fderiv ℝ f z Complex.I)‖ ≤ ‖fderiv ℝ f z‖ := by
  have h1 : ‖fderiv ℝ f z 1‖ ≤ ‖fderiv ℝ f z‖ := by simpa using (fderiv ℝ f z).le_opNorm 1
  have hI : ‖fderiv ℝ f z Complex.I‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa using (fderiv ℝ f z).le_opNorm Complex.I
  rw [norm_mul, norm_inv, Complex.norm_ofNat, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (norm_add_le _ _).trans (by rw [norm_mul, hc, one_mul]; linarith)

private lemma inner_chernRaise_eq_neg_chernLower {f g : ℂ → ℂ} (hf : HasSubGaussGrowth f)
    (hg : HasSubGaussGrowth g) :
    (∫ z : ℂ, conj (f z) * chernRaise g z ∂Complex.gaussianPlanarMeasure 1) =
      ∫ z : ℂ, conj (-chernLower f z) * g z ∂Complex.gaussianPlanarMeasure 1 := by
  have hIBP := integral_planarWirtingerDeriv_gaussianPlanarMeasure _
    (hasSubGaussGrowth_mul (hasSubGaussGrowth_conj hf) hg)
  have hfg_int := hasSubGaussGrowth_integrable (hasSubGaussGrowth_mul
    (hasSubGaussGrowth_conj hasSubGaussGrowth_id)
    (hasSubGaussGrowth_mul (hasSubGaussGrowth_conj hf) hg))
  let ⟨hfC, C₁, A₁, hC₁, _, hbf₁, hbd₁⟩ := hf; let ⟨hgC, C₂, A₂, hC₂, _, hb₂, hbd₂⟩ := hg
  have hint_cr : Integrable (fun z ↦ conj (f z) * chernRaise g z)
      (Complex.gaussianPlanarMeasure 1) :=
    integrable_gaussianPlanarMeasure_of_bound ((Complex.continuous_conj.comp hfC.continuous).mul
      (contDiff_chernRaise_of_contDiff (m := 0) hgC).continuous) (A₁ + (A₂ + 1))
      (mul_nonneg hC₁ hC₂) fun z ↦ by
      have hcr : ‖chernRaise g z‖ ≤ C₂ * Real.exp ((A₂ + 1) * ‖z‖) := by
        rw [chernRaise_apply, add_mul, one_mul, Real.exp_add]
        have h1 : ‖Complex.planarWirtingerDeriv g z‖ + ‖conj z * g z‖ ≤
            (1 + ‖z‖) * (C₂ * Real.exp (A₂ * ‖z‖)) := by
          rw [norm_mul, Complex.norm_conj, planarWirtingerDeriv_eq_comb]
          nlinarith [(@norm_wirtinger_comb_le g (-Complex.I) (by simp) z).trans (hbd₂ z),
            hb₂ z, norm_nonneg z]
        exact ((norm_sub_le _ _).trans h1).trans
          ((mul_le_mul_of_nonneg_right ((Real.add_one_le_exp ‖z‖).trans_eq' (add_comm _ _))
            (by positivity)).trans_eq (by ring))
      rw [norm_mul, Complex.norm_conj, add_mul, Real.exp_add]
      exact (mul_le_mul (hbf₁ z) hcr (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_cl : Integrable (fun z ↦ conj (-chernLower f z) * g z)
      (Complex.gaussianPlanarMeasure 1) :=
    integrable_gaussianPlanarMeasure_of_bound ((Complex.continuous_conj.comp
      (contDiff_chernLower_of_contDiff (m := 0) hfC).continuous.neg).mul hgC.continuous)
      (A₁ + A₂) (mul_nonneg hC₁ hC₂) fun z ↦ by
      rw [norm_mul, Complex.norm_conj, norm_neg, add_mul, Real.exp_add, chernLower_apply,
        Complex.planarWirtingerDerivBar_eq_fderiv]
      exact (mul_le_mul ((@norm_wirtinger_comb_le f Complex.I Complex.norm_I z).trans (hbd₁ z))
        (hb₂ z) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show (fun z : ℂ ↦ Complex.planarWirtingerDeriv (fun w ↦ conj (f w) * g w) z) = fun z : ℂ ↦
      (conj (f z) * chernRaise g z - conj (-chernLower f z) * g z) + conj z * (conj (f z) * g z)
      from funext fun z ↦ by
    have hf_d := hfC.differentiable one_ne_zero z
    have hcf_d : DifferentiableAt ℝ (fun w ↦ conj (f w)) z :=
      Complex.conjCLE.differentiableAt.comp z hf_d
    rw [planarWirtingerDeriv_mul hcf_d (hgC.differentiable one_ne_zero z),
      planarWirtingerDeriv_conj_comp hf_d, chernRaise_apply, chernLower_apply, map_neg]; ring]
    at hIBP
  exact eq_of_sub_eq_zero ((integral_sub hint_cr hint_cl).symm.trans (add_right_cancel
    (b := ∫ z, conj z * (conj (f z) * g z) ∂Complex.gaussianPlanarMeasure 1)
    (by simpa [zero_add] using (integral_add (hint_cr.sub hint_cl) hfg_int).symm.trans hIBP)))
private lemma inner_chernRaise_left_eq_neg_chernLower {f g : ℂ → ℂ} (hf : HasSubGaussGrowth f)
    (hg : HasSubGaussGrowth g) :
    (∫ z : ℂ, conj (chernRaise f z) * g z ∂Complex.gaussianPlanarMeasure 1) =
      ∫ z : ℂ, conj (f z) * (-chernLower g z) ∂Complex.gaussianPlanarMeasure 1 := by
  have h := congrArg conj (inner_chernRaise_eq_neg_chernLower hg hf)
  rw [← integral_conj, ← integral_conj] at h; simpa [mul_comm] using h
private lemma integral_conj_iterate_chernRaise {F₁ F₂ : ℂ → ℂ} (hF₁ : Differentiable ℂ F₁)
    (hF₂ : Differentiable ℂ F₂) (hb₁ : ∀ r : ℕ, HasSubGaussGrowth ((chernRaise^[r]) F₁))
    (hb₂ : ∀ r : ℕ, HasSubGaussGrowth ((chernRaise^[r]) F₂)) (r₁ r₂ : ℕ) :
    (∫ z : ℂ, conj ((chernRaise^[r₁]) F₁ z) * (chernRaise^[r₂]) F₂ z
        ∂Complex.gaussianPlanarMeasure 1) = if r₁ = r₂ then (r₁.factorial : ℂ) *
      ∫ z : ℂ, conj (F₁ z) * F₂ z ∂Complex.gaussianPlanarMeasure 1 else 0 := by
  induction r₂ generalizing r₁ with
  | zero => cases r₁ with
    | zero => simp
    | succ r₁ =>
      rw [ite_eq_right (Nat.succ_ne_zero r₁), Function.iterate_zero_apply,
        Function.iterate_succ_apply', inner_chernRaise_left_eq_neg_chernLower (hb₁ r₁)
        (by simpa using hb₂ 0)]
      simp only [chernLower_of_differentiableAt (hF₂ _), neg_zero, mul_zero, integral_zero]
  | succ r₂ ih =>
    rw [Function.iterate_succ_apply' chernRaise r₂ F₂,
      inner_chernRaise_eq_neg_chernLower (hb₁ r₁) (hb₂ r₂)]
    cases r₁ with
    | zero =>
      rw [ite_eq_right (Nat.zero_ne_add_one r₂), Function.iterate_zero_apply]
      simp only [chernLower_of_differentiableAt (hF₁ _), neg_zero, map_zero, zero_mul,
        integral_zero]
    | succ r₁ =>
      rw [show (fun z : ℂ ↦ conj (-chernLower ((chernRaise^[r₁ + 1]) F₁) z) * (chernRaise^[r₂])
            F₂ z) = fun z : ℂ ↦ ((r₁ : ℂ) + 1) * (conj ((chernRaise^[r₁]) F₁ z) *
            (chernRaise^[r₂]) F₂ z) from funext fun z ↦ by
          rw [neg_chernLower_iterate_chernRaise_of_differentiable hF₁ r₁ z]; simp [mul_assoc],
        integral_const_mul, ih r₁]
      by_cases hrr : r₁ = r₂ <;> simp [hrr, Nat.factorial_succ]; ring

/-! ### 3. Iterated Laguerre Reproducing Kernel and Monomial Series -/

/-- The `r`-th Landau-level reproducing kernel `K_r(z, w) = r! L_r^0(‖z - w‖²) exp(z w̄)`. -/
def landauKernel (r : ℕ) (z w : ℂ) : ℂ := (r.factorial : ℂ) *
  (((Polynomial.genLaguerre ℝ 0 r).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * Complex.exp (z * conj w)
/-- Unapplied definitional unfolding of `landauKernel`. -/
theorem landauKernel_def (r : ℕ) : landauKernel r = fun z w ↦ (r.factorial : ℂ) *
    (((Polynomial.genLaguerre ℝ 0 r).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
    Complex.exp (z * conj w) := by rfl
/-- Pointwise evaluation of `landauKernel`. -/
@[simp, grind =] theorem landauKernel_apply (r : ℕ) (z w : ℂ) : landauKernel r z w =
    (r.factorial : ℂ) * (((Polynomial.genLaguerre ℝ 0 r).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) *
      Complex.exp (z * conj w) := by rfl
/-- Specialization of `landauKernel` at `r = 0`: `K_0(z, w) = exp(z w̄)`. -/
theorem landauKernel_zero (z w : ℂ) : landauKernel 0 z w = Complex.exp (z * conj w) := by
  simp [landauKernel_apply]
/-- Specialization of `landauKernel` at `r = 1`: `K_1(z, w) = (1 - ‖z - w‖²) exp(z w̄)`. -/
theorem landauKernel_one (z w : ℂ) :
    landauKernel 1 z w = (1 - ((‖z - w‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (z * conj w) := by
  simp [landauKernel_apply, Polynomial.genLaguerre_one]

/-- Hermitian symmetry `conj (K_r(z, w)) = K_r(w, z)`. -/
theorem conj_landauKernel (r : ℕ) (z w : ℂ) : conj (landauKernel r z w) = landauKernel r w z := by
  rw [landauKernel_apply, landauKernel_apply, map_mul, map_mul, map_natCast, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_conj, norm_sub_rev]; ring_nf

private lemma planarWirtingerDeriv_comp_conj {g : ℂ → ℂ} {z : ℂ}
    (hg : DifferentiableAt ℂ g (conj z)) : Complex.planarWirtingerDeriv (fun w ↦ g (conj w)) z =
      0 := by
  simpa [Function.comp_def] using
    Complex.planarWirtingerDeriv_comp_of_differentiableAt_left hg Complex.conjCLE.differentiableAt
private lemma iterate_chernRaise_exp_mul (c : ℂ) (r : ℕ) (w : ℂ) :
    (chernRaise^[r]) (fun ξ : ℂ ↦ Complex.exp (ξ * c)) w =
      (c - conj w) ^ r * Complex.exp (w * c) := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have h1 : DifferentiableAt ℝ (fun ξ : ℂ ↦ (c - conj ξ) ^ r) w :=
      ((differentiableAt_const c).sub Complex.conjCLE.differentiableAt).pow r
    have h2 : DifferentiableAt ℝ (fun ξ : ℂ ↦ Complex.exp (ξ * c)) w :=
      ((differentiable_id (𝕜 := ℂ)).mul_const c).cexp.differentiableAt.restrictScalars ℝ
    rw [Function.iterate_succ_apply', show (chernRaise^[r]) (fun ξ ↦ Complex.exp (ξ * c)) =
        fun ξ ↦ (c - conj ξ) ^ r * Complex.exp (ξ * c) from funext ih, chernRaise_apply,
      planarWirtingerDeriv_mul h1 h2, planarWirtingerDeriv_comp_conj (g := fun u ↦ (c - u) ^ r)
        (by fun_prop), zero_mul, add_zero, Complex.planarWirtingerDeriv_of_hasDerivAt
        (by simpa using ((hasDerivAt_id w).mul_const c).cexp), pow_succ']; ring
private lemma iterate_chernRaise_of_differentiable_sum {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (r : ℕ) (z : ℂ) : (chernRaise^[r]) F z = ∑ j ∈ range (r + 1),
      (r.choose j : ℂ) * (-conj z) ^ (r - j) * iteratedDeriv j F z := by
  induction r generalizing z with
  | zero => simp
  | succ r ih =>
    have hid (j : ℕ) : Differentiable ℂ (iteratedDeriv j F) := iteratedDeriv_eq_iterate (f := F)
      (n := j) ▸ ((hF.contDiff (n := (⊤ : ℕ∞))).iterate_deriv j).differentiable (by simp)
    have hcp (j : ℕ) : DifferentiableAt ℝ (fun w ↦ (r.choose j : ℂ) * (-conj w) ^ (r - j)) z :=
      ((Complex.conjCLE.differentiable.neg).pow (r - j)).const_mul _ z
    have hterm (j : ℕ) : Complex.planarWirtingerDeriv (fun w ↦ (r.choose j : ℂ) * (-conj w) ^
        (r - j) * iteratedDeriv j F w) z = (r.choose j : ℂ) * (-conj z) ^ (r - j) *
        iteratedDeriv (j + 1) F z := by
      rw [planarWirtingerDeriv_mul (hcp j) ((hid j z).restrictScalars ℝ),
        planarWirtingerDeriv_comp_conj (g := fun u ↦ (r.choose j : ℂ) * (-u) ^ (r - j))
          (by fun_prop), zero_mul, add_zero, Complex.planarWirtingerDeriv_of_differentiableAt
          (hid j z), iteratedDeriv_succ]
    rw [Function.iterate_succ_apply', show (chernRaise^[r]) F = _ from funext ih, chernRaise_apply,
      planarWirtingerDeriv_finsetSum (range (r + 1)) _ fun j _ ↦
        (hcp j).fun_mul ((hid j z).restrictScalars ℝ)]
    simp_rw [hterm]
    rw [Finset.sum_range_succ _ r, Finset.sum_range_succ' _ r, Finset.sum_range_succ _ (r + 1),
      Finset.sum_range_succ' _ r, sub_eq_add_neg, neg_mul_eq_neg_mul, mul_add, Finset.mul_sum]
    simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul,
      Nat.choose_zero_right, Nat.sub_zero, iteratedDeriv_zero, Nat.succ_sub_succ]
    have hmid : (∑ j ∈ range r, (r.choose j : ℂ) * (-conj z) ^ (r - j) * iteratedDeriv (j + 1) F
        z) + ∑ j ∈ range r, -conj z * ((r.choose (j + 1) : ℂ) * (-conj z) ^ (r - (j + 1)) *
          iteratedDeriv (j + 1) F z) = ∑ j ∈ range r, ((r + 1).choose (j + 1) : ℂ) *
          (-conj z) ^ (r - j) * iteratedDeriv (j + 1) F z := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show r - j = (r - (j + 1)) + 1 by have := Finset.mem_range.mp hj; omega, pow_succ',
        Nat.choose_succ_succ, Nat.cast_add]; ring
    linear_combination hmid + (by rw [pow_succ']; ring :
      -conj z * ((-conj z) ^ r * F z) = (-conj z) ^ (r + 1) * F z)
private lemma iteratedDeriv_complex_exp (m : ℕ) : iteratedDeriv m Complex.exp = Complex.exp :=
  Nat.rec rfl (fun _ ih ↦ funext fun z ↦ by rw [iteratedDeriv_succ, ih, Complex.deriv_exp]) m
private lemma iterate_chernRaise_of_differentiable_eq_exp_iteratedDeriv {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (r : ℕ) (z : ℂ) : (chernRaise^[r]) F z = Complex.exp (conj z * z) *
      iteratedDeriv r (fun ζ : ℂ ↦ F ζ * Complex.exp (-conj z * ζ)) z := by
  rw [iterate_chernRaise_of_differentiable_sum hF, show (fun ζ : ℂ ↦ F ζ * Complex.exp
      (-conj z * ζ)) = F * (fun ζ ↦ Complex.exp (-conj z * ζ)) from rfl, iteratedDeriv_mul
      (hF.contDiff (n := r)).contDiffAt (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrFun (iteratedDeriv_comp_const_mul (Complex.contDiff_exp (n := r - j)) (-conj z)) z,
    iteratedDeriv_complex_exp]
  linear_combination -(r.choose j : ℂ) * (-conj z) ^ (r - j) * iteratedDeriv j F z *
    (by rw [← Complex.exp_add]; simp : Complex.exp (conj z * z) * Complex.exp (-conj z * z) = 1)
private lemma iteratedDeriv_sub_pow_mul_exp (m r : ℕ) (z w : ℂ) :
    iteratedDeriv m (fun ξ : ℂ ↦ (ξ - z) ^ r * Complex.exp (conj z * ξ)) w =
      ∑ j ∈ range (m + 1), (m.choose j : ℂ) * (r.descFactorial j : ℂ) *
        (w - z) ^ (r - j) * (conj z ^ (m - j) * Complex.exp (conj z * w)) := by
  rw [show (fun ξ : ℂ ↦ (ξ - z) ^ r * Complex.exp (conj z * ξ)) = (fun ξ ↦ (ξ - z) ^ r) *
      (fun ξ ↦ Complex.exp (conj z * ξ)) from rfl, iteratedDeriv_mul (by fun_prop) (by fun_prop)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [congrFun (iteratedDeriv_comp_sub_const j (fun u : ℂ ↦ u ^ r) z) w,
    congrFun (iteratedDeriv_comp_const_mul (Complex.contDiff_exp (n := m - j)) (conj z)) w,
    iteratedDeriv_pow, iteratedDeriv_complex_exp]; ring
private lemma iteratedDeriv_sub_pow_mul_exp_zero (r : ℕ) (w : ℂ) : (r.factorial : ℂ)⁻¹ *
      iteratedDeriv r (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) 0 =
      (((Polynomial.genLaguerre ℝ 0 r).eval (‖w‖ ^ 2) : ℝ) : ℂ) := by
  rw [iteratedDeriv_sub_pow_mul_exp, Finset.mul_sum, ← Finset.sum_range_reflect,
    Polynomial.genLaguerre_def, ← Polynomial.coe_evalRingHom, map_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : r - (r - j) = j := Nat.sub_sub_self hj_le
  have hinv : (r.factorial : ℂ)⁻¹ * ((r.descFactorial (r - j) : ℕ) : ℂ) = (j.factorial : ℂ)⁻¹ := by
    have hn : (j.factorial : ℂ) * (r.descFactorial (r - j) : ℂ) = (r.factorial : ℂ) := by
      exact_mod_cast (by simpa [hsub] using Nat.factorial_mul_descFactorial (Nat.sub_le r j))
    rw [← hn]; field_simp [Nat.cast_ne_zero.mpr j.factorial_ne_zero,
      Nat.cast_ne_zero.mpr r.factorial_ne_zero]
  simp only [Nat.add_sub_cancel, hsub, zero_sub, mul_zero, Complex.exp_zero, mul_one,
    Polynomial.coe_evalRingHom, zero_add, Ring.choose_natCast, Nat.choose_symm hj_le,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_natCast]
  linear_combination ((r.choose j : ℕ) : ℂ) * ((-w) ^ j * conj w ^ j) * hinv +
    ((r.choose j : ℕ) : ℂ) * (j.factorial : ℂ)⁻¹ * (by
      rw [← mul_pow, neg_mul, Complex.mul_conj', neg_eq_neg_one_mul, mul_pow] :
      (-w) ^ j * conj w ^ j = (-1 : ℂ) ^ j * ((‖w‖ : ℂ) ^ 2) ^ j)
private lemma landauKernel_eq_iterate_chernRaise_sub_exp (r : ℕ) (z w : ℂ) : landauKernel r z w =
    (chernRaise^[r]) (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) z := by
  rw [iterate_chernRaise_of_differentiable_eq_exp_iteratedDeriv (by fun_prop)]
  have hshift : (fun ζ : ℂ ↦ ((ζ - w) ^ r * Complex.exp (conj w * ζ)) *
      Complex.exp (-conj z * ζ)) = fun ζ : ℂ ↦ Complex.exp (conj (w - z) * z) *
        (((ζ - z) - (w - z)) ^ r * Complex.exp (conj (w - z) * (ζ - z))) := funext fun ζ ↦ by
    rw [show (ζ - z) - (w - z) = ζ - w by ring, map_sub, mul_left_comm (Complex.exp _),
      mul_assoc ((ζ - w) ^ r), ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
  have hlag := congrArg (fun c : ℂ ↦ (r.factorial : ℂ) * c)
    (iteratedDeriv_sub_pow_mul_exp_zero r (w - z))
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr r.factorial_ne_zero), one_mul] at hlag
  rw [hshift, iteratedDeriv_const_mul _ (by fun_prop), congrFun (iteratedDeriv_comp_sub_const r
      (fun u : ℂ ↦ (u - (w - z)) ^ r * Complex.exp (conj (w - z) * u)) z) z, sub_self, hlag,
    norm_sub_rev, landauKernel_apply, ← mul_assoc, show Complex.exp (conj z * z) *
      Complex.exp (conj (w - z) * z) = Complex.exp (z * conj w) from by
      rw [← Complex.exp_add, map_sub]; congr 1; ring]; ring

/-- Differential Chern-operator formula for the Landau kernel:
`K_r(z, w) = (∇'_z)^r \overline{(∇'_w)^r} e^{z w̄}`. -/
theorem landauKernel_eq_chernRaise_exp (r : ℕ) (z w : ℂ) :
    landauKernel r z w = (chernRaise^[r])
      (fun ζ : ℂ ↦ conj ((chernRaise^[r]) (fun ξ : ℂ ↦ Complex.exp (ξ * conj ζ)) w)) z := by
  rw [show (fun ζ : ℂ ↦ conj ((chernRaise^[r]) (fun ξ : ℂ ↦ Complex.exp (ξ * conj ζ)) w)) =
      fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ) from
      funext fun _ ↦ by simp [iterate_chernRaise_exp_mul, ← Complex.exp_conj],
    landauKernel_eq_iterate_chernRaise_sub_exp]

private lemma fockMonomial_one_apply (k : ℕ) (z : ℂ) :
    Complex.fockMonomial 1 k z = z ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [Complex.fockMonomial_apply, one_pow, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div,
    Complex.ofReal_inv, inv_mul_eq_div]
private lemma conj_iteratedDeriv_sub_pow_mul_exp_zero (r k : ℕ) (z : ℂ) :
    conj (iteratedDeriv k (fun ξ : ℂ ↦ (ξ - z) ^ r * Complex.exp (conj z * ξ)) 0) =
      (chernRaise^[r]) (fun ζ : ℂ ↦ ζ ^ k) z := by
  have hnat (j : ℕ) : (k.choose j : ℂ) * (r.descFactorial j : ℂ) =
      (r.choose j : ℂ) * (k.descFactorial j : ℂ) := by
    exact_mod_cast Nat.mul_left_cancel j.factorial_pos (by
      rw [← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
        ← mul_assoc j.factorial, ← Nat.descFactorial_eq_factorial_mul_choose, mul_comm])
  rw [iteratedDeriv_sub_pow_mul_exp, iterate_chernRaise_of_differentiable_sum (by fun_prop),
    map_sum]
  simp_rw [zero_sub, mul_zero, Complex.exp_zero, mul_one, map_mul, map_pow, map_neg, map_natCast,
    Complex.conj_conj, hnat, iteratedDeriv_pow]
  rw [show (∑ j ∈ range (r + 1), (r.choose j : ℂ) * (-conj z) ^ (r - j) * ((k.descFactorial j : ℂ)
      * z ^ (k - j))) = ∑ j ∈ range (r + 1), (r.choose j : ℂ) * (k.descFactorial j : ℂ) *
      (-conj z) ^ (r - j) * z ^ (k - j) from Finset.sum_congr rfl fun _ _ ↦ by ring]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left k r))) fun j _ hj ↦
    by simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_succ_le (Nat.not_lt.mp
      (Finset.mem_range.not.mp hj)))]).trans (Finset.sum_subset (Finset.range_mono
      (Nat.succ_le_succ (le_max_right k r))) fun j _ hj ↦ by simp [Nat.choose_eq_zero_of_lt
      (Nat.lt_of_succ_le (Nat.not_lt.mp (Finset.mem_range.not.mp hj)))]).symm
private lemma hasSubGaussGrowth_sub_pow_exp (r : ℕ) (z : ℂ) :
    HasSubGaussGrowth (fun ξ : ℂ ↦ (ξ - z) ^ r * Complex.exp (conj z * ξ)) :=
  hasSubGaussGrowth_mul (hasSubGaussGrowth_pow_of (by
    simpa [sub_eq_add_neg] using
      hasSubGaussGrowth_add hasSubGaussGrowth_id (hasSubGaussGrowth_const (-z))) r)
    (hasSubGaussGrowth_exp_conj_mul z)
private lemma integral_conj_mul_pow {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hsg : HasSubGaussGrowth f) (k : ℕ) :
    (∫ ξ : ℂ, conj (f ξ) * ξ ^ k ∂Complex.gaussianPlanarMeasure 1) =
      conj (iteratedDeriv k f 0) := by
  let g := Complex.BargmannFockSpace.ofEntire hf (hasSubGaussGrowth_memLp_two hsg)
  have hsq : ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (∫ ξ : ℂ, conj (f ξ) * ξ ^ k ∂Complex.gaussianPlanarMeasure 1) = ((Real.sqrt
      (k.factorial : ℝ) : ℝ) : ℂ) * conj ⟪Complex.fockMonomial 1 k, g⟫_ℂ from by
    rw [Complex.BargmannFockSpace.inner_eq_integral, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [g, Complex.BargmannFockSpace.ofEntire_apply, fockMonomial_one_apply, map_mul,
      map_div₀, Complex.conj_conj, Complex.conj_ofReal]; field_simp [hsq],
    Complex.BargmannFockSpace.inner_fockMonomial_left, one_pow, one_mul,
    Complex.BargmannFockSpace.coe_ofEntire, map_div₀, Complex.conj_ofReal, mul_div_cancel₀ _ hsq]
private lemma integral_conj_sub_pow_exp_mul_fockMonomial (r k : ℕ) (z : ℂ) :
    (∫ w : ℂ, conj ((w - z) ^ r * Complex.exp (conj z * w)) * Complex.fockMonomial 1 k w
        ∂Complex.gaussianPlanarMeasure 1) = (chernRaise^[r]) (Complex.fockMonomial 1 k) z := by
  have hsq : ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (fun w : ℂ ↦ conj ((w - z) ^ r * Complex.exp (conj z * w)) * Complex.fockMonomial 1 k w)
      = fun w ↦ ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹ * (conj ((w - z) ^ r * Complex.exp
        (conj z * w)) * w ^ k) from funext fun w ↦ by rw [fockMonomial_one_apply]; ring,
    integral_const_mul, integral_conj_mul_pow (by fun_prop) (hasSubGaussGrowth_sub_pow_exp r z) k,
    conj_iteratedDeriv_sub_pow_mul_exp_zero, show (fun ζ : ℂ ↦ ζ ^ k) = fun ζ ↦ ((Real.sqrt
      (k.factorial : ℝ) : ℝ) : ℂ) * Complex.fockMonomial 1 k ζ from funext fun ζ ↦ by
      rw [fockMonomial_one_apply, mul_div_cancel₀ _ hsq], iterate_chernRaise_const_mul
      ((Complex.fockMonomial 1 k).differentiable.contDiff.restrict_scalars ℝ),
    inv_mul_cancel_left₀ hsq]
private lemma integral_conj_sub_pow_exp_mul_sub_pow_exp (r : ℕ) (z w : ℂ) :
    (∫ ξ : ℂ, conj ((ξ - z) ^ r * Complex.exp (conj z * ξ)) *
        ((ξ - w) ^ r * Complex.exp (conj w * ξ)) ∂Complex.gaussianPlanarMeasure 1) =
      landauKernel r z w := by
  let H : ℂ → ℂ := fun ξ ↦ (ξ - (z - w)) ^ r * Complex.exp (conj (z - w) * ξ)
  have hid : (fun ξ : ℂ ↦ ((1 / Real.pi * Real.exp (-1 * ‖ξ + w‖ ^ 2)) : ℝ) •
      (conj (((ξ + w) - z) ^ r * Complex.exp (conj z * (ξ + w))) *
        (((ξ + w) - w) ^ r * Complex.exp (conj w * (ξ + w))))) = fun ξ : ℂ ↦ Complex.exp
        (z * conj w) * (((1 / Real.pi * Real.exp (-1 * ‖ξ‖ ^ 2)) : ℝ) • (conj (H ξ) * ξ ^ r)) :=
    funext fun ξ ↦ by
      simp only [H, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, one_div,
        Complex.ofReal_exp, Complex.ofReal_neg, neg_one_mul, map_mul, map_pow, map_add,
        ← Complex.exp_conj, Complex.conj_conj, add_sub_cancel_right,
        show (ξ + w) - z = ξ - (z - w) by ring]
      have hexp : Complex.exp (-((‖ξ + w‖ ^ 2 : ℝ) : ℂ)) * Complex.exp (z * (conj ξ + conj w)) *
          Complex.exp (conj w * (ξ + w)) = Complex.exp (z * conj w) * (Complex.exp
            (-((‖ξ‖ ^ 2 : ℝ) : ℂ)) * Complex.exp ((z - w) * conj ξ)) := by
        simp only [← Complex.exp_add]; congr 1; push_cast; simp only [← Complex.mul_conj', map_add]
        ring
      linear_combination (Real.pi : ℂ)⁻¹ * (conj (ξ - (z - w)) ^ r * ξ ^ r) * hexp
  rw [Complex.integral_gaussianPlanarMeasure zero_le_one,
    ← MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℂ)) _ w, hid,
    integral_const_mul, ← Complex.integral_gaussianPlanarMeasure zero_le_one,
    integral_conj_mul_pow (by fun_prop) (hasSubGaussGrowth_sub_pow_exp r (z - w)) r,
    ← mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr r.factorial_ne_zero) (iteratedDeriv r H 0),
    map_mul, map_natCast, iteratedDeriv_sub_pow_mul_exp_zero, Complex.conj_ofReal,
    landauKernel_apply, norm_sub_rev]; ring

/-- Series expansion of `landauKernel r z w` over the raised Bargmann–Fock monomials. -/
theorem hasSum_chernRaise_fockMonomial_eq_landauKernel (r : ℕ) (z w : ℂ) :
    HasSum (fun k : ℕ ↦
      ((chernRaise^[r]) (fun ζ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) z) *
        conj ((chernRaise^[r]) (fun ξ ↦ ξ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) w))
      (landauKernel r z w) := by
  let g (u : ℂ) := Complex.BargmannFockSpace.ofEntire (by fun_prop)
    (hasSubGaussGrowth_memLp_two (hasSubGaussGrowth_sub_pow_exp r u))
  have hterm (u : ℂ) (k : ℕ) : ⟪g u, Complex.fockMonomialBasis 1 k⟫_ℂ =
      (chernRaise^[r]) (fun ζ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) u := by
    rw [Complex.BargmannFockSpace.inner_eq_integral, congrFun Complex.coe_fockMonomialBasis k,
      show (fun ζ : ℂ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
        Complex.fockMonomial 1 k from funext fun ζ ↦ (fockMonomial_one_apply k ζ).symm]
    simpa [g] using integral_conj_sub_pow_exp_mul_fockMonomial r k u
  refine (by rw [Complex.BargmannFockSpace.inner_eq_integral]; simpa [g] using
    integral_conj_sub_pow_exp_mul_sub_pow_exp r z w : ⟪g z, g w⟫_ℂ = landauKernel r z w) ▸
    ((Complex.fockMonomialBasis 1).hasSum_inner_mul_inner (g z) (g w)).congr_fun fun k ↦ by
    rw [hterm z k, ← inner_conj_symm, hterm w k]

/-- `tsum` form of the Fock-monomial expansion of `landauKernel r z w`. -/
theorem landauKernel_eq_tsum (r : ℕ) (z w : ℂ) : (∑' k : ℕ, ((chernRaise^[r]) (fun ζ ↦ ζ ^ k /
    ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) z) * conj ((chernRaise^[r]) (fun ξ ↦ ξ ^ k /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) w)) = landauKernel r z w :=
  (hasSum_chernRaise_fockMonomial_eq_landauKernel r z w).tsum_eq

/-- Bridge between the Weyl–Heisenberg correlation kernel `weylHeisenbergKernel (hermiteFunLp r)`
and `landauKernel r`. -/
theorem mul_weylHeisenbergKernel_hermiteFunLp_eq_landauKernel (r : ℕ) (z w : ℂ) :
    (r.factorial : ℂ) * weylHeisenbergKernel (hermiteFunLp r) z w =
      Complex.exp (Complex.I * ((z.re * z.im - w.re * w.im : ℝ) : ℂ)) *
        ((Real.exp (-(‖z‖ ^ 2 + ‖w‖ ^ 2) / 2) : ℝ) : ℂ) * landauKernel r z w := by
  rw [weylHeisenbergKernel_hermiteFunLp, landauKernel_apply]; ring

/-! ### 4. Polyanalytic Functions and Orthonormal Landau Basis -/

/-- A planar function `f : ℂ → ℂ` is polyanalytic of order `n` (`∂_{\bar z}^n f = 0`) if it is
`C^n` over `ℝ` and annihilated by `chernLower^[n]`. -/
def IsPolyanalytic (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ContDiff ℝ n f ∧ ∀ z : ℂ, (chernLower^[n]) f z = 0
/-- Unapplied definitional unfolding of `IsPolyanalytic`. -/
theorem isPolyanalytic_def (n : ℕ) (f : ℂ → ℂ) :
    IsPolyanalytic n f = (ContDiff ℝ n f ∧ ∀ z : ℂ, (chernLower^[n]) f z = 0) := by rfl
/-- Characterization of `IsPolyanalytic`. -/
@[simp, grind =] theorem isPolyanalytic_iff (n : ℕ) (f : ℂ → ℂ) :
    IsPolyanalytic n f ↔ ContDiff ℝ n f ∧ ∀ z : ℂ, (chernLower^[n]) f z = 0 := by rfl
/-- Polyanalyticity of order `0` is equivalent to vanishing everywhere (`f = 0`). -/
theorem isPolyanalytic_zero_iff (f : ℂ → ℂ) : IsPolyanalytic 0 f ↔ f = 0 :=
  ⟨fun ⟨_, hz⟩ ↦ funext hz, fun h ↦ h ▸ ⟨contDiff_zero.mpr continuous_zero, fun _ ↦ rfl⟩⟩
/-- Polyanalyticity of order `1` is equivalent to entire holomorphicity `Differentiable ℂ f`. -/
theorem isPolyanalytic_one_iff_differentiable (f : ℂ → ℂ) :
    IsPolyanalytic 1 f ↔ Differentiable ℂ f :=
  ⟨fun ⟨hC, hz⟩ z ↦ (Complex.differentiableAt_iff_planarWirtingerDerivBar_eq_zero
      (hC.differentiable one_ne_zero z)).mpr (by simpa [chernLower_apply] using hz z),
    fun hf ↦ ⟨(hf.contDiff (n := 1)).restrict_scalars ℝ,
      fun z ↦ by simpa using chernLower_of_differentiableAt (hf z)⟩⟩

private lemma iterate_chernLower_const_mul {f : ℂ → ℂ} {n : ℕ} (hf : ContDiff ℝ n f) (c : ℂ)
    (z : ℂ) : (chernLower^[n]) (fun w ↦ c * f w) z = c * (chernLower^[n]) f z := by
  induction n generalizing f z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, show chernLower (fun w ↦ c * f w)
        = fun w ↦ c * chernLower f w from funext fun w ↦
        chernLower_const_mul c ((hf.differentiable (by simp)) w),
      ih (contDiff_chernLower_of_contDiff (m := (n : ℕ∞)) (by simpa using hf))]
private lemma iterate_chernLower_add {f₁ f₂ : ℂ → ℂ} {n : ℕ}
    (h₁ : ContDiff ℝ n f₁) (h₂ : ContDiff ℝ n f₂) (z : ℂ) :
    (chernLower^[n]) (fun w ↦ f₁ w + f₂ w) z = (chernLower^[n]) f₁ z + (chernLower^[n]) f₂ z := by
  induction n generalizing f₁ f₂ z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      show chernLower (fun w ↦ f₁ w + f₂ w) = fun w ↦ chernLower f₁ w + chernLower f₂ w from
        _root_.funext fun w ↦ by
          simpa [chernLower_apply] using Complex.planarWirtingerDerivBar_add
            ((h₁.differentiable (by simp)) w) ((h₂.differentiable (by simp)) w),
      ih (contDiff_chernLower_of_contDiff (m := (n : ℕ∞)) (by simpa using h₁))
        (contDiff_chernLower_of_contDiff (m := (n : ℕ∞)) (by simpa using h₂))]
private lemma iterate_chernLower_zero (n : ℕ) (z : ℂ) :
    (chernLower^[n]) (fun _ : ℂ ↦ (0 : ℂ)) z = 0 :=
  Nat.rec (fun _ ↦ rfl) (fun n ih _ ↦ by
    rw [Function.iterate_succ_apply', show (chernLower^[n]) (fun _ : ℂ ↦ (0 : ℂ)) = 0 from
      funext ih, chernLower_apply, Complex.planarWirtingerDerivBar_zero]) n z

/-- Every `r`-th Landau-level function `(∇'_z)^r F` for entire `F` is polyanalytic of order
`r + 1`. -/
theorem isPolyanalytic_iterate_chernRaise_of_differentiable {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (r : ℕ) : IsPolyanalytic (r + 1) ((chernRaise^[r]) F) := by
  refine ⟨(contDiff_iterate_chernRaise_of_differentiable hF r).of_le (by simp), fun z ↦ ?_⟩
  induction r generalizing z with
  | zero => simpa using chernLower_of_differentiableAt (hF z)
  | succ r ih =>
    rw [Function.iterate_succ_apply, chernLower_iterate_chernRaise_eq hF r,
      iterate_chernLower_const_mul ((contDiff_iterate_chernRaise_of_differentiable hF r).of_le
        (by simp)), ih z, mul_zero]
private lemma isPolyanalytic_of_le {m n : ℕ} (hmn : m ≤ n) {f : ℂ → ℂ}
    (hs : ContDiff ℝ n f) (hp : IsPolyanalytic m f) : IsPolyanalytic n f :=
  let ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hmn
  ⟨hs, fun z ↦ by rw [hk, Function.iterate_add_apply, funext hp.2, iterate_chernLower_zero]⟩
private lemma isPolyanalytic_finsetSum {ι : Type*} (s : Finset ι) (n : ℕ) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, IsPolyanalytic n (f i)) : IsPolyanalytic n (fun z ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨contDiff_const, iterate_chernLower_zero n⟩
  | @insert a s has ih =>
    have ha := hf a (Finset.mem_insert_self a s)
    have hs := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert has]
    exact ⟨ha.1.add hs.1, fun z ↦ by rw [iterate_chernLower_add ha.1 hs.1, ha.2 z, hs.2 z]; simp⟩

/-- Normalized Landau basis function `φ_{r, k}(z) = (r!)^{-1/2} (∇'_z)^r (z^k / √(k!))`. -/
def landauBasisFun (r k : ℕ) (z : ℂ) : ℂ :=
  ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
    (chernRaise^[r]) (fun ζ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) z
/-- Unapplied definitional unfolding of `landauBasisFun`. -/
theorem landauBasisFun_def (r k : ℕ) :
    landauBasisFun r k = fun z ↦ ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
      (chernRaise^[r]) (fun ζ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) z := by rfl
/-- Pointwise evaluation of `landauBasisFun`. -/
@[simp, grind =] theorem landauBasisFun_apply (r k : ℕ) (z : ℂ) :
    landauBasisFun r k z = ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
      (chernRaise^[r]) (fun ζ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) z := by rfl
/-- Explicit formula for the first-Landau-level basis function `φ_{1, k}(z)`. -/
theorem landauBasisFun_one_apply (k : ℕ) (z : ℂ) :
    landauBasisFun 1 k z =
      ((k : ℂ) * z ^ (k - 1) - conj z * z ^ k) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [landauBasisFun_apply, Nat.factorial_one, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one,
    inv_one, one_mul, Function.iterate_one, show (fun ζ : ℂ ↦ ζ ^ k /
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) = fun w ↦ ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)⁻¹
      * (fun ζ : ℂ ↦ ζ ^ k) w from funext fun _ ↦ div_eq_inv_mul _ _, chernRaise_const_mul _
      ((by fun_prop : Differentiable ℂ fun w : ℂ ↦ w ^ k).restrictScalars ℝ z), chernRaise_pow]
  ring

private lemma hasSubGaussGrowth_iterate_chernRaise_of_entire {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hiter : ∀ j, HasSubGaussGrowth (iteratedDeriv j F)) (r : ℕ) :
    HasSubGaussGrowth ((chernRaise^[r]) F) := by
  rw [show (chernRaise^[r]) F = fun z ↦ ∑ j ∈ range (r + 1), ((r.choose j : ℂ) *
      (-1 : ℂ) ^ (r - j)) * (conj z ^ (r - j) * iteratedDeriv j F z) from funext fun z ↦ by
    rw [iterate_chernRaise_of_differentiable_sum hF]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_eq_neg_one_mul, mul_pow]; ring]
  exact hasSubGaussGrowth_finsetSum _ _ fun j _ ↦ hasSubGaussGrowth_mul (hasSubGaussGrowth_const _)
    (hasSubGaussGrowth_mul (hasSubGaussGrowth_pow_of (hasSubGaussGrowth_conj hasSubGaussGrowth_id)
      (r - j)) (hiter j))
private lemma hasSubGaussGrowth_iterate_chernRaise_fockMonomial (r k : ℕ) :
    HasSubGaussGrowth ((chernRaise^[r])
      (fun ζ : ℂ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))) :=
  hasSubGaussGrowth_iterate_chernRaise_of_entire (by fun_prop) (fun j ↦ by
    rw [show iteratedDeriv j (fun ζ : ℂ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
        fun ζ ↦ ((k.descFactorial j : ℂ) / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) *
          ζ ^ (k - j) from funext fun ζ ↦ by rw [iteratedDeriv_div_const, iteratedDeriv_pow]; ring]
    exact hasSubGaussGrowth_mul (hasSubGaussGrowth_const _)
      (hasSubGaussGrowth_pow_of hasSubGaussGrowth_id _)) r

/-- Every Landau basis function `landauBasisFun r k` belongs to `L²(ℂ, μ₁)`. -/
theorem memLp_two_landauBasisFun (r k : ℕ) :
    MemLp (landauBasisFun r k) 2 (Complex.gaussianPlanarMeasure 1) :=
  landauBasisFun_def r k ▸ hasSubGaussGrowth_memLp_two (hasSubGaussGrowth_mul
    (hasSubGaussGrowth_const _) (hasSubGaussGrowth_iterate_chernRaise_fockMonomial r k))
/-- The `(r, k)`-th normalized Landau basis element in
`Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)`. -/
def landauBasisLp (r k : ℕ) : Lp ℂ 2 (Complex.gaussianPlanarMeasure 1) :=
  (memLp_two_landauBasisFun r k).toLp (landauBasisFun r k)
/-- Unapplied definitional unfolding of `landauBasisLp`. -/
theorem landauBasisLp_def (r k : ℕ) :
    landauBasisLp r k = (memLp_two_landauBasisFun r k).toLp (landauBasisFun r k) := by rfl
/-- Almost-everywhere representative of `landauBasisLp r k`. -/
theorem coeFn_landauBasisLp (r k : ℕ) :
    (⇑(landauBasisLp r k) : ℂ → ℂ) =ᵐ[Complex.gaussianPlanarMeasure 1] landauBasisFun r k :=
  (memLp_two_landauBasisFun r k).coeFn_toLp

/-- Orthonormality of the normalized Landau basis `landauBasisLp` in
`Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)`. -/
theorem orthonormal_landauBasisLp :
    Orthonormal ℂ (fun p : ℕ × ℕ ↦ landauBasisLp p.1 p.2) := by
  rw [orthonormal_iff_ite]; intro ⟨r₁, k₁⟩ ⟨r₂, k₂⟩
  have hF (k : ℕ) : (fun ζ : ℂ ↦ ζ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
      Complex.fockMonomial 1 k := funext fun ζ ↦ (fockMonomial_one_apply k ζ).symm
  have hinner : ⟪landauBasisLp r₁ k₁, landauBasisLp r₂ k₂⟫_ℂ =
      (((Real.sqrt (r₁.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
        ((Real.sqrt (r₂.factorial : ℝ) : ℝ) : ℂ)⁻¹) *
        ∫ z : ℂ, conj ((chernRaise^[r₁]) (Complex.fockMonomial 1 k₁) z) *
          (chernRaise^[r₂]) (Complex.fockMonomial 1 k₂) z ∂Complex.gaussianPlanarMeasure 1 := by
    rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [coeFn_landauBasisLp r₁ k₁, coeFn_landauBasisLp r₂ k₂] with z h1 h2
    simp only [h1, h2, RCLike.inner_apply, landauBasisFun_apply, hF, map_mul, map_inv₀,
      Complex.conj_ofReal]; ring
  rw [hinner, integral_conj_iterate_chernRaise (Complex.fockMonomial 1 k₁).differentiable
    (Complex.fockMonomial 1 k₂).differentiable
    (fun r ↦ hF k₁ ▸ hasSubGaussGrowth_iterate_chernRaise_fockMonomial r k₁)
    (fun r ↦ hF k₂ ▸ hasSubGaussGrowth_iterate_chernRaise_fockMonomial r k₂)]
  by_cases hrr : r₁ = r₂
  · subst hrr; rw [ite_eq_left rfl, ← Complex.BargmannFockSpace.inner_eq_integral,
      orthonormal_iff_ite.mp Complex.orthonormal_fockMonomial k₁ k₂, ← mul_assoc, ← mul_inv,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr r₁.factorial_ne_zero), one_mul]
    by_cases hkk : k₁ = k₂ <;> simp [hkk]
  · simp [hrr]

/-! ### 5. Landau Eigenspaces and Vasilevski Orthogonal Decomposition -/

/-- The `r`-th Landau-level eigenspace `𝓕_2^r(ℂ)` in `L²(ℂ, μ₁)`, defined as the closed linear
span of the orthonormal Landau basis `{landauBasisLp r k | k : ℕ}`. -/
def landauSubmodule (r : ℕ) : Submodule ℂ (Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)) :=
  (Submodule.span ℂ (Set.range (landauBasisLp r))).topologicalClosure
/-- Unapplied definitional unfolding of `landauSubmodule`. -/
theorem landauSubmodule_def (r : ℕ) : landauSubmodule r =
    (Submodule.span ℂ (Set.range (landauBasisLp r))).topologicalClosure := by rfl
/-- Each Landau subspace `landauSubmodule r` is closed in `L²(ℂ, μ₁)`. -/
theorem isClosed_landauSubmodule (r : ℕ) :
    IsClosed (landauSubmodule r : Set (Lp ℂ 2 (Complex.gaussianPlanarMeasure 1))) :=
  Submodule.isClosed_topologicalClosure _
/-- Orthogonal projection instance onto the closed Landau subspace `landauSubmodule r`. -/
instance instHasOrthogonalProjectionLandauSubmodule (r : ℕ) :
    (landauSubmodule r).HasOrthogonalProjection :=
  have := (isClosed_landauSubmodule r).completeSpace_coe; .ofCompleteSpace _
/-- Every Landau basis vector `landauBasisLp r k` lies in `landauSubmodule r`. -/
theorem landauBasisLp_mem_landauSubmodule (r k : ℕ) : landauBasisLp r k ∈ landauSubmodule r :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)

private lemma landauBasisLp_zero_eq_toLp_fockMonomial (k : ℕ) :
    landauBasisLp 0 k = Complex.BargmannFockSpace.toLp 1 (Complex.fockMonomial 1 k) :=
  Lp.ext <| (coeFn_landauBasisLp 0 k).mp <| (Complex.BargmannFockSpace.coeFn_ae_eq
    (Complex.fockMonomial 1 k)).mono fun _ h2 h1 ↦ by simp [h1, h2, div_eq_inv_mul]

/-- The `0`-th Landau level `landauSubmodule 0` coincides with the Bargmann–Fock subspace
`Complex.bargmannFockSubmodule 1`. -/
theorem landauSubmodule_zero_eq_bargmannFockSubmodule :
    landauSubmodule 0 = Complex.bargmannFockSubmodule 1 := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Complex.isClosed_bargmannFockSubmodule zero_lt_one)) fun u hu ↦ ?_
  · rintro _ ⟨k, rfl⟩
    rw [landauBasisLp_zero_eq_toLp_fockMonomial]; exact (Complex.fockMonomial 1 k).2
  · let f : Complex.BargmannFockSpace 1 := ⟨u, hu⟩
    have hf_mem : f ∈ closure (Submodule.span ℂ (Set.range (Complex.fockMonomial 1)) :
        Set (Complex.BargmannFockSpace 1)) := by
      rw [← Submodule.topologicalClosure_coe, Submodule.topologicalClosure_eq_top_iff.mpr
        (Complex.orthogonal_span_fockMonomial_eq_bot (α := 1))]; trivial
    obtain ⟨v, hv_mem, hv_lim⟩ := mem_closure_iff_seq_limit.mp hf_mem
    have hspan (x : Complex.BargmannFockSpace 1)
        (hx : x ∈ Submodule.span ℂ (Set.range (Complex.fockMonomial 1))) :
        Complex.BargmannFockSpace.toLp 1 x ∈ Submodule.span ℂ (Set.range (landauBasisLp 0)) :=
      Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ hk ▸ landauBasisLp_zero_eq_toLp_fockMonomial k ▸
          Submodule.subset_span ⟨k, rfl⟩) (by simp)
        (fun _ _ _ _ ha hb ↦ by
          rw [Complex.BargmannFockSpace.toLp_add]; exact Submodule.add_mem _ ha hb)
        (fun a _ _ hb ↦ by
          rw [Complex.BargmannFockSpace.toLp_smul]; exact Submodule.smul_mem _ a hb) hx
    rw [landauSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ Complex.BargmannFockSpace.toLp 1 (v n),
      fun n ↦ hspan (v n) (hv_mem n), (continuous_subtype_val.tendsto f).comp hv_lim⟩

private lemma coeFn_finsetSum_lp {ι : Type*} (s : Finset ι)
    (u : ι → Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)) :
    (⇑(∑ i ∈ s, u i) : ℂ → ℂ) =ᵐ[Complex.gaussianPlanarMeasure 1]
      fun z ↦ ∑ i ∈ s, (u i : ℂ → ℂ) z := by
  classical
  refine Finset.induction_on s (ae_of_all _ fun _ ↦ by simp) fun a s has ih ↦ ?_
  simp_rw [Finset.sum_insert has]
  filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with z h1 h2; rw [h1, Pi.add_apply, h2]
private lemma iterate_chernRaise_fockMonomial_one (r k : ℕ) (z : ℂ) :
    ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)⁻¹ *
      (chernRaise^[r]) (Complex.fockMonomial 1 k) z = landauBasisFun r k z := by
  rw [landauBasisFun_apply, show (⇑(Complex.fockMonomial 1 k) : ℂ → ℂ) = _ from
    funext (fockMonomial_one_apply k)]
private lemma sum_landauBasisFun_eq_iterate_chernRaise {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → ℕ) (r : ℕ) :
    (fun w ↦ ∑ i ∈ s, c i * landauBasisFun r (k i) w) = (chernRaise^[r]) (fun w ↦
      ∑ i ∈ s, (c i * ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)⁻¹) *
        Complex.fockMonomial 1 (k i) w) := funext fun w ↦ by
  rw [iterate_chernRaise_finsetSum s _ fun i _ ↦
      ((Complex.fockMonomial 1 (k i)).differentiable.const_mul _).contDiff.restrict_scalars ℝ]
  exact (Finset.sum_congr rfl fun i _ ↦ by rw [iterate_chernRaise_const_mul
    ((Complex.fockMonomial 1 (k i)).differentiable.contDiff.restrict_scalars ℝ),
    mul_assoc, iterate_chernRaise_fockMonomial_one]).symm

/-- Every element `u` of `landauSubmodule r` is almost everywhere equal to `(chernRaise^[r]) F`
for an entire function `F` in `L²(ℂ, μ₁)`. -/
theorem exists_entire_coeFn_ae_eq_of_mem_landauSubmodule {r : ℕ}
    {u : Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)} (hu : u ∈ landauSubmodule r) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ MemLp F 2 (Complex.gaussianPlanarMeasure 1) ∧
      (⇑u : ℂ → ℂ) =ᵐ[Complex.gaussianPlanarMeasure 1] (chernRaise^[r]) F := by
  rw [landauSubmodule_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hu
  obtain ⟨u_seq, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hu
  choose c hc using fun n ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hu_mem n)
  let v (n : ℕ) : Complex.BargmannFockSpace 1 := (c n).sum fun k a ↦ a • Complex.fockMonomial 1 k
  have hv_norm (m n : ℕ) : ‖v m - v n‖ = ‖u_seq m - u_seq n‖ := by
    let s := (c m).support ∪ (c n).support
    have horth : Orthonormal ℂ (landauBasisLp r) :=
      orthonormal_landauBasisLp.comp (Prod.mk r) fun _ _ h ↦ (Prod.mk.inj h).2
    have hsub {E : Type} [AddCommGroup E] [Module ℂ E] (g : ℕ → E) :
        (c m).sum (fun k a ↦ a • g k) - (c n).sum (fun k a ↦ a • g k) =
          ∑ k ∈ s, (c m k - c n k) • g k := by
      rw [Finsupp.sum_of_support_subset (c m) subset_union_left (fun k a ↦ a • g k)
          fun _ _ ↦ zero_smul _ _, Finsupp.sum_of_support_subset (c n) subset_union_right
          (fun k a ↦ a • g k) fun _ _ ↦ zero_smul _ _, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ (sub_smul _ _ _).symm
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    dsimp only [v]; rw [← hc m, ← hc n, hsub (Complex.fockMonomial 1), hsub (landauBasisLp r)]
    simp only [← inner_self_eq_norm_sq (𝕜 := ℂ),
      (Complex.orthonormal_fockMonomial (α := 1)).inner_sum, horth.inner_sum]
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (show CauchySeq v from
    Metric.cauchySeq_iff.mpr fun ε hε ↦
      let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu_lim.cauchySeq ε hε
      ⟨N, fun m hm n hn ↦ by simpa [dist_eq_norm, hv_norm] using hN m hm n hn⟩)
  let cr : ℂ := ((Real.sqrt (r.factorial : ℝ) : ℝ) : ℂ)⁻¹
  let F : ℂ → ℂ := fun z ↦ cr * (g : ℂ → ℂ) z
  let F_seq (n : ℕ) (z : ℂ) : ℂ := cr * (v n : ℂ → ℂ) z
  have hF_diff : Differentiable ℂ F := g.differentiable.const_mul cr
  have hFn_diff (n : ℕ) : Differentiable ℂ (F_seq n) := (v n).differentiable.const_mul cr
  have hu_ae (n : ℕ) : (⇑(u_seq n) : ℂ → ℂ) =ᵐ[Complex.gaussianPlanarMeasure 1]
      (chernRaise^[r]) (F_seq n) := by
    have hsum (s : Finset ℕ) (w : ℂ) : ((∑ k ∈ s, c n k • Complex.fockMonomial 1 k :
        Complex.BargmannFockSpace 1) : ℂ → ℂ) w = ∑ k ∈ s, c n k * Complex.fockMonomial 1 k w :=
      Finset.induction_on s (by simp [RKHS.coe_zero]) fun a s has ih ↦ by
        simp [Finset.sum_insert has, RKHS.coe_add, RKHS.coe_smul, ih]
    rw [← hc n, Finsupp.sum, show F_seq n = fun w ↦ ∑ k ∈ (c n).support,
        (c n k * cr) * Complex.fockMonomial 1 k w from funext fun w ↦ by
        dsimp only [F_seq, v]; rw [Finsupp.sum, hsum _ w, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring, ← sum_landauBasisFun_eq_iterate_chernRaise]
    have hterm : ∀ᵐ z ∂Complex.gaussianPlanarMeasure 1, ∀ k ∈ (c n).support,
        (⇑(c n k • landauBasisLp r k) : ℂ → ℂ) z = c n k * landauBasisFun r k z :=
      (eventually_all_finset (c n).support).2 fun k _ ↦ (Lp.coeFn_smul (c n k)
        (landauBasisLp r k)).mp ((coeFn_landauBasisLp r k).mono fun z h2 h1 ↦ by simp [h1, h2])
    filter_upwards [coeFn_finsetSum_lp (c n).support _, hterm] with z hz1 hz2
    rw [hz1]; exact Finset.sum_congr rfl fun k hk ↦ hz2 k hk
  have hloc (j : ℕ) : TendstoLocallyUniformlyOn (fun n z ↦ iteratedDeriv j (F_seq n) z)
      (iteratedDeriv j F) atTop Set.univ := by
    induction j with
    | zero =>
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ]; intro K _ hK
      obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuousOn_id
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hlim : Tendsto (fun n ↦ ‖cr‖ * Real.exp (1 / 2 * R ^ 2) * ‖v n - g‖) atTop (𝓝 0) :=
        by simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hg).const_mul _
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn z hz
      simp only [iteratedDeriv_zero, dist_eq_norm]
      refine lt_of_le_of_lt (show ‖F z - F_seq n z‖ ≤
          ‖cr‖ * Real.exp (1 / 2 * R ^ 2) * ‖v n - g‖ from ?_) hn
      rw [show F z - F_seq n z = cr * (g - v n : Complex.BargmannFockSpace 1) z from by
          dsimp only [F, F_seq]; rw [RKHS.coe_sub, Pi.sub_apply]; ring, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (((Complex.BargmannFockSpace.norm_apply_le _ z).trans_eq
        (by rw [norm_sub_rev])).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (hR z hz) 2)
          (by norm_num))) (norm_nonneg _))) (norm_nonneg cr)
    | succ j ih =>
      simp only [iteratedDeriv_succ]; exact ih.deriv (Eventually.of_forall fun n ↦ by
        rw [iteratedDeriv_eq_iterate]; exact (((hFn_diff n).contDiff
          (n := (⊤ : ℕ∞))).iterate_deriv j).differentiable (by simp) |>.differentiableOn)
        isOpen_univ
  have hpt (z : ℂ) : Tendsto (fun n ↦ (chernRaise^[r]) (F_seq n) z) atTop
      (𝓝 ((chernRaise^[r]) F z)) := by
    simp_rw [iterate_chernRaise_of_differentiable_sum (hFn_diff _),
      iterate_chernRaise_of_differentiable_sum hF_diff]
    exact tendsto_finsetSum _ fun j _ ↦ ((hloc j).tendsto_at (Set.mem_univ z)).const_mul _
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hu_lim).exists_seq_tendsto_ae
  refine ⟨F, hF_diff, g.memLp.const_mul cr, ?_⟩
  filter_upwards [hns_ae, ae_all_iff.2 hu_ae] with z hz hzu
  exact tendsto_nhds_unique hz (((hpt z).comp hns.tendsto_atTop).congr fun n ↦ (hzu (ns n)).symm)

/-- Finite linear combinations of `landauBasisFun r` are eigenfunctions of `landauOp` with
eigenvalue `r`. -/
theorem landauOp_sum_landauBasisFun {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℕ)
    (r : ℕ) (z : ℂ) : landauOp (fun w ↦ ∑ i ∈ s, c i * landauBasisFun r (k i) w) z =
      (r : ℂ) * ∑ i ∈ s, c i * landauBasisFun r (k i) z := by
  rw [sum_landauBasisFun_eq_iterate_chernRaise s c k r,
    landauOp_iterate_chernRaise_of_differentiable (Differentiable.fun_sum fun i _ ↦
      (Complex.fockMonomial 1 (k i)).differentiable.const_mul _),
    ← sum_landauBasisFun_eq_iterate_chernRaise s c k r]
/-- Finite linear combinations of `landauBasisFun r` are polyanalytic of order `r + 1`. -/
theorem isPolyanalytic_sum_landauBasisFun {ι : Type*} (s : Finset ι) (c : ι → ℂ) (k : ι → ℕ)
    (r : ℕ) : IsPolyanalytic (r + 1) (fun w ↦ ∑ i ∈ s, c i * landauBasisFun r (k i) w) := by
  rw [sum_landauBasisFun_eq_iterate_chernRaise s c k r]
  exact isPolyanalytic_iterate_chernRaise_of_differentiable
    (Differentiable.fun_sum fun i _ ↦ (Complex.fockMonomial 1 (k i)).differentiable.const_mul _) r

/-- The Fock space `𝐅^n(ℂ)` of polyanalytic functions of order `n` in `L²(ℂ, μ₁)`, defined as the
closed linear span of `{landauBasisLp r k | r < n, k : ℕ}`. -/
def polyanalyticFockSubmodule (n : ℕ) :
    Submodule ℂ (Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)) :=
  (Submodule.span ℂ {u | ∃ r < n, ∃ k : ℕ, u = landauBasisLp r k}).topologicalClosure
/-- Unapplied definitional unfolding of `polyanalyticFockSubmodule`. -/
theorem polyanalyticFockSubmodule_def (n : ℕ) : polyanalyticFockSubmodule n =
    (Submodule.span ℂ {u | ∃ r < n, ∃ k : ℕ, u = landauBasisLp r k}).topologicalClosure := by rfl
/-- Each polyanalytic Fock space `polyanalyticFockSubmodule n` is closed in `L²(ℂ, μ₁)`. -/
theorem isClosed_polyanalyticFockSubmodule (n : ℕ) :
    IsClosed (polyanalyticFockSubmodule n : Set (Lp ℂ 2 (Complex.gaussianPlanarMeasure 1))) :=
  Submodule.isClosed_topologicalClosure _
/-- Orthogonal projection instance onto `polyanalyticFockSubmodule n`. -/
instance instHasOrthogonalProjectionPolyanalyticFockSubmodule (n : ℕ) :
    (polyanalyticFockSubmodule n).HasOrthogonalProjection :=
  have := (isClosed_polyanalyticFockSubmodule n).completeSpace_coe; .ofCompleteSpace _
/-- Every Landau basis vector `landauBasisLp r k` with `r < n` lies in
`polyanalyticFockSubmodule n`. -/
theorem landauBasisLp_mem_polyanalyticFockSubmodule {r n : ℕ} (hr : r < n) (k : ℕ) :
    landauBasisLp r k ∈ polyanalyticFockSubmodule n :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, hr, k, rfl⟩)
/-- At order `0`, `polyanalyticFockSubmodule 0 = ⊥`. -/
@[simp] theorem polyanalyticFockSubmodule_zero : polyanalyticFockSubmodule 0 = ⊥ := by
  rw [polyanalyticFockSubmodule_def, show {u : Lp ℂ 2 (Complex.gaussianPlanarMeasure 1) |
      ∃ r < 0, ∃ k : ℕ, u = landauBasisLp r k} = ∅ from by ext; simp, Submodule.span_empty]
  exact Submodule.topologicalClosure_eq_self ⊥

/-- Distinct Landau subspaces `landauSubmodule r` and `landauSubmodule s` (`r ≠ s`) are
orthogonal in `L²(ℂ, μ₁)`. -/
theorem orthogonal_landauSubmodule {r s : ℕ} (hrs : r ≠ s) :
    landauSubmodule r ⟂ landauSubmodule s := by
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_orthogonal _)
  rintro _ ⟨k, rfl⟩ v hv
  refine Submodule.mem_orthogonal_singleton_iff_inner_left.mp (Submodule.topologicalClosure_minimal
    _ (Submodule.span_le.mpr ?_) (Submodule.isClosed_orthogonal _) hv)
  rintro _ ⟨l, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
    orthonormal_iff_ite.mp orthonormal_landauBasisLp (s, l) (r, k)]
  exact ite_eq_right fun h ↦ hrs (Prod.mk.inj h).1.symm
/-- The Landau subspaces `{landauSubmodule r | r : ℕ}` form an `OrthogonalFamily` in `L²(ℂ, μ₁)`. -/
theorem orthogonalFamily_landauSubmodule : OrthogonalFamily ℂ
    (fun r : ℕ ↦ ↥(landauSubmodule r)) fun r ↦ (landauSubmodule r).subtypeₗᵢ :=
  OrthogonalFamily.of_pairwise fun _ _ h ↦ orthogonal_landauSubmodule h
private lemma iSup_range_landauSubmodule_eq_fin (n : ℕ) :
    (⨆ r ∈ Finset.range n, landauSubmodule r) = ⨆ r : Fin n, landauSubmodule r.1 :=
  le_antisymm (iSup₂_le fun r hr ↦ le_iSup (fun j : Fin n ↦ landauSubmodule j.1)
    ⟨r, Finset.mem_range.mp hr⟩) (iSup_le fun j ↦ le_iSup₂ (f := fun r _ ↦ landauSubmodule r) j.1
    (Finset.mem_range.mpr j.2))

/-- **Vasilevski's Orthogonal Decomposition** (`\label{orthogonal}`):
`polyanalyticFockSubmodule n = ⨆ r ∈ Finset.range n, landauSubmodule r`. -/
theorem polyanalyticFockSubmodule_eq_iSup (n : ℕ) :
    polyanalyticFockSubmodule n = ⨆ r ∈ Finset.range n, landauSubmodule r := by
  have hfam := orthogonalFamily_landauSubmodule.comp (f := Fin.val (n := n)) Fin.val_injective
  have : ∀ r : Fin n, CompleteSpace ↥(landauSubmodule r.1) := fun r ↦
    (isClosed_landauSubmodule r.1).completeSpace_coe
  let P := (∑ r : Fin n, (landauSubmodule r.1).starProjection) -
    ContinuousLinearMap.id ℂ (Lp ℂ 2 (Complex.gaussianPlanarMeasure 1))
  have hS_ker : (⨆ r : Fin n, landauSubmodule r.1) = LinearMap.ker P.toLinearMap := by
    ext x; rw [LinearMap.mem_ker]
    refine ⟨fun hx ↦ by simp [P, hfam.sum_projection_of_mem_iSup x hx], fun hx ↦ ?_⟩
    rw [show x = ∑ r : Fin n, (landauSubmodule r.1).starProjection x by
      simpa [P] using (sub_eq_zero.mp hx).symm]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.mem_iSup_of_mem r (Submodule.starProjection_apply_mem _ x)
  rw [iSup_range_landauSubmodule_eq_fin]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (hS_ker ▸ ContinuousLinearMap.isClosed_ker P))
    (iSup_le fun r ↦ Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  · rintro _ ⟨r, hr, k, rfl⟩
    exact Submodule.mem_iSup_of_mem ⟨r, hr⟩ (landauBasisLp_mem_landauSubmodule r k)
  · rintro _ ⟨k, rfl⟩; exact Submodule.subset_span ⟨r.1, r.2, k, rfl⟩

/-- At order `1`, `polyanalyticFockSubmodule 1 = Complex.bargmannFockSubmodule 1`. -/
theorem polyanalyticFockSubmodule_one :
    polyanalyticFockSubmodule 1 = Complex.bargmannFockSubmodule 1 := by
  rw [polyanalyticFockSubmodule_eq_iSup, Finset.range_one, Finset.iSup_singleton,
    landauSubmodule_zero_eq_bargmannFockSubmodule]
/-- Every element `u` of `polyanalyticFockSubmodule n` equals the orthogonal sum of its Landau
projections `∑ r ∈ range n, (landauSubmodule r).starProjection u`. -/
theorem sum_starProjection_eq_of_mem_polyanalyticFockSubmodule {n : ℕ}
    {u : Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)} (hu : u ∈ polyanalyticFockSubmodule n) :
    ∑ r ∈ Finset.range n, (landauSubmodule r).starProjection u = u := by
  have hfam := orthogonalFamily_landauSubmodule.comp (f := Fin.val (n := n)) Fin.val_injective
  have : ∀ r : Fin n, CompleteSpace ↥(landauSubmodule r.1) := fun r ↦
    (isClosed_landauSubmodule r.1).completeSpace_coe
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (landauSubmodule r).starProjection u)]
  exact hfam.sum_projection_of_mem_iSup u
    (by rwa [polyanalyticFockSubmodule_eq_iSup, iSup_range_landauSubmodule_eq_fin] at hu)

/-- **Vasilevski's Internal Direct-Sum Decomposition** (`\label{orthogonal}`):
inside `polyanalyticFockSubmodule n`, the Landau subspaces `{landauSubmodule r | r < n}` form an
internal orthogonal direct sum. -/
theorem isInternal_landauSubmodule_polyanalyticFockSubmodule (n : ℕ) :
    DirectSum.IsInternal (fun r : Fin n ↦
      (landauSubmodule r.1).comap (polyanalyticFockSubmodule n).subtype) := by
  let W (r : Fin n) := (landauSubmodule r.1).comap (polyanalyticFockSubmodule n).subtype
  have hfam : OrthogonalFamily ℂ (fun r : Fin n ↦ ↥(W r)) fun r ↦ (W r).subtypeₗᵢ :=
    OrthogonalFamily.of_pairwise fun i j hij ↦ Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv ↦
      (Submodule.isOrtho_iff_inner_eq.mp (orthogonal_landauSubmodule (fun h ↦ hij (Fin.ext h))))
        u hu v hv
  have htop : (⨆ r : Fin n, W r) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hmem (r : Fin n) : (landauSubmodule r.1).starProjection x.1 ∈
        polyanalyticFockSubmodule n :=
      ((polyanalyticFockSubmodule_eq_iSup n).trans (iSup_range_landauSubmodule_eq_fin n)).ge
        (Submodule.mem_iSup_of_mem r (Submodule.starProjection_apply_mem _ x.1))
    rw [show x = ∑ r : Fin n, (⟨(landauSubmodule r.1).starProjection x.1, hmem r⟩ :
        ↥(polyanalyticFockSubmodule n)) from Subtype.ext (by
      rw [Submodule.coe_sum]; dsimp only
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ (landauSubmodule r).starProjection x.1) n]
      exact (sum_starProjection_eq_of_mem_polyanalyticFockSubmodule x.2).symm)]
    exact Submodule.sum_mem _ fun r _ ↦
      Submodule.mem_iSup_of_mem r (by simp [W, Submodule.starProjection_apply_mem])
  have := (isClosed_polyanalyticFockSubmodule n).completeSpace_coe
  rw [hfam.isInternal_iff_of_isComplete (by rw [htop]; exact isComplete_univ), htop,
    Submodule.top_orthogonal_eq_bot]

/-- Every element `u` of `polyanalyticFockSubmodule n` has an almost-everywhere representative `f`
that is polyanalytic of order `n`. -/
theorem exists_isPolyanalytic_coeFn_ae_eq_of_mem_polyanalyticFockSubmodule {n : ℕ}
    {u : Lp ℂ 2 (Complex.gaussianPlanarMeasure 1)} (hu : u ∈ polyanalyticFockSubmodule n) :
    ∃ f : ℂ → ℂ, IsPolyanalytic n f ∧ MemLp f 2 (Complex.gaussianPlanarMeasure 1) ∧
      (⇑u : ℂ → ℂ) =ᵐ[Complex.gaussianPlanarMeasure 1] f := by
  choose F hF_diff _ hF_ae using fun r ↦ exists_entire_coeFn_ae_eq_of_mem_landauSubmodule
    (Submodule.starProjection_apply_mem (landauSubmodule r) u)
  let f : ℂ → ℂ := fun z ↦ ∑ r ∈ Finset.range n, (chernRaise^[r]) (F r) z
  have hae : (⇑u : ℂ → ℂ) =ᵐ[Complex.gaussianPlanarMeasure 1] f := by
    have h1 := coeFn_finsetSum_lp (Finset.range n) fun r ↦ (landauSubmodule r).starProjection u
    rw [sum_starProjection_eq_of_mem_polyanalyticFockSubmodule hu] at h1
    filter_upwards [h1, (eventually_all_finset (Finset.range n)).2 fun r _ ↦ hF_ae r] with z h1 h2
    rw [h1]; exact Finset.sum_congr rfl fun r hr ↦ h2 r hr
  exact ⟨f, isPolyanalytic_finsetSum (Finset.range n) n _ fun r hr ↦ isPolyanalytic_of_le
      (Finset.mem_range.mp hr) ((contDiff_iterate_chernRaise_of_differentiable (hF_diff r) r).of_le
        (by simp)) (isPolyanalytic_iterate_chernRaise_of_differentiable (hF_diff r) r),
    (Lp.memLp u).ae_eq hae, hae⟩

/-! ### 6. Reproducing Kernel Property and Bi-analytic Kernel -/

private lemma hasSubGaussGrowth_iterate_chernRaise_exp (t r : ℕ) (w : ℂ) :
    HasSubGaussGrowth ((chernRaise^[t]) (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ))) :=
  hasSubGaussGrowth_iterate_chernRaise_of_entire (by fun_prop) (fun j ↦ by
    rw [show iteratedDeriv j (fun ζ : ℂ ↦ (ζ - w) ^ r * Complex.exp (conj w * ζ)) = fun z : ℂ ↦
        ∑ l ∈ range (j + 1), ((j.choose l : ℂ) * (r.descFactorial l : ℂ) * conj w ^ (j - l)) *
          ((z - w) ^ (r - l) * Complex.exp (conj w * z)) from funext fun z ↦ by
      rw [iteratedDeriv_sub_pow_mul_exp]; exact Finset.sum_congr rfl fun l _ ↦ by ring]
    exact hasSubGaussGrowth_finsetSum _ _ fun l _ ↦ hasSubGaussGrowth_mul
      (hasSubGaussGrowth_const _) (hasSubGaussGrowth_sub_pow_exp (r - l) w)) t

/-- Reproducing property of the normalized `r`-th Landau-level kernel `(r!)⁻¹ K_r(z, w)` on the
Landau basis `landauBasisFun s k`. -/
theorem integral_landauKernel_mul_landauBasisFun (r s k : ℕ) (z : ℂ) :
    (∫ w : ℂ, ((r.factorial : ℂ)⁻¹ * landauKernel r z w) * landauBasisFun s k w
        ∂Complex.gaussianPlanarMeasure 1) = if r = s then landauBasisFun r k z else 0 := by
  have hF₂ : (fun ξ : ℂ ↦ ξ ^ k / ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)) =
      Complex.fockMonomial 1 k := funext fun ξ ↦ (fockMonomial_one_apply k ξ).symm
  rw [show (fun w : ℂ ↦ ((r.factorial : ℂ)⁻¹ * landauKernel r z w) * landauBasisFun s k w) =
      fun w : ℂ ↦ ((r.factorial : ℂ)⁻¹ * ((Real.sqrt (s.factorial : ℝ) : ℝ) : ℂ)⁻¹) *
        (conj ((chernRaise^[r]) (fun ξ ↦ (ξ - z) ^ r * Complex.exp (conj z * ξ)) w) *
          (chernRaise^[s]) (Complex.fockMonomial 1 k) w) from funext fun w ↦ by
      rw [← conj_landauKernel r w z, landauKernel_eq_iterate_chernRaise_sub_exp,
        landauBasisFun_apply, hF₂]; ring, integral_const_mul, integral_conj_iterate_chernRaise
    (by fun_prop) (Complex.fockMonomial 1 k).differentiable
    (fun t ↦ hasSubGaussGrowth_iterate_chernRaise_exp t r z)
    (fun t ↦ hF₂ ▸ hasSubGaussGrowth_iterate_chernRaise_fockMonomial t k)]
  by_cases hrs : r = s
  · subst hrs; have hne : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    rw [ite_eq_left rfl, ite_eq_left rfl, integral_conj_sub_pow_exp_mul_fockMonomial,
      mul_mul_mul_comm, inv_mul_cancel₀ hne, one_mul, iterate_chernRaise_fockMonomial_one]
  · simp [hrs]

/-- Reproducing kernel of the polyanalytic Fock space `polyanalyticFockSubmodule n`:
`K^{(n)}(z, w) = ∑_{r=0}^{n-1} (r!)⁻¹ K_r(z, w) = ∑_{r=0}^{n-1} L_r^0(‖z - w‖²) exp(z w̄)`. -/
def polyanalyticKernel (n : ℕ) (z w : ℂ) : ℂ :=
  ∑ r ∈ Finset.range n, (r.factorial : ℂ)⁻¹ * landauKernel r z w
/-- Unapplied definitional unfolding of `polyanalyticKernel`. -/
theorem polyanalyticKernel_def (n : ℕ) : polyanalyticKernel n = fun z w ↦
    ∑ r ∈ Finset.range n, (r.factorial : ℂ)⁻¹ * landauKernel r z w := by rfl
/-- Pointwise evaluation of `polyanalyticKernel`. -/
@[simp, grind =] theorem polyanalyticKernel_apply (n : ℕ) (z w : ℂ) : polyanalyticKernel n z w =
    ∑ r ∈ Finset.range n, (r.factorial : ℂ)⁻¹ * landauKernel r z w := by rfl
/-- Specialization of `polyanalyticKernel` at order `0`: `K^{(0)} = 0`. -/
theorem polyanalyticKernel_zero (z w : ℂ) : polyanalyticKernel 0 z w = 0 := by
  simp [polyanalyticKernel_apply]
/-- Specialization of `polyanalyticKernel` at order `1`: `K^{(1)}(z, w) = exp(z w̄)`. -/
theorem polyanalyticKernel_one (z w : ℂ) :
    polyanalyticKernel 1 z w = Complex.exp (z * conj w) := by simp [polyanalyticKernel_apply]
/-- Bi-analytic decomposition `K^{(2)}(z, w) = K_0(z, w) + K_1(z, w)`. -/
theorem polyanalyticKernel_two (z w : ℂ) :
    polyanalyticKernel 2 z w = landauKernel 0 z w + landauKernel 1 z w := by
  rw [polyanalyticKernel_apply, Finset.sum_range_succ, Finset.sum_range_one]; simp
/-- Bi-analytic generalized Laguerre formula `K^{(2)}(z, w) = L_1^{(1)}(‖z - w‖²) exp(z w̄)`. -/
theorem polyanalyticKernel_two_eq_genLaguerre (z w : ℂ) : polyanalyticKernel 2 z w =
    (((Polynomial.genLaguerre ℝ 1 1).eval (‖z - w‖ ^ 2) : ℝ) : ℂ) * Complex.exp (z * conj w) := by
  rw [polyanalyticKernel_two, landauKernel_zero, landauKernel_one, Polynomial.genLaguerre_one]
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, Complex.ofReal_sub,
    Complex.ofReal_add, Complex.ofReal_one]; ring
/-- Hermitian symmetry `conj (K^{(n)}(z, w)) = K^{(n)}(w, z)`. -/
theorem conj_polyanalyticKernel (n : ℕ) (z w : ℂ) :
    conj (polyanalyticKernel n z w) = polyanalyticKernel n w z := by
  simp only [polyanalyticKernel_apply, map_sum, map_mul, map_inv₀, map_natCast, conj_landauKernel]

/-- Reproducing property of `polyanalyticKernel n` on all Landau basis functions
`landauBasisFun s k`. -/
theorem integral_polyanalyticKernel_mul_landauBasisFun (n s k : ℕ) (z : ℂ) :
    (∫ w : ℂ, polyanalyticKernel n z w * landauBasisFun s k w
        ∂Complex.gaussianPlanarMeasure 1) = if s < n then landauBasisFun s k z else 0 := by
  have hker_sg (r : ℕ) :
      HasSubGaussGrowth (fun w : ℂ ↦ (r.factorial : ℂ)⁻¹ * landauKernel r z w) :=
    (show (fun w : ℂ ↦ (r.factorial : ℂ)⁻¹ * landauKernel r z w) = fun w ↦ (r.factorial : ℂ)⁻¹ *
        conj ((chernRaise^[r]) (fun ξ : ℂ ↦ (ξ - z) ^ r * Complex.exp (conj z * ξ)) w) from
      funext fun w ↦ by rw [← conj_landauKernel r w z,
        landauKernel_eq_iterate_chernRaise_sub_exp]) ▸ hasSubGaussGrowth_mul
          (hasSubGaussGrowth_const _)
          (hasSubGaussGrowth_conj (hasSubGaussGrowth_iterate_chernRaise_exp r r z))
  simp_rw [polyanalyticKernel_apply, Finset.sum_mul]
  rw [MeasureTheory.integral_finsetSum _ fun r _ ↦ hasSubGaussGrowth_integrable
    (hasSubGaussGrowth_mul (hker_sg r) (landauBasisFun_def s k ▸ hasSubGaussGrowth_mul
      (hasSubGaussGrowth_const _) (hasSubGaussGrowth_iterate_chernRaise_fockMonomial s k)))]
  simp_rw [integral_landauKernel_mul_landauBasisFun]
  by_cases hsn : s < n
  · rw [ite_eq_left hsn, Finset.sum_eq_single s (fun r _ hrs ↦ by simp [hrs])
      (fun h ↦ absurd (Finset.mem_range.mpr hsn) h), ite_eq_left rfl]
  · rw [ite_eq_right hsn]; exact Finset.sum_eq_zero fun r hr ↦ by
      simp [show r ≠ s from fun h ↦ hsn (h ▸ Finset.mem_range.mp hr)]
end Papers.arxiv_2210_06721
