module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira Herbst, "Griffiths inequalities for
   non-interacting rotors", arXiv:2209.11850 (v1), https://arxiv.org/abs/2209.11850. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_11850.GaussianDirichletForm

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Matrix.Exponential.Derivative
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Ornstein–Uhlenbeck Generator Integration by Parts and Small-Time Asymptotics

Establishing the two analytic ingredients for the time derivative of correlations along the
Ornstein–Uhlenbeck semigroup in Section 3 of Ira Herbst, *Griffiths inequalities for
non-interacting rotors* (`arXiv:2209.11850v1`, lines 518–520):

1. **Gaussian integration by parts for $A = \Delta - \nabla Q \cdot \nabla$**:
   `integral_mul_ouGenerator_eq_neg_gaussianDirichletForm` proves
   $\int f(x) (A u)(x)\, d\mu(x) = -\int \sum_{i=1}^N \langle \nabla_i f(x), \nabla_i u(x) \rangle
   \, d\mu(x)$ for smooth functions $f, u$ of polynomial derivative growth.
2. **Uniform polynomial small-time bound and generator convergence**:
   `ouMehlerOp_small_time_bound_and_limit` proves that $(e^{sA} u(x) - u(x)) / s$ is bounded
   uniformly for $s \in (0, 1]$ by $C (1 + \|x\|)^d$ and converges pointwise to $(A u)(x)$ as
   $s \to 0^+$.

## Main declarations

- `integral_mul_ouGenerator_eq_neg_gaussianDirichletForm`: Gaussian integration by parts
  $\int f A u\, d\mu = -\int \sum_i \langle \nabla_i f, \nabla_i u\rangle\, d\mu$.
- `norm_cfc_sqrt_ouCovDiff_apply_le`: $L^2$ operator bound
  $\|\sqrt{S - e^{-s\tilde F} S e^{-s\tilde F}} y\| \le
  \sqrt{\|S - e^{-s\tilde F} S e^{-s\tilde F}\|} \|y\|$.
- `ouMehlerOp_small_time_bound_and_limit`: uniform small-time polynomial growth bound and
  pointwise generator limit $\lim_{s \to 0^+} (e^{sA} u(x) - u(x)) / s = (A u)(x)$.

## Source correspondence

- `main.tex` (`arXiv:2209.11850v1`, Section 3, lines 518–520):
  - Generator & Dirichlet form identity $\int f A g\, e^{-Q}\, dx = -\int \nabla f \cdot \nabla g
    \, e^{-Q}\, dx$: `integral_mul_ouGenerator_eq_neg_gaussianDirichletForm`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Topology NormedSpace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Kronecker MatrixOrder Matrix

namespace Papers.arxiv_2209_11850

section PropositionThreeOne

open scoped Matrix.Norms.L2Operator

private lemma poly_bound_monotone' {E : Type*} [SeminormedAddCommGroup E] (x : E) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) : (1 + ‖x‖) ^ d₁ ≤ (1 + ‖x‖) ^ d₂ :=
  pow_le_pow_right₀ (by linarith [norm_nonneg x]) hd

private lemma continuous_coord {n N : ℕ} (p : Fin N × Fin n) :
    Continuous (fun y : GaussianSpinConfig n N ↦ y.ofLp p) :=
  (continuous_apply p).comp (PiLp.continuous_ofLp 2 (fun _ : Fin N × Fin n ↦ ℝ))

private lemma abs_fderiv_single_le {n N : ℕ} {g : GaussianSpinConfig n N → ℝ}
    {C : ℝ} {d : ℕ} (hb : ∀ x, ‖fderiv ℝ g x‖ ≤ C * (1 + ‖x‖) ^ d)
    (p : Fin N × Fin n) (x : GaussianSpinConfig n N) :
    |fderiv ℝ g x (EuclideanSpace.single p 1)| ≤ C * (1 + ‖x‖) ^ d := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ g x (EuclideanSpace.single p (1 : ℝ))‖
      ≤ ‖fderiv ℝ g x‖ * ‖EuclideanSpace.single p (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (1 + ‖x‖) ^ d := by simp only [PiLp.norm_single, norm_one, mul_one]; exact hb x

private lemma abs_fderiv2_single_le {n N : ℕ} {g : GaussianSpinConfig n N → ℝ}
    {C : ℝ} {d : ℕ} (hb : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ C * (1 + ‖x‖) ^ d)
    (p q : Fin N × Fin n) (x : GaussianSpinConfig n N) :
    |fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
      C * (1 + ‖x‖) ^ d := by
  rw [← Real.norm_eq_abs]
  calc ‖fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single p (1 : ℝ))
          (EuclideanSpace.single q (1 : ℝ))‖
      ≤ ‖fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single p (1 : ℝ))‖ *
          ‖EuclideanSpace.single q (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖EuclideanSpace.single p (1 : ℝ)‖) *
          ‖EuclideanSpace.single q (1 : ℝ)‖ := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * (1 + ‖x‖) ^ d := by simp only [PiLp.norm_single, norm_one, mul_one]; exact hb x

private lemma map_stdGaussian_cfc_sqrt_gaussianSpinCov' {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F) :
    (stdGaussian (GaussianSpinConfig n N)).map
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))) =
      gaussianSpinMeasure n N F := by
  let B := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))
  have hS := gaussianSpinCov_posDef (n := n) hF
  have hB_herm : (CFC.sqrt (gaussianSpinCov n N F)).IsHermitian :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (gaussianSpinCov n N F))).isHermitian
  have hsym : ∀ u v : GaussianSpinConfig n N, ⟪B u, v⟫ = ⟪u, B v⟫ := by
    intro u v
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hT : Matrix.transpose (CFC.sqrt (gaussianSpinCov n N F)) =
        CFC.sqrt (gaussianSpinCov n N F) := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB_herm.eq
    have hBu : ∀ p, (B u).ofLp p = ∑ q, CFC.sqrt (gaussianSpinCov n N F) p q * u.ofLp q :=
      fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
    have hBv : ∀ p, (B v).ofLp p = ∑ q, CFC.sqrt (gaussianSpinCov n N F) p q * v.ofLp q :=
      fun p ↦ by rw [Matrix.toEuclideanCLM_apply]; rfl
    simp_rw [hBu, hBv, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq := congrFun (congrFun hT q) p
    dsimp only [Matrix.transpose_apply] at hpq
    rw [hpq]; ring
  apply Measure.ext_of_charFun
  ext ξ
  have hchar_meas :
      AEStronglyMeasurable (fun x : GaussianSpinConfig n N ↦
        Complex.exp ((⟪x, ξ⟫ : ℝ) * Complex.I))
        ((stdGaussian (GaussianSpinConfig n N)).map B) :=
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  rw [charFun_apply, integral_map B.continuous.aemeasurable hchar_meas, gaussianSpinMeasure_def,
    charFun_multivariateGaussian hS.posSemidef ξ]
  simp_rw [hsym _ ξ]
  change charFun (stdGaussian (GaussianSpinConfig n N)) (B ξ) = _
  rw [charFun_stdGaussian (B ξ)]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hB_sq : CFC.sqrt (gaussianSpinCov n N F) * CFC.sqrt (gaussianSpinCov n N F) =
      gaussianSpinCov n N F := CFC.sqrt_mul_sqrt_self _ hS.posSemidef.nonneg
  have hB_T : Matrix.transpose (CFC.sqrt (gaussianSpinCov n N F)) =
      CFC.sqrt (gaussianSpinCov n N F) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hB_herm.eq
  have hB_normR : ‖B ξ‖ ^ 2 = ξ.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ ξ.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hB_ofLp : (B ξ).ofLp = Matrix.mulVec (CFC.sqrt (gaussianSpinCov n N F)) ξ.ofLp := by
      rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [hB_ofLp]
    conv_rhs => rw [← hB_sq, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq := congrFun (congrFun hB_T q) p
    dsimp only [Matrix.transpose_apply] at hpq
    rw [hpq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hB_normC : (‖B ξ‖ : ℂ) ^ 2 = ((ξ.ofLp ⬝ᵥ ((gaussianSpinCov n N F) *ᵥ ξ.ofLp) : ℝ) : ℂ) := by
    exact_mod_cast hB_normR
  rw [hB_normC, neg_div]

/-- **Gaussian integration by parts for the Ornstein–Uhlenbeck generator**
(Herbst, Section 3, lines 518–519): for smooth functions $f, u$ of polynomial derivative growth,
$$\int f(x) (A u)(x)\, d\mu(x) = -\int \sum_{i=1}^N \langle \nabla_i f(x), \nabla_i u(x) \rangle
  \, d\mu(x).$$ -/
theorem integral_mul_ouGenerator_eq_neg_gaussianDirichletForm {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {f u : GaussianSpinConfig n N → ℝ}
    (hf : HasPolyGrowthDeriv3 f) (hu : HasPolyGrowthDeriv3 u) :
    ∫ x, f x * ouGeneratorApply n N F u x ∂gaussianSpinMeasure n N F =
      -gaussianDirichletForm n N F f u := by
  let μ := gaussianSpinMeasure n N F
  let ν := stdGaussian (GaussianSpinConfig n N)
  let B0 := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (gaussianSpinCov n N F))
  let S := gaussianSpinCov n N F
  let Ft := gaussianCouplingKronecker n N F
  have hB0_sq : CFC.sqrt S * (CFC.sqrt S)ᵀ = S := by
    have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
    rw [hT]
    exact CFC.sqrt_mul_sqrt_self _ (gaussianSpinCov_posDef (n := n) hF).posSemidef.nonneg
  have hB0_kronecker : CFC.sqrt S * (CFC.sqrt S)ᵀ = F⁻¹ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [hB0_sq]
    dsimp only [S]
    rw [gaussianSpinCov_eq_kronecker]
  obtain ⟨hcdf, ⟨C₀f, d₀f, hC₀f, hb₀f⟩, ⟨C₁f, d₁f, hC₁f, hb₁f⟩, _, _⟩ := hf
  obtain ⟨hcdu, _, ⟨C₁u, d₁u, hC₁u, hb₁u⟩, ⟨C₂u, d₂u, hC₂u, hb₂u⟩, _⟩ := hu
  have hibp_coord : ∀ (i k : Fin N) (a : Fin n),
      ∫ x, x.ofLp (k, a) * (f x * fderiv ℝ u x (EuclideanSpace.single (i, a) 1)) ∂μ =
        ∑ j : Fin N, F⁻¹ k j *
          ∫ x, fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single (i, a) 1)) x
            (EuclideanSpace.single (j, a) 1) ∂μ := by
    intro i k a
    let P : GaussianSpinConfig n N → ℝ :=
      fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single (i, a) 1)
    have hP_top : ContDiff ℝ ⊤ P :=
      hcdf.mul ((hcdu.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const)
    have hP_cd : ContDiff ℝ 1 P := hP_top.of_le (by simp)
    have hP_bd : ∀ z, |P z| ≤ C₀f * C₁u * (1 + ‖z‖) ^ (d₀f + d₁u) := fun z ↦ by
      dsimp only [P]
      rw [abs_mul, pow_add]
      have hdu_a := abs_fderiv_single_le hb₁u (i, a) z
      nlinarith [hb₀f z, abs_nonneg (f z),
        abs_nonneg (fderiv ℝ u z (EuclideanSpace.single (i, a) 1))]
    have hdP_bd : ∀ (q : Fin N × Fin n) (z : GaussianSpinConfig n N),
        |fderiv ℝ P z (EuclideanSpace.single q 1)| ≤
          (C₁f * C₁u + C₀f * C₂u) * (1 + ‖z‖) ^ max (d₁f + d₁u) (d₀f + d₂u) := by
      intro q z
      have hd_eq : fderiv ℝ P z (EuclideanSpace.single q 1) =
          fderiv ℝ f z (EuclideanSpace.single q 1) *
            fderiv ℝ u z (EuclideanSpace.single (i, a) 1) +
          f z * fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (i, a) 1)) z
            (EuclideanSpace.single q 1) := by
        have h2 := (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (i, a) (1 : ℝ))).hasFDerivAt.comp z
          ((hcdu.fderiv_right (m := ⊤) le_top).differentiable (by simp) z).hasFDerivAt
        have h1 := ((hcdf.differentiable (by simp) z).hasFDerivAt.mul h2).fderiv
        change fderiv ℝ (f * (⇑(ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (i, a) (1 : ℝ))) ∘ fderiv ℝ u)) z
          (EuclideanSpace.single q 1) =
          fderiv ℝ f z (EuclideanSpace.single q 1) *
            fderiv ℝ u z (EuclideanSpace.single (i, a) 1) +
          f z * fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single (i, a) (1 : ℝ))) ∘ fderiv ℝ u) z
            (EuclideanSpace.single q 1)
        rw [h1, h2.fderiv]; simp; ring
      rw [hd_eq]
      have h1 := abs_fderiv_single_le hb₁f q z
      have h2 := abs_fderiv_single_le hb₁u (i, a) z
      have h3 : |fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (i, a) 1)) z
          (EuclideanSpace.single q 1)| ≤ C₂u * (1 + ‖z‖) ^ d₂u := by
        have hcomp : fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (i, a) 1)) z =
            (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (i, a) (1 : ℝ))).comp
              (fderiv ℝ (fderiv ℝ u) z) :=
          ((ContinuousLinearMap.apply ℝ ℝ
            (EuclideanSpace.single (i, a) (1 : ℝ))).hasFDerivAt.comp z
            ((hcdu.fderiv_right (m := ⊤) le_top).differentiable
              (by simp) z).hasFDerivAt).fderiv
        rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
        exact abs_fderiv2_single_le hb₂u q (i, a) z
      have hm1 := poly_bound_monotone' z (le_max_left (d₁f + d₁u) (d₀f + d₂u))
      have hm2 := poly_bound_monotone' z (le_max_right (d₁f + d₁u) (d₀f + d₂u))
      calc |fderiv ℝ f z (EuclideanSpace.single q 1) *
              fderiv ℝ u z (EuclideanSpace.single (i, a) 1) +
            f z * fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (i, a) 1)) z
              (EuclideanSpace.single q 1)|
          ≤ |fderiv ℝ f z (EuclideanSpace.single q 1)| *
              |fderiv ℝ u z (EuclideanSpace.single (i, a) 1)| +
              |f z| * |fderiv ℝ (fun w ↦ fderiv ℝ u w (EuclideanSpace.single (i, a) 1)) z
                (EuclideanSpace.single q 1)| :=
            (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ (C₁f * (1 + ‖z‖) ^ d₁f) * (C₁u * (1 + ‖z‖) ^ d₁u) +
              (C₀f * (1 + ‖z‖) ^ d₀f) * (C₂u * (1 + ‖z‖) ^ d₂u) :=
            add_le_add (mul_le_mul h1 h2 (abs_nonneg _) (by positivity))
              (mul_le_mul (hb₀f z) h3 (abs_nonneg _) (by positivity))
        _ = C₁f * C₁u * (1 + ‖z‖) ^ (d₁f + d₁u) + C₀f * C₂u * (1 + ‖z‖) ^ (d₀f + d₂u) := by
            rw [pow_add, pow_add]; ring
        _ ≤ _ := by nlinarith [mul_nonneg hC₁f hC₁u, mul_nonneg hC₀f hC₂u]
    have hxP : ∀ p : Fin N × Fin n, Integrable (fun y ↦ y.ofLp p * P (B0 y)) ν := fun p ↦
      integrable_poly_stdGaussian _
        ((continuous_coord p).mul (hP_top.continuous.comp B0.continuous)).measurable
        (C := C₀f * C₁u * (‖B0‖ + 1) ^ (d₀f + d₁u)) (d := d₀f + d₁u + 1) fun y ↦ by
          rw [abs_mul, pow_succ']
          have hB : 1 + ‖B0 y‖ ≤ (‖B0‖ + 1) * (1 + ‖y‖) := by
            have hb := B0.le_opNorm y; nlinarith [norm_nonneg B0, norm_nonneg y]
          have hpy : |y.ofLp p| ≤ 1 + ‖y‖ := by
            rw [← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg y])
          have hPy : |P (B0 y)| ≤ C₀f * C₁u * ((‖B0‖ + 1) * (1 + ‖y‖)) ^ (d₀f + d₁u) :=
            (hP_bd (B0 y)).trans (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by linarith [norm_nonneg (B0 y)]) hB _) (by positivity))
          rw [mul_pow] at hPy
          calc |y.ofLp p| * |P (B0 y)|
              ≤ (1 + ‖y‖) *
                  (C₀f * C₁u * ((‖B0‖ + 1) ^ (d₀f + d₁u) * (1 + ‖y‖) ^ (d₀f + d₁u))) :=
                mul_le_mul hpy hPy (abs_nonneg _) (by positivity)
            _ = _ := by ring
    have hdP : ∀ q : Fin N × Fin n,
        Integrable (fun y ↦ fderiv ℝ P (B0 y) (EuclideanSpace.single q 1)) ν := fun q ↦
      integrable_poly_stdGaussian _
        (((hP_top.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const).continuous.comp
          B0.continuous).measurable
        (C := (C₁f * C₁u + C₀f * C₂u) * (‖B0‖ + 1) ^ max (d₁f + d₁u) (d₀f + d₂u))
        (d := max (d₁f + d₁u) (d₀f + d₂u)) fun y ↦ by
          have hB : 1 + ‖B0 y‖ ≤ (‖B0‖ + 1) * (1 + ‖y‖) := by
            have hb := B0.le_opNorm y; nlinarith [norm_nonneg B0, norm_nonneg y]
          exact ((hdP_bd q (B0 y)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [norm_nonneg (B0 y)]) hB _) (by positivity))).trans_eq
            (by rw [mul_pow]; ring)
    have hmap := map_stdGaussian_cfc_sqrt_gaussianSpinCov' (n := n) hF
    have hlhs : ∫ x, x.ofLp (k, a) * P x ∂μ = ∫ y, (B0 y).ofLp (k, a) * P (B0 y) ∂ν := by
      dsimp only [μ]
      rw [← hmap]
      exact integral_map B0.continuous.aemeasurable
        (show Continuous (fun x : GaussianSpinConfig n N ↦ x.ofLp (k, a) * P x) from
          (continuous_coord (k, a)).mul hP_top.continuous).aestronglyMeasurable
    have hrhs : ∀ j : Fin N,
        ∫ x, fderiv ℝ P x (EuclideanSpace.single (j, a) 1) ∂μ =
          ∫ y, fderiv ℝ P (B0 y) (EuclideanSpace.single (j, a) 1) ∂ν := fun j ↦ by
      dsimp only [μ]
      rw [← hmap, integral_map B0.continuous.aemeasurable
        (((hP_top.fderiv_right (m := ⊤) le_top).clm_apply
          contDiff_const).continuous).aestronglyMeasurable]
    change ∫ x, x.ofLp (k, a) * P x ∂μ =
      ∑ j : Fin N, F⁻¹ k j * ∫ x, fderiv ℝ P x (EuclideanSpace.single (j, a) 1) ∂μ
    have hsum_rhs : (∑ j : Fin N,
          F⁻¹ k j * ∫ x, fderiv ℝ P x (EuclideanSpace.single (j, a) 1) ∂μ) =
        ∑ j : Fin N, F⁻¹ k j * ∫ y, fderiv ℝ P (B0 y) (EuclideanSpace.single (j, a) 1) ∂ν :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hrhs j]
    rw [hlhs, hsum_rhs]
    exact integral_matrix_mul_stdGaussian F⁻¹ (CFC.sqrt S) hB0_kronecker k a P hP_cd hxP hdP
  have hsum_ibp : ∫ x, f x * fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x) ∂μ =
      ∑ m : Fin N × Fin n,
        ∫ x, fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single m 1)) x
          (EuclideanSpace.single m 1) ∂μ := by
    have hpt : ∀ x : GaussianSpinConfig n N,
        f x * fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x) =
          ∑ i : Fin N, ∑ a : Fin n, ∑ k : Fin N, F i k *
            (x.ofLp (k, a) * (f x * fderiv ℝ u x (EuclideanSpace.single (i, a) 1))) := by
      intro x
      have hvec : Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x =
          ∑ p : Fin N × Fin n, (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x).ofLp p •
            EuclideanSpace.single p 1 := by
        ext q; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
      rw [hvec, map_sum, Finset.mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hcoord : (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x).ofLp (i, a) =
          ∑ k : Fin N, F i k * x.ofLp (k, a) := by
        rw [Matrix.toEuclideanCLM_apply]
        change ∑ q : Fin N × Fin n, Ft (i, a) q * x.ofLp q = _
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single a]
        · simp [Ft, gaussianCouplingKronecker_def, Matrix.kroneckerMap_apply]
        · intro b _ hba
          simp [Ft, gaussianCouplingKronecker_def, Matrix.kroneckerMap_apply, Ne.symm hba]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      rw [hcoord, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpt]
    have hint_term : ∀ (i k : Fin N) (a : Fin n),
        Integrable (fun x : GaussianSpinConfig n N ↦
          F i k * (x.ofLp (k, a) * (f x * fderiv ℝ u x (EuclideanSpace.single (i, a) 1)))) μ := by
      intro i k a
      have hmeas : Measurable (fun x : GaussianSpinConfig n N ↦
          F i k * (x.ofLp (k, a) * (f x * fderiv ℝ u x (EuclideanSpace.single (i, a) 1)))) :=
        (continuous_const.mul ((continuous_coord (k, a)).mul
          (hcdf.continuous.mul
            ((hcdu.fderiv_right (m := ⊤) le_top).clm_apply
              contDiff_const).continuous))).measurable
      refine integrable_poly_gaussianSpinMeasure hF _ hmeas
        (C := |F i k| * C₀f * C₁u) (d := d₀f + d₁u + 1) fun x ↦ ?_
      rw [abs_mul, abs_mul, abs_mul, pow_succ']
      have hxk : |x.ofLp (k, a)| ≤ 1 + ‖x‖ := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg x])
      have hdu_a := abs_fderiv_single_le hb₁u (i, a) x
      have hfx := hb₀f x
      calc |F i k| * (|x.ofLp (k, a)| * (|f x| *
              |fderiv ℝ u x (EuclideanSpace.single (i, a) 1)|))
          ≤ |F i k| * ((1 + ‖x‖) *
              ((C₀f * (1 + ‖x‖) ^ d₀f) * (C₁u * (1 + ‖x‖) ^ d₁u))) := by gcongr
        _ = |F i k| * C₀f * C₁u * ((1 + ‖x‖) * (1 + ‖x‖) ^ (d₀f + d₁u)) := by
              rw [pow_add]; ring
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hint_term i k a,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint_term i k a]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hint_term i k a]
    have hibp_sum : (∑ k : Fin N, ∫ x, F i k *
        (x.ofLp (k, a) * (f x * fderiv ℝ u x (EuclideanSpace.single (i, a) 1))) ∂μ) =
        ∑ k : Fin N, F i k * ∑ j : Fin N, F⁻¹ k j *
          ∫ x, fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single (i, a) 1)) x
            (EuclideanSpace.single (j, a) 1) ∂μ := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_const_mul, hibp_coord i k a]
    rw [hibp_sum]
    have hswap : (∑ k : Fin N, F i k * ∑ j : Fin N, F⁻¹ k j *
        ∫ x, fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single (i, a) 1)) x
          (EuclideanSpace.single (j, a) 1) ∂μ) =
        ∑ j : Fin N, (∑ k : Fin N, F i k * F⁻¹ k j) *
          ∫ x, fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single (i, a) 1)) x
            (EuclideanSpace.single (j, a) 1) ∂μ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hFFinv : ∀ j : Fin N, (∑ k : Fin N, F i k * F⁻¹ k j) = if i = j then 1 else 0 := fun j ↦ by
      have hm := congrFun (congrFun (Matrix.mul_nonsing_inv F hF.1.det_pos.ne'.isUnit) i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using hm
    rw [hswap]
    simp only [hFFinv, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hprod_deriv : ∀ (m : Fin N × Fin n) (x : GaussianSpinConfig n N),
      fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single m 1)) x
          (EuclideanSpace.single m 1) =
        fderiv ℝ f x (EuclideanSpace.single m 1) * fderiv ℝ u x (EuclideanSpace.single m 1) +
        f x * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x
          (EuclideanSpace.single m 1) := fun m x ↦ by
    have h2 := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single m (1 : ℝ))).hasFDerivAt.comp x
      ((hcdu.fderiv_right (m := ⊤) le_top).differentiable (by simp) x).hasFDerivAt
    have h1 := ((hcdf.differentiable (by simp) x).hasFDerivAt.mul h2).fderiv
    change fderiv ℝ (f * (⇑(ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.single m (1 : ℝ))) ∘ fderiv ℝ u)) x
      (EuclideanSpace.single m 1) =
      fderiv ℝ f x (EuclideanSpace.single m 1) * fderiv ℝ u x (EuclideanSpace.single m 1) +
      f x * fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single m (1 : ℝ))) ∘ fderiv ℝ u) x
        (EuclideanSpace.single m 1)
    rw [h1, h2.fderiv]; simp; ring
  have hint_ff : ∀ m : Fin N × Fin n, Integrable (fun x : GaussianSpinConfig n N ↦
      fderiv ℝ f x (EuclideanSpace.single m 1) * fderiv ℝ u x (EuclideanSpace.single m 1)) μ :=
    fun m ↦ integrable_poly_gaussianSpinMeasure hF _
      ((((hcdf.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const).continuous).mul
        (((hcdu.fderiv_right (m := ⊤) le_top).clm_apply contDiff_const).continuous)).measurable
      (C := C₁f * C₁u) (d := d₁f + d₁u) fun x ↦ by
        rw [abs_mul, pow_add]
        have h1 := abs_fderiv_single_le hb₁f m x
        have h2 := abs_fderiv_single_le hb₁u m x
        nlinarith [abs_nonneg (fderiv ℝ f x (EuclideanSpace.single m 1)),
          abs_nonneg (fderiv ℝ u x (EuclideanSpace.single m 1))]
  have hint_lap : ∀ m : Fin N × Fin n, Integrable (fun x : GaussianSpinConfig n N ↦
      f x * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x
        (EuclideanSpace.single m 1)) μ := fun m ↦
    integrable_poly_gaussianSpinMeasure hF _
      (hcdf.continuous.mul
        ((((hcdu.fderiv_right (m := ⊤) le_top).clm_apply
          contDiff_const).fderiv_right (m := ⊤) le_top).clm_apply
          contDiff_const).continuous).measurable
      (C := C₀f * C₂u) (d := d₀f + d₂u) fun x ↦ by
        rw [abs_mul, pow_add]
        have h2 : |fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x
            (EuclideanSpace.single m 1)| ≤ C₂u * (1 + ‖x‖) ^ d₂u := by
          have hcomp : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x =
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single m (1 : ℝ))).comp
                (fderiv ℝ (fderiv ℝ u) x) :=
            ((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single m (1 : ℝ))).hasFDerivAt.comp x
              ((hcdu.fderiv_right (m := ⊤) le_top).differentiable
                (by simp) x).hasFDerivAt).fderiv
          rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
          exact abs_fderiv2_single_le hb₂u m m x
        nlinarith [hb₀f x, abs_nonneg (f x), abs_nonneg
          (fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x
            (EuclideanSpace.single m 1))]
  have hint_drift : Integrable (fun x : GaussianSpinConfig n N ↦
      f x * fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x)) μ :=
    integrable_poly_gaussianSpinMeasure hF _
      (hcdf.continuous.mul ((hcdu.fderiv_right (m := ⊤) le_top).clm_apply
        (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft).contDiff).continuous).measurable
      (C := C₀f * C₁u * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ft‖ + 1)) (d := d₀f + d₁u + 1) fun x ↦ by
        rw [abs_mul, pow_succ', pow_add]
        have hd : |fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x)| ≤
            C₁u * (1 + ‖x‖) ^ d₁u * ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ft‖ + 1) * (1 + ‖x‖)) := by
          calc |fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x)|
              = ‖fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x)‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖fderiv ℝ u x‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (C₁u * (1 + ‖x‖) ^ d₁u) *
                  ((‖Matrix.toEuclideanCLM (𝕜 := ℝ) Ft‖ + 1) * (1 + ‖x‖)) := by
                refine mul_le_mul (hb₁u x) ?_ (norm_nonneg _) (by positivity)
                have hFtx := (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft).le_opNorm x
                nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft), norm_nonneg x]
        nlinarith [hb₀f x, abs_nonneg (f x),
          abs_nonneg (fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x))]
  have hmul_sub : ∀ x : GaussianSpinConfig n N, f x * ((∑ m : Fin N × Fin n,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x (EuclideanSpace.single m 1)) -
      fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) (gaussianCouplingKronecker n N F) x)) =
      (∑ m : Fin N × Fin n, f x *
        fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x (EuclideanSpace.single m 1)) -
      (f x * fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x)) := fun x ↦ by
    dsimp only [Ft]; simp [mul_sub, Finset.mul_sum]
  simp_rw [ouGeneratorApply_def, hmul_sub]
  have hsum_prod : (∑ m : Fin N × Fin n,
      ∫ x, fderiv ℝ (fun z ↦ f z * fderiv ℝ u z (EuclideanSpace.single m 1)) x
        (EuclideanSpace.single m 1) ∂μ) =
      ∑ m : Fin N × Fin n,
        ((∫ x, fderiv ℝ f x (EuclideanSpace.single m 1) *
            fderiv ℝ u x (EuclideanSpace.single m 1) ∂μ) +
          (∫ x, f x * fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single m 1)) x
            (EuclideanSpace.single m 1) ∂μ)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [hprod_deriv m]
    exact integral_add (hint_ff m) (hint_lap m)
  rw [integral_sub (integrable_finsetSum Finset.univ fun m _ ↦ hint_lap m) hint_drift,
    integral_finsetSum Finset.univ fun m _ ↦ hint_lap m, hsum_ibp, hsum_prod,
    Finset.sum_add_distrib, add_comm (∑ m, _), sub_add_eq_sub_sub, sub_self, zero_sub,
    ← integral_finsetSum Finset.univ fun m _ ↦ hint_ff m]
  dsimp only [μ]
  rw [gaussianDirichletForm_def, neg_inj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp [gaussianSiteGrad_apply, mul_comm]

private lemma norm_exp_smul_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖NormedSpace.exp ((-s) • M) - 1‖ ≤ (‖M‖ * Real.exp ‖M‖) * s := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let Z : Matrix ι ι ℝ := (-s) • M
  have hZ_norm : ‖Z‖ = s * ‖M‖ := by
    dsimp only [Z]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0]
  have hser := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) Z
  have hsub : HasSum (fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • Z ^ (k + 1))
      (NormedSpace.exp Z - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hser
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, one_smul, zero_add] at h1
    exact h1.congr_fun fun _ ↦ rfl
  have hdom : HasSum (fun k : ℕ ↦ ‖Z‖ * ((k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k))
      (‖Z‖ * Real.exp ‖Z‖) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖Z‖).mul_left ‖Z‖
  rw [← hsub.tsum_eq]
  have htsum_le : ‖∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • Z ^ (k + 1)‖ ≤
      ‖Z‖ * Real.exp ‖Z‖ := by
    refine tsum_of_norm_bounded hdom fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity), pow_succ']
    have hpow : ‖Z * Z ^ k‖ ≤ ‖Z‖ * ‖Z‖ ^ k := by
      rcases k with _ | k
      · simp only [pow_zero, mul_one]; exact le_rfl
      · calc ‖Z * Z ^ (k + 1)‖ ≤ ‖Z‖ * ‖Z ^ (k + 1)‖ := norm_mul_le _ _
          _ ≤ ‖Z‖ * ‖Z‖ ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (norm_pow_le' _ k.succ_pos) (norm_nonneg _)
    have hfac : (((k + 1).factorial : ℝ))⁻¹ ≤ (k.factorial : ℝ)⁻¹ := by
      gcongr; exact Nat.le_succ k
    calc (((k + 1).factorial : ℝ))⁻¹ * ‖Z * Z ^ k‖
        ≤ (k.factorial : ℝ)⁻¹ * (‖Z‖ * ‖Z‖ ^ k) :=
          mul_le_mul hfac hpow (norm_nonneg _) (by positivity)
      _ = ‖Z‖ * ((k.factorial : ℝ)⁻¹ * ‖Z‖ ^ k) := by ring
  have hexp_le : Real.exp (s * ‖M‖) ≤ Real.exp ‖M‖ :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg M) hs1)
  calc ‖∑' k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • Z ^ (k + 1)‖
      ≤ ‖Z‖ * Real.exp ‖Z‖ := htsum_le
    _ = (s * ‖M‖) * Real.exp (s * ‖M‖) := by rw [hZ_norm]
    _ ≤ (s * ‖M‖) * Real.exp ‖M‖ := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = (‖M‖ * Real.exp ‖M‖) * s := by ring

private lemma norm_exp_smul_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖NormedSpace.exp ((-s) • M)‖ ≤ Real.exp ‖M‖ := by
  let : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.l2OpNormedAlgebraReal
  let +nondep : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  calc ‖NormedSpace.exp ((-s) • M)‖
      ≤ Real.exp ‖(-s) • M‖ := TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le _
    _ = Real.exp (s * ‖M‖) := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0]
    _ ≤ Real.exp ‖M‖ := Real.exp_le_exp.mpr (mul_le_of_le_one_left (norm_nonneg M) hs1)

private lemma norm_ouCovDiff_le_const_mul {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let Ft := gaussianCouplingKronecker n N F
    let S := gaussianSpinCov n N F
    ‖ouCovDiff n N F s‖ ≤ ‖S‖ * (1 + Real.exp ‖Ft‖) * (‖Ft‖ * Real.exp ‖Ft‖) * s := by
  intro Ft S
  let A := ouDriftMatrix n N F s
  have hA1 : ‖A - 1‖ ≤ (‖Ft‖ * Real.exp ‖Ft‖) * s := by
    dsimp only [A]; rw [ouDriftMatrix_def]; exact norm_exp_smul_sub_one_le Ft hs0 hs1
  have hA : ‖A‖ ≤ Real.exp ‖Ft‖ := by
    dsimp only [A]; rw [ouDriftMatrix_def]; exact norm_exp_smul_le_exp Ft hs0 hs1
  have hsplit : ouCovDiff n N F s = (1 - A) * S + A * S * (1 - A) := by
    rw [ouCovDiff_def]
    change S - A * S * A = (1 - A) * S + A * S * (1 - A)
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have h1A : ‖(1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) - A‖ = ‖A - 1‖ := norm_sub_rev 1 A
  rw [hsplit]
  calc ‖(1 - A) * S + A * S * (1 - A)‖
      ≤ ‖(1 - A) * S‖ + ‖A * S * (1 - A)‖ := norm_add_le _ _
    _ ≤ ‖1 - A‖ * ‖S‖ + (‖A‖ * ‖S‖) * ‖1 - A‖ :=
        add_le_add (norm_mul_le _ _)
          ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
    _ = ‖S‖ * (1 + ‖A‖) * ‖A - 1‖ := by rw [h1A]; ring
    _ ≤ ‖S‖ * (1 + Real.exp ‖Ft‖) * ((‖Ft‖ * Real.exp ‖Ft‖) * s) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg S)) hA1
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma norm_cfc_sqrt_ouCovDiff_apply_le {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {s : ℝ} (hs : 0 ≤ s) (y : GaussianSpinConfig n N) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s)) y‖ ≤
      Real.sqrt ‖ouCovDiff n N F s‖ * ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    Real.sq_sqrt (norm_nonneg _), EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hB_sq : CFC.sqrt (ouCovDiff n N F s) * CFC.sqrt (ouCovDiff n N F s) =
      ouCovDiff n N F s :=
    CFC.sqrt_mul_sqrt_self _ (ouCovDiff_posSemidef hF.1 hs).nonneg
  have hB_T : Matrix.transpose (CFC.sqrt (ouCovDiff n N F s)) =
      CFC.sqrt (ouCovDiff n N F s) := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F s))).isHermitian.eq
  have hquad : ∑ i : Fin N × Fin n,
      ((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s)) y).ofLp i) ^ 2 =
      y.ofLp ⬝ᵥ ((ouCovDiff n N F s) *ᵥ y.ofLp) := by
    have hB_ofLp : (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s)) y).ofLp =
        Matrix.mulVec (CFC.sqrt (ouCovDiff n N F s)) y.ofLp := by
      rw [Matrix.toEuclideanCLM_apply]; rfl
    rw [hB_ofLp]
    conv_rhs => rw [← hB_sq, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec, sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    have hpq := congrFun (congrFun hB_T q) p
    dsimp only [Matrix.transpose_apply] at hpq
    rw [hpq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hquad]
  have hinner : y.ofLp ⬝ᵥ ((ouCovDiff n N F s) *ᵥ y.ofLp) =
      ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F s) y⟫ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply]
    change y.ofLp p * ∑ q, ouCovDiff n N F s p q * y.ofLp q =
      (∑ q, ouCovDiff n N F s p q * y.ofLp q) * y.ofLp p
    ring
  rw [hinner]
  calc ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F s) y⟫
      ≤ ‖y‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F s) y‖ := real_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouCovDiff n N F s)‖ * ‖y‖) := by
        gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖y‖ * (‖ouCovDiff n N F s‖ * ‖y‖) := by
        gcongr; exact (Matrix.l2_opNorm_def _).symm.le
    _ = ‖ouCovDiff n N F s‖ * ‖y‖ ^ 2 := by ring

private lemma tendsto_slope_ouDriftMatrix_zero (n N : ℕ) (F : Matrix (Fin N) (Fin N) ℝ) :
    Tendsto (fun s : ℝ ↦ (s⁻¹) • (ouDriftMatrix n N F s - 1)) (𝓝[>] 0)
      (𝓝 (-gaussianCouplingKronecker n N F)) := by
  let Ft := gaussianCouplingKronecker n N F
  have hnorm : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(s⁻¹) • (ouDriftMatrix n N F s - 1) - (-Ft)‖ < ε := by
    let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
      .restrictScalars ℚ ℝ _
    have h1 := (_root_.hasDerivAt_exp_smul_const (𝕂 := ℝ) Ft _).scomp (0 : ℝ)
      (hasDerivAt_id (0 : ℝ)).neg
    have h0 := h1.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ (hx : (0 : ℝ) < _) ↦ hx.ne')
    have htend := Metric.tendsto_nhds.mp h0
    intro ε hε
    simpa [ouDriftMatrix_def, Ft, dist_eq_norm, sub_zero, zero_smul, NormedSpace.exp_zero,
      one_mul, neg_one_smul] using htend ε hε
  change Tendsto (fun s p q ↦ ((s⁻¹) • (ouDriftMatrix n N F s - 1)) p q) (𝓝[>] 0)
    (𝓝 fun p q ↦ (-Ft) p q)
  rw [tendsto_pi_nhds]; intro p; rw [tendsto_pi_nhds]; intro q
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hnorm ε hε] with s hs
  rw [Real.dist_eq]
  change |((s⁻¹) • (ouDriftMatrix n N F s - 1) - (-Ft)) p q| < ε
  rw [← Real.norm_eq_abs]
  exact (Matrix.norm_apply_le_l2_opNorm _ p q).trans_lt hs

private lemma tendsto_slope_ouCovDiff_zero {n N : ℕ} {F : Matrix (Fin N) (Fin N) ℝ}
    (hF : F.PosDef) :
    Tendsto (fun s : ℝ ↦ (s⁻¹) • (ouCovDiff n N F s - 0)) (𝓝[>] 0)
      (𝓝 (2 • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ))) := by
  let S := gaussianSpinCov n N F
  let Ft := gaussianCouplingKronecker n N F
  have hnorm : ∀ ε > 0, ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ‖(s⁻¹) • (ouCovDiff n N F s - 0) -
        (2 • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ))‖ < ε := by
    let : NormedAlgebra ℝ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
      Matrix.l2OpNormedAlgebraReal
    let +nondep : NormedAlgebra ℚ (Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) :=
      .restrictScalars ℚ ℝ _
    have hA := (_root_.hasDerivAt_exp_smul_const (𝕂 := ℝ) Ft _).scomp (0 : ℝ)
      (hasDerivAt_id (0 : ℝ)).neg
    have hprod := (hA.mul_const S).mul hA
    have hsub := hprod.const_sub S
    have h0 := hsub.tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi (0 : ℝ)) fun _ (hx : (0 : ℝ) < _) ↦ hx.ne')
    have htend := Metric.tendsto_nhds.mp h0
    have hS_unit : IsUnit S.det := by
      dsimp only [S]; rw [gaussianSpinCov_eq_kronecker]
      exact (hF.inv.kronecker Matrix.PosDef.one).det_pos.ne'.isUnit
    have hFS : Ft * S = 1 := by
      dsimp only [Ft, S]; rw [← gaussianSpinCov_inv_eq hF]
      exact Matrix.nonsing_inv_mul _ hS_unit
    have hSF : S * Ft = 1 := by
      dsimp only [Ft, S]; rw [← gaussianSpinCov_inv_eq hF]
      exact Matrix.mul_nonsing_inv _ hS_unit
    have hexp0 : ((fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) 0 = 1 := by
      simp only [Function.comp_apply, Pi.neg_apply, id_eq, neg_zero, zero_smul, exp_zero]
    have h_deriv : -((-1 : ℝ) • (exp ((-id) (0 : ℝ) • Ft) * Ft) * S *
          ((fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) 0 +
        ((fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) 0 * S *
          (-1 : ℝ) • (exp ((-id) (0 : ℝ) • Ft) * Ft)) =
        2 • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) := by
      have h0e : exp ((-id) (0 : ℝ) • Ft) = 1 := by
        simp only [Pi.neg_apply, id_eq, neg_zero, zero_smul, exp_zero]
      rw [h0e, hexp0, one_mul, mul_one, one_mul, neg_one_smul, neg_mul, mul_neg, hFS, hSF,
        ← neg_add, neg_neg, ← two_smul ℕ]
    intro ε hε
    filter_upwards [htend ε hε] with s hs
    have h_s : S - ((fun y ↦ ((fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) y * S) *
        (fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) (0 + s) = ouCovDiff n N F s := by
      rw [ouCovDiff_def, ouDriftMatrix_def]
      simp only [zero_add, Function.comp_apply, Pi.neg_apply, id_eq, Pi.mul_apply]; rfl
    have h_0 : S - ((fun y ↦ ((fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) y * S) *
        (fun u : ℝ ↦ exp (u • Ft)) ∘ (-id)) 0 = 0 := by
      simp only [Pi.mul_apply, hexp0, one_mul, mul_one, sub_self]
    rwa [dist_eq_norm, h_s, h_0, h_deriv] at hs
  change Tendsto (fun s p q ↦ ((s⁻¹) • (ouCovDiff n N F s - 0)) p q) (𝓝[>] 0)
    (𝓝 fun p q ↦ (2 • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) p q)
  rw [tendsto_pi_nhds]; intro p; rw [tendsto_pi_nhds]; intro q
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hnorm ε hε] with s hs
  rw [Real.dist_eq, ← Matrix.sub_apply, ← Real.norm_eq_abs]
  exact (Matrix.norm_apply_le_l2_opNorm _ p q).trans_lt hs

private lemma taylor_second_order_bound_euclid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → ℝ} (hu : ContDiff ℝ 3 u) {p₀ v : E} {C₃ : ℝ} (_hC₃0 : 0 ≤ C₃)
    (hC₃ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + r • v)‖ ≤ C₃) :
    |u (p₀ + v) - (u p₀ + fderiv ℝ u p₀ v +
        1 / 2 * fderiv ℝ (fderiv ℝ u) p₀ v v)| ≤ C₃ / 6 * ‖v‖ ^ 3 := by
  let φ : ℝ → ℝ := fun s ↦ u (p₀ + s • v)
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ p₀ + t • v) v s := fun s ↦ by
    simpa using (hasDerivAt_id s).smul_const v |>.const_add p₀
  have hd1 : ∀ s : ℝ, deriv φ s = fderiv ℝ u (p₀ + s • v) v := fun s ↦
    ((hu.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  have hd2 : ∀ s : ℝ, deriv (deriv φ) s = fderiv ℝ (fderiv ℝ u) (p₀ + s • v) v v := by
    intro s
    rw [funext hd1]
    have h1 : HasFDerivAt (fun z : E ↦ fderiv ℝ u z v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ u) (p₀ + s • v)))
        (p₀ + s • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (p₀ + s • v)
        (((hu.fderiv_right (m := 2) (by norm_num)).differentiable
          (by simp)).differentiableAt.hasFDerivAt)
    exact (h1.comp_hasDerivAt s (hline s)).deriv
  have hd3 : ∀ s : ℝ, deriv (deriv (deriv φ)) s =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v) v v v := by
    intro s
    rw [funext hd2]
    have h1 : HasFDerivAt (fun z : E ↦ fderiv ℝ (fderiv ℝ u) z v)
        ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp
          (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v))) (p₀ + s • v) :=
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).hasFDerivAt.comp (p₀ + s • v)
        ((((hu.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
          (by norm_num)).differentiable (by simp)).differentiableAt.hasFDerivAt)
    have h2 : HasFDerivAt (fun z : E ↦ fderiv ℝ (fderiv ℝ u) z v v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp
          ((ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v).comp
            (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v)))) (p₀ + s • v) :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (p₀ + s • v) h1
    exact (h2.comp_hasDerivAt s (hline s)).deriv
  have hφ_cd : ContDiff ℝ 3 φ :=
    hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hrem := TauCeti.abs_sub_taylorWithinEval_le (f := φ) (n := 2) (M := C₃ * ‖v‖ ^ 3)
    (x₀ := 0) (x := 1) (fun t _ ↦ hφ_cd.contDiffAt) fun s hs ↦ by
      rw [uIoo_of_le zero_le_one] at hs
      simp only [iteratedDeriv_succ, iteratedDeriv_zero, hd3 s]
      calc ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v) v v v‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v) v v‖ * ‖v‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v) v‖ * ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
        _ ≤ ((‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (p₀ + s • v)‖ * ‖v‖) * ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)) (norm_nonneg v)
        _ ≤ ((C₃ * ‖v‖) * ‖v‖) * ‖v‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hC₃ s ⟨hs.1.le, hs.2.le⟩) (norm_nonneg v))
                (norm_nonneg v)) (norm_nonneg v)
        _ = C₃ * ‖v‖ ^ 3 := by ring
  rw [TauCeti.taylorWithinEval_univ_two] at hrem
  have hφ0 : φ 0 = u p₀ := by simp [φ]
  have hφ1 : φ 1 = u (p₀ + v) := by simp [φ]
  rw [hφ0, hφ1, hd1 0, hd2 0] at hrem
  simp only [zero_smul, add_zero, sub_zero, one_pow, mul_one, abs_one,
    Nat.factorial_succ, Nat.factorial_zero, Nat.cast_mul] at hrem
  norm_num at hrem
  exact hrem.trans_eq (by ring)

private lemma ouMehlerOp_small_time_step {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {u : GaussianSpinConfig n N → ℝ} (hcdu : ContDiff ℝ ⊤ u)
    {C₀u : ℝ} {d₀u : ℕ} (hC₀u : 0 ≤ C₀u) (hb₀u : ∀ x, |u x| ≤ C₀u * (1 + ‖x‖) ^ d₀u)
    {C₂u : ℝ} {d₂u : ℕ} (hC₂u : 0 ≤ C₂u)
    (hb₂u : ∀ x, ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C₂u * (1 + ‖x‖) ^ d₂u)
    {C₃u : ℝ} {d₃u : ℕ} (hC₃u : 0 ≤ C₃u)
    (hb₃u : ∀ x, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x‖ ≤ C₃u * (1 + ‖x‖) ^ d₃u)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (x : GaussianSpinConfig n N) :
    let Ft := gaussianCouplingKronecker n N F
    let S := gaussianSpinCov n N F
    let KA : ℝ := ‖Ft‖ * Real.exp ‖Ft‖
    let KC : ℝ := ‖S‖ * (1 + Real.exp ‖Ft‖) * KA
    let KB : ℝ := KA + Real.sqrt KC
    let M_y : ℝ := ∫ y : GaussianSpinConfig n N, (1 + ‖y‖) ^ (d₃u + 3)
      ∂stdGaussian (GaussianSpinConfig n N)
    let K_rem : ℝ := 1 / 2 * C₂u * KA ^ 2 + C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * M_y
    |(ouMehlerOp n N F s u x - u x) / s -
      (fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x) +
       (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
         ((s⁻¹) * ouCovDiff n N F s p q) *
           fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))| ≤
      K_rem * Real.sqrt s * (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3) := by
  intro Ft S KA KC KB M_y K_rem
  let ν := stdGaussian (GaussianSpinConfig n N)
  have hKA : 0 ≤ KA := by positivity
  have hKC : 0 ≤ KC := by positivity
  have hKB : 0 ≤ KB := by positivity
  have hM_y : 0 ≤ M_y := integral_nonneg fun _ ↦ by positivity
  refine id ?_
  · let As := Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F s)
    let Bs := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (ouCovDiff n N F s))
    let δx : GaussianSpinConfig n N := As x - x
    let Δ : GaussianSpinConfig n N → GaussianSpinConfig n N := fun y ↦ δx + Bs y
    let R : GaussianSpinConfig n N → ℝ := fun y ↦
      u (x + Δ y) - (u x + fderiv ℝ u x (Δ y) + 1 / 2 * fderiv ℝ (fderiv ℝ u) x (Δ y) (Δ y))
    have hsub : δx = Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F s - 1) x := by
      ext p
      dsimp only [δx, As]
      rw [WithLp.ofLp_sub, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
      change (∑ q, ouDriftMatrix n N F s p q * x.ofLp q) - x.ofLp p =
        ∑ q, (ouDriftMatrix n N F s p q -
          (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ) p q) * x.ofLp q
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sub_mul, Finset.sum_sub_distrib]
    have hδx_norm : ‖δx‖ ≤ KA * s * (1 + ‖x‖) := by
      rw [hsub]
      have hA1 : ‖ouDriftMatrix n N F s - 1‖ ≤ KA * s := by
        rw [ouDriftMatrix_def]; exact norm_exp_smul_sub_one_le Ft hs0.le hs1
      calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (ouDriftMatrix n N F s - 1) x‖
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N × Fin n)
                (ouDriftMatrix n N F s - 1)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖ouDriftMatrix n N F s - 1‖ * ‖x‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
        _ ≤ (KA * s) * (1 + ‖x‖) :=
            mul_le_mul hA1 (by linarith [norm_nonneg x]) (norm_nonneg x) (by positivity)
        _ = KA * s * (1 + ‖x‖) := by ring
    have hBs_norm : ∀ y : GaussianSpinConfig n N,
        ‖Bs y‖ ≤ Real.sqrt KC * Real.sqrt s * (1 + ‖y‖) := fun y ↦ by
      have hC : ‖ouCovDiff n N F s‖ ≤ KC * s := norm_ouCovDiff_le_const_mul hs0.le hs1
      calc ‖Bs y‖ ≤ Real.sqrt ‖ouCovDiff n N F s‖ * ‖y‖ :=
            norm_cfc_sqrt_ouCovDiff_apply_le hF hs0.le y
        _ ≤ Real.sqrt (KC * s) * (1 + ‖y‖) :=
            mul_le_mul (Real.sqrt_le_sqrt hC) (by linarith [norm_nonneg y]) (norm_nonneg y)
              (Real.sqrt_nonneg _)
        _ = Real.sqrt KC * Real.sqrt s * (1 + ‖y‖) := by rw [Real.sqrt_mul hKC]
    have hs_le_sqrt : s ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by nlinarith)
    have hΔ_norm : ∀ y : GaussianSpinConfig n N,
        ‖Δ y‖ ≤ KB * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := fun y ↦ by
      have h1 : ‖δx‖ ≤ KA * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := by
        calc ‖δx‖ ≤ KA * s * (1 + ‖x‖) := hδx_norm
          _ ≤ KA * Real.sqrt s * (1 + ‖x‖) := by gcongr
          _ ≤ KA * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) :=
              le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y])
      have h2 : ‖Bs y‖ ≤ Real.sqrt KC * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := by
        calc ‖Bs y‖ ≤ Real.sqrt KC * Real.sqrt s * (1 + ‖y‖) := hBs_norm y
          _ ≤ (Real.sqrt KC * Real.sqrt s * (1 + ‖y‖)) * (1 + ‖x‖) :=
              le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg x])
          _ = Real.sqrt KC * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := by ring
      calc ‖Δ y‖ ≤ ‖δx‖ + ‖Bs y‖ := norm_add_le _ _
        _ ≤ KA * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) +
              Real.sqrt KC * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := add_le_add h1 h2
        _ = KB * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := by dsimp only [KB]; ring
    have hR_bound : ∀ y : GaussianSpinConfig n N,
        |R y| ≤ C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
          (1 + ‖x‖) ^ (d₃u + 3) * (1 + ‖y‖) ^ (d₃u + 3) := fun y ↦ by
      have htb := taylor_second_order_bound_euclid (hcdu.of_le (by simp)) (p₀ := x) (v := Δ y)
        (C₃ := C₃u * ((1 + KB) * (1 + ‖x‖) * (1 + ‖y‖)) ^ d₃u) (by positivity)
        fun r ⟨hr0, hr1⟩ ↦ by
          have h1 : 1 + ‖x + r • Δ y‖ ≤ (1 + KB) * (1 + ‖x‖) * (1 + ‖y‖) := by
            have ht := norm_add_le x (r • Δ y)
            rw [norm_smul, Real.norm_of_nonneg hr0] at ht
            have hrΔ : r * ‖Δ y‖ ≤ KB * (1 + ‖x‖) * (1 + ‖y‖) := by
              have hsr : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
              have hΔ1 : ‖Δ y‖ ≤ KB * (1 + ‖x‖) * (1 + ‖y‖) := by
                calc ‖Δ y‖ ≤ KB * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖) := hΔ_norm y
                  _ ≤ KB * 1 * (1 + ‖x‖) * (1 + ‖y‖) := by gcongr
                  _ = KB * (1 + ‖x‖) * (1 + ‖y‖) := by ring
              calc r * ‖Δ y‖ ≤ 1 * ‖Δ y‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)
                _ = ‖Δ y‖ := one_mul _
                _ ≤ KB * (1 + ‖x‖) * (1 + ‖y‖) := hΔ1
            calc 1 + ‖x + r • Δ y‖ ≤ 1 + (‖x‖ + r * ‖Δ y‖) := by gcongr
              _ ≤ (1 + ‖x‖) + KB * (1 + ‖x‖) * (1 + ‖y‖) := by linarith [hrΔ]
              _ ≤ (1 + ‖x‖) * (1 + ‖y‖) + KB * (1 + ‖x‖) * (1 + ‖y‖) := by
                  gcongr
                  exact le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg y])
              _ = (1 + KB) * (1 + ‖x‖) * (1 + ‖y‖) := by ring
          exact (hb₃u (x + r • Δ y)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [norm_nonneg (x + r • Δ y)]) h1 d₃u) hC₃u)
      have hcube : ‖Δ y‖ ^ 3 ≤
          KB ^ 3 * (s * Real.sqrt s) * (1 + ‖x‖) ^ 3 * (1 + ‖y‖) ^ 3 := by
        have hpow3 := pow_le_pow_left₀ (norm_nonneg _) (hΔ_norm y) 3
        have hsq_s : Real.sqrt s ^ 3 = s * Real.sqrt s := by
          calc Real.sqrt s ^ 3 = Real.sqrt s ^ 2 * Real.sqrt s := by ring
            _ = s * Real.sqrt s := by rw [Real.sq_sqrt hs0.le]
        calc ‖Δ y‖ ^ 3 ≤ (KB * Real.sqrt s * (1 + ‖x‖) * (1 + ‖y‖)) ^ 3 := hpow3
          _ = KB ^ 3 * (Real.sqrt s ^ 3) * (1 + ‖x‖) ^ 3 * (1 + ‖y‖) ^ 3 := by ring
          _ = KB ^ 3 * (s * Real.sqrt s) * (1 + ‖x‖) ^ 3 * (1 + ‖y‖) ^ 3 := by rw [hsq_s]
      calc |R y| ≤ C₃u * ((1 + KB) * (1 + ‖x‖) * (1 + ‖y‖)) ^ d₃u / 6 * ‖Δ y‖ ^ 3 := htb
        _ ≤ C₃u * ((1 + KB) * (1 + ‖x‖) * (1 + ‖y‖)) ^ d₃u / 6 *
              (KB ^ 3 * (s * Real.sqrt s) * (1 + ‖x‖) ^ 3 * (1 + ‖y‖) ^ 3) := by gcongr
        _ = C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
              (1 + ‖x‖) ^ (d₃u + 3) * (1 + ‖y‖) ^ (d₃u + 3) := by
            rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    have hu_int : Integrable (fun y ↦ u (x + Δ y)) ν :=
      integrable_poly_stdGaussian _
        (hcdu.continuous.comp
          (continuous_const.add (continuous_const.add Bs.continuous))).measurable
        (C := C₀u * (1 + ‖x‖ + ‖δx‖ + ‖Bs‖) ^ d₀u) (d := d₀u) fun y ↦ by
          have hnorm : 1 + ‖x + Δ y‖ ≤ (1 + ‖x‖ + ‖δx‖ + ‖Bs‖) * (1 + ‖y‖) := by
            have ht1 := norm_add_le x (Δ y)
            have ht2 := norm_add_le δx (Bs y)
            have hb := Bs.le_opNorm y
            nlinarith [norm_nonneg x, norm_nonneg δx, norm_nonneg Bs, norm_nonneg y]
          exact ((hb₀u (x + Δ y)).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith [norm_nonneg (x + Δ y)]) hnorm _) hC₀u)).trans_eq
            (by rw [mul_pow]; ring)
    have hCLM_Bs_int : ∀ L : GaussianSpinConfig n N →L[ℝ] ℝ, Integrable (fun y ↦ L (Bs y)) ν :=
      fun L ↦ integrable_poly_stdGaussian _ (L.continuous.comp Bs.continuous).measurable
        (C := ‖L‖ * ‖Bs‖) (d := 1) fun y ↦ by
          rw [pow_one, ← Real.norm_eq_abs]
          calc ‖L (Bs y)‖ ≤ ‖L‖ * ‖Bs y‖ := L.le_opNorm _
            _ ≤ ‖L‖ * (‖Bs‖ * ‖y‖) := by gcongr; exact Bs.le_opNorm y
            _ ≤ ‖L‖ * ‖Bs‖ * (1 + ‖y‖) := by
                nlinarith [norm_nonneg L, norm_nonneg Bs, norm_nonneg y]
    have hCLM_Bs_zero : ∀ L : GaussianSpinConfig n N →L[ℝ] ℝ, ∫ y, L (Bs y) ∂ν = 0 := fun L ↦ by
      have hexp : ∀ y : GaussianSpinConfig n N,
          L (Bs y) = ∑ p : Fin N × Fin n,
            L (Bs (EuclideanSpace.single p 1)) * y.ofLp p := fun y ↦ by
        have hy : y = ∑ p : Fin N × Fin n, y.ofLp p • EuclideanSpace.single p 1 := by
          ext q; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
        conv_lhs => rw [hy, map_sum, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, map_smul, smul_eq_mul, mul_comm]
      rw [integral_congr_ae (ae_of_all _ hexp)]
      rw [integral_finsetSum Finset.univ fun p _ ↦
        (integrable_poly_stdGaussian (fun y : GaussianSpinConfig n N ↦ y.ofLp p)
          (continuous_coord p).measurable
          (C := 1) (d := 1) fun y ↦ by
            rw [pow_one, one_mul, ← Real.norm_eq_abs]
            exact (PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg y])).const_mul _]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_const_mul, integral_coord_stdGaussian_eq_zero p, mul_zero]
    have hbil_quad_int : Integrable (fun y ↦ fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y)) ν :=
      integrable_poly_stdGaussian _
        (((fderiv ℝ (fderiv ℝ u) x).continuous.comp Bs.continuous).clm_apply
          Bs.continuous).measurable
        (C := ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖Bs‖ ^ 2) (d := 2) fun y ↦ by
          rw [← Real.norm_eq_abs]
          calc ‖fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y)‖
              ≤ ‖fderiv ℝ (fderiv ℝ u) x (Bs y)‖ * ‖Bs y‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖Bs y‖) * ‖Bs y‖ := by
                gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * (‖Bs‖ * ‖y‖)) * (‖Bs‖ * ‖y‖) := by
                gcongr <;> exact Bs.le_opNorm y
            _ = ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖Bs‖ ^ 2 * ‖y‖ ^ 2 := by ring
            _ ≤ ‖fderiv ℝ (fderiv ℝ u) x‖ * ‖Bs‖ ^ 2 * (1 + ‖y‖) ^ 2 := by
                gcongr; linarith [norm_nonneg y]
    have hbil_quad_eq : ∫ y, fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) ∂ν =
        ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
          ouCovDiff n N F s p q *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
      have hB_sq : CFC.sqrt (ouCovDiff n N F s) * (CFC.sqrt (ouCovDiff n N F s))ᵀ =
          ouCovDiff n N F s := by
        have hT : (CFC.sqrt (ouCovDiff n N F s))ᵀ = CFC.sqrt (ouCovDiff n N F s) := by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
          exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (ouCovDiff n N F s))).isHermitian.eq
        rw [hT]
        exact CFC.sqrt_mul_sqrt_self _ (ouCovDiff_posSemidef hF.1 hs0.le).nonneg
      have hexp : ∀ y : GaussianSpinConfig n N,
          fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) =
            ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
              ((Bs y).ofLp p * (Bs y).ofLp q) *
                fderiv ℝ (fderiv ℝ u) x
                  (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
        intro y
        have hBy : Bs y = ∑ p : Fin N × Fin n, (Bs y).ofLp p • EuclideanSpace.single p 1 := by
          ext q; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.single_apply]
        conv_lhs => arg 1; rw [hBy, map_sum]
        rw [sum_apply]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, smul_apply, smul_eq_mul]
        conv_lhs => arg 2; rw [hBy, map_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [map_smul, smul_eq_mul]; ring
      rw [integral_congr_ae (ae_of_all _ hexp)]
      have hint_pq : ∀ p q : Fin N × Fin n, Integrable (fun y : GaussianSpinConfig n N ↦
          ((Bs y).ofLp p * (Bs y).ofLp q) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) ν :=
        fun p q ↦ integrable_poly_stdGaussian _
          ((((continuous_coord p).comp Bs.continuous).mul
            ((continuous_coord q).comp Bs.continuous)).mul continuous_const).measurable
          (C := ‖Bs‖ ^ 2 * |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1)
            (EuclideanSpace.single q 1)|) (d := 2) fun y ↦ by
            rw [abs_mul, abs_mul]
            have hB_pt : ∀ r : Fin N × Fin n, |(Bs y).ofLp r| ≤ ‖Bs‖ * (1 + ‖y‖) := fun r ↦ by
              rw [← Real.norm_eq_abs]
              exact (PiLp.norm_apply_le _ _).trans ((Bs.le_opNorm y).trans
                (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg y]) (norm_nonneg Bs)))
            have hp := hB_pt p
            have hq := hB_pt q
            calc |(Bs y).ofLp p| * |(Bs y).ofLp q| * |fderiv ℝ (fderiv ℝ u) x
                    (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)|
                ≤ (‖Bs‖ * (1 + ‖y‖)) * (‖Bs‖ * (1 + ‖y‖)) * |fderiv ℝ (fderiv ℝ u) x
                    (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| := by gcongr
              _ = ‖Bs‖ ^ 2 * |fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1)
                    (EuclideanSpace.single q 1)| * (1 + ‖y‖) ^ 2 := by ring
      rw [integral_finsetSum Finset.univ fun p _ ↦
        integrable_finsetSum Finset.univ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun q _ ↦ hint_pq p q]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [integral_mul_const]
      congr 1
      have hcoord : ∀ y : GaussianSpinConfig n N,
          (Bs y).ofLp p * (Bs y).ofLp q =
            ∑ r₁ : Fin N × Fin n, ∑ r₂ : Fin N × Fin n,
              (CFC.sqrt (ouCovDiff n N F s) p r₁ * CFC.sqrt (ouCovDiff n N F s) q r₂) *
                (y.ofLp r₁ * y.ofLp r₂) := fun y ↦ by
        have hp1 : (Bs y).ofLp p = ∑ r₁, CFC.sqrt (ouCovDiff n N F s) p r₁ * y.ofLp r₁ := by
          rw [Matrix.toEuclideanCLM_apply]; rfl
        have hq1 : (Bs y).ofLp q = ∑ r₂, CFC.sqrt (ouCovDiff n N F s) q r₂ * y.ofLp r₂ := by
          rw [Matrix.toEuclideanCLM_apply]; rfl
        rw [hp1, hq1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
      rw [integral_congr_ae (ae_of_all _ hcoord)]
      have hint_r : ∀ r₁ r₂ : Fin N × Fin n, Integrable (fun y : GaussianSpinConfig n N ↦
          (CFC.sqrt (ouCovDiff n N F s) p r₁ * CFC.sqrt (ouCovDiff n N F s) q r₂) *
            (y.ofLp r₁ * y.ofLp r₂)) ν := fun r₁ r₂ ↦
        integrable_poly_stdGaussian _
          (continuous_const.mul ((continuous_coord r₁).mul (continuous_coord r₂))).measurable
          (C := |CFC.sqrt (ouCovDiff n N F s) p r₁ * CFC.sqrt (ouCovDiff n N F s) q r₂|) (d := 2)
          fun y ↦ by
            rw [abs_mul, abs_mul (y.ofLp r₁), sq]
            have hr : ∀ r : Fin N × Fin n, |y.ofLp r| ≤ 1 + ‖y‖ := fun r ↦ by
              rw [← Real.norm_eq_abs]
              exact (PiLp.norm_apply_le _ _).trans (by linarith [norm_nonneg y])
            have hr1 := hr r₁
            have hr2 := hr r₂
            gcongr
      rw [integral_finsetSum Finset.univ fun r₁ _ ↦
        integrable_finsetSum Finset.univ fun r₂ _ ↦ hint_r r₁ r₂]
      have hsum_r : (∑ r₁ : Fin N × Fin n,
          ∫ y, ∑ r₂ : Fin N × Fin n,
            (CFC.sqrt (ouCovDiff n N F s) p r₁ * CFC.sqrt (ouCovDiff n N F s) q r₂) *
              (y.ofLp r₁ * y.ofLp r₂) ∂ν) =
          ∑ r₁ : Fin N × Fin n,
            CFC.sqrt (ouCovDiff n N F s) p r₁ * CFC.sqrt (ouCovDiff n N F s) q r₁ := by
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        rw [integral_finsetSum Finset.univ fun r₂ _ ↦ hint_r r₁ r₂]
        dsimp only [ν]
        simp only [integral_const_mul, integral_coord_mul_coord_stdGaussian, mul_ite, mul_one,
          mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_r]
      have hm := congrFun (congrFun hB_sq p) q
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hm
    have hR_int : Integrable R ν :=
      integrable_poly_stdGaussian R
        ((hcdu.continuous.comp (continuous_const.add (continuous_const.add Bs.continuous))).sub
          (((continuous_const.add ((fderiv ℝ u x).continuous.comp
            (continuous_const.add Bs.continuous))).add
            (continuous_const.mul (((fderiv ℝ (fderiv ℝ u) x).continuous.comp
              (continuous_const.add Bs.continuous)).clm_apply
              (continuous_const.add Bs.continuous)))))).measurable
        (C := C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) * (1 + ‖x‖) ^ (d₃u + 3))
        (d := d₃u + 3) hR_bound
    have hM_eq : ouMehlerOp n N F s u x - u x =
        ∫ y, (u (x + Δ y) - u x) ∂ν := by
      rw [ouMehlerOp_def, integral_sub hu_int (integrable_const (u x)),
        integral_const, probReal_univ, one_smul]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only [Δ, δx, As, Bs]; congr 1; abel
    have hsplit_u : ∀ y : GaussianSpinConfig n N,
        u (x + Δ y) - u x =
          fderiv ℝ u x δx + fderiv ℝ u x (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx +
          fderiv ℝ (fderiv ℝ u) x δx (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) + R y := by
      intro y
      have hsymm_bil : fderiv ℝ (fderiv ℝ u) x (Bs y) δx =
          fderiv ℝ (fderiv ℝ u) x δx (Bs y) :=
        (ContDiffAt.isSymmSndFDerivAt hcdu.contDiffAt (by simp)).eq (Bs y) δx
      dsimp only [R]
      have hlin : fderiv ℝ u x (Δ y) = fderiv ℝ u x δx + fderiv ℝ u x (Bs y) := by
        simp [Δ, map_add]
      have hbil : fderiv ℝ (fderiv ℝ u) x (Δ y) (Δ y) =
          fderiv ℝ (fderiv ℝ u) x δx δx + fderiv ℝ (fderiv ℝ u) x δx (Bs y) +
          fderiv ℝ (fderiv ℝ u) x (Bs y) δx + fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) := by
        simp [Δ, map_add]; ring
      rw [hlin, hbil, hsymm_bil]; ring
    have hi1 : Integrable (fun _ : GaussianSpinConfig n N ↦ fderiv ℝ u x δx) ν := integrable_const _
    have hi3 : Integrable (fun _ : GaussianSpinConfig n N ↦
        1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx) ν := integrable_const _
    have hint_diff : (ouMehlerOp n N F s u x - u x) / s -
        (fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x) +
         (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
           ((s⁻¹) * ouCovDiff n N F s p q) *
             fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) =
        (1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx) / s + (∫ y, R y ∂ν) / s := by
      have h12 : Integrable (fun y ↦ fderiv ℝ u x δx + fderiv ℝ u x (Bs y)) ν :=
        hi1.add (hCLM_Bs_int (fderiv ℝ u x))
      have h123 : Integrable (fun y ↦ fderiv ℝ u x δx + fderiv ℝ u x (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx) ν := h12.add hi3
      have h1234 : Integrable (fun y ↦ fderiv ℝ u x δx + fderiv ℝ u x (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx +
          fderiv ℝ (fderiv ℝ u) x δx (Bs y)) ν :=
        h123.add (hCLM_Bs_int (fderiv ℝ (fderiv ℝ u) x δx))
      have h12345 : Integrable (fun y ↦ fderiv ℝ u x δx + fderiv ℝ u x (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx +
          fderiv ℝ (fderiv ℝ u) x δx (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y)) ν :=
        h1234.add (hbil_quad_int.const_mul (1 / 2))
      have hI1 : ∫ y, (fderiv ℝ u x δx + fderiv ℝ u x (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx + fderiv ℝ (fderiv ℝ u) x δx (Bs y) +
          1 / 2 * fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) + R y) ∂ν =
          (∫ y, fderiv ℝ u x δx ∂ν) + (∫ y, fderiv ℝ u x (Bs y) ∂ν) +
          (∫ y, 1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx ∂ν) +
          (∫ y, fderiv ℝ (fderiv ℝ u) x δx (Bs y) ∂ν) +
          (∫ y, 1 / 2 * fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) ∂ν) + ∫ y, R y ∂ν := by
        rw [integral_add h12345 hR_int, integral_add h1234 (hbil_quad_int.const_mul (1 / 2)),
          integral_add h123 (hCLM_Bs_int _), integral_add h12 hi3,
          integral_add hi1 (hCLM_Bs_int _)]
      have hI2 : ∫ y, 1 / 2 * fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) ∂ν =
          1 / 2 * ∫ y, fderiv ℝ (fderiv ℝ u) x (Bs y) (Bs y) ∂ν :=
        integral_const_mul (1 / 2 : ℝ) _
      rw [hM_eq, integral_congr_ae (ae_of_all _ hsplit_u), hI1,
        integral_const, integral_const, probReal_univ, one_smul, one_smul,
        hCLM_Bs_zero (fderiv ℝ u x), hCLM_Bs_zero (fderiv ℝ (fderiv ℝ u) x δx),
        hI2, hbil_quad_eq]
      have hδx_eq : (s⁻¹) • δx =
          Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x := by
        rw [hsub]; ext p
        rw [WithLp.ofLp_smul, Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply]
        change s⁻¹ * ∑ q, (ouDriftMatrix n N F s - 1) p q * x.ofLp q =
          ∑ q, (s⁻¹ * (ouDriftMatrix n N F s - 1) p q) * x.ofLp q
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      have hlin_s : fderiv ℝ u x δx / s =
          fderiv ℝ u x
            (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x) := by
        rw [← hδx_eq, map_smul, smul_eq_mul]; ring
      have hquad_s : ((1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
          ouCovDiff n N F s p q *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) / s =
          (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
            ((s⁻¹) * ouCovDiff n N F s p q) *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      rw [add_zero, add_zero, add_div, add_div, add_div, hlin_s, hquad_s]
      ring
    rw [hint_diff]
    have ht1 : |(1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx) / s| ≤
        1 / 2 * C₂u * KA ^ 2 * Real.sqrt s * (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3) := by
      rw [abs_div, abs_of_pos hs0, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hb : |fderiv ℝ (fderiv ℝ u) x δx δx| ≤
          C₂u * KA ^ 2 * (s * s) * (1 + ‖x‖) ^ (d₂u + 2) := by
        calc |fderiv ℝ (fderiv ℝ u) x δx δx|
            = ‖fderiv ℝ (fderiv ℝ u) x δx δx‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ (fderiv ℝ u) x δx‖ * ‖δx‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ u) x‖ * ‖δx‖) * ‖δx‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C₂u * (1 + ‖x‖) ^ d₂u * (KA * s * (1 + ‖x‖))) * (KA * s * (1 + ‖x‖)) :=
              mul_le_mul (mul_le_mul (hb₂u x) hδx_norm (norm_nonneg _) (by positivity))
                hδx_norm (norm_nonneg _) (by positivity)
          _ = C₂u * KA ^ 2 * (s * s) * (1 + ‖x‖) ^ (d₂u + 2) := by rw [pow_add]; ring
      have hdiv_s : 1 / 2 * (C₂u * KA ^ 2 * (s * s) * (1 + ‖x‖) ^ (d₂u + 2)) / s =
          1 / 2 * C₂u * KA ^ 2 * s * (1 + ‖x‖) ^ (d₂u + 2) := by
        field_simp [hs0.ne']
      have hm1 := poly_bound_monotone' x (le_max_left (d₂u + 2) (d₃u + 3))
      calc (1 / 2 * |fderiv ℝ (fderiv ℝ u) x δx δx|) / s
          ≤ (1 / 2 * (C₂u * KA ^ 2 * (s * s) * (1 + ‖x‖) ^ (d₂u + 2))) / s := by gcongr
        _ = 1 / 2 * C₂u * KA ^ 2 * s * (1 + ‖x‖) ^ (d₂u + 2) := hdiv_s
        _ ≤ 1 / 2 * C₂u * KA ^ 2 * Real.sqrt s * (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3) := by
            gcongr
    have ht2 : |(∫ y, R y ∂ν) / s| ≤
        C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * M_y * Real.sqrt s *
          (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3) := by
      rw [abs_div, abs_of_pos hs0]
      have hint_R_le : |∫ y, R y ∂ν| ≤
          C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
            (1 + ‖x‖) ^ (d₃u + 3) * M_y := by
        have hdom_int : Integrable (fun y : GaussianSpinConfig n N ↦
            C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
              (1 + ‖x‖) ^ (d₃u + 3) * (1 + ‖y‖) ^ (d₃u + 3)) ν :=
          (integrable_poly_stdGaussian (fun y : GaussianSpinConfig n N ↦ (1 + ‖y‖) ^ (d₃u + 3))
            ((continuous_const.add continuous_norm).pow (d₃u + 3)).measurable
            (C := 1) (d := d₃u + 3) fun y ↦ by
              rw [one_mul, abs_of_nonneg (by positivity)]).const_mul _
        calc |∫ y, R y ∂ν| ≤ ∫ y, |R y| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ y, C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
                (1 + ‖x‖) ^ (d₃u + 3) * (1 + ‖y‖) ^ (d₃u + 3) ∂ν :=
              integral_mono hR_int.abs hdom_int hR_bound
          _ = C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
                (1 + ‖x‖) ^ (d₃u + 3) * M_y := integral_const_mul _ _
      have hdiv_s : (C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
          (1 + ‖x‖) ^ (d₃u + 3) * M_y) / s =
          C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * M_y * Real.sqrt s * (1 + ‖x‖) ^ (d₃u + 3) := by
        field_simp [hs0.ne']
      have hm2 := poly_bound_monotone' x (le_max_right (d₂u + 2) (d₃u + 3))
      calc |∫ y, R y ∂ν| / s
          ≤ (C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * (s * Real.sqrt s) *
              (1 + ‖x‖) ^ (d₃u + 3) * M_y) / s := by gcongr
        _ = C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * M_y * Real.sqrt s * (1 + ‖x‖) ^ (d₃u + 3) := hdiv_s
        _ ≤ C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * M_y * Real.sqrt s *
              (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3) := by
            gcongr
    calc |(1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx) / s + (∫ y, R y ∂ν) / s|
        ≤ |(1 / 2 * fderiv ℝ (fderiv ℝ u) x δx δx) / s| + |(∫ y, R y ∂ν) / s| := abs_add_le _ _
      _ ≤ _ := by dsimp only [K_rem]; linarith

lemma ouMehlerOp_small_time_bound_and_limit {n N : ℕ}
    {F : Matrix (Fin N) (Fin N) ℝ} (hF : IsFerromagneticCoupling F)
    {u : GaussianSpinConfig n N → ℝ} (hu : HasPolyGrowthDeriv3 u) :
    (∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧
      ∀ {s : ℝ}, 0 < s → s ≤ 1 → ∀ x : GaussianSpinConfig n N,
        |(ouMehlerOp n N F s u x - u x) / s| ≤ C * (1 + ‖x‖) ^ d) ∧
    (∀ x : GaussianSpinConfig n N,
      Tendsto (fun s : ℝ ↦ (ouMehlerOp n N F s u x - u x) / s) (𝓝[>] 0)
        (𝓝 (ouGeneratorApply n N F u x))) := by
  let ν := stdGaussian (GaussianSpinConfig n N)
  let Ft := gaussianCouplingKronecker n N F
  let S := gaussianSpinCov n N F
  obtain ⟨hcdu, ⟨C₀u, d₀u, hC₀u, hb₀u⟩, ⟨C₁u, d₁u, hC₁u, hb₁u⟩, ⟨C₂u, d₂u, hC₂u, hb₂u⟩,
    ⟨C₃u, d₃u, hC₃u, hb₃u⟩⟩ := hu
  let KA : ℝ := ‖Ft‖ * Real.exp ‖Ft‖
  let KC : ℝ := ‖S‖ * (1 + Real.exp ‖Ft‖) * KA
  have hKA : 0 ≤ KA := by positivity
  have hKC : 0 ≤ KC := by positivity
  let KB : ℝ := KA + Real.sqrt KC
  let M_y : ℝ := ∫ y : GaussianSpinConfig n N, (1 + ‖y‖) ^ (d₃u + 3) ∂ν
  let K_rem : ℝ := 1 / 2 * C₂u * KA ^ 2 + C₃u / 6 * (1 + KB) ^ d₃u * KB ^ 3 * M_y
  have hK_rem : 0 ≤ K_rem := by
    have : 0 ≤ KB := by positivity
    have : 0 ≤ M_y := integral_nonneg fun _ ↦ by positivity
    positivity
  let D_dom : ℕ := max (max (d₁u + 1) d₂u) (max (d₂u + 2) (d₃u + 3))
  refine ⟨⟨C₁u * KA + (1 / 2) * (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * KC * C₂u + K_rem,
      D_dom, by positivity, ?_⟩, ?_⟩
  · intro s hs0 hs1 x
    have hA1 : ‖(s⁻¹) • (ouDriftMatrix n N F s - 1)‖ ≤ KA := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0)]
      have h1 : ‖ouDriftMatrix n N F s - 1‖ ≤ KA * s := by
        rw [ouDriftMatrix_def]; exact norm_exp_smul_sub_one_le Ft hs0.le hs1
      calc s⁻¹ * ‖ouDriftMatrix n N F s - 1‖ ≤ s⁻¹ * (KA * s) := by gcongr
        _ = KA := by field_simp [hs0.ne']
    have hC1 : ∀ p q : Fin N × Fin n, |(s⁻¹) * ouCovDiff n N F s p q| ≤ KC := fun p q ↦ by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs0)]
      have hC : ‖ouCovDiff n N F s‖ ≤ KC * s := norm_ouCovDiff_le_const_mul hs0.le hs1
      have hpq : |ouCovDiff n N F s p q| ≤ KC * s := by
        rw [← Real.norm_eq_abs]
        exact (Matrix.norm_apply_le_l2_opNorm _ p q).trans hC
      calc s⁻¹ * |ouCovDiff n N F s p q| ≤ s⁻¹ * (KC * s) := by gcongr
        _ = KC := by field_simp [hs0.ne']
    have ht_lin : |fderiv ℝ u x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x)| ≤
        C₁u * KA * (1 + ‖x‖) ^ (d₁u + 1) := by
      calc |fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x)|
          = ‖fderiv ℝ u x
              (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ u x‖ *
              ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (C₁u * (1 + ‖x‖) ^ d₁u) * (KA * (1 + ‖x‖)) := by
            refine mul_le_mul (hb₁u x) ?_ (norm_nonneg _) (by positivity)
            calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x‖
                ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin N × Fin n)
                      ((s⁻¹) • (ouDriftMatrix n N F s - 1))‖ * ‖x‖ :=
                    ContinuousLinearMap.le_opNorm _ _
              _ = ‖(s⁻¹) • (ouDriftMatrix n N F s - 1)‖ * ‖x‖ := by
                    rw [Matrix.l2_opNorm_toEuclideanCLM]
              _ ≤ KA * (1 + ‖x‖) :=
                  mul_le_mul hA1 (by linarith [norm_nonneg x]) (norm_nonneg x) hKA
        _ = C₁u * KA * (1 + ‖x‖) ^ (d₁u + 1) := by rw [pow_succ']; ring
    have ht_quad : |(1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
        ((s⁻¹) * ouCovDiff n N F s p q) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
        (1 / 2) * (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * KC * C₂u * (1 + ‖x‖) ^ d₂u := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hsum_le : |∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
          ((s⁻¹) * ouCovDiff n N F s p q) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
          (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * (KC * C₂u * (1 + ‖x‖) ^ d₂u) := by
        calc _ ≤ ∑ p : Fin N × Fin n, |∑ q : Fin N × Fin n,
              ((s⁻¹) * ouCovDiff n N F s p q) *
                fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
              |((s⁻¹) * ouCovDiff n N F s p q) *
                fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              Finset.sum_le_sum fun p _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p : Fin N × Fin n, ∑ _q : Fin N × Fin n, KC * C₂u * (1 + ‖x‖) ^ d₂u := by
              refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
              rw [abs_mul]
              have hd2 := abs_fderiv2_single_le hb₂u p q x
              exact (mul_le_mul (hC1 p q) hd2 (abs_nonneg _) hKC).trans_eq (by ring)
          _ = (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * (KC * C₂u * (1 + ‖x‖) ^ d₂u) := by
              simp [Finset.sum_const, sq]; ring
      exact (mul_le_mul_of_nonneg_left hsum_le (by norm_num)).trans_eq (by ring)
    have hrem_le : K_rem * Real.sqrt s * (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3) ≤
        K_rem * (1 + ‖x‖) ^ D_dom := by
      have hsr : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1
      have hm := poly_bound_monotone' x (le_max_right (max (d₁u + 1) d₂u) (max (d₂u + 2) (d₃u + 3)))
      exact (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hsr hK_rem).trans_eq (mul_one _)) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hm hK_rem)
    have hm_lin := poly_bound_monotone' x ((le_max_left (d₁u + 1) d₂u).trans
      (le_max_left (max (d₁u + 1) d₂u) (max (d₂u + 2) (d₃u + 3))))
    have hm_quad := poly_bound_monotone' x ((le_max_right (d₁u + 1) d₂u).trans
      (le_max_left (max (d₁u + 1) d₂u) (max (d₂u + 2) (d₃u + 3))))
    have htri := abs_sub_le ((ouMehlerOp n N F s u x - u x) / s)
      (fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x) +
       (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
         ((s⁻¹) * ouCovDiff n N F s p q) *
           fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
      0
    simp only [sub_zero] at htri
    have hst := ouMehlerOp_small_time_step hF hcdu hC₀u hb₀u hC₂u hb₂u hC₃u hb₃u hs0 hs1 x
    have habs_lead : |fderiv ℝ u x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x) +
        (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
          ((s⁻¹) * ouCovDiff n N F s p q) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| ≤
        (C₁u * KA + (1 / 2) * (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * KC * C₂u) *
          (1 + ‖x‖) ^ D_dom := by
      calc _ ≤ |fderiv ℝ u x
              (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x)| +
            |(1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
              ((s⁻¹) * ouCovDiff n N F s p q) *
                fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)| :=
              abs_add_le _ _
        _ ≤ C₁u * KA * (1 + ‖x‖) ^ (d₁u + 1) +
              (1 / 2) * (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * KC * C₂u *
                (1 + ‖x‖) ^ d₂u := add_le_add ht_lin ht_quad
        _ ≤ C₁u * KA * (1 + ‖x‖) ^ D_dom +
              (1 / 2) * (Fintype.card (Fin N × Fin n) : ℝ) ^ 2 * KC * C₂u *
                (1 + ‖x‖) ^ D_dom :=
            add_le_add (mul_le_mul_of_nonneg_left hm_lin (mul_nonneg hC₁u hKA))
              (mul_le_mul_of_nonneg_left hm_quad
                (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hKC) hC₂u))
        _ = _ := by ring
    exact htri.trans ((add_le_add (hst.trans hrem_le) habs_lead).trans_eq (by ring))
  · intro x
    have hA_lim : Tendsto (fun s : ℝ ↦ (s⁻¹) • (ouDriftMatrix n N F s - 1)) (𝓝[>] 0)
        (𝓝 (-Ft)) := tendsto_slope_ouDriftMatrix_zero n N F
    have hC_lim : Tendsto (fun s : ℝ ↦ (s⁻¹) • (ouCovDiff n N F s - 0)) (𝓝[>] 0)
        (𝓝 (2 • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ))) :=
      tendsto_slope_ouCovDiff_zero hF.1
    have hlead1 : Tendsto (fun s : ℝ ↦ fderiv ℝ u x
        (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x)) (𝓝[>] 0)
        (𝓝 (-fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x))) := by
      have hcont : Continuous (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦
          fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) M x)) :=
        (fderiv ℝ u x).continuous.comp
          ((Matrix.continuous_toEuclideanCLM (𝕜 := ℝ) (ι := Fin N × Fin n)).clm_apply
            continuous_const)
      have hlim := (hcont.continuousAt.tendsto).comp hA_lim
      have heq : fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) (-Ft) x) =
          -fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x) := by
        have hneg : Matrix.toEuclideanCLM (𝕜 := ℝ) (-Ft) x =
            -Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x := by
          ext p; rw [Matrix.toEuclideanCLM_apply, WithLp.ofLp_neg, Matrix.toEuclideanCLM_apply]
          change ∑ q, (-Ft p q) * x.ofLp q = -(∑ q, Ft p q * x.ofLp q)
          simp [Finset.sum_neg_distrib]
        rw [hneg, map_neg]
      rwa [heq] at hlim
    have hlead2 : Tendsto (fun s : ℝ ↦ (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
        ((s⁻¹) * ouCovDiff n N F s p q) *
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
        (𝓝[>] 0)
        (𝓝 (∑ p : Fin N × Fin n,
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single p 1))) := by
      have hpq_lim : ∀ p q : Fin N × Fin n,
          Tendsto (fun s : ℝ ↦ (s⁻¹) * ouCovDiff n N F s p q) (𝓝[>] 0)
            (𝓝 (if p = q then 2 else 0)) := fun p q ↦ by
        have heval : Continuous (fun M : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ ↦ M p q) :=
          (continuous_apply q).comp (continuous_apply p)
        have h : Tendsto (fun s : ℝ ↦ ((s⁻¹) • (ouCovDiff n N F s - 0)) p q) (𝓝[>] 0)
            (𝓝 ((2 • (1 : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ)) p q)) :=
          (heval.continuousAt.tendsto).comp hC_lim
        simpa [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using h
      have hsum := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (tendsto_finsetSum Finset.univ fun p _ ↦
          tendsto_finsetSum Finset.univ fun q _ ↦ (hpq_lim p q).mul
            (tendsto_const_nhds (x := fderiv ℝ (fderiv ℝ u) x
              (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))))
      have heq_lim : (1 / 2 : ℝ) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
          (if p = q then (2 : ℝ) else 0) *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
          ∑ p : Fin N × Fin n,
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single p 1) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      rwa [heq_lim] at hsum
    have hrem_zero : Tendsto (fun s : ℝ ↦ (ouMehlerOp n N F s u x - u x) / s -
        (fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) ((s⁻¹) • (ouDriftMatrix n N F s - 1)) x) +
         (1 / 2) * ∑ p : Fin N × Fin n, ∑ q : Fin N × Fin n,
           ((s⁻¹) * ouCovDiff n N F s p q) *
             fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)))
        (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun s : ℝ ↦ K_rem * Real.sqrt s * (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3))
          (𝓝[>] 0) (𝓝 0) := by
        have hsr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [Real.sqrt_zero] using
            (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left
              (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hdom1 : Tendsto (fun s : ℝ ↦ K_rem * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
          simpa only [mul_zero] using (tendsto_const_nhds (x := K_rem)).mul hsr
        simpa only [zero_mul] using
          hdom1.mul (tendsto_const_nhds (x := (1 + ‖x‖) ^ max (d₂u + 2) (d₃u + 3)))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
      rw [Real.norm_eq_abs]
      exact ouMehlerOp_small_time_step hF hcdu hC₀u hb₀u hC₂u hb₂u hC₃u hb₃u hs.1 hs.2.le x
    have hsum_all := hrem_zero.add (hlead1.add hlead2)
    have heq_target : (0 : ℝ) + (-fderiv ℝ u x (Matrix.toEuclideanCLM (𝕜 := ℝ) Ft x) +
        ∑ p : Fin N × Fin n,
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single p 1)) =
        ouGeneratorApply n N F u x := by
      rw [ouGeneratorApply_def]
      have hcomp_eq : ∀ p : Fin N × Fin n,
          fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p 1)) x
              (EuclideanSpace.single p 1) =
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single p 1) (EuclideanSpace.single p 1) :=
        fun p ↦ by
          have h1 : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single p 1)) x =
              (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).comp
                (fderiv ℝ (fderiv ℝ u) x) :=
            ((ContinuousLinearMap.apply ℝ ℝ
              (EuclideanSpace.single p (1 : ℝ))).hasFDerivAt.comp x
              ((hcdu.fderiv_right (m := ⊤) le_top).differentiable
                (by simp) x).hasFDerivAt).fderiv
          rw [h1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      simp_rw [hcomp_eq]; ring
    rw [heq_target] at hsum_all
    exact hsum_all.congr fun s ↦ by ring

end PropositionThreeOne

end Papers.arxiv_2209_11850
end
