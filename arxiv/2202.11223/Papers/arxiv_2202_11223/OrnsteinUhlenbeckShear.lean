module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared C. Bronski, Lingyun Ding, Richard M.
   McLaughlin, "Correlation function of a random scalar field evolving with a rapidly
   fluctuating Gaussian process", arXiv:2202.11223v1, https://arxiv.org/abs/2202.11223. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11223.MajdaStochastic
public import Papers.arxiv_2202_11223.OrnsteinUhlenbeckLimit
public import Papers.arxiv_2202_11223.OrnsteinUhlenbeckPerturbation

import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Exact Ornstein–Uhlenbeck Linear-Shear Solution and White-Noise Limit

This module formalizes the exact closed-form Resnick solution and white-noise limit for Majda's
2D linear shear flow from Section 4 of Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin,
*"Correlation function of a random scalar field evolving with a rapidly fluctuating Gaussian
process"* (`arXiv:2202.11223v1`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2202_11223.ouRelaxationTime`,
  `Papers.arxiv_2202_11223.resnickLinearShearSol`: integrated OU relaxation time
  $t - \frac{1 - e^{-\gamma t}}{\gamma}$ and exact closed-form classical solution of Resnick's
  augmented PDE on the invariant $6$-dimensional polynomial subspace
  $\{x^2, x y z, y^2(2z^2 - 1), y^2, 2z^2 - 1, 1\}$ for `linearShearFlow` with $T_I(x, y) = x^2$.
- `Papers.arxiv_2202_11223.solvesResnickMultiplicativePDE_resnickLinearShearSol`,
  `Papers.arxiv_2202_11223.smoothPolyGrowthOU_resnickLinearShearSol`,
  `Papers.arxiv_2202_11223.solvesMultiOUResnickPDE_sum_of_multiplicative`,
  `Papers.arxiv_2202_11223.solvesMultiOUResnickPDE_resnickLinearShearSol`,
  `Papers.arxiv_2202_11223.ouGaussianAvg_resnickLinearShearSol`,
  `Papers.arxiv_2202_11223.solvesOUGaussianProjectedPDE_resnickLinearShearSol`: exact
  verification of Resnick's augmented PDE (including `SmoothPolyGrowthOU` and $N$-point
  `SolvesMultiOUResnickPDE` instantiation), exact closed-form Gaussian average, and verification of
  `SolvesOUGaussianProjectedPDE`.
- `Papers.arxiv_2202_11223.ouGaussianAvg_resnickLinearShearSol_sub_isBigO_inv`,
  `Papers.arxiv_2202_11223.ouGaussianAvg_resnickLinearShearSol_sub_isBigO_rpow_neg_half`,
  `Papers.arxiv_2202_11223.tendsto_ouGaussianAvg_resnickLinearShearSol`,
  `Papers.arxiv_2202_11223.tendsto_ouGaussianAvg_resnickLinearShearSol_eq_feynmanKac`:
  $O(\gamma^{-1})$ (and $O(\gamma^{-1/2})$) convergence as $\gamma \to \infty$ to the white-noise
  Feynman–Kac moment solution on `MultiWienerSpace (Fin 3)`.

## Source correspondence

- Section 4 (`MomentClosure.tex` lines 253–254 and 290–298):
  `ouRelaxationTime`, `resnickLinearShearSol`,
  `solvesResnickMultiplicativePDE_resnickLinearShearSol`,
  `smoothPolyGrowthOU_resnickLinearShearSol`, `solvesMultiOUResnickPDE_resnickLinearShearSol`,
  `ouGaussianAvg_resnickLinearShearSol`,
  `solvesOUGaussianProjectedPDE_resnickLinearShearSol`,
  `ouGaussianAvg_resnickLinearShearSol_sub_isBigO_inv`,
  `tendsto_ouGaussianAvg_resnickLinearShearSol_eq_feynmanKac`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory
open TauCeti PaperLib.Analysis.PDE TauCeti.Probability
open scoped ContDiff NNReal Topology

/-- Ornstein–Uhlenbeck integrated correlation relaxation profile
$\tau_\gamma(t) = t - \frac{1 - e^{-\gamma t}}{\gamma}$. -/
@[expose] def ouRelaxationTime (γ t : ℝ) : ℝ :=
  t - (1 - Real.exp (-γ * t)) / γ

@[simp]
theorem ouRelaxationTime_zero (γ : ℝ) : ouRelaxationTime γ 0 = 0 := by
  simp [ouRelaxationTime]

private lemma hasDerivAt_ouRelaxationTime {γ : ℝ} (hγ : 0 < γ) (t : ℝ) :
    HasDerivAt (ouRelaxationTime γ) (1 - Real.exp (-γ * t)) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -γ * s) (-γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-γ)
    simpa [mul_comm] using hlin.exp
  have hdiv : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-γ * s)) / γ)
      (Real.exp (-γ * t)) t := by
    refine ((hexp.const_sub 1).div_const γ).congr_deriv ?_
    have hγ0 : γ ≠ 0 := hγ.ne'
    field_simp
  exact (hasDerivAt_id t).sub hdiv

/-- **Exact Closed-Form Classical Solution of Resnick's Augmented PDE for `linearShearFlow`**:
for quadratic initial profile $T_I(x, y) = x^2$ and $\mathbf{v}(x, y) = (y, 0)$, the $6$-dimensional
polynomial subspace spanned by $\{x^2,\; x y z,\; y^2(2z^2 - 1),\; y^2,\; 2z^2 - 1,\; 1\}$
is invariant under Resnick's operator and yields the solution $\psi_\gamma(\mathbf{z}_0, z, t)$. -/
@[expose] def resnickLinearShearSol (κ g γ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) (z t : ℝ) : ℝ :=
  (z₀ 0) ^ 2 +
    (-(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))) * (z₀ 0 * z₀ 1 * z) +
    ((g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * t)) ^ 2) * ((z₀ 1) ^ 2 * (2 * z ^ 2 - 1)) +
    (g ^ 2 * ouRelaxationTime γ t) * (z₀ 1) ^ 2 +
    ((κ * g ^ 2 / (2 * γ ^ 2)) *
      (1 - 4 * Real.exp (-γ * t) + 3 * Real.exp (-2 * γ * t) +
        2 * γ * t * Real.exp (-2 * γ * t))) * (2 * z ^ 2 - 1) +
    (2 * κ * t + g ^ 2 * κ * t ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ t)

@[simp]
theorem resnickLinearShearSol_zero_time (κ g γ : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) (z : ℝ) :
    resnickLinearShearSol κ g γ z₀ z 0 = (z₀ 0) ^ 2 := by
  dsimp [resnickLinearShearSol]
  norm_num

private lemma contDiff_euclideanProj {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin d) ↦ u i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private lemma hasFDerivAt_resnickLinearShearSol_space (κ g γ : ℝ) (z t : ℝ)
    (w : EuclideanSpace ℝ (Fin 2)) :
    let a₁ : ℝ := -(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))
    let a₂ : ℝ := (g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * t)) ^ 2
    let a₃ : ℝ := g ^ 2 * ouRelaxationTime γ t
    HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ resnickLinearShearSol κ g γ u z t)
      ((2 * w 0 + a₁ * z * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (a₁ * z * w 0 + 2 * (a₂ * (2 * z ^ 2 - 1) + a₃) * w 1) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
  intro a₁ a₂ a₃
  let c_const : ℝ :=
    ((κ * g ^ 2 / (2 * γ ^ 2)) *
      (1 - 4 * Real.exp (-γ * t) + 3 * Real.exp (-2 * γ * t) +
        2 * γ * t * Real.exp (-2 * γ * t))) * (2 * z ^ 2 - 1) +
    (2 * κ * t + g ^ 2 * κ * t ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ t)
  have hfn : (fun u : EuclideanSpace ℝ (Fin 2) ↦ resnickLinearShearSol κ g γ u z t) =
      fun u ↦ (u 0) ^ 2 + (a₁ * z) * (u 0 * u 1) +
        (a₂ * (2 * z ^ 2 - 1) + a₃) * (u 1) ^ 2 + c_const := by
    ext u; dsimp [resnickLinearShearSol, a₁, a₂, a₃, c_const]; ring
  rw [hfn]
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := w)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := w)
  have hsq0 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 0) ^ 2)
      ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
    simpa [nsmul_eq_mul] using hp0.pow 2
  have hsq1 : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin 2) ↦ (u 1) ^ 2)
      ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
    simpa [nsmul_eq_mul] using hp1.pow 2
  have hprod01 := hp0.mul hp1
  refine (((hsq0.add (hprod01.const_mul (a₁ * z))).add
    (hsq1.const_mul (a₂ * (2 * z ^ 2 - 1) + a₃))).add_const c_const).congr_fderiv ?_
  ext v; simp [smul_eq_mul]; ring

private lemma advection_and_laplacian_resnickLinearShearSol (κ g γ : ℝ) (z t : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    let a₁ : ℝ := -(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))
    let a₂ : ℝ := (g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * t)) ^ 2
    let a₃ : ℝ := g ^ 2 * ouRelaxationTime γ t
    advectionOp linearShearFlow (fun u ↦ resnickLinearShearSol κ g γ u z t) z₀ =
        z₀ 1 * (2 * z₀ 0 + a₁ * z * z₀ 1) ∧
      (Δ (fun u ↦ resnickLinearShearSol κ g γ u z t)) z₀ =
        2 + 2 * (a₂ * (2 * z ^ 2 - 1) + a₃) := by
  intro a₁ a₂ a₃
  let c_const : ℝ :=
    ((κ * g ^ 2 / (2 * γ ^ 2)) *
      (1 - 4 * Real.exp (-γ * t) + 3 * Real.exp (-2 * γ * t) +
        2 * γ * t * Real.exp (-2 * γ * t))) * (2 * z ^ 2 - 1) +
    (2 * κ * t + g ^ 2 * κ * t ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ t)
  have hsp_eq : (fun u : EuclideanSpace ℝ (Fin 2) ↦ resnickLinearShearSol κ g γ u z t) =
      fun u ↦ (u 0) ^ 2 + (a₁ * z) * (u 0 * u 1) +
        (a₂ * (2 * z ^ 2 - 1) + a₃) * (u 1) ^ 2 + c_const := by
    ext u; dsimp [resnickLinearShearSol, a₁, a₂, a₃, c_const]; ring
  have hcd : ContDiff ℝ 2 (fun u : EuclideanSpace ℝ (Fin 2) ↦
      resnickLinearShearSol κ g γ u z t) := by
    rw [hsp_eq]
    have hp0 := contDiff_euclideanProj (d := 2) 0
    have hp1 := contDiff_euclideanProj (d := 2) 1
    exact (((hp0.pow 2).add (contDiff_const.mul (hp0.mul hp1))).add
      (contDiff_const.mul (hp1.pow 2))).add contDiff_const
  have hp0_eq : partialDeriv 0 (fun u ↦ resnickLinearShearSol κ g γ u z t) =
      fun w ↦ 2 * w 0 + a₁ * z * w 1 := by
    ext w
    rw [partialDeriv_apply, (hasFDerivAt_resnickLinearShearSol_space κ g γ z t w).fderiv]
    simp [a₁]
  have hp1_eq : partialDeriv 1 (fun u ↦ resnickLinearShearSol κ g γ u z t) =
      fun w ↦ a₁ * z * w 0 + 2 * (a₂ * (2 * z ^ 2 - 1) + a₃) * w 1 := by
    ext w
    rw [partialDeriv_apply, (hasFDerivAt_resnickLinearShearSol_space κ g γ z t w).fderiv]
    simp [a₁, a₂, a₃]
  refine ⟨?_, ?_⟩
  · rw [advectionOp_eq_sum_partialDeriv, Fin.sum_univ_two, hp0_eq]
    simp [linearShearFlow_zero, linearShearFlow_one]
  · rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt, Fin.sum_univ_two]
    have hp00 : partialDeriv 0 (partialDeriv 0 (fun u ↦ resnickLinearShearSol κ g γ u z t)) z₀ =
        2 := by
      rw [hp0_eq]
      have hd : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * w 0 + a₁ * z * w 1)
          ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (a₁ * z) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z₀ := by
        refine ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z₀)).const_mul
          2).add (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z₀)).const_mul
          (a₁ * z))).congr_fderiv ?_
        ext v; simp [smul_eq_mul]
      rw [partialDeriv_apply, hd.fderiv]; simp
    have hp11 : partialDeriv 1 (partialDeriv 1 (fun u ↦ resnickLinearShearSol κ g γ u z t)) z₀ =
        2 * (a₂ * (2 * z ^ 2 - 1) + a₃) := by
      rw [hp1_eq]
      have hd : HasFDerivAt
          (fun w : EuclideanSpace ℝ (Fin 2) ↦
            a₁ * z * w 0 + 2 * (a₂ * (2 * z ^ 2 - 1) + a₃) * w 1)
          ((a₁ * z) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (2 * (a₂ * (2 * z ^ 2 - 1) + a₃)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) z₀ := by
        refine ((((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := z₀)).const_mul
          (a₁ * z)).add
          (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := z₀)).const_mul
            (2 * (a₂ * (2 * z ^ 2 - 1) + a₃)))).congr_fderiv ?_
        ext v; simp [smul_eq_mul]
      rw [partialDeriv_apply, hd.fderiv]; simp
    rw [hp00, hp11]

/-- **Exact PDE Verification for `resnickLinearShearSol`**: for every $\gamma > 0$ and arbitrary
$\kappa, g \in \mathbb{R}$, `resnickLinearShearSol κ g γ` satisfies Resnick's multiplicative-flow
augmented PDE identically at all $(\mathbf{z}_0, z, t)$ with initial profile $(z_0)_0^2$. -/
theorem solvesResnickMultiplicativePDE_resnickLinearShearSol (κ g : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    SolvesResnickMultiplicativePDE κ g γ (fun w _ ↦ linearShearFlow w)
      (resnickLinearShearSol κ g γ) (fun z₀ ↦ (z₀ 0) ^ 2) where
  differentiable_time z₀ z t := by
    dsimp [resnickLinearShearSol, ouRelaxationTime]; fun_prop
  pde_eq z₀ z t := by
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hsqrt_ne : Real.sqrt γ ≠ 0 := Real.sqrt_ne_zero'.mpr hγ
    have hsqrt_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have hexp1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-γ * s)) (-γ * Real.exp (-γ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -γ * s) (-γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-γ)
      simpa [mul_comm] using hlin.exp
    have hexp2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * γ * s))
        (-2 * γ * Real.exp (-2 * γ * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ -2 * γ * s) (-2 * γ) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * γ)
      simpa [mul_comm] using hlin.exp
    have hexp_sq : Real.exp (-γ * t) ^ 2 = Real.exp (-2 * γ * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have ha1_dt : HasDerivAt
        (fun s : ℝ ↦ -(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * s)))
        (-(2 * g * Real.sqrt γ) * Real.exp (-γ * t)) t := by
      refine ((hexp1.const_sub 1).const_mul (-(2 * g / Real.sqrt γ))).congr_deriv ?_
      field_simp [hsqrt_ne]
      rw [hsqrt_sq]
    have ha2_dt : HasDerivAt
        (fun s : ℝ ↦ (g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * s)) ^ 2)
        (g ^ 2 * (1 - Real.exp (-γ * t)) * Real.exp (-γ * t)) t := by
      have hpow := (hexp1.const_sub 1).pow 2
      refine (hpow.const_mul (g ^ 2 / (2 * γ))).congr_deriv ?_
      field_simp [hγ0]; ring
    have ha3_dt : HasDerivAt (fun s : ℝ ↦ g ^ 2 * ouRelaxationTime γ s)
        (g ^ 2 * (1 - Real.exp (-γ * t))) t :=
      (hasDerivAt_ouRelaxationTime hγ t).const_mul (g ^ 2)
    have ha4_dt : HasDerivAt
        (fun s : ℝ ↦ (κ * g ^ 2 / (2 * γ ^ 2)) *
          (1 - 4 * Real.exp (-γ * s) + 3 * Real.exp (-2 * γ * s) +
            2 * γ * s * Real.exp (-2 * γ * s)))
        ((κ * g ^ 2 / γ) *
          (2 * Real.exp (-γ * t) - 2 * Real.exp (-2 * γ * t) -
            2 * γ * t * Real.exp (-2 * γ * t))) t := by
      have hprod_t : HasDerivAt (fun s : ℝ ↦ 2 * γ * s * Real.exp (-2 * γ * s))
          (2 * γ * Real.exp (-2 * γ * t) + 2 * γ * t * (-2 * γ * Real.exp (-2 * γ * t))) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ 2 * γ * s) (2 * γ) t := by
          simpa using (hasDerivAt_id t).const_mul (2 * γ)
        exact hlin.mul hexp2
      have hinner := (((hexp1.const_mul 4).const_sub 1).add (hexp2.const_mul 3)).add hprod_t
      refine (hinner.const_mul (κ * g ^ 2 / (2 * γ ^ 2))).congr_deriv ?_
      field_simp [hγ0]; ring
    have ha5_dt : HasDerivAt
        (fun s : ℝ ↦ 2 * κ * s + g ^ 2 * κ * s ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ s)
        (2 * κ + 2 * g ^ 2 * κ * t - (2 * κ * g ^ 2 / γ) * (1 - Real.exp (-γ * t))) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * κ * s) (2 * κ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * κ)
      have h2 : HasDerivAt (fun s : ℝ ↦ g ^ 2 * κ * s ^ 2) (2 * g ^ 2 * κ * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (g ^ 2 * κ)).congr_deriv (by ring)
      exact (h1.add h2).sub ((hasDerivAt_ouRelaxationTime hγ t).const_mul (2 * κ * g ^ 2 / γ))
    have hdt_total : HasDerivAt (fun s : ℝ ↦ resnickLinearShearSol κ g γ z₀ z s)
        ((-(2 * g * Real.sqrt γ) * Real.exp (-γ * t)) * (z₀ 0 * z₀ 1 * z) +
          (g ^ 2 * (1 - Real.exp (-γ * t)) * Real.exp (-γ * t)) *
            ((z₀ 1) ^ 2 * (2 * z ^ 2 - 1)) +
          (g ^ 2 * (1 - Real.exp (-γ * t))) * (z₀ 1) ^ 2 +
          ((κ * g ^ 2 / γ) *
            (2 * Real.exp (-γ * t) - 2 * Real.exp (-2 * γ * t) -
              2 * γ * t * Real.exp (-2 * γ * t))) * (2 * z ^ 2 - 1) +
          (2 * κ + 2 * g ^ 2 * κ * t - (2 * κ * g ^ 2 / γ) * (1 - Real.exp (-γ * t)))) t := by
      have hfn_s : (fun s : ℝ ↦ resnickLinearShearSol κ g γ z₀ z s) =
          ((((fun s ↦ (z₀ 0) ^ 2 +
              (-(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * s))) * (z₀ 0 * z₀ 1 * z)) +
            fun s ↦ ((g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * s)) ^ 2) *
              ((z₀ 1) ^ 2 * (2 * z ^ 2 - 1))) +
            fun s ↦ (g ^ 2 * ouRelaxationTime γ s) * (z₀ 1) ^ 2) +
            fun s ↦ ((κ * g ^ 2 / (2 * γ ^ 2)) *
              (1 - 4 * Real.exp (-γ * s) + 3 * Real.exp (-2 * γ * s) +
                2 * γ * s * Real.exp (-2 * γ * s))) * (2 * z ^ 2 - 1)) +
          fun s ↦ 2 * κ * s + g ^ 2 * κ * s ^ 2 -
            (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ s := rfl
      rw [hfn_s]
      exact (((((ha1_dt.mul_const (z₀ 0 * z₀ 1 * z)).const_add ((z₀ 0) ^ 2)).add
        (ha2_dt.mul_const ((z₀ 1) ^ 2 * (2 * z ^ 2 - 1)))).add
        (ha3_dt.mul_const ((z₀ 1) ^ 2))).add
        (ha4_dt.mul_const (2 * z ^ 2 - 1))).add ha5_dt
    obtain ⟨hadv, hΔ⟩ := advection_and_laplacian_resnickLinearShearSol κ g γ z t z₀
    have hherm : ouHermiteOp (fun z' ↦ resnickLinearShearSol κ g γ z₀ z' t) z =
        (-(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))) * (z₀ 0 * z₀ 1 * z) +
          2 * (((g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * t)) ^ 2) * (z₀ 1) ^ 2 +
            (κ * g ^ 2 / (2 * γ ^ 2)) *
              (1 - 4 * Real.exp (-γ * t) + 3 * Real.exp (-2 * γ * t) +
                2 * γ * t * Real.exp (-2 * γ * t))) * (2 * z ^ 2 - 1) := by
      let c₀ : ℝ := (z₀ 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (z₀ 1) ^ 2 +
        (2 * κ * t + g ^ 2 * κ * t ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ t)
      let c₁ : ℝ := (-(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))) * (z₀ 0 * z₀ 1)
      let c₂ : ℝ := (((g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * t)) ^ 2) * (z₀ 1) ^ 2 +
        (κ * g ^ 2 / (2 * γ ^ 2)) *
          (1 - 4 * Real.exp (-γ * t) + 3 * Real.exp (-2 * γ * t) +
            2 * γ * t * Real.exp (-2 * γ * t))) * (1 / 2)
      have hfn_z : (fun z' ↦ resnickLinearShearSol κ g γ z₀ z' t) =
          fun z' ↦ (c₀ + c₁ * id z') + c₂ * (4 * z' ^ 2 - 2) := by
        ext z'; dsimp [resnickLinearShearSol, c₀, c₁, c₂]; ring
      have hcd2 : ContDiff ℝ 2 (fun z' : ℝ ↦ c₂ * (4 * z' ^ 2 - 2)) :=
        contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)
      rw [hfn_z, ouHermiteOp_add (contDiff_const.add (contDiff_const.mul contDiff_id)) hcd2,
        ouHermiteOp_add contDiff_const (contDiff_const.mul contDiff_id),
        ouHermiteOp_const, ouHermiteOp_const_mul, ouHermiteOp_id,
        ouHermiteOp_const_mul, ouHermiteOp_hermiteTwo]
      dsimp [c₁, c₂]; ring
    rw [hdt_total.deriv, hadv, hherm, hΔ]
    dsimp [ouRelaxationTime]
    field_simp [hγ0, hsqrt_ne]
    rw [show Real.exp (-(2 * γ * t)) = Real.exp (-(γ * t)) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring]
    ring_nf
    rw [hsqrt_sq]
    ring
  init_eq z₀ z := resnickLinearShearSol_zero_time κ g γ z₀ z

/-- **Exact Closed-Form Normalized Gaussian Average of `resnickLinearShearSol`**:
$\Psi_\gamma(\mathbf{z}_0, t) = x^2 + g^2 y^2 \bigl(t - \frac{1 - e^{-\gamma t}}{\gamma}\bigr) +
2\kappa t + g^2 \kappa t^2 - \frac{2\kappa g^2}{\gamma}
\bigl(t - \frac{1 - e^{-\gamma t}}{\gamma}\bigr)$. -/
theorem ouGaussianAvg_resnickLinearShearSol (κ g γ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t =
      (z₀ 0) ^ 2 + g ^ 2 * (z₀ 1) ^ 2 * (t - (1 - Real.exp (-γ * t)) / γ) +
        2 * κ * t + g ^ 2 * κ * t ^ 2 -
        (2 * κ * g ^ 2 / γ) * (t - (1 - Real.exp (-γ * t)) / γ) := by
  let c₀ : ℝ := (z₀ 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (z₀ 1) ^ 2 +
    (2 * κ * t + g ^ 2 * κ * t ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ t)
  let c₁ : ℝ := (-(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))) * (z₀ 0 * z₀ 1)
  let c₂ : ℝ := (((g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * t)) ^ 2) * (z₀ 1) ^ 2 +
    (κ * g ^ 2 / (2 * γ ^ 2)) *
      (1 - 4 * Real.exp (-γ * t) + 3 * Real.exp (-2 * γ * t) +
        2 * γ * t * Real.exp (-2 * γ * t))) * (1 / 2)
  have heq : (fun z : ℝ ↦ resnickLinearShearSol κ g γ z₀ z t * Real.exp (-z ^ 2)) =
      (fun z ↦ c₀ * Real.exp (-z ^ 2)) + (fun z ↦ c₁ * (z * Real.exp (-z ^ 2))) +
        (fun z ↦ c₂ * ((4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) := by
    ext z; dsimp [resnickLinearShearSol, c₀, c₁, c₂]; ring
  have hi0 : Integrable (fun z : ℝ ↦ Real.exp (-z ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq one_pos
  have hi1 : Integrable (fun z : ℝ ↦ z * Real.exp (-z ^ 2)) := by
    simpa using integrable_mul_exp_neg_mul_sq one_pos
  have hi2 : Integrable (fun z : ℝ ↦ (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) := by
    refine (TauCeti.integrable_eval_mul_exp_neg_sq (4 * Polynomial.X ^ 2 - 2)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp
  have hadd1 : (∫ z : ℝ,
        ((fun z ↦ c₀ * Real.exp (-z ^ 2)) + (fun z ↦ c₁ * (z * Real.exp (-z ^ 2)))) z +
          (fun z ↦ c₂ * ((4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) z) =
      (∫ z : ℝ, (c₀ * Real.exp (-z ^ 2) + c₁ * (z * Real.exp (-z ^ 2)))) +
        ∫ z : ℝ, c₂ * ((4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) :=
    integral_add ((hi0.const_mul c₀).add (hi1.const_mul c₁)) (hi2.const_mul c₂)
  have hadd2 : (∫ z : ℝ, c₀ * Real.exp (-z ^ 2) + c₁ * (z * Real.exp (-z ^ 2))) =
      (∫ z : ℝ, c₀ * Real.exp (-z ^ 2)) + ∫ z : ℝ, c₁ * (z * Real.exp (-z ^ 2)) :=
    integral_add (hi0.const_mul c₀) (hi1.const_mul c₁)
  rw [ouGaussianAvg_apply, heq]
  change (1 / Real.sqrt Real.pi) *
      (∫ z : ℝ,
        ((fun z ↦ c₀ * Real.exp (-z ^ 2)) + (fun z ↦ c₁ * (z * Real.exp (-z ^ 2)))) z +
          (fun z ↦ c₂ * ((4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) z) = _
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_id_mul_exp_neg_sq, integral_hermiteTwo_mul_exp_neg_sq]
  have hunit : (1 / Real.sqrt Real.pi) *
        (c₀ * (∫ z : ℝ, Real.exp (-z ^ 2)) + c₁ * 0 + c₂ * 0) = c₀ := by
    calc (1 / Real.sqrt Real.pi) * (c₀ * (∫ z : ℝ, Real.exp (-z ^ 2)) + c₁ * 0 + c₂ * 0)
        = c₀ * ((1 / Real.sqrt Real.pi) * ∫ z : ℝ, Real.exp (-z ^ 2)) := by ring
      _ = c₀ := by rw [ouGaussianWeight_integral_one, mul_one]
  rw [hunit]
  dsimp [c₀, ouRelaxationTime]
  ring

/-- **Verification of the Projected Moment PDE for `resnickLinearShearSol`**: for every
$\gamma > 0$, `resnickLinearShearSol κ g γ` satisfies `SolvesOUGaussianProjectedPDE` identically. -/
theorem solvesOUGaussianProjectedPDE_resnickLinearShearSol (κ g : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    SolvesOUGaussianProjectedPDE κ g γ (fun w _ ↦ linearShearFlow w)
      (resnickLinearShearSol κ g γ) (fun z₀ ↦ (z₀ 0) ^ 2) where
  differentiable_time z₀ t := by
    have heq : (fun s : ℝ ↦ ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ s) =
        fun s ↦ (z₀ 0) ^ 2 + g ^ 2 * (z₀ 1) ^ 2 * ouRelaxationTime γ s +
          2 * κ * s + g ^ 2 * κ * s ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ s := by
      ext s; rw [ouGaussianAvg_resnickLinearShearSol]; rfl
    rw [heq]; dsimp [ouRelaxationTime]; fun_prop
  proj_eq z₀ t := by
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hsqrt_ne : Real.sqrt γ ≠ 0 := Real.sqrt_ne_zero'.mpr hγ
    have hsqrt_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
    have havg_fn : (fun s : ℝ ↦ ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ s) =
        fun s ↦ (z₀ 0) ^ 2 + g ^ 2 * (z₀ 1) ^ 2 * ouRelaxationTime γ s +
          2 * κ * s + g ^ 2 * κ * s ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ s := by
      ext s; rw [ouGaussianAvg_resnickLinearShearSol]; rfl
    have hdt : HasDerivAt (fun s : ℝ ↦ ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ s)
        (g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t)) + 2 * κ + 2 * g ^ 2 * κ * t -
          (2 * κ * g ^ 2 / γ) * (1 - Real.exp (-γ * t))) t := by
      rw [havg_fn]
      have h1 : HasDerivAt (fun s : ℝ ↦ (z₀ 0) ^ 2 + g ^ 2 * (z₀ 1) ^ 2 * ouRelaxationTime γ s)
          (g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t))) t := by
        simpa using ((hasDerivAt_ouRelaxationTime hγ t).const_mul (g ^ 2 * (z₀ 1) ^ 2)).const_add
          ((z₀ 0) ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * κ * s) (2 * κ) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * κ)
      have h3 : HasDerivAt (fun s : ℝ ↦ g ^ 2 * κ * s ^ 2) (2 * g ^ 2 * κ * t) t :=
        ((hasDerivAt_pow 2 t).const_mul (g ^ 2 * κ)).congr_deriv (by ring)
      exact ((h1.add h2).add h3).sub
        ((hasDerivAt_ouRelaxationTime hγ t).const_mul (2 * κ * g ^ 2 / γ))
    have hflux : (1 / Real.sqrt Real.pi) *
        (∫ z : ℝ, g * Real.sqrt γ * z *
          advectionOp linearShearFlow (fun y ↦ resnickLinearShearSol κ g γ y z t) z₀ *
          Real.exp (-z ^ 2)) =
        -g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t)) := by
      have hadv_z : ∀ z : ℝ,
          advectionOp linearShearFlow (fun y ↦ resnickLinearShearSol κ g γ y z t) z₀ =
            z₀ 1 * (2 * z₀ 0 + (-(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * t))) * z * z₀ 1) :=
        fun z ↦ (advection_and_laplacian_resnickLinearShearSol κ g γ z t z₀).1
      let b₁ : ℝ := g * Real.sqrt γ * (2 * z₀ 0 * z₀ 1)
      let b₂ : ℝ := -2 * g ^ 2 * (1 - Real.exp (-γ * t)) * (z₀ 1) ^ 2
      have hfn : (fun z : ℝ ↦ g * Real.sqrt γ * z *
            advectionOp linearShearFlow (fun y ↦ resnickLinearShearSol κ g γ y z t) z₀ *
            Real.exp (-z ^ 2)) =
          (fun z ↦ b₁ * (z * Real.exp (-z ^ 2))) +
            (fun z ↦ b₂ * (z ^ 2 * Real.exp (-z ^ 2))) := by
        ext z
        rw [hadv_z z]
        dsimp [b₁, b₂]
        field_simp [hsqrt_ne]
      have hi1 : Integrable (fun z : ℝ ↦ z * Real.exp (-z ^ 2)) := by
        simpa using integrable_mul_exp_neg_mul_sq one_pos
      have hi2 : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (-z ^ 2)) := by
        refine (TauCeti.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ 2)).congr
          (ae_of_all _ fun z ↦ ?_)
        simp
      have hadd_int := integral_add (hi1.const_mul b₁) (hi2.const_mul b₂)
      rw [hfn]
      change (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ, b₁ * (z * Real.exp (-z ^ 2)) + b₂ * (z ^ 2 * Real.exp (-z ^ 2))) = _
      rw [hadd_int, integral_const_mul, integral_const_mul, integral_id_mul_exp_neg_sq]
      calc (1 / Real.sqrt Real.pi) * (b₁ * 0 + b₂ * ∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2))
          = b₂ * ((1 / Real.sqrt Real.pi) * ∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) := by ring
        _ = b₂ * (1 / 2) := by rw [ouGaussianWeight_integral_sq]
        _ = -g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t)) := by dsimp [b₂]; ring
    have hΔ_avg : (Δ (fun y ↦ ouGaussianAvg (resnickLinearShearSol κ g γ) y t)) z₀ =
        2 + 2 * g ^ 2 * ouRelaxationTime γ t := by
      let c_t : ℝ := 2 * κ * t + g ^ 2 * κ * t ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ t
      have hsp : (fun y : EuclideanSpace ℝ (Fin 2) ↦
            ouGaussianAvg (resnickLinearShearSol κ g γ) y t) =
          fun y ↦ (y 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (y 1) ^ 2 + c_t := by
        ext y; rw [ouGaussianAvg_resnickLinearShearSol]; dsimp [c_t, ouRelaxationTime]; ring
      have hcd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (y 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (y 1) ^ 2 + c_t) := by
        have hp0 := contDiff_euclideanProj (d := 2) 0
        have hp1 := contDiff_euclideanProj (d := 2) 1
        exact ((hp0.pow 2).add (contDiff_const.mul (hp1.pow 2))).add contDiff_const
      have hdf : ∀ w : EuclideanSpace ℝ (Fin 2),
          HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (y 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (y 1) ^ 2 + c_t)
          ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
            (2 * g ^ 2 * ouRelaxationTime γ t * w 1) •
              EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
        intro w
        have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0) ^ 2)
            ((2 * w 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) w := by
          simpa [nsmul_eq_mul] using
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.pow 2
        have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
            ((2 * w 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) w := by
          simpa [nsmul_eq_mul] using
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.pow 2
        refine ((h0.add (h1.const_mul (g ^ 2 * ouRelaxationTime γ t))).add_const
          c_t).congr_fderiv ?_
        ext v; simp [smul_eq_mul]; ring
      have hp0_eq : partialDeriv 0 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (y 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (y 1) ^ 2 + c_t) = fun w ↦ 2 * w 0 := by
        ext w; rw [partialDeriv_apply, (hdf w).fderiv]; simp
      have hp1_eq : partialDeriv 1 (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (y 0) ^ 2 + (g ^ 2 * ouRelaxationTime γ t) * (y 1) ^ 2 + c_t) =
          fun w ↦ 2 * g ^ 2 * ouRelaxationTime γ t * w 1 := by
        ext w; rw [partialDeriv_apply, (hdf w).fderiv]; simp
      rw [hsp, laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt, Fin.sum_univ_two,
        hp0_eq, hp1_eq]
      have hd00 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * w 0) z₀ = 2 := by
        have hsm : (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * w 0) =
            fun w ↦ (2 : ℝ) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) w) := rfl
        rw [hsm, partialDeriv_const_smul 0 2
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) 0 z₀]
        simp
      have hd11 : partialDeriv 1
          (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * g ^ 2 * ouRelaxationTime γ t * w 1) z₀ =
          2 * g ^ 2 * ouRelaxationTime γ t := by
        have hsm : (fun w : EuclideanSpace ℝ (Fin 2) ↦
              2 * g ^ 2 * ouRelaxationTime γ t * w 1) =
            fun w ↦ (2 * g ^ 2 * ouRelaxationTime γ t) •
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) w) := rfl
        rw [hsm, partialDeriv_const_smul 1 (2 * g ^ 2 * ouRelaxationTime γ t)
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt,
          partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) 1 z₀]
        simp
      rw [hd00, hd11]
    rw [hdt.deriv, hflux, hΔ_avg]
    dsimp [ouRelaxationTime]
    field_simp [hγ0]
    ring
  init_eq z₀ := by
    rw [ouGaussianAvg_resnickLinearShearSol]
    simp

/-- **Quantitative $O(\gamma^{-1})$ White-Noise Convergence Rate**: for any $\kappa, g \in
\mathbb{R}$, $\mathbf{z}_0 \in \mathbb{R}^2$, and forward time $t \ge 0$, the difference between
`ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t` and the white-noise second moment
$x^2 + (2\kappa + g^2 y^2) t + g^2 \kappa t^2$ is $O(\gamma^{-1})$ as $\gamma \to \infty$. -/
theorem ouGaussianAvg_resnickLinearShearSol_sub_isBigO_inv (κ g : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (fun γ : ℝ ↦
      ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t -
        ((z₀ 0) ^ 2 + (2 * κ + g ^ 2 * (z₀ 1) ^ 2) * t + g ^ 2 * κ * t ^ 2))
      =O[atTop] (fun γ : ℝ ↦ γ⁻¹) := by
  let C : ℝ := g ^ 2 * (z₀ 1) ^ 2 + |2 * κ * g ^ 2| * (t + 1)
  refine IsBigO.of_bound C ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with γ (hγ : 1 ≤ γ)
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  have hexp_pos : 0 ≤ Real.exp (-γ * t) := Real.exp_nonneg _
  have hexp_le1 : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have h1_sub : |1 - Real.exp (-γ * t)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have htau_bd : |t - (1 - Real.exp (-γ * t)) / γ| ≤ t + 1 := by
    calc |t - (1 - Real.exp (-γ * t)) / γ|
        ≤ |t| + |(1 - Real.exp (-γ * t)) / γ| := abs_sub _ _
      _ = t + |1 - Real.exp (-γ * t)| / γ := by
          rw [abs_of_nonneg ht, abs_div, abs_of_pos hγ_pos]
      _ ≤ t + 1 / 1 := by gcongr
      _ = t + 1 := by ring
  have hdiff_eq : ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t -
        ((z₀ 0) ^ 2 + (2 * κ + g ^ 2 * (z₀ 1) ^ 2) * t + g ^ 2 * κ * t ^ 2) =
      -(g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t)) +
        (2 * κ * g ^ 2) * (t - (1 - Real.exp (-γ * t)) / γ)) * γ⁻¹ := by
    rw [ouGaussianAvg_resnickLinearShearSol, inv_eq_one_div]
    field_simp [hγ_pos.ne']
    ring
  rw [hdiff_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr hγ_pos)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hγ_pos.le)
  calc |g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t)) +
          2 * κ * g ^ 2 * (t - (1 - Real.exp (-γ * t)) / γ)|
      ≤ |g ^ 2 * (z₀ 1) ^ 2 * (1 - Real.exp (-γ * t))| +
          |2 * κ * g ^ 2 * (t - (1 - Real.exp (-γ * t)) / γ)| := abs_add_le _ _
    _ = g ^ 2 * (z₀ 1) ^ 2 * |1 - Real.exp (-γ * t)| +
          |2 * κ * g ^ 2| * |t - (1 - Real.exp (-γ * t)) / γ| := by
        rw [abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (sq_nonneg g), abs_of_nonneg (sq_nonneg (z₀ 1))]
    _ ≤ g ^ 2 * (z₀ 1) ^ 2 * 1 + |2 * κ * g ^ 2| * (t + 1) := by gcongr
    _ = C := by dsimp [C]; ring

/-- Corollary: `O(γ^{-1/2})` convergence rate of `ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t`
for $t \ge 0$. -/
theorem ouGaussianAvg_resnickLinearShearSol_sub_isBigO_rpow_neg_half (κ g : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    (fun γ : ℝ ↦
      ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t -
        ((z₀ 0) ^ 2 + (2 * κ + g ^ 2 * (z₀ 1) ^ 2) * t + g ^ 2 * κ * t ^ 2))
      =O[atTop] (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)) :=
  (ouGaussianAvg_resnickLinearShearSol_sub_isBigO_inv κ g z₀ ht).trans inv_isBigO_rpow_neg_half

/-- **Pointwise White-Noise Limit of Resnick's Exact Linear-Shear Solution**: as $\gamma \to
\infty$, `ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t` converges to
$x^2 + (2\kappa + g^2 y^2) t + g^2 \kappa t^2$ for every $t \ge 0$. -/
theorem tendsto_ouGaussianAvg_resnickLinearShearSol (κ g : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun γ : ℝ ↦ ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t)
      atTop (𝓝 ((z₀ 0) ^ 2 + (2 * κ + g ^ 2 * (z₀ 1) ^ 2) * t + g ^ 2 * κ * t ^ 2)) := by
  have hsub0 : Tendsto (fun γ : ℝ ↦
      ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ t -
        ((z₀ 0) ^ 2 + (2 * κ + g ^ 2 * (z₀ 1) ^ 2) * t + g ^ 2 * κ * t ^ 2))
      atTop (𝓝 0) :=
    (ouGaussianAvg_resnickLinearShearSol_sub_isBigO_inv κ g z₀ ht).trans_tendsto
      tendsto_inv_atTop_zero
  have hadd := hsub0.add_const ((z₀ 0) ^ 2 + (2 * κ + g ^ 2 * (z₀ 1) ^ 2) * t + g ^ 2 * κ * t ^ 2)
  simpa only [zero_add, sub_add_cancel] using hadd

/-- **Bridge to the 3-Channel Wiener-Space Feynman–Kac Moment Solution**: for $\kappa \ge 0$ and
$t \in \mathbb{R}_{\ge 0}$, the $\gamma \to \infty$ white-noise limit of Resnick's colored-noise
Ornstein–Uhlenbeck solution equals the exact joint Brownian expectation
$\int_\Omega (X^{(\mathbf{z}_0)}_1(t))^2\,\mathrm{d}P$ of `linearShearBackwardSDE` on
`MultiWienerSpace (Fin 3)`. -/
theorem tendsto_ouGaussianAvg_resnickLinearShearSol_eq_feynmanKac {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) :
    Tendsto (fun γ : ℝ ↦ ouGaussianAvg (resnickLinearShearSol κ g γ) z₀ (t : ℝ))
      atTop
      (𝓝 (∫ ω_, (linearShearBackwardSDE κ g z₀ t ω_ 0) ^ 2 ∂(multiWienerMeasure (Fin 3)))) := by
  rw [integral_sq_linearShearBackwardSDE_fst hκ g z₀ t]
  exact tendsto_ouGaussianAvg_resnickLinearShearSol κ g z₀ t.coe_nonneg

private noncomputable def rlsA1 (g γ s : ℝ) : ℝ :=
  -(2 * g / Real.sqrt γ) * (1 - Real.exp (-γ * s))

private noncomputable def rlsA2 (g γ s : ℝ) : ℝ :=
  (g ^ 2 / (2 * γ)) * (1 - Real.exp (-γ * s)) ^ 2

private noncomputable def rlsA3 (g γ s : ℝ) : ℝ :=
  g ^ 2 * ouRelaxationTime γ s

private noncomputable def rlsA4 (κ g γ s : ℝ) : ℝ :=
  (κ * g ^ 2 / (2 * γ ^ 2)) *
    (1 - 4 * Real.exp (-γ * s) + 3 * Real.exp (-2 * γ * s) + 2 * γ * s * Real.exp (-2 * γ * s))

private noncomputable def rlsA5 (κ g γ s : ℝ) : ℝ :=
  2 * κ * s + g ^ 2 * κ * s ^ 2 - (2 * κ * g ^ 2 / γ) * ouRelaxationTime γ s

private lemma rls_eq_decomp (κ g γ : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (z s : ℝ) :
    resnickLinearShearSol κ g γ y z s =
      (y 0) ^ 2 + rlsA1 g γ s * (y 0 * y 1 * z) +
        rlsA2 g γ s * ((y 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ s * (y 1) ^ 2 +
        rlsA4 κ g γ s * (2 * z ^ 2 - 1) + rlsA5 κ g γ s := by
  dsimp [resnickLinearShearSol, rlsA1, rlsA2, rlsA3, rlsA4, rlsA5]

private lemma contDiff_rlsA (κ g γ : ℝ) :
    ContDiff ℝ 2 (rlsA1 g γ) ∧ ContDiff ℝ 2 (rlsA2 g γ) ∧ ContDiff ℝ 2 (rlsA3 g γ) ∧
      ContDiff ℝ 2 (rlsA4 κ g γ) ∧ ContDiff ℝ 2 (rlsA5 κ g γ) := by
  refine ⟨by unfold rlsA1; fun_prop, by unfold rlsA2; fun_prop,
    by unfold rlsA3 ouRelaxationTime; fun_prop, by unfold rlsA4; fun_prop,
    by unfold rlsA5 ouRelaxationTime; fun_prop⟩

private lemma deriv_resnickLinearShearSol_time (κ g γ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (z s : ℝ) :
    deriv (fun τ ↦ resnickLinearShearSol κ g γ x z τ) s =
      deriv (rlsA1 g γ) s * (x 0 * x 1 * z) +
        deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) +
        deriv (rlsA3 g γ) s * (x 1) ^ 2 +
        deriv (rlsA4 κ g γ) s * (2 * z ^ 2 - 1) +
        deriv (rlsA5 κ g γ) s := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := contDiff_rlsA κ g γ
  have hd1 := (hc1.differentiable two_ne_zero s).hasDerivAt
  have hd2 := (hc2.differentiable two_ne_zero s).hasDerivAt
  have hd3 := (hc3.differentiable two_ne_zero s).hasDerivAt
  have hd4 := (hc4.differentiable two_ne_zero s).hasDerivAt
  have hd5 := (hc5.differentiable two_ne_zero s).hasDerivAt
  have hfn : (fun τ ↦ resnickLinearShearSol κ g γ x z τ) = fun τ ↦
      ((x 0) ^ 2 + rlsA1 g γ τ * (x 0 * x 1 * z) +
        rlsA2 g γ τ * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) +
        rlsA3 g γ τ * (x 1) ^ 2 + rlsA4 κ g γ τ * (2 * z ^ 2 - 1)) + rlsA5 κ g γ τ := by
    ext τ; rw [rls_eq_decomp]
  have hd := (((((hd1.mul_const (x 0 * x 1 * z)).const_add ((x 0) ^ 2)).add
    (hd2.mul_const ((x 1) ^ 2 * (2 * z ^ 2 - 1)))).add (hd3.mul_const ((x 1) ^ 2))).add
    (hd4.mul_const (2 * z ^ 2 - 1))).add hd5
  rw [hfn]
  exact hd.deriv

private lemma bddOn_Icc_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ ball t 1, |f s| ≤ M := by
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := t - 1) (b := t + 1)).bddAbove_image hf.abs.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun s hs ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hs
  exact (hM ⟨s, ⟨by linarith, by linarith⟩, rfl⟩).trans (le_max_left M 0)

private lemma poly2_bounds (z : ℝ) :
    (1 : ℝ) ≤ (1 + |z|) ^ 2 ∧ |z| ≤ (1 + |z|) ^ 2 ∧ |2 * z ^ 2 - 1| ≤ 3 * (1 + |z|) ^ 2 := by
  have hz1 : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have h1 : (1 : ℝ) ≤ (1 + |z|) ^ 2 := one_le_pow₀ hz1
  have hz : |z| ≤ (1 + |z|) ^ 2 := by
    calc |z| ≤ (1 + |z|) * 1 := by linarith
      _ ≤ (1 + |z|) * (1 + |z|) := mul_le_mul_of_nonneg_left hz1 (by positivity)
      _ = (1 + |z|) ^ 2 := (sq _).symm
  have hz2 : z ^ 2 ≤ (1 + |z|) ^ 2 := by
    rw [← sq_abs z]
    exact sq_le_sq' (by linarith [abs_nonneg z]) (by linarith [abs_nonneg z])
  have h2 : |2 * z ^ 2 - 1| ≤ 3 * (1 + |z|) ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg z), abs_one]
      linarith)
  exact ⟨h1, hz, h2⟩

private lemma norm_smulRight_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (q : F) :
    ‖c.smulRight q‖ ≤ ‖c‖ * ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg c) (norm_nonneg q))
    fun w ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs, mul_assoc,
    mul_comm ‖q‖ ‖w‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using c.le_opNorm w)
    (norm_nonneg q)

/-- **Regularity and Polynomial Growth of `resnickLinearShearSol`**: for every $\kappa, g, \gamma$,
`resnickLinearShearSol κ g γ` satisfies `SmoothPolyGrowthOU`. -/
theorem smoothPolyGrowthOU_resnickLinearShearSol (κ g γ : ℝ) :
    SmoothPolyGrowthOU (resnickLinearShearSol κ g γ) where
  contDiff_space z t := by
    let a₁ := rlsA1 g γ t
    let a₂ := rlsA2 g γ t
    let a₃ := rlsA3 g γ t
    let c₀ := rlsA4 κ g γ t * (2 * z ^ 2 - 1) + rlsA5 κ g γ t
    have hsp : (fun y : EuclideanSpace ℝ (Fin 2) ↦ resnickLinearShearSol κ g γ y z t) =
        fun y ↦ (y 0) ^ 2 + (a₁ * z) * (y 0 * y 1) +
          (a₂ * (2 * z ^ 2 - 1) + a₃) * (y 1) ^ 2 + c₀ := by
      ext y; rw [rls_eq_decomp]; dsimp [a₁, a₂, a₃, c₀]; ring
    rw [hsp]
    have hp0 := contDiff_euclideanProj (d := 2) 0
    have hp1 := contDiff_euclideanProj (d := 2) 1
    exact (((hp0.pow 2).add (contDiff_const.mul (hp0.mul hp1))).add
      (contDiff_const.mul (hp1.pow 2))).add contDiff_const
  contDiff_z x t := by
    dsimp [resnickLinearShearSol]
    fun_prop
  continuous_z_time_deriv x s := by
    simp_rw [deriv_resnickLinearShearSol_time]
    fun_prop
  continuous_z_space y t := by
    dsimp [resnickLinearShearSol]
    fun_prop
  continuous_z_fderiv1 y t := by
    have heq : (fun z : ℝ ↦ fderiv ℝ (fun w ↦ resnickLinearShearSol κ g γ w z t) y) =
        fun z ↦ (2 * y 0 + rlsA1 g γ t * z * y 1) •
            EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
          (rlsA1 g γ t * z * y 0 +
            2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1) •
            EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
      ext z
      dsimp only [rlsA1, rlsA2, rlsA3]
      rw [(hasFDerivAt_resnickLinearShearSol_space κ g γ z t y).fderiv]
    rw [heq]
    fun_prop
  continuous_z_fderiv2 y t := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let L2 : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      fun z ↦ (2 : ℝ) • (p0.smulRight p0) + (rlsA1 g γ t * z) • (p1.smulRight p0) +
        (rlsA1 g γ t * z) • (p0.smulRight p1) +
        (2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t)) • (p1.smulRight p1)
    have hL1 : ∀ z (w : EuclideanSpace ℝ (Fin 2)),
        fderiv ℝ (fun u ↦ resnickLinearShearSol κ g γ u z t) w = L2 z w := by
      intro z w
      rw [(hasFDerivAt_resnickLinearShearSol_space κ g γ z t w).fderiv]
      dsimp [L2, p0, p1, rlsA1, rlsA2, rlsA3]
      ext v
      simp [smul_eq_mul]
      ring
    have heq : (fun z : ℝ ↦
          fderiv ℝ (fderiv ℝ (fun u ↦ resnickLinearShearSol κ g γ u z t)) y) = L2 := by
      ext1 z
      change fderiv ℝ (fun u ↦ fderiv ℝ (fun u' ↦ resnickLinearShearSol κ g γ u' z t) u) y =
        L2 z
      rw [show (fun u ↦ fderiv ℝ (fun u' ↦ resnickLinearShearSol κ g γ u' z t) u) = L2 z from
        funext (hL1 z), (L2 z).hasFDerivAt.fderiv]
    rw [heq]
    dsimp [L2]
    fun_prop
  bound_time x t := by
    obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := contDiff_rlsA κ g γ
    obtain ⟨M1, hM1, hb1⟩ := bddOn_Icc_of_continuous hc1.continuous t
    obtain ⟨M2, hM2, hb2⟩ := bddOn_Icc_of_continuous hc2.continuous t
    obtain ⟨M3, hM3, hb3⟩ := bddOn_Icc_of_continuous hc3.continuous t
    obtain ⟨M4, hM4, hb4⟩ := bddOn_Icc_of_continuous hc4.continuous t
    obtain ⟨M5, hM5, hb5⟩ := bddOn_Icc_of_continuous hc5.continuous t
    obtain ⟨D1, hD1, hdb1⟩ := bddOn_Icc_of_continuous (hc1.continuous_deriv (by norm_num)) t
    obtain ⟨D2, hD2, hdb2⟩ := bddOn_Icc_of_continuous (hc2.continuous_deriv (by norm_num)) t
    obtain ⟨D3, hD3, hdb3⟩ := bddOn_Icc_of_continuous (hc3.continuous_deriv (by norm_num)) t
    obtain ⟨D4, hD4, hdb4⟩ := bddOn_Icc_of_continuous (hc4.continuous_deriv (by norm_num)) t
    obtain ⟨D5, hD5, hdb5⟩ := bddOn_Icc_of_continuous (hc5.continuous_deriv (by norm_num)) t
    let C : ℝ := ((x 0) ^ 2 + M1 * |x 0 * x 1| + 3 * M2 * (x 1) ^ 2 + M3 * (x 1) ^ 2 +
        3 * M4 + M5) +
      (D1 * |x 0 * x 1| + 3 * D2 * (x 1) ^ 2 + D3 * (x 1) ^ 2 + 3 * D4 + D5)
    refine ⟨1, zero_lt_one, C, 2, ?_, ?_⟩
    · intro z
      have ht_mem : t ∈ ball t 1 := mem_ball_self zero_lt_one
      obtain ⟨h1, hz, h2⟩ := poly2_bounds z
      have hb1t := hb1 t ht_mem
      have hb2t := hb2 t ht_mem
      have hb3t := hb3 t ht_mem
      have hb4t := hb4 t ht_mem
      have hb5t := hb5 t ht_mem
      rw [rls_eq_decomp]
      have htri : |(x 0) ^ 2 + rlsA1 g γ t * (x 0 * x 1 * z) +
              rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ t * (x 1) ^ 2 +
              rlsA4 κ g γ t * (2 * z ^ 2 - 1) + rlsA5 κ g γ t| ≤
          |(x 0) ^ 2| + |rlsA1 g γ t * (x 0 * x 1 * z)| +
            |rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1))| + |rlsA3 g γ t * (x 1) ^ 2| +
            |rlsA4 κ g γ t * (2 * z ^ 2 - 1)| + |rlsA5 κ g γ t| := by
        have a1 := abs_add_le ((x 0) ^ 2 + rlsA1 g γ t * (x 0 * x 1 * z) +
          rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ t * (x 1) ^ 2 +
          rlsA4 κ g γ t * (2 * z ^ 2 - 1)) (rlsA5 κ g γ t)
        have a2 := abs_add_le ((x 0) ^ 2 + rlsA1 g γ t * (x 0 * x 1 * z) +
          rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ t * (x 1) ^ 2)
          (rlsA4 κ g γ t * (2 * z ^ 2 - 1))
        have a3 := abs_add_le ((x 0) ^ 2 + rlsA1 g γ t * (x 0 * x 1 * z) +
          rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1))) (rlsA3 g γ t * (x 1) ^ 2)
        have a4 := abs_add_le ((x 0) ^ 2 + rlsA1 g γ t * (x 0 * x 1 * z))
          (rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1)))
        have a5 := abs_add_le ((x 0) ^ 2) (rlsA1 g γ t * (x 0 * x 1 * z))
        linarith
      have hterm0 : |(x 0) ^ 2| ≤ (x 0) ^ 2 * (1 + |z|) ^ 2 := by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact le_mul_of_one_le_right (sq_nonneg _) h1
      have hterm1 : |rlsA1 g γ t * (x 0 * x 1 * z)| ≤ M1 * (|x 0 * x 1| * (1 + |z|) ^ 2) := by
        rw [abs_mul, abs_mul (x 0 * x 1) z]
        exact mul_le_mul hb1t (mul_le_mul_of_nonneg_left hz (abs_nonneg _))
          (by positivity) hM1
      have hterm2 : |rlsA2 g γ t * ((x 1) ^ 2 * (2 * z ^ 2 - 1))| ≤
          M2 * ((x 1) ^ 2 * (3 * (1 + |z|) ^ 2)) := by
        rw [abs_mul, abs_mul ((x 1) ^ 2), abs_of_nonneg (sq_nonneg (x 1))]
        exact mul_le_mul hb2t (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity) hM2
      have hterm3 : |rlsA3 g γ t * (x 1) ^ 2| ≤ M3 * (x 1) ^ 2 * (1 + |z|) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x 1))]
        exact (mul_le_mul_of_nonneg_right hb3t (sq_nonneg _)).trans
          (le_mul_of_one_le_right (mul_nonneg hM3 (sq_nonneg _)) h1)
      have hterm4 : |rlsA4 κ g γ t * (2 * z ^ 2 - 1)| ≤ M4 * (3 * (1 + |z|) ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hb4t h2 (abs_nonneg _) hM4
      have hterm5 : |rlsA5 κ g γ t| ≤ M5 * (1 + |z|) ^ 2 :=
        hb5t.trans (le_mul_of_one_le_right hM5 h1)
      have hnonneg : 0 ≤ D1 * |x 0 * x 1| + 3 * D2 * (x 1) ^ 2 + D3 * (x 1) ^ 2 +
          3 * D4 + D5 := by positivity
      have hC_pos := mul_nonneg hnonneg (sq_nonneg (1 + |z|))
      dsimp [C]
      linarith
    · intro s hs z
      obtain ⟨h1, hz, h2⟩ := poly2_bounds z
      have hd1s := hdb1 s hs
      have hd2s := hdb2 s hs
      have hd3s := hdb3 s hs
      have hd4s := hdb4 s hs
      have hd5s := hdb5 s hs
      rw [deriv_resnickLinearShearSol_time]
      have htri : |deriv (rlsA1 g γ) s * (x 0 * x 1 * z) +
              deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) +
              deriv (rlsA3 g γ) s * (x 1) ^ 2 + deriv (rlsA4 κ g γ) s * (2 * z ^ 2 - 1) +
              deriv (rlsA5 κ g γ) s| ≤
          |deriv (rlsA1 g γ) s * (x 0 * x 1 * z)| +
            |deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1))| +
            |deriv (rlsA3 g γ) s * (x 1) ^ 2| + |deriv (rlsA4 κ g γ) s * (2 * z ^ 2 - 1)| +
            |deriv (rlsA5 κ g γ) s| := by
        have a1 := abs_add_le (deriv (rlsA1 g γ) s * (x 0 * x 1 * z) +
          deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) +
          deriv (rlsA3 g γ) s * (x 1) ^ 2 + deriv (rlsA4 κ g γ) s * (2 * z ^ 2 - 1))
          (deriv (rlsA5 κ g γ) s)
        have a2 := abs_add_le (deriv (rlsA1 g γ) s * (x 0 * x 1 * z) +
          deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1)) +
          deriv (rlsA3 g γ) s * (x 1) ^ 2) (deriv (rlsA4 κ g γ) s * (2 * z ^ 2 - 1))
        have a3 := abs_add_le (deriv (rlsA1 g γ) s * (x 0 * x 1 * z) +
          deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1)))
          (deriv (rlsA3 g γ) s * (x 1) ^ 2)
        have a4 := abs_add_le (deriv (rlsA1 g γ) s * (x 0 * x 1 * z))
          (deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1)))
        linarith
      have hterm1 : |deriv (rlsA1 g γ) s * (x 0 * x 1 * z)| ≤
          D1 * (|x 0 * x 1| * (1 + |z|) ^ 2) := by
        rw [abs_mul, abs_mul (x 0 * x 1) z]
        exact mul_le_mul hd1s (mul_le_mul_of_nonneg_left hz (abs_nonneg _)) (by positivity) hD1
      have hterm2 : |deriv (rlsA2 g γ) s * ((x 1) ^ 2 * (2 * z ^ 2 - 1))| ≤
          D2 * ((x 1) ^ 2 * (3 * (1 + |z|) ^ 2)) := by
        rw [abs_mul, abs_mul ((x 1) ^ 2), abs_of_nonneg (sq_nonneg (x 1))]
        exact mul_le_mul hd2s (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (by positivity) hD2
      have hterm3 : |deriv (rlsA3 g γ) s * (x 1) ^ 2| ≤ D3 * (x 1) ^ 2 * (1 + |z|) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (x 1))]
        exact (mul_le_mul_of_nonneg_right hd3s (sq_nonneg _)).trans
          (le_mul_of_one_le_right (mul_nonneg hD3 (sq_nonneg _)) h1)
      have hterm4 : |deriv (rlsA4 κ g γ) s * (2 * z ^ 2 - 1)| ≤ D4 * (3 * (1 + |z|) ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul hd4s h2 (abs_nonneg _) hD4
      have hterm5 : |deriv (rlsA5 κ g γ) s| ≤ D5 * (1 + |z|) ^ 2 :=
        hd5s.trans (le_mul_of_one_le_right hD5 h1)
      have hnonneg : 0 ≤ (x 0) ^ 2 + M1 * |x 0 * x 1| + 3 * M2 * (x 1) ^ 2 +
          M3 * (x 1) ^ 2 + 3 * M4 + M5 := by positivity
      have hC_pos := mul_nonneg hnonneg (sq_nonneg (1 + |z|))
      dsimp [C]
      linarith
  bound_space x t := by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
    let R : ℝ := ‖x‖ + 1
    let A1 : ℝ := |rlsA1 g γ t|
    let A2 : ℝ := |rlsA2 g γ t|
    let A3 : ℝ := |rlsA3 g γ t|
    let A4 : ℝ := |rlsA4 κ g γ t|
    let A5 : ℝ := |rlsA5 κ g γ t|
    let C0 : ℝ := R ^ 2 + A1 * (R ^ 2) + 3 * A2 * R ^ 2 + A3 * R ^ 2 + 3 * A4 + A5
    let C1 : ℝ := (2 * R + A1 * R) * ‖p0‖ + (A1 * R + 2 * (3 * A2 + A3) * R) * ‖p1‖
    let C2 : ℝ := (2 * ‖p0‖ + A1 * ‖p1‖) * ‖p0‖ + (A1 * ‖p0‖ + 2 * (3 * A2 + A3) * ‖p1‖) * ‖p1‖
    refine ⟨1, zero_lt_one, max C0 (max C1 C2), 2, fun y hy z ↦ ?_⟩
    have hyR : ‖y‖ ≤ R := by
      have hd : dist y x < 1 := Metric.mem_ball.mp hy
      calc ‖y‖ = ‖x + (y - x)‖ := by rw [add_sub_cancel]
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ ‖x‖ + 1 := by rw [← dist_eq_norm]; linarith
    have hy0 : |y 0| ≤ R := (PiLp.norm_apply_le y 0).trans hyR
    have hy1 : |y 1| ≤ R := (PiLp.norm_apply_le y 1).trans hyR
    obtain ⟨h1, hz, h2⟩ := poly2_bounds z
    have hR0 : 0 ≤ R := by positivity
    have hC0 : |resnickLinearShearSol κ g γ y z t| ≤ C0 * (1 + |z|) ^ 2 := by
      rw [rls_eq_decomp]
      have htri : |(y 0) ^ 2 + rlsA1 g γ t * (y 0 * y 1 * z) +
              rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ t * (y 1) ^ 2 +
              rlsA4 κ g γ t * (2 * z ^ 2 - 1) + rlsA5 κ g γ t| ≤
          |(y 0) ^ 2| + |rlsA1 g γ t * (y 0 * y 1 * z)| +
            |rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1))| + |rlsA3 g γ t * (y 1) ^ 2| +
            |rlsA4 κ g γ t * (2 * z ^ 2 - 1)| + |rlsA5 κ g γ t| := by
        have a1 := abs_add_le ((y 0) ^ 2 + rlsA1 g γ t * (y 0 * y 1 * z) +
          rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ t * (y 1) ^ 2 +
          rlsA4 κ g γ t * (2 * z ^ 2 - 1)) (rlsA5 κ g γ t)
        have a2 := abs_add_le ((y 0) ^ 2 + rlsA1 g γ t * (y 0 * y 1 * z) +
          rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1)) + rlsA3 g γ t * (y 1) ^ 2)
          (rlsA4 κ g γ t * (2 * z ^ 2 - 1))
        have a3 := abs_add_le ((y 0) ^ 2 + rlsA1 g γ t * (y 0 * y 1 * z) +
          rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1))) (rlsA3 g γ t * (y 1) ^ 2)
        have a4 := abs_add_le ((y 0) ^ 2 + rlsA1 g γ t * (y 0 * y 1 * z))
          (rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1)))
        have a5 := abs_add_le ((y 0) ^ 2) (rlsA1 g γ t * (y 0 * y 1 * z))
        linarith
      have hterm0 : |(y 0) ^ 2| ≤ R ^ 2 * (1 + |z|) ^ 2 := by
        rw [abs_pow]
        exact (pow_le_pow_left₀ (abs_nonneg _) hy0 2).trans
          (le_mul_of_one_le_right (sq_nonneg _) h1)
      have hterm1 : |rlsA1 g γ t * (y 0 * y 1 * z)| ≤ A1 * (R ^ 2 * (1 + |z|) ^ 2) := by
        rw [abs_mul, abs_mul (y 0 * y 1) z, abs_mul (y 0) (y 1)]
        have hp : |y 0| * |y 1| * |z| ≤ R ^ 2 * (1 + |z|) ^ 2 := by
          rw [sq]
          exact mul_le_mul (mul_le_mul hy0 hy1 (abs_nonneg _) hR0) hz (abs_nonneg _)
            (mul_nonneg hR0 hR0)
        exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      have hterm2 : |rlsA2 g γ t * ((y 1) ^ 2 * (2 * z ^ 2 - 1))| ≤
          A2 * (R ^ 2 * (3 * (1 + |z|) ^ 2)) := by
        rw [abs_mul, abs_mul ((y 1) ^ 2), abs_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy1 2) h2 (abs_nonneg _) (sq_nonneg _))
          (abs_nonneg _)
      have hterm3 : |rlsA3 g γ t * (y 1) ^ 2| ≤ A3 * R ^ 2 * (1 + |z|) ^ 2 := by
        rw [abs_mul, abs_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (abs_nonneg _) hy1 2).trans
            (le_mul_of_one_le_right (sq_nonneg _) h1))
          (abs_nonneg _)
      have hterm4 : |rlsA4 κ g γ t * (2 * z ^ 2 - 1)| ≤ A4 * (3 * (1 + |z|) ^ 2) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
      have hterm5 : |rlsA5 κ g γ t| ≤ A5 * (1 + |z|) ^ 2 :=
        le_mul_of_one_le_right (abs_nonneg _) h1
      dsimp [C0]
      linarith
    have hC1 : ‖fderiv ℝ (fun w ↦ resnickLinearShearSol κ g γ w z t) y‖ ≤ C1 * (1 + |z|) ^ 2 := by
      rw [(hasFDerivAt_resnickLinearShearSol_space κ g γ z t y).fderiv]
      change ‖(2 * y 0 + rlsA1 g γ t * z * y 1) • p0 +
          (rlsA1 g γ t * z * y 0 +
            2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1) • p1‖ ≤ _
      have hc0 : |2 * y 0 + rlsA1 g γ t * z * y 1| ≤ (2 * R + A1 * R) * (1 + |z|) ^ 2 := by
        have h2y : |2 * y 0| ≤ 2 * R * (1 + |z|) ^ 2 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact (mul_le_mul_of_nonneg_left hy0 two_pos.le).trans
            (le_mul_of_one_le_right (mul_nonneg two_pos.le hR0) h1)
        have hay : |rlsA1 g γ t * z * y 1| ≤ A1 * R * (1 + |z|) ^ 2 := by
          rw [abs_mul, abs_mul]
          calc A1 * |z| * |y 1| ≤ A1 * (1 + |z|) ^ 2 * R := by gcongr
            _ = A1 * R * (1 + |z|) ^ 2 := by ring
        calc |2 * y 0 + rlsA1 g γ t * z * y 1|
            ≤ |2 * y 0| + |rlsA1 g γ t * z * y 1| := abs_add_le _ _
          _ ≤ 2 * R * (1 + |z|) ^ 2 + A1 * R * (1 + |z|) ^ 2 := add_le_add h2y hay
          _ = (2 * R + A1 * R) * (1 + |z|) ^ 2 := by ring
      have hc1 : |rlsA1 g γ t * z * y 0 +
            2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1| ≤
            (A1 * R + 2 * (3 * A2 + A3) * R) * (1 + |z|) ^ 2 := by
        have hcoef : |rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t| ≤
            (3 * A2 + A3) * (1 + |z|) ^ 2 := by
          calc |rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t|
              ≤ |rlsA2 g γ t * (2 * z ^ 2 - 1)| + |rlsA3 g γ t| := abs_add_le _ _
            _ = A2 * |2 * z ^ 2 - 1| + A3 := by rw [abs_mul]
            _ ≤ A2 * (3 * (1 + |z|) ^ 2) + A3 * (1 + |z|) ^ 2 :=
                add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
                  (le_mul_of_one_le_right (abs_nonneg _) h1)
            _ = (3 * A2 + A3) * (1 + |z|) ^ 2 := by ring
        calc |rlsA1 g γ t * z * y 0 +
                2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1|
            ≤ |rlsA1 g γ t * z * y 0| +
                |2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1| := abs_add_le _ _
          _ = A1 * |z| * |y 0| +
                2 * |rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t| * |y 1| := by
              simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), A1]
          _ ≤ A1 * (1 + |z|) ^ 2 * R + 2 * ((3 * A2 + A3) * (1 + |z|) ^ 2) * R := by gcongr
          _ = (A1 * R + 2 * (3 * A2 + A3) * R) * (1 + |z|) ^ 2 := by ring
      calc ‖(2 * y 0 + rlsA1 g γ t * z * y 1) • p0 +
              (rlsA1 g γ t * z * y 0 +
                2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1) • p1‖
          ≤ ‖(2 * y 0 + rlsA1 g γ t * z * y 1) • p0‖ +
              ‖(rlsA1 g γ t * z * y 0 +
                2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1) • p1‖ := norm_add_le _ _
        _ = |2 * y 0 + rlsA1 g γ t * z * y 1| * ‖p0‖ +
              |rlsA1 g γ t * z * y 0 +
                2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t) * y 1| * ‖p1‖ := by
            simp only [norm_smul, Real.norm_eq_abs]
        _ ≤ (2 * R + A1 * R) * (1 + |z|) ^ 2 * ‖p0‖ +
              (A1 * R + 2 * (3 * A2 + A3) * R) * (1 + |z|) ^ 2 * ‖p1‖ := by gcongr
        _ = C1 * (1 + |z|) ^ 2 := by dsimp [C1]; ring
    have hC2 : ‖fderiv ℝ (fderiv ℝ (fun w ↦ resnickLinearShearSol κ g γ w z t)) y‖ ≤
        C2 * (1 + |z|) ^ 2 := by
      let L2 : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
        (2 : ℝ) • (p0.smulRight p0) + (rlsA1 g γ t * z) • (p1.smulRight p0) +
          (rlsA1 g γ t * z) • (p0.smulRight p1) +
          (2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t)) • (p1.smulRight p1)
      have hfn : (fun u ↦ fderiv ℝ (fun w ↦ resnickLinearShearSol κ g γ w z t) u) = L2 := by
        ext u v
        rw [(hasFDerivAt_resnickLinearShearSol_space κ g γ z t u).fderiv]
        dsimp [L2, p0, p1, rlsA1, rlsA2, rlsA3]
        simp [smul_eq_mul]
        ring
      change ‖fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ resnickLinearShearSol κ g γ w z t) u) y‖ ≤ _
      rw [hfn, L2.hasFDerivAt.fderiv]
      have hcoef : |rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t| ≤
          (3 * A2 + A3) * (1 + |z|) ^ 2 := by
        calc |rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t|
            ≤ |rlsA2 g γ t * (2 * z ^ 2 - 1)| + |rlsA3 g γ t| := abs_add_le _ _
          _ = A2 * |2 * z ^ 2 - 1| + A3 := by rw [abs_mul]
          _ ≤ A2 * (3 * (1 + |z|) ^ 2) + A3 * (1 + |z|) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
                (le_mul_of_one_le_right (abs_nonneg _) h1)
          _ = (3 * A2 + A3) * (1 + |z|) ^ 2 := by ring
      have h00 : ‖(2 : ℝ) • (p0.smulRight p0)‖ ≤ 2 * (‖p0‖ * ‖p0‖) * (1 + |z|) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact (mul_le_mul_of_nonneg_left (norm_smulRight_le p0 p0) two_pos.le).trans
          (le_mul_of_one_le_right (by positivity) h1)
      have h10 : ‖(rlsA1 g γ t * z) • (p1.smulRight p0)‖ ≤
          A1 * (‖p1‖ * ‖p0‖) * (1 + |z|) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg (rlsA1 g γ t)))
          (norm_smulRight_le p1 p0) (norm_nonneg _) (by positivity)
        calc |rlsA1 g γ t| * |z| * ‖p1.smulRight p0‖
            ≤ |rlsA1 g γ t| * (1 + |z|) ^ 2 * (‖p1‖ * ‖p0‖) := hm
          _ = A1 * (‖p1‖ * ‖p0‖) * (1 + |z|) ^ 2 := by dsimp [A1]; ring
      have h01 : ‖(rlsA1 g γ t * z) • (p0.smulRight p1)‖ ≤
          A1 * (‖p0‖ * ‖p1‖) * (1 + |z|) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg (rlsA1 g γ t)))
          (norm_smulRight_le p0 p1) (norm_nonneg _) (by positivity)
        calc |rlsA1 g γ t| * |z| * ‖p0.smulRight p1‖
            ≤ |rlsA1 g γ t| * (1 + |z|) ^ 2 * (‖p0‖ * ‖p1‖) := hm
          _ = A1 * (‖p0‖ * ‖p1‖) * (1 + |z|) ^ 2 := by dsimp [A1]; ring
      have h11 : ‖(2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t)) • (p1.smulRight p1)‖ ≤
          2 * (3 * A2 + A3) * (‖p1‖ * ‖p1‖) * (1 + |z|) ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hm := mul_le_mul (mul_le_mul_of_nonneg_left hcoef two_pos.le)
          (norm_smulRight_le p1 p1) (norm_nonneg _) (by positivity)
        exact hm.trans_eq (by ring)
      have htri1 := norm_add_le
        ((2 : ℝ) • (p0.smulRight p0) + (rlsA1 g γ t * z) • (p1.smulRight p0) +
          (rlsA1 g γ t * z) • (p0.smulRight p1))
        ((2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t)) • (p1.smulRight p1))
      have htri2 := norm_add_le
        ((2 : ℝ) • (p0.smulRight p0) + (rlsA1 g γ t * z) • (p1.smulRight p0))
        ((rlsA1 g γ t * z) • (p0.smulRight p1))
      have htri3 := norm_add_le ((2 : ℝ) • (p0.smulRight p0))
        ((rlsA1 g γ t * z) • (p1.smulRight p0))
      have htri : ‖L2‖ ≤ ‖(2 : ℝ) • (p0.smulRight p0)‖ +
          ‖(rlsA1 g γ t * z) • (p1.smulRight p0)‖ +
          ‖(rlsA1 g γ t * z) • (p0.smulRight p1)‖ +
          ‖(2 * (rlsA2 g γ t * (2 * z ^ 2 - 1) + rlsA3 g γ t)) • (p1.smulRight p1)‖ := by
        dsimp [L2]; linarith
      dsimp [C2]
      linarith
    exact ⟨hC0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)),
      hC1.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
        (sq_nonneg _)),
      hC2.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (sq_nonneg _))⟩
  bound_z x t := by
    let b1 : ℝ := rlsA1 g γ t * (x 0 * x 1)
    let b2 : ℝ := 2 * (rlsA2 g γ t * (x 1) ^ 2 + rlsA4 κ g γ t)
    have hd1 : deriv (fun u ↦ resnickLinearShearSol κ g γ x u t) = fun u ↦ b1 + 2 * b2 * u := by
      ext u
      have hfn : (fun v ↦ resnickLinearShearSol κ g γ x v t) = fun v ↦
          ((x 0) ^ 2 + rlsA3 g γ t * (x 1) ^ 2 + rlsA5 κ g γ t -
            (rlsA2 g γ t * (x 1) ^ 2 + rlsA4 κ g γ t)) + b1 * v + b2 * v ^ 2 := by
        ext v; rw [rls_eq_decomp]; dsimp [b1, b2]; ring
      have hd := (((hasDerivAt_id u).const_mul b1).const_add
        ((x 0) ^ 2 + rlsA3 g γ t * (x 1) ^ 2 + rlsA5 κ g γ t -
          (rlsA2 g γ t * (x 1) ^ 2 + rlsA4 κ g γ t))).add
        ((hasDerivAt_pow 2 u).const_mul b2)
      rw [hfn]
      exact (hd.congr_deriv (by ring)).deriv
    have hd2 : ∀ u : ℝ, deriv (deriv (fun v ↦ resnickLinearShearSol κ g γ x v t)) u = 2 * b2 := by
      intro u
      rw [hd1]
      exact (((hasDerivAt_id u).const_mul (2 * b2)).const_add b1 |>.congr_deriv (by ring)).deriv
    refine ⟨|b1| + 2 * |b2|, 1, fun z ↦ ⟨?_, ?_⟩⟩
    · rw [hd1, pow_one]
      calc |b1 + 2 * b2 * z| ≤ |b1| + |2 * b2 * z| := abs_add_le _ _
        _ = |b1| + 2 * |b2| * |z| := by
            rw [abs_mul (2 * b2) z, abs_mul 2 b2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ |b1| * (1 + |z|) + 2 * |b2| * (1 + |z|) := by
            gcongr
            · exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg z])
            · linarith [abs_nonneg z]
        _ = (|b1| + 2 * |b2|) * (1 + |z|) := by ring
    · rw [hd2 z, pow_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |b2| ≤ (|b1| + 2 * |b2|) * 1 := by linarith [abs_nonneg b1]
        _ ≤ (|b1| + 2 * |b2|) * (1 + |z|) := by gcongr; linarith [abs_nonneg z]

private lemma ouHermiteOp_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ j ∈ s, ContDiff ℝ 2 (f j)) (z : ℝ) :
    ouHermiteOp (fun w ↦ ∑ j ∈ s, f j w) z = ∑ j ∈ s, ouHermiteOp (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ j ∈ s, ContDiff ℝ 2 (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hsum_cd : ContDiff ℝ 2 (fun w ↦ ∑ j ∈ s, f j w) := by
      simpa using ContDiff.sum fun j hj ↦ hfs j hj
    have heq : (fun w ↦ ∑ j ∈ insert a s, f j w) = fun w ↦ f a w + ∑ j ∈ s, f j w := by
      ext w; exact Finset.sum_insert ha
    rw [heq, ouHermiteOp_add hfa hsum_cd z, ih hfs, Finset.sum_insert ha]

private lemma advectionOp_add_const {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : DifferentiableAt ℝ f x) :
    advectionOp v (fun y ↦ f y + c) x = advectionOp v f x := by
  rw [advectionOp_add v hf (differentiableAt_const c), advectionOp_const, add_zero]

private lemma laplacian_add_const {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (c : ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) :
    (Δ (fun y ↦ f y + c)) x = (Δ f) x := by
  have hcd : ContDiff ℝ 2 (fun y ↦ f y + c) := hf.add contDiff_const
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcd.contDiffAt,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hf.contDiffAt]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp : partialDeriv i (fun y ↦ f y + c) = partialDeriv i f := by
    ext y
    rw [partialDeriv_add i (hf.differentiable two_ne_zero y) (differentiableAt_const c),
      partialDeriv_const, add_zero]
  rw [hp]

/-- **$N$-Point Sum Embedding into `SolvesMultiOUResnickPDE`**: summing any solution $\psi$ of the
1-point multiplicative Resnick PDE across $N$ configuration coordinates solves the $N$-point
single-OU (`M = 1`) multi-OU Resnick PDE. -/
theorem solvesMultiOUResnickPDE_sum_of_multiplicative (N : ℕ) {d : ℕ} {κ g γ : ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {T_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hpde : SolvesResnickMultiplicativePDE κ g γ v₀ ψ T_I)
    (hψ_space : ∀ z t, ContDiff ℝ 2 (fun y ↦ ψ y z t))
    (hψ_z : ∀ x t, ContDiff ℝ 2 (fun z ↦ ψ x z t)) :
    SolvesMultiOUResnickPDE (N := N) (M := 1) κ (fun _ ↦ g) (fun _ ↦ γ)
      (fun w ξs t ↦ (ξs 0) • v₀ w t)
      (fun xs zs t ↦ ∑ j : Fin N, ψ (xs j) (zs 0) t)
      (fun xs ↦ ∑ j : Fin N, T_I (xs j)) where
  differentiable_time xs zs t :=
    DifferentiableAt.fun_sum fun j _ ↦ hpde.differentiable_time (xs j) (zs 0) t
  pde_eq xs zs t := by
    have hdt : deriv (fun s ↦ ∑ j : Fin N, ψ (xs j) (zs 0) s) t =
        ∑ j : Fin N, deriv (fun s ↦ ψ (xs j) (zs 0) s) t := by
      have hfun : (fun s ↦ ∑ j : Fin N, ψ (xs j) (zs 0) s) =
          ∑ j : Fin N, fun s ↦ ψ (xs j) (zs 0) s := by ext s; simp
      rw [hfun, deriv_sum fun j _ ↦ hpde.differentiable_time (xs j) (zs 0) t]
    have hadv :
        nPointSumOp N
          (advectionOp (fun y ↦ (g * Real.sqrt γ * zs 0) • v₀ y t))
          (fun ys ↦ ∑ j : Fin N, ψ (ys j) (zs 0) t) xs =
        ∑ k : Fin N, g * Real.sqrt γ * zs 0 *
          advectionOp (fun y ↦ v₀ y t) (fun y ↦ ψ y (zs 0) t) (xs k) := by
      rw [nPointSumOp_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let c : ℝ := ∑ j ∈ Finset.univ.erase k, ψ (xs j) (zs 0) t
      have hupd : (fun y ↦ ∑ j : Fin N, ψ (Function.update xs k y j) (zs 0) t) =
          fun y ↦ ψ y (zs 0) t + c := by
        ext y
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [slotLiftOp_apply, hupd,
        advectionOp_add_const _ c ((hψ_space (zs 0) t).differentiable two_ne_zero (xs k)),
        advectionOp_apply]
      simp [advectionOp_apply, real_inner_smul_left]
    have hherm :
        multiOUHermiteOp (fun _ : Fin 1 ↦ γ)
          (fun ws ↦ ∑ j : Fin N, ψ (xs j) (ws 0) t) zs =
        ∑ k : Fin N, γ * ouHermiteOp (fun w ↦ ψ (xs k) w t) (zs 0) := by
      rw [multiOUHermiteOp_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        slotLiftOp_apply]
      have hupd : (fun y : ℝ ↦ ∑ j : Fin N, ψ (xs j) (Function.update zs 0 y 0) t) =
          fun y ↦ ∑ j : Fin N, ψ (xs j) y t := by
        ext y; simp
      rw [hupd, ouHermiteOp_finset_sum Finset.univ (fun j _ ↦ hψ_z (xs j) t) (zs 0),
        Finset.mul_sum]
    have hlap :
        κ * nPointSumOp N (fun f ↦ Δ f) (fun ys ↦ ∑ j : Fin N, ψ (ys j) (zs 0) t) xs =
        ∑ k : Fin N, κ * (Δ (fun y ↦ ψ y (zs 0) t)) (xs k) := by
      rw [nPointSumOp_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      let c : ℝ := ∑ j ∈ Finset.univ.erase k, ψ (xs j) (zs 0) t
      have hupd : (fun y ↦ ∑ j : Fin N, ψ (Function.update xs k y j) (zs 0) t) =
          fun y ↦ ψ y (zs 0) t + c := by
        ext y
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [slotLiftOp_apply, hupd, laplacian_add_const c (hψ_space (zs 0) t)]
    rw [hdt, hadv, hherm, hlap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hpde.pde_eq (xs k) (zs 0) t
  init_eq xs zs := Finset.sum_congr rfl fun j _ ↦ hpde.init_eq (xs j) (zs 0)

/-- **$N$-Point Multi-OU Resnick Instantiation for `resnickLinearShearSol`**: for every $N \in
\mathbb{N}$, $\gamma > 0$, and $\kappa, g \in \mathbb{R}$, the symmetric $N$-point sum of
`resnickLinearShearSol κ g γ` solves `SolvesMultiOUResnickPDE`. -/
theorem solvesMultiOUResnickPDE_resnickLinearShearSol (N : ℕ) (κ g : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    SolvesMultiOUResnickPDE (N := N) (M := 1) κ (fun _ ↦ g) (fun _ ↦ γ)
      (fun w ξs _ ↦ (ξs 0) • linearShearFlow w)
      (fun xs zs t ↦ ∑ j : Fin N, resnickLinearShearSol κ g γ (xs j) (zs 0) t)
      (fun xs ↦ ∑ j : Fin N, (xs j 0) ^ 2) :=
  solvesMultiOUResnickPDE_sum_of_multiplicative N
    (solvesResnickMultiplicativePDE_resnickLinearShearSol κ g hγ)
    (smoothPolyGrowthOU_resnickLinearShearSol κ g γ).contDiff_space
    (smoothPolyGrowthOU_resnickLinearShearSol κ g γ).contDiff_z

end Papers.arxiv_2202_11223
