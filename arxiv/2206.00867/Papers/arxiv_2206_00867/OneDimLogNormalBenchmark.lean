module

/-
Source paper attribution (adapted work):
Authors: Ting Wang, Jaroslaw Knap
Title: Stochastic Deep-Ritz for Parametric Uncertainty Quantification
Source: arXiv:2206.00867 (v3), https://arxiv.org/abs/2206.00867
Copyright © 2022 Ting Wang, Jaroslaw Knap. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided "as-is" without warranties of any kind; see Section 5
  (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0.
Adaptation notice: These Lean 4 modules are an AI-generated mathematical formalization
  adapted and modified from the source preprint.
Non-endorsement: Nothing in this adaptation constitutes or implies endorsement by the
  original authors or licensors.
-/

public import Papers.arxiv_2206_00867.VariationalModel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# One-Dimensional Log-Normal Diffusion Stochastic Benchmark

Formalization of Section 4.1 of `arXiv:2206.00867v3`: the
one-dimensional log-normal diffusion stochastic variational problem on $D = (-1, 1) \subset
\mathbb{R}$, its truncated Fourier Gaussian random field $V(x, Z)$, mean and covariance kernel,
exact closed-form solution $u(x, Z)$, constant-flux property, and deterministic and stochastic
variational optimality.

## Source correspondence

From `arXiv:2206.00867v3` (`stochastic_deep_Ritz_final.tex`):
- `\label{sec:1d_problem}`, `\label{eqn:1d-Lagrangian}` (lines 679–702): 1D quadratic Lagrangian on
  $D = (-1, 1)$, log-normal Fourier diffusivity $\kappa = \mathrm{e}^{\beta V}$ ($\beta = 0.1$,
  $n = 5$), mean/covariance of $V(x, Z)$, and exact solution $u(x, Z)$.
- `\label{fig:1d_field}`, `\label{fig:1d_field_joint_pdf}` (lines 725–748): marginal and joint
  distributions at $x \in \{-0.5, 0, 0.5\}$.

## Source notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace Papers.arxiv_2206_00867

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1D Diffusion Lagrangian, Fourier Gaussian Field, and Log-Normal Diffusivity -/

section FieldAndDiffusivity

/-- One-dimensional quadratic diffusion Lagrangian (`\eqref{eqn:1d-Lagrangian}`):
$I(x, u, u'; \kappa) = \frac{1}{2} \kappa (u')^2$. -/
noncomputable def oneDimDiffusionLagrangian (_x _u du κ : ℝ) : ℝ := (1 / 2 : ℝ) * κ * du ^ 2

lemma oneDimDiffusionLagrangian_def (x u du κ : ℝ) :
    oneDimDiffusionLagrangian x u du κ = (1 / 2 : ℝ) * κ * du ^ 2 := rfl

/-- Truncated Fourier random field $V(x, Z) = \frac{1}{\sqrt{n}} \sum_{k=1}^n (A_k \cos(\pi k x)
+ B_k \sin(\pi k x))$ parameterized by $Z = (A_1, \dots, A_n, B_1, \dots, B_n) \in
\mathbb{R}^{2n}$. -/
noncomputable def fourierGaussianField (n : ℕ) (x : ℝ) (z : Euc[2 * n]) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k : Fin n,
    (z ((Fin.castAdd n k).cast (two_mul n).symm) * Real.cos (Real.pi * (k.1 + 1 : ℝ) * x) +
      z ((Fin.natAdd n k).cast (two_mul n).symm) * Real.sin (Real.pi * (k.1 + 1 : ℝ) * x))

lemma fourierGaussianField_def (n : ℕ) (x : ℝ) (z : Euc[2 * n]) :
    fourierGaussianField n x z = (Real.sqrt n)⁻¹ * ∑ k : Fin n,
      (z ((Fin.castAdd n k).cast (two_mul n).symm) * Real.cos (Real.pi * (k.1 + 1 : ℝ) * x) +
        z ((Fin.natAdd n k).cast (two_mul n).symm) * Real.sin (Real.pi * (k.1 + 1 : ℝ) * x)) := rfl

/-- Smoothness ($C^\infty$) of $x \mapsto V(x, z)$ for any fixed realization $z \in
\mathbb{R}^{2n}$. -/
theorem contDiff_fourierGaussianField (n : ℕ) (z : Euc[2 * n]) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fourierGaussianField n x z) := by
  unfold fourierGaussianField
  refine contDiff_const.mul (ContDiff.sum fun k _ ↦ ?_)
  have harg : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ Real.pi * (k.1 + 1 : ℝ) * x) :=
    contDiff_const.mul contDiff_id
  exact (contDiff_const.mul (Real.contDiff_cos.comp harg)).add
    (contDiff_const.mul (Real.contDiff_sin.comp harg))

private lemma continuous_sum_univ {α ι : Type*} [TopologicalSpace α] [Fintype ι]
    {f : ι → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih => simp only [Finset.sum_insert hi]; exact (hf i).add ih

/-- Joint continuity of $(x, z) \mapsto V(x, z)$ on $\mathbb{R} \times \mathbb{R}^{2n}$. -/
theorem continuous_fourierGaussianField_prod (n : ℕ) :
    Continuous (fun p : ℝ × Euc[2 * n] ↦ fourierGaussianField n p.1 p.2) := by
  unfold fourierGaussianField
  refine continuous_const.mul (continuous_sum_univ fun k ↦ ?_)
  have hcoord (i : Fin (2 * n)) : Continuous (fun p : ℝ × Euc[2 * n] ↦ p.2 i) :=
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_snd
  have harg : Continuous (fun p : ℝ × Euc[2 * n] ↦ Real.pi * (k.1 + 1 : ℝ) * p.1) :=
    continuous_const.mul continuous_fst
  exact ((hcoord _).mul (Real.continuous_cos.comp harg)).add
    ((hcoord _).mul (Real.continuous_sin.comp harg))

/-- Spatial-uniform envelope $M_n(z) = \frac{1}{\sqrt{n}} \sum_{k=1}^n (|A_k| + |B_k|)$ bounding
$|V(x, z)|$ for all $x \in \mathbb{R}$. -/
noncomputable def fourierFieldBound (n : ℕ) (z : Euc[2 * n]) : ℝ :=
  (Real.sqrt n)⁻¹ * ∑ k : Fin n,
    (|z ((Fin.castAdd n k).cast (two_mul n).symm)| +
      |z ((Fin.natAdd n k).cast (two_mul n).symm)|)

lemma fourierFieldBound_def (n : ℕ) (z : Euc[2 * n]) :
    fourierFieldBound n z = (Real.sqrt n)⁻¹ * ∑ k : Fin n,
      (|z ((Fin.castAdd n k).cast (two_mul n).symm)| +
        |z ((Fin.natAdd n k).cast (two_mul n).symm)|) := rfl

/-- Pointwise spatial bound $|V(x, z)| \le M_n(z)$ for all $x \in \mathbb{R}$. -/
theorem abs_fourierGaussianField_le (n : ℕ) (x : ℝ) (z : Euc[2 * n]) :
    |fourierGaussianField n x z| ≤ fourierFieldBound n z := by
  rw [fourierGaussianField_def, fourierFieldBound_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun k _ ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_)))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Log-normal diffusivity field $\kappa(x, Z) = \mathrm{e}^{\beta V(x, Z)}$ on
$\mathbb{R} \times \mathbb{R}^{2n}$. -/
noncomputable def logNormalDiffusivity1D (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) : ℝ :=
  Real.exp (β * fourierGaussianField n x z)

lemma logNormalDiffusivity1D_def (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    logNormalDiffusivity1D n β x z = Real.exp (β * fourierGaussianField n x z) := rfl

/-- Strict positivity $\kappa(x, z) > 0$ everywhere. -/
theorem logNormalDiffusivity1D_pos (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    0 < logNormalDiffusivity1D n β x z := Real.exp_pos _

/-- Smoothness ($C^\infty$) of $x \mapsto \kappa(x, z)$. -/
theorem contDiff_logNormalDiffusivity1D (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ logNormalDiffusivity1D n β x z) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fourierGaussianField n z))

/-- Joint continuity of $(x, z) \mapsto \kappa(x, z)$ on $\mathbb{R} \times \mathbb{R}^{2n}$. -/
theorem continuous_logNormalDiffusivity1D_prod (n : ℕ) (β : ℝ) :
    Continuous (fun p : ℝ × Euc[2 * n] ↦ logNormalDiffusivity1D n β p.1 p.2) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_fourierGaussianField_prod n))

/-- Explicit spatial-uniform ellipticity bounds $\mathrm{e}^{-|\beta| M_n(z)} \le \kappa(x, z) \le
\mathrm{e}^{|\beta| M_n(z)}$ for all $x \in \mathbb{R}$. -/
theorem logNormalDiffusivity1D_uniform_bounds (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    0 < Real.exp (-|β| * fourierFieldBound n z) ∧
      Real.exp (-|β| * fourierFieldBound n z) ≤ logNormalDiffusivity1D n β x z ∧
      logNormalDiffusivity1D n β x z ≤ Real.exp (|β| * fourierFieldBound n z) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp ((abs_mul β _).trans_le
    (mul_le_mul_of_nonneg_left (abs_fourierGaussianField_le n x z) (abs_nonneg β)))
  rw [logNormalDiffusivity1D_def]
  exact ⟨Real.exp_pos _, Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr hhi⟩

/-- Existence of positive lower and upper ellipticity constants $0 < \kappa_{\min} \le
\kappa(x, z) \le \kappa_{\max}$ on $[-1, 1]$ for any fixed $z \in \mathbb{R}^{2n}$. -/
theorem exists_pos_bounds_logNormalDiffusivity1D (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    ∃ κMin κMax : ℝ, 0 < κMin ∧ ∀ x ∈ Icc (-1 : ℝ) 1,
      κMin ≤ logNormalDiffusivity1D n β x z ∧ logNormalDiffusivity1D n β x z ≤ κMax :=
  ⟨Real.exp (-|β| * fourierFieldBound n z), Real.exp (|β| * fourierFieldBound n z),
    (logNormalDiffusivity1D_uniform_bounds n β 0 z).1,
    fun x _ ↦ (logNormalDiffusivity1D_uniform_bounds n β x z).2⟩

end FieldAndDiffusivity

/-! ### Zero Mean and Covariance Kernel of the Fourier Gaussian Random Field -/

section MomentsAndCovariance

/-- **Zero Mean of the Fourier Gaussian Field (Section 4.1, line 694)**: if all $2n$ coordinates of
$Z : \Omega \to \mathbb{R}^{2n}$ are integrable with mean zero, then $\mathbb{E}[V(x, Z)] = 0$
for every $x \in \mathbb{R}$. -/
theorem integral_fourierGaussianField_eq_zero {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Euc[2 * n]}
    (hInt : ∀ i : Fin (2 * n), Integrable (fun ω ↦ Z ω i) P)
    (hMean : ∀ i : Fin (2 * n), ∫ ω, Z ω i ∂P = 0) (x : ℝ) :
    ∫ ω, fourierGaussianField n x (Z ω) ∂P = 0 := by
  let term (k : Fin n) (ω : Ω) : ℝ :=
    Z ω ((Fin.castAdd n k).cast (two_mul n).symm) * Real.cos (Real.pi * (k.1 + 1 : ℝ) * x) +
      Z ω ((Fin.natAdd n k).cast (two_mul n).symm) * Real.sin (Real.pi * (k.1 + 1 : ℝ) * x)
  have hterm_int (k : Fin n) : Integrable (term k) P :=
    ((hInt _).mul_const _).add ((hInt _).mul_const _)
  have hterm_zero (k : Fin n) : ∫ ω, term k ω ∂P = 0 := by
    simp only [term]; rw [integral_add ((hInt _).mul_const _) ((hInt _).mul_const _),
      integral_mul_const, integral_mul_const, hMean, hMean]; ring
  simp_rw [fourierGaussianField_def]; rw [MeasureTheory.integral_const_mul]
  suffices Integrable (fun ω ↦ ∑ k : Fin n, term k ω) P ∧
      ∫ ω, ∑ k : Fin n, term k ω ∂P = 0 by rw [this.2, mul_zero]
  classical
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact ⟨(hterm_int k).add ih.1,
      by rw [integral_add (hterm_int k) ih.1, hterm_zero k, ih.2, add_zero]⟩

/-- **Covariance Kernel of the Fourier Gaussian Field (Section 4.1, lines 694–696)**: for $n \ge 0$
and a random vector $Z : \Omega \to \mathbb{R}^{2n}$ whose coordinates have mean $0$, variance $1$,
and pairwise zero covariance (`HasUncorrelatedCoords Z P`),
$$\mathrm{cov}(V(x_1, Z), V(x_2, Z)) = \frac{1}{n} \sum_{k=1}^n \cos(\pi k (x_2 - x_1)).$$ -/
theorem covariance_fourierGaussianField_eq {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Euc[2 * n]}
    (hMem : ∀ i : Fin (2 * n), MemLp (fun ω ↦ Z ω i) 2 P)
    (hMean : ∀ i : Fin (2 * n), ∫ ω, Z ω i ∂P = 0)
    (hVar : ∀ i : Fin (2 * n), ∫ ω, (Z ω i) ^ 2 ∂P = 1)
    (hUncorr : HasUncorrelatedCoords Z P) (x₁ x₂ : ℝ) :
    cov[fun ω ↦ fourierGaussianField n x₁ (Z ω),
      fun ω ↦ fourierGaussianField n x₂ (Z ω); P] =
      (n : ℝ)⁻¹ * ∑ k : Fin n, Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁)) := by
  let idxA (k : Fin n) : Fin (2 * n) := (Fin.castAdd n k).cast (two_mul n).symm
  let idxB (k : Fin n) : Fin (2 * n) := (Fin.natAdd n k).cast (two_mul n).symm
  let cA (x : ℝ) (k : Fin n) : ℝ := (Real.sqrt n)⁻¹ * Real.cos (Real.pi * (k.1 + 1 : ℝ) * x)
  let cB (x : ℝ) (k : Fin n) : ℝ := (Real.sqrt n)⁻¹ * Real.sin (Real.pi * (k.1 + 1 : ℝ) * x)
  let term (x : ℝ) (k : Fin n) (ω : Ω) : ℝ := cA x k * Z ω (idxA k) + cB x k * Z ω (idxB k)
  have hterm_eq (x : ℝ) :
      (fun ω ↦ fourierGaussianField n x (Z ω)) = fun ω ↦ ∑ k : Fin n, term x k ω := by
    ext ω; simp only [fourierGaussianField_def, term, idxA, idxB, cA, cB, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm_mem (x : ℝ) (k : Fin n) : MemLp (term x k) 2 P :=
    ((hMem _).const_mul _).add ((hMem _).const_mul _)
  have hcov_self (i : Fin (2 * n)) : cov[fun ω ↦ Z ω i, fun ω ↦ Z ω i; P] = 1 := by
    simp only [covariance, hMean i, sub_zero, ← sq, hVar i]
  have hAB_ne (k j : Fin n) : idxA k ≠ idxB j := by
    intro h; have hval := congrArg Fin.val h
    simp only [idxA, idxB, Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd] at hval; omega
  have hexpand (k j : Fin n) : cov[term x₁ k, term x₂ j; P] =
      cA x₁ k * cA x₂ j * cov[fun ω ↦ Z ω (idxA k), fun ω ↦ Z ω (idxA j); P] +
      cA x₁ k * cB x₂ j * cov[fun ω ↦ Z ω (idxA k), fun ω ↦ Z ω (idxB j); P] +
      cB x₁ k * cA x₂ j * cov[fun ω ↦ Z ω (idxB k), fun ω ↦ Z ω (idxA j); P] +
      cB x₁ k * cB x₂ j * cov[fun ω ↦ Z ω (idxB k), fun ω ↦ Z ω (idxB j); P] := by
    change cov[(fun ω ↦ cA x₁ k * Z ω (idxA k)) + (fun ω ↦ cB x₁ k * Z ω (idxB k)),
      (fun ω ↦ cA x₂ j * Z ω (idxA j)) + (fun ω ↦ cB x₂ j * Z ω (idxB j)); P] = _
    rw [covariance_add_left ((hMem _).const_mul _) ((hMem _).const_mul _)
          (((hMem _).const_mul _).add ((hMem _).const_mul _)),
        covariance_add_right ((hMem _).const_mul _) ((hMem _).const_mul _) ((hMem _).const_mul _),
        covariance_add_right ((hMem _).const_mul _) ((hMem _).const_mul _) ((hMem _).const_mul _)]
    simp only [covariance_const_mul_left, covariance_const_mul_right]; ring
  rw [hterm_eq x₁, hterm_eq x₂, covariance_fun_sum_fun_sum (hterm_mem x₁) (hterm_mem x₂)]
  have hinner (k : Fin n) : ∑ j : Fin n, cov[term x₁ k, term x₂ j; P] =
      (n : ℝ)⁻¹ * Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁)) := by
    rw [Finset.sum_eq_single k]
    · rw [hexpand k k, hcov_self, hcov_self, hUncorr _ _ (hAB_ne k k),
        hUncorr _ _ (hAB_ne k k).symm]
      simp only [cA, cB, mul_one, mul_zero, add_zero]
      have hsq : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      have hcos : Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁)) =
          Real.cos (Real.pi * (k.1 + 1 : ℝ) * x₂) * Real.cos (Real.pi * (k.1 + 1 : ℝ) * x₁) +
            Real.sin (Real.pi * (k.1 + 1 : ℝ) * x₂) * Real.sin (Real.pi * (k.1 + 1 : ℝ) * x₁) := by
        rw [show Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁) =
          Real.pi * (k.1 + 1 : ℝ) * x₂ - Real.pi * (k.1 + 1 : ℝ) * x₁ by ring, Real.cos_sub]
      calc _ = ((Real.sqrt n)⁻¹) ^ 2 *
              (Real.cos (Real.pi * (k.1 + 1 : ℝ) * x₂) * Real.cos (Real.pi * (k.1 + 1 : ℝ) * x₁) +
                Real.sin (Real.pi * (k.1 + 1 : ℝ) * x₂) *
                  Real.sin (Real.pi * (k.1 + 1 : ℝ) * x₁)) := by ring
        _ = (n : ℝ)⁻¹ * Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁)) := by rw [hsq, hcos]
    · intro j _ hjk
      have hne1 : idxA k ≠ idxA j := by
        intro h; apply hjk; ext; have hval := congrArg Fin.val h
        simp only [idxA, Fin.val_cast, Fin.val_castAdd] at hval; omega
      have hne2 : idxB k ≠ idxB j := by
        intro h; apply hjk; ext; have hval := congrArg Fin.val h
        simp only [idxB, Fin.val_cast, Fin.val_natAdd] at hval; omega
      rw [hexpand k j, hUncorr _ _ hne1, hUncorr _ _ (hAB_ne k j),
        hUncorr _ _ (hAB_ne j k).symm, hUncorr _ _ hne2]; ring
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner, ← Finset.mul_sum]

private lemma moments_of_hasLaw_stdGaussian1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P) :
    MemLp Y 2 P ∧ (∫ ω, Y ω ∂P = 0) ∧ (∫ ω, (Y ω) ^ 2 ∂P = 1) := by
  have hMean : ∫ ω, Y ω ∂P = 0 := by rw [hY.integral_eq, integral_id_gaussianReal]
  have hVar : ∫ ω, (Y ω) ^ 2 ∂P = 1 := by
    have hv := hY.variance_eq
    rw [variance_id_gaussianReal, variance_eq_integral hY.aemeasurable] at hv
    simpa [hMean] using hv
  exact ⟨hY.memLp (memLp_id_gaussianReal' 2 (by simp)), hMean, hVar⟩

/-- **Mean and Covariance under i.i.d. Standard Normal Coordinates**: when $Z = (A_1, \dots, A_n,
B_1, \dots, B_n)$ has mutually independent $\mathcal{N}(0, 1)$ coordinates, $V(x, Z)$ has zero
mean and covariance kernel $\frac{1}{n} \sum_{k=1}^n \cos(\pi k (x_2 - x_1))$. -/
theorem fourierGaussianField_moments_of_iIndepFun {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Euc[2 * n]}
    (hIndep : iIndepFun (fun i ω ↦ Z ω i) P)
    (hCoord : ∀ i : Fin (2 * n), HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P) :
    (∀ x : ℝ, ∫ ω, fourierGaussianField n x (Z ω) ∂P = 0) ∧
      ∀ x₁ x₂ : ℝ, cov[fun ω ↦ fourierGaussianField n x₁ (Z ω),
          fun ω ↦ fourierGaussianField n x₂ (Z ω); P] =
          (n : ℝ)⁻¹ * ∑ k : Fin n, Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁)) := by
  have hMom (i : Fin (2 * n)) := moments_of_hasLaw_stdGaussian1D (hCoord i)
  exact ⟨fun x ↦ integral_fourierGaussianField_eq_zero
    (fun i ↦ (hMom i).1.integrable one_le_two) (fun i ↦ (hMom i).2.1) x,
    covariance_fourierGaussianField_eq (fun i ↦ (hMom i).1) (fun i ↦ (hMom i).2.1)
      (fun i ↦ (hMom i).2.2) (hasUncorrelatedCoords_of_iIndepFun hIndep fun i ↦ (hMom i).1)⟩

/-- **10-Dimensional Benchmark Specialization ($n = 5$, line 702)**: for $n = 5$ ($2n = 10$
i.i.d. $\mathcal{N}(0, 1)$ modes), $\mathbb{E}[V(x, Z)] = 0$ and
$\mathrm{cov}(V(x_1, Z), V(x_2, Z)) = \frac{1}{5} \sum_{k=1}^5 \cos(\pi k (x_2 - x_1))$. -/
theorem fourierGaussianField_dim_ten_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Euc[2 * 5]}
    (hIndep : iIndepFun (fun i ω ↦ Z ω i) P)
    (hCoord : ∀ i : Fin (2 * 5), HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P) :
    (∀ x : ℝ, ∫ ω, fourierGaussianField 5 x (Z ω) ∂P = 0) ∧
      ∀ x₁ x₂ : ℝ, cov[fun ω ↦ fourierGaussianField 5 x₁ (Z ω),
          fun ω ↦ fourierGaussianField 5 x₂ (Z ω); P] =
          (5 : ℝ)⁻¹ * ∑ k : Fin 5, Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁)) := by
  simpa using fourierGaussianField_moments_of_iIndepFun (n := 5) hIndep hCoord

end MomentsAndCovariance

/-! ### Exact Solution, Boundary Conditions, Flux Constancy, and Strong ODE -/

section ExactSolution

private lemma continuous_inv_logNormalDiffusivity1D (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    Continuous (fun ξ ↦ (logNormalDiffusivity1D n β ξ z)⁻¹) :=
  ((contDiff_logNormalDiffusivity1D n β z).continuous).inv₀
    fun ξ ↦ (logNormalDiffusivity1D_pos n β ξ z).ne'

/-- Harmonic-mean normalization integral $\int_{-1}^1 \frac{1}{\kappa(\xi, z)}\, d\xi$. -/
noncomputable def invDiffusivityIntegral1D (n : ℕ) (β : ℝ) (z : Euc[2 * n]) : ℝ :=
  ∫ ξ in (-1 : ℝ)..1, (logNormalDiffusivity1D n β ξ z)⁻¹

lemma invDiffusivityIntegral1D_def (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    invDiffusivityIntegral1D n β z =
      ∫ ξ in (-1 : ℝ)..1, (logNormalDiffusivity1D n β ξ z)⁻¹ := rfl

/-- Strict positivity $\int_{-1}^1 \frac{1}{\kappa(\xi, z)}\, d\xi > 0$. -/
theorem invDiffusivityIntegral1D_pos (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    0 < invDiffusivityIntegral1D n β z :=
  intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
    (continuous_inv_logNormalDiffusivity1D n β z).continuousOn
    (fun ξ _ ↦ inv_nonneg.mpr (logNormalDiffusivity1D_pos n β ξ z).le)
    ⟨0, by norm_num, inv_pos.mpr (logNormalDiffusivity1D_pos n β 0 z)⟩

/-- Exact analytical solution to the 1D log-normal diffusion problem on $D = (-1, 1)$
(Section 4.1, line 700):
$u(x, z) = \left(\int_{-1}^1 \frac{1}{\kappa(\xi, z)}\, d\xi\right)^{-1}
\int_{-1}^x \frac{1}{\kappa(\xi, z)}\, d\xi$. -/
noncomputable def exactLogNormalSol1D (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) : ℝ :=
  (invDiffusivityIntegral1D n β z)⁻¹ * ∫ ξ in (-1 : ℝ)..x, (logNormalDiffusivity1D n β ξ z)⁻¹

lemma exactLogNormalSol1D_def (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    exactLogNormalSol1D n β x z = (invDiffusivityIntegral1D n β z)⁻¹ *
      ∫ ξ in (-1 : ℝ)..x, (logNormalDiffusivity1D n β ξ z)⁻¹ := rfl

/-- Left Dirichlet boundary condition $u(-1, z) = 0$. -/
@[simp, grind =] theorem exactLogNormalSol1D_neg_one (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    exactLogNormalSol1D n β (-1) z = 0 := by simp [exactLogNormalSol1D_def]

/-- Right Dirichlet boundary condition $u(1, z) = 1$. -/
@[simp, grind =] theorem exactLogNormalSol1D_one (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    exactLogNormalSol1D n β 1 z = 1 := by
  rw [exactLogNormalSol1D_def, ← invDiffusivityIntegral1D_def,
    inv_mul_cancel₀ (invDiffusivityIntegral1D_pos n β z).ne']

/-- Exact spatial derivative $u'(x, z) = \left(\int_{-1}^1 \kappa(\xi, z)^{-1}\, d\xi\right)^{-1}
\kappa(x, z)^{-1}$ via FTC-1. -/
theorem hasDerivAt_exactLogNormalSol1D (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    HasDerivAt (fun y ↦ exactLogNormalSol1D n β y z)
      ((invDiffusivityIntegral1D n β z)⁻¹ * (logNormalDiffusivity1D n β x z)⁻¹) x :=
  (((continuous_inv_logNormalDiffusivity1D n β z).integral_hasStrictDerivAt (-1)
    x).hasDerivAt).const_mul _

/-- Formula for `deriv (fun y ↦ exactLogNormalSol1D n β y z) x`. -/
theorem deriv_exactLogNormalSol1D (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    deriv (fun y ↦ exactLogNormalSol1D n β y z) x =
      (invDiffusivityIntegral1D n β z)⁻¹ * (logNormalDiffusivity1D n β x z)⁻¹ :=
  (hasDerivAt_exactLogNormalSol1D n β x z).deriv

/-- Smoothness ($C^\infty$) of $x \mapsto u(x, z)$. -/
theorem contDiff_exactLogNormalSol1D (n : ℕ) (β : ℝ) (z : Euc[2 * n]) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ exactLogNormalSol1D n β y z) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_exactLogNormalSol1D n β x z).differentiableAt, ?_⟩
  rw [show deriv (fun y ↦ exactLogNormalSol1D n β y z) =
    fun x ↦ (invDiffusivityIntegral1D n β z)⁻¹ * (logNormalDiffusivity1D n β x z)⁻¹ from
    funext fun x ↦ deriv_exactLogNormalSol1D n β x z]
  exact contDiff_const.mul ((contDiff_logNormalDiffusivity1D n β z).inv
    fun x ↦ (logNormalDiffusivity1D_pos n β x z).ne')

/-- **Constant-Flux Identity**: $\kappa(x, z) u'(x, z) = \left(\int_{-1}^1 \kappa(\xi, z)^{-1}\,
d\xi\right)^{-1}$ is independent of $x \in \mathbb{R}$. -/
theorem logNormal_flux_const (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    logNormalDiffusivity1D n β x z * deriv (fun y ↦ exactLogNormalSol1D n β y z) x =
      (invDiffusivityIntegral1D n β z)⁻¹ := by
  rw [deriv_exactLogNormalSol1D, mul_left_comm,
    mul_inv_cancel₀ (logNormalDiffusivity1D_pos n β x z).ne', mul_one]

/-- **Strong-Form 1D Elliptic ODE**: $\frac{d}{dx}(\kappa(x, z) u'(x, z)) = 0$ everywhere. -/
theorem logNormal_strong_ode (n : ℕ) (β x : ℝ) (z : Euc[2 * n]) :
    deriv (fun y ↦ logNormalDiffusivity1D n β y z *
      deriv (fun t ↦ exactLogNormalSol1D n β t z) y) x = 0 := by
  rw [show (fun y ↦ logNormalDiffusivity1D n β y z *
    deriv (fun t ↦ exactLogNormalSol1D n β t z) y) =
    fun _ ↦ (invDiffusivityIntegral1D n β z)⁻¹ from funext fun y ↦ logNormal_flux_const n β y z,
    deriv_const]

end ExactSolution

/-! ### Deterministic and Stochastic Variational Optimality -/

section VariationalOptimality

/-- Realization-wise 1D Dirichlet energy $E_z(u) = \int_{-1}^1 \frac{1}{2} \kappa(x, z)
(u'(x))^2 \, dx$. -/
noncomputable def oneDimDirichletEnergy (n : ℕ) (β : ℝ) (z : Euc[2 * n]) (u : ℝ → ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1,
    oneDimDiffusionLagrangian x (u x) (deriv u x) (logNormalDiffusivity1D n β x z)

lemma oneDimDirichletEnergy_def (n : ℕ) (β : ℝ) (z : Euc[2 * n]) (u : ℝ → ℝ) :
    oneDimDirichletEnergy n β z u = ∫ x in (-1 : ℝ)..1,
      oneDimDiffusionLagrangian x (u x) (deriv u x) (logNormalDiffusivity1D n β x z) := rfl

private lemma intervalIntegrable_oneDimEnergy (n : ℕ) (β : ℝ) (z : Euc[2 * n]) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 1 u) : IntervalIntegrable (fun x ↦ oneDimDiffusionLagrangian x (u x)
      (deriv u x) (logNormalDiffusivity1D n β x z)) volume (-1) 1 :=
  ((continuous_const.mul (contDiff_logNormalDiffusivity1D n β z).continuous).mul
    ((hu.continuous_deriv le_rfl).pow 2)).intervalIntegrable _ _

/-- **Quadratic Energy-Excess Identity** on $D = (-1, 1)$: for any $v \in C^1(\mathbb{R})$
satisfying $v(-1) = 0$ and $v(1) = 1$, letting $w = v - u(\cdot, z)$,
$E_z(v) - E_z(u(\cdot, z)) = \int_{-1}^1 \frac{1}{2} \kappa(x, z) (w'(x))^2 \, dx$. -/
theorem exactLogNormalSol1D_energy_sub_eq (n : ℕ) (β : ℝ) (z : Euc[2 * n])
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv_neg : v (-1) = 0) (hv_pos : v 1 = 1) :
    oneDimDirichletEnergy n β z v -
        oneDimDirichletEnergy n β z (fun y ↦ exactLogNormalSol1D n β y z) =
      ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * logNormalDiffusivity1D n β x z *
        (deriv (fun y ↦ v y - exactLogNormalSol1D n β y z) x) ^ 2 := by
  let u₀ : ℝ → ℝ := fun y ↦ exactLogNormalSol1D n β y z
  let κ₀ : ℝ → ℝ := fun y ↦ logNormalDiffusivity1D n β y z
  let w : ℝ → ℝ := fun y ↦ v y - u₀ y
  have hu₀ : ContDiff ℝ 1 u₀ := (contDiff_exactLogNormalSol1D n β z).of_le (by simp)
  have hκ₀ : Continuous κ₀ := (contDiff_logNormalDiffusivity1D n β z).continuous
  have hw : ContDiff ℝ 1 w := hv.sub hu₀
  have hdw : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hderiv_v (x : ℝ) : deriv v x = deriv u₀ x + deriv w x := by
    rw [show v = fun y ↦ u₀ y + w y from funext fun y ↦ by simp [w]]
    exact deriv_add (hu₀.differentiable one_ne_zero x) (hw.differentiable one_ne_zero x)
  have hpt (x : ℝ) : oneDimDiffusionLagrangian x (v x) (deriv v x) (κ₀ x) -
      oneDimDiffusionLagrangian x (u₀ x) (deriv u₀ x) (κ₀ x) =
      (invDiffusivityIntegral1D n β z)⁻¹ * deriv w x + (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2 := by
    simp only [oneDimDiffusionLagrangian_def, hderiv_v x]
    calc _ = (κ₀ x * deriv u₀ x) * deriv w x + (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2 := by ring
      _ = (invDiffusivityIntegral1D n β z)⁻¹ * deriv w x +
            (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2 := by rw [logNormal_flux_const n β x z]
  have hftc : (∫ x in (-1 : ℝ)..1, deriv w x) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hw.differentiable one_ne_zero x)
      (hdw.intervalIntegrable _ _)]; simp [w, u₀, hv_neg, hv_pos]
  rw [oneDimDirichletEnergy_def, oneDimDirichletEnergy_def,
    ← intervalIntegral.integral_sub (intervalIntegrable_oneDimEnergy n β z hv)
      (intervalIntegrable_oneDimEnergy n β z hu₀)]
  change (∫ x in (-1 : ℝ)..1, (oneDimDiffusionLagrangian x (v x) (deriv v x) (κ₀ x) -
      oneDimDiffusionLagrangian x (u₀ x) (deriv u₀ x) (κ₀ x))) = _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add
      (f := fun x ↦ (invDiffusivityIntegral1D n β z)⁻¹ * deriv w x)
      (g := fun x ↦ (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2)
      ((continuous_const.mul hdw).intervalIntegrable _ _)
      (((continuous_const.mul hκ₀).mul (hdw.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hftc, mul_zero, zero_add]

/-- **Deterministic Variational Optimality and Uniqueness on $D = (-1, 1)$**: for every realization
$z \in \mathbb{R}^{2n}$ and every $v \in C^1(\mathbb{R})$ with $v(-1) = 0$ and $v(1) = 1$,
$E_z(u(\cdot, z)) \le E_z(v)$, with equality iff $v(x) = u(x, z)$ for all $x \in [-1, 1]$. -/
theorem exactLogNormalSol1D_unique_min_C1 (n : ℕ) (β : ℝ) (z : Euc[2 * n])
    {v : ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hv_neg : v (-1) = 0) (hv_pos : v 1 = 1) :
    oneDimDirichletEnergy n β z (fun y ↦ exactLogNormalSol1D n β y z) ≤
        oneDimDirichletEnergy n β z v ∧
      (oneDimDirichletEnergy n β z v =
        oneDimDirichletEnergy n β z (fun y ↦ exactLogNormalSol1D n β y z) ↔
        ∀ x ∈ Icc (-1 : ℝ) 1, v x = exactLogNormalSol1D n β x z) := by
  let u₀ : ℝ → ℝ := fun y ↦ exactLogNormalSol1D n β y z
  let κ₀ : ℝ → ℝ := fun y ↦ logNormalDiffusivity1D n β y z
  let w : ℝ → ℝ := fun y ↦ v y - u₀ y
  have hκ₀ : Continuous κ₀ := (contDiff_logNormalDiffusivity1D n β z).continuous
  have hw : ContDiff ℝ 1 w := hv.sub ((contDiff_exactLogNormalSol1D n β z).of_le (by simp))
  have hdw : Continuous (deriv w) := hw.continuous_deriv le_rfl
  have hexcess := exactLogNormalSol1D_energy_sub_eq n β z hv hv_neg hv_pos
  have hquad_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num : (-1 : ℝ) ≤ 1)
      fun x _ ↦ by have := (logNormalDiffusivity1D_pos n β x z).le; positivity
  refine ⟨by linarith, ⟨fun heq ↦ ?_, fun hveq ↦ ?_⟩⟩
  · have hquad_zero : (∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2) = 0 := by linarith
    have hcont_q : Continuous (fun x ↦ (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2) :=
      (continuous_const.mul hκ₀).mul (hdw.pow 2)
    have hdw_zero : ∀ x ∈ Icc (-1 : ℝ) 1, deriv w x = 0 := by
      intro x hx
      have hpt0 : (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2 = 0 := by
        by_contra hne
        have hpos_x : 0 < (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2 := lt_of_le_of_ne
          (by have := (logNormalDiffusivity1D_pos n β x z).le; positivity) (Ne.symm hne)
        have hpos_int := intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1)
          hcont_q.continuousOn
          (fun t _ ↦ by have := (logNormalDiffusivity1D_pos n β t z).le; positivity) ⟨x, hx, hpos_x⟩
        linarith
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hpt0).resolve_left
        (mul_ne_zero (by norm_num) (logNormalDiffusivity1D_pos n β x z).ne'))
    intro x hx
    have hftc := intervalIntegral.integral_deriv_eq_sub
      (a := (-1 : ℝ)) (b := x) (fun t _ ↦ hw.differentiable one_ne_zero t)
      (hdw.intervalIntegrable _ _)
    have hint0 : (∫ t in (-1 : ℝ)..x, deriv w t) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))]
      · simp
      · intro t ht; rw [uIcc_of_le hx.1] at ht; exact hdw_zero t ⟨ht.1, ht.2.trans hx.2⟩
    rw [hint0] at hftc
    have hw0 : w (-1) = 0 := by simp [w, u₀, hv_neg]
    linarith [show v x - u₀ x = w x from rfl]
  · have hdw_ioo : ∀ x ∈ Ioo (-1 : ℝ) 1, deriv w x = 0 := by
      intro x hx
      have hx_nhds : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
        simp [w, u₀, hveq t ⟨ht.1.le, ht.2.le⟩]
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hx_nhds).deriv
    have hae : (fun x ↦ (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
        0 := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx; simp [hdw_ioo x hx]
    have hquad_zero : (∫ x in (-1 : ℝ)..1, (1 / 2 : ℝ) * κ₀ x * (deriv w x) ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_eq_zero_of_ae hae]
    linarith

/-- **Stochastic Variational Optimality (Integrable Energy Form)**: for any noise law $\mu_Z$
on $\mathbb{R}^{2n}$ and any admissible random field $v(x, z)$ matching $v(-1, z) = 0$ and
$v(1, z) = 1$ $\mu_Z$-almost surely with integrable expected energy, $u(x, z)$ minimizes the
expected 1D stochastic Dirichlet energy. -/
theorem exactLogNormalSol1D_stochastic_min_C1_of_integrable (n : ℕ) (β : ℝ)
    (μZ : Measure Euc[2 * n]) {v : ℝ → Euc[2 * n] → ℝ}
    (hadm : ∀ᵐ z ∂μZ, ContDiff ℝ 1 (fun y ↦ v y z) ∧ v (-1) z = 0 ∧ v 1 z = 1)
    (hInt0 : Integrable (fun z ↦ oneDimDirichletEnergy n β z (fun y ↦ exactLogNormalSol1D n β y z))
      μZ)
    (hIntv : Integrable (fun z ↦ oneDimDirichletEnergy n β z (fun y ↦ v y z)) μZ) :
    (∫ z, oneDimDirichletEnergy n β z (fun y ↦ exactLogNormalSol1D n β y z) ∂μZ) ≤
      (∫ z, oneDimDirichletEnergy n β z (fun y ↦ v y z) ∂μZ) := by
  refine integral_mono_ae hInt0 hIntv ?_
  filter_upwards [hadm] with z ⟨hv, hv_neg, hv_pos⟩
  exact (exactLogNormalSol1D_unique_min_C1 n β z hv hv_neg hv_pos).1

/-- **Stochastic Variational Optimality under Bounded Noise Support**: for any finite noise
measure $\mu_Z$ supported in $\overline{B(0, R)} \subset \mathbb{R}^{2n}$ and any jointly
$C^1$ field $v(x, z)$ satisfying $v(-1, z) = 0$ and $v(1, z) = 1$ $\mu_Z$-almost surely,
$u(x, z)$ minimizes the expected 1D Dirichlet energy. -/
theorem exactLogNormalSol1D_stochastic_min_C1 (n : ℕ) (β : ℝ) (μZ : Measure Euc[2 * n])
    [IsFiniteMeasure μZ] {R : ℝ} (hsupp : ∀ᵐ z ∂μZ, z ∈ Metric.closedBall (0 : Euc[2 * n]) R)
    {v : ℝ → Euc[2 * n] → ℝ} (hv : ContDiff ℝ 1 (fun p : ℝ × Euc[2 * n] ↦ v p.1 p.2))
    (hbdry : ∀ᵐ z ∂μZ, v (-1) z = 0 ∧ v 1 z = 1) :
    (∫ z, oneDimDirichletEnergy n β z (fun y ↦ exactLogNormalSol1D n β y z) ∂μZ) ≤
      (∫ z, oneDimDirichletEnergy n β z (fun y ↦ v y z) ∂μZ) := by
  have hc_κ := continuous_logNormalDiffusivity1D_prod n β
  have hc_invκ : Continuous (fun p : ℝ × Euc[2 * n] ↦ (logNormalDiffusivity1D n β p.1 p.2)⁻¹) :=
    hc_κ.inv₀ fun p ↦ (logNormalDiffusivity1D_pos n β p.1 p.2).ne'
  have hc_norm : Continuous (fun z : Euc[2 * n] ↦ invDiffusivityIntegral1D n β z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z ξ ↦ (logNormalDiffusivity1D n β ξ z)⁻¹) (hc_invκ.comp continuous_swap) (-1) 1
  have hc_du0 : Continuous (fun p : ℝ × Euc[2 * n] ↦
      deriv (fun y ↦ exactLogNormalSol1D n β y p.2) p.1) := by
    rw [show (fun p : ℝ × Euc[2 * n] ↦ deriv (fun y ↦ exactLogNormalSol1D n β y p.2) p.1) =
      fun p ↦ (invDiffusivityIntegral1D n β p.2)⁻¹ * (logNormalDiffusivity1D n β p.1 p.2)⁻¹ from
      funext fun p ↦ deriv_exactLogNormalSol1D n β p.1 p.2]
    exact ((hc_norm.comp continuous_snd).inv₀
      fun p ↦ (invDiffusivityIntegral1D_pos n β p.2).ne').mul hc_invκ
  have hc_dv : Continuous (fun p : ℝ × Euc[2 * n] ↦ deriv (fun y ↦ v y p.2) p.1) := by
    have hpart (p : ℝ × Euc[2 * n]) : deriv (fun y ↦ v y p.2) p.1 =
        fderiv ℝ (fun q : ℝ × Euc[2 * n] ↦ v q.1 q.2) p (1, 0) := by
      have hinl : HasDerivAt (fun y : ℝ ↦ (y, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact (((hv.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1 hinl).deriv
    simp_rw [hpart]; exact (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hInt_of_cont {F : ℝ × Euc[2 * n] → ℝ} (hF : Continuous F) :
      Integrable (fun z ↦ ∫ x in (-1 : ℝ)..1, F (x, z)) μZ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Euc[2 * n])
      R)).exists_bound_of_continuousOn hF.continuousOn
    refine Integrable.mono' (integrable_const (2 * |C|))
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun z x ↦ F (x, z)) (hF.comp continuous_swap) (-1) 1).aestronglyMeasurable ?_
    filter_upwards [hsupp] with z hz
    rw [Real.norm_eq_abs, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    refine abs_integral_le_integral_abs.trans ?_
    have hbound_ae : ∀ᵐ x ∂volume.restrict (Ioc (-1 : ℝ) 1), ‖F (x, z)‖ ≤ |C| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (hC (x, z) ⟨⟨hx.1.le, hx.2⟩, hz⟩).trans (le_abs_self C)
    refine (integral_mono_ae (hF.comp (continuous_id.prodMk continuous_const)).norm.integrableOn_Ioc
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hbound_ae).trans ?_
    simp [measureReal_def, Real.volume_Ioc]; ring_nf; exact le_rfl
  refine exactLogNormalSol1D_stochastic_min_C1_of_integrable n β μZ ?_
    (hInt_of_cont ((continuous_const.mul hc_κ).mul (hc_du0.pow 2)))
    (hInt_of_cont ((continuous_const.mul hc_κ).mul (hc_dv.pow 2)))
  filter_upwards [hbdry] with z ⟨hv_neg, hv_pos⟩
  exact ⟨hv.comp (contDiff_id.prodMk contDiff_const), hv_neg, hv_pos⟩

/-- **Complete Section 4.1 Benchmark Theorem ($n = 5$, $\beta = 0.1$, 10D i.i.d. Standard Normal
Noise)**: combines the zero mean and cosine covariance kernel of $V(x, Z)$ with exact Dirichlet
boundary values, constant flux, strong elliptic ODE, and unique variational optimality of
$u(x, Z)$. -/
theorem exactLogNormalSol1D_benchmark_dim_ten {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → Euc[2 * 5]}
    (hIndep : iIndepFun (fun i ω ↦ Z ω i) P)
    (hCoord : ∀ i : Fin (2 * 5), HasLaw (fun ω ↦ Z ω i) (gaussianReal 0 1) P) :
    (∀ x : ℝ, ∫ ω, fourierGaussianField 5 x (Z ω) ∂P = 0) ∧
    (∀ x₁ x₂ : ℝ, cov[fun ω ↦ fourierGaussianField 5 x₁ (Z ω),
        fun ω ↦ fourierGaussianField 5 x₂ (Z ω); P] =
        (5 : ℝ)⁻¹ * ∑ k : Fin 5, Real.cos (Real.pi * (k.1 + 1 : ℝ) * (x₂ - x₁))) ∧
    (∀ z : Euc[2 * 5], exactLogNormalSol1D 5 (1 / 10 : ℝ) (-1) z = 0 ∧
      exactLogNormalSol1D 5 (1 / 10 : ℝ) 1 z = 1 ∧
      (∀ x : ℝ, logNormalDiffusivity1D 5 (1 / 10 : ℝ) x z *
        deriv (fun y ↦ exactLogNormalSol1D 5 (1 / 10 : ℝ) y z) x =
        (invDiffusivityIntegral1D 5 (1 / 10 : ℝ) z)⁻¹) ∧
      ∀ {v : ℝ → ℝ}, ContDiff ℝ 1 v → v (-1) = 0 → v 1 = 1 →
        oneDimDirichletEnergy 5 (1 / 10 : ℝ) z (fun y ↦ exactLogNormalSol1D 5 (1 / 10 : ℝ) y z) ≤
          oneDimDirichletEnergy 5 (1 / 10 : ℝ) z v) := by
  obtain ⟨hMean, hCov⟩ := fourierGaussianField_dim_ten_moments hIndep hCoord
  refine ⟨hMean, hCov, fun z ↦ ⟨exactLogNormalSol1D_neg_one 5 (1 / 10 : ℝ) z,
    exactLogNormalSol1D_one 5 (1 / 10 : ℝ) z,
    fun x ↦ logNormal_flux_const 5 (1 / 10 : ℝ) x z,
    fun hv hv_neg hv_pos ↦
      (exactLogNormalSol1D_unique_min_C1 5 (1 / 10 : ℝ) z hv hv_neg hv_pos).1⟩⟩

end VariationalOptimality

end Papers.arxiv_2206_00867
