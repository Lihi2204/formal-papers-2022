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

public import Papers.arxiv_2202_11223.OrnsteinUhlenbeckLimit

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Ornstein–Uhlenbeck $\gamma^{-1/2}$ Perturbation Hierarchy and White-Noise Limit

This module formalizes the Gaussian Dirichlet form, kernel characterization of `ouHermiteOp`,
$\gamma^{-1/2}$ asymptotic hierarchy, $O(\gamma^{-1/2})$ effective residual, and recovery of
`whiteNoiseMomentOp` from Section 4 of Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin,
*"Correlation function of a random scalar field evolving with a rapidly fluctuating Gaussian
process"* (`arXiv:2202.11223v1`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2202_11223.integral_ouHermiteOp_mul_self_exp_neg_sq`,
  `Papers.arxiv_2202_11223.ouHermiteOp_eq_zero_iff_eq_eval_zero`,
  `Papers.arxiv_2202_11223.exists_contDiff_ouHermiteOp_eq_zero_nonconst`: Gaussian Dirichlet-form
  identity, kernel characterization for $C^2$ functions with polynomial derivative growth, and
  sharpness counterexample $f(z) = \int_0^z e^{u^2}\,\mathrm{d}u$.
- `Papers.arxiv_2202_11223.ouHermiteOp_id`, `Papers.arxiv_2202_11223.ouHermiteOp_hermiteTwo`,
  `Papers.arxiv_2202_11223.ouFirstOrderTerm`, `Papers.arxiv_2202_11223.ouSecondOrderTerm`,
  `Papers.arxiv_2202_11223.ouAsymptoticAnsatz`,
  `Papers.arxiv_2202_11223.ouPerturbation_hierarchy_satisfied`: Hermite eigen-identities and
  verification of the three-level $\gamma^{-1/2}$ perturbation hierarchy.
- `Papers.arxiv_2202_11223.ouGaussianAvg_ouAsymptoticAnsatz`,
  `Papers.arxiv_2202_11223.ouProjectedFlux_ouAsymptoticAnsatz`,
  `Papers.arxiv_2202_11223.ouGaussianProjected_residual_isBigO`,
  `Papers.arxiv_2202_11223.solvesWhiteNoiseMoment_of_ouAsymptoticLimit`: $O(\gamma^{-1/2})$
  effective white-noise PDE residual and recovery of `whiteNoiseMomentOp` as $\gamma \to \infty$.

## Source correspondence

- Section 4 (, `MomentClosure.tex` lines 259–297, Equations (13)–(15)
   and Equation (17)):
  `integral_ouHermiteOp_mul_self_exp_neg_sq`, `ouHermiteOp_eq_zero_iff_eq_eval_zero`,
  `ouHermiteOp_id`, `ouHermiteOp_hermiteTwo`, `ouAsymptoticAnsatz`,
  `ouPerturbation_hierarchy_satisfied`, `ouGaussianProjected_residual_isBigO`,
  `solvesWhiteNoiseMoment_of_ouAsymptoticLimit`.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open TauCeti PaperLib.Analysis.PDE TauCeti.Probability
open scoped ContDiff NNReal Topology

private lemma polyGrowth_self_of_deriv {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    {C : ℝ} {k : ℕ} (hderiv : ∀ z : ℝ, |deriv f z| ≤ C * (1 + |z|) ^ k) :
    ∀ z : ℝ, |f z| ≤ (|f 0| + max C 0) * (1 + |z|) ^ (k + 1) := by
  intro z
  let s : Set ℝ := Icc (min 0 z) (max 0 z)
  have hw_abs : ∀ w ∈ s, |w| ≤ |z| := by
    intro w hw
    rcases le_total 0 z with hz | hz
    · have hw' : 0 ≤ w ∧ w ≤ z := by simpa [s, min_eq_left hz, max_eq_right hz] using hw
      rw [abs_of_nonneg hw'.1, abs_of_nonneg hz]; exact hw'.2
    · have hw' : z ≤ w ∧ w ≤ 0 := by simpa [s, min_eq_right hz, max_eq_left hz] using hw
      rw [abs_of_nonpos hw'.2, abs_of_nonpos hz]; linarith [hw'.1]
  have hsub : ‖f z - f 0‖ ≤ (max C 0 * (1 + |z|) ^ k) * ‖z - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := s) (fun w _ ↦ (hf w).hasDerivAt.hasDerivWithinAt)
      (fun w hw ↦ ?_) (convex_Icc _ _)
      ⟨min_le_left 0 z, le_max_left 0 z⟩ ⟨min_le_right 0 z, le_max_right 0 z⟩
    rw [Real.norm_eq_abs]
    calc |deriv f w| ≤ C * (1 + |w|) ^ k := hderiv w
      _ ≤ max C 0 * (1 + |w|) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
      _ ≤ max C 0 * (1 + |z|) ^ k :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith [hw_abs w hw]) k) (le_max_right C 0)
  simp only [Real.norm_eq_abs, sub_zero] at hsub
  have hz1 : |z| ≤ 1 + |z| := by linarith [abs_nonneg z]
  have hone : (1 : ℝ) ≤ (1 + |z|) ^ (k + 1) :=
    one_le_pow₀ (by linarith [abs_nonneg z])
  calc |f z| = |f 0 + (f z - f 0)| := by ring_nf
    _ ≤ |f 0| + |f z - f 0| := abs_add_le _ _
    _ ≤ |f 0| * (1 + |z|) ^ (k + 1) + (max C 0 * (1 + |z|) ^ k) * (1 + |z|) := by
        refine add_le_add (le_mul_of_one_le_right (abs_nonneg _) hone) ?_
        exact hsub.trans (mul_le_mul_of_nonneg_left hz1 (by positivity))
    _ = (|f 0| + max C 0) * (1 + |z|) ^ (k + 1) := by rw [pow_succ]; ring

private lemma hasDerivAt_self_mul_deriv_mul_exp_neg_sq {f : ℝ → ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f z) (hdf : DifferentiableAt ℝ (deriv f) z) :
    HasDerivAt (fun u ↦ f u * (deriv f u * Real.exp (-u ^ 2)))
      ((deriv f z) ^ 2 * Real.exp (-z ^ 2) -
        2 * (ouHermiteOp f z * f z * Real.exp (-z ^ 2))) z :=
  (hf.hasDerivAt.mul (hasDerivAt_deriv_mul_exp_neg_sq hdf)).congr_deriv (by ring)

/-- **Gaussian Dirichlet-Form Identity**: for any $C^2$ function $f$ whose derivative has polynomial
growth and for which $(L_z f)(z) f(z) e^{-z^2}$ is integrable,
$\int_{-\infty}^{+\infty} (L_z f)(z) f(z) e^{-z^2}\,\mathrm{d}z =
\frac{1}{2} \int_{-\infty}^{+\infty} (f'(z))^2 e^{-z^2}\,\mathrm{d}z$. -/
theorem integral_ouHermiteOp_mul_self_exp_neg_sq_of_integrable {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hderiv_bd : ∃ C : ℝ, ∃ k : ℕ, ∀ z : ℝ, |deriv f z| ≤ C * (1 + |z|) ^ k)
    (hint : Integrable (fun z : ℝ ↦ ouHermiteOp f z * f z * Real.exp (-z ^ 2))) :
    (∫ z : ℝ, ouHermiteOp f z * f z * Real.exp (-z ^ 2)) =
      (1 / 2) * ∫ z : ℝ, (deriv f z) ^ 2 * Real.exp (-z ^ 2) := by
  rcases hderiv_bd with ⟨C, k, hCk⟩
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_contDiff_two hf
  have hdf_diff : Differentiable ℝ (deriv f) := hdf.differentiable one_ne_zero
  have hf_bd := polyGrowth_self_of_deriv hf_diff hCk
  have hH_int : Integrable (fun z : ℝ ↦ f z * (deriv f z * Real.exp (-z ^ 2))) := by
    have heq : (fun z : ℝ ↦ f z * (deriv f z * Real.exp (-z ^ 2))) =
        fun z ↦ (f z * deriv f z) * Real.exp (-z ^ 2) := by ext z; ring
    rw [heq]
    refine integrable_mul_exp_neg_sq_of_polyGrowth
      (hf.continuous.mul hdf.continuous).aestronglyMeasurable
      ⟨(|f 0| + max C 0) * max C 0, k + 1 + k, fun z ↦ ?_⟩
    rw [abs_mul, pow_add]
    exact (mul_le_mul (hf_bd z)
      ((hCk z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hsq_int : Integrable (fun z : ℝ ↦ (deriv f z) ^ 2 * Real.exp (-z ^ 2)) := by
    refine integrable_mul_exp_neg_sq_of_polyGrowth
      (hdf.continuous.pow 2).aestronglyMeasurable ⟨(max C 0) ^ 2, k + k, fun z ↦ ?_⟩
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, pow_add]
    have h1 : |deriv f z| ≤ max C 0 * (1 + |z|) ^ k :=
      (hCk z).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    calc |deriv f z| ^ 2 = |deriv f z| * |deriv f z| := sq _
      _ ≤ (max C 0 * (1 + |z|) ^ k) * (max C 0 * (1 + |z|) ^ k) :=
          mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
      _ = (max C 0) ^ 2 * ((1 + |z|) ^ k * (1 + |z|) ^ k) := by ring
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun z ↦ hasDerivAt_self_mul_deriv_mul_exp_neg_sq (hf_diff z) (hdf_diff z))
    (hsq_int.sub (hint.const_mul 2)) hH_int
  rw [integral_sub hsq_int (hint.const_mul 2), integral_const_mul] at hzero
  linarith

/-- Gaussian Dirichlet-form identity for $C^2$ functions with polynomial derivative growth up to
second order. -/
theorem integral_ouHermiteOp_mul_self_exp_neg_sq {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hbd : ∃ C : ℝ, ∃ k : ℕ, ∀ z : ℝ,
      |deriv f z| ≤ C * (1 + |z|) ^ k ∧ |deriv (deriv f) z| ≤ C * (1 + |z|) ^ k) :
    (∫ z : ℝ, ouHermiteOp f z * f z * Real.exp (-z ^ 2)) =
      (1 / 2) * ∫ z : ℝ, (deriv f z) ^ 2 * Real.exp (-z ^ 2) := by
  rcases hbd with ⟨C, k, hCk⟩
  have hf_diff : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hdf : ContDiff ℝ 1 (deriv f) := contDiff_one_deriv_of_contDiff_two hf
  have hd2f : Continuous (deriv (deriv f)) := hdf.continuous_deriv le_rfl
  have hf_bd := polyGrowth_self_of_deriv hf_diff (fun z ↦ (hCk z).1)
  have hint : Integrable (fun z : ℝ ↦ ouHermiteOp f z * f z * Real.exp (-z ^ 2)) := by
    refine integrable_mul_exp_neg_sq_of_polyGrowth
      (((continuous_id.mul hdf.continuous).sub (continuous_const.mul hd2f)).mul
        hf.continuous).aestronglyMeasurable
      ⟨(max C 0 + (1 / 2) * max C 0) * (|f 0| + max C 0), (k + 1) + (k + 1), fun z ↦ ?_⟩
    rw [abs_mul, pow_add]
    have hz : |z| ≤ 1 + |z| := by linarith [abs_nonneg z]
    have h1 : |deriv f z| ≤ max C 0 * (1 + |z|) ^ k :=
      (hCk z).1.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have h2 : |deriv (deriv f) z| ≤ max C 0 * (1 + |z|) ^ k :=
      (hCk z).2.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    have hL : |ouHermiteOp f z| ≤ (max C 0 + (1 / 2) * max C 0) * (1 + |z|) ^ (k + 1) := by
      rw [ouHermiteOp_apply]
      calc |z * deriv f z - (1 / 2) * deriv (deriv f) z|
          ≤ |z * deriv f z| + |(1 / 2) * deriv (deriv f) z| := abs_sub _ _
        _ = |z| * |deriv f z| + (1 / 2) * |deriv (deriv f) z| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ (1 + |z|) * (max C 0 * (1 + |z|) ^ k) +
              (1 / 2) * (max C 0 * (1 + |z|) ^ (k + 1)) := by
            refine add_le_add (mul_le_mul hz h1 (abs_nonneg _) (by positivity)) ?_
            refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by linarith [abs_nonneg z]) (Nat.le_succ k)) (le_max_right C 0)
        _ = (max C 0 + (1 / 2) * max C 0) * (1 + |z|) ^ (k + 1) := by rw [pow_succ]; ring
    exact (mul_le_mul hL (hf_bd z) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  exact integral_ouHermiteOp_mul_self_exp_neg_sq_of_integrable hf ⟨C, k, fun z ↦ (hCk z).1⟩ hint

/-- **Kernel Characterization of `ouHermiteOp`**: among $C^2$ functions $\psi_0 : \mathbb{R} \to
\mathbb{R}$ with polynomial derivative growth, `ouHermiteOp ψ₀ = 0` if and only if $\psi_0$ is
constant ($\forall z,\; \psi_0(z) = \psi_0(0)$). -/
theorem ouHermiteOp_eq_zero_iff_eq_eval_zero {ψ₀ : ℝ → ℝ}
    (hψ₀ : ContDiff ℝ 2 ψ₀)
    (hderiv_bd : ∃ C : ℝ, ∃ k : ℕ, ∀ z : ℝ, |deriv ψ₀ z| ≤ C * (1 + |z|) ^ k) :
    ouHermiteOp ψ₀ = 0 ↔ ∀ z : ℝ, ψ₀ z = ψ₀ 0 := by
  refine ⟨fun h0 z ↦ ?_, fun hconst ↦ ?_⟩
  · have hfn0 : (fun u : ℝ ↦ ouHermiteOp ψ₀ u * ψ₀ u * Real.exp (-u ^ 2)) = fun _ ↦ 0 := by
      ext u; have hu : ouHermiteOp ψ₀ u = 0 := congrFun h0 u; rw [hu, zero_mul, zero_mul]
    have hdir := integral_ouHermiteOp_mul_self_exp_neg_sq_of_integrable hψ₀ hderiv_bd
      (by rw [hfn0]; exact integrable_zero _ _ _)
    rw [hfn0, integral_zero] at hdir
    have hint_zero : (∫ u : ℝ, (deriv ψ₀ u) ^ 2 * Real.exp (-u ^ 2)) = 0 := by linarith
    rcases hderiv_bd with ⟨C, k, hCk⟩
    have hdf : ContDiff ℝ 1 (deriv ψ₀) := contDiff_one_deriv_of_contDiff_two hψ₀
    have hcont : Continuous (fun u : ℝ ↦ (deriv ψ₀ u) ^ 2 * Real.exp (-u ^ 2)) :=
      (hdf.continuous.pow 2).mul (by fun_prop)
    have hsq_int : Integrable (fun u : ℝ ↦ (deriv ψ₀ u) ^ 2 * Real.exp (-u ^ 2)) := by
      refine integrable_mul_exp_neg_sq_of_polyGrowth
        (hdf.continuous.pow 2).aestronglyMeasurable ⟨(max C 0) ^ 2, k + k, fun u ↦ ?_⟩
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, pow_add]
      have h1 : |deriv ψ₀ u| ≤ max C 0 * (1 + |u|) ^ k :=
        (hCk u).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      calc |deriv ψ₀ u| ^ 2 = |deriv ψ₀ u| * |deriv ψ₀ u| := sq _
        _ ≤ (max C 0 * (1 + |u|) ^ k) * (max C 0 * (1 + |u|) ^ k) :=
            mul_le_mul h1 h1 (abs_nonneg _) (by positivity)
        _ = (max C 0) ^ 2 * ((1 + |u|) ^ k * (1 + |u|) ^ k) := by ring
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun u ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hsq_int).mp hint_zero
    have heq_all : ∀ u : ℝ, (deriv ψ₀ u) ^ 2 * Real.exp (-u ^ 2) = 0 :=
      fun u ↦ congrFun ((hcont.ae_eq_iff_eq volume continuous_zero).mp hae) u
    have hderiv_zero : ∀ u : ℝ, deriv ψ₀ u = 0 := by
      intro u
      have hu := (mul_eq_zero.mp (heq_all u)).resolve_right (Real.exp_ne_zero _)
      exact sq_eq_zero_iff.mp hu
    exact is_const_of_deriv_eq_zero (hψ₀.differentiable two_ne_zero) hderiv_zero z 0
  · ext z
    have hfn : ψ₀ = fun _ ↦ ψ₀ 0 := funext hconst
    rw [hfn, ouHermiteOp_const]; rfl

/-- **Sharpness Counterexample for Polynomial Derivative Growth**: the smooth antiderivative
$f(z) = \int_0^z e^{u^2}\,\mathrm{d}u$ satisfies `ContDiff ℝ 2 f` and `ouHermiteOp f = 0`, yet
$f(1) \neq f(0)$, witnessing that polynomial derivative growth cannot be omitted from
`ouHermiteOp_eq_zero_iff_eq_eval_zero`. -/
theorem exists_contDiff_ouHermiteOp_eq_zero_nonconst :
    ∃ f : ℝ → ℝ, ContDiff ℝ 2 f ∧ ouHermiteOp f = 0 ∧ f 1 ≠ f 0 := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (u ^ 2)
  let f : ℝ → ℝ := fun z ↦ ∫ u in (0 : ℝ)..z, g u
  have hg_cd : ContDiff ℝ 1 g := by dsimp [g]; fun_prop
  have hf_hd : ∀ z : ℝ, HasDerivAt f (g z) z := fun z ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cd.continuous.intervalIntegrable 0 z)
      (hg_cd.continuous.stronglyMeasurableAtFilter volume (𝓝 z)) hg_cd.continuous.continuousAt
  have hf_deriv : deriv f = g := funext fun z ↦ (hf_hd z).deriv
  have hf_cd2 : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
    refine ⟨fun z ↦ (hf_hd z).differentiableAt, by simp, ?_⟩
    rwa [hf_deriv]
  have hg_hd : ∀ z : ℝ, HasDerivAt g (2 * z * Real.exp (z ^ 2)) z := by
    intro z
    exact ((hasDerivAt_pow 2 z).exp).congr_deriv (by ring)
  have hker : ouHermiteOp f = 0 := by
    ext z
    rw [ouHermiteOp_apply, hf_deriv, (hg_hd z).deriv]
    dsimp [g]; ring
  have hf0 : f 0 = 0 := by simp [f]
  have hf1_pos : 0 < f 1 := by
    dsimp [f]
    have hmono := intervalIntegral.integral_mono_on (a := 0) (b := 1) zero_le_one
      (continuous_const.intervalIntegrable 0 1 (μ := volume))
      (hg_cd.continuous.intervalIntegrable 0 1 (μ := volume))
      (fun u _ ↦ Real.one_le_exp (sq_nonneg u))
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    linarith
  exact ⟨f, hf_cd2, hker, by linarith⟩

/-- First Hermite eigen-identity: `ouHermiteOp id z = z` (eigenvalue $1$). -/
theorem ouHermiteOp_id (z : ℝ) : ouHermiteOp id z = z := by
  have hd1 : deriv (id : ℝ → ℝ) = fun _ ↦ 1 := funext fun _ ↦ deriv_id _
  rw [ouHermiteOp_apply, hd1, deriv_const]
  ring

/-- Second Hermite eigen-identity: `ouHermiteOp (fun u ↦ 4 * u ^ 2 - 2) z = 8 * z ^ 2 - 4`
(eigenvalue $2$). -/
theorem ouHermiteOp_hermiteTwo (z : ℝ) :
    ouHermiteOp (fun u ↦ 4 * u ^ 2 - 2) z = 8 * z ^ 2 - 4 := by
  have hd1 : deriv (fun u : ℝ ↦ 4 * u ^ 2 - 2) = fun u ↦ 8 * u := by
    ext u
    exact ((((hasDerivAt_pow 2 u).const_mul 4).sub_const 2).congr_deriv (by ring)).deriv
  have hd2 : deriv (fun u : ℝ ↦ 8 * u) z = 8 :=
    (((hasDerivAt_id z).const_mul 8).congr_deriv (by ring)).deriv
  rw [ouHermiteOp_apply, hd1, hd2]
  ring

/-- First-order perturbation coefficient
$\psi_1(\mathbf{x}, z, t) = -g z (\mathbf{v}(\mathbf{x}, t) \cdot \nabla\psi_0(\mathbf{x}, t)) +
F(\mathbf{x}, t)$. -/
def ouFirstOrderTerm {d : ℕ}
    (ψ₀ F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z t : ℝ) : ℝ :=
  -g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x + F x t

/-- Second-order perturbation coefficient
$\psi_2(\mathbf{x}, z, t) = (4 z^2 - 2) F_2(\mathbf{x}, t) + F_0(\mathbf{x}, t) -
g z (\mathbf{v}(\mathbf{x}, t) \cdot \nabla F(\mathbf{x}, t))$. -/
def ouSecondOrderTerm {d : ℕ}
    (F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (g : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z t : ℝ) : ℝ :=
  (4 * z ^ 2 - 2) * F₂ x t + F₀ x t -
    g * z * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x

/-- Second-order asymptotic expansion ansatz in powers of $\gamma^{-1/2}$:
$\psi(\mathbf{x}, z, t) = \psi_0(\mathbf{x}, t) +
\frac{-g z \mathbf{v}(\mathbf{x}, t)\cdot\nabla\psi_0 + F(\mathbf{x}, t)}{\sqrt{\gamma}} +
\frac{(4z^2 - 2)F_2(\mathbf{x}, t) + F_0(\mathbf{x}, t) -
g z \mathbf{v}(\mathbf{x}, t)\cdot\nabla F}{\gamma}$. -/
def ouAsymptoticAnsatz {d : ℕ}
    (ψ₀ F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (g γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z t : ℝ) : ℝ :=
  ψ₀ x t +
    (-g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x + F x t) / Real.sqrt γ +
    ((4 * z ^ 2 - 2) * F₂ x t + F₀ x t -
      g * z * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x) / γ

theorem ouAsymptoticAnsatz_def {d : ℕ}
    (ψ₀ F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (g γ : ℝ) :
    ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ = fun x z t ↦
      ψ₀ x t +
        (-g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x + F x t) / Real.sqrt γ +
        ((4 * z ^ 2 - 2) * F₂ x t + F₀ x t -
          g * z * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x) / γ := rfl

@[simp, grind =]
theorem ouAsymptoticAnsatz_apply {d : ℕ}
    (ψ₀ F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (g γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (z t : ℝ) :
    ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ x z t =
      ψ₀ x t +
        (-g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x + F x t) / Real.sqrt γ +
        ((4 * z ^ 2 - 2) * F₂ x t + F₀ x t -
          g * z * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x) / γ := rfl

/-- **Verification of the Three-Level $\gamma^{-1/2}$ Perturbation Hierarchy**: when
$F_2(\mathbf{x}, t) = \frac{g^2}{8} (\mathbf{v}(\mathbf{x}, t) \cdot \nabla)^2 \psi_0(\mathbf{x},
t)$ and $\psi_0$ solves `SolvesSpatialEvolution (fun t ↦ whiteNoiseMomentOp κ g (fun y ↦ v y t))
ψ₀ T_I`, all three perturbation hierarchy equations hold identically for every $(\mathbf{x}, z,
t)$. -/
theorem ouPerturbation_hierarchy_satisfied {d : ℕ} (κ g : ℝ)
    {ψ₀ F F₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T_I : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ₀_evol : SolvesSpatialEvolution
      (fun t ↦ whiteNoiseMomentOp κ g (fun y ↦ v y t)) ψ₀ T_I)
    (hadv_ψ₀_diff : ∀ x t,
      DifferentiableAt ℝ (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x)
    (hF_diff : ∀ x t, DifferentiableAt ℝ (fun y ↦ F y t) x) :
    let F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦
      (g ^ 2 / 8) *
        advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x
    (∀ x z t, ouHermiteOp (fun _ ↦ ψ₀ x t) z = 0) ∧
    (∀ x z t,
      ouHermiteOp (fun z' ↦ ouFirstOrderTerm ψ₀ F v g x z' t) z =
        -g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x) ∧
    (∀ x z t,
      ouHermiteOp (fun z' ↦ ouSecondOrderTerm F F₀ F₂ v g x z' t) z =
        g ^ 2 * z ^ 2 *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x -
        g * z * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x -
        deriv (fun s ↦ ψ₀ x s) t + κ * (Δ (fun y ↦ ψ₀ y t)) x) ∧
    (∀ x z t,
      ouHermiteOp (fun z' ↦ ouSecondOrderTerm F F₀ F₂ v g x z' t) z =
        -g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ouFirstOrderTerm ψ₀ F v g y z t) x -
        deriv (fun s ↦ ψ₀ x s) t + κ * (Δ (fun y ↦ ψ₀ y t)) x) := by
  intro F₂
  have h1 : ∀ x z t,
      ouHermiteOp (fun z' ↦ ouFirstOrderTerm ψ₀ F v g x z' t) z =
        -g * z * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x := by
    intro x z t
    let a : ℝ := -g * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x
    have heq : (fun z' ↦ ouFirstOrderTerm ψ₀ F v g x z' t) =
        fun z' ↦ a * id z' + F x t := by
      ext z'; dsimp [ouFirstOrderTerm, a]; ring
    rw [heq, ouHermiteOp_add (contDiff_const.mul contDiff_id) contDiff_const,
      ouHermiteOp_const_mul, ouHermiteOp_id, ouHermiteOp_const]
    dsimp [a]; ring
  have h2_raw : ∀ x z t,
      ouHermiteOp (fun z' ↦ ouSecondOrderTerm F F₀ F₂ v g x z' t) z =
        g ^ 2 * z ^ 2 *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x -
        g * z * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x -
        deriv (fun s ↦ ψ₀ x s) t + κ * (Δ (fun y ↦ ψ₀ y t)) x := by
    intro x z t
    let b : ℝ := g * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x
    have hcd_h2 : ContDiff ℝ 2 (fun z' : ℝ ↦ F₂ x t * (4 * z' ^ 2 - 2)) :=
      contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)
    have heq : (fun z' ↦ ouSecondOrderTerm F F₀ F₂ v g x z' t) =
        fun z' ↦ (F₂ x t * (4 * z' ^ 2 - 2) + F₀ x t) - b * id z' := by
      ext z'; dsimp [ouSecondOrderTerm, b]; ring
    rw [heq, ouHermiteOp_sub (hcd_h2.add contDiff_const) (contDiff_const.mul contDiff_id),
      ouHermiteOp_add hcd_h2 contDiff_const, ouHermiteOp_const_mul, ouHermiteOp_hermiteTwo,
      ouHermiteOp_const, ouHermiteOp_const_mul, ouHermiteOp_id,
      hψ₀_evol.evol_eq x t, whiteNoiseMomentOp_apply]
    dsimp [F₂, b]; ring
  refine ⟨fun x z t ↦ ouHermiteOp_const (ψ₀ x t) z, h1, h2_raw, fun x z t ↦ ?_⟩
  rw [h2_raw x z t]
  have hadv_first : advectionOp (fun y ↦ v y t) (fun y ↦ ouFirstOrderTerm ψ₀ F v g y z t) x =
      (-g * z) * advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x +
        advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x := by
    have hfn : (fun y ↦ ouFirstOrderTerm ψ₀ F v g y z t) =
        fun y ↦ (-g * z) * advectionOp (fun w ↦ v w t) (fun w ↦ ψ₀ w t) y + F y t := by
      ext y; dsimp [ouFirstOrderTerm]
    rw [hfn, advectionOp_add _ ((hadv_ψ₀_diff x t).const_mul (-g * z)) (hF_diff x t),
      advectionOp_const_mul _ (-g * z) (hadv_ψ₀_diff x t)]
  rw [hadv_first]
  ring

/-- Normalized Gaussian integral of `ouAsymptoticAnsatz`: both the $z$-linear terms and the second
Hermite polynomial $4z^2 - 2$ integrate to zero, leaving $\psi_0 + F/\sqrt{\gamma} + F_0/\gamma$. -/
theorem ouGaussianAvg_ouAsymptoticAnsatz {d : ℕ}
    (ψ₀ F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (g γ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ouGaussianAvg (ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ) x t =
      ψ₀ x t + F x t / Real.sqrt γ + F₀ x t / γ := by
  let c₀ : ℝ := ψ₀ x t + F x t / Real.sqrt γ + F₀ x t / γ
  let c₁ : ℝ := (-g * advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x) / Real.sqrt γ -
    (g * advectionOp (fun y ↦ v y t) (fun y ↦ F y t) x) / γ
  let c₂ : ℝ := F₂ x t / γ
  have heq : (fun z : ℝ ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ x z t * Real.exp (-z ^ 2)) =
      (fun z ↦ c₀ * Real.exp (-z ^ 2)) + (fun z ↦ c₁ * (z * Real.exp (-z ^ 2))) +
        (fun z ↦ c₂ * ((4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) := by
    ext z; dsimp [ouAsymptoticAnsatz, c₀, c₁, c₂]; ring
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
  calc (1 / Real.sqrt Real.pi) * (c₀ * (∫ z : ℝ, Real.exp (-z ^ 2)) + c₁ * 0 + c₂ * 0)
      = c₀ * ((1 / Real.sqrt Real.pi) * ∫ z : ℝ, Real.exp (-z ^ 2)) := by ring
    _ = c₀ := by rw [ouGaussianWeight_integral_one, mul_one]

/-- Exact evaluation of the Gaussian-projected advection flux for `ouAsymptoticAnsatz`
($\gamma > 0$). -/
theorem ouProjectedFlux_ouAsymptoticAnsatz {d : ℕ}
    {ψ₀ F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (g : ℝ) {γ : ℝ} (hγ : 0 < γ) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hψ₀ : ContDiff ℝ 2 (fun y ↦ ψ₀ y t))
    (hF : ContDiff ℝ 2 (fun y ↦ F y t))
    (hF₀ : DifferentiableAt ℝ (fun y ↦ F₀ y t) x)
    (hF₂ : DifferentiableAt ℝ (fun y ↦ F₂ y t) x)
    (hv : Differentiable ℝ (fun y ↦ v y t)) :
    (1 / Real.sqrt Real.pi) *
      (∫ z : ℝ, g * Real.sqrt γ * z *
        advectionOp (fun y ↦ v y t) (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x *
        Real.exp (-z ^ 2)) =
      -(g ^ 2 / 2) *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x -
        (g ^ 2 / (2 * Real.sqrt γ)) *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ F y t)) x := by
  let L := advectionOp (fun y ↦ v y t)
  have hadv_diff : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 f →
      DifferentiableAt ℝ (L f) x := by
    intro f hf
    have heq : L f = fun y ↦ ∑ i : Fin d, v y t i * partialDeriv i f y := by
      ext y; exact advectionOp_eq_sum_partialDeriv _ f y
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x (hv x)).mul
        ((hf.partialDeriv (m := 1) le_rfl i).differentiable one_ne_zero x)
  have hd_ψ₀ : DifferentiableAt ℝ (fun y ↦ ψ₀ y t) x := hψ₀.differentiable two_ne_zero x
  have hd_F : DifferentiableAt ℝ (fun y ↦ F y t) x := hF.differentiable two_ne_zero x
  have hd_Lψ₀ : DifferentiableAt ℝ (L (fun y ↦ ψ₀ y t)) x := hadv_diff _ hψ₀
  have hd_LF : DifferentiableAt ℝ (L (fun y ↦ F y t)) x := hadv_diff _ hF
  have hadv_ans : ∀ z : ℝ,
      L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x =
        L (fun y ↦ ψ₀ y t) x +
          ((-g * z) * L (L (fun y ↦ ψ₀ y t)) x + L (fun y ↦ F y t) x) / Real.sqrt γ +
          ((4 * z ^ 2 - 2) * L (fun y ↦ F₂ y t) x + L (fun y ↦ F₀ y t) x -
            (g * z) * L (L (fun y ↦ F y t)) x) / γ := by
    intro z
    let f₁ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ψ₀ y t
    let f₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (1 / Real.sqrt γ) * ((-g * z) * L (fun w ↦ ψ₀ w t) y + F y t)
    let f₃ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun y ↦ (1 / γ) * (((4 * z ^ 2 - 2) * F₂ y t + F₀ y t) + (-g * z) * L (fun w ↦ F w t) y)
    have hf₁ : DifferentiableAt ℝ f₁ x := hd_ψ₀
    have hf₂ : DifferentiableAt ℝ f₂ x :=
      ((hd_Lψ₀.const_mul (-g * z)).add hd_F).const_mul (1 / Real.sqrt γ)
    have hf₃ : DifferentiableAt ℝ f₃ x :=
      (((hF₂.const_mul (4 * z ^ 2 - 2)).add hF₀).add
        (hd_LF.const_mul (-g * z))).const_mul (1 / γ)
    have heq_fn : (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) =
        fun y ↦ (f₁ y + f₂ y) + f₃ y := by
      ext y; rw [ouAsymptoticAnsatz_apply]; dsimp [f₁, f₂, f₃, L]; ring
    rw [show L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x =
        L (fun y ↦ (f₁ y + f₂ y) + f₃ y) x from congrArg (fun h ↦ L h x) heq_fn]
    have ha1 : L (fun y ↦ (f₁ y + f₂ y) + f₃ y) x = L (fun y ↦ f₁ y + f₂ y) x + L f₃ x :=
      advectionOp_add (fun y ↦ v y t) (hf₁.add hf₂) hf₃
    have ha2 : L (fun y ↦ f₁ y + f₂ y) x = L f₁ x + L f₂ x :=
      advectionOp_add (fun y ↦ v y t) hf₁ hf₂
    have hL2 : L f₂ x = (1 / Real.sqrt γ) * ((-g * z) * L (L (fun y ↦ ψ₀ y t)) x +
        L (fun y ↦ F y t) x) := by
      have hm : L f₂ x = (1 / Real.sqrt γ) * L (fun y ↦ -g * z * L (fun w ↦ ψ₀ w t) y + F y t) x :=
        advectionOp_const_mul (fun y ↦ v y t) (1 / Real.sqrt γ)
          ((hd_Lψ₀.const_mul (-g * z)).add hd_F)
      have ha : L (fun y ↦ -g * z * L (fun w ↦ ψ₀ w t) y + F y t) x =
          L (fun y ↦ -g * z * L (fun w ↦ ψ₀ w t) y) x + L (fun y ↦ F y t) x :=
        advectionOp_add (fun y ↦ v y t) (hd_Lψ₀.const_mul (-g * z)) hd_F
      have hc : L (fun y ↦ -g * z * L (fun w ↦ ψ₀ w t) y) x =
          -g * z * L (L (fun y ↦ ψ₀ y t)) x :=
        advectionOp_const_mul (fun y ↦ v y t) (-g * z) hd_Lψ₀
      rw [hm, ha, hc]
    have hL3 : L f₃ x = (1 / γ) * ((4 * z ^ 2 - 2) * L (fun y ↦ F₂ y t) x +
        L (fun y ↦ F₀ y t) x + (-g * z) * L (L (fun y ↦ F y t)) x) := by
      have hm : L f₃ x = (1 / γ) *
          L (fun y ↦ ((4 * z ^ 2 - 2) * F₂ y t + F₀ y t) + (-g * z) * L (fun w ↦ F w t) y) x :=
        advectionOp_const_mul (fun y ↦ v y t) (1 / γ)
          (((hF₂.const_mul (4 * z ^ 2 - 2)).add hF₀).add (hd_LF.const_mul (-g * z)))
      have haa :
          L (fun y ↦ ((4 * z ^ 2 - 2) * F₂ y t + F₀ y t) + (-g * z) * L (fun w ↦ F w t) y) x =
            L (fun y ↦ (4 * z ^ 2 - 2) * F₂ y t + F₀ y t) x +
              L (fun y ↦ -g * z * L (fun w ↦ F w t) y) x :=
        advectionOp_add (fun y ↦ v y t)
          ((hF₂.const_mul (4 * z ^ 2 - 2)).add hF₀) (hd_LF.const_mul (-g * z))
      have hab : L (fun y ↦ (4 * z ^ 2 - 2) * F₂ y t + F₀ y t) x =
          L (fun y ↦ (4 * z ^ 2 - 2) * F₂ y t) x + L (fun y ↦ F₀ y t) x :=
        advectionOp_add (fun y ↦ v y t) (hF₂.const_mul (4 * z ^ 2 - 2)) hF₀
      have hc1 : L (fun y ↦ (4 * z ^ 2 - 2) * F₂ y t) x =
          (4 * z ^ 2 - 2) * L (fun y ↦ F₂ y t) x :=
        advectionOp_const_mul (fun y ↦ v y t) (4 * z ^ 2 - 2) hF₂
      have hc2 : L (fun y ↦ -g * z * L (fun w ↦ F w t) y) x =
          -g * z * L (L (fun y ↦ F y t)) x :=
        advectionOp_const_mul (fun y ↦ v y t) (-g * z) hd_LF
      rw [hm, haa, hab, hc1, hc2]
    rw [ha1, ha2, hL2, hL3]
    dsimp [f₁]
    ring
  have hsqrt_ne : Real.sqrt γ ≠ 0 := Real.sqrt_ne_zero'.mpr hγ
  have hsqrt_sq : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hγ.le
  let a₁ : ℝ := g * Real.sqrt γ * L (fun y ↦ ψ₀ y t) x + g * L (fun y ↦ F y t) x +
    (g / Real.sqrt γ) * L (fun y ↦ F₀ y t) x
  let a₂ : ℝ := -(g ^ 2 * L (L (fun y ↦ ψ₀ y t)) x +
    (g ^ 2 / Real.sqrt γ) * L (L (fun y ↦ F y t)) x)
  let a₃ : ℝ := (g / Real.sqrt γ) * L (fun y ↦ F₂ y t) x
  have hintegrand : (fun z : ℝ ↦ g * Real.sqrt γ * z *
        L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x * Real.exp (-z ^ 2)) =
      (fun z ↦ a₁ * (z * Real.exp (-z ^ 2))) + (fun z ↦ a₂ * (z ^ 2 * Real.exp (-z ^ 2))) +
        (fun z ↦ a₃ * (z * (4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) := by
    ext z
    rw [hadv_ans z]
    dsimp [a₁, a₂, a₃]
    field_simp [hsqrt_ne, hγ.ne']
    rw [← hsqrt_sq, Real.sqrt_sq (Real.sqrt_nonneg γ)]
    ring
  have hi1 : Integrable (fun z : ℝ ↦ z * Real.exp (-z ^ 2)) := by
    simpa using integrable_mul_exp_neg_mul_sq one_pos
  have hi2 : Integrable (fun z : ℝ ↦ z ^ 2 * Real.exp (-z ^ 2)) := by
    refine (TauCeti.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ 2)).congr
      (ae_of_all _ fun z ↦ ?_)
    simp
  have hi3 : Integrable (fun z : ℝ ↦ z * (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) := by
    have hq := TauCeti.integrable_eval_mul_exp_neg_sq (Polynomial.X * (4 * Polynomial.X ^ 2 - 2))
    refine hq.congr (ae_of_all _ fun z ↦ ?_)
    simp [mul_assoc]
  have hsub1 : (∫ z : ℝ,
        ((fun z ↦ a₁ * (z * Real.exp (-z ^ 2))) + (fun z ↦ a₂ * (z ^ 2 * Real.exp (-z ^ 2)))) z +
          (fun z ↦ a₃ * (z * (4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) z) =
      (∫ z : ℝ, (a₁ * (z * Real.exp (-z ^ 2)) + a₂ * (z ^ 2 * Real.exp (-z ^ 2)))) +
        ∫ z : ℝ, a₃ * (z * (4 * z ^ 2 - 2) * Real.exp (-z ^ 2)) :=
    integral_add ((hi1.const_mul a₁).add (hi2.const_mul a₂)) (hi3.const_mul a₃)
  have hsub2 : (∫ z : ℝ, a₁ * (z * Real.exp (-z ^ 2)) + a₂ * (z ^ 2 * Real.exp (-z ^ 2))) =
      (∫ z : ℝ, a₁ * (z * Real.exp (-z ^ 2))) + ∫ z : ℝ, a₂ * (z ^ 2 * Real.exp (-z ^ 2)) :=
    integral_add (hi1.const_mul a₁) (hi2.const_mul a₂)
  change (1 / Real.sqrt Real.pi) *
      (∫ z : ℝ, g * Real.sqrt γ * z *
        L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x * Real.exp (-z ^ 2)) = _
  rw [hintegrand]
  change (1 / Real.sqrt Real.pi) *
      (∫ z : ℝ,
        ((fun z ↦ a₁ * (z * Real.exp (-z ^ 2))) + (fun z ↦ a₂ * (z ^ 2 * Real.exp (-z ^ 2)))) z +
          (fun z ↦ a₃ * (z * (4 * z ^ 2 - 2) * Real.exp (-z ^ 2))) z) = _
  rw [hsub1, hsub2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_id_mul_exp_neg_sq, integral_mul_hermiteTwo_mul_exp_neg_sq]
  calc (1 / Real.sqrt Real.pi) *
        (a₁ * 0 + a₂ * (∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) + a₃ * 0)
      = a₂ * ((1 / Real.sqrt Real.pi) * ∫ z : ℝ, z ^ 2 * Real.exp (-z ^ 2)) := by ring
    _ = a₂ * (1 / 2) := by rw [ouGaussianWeight_integral_sq]
    _ = _ := by dsimp [a₂, L]; ring

theorem inv_isBigO_rpow_neg_half :
    (fun γ : ℝ ↦ γ⁻¹) =O[atTop] (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ)] with γ (hγ : 1 ≤ γ)
  have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hγ_pos),
    abs_of_pos (Real.rpow_pos_of_pos hγ_pos _), ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hγ (by norm_num)

/-- **Effective White-Noise PDE Residual (`O(γ^{-1/2})`)**: substituting `ouAsymptoticAnsatz` plus
any smooth $O(\gamma^{-3/2})$ remainder $R_\gamma$ into `SolvesOUGaussianProjectedPDE` yields
$\partial_t \Psi_\gamma - \frac{g^2}{2} (\mathbf{v} \cdot \nabla)^2 \Psi_\gamma -
\kappa \Delta \Psi_\gamma = O(\gamma^{-1/2})$ (in fact $O(\gamma^{-1})$) as $\gamma \to \infty$. -/
theorem ouGaussianProjected_residual_isBigO {d : ℕ} (κ g : ℝ)
    {ψ₀ F F₀ F₂ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {R : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hψ₀ : ContDiff ℝ 2 (fun y ↦ ψ₀ y t))
    (hF : ContDiff ℝ 2 (fun y ↦ F y t))
    (hF₀ : ContDiff ℝ 2 (fun y ↦ F₀ y t))
    (hF₂ : DifferentiableAt ℝ (fun y ↦ F₂ y t) x)
    (hv : Differentiable ℝ (fun y ↦ v y t))
    (hR_int : ∀ᶠ γ : ℝ in atTop, ∀ y, Integrable (fun z : ℝ ↦ R γ y z t * Real.exp (-z ^ 2)))
    (hR_avg_cd : ∀ᶠ γ : ℝ in atTop, ContDiff ℝ 2 (fun y ↦ ouGaussianAvg (R γ) y t))
    (hR_flux_int : ∀ᶠ γ : ℝ in atTop,
      Integrable (fun z : ℝ ↦
        z * advectionOp (fun y ↦ v y t) (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2)))
    (hR_adv_add : ∀ᶠ γ : ℝ in atTop, ∀ z, DifferentiableAt ℝ (fun y ↦ R γ y z t) x)
    (hR_flux_bigO :
      (fun γ : ℝ ↦ ∫ z : ℝ,
        z * advectionOp (fun y ↦ v y t) (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2))
        =O[atTop] (fun γ : ℝ ↦ γ ^ (-3 / 2 : ℝ)))
    (hR_L2_bigO :
      (fun γ : ℝ ↦
        advectionOp (fun y ↦ v y t)
          (advectionOp (fun y ↦ v y t) (fun y ↦ ouGaussianAvg (R γ) y t)) x)
        =O[atTop] (fun γ : ℝ ↦ γ ^ (-3 / 2 : ℝ)))
    (hproj : ∀ᶠ γ : ℝ in atTop,
      let ψ_γ := fun y z s ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z s + R γ y z s
      deriv (fun s ↦ ouGaussianAvg ψ_γ x s) t +
        (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ, g * Real.sqrt γ * z *
            advectionOp (fun y ↦ v y t) (fun y ↦ ψ_γ y z t) x * Real.exp (-z ^ 2)) =
        κ * (Δ (fun y ↦ ouGaussianAvg ψ_γ y t)) x) :
    let Ψ_γ := fun γ y s ↦
      ouGaussianAvg (fun w z τ ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ w z τ + R γ w z τ) y s
    (fun γ : ℝ ↦
      deriv (fun s ↦ Ψ_γ γ x s) t -
        (g ^ 2 / 2) *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ Ψ_γ γ y t)) x -
        κ * (Δ (fun y ↦ Ψ_γ γ y t)) x)
      =O[atTop] (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)) := by
  intro Ψ_γ
  let L := advectionOp (fun y ↦ v y t)
  have hadv_diff : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 2 f →
      Differentiable ℝ (L f) := by
    intro f hf y
    have heq : L f = fun w ↦ ∑ i : Fin d, v w t i * partialDeriv i f w := by
      ext w; exact advectionOp_eq_sum_partialDeriv _ f w
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y (hv y)).mul
        ((hf.partialDeriv (m := 1) le_rfl i).differentiable one_ne_zero y)
  have hL2_add : ∀ f₁ f₂ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
      L (L (fun y ↦ f₁ y + f₂ y)) x = L (L f₁) x + L (L f₂) x := by
    intro f₁ f₂ hf₁ hf₂
    have h1 : L (fun y ↦ f₁ y + f₂ y) = fun y ↦ L f₁ y + L f₂ y := by
      ext y; exact advectionOp_add _ (hf₁.differentiable two_ne_zero y)
        (hf₂.differentiable two_ne_zero y)
    rw [h1]; exact advectionOp_add _ (hadv_diff f₁ hf₁ x) (hadv_diff f₂ hf₂ x)
  have hL2_smul : ∀ (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ), ContDiff ℝ 2 f →
      L (L (fun y ↦ c * f y)) x = c * L (L f) x := by
    intro c f hf
    have h1 : L (fun y ↦ c * f y) = fun y ↦ c * L f y := by
      ext y; exact advectionOp_const_mul _ c (hf.differentiable two_ne_zero y)
    rw [h1]; exact advectionOp_const_mul _ c (hadv_diff f hf x)
  have hi_ans : ∀ γ y, Integrable
      (fun z : ℝ ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t * Real.exp (-z ^ 2)) := by
    intro γ y
    let p : Polynomial ℝ :=
      Polynomial.C (ψ₀ y t + F y t / Real.sqrt γ + F₀ y t / γ) +
        Polynomial.C ((-g * L (fun w ↦ ψ₀ w t) y) / Real.sqrt γ -
          (g * L (fun w ↦ F w t) y) / γ) * Polynomial.X +
        Polynomial.C (F₂ y t / γ) * (4 * Polynomial.X ^ 2 - 2)
    refine (TauCeti.integrable_eval_mul_exp_neg_sq p).congr (ae_of_all _ fun z ↦ ?_)
    simp only [p, ouAsymptoticAnsatz_apply, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_ofNat]
    dsimp [L]; ring
  have hres_eq : ∀ᶠ γ : ℝ in atTop,
      deriv (fun s ↦ Ψ_γ γ x s) t -
        (g ^ 2 / 2) * L (L (fun y ↦ Ψ_γ γ y t)) x - κ * (Δ (fun y ↦ Ψ_γ γ y t)) x =
      -((1 / Real.sqrt Real.pi) * g * Real.sqrt γ) *
          (∫ z : ℝ, z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2)) -
        ((g ^ 2 / 2) * L (L (fun y ↦ F₀ y t)) x) * γ⁻¹ -
        (g ^ 2 / 2) * L (L (fun y ↦ ouGaussianAvg (R γ) y t)) x := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ), hR_int, hR_avg_cd, hR_flux_int, hR_adv_add, hproj] with
      γ hγ hRi hRcd hRfi hRdiff hp
    have hΨ_split : (fun y ↦ Ψ_γ γ y t) =
        fun y ↦ ((ψ₀ y t + (1 / Real.sqrt γ) * F y t) + (1 / γ) * F₀ y t) +
          ouGaussianAvg (R γ) y t := by
      ext y
      dsimp [Ψ_γ]
      have hadd_z : (fun z : ℝ ↦
            (ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) * Real.exp (-z ^ 2)) =
          (fun z ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t * Real.exp (-z ^ 2)) +
            (fun z ↦ R γ y z t * Real.exp (-z ^ 2)) := by ext z; dsimp; ring
      have hsub := integral_add (hi_ans γ y) (hRi y)
      change (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ,
            (ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) * Real.exp (-z ^ 2)) = _
      rw [hadd_z]
      change (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ,
            (ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t * Real.exp (-z ^ 2) +
              R γ y z t * Real.exp (-z ^ 2))) = _
      rw [hsub, mul_add]
      have havg1 : (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ, ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t * Real.exp (-z ^ 2)) =
          ψ₀ y t + F y t / Real.sqrt γ + F₀ y t / γ :=
        ouGaussianAvg_ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y t
      rw [havg1]
      change _ = _ + ouGaussianAvg (R γ) y t
      rw [ouGaussianAvg_apply]
      ring
    have hL2_Ψ : L (L (fun y ↦ Ψ_γ γ y t)) x =
        L (L (fun y ↦ ψ₀ y t)) x + (1 / Real.sqrt γ) * L (L (fun y ↦ F y t)) x +
          (1 / γ) * L (L (fun y ↦ F₀ y t)) x + L (L (fun y ↦ ouGaussianAvg (R γ) y t)) x := by
      rw [hΨ_split,
        hL2_add _ _ ((hψ₀.add (contDiff_const.mul hF)).add (contDiff_const.mul hF₀)) hRcd,
        hL2_add _ _ (hψ₀.add (contDiff_const.mul hF)) (contDiff_const.mul hF₀),
        hL2_add _ _ hψ₀ (contDiff_const.mul hF),
        hL2_smul (1 / Real.sqrt γ) _ hF, hL2_smul (1 / γ) _ hF₀]
    have hd1 := hψ₀.differentiable two_ne_zero x
    have hd2 := hF.differentiable two_ne_zero x
    have hd3 := hF₀.differentiable two_ne_zero x
    have hd4 := hadv_diff _ hψ₀ x
    have hd5 := hadv_diff _ hF x
    have hL_ans : ∀ z : ℝ, L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x =
        (L (fun y ↦ ψ₀ y t) x + L (fun y ↦ F y t) x / Real.sqrt γ +
          L (fun y ↦ F₀ y t) x / γ) +
        ((-g * L (L (fun y ↦ ψ₀ y t)) x) / Real.sqrt γ -
          (g * L (L (fun y ↦ F y t)) x) / γ) * z +
        (L (fun y ↦ F₂ y t) x / γ) * (4 * z ^ 2 - 2) := by
      intro z
      let g₁ : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun y ↦ (ψ₀ y t + (1 / Real.sqrt γ) * F y t) + (1 / γ) * F₀ y t
      let g₂ : EuclideanSpace ℝ (Fin d) → ℝ :=
        fun y ↦ (z * (-g / Real.sqrt γ)) * L (fun w ↦ ψ₀ w t) y +
          (z * (-g / γ)) * L (fun w ↦ F w t) y
      let g₃ : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ((4 * z ^ 2 - 2) / γ) * F₂ y t
      have hg₁ : DifferentiableAt ℝ g₁ x :=
        (hd1.add (hd2.const_mul (1 / Real.sqrt γ))).add (hd3.const_mul (1 / γ))
      have hg₂ : DifferentiableAt ℝ g₂ x :=
        (hd4.const_mul (z * (-g / Real.sqrt γ))).add (hd5.const_mul (z * (-g / γ)))
      have hg₃ : DifferentiableAt ℝ g₃ x := hF₂.const_mul ((4 * z ^ 2 - 2) / γ)
      have heq_y : (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) =
          fun y ↦ (g₁ y + g₂ y) + g₃ y := by
        ext y; rw [ouAsymptoticAnsatz_apply]; dsimp [g₁, g₂, g₃, L]; ring
      rw [show L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x =
          L (fun y ↦ (g₁ y + g₂ y) + g₃ y) x from congrArg (fun h ↦ L h x) heq_y]
      have ha1 : L (fun y ↦ (g₁ y + g₂ y) + g₃ y) x = L (fun y ↦ g₁ y + g₂ y) x + L g₃ x :=
        advectionOp_add (fun y ↦ v y t) (hg₁.add hg₂) hg₃
      have ha2 : L (fun y ↦ g₁ y + g₂ y) x = L g₁ x + L g₂ x :=
        advectionOp_add (fun y ↦ v y t) hg₁ hg₂
      have hLg₁ : L g₁ x = L (fun y ↦ ψ₀ y t) x + (1 / Real.sqrt γ) * L (fun y ↦ F y t) x +
          (1 / γ) * L (fun y ↦ F₀ y t) x := by
        have hg₁_a : L (fun y ↦ (ψ₀ y t + (1 / Real.sqrt γ) * F y t) + (1 / γ) * F₀ y t) x =
            L (fun y ↦ ψ₀ y t + (1 / Real.sqrt γ) * F y t) x +
              L (fun y ↦ (1 / γ) * F₀ y t) x :=
          advectionOp_add _ (hd1.add (hd2.const_mul (1 / Real.sqrt γ)))
            (hd3.const_mul (1 / γ))
        have hg₁_b : L (fun y ↦ ψ₀ y t + (1 / Real.sqrt γ) * F y t) x =
            L (fun y ↦ ψ₀ y t) x + L (fun y ↦ (1 / Real.sqrt γ) * F y t) x :=
          advectionOp_add _ hd1 (hd2.const_mul (1 / Real.sqrt γ))
        have hg₁_c : L (fun y ↦ (1 / Real.sqrt γ) * F y t) x =
            (1 / Real.sqrt γ) * L (fun y ↦ F y t) x :=
          advectionOp_const_mul _ (1 / Real.sqrt γ) hd2
        have hg₁_d : L (fun y ↦ (1 / γ) * F₀ y t) x = (1 / γ) * L (fun y ↦ F₀ y t) x :=
          advectionOp_const_mul _ (1 / γ) hd3
        change L (fun y ↦ (ψ₀ y t + (1 / Real.sqrt γ) * F y t) + (1 / γ) * F₀ y t) x = _
        rw [hg₁_a, hg₁_b, hg₁_c, hg₁_d]
      have hLg₂ : L g₂ x = (z * (-g / Real.sqrt γ)) * L (L (fun y ↦ ψ₀ y t)) x +
          (z * (-g / γ)) * L (L (fun y ↦ F y t)) x := by
        have hg₂_a : L (fun y ↦ (z * (-g / Real.sqrt γ)) * L (fun w ↦ ψ₀ w t) y +
              (z * (-g / γ)) * L (fun w ↦ F w t) y) x =
            L (fun y ↦ (z * (-g / Real.sqrt γ)) * L (fun w ↦ ψ₀ w t) y) x +
              L (fun y ↦ (z * (-g / γ)) * L (fun w ↦ F w t) y) x :=
          advectionOp_add _ (hd4.const_mul (z * (-g / Real.sqrt γ)))
            (hd5.const_mul (z * (-g / γ)))
        have hg₂_b : L (fun y ↦ (z * (-g / Real.sqrt γ)) * L (fun w ↦ ψ₀ w t) y) x =
            (z * (-g / Real.sqrt γ)) * L (L (fun w ↦ ψ₀ w t)) x :=
          advectionOp_const_mul _ (z * (-g / Real.sqrt γ)) hd4
        have hg₂_c : L (fun y ↦ (z * (-g / γ)) * L (fun w ↦ F w t) y) x =
            (z * (-g / γ)) * L (L (fun w ↦ F w t)) x :=
          advectionOp_const_mul _ (z * (-g / γ)) hd5
        change L (fun y ↦ (z * (-g / Real.sqrt γ)) * L (fun w ↦ ψ₀ w t) y +
              (z * (-g / γ)) * L (fun w ↦ F w t) y) x = _
        rw [hg₂_a, hg₂_b, hg₂_c]
      have hLg₃ : L g₃ x = ((4 * z ^ 2 - 2) / γ) * L (fun y ↦ F₂ y t) x := by
        dsimp [g₃]; exact advectionOp_const_mul _ ((4 * z ^ 2 - 2) / γ) hF₂
      rw [ha1, ha2, hLg₁, hLg₂, hLg₃]
      ring
    have hi_flux_ans : Integrable (fun z : ℝ ↦
        g * Real.sqrt γ * z * L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x *
          Real.exp (-z ^ 2)) := by
      let q : Polynomial ℝ :=
        Polynomial.X *
          (Polynomial.C (g * Real.sqrt γ) *
            (Polynomial.C (L (fun y ↦ ψ₀ y t) x + L (fun y ↦ F y t) x / Real.sqrt γ +
                L (fun y ↦ F₀ y t) x / γ) +
              Polynomial.C ((-g * L (L (fun y ↦ ψ₀ y t)) x) / Real.sqrt γ -
                (g * L (L (fun y ↦ F y t)) x) / γ) * Polynomial.X +
              Polynomial.C (L (fun y ↦ F₂ y t) x / γ) * (4 * Polynomial.X ^ 2 - 2)))
      refine (TauCeti.integrable_eval_mul_exp_neg_sq q).congr (ae_of_all _ fun z ↦ ?_)
      simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
      rw [hL_ans z]; ring
    have hflux_split :
        (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ, g * Real.sqrt γ * z *
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) x *
            Real.exp (-z ^ 2)) =
        (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ, g * Real.sqrt γ * z *
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x * Real.exp (-z ^ 2)) +
        ((1 / Real.sqrt Real.pi) * g * Real.sqrt γ) *
          (∫ z : ℝ, z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2)) := by
      have hfn : (fun z : ℝ ↦ g * Real.sqrt γ * z *
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) x *
            Real.exp (-z ^ 2)) =
          (fun z ↦ g * Real.sqrt γ * z *
              L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x * Real.exp (-z ^ 2)) +
            (fun z ↦ (g * Real.sqrt γ) * (z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2))) := by
        ext z; dsimp
        have hd_ans :
            DifferentiableAt ℝ (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x := by
          have h1 : DifferentiableAt ℝ (fun y ↦ -g * z * L (fun w ↦ ψ₀ w t) y + F y t) x :=
            (hd4.const_mul (-g * z)).add hd2
          have hd_t1 : DifferentiableAt ℝ (fun y ↦
              (-g * z * L (fun w ↦ ψ₀ w t) y + F y t) * (Real.sqrt γ)⁻¹) x :=
            h1.mul_const (Real.sqrt γ)⁻¹
          have h2 : DifferentiableAt ℝ (fun y ↦
              (4 * z ^ 2 - 2) * F₂ y t + F₀ y t - g * z * L (fun w ↦ F w t) y) x :=
            ((hF₂.const_mul (4 * z ^ 2 - 2)).add hd3).sub (hd5.const_mul (g * z))
          have hd_t2 : DifferentiableAt ℝ (fun y ↦
              ((4 * z ^ 2 - 2) * F₂ y t + F₀ y t - g * z * L (fun w ↦ F w t) y) * γ⁻¹) x :=
            h2.mul_const γ⁻¹
          have heq_sum : (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) =
              fun y ↦ ψ₀ y t + (-g * z * L (fun w ↦ ψ₀ w t) y + F y t) * (Real.sqrt γ)⁻¹ +
                ((4 * z ^ 2 - 2) * F₂ y t + F₀ y t - g * z * L (fun w ↦ F w t) y) * γ⁻¹ := by
            ext y; simp [ouAsymptoticAnsatz_apply, L, div_eq_mul_inv]
          rw [heq_sum]
          exact (hd1.add hd_t1).add hd_t2
        have haddL : L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) x =
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x +
              L (fun y ↦ R γ y z t) x :=
          advectionOp_add (fun y ↦ v y t) hd_ans (hRdiff z)
        change g * Real.sqrt γ * z *
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) x *
            Real.exp (-z ^ 2) =
          g * Real.sqrt γ * z *
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x * Real.exp (-z ^ 2) +
            g * Real.sqrt γ * (z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2))
        rw [haddL]
        ring
      have hi_add := integral_add hi_flux_ans (hRfi.const_mul (g * Real.sqrt γ))
      rw [hfn]
      change (1 / Real.sqrt Real.pi) *
          (∫ z : ℝ,
            g * Real.sqrt γ * z * L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t) x *
              Real.exp (-z ^ 2) +
            g * Real.sqrt γ * (z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2))) = _
      rw [hi_add, integral_const_mul]
      ring
    have hflux_ans := ouProjectedFlux_ouAsymptoticAnsatz g hγ hψ₀ hF hd3 hF₂ hv
    have hp' : deriv (fun s ↦ Ψ_γ γ x s) t - κ * (Δ (fun y ↦ Ψ_γ γ y t)) x =
        -((1 / Real.sqrt Real.pi) *
          ∫ z : ℝ, g * Real.sqrt γ * z *
            L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) x *
            Real.exp (-z ^ 2)) := by
      dsimp [Ψ_γ, L] at hp ⊢
      linarith
    calc deriv (fun s ↦ Ψ_γ γ x s) t - (g ^ 2 / 2) * L (L (fun y ↦ Ψ_γ γ y t)) x -
          κ * (Δ (fun y ↦ Ψ_γ γ y t)) x
        = (deriv (fun s ↦ Ψ_γ γ x s) t - κ * (Δ (fun y ↦ Ψ_γ γ y t)) x) -
            (g ^ 2 / 2) * L (L (fun y ↦ Ψ_γ γ y t)) x := by ring
      _ = -((1 / Real.sqrt Real.pi) *
            ∫ z : ℝ, g * Real.sqrt γ * z *
              L (fun y ↦ ouAsymptoticAnsatz ψ₀ F F₀ F₂ v g γ y z t + R γ y z t) x *
              Real.exp (-z ^ 2)) -
            (g ^ 2 / 2) * L (L (fun y ↦ Ψ_γ γ y t)) x := by rw [hp']
      _ = _ := by
          rw [hflux_split]
          dsimp [L] at hflux_ans hL2_Ψ ⊢
          rw [hflux_ans, hL2_Ψ, inv_eq_one_div γ]
          ring
  have hterm1 : (fun γ : ℝ ↦ -((1 / Real.sqrt Real.pi) * g * Real.sqrt γ) *
        (∫ z : ℝ, z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2)))
      =O[atTop] (fun γ : ℝ ↦ γ⁻¹) := by
    have hsqrt_o : (fun γ : ℝ ↦ Real.sqrt γ) =O[atTop] (fun γ : ℝ ↦ γ ^ (1 / 2 : ℝ)) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
      rw [one_mul, Real.sqrt_eq_rpow]
    have hprod := (hsqrt_o.const_mul_left (-((1 / Real.sqrt Real.pi) * g))).mul hR_flux_bigO
    have hprod' : (fun γ : ℝ ↦ -((1 / Real.sqrt Real.pi) * g * Real.sqrt γ) *
          ∫ z : ℝ, z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2))
        =O[atTop] (fun γ : ℝ ↦ γ ^ (1 / 2 : ℝ) * γ ^ (-3 / 2 : ℝ)) := by
      refine hprod.congr_left fun γ ↦ ?_
      dsimp [L]; ring
    refine hprod'.trans (IsBigO.of_bound 1 ?_)
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with γ (hγ : 0 < γ)
    rw [one_mul, ← Real.rpow_add hγ, show (1 / 2 : ℝ) + (-3 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one]
  have hterm2 : (fun γ : ℝ ↦ ((g ^ 2 / 2) * L (L (fun y ↦ F₀ y t)) x) * γ⁻¹)
      =O[atTop] (fun γ : ℝ ↦ γ⁻¹) :=
    (isBigO_refl (fun γ : ℝ ↦ γ⁻¹) atTop).const_mul_left _
  have hterm3 : (fun γ : ℝ ↦ (g ^ 2 / 2) * L (L (fun y ↦ ouGaussianAvg (R γ) y t)) x)
      =O[atTop] (fun γ : ℝ ↦ γ⁻¹) := by
    refine (hR_L2_bigO.const_mul_left (g ^ 2 / 2)).trans (IsBigO.of_bound 1 ?_)
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with γ (hγ : 1 ≤ γ)
    have hγ_pos : 0 < γ := zero_lt_one.trans_le hγ
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hγ_pos _), abs_of_pos (inv_pos.mpr hγ_pos),
      ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hγ (by norm_num)
  have hsum_inv : (fun γ : ℝ ↦
        -((1 / Real.sqrt Real.pi) * g * Real.sqrt γ) *
            (∫ z : ℝ, z * L (fun y ↦ R γ y z t) x * Real.exp (-z ^ 2)) -
          ((g ^ 2 / 2) * L (L (fun y ↦ F₀ y t)) x) * γ⁻¹ -
          (g ^ 2 / 2) * L (L (fun y ↦ ouGaussianAvg (R γ) y t)) x)
      =O[atTop] (fun γ : ℝ ↦ γ⁻¹) :=
    (hterm1.sub hterm2).sub hterm3
  exact (hsum_inv.congr' (EventuallyEq.symm hres_eq) EventuallyEq.rfl).trans
    inv_isBigO_rpow_neg_half

/-- **Recovery of `whiteNoiseMomentOp` in the $\gamma \to \infty$ Limit**: if the effective PDE
residual of $\Psi_\gamma$ is $O(\gamma^{-1/2})$ and the time derivative, Laplacian, and squared
advection of $\Psi_\gamma$ converge pointwise to those of $\psi_0$ as $\gamma \to \infty$, then
$\psi_0$ satisfies the white-noise moment-closure equation at $(x, t)$. -/
theorem solvesWhiteNoiseMoment_of_ouAsymptoticLimit {d : ℕ} (κ g : ℝ)
    {ψ₀ : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {Ψ_γ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hres : (fun γ : ℝ ↦
        deriv (fun s ↦ Ψ_γ γ x s) t -
          (g ^ 2 / 2) *
            advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ Ψ_γ γ y t)) x -
          κ * (Δ (fun y ↦ Ψ_γ γ y t)) x)
      =O[atTop] (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)))
    (hdt : Tendsto (fun γ : ℝ ↦ deriv (fun s ↦ Ψ_γ γ x s) t) atTop
      (𝓝 (deriv (fun s ↦ ψ₀ x s) t)))
    (hL2 : Tendsto (fun γ : ℝ ↦
        advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ Ψ_γ γ y t)) x) atTop
      (𝓝 (advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x)))
    (hΔ : Tendsto (fun γ : ℝ ↦ (Δ (fun y ↦ Ψ_γ γ y t)) x) atTop
      (𝓝 ((Δ (fun y ↦ ψ₀ y t)) x))) :
    deriv (fun s ↦ ψ₀ x s) t = whiteNoiseMomentOp κ g (fun y ↦ v y t) (fun y ↦ ψ₀ y t) x := by
  have hrpow0 : Tendsto (fun γ : ℝ ↦ γ ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hres0 : Tendsto (fun γ : ℝ ↦
      deriv (fun s ↦ Ψ_γ γ x s) t -
        (g ^ 2 / 2) *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ Ψ_γ γ y t)) x -
        κ * (Δ (fun y ↦ Ψ_γ γ y t)) x) atTop (𝓝 0) :=
    hres.trans_tendsto hrpow0
  have hres_lim : Tendsto (fun γ : ℝ ↦
      deriv (fun s ↦ Ψ_γ γ x s) t -
        (g ^ 2 / 2) *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ Ψ_γ γ y t)) x -
        κ * (Δ (fun y ↦ Ψ_γ γ y t)) x) atTop
      (𝓝 (deriv (fun s ↦ ψ₀ x s) t -
        (g ^ 2 / 2) *
          advectionOp (fun y ↦ v y t) (advectionOp (fun y ↦ v y t) (fun y ↦ ψ₀ y t)) x -
        κ * (Δ (fun y ↦ ψ₀ y t)) x)) :=
    (hdt.sub (hL2.const_mul (g ^ 2 / 2))).sub (hΔ.const_mul κ)
  have heq0 := tendsto_nhds_unique hres_lim hres0
  rw [whiteNoiseMomentOp_apply]
  linarith

end Papers.arxiv_2202_11223
