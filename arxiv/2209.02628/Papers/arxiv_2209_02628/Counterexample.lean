module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liwei Lu, Zhijun Zeng, Yan Jiang, Yi Zhu,
   Pipi Hu, "Weak Collocation Regression method: fast reveal hidden stochastic dynamics from
   high-dimensional aggregate data", arXiv:2209.02628, https://arxiv.org/abs/2209.02628, DOI:
   https://doi.org/10.1016/j.jcp.2024.112799. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02628.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.BDF

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Non-Vacuity Witness and Counterexample to the Literal Theorem 1

Concrete one-dimensional Brownian motion diffusion $dX_t = \sqrt{2}\,dW_t$ with initial law
$X_0 \sim \mathcal{N}(0, 1)$, constant dictionary $\Lambda = \{1\}$, two Gaussian collocation
test functions centered at $\rho_0 = 0$ and $\rho_1 = 3$, and the $\mathrm{BDF}1$ multistep
scheme.

This module proves two main results under standard Lean axioms:

1. **Non-vacuity of Assumption 1** (`brownian_wcr_assumptions_hold`): all five hypotheses of
   Assumption 1 hold simultaneously, the Fokker-Planck weak residual vanishes identically,
   and the population matrix $\overline{\mathbf{A}}$ has full column rank with finite
   $\|\overline{\mathbf{A}}^\dagger\|_\infty$.
2. **Counterexample to the literal Theorem 1** (`theorem_w_literal_counterexample`,
   `theorem_w_no_finite_bound`): without an additional bound on the random empirical
   pseudoinverse $\mathbf{A}^\dagger$, for every sample size $N \ge 1$ and every time step
   $\Delta t > 0$, the exact Lebesgue expectation of $\|\hat{\boldsymbol{\zeta}} -
   \boldsymbol{\zeta}^\star\|_\infty$ is $+\infty$.
-/

public section

namespace Papers.arxiv_2209_02628

open MeasureTheory ProbabilityTheory LinearMultistep Filter Topology Set
open scoped BigOperators NNReal ENNReal Matrix Matrix.Norms.Operator

/-! ### 1. Concrete 1D Brownian Motion WCR Setup -/

/-- Constant one-element dictionary $\Lambda_0(x) = 1$ on $\mathbb{R}^1$. -/
def ceBasis : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ ↦ 1
lemma ceBasis_def : ceBasis = fun _ _ ↦ 1 := by rfl
@[simp] lemma ceBasis_apply (j : Fin 1) (x : Fin 1 → ℝ) : ceBasis j x = 1 := by rfl
/-- Zero drift $\mu(x, t) = 0$ of standard 1D Brownian motion. -/
def ceMu : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 0
lemma ceMu_def : ceMu = fun _ _ _ ↦ 0 := by rfl
@[simp] lemma ceMu_apply (x : Fin 1 → ℝ) (t : ℝ) (i : Fin 1) : ceMu x t i = 0 := by rfl
/-- Constant diffusion coefficient $\sigma(x, t) = \sqrt{2}$ on $\mathbb{R}^1$. -/
noncomputable def ceSigma : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
  fun _ _ ↦ Matrix.of fun _ _ ↦ Real.sqrt 2
lemma ceSigma_def : ceSigma = fun _ _ ↦ Matrix.of fun _ _ ↦ Real.sqrt 2 := by rfl
@[simp] lemma ceSigma_apply (x : Fin 1 → ℝ) (t : ℝ) (i j : Fin 1) :
    ceSigma x t i j = Real.sqrt 2 := by rfl
/-- Diffusion matrix $D = \frac{1}{2}\sigma\sigma^T \equiv 1$. -/
noncomputable def ceD : (Fin 1 → ℝ) → ℝ → Matrix (Fin 1) (Fin 1) ℝ := diffusionOfSigma ceSigma
lemma ceD_def : ceD = diffusionOfSigma ceSigma := by rfl
@[simp] lemma ceD_apply (x : Fin 1 → ℝ) (t : ℝ) (i j : Fin 1) : ceD x t i j = 1 := by
  rw [ceD_def, diffusionOfSigma_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ceSigma_apply]
  rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
/-- True flattened coefficient vector $\boldsymbol{\zeta}^\star = (0, 1)$. -/
def ceZetaStar : CoeffIdx 1 1 → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1
lemma ceZetaStar_def :
    ceZetaStar = fun c ↦ match c with | Sum.inl _ => 0 | Sum.inr _ => 1 := by rfl
@[simp] lemma ceZetaStar_inl (p : Fin 1 × Fin 1) : ceZetaStar (Sum.inl p) = 0 := by rfl
@[simp] lemma ceZetaStar_inr (p : Fin 1 × Fin 1 × Fin 1) : ceZetaStar (Sum.inr p) = 1 := by rfl
/-- Exact marginal density $p(x, t) = \mathcal{N}(0, 1 + 2t)(x_0)$ of $X_t$. -/
noncomputable def ceDensity (x : Fin 1 → ℝ) (t : ℝ) : ℝ :=
  gaussianPDFReal 0 (Real.toNNReal (1 + 2 * t)) (x 0)
lemma ceDensity_def :
    ceDensity = fun x t ↦ gaussianPDFReal 0 (Real.toNNReal (1 + 2 * t)) (x 0) := by rfl
@[simp] lemma ceDensity_apply (x : Fin 1 → ℝ) (t : ℝ) :
    ceDensity x t = gaussianPDFReal 0 (Real.toNNReal (1 + 2 * t)) (x 0) := by rfl
/-- Collocation centers $\rho_0 = 0$ and $\rho_1 = 3$. -/
def ceRho : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 3]
lemma ceRho_def : ceRho = ![fun _ ↦ 0, fun _ ↦ 3] := by rfl
@[simp] lemma ceRho_zero (i : Fin 1) : ceRho 0 i = 0 := by rfl
@[simp] lemma ceRho_one (i : Fin 1) : ceRho 1 i = 3 := by rfl
/-- Unit Gaussian widths $\gamma_m \equiv 1$. -/
def ceGamma : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
lemma ceGamma_def : ceGamma = fun _ _ ↦ 1 := by rfl
@[simp] lemma ceGamma_apply (m : Fin 2) (i : Fin 1) : ceGamma m i = 1 := by rfl
/-- Two 1D Gaussian collocation test functions $\psi_0, \psi_1$. -/
noncomputable def cePsi (m : Fin 2) : (Fin 1 → ℝ) → ℝ := gaussianKernel (ceRho m) (ceGamma m)
lemma cePsi_def (m : Fin 2) : cePsi m = gaussianKernel (ceRho m) (ceGamma m) := by rfl
@[simp] lemma cePsi_apply (m : Fin 2) (x : Fin 1 → ℝ) :
    cePsi m x = gaussianKernel (ceRho m) (ceGamma m) x := by rfl
/-- Population WCR stacked matrix $\overline{\mathbf{A}}$ for $\mathrm{BDF}1$ at times
$t_0 = 0, t_1 = \Delta t$. -/
noncomputable def cePopA (Δt : ℝ) : Matrix (Fin 2 × Fin 1) (CoeffIdx 1 1) ℝ :=
  popStackedMatrix bdf1 ceBasis ceDensity ![0, Δt] cePsi
lemma cePopA_def (Δt : ℝ) :
    cePopA Δt = popStackedMatrix bdf1 ceBasis ceDensity ![0, Δt] cePsi := by rfl
@[simp] lemma cePopA_apply (Δt : ℝ) (r : Fin 2 × Fin 1) (col : CoeffIdx 1 1) :
    cePopA Δt r col = popStackedMatrix bdf1 ceBasis ceDensity ![0, Δt] cePsi r col := by rfl

/-! ### 2. Smoothness, Heat Equation, and Weak Fokker-Planck Residual -/

private noncomputable def cePhi1D (c z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * (z - c) ^ 2)
private lemma cePhi1D_pos (c z : ℝ) : 0 < cePhi1D c z := by unfold cePhi1D; positivity
private lemma cePsi_eq_cePhi1D (m : Fin 2) (x : Fin 1 → ℝ) :
    cePsi m x = cePhi1D (ceRho m 0) (x 0) := by
  rw [cePsi_apply, gaussianKernel_apply, cePhi1D]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, ceGamma_apply,
    one_mul, div_one, one_div]
private lemma hasDerivAt_cePhi1D (c z : ℝ) :
    HasDerivAt (cePhi1D c) (-(z - c) * cePhi1D c z) z := by
  unfold cePhi1D
  have hsq : HasDerivAt (fun u : ℝ ↦ (u - c) ^ 2) (2 * (z - c)) z := by
    have h := (hasDerivAt_pow 2 (z - c)).comp z ((hasDerivAt_id z).sub_const c)
    simpa [Function.comp_def, pow_one, mul_one] using h
  have h1 : HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * (u - c) ^ 2) (-(z - c)) z := by
    convert hsq.const_mul (-(1 / 2 : ℝ)) using 1; ring
  convert (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹ using 1; ring
private lemma hasDerivAt_cePhi1D_deriv (c z : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(u - c) * cePhi1D c u) (((z - c) ^ 2 - 1) * cePhi1D c z) z := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -(u - c)) (-1) z := ((hasDerivAt_id z).sub_const c).neg
  convert h1.mul (hasDerivAt_cePhi1D c z) using 1; ring
private lemma coordPartial_comp_eval0 (g : ℝ → ℝ) (x : Fin 1 → ℝ) :
    coordPartial (0 : Fin 1) (fun y : Fin 1 → ℝ ↦ g (y 0)) x = deriv g (x 0) := by
  rw [coordPartial_eq_deriv_update]; simp only [Function.update_self]
private lemma coordPartial_cePsi (m : Fin 2) (x : Fin 1 → ℝ) :
    coordPartial 0 (cePsi m) x = -(x 0 - ceRho m 0) * cePhi1D (ceRho m 0) (x 0) := by
  have hfun : cePsi m = fun y : Fin 1 → ℝ ↦ cePhi1D (ceRho m 0) (y 0) :=
    funext (cePsi_eq_cePhi1D m)
  rw [hfun, coordPartial_comp_eval0 (cePhi1D (ceRho m 0))]
  exact (hasDerivAt_cePhi1D (ceRho m 0) (x 0)).deriv
private lemma coordPartial_coordPartial_cePsi (m : Fin 2) (x : Fin 1 → ℝ) :
    coordPartial 0 (coordPartial 0 (cePsi m)) x =
      ((x 0 - ceRho m 0) ^ 2 - 1) * cePhi1D (ceRho m 0) (x 0) := by
  have hfun : coordPartial 0 (cePsi m) =
      fun y : Fin 1 → ℝ ↦ -(y 0 - ceRho m 0) * cePhi1D (ceRho m 0) (y 0) :=
    funext (coordPartial_cePsi m)
  rw [hfun, coordPartial_comp_eval0 (fun u ↦ -(u - ceRho m 0) * cePhi1D (ceRho m 0) u)]
  exact (hasDerivAt_cePhi1D_deriv (ceRho m 0) (x 0)).deriv
private lemma integral_fin1_eq (g : ℝ → ℝ) :
    (∫ x : Fin 1 → ℝ, g (x 0)) = ∫ z : ℝ, g z :=
  (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' g
private lemma integrable_fin1_iff (g : ℝ → ℝ) :
    Integrable (fun x : Fin 1 → ℝ ↦ g (x 0)) volume ↔ Integrable g volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
/-- For every $t \ge 0$, `ceDensity` is a nonnegative probability density on $\mathbb{R}^1$. -/
theorem ceDensity_integral_eq_one {t : ℝ} (ht : 0 ≤ t) :
    (∀ x : Fin 1 → ℝ, 0 ≤ ceDensity x t) ∧ ∫ x : Fin 1 → ℝ, ceDensity x t = 1 := by
  have hv_ne : Real.toNNReal (1 + 2 * t) ≠ 0 := by
    intro h; have : (Real.toNNReal (1 + 2 * t) : ℝ) = 0 := by simp [h]
    rw [Real.coe_toNNReal _ (by linarith)] at this; linarith
  refine ⟨fun x ↦ gaussianPDFReal_nonneg _ _ _, ?_⟩
  simp only [ceDensity_apply]
  rw [integral_fin1_eq (gaussianPDFReal 0 (Real.toNNReal (1 + 2 * t)))]
  exact integral_gaussianPDFReal_eq_one 0 hv_ne
private noncomputable def ceDensityRaw (z s : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹ * Real.exp (-z ^ 2 / (2 * (1 + 2 * s)))
private noncomputable def ceDensityDt1 (z s : ℝ) : ℝ :=
  (z ^ 2 / (1 + 2 * s) ^ 2 - (1 + 2 * s)⁻¹) * ceDensityRaw z s
private noncomputable def ceDensityDt2 (z s : ℝ) : ℝ :=
  (z ^ 4 / (1 + 2 * s) ^ 4 - 6 * z ^ 2 / (1 + 2 * s) ^ 3 + 3 / (1 + 2 * s) ^ 2) *
    ceDensityRaw z s
private lemma ceDensity_eq_raw {x : Fin 1 → ℝ} {s : ℝ} (hs : -1 / 2 < s) :
    ceDensity x s = ceDensityRaw (x 0) s := by
  rw [ceDensity_apply, gaussianPDFReal_def, ceDensityRaw, Real.coe_toNNReal _ (by linarith)]
  simp only [sub_zero]

private lemma hasDerivAt_ceDensityRaw (z : ℝ) {s : ℝ} (hs : -1 / 2 < s) :
    HasDerivAt (ceDensityRaw z) (ceDensityDt1 z s) s := by
  have hv : 0 < 1 + 2 * s := by linarith
  have hh_pos : 0 < 2 * Real.pi * (1 + 2 * s) := by positivity
  have hv_deriv : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
  have hh_deriv : HasDerivAt (fun u : ℝ ↦ 2 * Real.pi * (1 + 2 * u)) (4 * Real.pi) s := by
    convert hv_deriv.const_mul (2 * Real.pi) using 1; ring
  have hsqrt_ne : Real.sqrt (2 * Real.pi * (1 + 2 * s)) ≠ 0 := (Real.sqrt_pos.mpr hh_pos).ne'
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (2 * Real.pi * (1 + 2 * u)))
      (1 / (2 * Real.sqrt (2 * Real.pi * (1 + 2 * s))) * (4 * Real.pi)) s :=
    (Real.hasDerivAt_sqrt hh_pos.ne').comp s hh_deriv
  have hinv : HasDerivAt (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi * (1 + 2 * u)))⁻¹)
      (-(1 + 2 * s)⁻¹ * (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹) s := by
    convert hsqrt.inv hsqrt_ne using 1
    have hsq : Real.sqrt (2 * Real.pi * (1 + 2 * s)) ^ 2 = 2 * Real.pi * (1 + 2 * s) :=
      Real.sq_sqrt hh_pos.le
    field_simp [hsqrt_ne, hv.ne', Real.pi_ne_zero]
    rw [show 2 * (1 + 2 * s) * Real.pi = 2 * Real.pi * (1 + 2 * s) by ring, hsq]; ring
  have harg : HasDerivAt (fun u : ℝ ↦ -z ^ 2 / (2 * (1 + 2 * u)))
      (z ^ 2 / (1 + 2 * s) ^ 2) s := by
    have hden : HasDerivAt (fun u : ℝ ↦ 2 * (1 + 2 * u)) 4 s := by
      convert hv_deriv.const_mul 2 using 1; ring
    convert (hasDerivAt_const s (-z ^ 2)).div hden (by positivity) using 1
    field_simp [hv.ne']; ring
  unfold ceDensityRaw ceDensityDt1
  convert hinv.mul harg.exp using 1
  unfold ceDensityRaw; ring

private lemma hasDerivAt_ceDensityDt1 (z : ℝ) {s : ℝ} (hs : -1 / 2 < s) :
    HasDerivAt (ceDensityDt1 z) (ceDensityDt2 z s) s := by
  have hv : 0 < 1 + 2 * s := by linarith
  have hv_deriv : HasDerivAt (fun u : ℝ ↦ 1 + 2 * u) 2 s := by
    simpa using ((hasDerivAt_id s).const_mul 2).const_add 1
  have h1 : HasDerivAt (fun u : ℝ ↦ z ^ 2 / (1 + 2 * u) ^ 2)
      (-4 * z ^ 2 / (1 + 2 * s) ^ 3) s := by
    have hsq : HasDerivAt (fun u : ℝ ↦ (1 + 2 * u) ^ 2) (4 * (1 + 2 * s)) s := by
      convert hv_deriv.pow 2 using 1; ring
    convert (hasDerivAt_const s (z ^ 2)).div hsq (by positivity) using 1
    field_simp [hv.ne']; ring
  have h2 : HasDerivAt (fun u : ℝ ↦ (1 + 2 * u)⁻¹) (-2 / (1 + 2 * s) ^ 2) s := by
    convert hv_deriv.inv hv.ne' using 1
  unfold ceDensityDt1 ceDensityDt2
  convert (h1.sub h2).mul (hasDerivAt_ceDensityRaw z hs) using 1
  unfold ceDensityDt1
  simp only [Pi.sub_apply]
  field_simp [hv.ne']; ring

private lemma ceDensity_hasDerivAt (x : Fin 1 → ℝ) {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt (ceDensity x) (ceDensityDt1 (x 0) t) t :=
  (hasDerivAt_ceDensityRaw (x 0) ht).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact ceDensity_eq_raw hs)

private lemma ceDensity_hasDerivAt_deriv (x : Fin 1 → ℝ) {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt (deriv (ceDensity x)) (ceDensityDt2 (x 0) t) t :=
  (hasDerivAt_ceDensityDt1 (x 0) ht).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds ht] with s hs; exact (ceDensity_hasDerivAt x hs).deriv)

private lemma exp_neg_sq_bounds (u : ℝ) :
    Real.exp (-u ^ 2 / 2) ≤ 1 ∧ u ^ 2 * Real.exp (-u ^ 2 / 2) ≤ 2 ∧
      u ^ 4 * Real.exp (-u ^ 2 / 2) ≤ 8 := by
  set y : ℝ := u ^ 2 / 2 with hy_def
  have hy : 0 ≤ y := by rw [hy_def]; positivity
  have hsum : ∑ k ∈ Finset.range 3, y ^ k / (Nat.factorial k : ℝ) ≤ Real.exp y :=
    Real.sum_le_exp_of_nonneg hy 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial, Nat.cast_one, pow_zero, pow_one, div_one] at hsum
  norm_num at hsum
  have hneg : Real.exp (-u ^ 2 / 2) = (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; rw [hy_def]; ring
  have hpos : 0 < Real.exp y := Real.exp_pos y
  refine ⟨?_, ?_, ?_⟩
  · rw [hneg]; exact inv_le_one_of_one_le₀ (by linarith [hy, sq_nonneg y])
  · rw [hneg, show u ^ 2 = 2 * y by rw [hy_def]; ring, mul_assoc, ← div_eq_mul_inv]
    linarith [(div_le_one hpos).mpr (by linarith [hy, sq_nonneg y] : y ≤ Real.exp y)]
  · rw [hneg, show u ^ 4 = 8 * (y ^ 2 / 2) by rw [hy_def]; ring, mul_assoc, ← div_eq_mul_inv]
    linarith [(div_le_one hpos).mpr (by linarith [hy] : y ^ 2 / 2 ≤ Real.exp y)]

private lemma inv_sqrt_two_pi_mul_le_one {v : ℝ} (hv : (1 / 2 : ℝ) ≤ v) :
    (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ 1 := by
  have hpi : (1 : ℝ) ≤ 2 * Real.pi * v := by nlinarith [Real.two_le_pi]
  exact inv_le_one_of_one_le₀ (by simpa using Real.sqrt_le_sqrt hpi)

private lemma abs_ceDensityDt1_le (z : ℝ) {s : ℝ} (hs : -1 / 4 ≤ s) :
    |ceDensityDt1 z s| ≤ 12 := by
  set v : ℝ := 1 + 2 * s with hv_def
  have hv : (1 / 2 : ℝ) ≤ v := by rw [hv_def]; linarith
  have hv_pos : 0 < v := by linarith
  set u : ℝ := z / Real.sqrt v with hu_def
  have hu_sq : u ^ 2 = z ^ 2 / v := by rw [hu_def, div_pow, Real.sq_sqrt hv_pos.le]
  have hinv_le : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ 1 := inv_sqrt_two_pi_mul_le_one hv
  have hexp_eq : Real.exp (-z ^ 2 / (2 * v)) = Real.exp (-u ^ 2 / 2) := by
    congr 1; rw [hu_sq]; field_simp [hv_pos.ne']
  obtain ⟨hb0, hb2, _⟩ := exp_neg_sq_bounds u
  have hdt1 : ceDensityDt1 z s =
      v⁻¹ * (u ^ 2 - 1) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
    rw [ceDensityDt1, ceDensityRaw, ← hv_def, hexp_eq, hu_sq]; field_simp [hv_pos.ne']
  rw [hdt1, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hv_pos),
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  have hv_inv : v⁻¹ ≤ 2 := by rw [inv_le_comm₀ hv_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have habs_u : |u ^ 2 - 1| ≤ u ^ 2 + 1 := by
    have h := abs_sub (u ^ 2) (1 : ℝ)
    rwa [abs_of_nonneg (sq_nonneg u), abs_one] at h
  have hcore : |u ^ 2 - 1| * Real.exp (-u ^ 2 / 2) ≤ 3 := by
    calc |u ^ 2 - 1| * Real.exp (-u ^ 2 / 2)
        ≤ (u ^ 2 + 1) * Real.exp (-u ^ 2 / 2) := by gcongr
      _ = u ^ 2 * Real.exp (-u ^ 2 / 2) + Real.exp (-u ^ 2 / 2) := by ring
      _ ≤ 3 := by linarith
  have hmul : v⁻¹ * (|u ^ 2 - 1| * Real.exp (-u ^ 2 / 2)) ≤ 2 * 3 :=
    mul_le_mul hv_inv hcore (by positivity) (by norm_num)
  calc v⁻¹ * |u ^ 2 - 1| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / 2))
      ≤ v⁻¹ * |u ^ 2 - 1| * (1 * Real.exp (-u ^ 2 / 2)) := by gcongr
    _ = v⁻¹ * (|u ^ 2 - 1| * Real.exp (-u ^ 2 / 2)) := by ring
    _ ≤ 12 := by linarith

private lemma abs_ceDensityDt2_le (z : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    |ceDensityDt2 z s| ≤ 23 := by
  set v : ℝ := 1 + 2 * s with hv_def
  have hv : (1 : ℝ) ≤ v := by rw [hv_def]; linarith
  have hv_pos : 0 < v := by linarith
  set u : ℝ := z / Real.sqrt v with hu_def
  have hu_sq : u ^ 2 = z ^ 2 / v := by rw [hu_def, div_pow, Real.sq_sqrt hv_pos.le]
  have hu_four : u ^ 4 = z ^ 4 / v ^ 2 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu_sq, div_pow]; ring
  have hinv_le : (Real.sqrt (2 * Real.pi * v))⁻¹ ≤ 1 := inv_sqrt_two_pi_mul_le_one (by linarith)
  have hexp_eq : Real.exp (-z ^ 2 / (2 * v)) = Real.exp (-u ^ 2 / 2) := by
    congr 1; rw [hu_sq]; field_simp [hv_pos.ne']
  obtain ⟨hb0, hb2, hb4⟩ := exp_neg_sq_bounds u
  have hdt2 : ceDensityDt2 z s =
      (v ^ 2)⁻¹ * (u ^ 4 - 6 * u ^ 2 + 3) *
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / 2)) := by
    rw [ceDensityDt2, ceDensityRaw, ← hv_def, hexp_eq, hu_four, hu_sq]; field_simp [hv_pos.ne']
  rw [hdt2, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hv_pos)),
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  have hv_inv : (v ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
  have habs_poly : |u ^ 4 - 6 * u ^ 2 + 3| ≤ u ^ 4 + 6 * u ^ 2 + 3 := by
    have h1 := abs_add_le (u ^ 4 - 6 * u ^ 2) 3
    have h2 := abs_sub (u ^ 4) (6 * u ^ 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ u ^ 4),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * u ^ 2)] at h2
    linarith [show |(3 : ℝ)| = 3 by norm_num]
  have hcore : |u ^ 4 - 6 * u ^ 2 + 3| * Real.exp (-u ^ 2 / 2) ≤ 23 := by
    calc |u ^ 4 - 6 * u ^ 2 + 3| * Real.exp (-u ^ 2 / 2)
        ≤ (u ^ 4 + 6 * u ^ 2 + 3) * Real.exp (-u ^ 2 / 2) := by gcongr
      _ = u ^ 4 * Real.exp (-u ^ 2 / 2) + 6 * (u ^ 2 * Real.exp (-u ^ 2 / 2)) +
            3 * Real.exp (-u ^ 2 / 2) := by ring
      _ ≤ 23 := by linarith
  calc (v ^ 2)⁻¹ * |u ^ 4 - 6 * u ^ 2 + 3| *
        ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-u ^ 2 / 2))
      ≤ 1 * |u ^ 4 - 6 * u ^ 2 + 3| * (1 * Real.exp (-u ^ 2 / 2)) := by gcongr
    _ = |u ^ 4 - 6 * u ^ 2 + 3| * Real.exp (-u ^ 2 / 2) := by ring
    _ ≤ 23 := hcore

/-- Time smoothness and uniform boundedness of $\partial_t p$ and $\partial_t^2 p$ on
$\mathbb{R}^1 \times [0, \infty)$ (Assumption 1(2) for $\alpha = 1$). -/
theorem ceDensity_time_derivs_bdd :
    (∀ x : Fin 1 → ℝ, ∀ t : ℝ, 0 ≤ t →
      DifferentiableAt ℝ (ceDensity x) t ∧ DifferentiableAt ℝ (deriv (ceDensity x)) t) ∧
    (∀ x : Fin 1 → ℝ, ∀ t : ℝ, 0 ≤ t → |deriv (ceDensity x) t| ≤ 12) ∧
    (∀ x : Fin 1 → ℝ, ∀ t : ℝ, 0 ≤ t → |deriv (deriv (ceDensity x)) t| ≤ 23) := by
  refine ⟨fun x t ht ↦ ⟨(ceDensity_hasDerivAt x (by linarith)).differentiableAt,
      (ceDensity_hasDerivAt_deriv x (by linarith)).differentiableAt⟩,
    fun x t ht ↦ ?_, fun x t ht ↦ ?_⟩
  · rw [(ceDensity_hasDerivAt x (by linarith)).deriv]; exact abs_ceDensityDt1_le (x 0) (by linarith)
  · rw [(ceDensity_hasDerivAt_deriv x (by linarith)).deriv]; exact abs_ceDensityDt2_le (x 0) ht

private lemma hasDerivAt_ceDensityRaw_x {s : ℝ} (hs : -1 / 2 < s) (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ceDensityRaw w s) (-(z / (1 + 2 * s)) * ceDensityRaw z s) z := by
  have hv : 0 < 1 + 2 * s := by linarith
  have harg : HasDerivAt (fun w : ℝ ↦ -w ^ 2 / (2 * (1 + 2 * s))) (-(z / (1 + 2 * s))) z := by
    have hsq : HasDerivAt (fun w : ℝ ↦ -w ^ 2) (-2 * z) z := by
      convert (hasDerivAt_pow 2 z).neg using 1; ring
    convert hsq.div_const (2 * (1 + 2 * s)) using 1; field_simp [hv.ne']
  unfold ceDensityRaw
  convert (harg.exp).const_mul (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹ using 1; ring

private lemma hasDerivAt_ceDensityRaw_xx {s : ℝ} (hs : -1 / 2 < s) (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ -(w / (1 + 2 * s)) * ceDensityRaw w s) (ceDensityDt1 z s) z := by
  have hv : 0 < 1 + 2 * s := by linarith
  have h1 : HasDerivAt (fun w : ℝ ↦ -(w / (1 + 2 * s))) (-(1 / (1 + 2 * s))) z :=
    ((hasDerivAt_id z).div_const (1 + 2 * s)).neg
  unfold ceDensityDt1
  convert h1.mul (hasDerivAt_ceDensityRaw_x hs z) using 1
  field_simp [hv.ne']; ring

private lemma integrable_poly_mul_cePhi1D (c : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * cePhi1D c z) volume := by
  have hpow : ∀ j : ℕ, Integrable (fun u : ℝ ↦ u ^ j * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
    fun j ↦ by
      have hj : (-1 : ℝ) < (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) j]
      simpa [Real.rpow_natCast, mul_comm] using
        integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2) hj
  have hsub : Integrable (fun u : ℝ ↦ (u + c) ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume := by
    have hexp : ∀ u : ℝ, (u + c) ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
        ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * c ^ (k - j) * (u ^ j * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := by
      intro u; rw [add_pow, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp]
    refine Finset.induction_on (Finset.range (k + 1)) (by simp) fun a s ha ih ↦ ?_
    simp_rw [Finset.sum_insert ha]
    exact ((hpow a).const_mul _).add ih
  have heq : (fun z : ℝ ↦ z ^ k * cePhi1D c z) = fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
      ((z - c + c) ^ k * Real.exp (-(1 / 2 : ℝ) * (z - c) ^ 2)) := by
    ext z; simp only [sub_add_cancel, cePhi1D]; ring
  rw [heq]; exact (hsub.comp_sub_right c).const_mul _

private lemma integrable_poly_ceDensityRaw_cePhi1D {s : ℝ} (hs : 0 ≤ s) (c : ℝ) (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k * ceDensityRaw z s * cePhi1D c z) volume := by
  have hle : ∀ z : ℝ, ceDensityRaw z s ≤ 1 := fun z ↦ by
    have hinv : (Real.sqrt (2 * Real.pi * (1 + 2 * s)))⁻¹ ≤ 1 :=
      inv_sqrt_two_pi_mul_le_one (by linarith)
    have hexp : Real.exp (-z ^ 2 / (2 * (1 + 2 * s))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg z])
        (by linarith))
    unfold ceDensityRaw
    nlinarith [Real.exp_pos (-z ^ 2 / (2 * (1 + 2 * s))),
      inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi * (1 + 2 * s)))]
  refine (integrable_poly_mul_cePhi1D c k).abs.mono'
    (by unfold ceDensityRaw cePhi1D; exact (by fun_prop : Continuous _).aestronglyMeasurable)
    (Eventually.of_forall fun z ↦ ?_)
  have hnn : 0 ≤ ceDensityRaw z s := by unfold ceDensityRaw; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn, abs_mul]
  calc |z ^ k| * ceDensityRaw z s * |cePhi1D c z|
      ≤ |z ^ k| * 1 * |cePhi1D c z| := by gcongr; exact hle z
    _ = |z ^ k| * |cePhi1D c z| := by ring

private lemma integrable_quad_of_eq {s : ℝ} (hs : 0 ≤ s) (c a₂ a₁ a₀ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ z, f z = (a₂ * z ^ 2 + a₁ * z + a₀) * ceDensityRaw z s * cePhi1D c z) :
    Integrable f volume := by
  have heq : f = fun z ↦ a₂ * (z ^ 2 * ceDensityRaw z s * cePhi1D c z) +
      a₁ * (z ^ 1 * ceDensityRaw z s * cePhi1D c z) +
      a₀ * (z ^ 0 * ceDensityRaw z s * cePhi1D c z) := by ext z; rw [hf z]; ring
  rw [heq]
  exact (((integrable_poly_ceDensityRaw_cePhi1D hs c 2).const_mul _).add
    ((integrable_poly_ceDensityRaw_cePhi1D hs c 1).const_mul _)).add
    ((integrable_poly_ceDensityRaw_cePhi1D hs c 0).const_mul _)

private lemma ceDensity_ibp {f f' g g' : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hg : ∀ z, HasDerivAt g (g' z) z)
    (hfg : Integrable (fun z ↦ f z * g z) volume)
    (hf'g : Integrable (fun z ↦ f' z * g z) volume)
    (hfg' : Integrable (fun z ↦ f z * g' z) volume) :
    ∫ z : ℝ, f' z * g z = -∫ z : ℝ, f z * g' z := by
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable
    (fun z ↦ (hf z).mul (hg z)) (hf'g.add hfg') hfg
  rw [integral_add hf'g hfg'] at hzero
  linarith

/-- The continuous-time Fokker-Planck weak residual vanishes identically for $t \ge 0$
on both collocation test functions $\psi_0, \psi_1$. -/
theorem ceDensity_weakResidual_eq_zero (m : Fin 2) {t : ℝ} (ht : 0 ≤ t) :
    weakResidual ceMu ceD ceDensity (cePsi m) t = 0 := by
  rw [weakResidual_apply]
  have hmem : Set.Ioo (-1 / 4 : ℝ) (t + 1) ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
  have hexp_eq : densityExpectation ceDensity (cePsi m) =ᶠ[𝓝 t]
      fun s ↦ ∫ z : ℝ, ceDensityRaw z s * cePhi1D (ceRho m 0) z := by
    filter_upwards [hmem] with s hs
    rw [densityExpectation_apply]
    have h1 : (fun x : Fin 1 → ℝ ↦ ceDensity x s * cePsi m x) =
        fun x ↦ ceDensityRaw (x 0) s * cePhi1D (ceRho m 0) (x 0) := by
      ext x; rw [ceDensity_eq_raw (by linarith [hs.1]), cePsi_eq_cePhi1D]
    rw [h1, integral_fin1_eq (fun z ↦ ceDensityRaw z s * cePhi1D (ceRho m 0) z)]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s z ↦ ceDensityRaw z s * cePhi1D (ceRho m 0) z)
    (F' := fun s z ↦ ceDensityDt1 z s * cePhi1D (ceRho m 0) z)
    (bound := fun z ↦ 12 * cePhi1D (ceRho m 0) z) hmem
    (by filter_upwards [hmem] with s _; exact (by unfold ceDensityRaw cePhi1D; fun_prop :
      Continuous fun z ↦ ceDensityRaw z s * cePhi1D (ceRho m 0) z).aestronglyMeasurable)
    (integrable_quad_of_eq ht (ceRho m 0) 0 0 1 fun z ↦ by ring)
    ((by unfold ceDensityDt1 ceDensityRaw cePhi1D; fun_prop :
      Continuous fun z ↦ ceDensityDt1 z t * cePhi1D (ceRho m 0) z).aestronglyMeasurable)
    (Eventually.of_forall fun z s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cePhi1D_pos _ _)]
      exact mul_le_mul_of_nonneg_right (abs_ceDensityDt1_le z hs.1.le) (cePhi1D_pos _ _).le)
    (by simpa using (integrable_poly_mul_cePhi1D (ceRho m 0) 0).const_mul 12)
    (Eventually.of_forall fun z s hs ↦ (hasDerivAt_ceDensityRaw z (by linarith [hs.1])).mul_const _)
  have hderiv : deriv (densityExpectation ceDensity (cePsi m)) t =
      ∫ z : ℝ, ceDensityDt1 z t * cePhi1D (ceRho m 0) z :=
    (hres.2.congr_of_eventuallyEq hexp_eq).deriv
  have hgen : (∫ x : Fin 1 → ℝ, ceDensity x t * generatorAction ceMu ceD (cePsi m) x t) =
      ∫ z : ℝ, ceDensityRaw z t * (((z - ceRho m 0) ^ 2 - 1) * cePhi1D (ceRho m 0) z) := by
    have h1 : (fun x : Fin 1 → ℝ ↦ ceDensity x t * generatorAction ceMu ceD (cePsi m) x t) =
        fun x ↦ ceDensityRaw (x 0) t *
          (((x 0 - ceRho m 0) ^ 2 - 1) * cePhi1D (ceRho m 0) (x 0)) := by
      ext x; rw [ceDensity_eq_raw (by linarith : -1 / 2 < t)]
      simp [generatorAction_apply, Finset.univ_unique, coordPartial_coordPartial_cePsi]
    rw [h1, integral_fin1_eq
      (fun z ↦ ceDensityRaw z t * (((z - ceRho m 0) ^ 2 - 1) * cePhi1D (ceRho m 0) z))]
  have hibp1 := ceDensity_ibp (hasDerivAt_ceDensityRaw_x (by linarith : -1 / 2 < t))
    (hasDerivAt_cePhi1D_deriv (ceRho m 0))
    (integrable_quad_of_eq ht (ceRho m 0) 0 (-1) (ceRho m 0) fun z ↦ by ring)
    (integrable_quad_of_eq ht (ceRho m 0) (1 + 2 * t)⁻¹ (-(ceRho m 0 / (1 + 2 * t))) 0
      fun z ↦ by ring)
    (integrable_quad_of_eq ht (ceRho m 0) 1 (-2 * ceRho m 0) ((ceRho m 0) ^ 2 - 1) fun z ↦ by ring)
  have hibp2 := ceDensity_ibp (hasDerivAt_ceDensityRaw_xx (by linarith : -1 / 2 < t))
    (hasDerivAt_cePhi1D (ceRho m 0))
    (integrable_quad_of_eq ht (ceRho m 0) 0 (-(1 + 2 * t)⁻¹) 0 fun z ↦ by ring)
    (integrable_quad_of_eq ht (ceRho m 0) ((1 + 2 * t) ^ 2)⁻¹ 0 (-(1 + 2 * t)⁻¹)
      fun z ↦ by simp only [ceDensityDt1]; ring)
    (integrable_quad_of_eq ht (ceRho m 0) (1 + 2 * t)⁻¹ (-(ceRho m 0 / (1 + 2 * t))) 0
      fun z ↦ by ring)
  rw [hderiv, hgen]; linarith

/-! ### 3. Schwartz Membership, $L^1$ Bound, Population Matrix, and Non-Vacuity -/

/-- Each collocation test function $\psi_m$ lies in the Schwartz space
$\mathcal{S}(\mathbb{R}^1)$. -/
theorem cePsi_mem_schwartz (m : Fin 2) :
    ∃ f : SchwartzMap (Fin 1 → ℝ) ℝ, ⇑f = cePsi m := by
  have hb : (0 : ℝ) < (1 / 2 : ℂ).re := by norm_num
  let gR : SchwartzMap ℝ ℝ := (SchwartzMap.gaussian hb).postcompCLM Complex.reCLM
  let affine : (Fin 1 → ℝ) → ℝ := fun x ↦ x 0 - ceRho m 0
  have htemp : affine.HasTemperateGrowth := by
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ)
      (0 : Fin 1)).hasTemperateGrowth
    have h2 := Function.HasTemperateGrowth.const (E := Fin 1 → ℝ) (ceRho m 0)
    exact h1.sub h2
  have hupper : ∃ (k : ℕ) (C : ℝ), ∀ x : Fin 1 → ℝ, ‖x‖ ≤ C * (1 + ‖affine x‖) ^ k := by
    refine ⟨1, 1 + |ceRho m 0|, fun x ↦ ?_⟩
    have hnorm : ‖x‖ = |x 0| := by rw [Pi.norm_def]; simp [Finset.univ_unique]
    rw [hnorm, pow_one, Real.norm_eq_abs]
    have htri : |x 0| ≤ |x 0 - ceRho m 0| + |ceRho m 0| := by
      simpa using abs_add_le (x 0 - ceRho m 0) (ceRho m 0)
    nlinarith [abs_nonneg (x 0 - ceRho m 0), abs_nonneg (ceRho m 0)]
  refine ⟨(Real.sqrt (2 * Real.pi))⁻¹ • (SchwartzMap.compCLM ℝ htemp hupper gR), ?_⟩
  ext x
  rw [cePsi_eq_cePhi1D, cePhi1D]
  change (Real.sqrt (2 * Real.pi))⁻¹ *
      (Complex.reCLM (SchwartzMap.gaussian hb (x 0 - ceRho m 0))) = _
  rw [SchwartzMap.gaussian_apply]
  have hre : -(1 / 2 : ℂ) * ((‖x 0 - ceRho m 0‖ : ℝ) : ℂ) ^ 2 =
      ((-(1 / 2 : ℝ) * (x 0 - ceRho m 0) ^ 2 : ℝ) : ℂ) := by
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; rfl
  rw [hre, ← Complex.ofReal_exp]
  rfl

/-- Each collocation test function satisfies $\int_{\mathbb{R}^1} |\psi_m(x)|\,dx = 1$. -/
theorem cePsi_integral_abs_eq_one (m : Fin 2) :
    ∫ x : Fin 1 → ℝ, |cePsi m x| = 1 := by
  have heq : (fun x : Fin 1 → ℝ ↦ |cePsi m x|) =
      fun x ↦ gaussianPDFReal (ceRho m 0) 1 (x 0) := by
    ext x; rw [cePsi_eq_cePhi1D, abs_of_pos (cePhi1D_pos _ _), cePhi1D, gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one]; congr 2; ring
  rw [heq, integral_fin1_eq (gaussianPDFReal (ceRho m 0) 1)]
  exact integral_gaussianPDFReal_eq_one (ceRho m 0) one_ne_zero

/-- The constant dictionary $\Lambda_0 \equiv 1$ has algebraic growth. -/
theorem ceBasis_hasAlgebraicGrowth (j : Fin 1) : HasAlgebraicGrowth (ceBasis j) :=
  hasAlgebraicGrowth_const 1

private lemma bdf1_alpha_zero : bdf1.alpha 0 = -1 := rfl
private lemma bdf1_alpha_one : bdf1.alpha 1 = 1 := rfl
private lemma bdf1_beta_zero : bdf1.beta 0 = 0 := rfl
private lemma bdf1_beta_one : bdf1.beta 1 = 1 := rfl
private lemma cePopA_entry_eq (Δt : ℝ) (m : Fin 2) (col : CoeffIdx 1 1) :
    cePopA Δt (m, 0) col =
      densityExpectation ceDensity (basisTestFeature ceBasis (cePsi m) col) Δt := by
  rw [cePopA_apply, popStackedMatrix_apply, Fin.sum_univ_two]
  simp [bdf1_beta_zero, bdf1_beta_one]

private lemma cePopA_00_eq_zero {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    cePopA Δt (0, 0) (Sum.inl (0, 0)) = 0 := by
  rw [cePopA_entry_eq, densityExpectation_apply]
  have heq : (fun x : Fin 1 → ℝ ↦
        ceDensity x Δt * basisTestFeature ceBasis (cePsi 0) (Sum.inl (0, 0)) x) =
      fun x ↦ -(x 0) * ceDensityRaw (x 0) Δt * cePhi1D 0 (x 0) := by
    ext x; rw [ceDensity_eq_raw (by linarith : -1 / 2 < Δt)]
    simp only [basisTestFeature_inl, ceBasis_apply, one_mul, coordPartial_cePsi, ceRho_zero,
      sub_zero]; ring
  rw [heq, integral_fin1_eq (fun z ↦ -z * ceDensityRaw z Δt * cePhi1D 0 z)]
  set g : ℝ → ℝ := fun z ↦ -z * ceDensityRaw z Δt * cePhi1D 0 z
  have hodd : ∀ z : ℝ, g (-z) = -g z := fun z ↦ by
    simp only [g, ceDensityRaw, cePhi1D, sub_zero, neg_sq]; ring
  have hneg : ∫ z : ℝ, g z = -(∫ z : ℝ, g z) := by
    calc ∫ z : ℝ, g z = ∫ z : ℝ, g (-z) := (integral_neg_eq_self g volume).symm
      _ = ∫ z : ℝ, -g z := by simp_rw [hodd]
      _ = -(∫ z : ℝ, g z) := integral_neg g
  linarith

private lemma cePopA_01_lt_zero {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    cePopA Δt (0, 0) (Sum.inr (0, 0, 0)) < 0 := by
  rw [cePopA_entry_eq, densityExpectation_apply]
  have h1 : (fun x : Fin 1 → ℝ ↦ ceDensity x Δt *
        basisTestFeature ceBasis (cePsi 0) (Sum.inr (0, 0, 0)) x) =
      fun x ↦ ceDensityRaw (x 0) Δt * (((x 0 - 0) ^ 2 - 1) * cePhi1D 0 (x 0)) := by
    ext x; rw [ceDensity_eq_raw (by linarith : -1 / 2 < Δt)]
    simp [basisTestFeature_inr, ceBasis_apply, coordPartial_coordPartial_cePsi, ceRho_zero]
  rw [h1, integral_fin1_eq (fun z ↦ ceDensityRaw z Δt * (((z - 0) ^ 2 - 1) * cePhi1D 0 z))]
  have hibp := ceDensity_ibp (hasDerivAt_ceDensityRaw_x (by linarith : -1 / 2 < Δt))
    (hasDerivAt_cePhi1D_deriv 0)
    (integrable_quad_of_eq hΔt 0 0 (-1) 0 fun z ↦ by ring)
    (integrable_quad_of_eq hΔt 0 (1 + 2 * Δt)⁻¹ 0 0 fun z ↦ by ring)
    (integrable_quad_of_eq hΔt 0 1 0 (-1) fun z ↦ by ring)
  have hlhs : (∫ z : ℝ, -(z / (1 + 2 * Δt)) * ceDensityRaw z Δt * (-(z - 0) * cePhi1D 0 z)) =
      (1 + 2 * Δt)⁻¹ * ∫ z : ℝ, z ^ 2 * ceDensityRaw z Δt * cePhi1D 0 z := by
    rw [← integral_const_mul]; congr 1; ext z; ring
  have hpos : 0 < ∫ z : ℝ, z ^ 2 * ceDensityRaw z Δt * cePhi1D 0 z := by
    rw [integral_pos_iff_support_of_nonneg
      (fun z ↦ by have : 0 ≤ ceDensityRaw z Δt := by unfold ceDensityRaw; positivity
                  have := cePhi1D_pos 0 z; positivity)
      (integrable_poly_ceDensityRaw_cePhi1D hΔt 0 2)]
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆
        Function.support (fun z : ℝ ↦ z ^ 2 * ceDensityRaw z Δt * cePhi1D 0 z) := fun z hz ↦ by
      have hraw : 0 < ceDensityRaw z Δt := by
        unfold ceDensityRaw
        have hpi : 0 < Real.pi := Real.pi_pos
        have hv : 0 < 1 + 2 * Δt := by linarith
        positivity
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (by linarith [hz.1])) hraw.ne')
        (cePhi1D_pos 0 z).ne'
    calc (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
      _ ≤ _ := measure_mono hsub
  have hv_inv : 0 < (1 + 2 * Δt)⁻¹ := by positivity
  nlinarith

private lemma cePopA_10_gt_zero {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    0 < cePopA Δt (1, 0) (Sum.inl (0, 0)) := by
  rw [cePopA_entry_eq, densityExpectation_apply]
  have h1 : (fun x : Fin 1 → ℝ ↦ ceDensity x Δt *
        basisTestFeature ceBasis (cePsi 1) (Sum.inl (0, 0)) x) =
      fun x ↦ ceDensityRaw (x 0) Δt * (-(x 0 - 3) * cePhi1D 3 (x 0)) := by
    ext x; rw [ceDensity_eq_raw (by linarith : -1 / 2 < Δt)]
    simp [basisTestFeature_inl, ceBasis_apply, coordPartial_cePsi, ceRho_one]
  rw [h1, integral_fin1_eq (fun z ↦ ceDensityRaw z Δt * (-(z - 3) * cePhi1D 3 z))]
  have hibp := ceDensity_ibp (hasDerivAt_ceDensityRaw_x (by linarith : -1 / 2 < Δt))
    (hasDerivAt_cePhi1D 3)
    (integrable_quad_of_eq hΔt 3 0 0 1 fun z ↦ by ring)
    (integrable_quad_of_eq hΔt 3 0 (-(1 + 2 * Δt)⁻¹) 0 fun z ↦ by ring)
    (integrable_quad_of_eq hΔt 3 0 (-1) 3 fun z ↦ by ring)
  set f : ℝ → ℝ := fun z ↦ z * ceDensityRaw z Δt * cePhi1D 3 z
  have hlhs : (∫ z : ℝ, -(z / (1 + 2 * Δt)) * ceDensityRaw z Δt * cePhi1D 3 z) =
      -(1 + 2 * Δt)⁻¹ * ∫ z : ℝ, f z := by
    rw [← integral_const_mul]; congr 1; ext z; simp only [f]; ring
  have hf_int : Integrable f volume := by
    simpa [f] using integrable_poly_ceDensityRaw_cePhi1D hΔt 3 1
  have hsymm : 2 * ∫ z : ℝ, f z = ∫ z : ℝ, (f z + f (-z)) := by
    rw [integral_add hf_int hf_int.comp_neg, integral_neg_eq_self]; ring
  have hfact : ∀ z : ℝ, f z + f (-z) = z * ceDensityRaw z Δt * (cePhi1D 3 z - cePhi1D 3 (-z)) := by
    intro z; have heven : ceDensityRaw (-z) Δt = ceDensityRaw z Δt := by simp [ceDensityRaw]
    simp only [f, heven]; ring
  have hnn : ∀ z : ℝ, 0 ≤ f z + f (-z) := fun z ↦ by
    rw [hfact]
    have hraw : 0 ≤ ceDensityRaw z Δt := by unfold ceDensityRaw; positivity
    have hdiff : cePhi1D 3 z - cePhi1D 3 (-z) = (Real.sqrt (2 * Real.pi))⁻¹ *
        (Real.exp (-(1 / 2 : ℝ) * (z - 3) ^ 2) - Real.exp (-(1 / 2 : ℝ) * (-z - 3) ^ 2)) := by
      simp [cePhi1D, mul_sub]
    have hsign : 0 ≤ z * (cePhi1D 3 z - cePhi1D 3 (-z)) := by
      rw [hdiff]
      rcases le_or_gt 0 z with hz | hz
      · have := sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith :
          -(1 / 2 : ℝ) * (-z - 3) ^ 2 ≤ -(1 / 2 : ℝ) * (z - 3) ^ 2))
        positivity
      · have := sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith :
          -(1 / 2 : ℝ) * (z - 3) ^ 2 ≤ -(1 / 2 : ℝ) * (-z - 3) ^ 2))
        nlinarith [mul_nonpos_of_nonneg_of_nonpos
          (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹) this]
    calc 0 ≤ ceDensityRaw z Δt * (z * (cePhi1D 3 z - cePhi1D 3 (-z))) := mul_nonneg hraw hsign
      _ = z * ceDensityRaw z Δt * (cePhi1D 3 z - cePhi1D 3 (-z)) := by ring
  have hpos_symm : 0 < ∫ z : ℝ, (f z + f (-z)) := by
    rw [integral_pos_iff_support_of_nonneg hnn (hf_int.add hf_int.comp_neg)]
    have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun z ↦ f z + f (-z)) := fun z hz ↦ by
      rw [Function.mem_support, hfact]
      have hraw : 0 < ceDensityRaw z Δt := by
        unfold ceDensityRaw
        have hpi : 0 < Real.pi := Real.pi_pos
        have hv : 0 < 1 + 2 * Δt := by linarith
        positivity
      have hexp := Real.exp_lt_exp.mpr (by nlinarith [hz.1] :
        -(1 / 2 : ℝ) * (-z - 3) ^ 2 < -(1 / 2 : ℝ) * (z - 3) ^ 2)
      have hdp : 0 < cePhi1D 3 z - cePhi1D 3 (-z) := by
        unfold cePhi1D; nlinarith [show 0 < (Real.sqrt (2 * Real.pi))⁻¹ by positivity]
      exact (mul_pos (mul_pos (by linarith [hz.1]) hraw) hdp).ne'
    calc (0 : ℝ≥0∞) < volume (Set.Ioo (1 : ℝ) 2) := by rw [Real.volume_Ioo]; norm_num
      _ ≤ _ := measure_mono hsub
  have hv_inv : 0 < (1 + 2 * Δt)⁻¹ := by positivity
  nlinarith

/-- For every $\Delta t \ge 0$, the population WCR matrix $\overline{\mathbf{A}}$ has full
column rank (`Function.Injective (cePopA Δt).mulVec`). -/
theorem cePopA_injective {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    Function.Injective (cePopA Δt).mulVec := by
  intro x y hxy
  have hsub : (cePopA Δt).mulVec (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hsum : ∀ r : Fin 2 × Fin 1, (cePopA Δt).mulVec (x - y) r =
      cePopA Δt r (Sum.inl (0, 0)) * (x - y) (Sum.inl (0, 0)) +
      cePopA Δt r (Sum.inr (0, 0, 0)) * (x - y) (Sum.inr (0, 0, 0)) := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hrow0 := congrFun hsub (0, 0)
  have hrow1 := congrFun hsub (1, 0)
  rw [hsum, cePopA_00_eq_zero hΔt, zero_mul, zero_add] at hrow0
  have h_inr : (x - y) (Sum.inr (0, 0, 0)) = 0 :=
    (mul_eq_zero.mp hrow0).resolve_left (cePopA_01_lt_zero hΔt).ne
  rw [hsum, h_inr, mul_zero, add_zero] at hrow1
  have h_inl : (x - y) (Sum.inl (0, 0)) = 0 :=
    (mul_eq_zero.mp hrow1).resolve_left (cePopA_10_gt_zero hΔt).ne'
  ext c
  rcases c with ⟨i, j⟩ | ⟨r, s, q⟩
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact sub_eq_zero.mp h_inl
  · rw [Subsingleton.elim r 0, Subsingleton.elim s 0, Subsingleton.elim q 0]
    exact sub_eq_zero.mp h_inr

/-- Public non-vacuity witness for Assumption 1 (`assump1`): all five assumptions hold
simultaneously for the 1D Brownian motion $dX_t = \sqrt{2}\,dW_t$ with $X_0 \sim \mathcal{N}(0,1)$,
$\mathrm{BDF}1$ (order $\alpha = 1$), constant dictionary $\Lambda = \{1\}$, and Gaussian test
functions $\psi_0, \psi_1$. -/
theorem brownian_wcr_assumptions_hold {Δt : ℝ} (hΔt : 0 < Δt) :
    (∀ t : ℝ, 0 ≤ t → (∀ x, 0 ≤ ceDensity x t) ∧ ∫ x, ceDensity x t = 1) ∧
    (∀ m : Fin 2, ∀ t : ℝ, 0 ≤ t → weakResidual ceMu ceD ceDensity (cePsi m) t = 0) ∧
    (bdf1.IsConsistentOfOrder 1 ∧
      (∀ x t, 0 ≤ t →
        DifferentiableAt ℝ (ceDensity x) t ∧ DifferentiableAt ℝ (deriv (ceDensity x)) t) ∧
      (∀ x t, 0 ≤ t → |deriv (ceDensity x) t| ≤ 12) ∧
      (∀ x t, 0 ≤ t → |deriv (deriv (ceDensity x)) t| ≤ 23)) ∧
    ((∀ m : Fin 2, ∃ f : SchwartzMap (Fin 1 → ℝ) ℝ, ⇑f = cePsi m) ∧
      (∀ m : Fin 2, ∫ x, |cePsi m x| = 1) ∧
      (∀ j : Fin 1, HasAlgebraicGrowth (ceBasis j)) ∧
      Function.Injective (cePopA Δt).mulVec) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ‖(cePopA Δt).pinv‖ ≤ C₂) ∧
    ((∀ x t, evalDrift ceBasis ceZetaStar x = ceMu x t) ∧
      (∀ x t, evalDiffusion ceBasis ceZetaStar x = ceD x t)) :=
  ⟨fun _ ht ↦ ceDensity_integral_eq_one ht,
    fun m _ ht ↦ ceDensity_weakResidual_eq_zero m ht,
    ⟨isConsistentOfOrder_bdf1, ceDensity_time_derivs_bdd⟩,
    ⟨cePsi_mem_schwartz, cePsi_integral_abs_eq_one, ceBasis_hasAlgebraicGrowth,
      cePopA_injective hΔt.le⟩,
    ⟨‖(cePopA Δt).pinv‖, norm_nonneg _, le_rfl⟩,
    ⟨fun x t ↦ by ext i; simp [evalDrift_apply, ceBasis_apply, ceZetaStar_inl, ceMu_apply],
      fun x t ↦ by ext r s; simp [evalDiffusion_apply, ceBasis_apply, ceZetaStar_inr, ceD_apply]⟩⟩

/-! ### 4. Empirical Probability Space and 2×2 Pseudoinverse Formula -/

/-- Pushforward of `gaussianReal 0 v` from $\mathbb{R}$ to $\mathbb{R}^1$. -/
noncomputable def ceSingleMeasure (v : ℝ≥0) : Measure (Fin 1 → ℝ) :=
  (gaussianReal 0 v).map (fun z : ℝ ↦ fun _ : Fin 1 ↦ z)
lemma ceSingleMeasure_def (v : ℝ≥0) :
    ceSingleMeasure v = (gaussianReal 0 v).map (fun z : ℝ ↦ fun _ : Fin 1 ↦ z) := by rfl
/-- Product law of $N$ i.i.d. $\mathcal{N}(0, v)$ snapshot samples in $\mathbb{R}^1$. -/
noncomputable def ceSnapshotMeasure (N : ℕ) (v : ℝ≥0) : Measure (Fin N → Fin 1 → ℝ) :=
  Measure.pi (fun _ : Fin N ↦ ceSingleMeasure v)
lemma ceSnapshotMeasure_def (N : ℕ) (v : ℝ≥0) :
    ceSnapshotMeasure N v = Measure.pi (fun _ : Fin N ↦ ceSingleMeasure v) := by rfl
private lemma isProbabilityMeasure_ceSingleMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (ceSingleMeasure v) := by
  rw [ceSingleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable _).aemeasurable).mpr
    inferInstance
private lemma isProbabilityMeasure_ceSnapshotMeasure (N : ℕ) (v : ℝ≥0) :
    IsProbabilityMeasure (ceSnapshotMeasure N v) := by
  have : ∀ _ : Fin N, IsProbabilityMeasure (ceSingleMeasure v) :=
    fun _ ↦ isProbabilityMeasure_ceSingleMeasure v
  rw [ceSnapshotMeasure_def]; infer_instance
/-- Joint law of the $N$ i.i.d. snapshot samples at $t_0 = 0$ ($\mathcal{N}(0, 1)^{\otimes N}$)
and $t_1 = \Delta t$ ($\mathcal{N}(0, 1 + 2\Delta t)^{\otimes N}$). -/
noncomputable def ceMeasure (N : ℕ) (Δt : ℝ) :
    Measure ((Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :=
  (ceSnapshotMeasure N 1).prod (ceSnapshotMeasure N (Real.toNNReal (1 + 2 * Δt)))
lemma ceMeasure_def (N : ℕ) (Δt : ℝ) :
    ceMeasure N Δt =
      (ceSnapshotMeasure N 1).prod (ceSnapshotMeasure N (Real.toNNReal (1 + 2 * Δt))) := by rfl
/-- `ceMeasure N Δt` is a probability measure. -/
theorem isProbabilityMeasure_ceMeasure (N : ℕ) (Δt : ℝ) :
    IsProbabilityMeasure (ceMeasure N Δt) := by
  have := isProbabilityMeasure_ceSnapshotMeasure N 1
  have := isProbabilityMeasure_ceSnapshotMeasure N (Real.toNNReal (1 + 2 * Δt))
  rw [ceMeasure_def]; infer_instance
/-- Two-snapshot sample array $\mathbb{X} = (Y, Z)$ at times $t_0 = 0$ and $t_1 = \Delta t$. -/
def ceSamples {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    Fin 2 → Fin N → Fin 1 → ℝ := ![ω.1, ω.2]
lemma ceSamples_def {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceSamples ω = ![ω.1, ω.2] := by rfl
@[simp] lemma ceSamples_zero {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceSamples ω 0 = ω.1 := by rfl
@[simp] lemma ceSamples_one {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceSamples ω 1 = ω.2 := by rfl
/-- Empirical stacked WCR regression matrix $\mathbf{A}(\omega)$. -/
noncomputable def ceEmpA {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    Matrix (Fin 2 × Fin 1) (CoeffIdx 1 1) ℝ :=
  stackedMatrix bdf1 ceBasis (ceSamples ω) cePsi
lemma ceEmpA_def {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceEmpA ω = stackedMatrix bdf1 ceBasis (ceSamples ω) cePsi := by rfl
/-- Empirical stacked WCR right-hand side vector $\mathbf{b}(\omega)$. -/
noncomputable def ceEmpRhs {N : ℕ} (Δt : ℝ)
    (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) : Fin 2 × Fin 1 → ℝ :=
  stackedRhs bdf1 (ceSamples ω) cePsi Δt
lemma ceEmpRhs_def {N : ℕ} (Δt : ℝ) (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceEmpRhs Δt ω = stackedRhs bdf1 (ceSamples ω) cePsi Δt := by rfl
/-- Empirical WCR Moore-Penrose estimator $\hat{\boldsymbol{\zeta}}(\omega) =
\mathbf{A}(\omega)^\dagger \mathbf{b}(\omega)$. -/
noncomputable def ceZetaHat {N : ℕ} (Δt : ℝ)
    (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) : CoeffIdx 1 1 → ℝ :=
  (ceEmpA ω).pinv.mulVec (ceEmpRhs Δt ω)
lemma ceZetaHat_def {N : ℕ} (Δt : ℝ) (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceZetaHat Δt ω = (ceEmpA ω).pinv.mulVec (ceEmpRhs Δt ω) := by rfl
private noncomputable def ceF00 (z : ℝ) : ℝ := -z * cePhi1D 0 z
private noncomputable def ceF01 (z : ℝ) : ℝ := (z ^ 2 - 1) * cePhi1D 0 z
private noncomputable def ceF10 (z : ℝ) : ℝ := -(z - 3) * cePhi1D 3 z
private noncomputable def ceF11 (z : ℝ) : ℝ := ((z - 3) ^ 2 - 1) * cePhi1D 3 z
private noncomputable def ceAvg {N : ℕ} (f : ℝ → ℝ) (z : Fin N → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N, f (z n)
private noncomputable def ceDet {N : ℕ} (z : Fin N → ℝ) : ℝ :=
  ceAvg ceF00 z * ceAvg ceF11 z - ceAvg ceF01 z * ceAvg ceF10 z
private noncomputable def ceNum {N : ℕ} (Δt : ℝ) (y z : Fin N → ℝ) : ℝ :=
  (1 / Δt) * (-ceAvg ceF10 z * (ceAvg (cePhi1D 0) z - ceAvg (cePhi1D 0) y) +
    ceAvg ceF00 z * (ceAvg (cePhi1D 3) z - ceAvg (cePhi1D 3) y))
private lemma ceEmpA_entries {N : ℕ} (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ)) :
    ceEmpA ω (0, 0) (Sum.inl (0, 0)) = ceAvg ceF00 (fun n ↦ ω.2 n 0) ∧
    ceEmpA ω (0, 0) (Sum.inr (0, 0, 0)) = ceAvg ceF01 (fun n ↦ ω.2 n 0) ∧
    ceEmpA ω (1, 0) (Sum.inl (0, 0)) = ceAvg ceF10 (fun n ↦ ω.2 n 0) ∧
    ceEmpA ω (1, 0) (Sum.inr (0, 0, 0)) = ceAvg ceF11 (fun n ↦ ω.2 n 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [ceEmpA_def, stackedMatrix_apply, lmmBlockMatrix_apply, snapshotMatrix_apply,
      empiricalAvg_apply, basisTestFeature_inl, basisTestFeature_inr, ceBasis_apply,
      Fin.sum_univ_two, bdf1_beta_zero, bdf1_beta_one, ceSamples_one, coordPartial_cePsi,
      coordPartial_coordPartial_cePsi, ceRho_zero, ceRho_one, ceAvg, ceF00, ceF01, ceF10, ceF11]
private lemma ceZetaHat_inr_eq_div {N : ℕ} (Δt : ℝ)
    (ω : (Fin N → Fin 1 → ℝ) × (Fin N → Fin 1 → ℝ))
    (hD : ceDet (fun n ↦ ω.2 n 0) ≠ 0) :
    ceZetaHat Δt ω (Sum.inr (0, 0, 0)) =
      ceNum Δt (fun n ↦ ω.1 n 0) (fun n ↦ ω.2 n 0) / ceDet (fun n ↦ ω.2 n 0) := by
  set z : Fin N → ℝ := fun n ↦ ω.2 n 0
  set D : ℝ := ceDet z
  have hD_eq : D = ceAvg ceF00 z * ceAvg ceF11 z - ceAvg ceF01 z * ceAvg ceF10 z := rfl
  obtain ⟨h00, h01, h10, h11⟩ := ceEmpA_entries ω
  have h00' : ceEmpA ω (0, 0) (Sum.inl (0, 0)) = ceAvg ceF00 z := h00
  have h01' : ceEmpA ω (0, 0) (Sum.inr (0, 0, 0)) = ceAvg ceF01 z := h01
  have h10' : ceEmpA ω (1, 0) (Sum.inl (0, 0)) = ceAvg ceF10 z := h10
  have h11' : ceEmpA ω (1, 0) (Sum.inr (0, 0, 0)) = ceAvg ceF11 z := h11
  let B : Matrix (CoeffIdx 1 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.of fun c r ↦ match c, r.1 with
      | Sum.inl _, 0 => ceAvg ceF11 z / D
      | Sum.inl _, 1 => -ceAvg ceF01 z / D
      | Sum.inr _, 0 => -ceAvg ceF10 z / D
      | Sum.inr _, 1 => ceAvg ceF00 z / D
  have hBA : B * ceEmpA ω = 1 := by
    ext c₁ c₂
    rcases c₁ with ⟨i₁, j₁⟩ | ⟨r₁, s₁, q₁⟩ <;> rcases c₂ with ⟨i₂, j₂⟩ | ⟨r₂, s₂, q₂⟩
    · rw [Subsingleton.elim i₁ 0, Subsingleton.elim j₁ 0, Subsingleton.elim i₂ 0,
        Subsingleton.elim j₂ 0]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, B, Matrix.of_apply,
        h00', h10']; field_simp [hD]; rw [hD_eq]; ring
    · rw [Subsingleton.elim i₁ 0, Subsingleton.elim j₁ 0, Subsingleton.elim r₂ 0,
        Subsingleton.elim s₂ 0, Subsingleton.elim q₂ 0]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_ne Sum.inl_ne_inr, B,
        Matrix.of_apply, h01', h11']; field_simp [hD]; ring
    · rw [Subsingleton.elim r₁ 0, Subsingleton.elim s₁ 0, Subsingleton.elim q₁ 0,
        Subsingleton.elim i₂ 0, Subsingleton.elim j₂ 0]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_ne Sum.inr_ne_inl, B,
        Matrix.of_apply, h00', h10']; field_simp [hD]; ring
    · rw [Subsingleton.elim r₁ 0, Subsingleton.elim s₁ 0, Subsingleton.elim q₁ 0,
        Subsingleton.elim r₂ 0, Subsingleton.elim s₂ 0, Subsingleton.elim q₂ 0]
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, Matrix.one_apply_eq, B, Matrix.of_apply,
        h01', h11']; field_simp [hD]; rw [hD_eq]; ring
  have hAB : ceEmpA ω * B = 1 := by
    ext ⟨m₁, k₁⟩ ⟨m₂, k₂⟩
    rw [Subsingleton.elim k₁ 0, Subsingleton.elim k₂ 0]
    have hm : ∀ m : Fin 2, m = 0 ∨ m = 1 := fun m ↦ by fin_cases m <;> simp
    rcases hm m₁ with rfl | rfl <;> rcases hm m₂ with rfl | rfl
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, B, Matrix.of_apply, Matrix.one_apply_eq,
        h00', h01']; field_simp [hD]; rw [hD_eq]; ring
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, B, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : ((0 : Fin 2), (0 : Fin 1)) ≠ (1, 0)), h00', h01']
      field_simp [hD]; ring
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, B, Matrix.of_apply,
        Matrix.one_apply_ne (by decide : ((1 : Fin 2), (0 : Fin 1)) ≠ (0, 0)), h10', h11']
      field_simp [hD]; ring
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, B, Matrix.of_apply, Matrix.one_apply_eq,
        h10', h11']; field_simp [hD]; rw [hD_eq]; ring
  have hA_inj : Function.Injective (ceEmpA ω).mulVec := fun u v huv ↦ by
    have hleft := congrArg B.mulVec huv
    simpa [Matrix.mulVec_mulVec, hBA] using hleft
  have hunit : IsUnit ((ceEmpA ω)ᵀ * ceEmpA ω).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (ceEmpA ω)).mpr hA_inj
  have hpinv_mul : (ceEmpA ω).pinv * ceEmpA ω = 1 := by
    have hp := Matrix.pinv_eq_of_mulVec_injective hA_inj
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
    rw [hp, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit]
  have hpinv : (ceEmpA ω).pinv = B := by
    calc (ceEmpA ω).pinv = (ceEmpA ω).pinv * 1 := (Matrix.mul_one _).symm
      _ = (ceEmpA ω).pinv * (ceEmpA ω * B) := by rw [hAB]
      _ = ((ceEmpA ω).pinv * ceEmpA ω) * B := (Matrix.mul_assoc _ _ _).symm
      _ = B := by rw [hpinv_mul, Matrix.one_mul]
  rw [ceZetaHat_def, hpinv]
  have hb0 : ceEmpRhs Δt ω (0, 0) =
      (1 / Δt) * (ceAvg (cePhi1D 0) z - ceAvg (cePhi1D 0) (fun n ↦ ω.1 n 0)) := by
    rw [ceEmpRhs_def, stackedRhs_apply, Fin.sum_univ_two]
    simp only [bdf1_alpha_zero, bdf1_alpha_one, Fin.val_zero, Fin.val_one, zero_add,
      Fin.mk_zero', Fin.mk_one, ceSamples_zero, ceSamples_one, empiricalAvg_apply,
      cePsi_eq_cePhi1D, ceRho_zero, ceAvg, z]; ring
  have hb1 : ceEmpRhs Δt ω (1, 0) =
      (1 / Δt) * (ceAvg (cePhi1D 3) z - ceAvg (cePhi1D 3) (fun n ↦ ω.1 n 0)) := by
    rw [ceEmpRhs_def, stackedRhs_apply, Fin.sum_univ_two]
    simp only [bdf1_alpha_zero, bdf1_alpha_one, Fin.val_zero, Fin.val_one, zero_add,
      Fin.mk_zero', Fin.mk_one, ceSamples_zero, ceSamples_one, empiricalAvg_apply,
      cePsi_eq_cePhi1D, ceRho_one, ceAvg, z]; ring
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B, Matrix.of_apply,
    hb0, hb1, ceNum]
  field_simp [hD]

/-! ### 5. Infinite Expectation Counterexample to Literal Theorem 1 -/

private lemma setLIntegral_inv_sub_eq_top {u₀ b c : ℝ} (hub : u₀ < b) (hc : 0 < c) :
    ∫⁻ u in Set.Ioo u₀ b, ENNReal.ofReal (c / (u - u₀) - 1) = ⊤ := by
  set L : ℝ := b - u₀ with hL_def
  have hL : 0 < L := sub_pos.mpr hub
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * L / c)
  have hk₀_pow : 2 * L ≤ c * (2 : ℝ) ^ k₀ := by
    have hnat : (k₀ : ℝ) ≤ (2 : ℝ) ^ k₀ := by exact_mod_cast (Nat.lt_two_pow_self (n := k₀)).le
    have h1 := ((div_lt_iff₀ hc).mp (lt_of_lt_of_le hk₀ hnat)).le
    linarith [mul_comm ((2 : ℝ) ^ k₀) c]
  let seg : ℕ → Set ℝ := fun k ↦ Set.Ioo (u₀ + L / 2 ^ (k + 1)) (u₀ + L / 2 ^ k)
  have hseg_sub : ∀ k : ℕ, seg k ⊆ Set.Ioo u₀ b := fun k u hu ↦ by
    have hdiv : L / (2 : ℝ) ^ k ≤ L := div_le_self hL.le (one_le_pow₀ (by norm_num))
    exact ⟨by linarith [hu.1, show (0 : ℝ) < L / (2 : ℝ) ^ (k + 1) by positivity],
      by linarith [hu.2, hL_def]⟩
  have hseg_disj : Pairwise (Function.onFun Disjoint seg) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    rw [Function.onFun, Set.disjoint_left]
    intro u hui huj
    have hdiv : L / (2 : ℝ) ^ j ≤ L / (2 : ℝ) ^ (i + 1) :=
      div_le_div_of_nonneg_left hL.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt))
    linarith [hui.1, huj.2]
  have hseg_lb : ∀ k : ℕ, k₀ ≤ k →
      ENNReal.ofReal (c / 4) ≤ ∫⁻ u in seg k, ENNReal.ofReal (c / (u - u₀) - 1) := fun k hk ↦ by
    have hpow_ge : (2 : ℝ) ^ k₀ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have hvol : volume (seg k) = ENNReal.ofReal (L / (2 : ℝ) ^ (k + 1)) := by
      rw [Real.volume_Ioo]; congr 1; ring
    calc ENNReal.ofReal (c / 4)
        = ENNReal.ofReal (c * (2 : ℝ) ^ k / (2 * L)) * ENNReal.ofReal (L / (2 : ℝ) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp; ring
      _ = ∫⁻ _ in seg k, ENNReal.ofReal (c * (2 : ℝ) ^ k / (2 * L)) := by
          rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ u in seg k, ENNReal.ofReal (c / (u - u₀) - 1) :=
          setLIntegral_mono' measurableSet_Ioo fun u hu ↦ by
            apply ENNReal.ofReal_le_ofReal
            have hu_pos : 0 < u - u₀ := by
              linarith [hu.1, show (0 : ℝ) < L / (2 : ℝ) ^ (k + 1) by positivity]
            have hratio : c * (2 : ℝ) ^ k / L ≤ c / (u - u₀) := by
              rw [div_le_div_iff₀ hL hu_pos]
              calc c * (2 : ℝ) ^ k * (u - u₀)
                  ≤ c * (2 : ℝ) ^ k * (L / (2 : ℝ) ^ k) :=
                    mul_le_mul_of_nonneg_left (by linarith [hu.2]) (by positivity)
                _ = c * L := by field_simp
            have hge2 : (2 : ℝ) ≤ c * (2 : ℝ) ^ k / L := (le_div_iff₀ hL).mpr (by nlinarith)
            have hhalf : c * (2 : ℝ) ^ k / (2 * L) = (c * (2 : ℝ) ^ k / L) / 2 := by
              rw [div_div, mul_comm L 2]
            linarith
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hc4_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (c / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt hc4_pos.ne' (ENNReal.coe_ne_top (r := r))
  let S : Finset ℕ := Finset.Ico k₀ (k₀ + m)
  refine le_trans hm.le ?_
  calc (m : ℝ≥0∞) * ENNReal.ofReal (c / 4)
      = ∑ _k ∈ S, ENNReal.ofReal (c / 4) := by simp [S]
    _ ≤ ∑ k ∈ S, ∫⁻ u in seg k, ENNReal.ofReal (c / (u - u₀) - 1) :=
        Finset.sum_le_sum fun k hk ↦ hseg_lb k (Finset.mem_Ico.mp hk).1
    _ = ∫⁻ u in (⋃ k ∈ S, seg k), ENNReal.ofReal (c / (u - u₀) - 1) :=
        (lintegral_biUnion_finset (fun i _ j _ hij ↦ hseg_disj hij)
          (fun _ _ ↦ measurableSet_Ioo) _).symm
    _ ≤ ∫⁻ u in Set.Ioo u₀ b, ENNReal.ofReal (c / (u - u₀) - 1) :=
        lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ hseg_sub k)

private noncomputable def ceZ0 : ℝ := (3 - Real.sqrt 5) / 2
private lemma ceZ0_root : 3 * ceZ0 ^ 2 - 9 * ceZ0 + 3 = 0 := by
  unfold ceZ0; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
private lemma ceAvg_const {N : ℕ} (hN : N ≠ 0) (f : ℝ → ℝ) (z : ℝ) :
    ceAvg f (fun _ : Fin N ↦ z) = f z := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp [ceAvg, hN_ne]
private lemma ceF_contDiff :
    ContDiff ℝ 2 ceF00 ∧ ContDiff ℝ 2 ceF01 ∧ ContDiff ℝ 2 ceF10 ∧ ContDiff ℝ 2 ceF11 := by
  have hphi : ∀ c : ℝ, ContDiff ℝ 2 (cePhi1D c) := fun c ↦ by unfold cePhi1D; fun_prop
  exact ⟨(contDiff_id.neg).mul (hphi 0), ((contDiff_id.pow 2).sub contDiff_const).mul (hphi 0),
    (contDiff_id.sub contDiff_const).neg.mul (hphi 3),
    (((contDiff_id.sub contDiff_const).pow 2).sub contDiff_const).mul (hphi 3)⟩
private noncomputable def ceDetDeriv0 {M : ℕ} (z : Fin (M + 1) → ℝ) : ℝ :=
  ((M + 1 : ℕ) : ℝ)⁻¹ *
    (deriv ceF00 (z 0) * ceAvg ceF11 z + ceAvg ceF00 z * deriv ceF11 (z 0) -
      deriv ceF01 (z 0) * ceAvg ceF10 z - ceAvg ceF01 z * deriv ceF10 (z 0))
private lemma hasDerivAt_ceDet_update {M : ℕ} (z : Fin (M + 1) → ℝ) (u : ℝ) :
    HasDerivAt (fun w : ℝ ↦ ceDet (Function.update z 0 w))
      (ceDetDeriv0 (Function.update z 0 u)) u := by
  have havg : ∀ f : ℝ → ℝ, Differentiable ℝ f →
      HasDerivAt (fun w : ℝ ↦ ceAvg f (Function.update z 0 w))
        (((M + 1 : ℕ) : ℝ)⁻¹ * deriv f u) u := fun f hf ↦ by
    have hsum : (fun w : ℝ ↦ ceAvg f (Function.update z 0 w)) =
        fun w ↦ ((M + 1 : ℕ) : ℝ)⁻¹ * (f w + ∑ i : Fin M, f (z i.succ)) := by
      ext w; rw [ceAvg, Fin.sum_univ_succ]; simp [Function.update_self]
    rw [hsum]
    have hd : HasDerivAt (fun w : ℝ ↦ f w + ∑ i : Fin M, f (z i.succ)) (deriv f u) u := by
      simpa using (hf u).hasDerivAt.add_const (∑ i : Fin M, f (z i.succ))
    exact hd.const_mul _
  obtain ⟨h00, h01, h10, h11⟩ := ceF_contDiff
  have d00 := havg ceF00 (h00.differentiable (by norm_num))
  have d01 := havg ceF01 (h01.differentiable (by norm_num))
  have d10 := havg ceF10 (h10.differentiable (by norm_num))
  have d11 := havg ceF11 (h11.differentiable (by norm_num))
  unfold ceDet ceDetDeriv0
  convert (d00.mul d11).sub (d01.mul d10) using 1
  simp only [Function.update_self]; ring
private lemma ceDetDeriv0_at_ceZ0 (M : ℕ) :
    ceDetDeriv0 (fun _ : Fin (M + 1) ↦ ceZ0) < 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := ceF_contDiff
  have hF_eq : (fun z : ℝ ↦ ceF00 z * ceF11 z - ceF01 z * ceF10 z) =
      fun z ↦ cePhi1D 0 z * cePhi1D 3 z * (3 * z ^ 2 - 9 * z + 3) := by
    ext z; simp only [ceF00, ceF01, ceF10, ceF11]; ring
  have hd1 : HasDerivAt (fun z : ℝ ↦ ceF00 z * ceF11 z - ceF01 z * ceF10 z)
      (deriv ceF00 ceZ0 * ceF11 ceZ0 + ceF00 ceZ0 * deriv ceF11 ceZ0 -
        deriv ceF01 ceZ0 * ceF10 ceZ0 - ceF01 ceZ0 * deriv ceF10 ceZ0) ceZ0 := by
    convert ((h00.differentiable (by norm_num) ceZ0).hasDerivAt.mul
      (h11.differentiable (by norm_num) ceZ0).hasDerivAt).sub
      ((h01.differentiable (by norm_num) ceZ0).hasDerivAt.mul
      (h10.differentiable (by norm_num) ceZ0).hasDerivAt) using 1; ring
  have hd2 : HasDerivAt (fun z : ℝ ↦ cePhi1D 0 z * cePhi1D 3 z * (3 * z ^ 2 - 9 * z + 3))
      (cePhi1D 0 ceZ0 * cePhi1D 3 ceZ0 * (6 * ceZ0 - 9)) ceZ0 := by
    have hp : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2 - 9 * z + 3) (6 * ceZ0 - 9) ceZ0 := by
      have hsq : HasDerivAt (fun z : ℝ ↦ 3 * z ^ 2) (6 * ceZ0) ceZ0 := by
        convert (hasDerivAt_pow 2 ceZ0).const_mul 3 using 1; ring
      exact (hsq.sub (by simpa using (hasDerivAt_id ceZ0).const_mul 9)).add_const 3
    have hprod : HasDerivAt (fun z : ℝ ↦ cePhi1D 0 z * cePhi1D 3 z)
        (-(ceZ0 - 0) * cePhi1D 0 ceZ0 * cePhi1D 3 ceZ0 +
          cePhi1D 0 ceZ0 * (-(ceZ0 - 3) * cePhi1D 3 ceZ0)) ceZ0 :=
      (hasDerivAt_cePhi1D 0 ceZ0).mul (hasDerivAt_cePhi1D 3 ceZ0)
    convert hprod.mul hp using 1
    rw [ceZ0_root, mul_zero, zero_add]
  rw [hF_eq] at hd1
  rw [ceDetDeriv0, ceAvg_const (Nat.succ_ne_zero M), ceAvg_const (Nat.succ_ne_zero M),
    ceAvg_const (Nat.succ_ne_zero M), ceAvg_const (Nat.succ_ne_zero M), hd1.unique hd2]
  have hneg : 6 * ceZ0 - 9 < 0 := by
    unfold ceZ0; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  exact mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (mul_pos (cePhi1D_pos 0 ceZ0) (cePhi1D_pos 3 ceZ0)) hneg)
private lemma continuous_ceDet {N : ℕ} : Continuous (ceDet (N := N)) := by
  obtain ⟨h00, h01, h10, h11⟩ := ceF_contDiff
  have h0 := h00.continuous; have h1 := h01.continuous
  have h2 := h10.continuous; have h3 := h11.continuous
  unfold ceDet ceAvg; fun_prop
private lemma continuous_ceDetDeriv0 {M : ℕ} : Continuous (ceDetDeriv0 (M := M)) := by
  obtain ⟨h00, h01, h10, h11⟩ := ceF_contDiff
  have h0 := h00.continuous; have h1 := h01.continuous
  have h2 := h10.continuous; have h3 := h11.continuous
  have d0 := h00.continuous_deriv (by norm_num); have d1 := h01.continuous_deriv (by norm_num)
  have d2 := h10.continuous_deriv (by norm_num); have d3 := h11.continuous_deriv (by norm_num)
  unfold ceDetDeriv0 ceAvg; fun_prop
private lemma continuous_ceNum {N : ℕ} (Δt : ℝ) :
    Continuous (fun p : (Fin N → ℝ) × (Fin N → ℝ) ↦ ceNum Δt p.1 p.2) := by
  obtain ⟨h00, _, h10, _⟩ := ceF_contDiff
  have h0 := h00.continuous; have h2 := h10.continuous
  have p0 : Continuous (cePhi1D 0) := by unfold cePhi1D; fun_prop
  have p3 : Continuous (cePhi1D 3) := by unfold cePhi1D; fun_prop
  unfold ceNum ceAvg; fun_prop

private lemma exists_y1_ceNum_neg {N : ℕ} (hN : N ≠ 0) {Δt : ℝ} (hΔt : 0 < Δt) :
    ∃ y₁ : ℝ, ceNum Δt (fun _ : Fin N ↦ y₁) (fun _ : Fin N ↦ ceZ0) < 0 := by
  have hlim_phi : ∀ c : ℝ, Tendsto (cePhi1D c) atTop (𝓝 0) := fun c ↦ by
    unfold cePhi1D
    have hsq : Tendsto (fun y : ℝ ↦ -(1 / 2 : ℝ) * (y - c) ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_id.atTop_add tendsto_const_nhds))
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have hval : ∀ y₁ : ℝ, ceNum Δt (fun _ : Fin N ↦ y₁) (fun _ : Fin N ↦ ceZ0) =
      (1 / Δt) * (-ceF10 ceZ0 * (cePhi1D 0 ceZ0 - cePhi1D 0 y₁) +
        ceF00 ceZ0 * (cePhi1D 3 ceZ0 - cePhi1D 3 y₁)) := fun y₁ ↦ by
    simp only [ceNum, ceAvg_const hN]
  have hlim : Tendsto (fun y₁ : ℝ ↦ ceNum Δt (fun _ : Fin N ↦ y₁) (fun _ : Fin N ↦ ceZ0))
      atTop (𝓝 ((1 / Δt) * (-3 * cePhi1D 0 ceZ0 * cePhi1D 3 ceZ0))) := by
    simp_rw [hval]
    rw [show (1 / Δt) * (-3 * cePhi1D 0 ceZ0 * cePhi1D 3 ceZ0) =
        (1 / Δt) * (-ceF10 ceZ0 * (cePhi1D 0 ceZ0 - 0) + ceF00 ceZ0 * (cePhi1D 3 ceZ0 - 0)) by
        simp only [ceF10, ceF00]; ring]
    exact (((tendsto_const_nhds.sub (hlim_phi 0)).const_mul (-ceF10 ceZ0)).add
      ((tendsto_const_nhds.sub (hlim_phi 3)).const_mul (ceF00 ceZ0))).const_mul (1 / Δt)
  have hneg : (1 / Δt) * (-3 * cePhi1D 0 ceZ0 * cePhi1D 3 ceZ0) < 0 :=
    mul_neg_of_pos_of_neg (by positivity)
      (by nlinarith [mul_pos (cePhi1D_pos 0 ceZ0) (cePhi1D_pos 3 ceZ0)])
  exact (hlim.eventually (Iio_mem_nhds hneg)).exists

private lemma ceSnapshotMeasure_box_pos (N : ℕ) (v : ℝ≥0) (hv : v ≠ 0) {a b : ℝ} (hab : a < b) :
    0 < ceSnapshotMeasure N v
      (Set.pi Set.univ fun _ : Fin N ↦ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b}) := by
  have : ∀ _ : Fin N, IsProbabilityMeasure (ceSingleMeasure v) :=
    fun _ ↦ isProbabilityMeasure_ceSingleMeasure v
  rw [ceSnapshotMeasure_def, Measure.pi_pi, pos_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
  have hpre : {x : Fin 1 → ℝ | x 0 ∈ Set.Icc a b} = (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' Set.Icc a b := rfl
  rw [ceSingleMeasure_def, hpre, Measure.map_apply (by fun_prop)
    (measurableSet_Icc.preimage (measurable_pi_apply 0))]
  change (gaussianReal 0 v) (Set.Icc a b) ≠ 0
  rw [gaussianReal_apply 0 hv]
  have hcont : ContinuousOn (gaussianPDFReal 0 v) (Set.Icc a b) :=
    (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 v)).continuousOn
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hab.le⟩ hcont
  have hlb : ENNReal.ofReal (gaussianPDFReal 0 v x₀) * volume (Set.Icc a b) ≤
      ∫⁻ x in Set.Icc a b, gaussianPDF 0 v x := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun x hx ↦ ENNReal.ofReal_le_ofReal (hmin hx)
  have hvol : 0 < volume (Set.Icc a b) := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  exact (lt_of_lt_of_le (ENNReal.mul_pos
    (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos 0 v x₀ hv)).ne' hvol.ne') hlb).ne'

private lemma ceDet_strictAnti_of_ball {M : ℕ} {r₂ ε : ℝ} (hr₂ : 0 < r₂) (hε_lt : ε < r₂)
    (hd_ball : ∀ w ∈ Metric.ball (fun _ : Fin (M + 1) ↦ ceZ0) r₂, ceDetDeriv0 w < 0)
    (z : Fin (M + 1) → ℝ) (hz : ∀ n, |z n - ceZ0| ≤ ε) :
    StrictAntiOn (fun u ↦ ceDet (Function.update z 0 u)) (Set.Icc (ceZ0 - ε) (ceZ0 + ε)) := by
  have hcont : Continuous (fun u : ℝ ↦ ceDet (Function.update z 0 u)) :=
    continuous_ceDet.comp (continuous_pi fun n ↦ by
      by_cases hn : n = 0
      · subst hn; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hn]; exact continuous_const)
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont.continuousOn fun u hu ↦ ?_
  rw [interior_Icc] at hu
  rw [(hasDerivAt_ceDet_update z u).deriv]
  refine hd_ball _ (Metric.mem_ball.mpr ((dist_pi_lt_iff hr₂).mpr fun n ↦ ?_))
  by_cases hn : n = 0
  · subst hn; simp only [Function.update_self, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · simp only [Function.update_of_ne hn, Real.dist_eq]; exact lt_of_le_of_lt (hz n) hε_lt

private lemma ce_exists_box_radii (M : ℕ) {Δt : ℝ} (hΔt : 0 < Δt) :
    ∃ (y₁ c₀ ε δ : ℝ), 0 < c₀ ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧
      (∀ (y z : Fin (M + 1) → ℝ), (∀ n, |y n - y₁| ≤ ε) → (∀ n, |z n - ceZ0| ≤ ε) →
        ceNum Δt y z < -c₀) ∧
      (∀ z : Fin (M + 1) → ℝ, (∀ n, |z n - ceZ0| ≤ ε) →
        StrictAntiOn (fun u ↦ ceDet (Function.update z 0 u)) (Set.Icc (ceZ0 - ε) (ceZ0 + ε))) ∧
      (∀ (ztail : Fin M → ℝ), (∀ j, |ztail j - ceZ0| ≤ δ) →
        0 < ceDet (Fin.cons (ceZ0 - ε) ztail) ∧ ceDet (Fin.cons (ceZ0 + ε) ztail) < 0) := by
  obtain ⟨y₁, hy₁⟩ := exists_y1_ceNum_neg (Nat.succ_ne_zero M) hΔt
  set c₀ : ℝ := -ceNum Δt (fun _ : Fin (M + 1) ↦ y₁) (fun _ ↦ ceZ0) / 2 with hc₀_def
  have hc₀ : 0 < c₀ := by rw [hc₀_def]; linarith
  have hc₀_lt : ceNum Δt (fun _ : Fin (M + 1) ↦ y₁) (fun _ ↦ ceZ0) < -c₀ := by
    rw [hc₀_def]; linarith
  obtain ⟨r₁, hr₁, hnum_ball⟩ := Metric.mem_nhds_iff.mp
    (((continuous_ceNum Δt).continuousAt (x := (fun _ ↦ y₁, fun _ ↦ ceZ0))).preimage_mem_nhds
      (Iio_mem_nhds hc₀_lt))
  obtain ⟨r₂, hr₂, hd_ball⟩ := Metric.mem_nhds_iff.mp
    ((continuous_ceDetDeriv0.continuousAt (x := fun _ ↦ ceZ0)).preimage_mem_nhds
      (Iio_mem_nhds (ceDetDeriv0_at_ceZ0 M)))
  set ε : ℝ := min r₁ r₂ / 2 with hε_def
  have hε : 0 < ε := by rw [hε_def]; positivity
  have hε_lt₁ : ε < r₁ := by rw [hε_def]; linarith [min_le_left r₁ r₂]
  have hε_lt₂ : ε < r₂ := by rw [hε_def]; linarith [min_le_right r₁ r₂]
  have hstrict_on := ceDet_strictAnti_of_ball hr₂ hε_lt₂ (fun w hw ↦ hd_ball hw)
  have hdiag0 : ceDet (fun _ : Fin (M + 1) ↦ ceZ0) = 0 := by
    rw [ceDet, ceAvg_const (Nat.succ_ne_zero M), ceAvg_const (Nat.succ_ne_zero M),
      ceAvg_const (Nat.succ_ne_zero M), ceAvg_const (Nat.succ_ne_zero M)]
    have : ceF00 ceZ0 * ceF11 ceZ0 - ceF01 ceZ0 * ceF10 ceZ0 =
        cePhi1D 0 ceZ0 * cePhi1D 3 ceZ0 * (3 * ceZ0 ^ 2 - 9 * ceZ0 + 3) := by
      simp only [ceF00, ceF01, ceF10, ceF11]; ring
    rw [this, ceZ0_root, mul_zero]
  have hstrict0 := hstrict_on (fun _ ↦ ceZ0) (fun _ ↦ by simp [hε.le])
  have hupd0 : Function.update (fun _ : Fin (M + 1) ↦ ceZ0) 0 ceZ0 = fun _ ↦ ceZ0 := by
    ext n; by_cases h : n = 0 <;> simp [h]
  have hpos_left : 0 < ceDet (Fin.cons (ceZ0 - ε) (fun _ : Fin M ↦ ceZ0)) := by
    have heq : (Fin.cons (ceZ0 - ε) (fun _ : Fin M ↦ ceZ0) : Fin (M + 1) → ℝ) =
        Function.update (fun _ : Fin (M + 1) ↦ ceZ0) 0 (ceZ0 - ε) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [heq]; simpa [hupd0, hdiag0] using hstrict0 (left_mem_Icc.mpr (by linarith))
      ⟨by linarith, by linarith⟩ (by linarith : ceZ0 - ε < ceZ0)
  have hneg_right : ceDet (Fin.cons (ceZ0 + ε) (fun _ : Fin M ↦ ceZ0)) < 0 := by
    have heq : (Fin.cons (ceZ0 + ε) (fun _ : Fin M ↦ ceZ0) : Fin (M + 1) → ℝ) =
        Function.update (fun _ : Fin (M + 1) ↦ ceZ0) 0 (ceZ0 + ε) := by
      ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
    rw [heq]; simpa [hupd0, hdiag0] using hstrict0 ⟨by linarith, by linarith⟩
      (right_mem_Icc.mpr (by linarith)) (by linarith : ceZ0 < ceZ0 + ε)
  have hcons_cont : ∀ a : ℝ, Continuous (fun z : Fin M → ℝ ↦ ceDet (Fin.cons a z)) := fun a ↦
    continuous_ceDet.comp (continuous_pi fun i ↦
      Fin.cases continuous_const (fun j ↦ continuous_apply j) i)
  obtain ⟨δ₁, hδ₁, hleft_ball⟩ := Metric.mem_nhds_iff.mp
    (((hcons_cont (ceZ0 - ε)).continuousAt (x := fun _ ↦ ceZ0)).preimage_mem_nhds
      (Ioi_mem_nhds hpos_left))
  obtain ⟨δ₂, hδ₂, hright_ball⟩ := Metric.mem_nhds_iff.mp
    (((hcons_cont (ceZ0 + ε)).continuousAt (x := fun _ ↦ ceZ0)).preimage_mem_nhds
      (Iio_mem_nhds hneg_right))
  set δ : ℝ := min ε (min δ₁ δ₂ / 2) with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; positivity
  have hδ_le_ε : δ ≤ ε := by rw [hδ_def]; exact min_le_left _ _
  have hδ_lt₁ : δ < δ₁ := by
    rw [hδ_def]; linarith [min_le_right ε (min δ₁ δ₂ / 2), min_le_left δ₁ δ₂]
  have hδ_lt₂ : δ < δ₂ := by
    rw [hδ_def]; linarith [min_le_right ε (min δ₁ δ₂ / 2), min_le_right δ₁ δ₂]
  refine ⟨y₁, c₀, ε, δ, hc₀, hε, hδ, hδ_le_ε, ?_, hstrict_on, ?_⟩
  · intro y z hy hz
    exact @hnum_ball (y, z) (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_pi_lt_iff hr₁).mpr fun n ↦ by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (hy n) hε_lt₁,
        (dist_pi_lt_iff hr₁).mpr fun n ↦ by
          rw [Real.dist_eq]; exact lt_of_le_of_lt (hz n) hε_lt₁⟩))
  · intro ztail hztail
    exact ⟨@hleft_ball ztail (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ₁).mpr fun j ↦ by
        rw [Real.dist_eq]; exact lt_of_le_of_lt (hztail j) hδ_lt₁)),
      @hright_ball ztail (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ₂).mpr fun j ↦ by
        rw [Real.dist_eq]; exact lt_of_le_of_lt (hztail j) hδ_lt₂))⟩

private lemma ce_exists_box_params (M : ℕ) {Δt : ℝ} (hΔt : 0 < Δt) :
    ∃ (y₁ c₀ ε δ M₀ : ℝ), 0 < c₀ ∧ 0 < ε ∧ 0 < δ ∧ δ ≤ ε ∧ 0 < M₀ ∧
      (∀ (y z : Fin (M + 1) → ℝ), (∀ n, |y n - y₁| ≤ ε) → (∀ n, |z n - ceZ0| ≤ ε) →
        ceNum Δt y z < -c₀) ∧
      (∀ (ztail : Fin M → ℝ), (∀ j, |ztail j - ceZ0| ≤ δ) →
        ∃ uStar ∈ Set.Icc (ceZ0 - ε) (ceZ0 + ε), uStar < ceZ0 + ε ∧
          ∀ u ∈ Set.Ioo uStar (ceZ0 + ε),
            ceDet (Fin.cons u ztail) < 0 ∧
            |ceDet (Fin.cons u ztail)| ≤ M₀ * (u - uStar)) := by
  obtain ⟨y₁, c₀, ε, δ, hc₀, hε, hδ, hδ_le_ε, hnum_box, hstrict_on, hsigns⟩ :=
    ce_exists_box_radii M hΔt
  obtain ⟨C_lip, hC_lip⟩ := (isCompact_univ_pi fun _ : Fin (M + 1) ↦
    isCompact_Icc (a := ceZ0 - ε) (b := ceZ0 + ε)).exists_bound_of_continuousOn
      continuous_ceDetDeriv0.continuousOn
  set M₀ : ℝ := max C_lip 1 with hM₀_def
  refine ⟨y₁, c₀, ε, δ, M₀, hc₀, hε, hδ, hδ_le_ε, by rw [hM₀_def]; positivity, hnum_box, ?_⟩
  intro ztail hztail
  obtain ⟨hpos, hneg⟩ := hsigns ztail hztail
  have hcons_eq : ∀ u : ℝ, (Fin.cons u ztail : Fin (M + 1) → ℝ) =
      Function.update (Fin.cons ceZ0 ztail : Fin (M + 1) → ℝ) 0 u := fun u ↦ by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
  have hcons_u_cont : Continuous (fun u : ℝ ↦ ceDet (Fin.cons u ztail)) :=
    continuous_ceDet.comp (continuous_pi fun i ↦
      Fin.cases continuous_id (fun j ↦ continuous_const (y := ztail j)) i)
  obtain ⟨uStar, huStar_mem, huStar_eq⟩ := intermediate_value_Icc'
    (by linarith : ceZ0 - ε ≤ ceZ0 + ε) hcons_u_cont.continuousOn ⟨hneg.le, hpos.le⟩
  have huStar_lt : uStar < ceZ0 + ε :=
    lt_of_le_of_ne huStar_mem.2 fun h ↦ by rw [h] at huStar_eq; linarith
  have hstrict_tail : StrictAntiOn (fun u ↦ ceDet (Fin.cons u ztail))
      (Set.Icc (ceZ0 - ε) (ceZ0 + ε)) := by
    simpa [← hcons_eq] using hstrict_on (Fin.cons ceZ0 ztail) (fun i ↦
      Fin.cases (by simp [hε.le]) (fun j ↦ le_trans (hztail j) hδ_le_ε) i)
  refine ⟨uStar, huStar_mem, huStar_lt, fun u hu ↦ ?_⟩
  have hu_icc : u ∈ Set.Icc (ceZ0 - ε) (ceZ0 + ε) :=
    ⟨by linarith [huStar_mem.1, hu.1], hu.2.le⟩
  refine ⟨by linarith [hstrict_tail huStar_mem hu_icc hu.1, huStar_eq], ?_⟩
  have hdiff_all : ∀ w : ℝ, DifferentiableAt ℝ (fun t ↦ ceDet (Fin.cons t ztail)) w :=
    fun w ↦ ((hasDerivAt_ceDet_update (Fin.cons ceZ0 ztail) w).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by rw [hcons_eq])).differentiableAt
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (C := M₀) (fun w _ ↦ hdiff_all w)
    (fun w hw ↦ by
      have hd : deriv (fun t ↦ ceDet (Fin.cons t ztail)) w = ceDetDeriv0 (Fin.cons w ztail) := by
        simpa [← hcons_eq] using (hasDerivAt_ceDet_update (Fin.cons ceZ0 ztail) w).deriv
      rw [hd, hM₀_def]
      refine le_trans (hC_lip _ fun i _ ↦ Fin.cases hw (fun j ↦ ?_) i) (le_max_left _ _)
      simp only [Fin.cons_succ]
      exact ⟨by linarith [(abs_le.mp (hztail j)).1], by linarith [(abs_le.mp (hztail j)).2]⟩)
    (convex_Icc _ _) huStar_mem hu_icc
  dsimp only at huStar_eq
  rwa [huStar_eq, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (sub_pos.mpr hu.1)] at hmvt
private lemma measurable_ce_lower {M : ℕ}
    (f : (Fin (M + 1) → ℝ) × (Fin (M + 1) → ℝ) → ℝ) (d : (Fin (M + 1) → ℝ) → ℝ)
    (hf : Continuous f) (hd : Continuous d) (y₁ z₀ ε δ : ℝ) :
    MeasurableSet (((Set.pi Set.univ fun _ : Fin (M + 1) ↦
        {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (y₁ - ε) (y₁ + ε)}) ×ˢ
      {Z : Fin (M + 1) → Fin 1 → ℝ | Z 0 0 ∈ Set.Icc (z₀ - ε) (z₀ + ε) ∧
        (fun j : Fin M ↦ Z j.succ) ∈
          (Set.pi Set.univ fun _ : Fin M ↦
            {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (z₀ - δ) (z₀ + δ)})}) ∩
      {ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) |
        d (fun n ↦ ω.2 n 0) ≠ 0}) ∧
    Measurable (fun ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) ↦
      ENNReal.ofReal |f (fun n ↦ ω.1 n 0, fun n ↦ ω.2 n 0) / d (fun n ↦ ω.2 n 0) - 1|) := by
  have hY : Measurable (fun ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) ↦
      fun n : Fin (M + 1) ↦ ω.1 n 0) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply 0).comp
      ((measurable_pi_apply n).comp measurable_fst)
  have hZ : Measurable (fun ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) ↦
      fun n : Fin (M + 1) ↦ ω.2 n 0) :=
    measurable_pi_iff.mpr fun n ↦ (measurable_pi_apply 0).comp
      ((measurable_pi_apply n).comp measurable_snd)
  have hd_m : Measurable (fun ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) ↦
      d (fun n ↦ ω.2 n 0)) := hd.measurable.comp hZ
  have hf_m : Measurable (fun ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) ↦
      f (fun n ↦ ω.1 n 0, fun n ↦ ω.2 n 0)) := hf.measurable.comp (hY.prodMk hZ)
  have hBoxY : MeasurableSet (Set.pi Set.univ fun _ : Fin (M + 1) ↦
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (y₁ - ε) (y₁ + ε)}) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hBoxZT : MeasurableSet (Set.pi Set.univ fun _ : Fin M ↦
      {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (z₀ - δ) (z₀ + δ)}) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hZ0 : Measurable (fun Z : Fin (M + 1) → Fin 1 → ℝ ↦ Z 0 0) :=
    (measurable_pi_apply 0).comp (measurable_pi_apply 0)
  have hZtail : Measurable (fun Z : Fin (M + 1) → Fin 1 → ℝ ↦ fun j : Fin M ↦ Z j.succ) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.succ
  have hne : {ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) |
      d (fun n ↦ ω.2 n 0) ≠ 0} =
      ((fun ω : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) ↦
        d (fun n ↦ ω.2 n 0)) ⁻¹' {0})ᶜ := by ext ω; simp
  refine ⟨?_, ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((hf_m.div hd_m).sub (measurable_const (a := (1 : ℝ)))))⟩
  rw [hne]
  exact (hBoxY.prod ((measurableSet_Icc.preimage hZ0).inter
    (hBoxZT.preimage hZtail))).inter ((measurableSet_singleton 0).preimage hd_m).compl

/-- Counterexample to the literal statement of Theorem 1 (`thm:w`, `main.tex:490–493, 1246–1249`):
under Assumption 1 alone, for every sample size $N \ge 1$ and every time step $\Delta t > 0$,
the exact Lebesgue expectation of $\|\hat{\boldsymbol{\zeta}} - \boldsymbol{\zeta}^\star\|_\infty$
equals $+\infty$. -/
theorem theorem_w_literal_counterexample (N : ℕ) (hN : 1 ≤ N) (Δt : ℝ) (hΔt : 0 < Δt) :
    ∫⁻ ω, ENNReal.ofReal ‖ceZetaHat Δt ω - ceZetaStar‖ ∂(ceMeasure N Δt) = ⊤ := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  set v : ℝ≥0 := Real.toNNReal (1 + 2 * Δt) with hv_def
  have hv_ne : v ≠ 0 := by
    intro h; have : (v : ℝ) = 0 := by simp [h]
    rw [hv_def, Real.coe_toNNReal _ (by linarith)] at this; linarith
  obtain ⟨y₁, c₀, ε, δ, M₀, hc₀, hε, hδ, hδ_le_ε, hM₀, hnum_neg_box, htail_root⟩ :=
    ce_exists_box_params M hΔt
  obtain ⟨u_min, _, hp_min⟩ := (isCompact_Icc (a := ceZ0 - ε) (b := ceZ0 + ε)).exists_isMinOn
    ⟨ceZ0, ⟨by linarith, by linarith⟩⟩
    (by unfold gaussianPDFReal; fun_prop : Continuous (gaussianPDFReal 0 v)).continuousOn
  set p_min : ℝ := gaussianPDFReal 0 v u_min
  have hp_min_pos : 0 < p_min := gaussianPDFReal_pos 0 v u_min hv_ne
  let BoxY : Set (Fin (M + 1) → Fin 1 → ℝ) :=
    Set.pi Set.univ fun _ ↦ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (y₁ - ε) (y₁ + ε)}
  let BoxZTail : Set (Fin M → Fin 1 → ℝ) :=
    Set.pi Set.univ fun _ ↦ {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (ceZ0 - δ) (ceZ0 + δ)}
  let BoxZ : Set (Fin (M + 1) → Fin 1 → ℝ) :=
    {Z | Z 0 0 ∈ Set.Icc (ceZ0 - ε) (ceZ0 + ε) ∧ (fun j : Fin M ↦ Z j.succ) ∈ BoxZTail}
  let S : Set ((Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ)) :=
    (BoxY ×ˢ BoxZ) ∩ {ω | ceDet (fun n ↦ ω.2 n 0) ≠ 0}
  obtain ⟨hS_meas, hval_meas⟩ := measurable_ce_lower (M := M)
    (fun p ↦ ceNum Δt p.1 p.2) ceDet (continuous_ceNum Δt) continuous_ceDet y₁ ceZ0 ε δ
  have hBoxY_meas : MeasurableSet BoxY :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage (measurable_pi_apply 0)
  have hBoxZTail_meas : MeasurableSet BoxZTail :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc.preimage (measurable_pi_apply 0)
  let g : (Fin (M + 1) → Fin 1 → ℝ) × (Fin (M + 1) → Fin 1 → ℝ) → ℝ≥0∞ :=
    S.indicator fun ω ↦
      ENNReal.ofReal |ceNum Δt (fun n ↦ ω.1 n 0) (fun n ↦ ω.2 n 0) / ceDet (fun n ↦ ω.2 n 0) - 1|
  have hg_meas : Measurable g := hval_meas.indicator hS_meas
  have hg_le : ∀ ω, g ω ≤ ENNReal.ofReal ‖ceZetaHat Δt ω - ceZetaStar‖ := fun ω ↦ by
    by_cases hω : ω ∈ S
    · simp only [g, Set.indicator_of_mem hω]
      apply ENNReal.ofReal_le_ofReal
      have hcomp := (Real.norm_eq_abs _).symm.trans_le
        (norm_le_pi_norm (ceZetaHat Δt ω - ceZetaStar) (Sum.inr (0, 0, 0)))
      rw [Pi.sub_apply, ceZetaHat_inr_eq_div Δt ω hω.2, ceZetaStar_inr] at hcomp; exact hcomp
    · simp [g, Set.indicator_of_notMem hω]
  have := isProbabilityMeasure_ceSnapshotMeasure (M + 1) 1
  have := isProbabilityMeasure_ceSnapshotMeasure (M + 1) v
  have : ∀ _ : Fin (M + 1), IsProbabilityMeasure (ceSingleMeasure v) :=
    fun _ ↦ isProbabilityMeasure_ceSingleMeasure v
  have := isProbabilityMeasure_ceSnapshotMeasure M v
  have := isProbabilityMeasure_ceSingleMeasure v
  suffices htop : ∫⁻ ω, g ω ∂(ceMeasure (M + 1) Δt) = ⊤ from
    top_unique (htop ▸ lintegral_mono hg_le)
  rw [ceMeasure_def, lintegral_prod g hg_meas.aemeasurable]
  have hinner_top : ∀ Y ∈ BoxY, ∫⁻ Z, g (Y, Z) ∂(ceSnapshotMeasure (M + 1) v) = ⊤ := by
    intro Y hY
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Fin 1 → ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ceSingleMeasure v) 0
    have he_inv : ∀ p : (Fin 1 → ℝ) × (Fin M → Fin 1 → ℝ), e.symm p = Fin.cons p.1 p.2 :=
      fun p ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [e]
    have hcons_pair_m : Measurable (fun p : (Fin 1 → ℝ) × (Fin M → Fin 1 → ℝ) ↦
        (Fin.cons p.1 p.2 : Fin (M + 1) → Fin 1 → ℝ)) :=
      measurable_pi_iff.mpr fun i ↦
        Fin.cases measurable_fst (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i
    have hgp_m : Measurable (fun p : (Fin 1 → ℝ) × (Fin M → Fin 1 → ℝ) ↦
        g (Y, Fin.cons p.1 p.2)) :=
      hg_meas.comp (measurable_const.prodMk hcons_pair_m)
    have hrew : ∫⁻ Z, g (Y, Z) ∂(ceSnapshotMeasure (M + 1) v) =
        ∫⁻ p : (Fin 1 → ℝ) × (Fin M → Fin 1 → ℝ), g (Y, Fin.cons p.1 p.2)
          ∂((ceSingleMeasure v).prod (ceSnapshotMeasure M v)) := by
      have h1 := hmp.symm.lintegral_comp (f := fun Z ↦ g (Y, Z))
        (hg_meas.comp (measurable_const.prodMk measurable_id))
      simpa [ceSnapshotMeasure_def, he_inv] using h1.symm
    rw [hrew, lintegral_prod_symm _ hgp_m.aemeasurable]
    have htail_top : ∀ Ztail ∈ BoxZTail,
        ∫⁻ z0, g (Y, Fin.cons z0 Ztail) ∂(ceSingleMeasure v) = ⊤ := by
      intro Ztail hZtail
      set ztail : Fin M → ℝ := fun j ↦ Ztail j 0
      have hztail_dist : ∀ j : Fin M, |ztail j - ceZ0| ≤ δ := fun j ↦
        abs_le.mpr ⟨by linarith [(hZtail j (Set.mem_univ j)).1],
          by linarith [(hZtail j (Set.mem_univ j)).2]⟩
      obtain ⟨uStar, huStar_mem, huStar_lt, huStar_prop⟩ := htail_root ztail hztail_dist
      have hgz_m : Measurable (fun z0 : Fin 1 → ℝ ↦ g (Y, Fin.cons z0 Ztail)) :=
        hgp_m.comp (measurable_id.prodMk measurable_const)
      have hcons_m : Measurable (fun u : ℝ ↦ (Fin.cons (fun _ : Fin 1 ↦ u) Ztail :
          Fin (M + 1) → Fin 1 → ℝ)) :=
        measurable_pi_iff.mpr fun i ↦ Fin.cases (measurable_pi_iff.mpr fun _ ↦ measurable_id)
          (fun _ ↦ measurable_const) i
      have hgu_m : Measurable (fun u : ℝ ↦ g (Y, Fin.cons (fun _ : Fin 1 ↦ u) Ztail)) :=
        hg_meas.comp (measurable_const.prodMk hcons_m)
      rw [ceSingleMeasure_def, lintegral_map hgz_m (by fun_prop),
        gaussianReal_of_var_ne_zero 0 hv_ne,
        lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hgu_m]
      refine top_unique ?_
      calc (⊤ : ℝ≥0∞)
          = ENNReal.ofReal p_min * ⊤ :=
            (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp_min_pos).ne').symm
        _ = ENNReal.ofReal p_min * ∫⁻ u in Set.Ioo uStar (ceZ0 + ε),
              ENNReal.ofReal ((c₀ / M₀) / (u - uStar) - 1) := by
            rw [setLIntegral_inv_sub_eq_top huStar_lt (div_pos hc₀ hM₀)]
        _ = ∫⁻ u in Set.Ioo uStar (ceZ0 + ε),
              ENNReal.ofReal p_min * ENNReal.ofReal ((c₀ / M₀) / (u - uStar) - 1) :=
            (lintegral_const_mul _ (by fun_prop)).symm
        _ ≤ ∫⁻ u in Set.Ioo uStar (ceZ0 + ε),
              gaussianPDF 0 v u * g (Y, Fin.cons (fun _ ↦ u) Ztail) :=
            setLIntegral_mono' measurableSet_Ioo fun u hu ↦ by
              have hu_icc : u ∈ Set.Icc (ceZ0 - ε) (ceZ0 + ε) :=
                ⟨by linarith [huStar_mem.1, hu.1], hu.2.le⟩
              obtain ⟨hdet_neg, hdet_lip⟩ := huStar_prop u hu
              have hcons0 : (fun n : Fin (M + 1) ↦
                  (Fin.cons (fun _ : Fin 1 ↦ u) Ztail : Fin (M + 1) → Fin 1 → ℝ) n 0) =
                  Fin.cons u ztail := by
                ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [ztail]
              have hmemS : (Y, Fin.cons (fun _ ↦ u) Ztail) ∈ S :=
                ⟨⟨hY, ⟨hu_icc, by simpa using hZtail⟩⟩, by
                  change ceDet (fun n ↦ (Fin.cons (fun _ : Fin 1 ↦ u) Ztail :
                    Fin (M + 1) → Fin 1 → ℝ) n 0) ≠ 0
                  rw [hcons0]; exact hdet_neg.ne⟩
              have hnum_neg : ceNum Δt (fun n ↦ Y n 0) (Fin.cons u ztail) < -c₀ :=
                hnum_neg_box _ _
                  (fun n ↦ abs_le.mpr ⟨by linarith [(hY n (Set.mem_univ n)).1],
                    by linarith [(hY n (Set.mem_univ n)).2]⟩)
                  (fun i ↦ Fin.cases (by
                      simp only [Fin.cons_zero]
                      exact abs_le.mpr ⟨by linarith [hu_icc.1], by linarith [hu_icc.2]⟩)
                    (fun j ↦ le_trans (hztail_dist j) hδ_le_ε) i)
              have hratio : (c₀ / M₀) / (u - uStar) - 1 ≤
                  |ceNum Δt (fun n ↦ Y n 0) (Fin.cons u ztail) / ceDet (Fin.cons u ztail) - 1| := by
                have hdiv_ge : c₀ / (M₀ * (u - uStar)) ≤
                    |ceNum Δt (fun n ↦ Y n 0) (Fin.cons u ztail) / ceDet (Fin.cons u ztail)| := by
                  rw [abs_div]
                  exact div_le_div₀ (by positivity)
                    (by rw [abs_of_neg (by linarith)]; linarith)
                    (abs_pos.mpr hdet_neg.ne) hdet_lip
                have htri := abs_sub_abs_le_abs_sub
                  (ceNum Δt (fun n ↦ Y n 0) (Fin.cons u ztail) / ceDet (Fin.cons u ztail)) 1
                rw [show (c₀ / M₀) / (u - uStar) = c₀ / (M₀ * (u - uStar)) by
                  field_simp [hM₀.ne', (sub_pos.mpr hu.1).ne']]
                linarith [show |(1 : ℝ)| = 1 by norm_num]
              simp only [g, Set.indicator_of_mem hmemS, hcons0]
              exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hp_min hu_icc))
                (ENNReal.ofReal_le_ofReal hratio)
        _ ≤ ∫⁻ u, gaussianPDF 0 v u * g (Y, Fin.cons (fun _ ↦ u) Ztail) :=
            setLIntegral_le_lintegral _ _
    have htail_pos : 0 < ceSnapshotMeasure M v BoxZTail :=
      ceSnapshotMeasure_box_pos M v hv_ne (by linarith)
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞)
        = ⊤ * ceSnapshotMeasure M v BoxZTail := (ENNReal.top_mul htail_pos.ne').symm
      _ = ∫⁻ _ in BoxZTail, (⊤ : ℝ≥0∞) ∂(ceSnapshotMeasure M v) := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ Ztail in BoxZTail,
            (∫⁻ z0, g (Y, Fin.cons z0 Ztail) ∂(ceSingleMeasure v)) ∂(ceSnapshotMeasure M v) :=
          setLIntegral_mono' hBoxZTail_meas fun Ztail hZt ↦ (htail_top Ztail hZt).ge
      _ ≤ ∫⁻ Ztail, (∫⁻ z0, g (Y, Fin.cons z0 Ztail) ∂(ceSingleMeasure v))
            ∂(ceSnapshotMeasure M v) := setLIntegral_le_lintegral _ _
  have hY_pos : 0 < ceSnapshotMeasure (M + 1) 1 BoxY :=
    ceSnapshotMeasure_box_pos (M + 1) 1 one_ne_zero (by linarith)
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
      = ⊤ * ceSnapshotMeasure (M + 1) 1 BoxY := (ENNReal.top_mul hY_pos.ne').symm
    _ = ∫⁻ _ in BoxY, (⊤ : ℝ≥0∞) ∂(ceSnapshotMeasure (M + 1) 1) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ Y in BoxY,
          (∫⁻ Z, g (Y, Z) ∂(ceSnapshotMeasure (M + 1) v)) ∂(ceSnapshotMeasure (M + 1) 1) :=
        setLIntegral_mono' hBoxY_meas fun Y hY ↦ (hinner_top Y hY).ge
    _ ≤ ∫⁻ Y, (∫⁻ Z, g (Y, Z) ∂(ceSnapshotMeasure (M + 1) v))
          ∂(ceSnapshotMeasure (M + 1) 1) := setLIntegral_le_lintegral _ _

/-- Immediate corollary: for every $N \ge 1$, $\Delta t > 0$, and $C \in \mathbb{R}$, the literal
expectation bound of Theorem 1 fails. -/
theorem theorem_w_no_finite_bound (N : ℕ) (hN : 1 ≤ N) (Δt : ℝ) (hΔt : 0 < Δt) (C : ℝ) :
    ¬ (∫⁻ ω, ENNReal.ofReal ‖ceZetaHat Δt ω - ceZetaStar‖ ∂(ceMeasure N Δt) ≤
        ENNReal.ofReal (C * (1 / (Real.sqrt N * Δt) + Δt ^ 1))) := by
  rw [theorem_w_literal_counterexample N hN Δt hΔt]
  simp

end Papers.arxiv_2209_02628
