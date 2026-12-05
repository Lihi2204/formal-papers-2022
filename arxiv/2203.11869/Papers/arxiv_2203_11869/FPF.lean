/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11869.Defs
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Feedback Particle Filter Variational Derivation and Helmholtz Decomposition

This module formalizes Section 4 (, lines 519–625) of
`main.tex` (`arXiv:2203.11869v2`):

1. **Discrete-time FPF update map (`eq:f-FPF`, `eq:dX`, lines 571–578)**:
   `hasGradientAt_fpfPotential` and `gradient_fpfPotential` showing
   `∇_x f(x; y) = fpfUpdateMap ϕ ψ x y dt = x + y • ∇ϕ(x) + dt • ∇ψ(x)`.
2. **Divergence theorem on inner-product spaces**:
   `integral_inner_gradient_eq_neg_integral_mul_trace` (compactly supported `C¹` test functions)
   and `integral_inner_gradient_eq_neg_integral_mul_trace_global` (global integrability via smooth
   radial cutoffs).
3. **Weighted Poisson Euler–Lagrange equation (`eq:J-FPF`, lines 589–599; line 606)**:
   `fpfJ1_variation_expansion`, `hasDerivAt_fpfJ1_variation`,
   `fpfJ1_firstVariation_eq_zero_iff_solvesWeightedPoisson`, and
   `fpfGeneralDriftTarget_eq_fpfDriftTarget`.
4. **Helmholtz decomposition & FPF SDE drift recovery (lines 609–616)**:
   `fpfJ2Excess_helmholtz_decomp`, `fpfJ2Excess_helmholtz_decomp_of_divFree`, and
   `fpfUpdateMap_helmholtz`.

## Source correspondence

Read against `main.tex` (`arXiv:2203.11869v2`):

* Section 4 (, lines 571–574; , lines 576–578):
  `hasGradientAt_fpfPotential`, `gradient_fpfPotential`.
* Section 4 (, lines 589–599; weighted Poisson equation, line 606):
  `fpfJ1_variation_expansion`, `hasDerivAt_fpfJ1_variation`,
  `fpfJ1_firstVariation_eq_zero_iff_solvesWeightedPoisson`,
  `fpfGeneralDriftTarget_eq_fpfDriftTarget`.
* Section 4 (Helmholtz decomposition and mean-field FPF SDE drift, lines 609–616):
  `fpfJ2Excess_helmholtz_decomp`, `fpfJ2Excess_helmholtz_decomp_of_divFree`,
  `fpfUpdateMap_helmholtz`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2203_11869

/-! ### 1. Discrete-Time FPF Update Map (`eq:dX`) -/

section UpdateMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Pointwise Fréchet gradient of `fpfPotential ϕ ψ dt · y` (`eq:f-FPF`, lines 571–574; `eq:dX`,
lines 576–578). -/
theorem hasGradientAt_fpfPotential {ϕ ψ : E → ℝ} {gϕ gψ x : E} (dt y : ℝ)
    (hϕ : HasGradientAt ϕ gϕ x) (hψ : HasGradientAt ψ gψ x) :
    HasGradientAt (fun z ↦ fpfPotential ϕ ψ dt z y) (x + y • gϕ + dt • gψ) x := by
  have hq : HasGradientAt (fun z : E ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0) ((1 : ℝ) • x) x :=
    TauCeti.hasGradientAt_mul_norm_sq_add 1 0 x
  have hq' : HasFDerivAt (fun z : E ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 + 0)
      (InnerProductSpace.toDual ℝ E x) x := by
    simpa only [one_smul] using hq.hasFDerivAt
  have hsum : HasGradientAt ((fun z : E ↦ 1 / 2 * ‖z‖ ^ 2 + 0) + y • ϕ + dt • ψ)
      (x + y • gϕ + dt • gψ) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_add, map_smul, map_smul]
    exact (hq'.add (hϕ.hasFDerivAt.const_smul y)).add (hψ.hasFDerivAt.const_smul dt)
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
    simp only [fpfPotential_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring)

/-- For differentiable `ϕ, ψ`, `gradient (fun x ↦ fpfPotential ϕ ψ dt x y) x` equals
`fpfUpdateMap ϕ ψ x y dt` (`eq:dX`, lines 576–578). -/
theorem gradient_fpfPotential {ϕ ψ : E → ℝ} {x : E} (dt y : ℝ)
    (hϕ : DifferentiableAt ℝ ϕ x) (hψ : DifferentiableAt ℝ ψ x) :
    gradient (fun z ↦ fpfPotential ϕ ψ dt z y) x = fpfUpdateMap ϕ ψ x y dt := by
  rw [fpfUpdateMap_def]
  exact (hasGradientAt_fpfPotential dt y hϕ.hasGradientAt hψ.hasGradientAt).gradient

end UpdateMap

/-! ### 2. Divergence Theorem, Weighted Poisson Equation, and Helmholtz Decomposition -/

section EulerLagrangeAndHelmholtz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Divergence theorem against a compactly supported `C¹` test function on `E`:
`∫ ⟪V x, ∇g x⟫ ∂volume = -∫ g x * div V x ∂volume`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_trace [MeasurableSpace E] [BorelSpace E]
    {V : E → E} (hV : ContDiff ℝ 1 V) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) :
    ∫ x, ⟪V x, gradient g x⟫ ∂(volume : Measure E) =
      -∫ x, g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂(volume : Measure E) := by
  obtain ⟨L, hLg⟩ := hg.lipschitzWith_of_hasCompactSupport hgc one_ne_zero
  let b := stdOrthonormalBasis ℝ E
  have hibp : ∀ i,
      ∫ x, fderiv ℝ g x (b i) * ⟪V x, b i⟫ ∂(volume : Measure E) =
        -∫ x, g x * ⟪fderiv ℝ V x (b i), b i⟫ ∂(volume : Measure E) := by
    intro i
    have hV_i : ContDiff ℝ 1 (fun z ↦ ⟪V z, b i⟫) := hV.inner (𝕜 := ℝ) contDiff_const
    have hline : ∀ x, lineDeriv ℝ g x (b i) = fderiv ℝ g x (b i) := fun x ↦
      (hg.differentiable one_ne_zero x).lineDeriv_eq_fderiv
    have hderiv_i : ∀ x, fderiv ℝ (fun z ↦ ⟪V z, b i⟫) x (b i) = ⟪fderiv ℝ V x (b i), b i⟫ := by
      intro x
      have hd := (hV.differentiable one_ne_zero x).hasFDerivAt.inner (𝕜 := ℝ)
        (hasFDerivAt_const (b i) x)
      rw [hd.fderiv]
      simp [real_inner_comm]
    have hraw := TauCeti.integral_lineDeriv_mul_eq_neg_of_contDiffOn (μ := volume)
      isOpen_univ hV_i.contDiffOn hLg hgc (subset_univ _) (b i)
    simpa only [hline, hderiv_i] using hraw
  have hsupp_fderiv : ∀ i, HasCompactSupport (fun x ↦ fderiv ℝ g x (b i)) :=
    fun i ↦ (hgc.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L (b i)) rfl
  have hint1 : ∀ i,
      Integrable (fun x ↦ fderiv ℝ g x (b i) * ⟪V x, b i⟫) (volume : Measure E) := by
    intro i
    exact (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hV.continuous.inner continuous_const)).integrable_of_hasCompactSupport
        ((hsupp_fderiv i).mul_right)
  have hint2 : ∀ i,
      Integrable (fun x ↦ g x * ⟪fderiv ℝ V x (b i), b i⟫) (volume : Measure E) := by
    intro i
    exact (hg.continuous.mul (((hV.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner
      continuous_const)).integrable_of_hasCompactSupport hgc.mul_right
  have hpoint1 : ∀ x, ⟪V x, gradient g x⟫ = ∑ i, fderiv ℝ g x (b i) * ⟪V x, b i⟫ := by
    intro x
    rw [real_inner_comm, ← b.sum_repr (gradient g x)]
    simp only [sum_inner, real_inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgrad := hasGradientAt_iff_hasFDerivAt.mp
      (hg.differentiable one_ne_zero x).hasGradientAt
    have hrep : b.repr (gradient g x) i = fderiv ℝ g x (b i) := by
      rw [b.repr_apply_apply, real_inner_comm, ← InnerProductSpace.toDual_apply_apply,
        hgrad.fderiv]
    rw [hrep, real_inner_comm (b i)]
  have hpoint2 : ∀ x, g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
      ∑ i, g x * ⟪fderiv ℝ V x (b i), b i⟫ := by
    intro x
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp [Matrix.trace, Finset.mul_sum, LinearMap.toMatrix_apply, b.repr_apply_apply,
      real_inner_comm]
  simp_rw [hpoint1, hpoint2]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint1 i),
    MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint2 i), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hibp i

/-- Global divergence theorem on `E` via smooth radial bump cutoffs and dominated convergence:
if `|g| * ‖V‖`, `⟪V, ∇g⟫`, and `g * div V` are `volume`-integrable, then
`∫ ⟪V x, ∇g x⟫ ∂volume = -∫ g x * div V x ∂volume`. -/
theorem integral_inner_gradient_eq_neg_integral_mul_trace_global
    [MeasurableSpace E] [BorelSpace E]
    {V : E → E} (hV : ContDiff ℝ 1 V) {g : E → ℝ} (hg : ContDiff ℝ 1 g)
    (hint_flux : Integrable (fun x ↦ |g x| * ‖V x‖) (volume : Measure E))
    (hint_lhs : Integrable (fun x ↦ ⟪V x, gradient g x⟫) (volume : Measure E))
    (hint_rhs : Integrable (fun x ↦
      g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) (volume : Measure E)) :
    ∫ x, ⟪V x, gradient g x⟫ ∂(volume : Measure E) =
      -∫ x, g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ∂(volume : Measure E) := by
  obtain ⟨χ₀, hrIn, hrOut⟩ :
      ∃ χ₀ : ContDiffBump (0 : E), χ₀.rIn = 1 ∧ χ₀.rOut = 2 :=
    ⟨⟨1, 2, zero_lt_one, one_lt_two⟩, rfl, rfl⟩
  have hχ₀_smooth : ContDiff ℝ 1 χ₀ := χ₀.contDiff
  obtain ⟨Cχ, hCχ⟩ := (isCompact_closedBall (0 : E) 2).exists_bound_of_continuousOn
    (hχ₀_smooth.continuous_fderiv one_ne_zero).continuousOn
  set M := max Cχ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hχ₀_grad : ∀ z, ‖gradient χ₀ z‖ ≤ M := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : E) 2
    · rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact (hCχ z hz).trans (le_max_left _ _)
    · have hnot : z ∉ tsupport χ₀ := by
        rw [χ₀.tsupport_eq, hrOut]
        exact hz
      rw [TauCeti.gradient_of_notMem_tsupport hnot, norm_zero]
      exact hM0
  let χ : ℕ → E → ℝ := fun n x ↦ χ₀ (((n + 1 : ℝ)⁻¹) • x)
  have hχ_smooth : ∀ n, ContDiff ℝ 1 (χ n) := fun n ↦
    hχ₀_smooth.comp (contDiff_const.smul contDiff_id)
  have hχ_supp : ∀ n, HasCompactSupport (χ n) := by
    intro n
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 * (n + 1 : ℝ))) fun x hx ↦ ?_
    apply χ₀.zero_of_le_dist
    rw [hrOut]
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hχ_bound : ∀ n x, ‖χ n x‖ ≤ 1 := by
    intro n x
    rw [Real.norm_of_nonneg χ₀.nonneg]
    exact χ₀.le_one
  have hχ_grad_bound : ∀ n x, ‖gradient (χ n) x‖ ≤ M / (n + 1 : ℝ) := by
    intro n x
    have hc : HasGradientAt (χ n)
        (((n + 1 : ℝ)⁻¹) • gradient χ₀ (((n + 1 : ℝ)⁻¹) • x)) x := by
      have hlin : HasFDerivAt (fun z : E ↦ ((n + 1 : ℝ)⁻¹) • z)
          (((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ E) x :=
        (hasFDerivAt_id x).const_smul ((n + 1 : ℝ)⁻¹)
      have hgrad : HasFDerivAt (χ n)
          ((InnerProductSpace.toDual ℝ E (gradient χ₀ (((n + 1 : ℝ)⁻¹) • x))).comp
            (((n + 1 : ℝ)⁻¹) • ContinuousLinearMap.id ℝ E)) x :=
        ((hχ₀_smooth.differentiable one_ne_zero _).hasGradientAt.hasFDerivAt).comp x hlin
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hgrad.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp
    rw [hc.gradient, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hχ₀_grad _) (by positivity)
  have htrace_cont :
      Continuous (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)) := by
    have hlin : Continuous (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ) :=
      LinearMap.continuous_of_finiteDimensional _
    exact hlin.comp (hV.continuous_fderiv one_ne_zero)
  let F : E → ℝ := fun x ↦
    ⟪V x, gradient g x⟫ + g x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E)
  have hF_int : Integrable F (volume : Measure E) := hint_lhs.add hint_rhs
  have hlim_lhs : Tendsto (fun n ↦ ∫ x, χ n x * F x ∂(volume : Measure E))
      atTop (𝓝 (∫ x, F x ∂(volume : Measure E))) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖F x‖)
      (fun n ↦ (hχ_smooth n).continuous.aestronglyMeasurable.mul hF_int.aestronglyMeasurable)
      hF_int.norm (fun n ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bound n x)
    · suffices h1 : ∀ᶠ n : ℕ in atTop, χ n x = 1 by
        refine Tendsto.congr'
          (by filter_upwards [h1] with n hn; simp [hn]) tendsto_const_nhds
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      filter_upwards [eventually_ge_atTop N] with n hn
      apply χ₀.one_of_mem_closedBall
      rw [Metric.mem_closedBall, hrIn, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos (by positivity), inv_mul_eq_div, div_le_one (by positivity)]
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
  have hstep : ∀ n, ∫ x, χ n x * F x ∂(volume : Measure E) =
      -∫ x, g x * ⟪V x, gradient (χ n) x⟫ ∂(volume : Measure E) := by
    intro n
    have hibp := integral_inner_gradient_eq_neg_integral_mul_trace hV
      ((hχ_smooth n).mul hg) ((hχ_supp n).mul_right)
    have hgrad_prod : ∀ x, gradient (fun z ↦ χ n z * g z) x =
        χ n x • gradient g x + g x • gradient (χ n) x := by
      intro x
      have h1 := ((hχ_smooth n).differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
      have h2 := (hg.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
      exact h1.mul h2
    have hsplit : ∀ x, ⟪V x, gradient (fun z ↦ χ n z * g z) x⟫ +
        (χ n x * g x) * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) =
        χ n x * F x + g x * ⟪V x, gradient (χ n) x⟫ := by
      intro x
      rw [hgrad_prod, inner_add_right, inner_smul_right, inner_smul_right]
      simp only [F]
      ring
    have hint_a : Integrable (fun x ↦ χ n x * F x) (volume : Measure E) :=
      hF_int.bdd_mul (hχ_smooth n).continuous.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ hχ_bound n x)
    have hsupp_gradχ : HasCompactSupport (gradient (χ n)) := (hχ_supp n).gradient
    have hint_b : Integrable (fun x ↦ g x * ⟪V x, gradient (χ n) x⟫) (volume : Measure E) := by
      have hsupp : HasCompactSupport (fun x ↦ g x * ⟪V x, gradient (χ n) x⟫) := by
        refine HasCompactSupport.of_support_subset_isCompact hsupp_gradχ.isCompact
          fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_
        simp [h0]
      exact (hg.continuous.mul (hV.continuous.inner
        ((hχ_smooth n).continuous_gradient one_ne_zero))).integrable_of_hasCompactSupport hsupp
    have hint_c : Integrable
        (fun x ↦ (χ n x * g x) * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
        (volume : Measure E) :=
      (((hχ_smooth n).continuous.mul hg.continuous).mul
        htrace_cont).integrable_of_hasCompactSupport ((hχ_supp n).mul_right).mul_right
    have hzero : ∫ x, (⟪V x, gradient (fun z ↦ χ n z * g z) x⟫ +
        (χ n x * g x) * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E))
        ∂(volume : Measure E) = 0 := by
      have hsupp_prod_grad : HasCompactSupport (gradient (fun z ↦ χ n z * g z)) :=
        ((hχ_supp n).mul_right).gradient
      have hsupp_g : HasCompactSupport (fun x ↦ ⟪V x, gradient (fun z ↦ χ n z * g z) x⟫) := by
        refine HasCompactSupport.of_support_subset_isCompact hsupp_prod_grad.isCompact
          fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_
        simp [h0]
      have hint_g : Integrable (fun x ↦ ⟪V x, gradient (fun z ↦ χ n z * g z) x⟫)
          (volume : Measure E) :=
        (hV.continuous.inner (((hχ_smooth n).mul hg).continuous_gradient
          one_ne_zero)).integrable_of_hasCompactSupport hsupp_g
      rw [MeasureTheory.integral_add hint_g hint_c, hibp]
      ring
    simp_rw [hsplit] at hzero
    rw [MeasureTheory.integral_add hint_a hint_b] at hzero
    linarith
  have hlim_rhs : Tendsto (fun n ↦ -∫ x, g x * ⟪V x, gradient (χ n) x⟫ ∂(volume : Measure E))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h0_bound : Tendsto
        (fun n : ℕ ↦ (M / (n + 1 : ℝ)) * ∫ x, |g x| * ‖V x‖ ∂(volume : Measure E))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ M / (n + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.mul_const (∫ x, |g x| * ‖V x‖ ∂(volume : Measure E))
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h0_bound
    rw [norm_neg]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbound_int : Integrable (fun x ↦ (M / (n + 1 : ℝ)) * (|g x| * ‖V x‖))
        (volume : Measure E) := hint_flux.const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      hbound_int (Filter.Eventually.of_forall fun x ↦ ?_)).trans ?_
    · beta_reduce
      rw [norm_mul, Real.norm_eq_abs]
      calc |g x| * ‖⟪V x, gradient (χ n) x⟫‖
          ≤ |g x| * (‖V x‖ * ‖gradient (χ n) x‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (abs_nonneg _)
        _ ≤ |g x| * (‖V x‖ * (M / (n + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hχ_grad_bound n x) (norm_nonneg _)) (abs_nonneg _)
        _ = (M / (n + 1 : ℝ)) * (|g x| * ‖V x‖) := by ring
    · rw [integral_const_mul]
  have hF_zero : ∫ x, F x ∂(volume : Measure E) = 0 :=
    tendsto_nhds_unique hlim_lhs (by simpa only [hstep] using hlim_rhs)
  simp only [F] at hF_zero
  rw [MeasureTheory.integral_add hint_lhs hint_rhs] at hF_zero
  linarith

/-- Quadratic perturbation expansion of `fpfJ1` along `ϕ + t • δϕ`. -/
theorem fpfJ1_variation_expansion [MeasurableSpace E]
    {μ : Measure E} {h ϕ δϕ : E → ℝ} {σw t : ℝ}
    (hϕ : Differentiable ℝ ϕ) (hδϕ : Differentiable ℝ δϕ)
    (hint0 : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 -
      ϕ x * (h x - ∫ z, h z ∂μ)) μ)
    (hint1 : Integrable (fun x ↦ σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
      δϕ x * (h x - ∫ z, h z ∂μ)) μ)
    (hint2 : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2) μ) :
    fpfJ1 μ h (fun x ↦ ϕ x + t * δϕ x) σw =
      fpfJ1 μ h ϕ σw +
        t * (∫ x, (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
          δϕ x * (h x - ∫ z, h z ∂μ)) ∂μ) +
        t ^ 2 * ((σw ^ 2 / 2) * ∫ x, ‖gradient δϕ x‖ ^ 2 ∂μ) := by
  have hgrad : ∀ x, gradient (fun z ↦ ϕ z + t * δϕ z) x =
      gradient ϕ x + t • gradient δϕ x := by
    intro x
    refine HasGradientAt.gradient ?_
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul]
    exact (hϕ x).hasGradientAt.hasFDerivAt.add ((hδϕ x).hasGradientAt.hasFDerivAt.const_smul t)
  have hpoint : ∀ x,
      (σw ^ 2 / 2) * ‖gradient (fun z ↦ ϕ z + t * δϕ z) x‖ ^ 2 -
        (ϕ x + t * δϕ x) * (h x - ∫ z, h z ∂μ) =
      ((σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 - ϕ x * (h x - ∫ z, h z ∂μ)) +
        (t * (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂μ)) +
          t ^ 2 * ((σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2)) := by
    intro x
    rw [hgrad, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  simp only [fpfJ1_def]
  simp_rw [hpoint]
  have hint1' : Integrable (fun x ↦ t * (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
      δϕ x * (h x - ∫ z, h z ∂μ))) μ := hint1.const_mul t
  have hint2' : Integrable (fun x ↦ t ^ 2 * ((σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2)) μ :=
    hint2.const_mul (t ^ 2)
  have hint12 : Integrable (fun x ↦
      t * (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂μ)) +
        t ^ 2 * ((σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2)) μ := hint1'.add hint2'
  rw [MeasureTheory.integral_add hint0 hint12, MeasureTheory.integral_add hint1' hint2',
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

/-- Directional derivative of `fpfJ1` at `t = 0` along `δϕ`. -/
theorem hasDerivAt_fpfJ1_variation [MeasurableSpace E]
    {μ : Measure E} {h ϕ δϕ : E → ℝ} {σw : ℝ}
    (hϕ : Differentiable ℝ ϕ) (hδϕ : Differentiable ℝ δϕ)
    (hint0 : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 -
      ϕ x * (h x - ∫ z, h z ∂μ)) μ)
    (hint1 : Integrable (fun x ↦ σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
      δϕ x * (h x - ∫ z, h z ∂μ)) μ)
    (hint2 : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2) μ) :
    HasDerivAt (fun t ↦ fpfJ1 μ h (fun x ↦ ϕ x + t * δϕ x) σw)
      (∫ x, (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂μ)) ∂μ) 0 := by
  have heq : (fun t ↦ fpfJ1 μ h (fun x ↦ ϕ x + t * δϕ x) σw) =
      fun t ↦ fpfJ1 μ h ϕ σw +
        t * (∫ x, (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂μ)) ∂μ) +
        t ^ 2 * ((σw ^ 2 / 2) * ∫ x, ‖gradient δϕ x‖ ^ 2 ∂μ) := by
    ext t
    exact fpfJ1_variation_expansion hϕ hδϕ hint0 hint1 hint2
  rw [heq]
  have hd : HasDerivAt (fun t : ℝ ↦ fpfJ1 μ h ϕ σw +
      t * (∫ x, (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂μ)) ∂μ) +
      t ^ 2 * ((σw ^ 2 / 2) * ∫ x, ‖gradient δϕ x‖ ^ 2 ∂μ))
      (0 + 1 * (∫ x, (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂μ)) ∂μ) +
        (2 * (0 : ℝ) ^ 1) * ((σw ^ 2 / 2) * ∫ x, ‖gradient δϕ x‖ ^ 2 ∂μ)) 0 :=
    ((hasDerivAt_const 0 _).add ((hasDerivAt_id 0).mul_const _)).add
      ((hasDerivAt_pow 2 0).mul_const _)
  simpa using hd

/-- First-order Euler–Lagrange optimality condition (`main.tex` line 606): for `P_X = p dx`
with smooth positive density `p`, `fpfJ1 P_X h ϕ σw` has vanishing first variation along all
compactly supported `C²` test functions `δϕ` if and only if `SolvesWeightedPoisson P_X p h ϕ σw`. -/
theorem fpfJ1_firstVariation_eq_zero_iff_solvesWeightedPoisson
    [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} {p h ϕ : E → ℝ} {σw : ℝ}
    (hPX : P_X = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_smooth : ContDiff ℝ 1 p) (hp_pos : ∀ x, 0 < p x)
    (hh_cont : Continuous h)
    (hϕ_smooth : ContDiff ℝ 2 ϕ)
    (hint0 : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient ϕ x‖ ^ 2 -
      ϕ x * (h x - ∫ z, h z ∂P_X)) P_X)
    (hσw : σw ≠ 0) :
    (∀ δϕ : E → ℝ, ContDiff ℝ 2 δϕ → HasCompactSupport δϕ →
      deriv (fun t ↦ fpfJ1 P_X h (fun x ↦ ϕ x + t * δϕ x) σw) 0 = 0) ↔
      SolvesWeightedPoisson P_X p h ϕ σw := by
  have hp_nonneg : ∀ x, 0 ≤ p x := fun x ↦ (hp_pos x).le
  let pNN : E → ℝ≥0 := fun x ↦ ⟨p x, hp_nonneg x⟩
  have hpNN_coe : ∀ x, (pNN x : ℝ) = p x := fun _ ↦ rfl
  have hpNN_meas : Measurable pNN := (hp_smooth.continuous.subtype_mk hp_nonneg).measurable
  have hPX_coe : P_X = (volume : Measure E).withDensity (fun x ↦ (pNN x : ℝ≥0∞)) := by
    rw [hPX]
    congr 1
    ext x
    exact ENNReal.ofReal_eq_coe_nnreal (hp_nonneg x)
  have hV_smooth : ContDiff ℝ 1 (fun x ↦ p x • gradient ϕ x) :=
    hp_smooth.smul (hϕ_smooth.gradient_right (by norm_num))
  have htrace_cont : Continuous (fun x ↦
      LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E)) := by
    have hlin : Continuous (LinearMap.trace ℝ E ∘ₗ ContinuousLinearMap.coeLM ℝ) :=
      LinearMap.continuous_of_finiteDimensional _
    exact hlin.comp (hV_smooth.continuous_fderiv one_ne_zero)
  let R : E → ℝ := fun x ↦
    -σw ^ 2 * LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) -
      p x * (h x - ∫ z, h z ∂P_X)
  have hR_cont : Continuous R :=
    (continuous_const.mul htrace_cont).sub
      (hp_smooth.continuous.mul (hh_cont.sub continuous_const))
  have hvar_eq : ∀ δϕ : E → ℝ, ContDiff ℝ 2 δϕ → HasCompactSupport δϕ →
      deriv (fun t ↦ fpfJ1 P_X h (fun x ↦ ϕ x + t * δϕ x) σw) 0 =
        ∫ x, δϕ x * R x ∂(volume : Measure E) := by
    intro δϕ hδϕ hδϕ_supp
    have hint1_vol : Integrable (fun x ↦ p x * (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
        δϕ x * (h x - ∫ z, h z ∂P_X))) (volume : Measure E) := by
      have hsupp : HasCompactSupport (fun x ↦ p x * (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
          δϕ x * (h x - ∫ z, h z ∂P_X))) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (hδϕ_supp.isCompact.union hδϕ_supp.gradient.isCompact) fun x hx ↦ ?_
        by_contra hnot
        simp only [Set.mem_union, not_or] at hnot
        have h1 : δϕ x = 0 := by_contra fun hne ↦ hnot.1 (subset_tsupport _ hne)
        have h2 : gradient δϕ x = 0 := by_contra fun hne ↦ hnot.2 (subset_tsupport _ hne)
        rw [Function.mem_support, h1, h2] at hx
        simp at hx
      exact (hp_smooth.continuous.mul ((continuous_const.mul
        ((hϕ_smooth.continuous_gradient (by norm_num)).inner
          (hδϕ.continuous_gradient (by norm_num)))).sub
        (hδϕ.continuous.mul (hh_cont.sub continuous_const)))).integrable_of_hasCompactSupport
          hsupp
    have hint1 : Integrable (fun x ↦ σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
        δϕ x * (h x - ∫ z, h z ∂P_X)) P_X := by
      let f : E → ℝ := fun x ↦
        σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂P_X)
      change Integrable f P_X
      rw [hPX_coe, integrable_withDensity_iff_integrable_smul hpNN_meas]
      simp_rw [NNReal.smul_def, hpNN_coe, smul_eq_mul]
      exact hint1_vol
    have hint2_vol : Integrable (fun x ↦ p x * ((σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2))
        (volume : Measure E) := by
      have hsupp : HasCompactSupport (fun x ↦ p x * ((σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2)) := by
        refine HasCompactSupport.of_support_subset_isCompact hδϕ_supp.gradient.isCompact
          fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_
        simp [h0]
      exact (hp_smooth.continuous.mul (continuous_const.mul
        ((hδϕ.continuous_gradient (by norm_num)).norm.pow 2))).integrable_of_hasCompactSupport
          hsupp
    have hint2 : Integrable (fun x ↦ (σw ^ 2 / 2) * ‖gradient δϕ x‖ ^ 2) P_X := by
      rw [hPX_coe, integrable_withDensity_iff_integrable_smul hpNN_meas]
      simp_rw [NNReal.smul_def, hpNN_coe, smul_eq_mul]
      exact hint2_vol
    have h_meas_eq :
        ∫ x, (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
          δϕ x * (h x - ∫ z, h z ∂P_X)) ∂P_X =
          ∫ x, (pNN x : ℝ) • (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
            δϕ x * (h x - ∫ z, h z ∂P_X)) ∂(volume : Measure E) := by
      let f : E → ℝ := fun x ↦
        σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ - δϕ x * (h x - ∫ z, h z ∂P_X)
      change ∫ x, f x ∂P_X = ∫ x, (pNN x : ℝ) • f x ∂(volume : Measure E)
      rw [hPX_coe, integral_withDensity_eq_integral_smul hpNN_meas]
      simp_rw [NNReal.smul_def]
    rw [(hasDerivAt_fpfJ1_variation (hϕ_smooth.differentiable (by norm_num))
      (hδϕ.differentiable (by norm_num)) hint0 hint1 hint2).deriv, h_meas_eq]
    have hibp := integral_inner_gradient_eq_neg_integral_mul_trace hV_smooth
      (hδϕ.of_le (by norm_num)) hδϕ_supp
    have hint_a : Integrable (fun x ↦ σw ^ 2 * ⟪p x • gradient ϕ x, gradient δϕ x⟫)
        (volume : Measure E) := by
      have hsupp : HasCompactSupport (fun x ↦ σw ^ 2 * ⟪p x • gradient ϕ x, gradient δϕ x⟫) := by
        refine HasCompactSupport.of_support_subset_isCompact hδϕ_supp.gradient.isCompact
          fun x hx ↦ subset_tsupport _ fun h0 ↦ hx ?_
        simp [h0]
      exact (continuous_const.mul ((hp_smooth.continuous.smul
        (hϕ_smooth.continuous_gradient (by norm_num))).inner
        (hδϕ.continuous_gradient (by norm_num)))).integrable_of_hasCompactSupport hsupp
    have hint_b : Integrable (fun x ↦ δϕ x * (p x * (h x - ∫ z, h z ∂P_X)))
        (volume : Measure E) :=
      (hδϕ.continuous.mul (hp_smooth.continuous.mul
        (hh_cont.sub continuous_const))).integrable_of_hasCompactSupport hδϕ_supp.mul_right
    have hsplit : ∀ x, (pNN x : ℝ) • (σw ^ 2 * ⟪gradient ϕ x, gradient δϕ x⟫ -
        δϕ x * (h x - ∫ z, h z ∂P_X)) =
        σw ^ 2 * ⟪p x • gradient ϕ x, gradient δϕ x⟫ -
          δϕ x * (p x * (h x - ∫ z, h z ∂P_X)) := by
      intro x
      rw [hpNN_coe, smul_eq_mul, inner_smul_left]
      simp only [conj_trivial]
      ring
    simp_rw [hsplit]
    rw [MeasureTheory.integral_sub hint_a hint_b, integral_const_mul, hibp]
    have hint_c : Integrable (fun x ↦ δϕ x * (-σw ^ 2 * LinearMap.trace ℝ E
        (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E))) (volume : Measure E) :=
      (hδϕ.continuous.mul (continuous_const.mul htrace_cont)).integrable_of_hasCompactSupport
        hδϕ_supp.mul_right
    calc σw ^ 2 * (-∫ x, δϕ x * LinearMap.trace ℝ E
            (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) ∂(volume : Measure E)) -
          ∫ x, δϕ x * (p x * (h x - ∫ z, h z ∂P_X)) ∂(volume : Measure E)
        = (∫ x, δϕ x * (-σw ^ 2 * LinearMap.trace ℝ E
            (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E)) ∂(volume : Measure E)) -
          ∫ x, δϕ x * (p x * (h x - ∫ z, h z ∂P_X)) ∂(volume : Measure E) := by
          rw [mul_neg, ← integral_const_mul, ← integral_neg]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          ring
      _ = ∫ x, (δϕ x * (-σw ^ 2 * LinearMap.trace ℝ E
            (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E)) -
            δϕ x * (p x * (h x - ∫ z, h z ∂P_X))) ∂(volume : Measure E) :=
          (MeasureTheory.integral_sub hint_c hint_b).symm
      _ = ∫ x, δϕ x * R x ∂(volume : Measure E) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          simp only [R]
          ring
  constructor
  · intro hzero x hpx
    have hRx : R x = 0 := by
      by_contra hne
      have hpos_or_neg : 0 < R x ∨ R x < 0 := lt_or_gt_of_ne (Ne.symm hne)
      suffices hcontra : ∀ (S : E → ℝ), Continuous S → 0 < S x →
          (∀ δϕ : E → ℝ, ContDiff ℝ 2 δϕ → HasCompactSupport δϕ →
            ∫ z, δϕ z * S z ∂(volume : Measure E) = 0) → False by
        rcases hpos_or_neg with hpos | hneg
        · exact hcontra R hR_cont hpos fun δϕ h1 h2 ↦ by
            rw [← hvar_eq δϕ h1 h2]
            exact hzero δϕ h1 h2
        · exact hcontra (fun z ↦ -R z) hR_cont.neg (neg_pos.mpr hneg) fun δϕ h1 h2 ↦ by
            have := hzero δϕ h1 h2
            rw [hvar_eq δϕ h1 h2] at this
            simp only [mul_neg, integral_neg, neg_eq_zero]
            exact this
      intro S hS_cont hSx hS_zero
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousAt_iff.mp hS_cont.continuousAt (S x / 2)
        (half_pos hSx)
      obtain ⟨χ, hrInχ, hrOutχ⟩ :
          ∃ χ : ContDiffBump x, χ.rIn = r / 2 ∧ χ.rOut = r :=
        ⟨⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩, rfl, rfl⟩
      have hχ_c1 : ContDiff ℝ 1 χ := χ.contDiff
      have hχ_c2 : ContDiff ℝ 2 χ := χ.contDiff
      have hnonneg : 0 ≤ᶠ[ae (volume : Measure E)] fun z ↦ χ z * S z := by
        refine Filter.Eventually.of_forall fun z ↦ ?_
        by_cases hz : z ∈ Metric.ball x r
        · have hSz : S x / 2 < S z := by
            have hdist := hr_ball hz
            rw [Real.dist_eq, abs_lt] at hdist
            linarith
          exact mul_nonneg χ.nonneg (by linarith)
        · have hχz : χ z = 0 := χ.zero_of_le_dist (by
            rw [hrOutχ]
            simpa [Metric.mem_ball, dist_comm] using hz)
          simp [hχz]
      have hint_χS : Integrable (fun z ↦ χ z * S z) (volume : Measure E) :=
        (hχ_c1.continuous.mul hS_cont).integrable_of_hasCompactSupport
          χ.hasCompactSupport.mul_right
      have hsupp_pos : 0 < (volume : Measure E) (Function.support fun z ↦ χ z * S z) := by
        have hsub : Metric.ball x (r / 2) ⊆ Function.support (fun z ↦ χ z * S z) := by
          intro z hz
          have hχ1 : χ z = 1 := χ.one_of_mem_closedBall (by
            rw [hrInχ]
            exact Metric.ball_subset_closedBall hz)
          have hz' : z ∈ Metric.ball x r := Metric.ball_subset_ball (half_le_self hr_pos.le) hz
          have hSz : S x / 2 < S z := by
            have hdist := hr_ball hz'
            rw [Real.dist_eq, abs_lt] at hdist
            linarith
          simp only [Function.mem_support, ne_eq, hχ1, one_mul]
          linarith
        exact (pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos (Metric.ball x (r / 2))
          Metric.isOpen_ball (Metric.nonempty_ball.mpr (half_pos hr_pos)))).trans_le
          (measure_mono hsub)
      have hint_pos : 0 < ∫ z, χ z * S z ∂(volume : Measure E) :=
        (integral_pos_iff_support_of_nonneg_ae hnonneg hint_χS).mpr hsupp_pos
      have h0 := hS_zero χ hχ_c2 χ.hasCompactSupport
      linarith
    have hσ2 : σw ^ 2 ≠ 0 := pow_ne_zero 2 hσw
    simp only [R] at hRx
    rw [neg_div']
    field_simp [hpx, hσ2] at hRx ⊢
    linarith
  · intro hwp δϕ hδϕ hδϕ_supp
    rw [hvar_eq δϕ hδϕ hδϕ_supp]
    have hσ2 : σw ^ 2 ≠ 0 := pow_ne_zero 2 hσw
    have hpoint : ∀ x, δϕ x * R x = 0 := by
      intro x
      have hx := hwp x (hp_pos x).ne'
      simp only [R]
      rw [neg_div'] at hx
      field_simp [hσ2, (hp_pos x).ne'] at hx
      have : -σw ^ 2 * LinearMap.trace ℝ E
          (fderiv ℝ (fun z ↦ p z • gradient ϕ z) x : E →ₗ[ℝ] E) -
          p x * (h x - ∫ z, h z ∂P_X) = 0 := by linarith
      rw [this, mul_zero]
    simp_rw [hpoint]
    exact integral_zero _ _

/-- Equivalence of the general Euler–Lagrange drift `fpfGeneralDriftTarget` and the FPF drift
`fpfDriftTarget` when `SolvesWeightedPoisson` holds (`eq:J-FPF`, lines 589–599;
`main.tex` line 606). -/
theorem fpfGeneralDriftTarget_eq_fpfDriftTarget [MeasurableSpace E]
    {μ : Measure E} {p h ϕ : E → ℝ} {σw : ℝ} {x : E}
    (hwp : SolvesWeightedPoisson μ p h ϕ σw) (hpx : p x ≠ 0) (hσw : σw ≠ 0) :
    fpfGeneralDriftTarget p h ϕ σw x = fpfDriftTarget μ h ϕ σw x := by
  have hx := hwp x hpx
  have hσ2 : σw ^ 2 ≠ 0 := pow_ne_zero 2 hσw
  rw [fpfGeneralDriftTarget_def, fpfDriftTarget_def]
  congr 2
  field_simp [hσ2] at hx ⊢
  linarith

/-- Orthogonal Helmholtz decomposition of `fpfJ2Excess` (`main.tex` lines 609–610): when
`∇ψBar = v + ξ` and `∫ ⟪∇ψ - ∇ψBar, ξ⟫ ∂μ = 0`, `ψBar` minimizes `fpfJ2Excess` over `ψ`. -/
theorem fpfJ2Excess_helmholtz_decomp [MeasurableSpace E]
    {μ : Measure E} {h ϕ ψ ψBar : E → ℝ} {ξ : E → E} {σw : ℝ}
    (hdecomp : (fun x ↦ gradient ψBar x) = fun x ↦ fpfDriftTarget μ h ϕ σw x + ξ x)
    (horth : ∫ x, ⟪gradient ψ x - gradient ψBar x, ξ x⟫ ∂μ = 0)
    (hint1 : Integrable (fun x ↦ ‖gradient ψ x - gradient ψBar x‖ ^ 2) μ)
    (hint2 : Integrable (fun x ↦ ⟪gradient ψ x - gradient ψBar x, ξ x⟫) μ)
    (hint3 : Integrable (fun x ↦ ‖ξ x‖ ^ 2) μ) :
    fpfJ2Excess μ h ϕ ψ σw =
      fpfJ2Excess μ h ϕ ψBar σw +
        (1 / 2 : ℝ) * ∫ x, ‖gradient ψ x - gradient ψBar x‖ ^ 2 ∂μ := by
  have hbar : ∀ x, gradient ψBar x - fpfDriftTarget μ h ϕ σw x = ξ x := fun x ↦ by
    rw [congr_fun hdecomp x]
    abel
  have hpoint : ∀ x,
      (1 / 2 : ℝ) * ‖gradient ψ x - fpfDriftTarget μ h ϕ σw x‖ ^ 2 =
        (1 / 2 : ℝ) * ‖gradient ψBar x - fpfDriftTarget μ h ϕ σw x‖ ^ 2 +
          ((1 / 2 : ℝ) * ‖gradient ψ x - gradient ψBar x‖ ^ 2 +
            ⟪gradient ψ x - gradient ψBar x, ξ x⟫) := by
    intro x
    have h1 : gradient ψ x - fpfDriftTarget μ h ϕ σw x =
        (gradient ψ x - gradient ψBar x) + ξ x := by
      rw [← hbar x]
      abel
    rw [h1, hbar x, norm_add_sq_real]
    ring
  simp only [fpfJ2Excess_def]
  simp_rw [hpoint]
  have hi1 :
      Integrable (fun x ↦ (1 / 2 : ℝ) * ‖gradient ψBar x - fpfDriftTarget μ h ϕ σw x‖ ^ 2)
        μ := by
    have : (fun x ↦ (1 / 2 : ℝ) * ‖gradient ψBar x - fpfDriftTarget μ h ϕ σw x‖ ^ 2) =
        fun x ↦ (1 / 2 : ℝ) * ‖ξ x‖ ^ 2 := by
      ext x
      rw [hbar x]
    rw [this]
    exact hint3.const_mul _
  have hi23 : Integrable (fun x ↦
      (1 / 2 : ℝ) * ‖gradient ψ x - gradient ψBar x‖ ^ 2 +
        ⟪gradient ψ x - gradient ψBar x, ξ x⟫) μ :=
    (hint1.const_mul (1 / 2 : ℝ)).add hint2
  rw [MeasureTheory.integral_add hi1 hi23,
    MeasureTheory.integral_add (hint1.const_mul _) hint2, horth]
  simp_rw [integral_const_mul]
  ring

/-- Deduces the Helmholtz orthogonality and `fpfJ2Excess` optimality of `ψBar` from weighted
divergence-freeness `∇·(p ξ) = 0` (`main.tex` lines 609–610). -/
theorem fpfJ2Excess_helmholtz_decomp_of_divFree [MeasurableSpace E] [BorelSpace E]
    {P_X : Measure E} {p h ϕ ψ ψBar : E → ℝ} {ξ : E → E} {σw : ℝ}
    (hPX : P_X = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (p x)))
    (hp_smooth : ContDiff ℝ 1 p) (hp_nonneg : ∀ x, 0 ≤ p x)
    (hξ_smooth : ContDiff ℝ 1 ξ)
    (hψ_smooth : ContDiff ℝ 1 ψ) (hψBar_smooth : ContDiff ℝ 1 ψBar)
    (hdivFree : ∀ x, LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • ξ z) x : E →ₗ[ℝ] E) = 0)
    (hdecomp : (fun x ↦ gradient ψBar x) = fun x ↦ fpfDriftTarget P_X h ϕ σw x + ξ x)
    (hint_flux : Integrable (fun x ↦ |ψ x - ψBar x| * ‖p x • ξ x‖) (volume : Measure E))
    (hint_cross : Integrable (fun x ↦ ⟪gradient ψ x - gradient ψBar x, ξ x⟫) P_X)
    (hint1 : Integrable (fun x ↦ ‖gradient ψ x - gradient ψBar x‖ ^ 2) P_X)
    (hint3 : Integrable (fun x ↦ ‖ξ x‖ ^ 2) P_X) :
    fpfJ2Excess P_X h ϕ ψ σw =
      fpfJ2Excess P_X h ϕ ψBar σw +
        (1 / 2 : ℝ) * ∫ x, ‖gradient ψ x - gradient ψBar x‖ ^ 2 ∂P_X := by
  let pNN : E → ℝ≥0 := fun x ↦ ⟨p x, hp_nonneg x⟩
  have hpNN_coe : ∀ x, (pNN x : ℝ) = p x := fun _ ↦ rfl
  have hpNN_meas : Measurable pNN := (hp_smooth.continuous.subtype_mk hp_nonneg).measurable
  have hPX_coe : P_X = (volume : Measure E).withDensity (fun x ↦ (pNN x : ℝ≥0∞)) := by
    rw [hPX]
    congr 1
    ext x
    exact ENNReal.ofReal_eq_coe_nnreal (hp_nonneg x)
  have horth : ∫ x, ⟪gradient ψ x - gradient ψBar x, ξ x⟫ ∂P_X = 0 := by
    rw [hPX_coe, integral_withDensity_eq_integral_smul hpNN_meas]
    simp_rw [NNReal.smul_def]
    have hgrad_sub : ∀ x, gradient (fun z ↦ ψ z - ψBar z) x =
        gradient ψ x - gradient ψBar x := by
      intro x
      refine HasGradientAt.gradient ?_
      rw [hasGradientAt_iff_hasFDerivAt, map_sub]
      exact (hψ_smooth.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt.sub
        (hψBar_smooth.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt
    have hrew : ∀ x, (pNN x : ℝ) • ⟪gradient ψ x - gradient ψBar x, ξ x⟫ =
        ⟪p x • ξ x, gradient (fun z ↦ ψ z - ψBar z) x⟫ := by
      intro x
      rw [hpNN_coe, hgrad_sub, real_inner_comm, inner_smul_left, smul_eq_mul]
      simp only [conj_trivial]
    simp_rw [hrew]
    have hint_lhs : Integrable (fun x ↦ ⟪p x • ξ x, gradient (fun z ↦ ψ z - ψBar z) x⟫)
        (volume : Measure E) := by
      have hint_w := hint_cross
      rw [hPX_coe, integrable_withDensity_iff_integrable_smul hpNN_meas] at hint_w
      simp_rw [NNReal.smul_def] at hint_w
      refine hint_w.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      exact hrew x
    have hint_rhs : Integrable (fun x ↦ (ψ x - ψBar x) *
        LinearMap.trace ℝ E (fderiv ℝ (fun z ↦ p z • ξ z) x : E →ₗ[ℝ] E))
        (volume : Measure E) := by
      simp_rw [hdivFree, mul_zero]
      exact integrable_zero _ _ _
    rw [integral_inner_gradient_eq_neg_integral_mul_trace_global
      (V := fun z ↦ p z • ξ z) (hp_smooth.smul hξ_smooth) (hψ_smooth.sub hψBar_smooth)
      hint_flux hint_lhs hint_rhs]
    simp_rw [hdivFree, mul_zero, integral_zero, neg_zero]
  exact fpfJ2Excess_helmholtz_decomp hdecomp horth hint1 hint_cross hint3

/-- Mean-field FPF SDE drift recovery (`main.tex` lines 613–616): substituting
`∇ψBar = v + ξ` into `fpfUpdateMap ϕ ψBar x dZ dt` yields the exact FPF update with
divergence-free term `+ dt • ξ x`. -/
theorem fpfUpdateMap_helmholtz [MeasurableSpace E]
    {μ : Measure E} {h ϕ ψBar : E → ℝ} {ξ : E → E} {σw dZ dt : ℝ} {x : E}
    (hdecomp : (fun z ↦ gradient ψBar z) = fun z ↦ fpfDriftTarget μ h ϕ σw z + ξ z) :
    fpfUpdateMap ϕ ψBar x dZ dt =
      x + (dZ - ((h x + ∫ z, h z ∂μ) / 2) * dt) • gradient ϕ x +
        (dt * (σw ^ 2 / 2)) • fderiv ℝ (gradient ϕ) x (gradient ϕ x) + dt • ξ x := by
  have hψ : gradient ψBar x = fpfDriftTarget μ h ϕ σw x + ξ x := congr_fun hdecomp x
  rw [fpfUpdateMap_def, hψ, fpfDriftTarget_def]
  module

end EulerLagrangeAndHelmholtz

end Papers.arxiv_2203_11869
