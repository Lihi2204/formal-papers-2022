module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadim Saad, Gaurav Gupta, Shima Alizadeh,
   Danielle C. Maddix, "Guiding continuous operator learning through Physics-based boundary
   constraints", arXiv:2212.07477 (v2), https://arxiv.org/abs/2212.07477. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07477.BoundaryOperators
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Continuous Kernel Corrections (Proposition 1)

Formalization of Section 3.1 (`proposition:general`, `src/methods.tex:8-27`) and Appendix B
(`appsec:proof_prop`, `src/appendix.tex:44-90`) of Saad, Gupta, Alizadeh, and Maddix,
*Guiding continuous operator learning through Physics-based boundary constraints*
(`arXiv:2212.07477v2`), proved under standard Lean axioms.

## Main declarations

- **Periodic kernel correction**: arbitrary-measure, restricted-domain, Sobolev
  (`sobolevIntegralOp`), and regular-kernel (`MeasureTheory.regularKernelCLM`) statements
  (`proposition_general_periodic`, `proposition_general_periodic_restrict`,
  `proposition_general_periodic_sobolev`, `proposition_general_periodic_regularKernelCLM`,
  `symmetricPeriodicKernel`, `symmetricPeriodicKernel_memLp`, `periodic_regularKernelCLM_witness`).
- **Dirichlet kernel correction**: atomic-boundary kernel identity
  (`proposition_general_dirichlet`, `proposition_general_dirichlet_ite`,
  `dirichlet_atomic_witness`), the $\varepsilon'$-perturbation corner case when
  $\alpha_{\mathrm{D}}(x_0, 0) = 0$ (`proposition_general_dirichlet_corner`), and the Lebesgue
  measure counterexample (`proposition_general_dirichlet_lebesgue_counterexample`) showing why
  a boundary point mass $\mu(\{x_0\}) = 1$ is necessary.
- **Neumann kernel correction**: differentiation under the integral sign
  (`hasDerivAt_integralKernelOp_of_dominated`), the atomic-boundary derivative identity
  (`proposition_general_neumann`), the $u_0(x_0) = 0$ $\varepsilon'$-perturbation corner case
  (`proposition_general_neumann_corner`), and a concrete non-vacuous smooth-in-$x$ witness on
  `volume.restrict (Set.Ioo 0 1) + Measure.dirac 0` (`neumann_smooth_witness_hasDerivAt`).

## Source correspondence

- Section 3.1 (`src/methods.tex:8-27`, Proposition 1).
- Appendix B (`src/appendix.tex:44-90`).

## Formalization notes

See `README.md#formalization-notes`: the point-indicator kernel formulas for Dirichlet and
Neumann boundary conditions in `src/methods.tex:17-18` and `src/appendix.tex:49-82` vanish under
pure nonatomic Lebesgue measure and require a boundary point mass $\mu(\{x_0\}) = 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_07477

/-! ### 1. Periodic Kernel Correction -/

section PeriodicKernel

/-- Periodic kernel identity (general measure): if the kernel rows at $x_0$ and $x_1$ agree
$\mu$-a.e., then `integralKernelOp μ K u₀ x₀ = integralKernelOp μ K u₀ x₁`. -/
theorem proposition_general_periodic {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ x₁ : E)
    (hK : (fun y ↦ K x₀ y) =ᵐ[μ] (fun y ↦ K x₁ y)) :
    integralKernelOp μ K u₀ x₀ = integralKernelOp μ K u₀ x₁ := by
  simp only [integralKernelOp_apply]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hK] with y hy
  rw [hy]

/-- Periodic kernel identity on a restricted domain: if $K(x_0, y) = K(x_1, y)$ for all
$y \in \Omega$, then `integralKernelOp (μ.restrict Ω)` agrees at $x_0$ and $x_1$. -/
theorem proposition_general_periodic_restrict {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) {Ω : Set E} (hΩ : MeasurableSet Ω)
    (K : E → E → ℝ) (u₀ : E → ℝ) (x₀ x₁ : E)
    (hK : ∀ y ∈ Ω, K x₀ y = K x₁ y) :
    integralKernelOp (μ.restrict Ω) K u₀ x₀ = integralKernelOp (μ.restrict Ω) K u₀ x₁ := by
  refine proposition_general_periodic (μ.restrict Ω) K u₀ x₀ x₁ ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' hΩ]
  exact Filter.Eventually.of_forall hK

/-- Periodic kernel identity for a Sobolev Hilbert–Schmidt operator: if $K \in L^2((a, b)^2)$ and
$K(x_0, y) = K(x_1, y)$ for all $y \in (a, b)$, then the pointwise integral operators on
`sobolevH2IntervalValueL a b k u` agree at $x_0$ and $x_1$, and `sobolevIntegralOp k K hK u` agrees
with `integralKernelOp` a.e. on $(a, b)$. -/
theorem proposition_general_periodic_sobolev {a b : ℝ} (k : ℕ) (K : ℝ → ℝ → ℝ)
    (hK : MeasureTheory.MemLp (Function.uncurry K) 2
      ((MeasureTheory.volume.restrict (Set.Ioo a b)).prod
        (MeasureTheory.volume.restrict (Set.Ioo a b))))
    (u : sobolevH2Interval a b k) {x₀ x₁ : ℝ}
    (hrow : ∀ y ∈ Set.Ioo a b, K x₀ y = K x₁ y) :
    integralKernelOp (MeasureTheory.volume.restrict (Set.Ioo a b)) K
      (sobolevH2IntervalValueL a b k u) x₀ =
      integralKernelOp (MeasureTheory.volume.restrict (Set.Ioo a b)) K
        (sobolevH2IntervalValueL a b k u) x₁ ∧
    (sobolevIntegralOp k K hK u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo a b)]
      fun x ↦ integralKernelOp (MeasureTheory.volume.restrict (Set.Ioo a b)) K
        (sobolevH2IntervalValueL a b k u) x := by
  refine ⟨proposition_general_periodic_restrict MeasureTheory.volume measurableSet_Ioo
    K _ x₀ x₁ hrow, ?_⟩
  rw [sobolevIntegralOp_def, ContinuousLinearMap.comp_apply]
  filter_upwards [MeasureTheory.coeFn_regularKernelCLM
    (MeasureTheory.isRegularKernelLp_two_of_memLp hK) (sobolevH2IntervalValueL a b k u)]
    with x hx
  simpa [integralKernelOp_apply] using hx

/-- Periodic regular-kernel operator a.e. identity: for an $S$-finite measure $\mu$ and a regular
$L^2$ kernel $K$, if rows $K(x, \cdot)$ and $K(\tau(x), \cdot)$ agree $\mu$-a.e. for $\mu$-a.e.
$x$, then `regularKernelCLM K 2 hK u` agrees $\mu$-a.e. with
$x \mapsto \mathrm{integralKernelOp}\;\mu\;K\;u\;(\tau(x))$. -/
theorem proposition_general_periodic_regularKernelCLM {E : Type*} [MeasurableSpace E]
    (μ : MeasureTheory.Measure E) [MeasureTheory.SFinite μ] {K : E → E → ℝ}
    (hK : MeasureTheory.IsRegularKernelLp μ 2 K) (u : MeasureTheory.Lp ℝ 2 μ)
    {τ : E → E} (hτ : ∀ᵐ x ∂μ, (fun y ↦ K x y) =ᵐ[μ] (fun y ↦ K (τ x) y)) :
    (MeasureTheory.regularKernelCLM K 2 hK u : E → ℝ) =ᵐ[μ]
      fun x ↦ integralKernelOp μ K u (τ x) := by
  filter_upwards [MeasureTheory.coeFn_regularKernelCLM hK u, hτ] with x hx hrow
  rw [hx]
  exact (MeasureTheory.integral_congr_ae (by
    filter_upwards [hrow] with y hy; rw [hy])).trans (integralKernelOp_apply μ K u (τ x)).symm

/-- Symmetric-in-$x$ Hilbert–Schmidt kernel $(x - 1/2)^2 (y + 1)$ on $(0, 1) \times (0, 1)$. -/
def symmetricPeriodicKernel (x y : ℝ) : ℝ := (x - 1 / 2) ^ 2 * (y + 1)

/-- Unfolding lemma for `symmetricPeriodicKernel`. -/
theorem symmetricPeriodicKernel_def (x y : ℝ) :
    symmetricPeriodicKernel x y = (x - 1 / 2) ^ 2 * (y + 1) := by rfl

/-- `symmetricPeriodicKernel` is square-integrable on $(0, 1) \times (0, 1)$. -/
theorem symmetricPeriodicKernel_memLp :
    MeasureTheory.MemLp (Function.uncurry symmetricPeriodicKernel) 2
      ((MeasureTheory.volume.restrict (Set.Ioo 0 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo 0 1))) := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 1)
  have hfin1 : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hmeas : MeasureTheory.AEStronglyMeasurable (Function.uncurry symmetricPeriodicKernel)
      (μ.prod μ) := by
    have hcont : Continuous (Function.uncurry symmetricPeriodicKernel) :=
      ((continuous_fst.sub continuous_const).pow 2).mul (continuous_snd.add continuous_const)
    exact hcont.aestronglyMeasurable
  have hae : ∀ᵐ z : ℝ × ℝ ∂(μ.prod μ), ‖Function.uncurry symmetricPeriodicKernel z‖ ≤ (2 : ℝ) := by
    have hprod : μ.prod μ =
        (MeasureTheory.volume.prod MeasureTheory.volume).restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 1) :=
      MeasureTheory.Measure.prod_restrict (Set.Ioo 0 1) (Set.Ioo 0 1)
    rw [hprod]
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)]
      with z hz
    rcases hz with ⟨hz1, hz2⟩
    have h1 : |z.1 - 1 / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2]
    have hsq : (z.1 - 1 / 2) ^ 2 ≤ 1 := by
      have hsq_abs : |z.1 - 1 / 2| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rwa [sq_abs, one_pow] at hsq_abs
    have h2 : |z.2 + 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz2.1, hz2.2]
    rw [Function.uncurry_apply_pair, symmetricPeriodicKernel_def, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg _)]
    calc (z.1 - 1 / 2) ^ 2 * |z.2 + 1| ≤ 1 * 2 := by gcongr
      _ = 2 := by norm_num
  exact MeasureTheory.MemLp.of_bound hmeas 2 hae

/-- Non-vacuous periodic regular-kernel and compact Sobolev integral operator witness on
$\mu = \mathrm{Leb}|_{(0, 1)}$, using $K(x, y) = (x - 1/2)^2 (y + 1)$, $\tau(x) = 1 - x$, and
constant input $1 \in L^2(\mu)$. -/
theorem periodic_regularKernelCLM_witness (u₀ : sobolevH2Interval 0 1 2) :
    let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioo 0 1)
    let hreg := MeasureTheory.isRegularKernelLp_two_of_memLp symmetricPeriodicKernel_memLp
    let u1 : MeasureTheory.Lp ℝ 2 μ :=
      (@MeasureTheory.memLp_const ℝ ℝ _ 2 μ _ (1 : ℝ) ⟨by simp [μ]⟩).toLp (fun _ ↦ (1 : ℝ))
    IsCompactOperator (sobolevIntegralOp 2 symmetricPeriodicKernel symmetricPeriodicKernel_memLp) ∧
      (MeasureTheory.regularKernelCLM symmetricPeriodicKernel 2 hreg u1 : ℝ → ℝ) =ᵐ[μ]
        (fun x ↦ integralKernelOp μ symmetricPeriodicKernel u1 (1 - x)) ∧
      integralKernelOp μ symmetricPeriodicKernel (sobolevH2IntervalValueL 0 1 2 u₀) 0 =
        integralKernelOp μ symmetricPeriodicKernel (sobolevH2IntervalValueL 0 1 2 u₀) 1 := by
  intro μ hreg u1
  have hsym : ∀ x y : ℝ, symmetricPeriodicKernel x y = symmetricPeriodicKernel (1 - x) y :=
    fun x y ↦ by simp only [symmetricPeriodicKernel_def]; ring
  refine ⟨isCompactOperator_sobolevIntegralOp 2 symmetricPeriodicKernel
      symmetricPeriodicKernel_memLp, ?_, ?_⟩
  · have hfin : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [μ]⟩
    exact proposition_general_periodic_regularKernelCLM μ hreg u1
      (Filter.Eventually.of_forall fun x ↦ Filter.Eventually.of_forall fun y ↦ hsym x y)
  · exact (proposition_general_periodic_sobolev 2 symmetricPeriodicKernel
      symmetricPeriodicKernel_memLp u₀ (fun y _ ↦ by
        simpa [symmetricPeriodicKernel_def] using hsym 0 y)).1

end PeriodicKernel

/-! ### 2. Atomic Boundary Measure Helpers, Dirichlet Correction, and Corner Case -/

section DirichletKernel

/-- A real Lebesgue-plus-Dirac boundary measure `volume.restrict Ω + Measure.dirac x₀` assigns
mass `1` to `{x₀}`. -/
theorem restrict_add_dirac_singleton (Ω : Set ℝ) (x₀ : ℝ) :
    (MeasureTheory.volume.restrict Ω + MeasureTheory.Measure.dirac x₀) {x₀} = 1 := by
  have hvol : MeasureTheory.volume.restrict Ω ({x₀} : Set ℝ) = 0 := by
    rw [MeasureTheory.Measure.restrict_apply (measurableSet_singleton x₀)]
    refine le_antisymm ?_ bot_le
    calc
      MeasureTheory.volume ({x₀} ∩ Ω) ≤ MeasureTheory.volume ({x₀} : Set ℝ) :=
        MeasureTheory.measure_mono Set.inter_subset_left
      _ = 0 := Real.volume_singleton
  simp [hvol]

/-- Helper integral identity for an atomic point mass $\mu(\{x_0\}) = 1$: any function
vanishing outside $\{x_0\}$ has $\mu$-integral equal to its value at $x_0$. -/
theorem integral_eq_at_atom_of_eq_zero_ne {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : MeasureTheory.Measure E) {x₀ : E}
    (hμ : μ {x₀} = 1) (f : E → ℝ) (hf_out : ∀ y, y ≠ x₀ → f y = 0) :
    ∫ y, f y ∂μ = f x₀ := by
  have hfin : MeasureTheory.IntegrableOn f {x₀} μ :=
    MeasureTheory.integrableOn_singleton (by simp) (by simp [hμ])
  have h_ae_zero : ∀ᵐ y ∂μ, y ∈ ({x₀} : Set E)ᶜ → f y = 0 :=
    Filter.Eventually.of_forall fun y hy ↦ hf_out y (by simpa using hy)
  have h_out : MeasureTheory.IntegrableOn f ({x₀} : Set E)ᶜ μ := by
    rw [MeasureTheory.IntegrableOn]
    refine (MeasureTheory.integrable_zero _ _ _).congr ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_singleton x₀).compl]
      with y hy
    exact (hf_out y (by simpa using hy)).symm
  have h_int : MeasureTheory.Integrable f μ := by
    rw [← MeasureTheory.integrableOn_univ, ← Set.union_compl_self ({x₀} : Set E)]
    exact hfin.union h_out
  rw [← MeasureTheory.integral_add_compl (measurableSet_singleton x₀) h_int,
    MeasureTheory.setIntegral_eq_zero_of_ae_eq_zero h_ae_zero, add_zero,
    MeasureTheory.integral_singleton, MeasureTheory.measureReal_def, hμ,
    ENNReal.toReal_one, one_smul]

/-- Continuous Dirichlet kernel identity (indicator form): on a space with $\mu(\{x_0\}) = 1$, if
$K(x_0, y) = \frac{\alpha_{\mathrm{D}}(x_0, t)}{\alpha_{\mathrm{D}}(x_0, 0)}
\mathbf{1}_{\{x_0\}}(y)$ with $u_0(x_0) = \alpha_{\mathrm{D}}(x_0, 0) \ne 0$, then
`integralKernelOp μ K u₀ x₀ = αD x₀ t`. -/
theorem proposition_general_dirichlet {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] (μ : MeasureTheory.Measure E) {x₀ : E}
    (hμ : μ {x₀} = 1) (K : E → E → ℝ) (u₀ : E → ℝ) (αD : E → ℝ → ℝ) (t : ℝ)
    (hK : ∀ y, K x₀ y = Set.indicator {x₀} (fun _ ↦ αD x₀ t / αD x₀ 0) y)
    (hu₀ : u₀ x₀ = αD x₀ 0) (hα : αD x₀ 0 ≠ 0) :
    integralKernelOp μ K u₀ x₀ = αD x₀ t := by
  rw [integralKernelOp_apply]
  have hint : ∫ y, K x₀ y * u₀ y ∂μ = K x₀ x₀ * u₀ x₀ := by
    refine integral_eq_at_atom_of_eq_zero_ne μ hμ (fun y ↦ K x₀ y * u₀ y) fun y hy ↦ ?_
    rw [hK y, Set.indicator_of_notMem (by simpa using hy), zero_mul]
  rw [hint, hK x₀, Set.indicator_of_mem (Set.mem_singleton x₀), hu₀, div_mul_cancel₀ _ hα]

/-- Continuous Dirichlet kernel identity (`if`-branch form): equivalent formulation using
`if y = x₀ then αD x₀ t / αD x₀ 0 else 0`. -/
theorem proposition_general_dirichlet_ite {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E) {x₀ : E}
    (hμ : μ {x₀} = 1) (K : E → E → ℝ) (u₀ : E → ℝ) (αD : E → ℝ → ℝ) (t : ℝ)
    (hK : ∀ y, K x₀ y = if y = x₀ then αD x₀ t / αD x₀ 0 else 0)
    (hu₀ : u₀ x₀ = αD x₀ 0) (hα : αD x₀ 0 ≠ 0) :
    integralKernelOp μ K u₀ x₀ = αD x₀ t := by
  refine proposition_general_dirichlet μ hμ K u₀ αD t (fun y ↦ ?_) hu₀ hα
  rw [hK y]
  by_cases hy : y = x₀ <;> simp [hy]

/-- Pointwise $\varepsilon'$-perturbed initial condition setting $u_{0,\varepsilon'}(x_0) =
\varepsilon'$ when $u_0(x_0) = 0$. -/
def perturbedInitial {E : Type*} [DecidableEq E] (u₀ : E → ℝ) (x₀ : E) (ε' : ℝ) (y : E) : ℝ :=
  if y = x₀ then ε' else u₀ y

/-- Unfolding lemma for `perturbedInitial`. -/
theorem perturbedInitial_def {E : Type*} [DecidableEq E] (u₀ : E → ℝ) (x₀ : E) (ε' : ℝ)
    (y : E) : perturbedInitial u₀ x₀ ε' y = if y = x₀ then ε' else u₀ y := by rfl

@[simp, grind =]
theorem perturbedInitial_self {E : Type*} [DecidableEq E] (u₀ : E → ℝ) (x₀ : E) (ε' : ℝ) :
    perturbedInitial u₀ x₀ ε' x₀ = ε' := by
  simp [perturbedInitial_def]

@[simp, grind =]
theorem perturbedInitial_ne {E : Type*} [DecidableEq E] (u₀ : E → ℝ) {x₀ y : E} (hy : y ≠ x₀)
    (ε' : ℝ) : perturbedInitial u₀ x₀ ε' y = u₀ y := by
  simp [perturbedInitial_def, hy]

/-- Perturbed Dirichlet kernel equal to $(\mathrm{val} / \varepsilon') \mathbf{1}_{\{x_0\}}(y)$ at
$x = x_0$ and preserving $K$ elsewhere. -/
def perturbedDirichletKernel {E : Type*} [DecidableEq E] (K : E → E → ℝ) (x₀ : E)
    (val ε' : ℝ) (x y : E) : ℝ :=
  if x = x₀ then (if y = x₀ then val / ε' else 0) else K x y

/-- Unfolding lemma for `perturbedDirichletKernel`. -/
theorem perturbedDirichletKernel_def {E : Type*} [DecidableEq E] (K : E → E → ℝ) (x₀ : E)
    (val ε' : ℝ) (x y : E) :
    perturbedDirichletKernel K x₀ val ε' x y =
      if x = x₀ then (if y = x₀ then val / ε' else 0) else K x y := by rfl

@[simp, grind =]
theorem perturbedDirichletKernel_self {E : Type*} [DecidableEq E] (K : E → E → ℝ) (x₀ : E)
    (val ε' : ℝ) (y : E) :
    perturbedDirichletKernel K x₀ val ε' x₀ y = if y = x₀ then val / ε' else 0 := by
  simp [perturbedDirichletKernel_def]

@[simp, grind =]
theorem perturbedDirichletKernel_ne {E : Type*} [DecidableEq E] (K : E → E → ℝ) {x₀ x : E}
    (hx : x ≠ x₀) (val ε' : ℝ) (y : E) :
    perturbedDirichletKernel K x₀ val ε' x y = K x y := by
  simp [perturbedDirichletKernel_def, hx]

/-- Helper: when $u_0(x_0) = 0$ and $\mu(\{x_0\}) = 1$, the $L^2(\mu)$-perturbation
`perturbedInitial u₀ x₀ ε' - u₀` belongs to $L^2(\mu)$ and has $L^2(\mu)$ norm
$|\varepsilon'|$. -/
theorem memLp_perturbedInitial_sub {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    [DecidableEq E] (μ : MeasureTheory.Measure E) {x₀ : E} (hμ : μ {x₀} = 1)
    (u₀ : E → ℝ) (hu₀_zero : u₀ x₀ = 0) (ε' : ℝ) :
    MeasureTheory.MemLp (fun y ↦ perturbedInitial u₀ x₀ ε' y - u₀ y) 2 μ ∧
      (∫ y, (perturbedInitial u₀ x₀ ε' y - u₀ y) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = |ε'| := by
  have hdiff_eq : (fun y ↦ perturbedInitial u₀ x₀ ε' y - u₀ y) =
      Set.indicator {x₀} (fun _ ↦ ε') := by
    ext y
    by_cases hy : y = x₀
    · subst hy; simp [hu₀_zero]
    · simp [hy]
  have hmem : MeasureTheory.MemLp (fun y ↦ perturbedInitial u₀ x₀ ε' y - u₀ y) 2 μ := by
    rw [hdiff_eq]
    exact MeasureTheory.memLp_indicator_const 2
      (measurableSet_singleton x₀).nullMeasurableSet ε' (Or.inr (by simp [hμ]))
  refine ⟨hmem, ?_⟩
  have hsq : ∫ y, (perturbedInitial u₀ x₀ ε' y - u₀ y) ^ 2 ∂μ = ε' ^ 2 := by
    have hpt : (fun y ↦ (perturbedInitial u₀ x₀ ε' y - u₀ y) ^ 2) =
        fun y ↦ Set.indicator {x₀} (fun _ ↦ ε' ^ 2) y := by
      ext y
      by_cases hy : y = x₀
      · subst hy; simp [hu₀_zero]
      · simp [hy]
    rw [hpt, MeasureTheory.integral_indicator_const _ (measurableSet_singleton x₀),
      MeasureTheory.measureReal_def, hμ]
    simp
  rw [hsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]

/-- Cauchy–Schwarz $L^2(\mu)$ perturbation bound: at any row $x$ where
$K_\varepsilon(x, \cdot) = K(x, \cdot)$ and $\|K(x, \cdot)\|_{L^2(\mu)} \le M$, perturbing
$u_0$ at $x_0$ by $\varepsilon' = \varepsilon / M$ changes `integralKernelOp` by at most
$\varepsilon$. -/
theorem integralKernelOp_perturbedInitial_sub_le {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E] (μ : MeasureTheory.Measure E) {x₀ x : E}
    (hμ : μ {x₀} = 1) (K K_eps : E → E → ℝ) (u₀ : E → ℝ) (M ε : ℝ)
    (hM : 0 < M) (hε : 0 < ε) (hK_L2 : MeasureTheory.MemLp (K x) 2 μ)
    (hK_bdd : (∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ M) (hu₀ : MeasureTheory.MemLp u₀ 2 μ)
    (hu₀_zero : u₀ x₀ = 0) (hK_row : ∀ y, K_eps x y = K x y) :
    |integralKernelOp μ K u₀ x -
      integralKernelOp μ K_eps (perturbedInitial u₀ x₀ (ε / M)) x| ≤ ε := by
  set ε' := ε / M
  set u₀_eps := perturbedInitial u₀ x₀ ε'
  have hε'_pos : 0 < ε' := div_pos hε hM
  obtain ⟨hdiff_mem, hdiff_norm⟩ := memLp_perturbedInitial_sub μ hμ u₀ hu₀_zero ε'
  have hdiff_norm_eq : (∫ y, (u₀_eps y - u₀ y) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ε' := by
    rw [hdiff_norm, abs_of_pos hε'_pos]
  have hu₀_eps_mem : MeasureTheory.MemLp u₀_eps 2 μ := by
    have hsum : u₀_eps = fun y ↦ (u₀_eps y - u₀ y) + u₀ y := by ext y; ring
    rw [hsum]
    exact hdiff_mem.add hu₀
  have hK_int : MeasureTheory.Integrable (fun y ↦ K x y * u₀ y) μ := by
    simpa [Pi.mul_def] using hK_L2.integrable_mul hu₀
  have hKeps_int : MeasureTheory.Integrable (fun y ↦ K_eps x y * u₀_eps y) μ := by
    rw [show K_eps x = K x from funext hK_row]
    simpa [Pi.mul_def] using hK_L2.integrable_mul hu₀_eps_mem
  have hsub_eq : integralKernelOp μ K u₀ x - integralKernelOp μ K_eps u₀_eps x =
      integralKernelOp μ K (fun y ↦ u₀ y - u₀_eps y) x := by
    simp only [integralKernelOp_apply]
    rw [← MeasureTheory.integral_sub hK_int hKeps_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hK_row y]
    ring
  have hsub_mem : MeasureTheory.MemLp (fun y ↦ u₀ y - u₀_eps y) 2 μ := by
    have hneg : (fun y ↦ u₀ y - u₀_eps y) = -(fun y ↦ u₀_eps y - u₀ y) := by ext y; simp
    rw [hneg]
    exact hdiff_mem.neg
  have hcs := integralKernelOp_abs_le μ K (fun y ↦ u₀ y - u₀_eps y) x hK_L2 hsub_mem
  have hsq_eq : (∫ y, (u₀ y - u₀_eps y) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ε' := by
    have hsq_pt : (fun y ↦ (u₀ y - u₀_eps y) ^ 2) = fun y ↦ (u₀_eps y - u₀ y) ^ 2 := by
      ext y; ring
    rw [hsq_pt]
    exact hdiff_norm_eq
  rw [hsub_eq]
  calc
    |integralKernelOp μ K (fun y ↦ u₀ y - u₀_eps y) x|
        ≤ (∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
            (∫ y, (u₀ y - u₀_eps y) ^ 2 ∂μ) ^ (1 / 2 : ℝ) := hcs
    _ = (∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) * ε' := by rw [hsq_eq]
    _ ≤ M * ε' := mul_le_mul_of_nonneg_right hK_bdd hε'_pos.le
    _ = ε := mul_div_cancel₀ _ hM.ne'

/-- Vanishing-boundary-datum Dirichlet corner case ($\alpha_{\mathrm{D}}(x_0, 0) = 0$):
with $\mu(\{x_0\}) = 1$, $M > 0$, $\|K(x, \cdot)\|_{L^2(\mu)} \le M$ for $x \ne x_0$,
$u_0 \in L^2(\mu)$, $u_0(x_0) = 0$, $\varepsilon > 0$, and $\varepsilon' := \varepsilon / M$:
(a) $u_{0,\varepsilon'}(x_0) = \varepsilon'$,
(b) $\|u_{0,\varepsilon'} - u_0\|_{L^2(\mu)} = \varepsilon'$,
(c) $(T_{\varepsilon'} u_{0,\varepsilon'})(x_0) = \alpha_{\mathrm{D}}(x_0, t)$, and
(d) $|(T u_0)(x) - (T_{\varepsilon'} u_{0,\varepsilon'})(x)| \le \varepsilon$ for all
$x \ne x_0$. -/
theorem proposition_general_dirichlet_corner {E : Type*} [MeasurableSpace E]
    [MeasurableSingletonClass E] [DecidableEq E]
    (μ : MeasureTheory.Measure E) {x₀ : E} (hμ : μ {x₀} = 1)
    (K : E → E → ℝ) (u₀ : E → ℝ) (αD : E → ℝ → ℝ) (t M ε : ℝ)
    (hM : 0 < M) (hε : 0 < ε)
    (hK_L2 : ∀ x, x ≠ x₀ → MeasureTheory.MemLp (K x) 2 μ)
    (hK_bdd : ∀ x, x ≠ x₀ → (∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ M)
    (hu₀ : MeasureTheory.MemLp u₀ 2 μ) (hu₀_zero : u₀ x₀ = 0) :
    let ε' := ε / M
    let u₀_eps := perturbedInitial u₀ x₀ ε'
    let K_eps := perturbedDirichletKernel K x₀ (αD x₀ t) ε'
    u₀_eps x₀ = ε' ∧
      (∫ y, (u₀_eps y - u₀ y) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ε' ∧
      integralKernelOp μ K_eps u₀_eps x₀ = αD x₀ t ∧
      ∀ x, x ≠ x₀ →
        |integralKernelOp μ K u₀ x - integralKernelOp μ K_eps u₀_eps x| ≤ ε := by
  intro ε' u₀_eps K_eps
  have hε'_pos : 0 < ε' := div_pos hε hM
  obtain ⟨_, hdiff_norm⟩ := memLp_perturbedInitial_sub μ hμ u₀ hu₀_zero ε'
  refine ⟨perturbedInitial_self u₀ x₀ ε', by rw [hdiff_norm, abs_of_pos hε'_pos], ?_, ?_⟩
  · rw [integralKernelOp_apply]
    have hint : ∫ y, K_eps x₀ y * u₀_eps y ∂μ = K_eps x₀ x₀ * u₀_eps x₀ := by
      refine integral_eq_at_atom_of_eq_zero_ne μ hμ (fun y ↦ K_eps x₀ y * u₀_eps y)
        fun y hy ↦ ?_
      simp [K_eps, hy]
    rw [hint]
    simp only [K_eps, u₀_eps, perturbedDirichletKernel_self, perturbedInitial_self, ite_true]
    exact div_mul_cancel₀ _ hε'_pos.ne'
  · intro x hx
    exact integralKernelOp_perturbedInitial_sub_le μ hμ K K_eps u₀ M ε hM hε
      (hK_L2 x hx) (hK_bdd x hx) hu₀ hu₀_zero
      fun y ↦ perturbedDirichletKernel_ne K hx (αD x₀ t) ε' y

/-- Lebesgue measure counterexample: under pure Lebesgue measure on `[0, 1]` (without an atomic
boundary point mass), a kernel equal to $\mathbf{1}_{\{0\}}$ on row `0` produces
`integralKernelOp = 0 ≠ 1`. -/
theorem proposition_general_dirichlet_lebesgue_counterexample (u₀ : ℝ → ℝ) :
    let K : ℝ → ℝ → ℝ := fun _ y ↦ if y = 0 then (1 : ℝ) else 0
    integralKernelOp (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) K u₀ 0 = 0 ∧
      integralKernelOp (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) K u₀ 0 ≠ 1 := by
  intro K
  have hzero :
      integralKernelOp (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) K u₀ 0 = 0 := by
    rw [integralKernelOp_apply]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    have hsingle : MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1) ({0} : Set ℝ) = 0 := by
      rw [MeasureTheory.Measure.restrict_apply (measurableSet_singleton 0)]
      refine le_antisymm ?_ bot_le
      calc
        MeasureTheory.volume ({0} ∩ Set.Icc (0 : ℝ) 1)
            ≤ MeasureTheory.volume ({0} : Set ℝ) :=
          MeasureTheory.measure_mono Set.inter_subset_left
        _ = 0 := Real.volume_singleton
    have hae : ∀ᵐ y ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)), y ≠ (0 : ℝ) :=
      MeasureTheory.compl_mem_ae_iff.mpr hsingle
    filter_upwards [hae] with y hy
    simp [K, hy]
  exact ⟨hzero, by rw [hzero]; norm_num⟩

/-- Non-vacuous Dirichlet atomic-boundary witness on $\mu = \mathrm{Leb}|_{(0, 1)} + \delta_0$:
for $K(0, y) = (1 + t)\mathbf{1}_{\{0\}}(y)$ and $u_0(y) = y + 2$, `integralKernelOp μ K u₀ 0`
equals $\alpha_{\mathrm{D}}(0, t) = 2(1 + t)$ via `proposition_general_dirichlet`. -/
theorem dirichlet_atomic_witness (t : ℝ) :
    let μ : MeasureTheory.Measure ℝ :=
      MeasureTheory.volume.restrict (Set.Ioo 0 1) + MeasureTheory.Measure.dirac 0
    let αD : ℝ → ℝ → ℝ := fun x τ ↦ (x + 2) * (1 + τ)
    let u₀ : ℝ → ℝ := fun y ↦ y + 2
    let K : ℝ → ℝ → ℝ := fun x y ↦ Set.indicator {0} (fun _ ↦ αD x t / αD x 0) y
    μ {0} = 1 ∧ integralKernelOp μ K u₀ 0 = αD 0 t := by
  intro μ αD u₀ K
  have hμ : μ {0} = 1 := restrict_add_dirac_singleton (Set.Ioo 0 1) 0
  refine ⟨hμ, proposition_general_dirichlet μ hμ K u₀ αD t (fun _ ↦ rfl) ?_ ?_⟩
  · simp [u₀, αD]
  · simp [αD]

end DirichletKernel

/-! ### 3. Neumann Kernel Correction, Corner Case, and Smooth Kernel Witness -/

section NeumannKernel

/-- Differentiation under the integral sign for `integralKernelOp`: specializes Mathlib's dominated
parametric differentiation theorem `hasDerivAt_integral_of_dominated_loc_of_deriv_le` to
`integralKernelOp μ K u₀`. -/
theorem hasDerivAt_integralKernelOp_of_dominated (μ : MeasureTheory.Measure ℝ)
    (K Kx : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) {x₀ : ℝ} {s : Set ℝ}
    (hs : s ∈ nhds x₀)
    (hK_meas : ∀ᶠ x in nhds x₀, MeasureTheory.AEStronglyMeasurable (fun y ↦ K x y * u₀ y) μ)
    (hK_int : MeasureTheory.Integrable (fun y ↦ K x₀ y * u₀ y) μ)
    (hKx_meas : MeasureTheory.AEStronglyMeasurable (fun y ↦ Kx x₀ y * u₀ y) μ)
    {bound : ℝ → ℝ}
    (h_bound : ∀ᵐ y ∂μ, ∀ x ∈ s, ‖Kx x y * u₀ y‖ ≤ bound y)
    (h_bound_int : MeasureTheory.Integrable bound μ)
    (h_diff : ∀ᵐ y ∂μ, ∀ x ∈ s, HasDerivAt (fun z ↦ K z y) (Kx x y) x) :
    HasDerivAt (fun x ↦ integralKernelOp μ K u₀ x) (integralKernelOp μ Kx u₀ x₀) x₀ := by
  have hF_diff : ∀ᵐ y ∂μ, ∀ x ∈ s, HasDerivAt (fun z ↦ K z y * u₀ y) (Kx x y * u₀ y) x := by
    filter_upwards [h_diff] with y hy x hx
    exact (hy x hx).mul_const (u₀ y)
  simpa only [integralKernelOp_apply] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hK_meas hK_int hKx_meas
      h_bound h_bound_int hF_diff).2

/-- Continuous Neumann kernel derivative identity: if $\mu(\{x_0\}) = 1$,
$\frac{d}{dx}\bigl(T u_0\bigr)(x_0) = \int K_x(x_0, y) u_0(y)\,d\mu(y)$, $u_0(x_0) \ne 0$, and
$K_x(x_0, y) = \frac{\alpha_{\mathrm{N}}}{u_0(x_0)} \mathbf{1}_{\{x_0\}}(y)$, then
$\mathrm{deriv}\,(T u_0)(x_0) = \alpha_{\mathrm{N}}$. -/
theorem proposition_general_neumann (μ : MeasureTheory.Measure ℝ) {x₀ : ℝ} (hμ : μ {x₀} = 1)
    (K Kx : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (αN : ℝ)
    (hderiv : HasDerivAt (fun x ↦ integralKernelOp μ K u₀ x) (integralKernelOp μ Kx u₀ x₀) x₀)
    (hu₀ : u₀ x₀ ≠ 0)
    (hKx : ∀ y, Kx x₀ y = if y = x₀ then αN / u₀ x₀ else 0) :
    deriv (fun x ↦ integralKernelOp μ K u₀ x) x₀ = αN := by
  rw [hderiv.deriv, integralKernelOp_apply]
  have hint : ∫ y, Kx x₀ y * u₀ y ∂μ = Kx x₀ x₀ * u₀ x₀ := by
    refine integral_eq_at_atom_of_eq_zero_ne μ hμ (fun y ↦ Kx x₀ y * u₀ y) fun y hy ↦ ?_
    simp [hKx y, hy]
  rw [hint, hKx x₀, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), div_mul_cancel₀ _ hu₀]

/-- Locally modified Neumann kernel in a $\delta$-ball around $x_0$ for the $u_0(x_0) = 0$
corner case:
$\widetilde{K}_\varepsilon(x, y) =
(x - x_0)\frac{\alpha_{\mathrm{N}}}{\varepsilon'} \mathbf{1}_{\{x_0\}}(y)$
when $|x - x_0| < \delta$, and $K(x, y)$ otherwise. -/
def perturbedNeumannKernel (K : ℝ → ℝ → ℝ) (x₀ αN ε' δ x y : ℝ) : ℝ :=
  if |x - x₀| < δ then (x - x₀) * (if y = x₀ then αN / ε' else 0) else K x y

/-- Unfolding lemma for `perturbedNeumannKernel`. -/
theorem perturbedNeumannKernel_def (K : ℝ → ℝ → ℝ) (x₀ αN ε' δ x y : ℝ) :
    perturbedNeumannKernel K x₀ αN ε' δ x y =
      if |x - x₀| < δ then (x - x₀) * (if y = x₀ then αN / ε' else 0) else K x y := by rfl

@[simp, grind =]
theorem perturbedNeumannKernel_within (K : ℝ → ℝ → ℝ) {x₀ x : ℝ} (αN ε' δ : ℝ)
    (hx : |x - x₀| < δ) (y : ℝ) :
    perturbedNeumannKernel K x₀ αN ε' δ x y =
      (x - x₀) * (if y = x₀ then αN / ε' else 0) := by
  simp [perturbedNeumannKernel_def, hx]

@[simp, grind =]
theorem perturbedNeumannKernel_outside (K : ℝ → ℝ → ℝ) {x₀ x : ℝ} (αN ε' δ : ℝ)
    (hx : δ ≤ |x - x₀|) (y : ℝ) :
    perturbedNeumannKernel K x₀ αN ε' δ x y = K x y := by
  simp [perturbedNeumannKernel_def, not_lt.mpr hx]

/-- Vanishing-initial-value Neumann corner case ($u_0(x_0) = 0$): with $\mu(\{x_0\}) = 1$,
$M > 0$, $\varepsilon > 0$, $\delta > 0$, $\|K(x, \cdot)\|_{L^2(\mu)} \le M$ for
$|x - x_0| \ge \delta$, $u_0 \in L^2(\mu)$, $u_0(x_0) = 0$, and $\varepsilon' := \varepsilon / M$:
(a) $u_{0,\varepsilon'}(x_0) = \varepsilon'$,
(b) $\|u_{0,\varepsilon'} - u_0\|_{L^2(\mu)} = \varepsilon'$,
(c) $\mathrm{deriv}\,(T_\varepsilon u_{0,\varepsilon'})(x_0) = \alpha_{\mathrm{N}}$
(via `hasDerivAt_integralKernelOp_of_dominated` on `Metric.ball x₀ δ`), and
(d) $|(T u_0)(x) - (T_\varepsilon u_{0,\varepsilon'})(x)| \le \varepsilon$ whenever
$\delta \le |x - x_0|$. -/
theorem proposition_general_neumann_corner (μ : MeasureTheory.Measure ℝ) {x₀ : ℝ}
    (hμ : μ {x₀} = 1) (K : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) (αN M ε δ : ℝ)
    (hM : 0 < M) (hε : 0 < ε) (hδ : 0 < δ)
    (hK_L2 : ∀ x, δ ≤ |x - x₀| → MeasureTheory.MemLp (K x) 2 μ)
    (hK_bdd : ∀ x, δ ≤ |x - x₀| → (∫ y, K x y ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤ M)
    (hu₀ : MeasureTheory.MemLp u₀ 2 μ) (hu₀_zero : u₀ x₀ = 0) :
    let ε' := ε / M
    let u₀_eps := perturbedInitial u₀ x₀ ε'
    let K_eps := perturbedNeumannKernel K x₀ αN ε' δ
    u₀_eps x₀ = ε' ∧
      (∫ y, (u₀_eps y - u₀ y) ^ 2 ∂μ) ^ (1 / 2 : ℝ) = ε' ∧
      deriv (fun x ↦ integralKernelOp μ K_eps u₀_eps x) x₀ = αN ∧
      ∀ x, δ ≤ |x - x₀| →
        |integralKernelOp μ K u₀ x - integralKernelOp μ K_eps u₀_eps x| ≤ ε := by
  intro ε' u₀_eps K_eps
  have hε'_pos : 0 < ε' := div_pos hε hM
  obtain ⟨_, hdiff_norm⟩ := memLp_perturbedInitial_sub μ hμ u₀ hu₀_zero ε'
  let Kx_eps : ℝ → ℝ → ℝ := fun _ y ↦ if y = x₀ then αN / ε' else 0
  have hball_nhds : Metric.ball x₀ δ ∈ nhds x₀ := Metric.ball_mem_nhds x₀ hδ
  have hmeas_prod : ∀ᶠ x in nhds x₀,
      MeasureTheory.AEStronglyMeasurable (fun y ↦ K_eps x y * u₀_eps y) μ := by
    refine Filter.Eventually.mono hball_nhds fun x hx ↦ ?_
    have hxd : |x - x₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have hpt : (fun y ↦ K_eps x y * u₀_eps y) = Set.indicator {x₀} (fun _ ↦ (x - x₀) * αN) := by
      ext y
      by_cases hy : y = x₀
      · subst hy
        simp [K_eps, u₀_eps, hxd, mul_assoc, div_mul_cancel₀ _ hε'_pos.ne']
      · simp [K_eps, hxd, hy]
    rw [hpt]
    exact (measurable_const.indicator (measurableSet_singleton x₀)).aestronglyMeasurable
  have hint_prod : MeasureTheory.Integrable (fun y ↦ K_eps x₀ y * u₀_eps y) μ := by
    have hzero : (fun y ↦ K_eps x₀ y * u₀_eps y) = 0 := by
      ext y
      simp [K_eps, hδ]
    rw [hzero]
    exact MeasureTheory.integrable_zero _ _ _
  have hmeas_Kx0 : MeasureTheory.AEStronglyMeasurable (fun y ↦ Kx_eps x₀ y * u₀_eps y) μ := by
    have hpt : (fun y ↦ Kx_eps x₀ y * u₀_eps y) = Set.indicator {x₀} (fun _ ↦ αN) := by
      ext y
      by_cases hy : y = x₀
      · subst hy
        simp [Kx_eps, u₀_eps, div_mul_cancel₀ _ hε'_pos.ne']
      · simp [Kx_eps, hy]
    rw [hpt]
    exact (measurable_const.indicator (measurableSet_singleton x₀)).aestronglyMeasurable
  let bound : ℝ → ℝ := fun y ↦ ‖Kx_eps x₀ y * u₀_eps y‖
  have hbound_int : MeasureTheory.Integrable bound μ := by
    have hpt : bound = Set.indicator {x₀} (fun _ ↦ ‖αN‖) := by
      ext y
      by_cases hy : y = x₀
      · subst hy
        simp only [bound, Kx_eps, u₀_eps, Set.indicator_apply, Set.mem_singleton_iff, ite_true,
          perturbedInitial_self, div_mul_cancel₀ _ hε'_pos.ne']
      · simp only [bound, Kx_eps, Set.indicator_apply, Set.mem_singleton_iff, hy, ite_false,
          zero_mul, norm_zero]
    rw [hpt]
    exact (MeasureTheory.integrable_indicator_iff (measurableSet_singleton x₀)).mpr
      (MeasureTheory.integrableOn_singleton eNorm_ne_top (by simp [hμ]))
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ Metric.ball x₀ δ,
      HasDerivAt (fun z ↦ K_eps z y) (Kx_eps x y) x := by
    refine Filter.Eventually.of_forall fun y x hx ↦ ?_
    have hev : (fun z ↦ K_eps z y) =ᶠ[nhds x] fun z ↦ (z - x₀) * Kx_eps x y := by
      refine Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx) fun z hz ↦ ?_
      have hzd : |z - x₀| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hz
      simp [K_eps, Kx_eps, hzd]
    simpa using (((hasDerivAt_id x).sub_const x₀).mul_const (Kx_eps x y)).congr_of_eventuallyEq
      hev
  have hderiv : HasDerivAt (fun x ↦ integralKernelOp μ K_eps u₀_eps x)
      (integralKernelOp μ Kx_eps u₀_eps x₀) x₀ :=
    hasDerivAt_integralKernelOp_of_dominated μ K_eps Kx_eps u₀_eps hball_nhds hmeas_prod
      hint_prod hmeas_Kx0 (Filter.Eventually.of_forall fun y x _ ↦ by simp [bound, Kx_eps])
      hbound_int h_diff
  refine ⟨perturbedInitial_self u₀ x₀ ε', by rw [hdiff_norm, abs_of_pos hε'_pos], ?_, ?_⟩
  · refine proposition_general_neumann μ hμ K_eps Kx_eps u₀_eps αN hderiv
      (by simp [u₀_eps, hε'_pos.ne']) (fun y ↦ ?_)
    simp [Kx_eps, u₀_eps]
  · intro x hx
    exact integralKernelOp_perturbedInitial_sub_le μ hμ K K_eps u₀ M ε hM hε
      (hK_L2 x hx) (hK_bdd x hx) hu₀ hu₀_zero
      fun y ↦ perturbedNeumannKernel_outside K αN ε' δ hx y

/-- **Non-vacuous concrete smooth-in-$x$ Neumann kernel witness** on
$\mu = \mathrm{Leb}|_{(0, 1)} + \delta_0$: taking
$K(x, y) = x \cdot \bigl(\frac{\alpha_{\mathrm{N}}}{u_0(0)} \mathbf{1}_{\{0\}}(y)\bigr)$
satisfies `hasDerivAt_integralKernelOp_of_dominated` and yields
$\mathrm{deriv}\,(T u_0)(0) = \alpha_{\mathrm{N}}$. -/
theorem neumann_smooth_witness_hasDerivAt (u₀ : ℝ → ℝ) (αN : ℝ) (hu₀ : u₀ 0 ≠ 0) :
    let μ : MeasureTheory.Measure ℝ :=
      MeasureTheory.volume.restrict (Set.Ioo 0 1) + MeasureTheory.Measure.dirac 0
    let Kx : ℝ → ℝ → ℝ := fun _ y ↦ if y = 0 then αN / u₀ 0 else 0
    let K : ℝ → ℝ → ℝ := fun x y ↦ x * Kx x y
    μ {0} = 1 ∧
      HasDerivAt (fun x ↦ integralKernelOp μ K u₀ x) (integralKernelOp μ Kx u₀ 0) 0 ∧
      deriv (fun x ↦ integralKernelOp μ K u₀ x) 0 = αN := by
  intro μ Kx K
  have hμ_single : μ {0} = 1 := restrict_add_dirac_singleton (Set.Ioo 0 1) 0
  have hmeas_prod : ∀ x : ℝ, MeasureTheory.AEStronglyMeasurable (fun y ↦ K x y * u₀ y) μ := by
    intro x
    have hpt : (fun y ↦ K x y * u₀ y) = Set.indicator {0} (fun _ ↦ x * (αN / u₀ 0) * u₀ 0) := by
      ext y
      by_cases hy : y = 0
      · subst hy; simp [K, Kx, mul_assoc]
      · simp [K, Kx, hy]
    rw [hpt]
    exact (measurable_const.indicator (measurableSet_singleton 0)).aestronglyMeasurable
  have hmeas_Kx0 : MeasureTheory.AEStronglyMeasurable (fun y ↦ Kx 0 y * u₀ y) μ := by
    have hpt : (fun y ↦ Kx 0 y * u₀ y) = Set.indicator {0} (fun _ ↦ (αN / u₀ 0) * u₀ 0) := by
      ext y
      by_cases hy : y = 0
      · subst hy; simp [Kx]
      · simp [Kx, hy]
    rw [hpt]
    exact (measurable_const.indicator (measurableSet_singleton 0)).aestronglyMeasurable
  have hint_prod : MeasureTheory.Integrable (fun y ↦ K 0 y * u₀ y) μ := by
    have hzero : (fun y ↦ K 0 y * u₀ y) = 0 := by ext y; simp [K]
    rw [hzero]
    exact MeasureTheory.integrable_zero _ _ _
  let bound : ℝ → ℝ := fun y ↦ ‖Kx 0 y * u₀ y‖
  have hbound_int : MeasureTheory.Integrable bound μ := by
    have hpt : bound = Set.indicator {0} (fun _ ↦ ‖(αN / u₀ 0) * u₀ 0‖) := by
      ext y
      by_cases hy : y = 0
      · subst hy
        simp only [bound, Kx, Set.indicator_apply, Set.mem_singleton_iff, ite_true]
      · simp only [bound, Kx, Set.indicator_apply, Set.mem_singleton_iff, hy, ite_false,
          zero_mul, norm_zero]
    rw [hpt]
    exact (MeasureTheory.integrable_indicator_iff (measurableSet_singleton 0)).mpr
      (MeasureTheory.integrableOn_singleton eNorm_ne_top (by simp [hμ_single]))
  have hderiv :
      HasDerivAt (fun x ↦ integralKernelOp μ K u₀ x) (integralKernelOp μ Kx u₀ 0) 0 := by
    refine hasDerivAt_integralKernelOp_of_dominated μ K Kx u₀ (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall hmeas_prod) hint_prod hmeas_Kx0
      (Filter.Eventually.of_forall fun y x _ ↦ by simp [bound, Kx])
      hbound_int
      (Filter.Eventually.of_forall fun y x _ ↦ ?_)
    simpa [K] using (hasDerivAt_id x).mul_const (Kx x y)
  refine ⟨hμ_single, hderiv, ?_⟩
  exact proposition_general_neumann μ hμ_single K Kx u₀ αN hderiv hu₀ fun _ ↦ rfl

end NeumannKernel

end Papers.arxiv_2212_07477
