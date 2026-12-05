module

/-
Source paper attribution (adapted work):
Authors: Ting Wang, Jaroslaw Knap
Title: Stochastic Deep-Ritz for Parametric Uncertainty Quantification
Source: arXiv:2206.00867 (v1), https://arxiv.org/abs/2206.00867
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

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Papers.arxiv_2206_00867.VariationalModel
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Existence and Uniqueness for the Quadratic Stochastic Variational Problem

Formalization of Appendix A of `arXiv:2206.00867v1`
(`stochastic_deep_Ritz_final.tex`), establishing the Hilbert space structure on
$L^2(\Gamma, H_0^1(D))$, quadratic coercivity, the Gateaux derivative identity, and existence
and uniqueness of the minimizer $u^* \in L^2(\Gamma, H_0^1(D))$ solving the stochastic weak form.

## Main declarations

- `StochasticSobolevSpace`: the Bochner Hilbert space $L^2(\Gamma, H_0^1(D))$.
- `inner_w1p0_eq`, `inner_stochasticSobolevSpace_eq`: inner product decomposition on $H_0^1(D)$
  and $L^2(\Gamma, H_0^1(D))$ (`\eqref{eqn:inner-product}`).
- `sobolevQuadraticEnergy`, `sobolevBilinearForm`, `sobolevForcingFunctional`,
  `SatisfiesStochasticWeakForm`: quadratic Ritz energy (`\eqref{eqn:Ritz-form-precise-space}`),
  energy bilinear form, forcing functional, and stochastic weak form (`\eqref{eqn:weak-form}`).
- `sobolevQuadraticEnergy_coercive_lower_bound`: quadratic lower bound under Assumptions A1–A2.
- `hasDerivAt_sobolevQuadraticEnergy_line`, `satisfiesStochasticWeakForm_of_isMinOn`: Gateaux
  derivative $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} J(u + \varepsilon v) =
  a_\kappa(u, v) - \ell_f(v)$ and Euler–Lagrange optimality condition.
- `sobolevQuadraticEnergy_sub_eq_half_bilinear_of_weakForm`,
  `exists_unique_minimizer_stochasticQuadraticVariational`: Theorem 1, existence and uniqueness
  of a minimizer $u^*$
  satisfying the stochastic weak form, and exact quadratic energy excess identity.
- `exists_unique_minimizer_stochasticQuadraticVariational_unitInterval_witness`: concrete
  non-vacuity instantiation on $D = (0, 1)$, $\Gamma = (0, 1)$, $\kappa(x, z) = 2 + z$, $f = 1$.

## Source correspondence

From `arXiv:2206.00867v1` (`stochastic_deep_Ritz_final.tex`), Appendix A:
- `\eqref{eqn:Hilbert-space}`, `\eqref{eqn:inner-product}`: `StochasticSobolevSpace`,
  `inner_stochasticSobolevSpace_eq`.
- `\eqref{eqn:weak-form}`: `SatisfiesStochasticWeakForm`.
- `\eqref{eqn:Ritz-form-precise-space}`: `sobolevQuadraticEnergy`.
- Theorem 1:
  `sobolevQuadraticEnergy_coercive_lower_bound`, `hasDerivAt_sobolevQuadraticEnergy_line`,
  `satisfiesStochasticWeakForm_of_isMinOn`,
  `exists_unique_minimizer_stochasticQuadraticVariational`.

## Source notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace InnerProductSpace

namespace Papers.arxiv_2206_00867

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Function Space $L^2(\Gamma, H_0^1(D))$ and Inner Product -/

/-- The Bochner Hilbert space $L^2(\Gamma, H_0^1(D))$ of square-integrable $H_0^1(D)$-valued
random fields (`\eqref{eqn:Hilbert-space}`). -/
noncomputable def StochasticSobolevSpace
    (d K : ℕ) (D : Opens Euc[d]) (μZ : Measure Euc[K]) : Type _ :=
  Lp (TauCeti.W1p0 volume D 2) 2 μZ

noncomputable instance instNormedAddCommGroupStochasticSobolevSpace
    {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} :
    NormedAddCommGroup (StochasticSobolevSpace d K D μZ) :=
  inferInstanceAs (NormedAddCommGroup (Lp (TauCeti.W1p0 volume D 2) 2 μZ))

noncomputable instance instInnerProductSpaceStochasticSobolevSpace
    {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} :
    InnerProductSpace ℝ (StochasticSobolevSpace d K D μZ) :=
  inferInstanceAs (InnerProductSpace ℝ (Lp (TauCeti.W1p0 volume D 2) 2 μZ))

noncomputable instance instCompleteSpaceStochasticSobolevSpace
    {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} :
    CompleteSpace (StochasticSobolevSpace d K D μZ) :=
  inferInstanceAs (CompleteSpace (Lp (TauCeti.W1p0 volume D 2) 2 μZ))

noncomputable instance instCoeFunStochasticSobolevSpace
    {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} :
    CoeFun (StochasticSobolevSpace d K D μZ) (fun _ ↦ Euc[K] → TauCeti.W1p0 volume D 2) :=
  inferInstanceAs (CoeFun (Lp (TauCeti.W1p0 volume D 2) 2 μZ) _)

section InnerProductStructure

variable {d K : ℕ} (D : Opens Euc[d]) (μZ : Measure Euc[K])

private noncomputable def w1p0ValueL :
    TauCeti.W1p0 volume D 2 →L[ℝ] Lp ℝ 2 (volume.restrict (D : Set Euc[d])) :=
  TauCeti.W1p0.valueL

private lemma w1p0ValueL_apply (w : TauCeti.W1p0 volume D 2) :
    w1p0ValueL D w = TauCeti.W1p.value w.1 :=
  TauCeti.W1p0.valueL_apply w

private noncomputable def w1p0GradientL :
    TauCeti.W1p0 volume D 2 →L[ℝ] Lp Euc[d] 2 (volume.restrict (D : Set Euc[d])) :=
  TauCeti.W1p.gradientL.comp (TauCeti.w1p0Submodule volume D 2).toSubmodule.subtypeL

private lemma w1p0GradientL_apply (w : TauCeti.W1p0 volume D 2) :
    w1p0GradientL D w = TauCeti.W1p.gradient w.1 :=
  TauCeti.W1p.gradientL_apply w.1

/-- Spatial $L^2(D)$ value slice of an element of $L^2(\Gamma, H_0^1(D))$. -/
noncomputable def stochasticSobolevValueSlice {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]}
    (u : StochasticSobolevSpace d K D μZ) (z : Euc[K]) :
    Lp ℝ 2 (volume.restrict (D : Set Euc[d])) :=
  TauCeti.W1p.value (u z : TauCeti.W1p0 volume D 2).1

/-- Spatial $L^2(D)$ weak-gradient slice of an element of $L^2(\Gamma, H_0^1(D))$. -/
noncomputable def stochasticSobolevGradSlice {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]}
    (u : StochasticSobolevSpace d K D μZ) (z : Euc[K]) :
    Lp Euc[d] 2 (volume.restrict (D : Set Euc[d])) :=
  TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1

private theorem inner_w1p_eq (u₁ u₂ : TauCeti.W1p volume D 2) :
    ⟪u₁, u₂⟫_ℝ =
      (∫ x in D, TauCeti.W1p.value u₁ x * TauCeti.W1p.value u₂ x) +
        (∫ x in D, ⟪TauCeti.W1p.gradient u₁ x, TauCeti.W1p.gradient u₂ x⟫_ℝ) := by
  have h1 : ‖u₁ + u₂‖ ^ 2 = ‖u₁‖ ^ 2 + 2 * ⟪u₁, u₂⟫_ℝ + ‖u₂‖ ^ 2 := norm_add_sq_real u₁ u₂
  have hv : ‖TauCeti.W1p.value (u₁ + u₂)‖ ^ 2 =
      ‖TauCeti.W1p.value u₁‖ ^ 2 + 2 * ⟪TauCeti.W1p.value u₁, TauCeti.W1p.value u₂⟫_ℝ +
        ‖TauCeti.W1p.value u₂‖ ^ 2 := by
    rw [← TauCeti.W1p.valueL_apply, map_add, TauCeti.W1p.valueL_apply, TauCeti.W1p.valueL_apply]
    exact norm_add_sq_real _ _
  have hg : ‖TauCeti.W1p.gradient (u₁ + u₂)‖ ^ 2 =
      ‖TauCeti.W1p.gradient u₁‖ ^ 2 +
        2 * ⟪TauCeti.W1p.gradient u₁, TauCeti.W1p.gradient u₂⟫_ℝ +
        ‖TauCeti.W1p.gradient u₂‖ ^ 2 := by
    rw [TauCeti.W1p.gradient_add]; exact norm_add_sq_real _ _
  have hn1 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₁
  have hn2 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u₂
  have hn12 := TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u₁ + u₂)
  have hinner : ⟪u₁, u₂⟫_ℝ =
      ⟪TauCeti.W1p.value u₁, TauCeti.W1p.value u₂⟫_ℝ +
        ⟪TauCeti.W1p.gradient u₁, TauCeti.W1p.gradient u₂⟫_ℝ := by
    linarith only [h1, hv, hg, hn1, hn2, hn12]
  rw [hinner, TauCeti.W1p.inner_value_eq_setIntegral, L2.inner_def]

/-- Inner product decomposition on $H_0^1(D)$ into $L^2(D)$ value and gradient pairings. -/
theorem inner_w1p0_eq (w₁ w₂ : TauCeti.W1p0 volume D 2) :
    ⟪w₁, w₂⟫_ℝ =
      (∫ x in D, TauCeti.W1p.value w₁.1 x * TauCeti.W1p.value w₂.1 x) +
        (∫ x in D, ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ) :=
  (Submodule.coe_inner _ w₁ w₂).trans (inner_w1p_eq D w₁.1 w₂.1)

/-- Inner product on $L^2(\Gamma, H_0^1(D))$ matching `\eqref{eqn:inner-product}`. -/
theorem inner_stochasticSobolevSpace_eq (u v : StochasticSobolevSpace d K D μZ) :
    ⟪u, v⟫_ℝ =
      (∫ z, (∫ x in D,
          TauCeti.W1p.value (u z : TauCeti.W1p0 volume D 2).1 x *
            TauCeti.W1p.value (v z : TauCeti.W1p0 volume D 2).1 x) ∂μZ) +
        (∫ z, (∫ x in D,
          ⟪TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1 x,
            TauCeti.W1p.gradient (v z : TauCeti.W1p0 volume D 2).1 x⟫_ℝ) ∂μZ) := by
  have hinner :
      ⟪u, v⟫_ℝ = ∫ z, ⟪(u z : TauCeti.W1p0 volume D 2), (v z : TauCeti.W1p0 volume D 2)⟫_ℝ ∂μZ :=
    L2.inner_def u v
  refine hinner.trans ?_
  have hslice : ∀ z, ⟪(u z : TauCeti.W1p0 volume D 2), (v z : TauCeti.W1p0 volume D 2)⟫_ℝ =
      (∫ x in D, stochasticSobolevValueSlice u z x * stochasticSobolevValueSlice v z x) +
        (∫ x in D, ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ) :=
    fun z ↦ inner_w1p0_eq D (u z) (v z)
  have hslice_eq :
      (∫ z, ⟪(u z : TauCeti.W1p0 volume D 2), (v z : TauCeti.W1p0 volume D 2)⟫_ℝ ∂μZ) =
        ∫ z, ((∫ x in D, stochasticSobolevValueSlice u z x * stochasticSobolevValueSlice v z x) +
          (∫ x in D, ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ))
          ∂μZ := by
    simp_rw [hslice]
  refine hslice_eq.trans ?_
  have hval :
      (fun z ↦ ∫ x in D, stochasticSobolevValueSlice u z x * stochasticSobolevValueSlice v z x)
        =ᵐ[μZ]
      fun z ↦ ⟪((w1p0ValueL D).compLpL 2 μZ u) z,
        ((w1p0ValueL D).compLpL 2 μZ v) z⟫_ℝ := by
    filter_upwards [(w1p0ValueL D).coeFn_compLpL u,
      (w1p0ValueL D).coeFn_compLpL v] with z hu hv
    have h1 : ⟪((w1p0ValueL D).compLpL 2 μZ u) z, ((w1p0ValueL D).compLpL 2 μZ v) z⟫_ℝ =
        ⟪TauCeti.W1p.value (u z).1, TauCeti.W1p.value (v z).1⟫_ℝ :=
      congrArg₂ (⟪·, ·⟫_ℝ) (hu.trans (w1p0ValueL_apply D (u z)))
        (hv.trans (w1p0ValueL_apply D (v z)))
    exact (TauCeti.W1p.inner_value_eq_setIntegral (u z).1 (v z).1).symm.trans h1.symm
  have hgrad :
      (fun z ↦ ∫ x in D, ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ)
        =ᵐ[μZ]
      fun z ↦ ⟪((w1p0GradientL D).compLpL 2 μZ u) z,
        ((w1p0GradientL D).compLpL 2 μZ v) z⟫_ℝ := by
    filter_upwards [(w1p0GradientL D).coeFn_compLpL u,
      (w1p0GradientL D).coeFn_compLpL v] with z hu hv
    have h1 : ⟪((w1p0GradientL D).compLpL 2 μZ u) z,
        ((w1p0GradientL D).compLpL 2 μZ v) z⟫_ℝ =
        ⟪TauCeti.W1p.gradient (u z).1, TauCeti.W1p.gradient (v z).1⟫_ℝ :=
      congrArg₂ (⟪·, ·⟫_ℝ) (hu.trans (w1p0GradientL_apply D (u z)))
        (hv.trans (w1p0GradientL_apply D (v z)))
    exact (L2.inner_def (TauCeti.W1p.gradient (u z).1)
      (TauCeti.W1p.gradient (v z).1)).symm.trans h1.symm
  exact integral_add
    ((L2.integrable_inner ((w1p0ValueL D).compLpL 2 μZ u)
      ((w1p0ValueL D).compLpL 2 μZ v)).congr hval.symm)
    ((L2.integrable_inner ((w1p0GradientL D).compLpL 2 μZ u)
      ((w1p0GradientL D).compLpL 2 μZ v)).congr hgrad.symm)

end InnerProductStructure

/-! ### Quadratic Variational Functional, Energy Bilinear Form, and Stochastic Weak Form -/

section VariationalDefinitions

variable {d K : ℕ} (D : Opens Euc[d]) (μZ : Measure Euc[K]) (κ f : Euc[d] → Euc[K] → ℝ)

/-- Quadratic stochastic Ritz energy functional $J(u)$ in `\eqref{eqn:Ritz-form-precise-space}`. -/
noncomputable def sobolevQuadraticEnergy (u : StochasticSobolevSpace d K D μZ) : ℝ :=
  ∫ z, (∫ x in D,
    (1 / 2 : ℝ) * κ x z * ‖stochasticSobolevGradSlice u z x‖ ^ 2 -
      f x z * stochasticSobolevValueSlice u z x) ∂μZ

lemma sobolevQuadraticEnergy_def (u : StochasticSobolevSpace d K D μZ) :
    sobolevQuadraticEnergy D μZ κ f u =
      ∫ z, (∫ x in D,
        (1 / 2 : ℝ) * κ x z * ‖TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1 x‖ ^ 2 -
          f x z * TauCeti.W1p.value (u z : TauCeti.W1p0 volume D 2).1 x) ∂μZ := rfl

/-- Energy bilinear form $a_\kappa(u, v) = \mathbb{E}[\int_D \kappa \nabla u \cdot \nabla v\,dx]$.
-/
noncomputable def sobolevBilinearForm (u v : StochasticSobolevSpace d K D μZ) : ℝ :=
  ∫ z, (∫ x in D,
    κ x z * ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ) ∂μZ

lemma sobolevBilinearForm_def (u v : StochasticSobolevSpace d K D μZ) :
    sobolevBilinearForm D μZ κ u v =
      ∫ z, (∫ x in D,
        κ x z * ⟪TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1 x,
          TauCeti.W1p.gradient (v z : TauCeti.W1p0 volume D 2).1 x⟫_ℝ) ∂μZ := rfl

/-- Linear forcing functional $\ell_f(v) = \mathbb{E}[\int_D f(x, Z) v(x, Z)\,dx]$. -/
noncomputable def sobolevForcingFunctional (v : StochasticSobolevSpace d K D μZ) : ℝ :=
  ∫ z, (∫ x in D, f x z * stochasticSobolevValueSlice v z x) ∂μZ

lemma sobolevForcingFunctional_def (v : StochasticSobolevSpace d K D μZ) :
    sobolevForcingFunctional D μZ f v =
      ∫ z, (∫ x in D, f x z * TauCeti.W1p.value (v z : TauCeti.W1p0 volume D 2).1 x) ∂μZ := rfl

/-- Stochastic weak formulation `\eqref{eqn:weak-form}` on $L^2(\Gamma, H_0^1(D))$. -/
def SatisfiesStochasticWeakForm (u : StochasticSobolevSpace d K D μZ) : Prop :=
  ∀ v : StochasticSobolevSpace d K D μZ,
    ∫ z, (∫ x in D,
      κ x z * ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ -
        f x z * stochasticSobolevValueSlice v z x) ∂μZ = 0

lemma satisfiesStochasticWeakForm_def (u : StochasticSobolevSpace d K D μZ) :
    SatisfiesStochasticWeakForm D μZ κ f u ↔
      ∀ v : StochasticSobolevSpace d K D μZ,
        ∫ z, (∫ x in D,
          κ x z * ⟪TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1 x,
            TauCeti.W1p.gradient (v z : TauCeti.W1p0 volume D 2).1 x⟫_ℝ -
            f x z * TauCeti.W1p.value (v z : TauCeti.W1p0 volume D 2).1 x) ∂μZ = 0 := Iff.rfl

lemma satisfiesStochasticWeakForm_iff (u : StochasticSobolevSpace d K D μZ) :
    SatisfiesStochasticWeakForm D μZ κ f u ↔
      ∀ v : StochasticSobolevSpace d K D μZ,
        ∫ z, (∫ x in D,
          κ x z * ⟪TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1 x,
            TauCeti.W1p.gradient (v z : TauCeti.W1p0 volume D 2).1 x⟫_ℝ -
            f x z * TauCeti.W1p.value (v z : TauCeti.W1p0 volume D 2).1 x) ∂μZ = 0 := Iff.rfl

end VariationalDefinitions

private lemma integrable_norm_gradient_sq {d : ℕ} {μ : Measure Euc[d]} [μ.IsAddHaarMeasure]
    {D : Opens Euc[d]} (w : TauCeti.W1p μ D 2) :
    Integrable (fun x ↦ ‖TauCeti.W1p.gradient w x‖ ^ 2) (μ.restrict (D : Set Euc[d])) :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
    (Lp.memLp (TauCeti.W1p.gradient w))

/-! ### Integrability, Bilinearity, and Algebraic Expansion -/

section Estimates

variable {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} [SFinite μZ]
  {κ f : Euc[d] → Euc[K] → ℝ} {κMin κMax : ℝ}

private lemma integrable_mul_of_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha2 : Integrable (fun x ↦ a x ^ 2) μ) (hb2 : Integrable (fun x ↦ b x ^ 2) μ) :
    Integrable (fun x ↦ a x * b x) μ := by
  refine (ha2.add hb2).mono' (ha.mul hb) (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  have h1 : |a x| * |b x| ≤ 2 * |a x| * |b x| := by
    nlinarith [abs_nonneg (a x), abs_nonneg (b x)]
  simpa only [sq_abs] using h1.trans (two_mul_le_add_sq _ _)

private lemma abs_integral_mul_le_rpow_half {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (ha2 : Integrable (fun x ↦ a x ^ 2) μ) (hb2 : Integrable (fun x ↦ b x ^ 2) μ) :
    |∫ x, a x * b x ∂μ| ≤ (∫ x, a x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫ x, b x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have hma : MemLp a 2 μ :=
    (memLp_two_iff_integrable_sq_norm ha).mpr (by simpa [Real.norm_eq_abs, sq_abs] using ha2)
  have hmb : MemLp b 2 μ :=
    (memLp_two_iff_integrable_sq_norm hb).mpr (by simpa [Real.norm_eq_abs, sq_abs] using hb2)
  let fa := hma.toLp a
  let fb := hmb.toLp b
  have hinner : ∫ x, a x * b x ∂μ = ⟪fa, fb⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hma.coeFn_toLp, hmb.coeFn_toLp] with x hxa hxb
    rw [hxa, hxb, RCLike.inner_apply, conj_trivial, mul_comm]
  have hnorm_eq : ∀ {g : α → ℝ} (hg : MemLp g 2 μ),
      ‖hg.toLp g‖ = (∫ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    intro g hg
    have hsq : ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      simp [hx, Real.norm_eq_abs, sq_abs]
    rw [← hsq, ← Real.rpow_natCast ‖hg.toLp g‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  rw [hinner, ← hnorm_eq hma, ← hnorm_eq hmb]
  exact abs_real_inner_le_norm fa fb

omit [SFinite μZ] in
private lemma integrable_norm_sq_outer (u : StochasticSobolevSpace d K D μZ) :
    Integrable (fun z ↦ ‖u z‖ ^ 2) μZ :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private lemma ae_kappa_slices
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ)) :
    ∀ᵐ z ∂μZ, AEStronglyMeasurable (fun x ↦ κ x z) (volume.restrict (D : Set Euc[d])) ∧
      ∀ᵐ x ∂volume.restrict (D : Set Euc[d]), κMin ≤ κ x z ∧ κ x z ≤ κMax :=
  hκMeas.prodMk_right.and
    (MeasureTheory.Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hκBound))

private lemma ae_forcing_slices
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ)) :
    (∀ᵐ z ∂μZ, AEStronglyMeasurable (fun x ↦ f x z) (volume.restrict (D : Set Euc[d])) ∧
      Integrable (fun x ↦ (f x z) ^ 2) (volume.restrict (D : Set Euc[d]))) ∧
      Integrable (fun z ↦ ∫ x in D, (f x z) ^ 2) μZ ∧
      ∫ z, (∫ x in D, (f x z) ^ 2) ∂μZ =
        ∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ) := by
  have hsq : Integrable (fun p : Euc[d] × Euc[K] ↦ (f p.1 p.2) ^ 2)
      ((volume.restrict (D : Set Euc[d])).prod μZ) :=
    ((memLp_two_iff_integrable_sq_norm hfMem.aestronglyMeasurable).mp hfMem).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [Function.uncurry, Real.norm_eq_abs, sq_abs])
  refine ⟨hfMem.aestronglyMeasurable.prodMk_right.and hsq.prod_left_ae, hsq.integral_prod_right,
    (integral_prod_symm (fun p : Euc[d] × Euc[K] ↦ (f p.1 p.2) ^ 2) hsq).symm⟩

private lemma integrable_inner_kappa_grad_slice {z : Euc[K]}
    (hκMeasZ : AEStronglyMeasurable (fun x ↦ κ x z) (volume.restrict (D : Set Euc[d])))
    (hκBoundZ : ∀ᵐ x ∂volume.restrict (D : Set Euc[d]), κMin ≤ κ x z ∧ κ x z ≤ κMax)
    (hκMin : 0 < κMin) (w₁ w₂ : TauCeti.W1p0 volume D 2) :
    Integrable (fun x ↦ κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ)
      (volume.restrict (D : Set Euc[d])) := by
  refine (L2.integrable_inner (TauCeti.W1p.gradient w₁.1)
    (TauCeti.W1p.gradient w₂.1)).bdd_mul (c := max κMax 0) hκMeasZ ?_
  filter_upwards [hκBoundZ] with x ⟨hlo, hhi⟩
  rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hκMin hlo)]
  exact hhi.trans (le_max_left _ _)

private lemma rpow_half_sq_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx]; norm_num

private lemma norm_kappa_mul_inner_le {d : ℕ} {κMin κMax κx : ℝ} {v₁ v₂ : Euc[d]}
    (hκMin : 0 < κMin) (hlo : κMin ≤ κx) (hhi : κx ≤ κMax) :
    ‖κx * ⟪v₁, v₂⟫_ℝ‖ ≤ max κMax 0 * (‖v₁‖ * ‖v₂‖) := by
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le hκMin hlo)]
  exact mul_le_mul (hhi.trans (le_max_left _ _)) (norm_inner_le_norm _ _) (norm_nonneg _)
    (le_max_right _ _)

private lemma abs_integral_mul_le_norm_lp {α E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (f : Lp E₁ 2 μ) (g : Lp E₂ 2 μ)
    (hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ) (hg2 : Integrable (fun x ↦ ‖g x‖ ^ 2) μ)
    (hfn : ∫ x, ‖f x‖ ^ 2 ∂μ = ‖f‖ ^ 2) (hgn : ∫ x, ‖g x‖ ^ 2 ∂μ = ‖g‖ ^ 2) :
    |∫ x, ‖f x‖ * ‖g x‖ ∂μ| ≤ ‖f‖ * ‖g‖ := by
  have hcs := abs_integral_mul_le_rpow_half (Lp.aestronglyMeasurable f).norm
    (Lp.aestronglyMeasurable g).norm hf2 hg2
  exact hcs.trans_eq (congrArg₂ (· * ·)
    (hfn.symm ▸ rpow_half_sq_eq (norm_nonneg f))
    (hgn.symm ▸ rpow_half_sq_eq (norm_nonneg g)))

private lemma abs_integral_kappa_grad_le {z : Euc[K]}
    (hκMeasZ : AEStronglyMeasurable (fun x ↦ κ x z) (volume.restrict (D : Set Euc[d])))
    (hκBoundZ : ∀ᵐ x ∂volume.restrict (D : Set Euc[d]), κMin ≤ κ x z ∧ κ x z ≤ κMax)
    (hκMin : 0 < κMin) (w₁ w₂ : TauCeti.W1p0 volume D 2) :
    |∫ x in D, κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ| ≤
      max κMax 0 * ‖TauCeti.W1p.gradient w₁.1‖ * ‖TauCeti.W1p.gradient w₂.1‖ := by
  have hK0 : 0 ≤ max κMax 0 := le_max_right _ _
  have hintRHS : Integrable
      (fun x ↦ max κMax 0 * (‖TauCeti.W1p.gradient w₁.1 x‖ * ‖TauCeti.W1p.gradient w₂.1 x‖))
      (volume.restrict (D : Set Euc[d])) :=
    (integrable_mul_of_sq (Lp.aestronglyMeasurable _).norm (Lp.aestronglyMeasurable _).norm
      (integrable_norm_gradient_sq w₁.1)
      (integrable_norm_gradient_sq w₂.1)).const_mul _
  refine (Real.norm_eq_abs _).symm.trans_le ?_
  have h1 : ‖∫ x in D, κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ‖ ≤
      ∫ x in D, ‖κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ‖ :=
    norm_integral_le_integral_norm _
  have h2 : (∫ x in D, ‖κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ‖) ≤
      ∫ x in D, max κMax 0 *
        (‖TauCeti.W1p.gradient w₁.1 x‖ * ‖TauCeti.W1p.gradient w₂.1 x‖) := by
    refine integral_mono_ae
      (integrable_inner_kappa_grad_slice hκMeasZ hκBoundZ hκMin w₁ w₂).norm hintRHS ?_
    filter_upwards [hκBoundZ] with x ⟨hlo, hhi⟩
    exact norm_kappa_mul_inner_le hκMin hlo hhi
  have h3 : (∫ x in D, max κMax 0 *
        (‖TauCeti.W1p.gradient w₁.1 x‖ * ‖TauCeti.W1p.gradient w₂.1 x‖)) ≤
      max κMax 0 * (‖TauCeti.W1p.gradient w₁.1‖ * ‖TauCeti.W1p.gradient w₂.1‖) := by
    refine (integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ hK0)
    exact (le_abs_self _).trans (abs_integral_mul_le_norm_lp
      (TauCeti.W1p.gradient w₁.1) (TauCeti.W1p.gradient w₂.1)
      (integrable_norm_gradient_sq w₁.1)
      (integrable_norm_gradient_sq w₂.1)
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w₁.1)
      (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq w₂.1))
  exact (h1.trans (h2.trans h3)).trans_eq (mul_assoc _ _ _).symm

private lemma integrable_forcing_slice {z : Euc[K]}
    (hfMeasZ : AEStronglyMeasurable (fun x ↦ f x z) (volume.restrict (D : Set Euc[d])))
    (hfSqZ : Integrable (fun x ↦ (f x z) ^ 2) (volume.restrict (D : Set Euc[d])))
    (w : TauCeti.W1p0 volume D 2) :
    Integrable (fun x ↦ f x z * TauCeti.W1p.value w.1 x) (volume.restrict (D : Set Euc[d])) :=
  integrable_mul_of_sq hfMeasZ (Lp.aestronglyMeasurable _) hfSqZ
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (TauCeti.W1p.value w.1))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs]))

private lemma abs_integral_forcing_le {z : Euc[K]}
    (hfMeasZ : AEStronglyMeasurable (fun x ↦ f x z) (volume.restrict (D : Set Euc[d])))
    (hfSqZ : Integrable (fun x ↦ (f x z) ^ 2) (volume.restrict (D : Set Euc[d])))
    (w : TauCeti.W1p0 volume D 2) :
    |∫ x in D, f x z * TauCeti.W1p.value w.1 x| ≤
      (∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ) * ‖TauCeti.W1p.value w.1‖ := by
  have hwSq : Integrable (fun x ↦ (TauCeti.W1p.value w.1 x) ^ 2)
      (volume.restrict (D : Set Euc[d])) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp
      (Lp.memLp (TauCeti.W1p.value w.1))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hcs := abs_integral_mul_le_rpow_half hfMeasZ (Lp.aestronglyMeasurable _) hfSqZ hwSq
  have hval : (∫ x in D, (TauCeti.W1p.value w.1 x) ^ 2) ^ (1 / 2 : ℝ) =
      ‖TauCeti.W1p.value w.1‖ :=
    (congrArg (· ^ (1 / 2 : ℝ)) (TauCeti.W1p.integral_value_sq_eq_norm_value_sq w.1)).trans
      (rpow_half_sq_eq (norm_nonneg _))
  exact hcs.trans_eq (congrArg _ hval)

private lemma sq_rpow_half_eq {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma scalar_kappa_inner_diff {d : ℕ} (k : ℝ) (u₁ u₂ v₁ v₂ : Euc[d]) :
    k * ⟪u₁, u₂⟫_ℝ - k * ⟪v₁, v₂⟫_ℝ =
      k * ⟪u₁ - v₁, u₂⟫_ℝ + k * ⟪v₁, u₂ - v₂⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right]; ring

private lemma scalar_kappa_inner_smul_left {d : ℕ} (k c : ℝ) (v₁ v₂ : Euc[d]) :
    k * ⟪c • v₁, v₂⟫_ℝ = c * (k * ⟪v₁, v₂⟫_ℝ) := by
  rw [inner_smul_left, RCLike.conj_to_real]; ring

private lemma kappa_grad_sub_bound {z : Euc[K]}
    (hκMeasZ : AEStronglyMeasurable (fun x ↦ κ x z) (volume.restrict (D : Set Euc[d])))
    (hκBoundZ : ∀ᵐ x ∂volume.restrict (D : Set Euc[d]), κMin ≤ κ x z ∧ κ x z ≤ κMax)
    (hκMin : 0 < κMin) (a₁ a₂ b₁ b₂ : TauCeti.W1p0 volume D 2) :
    ‖(∫ x in D, κ x z * ⟪TauCeti.W1p.gradient a₁.1 x, TauCeti.W1p.gradient a₂.1 x⟫_ℝ) -
      (∫ x in D, κ x z * ⟪TauCeti.W1p.gradient b₁.1 x, TauCeti.W1p.gradient b₂.1 x⟫_ℝ)‖ ≤
      max κMax 0 * (‖a₁ - b₁‖ * ‖a₂‖ + ‖b₁‖ * ‖a₂ - b₂‖) := by
  have hg1 : TauCeti.W1p.gradient (a₁ - b₁).1 =
      TauCeti.W1p.gradient a₁.1 - TauCeti.W1p.gradient b₁.1 :=
    (congrArg TauCeti.W1p.gradient (Submodule.coe_sub _ a₁ b₁)).trans
      (TauCeti.W1p.gradient_sub a₁.1 b₁.1)
  have hg2 : TauCeti.W1p.gradient (a₂ - b₂).1 =
      TauCeti.W1p.gradient a₂.1 - TauCeti.W1p.gradient b₂.1 :=
    (congrArg TauCeti.W1p.gradient (Submodule.coe_sub _ a₂ b₂)).trans
      (TauCeti.W1p.gradient_sub a₂.1 b₂.1)
  have hdiff :
      (∫ x in D, κ x z * ⟪TauCeti.W1p.gradient a₁.1 x, TauCeti.W1p.gradient a₂.1 x⟫_ℝ) -
        (∫ x in D, κ x z * ⟪TauCeti.W1p.gradient b₁.1 x, TauCeti.W1p.gradient b₂.1 x⟫_ℝ) =
      (∫ x in D, κ x z * ⟪TauCeti.W1p.gradient (a₁ - b₁).1 x,
        TauCeti.W1p.gradient a₂.1 x⟫_ℝ) +
      (∫ x in D, κ x z * ⟪TauCeti.W1p.gradient b₁.1 x,
        TauCeti.W1p.gradient (a₂ - b₂).1 x⟫_ℝ) := by
    refine (integral_sub (integrable_inner_kappa_grad_slice hκMeasZ hκBoundZ hκMin a₁ a₂)
      (integrable_inner_kappa_grad_slice hκMeasZ hκBoundZ hκMin b₁ b₂)).symm.trans (.trans ?_
      (integral_add (integrable_inner_kappa_grad_slice hκMeasZ hκBoundZ hκMin (a₁ - b₁) a₂)
        (integrable_inner_kappa_grad_slice hκMeasZ hκBoundZ hκMin b₁ (a₂ - b₂))))
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient a₁.1) (TauCeti.W1p.gradient b₁.1),
      Lp.coeFn_sub (TauCeti.W1p.gradient a₂.1) (TauCeti.W1p.gradient b₂.1)] with x hx₁ hx₂
    have hL1 : TauCeti.W1p.gradient (a₁ - b₁).1 x =
        TauCeti.W1p.gradient a₁.1 x - TauCeti.W1p.gradient b₁.1 x :=
      (congrArg (fun g : Lp Euc[d] 2 (volume.restrict (D : Set Euc[d])) ↦ g x) hg1).trans
        (hx₁.trans (Pi.sub_apply _ _ x))
    have hL2 : TauCeti.W1p.gradient (a₂ - b₂).1 x =
        TauCeti.W1p.gradient a₂.1 x - TauCeti.W1p.gradient b₂.1 x :=
      (congrArg (fun g : Lp Euc[d] 2 (volume.restrict (D : Set Euc[d])) ↦ g x) hg2).trans
        (hx₂.trans (Pi.sub_apply _ _ x))
    have hR := congrArg₂ (· + ·)
      (congrArg (κ x z * ·) (congrArg (⟪·, TauCeti.W1p.gradient a₂.1 x⟫_ℝ) hL1))
      (congrArg (κ x z * ·) (congrArg (⟪TauCeti.W1p.gradient b₁.1 x, ·⟫_ℝ) hL2))
    exact (scalar_kappa_inner_diff (κ x z) _ _ _ _).trans hR.symm
  refine ((Real.norm_eq_abs _).trans (congrArg abs hdiff)).trans_le ?_
  calc
    |(∫ x in D, κ x z * ⟪TauCeti.W1p.gradient (a₁ - b₁).1 x,
          TauCeti.W1p.gradient a₂.1 x⟫_ℝ) +
        (∫ x in D, κ x z * ⟪TauCeti.W1p.gradient b₁.1 x,
          TauCeti.W1p.gradient (a₂ - b₂).1 x⟫_ℝ)|
      ≤ |∫ x in D, κ x z * ⟪TauCeti.W1p.gradient (a₁ - b₁).1 x,
            TauCeti.W1p.gradient a₂.1 x⟫_ℝ| +
          |∫ x in D, κ x z * ⟪TauCeti.W1p.gradient b₁.1 x,
            TauCeti.W1p.gradient (a₂ - b₂).1 x⟫_ℝ| := abs_add_le _ _
    _ ≤ max κMax 0 * ‖TauCeti.W1p.gradient (a₁ - b₁).1‖ * ‖TauCeti.W1p.gradient a₂.1‖ +
          max κMax 0 * ‖TauCeti.W1p.gradient b₁.1‖ * ‖TauCeti.W1p.gradient (a₂ - b₂).1‖ :=
        add_le_add (abs_integral_kappa_grad_le hκMeasZ hκBoundZ hκMin (a₁ - b₁) a₂)
          (abs_integral_kappa_grad_le hκMeasZ hκBoundZ hκMin b₁ (a₂ - b₂))
    _ ≤ max κMax 0 * ‖(a₁ - b₁).1‖ * ‖a₂.1‖ + max κMax 0 * ‖b₁.1‖ * ‖(a₂ - b₂).1‖ := by
        gcongr <;> exact TauCeti.W1p.norm_gradient_le _
    _ = max κMax 0 * (‖a₁ - b₁‖ * ‖a₂‖ + ‖b₁‖ * ‖a₂ - b₂‖) :=
        (congrArg₂ (· + ·) (mul_assoc _ _ _) (mul_assoc _ _ _)).trans (mul_add _ _ _).symm

private lemma preimage_singleton_indicator_notMem {α β : Type*} (g : α → β) {z : α}
    {s : β} (hne : s ≠ g z) :
    (g ⁻¹' {s}).indicator (fun _ ↦ (1 : ℝ)) z = 0 :=
  Set.indicator_of_notMem (s := g ⁻¹' {s}) (fun h ↦ hne (Set.mem_singleton_iff.mp h).symm) _

private lemma aestronglyMeasurable_inner_kappa_grad
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u v : StochasticSobolevSpace d K D μZ) :
    AEStronglyMeasurable
      (fun z ↦ ∫ x in D, κ x z * ⟪stochasticSobolevGradSlice u z x,
        stochasticSobolevGradSlice v z x⟫_ℝ) μZ := by
  classical
  rcases Lp.aestronglyMeasurable u with ⟨gu, hgu_meas, hgu_ae⟩
  rcases Lp.aestronglyMeasurable v with ⟨gv, hgv_meas, hgv_ae⟩
  let G : ℕ → Euc[K] → ℝ := fun n z ↦
    ∫ x in D, κ x z * ⟪TauCeti.W1p.gradient (hgu_meas.approx n z).1 x,
      TauCeti.W1p.gradient (hgv_meas.approx n z).1 x⟫_ℝ
  have hGmeas : ∀ n, AEStronglyMeasurable (G n) μZ := by
    intro n
    have hsum : G n = ∑ s ∈ (hgu_meas.approx n).range, ∑ t ∈ (hgv_meas.approx n).range,
        fun z ↦ ((hgu_meas.approx n) ⁻¹' {s}).indicator (fun _ ↦ (1 : ℝ)) z *
          (((hgv_meas.approx n) ⁻¹' {t}).indicator (fun _ ↦ (1 : ℝ)) z *
            ∫ x in D, κ x z * ⟪TauCeti.W1p.gradient s.1 x, TauCeti.W1p.gradient t.1 x⟫_ℝ) := by
      ext z
      refine Eq.symm ((Finset.sum_apply z _ _).trans
        ((Finset.sum_congr rfl fun s _ ↦ Finset.sum_apply z _ _).trans ?_))
      refine (Finset.sum_eq_single (hgu_meas.approx n z) ?_
        (fun h ↦ absurd (SimpleFunc.mem_range_self _ z) h)).trans ?_
      · intro s _ hne
        exact Finset.sum_eq_zero fun t _ ↦
          mul_eq_zero_of_left (preimage_singleton_indicator_notMem (hgu_meas.approx n) hne) _
      refine (Finset.sum_eq_single (hgv_meas.approx n z) ?_
        (fun h ↦ absurd (SimpleFunc.mem_range_self _ z) h)).trans ?_
      · intro t _ hne
        exact mul_eq_zero_of_right _
          (mul_eq_zero_of_left (preimage_singleton_indicator_notMem (hgv_meas.approx n) hne) _)
      exact (congrArg₂ (· * ·) (Set.indicator_of_mem rfl _)
        (congrArg₂ (· * ·) (Set.indicator_of_mem rfl _) rfl)).trans
        ((one_mul _).trans (one_mul _))
    have hsum_meas : AEStronglyMeasurable
        (∑ s ∈ (hgu_meas.approx n).range, ∑ t ∈ (hgv_meas.approx n).range,
          fun z ↦ ((hgu_meas.approx n) ⁻¹' {s}).indicator (fun _ ↦ (1 : ℝ)) z *
            (((hgv_meas.approx n) ⁻¹' {t}).indicator (fun _ ↦ (1 : ℝ)) z *
              ∫ x in D, κ x z *
                ⟪TauCeti.W1p.gradient s.1 x, TauCeti.W1p.gradient t.1 x⟫_ℝ)) μZ := by
      refine Finset.aestronglyMeasurable_sum _ fun s _ ↦
        Finset.aestronglyMeasurable_sum _ fun t _ ↦ ?_
      refine (aestronglyMeasurable_const.indicator
        ((hgu_meas.approx n).measurableSet_preimage {s})).mul
        ((aestronglyMeasurable_const.indicator
          ((hgv_meas.approx n).measurableSet_preimage {t})).mul ?_)
      exact (hκMeas.prod_swap.mul
        ((Lp.aestronglyMeasurable _).inner
          (Lp.aestronglyMeasurable _)).comp_snd).integral_prod_right'
    exact hsum.symm ▸ hsum_meas
  refine aestronglyMeasurable_of_tendsto_ae atTop hGmeas ?_
  filter_upwards [ae_kappa_slices hκBound hκMeas, hgu_ae, hgv_ae] with z ⟨hκMZ, hκBZ⟩ hzu hzv
  have hslice_eq :
      (∫ x in D, κ x z * ⟪stochasticSobolevGradSlice u z x,
        stochasticSobolevGradSlice v z x⟫_ℝ) =
      ∫ x in D, κ x z * ⟪TauCeti.W1p.gradient (gu z).1 x, TauCeti.W1p.gradient (gv z).1 x⟫_ℝ := by
    dsimp only [stochasticSobolevGradSlice]
    exact congrArg₂ (fun w₁ w₂ : TauCeti.W1p0 volume D 2 ↦
      ∫ x in D, κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ) hzu hzv
  have htRHS : Filter.Tendsto
      (fun n ↦ max κMax 0 * (‖hgu_meas.approx n z - gu z‖ * ‖hgv_meas.approx n z‖ +
        ‖gu z‖ * ‖hgv_meas.approx n z - gv z‖)) atTop (nhds 0) := by
    have ht1 := tendsto_iff_norm_sub_tendsto_zero.mp (hgu_meas.tendsto_approx z)
    have ht2 := (hgv_meas.tendsto_approx z).norm
    have ht3 := tendsto_iff_norm_sub_tendsto_zero.mp (hgv_meas.tendsto_approx z)
    simpa using ((ht1.mul ht2).add (tendsto_const_nhds.mul ht3)).const_mul (max κMax 0)
  have htend : Filter.Tendsto
      (fun n ↦ ‖G n z - ∫ x in D, κ x z * ⟪TauCeti.W1p.gradient (gu z).1 x,
        TauCeti.W1p.gradient (gv z).1 x⟫_ℝ‖) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ kappa_grad_sub_bound hκMZ hκBZ hκMin
        (hgu_meas.approx n z) (hgv_meas.approx n z) (gu z) (gv z)) htRHS
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hslice_eq ▸ htend)

private lemma forcing_sub_bound {z : Euc[K]}
    (hfMeasZ : AEStronglyMeasurable (fun x ↦ f x z) (volume.restrict (D : Set Euc[d])))
    (hfSqZ : Integrable (fun x ↦ (f x z) ^ 2) (volume.restrict (D : Set Euc[d])))
    (a b : TauCeti.W1p0 volume D 2) :
    ‖(∫ x in D, f x z * TauCeti.W1p.value a.1 x) -
      (∫ x in D, f x z * TauCeti.W1p.value b.1 x)‖ ≤
      (∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ) * ‖a - b‖ := by
  have hdiff : (∫ x in D, f x z * TauCeti.W1p.value a.1 x) -
      (∫ x in D, f x z * TauCeti.W1p.value b.1 x) =
      ∫ x in D, f x z * TauCeti.W1p.value (a - b).1 x := by
    refine (integral_sub (integrable_forcing_slice hfMeasZ hfSqZ a)
      (integrable_forcing_slice hfMeasZ hfSqZ b)).symm.trans (integral_congr_ae ?_)
    filter_upwards [TauCeti.W1p.value_sub_ae a.1 b.1] with x hx
    have hcoe : TauCeti.W1p.value (a - b).1 x =
        TauCeti.W1p.value a.1 x - TauCeti.W1p.value b.1 x :=
      (congrArg (fun g : Lp ℝ 2 (volume.restrict (D : Set Euc[d])) ↦ g x)
        (congrArg TauCeti.W1p.value (Submodule.coe_sub _ a b))).trans
        (hx.trans (Pi.sub_apply _ _ x))
    exact (mul_sub (f x z) _ _).symm.trans (congrArg (f x z * ·) hcoe.symm)
  refine ((Real.norm_eq_abs _).trans (congrArg abs hdiff)).trans_le ?_
  exact (abs_integral_forcing_le hfMeasZ hfSqZ (a - b)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))

private lemma aestronglyMeasurable_forcing
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (v : StochasticSobolevSpace d K D μZ) :
    AEStronglyMeasurable (fun z ↦ ∫ x in D, f x z * stochasticSobolevValueSlice v z x) μZ := by
  classical
  rcases Lp.aestronglyMeasurable v with ⟨gv, hgv_meas, hgv_ae⟩
  let F : ℕ → Euc[K] → ℝ := fun n z ↦
    ∫ x in D, f x z * TauCeti.W1p.value (hgv_meas.approx n z).1 x
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) μZ := by
    intro n
    have hsum : F n = ∑ t ∈ (hgv_meas.approx n).range,
        fun z ↦ ((hgv_meas.approx n) ⁻¹' {t}).indicator (fun _ ↦ (1 : ℝ)) z *
          ∫ x in D, f x z * TauCeti.W1p.value t.1 x := by
      ext z
      refine Eq.symm ((Finset.sum_apply z _ _).trans ?_)
      refine (Finset.sum_eq_single (hgv_meas.approx n z) ?_
        (fun h ↦ absurd (SimpleFunc.mem_range_self _ z) h)).trans ?_
      · intro t _ hne
        exact mul_eq_zero_of_left (preimage_singleton_indicator_notMem (hgv_meas.approx n) hne) _
      exact (congrArg (· * F n z) (Set.indicator_of_mem rfl _)).trans (one_mul _)
    have hsum_meas : AEStronglyMeasurable
        (∑ t ∈ (hgv_meas.approx n).range,
          fun z ↦ ((hgv_meas.approx n) ⁻¹' {t}).indicator (fun _ ↦ (1 : ℝ)) z *
            ∫ x in D, f x z * TauCeti.W1p.value t.1 x) μZ := by
      refine Finset.aestronglyMeasurable_sum _ fun t _ ↦ ?_
      refine (aestronglyMeasurable_const.indicator
        ((hgv_meas.approx n).measurableSet_preimage {t})).mul ?_
      exact (hfMem.aestronglyMeasurable.prod_swap.mul
        (Lp.aestronglyMeasurable _).comp_snd).integral_prod_right'
    exact hsum.symm ▸ hsum_meas
  refine aestronglyMeasurable_of_tendsto_ae atTop hFmeas ?_
  filter_upwards [(ae_forcing_slices hfMem).1, hgv_ae] with z ⟨hfMZ, hfSqZ⟩ hzv
  have hslice_eq : (∫ x in D, f x z * stochasticSobolevValueSlice v z x) =
      ∫ x in D, f x z * TauCeti.W1p.value (gv z).1 x := by
    dsimp only [stochasticSobolevValueSlice]
    exact congrArg (fun w : TauCeti.W1p0 volume D 2 ↦
      ∫ x in D, f x z * TauCeti.W1p.value w.1 x) hzv
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp (hgv_meas.tendsto_approx z)
  have htend : Filter.Tendsto
      (fun n ↦ ‖F n z - ∫ x in D, f x z * TauCeti.W1p.value (gv z).1 x‖) atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ forcing_sub_bound hfMZ hfSqZ (hgv_meas.approx n z) (gv z))
      (by simpa using ht.const_mul ((∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (hslice_eq ▸ htend)

private lemma norm_integral_kappa_grad_slice_le {z : Euc[K]}
    (hκMeasZ : AEStronglyMeasurable (fun x ↦ κ x z) (volume.restrict (D : Set Euc[d])))
    (hκBoundZ : ∀ᵐ x ∂volume.restrict (D : Set Euc[d]), κMin ≤ κ x z ∧ κ x z ≤ κMax)
    (hκMin : 0 < κMin) (w₁ w₂ : TauCeti.W1p0 volume D 2) :
    ‖∫ x in D, κ x z * ⟪TauCeti.W1p.gradient w₁.1 x, TauCeti.W1p.gradient w₂.1 x⟫_ℝ‖ ≤
      max κMax 0 * (‖w₁‖ * ‖w₂‖) :=
  ((Real.norm_eq_abs _).trans_le ((abs_integral_kappa_grad_le hκMeasZ hκBoundZ hκMin w₁ w₂).trans
    (by gcongr <;> exact TauCeti.W1p.norm_gradient_le _))).trans_eq (mul_assoc _ _ _)

private lemma integrable_sobolevBilinearForm_slice
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u v : StochasticSobolevSpace d K D μZ) :
    Integrable
      (fun z ↦ ∫ x in D,
        κ x z * ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ) μZ := by
  have hrhs : Integrable (fun z ↦ max κMax 0 * (‖u z‖ * ‖v z‖)) μZ :=
    (integrable_mul_of_sq (Lp.aestronglyMeasurable u).norm (Lp.aestronglyMeasurable v).norm
      (integrable_norm_sq_outer u) (integrable_norm_sq_outer v)).const_mul _
  refine hrhs.mono' (aestronglyMeasurable_inner_kappa_grad hκMin hκBound hκMeas u v) ?_
  filter_upwards [ae_kappa_slices hκBound hκMeas] with z ⟨hκMZ, hκBZ⟩
  exact norm_integral_kappa_grad_slice_le hκMZ hκBZ hκMin (u z) (v z)

private lemma abs_sobolevBilinearForm_le
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u v : StochasticSobolevSpace d K D μZ) :
    |sobolevBilinearForm D μZ κ u v| ≤ max κMax 0 * ‖u‖ * ‖v‖ := by
  have hK0 : 0 ≤ max κMax 0 := le_max_right _ _
  have hrhs : Integrable (fun z ↦ max κMax 0 * (‖u z‖ * ‖v z‖)) μZ :=
    (integrable_mul_of_sq (Lp.aestronglyMeasurable u).norm (Lp.aestronglyMeasurable v).norm
      (integrable_norm_sq_outer u) (integrable_norm_sq_outer v)).const_mul _
  dsimp only [sobolevBilinearForm]
  calc
    |∫ z, (∫ x in D,
        κ x z * ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ) ∂μZ|
      ≤ ∫ z, ‖∫ x in D,
          κ x z * ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ‖ ∂μZ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ z, max κMax 0 * (‖u z‖ * ‖v z‖) ∂μZ := by
        refine integral_mono_ae
          (integrable_sobolevBilinearForm_slice hκMin hκBound hκMeas u v).norm hrhs ?_
        filter_upwards [ae_kappa_slices hκBound hκMeas] with z ⟨hκMZ, hκBZ⟩
        exact norm_integral_kappa_grad_slice_le hκMZ hκBZ hκMin (u z) (v z)
    _ = max κMax 0 * ∫ z, ‖u z‖ * ‖v z‖ ∂μZ := integral_const_mul _ _
    _ ≤ max κMax 0 * (‖u‖ * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hK0
        exact (le_abs_self _).trans (abs_integral_mul_le_norm_lp u v
          (integrable_norm_sq_outer u) (integrable_norm_sq_outer v)
          (Lp.integral_norm_sq_eq_norm_sq u) (Lp.integral_norm_sq_eq_norm_sq v))
    _ = max κMax 0 * ‖u‖ * ‖v‖ := (mul_assoc _ _ _).symm

private lemma forcing_rpow_half_integrable_sq_and_meas
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ)) :
    Integrable (fun z ↦ ((∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)) ^ 2) μZ ∧
      AEStronglyMeasurable (fun z ↦ (∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)) μZ :=
  have hae := ae_forcing_slices hfMem
  ⟨hae.2.1.congr (Filter.Eventually.of_forall fun _ ↦
      (sq_rpow_half_eq (integral_nonneg fun _ ↦ sq_nonneg _)).symm),
    (Real.continuous_rpow_const (by norm_num)).comp_aestronglyMeasurable
      hae.2.1.aestronglyMeasurable⟩

private lemma norm_integral_forcing_slice_le_mul {z : Euc[K]}
    (hfMZ : AEStronglyMeasurable (fun x ↦ f x z) (volume.restrict (D : Set Euc[d])))
    (hfSqZ : Integrable (fun x ↦ (f x z) ^ 2) (volume.restrict (D : Set Euc[d])))
    (w : TauCeti.W1p0 volume D 2) :
    ‖∫ x in D, f x z * TauCeti.W1p.value w.1 x‖ ≤
      (∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ) * ‖w‖ :=
  (Real.norm_eq_abs _).trans_le
    ((abs_integral_forcing_le hfMZ hfSqZ _).trans
      (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_value_le _)
        (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)))

private lemma integrable_sobolevForcingFunctional_slice
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (v : StochasticSobolevSpace d K D μZ) :
    Integrable (fun z ↦ ∫ x in D, f x z * stochasticSobolevValueSlice v z x) μZ := by
  have hae := ae_forcing_slices hfMem
  have hF := forcing_rpow_half_integrable_sq_and_meas hfMem
  refine (integrable_mul_of_sq hF.2 (Lp.aestronglyMeasurable v).norm
    hF.1 (integrable_norm_sq_outer v)).mono' (aestronglyMeasurable_forcing hfMem v) ?_
  filter_upwards [hae.1] with z ⟨hfMZ, hfSqZ⟩
  exact norm_integral_forcing_slice_le_mul hfMZ hfSqZ (v z)

private lemma abs_sobolevForcingFunctional_le
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (v : StochasticSobolevSpace d K D μZ) :
    |sobolevForcingFunctional D μZ f v| ≤
      (∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ)) ^ (1 / 2 : ℝ) * ‖v‖ := by
  have hae := ae_forcing_slices hfMem
  have hF := forcing_rpow_half_integrable_sq_and_meas hfMem
  dsimp only [sobolevForcingFunctional]
  calc
    |∫ z, (∫ x in D, f x z * stochasticSobolevValueSlice v z x) ∂μZ|
      ≤ ∫ z, ‖∫ x in D, f x z * stochasticSobolevValueSlice v z x‖ ∂μZ :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ z, (∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ) * ‖v z‖ ∂μZ := by
        refine integral_mono_ae (integrable_sobolevForcingFunctional_slice hfMem v).norm
          (integrable_mul_of_sq hF.2 (Lp.aestronglyMeasurable v).norm
            hF.1 (integrable_norm_sq_outer v)) ?_
        filter_upwards [hae.1] with z ⟨hfMZ, hfSqZ⟩
        exact norm_integral_forcing_slice_le_mul hfMZ hfSqZ (v z)
    _ ≤ (∫ z, ((∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ∂μZ) ^ (1 / 2 : ℝ) *
          (∫ z, ‖v z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) :=
        (le_abs_self _).trans
          (abs_integral_mul_le_rpow_half hF.2 (Lp.aestronglyMeasurable v).norm
            hF.1 (integrable_norm_sq_outer v))
    _ = (∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ)) ^ (1 / 2 : ℝ) *
          ‖v‖ := by
        have h1 : ∫ z, ((∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ∂μZ =
            ∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ) :=
          (integral_congr_ae (Filter.Eventually.of_forall fun z ↦
            sq_rpow_half_eq (integral_nonneg fun _ ↦ sq_nonneg _))).trans hae.2.2
        exact congrArg₂ (· * ·) (congrArg (· ^ (1 / 2 : ℝ)) h1)
          ((congrArg (· ^ (1 / 2 : ℝ)) (Lp.integral_norm_sq_eq_norm_sq v)).trans
            (rpow_half_sq_eq (norm_nonneg v)))

end Estimates

/-! ### Algebraic Identities for $a_\kappa$, $\ell_f$, and $J$ -/

private lemma scalar_half_norm_sq {d : ℕ} (k : ℝ) (v : Euc[d]) (f val : ℝ) :
    (1 / 2 : ℝ) * k * ‖v‖ ^ 2 - f * val = (1 / 2 : ℝ) * (k * ⟪v, v⟫_ℝ) - f * val := by
  rw [real_inner_self_eq_norm_sq]; ring

private lemma scalar_quad_expand (auu auv avu avv fu fv ε : ℝ) (havu : avu = auv) :
    (1 / 2 : ℝ) * (auu + ε * auv + (ε * avu + ε * (ε * avv))) - (fu + ε * fv) =
      ((1 / 2 : ℝ) * auu - fu) + ε * (auv - fv) + (1 / 2 : ℝ) * ε ^ 2 * avv := by
  subst havu; ring

section AlgebraicIdentities

variable {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} {κ f : Euc[d] → Euc[K] → ℝ}
  {κMin κMax : ℝ}

/-- Symmetry of the energy bilinear form $a_\kappa(u, v) = a_\kappa(v, u)$. -/
theorem sobolevBilinearForm_symm (u v : StochasticSobolevSpace d K D μZ) :
    sobolevBilinearForm D μZ κ u v = sobolevBilinearForm D μZ κ v u := by
  dsimp only [sobolevBilinearForm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      congrArg (κ x z * ·) (real_inner_comm _ _)))

/-- Left homogeneity of $a_\kappa$. -/
theorem sobolevBilinearForm_smul_left (c : ℝ) (u v : StochasticSobolevSpace d K D μZ) :
    sobolevBilinearForm D μZ κ (c • u) v = c * sobolevBilinearForm D μZ κ u v := by
  dsimp only [sobolevBilinearForm]
  refine (integral_congr_ae ?_).trans (integral_const_mul c _)
  filter_upwards [Lp.coeFn_smul c u] with z hzu
  have hsmul : stochasticSobolevGradSlice (D := D) (μZ := μZ) (c • u) z =
      c • stochasticSobolevGradSlice u z :=
    (congrArg (fun w : TauCeti.W1p0 volume D 2 ↦ TauCeti.W1p.gradient w.1)
      (hzu.trans (Pi.smul_apply c ⇑u z))).trans
      ((TauCeti.W1p.gradientL_apply _).symm.trans
        ((map_smul TauCeti.W1p.gradientL c (u z).1).trans
          (congrArg (c • ·) (TauCeti.W1p.gradientL_apply (u z).1))))
  refine (integral_congr_ae ?_).trans (integral_const_mul c _)
  filter_upwards [Lp.coeFn_smul c (stochasticSobolevGradSlice u z)] with x hx
  have hxs : stochasticSobolevGradSlice (D := D) (μZ := μZ) (c • u) z x =
      c • stochasticSobolevGradSlice u z x :=
    (congrArg (fun g : Lp Euc[d] 2 (volume.restrict (D : Set Euc[d])) ↦ g x) hsmul).trans
      (hx.trans (Pi.smul_apply c ⇑(stochasticSobolevGradSlice u z) x))
  exact (congrArg (fun g ↦ κ x z * ⟪g, stochasticSobolevGradSlice v z x⟫_ℝ) hxs).trans
    (scalar_kappa_inner_smul_left (κ x z) c _ _)

/-- Right homogeneity of $a_\kappa$. -/
theorem sobolevBilinearForm_smul_right (c : ℝ) (u v : StochasticSobolevSpace d K D μZ) :
    sobolevBilinearForm D μZ κ u (c • v) = c * sobolevBilinearForm D μZ κ u v :=
  (sobolevBilinearForm_symm u (c • v)).trans
    ((sobolevBilinearForm_smul_left c v u).trans
      (congrArg (c * ·) (sobolevBilinearForm_symm v u)))

/-- Homogeneity of the forcing functional $\ell_f$. -/
theorem sobolevForcingFunctional_smul (c : ℝ) (v : StochasticSobolevSpace d K D μZ) :
    sobolevForcingFunctional D μZ f (c • v) = c * sobolevForcingFunctional D μZ f v := by
  dsimp only [sobolevForcingFunctional]
  refine (integral_congr_ae ?_).trans (integral_const_mul c _)
  filter_upwards [Lp.coeFn_smul c v] with z hzv
  have hsmul : stochasticSobolevValueSlice (D := D) (μZ := μZ) (c • v) z =
      c • stochasticSobolevValueSlice v z :=
    (congrArg (fun w : TauCeti.W1p0 volume D 2 ↦ TauCeti.W1p.value w.1)
      (hzv.trans (Pi.smul_apply c ⇑v z))).trans
      ((TauCeti.W1p.valueL_apply _).symm.trans
        ((map_smul TauCeti.W1p.valueL c (v z).1).trans
          (congrArg (c • ·) (TauCeti.W1p.valueL_apply (v z).1))))
  refine (integral_congr_ae ?_).trans (integral_const_mul c _)
  filter_upwards [Lp.coeFn_smul c (stochasticSobolevValueSlice v z)] with x hx
  have hxs : stochasticSobolevValueSlice (D := D) (μZ := μZ) (c • v) z x =
      c • stochasticSobolevValueSlice v z x :=
    (congrArg (fun g : Lp ℝ 2 (volume.restrict (D : Set Euc[d])) ↦ g x) hsmul).trans
      (hx.trans (Pi.smul_apply c ⇑(stochasticSobolevValueSlice v z) x))
  exact (congrArg (f x z * ·) (hxs.trans (smul_eq_mul c _))).trans (mul_left_comm (f x z) c _)

variable [SFinite μZ]

/-- Left additivity of $a_\kappa$. -/
theorem sobolevBilinearForm_add_left
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u₁ u₂ v : StochasticSobolevSpace d K D μZ) :
    sobolevBilinearForm D μZ κ (u₁ + u₂) v =
      sobolevBilinearForm D μZ κ u₁ v + sobolevBilinearForm D μZ κ u₂ v := by
  dsimp only [sobolevBilinearForm]
  refine (integral_congr_ae ?_).trans
    (integral_add (integrable_sobolevBilinearForm_slice hκMin hκBound hκMeas u₁ v)
      (integrable_sobolevBilinearForm_slice hκMin hκBound hκMeas u₂ v))
  filter_upwards [ae_kappa_slices hκBound hκMeas, Lp.coeFn_add u₁ u₂] with z ⟨hκMZ, hκBZ⟩ hzu
  have hadd : stochasticSobolevGradSlice (D := D) (μZ := μZ) (u₁ + u₂) z =
      stochasticSobolevGradSlice u₁ z + stochasticSobolevGradSlice u₂ z :=
    (congrArg (fun w : TauCeti.W1p0 volume D 2 ↦ TauCeti.W1p.gradient w.1)
      (hzu.trans (Pi.add_apply ⇑u₁ ⇑u₂ z))).trans (TauCeti.W1p.gradient_add _ _)
  refine (integral_congr_ae ?_).trans
    (integral_add (integrable_inner_kappa_grad_slice hκMZ hκBZ hκMin (u₁ z) (v z))
      (integrable_inner_kappa_grad_slice hκMZ hκBZ hκMin (u₂ z) (v z)))
  filter_upwards [Lp.coeFn_add (stochasticSobolevGradSlice u₁ z)
    (stochasticSobolevGradSlice u₂ z)] with x hx
  have hxg : stochasticSobolevGradSlice (D := D) (μZ := μZ) (u₁ + u₂) z x =
      stochasticSobolevGradSlice u₁ z x + stochasticSobolevGradSlice u₂ z x :=
    (congrArg (fun g : Lp Euc[d] 2 (volume.restrict (D : Set Euc[d])) ↦ g x) hadd).trans
      (hx.trans (Pi.add_apply ⇑(stochasticSobolevGradSlice u₁ z)
        ⇑(stochasticSobolevGradSlice u₂ z) x))
  exact (congrArg (κ x z * ·)
    ((congrArg (⟪·, stochasticSobolevGradSlice v z x⟫_ℝ) hxg).trans
      (inner_add_left _ _ _))).trans (mul_add _ _ _)

/-- Right additivity of $a_\kappa$. -/
theorem sobolevBilinearForm_add_right
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u v₁ v₂ : StochasticSobolevSpace d K D μZ) :
    sobolevBilinearForm D μZ κ u (v₁ + v₂) =
      sobolevBilinearForm D μZ κ u v₁ + sobolevBilinearForm D μZ κ u v₂ :=
  (sobolevBilinearForm_symm u (v₁ + v₂)).trans
    ((sobolevBilinearForm_add_left hκMin hκBound hκMeas v₁ v₂ u).trans
      (congrArg₂ (· + ·) (sobolevBilinearForm_symm v₁ u) (sobolevBilinearForm_symm v₂ u)))

/-- Additivity of the forcing functional $\ell_f$. -/
theorem sobolevForcingFunctional_add
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (v₁ v₂ : StochasticSobolevSpace d K D μZ) :
    sobolevForcingFunctional D μZ f (v₁ + v₂) =
      sobolevForcingFunctional D μZ f v₁ + sobolevForcingFunctional D μZ f v₂ := by
  dsimp only [sobolevForcingFunctional]
  refine (integral_congr_ae ?_).trans
    (integral_add (integrable_sobolevForcingFunctional_slice hfMem v₁)
      (integrable_sobolevForcingFunctional_slice hfMem v₂))
  filter_upwards [(ae_forcing_slices hfMem).1, Lp.coeFn_add v₁ v₂] with z ⟨hfMZ, hfSqZ⟩ hzv
  have hadd : stochasticSobolevValueSlice (D := D) (μZ := μZ) (v₁ + v₂) z =
      stochasticSobolevValueSlice v₁ z + stochasticSobolevValueSlice v₂ z :=
    (congrArg (fun w : TauCeti.W1p0 volume D 2 ↦ TauCeti.W1p.value w.1)
      (hzv.trans (Pi.add_apply ⇑v₁ ⇑v₂ z))).trans
      ((TauCeti.W1p.valueL_apply _).symm.trans
        ((map_add TauCeti.W1p.valueL (v₁ z).1 (v₂ z).1).trans
          (congrArg₂ (· + ·) (TauCeti.W1p.valueL_apply (v₁ z).1)
            (TauCeti.W1p.valueL_apply (v₂ z).1))))
  refine (integral_congr_ae ?_).trans
    (integral_add (integrable_forcing_slice hfMZ hfSqZ (v₁ z))
      (integrable_forcing_slice hfMZ hfSqZ (v₂ z)))
  filter_upwards [Lp.coeFn_add (stochasticSobolevValueSlice v₁ z)
    (stochasticSobolevValueSlice v₂ z)] with x hx
  have hxa : stochasticSobolevValueSlice (D := D) (μZ := μZ) (v₁ + v₂) z x =
      stochasticSobolevValueSlice v₁ z x + stochasticSobolevValueSlice v₂ z x :=
    (congrArg (fun g : Lp ℝ 2 (volume.restrict (D : Set Euc[d])) ↦ g x) hadd).trans
      (hx.trans (Pi.add_apply ⇑(stochasticSobolevValueSlice v₁ z)
        ⇑(stochasticSobolevValueSlice v₂ z) x))
  exact (congrArg (f x z * ·) hxa).trans (mul_add _ _ _)

/-- Decomposition $J(u) = \frac{1}{2} a_\kappa(u, u) - \ell_f(u)$. -/
theorem sobolevQuadraticEnergy_eq_half_bilinear_sub_forcing
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u : StochasticSobolevSpace d K D μZ) :
    sobolevQuadraticEnergy D μZ κ f u =
      (1 / 2 : ℝ) * sobolevBilinearForm D μZ κ u u - sobolevForcingFunctional D μZ f u := by
  dsimp only [sobolevQuadraticEnergy, sobolevBilinearForm, sobolevForcingFunctional]
  refine (integral_congr_ae ?_).trans ((integral_sub
    ((integrable_sobolevBilinearForm_slice hκMin hκBound hκMeas u u).const_mul _)
    (integrable_sobolevForcingFunctional_slice hfMem u)).trans
      (congrArg₂ (· - ·) (integral_const_mul _ _) rfl))
  filter_upwards [ae_kappa_slices hκBound hκMeas, (ae_forcing_slices hfMem).1] with
    z ⟨hκMZ, hκBZ⟩ ⟨hfMZ, hfSqZ⟩
  exact (integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    scalar_half_norm_sq _ _ _ _)).trans ((integral_sub
      ((integrable_inner_kappa_grad_slice hκMZ hκBZ hκMin (u z) (u z)).const_mul _)
      (integrable_forcing_slice hfMZ hfSqZ (u z))).trans
      (congrArg₂ (· - ·) (integral_const_mul _ _) rfl))

/-- Exact quadratic expansion of $J(u + \varepsilon v)$ along a line. -/
theorem sobolevQuadraticEnergy_add_smul_eq
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u v : StochasticSobolevSpace d K D μZ) (ε : ℝ) :
    sobolevQuadraticEnergy D μZ κ f (u + ε • v) =
      sobolevQuadraticEnergy D μZ κ f u +
        ε * (sobolevBilinearForm D μZ κ u v - sobolevForcingFunctional D μZ f v) +
        (1 / 2 : ℝ) * ε ^ 2 * sobolevBilinearForm D μZ κ v v := by
  have heq := sobolevQuadraticEnergy_eq_half_bilinear_sub_forcing hκMin hκBound hκMeas hfMem
  have hbil_full :
      sobolevBilinearForm D μZ κ (u + ε • v) (u + ε • v) =
        sobolevBilinearForm D μZ κ u u + ε * sobolevBilinearForm D μZ κ u v +
          (ε * sobolevBilinearForm D μZ κ v u + ε * (ε * sobolevBilinearForm D μZ κ v v)) :=
    (sobolevBilinearForm_add_left hκMin hκBound hκMeas u (ε • v) (u + ε • v)).trans
      (congrArg₂ (· + ·)
        ((sobolevBilinearForm_add_right hκMin hκBound hκMeas u u (ε • v)).trans
          (congrArg₂ (· + ·) rfl (sobolevBilinearForm_smul_right ε u v)))
        ((sobolevBilinearForm_add_right hκMin hκBound hκMeas (ε • v) u (ε • v)).trans
          (congrArg₂ (· + ·) (sobolevBilinearForm_smul_left ε v u)
            ((sobolevBilinearForm_smul_left ε v (ε • v)).trans
              (congrArg (ε * ·) (sobolevBilinearForm_smul_right ε v v))))))
  have hf_full :
      sobolevForcingFunctional D μZ f (u + ε • v) =
        sobolevForcingFunctional D μZ f u + ε * sobolevForcingFunctional D μZ f v :=
    (sobolevForcingFunctional_add hfMem u (ε • v)).trans
      (congrArg₂ (· + ·) rfl (sobolevForcingFunctional_smul ε v))
  exact ((heq (u + ε • v)).trans
    (congrArg₂ (· - ·) (congrArg ((1 / 2 : ℝ) * ·) hbil_full) hf_full)).trans
    ((scalar_quad_expand _ _ _ _ _ _ ε (sobolevBilinearForm_symm v u)).trans
      (congrArg₂ (· + ·) (congrArg (· + _) (heq u).symm) rfl))

/-- Equivalence between `SatisfiesStochasticWeakForm` and $a_\kappa(u, v) = \ell_f(v)$. -/
theorem satisfiesStochasticWeakForm_iff_bilinear_eq_forcing
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u : StochasticSobolevSpace d K D μZ) :
    SatisfiesStochasticWeakForm D μZ κ f u ↔
      ∀ v : StochasticSobolevSpace d K D μZ,
        sobolevBilinearForm D μZ κ u v = sobolevForcingFunctional D μZ f v := by
  refine forall_congr' fun v ↦ ?_
  have h1 :
      (∫ z, (∫ x in D,
        κ x z * ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ -
          f x z * stochasticSobolevValueSlice v z x) ∂μZ) =
      ∫ z, (∫ x in D, κ x z *
          ⟪stochasticSobolevGradSlice u z x, stochasticSobolevGradSlice v z x⟫_ℝ) -
        (∫ x in D, f x z * stochasticSobolevValueSlice v z x) ∂μZ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_kappa_slices hκBound hκMeas, (ae_forcing_slices hfMem).1] with
      z ⟨hκMZ, hκBZ⟩ ⟨hfMZ, hfSqZ⟩
    exact integral_sub (integrable_inner_kappa_grad_slice hκMZ hκBZ hκMin (u z) (v z))
      (integrable_forcing_slice hfMZ hfSqZ (v z))
  have hsub := h1.trans (integral_sub
    (integrable_sobolevBilinearForm_slice hκMin hκBound hκMeas u v)
    (integrable_sobolevForcingFunctional_slice hfMem v))
  exact (congrArg (· = 0) hsub).to_iff.trans sub_eq_zero

end AlgebraicIdentities

/-! ### Gateaux Derivative and Euler–Lagrange Optimality -/

section GateauxAndOptimality

variable {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} [SFinite μZ]
  {κ f : Euc[d] → Euc[K] → ℝ} {κMin κMax : ℝ}

/-- Gateaux derivative $\left.\frac{d}{d\varepsilon}\right|_{\varepsilon=0} J(u + \varepsilon v) =
a_\kappa(u, v) - \ell_f(v)$ (lines 1393–1409). -/
theorem hasDerivAt_sobolevQuadraticEnergy_line
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u v : StochasticSobolevSpace d K D μZ) :
    HasDerivAt (fun ε : ℝ ↦ sobolevQuadraticEnergy D μZ κ f (u + ε • v))
      (sobolevBilinearForm D μZ κ u v - sobolevForcingFunctional D μZ f v) 0 := by
  have hd := ((hasDerivAt_const (0 : ℝ) (sobolevQuadraticEnergy D μZ κ f u)).fun_add
    ((hasDerivAt_id (0 : ℝ)).mul_const
      (sobolevBilinearForm D μZ κ u v - sobolevForcingFunctional D μZ f v))).fun_add
    ((((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul (1 / 2 : ℝ)).mul_const
      (sobolevBilinearForm D μZ κ v v))
  have hd' : HasDerivAt (fun ε : ℝ ↦
      sobolevQuadraticEnergy D μZ κ f u +
        ε * (sobolevBilinearForm D μZ κ u v - sobolevForcingFunctional D μZ f v) +
        (1 / 2 : ℝ) * ε ^ 2 * sobolevBilinearForm D μZ κ v v)
      (sobolevBilinearForm D μZ κ u v - sobolevForcingFunctional D μZ f v) 0 := by
    convert hd using 1
    · ext x; dsimp only [id]
    · norm_num
  exact hd'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦
    sobolevQuadraticEnergy_add_smul_eq hκMin hκBound hκMeas hfMem u v ε)

/-- Any global minimizer of $J$ on $L^2(\Gamma, H_0^1(D))$ satisfies the stochastic weak form
`\eqref{eqn:weak-form}`. -/
theorem satisfiesStochasticWeakForm_of_isMinOn
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    {uStar : StochasticSobolevSpace d K D μZ}
    (hMin : IsMinOn (sobolevQuadraticEnergy D μZ κ f) Set.univ uStar) :
    SatisfiesStochasticWeakForm D μZ κ f uStar := by
  refine (satisfiesStochasticWeakForm_iff_bilinear_eq_forcing
    hκMin hκBound hκMeas hfMem uStar).mpr fun v ↦ ?_
  have hzero : uStar + (0 : ℝ) • v = uStar :=
    (congrArg (uStar + ·) (zero_smul ℝ v)).trans (add_zero uStar)
  have hloc : IsLocalMin (fun ε : ℝ ↦ sobolevQuadraticEnergy D μZ κ f (uStar + ε • v)) 0 :=
    Filter.Eventually.of_forall fun ε ↦
      (congrArg (sobolevQuadraticEnergy D μZ κ f) hzero).le.trans
        (hMin (Set.mem_univ (uStar + ε • v)))
  exact sub_eq_zero.mp (hloc.hasDerivAt_eq_zero
    (hasDerivAt_sobolevQuadraticEnergy_line hκMin hκBound hκMeas hfMem uStar v))

/-- Exact quadratic energy excess identity $J(v) - J(u^*) = \frac{1}{2} a_\kappa(v - u^*, v - u^*)$
for any solution $u^*$ of the stochastic weak form. -/
theorem sobolevQuadraticEnergy_sub_eq_half_bilinear_of_weakForm
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ))
    {uStar : StochasticSobolevSpace d K D μZ}
    (hWeak : SatisfiesStochasticWeakForm D μZ κ f uStar)
    (v : StochasticSobolevSpace d K D μZ) :
    sobolevQuadraticEnergy D μZ κ f v - sobolevQuadraticEnergy D μZ κ f uStar =
      (1 / 2 : ℝ) * sobolevBilinearForm D μZ κ (v - uStar) (v - uStar) := by
  have hbil := (satisfiesStochasticWeakForm_iff_bilinear_eq_forcing
    hκMin hκBound hκMeas hfMem uStar).mp hWeak (v - uStar)
  have heq1 : uStar + (1 : ℝ) • (v - uStar) = v :=
    (congrArg (uStar + ·) (one_smul ℝ (v - uStar))).trans (add_sub_cancel uStar v)
  have hexp := (congrArg (sobolevQuadraticEnergy D μZ κ f) heq1.symm).trans
    (sobolevQuadraticEnergy_add_smul_eq hκMin hκBound hκMeas hfMem uStar (v - uStar) 1)
  have h0 : sobolevBilinearForm D μZ κ uStar (v - uStar) -
      sobolevForcingFunctional D μZ f (v - uStar) = 0 := sub_eq_zero.mpr hbil
  have hexp' := hexp.trans (congrArg (· + _) (congrArg (_ + ·)
    ((congrArg (1 * ·) h0).trans (mul_zero 1))))
  have halg :
      (sobolevQuadraticEnergy D μZ κ f uStar + 0 +
          (1 / 2 : ℝ) * 1 ^ 2 * sobolevBilinearForm D μZ κ (v - uStar) (v - uStar)) -
        sobolevQuadraticEnergy D μZ κ f uStar =
      (1 / 2 : ℝ) * sobolevBilinearForm D μZ κ (v - uStar) (v - uStar) := by ring
  exact (congrArg (· - sobolevQuadraticEnergy D μZ κ f uStar) hexp').trans halg

end GateauxAndOptimality

/-! ### Coercivity and Theorem 1 (Existence and Uniqueness via Lax–Milgram) -/

private lemma norm_eq_zero_of_half_mul_sq_nonpos {α n : ℝ} (hα : 0 < α) (hn : 0 ≤ n)
    (h : (1 / 2 : ℝ) * (α * n * n) ≤ 0) : n = 0 := by
  by_contra hne
  have hpos : 0 < n := lt_of_le_of_ne hn (Ne.symm hne)
  linarith [show 0 < (1 / 2 : ℝ) * (α * n * n) by positivity]

section CoercivityAndExistence

variable {d K : ℕ} {D : Opens Euc[d]} {μZ : Measure Euc[K]} {κ f : Euc[d] → Euc[K] → ℝ}
  {κMin κMax : ℝ}

private lemma exists_poincare_const_w1p0 [NeZero d]
    (hD : Bornology.IsBounded (D : Set Euc[d])) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ w : TauCeti.W1p0 volume D 2,
      ‖TauCeti.W1p.value w.1‖ ≤ C_P * ‖TauCeti.W1p.gradient w.1‖ := by
  rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne d) with ⟨n, rfl⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc[n + 1])).mp hD
  refine ⟨2 * max R 1, by positivity, fun w ↦ ?_⟩
  exact TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
    (hR.trans (Metric.ball_subset_ball (le_max_left R 1))) w.2

private lemma integrable_norm_gradient_sq_outer (u : StochasticSobolevSpace d K D μZ) :
    Integrable (fun z ↦ ‖stochasticSobolevGradSlice u z‖ ^ 2) μZ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖stochasticSobolevGradSlice u z‖ ^ 2) μZ := by
    have hcont : Continuous (fun w : TauCeti.W1p0 volume D 2 ↦ ‖w1p0GradientL D w‖ ^ 2) := by
      fun_prop
    exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).congr
      (Filter.Eventually.of_forall fun z ↦ congrArg (‖·‖ ^ 2) (w1p0GradientL_apply D (u z)))
  refine (integrable_norm_sq_outer u).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_gradient_le _) 2))

private lemma integrable_norm_value_sq_outer (u : StochasticSobolevSpace d K D μZ) :
    Integrable (fun z ↦ ‖stochasticSobolevValueSlice u z‖ ^ 2) μZ := by
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖stochasticSobolevValueSlice u z‖ ^ 2) μZ := by
    have hcont : Continuous (fun w : TauCeti.W1p0 volume D 2 ↦ ‖w1p0ValueL D w‖ ^ 2) := by
      fun_prop
    exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).congr
      (Filter.Eventually.of_forall fun z ↦ congrArg (‖·‖ ^ 2) (w1p0ValueL_apply D (u z)))
  refine (integrable_norm_sq_outer u).mono' hmeas (Filter.Eventually.of_forall fun z ↦ ?_)
  exact (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (sq_nonneg _)).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (TauCeti.W1p.norm_value_le _) 2))

variable [SFinite μZ]

private lemma kappaMin_mul_grad_sq_le_bilinear
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (u : StochasticSobolevSpace d K D μZ) :
    κMin * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ≤ sobolevBilinearForm D μZ κ u u := by
  dsimp only [sobolevBilinearForm]
  refine (integral_const_mul κMin _).symm.trans_le
    (integral_mono_ae ((integrable_norm_gradient_sq_outer u).const_mul κMin)
      (integrable_sobolevBilinearForm_slice hκMin hκBound hκMeas u u) ?_)
  filter_upwards [ae_kappa_slices hκBound hκMeas] with z ⟨hκMZ, hκBZ⟩
  dsimp only [stochasticSobolevGradSlice]
  refine (congrArg (κMin * ·)
    (TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (u z).1).symm).trans_le
    ((integral_const_mul κMin _).symm.trans_le
      (integral_mono_ae ((integrable_norm_gradient_sq _).const_mul κMin)
        (integrable_inner_kappa_grad_slice hκMZ hκBZ hκMin (u z) (u z)) ?_))
  filter_upwards [hκBZ] with x ⟨hlo, _⟩
  exact (mul_le_mul_of_nonneg_right hlo (sq_nonneg _)).trans_eq
    (congrArg (κ x z * ·) (real_inner_self_eq_norm_sq _).symm)

/-- Quadratic coercivity lower bound $J(u) \ge C_1 \mathbb{E}[\|\nabla u\|_{L^2(D)}^2] -
C_2 \mathbb{E}[\|\nabla u\|_{L^2(D)}^2]^{1/2}$ under Assumptions A1–A2 (lines 1304–1322). -/
theorem sobolevQuadraticEnergy_coercive_lower_bound [NeZero d]
    (hD : Bornology.IsBounded (D : Set Euc[d]))
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      ∀ u : StochasticSobolevSpace d K D μZ,
        C₁ * (∫ z, ‖TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1‖ ^ 2 ∂μZ) -
          C₂ * (∫ z, ‖TauCeti.W1p.gradient (u z : TauCeti.W1p0 volume D 2).1‖ ^ 2 ∂μZ) ^
            (1 / 2 : ℝ) ≤
          sobolevQuadraticEnergy D μZ κ f u := by
  refine Exists.elim (exists_poincare_const_w1p0 (D := D) hD) fun C_P hCP ↦ ?_
  have hCP_pos := hCP.1
  have hPoincare := hCP.2
  let Mf : ℝ := (∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ)) ^ (1 / 2 : ℝ)
  refine ⟨(1 / 2 : ℝ) * κMin, C_P * Mf, by positivity,
    mul_nonneg hCP_pos.le (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _), fun u ↦ ?_⟩
  change (1 / 2 : ℝ) * κMin * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) -
    C_P * Mf * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) ≤
    sobolevQuadraticEnergy D μZ κ f u
  have hbil :
      (1 / 2 : ℝ) * κMin * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ≤
        (1 / 2 : ℝ) * sobolevBilinearForm D μZ κ u u :=
    (mul_assoc (1 / 2 : ℝ) κMin _).trans_le
      (mul_le_mul_of_nonneg_left (kappaMin_mul_grad_sq_le_bilinear hκMin hκBound hκMeas u)
        (by norm_num))
  have hval_le :
      ∫ z, ‖stochasticSobolevValueSlice u z‖ ^ 2 ∂μZ ≤
        C_P ^ 2 * ∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ := by
    refine (integral_mono_ae (integrable_norm_value_sq_outer u)
      ((integrable_norm_gradient_sq_outer u).const_mul (C_P ^ 2))
      (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq (integral_const_mul (C_P ^ 2) _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (hPoincare (u z)) 2).trans_eq (mul_pow _ _ _)
  have hae := ae_forcing_slices hfMem
  have hF := forcing_rpow_half_integrable_sq_and_meas hfMem
  have hvNormMeas : AEStronglyMeasurable (fun z ↦ ‖stochasticSobolevValueSlice u z‖) μZ := by
    have hcont : Continuous (fun w : TauCeti.W1p0 volume D 2 ↦ ‖w1p0ValueL D w‖) := by fun_prop
    exact (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).congr
      (Filter.Eventually.of_forall fun z ↦ congrArg (‖·‖) (w1p0ValueL_apply D (u z)))
  have hfor_bound :
      sobolevForcingFunctional D μZ f u ≤
        C_P * Mf * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) := by
    have h1 : ∫ z, ((∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ∂μZ =
        ∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ) :=
      (integral_congr_ae (Filter.Eventually.of_forall fun z ↦
        sq_rpow_half_eq (integral_nonneg fun _ ↦ sq_nonneg _))).trans hae.2.2
    have h2 : (∫ z, ‖stochasticSobolevValueSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) ≤
        C_P * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hval_le (by norm_num)).trans_eq
        ((Real.mul_rpow (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)).trans
          (congrArg (· * _) (rpow_half_sq_eq hCP_pos.le)))
    calc
      sobolevForcingFunctional D μZ f u ≤ |sobolevForcingFunctional D μZ f u| := le_abs_self _
      _ ≤ ∫ z, (∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ) *
            ‖stochasticSobolevValueSlice u z‖ ∂μZ := by
          dsimp only [sobolevForcingFunctional]
          refine ((Real.norm_eq_abs _).symm.trans_le
            (norm_integral_le_integral_norm _)).trans (integral_mono_ae
              (integrable_sobolevForcingFunctional_slice hfMem u).norm
              (integrable_mul_of_sq hF.2 hvNormMeas hF.1 (integrable_norm_value_sq_outer u)) ?_)
          filter_upwards [hae.1] with z ⟨hfMZ, hfSqZ⟩
          exact (Real.norm_eq_abs _).trans_le (abs_integral_forcing_le hfMZ hfSqZ _)
      _ ≤ (∫ z, ((∫ x in D, (f x z) ^ 2) ^ (1 / 2 : ℝ)) ^ 2 ∂μZ) ^ (1 / 2 : ℝ) *
            (∫ z, ‖stochasticSobolevValueSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) :=
          (le_abs_self _).trans
            (abs_integral_mul_le_rpow_half hF.2 hvNormMeas hF.1
              (integrable_norm_value_sq_outer u))
      _ ≤ Mf * (C_P * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ)) :=
          (congrArg (fun t ↦ t ^ (1 / 2 : ℝ) * _) h1).trans_le
            (mul_le_mul_of_nonneg_left h2
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _))
      _ = C_P * Mf * (∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) ^ (1 / 2 : ℝ) :=
          (mul_left_comm Mf C_P _).trans (mul_assoc C_P Mf _).symm
  exact (sub_le_sub hbil hfor_bound).trans_eq
    (sobolevQuadraticEnergy_eq_half_bilinear_sub_forcing hκMin hκBound hκMeas hfMem u).symm

/-- **Theorem 1**: Under Assumptions A1 and A2, the
quadratic stochastic variational problem `\eqref{eqn:Ritz-form-precise-space}` admits a unique
minimizer $u^* \in L^2(\Gamma, H_0^1(D))$, and $u^*$ satisfies the stochastic weak form
`\eqref{eqn:weak-form}`. -/
theorem exists_unique_minimizer_stochasticQuadraticVariational [NeZero d]
    (hD : Bornology.IsBounded (D : Set Euc[d]))
    (hκMin : 0 < κMin)
    (hκBound : ∀ᵐ p ∂((volume.restrict (D : Set Euc[d])).prod μZ),
      κMin ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ κMax)
    (hκMeas : AEStronglyMeasurable (Function.uncurry κ)
      ((volume.restrict (D : Set Euc[d])).prod μZ))
    (hfMem : MemLp (Function.uncurry f) 2 ((volume.restrict (D : Set Euc[d])).prod μZ)) :
    ∃! uStar : StochasticSobolevSpace d K D μZ,
      IsMinOn (sobolevQuadraticEnergy D μZ κ f) Set.univ uStar ∧
        SatisfiesStochasticWeakForm D μZ κ f uStar := by
  let B : StochasticSobolevSpace d K D μZ →L[ℝ] StochasticSobolevSpace d K D μZ →L[ℝ] ℝ :=
    LinearMap.mkContinuous₂
      { toFun := fun u ↦
          { toFun := fun v ↦ sobolevBilinearForm D μZ κ u v
            map_add' := sobolevBilinearForm_add_right hκMin hκBound hκMeas u
            map_smul' := fun c v ↦
              (sobolevBilinearForm_smul_right c u v).trans (smul_eq_mul _ _).symm }
        map_add' := fun u₁ u₂ ↦ by
          ext v; exact sobolevBilinearForm_add_left hκMin hκBound hκMeas u₁ u₂ v
        map_smul' := fun c u ↦ by
          ext v; exact (sobolevBilinearForm_smul_left c u v).trans (smul_eq_mul _ _).symm }
      (max κMax 0)
      fun u v ↦ (Real.norm_eq_abs _).trans_le (abs_sobolevBilinearForm_le hκMin hκBound hκMeas u v)
  have hB_apply : ∀ u v : StochasticSobolevSpace d K D μZ,
      B u v = sobolevBilinearForm D μZ κ u v := fun _ _ ↦ rfl
  let ℓ : StochasticSobolevSpace d K D μZ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ sobolevForcingFunctional D μZ f v
        map_add' := sobolevForcingFunctional_add hfMem
        map_smul' := fun c v ↦
          (sobolevForcingFunctional_smul c v).trans (smul_eq_mul _ _).symm }
      ((∫ p, (f p.1 p.2) ^ 2 ∂((volume.restrict (D : Set Euc[d])).prod μZ)) ^ (1 / 2 : ℝ))
      fun v ↦ (Real.norm_eq_abs _).trans_le (abs_sobolevForcingFunctional_le hfMem v)
  have hℓ_apply : ∀ v : StochasticSobolevSpace d K D μZ,
      ℓ v = sobolevForcingFunctional D μZ f v := fun _ ↦ rfl
  refine Exists.elim (exists_poincare_const_w1p0 (D := D) hD) fun C_P hCP ↦ ?_
  have hCP_pos := hCP.1
  have hPoincare := hCP.2
  let α : ℝ := κMin / (C_P ^ 2 + 1)
  have hCoercive_bound : ∀ u, α * ‖u‖ * ‖u‖ ≤ B u u := fun u ↦ by
    have hnorm_sq : ‖u‖ ^ 2 ≤ (C_P ^ 2 + 1) * ∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ := by
      refine (Lp.integral_norm_sq_eq_norm_sq u).symm.trans_le
        ((integral_mono_ae (integrable_norm_sq_outer u)
          ((integrable_norm_gradient_sq_outer u).const_mul (C_P ^ 2 + 1))
          (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq (integral_const_mul _ _))
      have hw : ‖u z‖ ^ 2 =
          ‖stochasticSobolevValueSlice u z‖ ^ 2 + ‖stochasticSobolevGradSlice u z‖ ^ 2 :=
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u z).1
      have hp : ‖stochasticSobolevValueSlice u z‖ ^ 2 ≤
          (C_P * ‖stochasticSobolevGradSlice u z‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hPoincare (u z)) 2
      exact (hw.le.trans
        (add_le_add (hp.trans_eq (mul_pow _ _ _)) (le_of_eq (one_mul _).symm))).trans_eq
          (add_mul (C_P ^ 2) 1 _).symm
    have h1 : α * ‖u‖ * ‖u‖ ≤ κMin * ∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ := by
      have hα_eq : α * ‖u‖ * ‖u‖ = (κMin / (C_P ^ 2 + 1)) * ‖u‖ ^ 2 := by
        dsimp only [α]; exact (mul_assoc _ _ _).trans (congrArg (_ * ·) (sq ‖u‖).symm)
      have hmul := mul_le_mul_of_nonneg_left hnorm_sq
        (div_nonneg hκMin.le (by positivity : (0 : ℝ) ≤ C_P ^ 2 + 1))
      have hcancel : (κMin / (C_P ^ 2 + 1)) *
          ((C_P ^ 2 + 1) * ∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ) =
          κMin * ∫ z, ‖stochasticSobolevGradSlice u z‖ ^ 2 ∂μZ :=
        (mul_assoc _ _ _).symm.trans (congrArg (· * _) (div_mul_cancel₀ κMin (by positivity)))
      exact hα_eq.trans_le (hmul.trans_eq hcancel)
    exact (h1.trans (kappaMin_mul_grad_sq_le_bilinear hκMin hκBound hκMeas u)).trans_eq
      (hB_apply u u).symm
  have hCoercive : IsCoercive B := ⟨α, by positivity, hCoercive_bound⟩
  have huStar_ex : ∃ uStar : StochasticSobolevSpace d K D μZ,
      SatisfiesStochasticWeakForm D μZ κ f uStar := by
    let yf := (InnerProductSpace.toDual ℝ (StochasticSobolevSpace d K D μZ)).symm ℓ
    let u₀ := hCoercive.continuousLinearEquivOfBilin.symm yf
    refine ⟨u₀, (satisfiesStochasticWeakForm_iff_bilinear_eq_forcing
      hκMin hκBound hκMeas hfMem u₀).mpr fun v ↦ ?_⟩
    have hlm := hCoercive.continuousLinearEquivOfBilin_apply u₀ v
    have hry : ⟪yf, v⟫_ℝ = ℓ v := InnerProductSpace.toDual_symm_apply
    have heq : hCoercive.continuousLinearEquivOfBilin u₀ = yf :=
      ContinuousLinearEquiv.apply_symm_apply _ _
    exact (hB_apply u₀ v).symm.trans
      (hlm.symm.trans ((congrArg (⟪·, v⟫_ℝ) heq).trans
        (hry.trans (hℓ_apply v))))
  refine huStar_ex.elim fun uStar huStar_weak ↦ ?_
  have huStar_min : IsMinOn (sobolevQuadraticEnergy D μZ κ f) Set.univ uStar := by
    intro v _
    have hexcess := sobolevQuadraticEnergy_sub_eq_half_bilinear_of_weakForm
      hκMin hκBound hκMeas hfMem huStar_weak v
    have hc := (hCoercive_bound (v - uStar)).trans_eq
      (hB_apply (v - uStar) (v - uStar))
    have hnonneg : 0 ≤ (1 / 2 : ℝ) * sobolevBilinearForm D μZ κ (v - uStar) (v - uStar) :=
      mul_nonneg (by norm_num) ((by positivity : 0 ≤ α * ‖v - uStar‖ * ‖v - uStar‖).trans hc)
    exact sub_nonneg.mp (hnonneg.trans_eq hexcess.symm)
  refine ⟨uStar, ⟨huStar_min, huStar_weak⟩, fun v hv ↦ ?_⟩
  have hle : sobolevQuadraticEnergy D μZ κ f v ≤ sobolevQuadraticEnergy D μZ κ f uStar :=
    hv.1 (Set.mem_univ uStar)
  have hexcess := sobolevQuadraticEnergy_sub_eq_half_bilinear_of_weakForm
    hκMin hκBound hκMeas hfMem huStar_weak v
  have hc := (hCoercive_bound (v - uStar)).trans_eq
    (hB_apply (v - uStar) (v - uStar))
  have hnorm_zero : ‖v - uStar‖ = 0 :=
    norm_eq_zero_of_half_mul_sq_nonpos (by positivity : 0 < α) (norm_nonneg _)
      ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans
        ((hexcess.symm.trans_le (sub_nonpos.mpr hle))))
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_zero)

end CoercivityAndExistence

/-! ### Non-Vacuity Instantiation on $(0, 1) \times (0, 1)$ -/

section NonVacuityWitness

/-- Concrete non-vacuity instantiation of Theorem 1 on
$D = (0, 1) \subset \mathbb{R}$, $\Gamma = (0, 1)$ with uniform probability measure,
spatially-constant random diffusivity $\kappa(x, z) = 2 + z_0 \in [1, 3]$, and forcing $f = 1$. -/
theorem exists_unique_minimizer_stochasticQuadraticVariational_unitInterval_witness :
    let D : Opens Euc[1] :=
      ⟨{x : Euc[1] | x 0 ∈ Set.Ioo (0 : ℝ) 1},
        isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)⟩
    let μZ : Measure Euc[1] := uniformDomainMeasure {z : Euc[1] | z 0 ∈ Set.Ioo (0 : ℝ) 1}
    let κ : Euc[1] → Euc[1] → ℝ := fun _ z ↦ 2 + z 0
    let f : Euc[1] → Euc[1] → ℝ := fun _ _ ↦ 1
    ∃! uStar : StochasticSobolevSpace 1 1 D μZ,
      IsMinOn (sobolevQuadraticEnergy D μZ κ f) Set.univ uStar ∧
        SatisfiesStochasticWeakForm D μZ κ f uStar := by
  intro D μZ κ f
  let I : Set Euc[1] := {z : Euc[1] | z 0 ∈ Set.Ioo (0 : ℝ) 1}
  have hI_meas : MeasurableSet I := D.isOpen.measurableSet
  have hI_sub : I ⊆ Metric.ball (0 : Euc[1]) 2 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq_eq_abs, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  have hI_fin : volume I ≠ ⊤ := ((measure_mono hI_sub).trans_lt (measure_ball_lt_top)).ne
  have hI_pos : 0 < volume I :=
    D.isOpen.measure_pos volume ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)),
      by dsimp [D]; norm_num⟩
  have hProb : IsProbabilityMeasure μZ := isProbabilityMeasure_uniformDomainMeasure hI_pos hI_fin
  have hD_bdd : Bornology.IsBounded (D : Set Euc[1]) :=
    (Metric.isBounded_iff_subset_ball (0 : Euc[1])).mpr ⟨2, hI_sub⟩
  have hκ_cont : Continuous (Function.uncurry κ) :=
    continuous_const.add ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_snd)
  have hκ_bound :
      ∀ᵐ p ∂((volume.restrict (D : Set Euc[1])).prod μZ), (1 : ℝ) ≤ κ p.1 p.2 ∧ κ p.1 p.2 ≤ 3 := by
    have haeZ : ∀ᵐ z ∂μZ, z ∈ I := by
      rw [ae_iff]; dsimp only [μZ]; rw [uniformDomainMeasure_def, smul_apply]
      change (volume I)⁻¹ • (volume.restrict I) Iᶜ = 0
      rw [Measure.restrict_apply hI_meas.compl, Set.compl_inter_self, measure_empty, smul_zero]
    have haeP : ∀ᵐ p : Euc[1] × Euc[1] ∂((volume.restrict (D : Set Euc[1])).prod μZ), p.2 ∈ I :=
      Measure.quasiMeasurePreserving_snd.ae haeZ
    filter_upwards [haeP] with p hp
    dsimp [κ]; constructor <;> linarith [hp.1, hp.2]
  have hFinD : IsFiniteMeasure (volume.restrict (D : Set Euc[1])) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hI_fin.lt_top⟩
  exact exists_unique_minimizer_stochasticQuadraticVariational (κMin := 1) (κMax := 3)
    hD_bdd zero_lt_one hκ_bound hκ_cont.aestronglyMeasurable (memLp_const (1 : ℝ))

end NonVacuityWitness

end Papers.arxiv_2206_00867
