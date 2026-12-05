module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import Papers.arxiv_2205_11294.BilinearForms

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multi-Continuum Nonlinear Richards Variational Formulation

This module formalizes the evolutionary and steady-state weak formulations of the coupled
$N$-continuum nonlinear Richards equations in fractured heterogeneous porous media
(`arXiv:2205.11294v1`, Section 2) under standard Lean axioms:
$$
\frac{\partial p_i}{\partial t} - \mathrm{div}(\varkappa_i(x, p_i)\nabla p_i)
  + \sum_{l=1}^N Q_{il}(x, p_i, p_l)(p_i - p_l) = f_i(t, x) \quad \text{in } (0, T] \times \Omega,
$$
with homogeneous Dirichlet boundary conditions on $(0, T] \times \partial\Omega$ and initial data
$\mathbf{p}(0, \cdot) = \mathbf{p}_0 \in \mathbf{V} = [H^1_0(\Omega)]^N$.

## Main declarations

- `Papers.arxiv_2205_11294.multiContinuumForcing`,
  `Papers.arxiv_2205_11294.inner_multiContinuumValueL_eq_sum`: bundled continuous linear forcing
  functional $\mathbf{v} \mapsto (\mathbf{f}, \mathbf{v})_{[L^2(\Omega)]^N}$.
- `Papers.arxiv_2205_11294.IsWeakRichardsSolution`,
  `Papers.arxiv_2205_11294.IsSteadyWeakRichardsSolution`,
  `Papers.arxiv_2205_11294.isSteadyWeakRichardsSolution_iff_coupledRichardsForm`,
  `Papers.arxiv_2205_11294.IsSteadyWeakRichardsSolution.isWeakRichardsSolution_const`:
  evolutionary and steady weak formulations and constant-in-time embedding.
- `Papers.arxiv_2205_11294.existsUnique_linearizedSteadyRichards`,
  `Papers.arxiv_2205_11294.existsUnique_isSteadyWeakRichardsSolution_of_stateIndependent`:
  Lax--Milgram existence and uniqueness of frozen-state and state-independent steady weak solutions.
- `Papers.arxiv_2205_11294.benchmarkConductivity`,
  `Papers.arxiv_2205_11294.benchmarkExchange`,
  `Papers.arxiv_2205_11294.heteroConductivity`,
  `Papers.arxiv_2205_11294.heteroExchange`,
  `Papers.arxiv_2205_11294.existsUnique_steady_hetero_openBox`,
  `Papers.arxiv_2205_11294.exists_nonzero_weakRichardsSolution_hetero_openBox`: concrete
  two-continuum heterogeneous witnesses on the planar unit square $(0, 1)^2$.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`),
  Section 2: `\eqref{eq:original1}`, `\eqref{eq:original}`, `\eqref{ini}`,
  `\eqref{r1e}` (lines 350--388, 501--518).
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

/-! ### Variational formulations of time-dependent and steady multi-continuum Richards systems -/

section VariationalFormulation

variable {d N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
variable {κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ} {κ_min κ_max : ℝ}
variable {Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ} {β_min β_max : ℝ}

/-- Bundled continuous linear forcing functional
$\mathbf{v} \mapsto (\mathbf{f}, \mathbf{v})_{[L^2(\Omega)]^N}$ on `MultiContinuumSpace N Ω`. -/
def multiContinuumForcing (f : MultiContinuumL2 N Ω) : StrongDual ℝ (MultiContinuumSpace N Ω) :=
  (innerSL ℝ f).comp (multiContinuumValueL N Ω)

/-- Evaluation of `multiContinuumForcing` as the $[L^2(\Omega)]^N$ inner product. -/
@[simp, grind =]
theorem multiContinuumForcing_apply (f : MultiContinuumL2 N Ω) (v : MultiContinuumSpace N Ω) :
    multiContinuumForcing f v = ⟪f, multiContinuumValueL N Ω v⟫_ℝ := by rfl

/-- Coordinatewise $L^2(\Omega)$ sum expansion of the $[L^2(\Omega)]^N$ forcing pairing. -/
theorem inner_multiContinuumValueL_eq_sum
    (f : MultiContinuumL2 N Ω) (v : MultiContinuumSpace N Ω) :
    ⟪f, multiContinuumValueL N Ω v⟫_ℝ = ∑ i : Fin N, ⟪f i, TauCeti.W1p0.valueL (v i)⟫_ℝ := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [multiContinuumValueL_apply_eq_valueL, real_inner_comm]

/-- Coordinatewise $L^2(\Omega)$ sum expansion of `multiContinuumForcing`. -/
theorem multiContinuumForcing_apply_eq_sum
    (f : MultiContinuumL2 N Ω) (v : MultiContinuumSpace N Ω) :
    multiContinuumForcing f v = ∑ i : Fin N, ⟪f i, TauCeti.W1p0.valueL (v i)⟫_ℝ := by
  rw [multiContinuumForcing_apply, inner_multiContinuumValueL_eq_sum]

/-- Weak solution predicate for the initial-boundary value problem of the coupled $N$-continuum
nonlinear Richards equations on $(0, T] \times \Omega$. -/
def IsWeakRichardsSolution
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) (T : ℝ)
    (p₀ : MultiContinuumSpace N Ω) (f : ℝ → MultiContinuumL2 N Ω)
    (p : ℝ → MultiContinuumSpace N Ω) (dt_p : ℝ → MultiContinuumL2 N Ω) : Prop :=
  0 < T ∧ p 0 = p₀ ∧
    ContinuousWithinAt (fun t ↦ multiContinuumValueL N Ω (p t)) (Ici 0) 0 ∧
    (∀ (i : Fin N) (w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)),
      IntegrableOn
          (fun t ↦ ⟪TauCeti.W1p.value ((p t i : RichardsSpace Ω) :
            TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2), w⟫_ℝ)
          (Ioo 0 T) volume ∧
        IntegrableOn (fun t ↦ ⟪dt_p t i, w⟫_ℝ) (Ioo 0 T) volume) ∧
    (∀ (i : Fin N) (w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
        (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
      ∫ t in Ioo 0 T,
          ⟪TauCeti.W1p.value ((p t i : RichardsSpace Ω) :
            TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2), w⟫_ℝ * deriv φ t =
        -⟪TauCeti.W1p.value ((p₀ i : RichardsSpace Ω) :
            TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2), w⟫_ℝ * φ 0 -
          ∫ t in Ioo 0 T, ⟪dt_p t i, w⟫_ℝ * φ t) ∧
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ (i : Fin N) (v_i : RichardsSpace Ω),
      IntegrableOn
          (fun x ↦ κ i x (TauCeti.W1p.value (p t i).1 x) *
            ⟪TauCeti.W1p.gradient (p t i).1 x, TauCeti.W1p.gradient v_i.1 x⟫_ℝ)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
        (∀ l : Fin N, IntegrableOn
          (fun x ↦ Q i l x (TauCeti.W1p.value (p t i).1 x) (TauCeti.W1p.value (p t l).1 x) *
            (TauCeti.W1p.value (p t i).1 x - TauCeti.W1p.value (p t l).1 x) *
            TauCeti.W1p.value v_i.1 x)
          (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
        ⟪dt_p t i, TauCeti.W1p0.valueL v_i⟫_ℝ +
          richardsDiffusionIntegral κ Ω i (p t i) (p t i) v_i +
          richardsExchangeIntegral Q Ω i (p t) (p t) v_i = ⟪f t i, TauCeti.W1p0.valueL v_i⟫_ℝ

/-- Definitional characterization of `IsWeakRichardsSolution`. -/
@[simp, grind =]
theorem isWeakRichardsSolution_iff {T : ℝ}
    {p₀ : MultiContinuumSpace N Ω} {f : ℝ → MultiContinuumL2 N Ω}
    {p : ℝ → MultiContinuumSpace N Ω} {dt_p : ℝ → MultiContinuumL2 N Ω} :
    IsWeakRichardsSolution κ Q Ω T p₀ f p dt_p ↔
      0 < T ∧ p 0 = p₀ ∧
        ContinuousWithinAt (fun t ↦ multiContinuumValueL N Ω (p t)) (Ici 0) 0 ∧
        (∀ (i : Fin N) (w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω)),
          IntegrableOn
              (fun t ↦ ⟪TauCeti.W1p.value ((p t i : RichardsSpace Ω) :
                TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2), w⟫_ℝ)
              (Ioo 0 T) volume ∧
            IntegrableOn (fun t ↦ ⟪dt_p t i, w⟫_ℝ) (Ioo 0 T) volume) ∧
        (∀ (i : Fin N) (w : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Ω))
            (φ : ℝ → ℝ), ContDiff ℝ 1 φ → φ T = 0 →
          ∫ t in Ioo 0 T,
              ⟪TauCeti.W1p.value ((p t i : RichardsSpace Ω) :
                TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2), w⟫_ℝ * deriv φ t =
            -⟪TauCeti.W1p.value ((p₀ i : RichardsSpace Ω) :
                TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2), w⟫_ℝ * φ 0 -
              ∫ t in Ioo 0 T, ⟪dt_p t i, w⟫_ℝ * φ t) ∧
        ∀ᵐ t ∂volume.restrict (Ioc 0 T), ∀ (i : Fin N) (v_i : RichardsSpace Ω),
          IntegrableOn
              (fun x ↦ κ i x (TauCeti.W1p.value (p t i).1 x) *
                ⟪TauCeti.W1p.gradient (p t i).1 x, TauCeti.W1p.gradient v_i.1 x⟫_ℝ)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
            (∀ l : Fin N, IntegrableOn
              (fun x ↦ Q i l x (TauCeti.W1p.value (p t i).1 x) (TauCeti.W1p.value (p t l).1 x) *
                (TauCeti.W1p.value (p t i).1 x - TauCeti.W1p.value (p t l).1 x) *
                TauCeti.W1p.value v_i.1 x)
              (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
            ⟪dt_p t i, TauCeti.W1p0.valueL v_i⟫_ℝ +
              richardsDiffusionIntegral κ Ω i (p t i) (p t i) v_i +
              richardsExchangeIntegral Q Ω i (p t) (p t) v_i =
                ⟪f t i, TauCeti.W1p0.valueL v_i⟫_ℝ := by rfl

/-- Coupled variational test identity a.e. on $(0, T]$ deduced from `IsWeakRichardsSolution`. -/
theorem IsWeakRichardsSolution.ae_coupled_variational_eq
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max) {T : ℝ}
    {p₀ : MultiContinuumSpace N Ω} {f : ℝ → MultiContinuumL2 N Ω}
    {p : ℝ → MultiContinuumSpace N Ω} {dt_p : ℝ → MultiContinuumL2 N Ω}
    (hsol : IsWeakRichardsSolution κ Q Ω T p₀ f p dt_p) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      ∀ v : MultiContinuumSpace N Ω,
        ⟪dt_p t, multiContinuumValueL N Ω v⟫_ℝ + coupledRichardsForm hκ hQ Ω (p t) (p t) v =
          ⟪f t, multiContinuumValueL N Ω v⟫_ℝ := by
  filter_upwards [(isWeakRichardsSolution_iff.mp hsol).2.2.2.2.2] with t ht v
  rw [inner_multiContinuumValueL_eq_sum (dt_p t) v, inner_multiContinuumValueL_eq_sum (f t) v,
    coupledRichardsForm_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by linarith [(ht i (v i)).2.2]

/-- Steady-state weak solution predicate for the coupled $N$-continuum nonlinear Richards system. -/
def IsSteadyWeakRichardsSolution
    (κ : Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (Q : Fin N → Fin N → EuclideanSpace ℝ (Fin d) → ℝ → ℝ → ℝ)
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (f : MultiContinuumL2 N Ω) (p : MultiContinuumSpace N Ω) : Prop :=
  ∀ (i : Fin N) (v_i : RichardsSpace Ω),
    IntegrableOn
        (fun x ↦ κ i x (TauCeti.W1p.value (p i).1 x) *
          ⟪TauCeti.W1p.gradient (p i).1 x, TauCeti.W1p.gradient v_i.1 x⟫_ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
      (∀ l : Fin N, IntegrableOn
        (fun x ↦ Q i l x (TauCeti.W1p.value (p i).1 x) (TauCeti.W1p.value (p l).1 x) *
          (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
          TauCeti.W1p.value v_i.1 x)
        (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
      richardsDiffusionIntegral κ Ω i (p i) (p i) v_i +
        richardsExchangeIntegral Q Ω i p p v_i = ⟪f i, TauCeti.W1p0.valueL v_i⟫_ℝ

/-- Definitional characterization of `IsSteadyWeakRichardsSolution`. -/
@[simp, grind =]
theorem isSteadyWeakRichardsSolution_iff
    {f : MultiContinuumL2 N Ω} {p : MultiContinuumSpace N Ω} :
    IsSteadyWeakRichardsSolution κ Q Ω f p ↔
      ∀ (i : Fin N) (v_i : RichardsSpace Ω),
        IntegrableOn
            (fun x ↦ κ i x (TauCeti.W1p.value (p i).1 x) *
              ⟪TauCeti.W1p.gradient (p i).1 x, TauCeti.W1p.gradient v_i.1 x⟫_ℝ)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume ∧
          (∀ l : Fin N, IntegrableOn
            (fun x ↦ Q i l x (TauCeti.W1p.value (p i).1 x) (TauCeti.W1p.value (p l).1 x) *
              (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
              TauCeti.W1p.value v_i.1 x)
            (Ω : Set (EuclideanSpace ℝ (Fin d))) volume) ∧
          richardsDiffusionIntegral κ Ω i (p i) (p i) v_i +
            richardsExchangeIntegral Q Ω i p p v_i = ⟪f i, TauCeti.W1p0.valueL v_i⟫_ℝ := by rfl

private lemma integrableOn_richardsExchangeIntegrand
    (hQ : IsExchangeFamily Q β_min β_max) (i l : Fin N)
    (p : MultiContinuumSpace N Ω) (v_i : RichardsSpace Ω) :
    IntegrableOn
      (fun x ↦ Q i l x (TauCeti.W1p.value (p i).1 x) (TauCeti.W1p.value (p l).1 x) *
        (TauCeti.W1p.value (p i).1 x - TauCeti.W1p.value (p l).1 x) *
        TauCeti.W1p.value v_i.1 x)
      (Ω : Set (EuclideanSpace ℝ (Fin d))) volume := by
  refine (integrable_richardsExchangeIntegrand hQ Ω i l p
    (TauCeti.W1p.value (p i).1 - TauCeti.W1p.value (p l).1) (TauCeti.W1p.value v_i.1)).congr ?_
  filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (p i).1)
    (TauCeti.W1p.value (p l).1)] with x hx
  rw [hx, Pi.sub_apply]

/-- Equivalence between componentwise testing (`∀ i v_i`) in `IsSteadyWeakRichardsSolution` and
coupled product-space testing (`∀ v : MultiContinuumSpace N Ω`) via `coupledRichardsForm`. -/
theorem isSteadyWeakRichardsSolution_iff_coupledRichardsForm
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (f : MultiContinuumL2 N Ω) (p : MultiContinuumSpace N Ω) :
    IsSteadyWeakRichardsSolution κ Q Ω f p ↔
      ∀ v : MultiContinuumSpace N Ω,
        coupledRichardsForm hκ hQ Ω p p v = ⟪f, multiContinuumValueL N Ω v⟫_ℝ := by
  rw [isSteadyWeakRichardsSolution_iff]
  constructor
  · intro hp v
    rw [inner_multiContinuumValueL_eq_sum f v, coupledRichardsForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hp i (v i)).2.2
  · intro hp i v_i
    refine ⟨integrable_richardsDiffusionIntegrand hκ Ω i (p i) (p i) v_i,
      fun l ↦ integrableOn_richardsExchangeIntegrand hQ i l p v_i, ?_⟩
    let g : Fin N → RichardsSpace Ω := Pi.single i v_i
    obtain ⟨v, hv_def⟩ : ∃ v : MultiContinuumSpace N Ω,
        ∀ j, v j = g j := ⟨WithLp.toLp 2 g, fun _ ↦ rfl⟩
    have hv : ∑ j : Fin N, (richardsDiffusionIntegral κ Ω j (p j) (p j) (v j) +
          richardsExchangeIntegral Q Ω j p p (v j)) =
        ∑ j : Fin N, ⟪f j, TauCeti.W1p0.valueL (v j)⟫_ℝ :=
      (coupledRichardsForm_apply hκ hQ Ω p p v).symm.trans
        ((hp v).trans (inner_multiContinuumValueL_eq_sum f v))
    have hvi : v i = v_i :=
      (hv_def i).trans (Pi.single_eq_same (M := fun _ : Fin N ↦ RichardsSpace Ω) i v_i)
    have hvj : ∀ j ≠ i, v j = 0 := fun j hj ↦
      (hv_def j).trans (Pi.single_eq_of_ne (M := fun _ : Fin N ↦ RichardsSpace Ω) hj v_i)
    have hlhs : ∑ j : Fin N, (richardsDiffusionIntegral κ Ω j (p j) (p j) (v j) +
          richardsExchangeIntegral Q Ω j p p (v j)) =
        richardsDiffusionIntegral κ Ω i (p i) (p i) (v i) +
          richardsExchangeIntegral Q Ω i p p (v i) :=
      Finset.sum_eq_single i
        (fun j _ hji ↦ by
          rw [hvj j hji, richardsDiffusionIntegral_zero_right,
            richardsExchangeIntegral_zero_right, add_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hrhs : ∑ j : Fin N, ⟪f j, TauCeti.W1p0.valueL (v j)⟫_ℝ =
        ⟪f i, TauCeti.W1p0.valueL (v i)⟫_ℝ :=
      Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [hvj j hji, map_zero, inner_zero_right])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hsingle := hlhs.symm.trans (hv.trans hrhs)
    rwa [hvi] at hsingle

/-- Any steady weak solution `p₀` defines a constant-in-time weak solution of the evolutionary
Richards system on $(0, T]$ with zero temporal derivative and constant forcing `f₀`. -/
theorem IsSteadyWeakRichardsSolution.isWeakRichardsSolution_const {T : ℝ} (hT : 0 < T)
    {f₀ : MultiContinuumL2 N Ω} {p₀ : MultiContinuumSpace N Ω}
    (hp₀ : IsSteadyWeakRichardsSolution κ Q Ω f₀ p₀) :
    IsWeakRichardsSolution κ Q Ω T p₀ (fun _ ↦ f₀) (fun _ ↦ p₀) (fun _ ↦ 0) := by
  rw [isWeakRichardsSolution_iff]
  have hp₀' := isSteadyWeakRichardsSolution_iff.mp hp₀
  refine ⟨hT, rfl, continuousWithinAt_const, fun _ _ ↦ ?_, fun _ _ φ hφ hφT ↦ ?_,
    Filter.Eventually.of_forall fun _ i v_i ↦ ?_⟩
  · have hfin : volume (Ioo 0 T) < ⊤ := by simp [Real.volume_Ioo]
    exact ⟨integrableOn_const hfin.ne, integrableOn_const hfin.ne⟩
  · have hftc : ∫ t in Ioo 0 T, deriv φ t = -φ 0 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_deriv_eq_sub
          (fun _ _ ↦ (hφ.differentiable one_ne_zero).differentiableAt)
          ((hφ.continuous_deriv le_rfl).intervalIntegrable 0 T), hφT, zero_sub]
    simp [integral_const_mul, hftc]
  · obtain ⟨hdiff, hexch, heq⟩ := hp₀' i v_i
    exact ⟨hdiff, hexch, by simpa using heq⟩

/-- Lax--Milgram existence and uniqueness for the frozen-state linearized steady multi-continuum
Richards system under `IsSymmetricExchange Q` on any bounded open domain ($d > 0$). -/
theorem existsUnique_linearizedSteadyRichards
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q) (hd : 0 < d)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : MultiContinuumSpace N Ω) (f : MultiContinuumL2 N Ω) :
    ∃! p : MultiContinuumSpace N Ω, ∀ v : MultiContinuumSpace N Ω,
      coupledRichardsForm hκ hQ Ω u p v = ⟪f, multiContinuumValueL N Ω v⟫_ℝ :=
  (isCoercive_coupledRichardsForm hκ hQ hQ_symm hd hΩ u).existsUnique_forall_eq
    (multiContinuumForcing f)

/-- Existence and uniqueness of a steady weak solution for spatially heterogeneous
state-independent coefficients under `IsSymmetricExchange Q` on bounded open domains ($d > 0$). -/
theorem existsUnique_isSteadyWeakRichardsSolution_of_stateIndependent
    (hκ : IsConductivityFamily κ κ_min κ_max) (hQ : IsExchangeFamily Q β_min β_max)
    (hQ_symm : IsSymmetricExchange Q)
    (hκ_indep : ∀ i x s₁ s₂, κ i x s₁ = κ i x s₂)
    (hQ_indep : ∀ i l x s₁ s₂ t₁ t₂, Q i l x s₁ s₂ = Q i l x t₁ t₂)
    (hd : 0 < d) (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (f : MultiContinuumL2 N Ω) :
    ∃! p : MultiContinuumSpace N Ω, IsSteadyWeakRichardsSolution κ Q Ω f p := by
  have hform_eq : ∀ u p v : MultiContinuumSpace N Ω,
      coupledRichardsForm hκ hQ Ω u p v = coupledRichardsForm hκ hQ Ω 0 p v := fun u p v ↦ by
    rw [coupledRichardsForm_apply, coupledRichardsForm_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    · simp only [richardsDiffusionIntegral_def]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        congrArg (· * _) (hκ_indep i x _ _))
    · simp only [richardsExchangeIntegral_def]
      exact Finset.sum_congr rfl fun l _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        congrArg (fun c ↦ c * _ * _) (hQ_indep i l x _ _ _ _))
  have hiff : ∀ p : MultiContinuumSpace N Ω, IsSteadyWeakRichardsSolution κ Q Ω f p ↔
      ∀ v : MultiContinuumSpace N Ω,
        coupledRichardsForm hκ hQ Ω 0 p v = ⟪f, multiContinuumValueL N Ω v⟫_ℝ := fun p ↦
    (isSteadyWeakRichardsSolution_iff_coupledRichardsForm hκ hQ f p).trans
      (forall_congr' fun v ↦ by rw [hform_eq p p v])
  obtain ⟨p, hp, huniq⟩ := existsUnique_linearizedSteadyRichards hκ hQ hQ_symm hd hΩ 0 f
  exact ⟨p, (hiff p).mpr hp, fun q hq ↦ huniq q ((hiff q).mp hq)⟩

end VariationalFormulation

/-! ### Concrete two-continuum witnesses on the planar unit square `(0, 1)²` -/

section ConcreteWitness

/-- Nonlinear, spatially heterogeneous dual-continuum conductivity family on $\mathbb{R}^2$:
$\varkappa_i(x, s) = (i + 2) + \frac{1}{2}\cos(x_0)(1 + s^2)^{-1}$. -/
def benchmarkConductivity (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) : ℝ :=
  (i.val + 2 : ℝ) + (2⁻¹ * Real.cos (x 0)) * (1 + s ^ 2)⁻¹

/-- Definitional unfolding of `benchmarkConductivity`. -/
theorem benchmarkConductivity_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    benchmarkConductivity i x s = (i.val + 2 : ℝ) + (2⁻¹ * Real.cos (x 0)) * (1 + s ^ 2)⁻¹ := by
  rfl

/-- Nonlinear, spatially heterogeneous symmetric exchange family on $\mathbb{R}^2$:
$Q_{il}(x, s_1, s_2) = 2 + \frac{1}{2}\cos(x_1)(1 + (s_1 - s_2)^2)^{-1}$. -/
def benchmarkExchange (_i _l : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ) : ℝ :=
  2 + (2⁻¹ * Real.cos (x 1)) * (1 + (s₁ - s₂) ^ 2)⁻¹

/-- Definitional unfolding of `benchmarkExchange`. -/
theorem benchmarkExchange_def (i l : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ) :
    benchmarkExchange i l x s₁ s₂ = 2 + (2⁻¹ * Real.cos (x 1)) * (1 + (s₁ - s₂) ^ 2)⁻¹ := by
  rfl

/-- `benchmarkConductivity` satisfies `IsConductivityFamily` with bounds $3/2$ and $7/2$. -/
theorem isConductivityFamily_benchmarkConductivity :
    IsConductivityFamily benchmarkConductivity (3 / 2) (7 / 2) := by
  rw [isConductivityFamily_iff]
  refine ⟨by norm_num, fun _ ↦ ?_, fun i x s ↦ ?_⟩
  · have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (EuclideanSpace.proj (0 : Fin 2)).continuous.comp continuous_fst
    have hinv : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (1 + p.2 ^ 2)⁻¹) :=
      (continuous_const.add (continuous_snd.pow 2)).inv₀ fun p ↦
        (by positivity : 0 < 1 + p.2 ^ 2).ne'
    exact (continuous_const.add
      ((continuous_const.mul (Real.continuous_cos.comp hproj)).mul hinv)).measurable
  · have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg i.val
    have hi1 : (i.val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hinv_nonneg : 0 ≤ (1 + s ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hinv_le : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
    have hterm : |2⁻¹ * Real.cos (x 0) * (1 + s ^ 2)⁻¹| ≤ 2⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), abs_of_nonneg hinv_nonneg]
      nlinarith [Real.abs_cos_le_one (x 0)]
    have habs := abs_le.mp hterm
    dsimp only [benchmarkConductivity]; constructor <;> linarith

/-- `benchmarkConductivity` satisfies `HasBoundedSpatialConductivityGrad` with bound $7/2$. -/
theorem hasBoundedSpatialConductivityGrad_benchmarkConductivity :
    HasBoundedSpatialConductivityGrad benchmarkConductivity (7 / 2) := by
  rw [hasBoundedSpatialConductivityGrad_iff]
  intro i x s
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hmul : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2⁻¹ * (1 + s ^ 2)⁻¹) * Real.cos (L y))
      ((2⁻¹ * (1 + s ^ 2)⁻¹) • ((-Real.sin (L x)) • L)) x :=
    ((Real.hasDerivAt_cos (L x)).comp_hasFDerivAt x L.hasFDerivAt).const_mul (2⁻¹ * (1 + s ^ 2)⁻¹)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ benchmarkConductivity i y s) =
      fun y ↦ (i.val + 2 : ℝ) + (2⁻¹ * (1 + s ^ 2)⁻¹) * Real.cos (L y) := by
    ext y; change (i.val + 2 : ℝ) + (2⁻¹ * Real.cos (y 0)) * (1 + s ^ 2)⁻¹ =
      (i.val + 2 : ℝ) + (2⁻¹ * (1 + s ^ 2)⁻¹) * Real.cos (y 0); ring
  have hhas : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ benchmarkConductivity i y s)
      ((2⁻¹ * (1 + s ^ 2)⁻¹) • ((-Real.sin (L x)) • L)) x := by
    rw [hfun]; exact hmul.const_add (i.val + 2 : ℝ)
  refine ⟨hhas.differentiableAt, ?_⟩
  rw [hhas.fderiv, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound L zero_le_one fun y ↦ by
    simpa [L, one_mul] using PiLp.norm_apply_le y (0 : Fin 2)
  have hinv_le : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
  have hc1 : |2⁻¹ * (1 + s ^ 2)⁻¹| ≤ 2⁻¹ := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have hc2 : |-Real.sin (L x)| ≤ 1 := by rw [abs_neg]; exact Real.abs_sin_le_one (L x)
  have hc2L : |-Real.sin (L x)| * ‖L‖ ≤ 1 := by
    nlinarith [hc2, hL, norm_nonneg L, abs_nonneg (-Real.sin (L x))]
  nlinarith [abs_nonneg (2⁻¹ * (1 + s ^ 2)⁻¹), mul_nonneg (abs_nonneg (-Real.sin (L x)))
    (norm_nonneg L)]

/-- `benchmarkExchange` satisfies `IsExchangeFamily` with bounds $3/2$ and $5/2$. -/
theorem isExchangeFamily_benchmarkExchange :
    IsExchangeFamily benchmarkExchange (3 / 2) (5 / 2) := by
  rw [isExchangeFamily_iff]
  refine ⟨by norm_num, fun _ _ ↦ ?_, fun _ _ x s₁ s₂ ↦ ?_⟩
  · have hproj : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ p.1 1) :=
      (EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_fst
    have hdiff : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ p.2.1 - p.2.2) :=
      (continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)
    have hinv : Continuous
        (fun p : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦ (1 + (p.2.1 - p.2.2) ^ 2)⁻¹) :=
      (continuous_const.add (hdiff.pow 2)).inv₀ fun p ↦
        (by positivity : 0 < 1 + (p.2.1 - p.2.2) ^ 2).ne'
    exact (continuous_const.add
      ((continuous_const.mul (Real.continuous_cos.comp hproj)).mul hinv)).measurable
  · have hinv_nonneg : 0 ≤ (1 + (s₁ - s₂) ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
    have hinv_le : (1 + (s₁ - s₂) ^ 2)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg (s₁ - s₂)])
    have hterm : |2⁻¹ * Real.cos (x 1) * (1 + (s₁ - s₂) ^ 2)⁻¹| ≤ 2⁻¹ := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), abs_of_nonneg hinv_nonneg]
      nlinarith [Real.abs_cos_le_one (x 1)]
    have habs := abs_le.mp hterm
    dsimp only [benchmarkExchange]; constructor <;> linarith

/-- `benchmarkExchange` satisfies `IsSymmetricExchange`. -/
theorem isSymmetricExchange_benchmarkExchange : IsSymmetricExchange benchmarkExchange := by
  rw [isSymmetricExchange_iff]
  intro _ _ _ _ _; dsimp only [benchmarkExchange]; ring

/-- Spatially heterogeneous dual-continuum conductivity family on $\mathbb{R}^2$. -/
def heteroConductivity (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (_s : ℝ) : ℝ :=
  benchmarkConductivity i x 0

/-- Definitional unfolding of `heteroConductivity`. -/
theorem heteroConductivity_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s : ℝ) :
    heteroConductivity i x s = benchmarkConductivity i x 0 := by rfl

/-- Spatially heterogeneous symmetric dual-continuum exchange family on $\mathbb{R}^2$. -/
def heteroExchange (i l : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (_s₁ _s₂ : ℝ) : ℝ :=
  benchmarkExchange i l x 0 0

/-- Definitional unfolding of `heteroExchange`. -/
theorem heteroExchange_def (i l : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) (s₁ s₂ : ℝ) :
    heteroExchange i l x s₁ s₂ = benchmarkExchange i l x 0 0 := by rfl

/-- `heteroConductivity` satisfies `IsConductivityFamily` with bounds $3/2$ and $7/2$. -/
theorem isConductivityFamily_heteroConductivity :
    IsConductivityFamily heteroConductivity (3 / 2) (7 / 2) := by
  rw [isConductivityFamily_iff]
  have hb := isConductivityFamily_benchmarkConductivity
  exact ⟨hb.pos, fun i ↦ (hb.measurable_uncurry i).comp
    (measurable_fst.prodMk (measurable_const (a := (0 : ℝ)))),
    fun i x _ ↦ hb.bounds i x 0⟩

/-- `heteroExchange` satisfies `IsExchangeFamily` with bounds $3/2$ and $5/2$. -/
theorem isExchangeFamily_heteroExchange : IsExchangeFamily heteroExchange (3 / 2) (5 / 2) := by
  rw [isExchangeFamily_iff]
  have hb := isExchangeFamily_benchmarkExchange
  exact ⟨hb.pos, fun i l ↦ (hb.measurable_uncurry i l).comp (measurable_fst.prodMk
    ((measurable_const (a := (0 : ℝ))).prodMk (measurable_const (a := (0 : ℝ))))),
    fun i l x _ _ ↦ hb.bounds i l x 0 0⟩

/-- `heteroExchange` satisfies `IsSymmetricExchange`. -/
theorem isSymmetricExchange_heteroExchange : IsSymmetricExchange heteroExchange :=
  isSymmetricExchange_iff.mpr fun i l x _ _ ↦
    (isSymmetricExchange_iff.mp isSymmetricExchange_benchmarkExchange) i l x 0 0

/-- Non-trivial existence and uniqueness witness on the planar unit square
`FiniteElement.openBox (0 : Fin 2 → ℝ) 1`: for every source
$\mathbf{f} \in [L^2((0, 1)^2)]^2$ there exists a unique steady weak solution
$\mathbf{p} \in [H^1_0((0, 1)^2)]^2$, and for non-zero source data this unique weak solution is
strictly non-zero. -/
theorem existsUnique_steady_hetero_openBox :
    (∀ f : MultiContinuumL2 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1),
      ∃! p : MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1),
        IsSteadyWeakRichardsSolution heteroConductivity heteroExchange
          (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) f p) ∧
    ∃ f : MultiContinuumL2 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1),
      ∃! p : MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1),
        IsSteadyWeakRichardsSolution heteroConductivity heteroExchange
          (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) f p ∧ p ≠ 0 := by
  let Ω₀ : Opens (EuclideanSpace ℝ (Fin 2)) := FiniteElement.openBox (0 : Fin 2 → ℝ) 1
  have hexists : ∀ f : MultiContinuumL2 2 Ω₀,
      ∃! p : MultiContinuumSpace 2 Ω₀,
        IsSteadyWeakRichardsSolution heteroConductivity heteroExchange Ω₀ f p :=
    existsUnique_isSteadyWeakRichardsSolution_of_stateIndependent
      isConductivityFamily_heteroConductivity isExchangeFamily_heteroExchange
      isSymmetricExchange_heteroExchange (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ _ _ ↦ rfl)
      Nat.zero_lt_two (FiniteElement.isBounded_openBox (0 : Fin 2 → ℝ) 1)
  refine ⟨hexists, ?_⟩
  obtain ⟨w, hw⟩ := TauCeti.W1p0.exists_value_ne_zero
    (mu := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) (Omega := Ω₀) (p := 2)
    (FiniteElement.nonempty_openBox fun _ ↦ zero_lt_one)
  let f₀ : MultiContinuumL2 2 Ω₀ :=
    WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then TauCeti.W1p0.valueL w else 0
  obtain ⟨p, hp, huniq⟩ := hexists f₀
  have hp_ne : p ≠ 0 := by
    intro hp0; subst hp0; have htest := ((isSteadyWeakRichardsSolution_iff.mp hp) 0 w).2.2
    have hpz0 : ((0 : MultiContinuumSpace 2 Ω₀) 0) = 0 := rfl
    rw [hpz0, richardsDiffusionIntegral_zero_left, richardsExchangeIntegral_zero_left,
      add_zero] at htest
    have hsq : ‖TauCeti.W1p0.valueL w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]; exact htest.symm
    exact hw (by simpa using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  exact ⟨f₀, p, ⟨hp, hp_ne⟩, fun q hq ↦ huniq q hq.1⟩

/-- Unconditional non-vacuity witness for `IsWeakRichardsSolution` on the planar unit square
`FiniteElement.openBox (0 : Fin 2 → ℝ) 1`: for every horizon $T > 0$, there exist a source
$\mathbf{f}_0$ and a strictly non-zero initial state $\mathbf{p}_0 \ne 0$ yielding a stationary
weak evolutionary solution on $(0, T] \times (0, 1)^2$. -/
theorem exists_nonzero_weakRichardsSolution_hetero_openBox {T : ℝ} (hT : 0 < T) :
    ∃ (f₀ : MultiContinuumL2 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1))
      (p₀ : MultiContinuumSpace 2 (FiniteElement.openBox (0 : Fin 2 → ℝ) 1)),
      p₀ ≠ 0 ∧
        IsWeakRichardsSolution heteroConductivity heteroExchange
          (FiniteElement.openBox (0 : Fin 2 → ℝ) 1) T p₀ (fun _ ↦ f₀) (fun _ ↦ p₀) (fun _ ↦ 0) := by
  obtain ⟨f₀, p₀, ⟨hp₀, hp₀_ne⟩, _⟩ := existsUnique_steady_hetero_openBox.2
  exact ⟨f₀, p₀, hp₀_ne, hp₀.isWeakRichardsSolution_const hT⟩

end ConcreteWitness

end Papers.arxiv_2205_11294
