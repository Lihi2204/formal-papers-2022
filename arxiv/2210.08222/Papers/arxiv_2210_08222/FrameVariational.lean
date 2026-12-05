/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vaclav Zatloukal and Simon Vedl, "The role of shape operator in gauge theories",
arXiv:2210.08222, https://arxiv.org/abs/2210.08222, DOI: 10.1142/S0219887824502712.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Papers.arxiv_2210_08222.Dynamics
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Pointwise Variational Identities and Calculus-of-Variations Lemmas

This module formalizes the pointwise variational identities of Section 3.2 (Eqs. (19)–(23)) of
Zatloukal and Vedl (`arXiv:2210.08222`), together with the fundamental lemma of the calculus of
variations for Hermitian matrix fields and compact-support divergence vanishing.

* **First variation of $F_{\mu\nu}$ and $\mathcal{L}_{YM}$**:
  Exact `HasDerivAt` along any 1-parameter curve $A(\varepsilon)$, under unconstrained linear
  variations $A + \varepsilon\,\delta A$, and under constraint-preserving exponential frame
  variations $V(\varepsilon) = e^{i \varepsilon B} V$.
* **Pointwise Euler-Lagrange divergence identities (Eqs. (19)–(20), (22))**:
  $$\delta \mathcal{L}_{YM}
    = -\mathrm{Tr}(F^{\mu\nu} D_\mu \delta A_\nu)
    = \partial_\mu \bigl(-\mathrm{Tr}(F^{\mu\nu} \delta A_\nu)\bigr)
      + \mathrm{Tr}\bigl((D_\mu F^{\mu\nu})\,\delta A_\nu\bigr),$$
  and for $\delta A_\nu = V^\dagger (\partial_\nu B) V$:
  $$\mathrm{Tr}\bigl((D^\mu F_{\mu\nu})\,V^\dagger (\partial^\nu B) V\bigr)
    = \partial^\nu \mathrm{Tr}\bigl(V (D^\mu F_{\mu\nu}) V^\dagger B\bigr)
      - \mathrm{Tr}\bigl(\partial^\nu(V (D^\mu F_{\mu\nu}) V^\dagger)\, B\bigr).$$
  Hence every solution of $D^\mu F_{\mu\nu} = 0$ solves $\partial^\nu(V(D^\mu F_{\mu\nu})
  V^\dagger) = 0$ (Eq. (22)).
* **Abelian ($n = 1$) modified Maxwell equation (Eq. (23))**:
  $\partial^\nu(V (D^\mu F_{\mu\nu}) V^\dagger) = \tfrac{1}{2} (\partial^\mu F_{\mu\nu})\,
  \partial^\nu R$, so Eq. (22) holds if and only if $(\partial^\mu F_{\mu\nu})\,\partial^\nu R =
  0$.
* **Calculus-of-variations primitives**:
  Fundamental lemma `eq_zero_of_integral_trace_mul_eq_zero` for continuous Hermitian matrix
  fields and `integral_partialDeriv_eq_zero_of_hasCompactSupport`.

## Main declarations

* `Papers.arxiv_2210_08222.Dynamics.hasDerivAt_fieldStrength_of_curve`,
  `Papers.arxiv_2210_08222.Dynamics.hasDerivAt_ymLagrangian_of_curve`,
  `Papers.arxiv_2210_08222.Dynamics.hasDerivAt_ymLagrangian_linear`,
  `Papers.arxiv_2210_08222.Dynamics.hasDerivAt_ymLagrangian_frameVariation`:
  pointwise first variations of $F_{\mu\nu}$ and $\mathcal{L}_{YM}$.
* `Papers.arxiv_2210_08222.Dynamics.ym_euler_lagrange_identity`,
  `Papers.arxiv_2210_08222.Dynamics.frame_ym_variation_identity`,
  `Papers.arxiv_2210_08222.Dynamics.frameYMEOM_eq_zero_of_yangMills`: Eqs. (19)–(22).
* `Papers.arxiv_2210_08222.Dynamics.abelian_frameYMEOM_eq`,
  `Papers.arxiv_2210_08222.Dynamics.abelian_frameYMEOM_eq_zero_iff`: Eq. (23)
  ($(\partial^\mu F_{\mu\nu})\,\partial^\nu R = 0$).
* `Papers.arxiv_2210_08222.Dynamics.eq_zero_of_integral_trace_mul_eq_zero`,
  `Papers.arxiv_2210_08222.Dynamics.integral_partialDeriv_eq_zero_of_hasCompactSupport`:
  variational integration-by-parts and localization lemmas.

## Source correspondence

* `ShapeOp.tex` (Section 3.2, Eqs. `\label{YMeq}`, (21)–(22)).

## Formalization Notes

None.
-/

public section

open Matrix Complex MeasureTheory
open scoped Matrix ContDiff Matrix.Norms.Elementwise

namespace Papers.arxiv_2210_08222.Dynamics

open Papers.arxiv_2210_08222.YangMills

variable {d n N : ℕ}

/-! ### Shared continuity and compact-support helpers -/

section ContinuityHelpers

/-- Continuity of pointwise matrix multiplication `x ↦ A x * B x`. -/
theorem continuous_matrix_mul {X : Type*} [TopologicalSpace X]
    {l m p : Type*} [Fintype m]
    {A : X → Matrix l m ℂ} {B : X → Matrix m p ℂ}
    (hA : Continuous A) (hB : Continuous B) :
    Continuous (fun x ↦ A x * B x) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact continuous_finsetSum _ fun r _ ↦
    ((continuous_apply r).comp ((continuous_apply i).comp hA)).mul
      ((continuous_apply j).comp ((continuous_apply r).comp hB))

/-- Continuity of pointwise matrix trace `x ↦ (A x).trace`. -/
theorem continuous_matrix_trace {X : Type*} [TopologicalSpace X]
    {m : Type*} [Fintype m] {A : X → Matrix m m ℂ} (hA : Continuous A) :
    Continuous (fun x ↦ (A x).trace) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp ((continuous_apply i).comp hA)

/-- If `B` has compact support, then `x ↦ (A x * B x).trace` has compact support. -/
theorem hasCompactSupport_trace_mul_right {X : Type*} [TopologicalSpace X]
    {m : Type*} [Fintype m] {A B : X → Matrix m m ℂ} (hB : HasCompactSupport B) :
    HasCompactSupport (fun x ↦ (A x * B x).trace) :=
  hB.mono fun x hx ↦ by
    simp only [Function.mem_support] at hx ⊢
    intro h0
    exact hx (by simp [h0])

end ContinuityHelpers

/-! ### Exact pointwise `HasDerivAt` of field strength and Yang-Mills Lagrangian -/

section LagrangianVariation

/-- Exact derivative of the field strength `F_{μν}[A(ε)]` along a 1-parameter family of
potentials `A(ε)` with `A(0) = A` and `d/dε |_{ε = 0} A_α(ε) = δA_α`:
`δ F_{μν} = D_μ (δA_ν) - D_ν (δA_μ)`. -/
theorem hasDerivAt_fieldStrength_of_curve
    {Acurve : ℝ → Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {A δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA0 : ∀ α, Acurve 0 α = A α)
    (hA_deriv : ∀ α, HasDerivAt (fun ε : ℝ ↦ Acurve ε α x) (δA α x) 0)
    (hpd_deriv : ∀ α β, HasDerivAt (fun ε : ℝ ↦ partialDeriv α (Acurve ε β) x)
      (partialDeriv α (δA β) x) 0) (μ ν : Fin d) :
    HasDerivAt (fun ε : ℝ ↦ fieldStrength (Acurve ε) μ ν x)
      (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x) 0 := by
  have hcomm : HasDerivAt (fun ε : ℝ ↦ matComm (Acurve ε μ x) (Acurve ε ν x))
      (matComm (δA μ x) (A ν x) + matComm (A μ x) (δA ν x)) 0 := by
    have h1 := hasDerivAt_matrix_mul (hA_deriv μ) (hA_deriv ν)
    have h2 := hasDerivAt_matrix_mul (hA_deriv ν) (hA_deriv μ)
    have hsub := hasDerivAt_matrix_sub h1 h2
    have h0μ : Acurve 0 μ x = A μ x := congrFun (hA0 μ) x
    have h0ν : Acurve 0 ν x = A ν x := congrFun (hA0 ν) x
    rw [h0μ, h0ν] at hsub
    have heq : (δA μ x * A ν x + A μ x * δA ν x) - (δA ν x * A μ x + A ν x * δA μ x) =
        matComm (δA μ x) (A ν x) + matComm (A μ x) (δA ν x) := by
      simp only [matComm_def]
      abel
    rw [heq] at hsub
    have hfn : (fun ε : ℝ ↦ matComm (Acurve ε μ x) (Acurve ε ν x)) =
        fun ε ↦ Acurve ε μ x * Acurve ε ν x - Acurve ε ν x * Acurve ε μ x := by
      funext ε
      exact matComm_def (Acurve ε μ x) (Acurve ε ν x)
    rw [hfn]
    exact hsub
  have hfull := hasDerivAt_matrix_add
    (hasDerivAt_matrix_sub (hpd_deriv μ ν) (hpd_deriv ν μ))
    (hasDerivAt_matrix_const_smul (I : ℂ) hcomm)
  have hrhs : partialDeriv μ (δA ν) x - partialDeriv ν (δA μ) x +
      (I : ℂ) • (matComm (δA μ x) (A ν x) + matComm (A μ x) (δA ν x)) =
      adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x := by
    simp only [adjCovDeriv_def, matComm_antisymm (δA μ x) (A ν x), smul_add, smul_neg]
    abel
  rw [hrhs] at hfull
  have hfn : (fun ε : ℝ ↦ fieldStrength (Acurve ε) μ ν x) =
      fun ε ↦ partialDeriv μ (Acurve ε ν) x - partialDeriv ν (Acurve ε μ) x +
        (I : ℂ) • matComm (Acurve ε μ x) (Acurve ε ν x) := by
    funext ε
    exact fieldStrength_def (Acurve ε) μ ν x
  rw [hfn]
  exact hfull

/-- Exact derivative of the Yang-Mills Lagrangian density along any 1-parameter curve `A(ε)`
with `A(0) = A` and first variation `δA`:
`d/dε |_{ε = 0} ℒ_{YM}[A(ε)](x) = -∑_μ ∑_ν η_μ η_ν Tr(F_{μν} D_μ δA_ν)`. -/
theorem hasDerivAt_ymLagrangian_of_curve (η : Fin d → ℝ)
    {Acurve : ℝ → Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {A δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA0 : ∀ α, Acurve 0 α = A α)
    (hA_deriv : ∀ α, HasDerivAt (fun ε : ℝ ↦ Acurve ε α x) (δA α x) 0)
    (hpd_deriv : ∀ α β, HasDerivAt (fun ε : ℝ ↦ partialDeriv α (Acurve ε β) x)
      (partialDeriv α (δA β) x) 0) :
    HasDerivAt (fun ε : ℝ ↦ ymLagrangian η (Acurve ε) x)
      (-(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace)) 0 := by
  have hterm : ∀ μ ν : Fin d,
      HasDerivAt (fun ε : ℝ ↦ (fieldStrength (Acurve ε) μ ν x *
          fieldStrength (Acurve ε) μ ν x).trace)
        ((2 : ℂ) * (fieldStrength A μ ν x *
          (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace) 0 := by
    intro μ ν
    have hF := hasDerivAt_fieldStrength_of_curve hA0 hA_deriv hpd_deriv μ ν
    have hsq := hasDerivAt_trace (hasDerivAt_matrix_mul hF hF)
    have hF0 : fieldStrength (Acurve 0) μ ν x = fieldStrength A μ ν x := by
      simp only [fieldStrength_def, hA0]
    rw [hF0, Matrix.trace_add, Matrix.trace_mul_comm _ (fieldStrength A μ ν x)] at hsq
    have h2 :
        (fieldStrength A μ ν x * (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace +
        (fieldStrength A μ ν x * (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace =
        (2 : ℂ) * (fieldStrength A μ ν x *
          (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace := by ring
    rwa [h2] at hsq
  have hsum : HasDerivAt (fun ε : ℝ ↦ ymLagrangian η (Acurve ε) x)
      ((-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        ((2 : ℂ) * (fieldStrength A μ ν x *
          (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace)) 0 := by
    have hfn : (fun ε : ℝ ↦ ymLagrangian η (Acurve ε) x) =
        fun ε ↦ (-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
          (fieldStrength (Acurve ε) μ ν x * fieldStrength (Acurve ε) μ ν x).trace := by
      funext ε
      exact ymLagrangian_def η (Acurve ε) x
    rw [hfn]
    exact (HasDerivAt.fun_sum fun μ _ ↦ HasDerivAt.fun_sum fun ν _ ↦
      (hterm μ ν).const_mul ((η μ * η ν : ℝ) : ℂ)).const_mul (-(1 / 4) : ℂ)
  have hsimp : (-(1 / 4) : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
      ((2 : ℂ) * (fieldStrength A μ ν x *
        (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace) =
      -(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace) := by
    have hsplit : ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength A μ ν x *
          (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace =
        (2 : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
          (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace := by
      have h1 : ∀ μ ν : Fin d,
          ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν x *
            (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace =
          ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace -
          ((η μ * η ν : ℝ) : ℂ) * (fieldStrength A μ ν x * adjCovDeriv A ν (δA μ) x).trace := by
        intro μ ν
        rw [mul_sub, Matrix.trace_sub, mul_sub]
      simp_rw [h1, Finset.sum_sub_distrib]
      have hswap : ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
            (fieldStrength A μ ν x * adjCovDeriv A ν (δA μ) x).trace =
          -(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
            (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [fieldStrength_antisymm A ν μ x, Matrix.neg_mul, Matrix.trace_neg, mul_comm (η ν) (η μ)]
        ring
      rw [hswap]
      ring
    have hpull : ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        ((2 : ℂ) * (fieldStrength A μ ν x *
          (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace) =
        (2 : ℂ) * ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
          (fieldStrength A μ ν x *
            (adjCovDeriv A μ (δA ν) x - adjCovDeriv A ν (δA μ) x)).trace := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by ring
    rw [hpull, hsplit]
    ring
  rwa [hsimp] at hsum

/-- Exact derivative of `ymLagrangian` under a linear variation `A(ε) = A + ε • δA`:
`d/dε |_{ε = 0} ℒ_{YM}[A + ε δA](x) = -∑_μ ∑_ν η_μ η_ν Tr(F_{μν} D_μ δA_ν)`. -/
theorem hasDerivAt_ymLagrangian_linear (η : Fin d → ℝ)
    {A δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hA : ∀ α, DifferentiableAt ℝ (A α) x) (hδA : ∀ α, DifferentiableAt ℝ (δA α) x) :
    HasDerivAt (fun ε : ℝ ↦ ymLagrangian η (fun α y ↦ A α y + (ε : ℂ) • δA α y) x)
      (-(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace)) 0 := by
  refine hasDerivAt_ymLagrangian_of_curve η ?_ ?_ ?_
  · intro α
    funext y
    simp
  · intro α
    have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) • δA α x) (δA α x) 0 := by
      rw [hasDerivAt_matrix_iff]
      intro i j
      simpa only [Matrix.smul_apply, smul_eq_mul, id_eq, Complex.ofReal_one, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (δA α x i j)
    exact (hasDerivAt_matrix_add (hasDerivAt_const (0 : ℝ) (A α x)) h1).congr_deriv
      (zero_add _)
  · intro α β
    have hpd : ∀ ε : ℝ, partialDeriv α (fun y ↦ A β y + (ε : ℂ) • δA β y) x =
        partialDeriv α (A β) x + (ε : ℂ) • partialDeriv α (δA β) x := fun ε ↦ by
      have hsm : DifferentiableAt ℝ (fun y ↦ (ε : ℂ) • δA β y) x :=
        (hδA β).const_smul (ε : ℂ)
      rw [partialDeriv_add (hA β) hsm α, partialDeriv_const_smul (ε : ℂ) (hδA β) α]
    simp_rw [hpd]
    have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) • partialDeriv α (δA β) x)
        (partialDeriv α (δA β) x) 0 := by
      rw [hasDerivAt_matrix_iff]
      intro i j
      simpa only [Matrix.smul_apply, smul_eq_mul, id_eq, Complex.ofReal_one, one_mul] using
        ((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (partialDeriv α (δA β) x i j)
    exact (hasDerivAt_matrix_add (hasDerivAt_const (0 : ℝ) (partialDeriv α (A β) x)) h1).congr_deriv
      (zero_add _)

/-- Exact derivative of `ymLagrangian` under an exponential frame variation
`V(ε) = exp(i ε B) V` with `C^3` frame `V` and `C^3` Hermitian `B`:
`d/dε |_{ε = 0} ℒ_{YM}[V(ε)](x) = -∑_μ ∑_ν η_μ η_ν Tr(F_{μν} D_μ (V† (∂_ν B) V))`. -/
theorem hasDerivAt_ymLagrangian_frameVariation (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 3 V x) (hB : ContDiffAt ℝ 3 B x)
    (hBherm : ∀ᶠ y in nhds x, (B y)ᴴ = B y) :
    HasDerivAt (fun ε : ℝ ↦ ymLagrangian η (potOfFrame (frameVariation V B ε)) x)
      (-(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength (potOfFrame V) μ ν x *
          adjCovDeriv (potOfFrame V) μ
            (fun y ↦ (V y)ᴴ * partialDeriv ν B y * V y) x).trace)) 0 := by
  have hV2 : ContDiffAt ℝ 2 V x := hV.of_le (by norm_num)
  have hB2 : ContDiffAt ℝ 2 B x := hB.of_le (by norm_num)
  refine hasDerivAt_ymLagrangian_of_curve η ?_ ?_ ?_
  · intro α
    have h0 : frameVariation V B 0 = V := funext fun y ↦ frameVariation_zero V B y
    rw [h0]
  · intro α
    exact potVariation_eq hV2 hB2 hBherm.self_of_nhds α
  · intro α β
    have hA_entries : ∀ i j, ContDiffAt ℝ 2
        (fun q : ℝ × (Fin d → ℝ) ↦ potOfFrame (frameVariation V B q.1) β q.2 i j) (0, x) := by
      have hA_smooth := contDiffAt_uncurry_potOfFrame_frameVariation (k := 2) (ε₀ := 0) hV hB β
      intro i j
      exact (contDiffAt_pi.mp ((contDiffAt_pi.mp hA_smooth) i)) j
    have hV2_ev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 V y := hV2.eventually (by simp)
    have hB2_ev : ∀ᶠ y in nhds x, ContDiffAt ℝ 2 B y := hB2.eventually (by simp)
    have hderiv_ev : ∀ᶠ y in nhds x,
        HasDerivAt (fun ε ↦ potOfFrame (frameVariation V B ε) β y)
          ((V y)ᴴ * partialDeriv β B y * V y) 0 := by
      filter_upwards [hV2_ev, hB2_ev, hBherm] with y hyV hyB hyH
      exact potVariation_eq hyV hyB hyH β
    have hVd : DifferentiableAt ℝ V x := hV2.differentiableAt (by simp)
    have hdB : DifferentiableAt ℝ (partialDeriv β B) x := differentiableAt_partialDeriv hB2 β
    have hδ_diff : DifferentiableAt ℝ (fun y ↦ (V y)ᴴ * partialDeriv β B y * V y) x :=
      differentiableAt_matrix_mul
        (differentiableAt_matrix_mul (differentiableAt_conjTranspose hVd) hdB) hVd
    exact hasDerivAt_partialDeriv_matrix hA_entries hderiv_ev hδ_diff α

end LagrangianVariation

/-! ### Pointwise Euler-Lagrange divergence identities (Eqs. 19–23) -/

section PointwiseEulerLagrange

/-- Pointwise first variation of the Yang-Mills Lagrangian density
`δ ℒ_{YM} = -Tr(F^{μν} D_μ δA_ν) = ∂_μ(-Tr(F^{μν} δA_ν)) + Tr((D_μ F^{μν}) δA_ν)`
(the standard integration-by-parts identity deriving Eq. 19 from Eq. 20). -/
theorem ym_euler_lagrange_identity (η : Fin d → ℝ)
    {A δA : Fin d → (Fin d → ℝ) → Matrix (Fin n) (Fin n) ℂ} {x : Fin d → ℝ}
    (hF : ∀ μ ν, DifferentiableAt ℝ (fieldStrength A μ ν) x)
    (hδA : ∀ ν, DifferentiableAt ℝ (δA ν) x) :
    -(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace) =
      -(∑ μ : Fin d, (η μ : ℂ) * partialDeriv μ (fun y ↦ ∑ ν : Fin d,
          (η ν : ℂ) * (fieldStrength A μ ν y * δA ν y).trace) x) +
      ∑ ν : Fin d, (η ν : ℂ) * (yangMillsDiv η A ν x * δA ν x).trace := by
  have hdiv : ∀ μ : Fin d,
      partialDeriv μ (fun y ↦ ∑ ν : Fin d, (η ν : ℂ) *
        (fieldStrength A μ ν y * δA ν y).trace) x =
      ∑ ν : Fin d, (η ν : ℂ) *
        ((partialDeriv μ (fieldStrength A μ ν) x * δA ν x).trace +
         (fieldStrength A μ ν x * partialDeriv μ (δA ν) x).trace) := by
    intro μ
    have htr : ∀ ν : Fin d,
        DifferentiableAt ℝ (fun y ↦ (fieldStrength A μ ν y * δA ν y).trace) x := fun ν ↦
      differentiableAt_trace (differentiableAt_matrix_mul (hF μ ν) (hδA ν))
    have hdiff : ∀ ν ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y ↦ (η ν : ℂ) * (fieldStrength A μ ν y * δA ν y).trace) x :=
      fun ν _ ↦ (htr ν).const_mul _
    rw [partialDeriv_sum Finset.univ hdiff μ]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    have h1 := partialDeriv_const_smul (η ν : ℂ) (htr ν) μ
    simp only [smul_eq_mul] at h1
    rw [h1, partialDeriv_trace (differentiableAt_matrix_mul (hF μ ν) (hδA ν)) μ,
      partialDeriv_matrix_mul (hF μ ν) (hδA ν) μ, Matrix.trace_add]
  have hcyc : ∀ μ ν : Fin d,
      (fieldStrength A μ ν x * matComm (A μ x) (δA ν x)).trace +
        (matComm (A μ x) (fieldStrength A μ ν x) * δA ν x).trace = 0 := by
    intro μ ν
    simp only [matComm_def, mul_sub, sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
    have h1 : (A μ x * (fieldStrength A μ ν x * δA ν x)).trace =
        (fieldStrength A μ ν x * (δA ν x * A μ x)).trace := by
      rw [Matrix.trace_mul_comm (A μ x), Matrix.mul_assoc]
    rw [h1]
    ring
  have hYM : ∑ ν : Fin d, (η ν : ℂ) * (yangMillsDiv η A ν x * δA ν x).trace =
      ∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
        ((partialDeriv μ (fieldStrength A μ ν) x * δA ν x).trace +
         (I : ℂ) * (matComm (A μ x) (fieldStrength A μ ν x) * δA ν x).trace) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [yangMillsDiv_def, Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, adjCovDeriv_def, add_mul,
      Matrix.trace_add, Complex.ofReal_mul]
    ring
  rw [hYM]
  simp_rw [hdiv, Finset.mul_sum]
  have hL : -(∑ μ : Fin d, ∑ ν : Fin d, ((η μ * η ν : ℝ) : ℂ) *
      (fieldStrength A μ ν x * adjCovDeriv A μ (δA ν) x).trace) =
    ∑ μ : Fin d, ∑ ν : Fin d, -(((η μ * η ν : ℝ) : ℂ) *
      ((fieldStrength A μ ν x * partialDeriv μ (δA ν) x).trace +
       (I : ℂ) * (fieldStrength A μ ν x * matComm (A μ x) (δA ν x)).trace)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [adjCovDeriv_def, mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
  rw [hL, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hc := hcyc μ ν
  simp only [Complex.ofReal_mul]
  linear_combination -(η μ : ℂ) * (η ν : ℂ) * (I : ℂ) * hc

/-- Substituting the frame variation `δA_ν = V† (∂_ν B) V` into the Yang-Mills Euler-Lagrange
pairing `Tr((D^μ F_{μν}) δA^ν)` produces the divergence identity for the frame-varied equation
of motion:
`∑_ν η_ν Tr((D^μ F_{μν}) V† (∂_ν B) V) = ∑_ν η_ν ∂_ν Tr(V (D^μ F_{μν}) V† B)
  - Tr(∂^ν(V (D^μ F_{μν}) V†) B)`. -/
theorem frame_ym_variation_identity (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ}
    {B : (Fin d → ℝ) → Matrix (Fin N) (Fin N) ℂ} {x : Fin d → ℝ}
    (hV : DifferentiableAt ℝ V x) (hB : DifferentiableAt ℝ B x)
    (hYM : ∀ ν, DifferentiableAt ℝ (yangMillsDiv η (potOfFrame V) ν) x) :
    ∑ ν : Fin d, (η ν : ℂ) *
        (yangMillsDiv η (potOfFrame V) ν x * ((V x)ᴴ * partialDeriv ν B x * V x)).trace =
      ∑ ν : Fin d, (η ν : ℂ) * partialDeriv ν (fun y ↦
          (V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ * B y).trace) x -
      (frameYMEOM η V x * B x).trace := by
  simp only [frameYMEOM_def, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  have hM : DifferentiableAt ℝ
      (fun y ↦ V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ) x :=
    differentiableAt_matrix_mul (differentiableAt_matrix_mul hV (hYM ν))
      (differentiableAt_conjTranspose hV)
  rw [partialDeriv_trace (differentiableAt_matrix_mul hM hB) ν,
    partialDeriv_matrix_mul hM hB ν, Matrix.trace_add, mul_add]
  have hcyc : (yangMillsDiv η (potOfFrame V) ν x * ((V x)ᴴ * partialDeriv ν B x * V x)).trace =
      (V x * yangMillsDiv η (potOfFrame V) ν x * (V x)ᴴ * partialDeriv ν B x).trace := by
    have h1 : yangMillsDiv η (potOfFrame V) ν x * ((V x)ᴴ * partialDeriv ν B x * V x) =
        (yangMillsDiv η (potOfFrame V) ν x * (V x)ᴴ * partialDeriv ν B x) * V x := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  ring

/-- Every solution of the Yang-Mills equation `D^μ F_{μν} = 0` near `x` satisfies the
frame-varied equation of motion `∂^ν (V (D^μ F_{μν}) V†) = 0`. -/
theorem frameYMEOM_eq_zero_of_yangMills (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin n) ℂ} {x : Fin d → ℝ}
    (hYM : ∀ᶠ y in nhds x, IsYangMillsAt η (potOfFrame V) y) :
    frameYMEOM η V x = 0 := by
  simp only [frameYMEOM_def]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have h0 : ∀ᶠ y in nhds x, V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ = 0 :=
    hYM.mono fun y hy ↦ by
      rw [(isYangMillsAt_def η (potOfFrame V) y).mp hy ν, Matrix.mul_zero, Matrix.zero_mul]
  rw [partialDeriv_congr_of_eventuallyEq h0 ν, partialDeriv_const, smul_zero]

/-- Double divergence of an antisymmetric `C^2` field strength vanishes:
`∑_ν ∑_μ η_ν η_μ ∂_ν ∂_μ F_{μν} = 0`. -/
theorem sum_double_partialDeriv_fieldStrength_eq_zero (η : Fin d → ℝ)
    {A : Fin d → (Fin d → ℝ) → Matrix (Fin 1) (Fin 1) ℂ} {x : Fin d → ℝ}
    (hF : ∀ μ ν, ContDiffAt ℝ 2 (fieldStrength A μ ν) x) :
    ∑ ν : Fin d, (η ν : ℂ) * partialDeriv ν (maxwellDiv η A ν) x = 0 := by
  have hexpand : ∀ ν : Fin d,
      partialDeriv ν (maxwellDiv η A ν) x =
      ∑ μ : Fin d, (η μ : ℂ) *
        partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0)) x := by
    intro ν
    have hdiff : ∀ μ ∈ (Finset.univ : Finset (Fin d)),
        DifferentiableAt ℝ (fun y ↦ (η μ : ℂ) *
          partialDeriv μ (fun z ↦ fieldStrength A μ ν z 0 0) y) x := fun μ _ ↦ by
      have hc : ContDiffAt ℝ 2 (fun z ↦ fieldStrength A μ ν z 0 0) x :=
        (contDiffAt_matrix_iff.mp (hF μ ν)) 0 0
      exact (differentiableAt_partialDeriv hc μ).const_mul (η μ : ℂ)
    have hmax_fn : maxwellDiv η A ν = fun y ↦ ∑ μ : Fin d, (η μ : ℂ) *
        partialDeriv μ (fun z ↦ fieldStrength A μ ν z 0 0) y := by
      funext y
      exact maxwellDiv_def η A ν y
    rw [hmax_fn, partialDeriv_sum Finset.univ hdiff ν]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hc : ContDiffAt ℝ 2 (fun z ↦ fieldStrength A μ ν z 0 0) x :=
      (contDiffAt_matrix_iff.mp (hF μ ν)) 0 0
    simpa only [smul_eq_mul] using
      partialDeriv_const_smul (η μ : ℂ) (differentiableAt_partialDeriv hc μ) ν
  simp_rw [hexpand, Finset.mul_sum]
  have hanti : ∀ ν μ : Fin d,
      (η ν : ℂ) * ((η μ : ℂ) *
        partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0)) x) =
      -((η μ : ℂ) * ((η ν : ℂ) *
        partialDeriv μ (partialDeriv ν (fun y ↦ fieldStrength A ν μ y 0 0)) x)) := by
    intro ν μ
    have hswap : (fun y ↦ fieldStrength A μ ν y 0 0) =
        (fun y ↦ -(fieldStrength A ν μ y 0 0)) := by
      funext y
      simp [fieldStrength_antisymm A μ ν y]
    have hneg : partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0)) x =
        -partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A ν μ y 0 0)) x := by
      have h1 : partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0) =
          fun y ↦ -partialDeriv μ (fun z ↦ fieldStrength A ν μ z 0 0) y := by
        funext y
        rw [hswap, partialDeriv_neg]
      rw [h1, partialDeriv_neg]
    rw [hneg, partialDeriv_comm ((contDiffAt_matrix_iff.mp (hF ν μ)) 0 0) ν μ]
    ring
  have hsum_neg :
      ∑ ν : Fin d, ∑ μ : Fin d, (η ν : ℂ) * ((η μ : ℂ) *
        partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0)) x) =
      -(∑ ν : Fin d, ∑ μ : Fin d, (η ν : ℂ) * ((η μ : ℂ) *
        partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0)) x)) := by
    conv_lhs =>
      arg 2; ext ν
      arg 2; ext μ
      rw [hanti ν μ]
    rw [Finset.sum_comm]
    simp only [Finset.sum_neg_distrib]
  have h2 : (2 : ℂ) * (∑ ν : Fin d, ∑ μ : Fin d, (η ν : ℂ) * ((η μ : ℂ) *
      partialDeriv ν (partialDeriv μ (fun y ↦ fieldStrength A μ ν y 0 0)) x)) = 0 := by
    linear_combination hsum_neg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- For electromagnetism (`n = 1`), the frame-varied Yang-Mills equation
`∂^ν (V (D^μ F_{μν}) V†)` simplifies to `(1/2) ∑_ν η_ν (∂^μ F_{μν}) ∂_ν R`. -/
theorem abelian_frameYMEOM_eq (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin 1) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x)
    (hF : ∀ μ ν, ContDiffAt ℝ 2 (fieldStrength (potOfFrame V) μ ν) x) :
    frameYMEOM η V x =
      (1 / 2 : ℂ) • ∑ ν : Fin d, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame V) ν x • partialDeriv ν (rotatingBlade V) x) := by
  have hVd : DifferentiableAt ℝ V x := hV.differentiableAt (by simp)
  have hPd : DifferentiableAt ℝ (proj V) x := differentiableAt_proj hVd
  have hscalar : ∀ (ν : Fin d) (y : Fin d → ℝ),
      V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ =
        (yangMillsDiv η (potOfFrame V) ν y 0 0) • proj V y := by
    intro ν y
    ext i j
    simp [proj_def, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.default_eq_zero]
    ring
  have hFev : ∀ μ ν, ∀ᶠ y in nhds x, DifferentiableAt ℝ (fieldStrength (potOfFrame V) μ ν) y :=
    fun μ ν ↦ ((hF μ ν).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hYM_eq : ∀ ν : Fin d, ∀ᶠ y in nhds x,
      yangMillsDiv η (potOfFrame V) ν y 0 0 = maxwellDiv η (potOfFrame V) ν y := by
    intro ν
    have hall : ∀ᶠ y in nhds x, ∀ μ : Fin d, ∀ α : Fin d,
        DifferentiableAt ℝ (fieldStrength (potOfFrame V) μ α) y := by
      rw [Filter.eventually_all]
      intro μ
      rw [Filter.eventually_all]
      intro α
      exact hFev μ α
    exact hall.mono fun y hy ↦ yangMillsDiv_fin1_eq_maxwellDiv η (potOfFrame V) hy ν
  have hmaxDiff : ∀ ν : Fin d, DifferentiableAt ℝ (maxwellDiv η (potOfFrame V) ν) x := by
    intro ν
    have hfn : maxwellDiv η (potOfFrame V) ν = fun y ↦ ∑ μ : Fin d, (η μ : ℂ) *
        partialDeriv μ (fun z ↦ fieldStrength (potOfFrame V) μ ν z 0 0) y :=
      funext fun y ↦ maxwellDiv_def η (potOfFrame V) ν y
    rw [hfn]
    refine DifferentiableAt.fun_sum fun μ _ ↦ ?_
    have hc : ContDiffAt ℝ 2 (fun y ↦ fieldStrength (potOfFrame V) μ ν y 0 0) x :=
      (contDiffAt_matrix_iff.mp (hF μ ν)) 0 0
    exact (differentiableAt_partialDeriv hc μ).const_mul (η μ : ℂ)
  have hterm : ∀ ν : Fin d,
      partialDeriv ν (fun y ↦ V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ) x =
        partialDeriv ν (maxwellDiv η (potOfFrame V) ν) x • proj V x +
        maxwellDiv η (potOfFrame V) ν x • partialDeriv ν (proj V) x := by
    intro ν
    have hev : (fun y ↦ V y * yangMillsDiv η (potOfFrame V) ν y * (V y)ᴴ) =ᶠ[nhds x]
        (fun y ↦ maxwellDiv η (potOfFrame V) ν y • proj V y) :=
      (hYM_eq ν).mono fun y hy ↦ by
        dsimp only
        rw [hscalar ν y, hy]
    rw [partialDeriv_congr_of_eventuallyEq hev ν]
    ext i j
    have hsmul_diff : DifferentiableAt ℝ
        (fun y ↦ maxwellDiv η (potOfFrame V) ν y • proj V y) x := by
      rw [differentiableAt_matrix_iff]
      intro a b
      exact (hmaxDiff ν).fun_mul ((differentiableAt_matrix_iff.mp hPd) a b)
    rw [partialDeriv_matrix_apply hsmul_diff ν i j]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hprod : HasFDerivAt (fun y ↦ maxwellDiv η (potOfFrame V) ν y * proj V y i j)
        (maxwellDiv η (potOfFrame V) ν x • fderiv ℝ (fun y ↦ proj V y i j) x +
          proj V x i j • fderiv ℝ (maxwellDiv η (potOfFrame V) ν) x) x :=
      (hmaxDiff ν).hasFDerivAt.fun_mul ((differentiableAt_matrix_iff.mp hPd) i j).hasFDerivAt
    change partialDeriv ν (fun y ↦ maxwellDiv η (potOfFrame V) ν y * proj V y i j) x = _
    rw [partialDeriv_def, hprod.fderiv, partialDeriv_matrix_apply hPd ν i j]
    change maxwellDiv η (potOfFrame V) ν x * partialDeriv ν (fun y ↦ proj V y i j) x +
      proj V x i j * partialDeriv ν (maxwellDiv η (potOfFrame V) ν) x = _
    ring
  rw [frameYMEOM_def]
  simp_rw [hterm, smul_add, Finset.sum_add_distrib]
  have hfirst : ∑ ν : Fin d, (η ν : ℂ) •
      (partialDeriv ν (maxwellDiv η (potOfFrame V) ν) x • proj V x) = 0 := by
    have hpull : ∑ ν : Fin d, (η ν : ℂ) •
        (partialDeriv ν (maxwellDiv η (potOfFrame V) ν) x • proj V x) =
        (∑ ν : Fin d, (η ν : ℂ) * partialDeriv ν (maxwellDiv η (potOfFrame V) ν) x) • proj V x := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun ν _ ↦ by rw [smul_smul]
    rw [hpull, sum_double_partialDeriv_fieldStrength_eq_zero η hF, zero_smul]
  rw [hfirst, zero_add, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [partialDeriv_rotatingBlade hVd ν]
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul]
  ring

/-- Equivalence form for electromagnetism (`n = 1`):
`∂^ν (V (D^μ F_{μν}) V†) = 0 ↔ (∂^μ F_{μν}) ∂^ν R = 0`. -/
theorem abelian_frameYMEOM_eq_zero_iff (η : Fin d → ℝ)
    {V : (Fin d → ℝ) → Matrix (Fin N) (Fin 1) ℂ} {x : Fin d → ℝ}
    (hV : ContDiffAt ℝ 2 V x)
    (hF : ∀ μ ν, ContDiffAt ℝ 2 (fieldStrength (potOfFrame V) μ ν) x) :
    frameYMEOM η V x = 0 ↔
      ∑ ν : Fin d, (η ν : ℂ) •
        (maxwellDiv η (potOfFrame V) ν x • partialDeriv ν (rotatingBlade V) x) = 0 := by
  rw [abelian_frameYMEOM_eq η hV hF, smul_eq_zero]
  simp

end PointwiseEulerLagrange

/-! ### Fundamental variational lemma and compact-support divergence theorem -/

section VariationalLemmas

/-- Fundamental lemma of the calculus of variations for continuous Hermitian matrix fields:
if `M : ℝ^d → M_k(ℂ)` is continuous and pointwise Hermitian, and `∫ Tr(M(x) B(x)) d^d x = 0` for
every smooth compactly supported Hermitian matrix field `B`, then `M` vanishes identically. -/
theorem eq_zero_of_integral_trace_mul_eq_zero {k : ℕ}
    {M : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℂ}
    (hM_cont : Continuous M) (hM_herm : ∀ x, (M x)ᴴ = M x)
    (hzero : ∀ B : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℂ,
      ContDiff ℝ ∞ B → HasCompactSupport B → (∀ x, (B x)ᴴ = B x) →
      ∫ x, (M x * B x).trace = 0) :
    ∀ x, M x = 0 := by
  intro x₀
  by_contra hne
  have hpos : 0 < (M x₀ * M x₀).trace.re :=
    hermitian_trace_mul_self_re_pos_of_ne_zero (hM_herm x₀) hne
  have hcont_re : Continuous (fun y : Fin d → ℝ ↦ (M y * M x₀).trace.re) :=
    Complex.continuous_re.comp
      (continuous_matrix_trace (continuous_matrix_mul hM_cont continuous_const))
  have hev : ∀ᶠ y in nhds x₀, (M x₀ * M x₀).trace.re / 2 < (M y * M x₀).trace.re :=
    hcont_re.continuousAt.eventually (Ioi_mem_nhds (by linarith))
  rcases Metric.eventually_nhds_iff.mp hev with ⟨r, hr_pos, hr⟩
  let φ : ContDiffBump x₀ := ⟨r / 2, r, by linarith, by linarith⟩
  let B : (Fin d → ℝ) → Matrix (Fin k) (Fin k) ℂ := fun y ↦ (φ y : ℂ) • M x₀
  have hB_smooth : ContDiff ℝ ∞ B :=
    (Complex.ofRealCLM.contDiff.comp φ.contDiff).smul contDiff_const
  have hB_supp : HasCompactSupport B := by
    refine φ.hasCompactSupport.mono fun y hy ↦ ?_
    simp only [Function.mem_support] at hy ⊢
    intro h0
    exact hy (by simp [B, h0])
  have hB_herm : ∀ y, (B y)ᴴ = B y := fun y ↦ by
    simp only [B, Matrix.conjTranspose_smul, star_def, Complex.conj_ofReal, hM_herm x₀]
  have hint0 : ∫ y, (M y * B y).trace = 0 := hzero B hB_smooth hB_supp hB_herm
  have hre0 : ∫ y, ((M y * B y).trace).re = 0 := by
    have hint_B : Integrable (fun y ↦ (M y * B y).trace) :=
      (continuous_matrix_trace
        (continuous_matrix_mul hM_cont hB_smooth.continuous)).integrable_of_hasCompactSupport
        (hasCompactSupport_trace_mul_right hB_supp)
    have hcomm := Complex.reCLM.integral_comp_comm hint_B
    simp only [Complex.reCLM_apply, hint0, Complex.zero_re] at hcomm
    exact hcomm
  let g : (Fin d → ℝ) → ℝ := fun y ↦ φ y * (M y * M x₀).trace.re
  have hg_eq : ∀ y, ((M y * B y).trace).re = g y := fun y ↦ by
    simp only [B, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, g]
  have hg_nonneg : 0 ≤ g := fun y ↦ by
    by_cases hy : dist y x₀ < r
    · exact mul_nonneg φ.nonneg (le_of_lt (lt_trans (by linarith) (hr hy)))
    · have h0 : φ y = 0 := φ.zero_of_le_dist (not_lt.mp hy)
      simp [g, h0]
  have hg_int : Integrable g :=
    (φ.continuous.mul hcont_re).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  have hpos_int : 0 < ∫ y, g y := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg hg_nonneg hg_int]
    have hsub : Metric.ball x₀ (r / 2) ⊆ Function.support g := by
      intro y hy
      have hyr : dist y x₀ < r := lt_trans (Metric.mem_ball.mp hy) (by linarith)
      have hφ_pos : 0 < φ y := φ.pos_of_mem_ball (Metric.mem_ball.mpr hyr)
      have hre_pos : 0 < (M y * M x₀).trace.re := lt_trans (by linarith) (hr hyr)
      exact ne_of_gt (mul_pos hφ_pos hre_pos)
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume x₀ (by linarith)) (measure_mono hsub)
  have hg0 : ∫ y, g y = 0 := by
    simpa only [hg_eq] using hre0
  linarith

/-- The integral over `ℝ^d` of a coordinate partial derivative of a compactly supported `C^1`
function vanishes. -/
theorem integral_partialDeriv_eq_zero_of_hasCompactSupport {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin d → ℝ) → F}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) (μ : Fin d) :
    ∫ x, partialDeriv μ f x = 0 := by
  simp_rw [partialDeriv_def]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hf hsupp (Pi.single μ 1)

end VariationalLemmas

end Papers.arxiv_2210_08222.Dynamics
