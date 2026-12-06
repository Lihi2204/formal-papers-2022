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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2202_11223.PreliminariesFeynmanKac

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Periodic Homogenization of White-Noise Moment Equations and Effective Diffusivity

This module formalizes the single-space periodic homogenization theory of Section 6.1 (lines
467–551, Equations (32)–(43)) of Jared C. Bronski, Lingyun Ding, and Richard M. McLaughlin,
*"Correlation function of a random scalar field evolving with a rapidly fluctuating Gaussian
process"* (`arXiv:2202.11223v1`), proved in Lean with standard axioms.

## Main declarations

- `Papers.arxiv_2202_11223.IsSpatiallyPeriodic`,
  `Papers.arxiv_2202_11223.IsTemporallyPeriodic`,
  `Papers.arxiv_2202_11223.fastScaleVelocity`,
  `Papers.arxiv_2202_11223.homogRescaledMomentOp`,
  `Papers.arxiv_2202_11223.homogRescaledMomentOp_eq_whiteNoiseMomentOp`,
  `Papers.arxiv_2202_11223.solvesSpatialEvolution_nondimensionalize`: spatial and temporal
  periodicity predicates, the fast-scale velocity $\mathbf{v}(\mathbf{x}/\epsilon, t/\epsilon^2)$,
  the nondimensionalized white-noise moment operator, its exact bridge to `whiteNoiseMomentOp`,
  and the dimensional rescaling theorem with $\mathrm{Pe}^2 = g^2 V_0^2 / (2\kappa)$.
- `Papers.arxiv_2202_11223.spatialCellAvg`,
  `Papers.arxiv_2202_11223.spatialCellAvg_eq_setIntegral_euclideanBox`,
  `Papers.arxiv_2202_11223.spatialCellAvg_prod_unflattenConfig`,
  `Papers.arxiv_2202_11223.spaceTimeCellAvg`: normalized Lebesgue cell averages on $[0, L_y]^d$
  and $[0, L_y]^d \times [0, L_\tau]$ and multi-slot Fubini factorization.
- `Papers.arxiv_2202_11223.spatialCellAvg_nonneg`,
  `Papers.arxiv_2202_11223.spaceTimeCellAvg_nonneg`,
  `Papers.arxiv_2202_11223.spatialCellAvg_eq_zero_iff_of_nonneg`,
  `Papers.arxiv_2202_11223.hasDerivAt_spatialCellAvg`,
  `Papers.arxiv_2202_11223.spatialCellAvg_partialDeriv_eq_zero`,
  `Papers.arxiv_2202_11223.spatialCellAvg_spatialDiv_eq_zero`,
  `Papers.arxiv_2202_11223.spatialCellAvg_laplacian_eq_zero`,
  `Papers.arxiv_2202_11223.spatialCellAvg_advectionOp_eq_zero`,
  `Papers.arxiv_2202_11223.spatialCellAvg_selfAdvection_eq_zero`,
  `Papers.arxiv_2202_11223.spaceTimeCellAvg_selfAdvection_eq_zero`,
  `Papers.arxiv_2202_11223.spatialCellAvg_mul_laplacian_eq_neg_inner_spatialGrad`,
  `Papers.arxiv_2202_11223.spatialCellAvg_mul_laplacian_eq_neg_norm_spatialGrad_sq`,
  `Papers.arxiv_2202_11223.spatialCellAvg_mul_advectionOp_eq_neg`,
  `Papers.arxiv_2202_11223.spatialCellAvg_mul_advectionOp_self_eq_zero`,
  `Papers.arxiv_2202_11223.spatialCellAvg_mul_advectionOp_self_eq_neg_sq`: positivity and
  definite-vanishing properties of cell averages, Leibniz differentiation under `spatialCellAvg`,
  and periodic integration-by-parts identities for partial derivatives, divergence, Laplacian, and
  divergence-free advection.

## Source correspondence

- Section 6.1 (`MomentClosure.tex` lines 471–489, Equations (32)–(34),
  ): `IsSpatiallyPeriodic`, `IsTemporallyPeriodic`,
  `fastScaleVelocity`, `homogRescaledMomentOp`, `homogRescaledMomentOp_eq_whiteNoiseMomentOp`,
  `solvesSpatialEvolution_nondimensionalize`, `isSpatiallyPeriodic_nondimensionalize_iff`,
  `isTemporallyPeriodic_nondimensionalize_iff`.
- Section 6.1 (`MomentClosure.tex` lines 495–507 and 530–549, Equation (36)):
  `spatialCellAvg`, `spatialCellAvg_prod_unflattenConfig`, `spaceTimeCellAvg`,
  `spatialCellAvg_partialDeriv_eq_zero`, `spatialCellAvg_laplacian_eq_zero`,
  `spatialCellAvg_advectionOp_eq_zero`, `spaceTimeCellAvg_selfAdvection_eq_zero`,
  `spatialCellAvg_mul_laplacian_eq_neg_norm_spatialGrad_sq`,
  `spatialCellAvg_mul_advectionOp_self_eq_neg_sq`.
  Notes: (1) display Equation (36) (`MomentClosure.tex` line 498) writes
  $\int_0^{L_t}\int_{[0, L_x]^d} \mathbf{v}(\mathbf{x}, t)\,\mathrm{d}\mathbf{x}\,\mathrm{d}t$,
  omitting the normalizing cell-volume prefactor $(L_t L_x^d)^{-1}$ used implicitly in Equation
  (37) (lines 504–507, where $\langle \Psi(\mathbf{x}, t)\rangle_{\mathbf{y},\tau}$ preserves
  functions independent of $(\mathbf{y}, \tau)$) and Equation (43) (lines 546–548);
  `spatialCellAvg` and `spaceTimeCellAvg` include the normalizing factors $L_y^{-d}$ and
  $L_\tau^{-1}$;
  (2) line 530 writes
  $\langle (\mathbf{v}\cdot\nabla_{\mathbf{y}})\mathbf{v}\rangle_{\mathbf{y},\tau} =
  \frac{1}{2}\langle \nabla_{\mathbf{y}}(\mathbf{v}\cdot\mathbf{v})\rangle_{\mathbf{y},\tau} =
  \mathbf{0}$; for general incompressible periodic velocity fields
  ($\nabla_{\mathbf{y}}\cdot\mathbf{v} = 0$), the cell average vanishes directly via
  $(\mathbf{v}\cdot\nabla_{\mathbf{y}})v_i = \nabla_{\mathbf{y}}\cdot(v_i\mathbf{v})$
  (`spatialCellAvg_selfAdvection_eq_zero`, `spaceTimeCellAvg_selfAdvection_eq_zero`).

## Formalization Notes

None in this module (the two-scale hierarchy is in
`Papers/arxiv_2202_11223/HomogenizationHierarchy.lean`, and the unsteady off-diagonal block
analysis for Section 6.1, Equation (47) is in
`Papers/arxiv_2202_11223/PeriodicHomogenizationNPoint.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2202_11223

open Asymptotics Filter InnerProductSpace Laplacian MeasureTheory Metric ProbabilityTheory Set
open TauCeti PaperLib.Analysis.PDE
open scoped ContDiff ENNReal Interval Matrix NNReal RealInnerProductSpace Topology

/-! ### Section 6.1.1: Periodicity, Nondimensionalization, and Rescaled Moment Operator -/

section Nondimensionalization

/-- Coordinate-wise spatial periodicity of period $L_y$ on `EuclideanSpace ℝ (Fin d)`:
$f(\mathbf{y} + L_y \mathbf{e}_i) = f(\mathbf{y})$ for every $\mathbf{y} \in \mathbb{R}^d$ and
coordinate index $i$. -/
def IsSpatiallyPeriodic {d : ℕ} {α : Type*} (L_y : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → α) : Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
    f (y + L_y • EuclideanSpace.single i 1) = f y

theorem IsSpatiallyPeriodic_def {d : ℕ} {α : Type*} (L_y : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → α) :
    IsSpatiallyPeriodic L_y f =
      ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        f (y + L_y • EuclideanSpace.single i 1) = f y := by rfl

@[simp, grind =]
theorem isSpatiallyPeriodic_iff {d : ℕ} {α : Type*} {L_y : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → α} :
    IsSpatiallyPeriodic L_y f ↔
      ∀ (y : EuclideanSpace ℝ (Fin d)) (i : Fin d),
        f (y + L_y • EuclideanSpace.single i 1) = f y := by rfl

/-- Temporal periodicity of period $L_\tau$ on $\mathbb{R}$: $g(\tau + L_\tau) = g(\tau)$ for all
$\tau \in \mathbb{R}$. -/
def IsTemporallyPeriodic {α : Type*} (L_τ : ℝ) (g : ℝ → α) : Prop :=
  ∀ τ : ℝ, g (τ + L_τ) = g τ

theorem IsTemporallyPeriodic_def {α : Type*} (L_τ : ℝ) (g : ℝ → α) :
    IsTemporallyPeriodic L_τ g = ∀ τ : ℝ, g (τ + L_τ) = g τ := by rfl

@[simp, grind =]
theorem isTemporallyPeriodic_iff {α : Type*} {L_τ : ℝ} {g : ℝ → α} :
    IsTemporallyPeriodic L_τ g ↔ ∀ τ : ℝ, g (τ + L_τ) = g τ := by rfl

/-- Fast-scale rescaled velocity field $\mathbf{v}^\epsilon(\mathbf{x}, t) =
\mathbf{v}(\mathbf{x}/\epsilon, t/\epsilon^2)$ on `EuclideanSpace ℝ (Fin d)`. -/
def fastScaleVelocity {d : ℕ} (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  v ((1 / ε) • x) (t / ε ^ 2)

theorem fastScaleVelocity_def {d : ℕ} (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    fastScaleVelocity ε v = fun x t ↦ v ((1 / ε) • x) (t / ε ^ 2) := by rfl

@[simp, grind =]
theorem fastScaleVelocity_apply {d : ℕ} (ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    fastScaleVelocity ε v x t = v ((1 / ε) • x) (t / ε ^ 2) := by rfl

/-- Nondimensionalized $\epsilon$-rescaled white-noise moment operator
$(\Delta + \mathrm{Pe}^2 (\mathbf{v}(\mathbf{x}/\epsilon, t/\epsilon^2) \cdot \nabla)^2)\Psi$. -/
def homogRescaledMomentOp {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Δ Ψ) x +
    Pe ^ 2 *
      advectionOp (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2))
        (advectionOp (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2)) Ψ) x

theorem homogRescaledMomentOp_def {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)) :
    homogRescaledMomentOp Pe ε v = fun t Ψ x ↦
      (Δ Ψ) x +
        Pe ^ 2 *
          advectionOp (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2))
            (advectionOp (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2)) Ψ) x := by rfl

@[simp, grind =]
theorem homogRescaledMomentOp_apply {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    homogRescaledMomentOp Pe ε v t Ψ x =
      (Δ Ψ) x +
        Pe ^ 2 *
          advectionOp (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2))
            (advectionOp (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2)) Ψ) x := by rfl

/-- Exact bridge from `homogRescaledMomentOp` to `whiteNoiseMomentOp`: the nondimensionalized
moment operator equals `whiteNoiseMomentOp` with diffusivity $1$, noise amplitude
$\sqrt{2}\,\mathrm{Pe}$, and velocity field `fastScaleVelocity ε v`. -/
theorem homogRescaledMomentOp_eq_whiteNoiseMomentOp {d : ℕ} (Pe ε : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (Ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    homogRescaledMomentOp Pe ε v t Ψ x =
      whiteNoiseMomentOp 1 (Real.sqrt 2 * Pe)
        (fun z ↦ v ((1 / ε) • z) (t / ε ^ 2)) Ψ x := by
  rw [homogRescaledMomentOp_apply, whiteNoiseMomentOp_apply]
  have hsq : (Real.sqrt 2 * Pe) ^ 2 / 2 = Pe ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  rw [one_mul, hsq]

private lemma partialDeriv_comp_smul {d : ℕ} (a : ℝ) (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ f (a • z)) x = a * partialDeriv i f (a • x) := by
  by_cases ha : a = 0
  · subst ha
    have hconst : (fun z : EuclideanSpace ℝ (Fin d) ↦ f ((0 : ℝ) • z)) = fun _ ↦ f 0 := by
      ext z; simp
    rw [hconst, partialDeriv_const, zero_mul]
  · let l : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)
    have hcomp : (fun z ↦ f (a • z)) = f ∘ l := by ext z; rfl
    rw [partialDeriv_apply, hcomp, l.comp_right_fderiv]
    change fderiv ℝ f (a • x) (a • EuclideanSpace.single i 1) = a * partialDeriv i f (a • x)
    rw [map_smul, smul_eq_mul, ← partialDeriv_apply]

private lemma advectionOp_comp_smul {d : ℕ} {a : ℝ} (ha : a ≠ 0)
    (w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp w (fun z ↦ f (a • z)) x =
      a * advectionOp (fun z ↦ w ((1 / a) • z)) f (a • x) := by
  rw [advectionOp_eq_sum_partialDeriv, advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinv : (1 / a) • (a • x) = x := by rw [smul_smul]; field_simp; simp
  rw [partialDeriv_comp_smul, hinv]
  ring

private lemma advectionOp_smul_left {d : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp (fun z ↦ c • u z) f x = c * advectionOp u f x := by
  rw [advectionOp_apply, advectionOp_apply, real_inner_smul_left]

private lemma partialDeriv_const_mul_uncond {d : ℕ} (c : ℝ) (i : Fin d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv i (fun z ↦ c * f z) x = c * partialDeriv i f x := by
  have hsm : (fun z ↦ c * f z) = c • f := by ext z; simp [Pi.smul_apply]
  rw [partialDeriv_apply, hsm, fderiv_const_smul_field, Pi.smul_apply, smul_apply,
    smul_eq_mul, ← partialDeriv_apply]

private lemma advectionOp_const_mul_uncond {d : ℕ} (c : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    advectionOp u (fun z ↦ c * f z) x = c * advectionOp u f x := by
  rw [advectionOp_eq_sum_partialDeriv, advectionOp_eq_sum_partialDeriv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialDeriv_const_mul_uncond]
  ring

/-- **Dimensional rescaling to the nondimensionalized $\epsilon$-moment equation**: if
$\tilde{\Psi}(\mathbf{x}, t)$ solves the dimensional white-noise moment equation with diffusivity
$\kappa > 0$, noise strength $g$, periodic flow
$\mathbf{V}(\mathbf{x}, t) = V_0 \mathbf{v}(\mathbf{x}/L_x, \kappa t / L_x^2)$ ($L_x > 0$), and
slowly varying initial profile $\tilde{\Psi}(\mathbf{x}, 0) = T_I(\mathbf{x}/a)$ ($a > 0$), then
$\Psi(\mathbf{x}', t') := \tilde{\Psi}(a\mathbf{x}', (a^2/\kappa)t')$ solves
`SolvesSpatialEvolution (homogRescaledMomentOp Pe (L_x / a) v) Ψ T_I` whenever
$\mathrm{Pe}^2 = g^2 V_0^2 / (2\kappa)$. -/
theorem solvesSpatialEvolution_nondimensionalize {d : ℕ}
    {κ g a L_x V_0 Pe : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hLx : 0 < L_x)
    (hPe : Pe ^ 2 = g ^ 2 * V_0 ^ 2 / (2 * κ))
    {v V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x t, V x t = V_0 • v ((1 / L_x) • x) (κ * t / L_x ^ 2))
    {Ψ_tilde : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {T_I : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : SolvesSpatialEvolution
      (fun t ↦ whiteNoiseMomentOp κ g (fun x ↦ V x t))
      Ψ_tilde (fun x ↦ T_I ((1 / a) • x))) :
    SolvesSpatialEvolution (homogRescaledMomentOp Pe (L_x / a) v)
      (fun x' t' ↦ Ψ_tilde (a • x') (a ^ 2 / κ * t')) T_I where
  differentiable_time x' t' := by
    have hlin : DifferentiableAt ℝ (fun s : ℝ ↦ a ^ 2 / κ * s) t' :=
      (differentiableAt_id.const_mul (a ^ 2 / κ))
    exact (hsol.differentiable_time (a • x') (a ^ 2 / κ * t')).comp t' hlin
  evol_eq x' t' := by
    set t := a ^ 2 / κ * t'
    set ε := L_x / a
    have ha0 : a ≠ 0 := ha.ne'
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hLx0 : L_x ≠ 0 := hLx.ne'
    have hlin : HasDerivAt (fun s : ℝ ↦ a ^ 2 / κ * s) (a ^ 2 / κ) t' := by
      simpa [mul_one] using (hasDerivAt_id t').const_mul (a ^ 2 / κ)
    have hdt : deriv (fun s ↦ Ψ_tilde (a • x') (a ^ 2 / κ * s)) t' =
        (a ^ 2 / κ) * deriv (fun s ↦ Ψ_tilde (a • x') s) t := by
      have hc : HasDerivAt (fun s ↦ Ψ_tilde (a • x') (a ^ 2 / κ * s))
          (deriv (fun s ↦ Ψ_tilde (a • x') s) t * (a ^ 2 / κ)) t' :=
        (hsol.differentiable_time (a • x') t).hasDerivAt.comp t' hlin
      rw [hc.deriv, mul_comm]
    rw [hdt, hsol.evol_eq (a • x') t, whiteNoiseMomentOp_apply, homogRescaledMomentOp_apply]
    have hlap : (Δ (fun z ↦ Ψ_tilde (a • z) t)) x' =
        a ^ 2 * (Δ (fun z ↦ Ψ_tilde z t)) (a • x') := by
      have h := congrFun (TauCeti.laplacian_comp_smul_right a (fun z ↦ Ψ_tilde z t)) x'
      simpa [smul_eq_mul] using h
    let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ v ((1 / ε) • z) (t' / ε ^ 2)
    have hVw : (fun x ↦ V x t) = fun x ↦ V_0 • w ((1 / a) • x) := by
      ext x i
      have hsc : (1 / L_x) • x = (1 / ε) • ((1 / a) • x) := by
        rw [smul_smul]
        congr 1
        dsimp [ε]
        field_simp
      have htm : κ * t / L_x ^ 2 = t' / ε ^ 2 := by
        dsimp [t, ε]
        field_simp
      rw [hV x t, hsc, htm]
    have hadv1 : ∀ z, V_0 * advectionOp w (fun y ↦ Ψ_tilde (a • y) t) z =
        a * advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t) (a • z) := by
      intro z
      rw [advectionOp_comp_smul ha0 w (fun x ↦ Ψ_tilde x t) z, hVw, advectionOp_smul_left]
      ring
    have hadv2 : V_0 ^ 2 * advectionOp w (advectionOp w (fun y ↦ Ψ_tilde (a • y) t)) x' =
        a ^ 2 * advectionOp (fun x ↦ V x t)
          (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) (a • x') := by
      have hfun : (fun z ↦ V_0 * advectionOp w (fun y ↦ Ψ_tilde (a • y) t) z) =
          fun z ↦ a * advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t) (a • z) :=
        funext hadv1
      calc V_0 ^ 2 * advectionOp w (advectionOp w (fun y ↦ Ψ_tilde (a • y) t)) x'
          = V_0 * advectionOp w (fun z ↦ V_0 * advectionOp w (fun y ↦ Ψ_tilde (a • y) t) z) x' := by
              rw [advectionOp_const_mul_uncond]; ring
        _ = V_0 * advectionOp w
              (fun z ↦ a * advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t) (a • z)) x' := by
              rw [hfun]
        _ = V_0 * (a * (a * advectionOp (fun z ↦ w ((1 / a) • z))
              (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) (a • x'))) := by
              rw [advectionOp_const_mul_uncond,
                advectionOp_comp_smul ha0 w (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) x']
        _ = a ^ 2 * (V_0 * advectionOp (fun z ↦ w ((1 / a) • z))
              (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) (a • x')) := by ring
        _ = a ^ 2 * advectionOp (fun x ↦ V x t)
              (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) (a • x') := by
              rw [← advectionOp_smul_left, ← hVw]
    by_cases hV0 : V_0 = 0
    · have hPe0 : Pe ^ 2 = 0 := by rw [hPe, hV0]; simp
      have hV_zero : (fun x ↦ V x t) = 0 := by ext x i; simp [hV x t, hV0]
      have hadvV0 : advectionOp (fun x ↦ V x t)
          (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) (a • x') = 0 := by
        rw [hV_zero, advectionOp_eq_sum_partialDeriv]
        simp
      rw [hlap, hPe0, hadvV0]
      field_simp [hκ0]
      ring
    · rw [hlap, hPe]
      have hadv_eq : advectionOp (fun x ↦ V x t)
            (advectionOp (fun x ↦ V x t) (fun x ↦ Ψ_tilde x t)) (a • x') =
          (V_0 ^ 2 / a ^ 2) *
            advectionOp w (advectionOp w (fun y ↦ Ψ_tilde (a • y) t)) x' := by
        field_simp [ha0, hV0]
        linarith [hadv2]
      rw [hadv_eq]
      change a ^ 2 / κ *
          (κ * (Δ fun x ↦ Ψ_tilde x t) (a • x') +
            g ^ 2 / 2 *
              (V_0 ^ 2 / a ^ 2 *
                advectionOp w (advectionOp w fun y ↦ Ψ_tilde (a • y) t) x')) =
        a ^ 2 * (Δ fun z ↦ Ψ_tilde z t) (a • x') +
          g ^ 2 * V_0 ^ 2 / (2 * κ) *
            advectionOp w (advectionOp w fun z ↦ Ψ_tilde (a • z) t) x'
      field_simp [ha0, hκ0]
  init_eq x' := by
    have h0 : a ^ 2 / κ * (0 : ℝ) = 0 := mul_zero _
    have hinv : (1 / a) • (a • x') = x' := by
      rw [smul_smul]; field_simp [ha.ne']; simp
    rw [h0, hsol.init_eq (a • x'), hinv]

/-- Spatial period rescaling: for
$V(\mathbf{x}, t) = V_0 \mathbf{v}(\mathbf{x}/L_x, \kappa t / L_x^2)$ with
$V_0 \neq 0, L_x \neq 0, \kappa \neq 0$, $V$ has spatial period $L_x$ at all times if and only
if $\mathbf{v}$ has spatial period $1$ at all fast times. -/
theorem isSpatiallyPeriodic_nondimensionalize_iff {d : ℕ}
    {V_0 L_x κ : ℝ} (hV0 : V_0 ≠ 0) (hLx : L_x ≠ 0) (hκ : κ ≠ 0)
    {v V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x t, V x t = V_0 • v ((1 / L_x) • x) (κ * t / L_x ^ 2)) :
    (∀ t, IsSpatiallyPeriodic L_x (fun x ↦ V x t)) ↔
      (∀ τ, IsSpatiallyPeriodic 1 (fun y ↦ v y τ)) := by
  constructor
  · intro hper τ y i
    have h := hper (L_x ^ 2 / κ * τ) (L_x • y) i
    dsimp only at h ⊢
    rw [hV, hV] at h
    have h1 : (1 / L_x) • (L_x • y + L_x • EuclideanSpace.single i 1) =
        y + (1 : ℝ) • EuclideanSpace.single i 1 := by
      rw [smul_add, smul_smul, smul_smul]
      field_simp [hLx]
      rw [one_smul]
    have h2 : (1 / L_x) • (L_x • y) = y := by rw [smul_smul]; field_simp [hLx]; simp
    have h3 : κ * (L_x ^ 2 / κ * τ) / L_x ^ 2 = τ := by field_simp [hLx, hκ]
    rw [h1, h2, h3] at h
    exact smul_right_injective _ hV0 h
  · intro hper t x i
    dsimp only
    rw [hV, hV]
    have h1 : (1 / L_x) • (x + L_x • EuclideanSpace.single i 1) =
        (1 / L_x) • x + (1 : ℝ) • EuclideanSpace.single i 1 := by
      rw [smul_add, smul_smul]
      field_simp [hLx]
    have hp := hper (κ * t / L_x ^ 2) ((1 / L_x) • x) i
    dsimp only at hp
    rw [h1, hp]

/-- Temporal period rescaling: for
$V(\mathbf{x}, t) = V_0 \mathbf{v}(\mathbf{x}/L_x, \kappa t / L_x^2)$ with
$V_0 \neq 0, L_x \neq 0, \kappa \neq 0$, $V$ has temporal period $L_t$ everywhere if and only if
$\mathbf{v}$ has temporal period $\kappa L_t / L_x^2$ everywhere. -/
theorem isTemporallyPeriodic_nondimensionalize_iff {d : ℕ}
    {V_0 L_x L_t κ : ℝ} (hV0 : V_0 ≠ 0) (hLx : L_x ≠ 0) (hκ : κ ≠ 0)
    {v V : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hV : ∀ x t, V x t = V_0 • v ((1 / L_x) • x) (κ * t / L_x ^ 2)) :
    (∀ x, IsTemporallyPeriodic L_t (fun t ↦ V x t)) ↔
      (∀ y, IsTemporallyPeriodic (κ * L_t / L_x ^ 2) (fun τ ↦ v y τ)) := by
  constructor
  · intro hper y τ
    have h := hper (L_x • y) (L_x ^ 2 / κ * τ)
    dsimp only at h ⊢
    rw [hV, hV] at h
    have hy : (1 / L_x) • (L_x • y) = y := by rw [smul_smul]; field_simp [hLx]; simp
    have ht1 : κ * (L_x ^ 2 / κ * τ + L_t) / L_x ^ 2 = τ + κ * L_t / L_x ^ 2 := by
      field_simp [hLx, hκ]
    have ht2 : κ * (L_x ^ 2 / κ * τ) / L_x ^ 2 = τ := by field_simp [hLx, hκ]
    rw [hy, ht1, ht2] at h
    exact smul_right_injective _ hV0 h
  · intro hper x t
    dsimp only
    rw [hV, hV]
    have ht : κ * (t + L_t) / L_x ^ 2 = κ * t / L_x ^ 2 + κ * L_t / L_x ^ 2 := by ring
    have hp := hper ((1 / L_x) • x) (κ * t / L_x ^ 2)
    dsimp only at hp
    rw [ht, hp]

end Nondimensionalization

/-! ### Section 6.1.2: Normalized Periodic Space-Time Cell Average and Periodic IBP -/

section PeriodicCellAverage

/-- Normalized spatial cell average $\langle f \rangle_{\mathbf{y}} =
L_y^{-d} \int_{[0, L_y]^d} f(\mathbf{y})\,\mathrm{d}\mathbf{y}$ of a function on
`EuclideanSpace ℝ (Fin d)`. -/
def spatialCellAvg {d : ℕ} (L_y : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  (L_y ^ d)⁻¹ *
    ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y),
      f ((WithLp.equiv 2 (Fin d → ℝ)).symm y)

theorem spatialCellAvg_def {d : ℕ} (L_y : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y f =
      (L_y ^ d)⁻¹ *
        ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y),
          f ((WithLp.equiv 2 (Fin d → ℝ)).symm y) := by rfl

@[grind =]
theorem spatialCellAvg_apply {d : ℕ} (L_y : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y f =
      (L_y ^ d)⁻¹ *
        ∫ y in Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y),
          f ((WithLp.equiv 2 (Fin d → ℝ)).symm y) := by rfl

/-- `spatialCellAvg` equals the normalized set integral over `euclideanBox` on
`EuclideanSpace ℝ (Fin d)` via `PiLp.volume_preserving_ofLp`. -/
theorem spatialCellAvg_eq_setIntegral_euclideanBox {d : ℕ} (L_y : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y f =
      (L_y ^ d)⁻¹ *
        ∫ x in euclideanBox 0 ((WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ L_y), f x := by
  let eL : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hvol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hemb : MeasurableEmbedding eL := eL.toHomeomorph.measurableEmbedding
  have hbox : eL ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y) =
      euclideanBox 0 ((WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ L_y) := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_Icc, mem_euclideanBox_iff]
    rfl
  rw [spatialCellAvg_apply, ← hbox]
  congr 1
  have hint := hvol.setIntegral_preimage_emb hemb
    (fun y ↦ f ((WithLp.equiv 2 (Fin d → ℝ)).symm y))
    (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y)
  exact hint.symm

private def uncurriedPiEquiv (N d : ℕ) : (Fin N → Fin d → ℝ) ≃ᵐ (Fin N × Fin d → ℝ) where
  toFun x p := x p.1 p.2
  invFun g j i := g (j, i)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun p ↦
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun := measurable_pi_iff.mpr fun j ↦
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (j, i)

private lemma measurePreserving_uncurriedPiEquiv (N d : ℕ) (μ₀ : Measure ℝ) [SigmaFinite μ₀] :
    MeasurePreserving (uncurriedPiEquiv N d)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin d ↦ μ₀)
      (Measure.pi fun _ : Fin N × Fin d ↦ μ₀) where
  measurable := (uncurriedPiEquiv N d).measurable
  map_eq := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [(uncurriedPiEquiv N d).map_apply]
    have hpre : uncurriedPiEquiv N d ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j : Fin N ↦ Set.univ.pi (fun i : Fin d ↦ s (j, i))) := by
      ext x
      simp [uncurriedPiEquiv, Set.mem_pi, Prod.forall]
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin N × Fin d ↦ μ₀ (s p))).symm

/-- **Multi-slot Fubini factorization of `spatialCellAvg`**: on the flattened $N$-particle space
$\mathbb{R}^{N d}$, the cell average of a product $\prod_{j=1}^N h_j(\mathbf{x}_j)$ equals the
product of the single-particle cell averages $\prod_{j=1}^N \langle h_j \rangle_{\mathbf{z}}$. -/
theorem spatialCellAvg_prod_unflattenConfig {N d : ℕ} (L_y : ℝ)
    (h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y
        (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦ ∏ j : Fin N, h j (unflattenConfig X j)) =
      ∏ j : Fin N, spatialCellAvg L_y (h j) := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) L_y)
  let ν : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ μ₀
  have hpi_Nd : (volume : Measure (Fin (N * d) → ℝ)).restrict
        (Set.univ.pi fun _ : Fin (N * d) ↦ Set.Icc (0 : ℝ) L_y) =
      Measure.pi (fun _ : Fin (N * d) ↦ μ₀) := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  have hpi_d : (volume : Measure (Fin d → ℝ)).restrict
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y) = ν := by
    rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  let eFlat : (Fin N → Fin d → ℝ) ≃ᵐ (Fin (N * d) → ℝ) :=
    (uncurriedPiEquiv N d).trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (N * d) ↦ ℝ) finProdFinEquiv)
  have hmp : MeasurePreserving eFlat (Measure.pi fun _ : Fin N ↦ ν)
      (Measure.pi fun _ : Fin (N * d) ↦ μ₀) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (N * d) ↦ μ₀) finProdFinEquiv).comp
      (measurePreserving_uncurriedPiEquiv N d μ₀)
  rw [spatialCellAvg_apply, hpi_Nd, ← hmp.integral_comp']
  have hcomp : ∀ ys : Fin N → Fin d → ℝ, ∀ j : Fin N,
      unflattenConfig ((WithLp.equiv 2 (Fin (N * d) → ℝ)).symm (eFlat ys)) j =
        (WithLp.equiv 2 (Fin d → ℝ)).symm (ys j) := by
    intro ys j
    ext i
    simp [eFlat, uncurriedPiEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  simp_rw [hcomp]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
      (fun j (y : Fin d → ℝ) ↦ h j ((WithLp.equiv 2 (Fin d → ℝ)).symm y))]
  simp_rw [spatialCellAvg_apply, hpi_d, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [mul_comm N d, pow_mul L_y d N, inv_pow]

/-- Normalized space-time cell average $\langle f \rangle_{\mathbf{y}, \tau} =
L_\tau^{-1} \int_0^{L_\tau} \langle f(\cdot, \tau) \rangle_{\mathbf{y}}\,\mathrm{d}\tau$. -/
def spaceTimeCellAvg {d : ℕ} (L_y L_τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) : ℝ :=
  L_τ⁻¹ * ∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ f y τ)

theorem spaceTimeCellAvg_def {d : ℕ} (L_y L_τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    spaceTimeCellAvg L_y L_τ f =
      L_τ⁻¹ * ∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ f y τ) := by rfl

@[grind =]
theorem spaceTimeCellAvg_apply {d : ℕ} (L_y L_τ : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    spaceTimeCellAvg L_y L_τ f =
      L_τ⁻¹ * ∫ τ in (0 : ℝ)..L_τ, spatialCellAvg L_y (fun y ↦ f y τ) := by rfl

@[simp, grind =]
theorem spatialCellAvg_zero {d : ℕ} (L_y : ℝ) :
    spatialCellAvg L_y (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := by
  simp [spatialCellAvg_apply]

@[simp, grind =]
theorem spaceTimeCellAvg_zero {d : ℕ} (L_y L_τ : ℝ) :
    spaceTimeCellAvg L_y L_τ (0 : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) = 0 := by
  simp [spaceTimeCellAvg_apply, show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 from rfl]

@[simp]
theorem spatialCellAvg_const {d : ℕ} {L_y : ℝ} (hLy : 0 < L_y) (c : ℝ) :
    spatialCellAvg L_y (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = c := by
  rw [spatialCellAvg_apply, setIntegral_const, smul_eq_mul, Set.pi_univ_Icc, measureReal_def,
    Real.volume_Icc_pi_toReal (fun _ ↦ hLy.le)]
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  field_simp [hLy.ne']

@[simp]
theorem spaceTimeCellAvg_const {d : ℕ} {L_y L_τ : ℝ} (hLy : 0 < L_y) (hLτ : 0 < L_τ) (c : ℝ) :
    spaceTimeCellAvg L_y L_τ (fun (_ : EuclideanSpace ℝ (Fin d)) (_ : ℝ) ↦ c) = c := by
  rw [spaceTimeCellAvg_apply]
  simp only [spatialCellAvg_const hLy, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hLτ.ne']

/-- Single-slot marginalization of `spatialCellAvg`: if an observable on $\mathbb{R}^{N d}$ depends
only on particle slot $i$, its cell average equals the single-particle cell average. -/
theorem spatialCellAvg_comp_unflattenConfig {N d : ℕ} {L_y : ℝ} (hLy : 0 < L_y)
    (i : Fin N) (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦ g (unflattenConfig X i)) =
      spatialCellAvg L_y g := by
  classical
  let h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ↦ if k = i then g else fun _ ↦ 1
  have hprod : (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦ g (unflattenConfig X i)) =
      fun X ↦ ∏ k : Fin N, h k (unflattenConfig X k) := by
    ext X
    rw [Finset.prod_eq_single i]
    · simp [h]
    · intro k _ hki; simp [h, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod, spatialCellAvg_prod_unflattenConfig, Finset.prod_eq_single i]
  · simp [h]
  · intro k _ hki
    have hk : h k = fun _ ↦ 1 := ite_eq_right_iff.mpr fun h_eq ↦ absurd h_eq hki
    rw [hk, spatialCellAvg_const hLy]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Two-slot factorization of `spatialCellAvg`: for distinct particle slots $i \neq j$, the cell
average of $g_1(\mathbf{x}_i) g_2(\mathbf{x}_j)$ over $\mathbb{R}^{N d}$ factors as
$\langle g_1 \rangle_{\mathbf{z}} \langle g_2 \rangle_{\mathbf{z}}$. -/
theorem spatialCellAvg_mul_unflattenConfig_of_ne {N d : ℕ} {L_y : ℝ} (hLy : 0 < L_y)
    {i j : Fin N} (hij : i ≠ j) (g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y
        (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦
          g₁ (unflattenConfig X i) * g₂ (unflattenConfig X j)) =
      spatialCellAvg L_y g₁ * spatialCellAvg L_y g₂ := by
  classical
  let h : Fin N → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k ↦ if k = i then g₁ else if k = j then g₂ else fun _ ↦ 1
  have hpair : ∀ (F : Fin N → ℝ), (∀ k, k ≠ i → k ≠ j → F k = 1) →
      (∏ k : Fin N, F k) = F i * F j := by
    intro F hF
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) F
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, F k = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hk1 : k ≠ j := (Finset.mem_erase.mp hk).1
      have hk2 : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      exact hF k hk2 hk1
    rw [hrest, mul_one]
  have hfn : (fun X : EuclideanSpace ℝ (Fin (N * d)) ↦
        g₁ (unflattenConfig X i) * g₂ (unflattenConfig X j)) =
      fun X ↦ ∏ k : Fin N, h k (unflattenConfig X k) := by
    ext X
    rw [hpair (fun k ↦ h k (unflattenConfig X k)) (fun k hki hkj ↦ by simp [h, hki, hkj])]
    simp [h, hij.symm]
  rw [hfn, spatialCellAvg_prod_unflattenConfig,
    hpair (fun k ↦ spatialCellAvg L_y (h k)) (fun k hki hkj ↦ by
      have hk : h k = fun _ ↦ 1 := by simp [h, hki, hkj]
      rw [hk, spatialCellAvg_const hLy])]
  simp [h, hij.symm]

theorem spatialCellAvg_const_mul {d : ℕ} (L_y c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    spatialCellAvg L_y (fun y ↦ c * f y) = c * spatialCellAvg L_y f := by
  rw [spatialCellAvg_apply, spatialCellAvg_apply, integral_const_mul]
  ring

theorem spaceTimeCellAvg_const_mul {d : ℕ} (L_y L_τ c : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ) :
    spaceTimeCellAvg L_y L_τ (fun y τ ↦ c * f y τ) = c * spaceTimeCellAvg L_y L_τ f := by
  rw [spaceTimeCellAvg_apply, spaceTimeCellAvg_apply]
  simp_rw [spatialCellAvg_const_mul, intervalIntegral.integral_const_mul]
  ring

private lemma isCompact_pi_Icc (d : ℕ) (L_y : ℝ) :
    IsCompact (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y)) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma integrableOn_of_continuous_spatial {d : ℕ} (L_y : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y : Fin d → ℝ ↦ f ((WithLp.equiv 2 (Fin d → ℝ)).symm y))
      (Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y)) volume :=
  (hf.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).continuousOn.integrableOn_compact
    (isCompact_pi_Icc d L_y)

theorem spatialCellAvg_add {d : ℕ} (L_y : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    spatialCellAvg L_y (fun y ↦ f y + g y) =
      spatialCellAvg L_y f + spatialCellAvg L_y g := by
  rw [spatialCellAvg_apply, spatialCellAvg_apply, spatialCellAvg_apply,
    integral_add (integrableOn_of_continuous_spatial L_y hf)
      (integrableOn_of_continuous_spatial L_y hg)]
  ring

theorem spatialCellAvg_sub {d : ℕ} (L_y : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    spatialCellAvg L_y (fun y ↦ f y - g y) =
      spatialCellAvg L_y f - spatialCellAvg L_y g := by
  rw [spatialCellAvg_apply, spatialCellAvg_apply, spatialCellAvg_apply,
    integral_sub (integrableOn_of_continuous_spatial L_y hf)
      (integrableOn_of_continuous_spatial L_y hg)]
  ring

private lemma continuous_sum_aux {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

theorem spatialCellAvg_sum {d : ℕ} {ι : Type*} (s : Finset ι) (L_y : ℝ)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    spatialCellAvg L_y (fun y ↦ ∑ i ∈ s, f i y) =
      ∑ i ∈ s, spatialCellAvg L_y (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [spatialCellAvg_apply]
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    rw [spatialCellAvg_add L_y (hf a (Finset.mem_cons_self a s))
      (continuous_sum_aux s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

/-- Continuity of the time-parametrized spatial cell average for a jointly continuous function. -/
theorem continuous_spatialCellAvg {d : ℕ} (L_y : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hf : Continuous (Function.uncurry f)) :
    Continuous (fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ)) := by
  let box : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y)
  let F : ℝ → (Fin d → ℝ) → ℝ := fun τ y ↦ f ((WithLp.equiv 2 (Fin d → ℝ)).symm y) τ
  have hF_cont : Continuous (Function.uncurry F) :=
    hf.comp (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp continuous_snd).prodMk
      continuous_fst)
  have hint_cont : Continuous (fun τ : ℝ ↦ ∫ y in box, F τ y) := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    let I : Set ℝ := Set.Icc (τ₀ - 1) (τ₀ + 1)
    have hI_nhds : I ∈ 𝓝 τ₀ := Icc_mem_nhds (by linarith) (by linarith)
    have hK : IsCompact (I ×ˢ box) := isCompact_Icc.prod (isCompact_pi_Icc d L_y)
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF_cont.continuousOn
    have hfin : Fact (volume box < ⊤) := ⟨by
      dsimp [box]
      rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩
    refine MeasureTheory.continuousAt_of_dominated (μ := volume.restrict box)
      (bound := fun _ ↦ max M 0) ?_ ?_ (integrable_const _) ?_
    · exact Filter.Eventually.of_forall fun τ ↦
        (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [hI_nhds] with τ hτ
      filter_upwards [ae_restrict_mem (isCompact_pi_Icc d L_y).isClosed.measurableSet] with y hy
      exact (hM (τ, y) ⟨hτ, hy⟩).trans (le_max_left M 0)
    · exact ae_of_all _ fun y ↦
        (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  have heq : (fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ)) =
      fun τ ↦ (L_y ^ d)⁻¹ * ∫ y in box, F τ y := rfl
  rw [heq]
  exact continuous_const.mul hint_cont

theorem spaceTimeCellAvg_add {d : ℕ} (L_y L_τ : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    spaceTimeCellAvg L_y L_τ (fun y τ ↦ f y τ + g y τ) =
      spaceTimeCellAvg L_y L_τ f + spaceTimeCellAvg L_y L_τ g := by
  have h_eq : (fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ + g y τ)) =
      fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ) + spatialCellAvg L_y (fun y ↦ g y τ) := by
    ext τ
    exact spatialCellAvg_add L_y (hf.comp (continuous_id.prodMk continuous_const))
      (hg.comp (continuous_id.prodMk continuous_const))
  rw [spaceTimeCellAvg_apply, spaceTimeCellAvg_apply, spaceTimeCellAvg_apply, h_eq,
    intervalIntegral.integral_add
      ((continuous_spatialCellAvg L_y hf).intervalIntegrable 0 L_τ)
      ((continuous_spatialCellAvg L_y hg).intervalIntegrable 0 L_τ)]
  ring

theorem spaceTimeCellAvg_sub {d : ℕ} (L_y L_τ : ℝ)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    spaceTimeCellAvg L_y L_τ (fun y τ ↦ f y τ - g y τ) =
      spaceTimeCellAvg L_y L_τ f - spaceTimeCellAvg L_y L_τ g := by
  have h_eq : (fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ - g y τ)) =
      fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ) - spatialCellAvg L_y (fun y ↦ g y τ) := by
    ext τ
    exact spatialCellAvg_sub L_y (hf.comp (continuous_id.prodMk continuous_const))
      (hg.comp (continuous_id.prodMk continuous_const))
  rw [spaceTimeCellAvg_apply, spaceTimeCellAvg_apply, spaceTimeCellAvg_apply, h_eq,
    intervalIntegral.integral_sub
      ((continuous_spatialCellAvg L_y hf).intervalIntegrable 0 L_τ)
      ((continuous_spatialCellAvg L_y hg).intervalIntegrable 0 L_τ)]
  ring

theorem spaceTimeCellAvg_sum {d : ℕ} {ι : Type*} (s : Finset ι) (L_y L_τ : ℝ)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (Function.uncurry (f i))) :
    spaceTimeCellAvg L_y L_τ (fun y τ ↦ ∑ i ∈ s, f i y τ) =
      ∑ i ∈ s, spaceTimeCellAvg L_y L_τ (f i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp [spaceTimeCellAvg_apply, show (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) = 0 from rfl]
  | cons a s has ih =>
    simp_rw [Finset.sum_cons]
    have hsum_cont : Continuous (Function.uncurry fun y τ ↦ ∑ i ∈ s, f i y τ) := by
      have heq : (Function.uncurry fun y τ ↦ ∑ i ∈ s, f i y τ) =
          fun p ↦ ∑ i ∈ s, Function.uncurry (f i) p := rfl
      rw [heq]
      exact continuous_sum_aux s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [spaceTimeCellAvg_add L_y L_τ (hf a (Finset.mem_cons_self a s)) hsum_cont,
      ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))]

/-- Nonnegativity of `spatialCellAvg` for pointwise nonnegative integrands when $L_y \ge 0$. -/
theorem spatialCellAvg_nonneg {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ y, 0 ≤ f y) :
    0 ≤ spatialCellAvg L_y f := by
  rw [spatialCellAvg_apply]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hLy d))
    (setIntegral_nonneg (isCompact_pi_Icc d L_y).isClosed.measurableSet fun y _ ↦ hf _)

/-- Nonnegativity of `spaceTimeCellAvg` for pointwise nonnegative integrands when
$L_y \ge 0$ and $L_\tau \ge 0$. -/
theorem spaceTimeCellAvg_nonneg {d : ℕ} {L_y L_τ : ℝ} (hLy : 0 ≤ L_y) (hLτ : 0 ≤ L_τ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ} (hf : ∀ y τ, 0 ≤ f y τ) :
    0 ≤ spaceTimeCellAvg L_y L_τ f := by
  rw [spaceTimeCellAvg_apply]
  exact mul_nonneg (inv_nonneg.mpr hLτ)
    (intervalIntegral.integral_nonneg hLτ fun τ _ ↦ spatialCellAvg_nonneg hLy (fun y ↦ hf y τ))

/-- **Leibniz differentiation under `spatialCellAvg`**: if $f$ and $\partial_\tau f = f'$ are
jointly continuous on $\mathbb{R}^d \times \mathbb{R}$, then `spatialCellAvg L_y (f · τ)` has
time derivative `spatialCellAvg L_y (f' · τ)`. -/
theorem hasDerivAt_spatialCellAvg {d : ℕ} (L_y : ℝ)
    {f f' : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f))
    (hf' : Continuous (Function.uncurry f'))
    (hderiv : ∀ y τ, HasDerivAt (fun s ↦ f y s) (f' y τ) τ) (τ₀ : ℝ) :
    HasDerivAt (fun τ ↦ spatialCellAvg L_y (fun y ↦ f y τ))
      (spatialCellAvg L_y (fun y ↦ f' y τ₀)) τ₀ := by
  let box : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y)
  let F : ℝ → (Fin d → ℝ) → ℝ := fun τ y ↦ f ((WithLp.equiv 2 (Fin d → ℝ)).symm y) τ
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun τ y ↦ f' ((WithLp.equiv 2 (Fin d → ℝ)).symm y) τ
  have hF_cont : Continuous (Function.uncurry F) :=
    hf.comp (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp continuous_snd).prodMk
      continuous_fst)
  have hF'_cont : Continuous (Function.uncurry F') :=
    hf'.comp (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp continuous_snd).prodMk
      continuous_fst)
  let I : Set ℝ := Set.Icc (τ₀ - 1) (τ₀ + 1)
  have hI_nhds : I ∈ 𝓝 τ₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hK : IsCompact (I ×ˢ box) := isCompact_Icc.prod (isCompact_pi_Icc d L_y)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  have hfin : Fact (volume box < ⊤) := ⟨by
    dsimp [box]
    rw [Set.pi_univ_Icc, Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict box)
    (bound := fun _ ↦ max M 0) (F := F) (F' := F') hI_nhds
    (Filter.Eventually.of_forall fun τ ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrableOn_of_continuous_spatial L_y (hf.comp (continuous_id.prodMk continuous_const)))
    (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem (isCompact_pi_Icc d L_y).isClosed.measurableSet] with y hy
      exact fun τ hτ ↦ (hM (τ, y) ⟨hτ, hy⟩).trans (le_max_left M 0))
    (integrable_const _)
    (ae_of_all _ fun y τ _ ↦ hderiv ((WithLp.equiv 2 (Fin d → ℝ)).symm y) τ)).2
  simpa only [spatialCellAvg_apply] using hmain.const_mul (L_y ^ d)⁻¹

/-! #### Periodic Closure, Fundamental-Cell Reduction, and Definite Vanishing -/

theorem IsSpatiallyPeriodic.const {d : ℕ} {α : Type*} (L_y : ℝ) (c : α) :
    IsSpatiallyPeriodic L_y (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := by
  rw [isSpatiallyPeriodic_iff]; exact fun _ _ ↦ rfl

theorem IsSpatiallyPeriodic.add {d : ℕ} {α : Type*} [Add α] {L_y : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsSpatiallyPeriodic L_y f) (hg : IsSpatiallyPeriodic L_y g) :
    IsSpatiallyPeriodic L_y (fun y ↦ f y + g y) := by
  rw [isSpatiallyPeriodic_iff] at hf hg ⊢
  intro y i; rw [hf y i, hg y i]

theorem IsSpatiallyPeriodic.sub {d : ℕ} {α : Type*} [Sub α] {L_y : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsSpatiallyPeriodic L_y f) (hg : IsSpatiallyPeriodic L_y g) :
    IsSpatiallyPeriodic L_y (fun y ↦ f y - g y) := by
  rw [isSpatiallyPeriodic_iff] at hf hg ⊢
  intro y i; rw [hf y i, hg y i]

theorem IsSpatiallyPeriodic.mul {d : ℕ} {α : Type*} [Mul α] {L_y : ℝ}
    {f g : EuclideanSpace ℝ (Fin d) → α}
    (hf : IsSpatiallyPeriodic L_y f) (hg : IsSpatiallyPeriodic L_y g) :
    IsSpatiallyPeriodic L_y (fun y ↦ f y * g y) := by
  rw [isSpatiallyPeriodic_iff] at hf hg ⊢
  intro y i; rw [hf y i, hg y i]

theorem IsSpatiallyPeriodic.smul {d : ℕ} {R α : Type*} [SMul R α] {L_y : ℝ}
    {c : EuclideanSpace ℝ (Fin d) → R} {f : EuclideanSpace ℝ (Fin d) → α}
    (hc : IsSpatiallyPeriodic L_y c) (hf : IsSpatiallyPeriodic L_y f) :
    IsSpatiallyPeriodic L_y (fun y ↦ c y • f y) := by
  rw [isSpatiallyPeriodic_iff] at hc hf ⊢
  intro y i; rw [hc y i, hf y i]

theorem IsSpatiallyPeriodic.partialDeriv {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L_y : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : IsSpatiallyPeriodic L_y f) (i : Fin d) :
    IsSpatiallyPeriodic L_y (partialDeriv i f) := by
  rw [isSpatiallyPeriodic_iff] at hf ⊢
  intro y j
  have hsh : (fun z ↦ f (z + L_y • EuclideanSpace.single j 1)) = f :=
    funext fun z ↦ hf z j
  rw [partialDeriv_apply, ← fderiv_comp_add_right (L_y • EuclideanSpace.single j 1), hsh,
    ← partialDeriv_apply]

theorem IsSpatiallyPeriodic.spatialGrad {d : ℕ} {L_y : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsSpatiallyPeriodic L_y f) :
    IsSpatiallyPeriodic L_y (spatialGrad f) := by
  rw [isSpatiallyPeriodic_iff]
  intro y j
  ext i
  rw [spatialGrad_apply, spatialGrad_apply]
  exact isSpatiallyPeriodic_iff.mp (hf.partialDeriv i) y j

theorem IsSpatiallyPeriodic.advectionOp {d : ℕ} {L_y : ℝ}
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : IsSpatiallyPeriodic L_y v) (hf : IsSpatiallyPeriodic L_y f) :
    IsSpatiallyPeriodic L_y (advectionOp v f) := by
  rw [isSpatiallyPeriodic_iff]
  intro y j
  rw [advectionOp_apply, advectionOp_apply, isSpatiallyPeriodic_iff.mp hv y j,
    isSpatiallyPeriodic_iff.mp hf.spatialGrad y j]

private lemma isSpatiallyPeriodic_add_int_smul {d : ℕ} {α : Type*} {L_y : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsSpatiallyPeriodic L_y f)
    (y : EuclideanSpace ℝ (Fin d)) (i : Fin d) (n : ℤ) :
    f (y + ((n : ℝ) * L_y) • EuclideanSpace.single i 1) = f y := by
  rw [isSpatiallyPeriodic_iff] at hf
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep : y + (((k + 1 : ℤ) : ℝ) * L_y) • EuclideanSpace.single i 1 =
        (y + ((k : ℝ) * L_y) • EuclideanSpace.single i 1) +
          L_y • EuclideanSpace.single i 1 := by
      push_cast; rw [add_mul, one_mul, add_smul, add_assoc]
    rw [hstep, hf]
    simpa using ih
  | pred k ih =>
    have hstep : (y + (((- (k : ℤ) - 1 : ℤ) : ℝ) * L_y) • EuclideanSpace.single i 1) +
          L_y • EuclideanSpace.single i 1 =
        y + (((- (k : ℤ) : ℤ) : ℝ) * L_y) • EuclideanSpace.single i 1 := by
      ext m
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hper := hf (y + (((- (k : ℤ) - 1 : ℤ) : ℝ) * L_y) • EuclideanSpace.single i 1) i
    rw [hstep] at hper
    exact hper.symm.trans ih

private lemma isSpatiallyPeriodic_add_sum_int_smul {d : ℕ} {α : Type*} {L_y : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsSpatiallyPeriodic L_y f)
    (s : Finset (Fin d)) (k : Fin d → ℤ) (y : EuclideanSpace ℝ (Fin d)) :
    f (y + ∑ i ∈ s, ((k i : ℝ) * L_y) • EuclideanSpace.single i 1) = f y := by
  induction s using Finset.cons_induction generalizing y with
  | empty => simp
  | cons i s his ih =>
    rw [Finset.sum_cons, ← add_assoc, ih, isSpatiallyPeriodic_add_int_smul hf y i (k i)]

/-- Every point in $\mathbb{R}^d$ is equivalent modulo the period lattice $L_y \mathbb{Z}^d$
($L_y > 0$) to a point in the fundamental cell $[0, L_y]^d$. -/
theorem IsSpatiallyPeriodic.exists_mem_Icc {d : ℕ} {α : Type*} {L_y : ℝ} (hLy : 0 < L_y)
    {f : EuclideanSpace ℝ (Fin d) → α} (hf : IsSpatiallyPeriodic L_y f)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ z : Fin d → ℝ,
      z ∈ Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y) ∧
        f ((WithLp.equiv 2 (Fin d → ℝ)).symm z) = f y := by
  let k : Fin d → ℤ := fun i ↦ -⌊y i / L_y⌋
  let y' : EuclideanSpace ℝ (Fin d) :=
    y + ∑ i : Fin d, ((k i : ℝ) * L_y) • EuclideanSpace.single i 1
  refine ⟨WithLp.equiv 2 (Fin d → ℝ) y', fun i _ ↦ ?_, ?_⟩
  · have hcoord : y' i = y i - (⌊y i / L_y⌋ : ℝ) * L_y := by
      have hproj := _root_.map_sum (EuclideanSpace.proj (𝕜 := ℝ) i)
        (fun j : Fin d ↦ ((k j : ℝ) * L_y) • EuclideanSpace.single j (1 : ℝ)) Finset.univ
      change y i + (∑ j : Fin d, ((k j : ℝ) * L_y) • EuclideanSpace.single j (1 : ℝ)) i = _
      rw [show (∑ j : Fin d, ((k j : ℝ) * L_y) • EuclideanSpace.single j (1 : ℝ)) i =
        ∑ j : Fin d, (((k j : ℝ) * L_y) • EuclideanSpace.single j (1 : ℝ)) i from hproj]
      simp [PiLp.single_apply, k]
      ring
    change 0 ≤ y' i ∧ y' i ≤ L_y
    rw [hcoord]
    have hfl_le : (⌊y i / L_y⌋ : ℝ) * L_y ≤ y i :=
      (le_div_iff₀ hLy).mp (Int.floor_le (y i / L_y))
    have hlt_fl : y i < ((⌊y i / L_y⌋ : ℝ) + 1) * L_y :=
      (div_lt_iff₀ hLy).mp (Int.lt_floor_add_one (y i / L_y))
    exact ⟨by linarith, by linarith⟩
  · rw [Equiv.symm_apply_apply]
    exact isSpatiallyPeriodic_add_sum_int_smul hf Finset.univ k y

/-- Every time $\tau \in \mathbb{R}$ is equivalent modulo $L_\tau \mathbb{Z}$ ($L_\tau > 0$) to a
representative in $[0, L_\tau]$. -/
theorem IsTemporallyPeriodic.exists_mem_Icc {α : Type*} {L_τ : ℝ} (hLτ : 0 < L_τ)
    {g : ℝ → α} (hg : IsTemporallyPeriodic L_τ g) (τ : ℝ) :
    ∃ τ' ∈ Set.Icc (0 : ℝ) L_τ, g τ' = g τ := by
  rw [isTemporallyPeriodic_iff] at hg
  have hint : ∀ (s : ℝ) (n : ℤ), g (s + (n : ℝ) * L_τ) = g s := by
    intro s n
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      have hst : s + ((k + 1 : ℤ) : ℝ) * L_τ = (s + (k : ℝ) * L_τ) + L_τ := by push_cast; ring
      rw [hst, hg]
      simpa using ih
    | pred k ih =>
      have hst : (s + ((- (k : ℤ) - 1 : ℤ) : ℝ) * L_τ) + L_τ =
          s + ((- (k : ℤ) : ℤ) : ℝ) * L_τ := by push_cast; ring
      have hp := hg (s + ((- (k : ℤ) - 1 : ℤ) : ℝ) * L_τ)
      rw [hst] at hp
      exact hp.symm.trans ih
  let τ' : ℝ := τ + (-⌊τ / L_τ⌋ : ℤ) * L_τ
  refine ⟨τ', ⟨?_, ?_⟩, hint τ (-⌊τ / L_τ⌋)⟩
  · have h1 : (⌊τ / L_τ⌋ : ℝ) * L_τ ≤ τ := (le_div_iff₀ hLτ).mp (Int.floor_le (τ / L_τ))
    dsimp [τ']; push_cast; linarith
  · have h2 : τ < ((⌊τ / L_τ⌋ : ℝ) + 1) * L_τ :=
      (div_lt_iff₀ hLτ).mp (Int.lt_floor_add_one (τ / L_τ))
    dsimp [τ']; push_cast; linarith

/-- Jointly continuous space-time periodic functions are globally bounded on
$\mathbb{R}^d \times \mathbb{R}$. -/
theorem exists_bound_of_periodic {d : ℕ} {L_y L_τ : ℝ} (hLy : 0 < L_y) (hLτ : 0 < L_τ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_sp : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ f y τ))
    (hf_tm : ∀ y, IsTemporallyPeriodic L_τ (fun τ ↦ f y τ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y τ, |f y τ| ≤ M := by
  let box : Set (Fin d → ℝ) := Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) L_y)
  let G : (Fin d → ℝ) × ℝ → ℝ := fun p ↦ f ((WithLp.equiv 2 (Fin d → ℝ)).symm p.1) p.2
  have hG_cont : Continuous G :=
    hf_cont.comp (((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp continuous_fst).prodMk
      continuous_snd)
  have hK : IsCompact (box ×ˢ Set.Icc (0 : ℝ) L_τ) := (isCompact_pi_Icc d L_y).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hG_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun y τ ↦ ?_⟩
  obtain ⟨τ', hτ', h_eq1⟩ := (hf_tm y).exists_mem_Icc hLτ τ
  obtain ⟨z, hz, h_eq2⟩ := (hf_sp τ').exists_mem_Icc hLy y
  have hval : f y τ = G (z, τ') := (h_eq1.symm.trans h_eq2.symm)
  rw [hval, ← Real.norm_eq_abs]
  exact (hM (z, τ') ⟨hz, hτ'⟩).trans (le_max_left M 0)

/-- **Definite vanishing of `spatialCellAvg`**: a continuous, spatially $L_y$-periodic ($L_y > 0$),
nonnegative function has zero cell average if and only if it vanishes identically on
$\mathbb{R}^d$. -/
theorem spatialCellAvg_eq_zero_iff_of_nonneg {d : ℕ} {L_y : ℝ} (hLy : 0 < L_y)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_cont : Continuous g)
    (hg_per : IsSpatiallyPeriodic L_y g) (hg_nonneg : ∀ y, 0 ≤ g y) :
    spatialCellAvg L_y g = 0 ↔ ∀ y, g y = 0 := by
  refine ⟨fun havg y ↦ ?_, fun hzero ↦ by simp [spatialCellAvg_apply, hzero]⟩
  obtain ⟨z₀, hz₀, heq⟩ := hg_per.exists_mem_Icc hLy y
  rw [← heq]
  let G : (Fin d → ℝ) → ℝ := fun z ↦ g ((WithLp.equiv 2 (Fin d → ℝ)).symm z)
  have hG_cont : Continuous G := hg_cont.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hint_zero : ∫ z in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ L_y), G z = 0 := by
    rw [spatialCellAvg_apply, Set.pi_univ_Icc, mul_eq_zero] at havg
    exact havg.resolve_left (inv_ne_zero (pow_ne_zero d hLy.ne'))
  by_contra hne
  have hpos : 0 < G z₀ := lt_of_le_of_ne (hg_nonneg _) (Ne.symm hne)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hG_cont.continuousAt (G z₀ / 2)
    (half_pos hpos)
  let η : ℝ := min (r / 2) (L_y / 2)
  have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos hLy)
  have hη_r : η < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos)
  have h2η_Ly : 2 * η ≤ L_y := by
    have hle : η ≤ L_y / 2 := min_le_right _ _
    linarith
  let a : Fin d → ℝ := fun i ↦ max 0 (z₀ i - η)
  let b : Fin d → ℝ := fun i ↦ min L_y (z₀ i + η)
  have hz₀_bounds : ∀ i : Fin d, 0 ≤ z₀ i ∧ z₀ i ≤ L_y := fun i ↦ hz₀ i (mem_univ i)
  have hab_sub : Set.Icc a b ⊆ Set.Icc (0 : Fin d → ℝ) (fun _ ↦ L_y) := by
    intro z hz
    exact ⟨fun i ↦ le_trans (le_max_left 0 _) (hz.1 i),
      fun i ↦ le_trans (hz.2 i) (min_le_left L_y _)⟩
  have hab_len : ∀ i : Fin d, η ≤ b i - a i := by
    intro i
    have hi0 := (hz₀_bounds i).1
    have hi1 := (hz₀_bounds i).2
    dsimp [a, b]
    by_cases h1 : 0 ≤ z₀ i - η <;> by_cases h2 : z₀ i + η ≤ L_y
    · rw [max_eq_right h1, min_eq_right h2]; linarith
    · rw [max_eq_right h1, min_eq_left (le_of_not_ge h2)]; linarith
    · rw [max_eq_left (le_of_not_ge h1), min_eq_right h2]; linarith
    · exfalso; linarith
  have hab_le : a ≤ b := fun i ↦ by linarith [hab_len i]
  have hG_sub : ∀ z ∈ Set.Icc a b, G z₀ / 2 ≤ G z := by
    intro z hz
    have hdist : dist z z₀ < r := by
      rw [dist_pi_lt_iff hr_pos]
      intro i
      have hlo : z₀ i - η ≤ z i := le_trans (le_max_right 0 _) (hz.1 i)
      have hhi : z i ≤ z₀ i + η := le_trans (hz.2 i) (min_le_right L_y _)
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hclose := hr hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hvol_pos : 0 < volume.real (Set.Icc a b) := by
    rw [measureReal_def, Real.volume_Icc_pi_toReal hab_le]
    exact Finset.prod_pos fun i _ ↦ lt_of_lt_of_le hη_pos (hab_len i)
  have hfin_ab : Fact (volume (Set.Icc a b) < ⊤) := ⟨by
    rw [Real.volume_Icc_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top⟩
  have hint_ab_pos : 0 < ∫ z in Set.Icc a b, G z := by
    have hlow : ∫ _ in Set.Icc a b, (G z₀ / 2) ≤ ∫ z in Set.Icc a b, G z :=
      setIntegral_mono_on (integrable_const _)
        (hG_cont.continuousOn.integrableOn_compact isCompact_Icc)
        isClosed_Icc.measurableSet hG_sub
    rw [setIntegral_const, smul_eq_mul] at hlow
    exact lt_of_lt_of_le (mul_pos hvol_pos (half_pos hpos)) hlow
  have hint_le : ∫ z in Set.Icc a b, G z ≤ ∫ z in Set.Icc (0 : Fin d → ℝ) (fun _ ↦ L_y), G z :=
    setIntegral_mono_set
      (hG_cont.continuousOn.integrableOn_compact isCompact_Icc)
      (ae_of_all _ fun z ↦ hg_nonneg _)
      (Filter.Eventually.of_forall hab_sub)
  linarith

/-! #### Periodic Integration by Parts on $[0, L_y]^d$ -/

/-- **Periodic derivative cancellation**: for any spatially $L_y$-periodic $C^1$ function
$f : \mathbb{R}^d \to \mathbb{R}$ ($L_y \ge 0$), $\langle \partial_{y_i} f \rangle_{\mathbf{y}} =
0$. -/
theorem spatialCellAvg_partialDeriv_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y) (i : Fin d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsSpatiallyPeriodic L_y f)
    (hf : ContDiff ℝ 1 f) :
    spatialCellAvg L_y (partialDeriv i f) = 0 := by
  cases d with
  | zero => exact i.elim0
  | succ n =>
    let eL : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      EuclideanSpace.equiv (Fin (n + 1)) ℝ
    let a : Fin (n + 1) → ℝ := 0
    let b : Fin (n + 1) → ℝ := fun _ ↦ L_y
    have hab : ∀ k, a k ≤ b k := fun _ ↦ hLy
    let F : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
      fun k y ↦ if k = i then f (eL.symm y) else 0
    let F' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
      fun k y ↦
        if k = i then fderiv ℝ f (eL.symm y) ∘L eL.symm.toContinuousLinearMap else 0
    have hsum_eq : ∀ y : Fin (n + 1) → ℝ,
        (∑ k : Fin (n + 1), F' k y (Pi.single k 1)) = partialDeriv i f (eL.symm y) := by
      intro y
      rw [Finset.sum_eq_single i]
      · simp only [F', ite_true, ContinuousLinearMap.comp_apply, partialDeriv_apply]
        rfl
      · intro k _ hki
        simp [F', hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [spatialCellAvg_apply, Set.pi_univ_Icc]
    have hint_eq : (∫ y in Set.Icc a b, partialDeriv i f ((WithLp.equiv 2 _).symm y)) =
        ∫ y in Set.Icc a b, ∑ k : Fin (n + 1), F' k y (Pi.single k 1) := by
      refine setIntegral_congr_fun isClosed_Icc.measurableSet fun y _ ↦ ?_
      exact (hsum_eq y).symm
    change (L_y ^ (n + 1))⁻¹ *
        ∫ y in Set.Icc a b, partialDeriv i f ((WithLp.equiv 2 _).symm y) = 0
    rw [hint_eq]
    have hdiv := integral_divergence_of_hasFDerivAt_off_countable' a b hab F F' ∅
      countable_empty
      (fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [F, ite_true]
          exact (hf.continuous.comp eL.symm.continuous).continuousOn
        · simp only [F, hk, ite_false]; exact continuousOn_const)
      (fun y _ k ↦ by
        by_cases hk : k = i
        · subst hk; simp only [F, F', ite_true]
          exact (hf.differentiable one_ne_zero (eL.symm y)).hasFDerivAt.comp y
            eL.symm.hasFDerivAt
        · simp only [F, F', hk, ite_false]; exact hasFDerivAt_const (0 : ℝ) y)
      (by
        have hcont_pd : Continuous (fun y ↦ ∑ k : Fin (n + 1), F' k y (Pi.single k 1)) := by
          simp_rw [hsum_eq]
          exact (hf.partialDeriv (m := 0) le_rfl i).continuous.comp eL.symm.continuous
        exact hcont_pd.continuousOn.integrableOn_compact isCompact_Icc)
    rw [hdiv]
    have hfaces : (∑ k : Fin (n + 1),
          ((∫ z in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), F k (k.insertNth (b k) z)) -
            ∫ z in Set.Icc (a ∘ k.succAbove) (b ∘ k.succAbove), F k (k.insertNth (a k) z))) =
        0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i
      · subst hk
        have hper_face : ∀ z : Fin n → ℝ,
            F k (k.insertNth (b k) z) = F k (k.insertNth (a k) z) := by
          intro z
          simp only [F, ite_true, a, b, Pi.zero_apply]
          have hshift : eL.symm (Fin.insertNth (α := fun _ ↦ ℝ) k L_y z) =
              eL.symm (Fin.insertNth (α := fun _ ↦ ℝ) k 0 z) +
                L_y • EuclideanSpace.single k 1 := by
            ext m
            by_cases hmk : m = k
            · subst hmk
              change Fin.insertNth (α := fun _ ↦ ℝ) m L_y z m =
                Fin.insertNth (α := fun _ ↦ ℝ) m 0 z m + L_y * (EuclideanSpace.single m 1 m)
              rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
              simp
            · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hmk
              change Fin.insertNth (α := fun _ ↦ ℝ) k L_y z (k.succAbove q) =
                Fin.insertNth (α := fun _ ↦ ℝ) k 0 z (k.succAbove q) +
                  L_y * (EuclideanSpace.single k 1 (k.succAbove q))
              rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
              simp [hmk]
          rw [hshift, isSpatiallyPeriodic_iff.mp hf_per _ k]
        simp_rw [hper_face, sub_self]
      · simp [F, hk]
    rw [hfaces, mul_zero]

/-- **Periodic divergence theorem**: the spatial cell average of `spatialDiv u` vanishes for any
spatially $L_y$-periodic $C^1$ vector field $u$. -/
theorem spatialCellAvg_spatialDiv_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_per : IsSpatiallyPeriodic L_y u) (hu : ContDiff ℝ 1 u) :
    spatialCellAvg L_y (spatialDiv u) = 0 := by
  have hdiv_eq : spatialDiv u = fun y ↦ ∑ i : Fin d, partialDeriv i (fun z ↦ u z i) y := by
    ext y; exact spatialDiv_apply u y
  have hui_cd : ∀ i : Fin d, ContDiff ℝ 1 (fun z ↦ u z i) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu
  have hui_per : ∀ i : Fin d, IsSpatiallyPeriodic L_y (fun z ↦ u z i) := fun i ↦ by
    rw [isSpatiallyPeriodic_iff]
    exact fun y j ↦ congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
      (isSpatiallyPeriodic_iff.mp hu_per y j)
  rw [hdiv_eq, spatialCellAvg_sum Finset.univ L_y
    (fun i _ ↦ ((hui_cd i).partialDeriv (m := 0) le_rfl i).continuous)]
  exact Finset.sum_eq_zero fun i _ ↦
    spatialCellAvg_partialDeriv_eq_zero hLy i (hui_per i) (hui_cd i)

/-- **Periodic Laplacian cancellation**: $\langle \Delta f \rangle_{\mathbf{y}} = 0$ for any
spatially $L_y$-periodic $C^2$ scalar field $f$. -/
theorem spatialCellAvg_laplacian_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_per : IsSpatiallyPeriodic L_y f)
    (hf : ContDiff ℝ 2 f) :
    spatialCellAvg L_y (Δ f) = 0 := by
  have hgrad_cd : ContDiff ℝ 1 (spatialGrad f) := by
    have heq : spatialGrad f = fun y ↦
        (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ partialDeriv i f y) := by
      ext y i; simp [spatialGrad_apply]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ hf.partialDeriv (m := 1) le_rfl i)
  have hΔ : Δ f = spatialDiv (spatialGrad f) := by
    ext y; exact (spatialDiv_spatialGrad (hf.contDiffAt)).symm
  rw [hΔ]
  exact spatialCellAvg_spatialDiv_eq_zero hLy hf_per.spatialGrad hgrad_cd

/-- **Periodic divergence-free advection cancellation**: if $\mathbf{v}$ is $C^1$, spatially
$L_y$-periodic, and divergence-free ($\nabla_{\mathbf{y}} \cdot \mathbf{v} = 0$), then
$\langle (\mathbf{v} \cdot \nabla_{\mathbf{y}}) f \rangle_{\mathbf{y}} = 0$ for every spatially
$L_y$-periodic $C^1$ scalar field $f$. -/
theorem spatialCellAvg_advectionOp_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_per : IsSpatiallyPeriodic L_y v) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ y, spatialDiv v y = 0)
    (hf_per : IsSpatiallyPeriodic L_y f) (hf : ContDiff ℝ 1 f) :
    spatialCellAvg L_y (advectionOp v f) = 0 := by
  have h_eq : advectionOp v f = spatialDiv (fun y ↦ f y • v y) := by
    ext y
    rw [spatialDiv_smul (hf.differentiable one_ne_zero y) (hv.differentiable one_ne_zero y),
      hdiv y, mul_zero, add_zero, advectionOp_apply, real_inner_comm]
  rw [h_eq]
  exact spatialCellAvg_spatialDiv_eq_zero hLy (hf_per.smul hv_per) (hf.smul hv)

/-- **$O(\epsilon^{-1})$ cell-problem solvability (spatial slice)**: for any $C^1$ spatially
$L_y$-periodic divergence-free velocity field $\mathbf{v}$, every component of the self-advection
$(\mathbf{v} \cdot \nabla_{\mathbf{y}}) v_i$ has zero spatial cell average. -/
theorem spatialCellAvg_selfAdvection_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv_per : IsSpatiallyPeriodic L_y v) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ y, spatialDiv v y = 0) (i : Fin d) :
    spatialCellAvg L_y (advectionOp v (fun y ↦ v y i)) = 0 := by
  have hvi_per : IsSpatiallyPeriodic L_y (fun y ↦ v y i) := by
    rw [isSpatiallyPeriodic_iff]
    exact fun y j ↦ congrArg (fun w : EuclideanSpace ℝ (Fin d) ↦ w i)
      (isSpatiallyPeriodic_iff.mp hv_per y j)
  exact spatialCellAvg_advectionOp_eq_zero hLy hv_per hv hdiv hvi_per
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv)

/-- **$O(\epsilon^{-1})$ cell-problem solvability (space-time cell average, Section 6.1, line
530)**: $\langle (\mathbf{v}(\mathbf{y}, \tau) \cdot \nabla_{\mathbf{y}})
v_i(\mathbf{y}, \tau)\rangle_{\mathbf{y}, \tau} = 0$ for every spatially $L_y$-periodic
divergence-free velocity field $\mathbf{v}$. -/
theorem spaceTimeCellAvg_selfAdvection_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y) (L_τ : ℝ)
    {v : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    (hv_per : ∀ τ, IsSpatiallyPeriodic L_y (fun y ↦ v y τ))
    (hv : ∀ τ, ContDiff ℝ 1 (fun y ↦ v y τ))
    (hdiv : ∀ y τ, spatialDiv (fun z ↦ v z τ) y = 0) (i : Fin d) :
    spaceTimeCellAvg L_y L_τ
      (fun y τ ↦ advectionOp (fun z ↦ v z τ) (fun z ↦ v z τ i) y) = 0 := by
  rw [spaceTimeCellAvg_apply]
  simp_rw [spatialCellAvg_selfAdvection_eq_zero hLy (hv_per _) (hv _) (fun y ↦ hdiv y _) i]
  simp

/-- **Periodic Green's first identity**: for spatially $L_y$-periodic $f \in C^1$ and $g \in C^2$,
$\langle f \Delta g \rangle_{\mathbf{y}} = -\langle \langle \nabla f, \nabla g \rangle
\rangle_{\mathbf{y}}$. -/
theorem spatialCellAvg_mul_laplacian_eq_neg_inner_spatialGrad {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic L_y f) (hf : ContDiff ℝ 1 f)
    (hg_per : IsSpatiallyPeriodic L_y g) (hg : ContDiff ℝ 2 g) :
    spatialCellAvg L_y (fun y ↦ f y * (Δ g) y) =
      -spatialCellAvg L_y (fun y ↦ ⟪spatialGrad f y, spatialGrad g y⟫_ℝ) := by
  have hgrad_g_cd : ContDiff ℝ 1 (spatialGrad g) := by
    have heq : spatialGrad g = fun y ↦
        (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ partialDeriv i g y) := by
      ext y i; simp [spatialGrad_apply]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ hg.partialDeriv (m := 1) le_rfl i)
  have hgrad_f_cont : Continuous (spatialGrad f) := by
    have heq : spatialGrad f = fun y ↦
        (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ partialDeriv i f y) := by
      ext y i; simp [spatialGrad_apply]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (hf.partialDeriv (m := 0) le_rfl i).continuous)
  have hΔg_cont : Continuous (fun y ↦ (Δ g) y) := by
    have heq : (fun y ↦ (Δ g) y) = fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i g) y := by
      ext y; exact laplacian_eq_sum_partialDeriv_of_contDiffAt hg.contDiffAt
    rw [heq]
    exact continuous_sum_aux Finset.univ fun i _ ↦
      ((hg.partialDeriv (m := 1) le_rfl i).partialDeriv (m := 0) le_rfl i).continuous
  have hdiv_prod : ∀ y, spatialDiv (fun z ↦ f z • spatialGrad g z) y =
      f y * (Δ g) y + ⟪spatialGrad f y, spatialGrad g y⟫_ℝ := by
    intro y
    rw [spatialDiv_smul (hf.differentiable one_ne_zero y)
      (hgrad_g_cd.differentiable one_ne_zero y), spatialDiv_spatialGrad hg.contDiffAt,
      real_inner_comm]
    ring
  have hzero := spatialCellAvg_spatialDiv_eq_zero hLy (hf_per.smul hg_per.spatialGrad)
    (hf.smul hgrad_g_cd)
  have hfn : spatialDiv (fun z ↦ f z • spatialGrad g z) =
      fun y ↦ f y * (Δ g) y + ⟪spatialGrad f y, spatialGrad g y⟫_ℝ := funext hdiv_prod
  have hmul_cont : Continuous (fun y ↦ f y * (Δ g) y) :=
    continuous_mul.comp (hf.continuous.prodMk hΔg_cont)
  have hinn_cont : Continuous (fun y ↦ ⟪spatialGrad f y, spatialGrad g y⟫_ℝ) :=
    Continuous.inner hgrad_f_cont hgrad_g_cd.continuous
  have hadd := spatialCellAvg_add L_y hmul_cont hinn_cont
  rw [hfn, hadd] at hzero
  linarith

/-- Self-energy specialization of periodic Green's first identity:
$\langle f \Delta f \rangle_{\mathbf{y}} =
-\langle \lVert \nabla f \rVert^2 \rangle_{\mathbf{y}}$. -/
theorem spatialCellAvg_mul_laplacian_eq_neg_norm_spatialGrad_sq {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_per : IsSpatiallyPeriodic L_y f) (hf : ContDiff ℝ 2 f) :
    spatialCellAvg L_y (fun y ↦ f y * (Δ f) y) =
      -spatialCellAvg L_y (fun y ↦ ‖spatialGrad f y‖ ^ 2) := by
  rw [spatialCellAvg_mul_laplacian_eq_neg_inner_spatialGrad hLy hf_per
    (hf.of_le (by norm_num)) hf_per hf]
  simp_rw [real_inner_self_eq_norm_sq]

/-- **Skew-symmetry of divergence-free periodic advection**:
$\langle f (\mathbf{v} \cdot \nabla) g \rangle_{\mathbf{y}} =
-\langle ((\mathbf{v} \cdot \nabla) f) g \rangle_{\mathbf{y}}$. -/
theorem spatialCellAvg_mul_advectionOp_eq_neg {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_per : IsSpatiallyPeriodic L_y v) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ y, spatialDiv v y = 0)
    (hf_per : IsSpatiallyPeriodic L_y f) (hf : ContDiff ℝ 1 f)
    (hg_per : IsSpatiallyPeriodic L_y g) (hg : ContDiff ℝ 1 g) :
    spatialCellAvg L_y (fun y ↦ f y * advectionOp v g y) =
      -spatialCellAvg L_y (fun y ↦ advectionOp v f y * g y) := by
  have hcont_adv : ∀ {u : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiff ℝ 1 u →
      Continuous (advectionOp v u) := by
    intro u hu
    have heq : advectionOp v u = fun y ↦ ∑ i : Fin d, v y i * partialDeriv i u y := by
      ext y; exact advectionOp_eq_sum_partialDeriv v u y
    rw [heq]
    exact continuous_sum_aux Finset.univ fun i _ ↦
      continuous_mul.comp (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hv.continuous).prodMk
        (hu.partialDeriv (m := 0) le_rfl i).continuous)
  have hzero := spatialCellAvg_advectionOp_eq_zero hLy hv_per hv hdiv
    (hf_per.mul hg_per) (hf.mul hg)
  have hleib : advectionOp v (fun y ↦ f y * g y) =
      fun y ↦ advectionOp v f y * g y + f y * advectionOp v g y := by
    ext y
    exact advectionOp_mul v (hf.differentiable one_ne_zero y) (hg.differentiable one_ne_zero y)
  have hm1 : Continuous (fun y ↦ advectionOp v f y * g y) :=
    continuous_mul.comp ((hcont_adv hf).prodMk hg.continuous)
  have hm2 : Continuous (fun y ↦ f y * advectionOp v g y) :=
    continuous_mul.comp (hf.continuous.prodMk (hcont_adv hg))
  have hadd := spatialCellAvg_add L_y hm1 hm2
  rw [hleib, hadd] at hzero
  linarith

/-- Self-orthogonality of divergence-free periodic advection:
$\langle f (\mathbf{v} \cdot \nabla) f \rangle_{\mathbf{y}} = 0$. -/
theorem spatialCellAvg_mul_advectionOp_self_eq_zero {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_per : IsSpatiallyPeriodic L_y v) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ y, spatialDiv v y = 0)
    (hf_per : IsSpatiallyPeriodic L_y f) (hf : ContDiff ℝ 1 f) :
    spatialCellAvg L_y (fun y ↦ f y * advectionOp v f y) = 0 := by
  have h := spatialCellAvg_mul_advectionOp_eq_neg hLy hv_per hv hdiv hf_per hf hf_per hf
  have hcomm : (fun y ↦ advectionOp v f y * f y) = fun y ↦ f y * advectionOp v f y := by
    ext y; ring
  rw [hcomm] at h
  linarith

/-- **Negative semi-definiteness of iterated divergence-free advection**:
$\langle f (\mathbf{v} \cdot \nabla)^2 f \rangle_{\mathbf{y}} =
-\langle ((\mathbf{v} \cdot \nabla) f)^2 \rangle_{\mathbf{y}}$. -/
theorem spatialCellAvg_mul_advectionOp_self_eq_neg_sq {d : ℕ} {L_y : ℝ} (hLy : 0 ≤ L_y)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_per : IsSpatiallyPeriodic L_y v) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ y, spatialDiv v y = 0)
    (hf_per : IsSpatiallyPeriodic L_y f) (hf : ContDiff ℝ 2 f) :
    spatialCellAvg L_y (fun y ↦ f y * advectionOp v (advectionOp v f) y) =
      -spatialCellAvg L_y (fun y ↦ (advectionOp v f y) ^ 2) := by
  have hadv_cd1 : ContDiff ℝ 1 (advectionOp v f) := by
    have heq : advectionOp v f = fun y ↦ ∑ i : Fin d, v y i * partialDeriv i f y := by
      ext y; exact advectionOp_eq_sum_partialDeriv v f y
    rw [heq]
    exact ContDiff.sum fun i _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).mul
        (hf.partialDeriv (m := 1) le_rfl i)
  rw [spatialCellAvg_mul_advectionOp_eq_neg hLy hv_per hv hdiv hf_per
    (hf.of_le (by norm_num)) (hv_per.advectionOp hf_per) hadv_cd1]
  simp_rw [sq]

end PeriodicCellAverage

end Papers.arxiv_2202_11223
