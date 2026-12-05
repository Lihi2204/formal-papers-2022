module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Ernö Csetnek, Mikhail A.
   Karapetyants, "A fast continuous time approach for non-smooth convex optimization with time
   scaling and Tikhonov regularization", arXiv:2207.12023, https://arxiv.org/abs/2207.12023.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BestApproximation
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import PaperLib.Analysis.Variational.DirectMethod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Core Definitions and Parameter Hypotheses for `arxiv-2207.12023`

Foundational mathematical definitions for Csetnek–Karapetyants (`arXiv:2207.12023`): the
minimizer set and minimal-norm minimizer of a proper lower semicontinuous convex functional on a
real Hilbert space, the Moreau envelope gradient and Tikhonov-regularized minimizer, strong global
solutions of the inertial dynamics with Hessian damping, time scaling, and Tikhonov regularization,
the Lyapunov energy functionals `energyQ`, `energyPQ`, and `psiQ`, and the named asymptotic
hypotheses from Sections 2–4.

## Main declarations

* `Papers.arxiv_2207_12023.argminSet`, `Papers.arxiv_2207_12023.optimalValue`,
  `Papers.arxiv_2207_12023.minNormMinimizer`: global minimizers, optimal value, and
  minimal-norm minimizer `x^* = proj_{argmin Φ}(0)`.
* `Papers.arxiv_2207_12023.moreauGrad`, `Papers.arxiv_2207_12023.tikhonovPhi`,
  `Papers.arxiv_2207_12023.tikhonovMinimizer`: gradient of the Moreau envelope and the
  Tikhonov-regularized approximation `x_{ε,λ}`.
* `Papers.arxiv_2207_12023.IsStrongGlobalSolution`: strong global solutions of the second-order
  dynamical system with Cauchy initial conditions.
* `Papers.arxiv_2207_12023.energyQ`, `Papers.arxiv_2207_12023.energyPQ`,
  `Papers.arxiv_2207_12023.psiQ`: Lyapunov energy functionals.
* `Papers.arxiv_2207_12023.condA0`, `condA6_0`, `condA9`, `condIntT`, `condTbt`, `condA6`,
  `condIntT0`, `condA10`, `condA2`, `condA3`, `condA5`, `condA2_2`, `condA3_3`, `condA5_5`:
  named parameter hypotheses from Sections 2–4.

## Source correspondence

* `...tex` (`arXiv:2207.12023`):
  * Section 1 (`\eqref{Syst}`): `IsStrongGlobalSolution`, `argminSet`, `optimalValue`.
  * Section 2 (`\eqref{Morprox}`, `\eqref{FOOC}`, `\eqref{A_0}`, `\eqref{T_0}`):
    `moreauGrad`, `tikhonovPhi`, `tikhonovMinimizer`, `minNormMinimizer`, `condA0`.
  * Section 3 (`\eqref{Energy_0}`, `\eqref{A_6_0}`–`\eqref{A_6}`, Theorem `Th_1` `\psi`):
    `energyQ`, `psiQ`, `condA6_0`, `condA9`, `condIntT`, `condTbt`, `condA6`.
  * Section 4 (`\eqref{integrability_T_0}`, `\eqref{Energy}`, `\eqref{A_10}`–`\eqref{A_5}`,
    `\eqref{A_2_2}`–`\eqref{A_5_5}`): `energyPQ`, `condIntT0`, `condA10`, `condA2`, `condA3`,
    `condA5`, `condA2_2`, `condA3_3`, `condA5_5`.

## Formalization Notes

* Section 1 states `\alpha, \beta, t_0 > 0`, whereas Section 2 (first-order system for `\beta = 0`)
  and Section 5 (`d = 1`) include `\beta = 0`; definitions allow `0 ≤ β`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2207_12023

section ObjectiveBasic

variable {H : Type*}

/-- The set `argmin Φ` of global minimizers of `Φ : H → EReal`. -/
@[expose] noncomputable def argminSet (Φ : H → EReal) : Set H :=
  {x : H | IsMinOn Φ Set.univ x}

theorem argminSet_def (Φ : H → EReal) :
    argminSet Φ = {x : H | IsMinOn Φ Set.univ x} := rfl

@[simp, grind =]
theorem mem_argminSet_iff {Φ : H → EReal} {x : H} :
    x ∈ argminSet Φ ↔ ∀ z : H, Φ x ≤ Φ z := by
  simp only [argminSet, Set.mem_ofPred_eq, isMinOn_univ_iff]

/-- The real-valued optimal objective value `Φ^* = inf_{x ∈ H} Φ(x)`. -/
@[expose] noncomputable def optimalValue (Φ : H → EReal) : ℝ :=
  (⨅ x : H, Φ x).toReal

theorem optimalValue_def (Φ : H → EReal) :
    optimalValue Φ = (⨅ x : H, Φ x).toReal := rfl

/-- When `Φ` is proper and attains a minimum, `optimalValue Φ` coerces back to `Φ x` at any
minimizer `x ∈ argminSet Φ`, and to `⨅ y, Φ y`. -/
theorem coe_optimalValue_eq_apply {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    {x : H} (hx : x ∈ argminSet Φ) :
    (optimalValue Φ : EReal) = Φ x := by
  have hmin := mem_argminSet_iff.mp hx
  have hinf : (⨅ y : H, Φ y) = Φ x := le_antisymm (iInf_le Φ x) (le_iInf hmin)
  obtain ⟨z₀, hz₀⟩ := hΦ.exists_ne_top
  have htop : Φ x ≠ ⊤ := ne_top_of_le_ne_top hz₀ (hmin z₀)
  rw [optimalValue_def, hinf, EReal.coe_toReal htop (hΦ.ne_bot x)]

theorem optimalValue_le_toReal_of_ne_top {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hne : (argminSet Φ).Nonempty) {y : H} (hy : Φ y ≠ ⊤) :
    optimalValue Φ ≤ (Φ y).toReal := by
  obtain ⟨x, hx⟩ := hne
  rw [← EReal.coe_le_coe_iff, coe_optimalValue_eq_apply hΦ hx, EReal.coe_toReal hy (hΦ.ne_bot y)]
  exact mem_argminSet_iff.mp hx y

end ObjectiveBasic

section Objective

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem optimalValue_le_moreauEnvelope {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {τ : ℝ} (hτ : 0 < τ) (x : H) :
    optimalValue Φ ≤ TauCeti.moreauEnvelope Φ τ.toNNReal x := by
  have hτ' : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hτ' x]
  have hle := optimalValue_le_toReal_of_ne_top hΦ hne
    (TauCeti.apply_proximalMap_ne_top hΦ hconv hlsc hτ' x)
  linarith [div_nonneg (sq_nonneg ‖x - TauCeti.proximalMap Φ τ.toNNReal x‖)
    (mul_nonneg two_pos.le (NNReal.coe_nonneg τ.toNNReal))]

theorem moreauEnvelope_min_eq_optimalValue {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {x : H} (hx : x ∈ argminSet Φ) {τ : ℝ} (hτ : 0 < τ) :
    TauCeti.moreauEnvelope Φ τ.toNNReal x = optimalValue Φ := by
  have hτ' : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  have hfix : TauCeti.proximalMap Φ τ.toNNReal x = x :=
    (TauCeti.proximalMap_eq_self_iff_forall_le hΦ hconv hlsc hτ' x).mpr (mem_argminSet_iff.mp hx)
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hτ' x, hfix, sub_self, norm_zero,
    sq, mul_zero, zero_div, add_zero, ← coe_optimalValue_eq_apply hΦ hx, EReal.toReal_coe]

/-- For a proper, convex-epigraph, lower semicontinuous functional `Φ` with nonempty minimizer
set, `argminSet Φ` is closed, convex, nonempty, and hence a Chebyshev set in `H`. -/
theorem isChebyshev_argminSet {Φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) :
    NormedSpace.IsChebyshev (argminSet Φ) := by
  have hcl : IsClosed (argminSet Φ) := by
    simpa only [argminSet, Set.mem_univ, true_and] using
      TauCeti.isClosed_setOf_isMinOn isClosed_univ (hlsc.lowerSemicontinuousOn Set.univ)
  have hcv : Convex ℝ (argminSet Φ) := by
    simpa only [argminSet, Set.mem_univ, true_and] using
      TauCeti.convex_setOf_isMinOn convex_univ hconv
  exact NormedSpace.isChebyshev_of_surjective_inclusionInDoubleDual
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hne hcl hcv

/-- The minimal-norm global minimizer `x^* = proj_{argmin Φ}(0)`. -/
@[expose] noncomputable def minNormMinimizer {Φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) : H :=
  NormedSpace.chebyshevProj (isChebyshev_argminSet hconv hlsc hne) 0

theorem minNormMinimizer_def {Φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) :
    minNormMinimizer hconv hlsc hne =
      NormedSpace.chebyshevProj (isChebyshev_argminSet hconv hlsc hne) 0 := rfl

theorem minNormMinimizer_mem_argminSet {Φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) :
    minNormMinimizer hconv hlsc hne ∈ argminSet Φ :=
  NormedSpace.chebyshevProj_mem (isChebyshev_argminSet hconv hlsc hne) 0

theorem norm_minNormMinimizer_le {Φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {z : H} (hz : z ∈ argminSet Φ) :
    ‖minNormMinimizer hconv hlsc hne‖ ≤ ‖z‖ := by
  simpa only [minNormMinimizer_def, zero_sub, norm_neg] using
    NormedSpace.norm_sub_chebyshevProj_le (isChebyshev_argminSet hconv hlsc hne) 0 hz

theorem eq_minNormMinimizer_of_mem_argminSet_of_norm_le {Φ : H → EReal}
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hne : (argminSet Φ).Nonempty) {y : H} (hy : y ∈ argminSet Φ)
    (hnorm : ‖y‖ ≤ ‖minNormMinimizer hconv hlsc hne‖) :
    y = minNormMinimizer hconv hlsc hne :=
  (NormedSpace.eq_chebyshevProj_iff_forall_norm_sub_le
    (isChebyshev_argminSet hconv hlsc hne)).mpr
    ⟨hy, fun z hz ↦ by
      simpa only [zero_sub, norm_neg] using
        hnorm.trans (norm_minNormMinimizer_le hconv hlsc hne hz)⟩

end Objective

section MoreauGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Hilbert gradient `∇ Φ_τ(x)` of the Moreau envelope `Φ_τ` at parameter `τ : ℝ`. -/
@[expose] noncomputable def moreauGrad (Φ : H → EReal) (τ : ℝ) (x : H) : H :=
  gradient (TauCeti.moreauEnvelope Φ τ.toNNReal) x

theorem moreauGrad_def (Φ : H → EReal) (τ : ℝ) (x : H) :
    moreauGrad Φ τ x = gradient (TauCeti.moreauEnvelope Φ τ.toNNReal) x := rfl

@[simp, grind =]
theorem moreauGrad_apply (Φ : H → EReal) (τ : ℝ) (x : H) :
    moreauGrad Φ τ x = gradient (TauCeti.moreauEnvelope Φ τ.toNNReal) x := rfl

theorem moreauGrad_eq_smul_sub_proximalMap {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ : ℝ} (hτ : 0 < τ) (x : H) :
    moreauGrad Φ τ x = τ⁻¹ • (x - TauCeti.proximalMap Φ τ.toNNReal x) := by
  have hτ' : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  rw [moreauGrad_apply, TauCeti.gradient_moreauEnvelope hΦ hconv hlsc hτ' x,
    Real.coe_toNNReal τ hτ.le]

theorem moreauGrad_eq_zero_of_mem_argminSet {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ : ℝ} (hτ : 0 < τ) {x : H} (hx : x ∈ argminSet Φ) :
    moreauGrad Φ τ x = 0 := by
  have hτ' : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  have hfix : TauCeti.proximalMap Φ τ.toNNReal x = x :=
    (TauCeti.proximalMap_eq_self_iff_forall_le hΦ hconv hlsc hτ' x).mpr (mem_argminSet_iff.mp hx)
  rw [moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ x, hfix, sub_self, smul_zero]

theorem inner_moreauGrad_sub_nonneg {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ : ℝ} (hτ : 0 < τ) (x y : H) :
    0 ≤ ⟪moreauGrad Φ τ x - moreauGrad Φ τ y, x - y⟫ := by
  have hτ' : (0 : ℝ≥0) < τ.toNNReal := Real.toNNReal_pos.mpr hτ
  rw [moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ x,
    moreauGrad_eq_smul_sub_proximalMap hΦ hconv hlsc hτ y, ← smul_sub, real_inner_smul_left]
  refine mul_nonneg (inv_nonneg.mpr hτ.le) ?_
  exact (sq_nonneg _).trans (TauCeti.norm_sub_proximalMap_sub_sq_le_inner hΦ hconv hlsc hτ' x y)

theorem inner_moreauGrad_argmin_nonneg {Φ : H → EReal} (hΦ : TauCeti.IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {τ : ℝ} (hτ : 0 < τ) (x : H) {xStar : H} (hxStar : xStar ∈ argminSet Φ) :
    0 ≤ ⟪moreauGrad Φ τ x, x - xStar⟫ := by
  simpa only [moreauGrad_eq_zero_of_mem_argminSet hΦ hconv hlsc hτ hxStar, sub_zero] using
    inner_moreauGrad_sub_nonneg hΦ hconv hlsc hτ x xStar

end MoreauGrad

section Tikhonov

variable {H : Type*} [NormedAddCommGroup H]

/-- The Tikhonov-regularized Moreau envelope `φ_{ε,λ}(x) = Φ_λ(x) + (ε / 2) ‖x‖^2`. -/
@[expose] noncomputable def tikhonovPhi (Φ : H → EReal) (lam eps : ℝ) (x : H) : ℝ :=
  TauCeti.moreauEnvelope Φ lam.toNNReal x + (eps / 2) * ‖x‖ ^ 2

theorem tikhonovPhi_def (Φ : H → EReal) (lam eps : ℝ) (x : H) :
    tikhonovPhi Φ lam eps x =
      TauCeti.moreauEnvelope Φ lam.toNNReal x + (eps / 2) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem tikhonovPhi_apply (Φ : H → EReal) (lam eps : ℝ) (x : H) :
    tikhonovPhi Φ lam eps x =
      TauCeti.moreauEnvelope Φ lam.toNNReal x + (eps / 2) * ‖x‖ ^ 2 := rfl

/-- The unique minimizer `x_{ε,λ} = argmin_H (Φ_λ(x) + (ε / 2) ‖x‖^2)` when `λ, ε > 0`,
expressed canonically as `prox_{(1/ε) Φ_λ}(0)`. -/
@[expose] noncomputable def tikhonovMinimizer (Φ : H → EReal) (lam eps : ℝ) : H :=
  TauCeti.proximalMap (fun y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal))
    (1 / eps).toNNReal 0

theorem tikhonovMinimizer_def (Φ : H → EReal) (lam eps : ℝ) :
    tikhonovMinimizer Φ lam eps =
      TauCeti.proximalMap (fun y ↦ (TauCeti.moreauEnvelope Φ lam.toNNReal y : EReal))
        (1 / eps).toNNReal 0 := rfl

end Tikhonov

section DynamicalSystem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong global solution `x : [t₀, ∞) → H` to the second-order dynamical system
`x''(t) + (α / t) x'(t) + β d/dt (∇ Φ_{λ(t)}(x(t))) + b(t) ∇ Φ_{λ(t)}(x(t)) + ε(t) x(t) = 0`
on `[t₀, ∞)` with Cauchy initial conditions `x(t₀) = x₀` and `x'(t₀) = dx₀`.
Here `dx` is continuous on `[t₀, ∞)` with right/two-sided derivative `HasDerivWithinAt x (dx t)
(Ici t₀) t`, both `dx` and `t ↦ ∇ Φ_{λ(t)}(x(t))` are locally absolutely continuous on `[t₀, ∞)`
with locally Bochner-integrable a.e. derivatives `ddx`, `dg` satisfying the ODE a.e. -/
@[expose] def IsStrongGlobalSolution (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (x : ℝ → H) : Prop :=
  x t₀ = x₀ ∧
    ∃ dx : ℝ → H, dx t₀ = dx₀ ∧ ContinuousOn dx (Ici t₀) ∧
      (∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) ∧
      (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval dx c d) ∧
      (∀ c d, t₀ ≤ c → c ≤ d →
        AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d) ∧
      ∃ ddx dg : ℝ → H,
        LocallyIntegrableOn ddx (Ici t₀) ∧
        LocallyIntegrableOn dg (Ici t₀) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt dx (ddx t) t) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) (dg t) t) ∧
        (∀ᵐ t ∂volume.restrict (Ici t₀),
          ddx t + (α / t) • dx t + β • dg t +
            b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0)

theorem isStrongGlobalSolution_def (Φ : H → EReal) (t₀ α β : ℝ) (lam b eps : ℝ → ℝ)
    (x₀ dx₀ : H) (x : ℝ → H) :
    IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x =
      (x t₀ = x₀ ∧
        ∃ dx : ℝ → H, dx t₀ = dx₀ ∧ ContinuousOn dx (Ici t₀) ∧
          (∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) ∧
          (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval dx c d) ∧
          (∀ c d, t₀ ≤ c → c ≤ d →
            AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d) ∧
          ∃ ddx dg : ℝ → H,
            LocallyIntegrableOn ddx (Ici t₀) ∧
            LocallyIntegrableOn dg (Ici t₀) ∧
            (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt dx (ddx t) t) ∧
            (∀ᵐ t ∂volume.restrict (Ici t₀),
              HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) (dg t) t) ∧
            (∀ᵐ t ∂volume.restrict (Ici t₀),
              ddx t + (α / t) • dx t + β • dg t +
                b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0)) := rfl

@[simp]
theorem isStrongGlobalSolution_iff {Φ : H → EReal} {t₀ α β : ℝ} {lam b eps : ℝ → ℝ}
    {x₀ dx₀ : H} {x : ℝ → H} :
    IsStrongGlobalSolution Φ t₀ α β lam b eps x₀ dx₀ x ↔
      x t₀ = x₀ ∧
        ∃ dx : ℝ → H, dx t₀ = dx₀ ∧ ContinuousOn dx (Ici t₀) ∧
          (∀ t ≥ t₀, HasDerivWithinAt x (dx t) (Ici t₀) t) ∧
          (∀ c d, t₀ ≤ c → c ≤ d → AbsolutelyContinuousOnInterval dx c d) ∧
          (∀ c d, t₀ ≤ c → c ≤ d →
            AbsolutelyContinuousOnInterval (fun t ↦ moreauGrad Φ (lam t) (x t)) c d) ∧
          ∃ ddx dg : ℝ → H,
            LocallyIntegrableOn ddx (Ici t₀) ∧
            LocallyIntegrableOn dg (Ici t₀) ∧
            (∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt dx (ddx t) t) ∧
            (∀ᵐ t ∂volume.restrict (Ici t₀),
              HasDerivAt (fun s ↦ moreauGrad Φ (lam s) (x s)) (dg t) t) ∧
            (∀ᵐ t ∂volume.restrict (Ici t₀),
              ddx t + (α / t) • dx t + β • dg t +
                b t • moreauGrad Φ (lam t) (x t) + eps t • x t = 0) := Iff.rfl

end DynamicalSystem

section LyapunovEnergies

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Section 3 Lyapunov energy functional `E_q(t)` evaluated using `x`, velocity `dx`,
Moreau parameter `lam`, scaling `b`, Tikhonov weight `eps`, optimal value `phiStar`, and
minimal-norm minimizer `xStar`. -/
@[expose] noncomputable def energyQ (Φ : H → EReal) (α β q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (xStar : H) (x dx : ℝ → H) (t : ℝ) : ℝ :=
  (t ^ 2 * b t - β * (q + 2 - α) * t) *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
    (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 +
    (1 / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 +
    (q * (α - 1 - q) / 2) * ‖x t - xStar‖ ^ 2

theorem energyQ_def (Φ : H → EReal) (α β q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (xStar : H) (x dx : ℝ → H) (t : ℝ) :
    energyQ Φ α β q phiStar lam b eps xStar x dx t =
      (t ^ 2 * b t - β * (q + 2 - α) * t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 +
        (q * (α - 1 - q) / 2) * ‖x t - xStar‖ ^ 2 := rfl

@[simp, grind =]
theorem energyQ_apply (Φ : H → EReal) (α β q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (xStar : H) (x dx : ℝ → H) (t : ℝ) :
    energyQ Φ α β q phiStar lam b eps xStar x dx t =
      (t ^ 2 * b t - β * (q + 2 - α) * t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 +
        (1 / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 +
        (q * (α - 1 - q) / 2) * ‖x t - xStar‖ ^ 2 := rfl

/-- The Section 3 remainder energy functional `ψ(t)` from Theorem `Th_1`. -/
@[expose] noncomputable def psiQ (Φ : H → EReal) (α β q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (x dx : ℝ → H) (t : ℝ) : ℝ :=
  (t ^ 2 * b t - β * (q + 2 - α) * t) *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
    (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 +
    (t ^ 2 / 2) * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2

theorem psiQ_def (Φ : H → EReal) (α β q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (x dx : ℝ → H) (t : ℝ) :
    psiQ Φ α β q phiStar lam b eps x dx t =
      (t ^ 2 * b t - β * (q + 2 - α) * t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 +
        (t ^ 2 / 2) * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2 := rfl

@[simp, grind =]
theorem psiQ_apply (Φ : H → EReal) (α β q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (x dx : ℝ → H) (t : ℝ) :
    psiQ Φ α β q phiStar lam b eps x dx t =
      (t ^ 2 * b t - β * (q + 2 - α) * t) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (t ^ 2 * eps t / 2) * ‖x t‖ ^ 2 +
        (t ^ 2 / 2) * ‖dx t + β • moreauGrad Φ (lam t) (x t)‖ ^ 2 := rfl

/-- The Section 4 Lyapunov energy functional `E_{p,q}(t)` used for strong convergence. -/
@[expose] noncomputable def energyPQ (Φ : H → EReal) (α β p q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (xStar : H) (x dx : ℝ → H) (t : ℝ) : ℝ :=
  t ^ (p + 1) * (t * b t + β * (α - p - q - 2)) *
      (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
    (eps t * t ^ (p + 2) / 2) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) +
    (t ^ p / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2

theorem energyPQ_def (Φ : H → EReal) (α β p q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (xStar : H) (x dx : ℝ → H) (t : ℝ) :
    energyPQ Φ α β p q phiStar lam b eps xStar x dx t =
      t ^ (p + 1) * (t * b t + β * (α - p - q - 2)) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (eps t * t ^ (p + 2) / 2) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) +
        (t ^ p / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 := rfl

@[simp, grind =]
theorem energyPQ_apply (Φ : H → EReal) (α β p q phiStar : ℝ) (lam b eps : ℝ → ℝ)
    (xStar : H) (x dx : ℝ → H) (t : ℝ) :
    energyPQ Φ α β p q phiStar lam b eps xStar x dx t =
      t ^ (p + 1) * (t * b t + β * (α - p - q - 2)) *
          (TauCeti.moreauEnvelope Φ (lam t).toNNReal (x t) - phiStar) +
        (eps t * t ^ (p + 2) / 2) * (‖x t‖ ^ 2 - ‖xStar‖ ^ 2) +
        (t ^ p / 2) * ‖q • (x t - xStar) + t • (dx t + β • moreauGrad Φ (lam t) (x t))‖ ^ 2 := rfl

end LyapunovEnergies

section Conditions

/-- Asymptotic condition `\eqref{A_0}`: `λ(t) ε(t) → 0` as `t → +∞`. -/
@[expose] def condA0 (lam eps : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)

theorem condA0_def (lam eps : ℝ → ℝ) :
    condA0 lam eps = Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0) := rfl

@[simp, grind =]
theorem condA0_iff {lam eps : ℝ → ℝ} :
    condA0 lam eps ↔ Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0) := Iff.rfl

/-- Condition `\eqref{A_6_0}`: `(α - 3) t b(t) - t^2 b'(t) + β (2 - α) ≥ 0` on `[t₀, ∞)`. -/
@[expose] noncomputable def condA6_0 (t₀ α β : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, 0 ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α)

theorem condA6_0_def (t₀ α β : ℝ) (b : ℝ → ℝ) :
    condA6_0 t₀ α β b =
      ∀ t ≥ t₀, 0 ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α) := rfl

@[simp, grind =]
theorem condA6_0_iff {t₀ α β : ℝ} {b : ℝ → ℝ} :
    condA6_0 t₀ α β b ↔
      ∀ t ≥ t₀, 0 ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α) :=
  Iff.rfl

/-- Condition `\eqref{A_9}` with parameter `a`: `2 ε'(t) ≤ -a β ε(t)^2` on `[t₀, ∞)`. -/
@[expose] noncomputable def condA9 (t₀ β a : ℝ) (eps : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, 2 * derivWithin eps (Ici t₀) t ≤ -(a * β * eps t ^ 2)

theorem condA9_def (t₀ β a : ℝ) (eps : ℝ → ℝ) :
    condA9 t₀ β a eps =
      ∀ t ≥ t₀, 2 * derivWithin eps (Ici t₀) t ≤ -(a * β * eps t ^ 2) := rfl

@[simp, grind =]
theorem condA9_iff {t₀ β a : ℝ} {eps : ℝ → ℝ} :
    condA9 t₀ β a eps ↔
      ∀ t ≥ t₀, 2 * derivWithin eps (Ici t₀) t ≤ -(a * β * eps t ^ 2) := Iff.rfl

/-- Condition `\eqref{integrability_T}`: `t ↦ t ε(t)` is integrable on `[t₀, ∞)`. -/
@[expose] def condIntT (t₀ : ℝ) (eps : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ t * eps t) (Ici t₀)

theorem condIntT_def (t₀ : ℝ) (eps : ℝ → ℝ) :
    condIntT t₀ eps = IntegrableOn (fun t ↦ t * eps t) (Ici t₀) := rfl

@[simp, grind =]
theorem condIntT_iff {t₀ : ℝ} {eps : ℝ → ℝ} :
    condIntT t₀ eps ↔ IntegrableOn (fun t ↦ t * eps t) (Ici t₀) := Iff.rfl

/-- Condition `\eqref{tbt}` with parameter `a`: `b(t₀) ≥ β / t₀` and `b(t₀) > 1 / a`. -/
@[expose] def condTbt (t₀ β a : ℝ) (b : ℝ → ℝ) : Prop :=
  β / t₀ ≤ b t₀ ∧ 1 / a < b t₀

theorem condTbt_def (t₀ β a : ℝ) (b : ℝ → ℝ) :
    condTbt t₀ β a b = (β / t₀ ≤ b t₀ ∧ 1 / a < b t₀) := rfl

@[simp, grind =]
theorem condTbt_iff {t₀ β a : ℝ} {b : ℝ → ℝ} :
    condTbt t₀ β a b ↔ β / t₀ ≤ b t₀ ∧ 1 / a < b t₀ := Iff.rfl

/-- Condition `\eqref{A_6}`: `∃ δ ∈ (0, α - 3)` with
`(α - 3) t b(t) - t^2 b'(t) + β (2 - α) ≥ δ t b(t)` on `[t₀, ∞)`. -/
@[expose] noncomputable def condA6 (t₀ α β : ℝ) (b : ℝ → ℝ) : Prop :=
  ∃ δ ∈ Ioo 0 (α - 3),
    ∀ t ≥ t₀, δ * t * b t ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α)

theorem condA6_def (t₀ α β : ℝ) (b : ℝ → ℝ) :
    condA6 t₀ α β b =
      ∃ δ ∈ Ioo 0 (α - 3),
        ∀ t ≥ t₀,
          δ * t * b t ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α) := rfl

@[simp, grind =]
theorem condA6_iff {t₀ α β : ℝ} {b : ℝ → ℝ} :
    condA6 t₀ α β b ↔
      ∃ δ ∈ Ioo 0 (α - 3),
        ∀ t ≥ t₀,
          δ * t * b t ≤ (α - 3) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + β * (2 - α) :=
  Iff.rfl

/-- Condition `\eqref{integrability_T_0}`: `t ↦ ε(t) / (t b(t))` is integrable on `[t₀, ∞)`. -/
@[expose] def condIntT0 (t₀ : ℝ) (b eps : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ eps t / (t * b t)) (Ici t₀)

theorem condIntT0_def (t₀ : ℝ) (b eps : ℝ → ℝ) :
    condIntT0 t₀ b eps = IntegrableOn (fun t ↦ eps t / (t * b t)) (Ici t₀) := rfl

@[simp, grind =]
theorem condIntT0_iff {t₀ : ℝ} {b eps : ℝ → ℝ} :
    condIntT0 t₀ b eps ↔ IntegrableOn (fun t ↦ eps t / (t * b t)) (Ici t₀) := Iff.rfl

/-- Condition `\eqref{A_10}`: `(α / 3 - 1) t b(t) - t^2 b'(t) + α β / 3 ≥ 0` on `[t₀, ∞)`. -/
@[expose] noncomputable def condA10 (t₀ α β : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, 0 ≤ (α / 3 - 1) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + α * β / 3

theorem condA10_def (t₀ α β : ℝ) (b : ℝ → ℝ) :
    condA10 t₀ α β b =
      ∀ t ≥ t₀, 0 ≤ (α / 3 - 1) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + α * β / 3 :=
  rfl

@[simp, grind =]
theorem condA10_iff {t₀ α β : ℝ} {b : ℝ → ℝ} :
    condA10 t₀ α β b ↔
      ∀ t ≥ t₀, 0 ≤ (α / 3 - 1) * t * b t - t ^ 2 * derivWithin b (Ici t₀) t + α * β / 3 :=
  Iff.rfl

/-- Condition `\eqref{A_2}`: `2 α (α - 3) - 9 t^2 ε(t) + 6 α β ≤ 0` on `[t₀, ∞)`. -/
@[expose] def condA2 (t₀ α β : ℝ) (eps : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀, 2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β ≤ 0

theorem condA2_def (t₀ α β : ℝ) (eps : ℝ → ℝ) :
    condA2 t₀ α β eps =
      ∀ t ≥ t₀, 2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β ≤ 0 := rfl

@[simp, grind =]
theorem condA2_iff {t₀ α β : ℝ} {eps : ℝ → ℝ} :
    condA2 t₀ α β eps ↔
      ∀ t ≥ t₀, 2 * α * (α - 3) - 9 * t ^ 2 * eps t + 6 * α * β ≤ 0 := Iff.rfl

/-- Condition `\eqref{A_3}` on `[t₀, ∞)`. -/
@[expose] noncomputable def condA3 (t₀ α β : ℝ) (lam b : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
        9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
      3 * (α + 3) * β ^ 2 + α ^ 2 * β ≤ 0

theorem condA3_def (t₀ α β : ℝ) (lam b : ℝ → ℝ) :
    condA3 t₀ α β lam b =
      ∀ t ≥ t₀,
        18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
            9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
          3 * (α + 3) * β ^ 2 + α ^ 2 * β ≤ 0 := rfl

@[simp, grind =]
theorem condA3_iff {t₀ α β : ℝ} {lam b : ℝ → ℝ} :
    condA3 t₀ α β lam b ↔
      ∀ t ≥ t₀,
        18 * β * t + 9 * β * derivWithin lam (Ici t₀) t -
            9 * t * b t * (derivWithin lam (Ici t₀) t + 2 * β) +
          3 * (α + 3) * β ^ 2 + α ^ 2 * β ≤ 0 := Iff.rfl

/-- Condition `\eqref{A_5}`: `(β / (t^{α/3 + 1} ε(t))) ∫_{t₀}^t s^{α/3 + 1} ε(s)^2 ds → 0`. -/
@[expose] noncomputable def condA5 (t₀ α β : ℝ) (eps : ℝ → ℝ) : Prop :=
  Tendsto
    (fun t ↦ (β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in t₀..t, s ^ (α / 3 + 1) * eps s ^ 2)
    atTop (𝓝 0)

theorem condA5_def (t₀ α β : ℝ) (eps : ℝ → ℝ) :
    condA5 t₀ α β eps =
      Tendsto
        (fun t ↦ (β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in t₀..t, s ^ (α / 3 + 1) * eps s ^ 2)
        atTop (𝓝 0) := rfl

@[simp, grind =]
theorem condA5_iff {t₀ α β : ℝ} {eps : ℝ → ℝ} :
    condA5 t₀ α β eps ↔
      Tendsto
        (fun t ↦ (β / (t ^ (α / 3 + 1) * eps t)) * ∫ s in t₀..t, s ^ (α / 3 + 1) * eps s ^ 2)
        atTop (𝓝 0) := Iff.rfl

/-- Condition `\eqref{A_2_2}` (`α = 3` case): `lim_{t → +∞} t^2 ε(t) = +∞`. -/
@[expose] def condA2_2 (eps : ℝ → ℝ) : Prop :=
  Tendsto (fun t ↦ t ^ 2 * eps t) atTop atTop

theorem condA2_2_def (eps : ℝ → ℝ) :
    condA2_2 eps = Tendsto (fun t ↦ t ^ 2 * eps t) atTop atTop := rfl

@[simp, grind =]
theorem condA2_2_iff {eps : ℝ → ℝ} :
    condA2_2 eps ↔ Tendsto (fun t ↦ t ^ 2 * eps t) atTop atTop := Iff.rfl

/-- Condition `\eqref{A_3_3}` (`α = 3`, constant `b`):
`2 β t + β λ'(t) - b t (λ'(t) + 2 β) + 2 β^2 + β ≤ 0` on `[t₀, ∞)`. -/
@[expose] noncomputable def condA3_3 (t₀ β bVal : ℝ) (lam : ℝ → ℝ) : Prop :=
  ∀ t ≥ t₀,
    2 * β * t + β * derivWithin lam (Ici t₀) t -
        bVal * t * (derivWithin lam (Ici t₀) t + 2 * β) +
      2 * β ^ 2 + β ≤ 0

theorem condA3_3_def (t₀ β bVal : ℝ) (lam : ℝ → ℝ) :
    condA3_3 t₀ β bVal lam =
      ∀ t ≥ t₀,
        2 * β * t + β * derivWithin lam (Ici t₀) t -
            bVal * t * (derivWithin lam (Ici t₀) t + 2 * β) +
          2 * β ^ 2 + β ≤ 0 := rfl

@[simp, grind =]
theorem condA3_3_iff {t₀ β bVal : ℝ} {lam : ℝ → ℝ} :
    condA3_3 t₀ β bVal lam ↔
      ∀ t ≥ t₀,
        2 * β * t + β * derivWithin lam (Ici t₀) t -
            bVal * t * (derivWithin lam (Ici t₀) t + 2 * β) +
          2 * β ^ 2 + β ≤ 0 := Iff.rfl

/-- Condition `\eqref{A_5_5}` (`α = 3` case):
`(β / (t^2 ε(t))) ∫_{t₀}^t s^2 ε(s)^2 ds → 0`. -/
@[expose] noncomputable def condA5_5 (t₀ β : ℝ) (eps : ℝ → ℝ) : Prop :=
  Tendsto
    (fun t ↦ (β / (t ^ 2 * eps t)) * ∫ s in t₀..t, s ^ 2 * eps s ^ 2)
    atTop (𝓝 0)

theorem condA5_5_def (t₀ β : ℝ) (eps : ℝ → ℝ) :
    condA5_5 t₀ β eps =
      Tendsto
        (fun t ↦ (β / (t ^ 2 * eps t)) * ∫ s in t₀..t, s ^ 2 * eps s ^ 2)
        atTop (𝓝 0) := rfl

@[simp, grind =]
theorem condA5_5_iff {t₀ β : ℝ} {eps : ℝ → ℝ} :
    condA5_5 t₀ β eps ↔
      Tendsto
        (fun t ↦ (β / (t ^ 2 * eps t)) * ∫ s in t₀..t, s ^ 2 * eps s ^ 2)
        atTop (𝓝 0) := Iff.rfl

end Conditions

section ScalarRegularity

/-- Every monotone function `f : ℝ → ℝ` on `[t₀, ∞)` satisfies `0 ≤ derivWithin f (Ici t₀) t`
at every `t : ℝ`. -/
theorem monotoneOn_derivWithin_nonneg {f : ℝ → ℝ} {t₀ : ℝ}
    (hmono : MonotoneOn f (Ici t₀)) (t : ℝ) :
    0 ≤ derivWithin f (Ici t₀) t :=
  hmono.derivWithin_nonneg

theorem monotoneOn_hasDerivAt_of_Ioi {f : ℝ → ℝ} {t₀ : ℝ}
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt f (derivWithin f (Ici t₀) t) t :=
  (hdiff t ht.le).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds ht)

theorem monotoneOn_intervalIntegrable_derivWithin {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hmono : MonotoneOn f (Ici t₀))
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t)
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ derivWithin f (Ici t₀) t) volume a b := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht ↦
    (hdiff t (ha.trans ht.1)).continuousWithinAt.mono (fun _ hs ↦ ha.trans hs.1)
  have hd : ∀ t ∈ Ioo a b, HasDerivAt f (derivWithin f (Ici t₀) t) t :=
    fun t ht ↦ monotoneOn_hasDerivAt_of_Ioi hdiff (ha.trans_lt ht.1)
  have hnn : ∀ t ∈ Ioo a b, 0 ≤ derivWithin f (Ici t₀) t :=
    fun t _ ↦ monotoneOn_derivWithin_nonneg hmono t
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact intervalIntegral.integrableOn_deriv_of_nonneg hcont hd hnn

theorem monotoneOn_integral_derivWithin_eq_sub {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hmono : MonotoneOn f (Ici t₀))
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t)
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, derivWithin f (Ici t₀) t) = f b - f a := by
  have hcont : ContinuousOn f (Icc a b) := fun t ht ↦
    (hdiff t (ha.trans ht.1)).continuousWithinAt.mono (fun _ hs ↦ ha.trans hs.1)
  have hd : ∀ t ∈ Ioo a b, HasDerivAt f (derivWithin f (Ici t₀) t) t :=
    fun t ht ↦ monotoneOn_hasDerivAt_of_Ioi hdiff (ha.trans_lt ht.1)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hd
    (monotoneOn_intervalIntegrable_derivWithin hmono hdiff ha hab)

theorem monotoneOn_absolutelyContinuousOnInterval {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hmono : MonotoneOn f (Ici t₀))
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t)
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hint := monotoneOn_intervalIntegrable_derivWithin hmono hdiff ha hab
  have hP := hint.absolutelyContinuousOnInterval_intervalIntegral (c := a)
    (uIcc_of_le hab ▸ left_mem_Icc.mpr hab)
  have heq : Set.EqOn (fun t ↦ f a + ∫ s in a..t, derivWithin f (Ici t₀) s) f (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    dsimp only
    rw [monotoneOn_integral_derivWithin_eq_sub hmono hdiff ha ht.1]
    ring
  exact (((LipschitzWith.const (f a)).lipschitzOnWith.absolutelyContinuousOnInterval).add hP).congr
    heq

theorem monotoneOn_continuousOn_of_differentiableWithinAt {f : ℝ → ℝ} {t₀ : ℝ}
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t) :
    ContinuousOn f (Ici t₀) :=
  fun t ht ↦ (hdiff t ht).continuousWithinAt

theorem monotoneOn_ae_hasDerivAt {f : ℝ → ℝ} {t₀ : ℝ}
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t) :
    ∀ᵐ t ∂volume.restrict (Ici t₀), HasDerivAt f (derivWithin f (Ici t₀) t) t := by
  have hne : ∀ᵐ t : ℝ, t ≠ t₀ := by simp [ae_iff, measure_singleton]
  rw [ae_restrict_iff' measurableSet_Ici]
  filter_upwards [hne] with t ht₀ ht
  exact monotoneOn_hasDerivAt_of_Ioi hdiff (lt_of_le_of_ne ht (Ne.symm ht₀))

theorem antitoneOn_derivWithin_nonpos {f : ℝ → ℝ} {t₀ : ℝ}
    (hanti : AntitoneOn f (Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin f (Ici t₀) t ≤ 0 := by
  have hmono : MonotoneOn (-f) (Ici t₀) := fun x hx y hy hxy ↦ neg_le_neg (hanti hx hy hxy)
  have hneg := monotoneOn_derivWithin_nonneg hmono t
  have hdw : derivWithin (-f) (Ici t₀) t = -derivWithin f (Ici t₀) t := by
    by_cases hdiff : DifferentiableWithinAt ℝ f (Ici t₀) t
    · exact (hdiff.hasDerivWithinAt.neg).derivWithin (uniqueDiffOn_Ici t₀ t ht)
    · have hndiff : ¬ DifferentiableWithinAt ℝ (-f) (Ici t₀) t := fun hn ↦
        hdiff (by simpa only [neg_neg] using hn.neg)
      rw [derivWithin_zero_of_not_differentiableWithinAt hdiff,
        derivWithin_zero_of_not_differentiableWithinAt hndiff, neg_zero]
  linarith

theorem antitoneOn_absolutelyContinuousOnInterval {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hanti : AntitoneOn f (Ici t₀))
    (hdiff : ∀ t ≥ t₀, DifferentiableWithinAt ℝ f (Ici t₀) t)
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval f a b := by
  have hmono : MonotoneOn (-f) (Ici t₀) := fun x hx y hy hxy ↦ neg_le_neg (hanti hx hy hxy)
  have hdiff' : ∀ t ≥ t₀, DifferentiableWithinAt ℝ (-f) (Ici t₀) t :=
    fun t ht ↦ (hdiff t ht).neg
  simpa only [neg_neg] using (monotoneOn_absolutelyContinuousOnInterval hmono hdiff' ha hab).neg

end ScalarRegularity

end Papers.arxiv_2207_12023
