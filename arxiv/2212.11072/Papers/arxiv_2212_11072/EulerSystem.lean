module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuusuke Sugiyama, "Global existence and
   Blow-up for the 1D damped compressible Euler equations with time and space dependent
   perturbation", arXiv:2212.11072v2, https://arxiv.org/abs/2212.11072, DOI:
   https://doi.org/10.1016/j.na.2024.113658. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs
public import Papers.arxiv_2212_11072.Basic
public import Papers.arxiv_2212_11072.Damping

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Damped Euler System, Characteristics, and Weighted Duhamel Laws (`arXiv:2212.11072v2`)

Classical $C^1_b$ slab solutions of the 1D Lagrangian damped compressible Euler system, exact
equivalence with the $2 \times 2$ diagonal Riemann-invariant system, slab-independent forward and
backward characteristic curves, exterior acoustic domains and backward characteristic trapping,
integrating-factor Duhamel identities, and characteristic derivative identities for
`arXiv:2212.11072v2` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2212_11072.perturbedInitU`, `Papers.arxiv_2212_11072.perturbedInitV`,
  `Papers.arxiv_2212_11072.IsClassicalEulerDampedSolOn`,
  `Papers.arxiv_2212_11072.IsSeparatedVacuumEulerSolOn`: perturbed Cauchy data and classical
  non-vacuum and vacuum-separated Euler solutions on $[0, T] \times \mathbb{R}$.
- `Papers.arxiv_2212_11072.eulerDiagSpeed`, `Papers.arxiv_2212_11072.eulerDiagSource`,
  `Papers.arxiv_2212_11072.riemannField`,
  `Papers.arxiv_2212_11072.isClassicalDiagSolOn_riemannField`,
  `Papers.arxiv_2212_11072.isCompactlyEnclosedDiagSolOn_riemannField`,
  `Papers.arxiv_2212_11072.isSeparatedVacuumEulerSolOn_of_isCompactlyEnclosedDiagSolOn`: exact
  two-way correspondence between physical Euler solutions and diagonal Riemann-invariant solutions.
- `Papers.arxiv_2212_11072.charCurvePlus`, `Papers.arxiv_2212_11072.charCurveMinus`,
  `Papers.arxiv_2212_11072.exteriorDomain`, `Papers.arxiv_2212_11072.exteriorDomainPlus`,
  `Papers.arxiv_2212_11072.exteriorDomainMinus`: characteristic trajectories, exterior domains,
  strict spatial monotonicity, and backward characteristic trapping.
- `Papers.arxiv_2212_11072.dampingFactorPlus`, `Papers.arxiv_2212_11072.dampingFactorMinus`,
  `Papers.arxiv_2212_11072.dampingFactorMinus_mul_riemannR`,
  `Papers.arxiv_2212_11072.dampingFactorPlus_mul_riemannS`,
  `Papers.arxiv_2212_11072.deriv_riemannR_space`,
  `Papers.arxiv_2212_11072.deriv_riemannS_space`,
  `Papers.arxiv_2212_11072.hasDerivWithinAt_thetaAux_charCurveMinus`,
  `Papers.arxiv_2212_11072.hasDerivWithinAt_thetaAux_charCurvePlus`: integrating-factor Duhamel
  laws and spatial/characteristic derivative identities.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.11072v2`):
- Lines 97–116 (`\eqref{de0}`, `\eqref{nosin}`): `perturbedInitU`, `perturbedInitV`,
  `IsClassicalEulerDampedSolOn`, `IsSeparatedVacuumEulerSolOn`.
- Lines 147–155, 572–576 & 728–732 (`\eqref{chc}`, `\eqref{fact}`): `charCurvePlus`,
  `charCurveMinus`, `exteriorDomain`, `exteriorDomainPlus`, `exteriorDomainMinus`,
  `charCurvePlus_mem_exteriorDomainPlus_of_mem`, `charCurveMinus_mem_exteriorDomainPlus_of_mem`,
  `charCurvePlus_mem_exteriorDomainMinus_of_mem`, `charCurveMinus_mem_exteriorDomainMinus_of_mem`,
  `charCurvePlus_mem_exteriorDomain_of_mem`, `charCurveMinus_mem_exteriorDomain_of_mem`.
- Lines 577–590 (`\eqref{ww}`, `\eqref{riv}`, `\eqref{siv}`): `eulerDiagSpeed`, `eulerDiagSource`,
  `riemannField`, `isClassicalDiagSolOn_riemannField`,
  `isCompactlyEnclosedDiagSolOn_riemannField`,
  `isSeparatedVacuumEulerSolOn_of_isCompactlyEnclosedDiagSolOn`, `dampingFactorPlus`,
  `dampingFactorMinus`, `dampingFactorMinus_mul_riemannR`, `dampingFactorPlus_mul_riemannS`.
- Lines 607–624 (`\eqref{riex}`, `\eqref{s-1}`): `deriv_riemannR_space`, `deriv_riemannS_space`,
  `hasDerivWithinAt_thetaAux_charCurveMinus`, `hasDerivWithinAt_thetaAux_charCurvePlus`.

## Formalization notes

- Typographical slips in `\eqref{riv}`–`\eqref{siv}` (`main.tex`,
  `v2` lines 585–590): the second integrand writes $e^{\tau/2}\bar{a}(t, x_\pm(\tau))$ instead of
  $e^{\mu_0\tau/2}\bar{a}(\tau, x_\pm(\tau))$, and the left-hand side of `\eqref{siv}` prints
  $s(t, y)$ instead of $s(t, x)$ (refuted in `IdentityCounterexamples.lean` and proved in
  `PerturbedEstimates.lean` for all $\mu_0 \in \mathbb{R}$, with the $\mu_0 = 0$ case in
  `dampingFactorMinus_mul_riemannR` and `dampingFactorPlus_mul_riemannS`).
-/

public section
noncomputable section

namespace Papers.arxiv_2212_11072

open Filter Function intervalIntegral MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Classical Solutions of the Damped Compressible Euler System -/

section EulerSolutions

/-- Perturbed initial specific volume $u_0(x) = 1 + \varepsilon \varphi(x)$ near $u \equiv 1$. -/
def perturbedInitU (ε : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ := 1 + ε * φ x
/-- Perturbed initial fluid velocity $v_0(x) = \varepsilon \psi(x)$ near $v \equiv 0$. -/
def perturbedInitV (ε : ℝ) (ψ : ℝ → ℝ) (x : ℝ) : ℝ := ε * ψ x
/-- Defining equation for `perturbedInitU`. -/
theorem perturbedInitU_def (ε : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    perturbedInitU ε φ x = 1 + ε * φ x := by rfl
/-- Defining equation for `perturbedInitV`. -/
theorem perturbedInitV_def (ε : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    perturbedInitV ε ψ x = ε * ψ x := by rfl
@[simp, grind =] theorem perturbedInitU_apply (ε : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    perturbedInitU ε φ x = 1 + ε * φ x := by rfl
@[simp, grind =] theorem perturbedInitV_apply (ε : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :
    perturbedInitV ε ψ x = ε * ψ x := by rfl

/-- Classical $C^1_b$ non-vacuum solution $(u, v)$ on $[0, T] \times \mathbb{R}$ of the 1D
Lagrangian damped compressible Euler system $u_t - v_x = 0$, $v_t + p(u)_x = -a(t, x) v$ with
initial data $(u_0, v_0)$. -/
def IsClassicalEulerDampedSolOn (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (T : ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  0 ≤ T ∧ ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
    ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
    (∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M ∧ |v t x| ≤ M ∧
      |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ u t y) x| ≤ M ∧
      |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ v t y) x| ≤ M) ∧
    (∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 < u t x) ∧ (∀ x : ℝ, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
    ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∃ ut ux vt vx : ℝ,
      HasDerivWithinAt (fun τ ↦ u τ x) ut (Icc 0 T) t ∧ HasDerivAt (fun y ↦ u t y) ux x ∧
      HasDerivWithinAt (fun τ ↦ v τ x) vt (Icc 0 T) t ∧ HasDerivAt (fun y ↦ v t y) vx x ∧
      ut - vx = 0 ∧ vt + deriv (lagrangianPressure γ) (u t x) * ux = -a t x * v t x

/-- Defining equation for `IsClassicalEulerDampedSolOn`. -/
theorem isClassicalEulerDampedSolOn_def (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (T : ℝ)
    (u v : ℝ → ℝ → ℝ) : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v =
      (0 ≤ T ∧ ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
        ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
        (∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M ∧ |v t x| ≤ M ∧
          |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ u t y) x| ≤ M ∧
          |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ v t y) x| ≤ M) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 < u t x) ∧ (∀ x : ℝ, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∃ ut ux vt vx : ℝ,
          HasDerivWithinAt (fun τ ↦ u τ x) ut (Icc 0 T) t ∧ HasDerivAt (fun y ↦ u t y) ux x ∧
          HasDerivWithinAt (fun τ ↦ v τ x) vt (Icc 0 T) t ∧ HasDerivAt (fun y ↦ v t y) vx x ∧
          ut - vx = 0 ∧ vt + deriv (lagrangianPressure γ) (u t x) * ux = -a t x * v t x) := by rfl

@[simp, grind =] theorem isClassicalEulerDampedSolOn_iff {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ} :
    IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ↔
      0 ≤ T ∧ ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
        ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 T) ∧
        (∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M ∧ |v t x| ≤ M ∧
          |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ u t y) x| ≤ M ∧
          |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ v t y) x| ≤ M) ∧
        (∀ t ∈ Icc 0 T, ∀ x : ℝ, 0 < u t x) ∧ (∀ x : ℝ, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
        ∀ t ∈ Icc 0 T, ∀ x : ℝ, ∃ ut ux vt vx : ℝ,
          HasDerivWithinAt (fun τ ↦ u τ x) ut (Icc 0 T) t ∧ HasDerivAt (fun y ↦ u t y) ux x ∧
          HasDerivWithinAt (fun τ ↦ v τ x) vt (Icc 0 T) t ∧ HasDerivAt (fun y ↦ v t y) vx x ∧
          ut - vx = 0 ∧ vt + deriv (lagrangianPressure γ) (u t x) * ux = -a t x * v t x := by rfl

/-- Classical $C^1_b$ Euler solution uniformly separated away from vacuum
($u(t, x) \ge \delta_1 > 0$ on $[0, T] \times \mathbb{R}$). -/
def IsSeparatedVacuumEulerSolOn (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (T : ℝ)
    (u v : ℝ → ℝ → ℝ) : Prop :=
  IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ∧ ∃ δ₁ > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, δ₁ ≤ u t x
/-- Defining equation for `IsSeparatedVacuumEulerSolOn`. -/
theorem isSeparatedVacuumEulerSolOn_def (γ : ℝ) (a : ℝ → ℝ → ℝ) (u₀ v₀ : ℝ → ℝ) (T : ℝ)
    (u v : ℝ → ℝ → ℝ) : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v =
      (IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ∧
        ∃ δ₁ > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, δ₁ ≤ u t x) := by rfl
@[simp, grind =] theorem isSeparatedVacuumEulerSolOn_iff {γ : ℝ} {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ} :
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v ↔
      IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v ∧
        ∃ δ₁ > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, δ₁ ≤ u t x := by rfl

private lemma derivWithin_Icc_self_zero (f : ℝ → ℝ) (t : ℝ) : derivWithin f (Icc t t) t = 0 := by
  rw [Icc_self]; exact derivWithin_zero_of_not_accPt fun h ↦
    (accPt_iff_frequently.mp h) (Eventually.of_forall fun _ ⟨hne, hy⟩ ↦ hne hy)

private lemma hasDerivWithinAt_slab_time {F : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab t₀ t₁))
    {t : ℝ} (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ F τ x)
      (fderivWithin ℝ (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab t₀ t₁) (t, x) (1, 0))
      (Icc t₀ t₁) t := by
  have hp : (t, x) ∈ DiagonalHyperbolic.spaceTimeSlab t₀ t₁ :=
    DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht
  exact (hF.differentiableOn one_ne_zero (t, x) hp).hasFDerivWithinAt.comp_hasDerivWithinAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x) |>.hasDerivWithinAt (s := Icc t₀ t₁))
    fun _ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ

section EulerSolProjections

variable {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T T₁ T₂ t : ℝ} {u v : ℝ → ℝ → ℝ}

/-- Nonnegativity $0 \le T$ of the slab horizon for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.nonneg
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) : 0 ≤ T := hsol.1
/-- Slab $C^1$ regularity of $u$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.contDiffOn_u
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) :
    ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T) := hsol.2.1
/-- Slab $C^1$ regularity of $v$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.contDiffOn_v
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) :
    ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 T) := hsol.2.2.1
/-- Uniform $C^1_b$ bound extraction for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.exists_bound
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) :
    ∃ M ≥ 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, |u t x| ≤ M ∧ |v t x| ≤ M ∧
      |derivWithin (fun τ ↦ u τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ u t y) x| ≤ M ∧
      |derivWithin (fun τ ↦ v τ x) (Icc 0 T) t| ≤ M ∧ |deriv (fun y ↦ v t y) x| ≤ M :=
  hsol.2.2.2.1
/-- Pointwise strict positivity $u(t, x) > 0$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.u_pos
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    0 < u t x := hsol.2.2.2.2.1 t ht x
/-- Initial-condition identity $u(0, x) = u_0(x)$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.init_u
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (x : ℝ) : u 0 x = u₀ x :=
  (hsol.2.2.2.2.2.1 x).1
/-- Initial-condition identity $v(0, x) = v_0(x)$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.init_v
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (x : ℝ) : v 0 x = v₀ x :=
  (hsol.2.2.2.2.2.1 x).2
/-- Spatial differentiability of $u(t, \cdot)$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.hasDerivAt_u_space
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ u t y) (deriv (fun y ↦ u t y) x) x := by
  obtain ⟨_, ux, _, _, _, hux, _, _, _, _⟩ := hsol.2.2.2.2.2.2 t ht x; rwa [hux.deriv]
/-- Spatial differentiability of $v(t, \cdot)$ for `IsClassicalEulerDampedSolOn`. -/
theorem IsClassicalEulerDampedSolOn.hasDerivAt_v_space
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (fun y ↦ v t y) (deriv (fun y ↦ v t y) x) x := by
  obtain ⟨_, _, _, vx, _, _, _, hvx, _, _⟩ := hsol.2.2.2.2.2.2 t ht x; rwa [hvx.deriv]
/-- Relative time differentiability of $u(\cdot, x)$ on $[0, T]$ when $T > 0$. -/
theorem IsClassicalEulerDampedSolOn.hasDerivWithinAt_u_time
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ u τ x) (derivWithin (fun τ ↦ u τ x) (Icc 0 T) t) (Icc 0 T) t := by
  obtain ⟨ut, _, _, _, hut, _, _, _, _, _⟩ := hsol.2.2.2.2.2.2 t ht x
  rwa [hut.derivWithin (uniqueDiffOn_Icc hT t ht)]
/-- Relative time differentiability of $v(\cdot, x)$ on $[0, T]$ when $T > 0$. -/
theorem IsClassicalEulerDampedSolOn.hasDerivWithinAt_v_time
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ v τ x) (derivWithin (fun τ ↦ v τ x) (Icc 0 T) t) (Icc 0 T) t := by
  obtain ⟨_, _, vt, _, _, _, hvt, _, _, _⟩ := hsol.2.2.2.2.2.2 t ht x
  rwa [hvt.derivWithin (uniqueDiffOn_Icc hT t ht)]
/-- Chain-rule identity matching the conservative pressure gradient $p(u(t, \cdot))_x$ with
$p'(u(t, x)) u_x(t, x)$ for $\gamma \ne 0$ and any $u(t, x) > 0$. -/
theorem hasDerivAt_lagrangianPressure_comp {γ : ℝ} (hγ : γ ≠ 0) {f : ℝ → ℝ} {x fx : ℝ}
    (hu : 0 < f x) (hf : HasDerivAt f fx x) :
    HasDerivAt (fun y ↦ lagrangianPressure γ (f y))
      (deriv (lagrangianPressure γ) (f x) * fx) x := by
  rw [deriv_lagrangianPressure hγ hu]; exact (hasDerivAt_lagrangianPressure hγ hu).comp x hf
/-- Pointwise Euler PDE identities in terms of `derivWithin` and `deriv` when $0 < T$. -/
theorem IsClassicalEulerDampedSolOn.pde_of_pos
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    derivWithin (fun τ ↦ u τ x) (Icc 0 T) t - deriv (fun y ↦ v t y) x = 0 ∧
      derivWithin (fun τ ↦ v τ x) (Icc 0 T) t +
        deriv (lagrangianPressure γ) (u t x) * deriv (fun y ↦ u t y) x = -a t x * v t x := by
  obtain ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, h1, h2⟩ := hsol.2.2.2.2.2.2 t ht x
  rw [hut.derivWithin (uniqueDiffOn_Icc hT t ht), hux.deriv,
    hvt.derivWithin (uniqueDiffOn_Icc hT t ht), hvx.deriv]
  exact ⟨h1, h2⟩
/-- Conservative pressure-gradient form $v_t + p(u)_x = -a(t, x) v$ of the momentum equation when
$0 < T$ and $\gamma \ne 0$. -/
theorem IsClassicalEulerDampedSolOn.pde_pressure_of_pos
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hγ : γ ≠ 0) (hT : 0 < T)
    (ht : t ∈ Icc 0 T) (x : ℝ) :
    derivWithin (fun τ ↦ v τ x) (Icc 0 T) t +
      deriv (fun y ↦ lagrangianPressure γ (u t y)) x = -a t x * v t x := by
  rw [(hasDerivAt_lagrangianPressure_comp hγ (hsol.u_pos ht x)
    (hsol.hasDerivAt_u_space ht x)).deriv]
  exact (hsol.pde_of_pos hT ht x).2
/-- Pointwise Euler PDE identities at interior times $t \in (0, T)$ in terms of `deriv`. -/
theorem IsClassicalEulerDampedSolOn.pde_interior
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (ht : t ∈ Ioo 0 T) (x : ℝ) :
    deriv (fun τ ↦ u τ x) t - deriv (fun y ↦ v t y) x = 0 ∧
      deriv (fun τ ↦ v τ x) t +
        deriv (lagrangianPressure γ) (u t x) * deriv (fun y ↦ u t y) x = -a t x * v t x := by
  obtain ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, h1, h2⟩ :=
    hsol.2.2.2.2.2.2 t (Ioo_subset_Icc_self ht) x
  rw [(hut.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv, hux.deriv,
    (hvt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv, hvx.deriv]
  exact ⟨h1, h2⟩

/-- Restriction of `IsClassicalEulerDampedSolOn` from $[0, T_2]$ to $[0, T_1]$ for
$0 \le T_1 \le T_2$. -/
theorem IsClassicalEulerDampedSolOn.mono
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T₂ u v) (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    IsClassicalEulerDampedSolOn γ a u₀ v₀ T₁ u v := by
  have hsub : Icc 0 T₁ ⊆ Icc 0 T₂ := Icc_subset_Icc_right hT₁₂
  have hslab : DiagonalHyperbolic.spaceTimeSlab 0 T₁ ⊆ DiagonalHyperbolic.spaceTimeSlab 0 T₂ := by
    rw [DiagonalHyperbolic.spaceTimeSlab_def, DiagonalHyperbolic.spaceTimeSlab_def]
    exact prod_mono_left hsub
  obtain ⟨M, hM0, hM⟩ := hsol.exists_bound
  refine ⟨hT₁, hsol.contDiffOn_u.mono hslab, hsol.contDiffOn_v.mono hslab,
    ⟨M, hM0, fun t ht x ↦ ?_⟩, fun t ht x ↦ hsol.u_pos (hsub ht) x, hsol.2.2.2.2.2.1,
    fun t ht x ↦ ?_⟩
  · obtain ⟨hu_b, hv_b, hut_b, hux_b, hvt_b, hvx_b⟩ := hM t (hsub ht) x
    rcases eq_or_lt_of_le hT₁ with rfl | hT₁_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simpa only [derivWithin_Icc_self_zero, abs_zero] using
        ⟨hu_b, hv_b, hM0, hux_b, hM0, hvx_b⟩
    · have hT₂_pos : 0 < T₂ := hT₁_pos.trans_le hT₁₂
      have hu_d := hasDerivWithinAt_slab_time hsol.contDiffOn_u (hsub ht) x
      have hv_d := hasDerivWithinAt_slab_time hsol.contDiffOn_v (hsub ht) x
      rw [(hu_d.mono hsub).derivWithin (uniqueDiffOn_Icc hT₁_pos t ht),
        ← hu_d.derivWithin (uniqueDiffOn_Icc hT₂_pos t (hsub ht)),
        (hv_d.mono hsub).derivWithin (uniqueDiffOn_Icc hT₁_pos t ht),
        ← hv_d.derivWithin (uniqueDiffOn_Icc hT₂_pos t (hsub ht))]
      exact ⟨hu_b, hv_b, hut_b, hux_b, hvt_b, hvx_b⟩
  · obtain ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, h1, h2⟩ := hsol.2.2.2.2.2.2 t (hsub ht) x
    exact ⟨ut, ux, vt, vx, hut.mono hsub, hux, hvt.mono hsub, hvx, h1, h2⟩

/-- Projection from `IsSeparatedVacuumEulerSolOn` to `IsClassicalEulerDampedSolOn`. -/
theorem IsSeparatedVacuumEulerSolOn.isClassicalEulerDampedSolOn
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v := hsol.1
/-- Uniform positive lower bound extraction for `IsSeparatedVacuumEulerSolOn`. -/
theorem IsSeparatedVacuumEulerSolOn.exists_lower_bound
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ∃ δ₁ > 0, ∀ t ∈ Icc 0 T, ∀ x : ℝ, δ₁ ≤ u t x := hsol.2

/-- Compact box enclosure $[\delta_1, M] \times [-M, M]$ for $(u(t, x), v(t, x))$ on
$[0, T] \times \mathbb{R}$ under `IsSeparatedVacuumEulerSolOn`. -/
theorem IsSeparatedVacuumEulerSolOn.exists_box_enclosure
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ∃ δ₁ M : ℝ, 0 < δ₁ ∧ δ₁ ≤ M ∧
      ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ Icc δ₁ M ∧ |v t x| ≤ M := by
  obtain ⟨δ₁, hδ₁, hlo⟩ := hsol.exists_lower_bound
  obtain ⟨M₀, _, hM₀⟩ := hsol.1.exists_bound
  refine ⟨δ₁, max δ₁ M₀, hδ₁, le_max_left _ _, fun t ht x ↦ ?_⟩
  obtain ⟨hu_b, hv_b, _, _, _, _⟩ := hM₀ t ht x
  exact ⟨⟨hlo t ht x, (le_abs_self _).trans (hu_b.trans (le_max_right _ _))⟩,
    hv_b.trans (le_max_right _ _)⟩

/-- Restriction of `IsSeparatedVacuumEulerSolOn` from $[0, T_2]$ to $[0, T_1]$ for
$0 \le T_1 \le T_2$. -/
theorem IsSeparatedVacuumEulerSolOn.mono
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T₂ u v) (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) :
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T₁ u v := by
  obtain ⟨δ₁, hδ₁, hlo⟩ := hsol.exists_lower_bound
  exact ⟨hsol.1.mono hT₁ hT₁₂, δ₁, hδ₁, fun t ht x ↦ hlo t ⟨ht.1, ht.2.trans hT₁₂⟩ x⟩

end EulerSolProjections

end EulerSolutions

/-! ### 2. Equivalence with the $2 \times 2$ Diagonal Riemann-Invariant System -/

section DiagonalEquivalence

/-- Characteristic speed vector $\lambda(w) = (-c(u(w)), +c(u(w)))$ of the $2 \times 2$ diagonal
Riemann-invariant Euler system. -/
def eulerDiagSpeed (γ : ℝ) (_t _x : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)),
    lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1))]
/-- Defining equation for `eulerDiagSpeed`. -/
theorem eulerDiagSpeed_def (γ t x : ℝ) (w : Fin 2 → ℝ) : eulerDiagSpeed γ t x w =
    ![-lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)),
      lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1))] := by rfl
@[simp, grind =] theorem eulerDiagSpeed_zero (γ t x : ℝ) (w : Fin 2 → ℝ) :
    eulerDiagSpeed γ t x w 0 =
      -lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)) := by rfl
@[simp, grind =] theorem eulerDiagSpeed_one (γ t x : ℝ) (w : Fin 2 → ℝ) :
    eulerDiagSpeed γ t x w 1 =
      lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (w 0) (w 1)) := by rfl

/-- Damping source vector $g(t, x, w) = \bigl(-\frac{a(t, x)}{2}(w_0 + w_1),
-\frac{a(t, x)}{2}(w_0 + w_1)\bigr)$ of the $2 \times 2$ diagonal Riemann-invariant system. -/
def eulerDiagSource (a : ℝ → ℝ → ℝ) (t x : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-(a t x / 2) * (w 0 + w 1), -(a t x / 2) * (w 0 + w 1)]
/-- Defining equation for `eulerDiagSource`. -/
theorem eulerDiagSource_def (a : ℝ → ℝ → ℝ) (t x : ℝ) (w : Fin 2 → ℝ) :
    eulerDiagSource a t x w = ![-(a t x / 2) * (w 0 + w 1), -(a t x / 2) * (w 0 + w 1)] := by rfl
@[simp, grind =] theorem eulerDiagSource_apply (a : ℝ → ℝ → ℝ) (t x : ℝ) (w : Fin 2 → ℝ)
    (i : Fin 2) : eulerDiagSource a t x w i = -(a t x / 2) * (w 0 + w 1) := by fin_cases i <;> rfl

/-- Space-time Riemann-invariant field $w(t, x) = (r(u(t, x), v(t, x)), s(u(t, x), v(t, x)))$. -/
def riemannField (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) : Fin 2 → ℝ := riemannMap γ (u t x, v t x)
/-- Defining equation for `riemannField`. -/
theorem riemannField_def (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannField γ u v t x = riemannMap γ (u t x, v t x) := by rfl
@[simp, grind =] theorem riemannField_zero (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannField γ u v t x 0 = riemannR γ (u t x) (v t x) := by
  rw [riemannField_def, riemannMap_zero_apply]
@[simp, grind =] theorem riemannField_one (γ : ℝ) (u v : ℝ → ℝ → ℝ) (t x : ℝ) :
    riemannField γ u v t x 1 = riemannS γ (u t x) (v t x) := by
  rw [riemannField_def, riemannMap_one_apply]

private lemma deriv_lagrangianPressure_eq_neg_sq_soundSpeed {γ u : ℝ} (hγ : γ ≠ 0) (hu : 0 < u) :
    deriv (lagrangianPressure γ) u = -(lagrangianSoundSpeed γ u) ^ 2 := by
  rw [deriv_lagrangianPressure hγ hu, lagrangianSoundSpeed_def, sq, ← Real.rpow_add hu]
  congr 2; ring

private lemma hasDerivWithinAt_riemannR_comp {γ : ℝ} (hγ : 1 < γ) {f g : ℝ → ℝ} {s : Set ℝ}
    {t ft gt : ℝ} (hf_pos : 0 < f t) (hf : HasDerivWithinAt f ft s t)
    (hg : HasDerivWithinAt g gt s t) :
    HasDerivWithinAt (fun τ ↦ riemannR γ (f τ) (g τ))
      (gt + lagrangianSoundSpeed γ (f t) * ft) s t := by
  have hη := (hasDerivAt_lagrangianEnthalpyAux hγ hf_pos).comp_hasDerivWithinAt t hf
  refine (((hg.sub hη).add_const (2 / (γ - 1))).congr
    (fun τ _ ↦ riemannR_def γ (f τ) (g τ)) (riemannR_def γ (f t) (g t))).congr_deriv (by ring)

private lemma hasDerivAt_riemannR_comp {γ : ℝ} (hγ : 1 < γ) {f g : ℝ → ℝ} {x fx gx : ℝ}
    (hf_pos : 0 < f x) (hf : HasDerivAt f fx x) (hg : HasDerivAt g gx x) :
    HasDerivAt (fun y ↦ riemannR γ (f y) (g y)) (gx + lagrangianSoundSpeed γ (f x) * fx) x := by
  rw [← hasDerivWithinAt_univ] at hf hg ⊢; exact hasDerivWithinAt_riemannR_comp hγ hf_pos hf hg

private lemma hasDerivWithinAt_riemannS_comp {γ : ℝ} (hγ : 1 < γ) {f g : ℝ → ℝ} {s : Set ℝ}
    {t ft gt : ℝ} (hf_pos : 0 < f t) (hf : HasDerivWithinAt f ft s t)
    (hg : HasDerivWithinAt g gt s t) :
    HasDerivWithinAt (fun τ ↦ riemannS γ (f τ) (g τ))
      (gt - lagrangianSoundSpeed γ (f t) * ft) s t := by
  have hη := (hasDerivAt_lagrangianEnthalpyAux hγ hf_pos).comp_hasDerivWithinAt t hf
  refine (((hg.add hη).sub_const (2 / (γ - 1))).congr
    (fun τ _ ↦ riemannS_def γ (f τ) (g τ)) (riemannS_def γ (f t) (g t))).congr_deriv (by ring)

private lemma hasDerivAt_riemannS_comp {γ : ℝ} (hγ : 1 < γ) {f g : ℝ → ℝ} {x fx gx : ℝ}
    (hf_pos : 0 < f x) (hf : HasDerivAt f fx x) (hg : HasDerivAt g gx x) :
    HasDerivAt (fun y ↦ riemannS γ (f y) (g y)) (gx - lagrangianSoundSpeed γ (f x) * fx) x := by
  rw [← hasDerivWithinAt_univ] at hf hg ⊢; exact hasDerivWithinAt_riemannS_comp hγ hf_pos hf hg

/-- Every classical non-vacuum Euler solution (`IsClassicalEulerDampedSolOn`, without requiring
uniform separation from vacuum) induces a classical solution of the $2 \times 2$ diagonal
Riemann-invariant system on $[0, T]$. -/
theorem isClassicalDiagSolOn_riemannField {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) :
    DiagonalHyperbolic.IsClassicalDiagSolOn (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
      (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 T (riemannField γ u v) := by
  rw [DiagonalHyperbolic.isClassicalDiagSolOn_iff]
  have hc1 : ContDiffOn ℝ 1 (Function.uncurry (riemannField γ u v))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((contDiffOn_riemannMap γ).of_le (by simp)).comp (hsol.contDiffOn_u.prodMk hsol.contDiffOn_v)
      fun p hp ↦ hsol.u_pos (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2
  refine ⟨hsol.nonneg, hc1, fun t ht x ↦ mem_riemannAdmissibleSet_riemannMap hγ (hsol.u_pos ht x),
    fun x ↦ by rw [riemannField_def, hsol.init_u x, hsol.init_v x], fun t ht x i ↦ ?_⟩
  obtain ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, h1, h2⟩ := hsol.2.2.2.2.2.2 t ht x
  have hu_pos : 0 < u t x := hsol.u_pos ht x
  rw [deriv_lagrangianPressure_eq_neg_sq_soundSpeed (by positivity) hu_pos] at h2
  have hu_rec := specificVolumeOfRiemann_riemann hγ hu_pos (v t x)
  have hv_sum := riemannR_add_riemannS γ (u t x) (v t x)
  fin_cases i
  · simp only [Fin.zero_eta, riemannField_zero]
    refine ⟨vt + lagrangianSoundSpeed γ (u t x) * ut, vx + lagrangianSoundSpeed γ (u t x) * ux,
      hasDerivWithinAt_riemannR_comp hγ hu_pos hut hvt,
      hasDerivAt_riemannR_comp hγ hu_pos hux hvx, ?_⟩
    simp only [eulerDiagSpeed_zero, eulerDiagSource_apply, riemannField_zero, riemannField_one,
      hu_rec, hv_sum]
    linear_combination h2 + lagrangianSoundSpeed γ (u t x) * h1
  · simp only [Fin.mk_one, riemannField_one]
    refine ⟨vt - lagrangianSoundSpeed γ (u t x) * ut, vx - lagrangianSoundSpeed γ (u t x) * ux,
      hasDerivWithinAt_riemannS_comp hγ hu_pos hut hvt,
      hasDerivAt_riemannS_comp hγ hu_pos hux hvx, ?_⟩
    simp only [eulerDiagSpeed_one, eulerDiagSource_apply, riemannField_zero, riemannField_one,
      hu_rec, hv_sum]
    linear_combination h2 - lagrangianSoundSpeed γ (u t x) * h1

/-- Every vacuum-separated classical Euler solution (`IsSeparatedVacuumEulerSolOn`) induces a
compactly enclosed $C^1_b$ diagonal Riemann-invariant solution on $[0, T]$. -/
theorem isCompactlyEnclosedDiagSolOn_riemannField {γ : ℝ} (hγ : 1 < γ) {a : ℝ → ℝ → ℝ}
    {u₀ v₀ : ℝ → ℝ} {T : ℝ} {u v : ℝ → ℝ → ℝ}
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn (riemannAdmissibleSet γ) (eulerDiagSpeed γ)
      (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 T (riemannField γ u v) := by
  have hdiag := isClassicalDiagSolOn_riemannField hγ hsol.1
  obtain ⟨δ₁, M₁, hδ₁, hδ₁M₁, hbox⟩ := hsol.exists_box_enclosure
  obtain ⟨K, hK_comp, _, hK_adm, hK_maps⟩ :=
    exists_compact_riemannAdmissibleSet_mapsTo hγ hδ₁ hδ₁M₁
  have hmemK : ∀ t ∈ Icc 0 T, ∀ x : ℝ, riemannField γ u v t x ∈ K :=
    fun t ht x ↦ hK_maps (hbox t ht x)
  obtain ⟨Bk, hBk⟩ := hK_comp.isBounded.exists_pos_norm_le
  obtain ⟨M₀, _, hM₀⟩ := hsol.1.exists_bound
  let C : ℝ := max Bk ((1 + lagrangianSoundSpeed γ δ₁) * M₀)
  have hC_nn : 0 ≤ C := hBk.1.le.trans (le_max_left _ _)
  rw [DiagonalHyperbolic.isCompactlyEnclosedDiagSolOn_iff, DiagonalHyperbolic.isBoundedC1Slab_iff]
  refine ⟨hdiag, ⟨hsol.1.nonneg, hdiag.contDiffOn, C, hC_nn, fun t ht x i ↦ ?_⟩,
    K, hK_comp, hK_adm, hmemK⟩
  have hw_norm : |riemannField γ u v t x i| ≤ C := by
    have hi : ‖riemannField γ u v t x i‖ ≤ ‖riemannField γ u v t x‖ := norm_le_pi_norm _ i
    rw [Real.norm_eq_abs] at hi
    exact (hi.trans (hBk.2 _ (hmemK t ht x))).trans (le_max_left _ _)
  have hu_pos := hsol.1.u_pos ht x
  have hc_le : lagrangianSoundSpeed γ (u t x) ≤ lagrangianSoundSpeed γ δ₁ := by
    rcases eq_or_lt_of_le (hbox t ht x).1.1 with rfl | hlt
    · exact le_rfl
    · exact (strictAntiOn_lagrangianSoundSpeed hγ hδ₁ hu_pos hlt).le
  have hc_nn : 0 ≤ lagrangianSoundSpeed γ (u t x) := (lagrangianSoundSpeed_pos hu_pos).le
  have hlin {p q : ℝ} (hp : |p| ≤ M₀) (hq : |q| ≤ M₀) :
      |p + lagrangianSoundSpeed γ (u t x) * q| ≤ C ∧
        |p - lagrangianSoundSpeed γ (u t x) * q| ≤ C := by
    have hmul : |lagrangianSoundSpeed γ (u t x) * q| ≤ lagrangianSoundSpeed γ δ₁ * M₀ := by
      rw [abs_mul, abs_of_nonneg hc_nn]; nlinarith [abs_nonneg q]
    exact ⟨((abs_add_le _ _).trans (by linarith)).trans (le_max_right _ _),
      ((abs_sub _ _).trans (by linarith)).trans (le_max_right _ _)⟩
  obtain ⟨_, _, hut_b, hux_b, hvt_b, hvx_b⟩ := hM₀ t ht x
  refine ⟨hw_norm, ?_, ?_⟩
  · rcases eq_or_lt_of_le hsol.1.nonneg with rfl | hT_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      rwa [derivWithin_Icc_self_zero, abs_zero]
    · have hut := hsol.1.hasDerivWithinAt_u_time hT_pos ht x
      have hvt := hsol.1.hasDerivWithinAt_v_time hT_pos ht x
      fin_cases i
      · simp only [Fin.zero_eta, riemannField_zero]
        rw [(hasDerivWithinAt_riemannR_comp (f := fun τ ↦ u τ x) (g := fun τ ↦ v τ x)
          hγ hu_pos hut hvt).derivWithin (uniqueDiffOn_Icc hT_pos t ht)]
        exact (hlin hvt_b hut_b).1
      · simp only [Fin.mk_one, riemannField_one]
        rw [(hasDerivWithinAt_riemannS_comp (f := fun τ ↦ u τ x) (g := fun τ ↦ v τ x)
          hγ hu_pos hut hvt).derivWithin (uniqueDiffOn_Icc hT_pos t ht)]
        exact (hlin hvt_b hut_b).2
  · have hux := hsol.1.hasDerivAt_u_space ht x
    have hvx := hsol.1.hasDerivAt_v_space ht x
    fin_cases i
    · simp only [Fin.zero_eta, riemannField_zero]
      rw [(hasDerivAt_riemannR_comp hγ hu_pos hux hvx).deriv]
      exact (hlin hvx_b hux_b).1
    · simp only [Fin.mk_one, riemannField_one]
      rw [(hasDerivAt_riemannS_comp hγ hu_pos hux hvx).deriv]
      exact (hlin hvx_b hux_b).2

private lemma hasDerivWithinAt_specificVolumeOfRiemann_comp {γ : ℝ} (hγ : 1 < γ)
    {r s : ℝ → ℝ} {S : Set ℝ} {t rt st : ℝ} (hsr : 0 < 1 + (γ - 1) / 4 * (s t - r t))
    (hr : HasDerivWithinAt r rt S t) (hs : HasDerivWithinAt s st S t) :
    HasDerivWithinAt (fun τ ↦ specificVolumeOfRiemann γ (r τ) (s τ))
      ((rt - st) / (2 * lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (r t) (s t)))) S t := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hz : HasDerivWithinAt (fun τ ↦ 1 + (γ - 1) / 4 * (s τ - r τ))
      ((γ - 1) / 4 * (st - rt)) S t := by
    simpa using ((hs.sub hr).const_mul ((γ - 1) / 4)).const_add 1
  have hd := (Real.hasDerivAt_rpow_const (p := -2 / (γ - 1)) (Or.inl hsr.ne')).comp_hasDerivWithinAt
    t hz
  have hu_pos : 0 < specificVolumeOfRiemann γ (r t) (s t) := by
    rw [specificVolumeOfRiemann_def]; exact Real.rpow_pos_of_pos hsr _
  have hc_pos : 0 < lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (r t) (s t)) :=
    lagrangianSoundSpeed_pos hu_pos
  have hc_inv : (1 + (γ - 1) / 4 * (s t - r t)) ^ (-2 / (γ - 1) - 1) =
      (lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (r t) (s t)))⁻¹ := by
    rw [lagrangianSoundSpeed_def, specificVolumeOfRiemann_def, ← Real.rpow_mul hsr.le,
      ← Real.rpow_neg hsr.le]
    congr 1; field_simp [hγ1]; ring
  refine (hd.congr (fun τ _ ↦ specificVolumeOfRiemann_def γ (r τ) (s τ))
    (specificVolumeOfRiemann_def γ (r t) (s t))).congr_deriv ?_
  rw [hc_inv]; field_simp [hγ1, hc_pos.ne']; ring

private lemma hasDerivAt_specificVolumeOfRiemann_comp {γ : ℝ} (hγ : 1 < γ)
    {r s : ℝ → ℝ} {x rx sx : ℝ} (hsr : 0 < 1 + (γ - 1) / 4 * (s x - r x))
    (hr : HasDerivAt r rx x) (hs : HasDerivAt s sx x) :
    HasDerivAt (fun y ↦ specificVolumeOfRiemann γ (r y) (s y))
      ((rx - sx) / (2 * lagrangianSoundSpeed γ (specificVolumeOfRiemann γ (r x) (s x)))) x := by
  rw [← hasDerivWithinAt_univ] at hr hs ⊢
  exact hasDerivWithinAt_specificVolumeOfRiemann_comp hγ hsr hr hs

private lemma hasDerivWithinAt_velocityOfRiemann_comp {r s : ℝ → ℝ} {S : Set ℝ} {t rt st : ℝ}
    (hr : HasDerivWithinAt r rt S t) (hs : HasDerivWithinAt s st S t) :
    HasDerivWithinAt (fun τ ↦ velocityOfRiemann (r τ) (s τ)) ((rt + st) / 2) S t :=
  ((hr.add hs).div_const 2).congr (fun τ _ ↦ velocityOfRiemann_def (r τ) (s τ))
    (velocityOfRiemann_def (r t) (s t))

private lemma hasDerivAt_velocityOfRiemann_comp {r s : ℝ → ℝ} {x rx sx : ℝ}
    (hr : HasDerivAt r rx x) (hs : HasDerivAt s sx x) :
    HasDerivAt (fun y ↦ velocityOfRiemann (r y) (s y)) ((rx + sx) / 2) x := by
  rw [← hasDerivWithinAt_univ] at hr hs ⊢; exact hasDerivWithinAt_velocityOfRiemann_comp hr hs

/-- Inverse diagonalization: any compactly enclosed $C^1_b$ diagonal Riemann-invariant solution
$w$ on $[0, T]$ with initial data `riemannMap γ (u₀ x, v₀ x)` ($u_0(x) > 0$) reconstructs via
`ofRiemannMap γ` a vacuum-separated classical Euler solution $(u, v)$ whose `riemannField` agrees
with $w$ on $[0, T] \times \mathbb{R}$. -/
theorem isSeparatedVacuumEulerSolOn_of_isCompactlyEnclosedDiagSolOn {γ : ℝ} (hγ : 1 < γ)
    {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ} {w : ℝ → ℝ → (Fin 2 → ℝ)}
    (hu₀ : ∀ x : ℝ, 0 < u₀ x)
    (hw : DiagonalHyperbolic.IsCompactlyEnclosedDiagSolOn (riemannAdmissibleSet γ)
      (eulerDiagSpeed γ) (eulerDiagSource a) (fun x ↦ riemannMap γ (u₀ x, v₀ x)) 0 T w) :
    IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T
      (fun t x ↦ (ofRiemannMap γ (w t x)).1) (fun t x ↦ (ofRiemannMap γ (w t x)).2) ∧
      ∀ t ∈ Icc 0 T, ∀ x : ℝ,
        riemannField γ (fun t x ↦ (ofRiemannMap γ (w t x)).1)
          (fun t x ↦ (ofRiemannMap γ (w t x)).2) t x = w t x := by
  let u : ℝ → ℝ → ℝ := fun t x ↦ (ofRiemannMap γ (w t x)).1
  let v : ℝ → ℝ → ℝ := fun t x ↦ (ofRiemannMap γ (w t x)).2
  have hw_cl := hw.isClassicalDiagSolOn
  have hw_iff := DiagonalHyperbolic.isClassicalDiagSolOn_iff.mp hw_cl
  have hrec : ∀ t ∈ Icc 0 T, ∀ x : ℝ, riemannField γ u v t x = w t x := fun t ht x ↦ by
    rw [riemannField_def, Prod.mk.eta]; exact riemannMap_ofRiemannMap hγ (hw_cl.mem_domain ht x)
  obtain ⟨K, hK_comp, hK_adm, hmemK⟩ := hw.exists_compact
  obtain ⟨δ₁, M₁, hδ₁, hδ₁M₁, hK_box⟩ :=
    exists_Icc_abs_mapsTo_of_isCompact_riemannAdmissibleSet hK_comp hK_adm
  have hbox : ∀ t ∈ Icc 0 T, ∀ x : ℝ, u t x ∈ Icc δ₁ M₁ ∧ |v t x| ≤ M₁ :=
    fun t ht x ↦ hK_box (hmemK t ht x)
  have hpair_c1 : ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ ofRiemannMap γ (w t x))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((contDiffOn_ofRiemannMap γ).of_le (by simp)).comp hw_cl.contDiffOn
      fun p hp ↦ hw_cl.mem_domain (DiagonalHyperbolic.mem_spaceTimeSlab.mp hp) p.2
  have hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    contDiffOn_fst.comp hpair_c1 (mapsTo_univ _ _)
  have hv_c1 : ContDiffOn ℝ 1 (Function.uncurry v) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    contDiffOn_snd.comp hpair_c1 (mapsTo_univ _ _)
  obtain ⟨Mw, hMw0, hMw⟩ := hw.isBoundedC1Slab.exists_bound
  have hc_min_pos : 0 < lagrangianSoundSpeed γ M₁ := lagrangianSoundSpeed_pos (hδ₁.trans_le hδ₁M₁)
  let M : ℝ := max M₁ (max Mw (Mw / lagrangianSoundSpeed γ M₁))
  have hM0 : 0 ≤ M := (hMw0.trans (le_max_left _ _)).trans (le_max_right _ _)
  refine ⟨⟨⟨hw_cl.le, hu_c1, hv_c1, ⟨M, hM0, fun t ht x ↦ ?_⟩,
      fun t ht x ↦ hδ₁.trans_le (hbox t ht x).1.1, fun x ↦ ?_, fun t ht x ↦ ?_⟩,
    δ₁, hδ₁, fun t ht x ↦ (hbox t ht x).1.1⟩, hrec⟩
  · have hu_abs : |u t x| ≤ M := by
      rw [abs_of_pos (hδ₁.trans_le (hbox t ht x).1.1)]
      exact (hbox t ht x).1.2.trans (le_max_left _ _)
    have hv_abs : |v t x| ≤ M := (hbox t ht x).2.trans (le_max_left _ _)
    have hc_ge : lagrangianSoundSpeed γ M₁ ≤ lagrangianSoundSpeed γ (u t x) := by
      rcases eq_or_lt_of_le (hbox t ht x).1.2 with rfl | hlt
      · exact le_rfl
      · exact (strictAntiOn_lagrangianSoundSpeed hγ (hδ₁.trans_le (hbox t ht x).1.1)
          ((hδ₁.trans_le (hbox t ht x).1.1).trans hlt) hlt).le
    have hadm : 0 < 1 + (γ - 1) / 4 * (w t x 1 - w t x 0) :=
      mem_riemannAdmissibleSet_iff.mp (hw_cl.mem_domain ht x)
    have hpair_bound {p q : ℝ} (hp : |p| ≤ Mw) (hq : |q| ≤ Mw) :
        |(p - q) / (2 * lagrangianSoundSpeed γ (u t x))| ≤ M ∧ |(p + q) / 2| ≤ M := by
      refine ⟨?_, ?_⟩
      · rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
          abs_of_pos (hc_min_pos.trans_le hc_ge)]
        have hdiv : |p - q| / (2 * lagrangianSoundSpeed γ (u t x)) ≤
            Mw / lagrangianSoundSpeed γ M₁ := by
          calc |p - q| / (2 * lagrangianSoundSpeed γ (u t x))
            _ ≤ (2 * Mw) / (2 * lagrangianSoundSpeed γ M₁) :=
                div_le_div₀ (by positivity) (by linarith [abs_sub p q])
                  (mul_pos two_pos hc_min_pos) (mul_le_mul_of_nonneg_left hc_ge two_pos.le)
            _ = Mw / lagrangianSoundSpeed γ M₁ := by field_simp [hc_min_pos.ne']
        exact hdiv.trans ((le_max_right _ _).trans (le_max_right _ _))
      · rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
        have hle : |p + q| / 2 ≤ Mw := by linarith [abs_add_le p q]
        exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    obtain ⟨_, hrt_b, hrx_b⟩ := hMw t ht x 0
    obtain ⟨_, hst_b, hsx_b⟩ := hMw t ht x 1
    have hux_d : HasDerivAt (fun y ↦ u t y)
        ((deriv (fun y ↦ w t y 0) x - deriv (fun y ↦ w t y 1) x) /
          (2 * lagrangianSoundSpeed γ (u t x))) x := by
      dsimp only [u]; simp_rw [ofRiemannMap_fst]
      exact hasDerivAt_specificVolumeOfRiemann_comp hγ hadm
        (hw_cl.hasDerivAt_space ht x 0) (hw_cl.hasDerivAt_space ht x 1)
    have hvx_d : HasDerivAt (fun y ↦ v t y)
        ((deriv (fun y ↦ w t y 0) x + deriv (fun y ↦ w t y 1) x) / 2) x := by
      dsimp only [v]; simp_rw [ofRiemannMap_snd]
      exact hasDerivAt_velocityOfRiemann_comp
        (hw_cl.hasDerivAt_space ht x 0) (hw_cl.hasDerivAt_space ht x 1)
    obtain ⟨hux_abs, hvx_abs⟩ := hpair_bound hrx_b hsx_b
    rw [← hux_d.deriv] at hux_abs; rw [← hvx_d.deriv] at hvx_abs
    rcases eq_or_lt_of_le hw_cl.le with rfl | hT_pos
    · obtain rfl : t = 0 := le_antisymm ht.2 ht.1
      simpa only [derivWithin_Icc_self_zero, abs_zero] using
        ⟨hu_abs, hv_abs, hM0, hux_abs, hM0, hvx_abs⟩
    · have hut_d : HasDerivWithinAt (fun τ ↦ u τ x)
          ((derivWithin (fun τ ↦ w τ x 0) (Icc 0 T) t -
              derivWithin (fun τ ↦ w τ x 1) (Icc 0 T) t) /
            (2 * lagrangianSoundSpeed γ (u t x))) (Icc 0 T) t := by
        dsimp only [u]; simp_rw [ofRiemannMap_fst]
        exact hasDerivWithinAt_specificVolumeOfRiemann_comp
          (r := fun τ ↦ w τ x 0) (s := fun τ ↦ w τ x 1) hγ hadm
          (hw_cl.hasDerivWithinAt_time hT_pos ht x 0) (hw_cl.hasDerivWithinAt_time hT_pos ht x 1)
      have hvt_d : HasDerivWithinAt (fun τ ↦ v τ x)
          ((derivWithin (fun τ ↦ w τ x 0) (Icc 0 T) t +
              derivWithin (fun τ ↦ w τ x 1) (Icc 0 T) t) / 2) (Icc 0 T) t := by
        dsimp only [v]; simp_rw [ofRiemannMap_snd]
        exact hasDerivWithinAt_velocityOfRiemann_comp
          (hw_cl.hasDerivWithinAt_time hT_pos ht x 0) (hw_cl.hasDerivWithinAt_time hT_pos ht x 1)
      obtain ⟨hut_abs, hvt_abs⟩ := hpair_bound hrt_b hst_b
      rw [← hut_d.derivWithin (uniqueDiffOn_Icc hT_pos t ht)] at hut_abs
      rw [← hvt_d.derivWithin (uniqueDiffOn_Icc hT_pos t ht)] at hvt_abs
      exact ⟨hu_abs, hv_abs, hut_abs, hux_abs, hvt_abs, hvx_abs⟩
  · have hinit := hw_cl.init x
    have hp := ofRiemannMap_riemannMap hγ (p := (u₀ x, v₀ x)) (hu₀ x)
    exact ⟨by dsimp only [u]; rw [hinit, hp], by dsimp only [v]; rw [hinit, hp]⟩
  · obtain ⟨rt, rx, hrt, hrx, hpde0⟩ := hw_iff.2.2.2.2 t ht x 0
    obtain ⟨st, sx, hst, hsx, hpde1⟩ := hw_iff.2.2.2.2 t ht x 1
    have hadm : 0 < 1 + (γ - 1) / 4 * (w t x 1 - w t x 0) :=
      mem_riemannAdmissibleSet_iff.mp (hw_cl.mem_domain ht x)
    have hu_pos : 0 < u t x := hδ₁.trans_le (hbox t ht x).1.1
    have hc_pos : 0 < lagrangianSoundSpeed γ (u t x) := lagrangianSoundSpeed_pos hu_pos
    have hu_eq : specificVolumeOfRiemann γ (w t x 0) (w t x 1) = u t x :=
      (ofRiemannMap_fst γ (w t x)).symm
    simp only [eulerDiagSpeed_zero, eulerDiagSource_apply, hu_eq] at hpde0
    simp only [eulerDiagSpeed_one, eulerDiagSource_apply, hu_eq] at hpde1
    have hut : HasDerivWithinAt (fun τ ↦ u τ x)
        ((rt - st) / (2 * lagrangianSoundSpeed γ (u t x))) (Icc 0 T) t := by
      dsimp only [u]; simp_rw [ofRiemannMap_fst]
      exact hasDerivWithinAt_specificVolumeOfRiemann_comp
        (r := fun τ ↦ w τ x 0) (s := fun τ ↦ w τ x 1) hγ hadm hrt hst
    have hux : HasDerivAt (fun y ↦ u t y)
        ((rx - sx) / (2 * lagrangianSoundSpeed γ (u t x))) x := by
      dsimp only [u]; simp_rw [ofRiemannMap_fst]
      exact hasDerivAt_specificVolumeOfRiemann_comp hγ hadm hrx hsx
    have hvt : HasDerivWithinAt (fun τ ↦ v τ x) ((rt + st) / 2) (Icc 0 T) t := by
      dsimp only [v]; simp_rw [ofRiemannMap_snd]
      exact hasDerivWithinAt_velocityOfRiemann_comp hrt hst
    have hvx : HasDerivAt (fun y ↦ v t y) ((rx + sx) / 2) x := by
      dsimp only [v]; simp_rw [ofRiemannMap_snd]
      exact hasDerivAt_velocityOfRiemann_comp hrx hsx
    refine ⟨(rt - st) / (2 * lagrangianSoundSpeed γ (u t x)),
      (rx - sx) / (2 * lagrangianSoundSpeed γ (u t x)), (rt + st) / 2, (rx + sx) / 2,
      hut, hux, hvt, hvx, by field_simp [hc_pos.ne']; linarith, ?_⟩
    dsimp only
    rw [deriv_lagrangianPressure_eq_neg_sq_soundSpeed (by positivity) hu_pos,
      ofRiemannMap_snd, velocityOfRiemann_def]
    field_simp [hc_pos.ne']; linarith

end DiagonalEquivalence

/-! ### 3. Characteristic Curves, Exterior Domains, and Backward Trapping -/

section CharacteristicsAndDomains

/-- Forward ($+$) characteristic trajectory $\tau \mapsto x_+(\tau; t, x)$ solving
$\frac{\mathrm{d}x_+}{\mathrm{d}\tau} = +c(u(\tau, x_+(\tau)))$ with $x_+(t; t, x) = x$ on the
canonical slab $[0, \max(t, \tau)]$. -/
def charCurvePlus (γ : ℝ) (u : ℝ → ℝ → ℝ) (t x τ : ℝ) : ℝ :=
  ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 (max t τ) t x τ

/-- Backward ($-$) characteristic trajectory $\tau \mapsto x_-(\tau; t, x)$ solving
$\frac{\mathrm{d}x_-}{\mathrm{d}\tau} = -c(u(\tau, x_-(\tau)))$ with $x_-(t; t, x) = x$ on the
canonical slab $[0, \max(t, \tau)]$. -/
def charCurveMinus (γ : ℝ) (u : ℝ → ℝ → ℝ) (t x τ : ℝ) : ℝ :=
  ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 (max t τ) t x τ

/-- Defining equation for `charCurvePlus`. -/
theorem charCurvePlus_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (t x τ : ℝ) :
    charCurvePlus γ u t x τ =
      ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 (max t τ) t x τ := by rfl
/-- Defining equation for `charCurveMinus`. -/
theorem charCurveMinus_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (t x τ : ℝ) :
    charCurveMinus γ u t x τ =
      ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 (max t τ) t x τ := by rfl

@[simp, grind =] theorem charCurvePlus_self (γ : ℝ) (u : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) : charCurvePlus γ u t x t = x := by
  rw [charCurvePlus_def]; exact ODE.nonautFlow_init _ ⟨ht, le_max_left t t⟩ x
@[simp, grind =] theorem charCurveMinus_self (γ : ℝ) (u : ℝ → ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (x : ℝ) : charCurveMinus γ u t x t = x := by
  rw [charCurveMinus_def]; exact ODE.nonautFlow_init _ ⟨ht, le_max_left t t⟩ x

/-- Right exterior acoustic domain $\Omega_{+, x_0}(t) = \{x \in \mathbb{R} :
x_+(t; 0, x_0) \le x\}$. -/
def exteriorDomainPlus (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ t : ℝ) : Set ℝ :=
  {x : ℝ | charCurvePlus γ u 0 x₀ t ≤ x}
/-- Left exterior acoustic domain $\Omega_{-, x_0}(t) = \{x \in \mathbb{R} :
x \le x_-(t; 0, x_0)\}$. -/
def exteriorDomainMinus (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ t : ℝ) : Set ℝ :=
  {x : ℝ | x ≤ charCurveMinus γ u 0 x₀ t}
/-- Two-sided exterior acoustic domain
$\Omega(t) = \{x \in \mathbb{R} : x_+(t; 0, 0) \le x \lor x \le x_-(t; 0, 0)\}$. -/
def exteriorDomain (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) : Set ℝ :=
  {x : ℝ | charCurvePlus γ u 0 0 t ≤ x ∨ x ≤ charCurveMinus γ u 0 0 t}

/-- Defining equation for `exteriorDomainPlus`. -/
theorem exteriorDomainPlus_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    exteriorDomainPlus γ u x₀ t = {x : ℝ | charCurvePlus γ u 0 x₀ t ≤ x} := by rfl
/-- Defining equation for `exteriorDomainMinus`. -/
theorem exteriorDomainMinus_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ t : ℝ) :
    exteriorDomainMinus γ u x₀ t = {x : ℝ | x ≤ charCurveMinus γ u 0 x₀ t} := by rfl
/-- Defining equation for `exteriorDomain`. -/
theorem exteriorDomain_def (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    exteriorDomain γ u t =
      {x : ℝ | charCurvePlus γ u 0 0 t ≤ x ∨ x ≤ charCurveMinus γ u 0 0 t} := by rfl

@[simp, grind =] theorem mem_exteriorDomainPlus_iff {γ : ℝ} {u : ℝ → ℝ → ℝ} {x₀ t x : ℝ} :
    x ∈ exteriorDomainPlus γ u x₀ t ↔ charCurvePlus γ u 0 x₀ t ≤ x := by rfl
@[simp, grind =] theorem mem_exteriorDomainMinus_iff {γ : ℝ} {u : ℝ → ℝ → ℝ} {x₀ t x : ℝ} :
    x ∈ exteriorDomainMinus γ u x₀ t ↔ x ≤ charCurveMinus γ u 0 x₀ t := by rfl
@[simp, grind =] theorem mem_exteriorDomain_iff {γ : ℝ} {u : ℝ → ℝ → ℝ} {t x : ℝ} :
    x ∈ exteriorDomain γ u t ↔ charCurvePlus γ u 0 0 t ≤ x ∨ x ≤ charCurveMinus γ u 0 0 t := by rfl

/-- Decomposition $\Omega(t) = \Omega_{+, 0}(t) \cup \Omega_{-, 0}(t)$. -/
theorem exteriorDomain_eq_union (γ : ℝ) (u : ℝ → ℝ → ℝ) (t : ℝ) :
    exteriorDomain γ u t = exteriorDomainPlus γ u 0 t ∪ exteriorDomainMinus γ u 0 t := by rfl

@[simp, grind =] theorem exteriorDomainPlus_zero (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    exteriorDomainPlus γ u x₀ 0 = Ici x₀ := by ext x; simp [mem_exteriorDomainPlus_iff]
@[simp, grind =] theorem exteriorDomainMinus_zero (γ : ℝ) (u : ℝ → ℝ → ℝ) (x₀ : ℝ) :
    exteriorDomainMinus γ u x₀ 0 = Iic x₀ := by ext x; simp [mem_exteriorDomainMinus_iff]
@[simp, grind =] theorem exteriorDomain_zero (γ : ℝ) (u : ℝ → ℝ → ℝ) :
    exteriorDomain γ u 0 = univ := by ext x; simp [mem_exteriorDomain_iff, le_total 0 x]

private def ScalarFlowReg (F Fₓ : ℝ → ℝ → ℝ) (T : ℝ) : Prop :=
  ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ univ) ∧
  ContinuousOn (Function.uncurry Fₓ) (Icc 0 T ×ˢ univ) ∧
  (∀ s ∈ Icc 0 T, ∀ y : ℝ, HasDerivAt (F s) (Fₓ s y) y) ∧
  ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ y : ℝ, |Fₓ s y| ≤ K

private lemma ScalarFlowReg.neg {F Fₓ : ℝ → ℝ → ℝ} {T : ℝ} (h : ScalarFlowReg F Fₓ T) :
    ScalarFlowReg (fun σ y ↦ -F σ y) (fun σ y ↦ -Fₓ σ y) T := by
  obtain ⟨K, hK0, hK⟩ := h.2.2.2
  exact ⟨h.1.neg, h.2.1.neg, fun s hs y ↦ (h.2.2.1 s hs y).neg,
    K, hK0, fun s hs y ↦ by rw [abs_neg]; exact hK s hs y⟩

private lemma ScalarFlowReg.exists_lip {F Fₓ : ℝ → ℝ → ℝ} {T : ℝ} (h : ScalarFlowReg F Fₓ T) :
    ∃ K ≥ 0, ∀ s ∈ Icc 0 T, ∀ y₁ y₂ : ℝ, ‖F s y₁ - F s y₂‖ ≤ K * ‖y₁ - y₂‖ := by
  obtain ⟨K, hK0, hK⟩ := h.2.2.2
  exact ⟨K, hK0, fun s hs y₁ y₂ ↦ convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ (h.2.2.1 s hs y).hasDerivWithinAt)
    (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hK s hs y) (mem_univ y₂) (mem_univ y₁)⟩

private lemma ScalarFlowReg.flow_max_eq {F Fₓ : ℝ → ℝ → ℝ} {T t τ : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    ODE.nonautFlow F 0 (max t τ) t x τ = ODE.nonautFlow F 0 T t x τ := by
  obtain ⟨K, _, hlip⟩ := h.exists_lip
  have hsub : Icc 0 (max t τ) ⊆ Icc 0 T := Icc_subset_Icc_right (max_le ht.2 hτ.2)
  exact (ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨ht.1, le_max_left t τ⟩
    (h.1.mono (prod_mono_left hsub)) (fun σ hσ y₁ y₂ ↦ hlip σ (hsub hσ) y₁ y₂)
    ((ODE.continuousOn_nonautFlow ht h.1 hlip x).mono hsub) (ODE.nonautFlow_init F ht x)
    (fun σ hσ ↦ (ODE.hasDerivWithinAt_nonautFlow ht h.1 hlip x (hsub hσ)).mono hsub)
    ⟨hτ.1, le_max_right t τ⟩).symm

private lemma ScalarFlowReg.continuousOn_flow_max {F Fₓ : ℝ → ℝ → ℝ} {T t : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    ContinuousOn (fun τ ↦ ODE.nonautFlow F 0 (max t τ) t x τ) (Icc 0 T) := by
  obtain ⟨K, _, hlip⟩ := h.exists_lip
  exact (ODE.continuousOn_nonautFlow ht h.1 hlip x).congr fun τ hτ ↦ h.flow_max_eq ht hτ x

private lemma ScalarFlowReg.hasDerivWithinAt_flow_max {F Fₓ : ℝ → ℝ → ℝ} {T t τ : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun σ ↦ ODE.nonautFlow F 0 (max t σ) t x σ)
      (F τ (ODE.nonautFlow F 0 (max t τ) t x τ)) (Icc 0 T) τ := by
  obtain ⟨K, _, hlip⟩ := h.exists_lip
  have hd := ODE.hasDerivWithinAt_nonautFlow ht h.1 hlip x hτ
  rw [← h.flow_max_eq ht hτ x] at hd
  exact hd.congr (fun σ hσ ↦ h.flow_max_eq ht hσ x) (h.flow_max_eq ht hτ x)

private lemma ScalarFlowReg.flow_max_eq_integral {F Fₓ : ℝ → ℝ → ℝ} {T t τ : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    ODE.nonautFlow F 0 (max t τ) t x τ =
      x + ∫ σ in t..τ, F σ (ODE.nonautFlow F 0 (max t σ) t x σ) := by
  obtain ⟨K, _, hlip⟩ := h.exists_lip
  rw [h.flow_max_eq ht hτ x, ODE.nonautFlow_eq_integral ht h.1 hlip x hτ]
  exact congrArg (x + ·) (integral_congr fun σ hσ ↦ by
    rw [h.flow_max_eq ht (uIcc_subset_Icc ht hτ hσ) x])

private lemma ScalarFlowReg.flow_max_comp {F Fₓ : ℝ → ℝ → ℝ} {T t s τ : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    ODE.nonautFlow F 0 (max s τ) s (ODE.nonautFlow F 0 (max t s) t x s) τ =
      ODE.nonautFlow F 0 (max t τ) t x τ := by
  obtain ⟨K, _, hlip⟩ := h.exists_lip
  rw [h.flow_max_eq hs hτ, h.flow_max_eq ht hs, h.flow_max_eq ht hτ,
    ODE.nonautFlow_comp ht hs hτ h.1 hlip x]

private lemma ScalarFlowReg.deriv_flow_max_space_pos {F Fₓ : ℝ → ℝ → ℝ} {T t τ : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    0 < deriv (fun y ↦ ODE.nonautFlow F 0 (max t τ) t y τ) x := by
  obtain ⟨K, _, hK⟩ := h.2.2.2
  rw [show (fun y ↦ ODE.nonautFlow F 0 (max t τ) t y τ) = fun y ↦ ODE.nonautFlow F 0 T t y τ from
    funext fun y ↦ h.flow_max_eq ht hτ y]
  exact DiagonalHyperbolic.deriv_nonautFlow_space_scalar_pos ht hτ h.1 h.2.1 h.2.2.1 hK x

private lemma ScalarFlowReg.strictMono_flow_max {F Fₓ : ℝ → ℝ → ℝ} {T t τ : ℝ}
    (h : ScalarFlowReg F Fₓ T) (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
    StrictMono (fun x ↦ ODE.nonautFlow F 0 (max t τ) t x τ) := by
  obtain ⟨K, _, hK⟩ := h.2.2.2
  have hdiff : Differentiable ℝ (fun y ↦ ODE.nonautFlow F 0 (max t τ) t y τ) := by
    rw [show (fun y ↦ ODE.nonautFlow F 0 (max t τ) t y τ) = fun y ↦ ODE.nonautFlow F 0 T t y τ from
      funext fun y ↦ h.flow_max_eq ht hτ y]
    exact fun y ↦ (DiagonalHyperbolic.hasDerivAt_nonautFlow_space_scalar
      ht hτ h.1 h.2.1 h.2.2.1 hK y).differentiableAt
  exact strictMono_of_deriv_pos fun x ↦ h.deriv_flow_max_space_pos ht hτ x

private lemma continuousOn_deriv_space_slab {F : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F p.1 y) p.2) (Icc 0 T ×ˢ univ) := by
  rcases eq_or_lt_of_le hT with rfl | hT_pos
  · have hF0 : ContDiff ℝ 1 (F 0) :=
      hF.comp_contDiff (contDiff_const.prodMk contDiff_id)
        fun y ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr ⟨le_rfl, le_rfl⟩
    refine ((contDiff_one_iff_deriv.mp hF0).2.comp continuous_snd).continuousOn.congr fun p hp ↦ ?_
    simp [le_antisymm hp.1.2 hp.1.1]
  · have huniq : UniqueDiffOn ℝ (DiagonalHyperbolic.spaceTimeSlab 0 T) := by
      rw [DiagonalHyperbolic.spaceTimeSlab_def]
      exact (uniqueDiffOn_Icc hT_pos).prod uniqueDiffOn_univ
    have hfderiv := (hF.continuousOn_fderivWithin huniq le_rfl).clm_apply
      (continuousOn_const (c := ((0 : ℝ), (1 : ℝ))))
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]
    refine hfderiv.congr fun p hp ↦ ?_
    have hdf := (hF.differentiableOn one_ne_zero p hp).hasFDerivWithinAt
    have hp_t : p.1 ∈ Icc 0 T := DiagonalHyperbolic.mem_spaceTimeSlab.mp hp
    have hslice := hdf.comp_hasDerivWithinAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2) |>.hasDerivWithinAt (s := univ))
      fun _ _ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hp_t
    change HasDerivWithinAt (fun y ↦ F p.1 y) _ univ p.2 at hslice
    exact (hasDerivWithinAt_univ.mp hslice).deriv

private lemma soundSpeed_flowReg {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T : ℝ}
    {u v : ℝ → ℝ → ℝ} (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v) :
    ScalarFlowReg (fun σ y ↦ lagrangianSoundSpeed γ (u σ y))
      (fun σ y ↦ deriv (lagrangianSoundSpeed γ) (u σ y) * deriv (fun z ↦ u σ z) y) T := by
  obtain ⟨δ₁, hδ₁, hlo⟩ := hsol.exists_lower_bound
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := hsol.1.exists_bound
  have hu_cont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    rw [← DiagonalHyperbolic.spaceTimeSlab_def]; exact hsol.1.contDiffOn_u.continuousOn
  have hu_maps : MapsTo (Function.uncurry u) (Icc 0 T ×ˢ univ) (Ioi 0) :=
    fun p hp ↦ hsol.1.u_pos hp.1 p.2
  have hdc_on : ContinuousOn (deriv (lagrangianSoundSpeed γ)) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ hξ ↦ Or.inl (ne_of_gt hξ))).congr
      fun _ hξ ↦ deriv_lagrangianSoundSpeed hξ
  let B : ℝ := max (|γ + 1| / 2 * δ₁ ^ (-(γ + 3) / 2))
    (|γ + 1| / 2 * (max δ₁ M₀) ^ (-(γ + 3) / 2))
  have hB_nn : 0 ≤ B := (mul_nonneg (div_nonneg (abs_nonneg _) two_pos.le)
    (Real.rpow_nonneg hδ₁.le _)).trans (le_max_left _ _)
  refine ⟨(contDiffOn_lagrangianSoundSpeed γ).continuousOn.comp hu_cont hu_maps,
    (hdc_on.comp hu_cont hu_maps).mul
      (continuousOn_deriv_space_slab hsol.1.nonneg hsol.1.contDiffOn_u),
    fun s hs y ↦ ?_, B * M₀, mul_nonneg hB_nn hM₀_nn, fun s hs y ↦ ?_⟩
  · have hu_pos := hsol.1.u_pos hs y
    dsimp only; rw [deriv_lagrangianSoundSpeed hu_pos]
    exact (hasDerivAt_lagrangianSoundSpeed hu_pos).comp y (hsol.1.hasDerivAt_u_space hs y)
  · have hu_pos := hsol.1.u_pos hs y
    obtain ⟨hu_b, _, _, hux_b, _, _⟩ := hM₀ s hs y
    dsimp only
    rw [abs_mul, deriv_lagrangianSoundSpeed hu_pos, abs_mul, abs_div, abs_neg,
      show |(2 : ℝ)| = 2 by norm_num, abs_of_pos (Real.rpow_pos_of_pos hu_pos _)]
    have hrpow_le : |γ + 1| / 2 * (u s y) ^ (-(γ + 3) / 2) ≤ B := by
      rcases le_or_gt 0 (-(γ + 3) / 2) with hexp | hexp
      · exact (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hu_pos.le ((le_abs_self _).trans (hu_b.trans (le_max_right _ _))) hexp)
          (div_nonneg (abs_nonneg _) two_pos.le)).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ₁ (hlo s hs y) hexp.le)
          (div_nonneg (abs_nonneg _) two_pos.le)).trans (le_max_left _ _)
    exact mul_le_mul hrpow_le hux_b (abs_nonneg _) hB_nn

section SlabCharacteristics

variable {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T t s τ : ℝ} {u v : ℝ → ℝ → ℝ}

/-- On any slab $[0, T]$ containing $t$ and $\tau$, `charCurvePlus γ u t x τ` agrees with
`ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 T t x τ`. -/
theorem charCurvePlus_eq_nonautFlow_slab (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurvePlus γ u t x τ =
      ODE.nonautFlow (fun σ y ↦ lagrangianSoundSpeed γ (u σ y)) 0 T t x τ :=
  (soundSpeed_flowReg hsol).flow_max_eq ht hτ x
/-- On any slab $[0, T]$ containing $t$ and $\tau$, `charCurveMinus γ u t x τ` agrees with
`ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 T t x τ`. -/
theorem charCurveMinus_eq_nonautFlow_slab (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurveMinus γ u t x τ =
      ODE.nonautFlow (fun σ y ↦ -lagrangianSoundSpeed γ (u σ y)) 0 T t x τ :=
  (soundSpeed_flowReg hsol).neg.flow_max_eq ht hτ x

/-- Slab identification of `charCurvePlus` with component `1` of `DiagonalHyperbolic.diagCharFlow`
for the $2 \times 2$ diagonal Riemann-invariant system (`1 < γ`). -/
theorem charCurvePlus_eq_diagCharFlow (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurvePlus γ u t x τ =
      DiagonalHyperbolic.diagCharFlow (eulerDiagSpeed γ) (riemannField γ u v) 1 0 T t x τ := by
  have hreg := soundSpeed_flowReg hsol
  obtain ⟨K, _, hlip⟩ := hreg.exists_lip
  rw [charCurvePlus_eq_nonautFlow_slab hsol ht hτ x, DiagonalHyperbolic.diagCharFlow_def]
  have heq : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      eulerDiagSpeed γ σ y (riemannField γ u v σ y) 1 = lagrangianSoundSpeed γ (u σ y) :=
    fun σ hσ y ↦ by rw [eulerDiagSpeed_one, riemannField_zero, riemannField_one,
      specificVolumeOfRiemann_riemann hγ (hsol.1.u_pos hσ y) (v σ y)]
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt
    (F := fun σ y ↦ eulerDiagSpeed γ σ y (riemannField γ u v σ y) 1) ht
    (hreg.1.congr fun p hp ↦ heq p.1 hp.1 p.2)
    (fun σ hσ y₁ y₂ ↦ by rw [heq σ hσ y₁, heq σ hσ y₂]; exact hlip σ hσ y₁ y₂)
    (ODE.continuousOn_nonautFlow ht hreg.1 hlip x) (ODE.nonautFlow_init _ ht x)
    (fun σ hσ ↦ (heq σ hσ _).symm ▸ ODE.hasDerivWithinAt_nonautFlow ht hreg.1 hlip x hσ) hτ
/-- Slab identification of `charCurveMinus` with component `0` of `DiagonalHyperbolic.diagCharFlow`
for the $2 \times 2$ diagonal Riemann-invariant system (`1 < γ`). -/
theorem charCurveMinus_eq_diagCharFlow (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurveMinus γ u t x τ =
      DiagonalHyperbolic.diagCharFlow (eulerDiagSpeed γ) (riemannField γ u v) 0 0 T t x τ := by
  have hreg := (soundSpeed_flowReg hsol).neg
  obtain ⟨K, _, hlip⟩ := hreg.exists_lip
  rw [charCurveMinus_eq_nonautFlow_slab hsol ht hτ x, DiagonalHyperbolic.diagCharFlow_def]
  have heq : ∀ σ ∈ Icc 0 T, ∀ y : ℝ,
      eulerDiagSpeed γ σ y (riemannField γ u v σ y) 0 = -lagrangianSoundSpeed γ (u σ y) :=
    fun σ hσ y ↦ by rw [eulerDiagSpeed_zero, riemannField_zero, riemannField_one,
      specificVolumeOfRiemann_riemann hγ (hsol.1.u_pos hσ y) (v σ y)]
  exact ODE.eq_nonautFlow_of_hasDerivWithinAt
    (F := fun σ y ↦ eulerDiagSpeed γ σ y (riemannField γ u v σ y) 0) ht
    (hreg.1.congr fun p hp ↦ heq p.1 hp.1 p.2)
    (fun σ hσ y₁ y₂ ↦ by rw [heq σ hσ y₁, heq σ hσ y₂]; exact hlip σ hσ y₁ y₂)
    (ODE.continuousOn_nonautFlow ht hreg.1 hlip x) (ODE.nonautFlow_init _ ht x)
    (fun σ hσ ↦ (heq σ hσ _).symm ▸ ODE.hasDerivWithinAt_nonautFlow ht hreg.1 hlip x hσ) hτ
/-- Continuity of $\tau \mapsto x_+(\tau; t, x)$ on $[0, T]$ for $t \in [0, T]$. -/
theorem continuousOn_charCurvePlus (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (x : ℝ) : ContinuousOn (charCurvePlus γ u t x) (Icc 0 T) :=
  (soundSpeed_flowReg hsol).continuousOn_flow_max ht x
/-- Continuity of $\tau \mapsto x_-(\tau; t, x)$ on $[0, T]$ for $t \in [0, T]$. -/
theorem continuousOn_charCurveMinus (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (x : ℝ) : ContinuousOn (charCurveMinus γ u t x) (Icc 0 T) :=
  (soundSpeed_flowReg hsol).neg.continuousOn_flow_max ht x
/-- Characteristic ODE derivative $\frac{\mathrm{d}}{\mathrm{d}\tau} x_+(\tau; t, x) =
c(u(\tau, x_+(\tau; t, x)))$ within $[0, T]$. -/
theorem hasDerivWithinAt_charCurvePlus (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (charCurvePlus γ u t x)
      (lagrangianSoundSpeed γ (u τ (charCurvePlus γ u t x τ))) (Icc 0 T) τ :=
  (soundSpeed_flowReg hsol).hasDerivWithinAt_flow_max ht hτ x
/-- Characteristic ODE derivative $\frac{\mathrm{d}}{\mathrm{d}\tau} x_-(\tau; t, x) =
-c(u(\tau, x_-(\tau; t, x)))$ within $[0, T]$. -/
theorem hasDerivWithinAt_charCurveMinus (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (charCurveMinus γ u t x)
      (-lagrangianSoundSpeed γ (u τ (charCurveMinus γ u t x τ))) (Icc 0 T) τ :=
  (soundSpeed_flowReg hsol).neg.hasDerivWithinAt_flow_max ht hτ x
/-- Integral equation $x_+(\tau; t, x) = x + \int_t^\tau c(u(\sigma, x_+(\sigma; t, x)))\,
\mathrm{d}\sigma$ on $[0, T]$. -/
theorem charCurvePlus_eq_integral (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurvePlus γ u t x τ =
      x + ∫ σ in t..τ, lagrangianSoundSpeed γ (u σ (charCurvePlus γ u t x σ)) :=
  (soundSpeed_flowReg hsol).flow_max_eq_integral ht hτ x
/-- Integral equation $x_-(\tau; t, x) = x + \int_t^\tau -c(u(\sigma, x_-(\sigma; t, x)))\,
\mathrm{d}\sigma$ on $[0, T]$. -/
theorem charCurveMinus_eq_integral (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurveMinus γ u t x τ =
      x + ∫ σ in t..τ, -lagrangianSoundSpeed γ (u σ (charCurveMinus γ u t x σ)) :=
  (soundSpeed_flowReg hsol).neg.flow_max_eq_integral ht hτ x
/-- Flow groupoid law for `charCurvePlus`: restarting from time $s$ at $x_+(s; t, x)$ reproduces
$x_+(\tau; t, x)$ for $t, s, \tau \in [0, T]$. -/
theorem charCurvePlus_comp (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurvePlus γ u s (charCurvePlus γ u t x s) τ = charCurvePlus γ u t x τ :=
  (soundSpeed_flowReg hsol).flow_max_comp ht hs hτ x
/-- Flow groupoid law for `charCurveMinus`: restarting from time $s$ at $x_-(s; t, x)$ reproduces
$x_-(\tau; t, x)$ for $t, s, \tau \in [0, T]$. -/
theorem charCurveMinus_comp (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hs : s ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    charCurveMinus γ u s (charCurveMinus γ u t x s) τ = charCurveMinus γ u t x τ :=
  (soundSpeed_flowReg hsol).neg.flow_max_comp ht hs hτ x
/-- Strict positivity $\partial_x x_+(\tau; t, x) > 0$ of the spatial derivative of
`charCurvePlus` for $t, \tau \in [0, T]$. -/
theorem deriv_charCurvePlus_space_pos (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    0 < deriv (fun y ↦ charCurvePlus γ u t y τ) x :=
  (soundSpeed_flowReg hsol).deriv_flow_max_space_pos ht hτ x
/-- Strict spatial monotonicity of $x \mapsto x_+(\tau; t, x)$ for $t, \tau \in [0, T]$. -/
theorem strictMono_charCurvePlus (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
    StrictMono (fun x ↦ charCurvePlus γ u t x τ) :=
  (soundSpeed_flowReg hsol).strictMono_flow_max ht hτ
/-- Strict positivity $\partial_x x_-(\tau; t, x) > 0$ of the spatial derivative of
`charCurveMinus` for $t, \tau \in [0, T]$. -/
theorem deriv_charCurveMinus_space_pos (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    0 < deriv (fun y ↦ charCurveMinus γ u t y τ) x :=
  (soundSpeed_flowReg hsol).neg.deriv_flow_max_space_pos ht hτ x
/-- Strict spatial monotonicity of $x \mapsto x_-(\tau; t, x)$ for $t, \tau \in [0, T]$. -/
theorem strictMono_charCurveMinus (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
    StrictMono (fun x ↦ charCurveMinus γ u t x τ) :=
  (soundSpeed_flowReg hsol).neg.strictMono_flow_max ht hτ
/-- Along backward times $0 \le \tau \le t \le T$, the forward characteristic lies to the left of
its base point: $x_+(\tau; t, x) \le x$. -/
theorem charCurvePlus_le_self_of_le (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    charCurvePlus γ u t x τ ≤ x := by
  rw [charCurvePlus_eq_integral hsol ⟨hτ0.trans hτt, htT⟩ ⟨hτ0, hτt.trans htT⟩ x, integral_symm]
  have hint_nn : 0 ≤ ∫ σ in τ..t, lagrangianSoundSpeed γ (u σ (charCurvePlus γ u t x σ)) :=
    integral_nonneg hτt fun σ hσ ↦
      (lagrangianSoundSpeed_pos (hsol.1.u_pos ⟨hτ0.trans hσ.1, hσ.2.trans htT⟩ _)).le
  linarith
/-- Along backward times $0 \le \tau \le t \le T$, the backward characteristic lies to the right of
its base point: $x \le x_-(\tau; t, x)$. -/
theorem self_le_charCurveMinus_of_le (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    x ≤ charCurveMinus γ u t x τ := by
  rw [charCurveMinus_eq_integral hsol ⟨hτ0.trans hτt, htT⟩ ⟨hτ0, hτt.trans htT⟩ x, integral_symm,
    intervalIntegral.integral_neg, neg_neg]
  have hint_nn : 0 ≤ ∫ σ in τ..t, lagrangianSoundSpeed γ (u σ (charCurveMinus γ u t x σ)) :=
    integral_nonneg hτt fun σ hσ ↦
      (lagrangianSoundSpeed_pos (hsol.1.u_pos ⟨hτ0.trans hσ.1, hσ.2.trans htT⟩ _)).le
  linarith
/-- Backward characteristic ordering: for $0 \le \tau \le t \le T$,
$x_+(\tau; t, x) \le x_-(\tau; t, x)$. -/
theorem charCurvePlus_le_charCurveMinus_of_le
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) (x : ℝ) :
    charCurvePlus γ u t x τ ≤ charCurveMinus γ u t x τ :=
  (charCurvePlus_le_self_of_le hsol hτ0 hτt htT x).trans
    (self_le_charCurveMinus_of_le hsol hτ0 hτt htT x)
/-- Backward trapping of `charCurvePlus` in `exteriorDomainPlus`: if $0 \le \tau \le t \le T$ and
$x \in \Omega_{+, x_0}(t)$, then $x_+(\tau; t, x) \in \Omega_{+, x_0}(\tau)$. -/
theorem charCurvePlus_mem_exteriorDomainPlus_of_mem
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x₀ x : ℝ}
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    charCurvePlus γ u t x τ ∈ exteriorDomainPlus γ u x₀ τ := by
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  have hτ : τ ∈ Icc 0 T := ⟨hτ0, hτt.trans htT⟩
  rw [mem_exteriorDomainPlus_iff, ← charCurvePlus_comp hsol ⟨le_rfl, hsol.1.nonneg⟩ ht hτ x₀]
  exact (strictMono_charCurvePlus hsol ht hτ).monotone (mem_exteriorDomainPlus_iff.mp hx)
/-- Backward trapping of `charCurveMinus` in `exteriorDomainPlus`: if $0 \le \tau \le t \le T$ and
$x \in \Omega_{+, x_0}(t)$, then $x_-(\tau; t, x) \in \Omega_{+, x_0}(\tau)$. -/
theorem charCurveMinus_mem_exteriorDomainPlus_of_mem
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x₀ x : ℝ}
    (hx : x ∈ exteriorDomainPlus γ u x₀ t) :
    charCurveMinus γ u t x τ ∈ exteriorDomainPlus γ u x₀ τ :=
  (charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hτ0 hτt htT hx).trans
    (charCurvePlus_le_charCurveMinus_of_le hsol hτ0 hτt htT x)
/-- Backward trapping of `charCurveMinus` in `exteriorDomainMinus`: if $0 \le \tau \le t \le T$ and
$x \in \Omega_{-, x_0}(t)$, then $x_-(\tau; t, x) \in \Omega_{-, x_0}(\tau)$. -/
theorem charCurveMinus_mem_exteriorDomainMinus_of_mem
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x₀ x : ℝ}
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    charCurveMinus γ u t x τ ∈ exteriorDomainMinus γ u x₀ τ := by
  have ht : t ∈ Icc 0 T := ⟨hτ0.trans hτt, htT⟩
  have hτ : τ ∈ Icc 0 T := ⟨hτ0, hτt.trans htT⟩
  rw [mem_exteriorDomainMinus_iff, ← charCurveMinus_comp hsol ⟨le_rfl, hsol.1.nonneg⟩ ht hτ x₀]
  exact (strictMono_charCurveMinus hsol ht hτ).monotone (mem_exteriorDomainMinus_iff.mp hx)
/-- Backward trapping of `charCurvePlus` in `exteriorDomainMinus`: if $0 \le \tau \le t \le T$ and
$x \in \Omega_{-, x_0}(t)$, then $x_+(\tau; t, x) \in \Omega_{-, x_0}(\tau)$. -/
theorem charCurvePlus_mem_exteriorDomainMinus_of_mem
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x₀ x : ℝ}
    (hx : x ∈ exteriorDomainMinus γ u x₀ t) :
    charCurvePlus γ u t x τ ∈ exteriorDomainMinus γ u x₀ τ :=
  (charCurvePlus_le_charCurveMinus_of_le hsol hτ0 hτt htT x).trans
    (charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hτ0 hτt htT hx)
/-- Backward trapping of `charCurvePlus` in `exteriorDomain`: if $0 \le \tau \le t \le T$ and
$x \in \Omega(t)$, then $x_+(\tau; t, x) \in \Omega(\tau)$. -/
theorem charCurvePlus_mem_exteriorDomain_of_mem
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ} (hx : x ∈ exteriorDomain γ u t) :
    charCurvePlus γ u t x τ ∈ exteriorDomain γ u τ :=
  hx.elim (fun h ↦ Or.inl (charCurvePlus_mem_exteriorDomainPlus_of_mem hsol hτ0 hτt htT h))
    (fun h ↦ Or.inr (charCurvePlus_mem_exteriorDomainMinus_of_mem hsol hτ0 hτt htT h))
/-- Backward trapping of `charCurveMinus` in `exteriorDomain`: if $0 \le \tau \le t \le T$ and
$x \in \Omega(t)$, then $x_-(\tau; t, x) \in \Omega(\tau)$. -/
theorem charCurveMinus_mem_exteriorDomain_of_mem
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hτ0 : 0 ≤ τ) (hτt : τ ≤ t) (htT : t ≤ T) {x : ℝ} (hx : x ∈ exteriorDomain γ u t) :
    charCurveMinus γ u t x τ ∈ exteriorDomain γ u τ :=
  hx.elim (fun h ↦ Or.inl (charCurveMinus_mem_exteriorDomainPlus_of_mem hsol hτ0 hτt htT h))
    (fun h ↦ Or.inr (charCurveMinus_mem_exteriorDomainMinus_of_mem hsol hτ0 hτt htT h))

end SlabCharacteristics

end CharacteristicsAndDomains

/-! ### 4. Integrating Factors, Weighted Duhamel Identities, and Derivative Laws -/

section WeightedDuhamelAndDerivatives

/-- Forward integrating factor $A_+(\tau, t, x) = \exp\bigl(\int_0^\tau \frac{1}{2}
a(\sigma, x_+(\sigma; t, x))\,\mathrm{d}\sigma\bigr)$. -/
def dampingFactorPlus (γ : ℝ) (a u : ℝ → ℝ → ℝ) (τ t x : ℝ) : ℝ :=
  Real.exp (∫ σ in (0 : ℝ)..τ, a σ (charCurvePlus γ u t x σ) / 2)
/-- Backward integrating factor $A_-(\tau, t, x) = \exp\bigl(\int_0^\tau \frac{1}{2}
a(\sigma, x_-(\sigma; t, x))\,\mathrm{d}\sigma\bigr)$. -/
def dampingFactorMinus (γ : ℝ) (a u : ℝ → ℝ → ℝ) (τ t x : ℝ) : ℝ :=
  Real.exp (∫ σ in (0 : ℝ)..τ, a σ (charCurveMinus γ u t x σ) / 2)
/-- Defining equation for `dampingFactorPlus`. -/
theorem dampingFactorPlus_def (γ : ℝ) (a u : ℝ → ℝ → ℝ) (τ t x : ℝ) :
    dampingFactorPlus γ a u τ t x =
      Real.exp (∫ σ in (0 : ℝ)..τ, a σ (charCurvePlus γ u t x σ) / 2) := by rfl
/-- Defining equation for `dampingFactorMinus`. -/
theorem dampingFactorMinus_def (γ : ℝ) (a u : ℝ → ℝ → ℝ) (τ t x : ℝ) :
    dampingFactorMinus γ a u τ t x =
      Real.exp (∫ σ in (0 : ℝ)..τ, a σ (charCurveMinus γ u t x σ) / 2) := by rfl
@[simp, grind =] theorem dampingFactorPlus_zero (γ : ℝ) (a u : ℝ → ℝ → ℝ) (t x : ℝ) :
    dampingFactorPlus γ a u 0 t x = 1 := by simp [dampingFactorPlus_def]
@[simp, grind =] theorem dampingFactorMinus_zero (γ : ℝ) (a u : ℝ → ℝ → ℝ) (t x : ℝ) :
    dampingFactorMinus γ a u 0 t x = 1 := by simp [dampingFactorMinus_def]
/-- Strict positivity of `dampingFactorPlus`. -/
theorem dampingFactorPlus_pos (γ : ℝ) (a u : ℝ → ℝ → ℝ) (τ t x : ℝ) :
    0 < dampingFactorPlus γ a u τ t x := Real.exp_pos _
/-- Strict positivity of `dampingFactorMinus`. -/
theorem dampingFactorMinus_pos (γ : ℝ) (a u : ℝ → ℝ → ℝ) (τ t x : ℝ) :
    0 < dampingFactorMinus γ a u τ t x := Real.exp_pos _

private lemma hasDerivWithinAt_slab_along_curve {F : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    {Φ : ℝ → ℝ} {t c : ℝ} (ht : t ∈ Icc 0 T) (hΦ : HasDerivWithinAt Φ c (Icc 0 T) t) :
    HasDerivWithinAt (fun τ ↦ F τ (Φ τ))
      (derivWithin (fun τ ↦ F τ (Φ t)) (Icc 0 T) t + c * deriv (fun y ↦ F t y) (Φ t))
      (Icc 0 T) t := by
  have hp : (t, Φ t) ∈ DiagonalHyperbolic.spaceTimeSlab 0 T :=
    DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht
  have hdf := (hF.differentiableOn one_ne_zero (t, Φ t) hp).hasFDerivWithinAt
  have h1 := hasDerivWithinAt_slab_time hF ht (Φ t)
  have h2 := hdf.comp_hasDerivWithinAt (Φ t)
    ((hasDerivAt_const (Φ t) t).prodMk (hasDerivAt_id (Φ t)) |>.hasDerivWithinAt (s := univ))
    fun _ _ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr ht
  change HasDerivWithinAt (fun y ↦ F t y) _ univ (Φ t) at h2
  have hchain := hdf.comp_hasDerivWithinAt t ((hasDerivWithinAt_id t (Icc 0 T)).prodMk hΦ)
    fun _ hτ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hτ
  refine hchain.congr_deriv ?_
  rw [show ((1 : ℝ), c) = (1, 0) + c • ((0 : ℝ), (1 : ℝ)) by simp, map_add, map_smul, smul_eq_mul,
    ← h1.derivWithin (uniqueDiffOn_Icc hT t ht), ← (hasDerivWithinAt_univ.mp h2).deriv]

private lemma hasDerivWithinAt_exp_half_integral {b : ℝ → ℝ} {T τ : ℝ}
    (hb_cont : ContinuousOn b (Icc 0 T)) (hτ : τ ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ Real.exp (∫ σ in (0 : ℝ)..r, b σ / 2))
      (Real.exp (∫ σ in (0 : ℝ)..τ, b σ / 2) * (b τ / 2)) (Icc 0 T) τ := by
  have hT_nn : 0 ≤ T := hτ.1.trans hτ.2
  let b_ext : ℝ → ℝ := fun r ↦ b (Set.projIcc 0 T hT_nn r) / 2
  have hb_ext : Continuous b_ext :=
    ((hb_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT_nn)))
      fun r ↦ (Set.projIcc 0 T hT_nn r).2).div_const 2)
  have hA_eq : ∀ r ∈ Icc 0 T, Real.exp (∫ σ in (0 : ℝ)..r, b_ext σ) =
      Real.exp (∫ σ in (0 : ℝ)..r, b σ / 2) := fun r hr ↦
    congrArg Real.exp (integral_congr fun σ hσ ↦ by
      simp [b_ext, Set.projIcc_of_mem hT_nn (uIcc_subset_Icc ⟨le_rfl, hT_nn⟩ hr hσ)])
  have hd := (hb_ext.integral_hasStrictDerivAt 0 τ).hasDerivAt.exp.hasDerivWithinAt (s := Icc 0 T)
  simpa only [hA_eq τ hτ, b_ext, Set.projIcc_of_mem hT_nn hτ] using
    hd.congr (fun r hr ↦ (hA_eq r hr).symm) (hA_eq τ hτ).symm

private lemma weighted_transport_duhamel {f g : ℝ → ℝ → ℝ} {Φ b : ℝ → ℝ} {T t : ℝ}
    (ht : t ∈ Icc 0 T)
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hg : ContinuousOn (Function.uncurry g) (DiagonalHyperbolic.spaceTimeSlab 0 T))
    (hΦ_cont : ContinuousOn Φ (Icc 0 T)) (hb_cont : ContinuousOn b (Icc 0 T))
    {c : ℝ → ℝ} (hΦ_deriv : ∀ σ ∈ Ioo 0 T, HasDerivAt Φ (c σ) σ)
    (hpde : ∀ σ ∈ Ioo 0 T,
      deriv (fun τ ↦ f τ (Φ σ)) σ + c σ * deriv (fun y ↦ f σ y) (Φ σ) =
        -(b σ / 2) * (f σ (Φ σ) + g σ (Φ σ))) :
    Real.exp (∫ σ in (0 : ℝ)..t, b σ / 2) * f t (Φ t) =
      f 0 (Φ 0) - ∫ τ in (0 : ℝ)..t,
        Real.exp (∫ σ in (0 : ℝ)..τ, b σ / 2) * b τ * g τ (Φ τ) / 2 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp
  have hT_pos : 0 < T := ht_pos.trans_le ht.2
  let A : ℝ → ℝ := fun τ ↦ Real.exp (∫ σ in (0 : ℝ)..τ, b σ / 2)
  have hA_d : ∀ τ ∈ Icc 0 T, HasDerivWithinAt A (A τ * (b τ / 2)) (Icc 0 T) τ :=
    fun τ hτ ↦ hasDerivWithinAt_exp_half_integral hb_cont hτ
  have hpath : MapsTo (fun σ : ℝ ↦ (σ, Φ σ)) (Icc 0 T) (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    fun _ hσ ↦ DiagonalHyperbolic.mem_spaceTimeSlab.mpr hσ
  have hf_on : ContinuousOn (fun σ ↦ f σ (Φ σ)) (Icc 0 T) :=
    hf.continuousOn.comp (continuousOn_id.prodMk hΦ_cont) hpath
  have hg_on : ContinuousOn (fun σ ↦ g σ (Φ σ)) (Icc 0 T) :=
    hg.comp (continuousOn_id.prodMk hΦ_cont) hpath
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hA_cont : ContinuousOn A (Icc 0 t) := fun τ hτ ↦ ((hA_d τ (hsub hτ)).mono hsub)
    |>.continuousWithinAt
  let ψ : ℝ → ℝ := fun τ ↦ A τ * f τ (Φ τ)
  let rhs : ℝ → ℝ := fun τ ↦ -(A τ * b τ * g τ (Φ τ) / 2)
  have hψ_cont : ContinuousOn ψ (Icc 0 t) := hA_cont.mul (hf_on.mono hsub)
  have hrhs_cont : ContinuousOn rhs (Icc 0 t) :=
    (((hA_cont.mul (hb_cont.mono hsub)).mul (hg_on.mono hsub)).div_const 2).neg
  have hψ_deriv : ∀ σ ∈ Ioo 0 t, HasDerivAt ψ (rhs σ) σ := fun σ hσ ↦ by
    have hσT : σ ∈ Ioo 0 T := ⟨hσ.1, hσ.2.trans_le ht.2⟩
    have hσ_icc : σ ∈ Icc 0 T := Ioo_subset_Icc_self hσT
    have hnhds : Icc 0 T ∈ 𝓝 σ := Icc_mem_nhds hσT.1 hσT.2
    have hf_d := (hasDerivWithinAt_slab_along_curve hT_pos hf hσ_icc
      (hΦ_deriv σ hσT).hasDerivWithinAt).hasDerivAt hnhds
    have hft_eq : derivWithin (fun τ ↦ f τ (Φ σ)) (Icc 0 T) σ = deriv (fun τ ↦ f τ (Φ σ)) σ :=
      ((hasDerivWithinAt_slab_time hf hσ_icc (Φ σ)).hasDerivAt hnhds).deriv.symm ▸
        (hasDerivWithinAt_slab_time hf hσ_icc (Φ σ)).derivWithin (uniqueDiffOn_Icc hT_pos σ hσ_icc)
    rw [hft_eq, hpde σ hσT] at hf_d
    exact (((hA_d σ hσ_icc).hasDerivAt hnhds).mul hf_d).congr_deriv (by dsimp only [rhs]; ring)
  have hftc := integral_eq_sub_of_hasDerivAt_of_le ht.1 hψ_cont hψ_deriv
    (hrhs_cont.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hψ0 : ψ 0 = f 0 (Φ 0) := by simp [ψ, A]
  have hint_eq : ∫ τ in (0 : ℝ)..t, rhs τ = -∫ τ in (0 : ℝ)..t, A τ * b τ * g τ (Φ τ) / 2 :=
    intervalIntegral.integral_neg
  dsimp only [ψ, A] at hftc hint_eq ⊢
  linarith

section DuhamelAndDerivLaws

variable {γ : ℝ} {a : ℝ → ℝ → ℝ} {u₀ v₀ : ℝ → ℝ} {T t τ x x₀ : ℝ} {u v : ℝ → ℝ → ℝ}

/-- Time derivative of `dampingFactorPlus` along $[0, T]$:
$\partial_\tau A_+(\tau, t, x) = A_+(\tau, t, x) \frac{a(\tau, x_+(\tau; t, x))}{2}$. -/
theorem hasDerivWithinAt_dampingFactorPlus
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ))
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun r ↦ dampingFactorPlus γ a u r t x)
      (dampingFactorPlus γ a u τ t x * (a τ (charCurvePlus γ u t x τ) / 2)) (Icc 0 T) τ :=
  hasDerivWithinAt_exp_half_integral
    (ha.comp (continuousOn_id.prodMk (continuousOn_charCurvePlus hsol ht x))
      fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩) hτ
/-- Time derivative of `dampingFactorMinus` along $[0, T]$:
$\partial_\tau A_-(\tau, t, x) = A_-(\tau, t, x) \frac{a(\tau, x_-(\tau; t, x))}{2}$. -/
theorem hasDerivWithinAt_dampingFactorMinus
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ))
    (ht : t ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun r ↦ dampingFactorMinus γ a u r t x)
      (dampingFactorMinus γ a u τ t x * (a τ (charCurveMinus γ u t x τ) / 2)) (Icc 0 T) τ :=
  hasDerivWithinAt_exp_half_integral
    (ha.comp (continuousOn_id.prodMk (continuousOn_charCurveMinus hsol ht x))
      fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩) hτ

/-- Weighted Duhamel transport identity for the backward Riemann invariant $r$ along
$x_-(\cdot; t, x)$ (`1 < γ`, continuous damping $a$ on $[0, \infty) \times \mathbb{R}$). -/
theorem dampingFactorMinus_mul_riemannR (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ)) (ht : t ∈ Icc 0 T) (x : ℝ) :
    dampingFactorMinus γ a u t t x * riemannR γ (u t x) (v t x) =
      riemannR γ (u₀ (charCurveMinus γ u t x 0)) (v₀ (charCurveMinus γ u t x 0)) -
        ∫ τ in (0 : ℝ)..t, dampingFactorMinus γ a u τ t x * a τ (charCurveMinus γ u t x τ) *
          riemannS γ (u τ (charCurveMinus γ u t x τ))
            (v τ (charCurveMinus γ u t x τ)) / 2 := by
  have hdiag := isClassicalDiagSolOn_riemannField hγ hsol.1
  have hr_c1 : ContDiffOn ℝ 1 (Function.uncurry fun τ y ↦ riemannR γ (u τ y) (v τ y))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp_contDiffOn
      hdiag.contDiffOn).congr fun p _ ↦ (riemannField_zero γ u v p.1 p.2).symm
  have hs_cont : ContinuousOn (Function.uncurry fun τ y ↦ riemannS γ (u τ y) (v τ y))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).continuous.comp_continuousOn
      hdiag.contDiffOn.continuousOn).congr fun p _ ↦ (riemannField_one γ u v p.1 p.2).symm
  have hΦ_cont := continuousOn_charCurveMinus hsol ht x
  have hb_cont : ContinuousOn (fun σ ↦ a σ (charCurveMinus γ u t x σ)) (Icc 0 T) :=
    ha.comp (continuousOn_id.prodMk hΦ_cont) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩
  have hΦ_deriv : ∀ σ ∈ Ioo 0 T, HasDerivAt (charCurveMinus γ u t x)
      (-lagrangianSoundSpeed γ (u σ (charCurveMinus γ u t x σ))) σ :=
    fun σ hσ ↦ (hasDerivWithinAt_charCurveMinus hsol ht (Ioo_subset_Icc_self hσ) x).hasDerivAt
      (Icc_mem_nhds hσ.1 hσ.2)
  have hpde : ∀ σ ∈ Ioo 0 T,
      deriv (fun τ ↦ riemannR γ (u τ (charCurveMinus γ u t x σ))
          (v τ (charCurveMinus γ u t x σ))) σ +
        (-lagrangianSoundSpeed γ (u σ (charCurveMinus γ u t x σ))) *
          deriv (fun y ↦ riemannR γ (u σ y) (v σ y)) (charCurveMinus γ u t x σ) =
        -(a σ (charCurveMinus γ u t x σ) / 2) *
          (riemannR γ (u σ (charCurveMinus γ u t x σ)) (v σ (charCurveMinus γ u t x σ)) +
            riemannS γ (u σ (charCurveMinus γ u t x σ)) (v σ (charCurveMinus γ u t x σ))) := by
    intro σ hσ
    simpa only [riemannField_zero, riemannField_one, eulerDiagSpeed_zero, eulerDiagSource_apply,
      specificVolumeOfRiemann_riemann hγ (hsol.1.u_pos (Ioo_subset_Icc_self hσ) _) _] using
      hdiag.pde_interior hσ (charCurveMinus γ u t x σ) 0
  simpa only [dampingFactorMinus_def, charCurveMinus_self γ u ht.1 x, hsol.1.init_u,
    hsol.1.init_v] using weighted_transport_duhamel ht hr_c1 hs_cont hΦ_cont hb_cont hΦ_deriv hpde
/-- Weighted Duhamel transport identity for the forward Riemann invariant $s$ along
$x_+(\cdot; t, x)$ (`1 < γ`, continuous damping $a$ on $[0, \infty) \times \mathbb{R}$). -/
theorem dampingFactorPlus_mul_riemannS (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : ContinuousOn (Function.uncurry a) (Ici 0 ×ˢ univ)) (ht : t ∈ Icc 0 T) (x : ℝ) :
    dampingFactorPlus γ a u t t x * riemannS γ (u t x) (v t x) =
      riemannS γ (u₀ (charCurvePlus γ u t x 0)) (v₀ (charCurvePlus γ u t x 0)) -
        ∫ τ in (0 : ℝ)..t, dampingFactorPlus γ a u τ t x * a τ (charCurvePlus γ u t x τ) *
          riemannR γ (u τ (charCurvePlus γ u t x τ))
            (v τ (charCurvePlus γ u t x τ)) / 2 := by
  have hdiag := isClassicalDiagSolOn_riemannField hγ hsol.1
  have hs_c1 : ContDiffOn ℝ 1 (Function.uncurry fun τ y ↦ riemannS γ (u τ y) (v τ y))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp_contDiffOn
      hdiag.contDiffOn).congr fun p _ ↦ (riemannField_one γ u v p.1 p.2).symm
  have hr_cont : ContinuousOn (Function.uncurry fun τ y ↦ riemannR γ (u τ y) (v τ y))
      (DiagonalHyperbolic.spaceTimeSlab 0 T) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp_continuousOn
      hdiag.contDiffOn.continuousOn).congr fun p _ ↦ (riemannField_zero γ u v p.1 p.2).symm
  have hΦ_cont := continuousOn_charCurvePlus hsol ht x
  have hb_cont : ContinuousOn (fun σ ↦ a σ (charCurvePlus γ u t x σ)) (Icc 0 T) :=
    ha.comp (continuousOn_id.prodMk hΦ_cont) fun _ hσ ↦ ⟨hσ.1, mem_univ _⟩
  have hΦ_deriv : ∀ σ ∈ Ioo 0 T, HasDerivAt (charCurvePlus γ u t x)
      (lagrangianSoundSpeed γ (u σ (charCurvePlus γ u t x σ))) σ :=
    fun σ hσ ↦ (hasDerivWithinAt_charCurvePlus hsol ht (Ioo_subset_Icc_self hσ) x).hasDerivAt
      (Icc_mem_nhds hσ.1 hσ.2)
  have hpde : ∀ σ ∈ Ioo 0 T,
      deriv (fun τ ↦ riemannS γ (u τ (charCurvePlus γ u t x σ))
          (v τ (charCurvePlus γ u t x σ))) σ +
        lagrangianSoundSpeed γ (u σ (charCurvePlus γ u t x σ)) *
          deriv (fun y ↦ riemannS γ (u σ y) (v σ y)) (charCurvePlus γ u t x σ) =
        -(a σ (charCurvePlus γ u t x σ) / 2) *
          (riemannS γ (u σ (charCurvePlus γ u t x σ)) (v σ (charCurvePlus γ u t x σ)) +
            riemannR γ (u σ (charCurvePlus γ u t x σ)) (v σ (charCurvePlus γ u t x σ))) := by
    intro σ hσ
    rw [add_comm (riemannS _ _ _)]
    simpa only [riemannField_zero, riemannField_one, eulerDiagSpeed_one, eulerDiagSource_apply,
      specificVolumeOfRiemann_riemann hγ (hsol.1.u_pos (Ioo_subset_Icc_self hσ) _) _] using
      hdiag.pde_interior hσ (charCurvePlus γ u t x σ) 1
  simpa only [dampingFactorPlus_def, charCurvePlus_self γ u ht.1 x, hsol.1.init_u,
    hsol.1.init_v] using weighted_transport_duhamel ht hs_c1 hr_cont hΦ_cont hb_cont hΦ_deriv hpde
/-- Specialization of `dampingFactorMinus_mul_riemannR` to `IsBoundedC1HalfSpace a`. -/
theorem dampingFactorMinus_mul_riemannR_of_boundedC1 (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : IsBoundedC1HalfSpace a) (ht : t ∈ Icc 0 T) (x : ℝ) :
    dampingFactorMinus γ a u t t x * riemannR γ (u t x) (v t x) =
      riemannR γ (u₀ (charCurveMinus γ u t x 0)) (v₀ (charCurveMinus γ u t x 0)) -
        ∫ τ in (0 : ℝ)..t, dampingFactorMinus γ a u τ t x * a τ (charCurveMinus γ u t x τ) *
          riemannS γ (u τ (charCurveMinus γ u t x τ))
            (v τ (charCurveMinus γ u t x τ)) / 2 :=
  dampingFactorMinus_mul_riemannR hγ hsol (isBoundedC1HalfSpace_iff.mp ha).1.continuousOn ht x
/-- Specialization of `dampingFactorPlus_mul_riemannS` to `IsBoundedC1HalfSpace a`. -/
theorem dampingFactorPlus_mul_riemannS_of_boundedC1 (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (ha : IsBoundedC1HalfSpace a) (ht : t ∈ Icc 0 T) (x : ℝ) :
    dampingFactorPlus γ a u t t x * riemannS γ (u t x) (v t x) =
      riemannS γ (u₀ (charCurvePlus γ u t x 0)) (v₀ (charCurvePlus γ u t x 0)) -
        ∫ τ in (0 : ℝ)..t, dampingFactorPlus γ a u τ t x * a τ (charCurvePlus γ u t x τ) *
          riemannR γ (u τ (charCurvePlus γ u t x τ))
            (v τ (charCurvePlus γ u t x τ)) / 2 :=
  dampingFactorPlus_mul_riemannS hγ hsol (isBoundedC1HalfSpace_iff.mp ha).1.continuousOn ht x
/-- Spatial derivative law $r_x(t, x) = u_t(t, x) + c(u(t, x)) u_x(t, x)$ for $1 < \gamma$ and
$0 < T$. -/
theorem deriv_riemannR_space (hγ : 1 < γ)
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ riemannR γ (u t y) (v t y)) x =
      derivWithin (fun τ ↦ u τ x) (Icc 0 T) t +
        lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x := by
  rw [(hasDerivAt_riemannR_comp hγ (hsol.u_pos ht x)
    (hsol.hasDerivAt_u_space ht x) (hsol.hasDerivAt_v_space ht x)).deriv]
  linarith [(hsol.pde_of_pos hT ht x).1]
/-- Spatial derivative law $s_x(t, x) = u_t(t, x) - c(u(t, x)) u_x(t, x)$ for $1 < \gamma$ and
$0 < T$. -/
theorem deriv_riemannS_space (hγ : 1 < γ)
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ riemannS γ (u t y) (v t y)) x =
      derivWithin (fun τ ↦ u τ x) (Icc 0 T) t -
        lagrangianSoundSpeed γ (u t x) * deriv (fun y ↦ u t y) x := by
  rw [(hasDerivAt_riemannS_comp hγ (hsol.u_pos ht x)
    (hsol.hasDerivAt_u_space ht x) (hsol.hasDerivAt_v_space ht x)).deriv]
  linarith [(hsol.pde_of_pos hT ht x).1]
/-- Reconstruction of $u_x(t, x)$ from $(r_x, s_x)$: $u_x = (r_x - s_x) / (2 c(u))$. -/
theorem deriv_u_space_eq_sub_div_soundSpeed (hγ : 1 < γ)
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ u t y) x =
      (deriv (fun y ↦ riemannR γ (u t y) (v t y)) x -
        deriv (fun y ↦ riemannS γ (u t y) (v t y)) x) /
        (2 * lagrangianSoundSpeed γ (u t x)) := by
  have hc : lagrangianSoundSpeed γ (u t x) ≠ 0 := (lagrangianSoundSpeed_pos (hsol.u_pos ht x)).ne'
  rw [deriv_riemannR_space hγ hsol hT ht x, deriv_riemannS_space hγ hsol hT ht x]
  field_simp [hc]; ring
/-- Reconstruction of $u_t(t, x)$ from $(r_x, s_x)$: $u_t = (r_x + s_x) / 2$. -/
theorem derivWithin_u_time_eq_add_div (hγ : 1 < γ)
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    derivWithin (fun τ ↦ u τ x) (Icc 0 T) t =
      (deriv (fun y ↦ riemannR γ (u t y) (v t y)) x +
        deriv (fun y ↦ riemannS γ (u t y) (v t y)) x) / 2 := by
  rw [deriv_riemannR_space hγ hsol hT ht x, deriv_riemannS_space hγ hsol hT ht x]; ring
/-- Reconstruction of $v_x(t, x)$ from $(r_x, s_x)$: $v_x = (r_x + s_x) / 2$. -/
theorem deriv_v_space_eq_add_div (hγ : 1 < γ)
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    deriv (fun y ↦ v t y) x =
      (deriv (fun y ↦ riemannR γ (u t y) (v t y)) x +
        deriv (fun y ↦ riemannS γ (u t y) (v t y)) x) / 2 := by
  linarith [derivWithin_u_time_eq_add_div hγ hsol hT ht x, (hsol.pde_of_pos hT ht x).1]
/-- Reconstruction of $v_t(t, x)$ from $(r_x, s_x)$ and damping:
$v_t = \frac{1}{2} c(u) (r_x - s_x) - a(t, x) v(t, x)$. -/
theorem derivWithin_v_time_eq_riemann (hγ : 1 < γ)
    (hsol : IsClassicalEulerDampedSolOn γ a u₀ v₀ T u v) (hT : 0 < T) (ht : t ∈ Icc 0 T) (x : ℝ) :
    derivWithin (fun τ ↦ v τ x) (Icc 0 T) t =
      lagrangianSoundSpeed γ (u t x) *
        (deriv (fun y ↦ riemannR γ (u t y) (v t y)) x -
          deriv (fun y ↦ riemannS γ (u t y) (v t y)) x) / 2 - a t x * v t x := by
  have hpde := (hsol.pde_of_pos hT ht x).2
  rw [deriv_lagrangianPressure_eq_neg_sq_soundSpeed (by positivity) (hsol.u_pos ht x)] at hpde
  rw [deriv_riemannR_space hγ hsol hT ht x, deriv_riemannS_space hγ hsol hT ht x]
  linarith
/-- Characteristic antiderivative identity along $x_-(\cdot; 0, x_0)$ for $1 < \gamma$ and
$0 < T$: $\frac{\mathrm{d}}{\mathrm{d}t} \theta_\gamma(u(t, x_-(t; 0, x_0))) =
\sqrt{c(u(t, x_-(t; 0, x_0)))} s_x(t, x_-(t; 0, x_0))$. -/
theorem hasDerivWithinAt_thetaAux_charCurveMinus (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt (fun τ ↦ thetaAux γ (u τ (charCurveMinus γ u 0 x₀ τ)))
      (Real.sqrt (lagrangianSoundSpeed γ (u t (charCurveMinus γ u 0 x₀ t))) *
        deriv (fun y ↦ riemannS γ (u t y) (v t y)) (charCurveMinus γ u 0 x₀ t))
      (Icc 0 T) t := by
  have hΦ := hasDerivWithinAt_charCurveMinus hsol ⟨le_rfl, hT.le⟩ ht x₀
  have hu_along := hasDerivWithinAt_slab_along_curve hT hsol.1.contDiffOn_u ht hΦ
  have hsx := deriv_riemannS_space hγ hsol.1 hT ht (charCurveMinus γ u 0 x₀ t)
  have hu_eq : derivWithin (fun τ ↦ u τ (charCurveMinus γ u 0 x₀ t)) (Icc 0 T) t +
      -lagrangianSoundSpeed γ (u t (charCurveMinus γ u 0 x₀ t)) *
        deriv (fun y ↦ u t y) (charCurveMinus γ u 0 x₀ t) =
      deriv (fun y ↦ riemannS γ (u t y) (v t y)) (charCurveMinus γ u 0 x₀ t) := by linarith
  rw [hu_eq] at hu_along
  exact (hasDerivAt_thetaAux (hsol.1.u_pos ht (charCurveMinus γ u 0 x₀ t))).comp_hasDerivWithinAt
    t hu_along
/-- Characteristic antiderivative identity along $x_+(\cdot; 0, x_0)$ for $1 < \gamma$ and
$0 < T$: $\frac{\mathrm{d}}{\mathrm{d}t} \theta_\gamma(u(t, x_+(t; 0, x_0))) =
\sqrt{c(u(t, x_+(t; 0, x_0)))} r_x(t, x_+(t; 0, x_0))$. -/
theorem hasDerivWithinAt_thetaAux_charCurvePlus (hγ : 1 < γ)
    (hsol : IsSeparatedVacuumEulerSolOn γ a u₀ v₀ T u v)
    (hT : 0 < T) (ht : t ∈ Icc 0 T) (x₀ : ℝ) :
    HasDerivWithinAt (fun τ ↦ thetaAux γ (u τ (charCurvePlus γ u 0 x₀ τ)))
      (Real.sqrt (lagrangianSoundSpeed γ (u t (charCurvePlus γ u 0 x₀ t))) *
        deriv (fun y ↦ riemannR γ (u t y) (v t y)) (charCurvePlus γ u 0 x₀ t))
      (Icc 0 T) t := by
  have hΦ := hasDerivWithinAt_charCurvePlus hsol ⟨le_rfl, hT.le⟩ ht x₀
  have hu_along := hasDerivWithinAt_slab_along_curve hT hsol.1.contDiffOn_u ht hΦ
  have hrx := deriv_riemannR_space hγ hsol.1 hT ht (charCurvePlus γ u 0 x₀ t)
  rw [← hrx] at hu_along
  exact (hasDerivAt_thetaAux (hsol.1.u_pos ht (charCurvePlus γ u 0 x₀ t))).comp_hasDerivWithinAt
    t hu_along

end DuhamelAndDerivLaws

end WeightedDuhamelAndDerivatives

end Papers.arxiv_2212_11072
