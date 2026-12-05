module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.Isentropic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Damped Compressible Euler Equations, Symmetric Hyperbolic Reformulation,
# and Finite Speed of Propagation (`arXiv:2211.11377v1`)

Classical $C^1([0, T) \times \mathbb{R}^n)$ positive-density solutions to the multidimensional
isentropic compressible Euler equations with time-dependent damping on $\mathbb{R}^n$, lifespan,
symmetric hyperbolic reformulation, and unconditional finite speed of propagation under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2211_11377.IsDampedEulerSolution`,
  `Papers.arxiv_2211_11377.isDampedEulerSolution_def`,
  `Papers.arxiv_2211_11377.isDampedEulerSolution_iff`,
  `Papers.arxiv_2211_11377.eulerLifespan`, `Papers.arxiv_2211_11377.eulerLifespan_def`,
  `Papers.arxiv_2211_11377.isDampedEulerSolution_quiescent`,
  `Papers.arxiv_2211_11377.eulerLifespan_quiescent`: classical $C^1([0, T) \times \mathbb{R}^n)$
  positive-density solutions, lifespan in `WithTop ℝ`, and global quiescent solution.
- `Papers.arxiv_2211_11377.eulerSoundSpeed`, `Papers.arxiv_2211_11377.eulerThetaVar`,
  `Papers.arxiv_2211_11377.isDampedEulerSolution_iff_rmain`,
  `Papers.arxiv_2211_11377.IsDampedEulerSolution.rmain`: sound speed $\sigma(\rho)$, variable
  $\theta$, and symmetric hyperbolic $(\theta, u)$ reformulation.
- `Papers.arxiv_2211_11377.dampedEuler_finite_speed_of_propagation`,
  `Papers.arxiv_2211_11377.dampedEuler_finite_speed_of_propagation_unit`: unconditional finite
  speed of propagation at normalized sound speed $1$.

## Source correspondence

Sections 1 and 3 of N.-A. Lai and N. M. Schiavone, *Lifespan estimates for the compressible Euler
equations with damping via Orlicz spaces techniques* (`arXiv:2211.11377v1`,
`20221121_LaiSchiavone.tex`):
- `\label{main}`:
  `IsDampedEulerSolution`, `eulerLifespan`, `isDampedEulerSolution_quiescent`.
- `\label{data}`: compact-support assumption in `dampedEuler_finite_speed_of_propagation`.
- `\label{rmain}`: `eulerSoundSpeed`, `eulerThetaVar`, `isDampedEulerSolution_iff_rmain`,
  `IsDampedEulerSolution.rmain`.
- `\label{eq:supp_rho}`: `dampedEuler_finite_speed_of_propagation`,
  `dampedEuler_finite_speed_of_propagation_unit`.

## Formalization Notes

In `\label{data}` (`20221121_LaiSchiavone.tex`, line 1108, `arXiv:2211.11377v1`), the compact
support hypothesis is written as $\mathrm{supp}(\rho_0 - \overline{\rho}), \mathrm{supp}\,u_0
\subseteq \{x \in \mathbb{R}^n : \|x\| \le R\}$, whereas `\label{eq:main_data}` specifies
$\rho(0, x) = \overline{\rho} + \varepsilon \rho_0(x)$ and Section 3 (line 1422) requires
$\mathrm{supp}\,\theta_0 \subseteq \{|x| \le 1\}$. For $\overline{\rho} = 1$, $\varepsilon \neq 0$,
taking $\rho_0(x) = 1$ outside $\{|x| \le R\}$ yields $\rho(0, x) = 1 + \varepsilon \neq 1$,
violating `\label{eq:supp_rho}` (`supp_rho0_sub_one_counterexample`); the intended condition is
$\mathrm{supp}\,\rho_0, \mathrm{supp}\,u_0 \subseteq \{\|x\| \le R\}$.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2211_11377

/-! ### 1. Damped Compressible Euler System and Lifespan -/

section DampedEulerSystem

/-- Classical $C^1([0, T) \times \mathbb{R}^n)$ positive-density solution $(\rho, u)$ to the damped
isentropic compressible Euler system with pressure $p(\rho) = A\rho^\gamma$, damping
$\mu (1 + t)^{-\lambda}$, and initial perturbation $(\overline{\rho} + \varepsilon \rho_0,
\varepsilon u_0)$, bounded on every compact time subinterval $[0, T_0] \times \mathbb{R}^n$. -/
def IsDampedEulerSolution {n : ℕ} (γ A rhoBar μ lam ε T : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  0 < T ∧ ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ) ∧
  ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ) ∧ (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) ∧
  (∀ T₀ ∈ Ioo 0 T, Bornology.IsBounded
    ((fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (ρ p.1 p.2, u p.1 p.2)) '' (Icc 0 T₀ ×ˢ univ))) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ ρ s x) t +
    ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1) = 0) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, ∀ i : Fin n, deriv (fun s ↦ ρ s x * u s x i) t +
    (∑ j : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i * u t y j) x (EuclideanSpace.single j 1)) +
    fderiv ℝ (fun y ↦ A * (ρ t y) ^ γ) x (EuclideanSpace.single i 1) +
    (μ / (1 + t) ^ lam) * (ρ t x * u t x i) = 0) ∧
  (∀ x, u 0 x = ε • u₀ x ∧ ρ 0 x = rhoBar + ε * ρ₀ x)

theorem isDampedEulerSolution_def {n : ℕ} (γ A rhoBar μ lam ε T : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u =
      (0 < T ∧ ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ) ∧
      ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ) ∧ (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) ∧
      (∀ T₀ ∈ Ioo 0 T, Bornology.IsBounded ((fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (ρ p.1 p.2, u p.1 p.2)) '' (Icc 0 T₀ ×ˢ univ))) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ ρ s x) t +
        ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1) = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ∀ i : Fin n, deriv (fun s ↦ ρ s x * u s x i) t + (∑ j : Fin n,
          fderiv ℝ (fun y ↦ ρ t y * u t y i * u t y j) x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fun y ↦ A * (ρ t y) ^ γ) x (EuclideanSpace.single i 1) +
        (μ / (1 + t) ^ lam) * (ρ t x * u t x i) = 0) ∧
      (∀ x, u 0 x = ε • u₀ x ∧ ρ 0 x = rhoBar + ε * ρ₀ x)) := rfl

@[simp, grind =]
theorem isDampedEulerSolution_iff {n : ℕ} {γ A rhoBar μ lam ε T : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u ↔
      (0 < T ∧ ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ) ∧
      ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ) ∧ (∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) ∧
      (∀ T₀ ∈ Ioo 0 T, Bornology.IsBounded ((fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (ρ p.1 p.2, u p.1 p.2)) '' (Icc 0 T₀ ×ˢ univ))) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ ρ s x) t +
        ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1) = 0) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ∀ i : Fin n, deriv (fun s ↦ ρ s x * u s x i) t + (∑ j : Fin n,
          fderiv ℝ (fun y ↦ ρ t y * u t y i * u t y j) x (EuclideanSpace.single j 1)) +
        fderiv ℝ (fun y ↦ A * (ρ t y) ^ γ) x (EuclideanSpace.single i 1) +
        (μ / (1 + t) ^ lam) * (ρ t x * u t x i) = 0) ∧
      (∀ x, u 0 x = ε • u₀ x ∧ ρ 0 x = rhoBar + ε * ρ₀ x)) := Iff.rfl

/-- Lifespan $T_\varepsilon$ of the damped compressible Euler Cauchy problem in `WithTop ℝ`,
equal to `⊤` for global-in-time solutions. -/
def eulerLifespan (n : ℕ) (γ A rhoBar μ lam ε : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    WithTop ℝ := sSup ((fun T : ℝ ↦ (T : WithTop ℝ)) ''
  {T : ℝ | 0 < T ∧ ∃ ρ u, IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u})

theorem eulerLifespan_def (n : ℕ) (γ A rhoBar μ lam ε : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ = sSup ((fun T : ℝ ↦ (T : WithTop ℝ)) ''
      {T : ℝ | 0 < T ∧ ∃ ρ u, IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u}) := rfl

/-- Any existence time `T > 0` for `IsDampedEulerSolution` is bounded above by `eulerLifespan`. -/
theorem le_eulerLifespan_of_solution {n : ℕ} {γ A rhoBar μ lam ε T : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u) :
    (T : WithTop ℝ) ≤ eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ :=
  le_csSup (OrderTop.bddAbove _) ⟨T, ⟨hsol.1, ρ, u, hsol⟩, rfl⟩

/-- If solutions exist for arbitrarily large finite times `T > 0`, then `eulerLifespan = ⊤`. -/
theorem eulerLifespan_eq_top_of_forall {n : ℕ} {γ A rhoBar μ lam ε : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hglob : ∀ T : ℝ, 0 < T → ∃ ρ u, IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u) :
    eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ = ⊤ := by
  rw [eulerLifespan_def]; apply WithTop.sSup_of_not_bddAbove; rintro ⟨M, hM⟩
  exact absurd (hM ⟨max M 0 + 1, ⟨by positivity, hglob _ (by positivity)⟩, rfl⟩)
    (not_le.mpr (by linarith [le_max_left M 0]))

/-- Trivial quiescent global witness: constant positive density $\rho \equiv \overline{\rho} > 0$
and zero velocity $u \equiv 0$ solve the damped Euler system on `[0, T)` for any `T > 0`. -/
theorem isDampedEulerSolution_quiescent {n : ℕ} (γ A rhoBar μ lam ε T : ℝ)
    (hρ : 0 < rhoBar) (hT : 0 < T) :
    IsDampedEulerSolution γ A rhoBar μ lam ε T
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n)))
      (fun _ _ ↦ rhoBar) (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin n))) :=
  ⟨hT, contDiffOn_const, contDiffOn_const, fun _ _ _ ↦ hρ, fun _ _ ↦
    (Bornology.isBounded_singleton (x := (rhoBar, (0 : EuclideanSpace ℝ (Fin n))))).subset
      (by rintro _ ⟨_, _, rfl⟩; rfl),
    fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ ↦ by simp⟩

/-- The quiescent state has infinite lifespan `eulerLifespan = ⊤`. -/
theorem eulerLifespan_quiescent {n : ℕ} (γ A rhoBar μ lam ε : ℝ) (hρ : 0 < rhoBar) :
    eulerLifespan n γ A rhoBar μ lam ε
      (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n))) = ⊤ :=
  eulerLifespan_eq_top_of_forall fun T hT ↦
    ⟨_, _, isDampedEulerSolution_quiescent γ A rhoBar μ lam ε T hρ hT⟩

/-- Negative witness: zero density violates the no-vacuum condition of `IsDampedEulerSolution`. -/
theorem not_isDampedEulerSolution_vacuum {n : ℕ} (γ A rhoBar μ lam ε T : ℝ)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ) (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    ¬ IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ (fun _ _ ↦ 0) u := fun hsol ↦
  lt_irrefl 0 (hsol.2.2.2.1 0 (Set.left_mem_Ico.mpr hsol.1) 0)

/-- Counterexample witnessing the `\label{data}` erratum note: if $\rho_0(x) = 1$ outside
$\{\|x\| \le R\}$, then for any $\varepsilon \neq 0$ the steady state $\rho \equiv 1 + \varepsilon$,
$u \equiv 0$ solves the system with $\rho(t, x) \neq 1$ everywhere. -/
theorem supp_rho0_sub_one_counterexample {n : ℕ} {γ A μ lam ε T R : ℝ}
    (hε : ε ≠ 0) (hεpos : 0 < 1 + ε) (hT : 0 < T) (hn : 0 < n) :
    let ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun _ ↦ 1
    let u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun _ ↦ 0
    (∀ x, R < ‖x‖ → ρ₀ x - 1 = 0 ∧ u₀ x = 0) ∧
      IsDampedEulerSolution γ A 1 μ lam ε T ρ₀ u₀ (fun _ _ ↦ 1 + ε) (fun _ _ ↦ 0) ∧
      (∀ t ∈ Ico 0 T, ∃ x : EuclideanSpace ℝ (Fin n), R + t < ‖x‖ ∧ (1 + ε : ℝ) ≠ 1) := by
  refine ⟨fun _ _ ↦ ⟨sub_self 1, rfl⟩,
    ⟨hT, contDiffOn_const, contDiffOn_const, fun _ _ _ ↦ hεpos, fun _ _ ↦
      (Bornology.isBounded_singleton (x := (1 + ε, (0 : EuclideanSpace ℝ (Fin n))))).subset
        (by rintro _ ⟨_, _, rfl⟩; rfl),
      fun _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp, fun _ ↦ by simp⟩,
    fun t _ ↦ ⟨(R + t + 1) • EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_, fun h ↦ hε (by linarith)⟩⟩
  rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  exact lt_of_lt_of_le (by linarith) (le_abs_self _)

end DampedEulerSystem

/-! ### 2. Sound Speed, Variable $\theta$, and Symmetric Hyperbolic Reformulation -/

section SymmetricHyperbolicReformulation

/-- Normalized sound speed $\sigma(\rho) = \rho^{(\gamma - 1) / 2}$ under $A = 1 / \gamma$. -/
def eulerSoundSpeed (γ ρ : ℝ) : ℝ := ρ ^ ((γ - 1) / 2)

theorem eulerSoundSpeed_def (γ ρ : ℝ) : eulerSoundSpeed γ ρ = ρ ^ ((γ - 1) / 2) := rfl

@[simp, grind =]
theorem eulerSoundSpeed_one (γ : ℝ) : eulerSoundSpeed γ 1 = 1 := by simp [eulerSoundSpeed_def]

/-- Positivity of `eulerSoundSpeed` for positive density $\rho > 0$. -/
theorem eulerSoundSpeed_pos {γ ρ : ℝ} (hρ : 0 < ρ) : 0 < eulerSoundSpeed γ ρ :=
  Real.rpow_pos_of_pos hρ _

/-- Bridge to `CompressibleEuler.isenSoundSpeed`: at $C = 1 / \gamma$ ($\gamma > 0$),
`eulerSoundSpeed γ ρ` equals `CompressibleEuler.isenSoundSpeed (1 / γ) γ ρ`. -/
theorem eulerSoundSpeed_eq_isenSoundSpeed {γ : ℝ} (hγ : 0 < γ) (ρ : ℝ) :
    eulerSoundSpeed γ ρ = CompressibleEuler.isenSoundSpeed (1 / γ) γ ρ := by
  rw [eulerSoundSpeed_def, CompressibleEuler.isenSoundSpeed_def, one_div_mul_cancel hγ.ne',
    Real.sqrt_one, one_mul]

/-- Normalized sound-speed perturbation $\theta(\rho) = \frac{2}{\gamma - 1}(\sigma(\rho) - 1)$. -/
def eulerThetaVar (γ ρ : ℝ) : ℝ := (2 / (γ - 1)) * (eulerSoundSpeed γ ρ - 1)

theorem eulerThetaVar_def (γ ρ : ℝ) :
    eulerThetaVar γ ρ = (2 / (γ - 1)) * (eulerSoundSpeed γ ρ - 1) := rfl

@[simp, grind =]
theorem eulerThetaVar_one (γ : ℝ) : eulerThetaVar γ 1 = 0 := by simp [eulerThetaVar_def]

/-- Exact recovery of sound speed from `eulerThetaVar`:
$1 + \frac{\gamma - 1}{2}\theta(\rho) = \sigma(\rho)$ whenever $\gamma \neq 1$. -/
theorem one_add_mul_eulerThetaVar {γ : ℝ} (hγ : γ ≠ 1) (ρ : ℝ) :
    1 + ((γ - 1) / 2) * eulerThetaVar γ ρ = eulerSoundSpeed γ ρ := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ; rw [eulerThetaVar_def]; field_simp [hγ1]; ring

/-- Vanishing equivalence for `eulerThetaVar`: for $\gamma > 1$ and $\rho > 0$,
$\theta(\rho) = 0 \iff \rho = 1$. -/
theorem eulerThetaVar_eq_zero_iff {γ ρ : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) :
    eulerThetaVar γ ρ = 0 ↔ ρ = 1 := by
  have hγ1 : 0 < (γ - 1) / 2 := by linarith
  rw [eulerThetaVar_def, mul_eq_zero, or_iff_right (div_ne_zero two_ne_zero (by linarith)),
    sub_eq_zero, eulerSoundSpeed_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.one_rpow]⟩
  calc ρ = ρ ^ (((γ - 1) / 2) * ((γ - 1) / 2)⁻¹) := by rw [mul_inv_cancel₀ hγ1.ne', Real.rpow_one]
    _ = (ρ ^ ((γ - 1) / 2)) ^ ((γ - 1) / 2)⁻¹ := Real.rpow_mul hρ.le _ _
    _ = 1 := by rw [h, Real.one_rpow]

private lemma uniqueDiffOn_Ico_prod_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} : UniqueDiffOn ℝ (Ico 0 T ×ˢ (univ : Set E)) :=
  (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ

private lemma contDiffOn_Ico_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) :
    (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ f s x)
      (fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) t) ∧
    (∀ t ∈ Ico 0 T, ∀ x, HasFDerivAt (f t) ((fderivWithin ℝ (Function.uncurry f)
      (Ico 0 T ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x) := by
  have hdiff := hf.differentiableOn one_ne_zero; refine ⟨fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hmem : (t, x) ∈ Ioo 0 T ×ˢ (univ : Set E) := ⟨ht, mem_univ x⟩
    have hsub : Ioo 0 T ×ˢ (univ : Set E) ⊆ Ico 0 T ×ˢ (univ : Set E) :=
      prod_mono Ioo_subset_Ico_self Subset.rfl
    have hda := ((hdiff (t, x) (hsub hmem)).mono hsub).differentiableAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds hmem)
    have heq : fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) =
        fderiv ℝ (Function.uncurry f) (t, x) := hda.hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ico_prod_univ (T := T) (t, x) (hsub hmem))
    exact ((hda.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t x)).hasDerivAt).congr_deriv
      (show (fderiv ℝ (Function.uncurry f) (t, x) ∘L ContinuousLinearMap.inl ℝ ℝ E) 1 =
          fderivWithin ℝ (Function.uncurry f) (Ico 0 T ×ˢ univ) (t, x) (1, 0) by
        simp [ContinuousLinearMap.comp_apply, heq])
  · exact ((hdiff (t, x) ⟨ht, mem_univ x⟩).hasFDerivWithinAt.comp x
      (hasFDerivAt_prodMk_right t x).hasFDerivWithinAt fun y _ ↦ ⟨ht, mem_univ y⟩).hasFDerivAt
      univ_mem

private lemma contDiffOn_Ico_slice_space {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f : ℝ → E → F}
    (hf : ContDiffOn ℝ 1 (Function.uncurry f) (Ico 0 T ×ˢ univ)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    ContDiff ℝ 1 (f t) :=
  contDiffOn_univ.mp <| hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    fun x _ ↦ ⟨ht, mem_univ x⟩

private lemma hasDerivAt_eucl_coord {n : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {f' : EuclideanSpace ℝ (Fin n)} {t : ℝ} (hf : HasDerivAt f f' t) (i : Fin n) :
    HasDerivAt (fun s ↦ f s i) (f' i) t :=
  (PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasFDerivAt_eucl_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin n)} {f' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : E}
    (hf : HasFDerivAt f f' x) (i : Fin n) :
    HasFDerivAt (fun y ↦ f y i) ((PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i).comp f') x := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
  change HasFDerivAt (P ∘ f) (P.comp f') x; exact P.hasFDerivAt.comp x hf

private lemma contDiff_eucl_coord {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 1 f) (i : Fin n) :
    ContDiff ℝ 1 (fun y ↦ f y i) := by
  let P : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
  change ContDiff ℝ 1 (P ∘ f); exact P.contDiff.comp hf

private lemma fderiv_comp_slice_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → ℝ} {f : E → ℝ} {x v : E} {g' : ℝ}
    (hg : HasDerivAt g g' (f x)) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ (fun y ↦ g (f y)) x v = g' * fderiv ℝ f x v := by
  rw [show (fun y ↦ g (f y)) = g ∘ f from rfl, (hg.comp_hasFDerivAt x hf.hasFDerivAt).fderiv]
  simp [smul_eq_mul]

private lemma fderiv_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x v : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y ↦ f y * g y) x v = fderiv ℝ f x v * g x + f x * fderiv ℝ g x v := by
  rw [show (fun y ↦ f y * g y) = f * g from rfl, (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv]
  simp [smul_eq_mul]; ring

private lemma sum_mul_fderiv_single_eq {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (L : EuclideanSpace ℝ (Fin n) →L[ℝ] F) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, v i • L (EuclideanSpace.single i 1) = L v := by
  have hsum : (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hsum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (map_smul L (v i) (EuclideanSpace.single i 1)).symm

private lemma hasDerivAt_eulerThetaVar {γ r : ℝ} (hγ : γ ≠ 1) (hr : 0 < r) :
    HasDerivAt (eulerThetaVar γ) (eulerSoundSpeed γ r / r) r := by
  refine (((Real.hasDerivAt_rpow_const (p := (γ - 1) / 2) (Or.inl hr.ne')).sub_const 1).const_mul
    (2 / (γ - 1))).congr_deriv ?_
  rw [eulerSoundSpeed_def, Real.rpow_sub_one hr.ne']; field_simp [sub_ne_zero.mpr hγ, hr.ne']

private lemma rmain_mass_identity {n : ℕ} {γ T : ℝ} (hγ : 1 < γ)
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) :
    let θ := fun t x ↦ eulerThetaVar γ (ρ t x)
    deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) + (1 + ((γ - 1) / 2) * θ t x) *
        ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single i 1) =
      (eulerSoundSpeed γ (ρ t x) / ρ t x) * (deriv (fun s ↦ ρ s x) t +
        ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1)) := by
  intro θ; have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht; have hρp := hρpos t htIco x
  have hρt := ((contDiffOn_Ico_hasFDerivAt hρc).1 t ht x).differentiableAt
  have hρx := ((contDiffOn_Ico_hasFDerivAt hρc).2 t htIco x).differentiableAt
  have hu_x : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ u t y i) x := fun i ↦
    (hasFDerivAt_eucl_coord ((contDiffOn_Ico_hasFDerivAt huc).2 t htIco x) i).differentiableAt
  have hθ_t : deriv (fun s ↦ θ s x) t =
      (eulerSoundSpeed γ (ρ t x) / ρ t x) * deriv (fun s ↦ ρ s x) t := by
    rw [show (fun s ↦ θ s x) = eulerThetaVar γ ∘ fun s ↦ ρ s x from rfl]
    exact ((hasDerivAt_eulerThetaVar hγ.ne' hρp).comp t hρt.hasDerivAt).deriv
  have hθ_u : fderiv ℝ (θ t) x (u t x) = (eulerSoundSpeed γ (ρ t x) / ρ t x) *
      ∑ i : Fin n, fderiv ℝ (ρ t) x (EuclideanSpace.single i 1) * u t x i := by
    rw [fderiv_comp_slice_apply (hasDerivAt_eulerThetaVar hγ.ne' hρp) hρx,
      ← sum_mul_fderiv_single_eq (fderiv ℝ (ρ t) x) (u t x)]
    simp only [smul_eq_mul, mul_comm (u t x _)]
  rw [hθ_t, hθ_u, one_add_mul_eulerThetaVar hγ.ne' (ρ t x), Finset.sum_congr rfl fun i _ ↦
    fderiv_mul_apply hρx (hu_x i), Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hρp.ne']; ring

private lemma rmain_momentum_identity {n : ℕ} {γ μ lam T : ℝ} (hγ : 1 < γ)
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) {t : ℝ} (ht : t ∈ Ioo 0 T)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    let θ := fun t x ↦ eulerThetaVar γ (ρ t x)
    let mass := deriv (fun s ↦ ρ s x) t +
      ∑ j : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y j) x (EuclideanSpace.single j 1)
    deriv (fun s ↦ ρ s x * u s x i) t +
      (∑ j : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i * u t y j) x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ (1 / γ) * (ρ t y) ^ γ) x (EuclideanSpace.single i 1) +
      (μ / (1 + t) ^ lam) * (ρ t x * u t x i) =
    u t x i * mass + ρ t x * (deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)) +
      (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (EuclideanSpace.single i 1) +
      (μ / (1 + t) ^ lam) * u t x i) := by
  intro θ mass; have hγ0 : γ ≠ 0 := (zero_lt_one.trans hγ).ne'
  have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht; have hρp := hρpos t htIco x
  have hρt := ((contDiffOn_Ico_hasFDerivAt hρc).1 t ht x).differentiableAt
  have hρx := ((contDiffOn_Ico_hasFDerivAt hρc).2 t htIco x).differentiableAt
  have hu_t : ∀ j : Fin n, DifferentiableAt ℝ (fun s ↦ u s x j) t := fun j ↦
    (hasDerivAt_eucl_coord ((contDiffOn_Ico_hasFDerivAt huc).1 t ht x) j).differentiableAt
  have hu_x : ∀ j : Fin n, DifferentiableAt ℝ (fun y ↦ u t y j) x := fun j ↦
    (hasFDerivAt_eucl_coord ((contDiffOn_Ico_hasFDerivAt huc).2 t htIco x) j).differentiableAt
  have hmom_t : deriv (fun s ↦ ρ s x * u s x i) t =
      deriv (fun s ↦ ρ s x) t * u t x i + ρ t x * deriv (fun s ↦ u s x i) t :=
    (hρt.hasDerivAt.mul (hu_t i).hasDerivAt).deriv
  have hflux_x : ∀ j : Fin n,
      fderiv ℝ (fun y ↦ ρ t y * u t y i * u t y j) x (EuclideanSpace.single j 1) =
        (fderiv ℝ (ρ t) x (EuclideanSpace.single j 1) * u t x i +
          ρ t x * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)) * u t x j +
        ρ t x * u t x i * fderiv ℝ (fun y ↦ u t y j) x (EuclideanSpace.single j 1) := fun j ↦ by
    rw [fderiv_mul_apply (f := fun y ↦ ρ t y * u t y i) (g := fun y ↦ u t y j)
      (hρx.mul (hu_x i)) (hu_x j),
      fderiv_mul_apply (f := ρ t) (g := fun y ↦ u t y i) hρx (hu_x i)]
  have hp_d : HasDerivAt (fun s ↦ (1 / γ) * s ^ γ) ((ρ t x) ^ (γ - 1)) (ρ t x) :=
    ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hρp.ne')).const_mul (1 / γ)).congr_deriv
      (by field_simp [hγ0])
  have hp_x : fderiv ℝ (fun y ↦ (1 / γ) * (ρ t y) ^ γ) x (EuclideanSpace.single i 1) =
      eulerSoundSpeed γ (ρ t x) ^ 2 * fderiv ℝ (ρ t) x (EuclideanSpace.single i 1) := by
    rw [fderiv_comp_slice_apply hp_d hρx, eulerSoundSpeed_def,
      ← Real.rpow_natCast (ρ t x ^ ((γ - 1) / 2)) 2, ← Real.rpow_mul hρp.le _ (2 : ℕ)]; norm_num
  have hθ_i : (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (EuclideanSpace.single i 1) =
      (eulerSoundSpeed γ (ρ t x) ^ 2 / ρ t x) * fderiv ℝ (ρ t) x (EuclideanSpace.single i 1) := by
    rw [one_add_mul_eulerThetaVar hγ.ne' (ρ t x),
      fderiv_comp_slice_apply (hasDerivAt_eulerThetaVar hγ.ne' hρp) hρx]; ring
  dsimp only [mass]
  rw [hmom_t, Finset.sum_congr rfl fun j _ ↦ hflux_x j,
    Finset.sum_congr rfl fun j _ ↦ fderiv_mul_apply hρx (hu_x j), hp_x, hθ_i]
  simp only [add_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hs4 : ∑ j : Fin n, ρ t x * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1) *
      u t x j = ∑ j : Fin n, ρ t x * u t x j * fderiv ℝ (fun y ↦ u t y i) x
        (EuclideanSpace.single j 1) := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs4]; field_simp [hρp.ne']; ring

/-- **Symmetric hyperbolic reformulation (`\eqref{rmain}`)**: for $\gamma > 1$, $A = 1 / \gamma$,
and positive $C^1$ fields $(\rho, u)$ on $[0, T) \times \mathbb{R}^n$, the mass and momentum
equations of `\eqref{main}` on $(0, T) \times \mathbb{R}^n$ are equivalent to the $(\theta, u)$
system `\eqref{rmain}` with $\theta = \frac{2}{\gamma - 1}(\rho^{(\gamma-1)/2} - 1)$. -/
theorem isDampedEulerSolution_iff_rmain {n : ℕ} {γ μ lam T : ℝ} (hγ : 1 < γ)
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (huc : ContDiffOn ℝ 1 (Function.uncurry u) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) :
    ((∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ ρ s x) t +
      ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1) = 0) ∧
     (∀ t ∈ Ioo 0 T, ∀ x, ∀ i : Fin n, deriv (fun s ↦ ρ s x * u s x i) t +
      (∑ j : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i * u t y j) x (EuclideanSpace.single j 1)) +
      fderiv ℝ (fun y ↦ (1 / γ) * (ρ t y) ^ γ) x (EuclideanSpace.single i 1) +
      (μ / (1 + t) ^ lam) * (ρ t x * u t x i) = 0)) ↔
    (let θ := fun t x ↦ eulerThetaVar γ (ρ t x)
     (∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) +
      (1 + ((γ - 1) / 2) * θ t x) *
        ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single i 1) = 0) ∧
     (∀ t ∈ Ioo 0 T, ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)) +
      (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (EuclideanSpace.single i 1) +
      (μ / (1 + t) ^ lam) * u t x i = 0)) := by
  dsimp only; constructor
  · rintro ⟨hmass, hmom⟩; refine ⟨fun t ht x ↦ ?_, fun t ht x i ↦ ?_⟩
    · rw [rmain_mass_identity hγ hρc huc hρpos ht x, hmass t ht x, mul_zero]
    · have hm := rmain_momentum_identity (μ := μ) (lam := lam) hγ hρc huc hρpos ht x i
      dsimp only at hm; rw [hmass t ht x, mul_zero, zero_add] at hm
      exact (mul_eq_zero.mp (hm.symm.trans (hmom t ht x i))).resolve_left
        (hρpos t (Ioo_subset_Ico_self ht) x).ne'
  · rintro ⟨htheta, hu⟩
    have hmass_of : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ ρ s x) t +
        ∑ i : Fin n, fderiv ℝ (fun y ↦ ρ t y * u t y i) x (EuclideanSpace.single i 1) = 0 := by
      intro t ht x; have hρp := hρpos t (Ioo_subset_Ico_self ht) x
      exact (mul_eq_zero.mp ((rmain_mass_identity hγ hρc huc hρpos ht x).symm.trans
        (htheta t ht x))).resolve_left (div_ne_zero (eulerSoundSpeed_pos hρp).ne' hρp.ne')
    refine ⟨hmass_of, fun t ht x i ↦ ?_⟩
    rw [rmain_momentum_identity (μ := μ) (lam := lam) hγ hρc huc hρpos ht x i,
      hmass_of t ht x, hu t ht x i, mul_zero, mul_zero, add_zero]

/-- Any `IsDampedEulerSolution` with $A = 1 / \gamma$, $\overline{\rho} = 1$, and $\gamma > 1$
satisfies the symmetric hyperbolic `\eqref{rmain}` equations and initial data. -/
theorem IsDampedEulerSolution.rmain {n : ℕ} {γ μ lam ε T : ℝ} (hγ : 1 < γ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u) :
    let θ := fun t x ↦ eulerThetaVar γ (ρ t x)
    (∀ t ∈ Ioo 0 T, ∀ x, deriv (fun s ↦ θ s x) t + fderiv ℝ (θ t) x (u t x) +
      (1 + ((γ - 1) / 2) * θ t x) *
        ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single i 1) = 0) ∧
    (∀ t ∈ Ioo 0 T, ∀ x, ∀ i : Fin n, deriv (fun s ↦ u s x i) t +
      (∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)) +
      (1 + ((γ - 1) / 2) * θ t x) * fderiv ℝ (θ t) x (EuclideanSpace.single i 1) +
      (μ / (1 + t) ^ lam) * u t x i = 0) ∧
    (∀ x, θ 0 x = eulerThetaVar γ (1 + ε * ρ₀ x) ∧ u 0 x = ε • u₀ x) := by
  have hpde := (isDampedEulerSolution_iff_rmain hγ hsol.2.1 hsol.2.2.1 hsol.2.2.2.1).mp
    ⟨hsol.2.2.2.2.2.1, hsol.2.2.2.2.2.2.1⟩
  refine ⟨hpde.1, hpde.2, fun x ↦ ?_⟩
  dsimp only; rw [(hsol.2.2.2.2.2.2.2 x).2]; exact ⟨rfl, (hsol.2.2.2.2.2.2.2 x).1⟩

end SymmetricHyperbolicReformulation

/-! ### 3. Unified Cutoff Energy Estimate -/

section EnergyCutoffEstimate

private lemma outside_closedBall_lt {n : ℕ} {R_sp : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) : R_sp < ‖x‖ := by
  simpa [mem_closedBall, dist_zero_right] using hx

private lemma norm_le_sqrt_norm_sq_add_sq {E : Type*} [NormedAddCommGroup E] (v : E) {δ : ℝ} :
    ‖v‖ ≤ √(‖v‖ ^ 2 + δ ^ 2) := by
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg v)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg δ))

private lemma sqrt_norm_sq_add_sq_le {E : Type*} [NormedAddCommGroup E] (v : E) {δ : ℝ}
    (hδ : 0 ≤ δ) : √(‖v‖ ^ 2 + δ ^ 2) ≤ ‖v‖ + δ := by
  rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖v‖ + δ)]
  exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg v])

private lemma hasFDerivAt_sqrt_norm_sq_add_sq {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) {δ : ℝ}
    (hδ : 0 < δ) (x : EuclideanSpace ℝ (Fin n)) :
    let q : EuclideanSpace ℝ (Fin n) := (√(‖x - x₀‖ ^ 2 + δ ^ 2))⁻¹ • (x - x₀)
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ √(‖y - x₀‖ ^ 2 + δ ^ 2)) (innerSL ℝ q) x ∧
    ‖q‖ < 1 := by
  intro q; have hpos : 0 < ‖x - x₀‖ ^ 2 + δ ^ 2 := by positivity
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2 + δ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
    simpa [Function.comp_def, two_nsmul, two_smul] using (((hasStrictFDerivAt_norm_sq
      (x - x₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x₀)).add_const (δ ^ 2))
  refine ⟨((Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt x hsq).congr_fderiv
    (ContinuousLinearMap.ext fun v ↦ by simp [q, smul_eq_mul]; ring), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hpos)),
    ← div_eq_inv_mul, div_lt_one (Real.sqrt_pos.mpr hpos)]
  conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (x - x₀))]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (sq_pos_of_pos hδ))

private lemma deriv_smoothTransition_zero_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    deriv Real.smoothTransition t = 0 := by
  have hmin : IsLocalMin Real.smoothTransition 0 :=
    Eventually.of_forall fun x ↦ by simpa using Real.smoothTransition.nonneg x
  exact ht.lt_or_eq.elim Real.smoothTransition.deriv_of_neg fun h ↦ h ▸ hmin.deriv_eq_zero

private def coneWeight {n : ℕ} (sgn speed shift : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (δ t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.smoothTransition ((shift - speed * t + sgn * √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ)

private lemma contDiff_coneWeight {n : ℕ} (sgn speed shift : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (Function.uncurry (coneWeight sgn speed shift x₀ δ)) := by
  have hsq : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ √(‖p.2 - x₀‖ ^ 2 + δ ^ 2)) :=
    (((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)).add contDiff_const).sqrt
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)).ne'
  exact (Real.smoothTransition.contDiff (n := 1)).comp
    (((contDiff_const.sub (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul hsq)).div_const
      δ)

private lemma coneWeight_hyperbolic_ineq {n : ℕ} {sgn speed shift δ t : ℝ}
    {x₀ x u : EuclideanSpace ℝ (Fin n)} {θ c : ℝ}
    (hsgn : |sgn| ≤ 1) (hδ : 0 < δ) (hc : 0 ≤ c)
    (hsp : 0 < (shift - speed * t + sgn * √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ → ‖u‖ + c ≤ speed) :
    (1 / 2) * deriv (fun s ↦ coneWeight sgn speed shift x₀ δ s x) t * (θ ^ 2 + ‖u‖ ^ 2) +
      (1 / 2) * fderiv ℝ (coneWeight sgn speed shift x₀ δ t) x u * (θ ^ 2 + ‖u‖ ^ 2) +
      c * θ * fderiv ℝ (coneWeight sgn speed shift x₀ δ t) x u ≤ 0 := by
  let arg := (shift - speed * t + sgn * √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ
  have hφt : HasDerivAt (fun s ↦ (shift - speed * s + sgn * √(‖x - x₀‖ ^ 2 + δ ^ 2)) / δ)
      (-speed / δ) t := ((((((hasDerivAt_id t).const_mul speed).const_sub shift).add_const
        (sgn * √(‖x - x₀‖ ^ 2 + δ ^ 2))).div_const δ).congr_deriv (by ring))
  have hwt : deriv (fun s ↦ coneWeight sgn speed shift x₀ δ s x) t =
      deriv Real.smoothTransition arg * (-speed / δ) := hφt.smoothTransition.deriv
  obtain ⟨hsq, hq⟩ := hasFDerivAt_sqrt_norm_sq_add_sq x₀ hδ x
  set q := (√(‖x - x₀‖ ^ 2 + δ ^ 2))⁻¹ • (x - x₀)
  have hsum : HasFDerivAt (fun y ↦ shift - speed * t + sgn * √(‖y - x₀‖ ^ 2 + δ ^ 2))
      (sgn • innerSL ℝ q) x :=
    ((hasFDerivAt_const (𝕜 := ℝ) (shift - speed * t) x).add (hsq.const_mul sgn)).congr_fderiv
      (by simp)
  have hφx : HasFDerivAt (fun y ↦ (shift - speed * t + sgn * √(‖y - x₀‖ ^ 2 + δ ^ 2)) / δ)
      ((sgn / δ) • innerSL ℝ q) x := by
    simpa [div_eq_inv_mul] using (hsum.const_mul δ⁻¹).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
  have hwx : fderiv ℝ (coneWeight sgn speed shift x₀ δ t) x u =
      deriv Real.smoothTransition arg * ((sgn / δ) * ⟪q, u⟫) := by
    rw [show coneWeight sgn speed shift x₀ δ t = fun y ↦
      Real.smoothTransition ((shift - speed * t + sgn * √(‖y - x₀‖ ^ 2 + δ ^ 2)) / δ) from rfl,
      hφx.smoothTransition.fderiv]; dsimp only [arg]; simp [smul_eq_mul]
  rw [hwt, hwx]; by_cases harg : arg ≤ 0
  · simp [deriv_smoothTransition_zero_of_nonpos harg]
  · have hsp' : ‖u‖ + c ≤ speed := hsp (lt_of_not_ge harg)
    have hqu : |sgn * ⟪q, u⟫| ≤ ‖u‖ := by
      rw [abs_mul]
      calc |sgn| * |⟪q, u⟫| ≤ 1 * (‖q‖ * ‖u‖) :=
            mul_le_mul hsgn (abs_real_inner_le_norm q u) (abs_nonneg _) zero_le_one
        _ ≤ 1 * (1 * ‖u‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq.le (norm_nonneg _)) zero_le_one
        _ = ‖u‖ := by ring
    have hA : (1 / 2) * (sgn * ⟪q, u⟫) * (θ ^ 2 + ‖u‖ ^ 2) ≤ (1 / 2) * ‖u‖ * (θ ^ 2 + ‖u‖ ^ 2) := by
      have := (le_abs_self _).trans hqu; nlinarith [sq_nonneg θ, sq_nonneg ‖u‖]
    have hB : c * θ * (sgn * ⟪q, u⟫) ≤ (1 / 2) * c * (θ ^ 2 + ‖u‖ ^ 2) := by
      have h1 : θ * (sgn * ⟪q, u⟫) ≤ |θ| * ‖u‖ :=
        (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hqu (abs_nonneg _))
      nlinarith [two_mul_le_add_sq |θ| ‖u‖, sq_abs θ, hc]
    have hbr : -(speed / 2) * (θ ^ 2 + ‖u‖ ^ 2) +
        ((1 / 2) * (sgn * ⟪q, u⟫) * (θ ^ 2 + ‖u‖ ^ 2) + c * θ * (sgn * ⟪q, u⟫)) ≤ 0 := by
      nlinarith [sq_nonneg θ, sq_nonneg ‖u‖, norm_nonneg u]
    have hfac : (1 / 2) * (deriv Real.smoothTransition arg * (-speed / δ)) * (θ ^ 2 + ‖u‖ ^ 2) +
        (1 / 2) * (deriv Real.smoothTransition arg * ((sgn / δ) * ⟪q, u⟫)) * (θ ^ 2 + ‖u‖ ^ 2) +
        c * θ * (deriv Real.smoothTransition arg * ((sgn / δ) * ⟪q, u⟫)) =
        (deriv Real.smoothTransition arg / δ) * (-(speed / 2) * (θ ^ 2 + ‖u‖ ^ 2) +
          ((1 / 2) * (sgn * ⟪q, u⟫) * (θ ^ 2 + ‖u‖ ^ 2) + c * θ * (sgn * ⟪q, u⟫))) := by ring
    rw [hfac]; exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg Real.smoothTransition.monotone.deriv_nonneg hδ.le) hbr

private lemma sum_sq_eucl {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (v i) ^ 2 = ‖v‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

private lemma integrable_of_vanish_outside_closedBall {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : Continuous g)
    (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0) : Integrable g volume :=
  hg.integrable_of_hasCompactSupport <| HasCompactSupport.intro
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp) fun x hx ↦
    hsupp x (outside_closedBall_lt hx)

private lemma fderiv_eq_zero_of_vanish_outside {n : ℕ} (R_sp : ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hsupp : ∀ x, R_sp < ‖x‖ → g x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R_sp < ‖x‖) : fderiv ℝ g x = 0 := by
  have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hx) hsupp
  rw [hev.fderiv_eq, fderiv_const_apply]

private lemma sum_integral_mul_fderiv_eq_neg {n : ℕ} (R_sp : ℝ)
    {f g : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i, ContDiff ℝ 1 (f i)) (hg : ∀ i, ContDiff ℝ 1 (g i))
    (hvan : ∀ i, (∀ x, R_sp < ‖x‖ → f i x = 0) ∨ (∀ x, R_sp < ‖x‖ → g i x = 0)) :
    (∫ x, ∑ i : Fin n, f i x * fderiv ℝ (g i) x (EuclideanSpace.single i 1) =
      -∫ x, ∑ i : Fin n, fderiv ℝ (f i) x (EuclideanSpace.single i 1) * g i x) ∧
    Integrable (fun x ↦ ∑ i : Fin n, f i x * fderiv ℝ (g i) x (EuclideanSpace.single i 1))
      volume ∧
    Integrable (fun x ↦ ∑ i : Fin n, fderiv ℝ (f i) x (EuclideanSpace.single i 1) * g i x)
      volume := by
  have hi1 : ∀ i, Integrable (fun x ↦
      f i x * fderiv ℝ (g i) x (EuclideanSpace.single i 1)) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((hf i).continuous.mul (((hg i).continuous_fderiv one_ne_zero).clm_apply continuous_const))
      fun x hx ↦ (hvan i).elim (fun h ↦ by simp [h x hx])
        (fun h ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp h hx]; simp)
  have hi2 : ∀ i, Integrable (fun x ↦
      fderiv ℝ (f i) x (EuclideanSpace.single i 1) * g i x) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp
      ((((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul (hg i).continuous)
      fun x hx ↦ (hvan i).elim
        (fun h ↦ by rw [fderiv_eq_zero_of_vanish_outside R_sp h hx]; simp)
        (fun h ↦ by simp [h x hx])
  have hi3 : ∀ i, Integrable (fun x ↦ f i x * g i x) volume := fun i ↦
    integrable_of_vanish_outside_closedBall R_sp ((hf i).continuous.mul (hg i).continuous)
      fun x hx ↦ (hvan i).elim (fun h ↦ by simp [h x hx]) (fun h ↦ by simp [h x hx])
  refine ⟨?_, integrable_finsetSum _ fun i _ ↦ hi1 i, integrable_finsetSum _ fun i _ ↦ hi2 i⟩
  rw [integral_finsetSum _ fun i _ ↦ hi1 i, integral_finsetSum _ fun i _ ↦ hi2 i,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (hi2 i) (hi1 i) (hi3 i)
    (fun x _ ↦ (hf i).differentiable one_ne_zero x) (fun x _ ↦ (hg i).differentiable one_ne_zero x)

private lemma contDiffOn_eulerThetaVar {n : ℕ} {γ T : ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ eulerThetaVar γ (ρ t x)) (Ico 0 T ×ˢ univ) :=
  ((hρc.rpow_const_of_ne fun p hp ↦ (hρpos p.1 hp.1 p.2).ne').sub contDiffOn_const).const_smul
    (2 / (γ - 1))

private lemma contDiffOn_eulerSoundSpeed {n : ℕ} {γ T : ℝ} (hγ : γ ≠ 1)
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hρc : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ico 0 T ×ˢ univ))
    (hρpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < ρ t x) :
    ContDiffOn ℝ 1 (Function.uncurry fun t x ↦ eulerSoundSpeed γ (ρ t x)) (Ico 0 T ×ˢ univ) := by
  have heq : Function.uncurry (fun t x ↦ eulerSoundSpeed γ (ρ t x)) =
      fun p ↦ 1 + ((γ - 1) / 2) * Function.uncurry (fun t x ↦ eulerThetaVar γ (ρ t x)) p := by
    ext ⟨t, x⟩; exact (one_add_mul_eulerThetaVar hγ (ρ t x)).symm
  rw [heq]; exact contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_eulerThetaVar hρc hρpos))

private lemma hasDerivAt_uncurry_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w)) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ w s x) (fderiv ℝ (Function.uncurry w) (t, x) (1, 0)) t := by
  simpa [Function.comp_def, ContinuousLinearMap.coe_comp] using
    ((hwc.differentiable one_ne_zero (t, x)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left t x)).hasDerivAt

private def energyDens {n : ℕ} (γ : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * (w t x * (eulerThetaVar γ (ρ t x) ^ 2 + ‖u t x‖ ^ 2))

private def energyDerivDens {n : ℕ} (γ T : ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let θ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s y ↦ eulerThetaVar γ (ρ s y)
  (1 / 2) * (fderiv ℝ (Function.uncurry w) (t, x) (1, 0) * (θ t x ^ 2 + ‖u t x‖ ^ 2)) +
    w t x * (θ t x * fderivWithin ℝ (Function.uncurry θ) (Ico 0 T ×ˢ univ) (t, x) (1, 0) +
      ∑ i : Fin n, u t x i *
        (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) i)

private lemma dampedEuler_pointwise_energy_eq {n : ℕ} {γ μ lam ε T t : ℝ} (hγ : 1 < γ)
    (ht0T : t ∈ Ioo 0 T)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (x : EuclideanSpace ℝ (Fin n)) :
    let θ := fun s y ↦ eulerThetaVar γ (ρ s y); let c := fun s y ↦ eulerSoundSpeed γ (ρ s y)
    energyDerivDens γ T ρ u w t x =
      (1 / 2) * deriv (fun s ↦ w s x) t * (θ t x ^ 2 + ‖u t x‖ ^ 2) -
      (1 / 2) * ∑ j : Fin n, (w t x * u t x j) *
        fderiv ℝ (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) x (EuclideanSpace.single j 1) -
      ∑ i : Fin n, (w t x * c t x) *
        fderiv ℝ (fun y ↦ θ t y * u t y i) x (EuclideanSpace.single i 1) -
      w t x * (μ / (1 + t) ^ lam) * ‖u t x‖ ^ 2 := by
  intro θ c; have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht0T
  have hθc := contDiffOn_eulerThetaVar (γ := γ) hsol.2.1 hsol.2.2.2.1
  have hθ_fd := contDiffOn_Ico_hasFDerivAt hθc; have hu_fd := contDiffOn_Ico_hasFDerivAt hsol.2.2.1
  have hrm := hsol.rmain hγ; have hθ_cd : ContDiff ℝ 1 (θ t) := contDiffOn_Ico_slice_space hθc htIco
  have hui_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ u t y i) := fun i ↦
    contDiff_eucl_coord (contDiffOn_Ico_slice_space hsol.2.2.1 htIco) i
  have hderiv_w : fderiv ℝ (Function.uncurry w) (t, x) (1, 0) = deriv (fun s ↦ w s x) t :=
    (hasDerivAt_uncurry_fst hwc t x).deriv.symm
  have hθt_eq : fderivWithin ℝ (Function.uncurry θ) (Ico 0 T ×ˢ univ) (t, x) (1, 0) =
      deriv (fun s ↦ θ s x) t := (hθ_fd.1 t ht0T x).deriv.symm
  have hut_eq : ∀ i : Fin n, (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ)
      (t, x) (1, 0)) i = deriv (fun s ↦ u s x i) t := fun i ↦
    (hasDerivAt_eucl_coord (hu_fd.1 t ht0T x) i).deriv.symm
  have hc_eq : 1 + ((γ - 1) / 2) * θ t x = c t x := one_add_mul_eulerThetaVar hγ.ne' (ρ t x)
  have hθt_val : deriv (fun s ↦ θ s x) t = -fderiv ℝ (θ t) x (u t x) -
      c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single i 1) := by
    rw [← hc_eq]; linarith [hrm.1 t ht0T x]
  have hut_val : ∀ i : Fin n, deriv (fun s ↦ u s x i) t =
      -(∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)) -
        c t x * fderiv ℝ (θ t) x (EuclideanSpace.single i 1) -
        (μ / (1 + t) ^ lam) * u t x i := fun i ↦ by rw [← hc_eq]; linarith [hrm.2.1 t ht0T x i]
  have hfd_norm : ∀ j : Fin n, fderiv ℝ (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) x
      (EuclideanSpace.single j 1) = 2 * θ t x * fderiv ℝ (θ t) x (EuclideanSpace.single j 1) +
        2 * ∑ i : Fin n, u t x i * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1) := by
    intro j
    have hsum : (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) = (fun y ↦ θ t y ^ 2) +
        ∑ i : Fin n, fun y ↦ (u t y i) ^ 2 := funext fun y ↦ by simp [sum_sq_eucl, Finset.sum_apply]
    rw [hsum, (((hθ_cd.differentiable one_ne_zero x).hasFDerivAt.pow 2).add
      (HasFDerivAt.sum fun i _ ↦
        ((hui_cd i).differentiable one_ne_zero x).hasFDerivAt.pow 2)).fderiv]
    simp [Finset.mul_sum, smul_eq_mul, mul_assoc]
  have hfd_prod : ∀ i : Fin n, fderiv ℝ (fun y ↦ θ t y * u t y i) x (EuclideanSpace.single i 1) =
      θ t x * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single i 1) +
        u t x i * fderiv ℝ (θ t) x (EuclideanSpace.single i 1) := fun i ↦ by
    rw [fderiv_mul_apply (hθ_cd.differentiable one_ne_zero x)
      ((hui_cd i).differentiable one_ne_zero x)]; ring
  have hs1 : ∑ i : Fin n, w t x * (u t x i *
        (θ t x * fderiv ℝ (θ t) x (EuclideanSpace.single i 1))) =
      w t x * (θ t x * fderiv ℝ (θ t) x (u t x)) := by
    have hθ_lin := (sum_mul_fderiv_single_eq (fderiv ℝ (θ t) x) (u t x)).symm
    simp only [smul_eq_mul] at hθ_lin
    rw [hθ_lin, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ i : Fin n, w t x * (u t x i *
        ∑ j : Fin n, u t x j * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1)) =
      ∑ j : Fin n, (1 / 2) * (w t x * u t x j *
        (2 * ∑ i : Fin n, u t x i * fderiv ℝ (fun y ↦ u t y i) x (EuclideanSpace.single j 1))) := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3 : ∑ i : Fin n, (w t x * c t x) * (θ t x * fderiv ℝ (fun y ↦ u t y i) x
        (EuclideanSpace.single i 1)) =
      w t x * (θ t x * (c t x * ∑ i : Fin n, fderiv ℝ (fun y ↦ u t y i) x
        (EuclideanSpace.single i 1))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs3b : ∑ i : Fin n, (w t x * c t x) *
        (u t x i * fderiv ℝ (θ t) x (EuclideanSpace.single i 1)) =
      ∑ i : Fin n, w t x * (u t x i * (c t x * fderiv ℝ (θ t) x (EuclideanSpace.single i 1))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs1b : ∑ j : Fin n, (1 / 2) * (w t x * u t x j *
        (2 * θ t x * fderiv ℝ (θ t) x (EuclideanSpace.single j 1))) =
      ∑ i : Fin n, w t x * (u t x i * (θ t x * fderiv ℝ (θ t) x (EuclideanSpace.single i 1))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs4 : ∑ i : Fin n, w t x * (u t x i * ((μ / (1 + t) ^ lam) * u t x i)) =
      w t x * (μ / (1 + t) ^ lam) * ‖u t x‖ ^ 2 := by
    rw [← sum_sq_eucl (u t x), Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [energyDerivDens]; rw [hderiv_w, hθt_eq, hθt_val]
  simp only [hut_eq, hut_val, hfd_norm, hfd_prod, mul_add, mul_sub, mul_neg,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  dsimp only [θ, c] at hs1 hs1b hs2 hs3 hs3b hs4 ⊢
  simp only [Finset.mul_sum] at hs2 hs3
  linarith [hs1, hs1b, hs2, hs3, hs3b, hs4]

private lemma dampedEuler_ibp_energy_bound {n : ℕ} {γ μ lam ε T a b R_sp t M₀ : ℝ}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (ht : t ∈ Ioo a b) (hb : b < T)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (hwnn : ∀ s ∈ Icc a b, ∀ x, 0 ≤ w s x)
    (hsupp : (∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → w s x = 0) ∨
      (∀ s ∈ Icc a b, ∀ x, R_sp < ‖x‖ → ρ s x = 1 ∧ u s x = 0))
    (hcone : ∀ x,
      let θ := eulerThetaVar γ (ρ t x); let c := eulerSoundSpeed γ (ρ t x)
      (1 / 2) * deriv (fun s ↦ w s x) t * (θ ^ 2 + ‖u t x‖ ^ 2) +
        (1 / 2) * fderiv ℝ (w t) x (u t x) * (θ ^ 2 + ‖u t x‖ ^ 2) +
        c * θ * fderiv ℝ (w t) x (u t x) ≤ 0)
    (hM₀ : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R_sp,
      (1 / 2) * |∑ i : Fin n, (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x)
          (0, EuclideanSpace.single i 1)) i| +
        (1 / 2) * ‖(fderivWithin ℝ (Function.uncurry fun s y ↦ eulerSoundSpeed γ (ρ s y))
          (Ico 0 T ×ˢ univ) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ _)‖ ≤ M₀) :
    ∫ x : EuclideanSpace ℝ (Fin n), energyDerivDens γ T ρ u w t x ≤
      (2 * M₀) * ∫ x : EuclideanSpace ℝ (Fin n), energyDens γ ρ u w t x := by
  let E := EuclideanSpace ℝ (Fin n); let θ : ℝ → E → ℝ := fun s x ↦ eulerThetaVar γ (ρ s x)
  let c : ℝ → E → ℝ := fun s x ↦ eulerSoundSpeed γ (ρ s x)
  have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have ht0T : t ∈ Ioo 0 T := ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
  have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht0T
  have hθc := contDiffOn_eulerThetaVar (γ := γ) hsol.2.1 hsol.2.2.2.1
  have hcc := contDiffOn_eulerSoundSpeed hγ.ne' hsol.2.1 hsol.2.2.2.1
  have hu_fd := contDiffOn_Ico_hasFDerivAt hsol.2.2.1; have hc_fd := contDiffOn_Ico_hasFDerivAt hcc
  have hw_cd : ContDiff ℝ 1 (w t) := hwc.comp (contDiff_const.prodMk contDiff_id)
  have hθ_cd : ContDiff ℝ 1 (θ t) := contDiffOn_Ico_slice_space hθc htIco
  have hc_cd : ContDiff ℝ 1 (c t) := contDiffOn_Ico_slice_space hcc htIco
  have hui_cd : ∀ i : Fin n, ContDiff ℝ 1 (fun y ↦ u t y i) := fun i ↦
    contDiff_eucl_coord (contDiffOn_Ico_slice_space hsol.2.2.1 htIco) i
  have hθu_cd : ContDiff ℝ 1 (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) := by
    have hsum : (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) = fun y ↦ θ t y ^ 2 + ∑ i, (u t y i) ^ 2 :=
      funext fun y ↦ by rw [sum_sq_eucl]
    rw [hsum]; exact (hθ_cd.pow 2).add (ContDiff.sum fun i _ ↦ (hui_cd i).pow 2)
  have hsupp_t := hsupp.elim (fun h ↦ Or.inl (h t htIcc)) (fun h ↦ Or.inr (h t htIcc))
  have hderiv_w_cont : Continuous fun x ↦ deriv (fun s ↦ w s x) t := by
    simp_rw [show ∀ x, deriv (fun s ↦ w s x) t = fderiv ℝ (Function.uncurry w) (t, x) (1, 0) from
      fun x ↦ (hasDerivAt_uncurry_fst hwc t x).deriv]
    exact ((hwc.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      (continuous_const.prodMk continuous_id)
  let I₁ : E → ℝ := fun x ↦ (1 / 2) * deriv (fun s ↦ w s x) t * (θ t x ^ 2 + ‖u t x‖ ^ 2)
  let I₂ : E → ℝ := fun x ↦ ∑ j : Fin n, (w t x * u t x j) *
    fderiv ℝ (fun y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2) x (EuclideanSpace.single j 1)
  let I₃ : E → ℝ := fun x ↦ ∑ i : Fin n, (w t x * c t x) *
    fderiv ℝ (fun y ↦ θ t y * u t y i) x (EuclideanSpace.single i 1)
  let I₄ : E → ℝ := fun x ↦ w t x * (μ / (1 + t) ^ lam) * ‖u t x‖ ^ 2
  let S₂ : E → ℝ := fun x ↦ ∑ j : Fin n,
    fderiv ℝ (fun y ↦ w t y * u t y j) x (EuclideanSpace.single j 1) * (θ t x ^ 2 + ‖u t x‖ ^ 2)
  let S₃ : E → ℝ := fun x ↦ ∑ i : Fin n,
    fderiv ℝ (fun y ↦ w t y * c t y) x (EuclideanSpace.single i 1) * (θ t x * u t x i)
  have h_int1 : Integrable I₁ volume := integrable_of_vanish_outside_closedBall R_sp
    ((continuous_const.mul hderiv_w_cont).mul hθu_cd.continuous) fun x hx ↦ by
      rcases hsupp with hw0 | hρu0
      · have hev : (fun s ↦ w s x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hw0 s (Ioo_subset_Icc_self hs) x hx
        simp [I₁, hev.deriv_eq]
      · simp [I₁, θ, (hρu0 t htIcc x hx).1, (hρu0 t htIcc x hx).2]
  have h_int4 : Integrable I₄ volume := integrable_of_vanish_outside_closedBall R_sp
    ((hw_cd.continuous.mul continuous_const).mul ((continuous_norm.comp
      (contDiffOn_Ico_slice_space hsol.2.2.1 htIco).continuous).pow 2))
    fun x hx ↦ hsupp_t.elim (fun h ↦ by simp [I₄, h x hx]) (fun h ↦ by simp [I₄, (h x hx).2])
  obtain ⟨hibp1, hi2, hs2⟩ := sum_integral_mul_fderiv_eq_neg R_sp
    (f := fun j y ↦ w t y * u t y j) (g := fun _ y ↦ θ t y ^ 2 + ‖u t y‖ ^ 2)
    (fun j ↦ hw_cd.mul (hui_cd j)) (fun _ ↦ hθu_cd) (fun j ↦ hsupp_t.imp
      (fun h x hx ↦ by simp [h x hx]) (fun h x hx ↦ by simp [θ, (h x hx).1, (h x hx).2]))
  obtain ⟨hibp2, hi3, hs3⟩ := sum_integral_mul_fderiv_eq_neg R_sp
    (f := fun _ y ↦ w t y * c t y) (g := fun i y ↦ θ t y * u t y i)
    (fun _ ↦ hw_cd.mul hc_cd) (fun i ↦ hθ_cd.mul (hui_cd i)) (fun i ↦ hsupp_t.imp
      (fun h x hx ↦ by simp [h x hx]) (fun h x hx ↦ by simp [θ, (h x hx).1, (h x hx).2]))
  let G : E → ℝ := fun x ↦ I₁ x + (1 / 2) * S₂ x + S₃ x - I₄ x
  have hsplit : ∫ x : E, energyDerivDens γ T ρ u w t x = ∫ x : E, G x := by
    simp_rw [dampedEuler_pointwise_energy_eq hγ ht0T hsol hwc]
    have hi12 : Integrable (fun x ↦ I₁ x - (1 / 2) * I₂ x) volume := h_int1.sub (hi2.const_mul _)
    have hi123 : Integrable (fun x ↦ (I₁ x - (1 / 2) * I₂ x) - I₃ x) volume := hi12.sub hi3
    have hs12 : Integrable (fun x ↦ I₁ x + (1 / 2) * S₂ x) volume := h_int1.add (hs2.const_mul _)
    have hs123 : Integrable (fun x ↦ (I₁ x + (1 / 2) * S₂ x) + S₃ x) volume := hs12.add hs3
    dsimp only [I₁, I₂, I₃, I₄, S₂, S₃, G, θ, c] at *
    rw [integral_sub hi123 h_int4, integral_sub hi12 hi3,
      integral_sub h_int1 (hi2.const_mul (1 / 2)), integral_const_mul (1 / 2), hibp1, hibp2,
      mul_neg, sub_neg_eq_add, sub_neg_eq_add, ← integral_const_mul (1 / 2),
      ← integral_add h_int1 (hs2.const_mul (1 / 2)), ← integral_add hs12 hs3,
      ← integral_sub hs123 h_int4]
  have hG_le : ∀ x : E, G x ≤ (2 * M₀) * energyDens γ ρ u w t x := fun x ↦ by
    let divU : ℝ := ∑ i : Fin n, (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x)
      (0, EuclideanSpace.single i 1)) i
    have hdiv_eq : divU = ∑ j : Fin n, fderiv ℝ (fun y ↦ u t y j) x (EuclideanSpace.single j 1) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [(hasFDerivAt_eucl_coord (hu_fd.2 t htIco x) j).fderiv]; rfl
    have hS2 : S₂ x = (fderiv ℝ (w t) x (u t x) + w t x * divU) * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by
      have h1 : ∀ j, fderiv ℝ (fun y ↦ w t y * u t y j) x (EuclideanSpace.single j 1) =
          u t x j * fderiv ℝ (w t) x (EuclideanSpace.single j 1) +
            w t x * fderiv ℝ (fun y ↦ u t y j) x (EuclideanSpace.single j 1) := fun j ↦ by
        rw [fderiv_mul_apply (hw_cd.differentiable one_ne_zero x)
          ((hui_cd j).differentiable one_ne_zero x)]; ring
      dsimp only [S₂]
      rw [← Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ h1 j, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← hdiv_eq, ← sum_mul_fderiv_single_eq (fderiv ℝ (w t) x) (u t x)]
      simp [smul_eq_mul]
    have hS3 : S₃ x =
        c t x * θ t x * fderiv ℝ (w t) x (u t x) + w t x * θ t x * fderiv ℝ (c t) x (u t x) := by
      have h1 : ∀ i, fderiv ℝ (fun y ↦ w t y * c t y) x (EuclideanSpace.single i 1) *
          (θ t x * u t x i) =
          c t x * θ t x * (u t x i * fderiv ℝ (w t) x (EuclideanSpace.single i 1)) +
            w t x * θ t x * (u t x i * fderiv ℝ (c t) x (EuclideanSpace.single i 1)) := fun i ↦ by
        rw [fderiv_mul_apply (hw_cd.differentiable one_ne_zero x)
          (hc_cd.differentiable one_ne_zero x)]; ring
      dsimp only [S₃]; rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← sum_mul_fderiv_single_eq (fderiv ℝ (w t) x) (u t x),
        ← sum_mul_fderiv_single_eq (fderiv ℝ (c t) x) (u t x)]; simp [smul_eq_mul]
    dsimp only [G, I₁, I₄, energyDens]; rw [hS2, hS3]
    have h3 : 0 ≤ w t x * (μ / (1 + t) ^ lam) * ‖u t x‖ ^ 2 := mul_nonneg (mul_nonneg
      (hwnn t htIcc x) (div_nonneg hμ (Real.rpow_pos_of_pos (by linarith [ha, ht.1]) lam).le))
      (sq_nonneg _)
    have h2 : w t x * ((1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
        θ t x * fderiv ℝ (c t) x (u t x)) ≤
        (2 * M₀) * ((1 / 2) * (w t x * (θ t x ^ 2 + ‖u t x‖ ^ 2))) := by
      by_cases hx : x ∈ closedBall (0 : E) R_sp
      · have hle : θ t x * fderiv ℝ (c t) x (u t x) ≤ |θ t x| * (‖fderiv ℝ (c t) x‖ * ‖u t x‖) :=
          ((le_abs_self _).trans (abs_mul _ _).le).trans
            (mul_le_mul_of_nonneg_left ((fderiv ℝ (c t) x).le_opNorm (u t x)) (abs_nonneg _))
        have hsq := two_mul_le_add_sq |θ t x| ‖u t x‖; rw [sq_abs] at hsq
        have hc_term : θ t x * fderiv ℝ (c t) x (u t x) ≤
            (1 / 2) * ‖fderiv ℝ (c t) x‖ * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by
          nlinarith [norm_nonneg (fderiv ℝ (c t) x)]
        have hdiv_term : (1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) ≤
            (1 / 2) * |divU| * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by gcongr; exact le_abs_self _
        have hM := hM₀ x hx; rw [← (hc_fd.2 t htIco x).fderiv] at hM
        have hsum_bd : (1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
            θ t x * fderiv ℝ (c t) x (u t x) ≤ M₀ * (θ t x ^ 2 + ‖u t x‖ ^ 2) := by
          nlinarith [sq_nonneg (θ t x), sq_nonneg ‖u t x‖]
        calc w t x * ((1 / 2) * divU * (θ t x ^ 2 + ‖u t x‖ ^ 2) +
              θ t x * fderiv ℝ (c t) x (u t x)) ≤ w t x * (M₀ * (θ t x ^ 2 + ‖u t x‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsum_bd (hwnn t htIcc x)
          _ = (2 * M₀) * ((1 / 2) * (w t x * (θ t x ^ 2 + ‖u t x‖ ^ 2))) := by ring
      · exact hsupp_t.elim (fun h ↦ by simp [h x (outside_closedBall_lt hx)])
          (fun h ↦ by
            simp [θ, (h x (outside_closedBall_lt hx)).1, (h x (outside_closedBall_lt hx)).2])
    linarith [hcone x]
  have hG_int : Integrable G volume :=
    (((h_int1.add (hs2.const_mul (1 / 2))).add hs3).sub h_int4).congr
      (Eventually.of_forall fun x ↦ by simp only [G, S₂, S₃, Pi.add_apply, Pi.sub_apply])
  have hF_int : Integrable (fun x : E ↦ (2 * M₀) * energyDens γ ρ u w t x) volume :=
    (integrable_of_vanish_outside_closedBall R_sp
      (continuous_const.mul (hw_cd.continuous.mul hθu_cd.continuous))
      fun x hx ↦ hsupp_t.elim (fun h ↦ by simp [h x hx])
        (fun h ↦ by simp [θ, (h x hx).1, (h x hx).2])).const_mul (2 * M₀)
  rw [hsplit]; exact (integral_mono hG_int hF_int hG_le).trans_eq (integral_const_mul _ _)

private lemma dampedEuler_energy_deriv_on_Ioo {n : ℕ} {γ ε T a b R_sp A mu lam : ℝ}
    (ha : 0 ≤ a) (hb : b < T)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A 1 mu lam ε T ρ₀ u₀ ρ u)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (hsupp : (∀ t ∈ Icc a b, ∀ x, R_sp < ‖x‖ → w t x = 0) ∨
      (∀ t ∈ Icc a b, ∀ x, R_sp < ‖x‖ → ρ t x = 1 ∧ u t x = 0)) :
    ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin n), energyDens γ ρ u w t x) (Icc a b) ∧
    ContinuousOn (fun t ↦ ∫ x : EuclideanSpace ℝ (Fin n) in closedBall 0 R_sp,
      energyDerivDens γ T ρ u w t x) (Icc a b) ∧
    (∀ t ∈ Ioo a b, ∀ x, R_sp < ‖x‖ → energyDerivDens γ T ρ u w t x = 0) ∧
    (∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ∫ x : EuclideanSpace ℝ (Fin n), energyDens γ ρ u w s x)
      (∫ x : EuclideanSpace ℝ (Fin n) in closedBall 0 R_sp, energyDerivDens γ T ρ u w t x) t) := by
  let E := EuclideanSpace ℝ (Fin n); let F := energyDens γ ρ u w
  let F' := energyDerivDens γ T ρ u w
  have hIcc : Icc a b ⊆ Ico 0 T := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have hIoo : Ioo a b ⊆ Ioo 0 T := fun t ht ↦ ⟨ha.trans_lt ht.1, ht.2.trans hb⟩
  have hθc := contDiffOn_eulerThetaVar (γ := γ) hsol.2.1 hsol.2.2.2.1
  have hθ_fd := contDiffOn_Ico_hasFDerivAt hθc; have hu_fd := contDiffOn_Ico_hasFDerivAt hsol.2.2.1
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ univ) :=
    continuousOn_const.mul (hwc.continuous.continuousOn.mul
      (((hθc.continuousOn.mono (prod_mono hIcc Subset.rfl)).pow 2).add
        ((continuous_norm.comp_continuousOn (hsol.2.2.1.continuousOn.mono
          (prod_mono hIcc Subset.rfl))).pow 2)))
  have hF'_cont : ContinuousOn (Function.uncurry F') (Icc a b ×ˢ univ) := by
    have hθ' := hθc.continuousOn.mono (prod_mono hIcc Subset.rfl)
    have hu' := hsol.2.2.1.continuousOn.mono (prod_mono hIcc Subset.rfl)
    let P : Fin n → E →L[ℝ] ℝ := fun i ↦ PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
    exact (continuousOn_const.mul ((((hwc.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).continuousOn).mul ((hθ'.pow 2).add ((continuous_norm.comp_continuousOn
      hu').pow 2)))).add (hwc.continuous.continuousOn.mul ((hθ'.mul
      (((hθc.continuousOn_fderivWithin uniqueDiffOn_Ico_prod_univ le_rfl).mono
        (prod_mono hIcc Subset.rfl)).clm_apply continuousOn_const)).add
      (continuousOn_finsetSum Finset.univ fun i _ ↦ ((P i).continuous.comp_continuousOn hu').mul
        ((P i).continuous.comp_continuousOn (((hsol.2.2.1.continuousOn_fderivWithin
          uniqueDiffOn_Ico_prod_univ le_rfl).mono (prod_mono hIcc Subset.rfl)).clm_apply
          continuousOn_const)))))
  have hK : IsCompact (Icc a b ×ˢ closedBall (0 : E) R_sp) :=
    isCompact_Icc.prod (isCompact_closedBall 0 R_sp)
  obtain ⟨B₀, hB₀⟩ :=
    hK.exists_bound_of_continuousOn (hF_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  obtain ⟨B₁, hB₁⟩ :=
    hK.exists_bound_of_continuousOn (hF'_cont.mono (prod_mono Subset.rfl (subset_univ _)))
  have hvan_F : ∀ t ∈ Icc a b, ∀ x, R_sp < ‖x‖ → F t x = 0 := fun t ht x hx ↦
    hsupp.elim (fun h ↦ by simp [F, energyDens, h t ht x hx])
      (fun h ↦ by simp [F, energyDens, (h t ht x hx).1, (h t ht x hx).2])
  have hF_sl : ∀ t ∈ Icc a b, Continuous (F t) := fun t ht ↦ continuousOn_univ.mp <|
    hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩
  have hF'_sl : ∀ t ∈ Icc a b, Continuous (F' t) := fun t ht ↦ continuousOn_univ.mp <|
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x _ ↦ ⟨ht, mem_univ x⟩
  have hvan_F' : ∀ t ∈ Ioo a b, ∀ x, R_sp < ‖x‖ → F' t x = 0 := fun t ht x hx ↦ by
    rcases hsupp with hw0 | hρu0
    · have hev : (fun s ↦ w s x) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hw0 s (Ioo_subset_Icc_self hs) x hx
      have hwt0 : fderiv ℝ (Function.uncurry w) (t, x) (1, 0) = 0 := by
        rw [← (hasDerivAt_uncurry_fst hwc t x).deriv, hev.deriv_eq, deriv_const]
      simp [F', energyDerivDens, hw0 t (Ioo_subset_Icc_self ht) x hx, hwt0]
    · obtain ⟨hρ1, hu0⟩ := hρu0 t (Ioo_subset_Icc_self ht) x hx
      have hθev : (fun s ↦ eulerThetaVar γ (ρ s x)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ by
          simp [(hρu0 s (Ioo_subset_Icc_self hs) x hx).1]
      have huev : (fun s ↦ u s x) =ᶠ[𝓝 t] fun _ ↦ (0 : E) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          (hρu0 s (Ioo_subset_Icc_self hs) x hx).2
      have hθt0 : fderivWithin ℝ (Function.uncurry fun s y ↦ eulerThetaVar γ (ρ s y))
          (Ico 0 T ×ˢ univ) (t, x) (1, 0) = 0 := by
        rw [← (hθ_fd.1 t (hIoo ht) x).deriv, hθev.deriv_eq, deriv_const]
      have hut0 : fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0) = 0 := by
        rw [← (hu_fd.1 t (hIoo ht) x).deriv, huev.deriv_eq, deriv_const]
      simp [F', energyDerivDens, hρ1, hu0, hθt0, hut0]
  refine ⟨?_, ?_, hvan_F', fun t₀ ht₀ ↦ ?_⟩
  · exact continuousOn_of_dominated (fun t ht ↦ (hF_sl t ht).aestronglyMeasurable)
      (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B₀ 0))
      (fun t ht ↦ Eventually.of_forall fun x ↦ by
        by_cases hx : x ∈ closedBall (0 : E) R_sp
        · rw [indicator_of_mem hx]; exact (hB₀ (t, x) ⟨ht, hx⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx,
            show energyDens γ ρ u w t x = 0 from hvan_F t ht x (outside_closedBall_lt hx),
            norm_zero])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall fun x ↦ hF_cont.comp (continuous_id.prodMk
        continuous_const).continuousOn fun t ht ↦ ⟨ht, mem_univ x⟩)
  · exact continuousOn_of_dominated (fun t ht ↦ (hF'_sl t ht).aestronglyMeasurable.restrict)
      (bound := fun _ ↦ max B₁ 0)
      (fun t ht ↦ by
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact (hB₁ (t, x) ⟨ht, hx⟩).trans (le_max_left B₁ 0))
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      (Eventually.of_forall fun x ↦ hF'_cont.comp (continuous_id.prodMk
        continuous_const).continuousOn fun t ht ↦ ⟨ht, mem_univ x⟩)
  · let r : ℝ := min (t₀ - a) (b - t₀) / 2
    have hr : 0 < r := half_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    have hsub : ball t₀ r ⊆ Ioo a b := fun t ht ↦ by
      rw [mem_ball, Real.dist_eq, abs_lt] at ht; dsimp only [r] at ht
      exact ⟨by linarith [min_le_left (t₀ - a) (b - t₀)],
        by linarith [min_le_right (t₀ - a) (b - t₀)]⟩
    have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := F) (F' := F') (x₀ := t₀) (s := ball t₀ r)
      (bound := (closedBall (0 : E) R_sp).indicator (fun _ ↦ max B₁ 0)) (ball_mem_nhds t₀ hr)
      (eventually_of_mem (ball_mem_nhds t₀ hr) fun t ht ↦
        (hF_sl t (Ioo_subset_Icc_self (hsub ht))).aestronglyMeasurable)
      (integrable_of_vanish_outside_closedBall R_sp (hF_sl t₀ (Ioo_subset_Icc_self ht₀))
        (hvan_F t₀ (Ioo_subset_Icc_self ht₀)))
      (integrable_of_vanish_outside_closedBall R_sp (hF'_sl t₀ (Ioo_subset_Icc_self ht₀))
        (hvan_F' t₀ ht₀)).aestronglyMeasurable
      (Eventually.of_forall fun x t ht ↦ by
        by_cases hx : x ∈ closedBall (0 : E) R_sp
        · rw [indicator_of_mem hx]
          exact (hB₁ (t, x) ⟨Ioo_subset_Icc_self (hsub ht), hx⟩).trans (le_max_left _ _)
        · rw [indicator_of_notMem hx, hvan_F' t (hsub ht) x (outside_closedBall_lt hx), norm_zero])
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall)
      (Eventually.of_forall fun x t ht ↦ by
        have hun : HasDerivAt (fun s ↦ ‖u s x‖ ^ 2) (∑ i : Fin n, 2 * u t x i *
            (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) i) t := by
          have hsum : (fun s ↦ ‖u s x‖ ^ 2) = ∑ i : Fin n, fun s ↦ (u s x i) ^ 2 :=
            funext fun s ↦ by simp [sum_sq_eucl, Finset.sum_apply]
          rw [hsum]; exact HasDerivAt.sum fun i _ ↦
            ((hasDerivAt_eucl_coord (hu_fd.1 t (hIoo (hsub ht)) x) i).pow 2).congr_deriv (by ring)
        refine (((hasDerivAt_uncurry_fst hwc t x).mul
          (((hθ_fd.1 t (hIoo (hsub ht)) x).pow 2).add hun)).const_mul (1 / 2)).congr_deriv ?_
        norm_num; dsimp only [F', energyDerivDens]; simp only [mul_add, Finset.mul_sum]
        have hs : ∑ i : Fin n, 1 / 2 * (w t x * (2 * u t x i *
            (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) i)) =
            ∑ i : Fin n, w t x * (u t x i *
              (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) (t, x) (1, 0)) i) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs]; ring)
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E) R_sp) fun x hx ↦
      hvan_F' t₀ ht₀ x (outside_closedBall_lt hx)).symm ▸ hdom.2

private lemma dampedEuler_energy_le_of_cutoff {n : ℕ} {γ μ lam ε T a b R_sp : ℝ}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hab : a < b) (hb : b < T)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    {w : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hwc : ContDiff ℝ 1 (Function.uncurry w))
    (hwnn : ∀ t ∈ Icc a b, ∀ x, 0 ≤ w t x)
    (hsupp : (∀ t ∈ Icc a b, ∀ x, R_sp < ‖x‖ → w t x = 0) ∨
      (∀ t ∈ Icc a b, ∀ x, R_sp < ‖x‖ → ρ t x = 1 ∧ u t x = 0))
    (hcone : ∀ t ∈ Ioo a b, ∀ x,
      let θ := eulerThetaVar γ (ρ t x); let c := eulerSoundSpeed γ (ρ t x)
      (1 / 2) * deriv (fun s ↦ w s x) t * (θ ^ 2 + ‖u t x‖ ^ 2) +
        (1 / 2) * fderiv ℝ (w t) x (u t x) * (θ ^ 2 + ‖u t x‖ ^ 2) +
        c * θ * fderiv ℝ (w t) x (u t x) ≤ 0)
    (hinit : ∀ x, w a x * (eulerThetaVar γ (ρ a x) ^ 2 + ‖u a x‖ ^ 2) = 0) :
    ∀ x, 0 < w b x → ρ b x = 1 ∧ u b x = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hIcc : Icc a b ⊆ Ico 0 T := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have hcc := contDiffOn_eulerSoundSpeed hγ.ne' hsol.2.1 hsol.2.2.2.1
  have hKsub : Icc a b ×ˢ closedBall (0 : E) R_sp ⊆ Ico 0 T ×ˢ univ :=
    prod_mono hIcc (subset_univ _)
  let auxB : ℝ × E → ℝ := fun p ↦ (1 / 2) * |∑ i : Fin n,
      (fderivWithin ℝ (Function.uncurry u) (Ico 0 T ×ˢ univ) p (0, EuclideanSpace.single i 1)) i| +
    (1 / 2) * ‖(fderivWithin ℝ (Function.uncurry fun s y ↦ eulerSoundSpeed γ (ρ s y))
      (Ico 0 T ×ˢ univ) p).comp (ContinuousLinearMap.inr ℝ ℝ E)‖
  have haux_cont : ContinuousOn auxB (Icc a b ×ˢ closedBall (0 : E) R_sp) := by
    let P : Fin n → E →L[ℝ] ℝ := fun i ↦ PiLp.proj (p := 2) (fun _ : Fin n ↦ ℝ) i
    exact (continuousOn_const.mul (continuous_abs.comp_continuousOn
      (continuousOn_finsetSum Finset.univ fun i _ ↦ (P i).continuous.comp_continuousOn
        (((hsol.2.2.1.continuousOn_fderivWithin uniqueDiffOn_Ico_prod_univ le_rfl).mono
          hKsub).clm_apply continuousOn_const)))).add (continuousOn_const.mul
      (continuous_norm.comp_continuousOn (((ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ).flip
        (ContinuousLinearMap.inr ℝ ℝ E)).continuous.comp_continuousOn
        ((hcc.continuousOn_fderivWithin uniqueDiffOn_Ico_prod_univ le_rfl).mono hKsub))))
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : E)
    R_sp)).exists_bound_of_continuousOn haux_cont
  let M : ℝ := 2 * max M₀ 0
  obtain ⟨hEn_cont, hEn'_cont, hvan_F', hEn_deriv⟩ :=
    dampedEuler_energy_deriv_on_Ioo ha hb hsol hwc hsupp
  let En : ℝ → ℝ := fun t ↦ ∫ x : E, energyDens γ ρ u w t x
  let En' : ℝ → ℝ := fun t ↦ ∫ x in closedBall (0 : E) R_sp, energyDerivDens γ T ρ u w t x
  have hEn'_le : ∀ t ∈ Ioo a b, En' t ≤ M * En t := fun t ht ↦ by
    dsimp only [En, En']
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0 : E) R_sp) fun x hx ↦
      hvan_F' t ht x (outside_closedBall_lt hx)]
    exact dampedEuler_ibp_energy_bound hγ hμ ha ht hb hsol hwc hwnn hsupp (hcone t ht)
      fun x hx ↦ ((le_abs_self _).trans (hM₀ (t, x) ⟨Ioo_subset_Icc_self ht, hx⟩)).trans
        (le_max_left _ _)
  have hEn'_le_Icc : ∀ t ∈ Icc a b, En' t ≤ M * En t := fun t ht ↦ sub_nonneg.mp <| by
    have hcl : IsClosed {s ∈ Icc a b | 0 ≤ M * En s - En' s} :=
      ((continuousOn_const.mul hEn_cont).sub hEn'_cont).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici
    have hsub : Icc a b ⊆ {s ∈ Icc a b | 0 ≤ M * En s - En' s} := by
      simpa [closure_Ioo hab.ne] using hcl.closure_subset_iff.mpr fun s hs ↦
        ⟨Ioo_subset_Icc_self hs, sub_nonneg.mpr (hEn'_le s hs)⟩
    exact (hsub ht).2
  have hgron : ∀ t ∈ Icc a b, En t ≤ En a + M * ∫ s in a..t, En s := fun t ht ↦ by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have hftc : ∫ y in a..t, En' y = En t - En a :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hEn_cont.mono hsub)
        (fun s hs ↦ hEn_deriv s ⟨hs.1, hs.2.trans_le ht.2⟩)
        ((hEn'_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
    have hmono : ∫ s in a..t, En' s ≤ M * ∫ s in a..t, En s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1
        ((hEn'_cont.mono hsub).intervalIntegrable_of_Icc ht.1)
        ((continuousOn_const.mul (hEn_cont.mono hsub)).intervalIntegrable_of_Icc ht.1)
        fun s hs ↦ hEn'_le_Icc s (hsub hs)
    linarith
  have hEn_le := TauCeti.le_mul_exp_of_le_add_mul_integral hEn_cont (by positivity) hgron b
    (right_mem_Icc.mpr hab.le)
  rw [show En a = 0 by simp [En, energyDens, hinit], zero_mul] at hEn_le
  have hFb_nn : ∀ x : E, 0 ≤ energyDens γ ρ u w b x := fun x ↦
    mul_nonneg (by norm_num) (mul_nonneg (hwnn b (right_mem_Icc.mpr hab.le) x) (by positivity))
  have hFb_cont : Continuous (energyDens γ ρ u w b) :=
    continuous_const.mul ((hwc.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (((contDiffOn_Ico_slice_space (contDiffOn_eulerThetaVar (γ := γ) hsol.2.1
        hsol.2.2.2.1) (hIcc (right_mem_Icc.mpr hab.le))).continuous.pow 2).add
        ((continuous_norm.comp (contDiffOn_Ico_slice_space hsol.2.2.1
          (hIcc (right_mem_Icc.mpr hab.le))).continuous).pow 2)))
  have hvan_Fb : ∀ x, R_sp < ‖x‖ → energyDens γ ρ u w b x = 0 := fun x hx ↦
    hsupp.elim (fun h ↦ by simp [energyDens, h b (right_mem_Icc.mpr hab.le) x hx])
      (fun h ↦ by simp [energyDens, (h b (right_mem_Icc.mpr hab.le) x hx).1,
        (h b (right_mem_Icc.mpr hab.le) x hx).2])
  have hall0 : ∀ x : E, energyDens γ ρ u w b x = 0 := fun x ↦ congrFun
    ((hFb_cont.ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg hFb_nn
        (integrable_of_vanish_outside_closedBall R_sp hFb_cont hvan_Fb)).mp
        (le_antisymm hEn_le (integral_nonneg hFb_nn)))) x
  intro x hwb
  have hsum0 : eulerThetaVar γ (ρ b x) ^ 2 + ‖u b x‖ ^ 2 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp (hall0 x)).resolve_left (by norm_num))).resolve_left hwb.ne'
  exact ⟨(eulerThetaVar_eq_zero_iff hγ (hsol.2.2.2.1 b (hIcc (right_mem_Icc.mpr
    hab.le)) x)).mp (by nlinarith [sq_nonneg (eulerThetaVar γ (ρ b x)), sq_nonneg ‖u b x‖]),
    norm_eq_zero.mp (by nlinarith [sq_nonneg (eulerThetaVar γ (ρ b x)), sq_nonneg ‖u b x‖])⟩

end EnergyCutoffEstimate

/-! ### 4. Finite Speed of Propagation -/

section FiniteSpeedOfPropagation

private lemma dampedEuler_init_eq_of_supp {n : ℕ} {γ A μ lam ε T R : ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ A 1 μ lam ε T ρ₀ u₀ ρ u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : R < ‖x‖) : ρ 0 x = 1 ∧ u 0 x = 0 := by
  obtain ⟨hρ0, hu0⟩ := hsupp x hx
  exact ⟨by rw [(hsol.2.2.2.2.2.2.2 x).2, hρ0, mul_zero, add_zero],
    by rw [(hsol.2.2.2.2.2.2.2 x).1, hu0, smul_zero]⟩

private lemma dampedEuler_coarse_finite_speed {n : ℕ} {γ μ lam ε T R T₀ Λ : ℝ}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (hT₀ : T₀ ∈ Ioo 0 T)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (hbd : ∀ s ∈ Icc 0 T₀, ∀ y, ‖u s y‖ + eulerSoundSpeed γ (ρ s y) ≤ Λ) :
    ∀ s ∈ Icc 0 T₀, ∀ y, R + Λ * s < ‖y‖ → ρ s y = 1 ∧ u s y = 0 := by
  intro s hs y hy; rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [mul_zero, add_zero] at hy; exact dampedEuler_init_eq_of_supp hsupp hsol hy
  have hΛ : 0 ≤ Λ := le_trans (add_nonneg (norm_nonneg _) (eulerSoundSpeed_pos
    (hsol.2.2.2.1 0 (left_mem_Ico.mpr hsol.1) 0)).le) (hbd 0 (left_mem_Icc.mpr hT₀.1.le) 0)
  let δ : ℝ := (‖y‖ - (R + Λ * s)) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let w := coneWeight (-1) Λ (Λ * s + 2 * δ) y δ
  have hsupp_w : ∀ τ ∈ Icc 0 s, ∀ z, ‖y‖ + Λ * s + 2 * δ < ‖z‖ → w τ z = 0 := fun τ hτ z hz ↦ by
    have h1 := norm_sub_norm_le z y; have h2 := norm_le_sqrt_norm_sq_add_sq (z - y) (δ := δ)
    have hΛτ : 0 ≤ Λ * τ := mul_nonneg hΛ hτ.1
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have hcone : ∀ τ ∈ Ioo 0 s, ∀ z,
      let θ := eulerThetaVar γ (ρ τ z); let c := eulerSoundSpeed γ (ρ τ z)
      (1 / 2) * deriv (fun σ ↦ w σ z) τ * (θ ^ 2 + ‖u τ z‖ ^ 2) +
        (1 / 2) * fderiv ℝ (w τ) z (u τ z) * (θ ^ 2 + ‖u τ z‖ ^ 2) +
        c * θ * fderiv ℝ (w τ) z (u τ z) ≤ 0 := fun τ hτ z ↦
    coneWeight_hyperbolic_ineq (sgn := -1) (speed := Λ) (shift := Λ * s + 2 * δ) (x₀ := y)
      (by norm_num) hδ (eulerSoundSpeed_pos (hsol.2.2.2.1 τ ⟨hτ.1.le,
        (hτ.2.le.trans hs.2).trans_lt hT₀.2⟩ z)).le fun _ ↦ hbd τ ⟨hτ.1.le, hτ.2.le.trans hs.2⟩ z
  have hinit : ∀ z, w 0 z * (eulerThetaVar γ (ρ 0 z) ^ 2 + ‖u 0 z‖ ^ 2) = 0 := fun z ↦ by
    by_cases hle : (Λ * s + 2 * δ - Λ * 0 + (-1) * √(‖z - y‖ ^ 2 + δ ^ 2)) / δ ≤ 0
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos hle) _
    · have h1 := (div_pos_iff_of_pos_right hδ).mp (lt_of_not_ge hle)
      have h2 := norm_le_sqrt_norm_sq_add_sq (z - y) (δ := δ)
      have htri := norm_sub_norm_le y z; rw [norm_sub_rev] at htri; dsimp only [δ] at h1
      obtain ⟨hρ1, hu0⟩ := dampedEuler_init_eq_of_supp hsupp hsol (by linarith : R < ‖z‖)
      simp [hρ1, hu0]
  have hwb : 0 < w s y := by
    have harg : (Λ * s + 2 * δ - Λ * s + (-1) * √(‖y - y‖ ^ 2 + δ ^ 2)) / δ = 1 := by
      simp only [sub_self, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hδ.le]
      field_simp [hδ.ne']; ring
    dsimp only [w, coneWeight]
    rw [Real.smoothTransition.one_of_one_le harg.ge]
    exact one_pos
  exact dampedEuler_energy_le_of_cutoff hγ hμ le_rfl hs_pos (hs.2.trans_lt hT₀.2) hsol
    (contDiff_coneWeight (-1) Λ (Λ * s + 2 * δ) y hδ)
    (fun _ _ _ ↦ Real.smoothTransition.nonneg _) (Or.inl hsupp_w) hcone hinit y hwb

private lemma dampedEuler_extend_finite_speed {n : ℕ} {γ μ lam ε T R T₀ Λ η tStar : ℝ}
    (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R) (hT₀ : T₀ ∈ Ioo 0 T) (hη : 0 < η) (hΛ : 0 ≤ Λ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u)
    (hcoarse : ∀ s ∈ Icc 0 T₀, ∀ y, R + Λ * s < ‖y‖ → ρ s y = 1 ∧ u s y = 0)
    (htStar_mem : tStar ∈ Ico 0 T₀)
    (htStar_in : ∀ s ∈ Icc 0 tStar, ∀ y : EuclideanSpace ℝ (Fin n),
      R + (1 + η) * s < ‖y‖ → ρ s y = 1 ∧ u s y = 0) :
    ∃ t₁ ∈ Ioc tStar T₀, ∀ s ∈ Icc 0 t₁, ∀ y : EuclideanSpace ℝ (Fin n),
      R + (1 + η) * s < ‖y‖ → ρ s y = 1 ∧ u s y = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have htStar_bd : ∀ y : E, R + (1 + η) * tStar ≤ ‖y‖ → ρ tStar y = 1 ∧ u tStar y = 0 := by
    intro y hy; have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (by have := htStar_mem.1; positivity) hy
    let seq : ℕ → E := fun k ↦ (1 + 1 / ((k : ℝ) + 1)) • y
    have hseq_gt : ∀ k : ℕ, R + (1 + η) * tStar < ‖seq k‖ := fun k ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hk : (1 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right 1 (by positivity)
      nlinarith [hy_pos]
    have hseq_lim : Tendsto seq atTop (𝓝 y) := by
      simpa [seq, one_div] using (tendsto_const_nhds (x := (1 : ℝ)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).smul (tendsto_const_nhds (x := y))
    exact ⟨tendsto_nhds_unique ((contDiffOn_Ico_slice_space hsol.2.1
        ⟨htStar_mem.1, htStar_mem.2.trans hT₀.2⟩).continuous.continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr fun k ↦
          (htStar_in tStar (right_mem_Icc.mpr htStar_mem.1) (seq k) (hseq_gt k)).1.symm),
      tendsto_nhds_unique ((contDiffOn_Ico_slice_space hsol.2.2.1
        ⟨htStar_mem.1, htStar_mem.2.trans hT₀.2⟩).continuous.continuousAt.tendsto.comp hseq_lim)
        (tendsto_const_nhds.congr fun k ↦
          (htStar_in tStar (right_mem_Icc.mpr htStar_mem.1) (seq k) (hseq_gt k)).2.symm)⟩
  let K_sp := Icc 0 T₀ ×ˢ closedBall (0 : E) (R + Λ * T₀)
  let g_sp : ℝ × E → ℝ := fun p ↦ ‖u p.1 p.2‖ + eulerSoundSpeed γ (ρ p.1 p.2)
  have hg_cont : ContinuousOn g_sp K_sp := by
    have hsub : K_sp ⊆ Ico 0 T ×ˢ univ :=
      prod_mono (fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀.2⟩) (subset_univ _)
    exact (continuous_norm.comp_continuousOn (hsol.2.2.1.continuousOn.mono hsub)).add
      fun p hp ↦ (Real.continuousAt_rpow_const _ _ (Or.inl (hsol.2.2.2.1 p.1
        (hsub hp).1 p.2).ne')).comp_continuousWithinAt (f := Function.uncurry ρ)
        ((hsol.2.1.continuousOn.mono hsub) p hp)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod (isCompact_closedBall 0 (R + Λ * T₀))).uniformContinuousOn_of_continuous
      hg_cont) η hη
  let t₁ : ℝ := min T₀ (tStar + δ₁ / 2)
  have htStar_lt_t₁ : tStar < t₁ := lt_min htStar_mem.2 (by linarith)
  have ht₁_le_T₀ : t₁ ≤ T₀ := min_le_left _ _
  have hloc_speed : ∀ s ∈ Icc tStar t₁, ∀ y : E, R + (1 + η) * tStar ≤ ‖y‖ →
      ‖u s y‖ + eulerSoundSpeed γ (ρ s y) ≤ 1 + η := fun s hs y hy ↦ by
    by_cases hy_bd : ‖y‖ ≤ R + Λ * T₀
    · have hsK : (s, y) ∈ K_sp := ⟨⟨htStar_mem.1.trans hs.1, hs.2.trans ht₁_le_T₀⟩,
        by simpa [mem_closedBall, dist_zero_right] using hy_bd⟩
      have htK : (tStar, y) ∈ K_sp := ⟨⟨htStar_mem.1, htStar_mem.2.le⟩,
        by simpa [mem_closedBall, dist_zero_right] using hy_bd⟩
      have hdist : dist (s, y) (tStar, y) < δ₁ := by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact max_lt (by linarith [hs.2, min_le_right T₀ (tStar + δ₁ / 2)]) hδ₁
      have hdiff := huc (s, y) hsK (tStar, y) htK hdist; rw [Real.dist_eq, abs_lt] at hdiff
      obtain ⟨hρt, hut⟩ := htStar_bd y hy
      have hgt : g_sp (tStar, y) = 1 := by simp [g_sp, hρt, hut]
      linarith
    · obtain ⟨hρs, hus⟩ := hcoarse s ⟨htStar_mem.1.trans hs.1, hs.2.trans ht₁_le_T₀⟩ y
        (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
          (hs.2.trans ht₁_le_T₀) hΛ) R) (not_le.mp hy_bd))
      simp [hρs, hus, hη.le]
  refine ⟨t₁, ⟨htStar_lt_t₁, ht₁_le_T₀⟩, fun s hs y₀ hy₀ ↦ ?_⟩
  by_cases hs_le : s ≤ tStar
  · exact htStar_in s ⟨hs.1, hs_le⟩ y₀ hy₀
  have hs_gt : tStar < s := lt_of_not_ge hs_le
  let δ : ℝ := (‖y₀‖ - (R + (1 + η) * s)) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let w := coneWeight 1 (1 + η) (-(R + δ)) (0 : E) δ
  have hsupp_coarse : ∀ σ ∈ Icc tStar s, ∀ y, R + Λ * T₀ < ‖y‖ → ρ σ y = 1 ∧ u σ y = 0 :=
    fun σ hσ y hy ↦ hcoarse σ ⟨htStar_mem.1.trans hσ.1, hσ.2.trans (hs.2.trans ht₁_le_T₀)⟩
      y (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left
        (hσ.2.trans (hs.2.trans ht₁_le_T₀)) hΛ) R) hy)
  have hcone : ∀ σ ∈ Ioo tStar s, ∀ y,
      let θ := eulerThetaVar γ (ρ σ y); let c := eulerSoundSpeed γ (ρ σ y)
      (1 / 2) * deriv (fun τ ↦ w τ y) σ * (θ ^ 2 + ‖u σ y‖ ^ 2) +
        (1 / 2) * fderiv ℝ (w σ) y (u σ y) * (θ ^ 2 + ‖u σ y‖ ^ 2) +
        c * θ * fderiv ℝ (w σ) y (u σ y) ≤ 0 := fun σ hσ y ↦
    coneWeight_hyperbolic_ineq (sgn := 1) (speed := 1 + η) (shift := -(R + δ)) (x₀ := 0)
      (by norm_num) hδ (eulerSoundSpeed_pos (hsol.2.2.2.1 σ ⟨htStar_mem.1.trans hσ.1.le,
        (hσ.2.le.trans (hs.2.trans ht₁_le_T₀)).trans_lt hT₀.2⟩ y)).le fun hpos ↦ by
      have h1 := (div_pos_iff_of_pos_right hδ).mp hpos
      have h2 := sqrt_norm_sq_add_sq_le y hδ.le; rw [sub_zero] at h1
      exact hloc_speed σ ⟨hσ.1.le, hσ.2.le.trans hs.2⟩ y (by nlinarith [hσ.1])
  have hinit : ∀ y, w tStar y * (eulerThetaVar γ (ρ tStar y) ^ 2 + ‖u tStar y‖ ^ 2) = 0 :=
    fun y ↦ by
      by_cases hle : (-(R + δ) - (1 + η) * tStar + 1 * √(‖y - 0‖ ^ 2 + δ ^ 2)) / δ ≤ 0
      · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos hle) _
      · have h1 := (div_pos_iff_of_pos_right hδ).mp (lt_of_not_ge hle)
        have h2 := sqrt_norm_sq_add_sq_le y hδ.le; rw [sub_zero] at h1
        obtain ⟨hρ1, hu0⟩ := htStar_bd y (by linarith); simp [hρ1, hu0]
  have hws : 0 < w s y₀ := by
    have h1 := norm_le_sqrt_norm_sq_add_sq y₀ (δ := δ)
    have hle1 : 1 ≤ (-(R + δ) - (1 + η) * s + 1 * √(‖y₀ - 0‖ ^ 2 + δ ^ 2)) / δ := by
      rw [sub_zero, one_le_div hδ]; dsimp only [δ]; linarith
    dsimp only [w, coneWeight]
    rw [Real.smoothTransition.one_of_one_le hle1]
    exact one_pos
  exact dampedEuler_energy_le_of_cutoff hγ hμ htStar_mem.1 hs_gt
    ((hs.2.trans ht₁_le_T₀).trans_lt hT₀.2) hsol (contDiff_coneWeight 1 (1 + η) (-(R + δ)) 0 hδ)
    (fun _ _ _ ↦ Real.smoothTransition.nonneg _) (Or.inr hsupp_coarse) hcone hinit y₀ hws

/-- **Finite speed of propagation (`\eqref{eq:supp_rho}`)**: if $\gamma > 1$, $\mu \ge 0$, $R > 0$,
and the initial perturbations satisfy $\rho_0(x) = 0$ and $u_0(x) = 0$ for $\|x\| > R$, then any
`IsDampedEulerSolution` with $A = 1 / \gamma$, $\overline{\rho} = 1$ satisfies $\rho(t, x) = 1$
and $u(t, x) = 0$ for all $t \in [0, T)$ and $\|x\| > R + t$. -/
theorem dampedEuler_finite_speed_of_propagation {n : ℕ}
    {γ μ lam ε T R : ℝ} (hγ : 1 < γ) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u) :
    ∀ t ∈ Ico 0 T, ∀ x, R + t < ‖x‖ → ρ t x = 1 ∧ u t x = 0 := by
  let E := EuclideanSpace ℝ (Fin n); intro t ht x₀ hx₀
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [add_zero] at hx₀; exact dampedEuler_init_eq_of_supp hsupp hsol hx₀
  let T₀ : ℝ := (t + T) / 2
  have hT₀ : T₀ ∈ Ioo 0 T := ⟨by dsimp [T₀]; linarith [ht.1, ht.2], by dsimp [T₀]; linarith [ht.2]⟩
  have ht_lt_T₀ : t < T₀ := by dsimp [T₀]; linarith [ht.2]
  obtain ⟨C₀, hC₀⟩ := (hsol.2.2.2.2.1 T₀ hT₀).exists_norm_le
  let Mρ : ℝ := max C₀ 1; let Λ : ℝ := max (Mρ + Mρ ^ ((γ - 1) / 2)) 1
  have hspeed_bd : ∀ s ∈ Icc 0 T₀, ∀ y : E, ‖u s y‖ + eulerSoundSpeed γ (ρ s y) ≤ Λ := by
    intro s hs y; have hnorm := hC₀ _ ⟨(s, y), ⟨hs, mem_univ y⟩, rfl⟩
    have hρ_le : ρ s y ≤ Mρ :=
      (le_abs_self _).trans ((norm_fst_le (ρ s y, u s y)).trans (hnorm.trans (le_max_left _ _)))
    have hu_le : ‖u s y‖ ≤ Mρ :=
      (norm_snd_le (ρ s y, u s y)).trans (hnorm.trans (le_max_left _ _))
    exact (add_le_add hu_le (Real.rpow_le_rpow (hsol.2.2.2.1 s
      ⟨hs.1, hs.2.trans_lt hT₀.2⟩ y).le hρ_le (by linarith))).trans (le_max_left _ _)
  have hcoarse := dampedEuler_coarse_finite_speed hγ hμ hT₀ hsupp hsol hspeed_bd
  let η : ℝ := (‖x₀‖ - (R + t)) / (2 * t); have hη : 0 < η := div_pos (by linarith) (by positivity)
  have hx₀_η : R + (1 + η) * t < ‖x₀‖ := by
    have : (1 + η) * t = t + (‖x₀‖ - (R + t)) / 2 := by dsimp [η]; field_simp [ht_pos.ne']
    linarith
  let S : Set ℝ := {τ ∈ Icc 0 T₀ |
    ∀ s ∈ Icc 0 τ, ∀ y : E, R + (1 + η) * s < ‖y‖ → ρ s y = 1 ∧ u s y = 0}
  have h0S : (0 : ℝ) ∈ S := ⟨left_mem_Icc.mpr hT₀.1.le, fun s hs y hy ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1; subst hs0; rw [mul_zero, add_zero] at hy
    exact dampedEuler_init_eq_of_supp hsupp hsol hy⟩
  have hS_bdd : BddAbove S := ⟨T₀, fun _ h ↦ h.1.2⟩; let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ Icc 0 T₀ := ⟨le_csSup hS_bdd h0S, csSup_le ⟨0, h0S⟩ fun _ h ↦ h.1.2⟩
  have htStar_in_S : tStar ∈ S := by
    refine ⟨htStar_mem, fun s hs y hy ↦ ?_⟩
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · rcases eq_or_lt_of_le htStar_mem.1 with h0 | hpos
      · exact h0 ▸ h0S.2 0 (left_mem_Icc.mpr le_rfl) y (h0 ▸ hy)
      · have hnhds : Ico 0 T ×ˢ (univ : Set E) ∈ 𝓝 (tStar, y) := mem_nhds_iff.mpr
          ⟨Ioo 0 T ×ˢ univ, prod_mono Ioo_subset_Ico_self Subset.rfl, isOpen_Ioo.prod isOpen_univ,
            ⟨⟨hpos, htStar_mem.2.trans_lt hT₀.2⟩, mem_univ y⟩⟩
        have hlim_ρ := ((hsol.2.1.continuousOn.continuousAt hnhds).comp (f := fun r ↦ (r, y))
          (continuousAt_id.prodMk continuousAt_const)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio tStar))
        have hlim_u := ((hsol.2.2.1.continuousOn.continuousAt hnhds).comp (f := fun r ↦ (r, y))
          (continuousAt_id.prodMk continuousAt_const)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Iio tStar))
        have hev : ∀ᶠ r in 𝓝[<] tStar, ρ r y = 1 ∧ u r y = 0 := by
          filter_upwards [Ioo_mem_nhdsLT hpos] with r hr
          obtain ⟨τ, hτS, hrτ⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).mp hr.2
          exact hτS.2 r ⟨hr.1.le, hrτ.le⟩ y (lt_of_le_of_lt (by gcongr; exact hr.2.le) hy)
        exact ⟨tendsto_nhds_unique hlim_ρ (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.1.symm)),
          tendsto_nhds_unique hlim_u (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.2.symm))⟩
    · obtain ⟨τ, hτS, hsτ⟩ := (lt_csSup_iff hS_bdd ⟨0, h0S⟩).mp hlt
      exact hτS.2 s ⟨hs.1, hsτ.le⟩ y hy
  have htStar_eq_T₀ : tStar = T₀ := by
    by_contra hne
    obtain ⟨t₁, ht₁, hS₁⟩ := dampedEuler_extend_finite_speed hγ hμ hR hT₀ hη
      (zero_le_one.trans (le_max_right _ _)) hsol hcoarse
      ⟨htStar_mem.1, lt_of_le_of_ne htStar_mem.2 hne⟩ htStar_in_S.2
    exact absurd (le_csSup hS_bdd ⟨⟨htStar_mem.1.trans ht₁.1.le, ht₁.2⟩, hS₁⟩) (not_le.mpr ht₁.1)
  exact (htStar_eq_T₀ ▸ htStar_in_S).2 t ⟨ht.1, ht_lt_T₀.le⟩ x₀ hx₀_η

/-- Specialization of `dampedEuler_finite_speed_of_propagation` to unit initial support radius
$R = 1$ (`\eqref{eq:supp_rho}`). -/
theorem dampedEuler_finite_speed_of_propagation_unit {n : ℕ}
    {γ μ lam ε T : ℝ} (hγ : 1 < γ) (hμ : 0 ≤ μ)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsupp : ∀ x, 1 < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hsol : IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u) :
    ∀ t ∈ Ico 0 T, ∀ x, 1 + t < ‖x‖ → ρ t x = 1 ∧ u t x = 0 :=
  dampedEuler_finite_speed_of_propagation hγ hμ one_pos hsupp hsol

end FiniteSpeedOfPropagation

end Papers.arxiv_2211_11377

end
